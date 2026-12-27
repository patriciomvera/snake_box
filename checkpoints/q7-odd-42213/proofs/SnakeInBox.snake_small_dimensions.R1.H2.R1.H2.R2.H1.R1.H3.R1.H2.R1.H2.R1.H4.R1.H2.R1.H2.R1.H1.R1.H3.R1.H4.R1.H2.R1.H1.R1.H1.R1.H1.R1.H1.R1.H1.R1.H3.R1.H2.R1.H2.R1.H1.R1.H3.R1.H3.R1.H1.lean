import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2695792 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16107462768) (lf 155653) (lf 155653)) (lf 1433647) (lf 1080987069898670284) (lf 141303956054201)) (node (node (lf 13758472325) (lf 131955623329876) (lf 13758472325) (lf 13758472325)) (lf 846777897163571348) (lf 68725987057755) (lf 3358995)) (node (lf 10671579283) (lf 516143) (lf 1153045214564942032) (lf 3293515)) (node (lf 30239724199943) (lf 1679555) (lf 139104127393965) (lf 3375485))) (node (node (node (lf 2483101701) (lf 16644374568) (lf 2483101701) (lf 2483101701)) (lf 3288719377) (lf 51132995625029) (lf 68727732019293)) (node (node (lf 936845489248239752) (lf 15301697636) (lf 936845489248239752) (lf 936845489248239752)) (lf 1107989974287311014) (lf 139103322218709) (lf 3227941)) (node (lf 120958896734348) (lf 565315) (lf 130307497435301) (lf 3539287)) (node (lf 1333091880732508196) (lf 14027432133) (lf 62129856946257) (lf 92368640737296))) (node (node (node (lf 1105927) (lf 116560447045686) (lf 1105927) (lf 1105927)) (lf 132503030800529) (lf 1540282755446358038) (lf 210014909087838)) (node (lf 1220755) (lf 8254890043) (lf 6376087639) (lf 3375413)) (node (lf 1466531) (lf 125908377247941) (lf 136905372803241) (lf 3539297)) (node (lf 8560081976655523119240) (lf 7449862223) (lf 8892402629997261095088) (lf 12215107638))) (node (node (node (lf 2751537157) (lf 15302418532) (lf 2751537157) (lf 2751537157)) (lf 12550824083) (lf 15101272277) (lf 3227907)) (node (lf 47832446984211) (lf 8389107757) (lf 53332555735073) (lf 3408193)) (node (lf 99517145063557) (lf 118211393151111) (lf 62129722662957) (lf 3285391)) (node (lf 3288703013) (lf 6510223437) (lf 2056403) (lf 12215148598)))) (node (node (node (node (lf 1106053) (lf 16912769148) (lf 1106053) (lf 1106053)) (lf 7449468967) (lf 5839167571) (lf 1121531562716496056)) (node (node (lf 96217938927759) (lf 125358687682646) (lf 96217938927759) (lf 96217938927759)) (lf 1499191) (lf 68725987057741) (lf 3211543)) (node (lf 120409073901723) (lf 105015642808479) (lf 827491) (lf 3342673)) (node (lf 100617059377319) (lf 1794255) (lf 1957999) (lf 3473789))) (node (node (node (lf 78582687194285503361908741) (lf 13087703092) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 3288702993) (lf 1531270608053633044) (lf 14020088513050138345532)) (node (node (lf 3422724115) (lf 138553766936676) (lf 3422724115) (lf 3422724115)) (lf 136901614297269) (lf 16980386013) (lf 3375401)) (node (lf 122058542669978) (lf 1614019) (lf 1062975421309026468) (lf 3178845)) (node (lf 97318121824421) (lf 15906480325) (lf 1657386792662171728) (lf 13087408144))) (node (node (node (lf 2617434119) (lf 12214689846) (lf 2617434119) (lf 2617434119)) (lf 1466419) (lf 999917878962176198) (lf 1720442135247568958)) (node (lf 14295408787) (lf 12819341499) (lf 123710025195679) (lf 3506485)) (node (lf 55528357437477) (lf 954875284410613892) (lf 1925227) (lf 3457381)) (node (lf 385069) (lf 14966989007) (lf 1007715) (lf 15033679968))) (node (node (node (lf 92918464454791) (lf 1925315) (lf 92918464454791) (lf 92918464454791)) (lf 29140480991253) (lf 1794139) (lf 3318163)) (node (lf 1252047979033059334) (lf 139100906021045) (lf 1585320401457250336) (lf 3522881)) (node (lf 125906229502117) (lf 5436399625) (lf 68726792429613) (lf 3457393)) (node (lf 7315234853) (lf 7584096337) (lf 1728691) (lf 14227767331)))) (node (node (node (node (lf 1204359) (lf 13087604776) (lf 1204359) (lf 1204359)) (lf 12819226791) (lf 5839151123) (lf 8389615707)) (node (node (lf 113810124955783) (lf 16644751446) (lf 113810124955783) (lf 113810124955783)) (lf 1396149973036711958) (lf 12839492372788973043788) (lf 3326231)) (node (lf 14832328853) (lf 4228358177) (lf 1603340847750594628) (lf 3473749)) (node (lf 819750800968704162) (lf 1053962173398220994) (lf 7584211023) (lf 3383707))) (node (node (node (lf 13221568645) (lf 125356405981236) (lf 13221568645) (lf 13221568645)) (lf 62125695639569) (lf 990910679573217476) (lf 141304224653501)) (node (node (lf 12013756563) (lf 2031851) (lf 12013756563) (lf 12013756563)) (lf 12416622761) (lf 16980353229) (lf 3506473)) (node (lf 158336117121040) (lf 1613893) (lf 196819964149830) (lf 3211615)) (node (lf 97318121824393) (lf 8707854109071898083468) (lf 1657386792527724592) (lf 125353990062096))) (node (node (node (lf 13355786375) (lf 138550679928886) (lf 13355786375) (lf 13355786375)) (lf 3959873587) (lf 1108007568553951430) (lf 141303956250849)) (node (lf 1745045) (lf 12550824091) (lf 122610245099679) (lf 3424567)) (node (lf 55528894341157) (lf 5839118407) (lf 1007723) (lf 3408231)) (node (lf 1417379) (lf 13893165199) (lf 811059) (lf 16107421808))) (node (node (node (lf 11342520453) (lf 2031811) (lf 11342520453) (lf 11342520453)) (lf 1387141674136125460) (lf 104576584825608357357961242) (lf 3449251)) (node (lf 14496727176) (lf 16980091061) (lf 123710025179345) (lf 3424585)) (node (lf 8412490009117514285188) (lf 1477224662940811272) (lf 139104396091621) (lf 3359091)) (node (lf 15906250925) (lf 101553901350691461298487312) (lf 16577650871) (lf 15033172003)))) (node (node (node (node (lf 1597587) (lf 125355600674856) (lf 1597587) (lf 1597587)) (lf 16040452239) (lf 14698602707) (lf 16980599003)) (node (node (lf 792713258540826760) (lf 15772418144) (lf 792713258540826760) (lf 792713258540826760)) (lf 105015642841255) (lf 139103053766869) (lf 3211553)) (node (lf 103364428988556) (lf 175926021685280) (lf 128108474425541) (lf 3408215)) (node (lf 26940786663461) (lf 7315529805) (lf 7449731119) (lf 3506559))) (node (node (node (lf 11074183301) (lf 16644472884) (lf 11074183301) (lf 11074183301)) (lf 132503030849681) (lf 990910679573102740) (lf 1153060609606779068)) (node (node (lf 46732801122309) (lf 138554572243056) (lf 46732801122309) (lf 46732801122309)) (lf 1116994424628740264) (lf 6510338139) (lf 3244331)) (node (lf 417827) (lf 5704818693) (lf 196819963920422) (lf 3440993)) (node (lf 128104447385737) (lf 7449747535) (lf 141303419314353) (lf 138548129792016))) (node (node (node (lf 891803995215036551) (lf 14362894422) (lf 891803995215036551) (lf 891803995215036551)) (lf 12550840499) (lf 136904298930391) (lf 141303889133792)) (node (lf 12147925125) (lf 8389107771) (lf 1843297) (lf 3391803)) (node (lf 88255274414894044026257412) (lf 581639) (lf 2056427) (lf 3539303)) (node (lf 1925295) (lf 1712209) (lf 2023651) (lf 11275624488))) (node (node (node (lf 9731940485) (lf 123159530176596) (lf 9731940485) (lf 9731940485)) (lf 103916265447589) (lf 14967070875) (lf 3383707)) (node (lf 118759605043336) (lf 4228341815) (lf 141302345441489) (lf 3162443)) (node (lf 3154452519) (lf 647245) (lf 139104396091565) (lf 3252619)) (node (lf 12684992653) (lf 132506252353741) (lf 136905775456441) (lf 1925155))))) (node (node (node (node (node (lf 548871) (lf 2031651) (lf 548871) (lf 548871)) (lf 3288719399) (lf 1008921229322190992) (lf 1153058410315186392)) (node (node (lf 13758734477) (lf 16644735060) (lf 13758734477) (lf 13758734477)) (lf 828761849185206420) (lf 68725718605909) (lf 3178773)) (node (lf 12550660251) (lf 4228341815) (lf 1153045214564909264) (lf 3342667)) (node (lf 3691372583) (lf 1794253) (lf 8855504637150434525356) (lf 3391869))) (node (node (node (lf 2483200005) (lf 138549740404776) (lf 2483200005) (lf 2483200005)) (lf 7583703087) (lf 51132995510293) (lf 1711436586065690716)) (node (node (lf 1204243) (lf 15772450916) (lf 1204243) (lf 1204243)) (lf 1107989974220161190) (lf 15101305045) (lf 3309861)) (node (lf 122608365592731) (lf 581699) (lf 1062977070778040516) (lf 3391835)) (node (lf 1333088032240467976) (lf 14832771277) (lf 62129856946225) (lf 98965710602256))) (node (node (node (lf 1543577607) (lf 117659958689846) (lf 1543577607) (lf 1543577607)) (lf 797232803100295312) (lf 1540278906820018198) (lf 210014909087806)) (node (lf 12147925139) (lf 4228341811) (lf 6376054863) (lf 3391797)) (node (lf 1859747) (lf 117111747289221) (lf 131957033566376) (lf 3375461)) (node (lf 8560118005452542083208) (lf 7449731087) (lf 9445818464107209818288) (lf 1294403))) (node (node (node (lf 2751602697) (lf 876611) (lf 2751602697) (lf 2751602697)) (lf 6863008549520194945170) (lf 16711885013) (lf 3252619)) (node (lf 47832446984199) (lf 68723570810925) (lf 1585320401457348688) (lf 3440961)) (node (lf 125906229469349) (lf 113263053914246) (lf 68727060930637) (lf 3375473)) (node (lf 4094042157) (lf 7583965261) (lf 2056371) (lf 548899)))) (node (node (node (node (lf 1204357) (lf 98967321215016) (lf 1204357) (lf 1204357)) (lf 7449600047) (lf 6107603027) (lf 1153058409375531192)) (node (node (lf 113810124972175) (lf 14362173526) (lf 113810124972175) (lf 113810124972175)) (lf 30239992635415) (lf 68725718556749) (lf 3227927)) (node (lf 981886983952621714) (lf 105015844192430) (lf 1876069) (lf 3375445)) (node (lf 96218610196615) (lf 1925327) (lf 925807) (lf 3506557))) (node (node (node (lf 9463472261) (lf 116560312827956) (lf 9463472261) (lf 9463472261)) (lf 7583703085) (lf 12544200348022960848916) (lf 14020088513050138345532)) (node (node (lf 1812127763) (lf 16107044971) (lf 1812127763) (lf 1812127763)) (lf 12416639145) (lf 139103053717709) (lf 3408169)) (node (lf 999903581552459918) (lf 1630403) (lf 1062977070777794724) (lf 3277149)) (node (lf 92919941079177) (lf 13758931085) (lf 1657386792662171696) (lf 116557896908816))) (node (node (node (lf 4764917767) (lf 15772074038) (lf 4764917767) (lf 4764917767)) (lf 3691421747) (lf 1108007568621101266) (lf 141304224751857)) (node (lf 117110136283283) (lf 12685107355) (lf 123710025162959) (lf 3522869)) (node (lf 29139809902597) (lf 1026932878448541828) (lf 893035) (lf 3506533)) (node (lf 483373) (lf 16040730831) (lf 1007699) (lf 15302115428))) (node (node (node (lf 11342520455) (lf 16107044931) (lf 11342520455) (lf 11342520455)) (lf 33538661720085) (lf 6376104027) (lf 3326211)) (node (lf 14563844233) (lf 16980091067) (lf 1585320401323032608) (lf 3547567)) (node (lf 125905692565637) (lf 5436383241) (lf 110016382146554406048989228) (lf 3482023)) (node (lf 7315365933) (lf 6510223377) (lf 1126035161941164210) (lf 14228414548)))) (node (node (node (node (lf 1335431) (lf 116559507521576) (lf 1335431) (lf 1335431)) (lf 11745419407) (lf 14430150867) (lf 8389615675)) (node (node (lf 113811198828687) (lf 138552827412566) (lf 113811198828687) (lf 113811198828687)) (lf 1396146124410372118) (lf 123709890978005) (lf 3162395)) (node (lf 12684845197) (lf 4228259873) (lf 1603340847750594596) (lf 3490133)) (node (lf 783718705347707014) (lf 1679437) (lf 7584210991) (lf 3408255))) (node (node (node (lf 10000375941) (lf 12080472116) (lf 10000375941) (lf 10000375941)) (lf 7583703057) (lf 990910679573217428) (lf 141304224522429)) (node (node (lf 945853788618653843) (lf 16912449643) (lf 945853788618653843) (lf 945853788618653843)) (lf 136901614280873) (lf 9298167940976811344076) (lf 3522857)) (node (lf 1335331) (lf 5704884293) (lf 196819964149798) (lf 3318163)) (node (lf 128104984289447) (lf 1695823) (lf 132507057856721) (lf 15771762704))) (node (node (node (lf 11208351879) (lf 14227767363) (lf 11208351879) (lf 11208351879)) (lf 3691405331) (lf 123709622509781) (lf 141304157634800)) (node (lf 12147925125) (lf 9224227824150620029082) (lf 122609976598687) (lf 3473719)) (node (lf 55528894275589) (lf 647239) (lf 1941739) (lf 3424615)) (node (lf 1532077) (lf 16040845519) (lf 679987) (lf 2031774))) (node (node (node (lf 11342585993) (lf 16912449603) (lf 11342585993) (lf 11342585993)) (lf 1387137825643986964) (lf 14967087323) (lf 3514795)) (node (lf 14497022100) (lf 16980091053) (lf 141302345490649) (lf 3457353)) (node (lf 8412526040113556504708) (lf 180324605132808) (lf 132507057823949) (lf 3391859)) (node (lf 12684992677) (lf 132506252353743) (lf 141303956300009) (lf 15033720928)))) (node (node (node (node (lf 873787397950718084) (lf 11275165736) (lf 873787397950718084) (lf 873787397950718084)) (lf 1450033) (lf 14430134419) (lf 16980598971)) (node (node (lf 936828446616682632) (lf 131956428636256) (lf 936828446616682632) (lf 936828446616682632)) (lf 855785096552530086) (lf 14832853205) (lf 3244321)) (node (lf 120956615032972) (lf 175926021586976) (lf 130307766132933) (lf 3424599)) (node (lf 22542605918217) (lf 6241755205) (lf 132507191861423) (lf 3539327))) (node (node (node (lf 13221666949) (lf 138550545711156) (lf 13221666949) (lf 13221666949)) (lf 97318390276241) (lf 1761367) (lf 1139548160517701820)) (node (node (lf 1243022085866012676) (lf 16913465468) (lf 1243022085866012676) (lf 1243022085866012676)) (lf 4228358203) (lf 53332690001999) (lf 3309867)) (node (lf 811043) (lf 6778560517) (lf 136905372803301) (lf 3473761)) (node (lf 128105521225897) (lf 6375989319) (lf 132506789224625) (lf 1294371))) (node (node (node (lf 1122313) (lf 15033172035) (lf 1122313) (lf 1122313)) (lf 12148170899) (lf 15101272279) (lf 3162371)) (node (lf 14295408773) (lf 68723570860085) (lf 53332690051153) (lf 3178813)) (node (lf 99517413531813) (lf 5839118407) (lf 1941613) (lf 3178861)) (node (lf 1925307) (lf 6510223439) (lf 2023635) (lf 12080021539))) (node (node (node (lf 11611021453) (lf 125358553464916) (lf 11611021453) (lf 11611021453)) (lf 103916265447573) (lf 9224371956933029675162) (lf 3178761)) (node (lf 155035032051730) (lf 516155) (lf 9445746397716005191888) (lf 3195211)) (node (lf 30239321546759) (lf 745551) (lf 139104127590605) (lf 3449251)) (node (lf 15906349229) (lf 123709085556881) (lf 136905775325369) (lf 1335403))))) (node (node (node (node (node (lf 548883) (lf 2031779) (lf 548883) (lf 548883)) (lf 4228259887) (lf 1080978823360118928) (lf 1153058410315186360)) (node (node (lf 918828891648401540) (lf 138552693194836) (lf 918828891648401540) (lf 918828891648401540)) (lf 846776247694688404) (lf 53332555767885) (lf 3227925)) (node (lf 14698143899) (lf 4228309039) (lf 1153045214430691536) (lf 3359055)) (node (lf 3691307015) (lf 1925325) (lf 9298240007368015970476) (lf 3416479))) (node (node (node (lf 4630683653) (lf 100067638165556) (lf 4630683653) (lf 4630683653)) (lf 3288703017) (lf 1531274456545771588) (lf 1711436586065690684)) (node (node (lf 1543675923) (lf 131956697071716) (lf 1543675923) (lf 1543675923)) (lf 101717107974313) (lf 139103322218701) (lf 3326245)) (node (lf 104464276209806) (lf 680003) (lf 1062977070778040484) (lf 3440987)) (node (lf 1333091880732508168) (lf 15906513101) (lf 62129856716849) (lf 100065222246416))) (node (node (node (lf 2617319431) (lf 123157516910646) (lf 2617319431) (lf 2617319431)) (lf 1080961229026328744) (lf 1540282755446259734) (lf 210014908956734)) (node (lf 14295408787) (lf 8254906427) (lf 12913153249393756520526) (lf 3424565)) (node (lf 1351717) (lf 125907840311429) (lf 136355080077480) (lf 3391845)) (node (lf 8560118009301034123400) (lf 100949364644900102929432590) (lf 9445818464106941382832) (lf 14228373588))) (node (node (node (lf 9740061023700435124228) (lf 1925187) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1482805) (lf 16711950553) (lf 3260675)) (node (lf 1252030384766599174) (lf 11658900734477227950124) (lf 1585320401457348640) (lf 3473729)) (node (lf 125905424130181) (lf 5436399685) (lf 68727060930605) (lf 3408241)) (node (lf 7315267629) (lf 5436448785) (lf 1859795) (lf 1335363)))) (node (node (node (node (lf 1335429) (lf 100066832859176) (lf 1335429) (lf 1335429)) (lf 11879702695) (lf 5704933395) (lf 2056315)) (node (node (lf 113811198713999) (lf 15772336214) (lf 113811198713999) (lf 113811198713999)) (lf 34638307581975) (lf 12839366271999406669900) (lf 3277079)) (node (lf 10403094669) (lf 105015844126878) (lf 59930162520101) (lf 3391829)) (node (lf 100616656707719) (lf 1794243) (lf 7584211023) (lf 3539325))) (node (node (node (lf 10000343173) (lf 117659824472116) (lf 10000343173) (lf 10000343173)) (lf 3288670225) (lf 1531274456545656852) (lf 1711436585126035516)) (node (node (lf 82814444134824463330082835) (lf 16108052592) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 136901614297257) (lf 14832804045) (lf 3424553)) (node (lf 122058542669966) (lf 1728707) (lf 7449894951) (lf 3293533)) (node (lf 128104447402149) (lf 15906611405) (lf 13577312605488510795824) (lf 117657408552976))) (node (node (node (lf 4765048839) (lf 131953610063926) (lf 4765048839) (lf 4765048839)) (lf 3959857203) (lf 1108004270019068102) (lf 141304224751841)) (node (lf 1220741) (lf 12819325083) (lf 123710025162911) (lf 3359031)) (node (lf 55528894308389) (lf 1026937276495052932) (lf 909419) (lf 3539301)) (node (lf 10994736881380318609442) (lf 14027448463) (lf 1007667) (lf 1294443))) (node (node (node (lf 9731907717) (lf 16107724912) (lf 9731907717) (lf 9731907717)) (lf 11363464594523139899412) (lf 6241869851) (lf 3350935)) (node (lf 14564139145) (lf 12685058221) (lf 123710025212121) (lf 3375433)) (node (lf 125906229436549) (lf 180325276237892) (lf 110016824881924623630434348) (lf 3506545)) (node (lf 11879686309) (lf 7583965201) (lf 16712130775) (lf 14362001443)))) (node (node (node (node (lf 1597575) (lf 117659019165736) (lf 1597575) (lf 1597575)) (lf 16040452263) (lf 14698586323) (lf 1007707)) (node (node (lf 927837190414786694) (lf 125359358771296) (lf 927837190414786694) (lf 927837190414786694)) (lf 1396149973036613654) (lf 139103322218715) (lf 3293467)) (node (lf 14832607387) (lf 4094042145) (lf 1603336999258325028) (lf 3539285)) (node (lf 819750800901554310) (lf 5436448837) (lf 909391) (lf 3441023))) (node (node (node (lf 11074117765) (lf 15772057652) (lf 11074117765) (lf 11074117765)) (lf 97318524493969) (lf 972894631594852500) (lf 1153060609606910172)) (node (node (lf 1220629) (lf 16913358972) (lf 1220629) (lf 1220629)) (lf 16711622837) (lf 1826911) (lf 3162411)) (node (lf 303139) (lf 6778626117) (lf 1612349146315407398) (lf 3375457)) (node (lf 128104447402121) (lf 5436465223) (lf 132507057856689) (lf 131951059927056))) (node (node (node (lf 13355835527) (lf 14228676692) (lf 13355835527) (lf 13355835527)) (lf 92484965266054652776169490) (lf 136903762043093) (lf 141304157634784)) (node (lf 14295408773) (lf 1548349) (lf 1008928926708973774) (lf 3506487)) (node (lf 88253503491431971867082756) (lf 712775) (lf 1958123) (lf 3457383)) (node (lf 1925293) (lf 14966972559) (lf 1666398938913718322) (lf 16912728188))) (node (node (node (lf 756683911430455428) (lf 16913031292) (lf 756683911430455428) (lf 756683911430455428)) (lf 11363464594523139899412) (lf 14832853203) (lf 3522821)) (node (lf 118759605043336) (lf 1135011022429913260) (lf 123709890961617) (lf 3490121)) (node (lf 1368103) (lf 180325276237832) (lf 132507057823917) (lf 3424627)) (node (lf 11611185293) (lf 123709085573265) (lf 141303956299993) (lf 15301640227)))) (node (node (node (node (lf 1089541) (lf 15771959336) (lf 1089541) (lf 1089541)) (lf 3288719401) (lf 8043744303020015894674) (lf 1135045110511911098)) (node (node (lf 936845489248256140) (lf 16644833376) (lf 936845489248256140) (lf 936845489248256140)) (lf 1107989974287311026) (lf 16980353243) (lf 3293473)) (node (lf 120958896783508) (lf 175925887369248) (lf 130307766132901) (lf 3473751)) (node (lf 26940786663433) (lf 7315497029) (lf 131407344681134) (lf 9663963152))) (node (node (node (lf 13221798021) (lf 12214362166) (lf 13221798021) (lf 13221798021)) (lf 132503030833321) (lf 52232641372183) (lf 1153060608667254972)) (node (lf 1243039678052057092) (lf 4094124083) (lf 6510338135) (lf 3326251)) (node (lf 1351843) (lf 55531042086981) (lf 132506789388457) (lf 3490145)) (node (lf 6789194545579406164104) (lf 7449731143) (lf 9445818464107210014928) (lf 11275583528))) (node (node (node (lf 2751537159) (lf 15033983072) (lf 2751537159) (lf 2751537159)) (lf 12550856883) (lf 16711885015) (lf 3187075)) (node (lf 14295670933) (lf 4094074925) (lf 53332690051105) (lf 3350935)) (node (lf 95119098552453) (lf 47834057990151) (lf 68727060930661) (lf 3309933)) (node (lf 1053944579064430754) (lf 7583965263) (lf 2023603) (lf 12080930868))) (node (node (node (lf 13758505101) (lf 14227955796) (lf 13758505101) (lf 13758505101)) (lf 101716973625493) (lf 1810525) (lf 3211529)) (node (lf 155037179535378) (lf 4228309039) (lf 1013431976714764496) (lf 3244363)) (node (lf 3691323431) (lf 12175328519692063703106) (lf 139104127590573) (lf 3187075)) (node (lf 15906218125) (lf 132505178579089) (lf 141303956185305) (lf 1925283))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16912449571) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7449485359) (lf 1728595) (lf 1153058410315055288)) (node (node (lf 87420906365063) (lf 123159664394326) (lf 87420906365063) (lf 87420906365063)) (lf 846777897163456660) (lf 68725987057749) (lf 3326229)) (node (lf 12550627475) (lf 105015911309471) (lf 1859683) (lf 3178833)) (node (lf 88858040197222780681601030) (lf 1695939) (lf 9298226494919463764140) (lf 3441021))) (node (node (node (lf 4630814725) (lf 12080144436) (lf 4630814725) (lf 4630814725)) (lf 62125695672361) (lf 1531274456545771540) (lf 1711436586065559612)) (node (node (lf 1812111379) (lf 16644866148) (lf 1812111379) (lf 1812111379)) (lf 12416639157) (lf 15101305037) (lf 3227943)) (node (lf 122056462254222) (lf 811075) (lf 1044961022799544484) (lf 3490139)) (node (lf 1333091880732491784) (lf 14832738501) (lf 62129722499121) (lf 9664225296))) (node (node (node (lf 4764803079) (lf 125356540198966) (lf 4764803079) (lf 4764803079)) (lf 1080961229026328720) (lf 9076798002144061571270) (lf 210014103650366)) (node (lf 12147925139) (lf 94905178124558541550665754) (lf 123710025195735) (lf 3473717)) (node (lf 29140078370853) (lf 125908377182341) (lf 136355549880488) (lf 3424613)) (node (lf 8560118009301034107016) (lf 14027448519) (lf 9445818463007429755056) (lf 14362591318))) (node (node (node (lf 9731907719) (lf 1597547) (lf 9731907719) (lf 9731907719)) (lf 33538661834789) (lf 1117015867454570708) (lf 3293443)) (node (lf 1252047976952643590) (lf 12685107381) (lf 12986944728738600452128) (lf 3506497)) (node (lf 99517413499013) (lf 4765294601) (lf 68726792429645) (lf 3441009)) (node (lf 4094009381) (lf 62128917192781) (lf 1859763) (lf 1597603)))) (node (node (node (node (lf 1597573) (lf 11274838056) (lf 1597573) (lf 1597573)) (lf 12819243183) (lf 6107619411) (lf 1024123)) (node (node (lf 96217938911367) (lf 131955757547606) (lf 96217938911367) (lf 96217938911367)) (lf 1396149973036711974) (lf 12839492374438441861196) (lf 3293463)) (node (lf 12684845205) (lf 4228358193) (lf 59930162274341) (lf 3424597)) (node (lf 100617059360903) (lf 1925339) (lf 7584210991) (lf 3359103))) (node (node (node (lf 11074084997) (lf 123157382692916) (lf 11074084997) (lf 11074084997)) (lf 7583703081) (lf 117112149942421) (lf 139105067049149)) (node (node (lf 10403094675) (lf 2031723) (lf 10403094675) (lf 10403094675)) (lf 16711622839) (lf 16980353237) (lf 3457321)) (node (lf 6509830161) (lf 1859779) (lf 7449665575) (lf 3342685)) (node (lf 101716705222823) (lf 15906480269) (lf 1657386792661942320) (lf 123154966773776))) (node (node (node (lf 11208302727) (lf 16644489270) (lf 11208302727) (lf 11208302727)) (lf 3557187603) (lf 1108007568621101254) (lf 141304224686305)) (node (lf 1482901) (lf 16845889723) (lf 123710025097375) (lf 3408183)) (node (lf 55528088969221) (lf 1630279) (lf 876643) (lf 3359079)) (node (lf 1433773) (lf 14966972615) (lf 811091) (lf 1925278))) (node (node (node (lf 92918464454789) (lf 2031683) (lf 92918464454789) (lf 92918464454789)) (lf 1387141674136125476) (lf 6376087635) (lf 3416479)) (node (lf 12349243528) (lf 139100905971885) (lf 141302345490653) (lf 3408201)) (node (lf 6641602578041397330052) (lf 1477224662940811272) (lf 110016824868412175078228012) (lf 3539313)) (node (lf 12685025453) (lf 62128917192721) (lf 16712130743) (lf 14362632278)))) (node (node (node (node (lf 1335443) (lf 123156577386536) (lf 1335443) (lf 1335443)) (lf 12819226767) (lf 14295916691) (lf 1007675)) (node (node (lf 26940249612297) (lf 15033262176) (lf 26940249612297) (lf 26940249612297)) (lf 11437260579116744491030) (lf 15101305051) (lf 3326235)) (node (lf 14832607373) (lf 175926021685296) (lf 1603340847750348836) (lf 3359063)) (node (lf 1384489) (lf 6241787981) (lf 909359) (lf 3473791))) (node (node (node (lf 13221601413) (lf 131953475846196) (lf 13221601413) (lf 13221601413)) (lf 132503030849705) (lf 990909030104334484) (lf 1153060609606910140)) (node (node (lf 46732801122323) (lf 16644964464) (lf 46732801122323) (lf 46732801122323)) (lf 16711622825) (lf 53332690034775) (lf 3195179)) (node (lf 319523) (lf 6778691653) (lf 196819158614054) (lf 3408225)) (node (lf 97318121808009) (lf 6376005711) (lf 141303419347121) (lf 16644177936))) (node (node (node (lf 13356032135) (lf 14362001475) (lf 13356032135) (lf 13356032135)) (lf 12282405043) (lf 14564384981) (lf 141304157569248)) (node (lf 14295670933) (lf 4094124085) (lf 1008928926708908190) (lf 3522871)) (node (lf 88255274378863047984037892) (lf 5839052807) (lf 1925347) (lf 3506535)) (node (lf 1433763) (lf 16040714383) (lf 2056439) (lf 11274616867))) (node (node (node (lf 1207006484530069517) (lf 117661971955796) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 1387141674136010772) (lf 14832853147) (lf 3547567)) (node (lf 14497022088) (lf 1564735) (lf 141302345474265) (lf 3539273)) (node (lf 30239724216359) (lf 180325276221448) (lf 139104396091597) (lf 3473779)) (node (lf 15906218149) (lf 132505178595473) (lf 136905775456473) (lf 15302156388)))) (node (node (node (node (lf 1409359877) (lf 131952670539816) (lf 1409359877) (lf 1409359877)) (lf 62125695688745) (lf 1744981) (lf 2072701)) (node (node (lf 936845489248256136) (lf 138553498501216) (lf 936845489248256136) (lf 936845489248256136)) (lf 1107986675685277862) (lf 123709890928845) (lf 3178789)) (node (lf 120958896783500) (lf 1597507) (lf 128108474179749) (lf 3490135)) (node (lf 10920688686960707141640) (lf 7315628109) (lf 1974385) (lf 10939924496))) (node (node (node (lf 7231862348606289805445) (lf 13087719478) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 132503030833297) (lf 1540282755446358086) (lf 7449862207)) (node (lf 1243039680132456466) (lf 4094124059) (lf 6510338127) (lf 3227955)) (node (lf 1368227) (lf 55531042021381) (lf 136904835899561) (lf 3514795)) (node (lf 8560118009301034123428) (lf 5302181903) (lf 9445818464107210014896) (lf 12080889908))) (node (node (node (lf 1140924421) (lf 15301640259) (lf 1140924421) (lf 1140924421)) (lf 12282388627) (lf 136904298930389) (lf 3195139)) (node (lf 117110136283269) (lf 8389107765) (lf 53332689952801) (lf 3375425)) (node (lf 125905692598437) (lf 5839052807) (lf 62129722662989) (lf 3342701)) (node (lf 1417261) (lf 62128917192783) (lf 2056419) (lf 12214255651))) (node (node (node (lf 11610988677) (lf 15772319828) (lf 11610988677) (lf 11610988677)) (lf 846777897163571364) (lf 53332555817045) (lf 3293453)) (node (lf 155037179789339) (lf 516151) (lf 1153045214564942040) (lf 3260747)) (node (lf 2751782919) (lf 1695949) (lf 130307497500845) (lf 3219847)) (node (lf 8707709976289488437388) (lf 132506252353681) (lf 141303956185273) (lf 16107044899))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x18ea45ec355087d 0x230616a88bf895e 0xa6e14d85dd0541 0xa1a150c77b0e71) (w 0x59e06c816705da 0xa1a461c2570539 0x1912462c0d902c2 0x102422048c78c1e)) (q (w 0x7cc0fa81189193 0x188c2e584249197 0x233e2e58644919b 0x1d94468c7850e89) (w 0x23563c8871691a7 0xdcc22288d78dda 0x1e4436648d986aa 0x23763c2878291b7))) (q (q (w 0x139431188df8e6e 0xc140bb828e91c3 0x1a7c35c8157039a 0x196c330865d0cc6) (w 0x86404a48e3800e 0x23962c586428433 0x10cc2b8803b0695 0x105430c86350862)) (q (w 0x484165810a91cf 0x173414848e98236 0x19cc3ca86d50c8a 0x23ae38d871f0ce2) (w 0x1ac3db822d1041 0x13241c848ed80ce 0x174c22048ef899e 0x23ce2f0843291e3)))) (q (q (q (w 0x97c18548f58c6a 0x102421348f784c2 0x23ee3c8878e91f3 0x176c22748fd8f02) (w 0x23743b244498892 0x23fe2d48623089f 0x20c2480c5c90c91 0x240e41b883b0ae2)) (q (w 0x2204442857110f5 0x241e2eb8634920b 0x10ca484c5090a61 0x1e44385490b81ae) (w 0x14c2487c717121b 0x1e1437049019202 0x244e3bf86fa9223 0x1e3c48ac7910e69))) (q (q (w 0x10a248cc4e9122f 0x1dc42ea491b921e 0xad441047718cf2 0x1e3c322491d8562) (w 0x1b1248fc6df0cf2 0x1dac38e49218ef6 0x236c36049238eaa 0x249e2e78514924b)) (q (w 0x1cdc494c7850e19 0x24b62b885229257 0x10fc48ac9150e2d 0x24c639f873c925f) (w 0x24d627489338dce 0x9ca49bc9110d85 0x190249cc66f0d86 0x7c139493b8c1e))))) (q (q (q (q (w 0x24fe3bd870e927b 0x1c4c33986c904e5 0x250e266844a9283 0x251621f85cb0c81) (w 0x13aa4a3c6730f31 0x2526386866f0e6e 0x20e24a5c60f0c85 0x247648e880b056e)) (q (w 0x7724a6c6e10639 0x4f40ad81631146 0x254617f8644929f 0x1e4436f49538c1e) (w 0x19e436f831a92ab 0x1a2407249578f1e 0x256e46d86de92b3 0x3ba4aec5dd0501))) (q (q (w 0xebc31d495f819e 0x258e366828e92c3 0x1902136c24b04d9 0x1e443b149658b9a) (w 0x220a4b4c74f12cf 0x18f24b5c83901ae 0x19a4347496d8ae2 0x1a3e2f186368cd3)) (q (w 0xdf435d87330e01 0x17b4303496f839a 0x25ce0c6829e92e3 0xa024bac5ef0c0d) (w 0xf0c4a2497784b6 0xb5431c43bf877e 0x73433686bc8787 0x251606880f08d7b)))) (q (q (q (w 0x10fa4bcc4130865 0x63414d497b919e 0x25fe2e8851492fb 0x13a24c0c2f10c71) (w 0x1a2a39ec6730e7a 0x344415468b8ef2 0x162c3234983819e 0x261e2578432930b)) (q (w 0x1a424c4c2570501 0x7b40ee46918cda 0x26363c286c29317 0x21c640288710035) (w 0x263e15582b7109d 0x264625885770c79 0x264e389873f0d91 0x92c4a0c9410851))) (q (q (w 0x265e3b58710932b 0x145421489998e92 0x267617882809337 0x26724cfc1890535) (w 0x25543c7499d84ae 0x268e4ab86469343 0x1c4a4a4c9490859 0x264c21449a58e7e)) (q (w 0x26a61598604934f 0x70a4d5c5e90899 0x18f24d6c13d027e 0x133422449af8ab6) (w 0x26ce3c8874e9363 0x185432249b58e86 0x176c2f4829e936f 0x26ee2e686449373)))))) (q (q (q (q (q (w 0x13ea4dec4cd0f79 0x92414f49bf894a 0x270e2e984289383 0x1e3a35dc6bb0399) (w 0x191c2d7896792ce 0x271e4b38642938b 0x171a4e4c4a91301 0x23924e5c579047a)) (q (w 0x233c220495792ae 0x273e2f8829e939b 0x274609f81410fc2 0x1e1a4e9c95b0631) (w 0x1dec3c349219242 0x2486490862693ab 0x1b844ebc2ff0631 0x92c13886c30cde))) (q (q (w 0x276e307862693b3 0x189c14788db0f01 0x20aa4eec60f05fe 0xad441249df856a) (w 0xabc42049e1855e 0x279625a895093c7 0x1b344f3c2ff051d 0x9bc36089e98cf2)) (q (w 0x27b636f831893d7 0x274e17f89d3051d 0xc64488c9110f05 0x1b0c3c286aa93df) (w 0x8bc13781a113e3 0x2d407a49f3829a 0x27de06680f893eb 0x27e6356877b0dc5)))) (q (q (q (w 0x13524fdc3a90b09 0x248413749fd88f2 0x27fe25e843e9243 0x9c2500c6790e2e) (w 0x1c7c4bd4a038ba6 0x1b5433886730f2a 0xbfc25e828f0da2 0x28163bd871a92f7)) (q (w 0x282621f8a078f2a 0x25ec2e685d312a2 0x1dec378497b897a 0xdd4506c7391417) (w 0x1b42508c4e9141f 0xa3c368c7950ef6 0x1de43304a138c8a 0x285e00386b9142b))) (q (q (w 0x77250cc1f7038d 0x1dec3564a1b85de 0xba61748a1a943b 0xdf40038a150df9) (w 0x237e46f8626942b 0x92c1374a1b89d6 0x28862e48512943f 0x1c2a511c2570505)) (q (w 0x289e2128a259402 0x28a638687850ddd 0x258a515c49d08f5 0x41451549638cf2) (w 0x28b62bd85249457 0xa3a517c5d1051d 0xbcc0ee4a318496 0x28d60908a3385d6))))) (q (q (q (q (w 0x191251bc14d0a29 0xb341854a39922e 0x1bb2166c12d024e 0x19b43354a3b91b6) (w 0x7c42db89fa8cd7 0x58c29281c70a4e 0x4bc4a445b78566 0x27ee2e785108cdb)) (q (w 0x19bc3868745084a 0xc1c0f981dc8e8b 0x95c46182830502 0x28fe49884e2947b) (w 0x1c7a520c8d50f01 0x291636a8a438e7e 0x6824bbc0c712ed 0x9740ee4a47829a))) (q (q (w 0x189c18888c69493 0x1cd43c0879509ca 0x1c6c33c86711497 0x183c204843f0e2e) (w 0x29c07d4679890e 0x293e17f8a30949b 0xc62528c7810c4d 0x24bc2724a539266)) (q (w 0x211c2ae884c925f 0x295e204843e94ab 0x9c452cc9370631 0x237e46f84e494b7) (w 0x29762e281f10b79 0x161a52fc4550c05 0x189252ec5bd14ba 0x8bc0d24a619222)))) (q (q (q (w 0x1bd433986b114c7 0xa4a532c3e906ea 0x15943124a67948a 0x1bd2535c2df14d3) (w 0x29be3588a6d8e7e 0x16c2538c5a30c49 0xfbc2744a7387d2 0x29de19b842c94eb)) (q (w 0x1e1a53cc3370849 0x172c2134a7b927e 0x19cc3c387130c4e 0x19ce36286c90ce2) (w 0x19863318661000d 0x198e338870f084d 0x189c13887870ba6 0x289421346c58ce6))) (q (q (w 0x100c2de470f8812 0x289616f86c48807 0x289253ec3d90b79 0xe942c34a258c1e) (w 0x4a22c3c5bf0b8a 0x12f43e34a7f8206 0x2a0e19b88309503 0x188a542c337108d)) (q (w 0x1bc41b64a87873a 0x2a2627587390ce2 0x9fa545c0b50859 0xa843564a8d84ae) (w 0x1ab633b86b28543 0xa3c359c6770dad 0x13ac506836e8daf 0x2a461f48374951f))))))) (q (q (q (q (q (q (w 0x1b2a549c103023d 0x285c0e64a958cee 0x2a5e0b48a8c942f 0x13aa54cc2a91445) (w 0xfac5474a9b941a 0x17343398270951f 0x2a7e1f4836c953b 0x144235cc6b90399)) (q (w 0x1bf41be4aa18b92 0xbb417381dc8dfb 0x10942e586269547 0x2a96337870d0f06) (w 0x1cec3b4c76b0ed1 0x2aa627585b1154f 0x2aae1f483371511 0xa12556c33706d9))) (q (q (w 0x2ac64c08aaf8bc6 0x291a559c8d10ddd 0x23443554ab5845e 0x16c433b876e956f) (w 0x7cc14046778dd2 0x2aee3b586f29573 0x10a2058c0b104c5 0x17344a84abd9452)) (q (w 0x1e40904abf93ce 0x2b0e15488c29583 0x1092562c57d0a49 0x196c0034ac7890a) (w 0x1dac357465b8cba 0x1c7c4a386408cbb 0x251e20489fe8d5f 0x110a564ca010e69)))) (q (q (q (w 0x12f433c4acb94ce 0x19bc3c189da8cf3 0x275e4eb8acd8dc2 0x1c5a567c4bd125d) (w 0x11f4219495592aa 0x1e544a84ad1816a 0x1392338c71b0ce2 0x5340d1471b8e6a)) (q (w 0x2b56080811c95a7 0x9c456bc5cd0c4d 0x19bc361878315b3 0x1a4e3be86928cdf) (w 0x1114361c91509d1 0x245611f809c8f07 0x205256dc3470871 0x29bc5694add897a))) (q (q (w 0x12042078ace95bf 0x2b8e08080b295c3 0x2b9620b825f0192 0x9c2314c60f0c51) (w 0x1b2456c4ae78b9a 0x1f42004ad98f16 0x13aa200c099013e 0x1e443764ae99266)) (q (w 0x1cfc3a5851695d7 0x2bbe22e860895db 0xc32578c06d0135 0x1822579c101020e) (w 0x1e443544af588c6 0x472366c6cd15ef 0x4040924af9820a 0x2bf615b860a95f7))))) (q (q (q (q (w 0x109a57fc0b501e5 0x29641374b01816a 0x2c0e2ae862294b3 0x112a582c2b715e9) (w 0x2c262318b078826 0x244e1be89130e61 0xbd2585c07915e1 0x40409342f58596)) (q (w 0x2c3e116831c961b 0xa5e14b8a450885 0x2c0a522c2b50c11 0xadc3024b118f16) (w 0x19044b385aa9627 0x2c5e2c9821f162b 0x254a58cc2af0c09 0x118c3014b1b897a))) (q (q (w 0x2c7e22e8602963b 0x2c8618d895b0529 0xdca591c4651489 0xcc421c4b2594de) (w 0x2ca61e384fc964f 0x18b63168a7b0849 0x104c21a4b2b866e 0x2cbe3c88742965b)) (q (w 0x144a598c2af0539 0x2cd61398b338ba2 0x1bac3bd86cb0e8e 0x189a365c78d0f0e) (w 0x11543044b3794f6 0x271e4e385aa9673 0x2cee22185cf0a61 0x177431b851d04fd)))) (q (q (q (w 0x2cf630586070bae 0x14024b8c45912e1 0x2cdc2134b3f88fa 0x2d06044809e966f) (w 0x1e3a5a1c58b0c81 0x1dec3ca4b45965e 0x2d2622f8606968f 0x1d1a5a5ca2906ed)) (q (w 0x2d3631289d593aa 0x1d5a5a7c41b0899 0xcc42944b518e7e 0x2d56491844296a7) (w 0x2d4437a4b578a72 0xdcc5a8c5370deb 0x2d6e3c2875096b3 0xa1a5aec057053d))) (q (q (w 0x2acc1b94b5f828a 0x2d8e0fa812096c3 0x2d962ca859712dd 0xdca5b3c5cf0a6d) (w 0x1dec3b34b6991ae 0x2db63a985ab16d7 0x26e414e82110325 0x13044b74b6f8bd2)) (q (w 0xe642b28303060a 0x16ac3218641076e 0x1dec3b187950b5e 0x14e43a787530f22) (w 0x2dc62c5860f02fa 0x14ca5b9c7630b5d 0x2dd62ae8b6d96da 0x2dd25bbc04f01ed)))))) (q (q (q (q (q (w 0xa0a5bac5090b16 0x2de606980f9005e 0x14da5bdc8d30b55 0x1c7c2e8873f0eae) (w 0x2df62c585308e3f 0x14c25bfc58b0b55 0x1c7c14b4b818b92 0x29ec31542978886)) (q (w 0x1c7e19e85670856 0x144a3a3c77b0e8d 0x15a40a4862b13aa 0x2e164cc85109707) (w 0x1d4a5c3c55b0c6d 0x12d42814b47968e 0x24343c74b8987b2 0x20d447787be8f1f))) (q (q (w 0x1dac3aa48ef9052 0x1c365ad870c8eab 0x24362048a830851 0x140a5adc4cd0a05) (w 0x14125c5c3f30996 0x2bdc3a74b8d894e 0x2e3e2ae862495ef 0x18aa389caed0e25)) (q (w 0xa7a315c51713aa 0x17243224aed82ea 0x1d263b587489723 0x1dae07b802d01e5) (w 0x1bc25c9c0cf050d 0xddc2d886f196d6 0xa025b5c06307da 0x2d431c8b958bc6)))) (q (q (q (w 0x2e5e212842908fa 0x5142f18b870a2d 0xb4a5c3c2870502 0xcc428a42d38206) (w 0xb401782869733 0x2d7e05a8b5e9737 0x18da5cecaf70a71 0x162c4404b9f8ae2)) (q (w 0x2e8e1aa888e9743 0x1c5a5d2c58b0a65 0x110c28a8717965e 0x2cbe2848355066e) (w 0x10d24c5c20f1315 0x113c2d84ba781ae 0x179c13f4ba98c46 0x2eb62f382829757))) (q (q (w 0x14125d7c413174d 0x19ac0034bb1874a 0x2ea63078ba88cd7 0x265c2124bb387da) (w 0x18c1bb46f38de6 0x2ed61aa8296932f 0xc325dbc0890259 0x5b4141430d8592)) (q (w 0x230c108829e9773 0x1bc41ba4bbb84ae 0x2ef61f6858b0b5e 0xc325dfc5090a65) (w 0xa0a186c8c31776 0x12942c14ab99572 0x18dc31c8b3d03ee 0x181c2ee827f0bae))))) (q (q (q (q (w 0x2af655e83729783 0x5d45e1c2f70535 0x8bc11687b4978b 0x1ba637586e8978f) (w 0xc2414d82130259 0x2f2e1f685b09793 0x4825e6c3ff0141 0x142429b4bcf806a)) (q (w 0x183431d4bd186aa 0x2eec51e830c97a7 0x1eda186c2570502 0xd541b94bd5845a) (w 0x162c1aa8b5697af 0x229411887b096af 0x1d3c575837297b3 0x191a3a7cbd1066e))) (q (q (w 0x1dec3a94aeb968e 0x2f6e25084328ea7 0x10d25eec4b509fd 0x7c42924bdf8062) (w 0x1c4e389842497c3 0x18d45f1c5df0a51 0x2f9e19b88a897cb 0x2fa601a81f502e1)) (q (w 0x2fa210cc3d70431 0x4fc0c84be9827a 0x98e0a082628323 0x167230ec5590c39) (w 0xcac1b1459d8aaa 0x1076196841c86c7 0xd2a1a4c3290691 0xca41a6434b8652)))) (q (q (q (w 0x65609f8194869b 0x160a0c9c13f0325 0x154c2c245838aa6 0x5c609e81708b0b) (w 0x5ca0b7c13d02dd 0x17bc5614173827a 0x297e2f68a5e9587 0x2ce2058c2d10161)) (q (w 0x115c5d742d18bda 0x262e09e898a9673 0x15b22b7c54b0add 0x152c2b5456d8a96) (w 0x61e09b81868ad7 0x55212ac13904a9 0x4d40ab4155826a 0x56609a815882af))) (q (q (w 0x2dba598c5ef1661 0x122c38f4b6f8bb6 0x239e1c688e68e3f 0x2daa1dfc4c3077d) (w 0x15345b24b6b8462 0x28f65dd8a3c96cb 0x1a471c13511c5 0x197c00346678cce)) (q (w 0x1e33280068cbf 0x2b2014c6750051 0x1ad40e640ad8d02 0x73635b81cc8ccb) (w 0xb1a12ac6bf04a9 0x1be41be42c78db2 0x1a0637d837c8ceb 0xdf235ac6ff06f9)))))))) (q (q (q (q (q (q (q (w 0x1c0c1be46b78e02 0xf1638283c486fb 0x11c235fc72308e1 0x1c9423846d98e4e) (w 0x1be63b985d488e3 0x175237dc7750ba9 0x1e4405645d58eee 0xf163c883c4815b)) (q (w 0x1afa163c785058d 0x1e1437c46bf8f0a 0x1bee3bd86fa8df3 0xa236cc73f0db1) (w 0x1df433240298dd6 0x19d63be86748ccb 0x73232fc77f0cbd 0x1dfc34041cd8efe))) (q (q (w 0x1a163bc86848d03 0x1a9a350c7790d41 0x1de412a46a78ef2 0x1e3b0800684ab) (w 0x19fa35ac7610d69 0x1ccc34a467f8e66 0x1a76399869c8d2b 0x199a375c7330e59)) (q (w 0x1ccc35b46678e66 0x1a9636e86a48d6f 0x1a1a34bc6dd0d2d 0x21a400d46878dba) (w 0xe1e1c3801a8dbb 0x6a196c32d0035 0x219c00d43298652 0xc7e18f801a8dff)))) (q (q (q (w 0x6a195c32b0035 0xe0400d432f865e 0xe361c6801a8703 0x6a380c8110035) (w 0x215400d470390c2 0x1c8e43a801a8e0b 0x6a392c86d0035 0x20fc00d472790b2)) (q (w 0x1cce42e801a8e5b 0x6a39fc8290035 0x641c8401b8f52 0x1d863f383908033) (w 0xe42007c00f0721 0x1ff43b04015802a 0x1b763fe86dc8723 0x1bfa058c1410161))) (q (q (w 0x1f9418f46ff8ff6 0xcbe0a1832e863f 0x1c0a380c7d90e01 0x1fac38247038fee) (w 0x1c8e40487228e0b 0x1c9a392c8010e49 0x1f8439647278fde 0x1cce3f987328e5b)) (q (w 0x6a39fc7dd0e7d 0xe0c473401b8f3e 0x16de29f85b68ec3 0x9ba3b9c14d1669) (w 0x285a3bac14d12fe 0x52c3bbc24f049a 0x5c23bcc27704e2 0x1dee1418ab9005e))))) (q (q (q (q (w 0x1dd64c688d10ee9 0x3c00a801910e1 0x2ccc137477d9162 0x1e343c38a950e8e) (w 0x1dfe0a6855d0c4a 0x1e6c3c2c6b30521 0x160c0fd86388f23 0x10e41d485e10f3f)) (q (w 0x1ea625088f50866 0x5ca3f3c20f048d 0x15745e547fd83da 0x162c41b48118466) (w 0x20fe0b082829053 0x23223cfc79f0c69 0x1d24289485591d6 0x1dfc13785c90d8e))) (q (q (w 0x1dfc2e6855d029a 0x83c10b80988eff 0x217601c827e90b3 0xa1c430cbe90241) (w 0x10342058a1490cf 0x21b61f4837690d3 0x145243aca9b06ed 0x2d42e78287028a)) (q (w 0x160a473c42d084a 0x2344473497f83ee 0xeb44bf48e79252 0x177431b863904fe) (w 0x270c138497f8bae 0x1b124e1c98d1252 0x115430346c5953a 0x5fc50b4a158bda)))) (q (q (q (w 0x7dc0b84a9b82f2 0x178c13f82810072 0x14ca54ec63d0c72 0x2cce284858b02fa) (w 0xdf24dbc4b9136d 0x3f21efc3df07ce 0x178c31d40ab8156 0x2cd62f0844c81fb)) (q (w 0x2efa2d2c5a50c8d 0x1b6c1724baf82fa 0x8bc18e42e58cca 0x152c2a685aa8db7) (w 0x4dc09a81a09797 0x134420c8a2a97d7 0x106c0594a2b8c32 0x2fb6063810104b6))) (q (q (w 0x15ba5f7c47f06f9 0x13925f8c6b70eba 0x12e44db8bf3922e 0x94c1484bf588fe) (w 0x2fe623f842497ef 0x2fee23f84b909c9 0x18e25fec3ad0b05 0x1ca42484bff8c36)) (q (w 0x162c5df4c018cea 0x30160be85369807 0x1df2603c0df0865 0x2df2604c4d309a2) (w 0x17341474b7d8a12 0x185c242896e9817 0x191c32284e30b22 0x1ec04c4c0d936e)))))) (q (q (q (q (q (w 0x144c3fa4c0f810e 0x1442608c1350276 0x217c4398c138aba 0x2e3a60ac321064e) (w 0xdc1a54c178c1e 0x37409084370756 0x306e2a886229833 0x189a60ec4d30891)) (q (w 0x81c3214c1f8c26 0xc842124c21840a 0x81c3234c23864a 0x1d6c2b64c25840a) (w 0x7941cc8c278cea 0x152c6134c298a96 0x80c6058c20984f 0x19d43834c2b840a))) (q (q (w 0x30b60f2856c8e0f 0x1ae2617c54f0a25 0x14da12ac2c304aa 0x152c60d42c38ba2) (w 0x4dc09a81a29837 0x307e16c8c1e9863 0x2efa619c04b0a6d 0x14c2103c2070406)) (q (w 0x30ca61ac3bb0782 0x14242884c338092 0xe6c1cf8516986f 0x30b435e875e9873) (w 0x15343204c2d8a96 0x185c3224c3b8aa2 0x144261fc2fb187b 0x14246194c41873e)))) (q (q (q (w 0x31162ad86349887 0x12fc27483b90c81 0x30be2a58c2e988f 0xdd2550caa10c49) (w 0xf41944c4987b6 0x313601181a29897 0x3c00c80150e05 0x311e2e48c46989f)) (q (w 0x312a628c0dd086d 0x12d42244c4b827a 0xe541cc874498a7 0x314e1a78c5298ab) (w 0x315e2a5854f0a21 0x27262cc6170c85 0x15aa62dc08b07ee 0x7fa62ec6b70eba))) (q (q (w 0x1aea0ffc07b0af2 0x1c9a62fc21d044a 0x223400c800f002a 0x13a4506837698c3) (w 0xc6c4fc81a4941b 0x283e50784ea93f3 0x25ba48fc91f0631 0x102c2124c3f987e)) (q (w 0x12c424e877c98c7 0x319e30d863a98cb 0x68a634caf70349 0x14240be8515156e) (w 0x31b630c877c98d7 0x272637c3050d75 0xe9c1a54c7180f2 0x32c639c433086a))))) (q (q (q (q (w 0xfdc04d40cb8016 0x27bc4ed4c758116 0x31de30d863693df 0x18aa5f9cbf3118d) (w 0x18ae0a482e10ad2 0x237a493c9270849 0x3c1a54c798c1e 0x10cc21a83a718f7)) (q (w 0x31fe359875898fb 0x298418c4c81851e 0x12fc25c86b694c3 0x12fc25c86fc9907) (w 0x185c1288a12990b 0x2fe62058bf8990f 0x1aa24b1c9630d51 0x115421949e993d2))) (q (q (w 0x1e6c3234c898826 0x5f463485369917 0x121c2724c8d8a12 0x32461f58a0c991f) (w 0x2a92649c48710a1 0xa4264ac8e705aa 0xc7264bc6df11b6 0x24ac21649119222)) (q (w 0x326e15081a49933 0x327614489d116dd 0x327e272892b084d 0x255a42ec85d0501) (w 0x6642d549578c1e 0x32863b48513177e 0x328e27289170c81 0x272652c07d0241)))) (q (q (q (w 0xa0204ec2390112 0x231a653c0dd1546 0x159c2884ca9922e 0x308c4294cab866a) (w 0x32be1d4834a995b 0x109261acc3509d1 0xa3a658c74b134a 0xa4a659c2fd0306)) (q (w 0xed42984cb5830a 0x30d661a8cb78772 0x32e6191832106d9 0x187265dc2df0c49) (w 0x117430342cf859e 0xfac274461d8bda 0x32fe0ba829a997b 0x23fa660c0cf0501))) (q (q (w 0x25247fc58b0c1e 0x2560948127042e 0x2c52661c6f90f25 0x181a58ac58b0c1e) (w 0x183c4e34cc58c9a 0x193c31a49c78aba 0x332620e85ea998f 0x3312665c04f0e01)) (q (w 0x10e2666c4650bde 0x15c431a4ccf8942 0x334e3cc864699a3 0x16ba3bdc77b01f1) (w 0x2f143214cd58ed2 0xd54307858b0a72 0x2ef61aa8bbc99af 0x250a66cc05106c5))))))) (q (q (q (q (q (q (w 0xd545084cdb88b6 0x1cd446a844099bb 0xa7c02780f499bf 0x337e66f84e499c3) (w 0x237a671c75516f9 0x1b407c4ce58b96 0x33a646a88bc99cf 0x1132675c64b0c0d)) (q (w 0x332c07b4ced9372 0xf3c1b14ccb8ed6 0x1134678c44b19df 0x33d62f6841b19e7) (w 0x1c0267bc06701ed 0x2a9c2754cf98186 0x33f62c58cfb8b5e 0x33fe01e851f02e1))) (q (q (w 0x34061418ab902e1 0xef42c9861712dd 0x23ec21f86470c8a 0x2b742714d0391aa) (w 0x2d9c45e4d058e6e 0x1c4e19b871296cf 0x341e06080cd0e01 0x22f42c58a4319a5)) (q (w 0x34261848b3099a7 0x342e45e890f14f1 0x1812686c3550cf1 0x1b40774d0f8a76) (w 0x104c2264d11819a 0x34563258d0e9a27 0x139268bc3d90b85 0x7a46134a399472)))) (q (q (q (w 0xd441df83c49a33 0xefe47d88d50b22 0x11141e2c9230a61 0x15c44838d149a37) (w 0x304e2848c129a3b 0x2d0c68fc9670b51 0x2ae467f4d218b16 0x142419b899a99ff)) (q (w 0x349622989789a47 0x2cee46a89b31675 0x10a2693cb470c85 0xbb454b4d29970a) (w 0x2a5e2048b5685db 0x10a2695c1ef0131 0x142428949fb93f6 0x12dc2078cde9a5b))) (q (q (w 0x11bc2134d2f8902 0x4e4147446f88d6 0x92c1384d31826e 0x34d617f82909a67) (w 0x1dfa69bc1050f85 0x183c37c4d3985be 0x34f655d83729a77 0x34fe218803b0865)) (q (w 0x1b4c6a0c7550a6d 0x351603889f69a87 0x312a6a3c4871845 0x10dc143828104b6) (w 0x3526057831e9897 0x352e25e82ff11d5 0x21ac2a08c05101d 0xc84191836d07d2))))) (q (q (q (q (w 0x35363aa8abb064e 0x1e0418b8a710c85 0x1be43b886e10f26 0xc9c192824b05be) (w 0x13fa538c2ff0c1e 0x35463268d4f88ca 0x35226a9c99304e1 0x34c18f4d4981aa)) (q (w 0x355e230890a9aab 0x35661908323153d 0x28d26adc3d91971 0x21943f280790112) (w 0x3576049812c946b 0x357e1588163050d 0x28404583fd001d 0x1e9c03680790132))) (q (q (w 0x2194117822d10d6 0x1a2c35c4d618436 0x8e404c468b81ce 0xb7c3b88a509ac7) (w 0x294619383250496 0x2ca26b2c3d909f9 0x2044744b298996 0x35a602d83729acf)) (q (w 0x3c26b5c4cd0f85 0xdb26b6c4390062 0xc7a6b7c50107b2 0x3c18f4d718202) (w 0x35d61f98d738032 0x4b26bbc4a310a5 0x183c3b84d79879a 0x35f650086ec9af7)))) (q (q (q (w 0x21d26bfc1010f85 0xc8451b4d8187d6 0x7dc0b74d83864e 0xc9c1918c049b0b) (w 0x35d61fc8d749b0f 0xc7a6c4c0af1aa9 0xa1c140816d04b6 0x363629084369b17)) (q (w 0x1c826aec4cf1ab9 0x2a5413847858f0a 0x3542578d6c9b1f 0x21726c8c31f08c6) (w 0x364e178885d856a 0x185c16e8c2b0d15 0x1dc418c831b0522 0x1c2c37486b311f6))) (q (q (w 0xc8c56784250e2a 0xc43187e3064a 0xbfc1938321000a 0x23544a340038496) (w 0x117421288570e16 0x1619083250646 0x1e9c066806d01e2 0x364c4138003025e)) (q (w 0x1a2e6a687108007 0x1f8e65c83e910d5 0x1d246c1885f0a76 0xc9421287111576) (w 0x18343b848638642 0x3c2615c327064a 0x365606681210056 0x365e437831f08ba)))))) (q (q (q (q (q (w 0x1e6418d85a509d1 0x235452186e90e6a 0x16964a384bd0e42 0xc8c2d28d9710ad) (w 0x21bc17f864b10d6 0x1e43d345a5907a 0x215a6cbc12f0242 0x203c4a382b70c3a)) (q (w 0xc6c37c8d610e32 0x30ac08586df05fe 0x169431c860d0c36 0xc9c19283231b2e) (w 0x21bc066824b1a6e 0xc722d2c31f107a 0x35841b986f70dd2 0xadc078880f00b6))) (q (q (w 0xc84191845d0c3a 0x255418c4d61819a 0x215c4aac2ff128e 0x358642983231ac2) (w 0x282c078805b1521 0xc6442b86e308ba 0x192c43582ff12aa 0x214c06683231ac2)) (q (w 0x215c22e80f092ab 0xc5c36f88d5128e 0x26410d832305fe 0x4bc3d3806d146a) (w 0xb2c089810b12aa 0x209c06685a505aa 0xc7c001847d1b26 0x34dc4378d9110a6)))) (q (q (q (w 0xe940074003907a 0x11946a88505099e 0x1bb41b845a58c9a 0xf640788c2b00b6) (w 0x11942d285050c6a 0xbc408788270496 0xc8c165810b0952 0x2556326832110ca)) (q (w 0x18e430d85a50215 0x193443284a90c7a 0x20f4001885b12aa 0xe18f886f1a6e) (w 0x3e22d2c64d1391 0x214c15a8b9b000a 0x364178847d095e 0x162f185a510b6))) (q (q (w 0xad46c588c510cd 0x2c417880d9000a 0xe18f886f0006 0x140a002c70b0851) (w 0x2a543a640b187ea 0x113251ac27312ab 0xa025cdc44b079e 0x2d142884d61856a)) (q (w 0x250e22c89429b17 0x3ba6c8c6f90d9d 0x117c5ed4d9380e6 0xe6bf80029b2f) (w 0x366621983a70869 0x16c0368a8f0f4d 0x2942547c3210646 0x4bc3d34d9b8c1e))))) (q (q (q (q (w 0x209a547c06d151e 0x2a3c07c82b51b36 0xc7c6a4800310e6 0x2a3e41e886f08c6) (w 0x3524547847d1ad9 0x2a3e4378463063e 0x216a6a4c78d13b5 0xc62547cd7f151e)) (q (w 0xb5442e4d6d992e 0x92412588271ae2 0xc9430787710c4e 0x1e2c3858873064e) (w 0x216c6a38487134a 0x21763e1885310e6 0xc6a6b8c0b501e1 0x217441e4d7f845a))) (q (q (w 0x21760018a8f10de 0x254a547c8651ae9 0x215c21f8a430f32 0xc8c25a87c3099a) (w 0x2a3c27e4d75864a 0x29c4528886b08fa 0x119415a882714a3 0x183c5284d9d8c1e)) (q (w 0x209c6c480f294a3 0x35d42328d9d14a2 0x29b465c4a5190e6 0x254a6bac5310eae) (w 0x14c26c4c60f1986 0x162c4728d9d968e 0x2d0a6cfc3270646 0xc9c191858b1b3a)))) (q (q (q (w 0x294441e4d9d8c1e 0x2174001886f1a6e 0x217612586f88007 0x29463aa879712a5) (w 0x28d269bc49f0871 0x351a51acd83029a 0x129c27f468b8d16 0x1a2c42d80f70bfe)) (q (w 0x10640288361002a 0x17b4432844b0892 0x216a6d0c85308ba 0x3684429868b1ad6) (w 0x36744354d6b90e6 0x36860688d989b3b 0x113423c8361002a 0x11746b584130896))) (q (q (w 0x17b4001883d10ca 0xa14088863a9ad7 0x156c2f085e905e2 0x14442258827028a) (w 0x217c22e8d830a2a 0x203c2f683270642 0x368e1b084488223 0x11642548d5b09f5)) (q (w 0x356e6ac885b0c9a 0x446088853b10d6 0x21ac6d2c2ff1309 0x12d455f4da799d6) (w 0x29b43cb811102fa 0x1d5c3aa86b311a2 0x203c6c387590ea2 0x117415b8da68223))))))))) (q (q (q (q (q (q (q (q (w 0x12d467185ed0f2e 0x21ac29f885f0646 0x29b46ad4abf8a82 0x21ac55f8b7d0eae) (w 0x44429f854110be 0x44641e83231ad6 0x216a55fc5ed163d 0x29b4326864b0fc6)) (q (w 0x162c2988abf0eae 0xc8c55f864b10d6 0x17b458447e3864e 0x2a546b88270957f) (w 0x92c16f8d870eb2 0x1124413880f00a2 0x11743048a45056e 0x1f8e2f687e310e6))) (q (q (w 0x294625a8a511b0d 0xadc584c06b01ed 0x2944407845d163f 0x2bac2984a518fc6) (w 0x21ac2c582ff19c7 0xbfc6cf4d5b8c96 0xc9c1918d5a9ad7 0x2944439845d0c06)) (q (w 0xc41e87e3096a 0x180a088c1110bda 0x1f8e2f684590ca2 0x1492528c45d0899) (w 0xd242934d5b8ae2 0x234c2d44a2d945a 0x243c6a348d38a22 0x367e232885a9ae3)))) (q (q (q (w 0x30526d3c24b1a69 0x136c2124da98e92 0x29b44d28a5706da 0x28dc3a1874b11aa) (w 0xc9c19083250646 0x35c66b888729b57 0x21cc435860f1ad5 0x19346d6c6511ad7)) (q (w 0x18e413d8bda9b5f 0x180c30585d70bb6 0xbc45e0427b8942 0x2f066d78865056a) (w 0x18dc6d8c2790a49 0x180c30585d70bb2 0x36bc5e0853b0ae2 0x180c2eb85a49b67))) (q (q (w 0xf6425a84fa9b6b 0x10941b68a5708fa 0x1d5c4948a6d1486 0x15044078d870ea2) (w 0xc941918bc11b6a 0x23d25e0cdaf0642 0x14126dac4a101ba 0x12846da8db78b66)) (q (w 0x36d406b87a89b6b 0x36cc5e0885304f6 0x9ee42d8daf1b3e 0x180c2eb810f0c71) (w 0x176c28d86029783 0x1ea46d9c8f5199e 0x36bc6cf80d11b2e 0xd2a6dac85b0942))))) (q (q (q (q (w 0x23d466785710aee 0x15045e04db98942 0x209c42f8a35101e 0x28d66dc80b50942) (w 0x36e451a810f12d9 0x367c00484a11b6a 0x209c125885b1b5e 0x30ac31c4a3584f6)) (q (w 0x2d4214810f0e16 0x214c1258321064a 0xfe400a4bc1904e 0x13fc28284790792) (w 0x295c25a8d5088f3 0x1ac07c4d518646 0x1d546c3880f056e 0x367c5e08d510e3a))) (q (q (w 0x9ec429885b1b5e 0x9ee42d8a350952 0x26cc6c38b1f101d 0x367c20f8cad0e16) (w 0x28d642d847d1aee 0x13fc23c84b51b39 0x9ec4398a3510ca 0x215c6cf885b1b5e)) (q (w 0x11e635989e684f7 0x2c7e2e68a358eb2 0x20f4001811104f5 0x9ee0be897a8007) (w 0x2f06192832313fd 0x361c3ab8a4313fd 0x17126a8c3250646 0x16243d3886b0482)))) (q (q (q (w 0x14c41ec83eb07d2 0xc9c190832306da 0x2aec3aa8d4d0b8b 0x35444078bc10e3a) (w 0xc41e811110ae 0x27fc5038b1a9aef 0xc94191864b10e6 0x281c25e8da49b3b)) (q (w 0xc8c6ce886b13fe 0x2d41384d9f864a 0xc6cf8d769b4b 0xe41e811110ae) (w 0x261a088c36108a1 0x104c22b8d7781a2 0x36d61ec84e29b3f 0x36e62eb85e10895))) (q (q (w 0x21ba6ddcbb10c79 0x1b0413740038006 0x149431a81451856 0x92c4b6857105aa) (w 0x2a3e00a8a8e9857 0x35ca6dec4170865 0x15c463b4d73802a 0xfcc4328a8e98ef)) (q (w 0x36fe26787c2951f 0x16126b9c8651ae5 0x13243e14dc183fa 0x354e6a984288f87) (w 0xe9421885e10c69 0x129c27e4dc38742 0x129c6d685049b8b 0x36b625385050c9a)))))) (q (q (q (q (q (w 0x21ba534c2e114d1 0x16ba6d6c83d1b5a 0x35ca6e3c23307da 0x36b428187c31b7e) (w 0x11ee24b847a9b5b 0x21bc41e8daf1b59 0x36fe20c844a9b5b 0xc7a6e4c9b31b0d)) (q (w 0x36bc27f4dcb818a 0x36be24b886f107a 0x18c1b88dc90dd9 0x36bc6b983f50f4e) (w 0xf6441e83210646 0x1f0c6b943719b5a 0x36b41b887a78792 0x1f0e2a0886a86e3))) (q (q (w 0x21bc32885410c05 0x21cc24a879e9b5f 0x17526e4c86b14e2 0x372430686191b52) (w 0x209c12586030a7e 0x21ac19383250566 0x203c41e886f1b5e 0x1756437860706e2)) (q (w 0x17546b5c64d1ad5 0x203c437883d1b5e 0xadc30345d586e2 0x20f42ea8a8f1ad6) (w 0xdc44078dad10de 0xc9c1918d7486e3 0x35ae1ec85d58b16 0x11ec5474d759b5a)))) (q (q (q (w 0x36b40018d7510d6 0x1e9c1b885db0bae 0x35ac43540039b5a 0xe6d6800307f2) (w 0xa1b8ca0b0dc5 0x1872001c86f08ca 0x35f465c47a7856e 0xc941918a8f87d2)) (q (w 0x16ba6bac85b1ad7 0x1da42d64d7d845e 0x36a616f826e8b5b 0x1822645c6b31915) (w 0x33c0794dad856e 0x17526e4c2b51b5f 0xc42d85d587d2 0x373e48c86469b9b))) (q (q (w 0x36226e5c0d51b95 0x216c1938325097a 0x215c41e824b0006 0x18744bd88569b13) (w 0x5f4001885b0646 0x234451b8827056a 0xc9c41e8d870ea2 0x14ec42f8541101e)) (q (w 0x37461908dcd10d6 0x12d44298b0710ad 0x21cc4a9868b1636 0x1e5c6e8864b0be6) (w 0x15044078d870eaa 0x21ac001885b107a 0x344644468b9b9a 0x11f424388531ba3))))) (q (q (q (q (w 0x17b452288271b36 0x1a2c001885b107a 0x3734435864b10e6 0x366c6ce88569b37) (w 0x21ac001885b107a 0x354441e4d9b9b9a 0xadc407800310b6 0x35463458d9b0c16)) (q (w 0x354442b85ed0c05 0x3622345c68b1b36 0xad4413868b08ba 0xc941918a009aa3) (w 0xc42d845d10ae 0x177c6154d898d16 0x1c2c656847d0c6a 0x354443985711b12))) (q (q (w 0xad44138dab10be 0x367423188530c0a 0x3734435845d10ae 0x20f4345800310b6) (w 0x29b426d8cb89857 0x1c743ab88bd14f2 0x35346c3885f0e22 0x216c1928c2b0a76)) (q (w 0x214c6e6886b0006 0x1a2c22e885708c6 0x15045894c2b907a 0x215c6ce8c2b101e) (w 0x216c6e6886b08ba 0x2c4e41e868b0006 0x1d546c385c5101d 0x17dc4ff871d1576)))) (q (q (q (w 0x117442b8d9d1626 0x20f419283230d16 0x3734435800310b6 0xff403e80a08007) (w 0x17de178896c8b8b 0x1a2e2e383cb0b7d 0x16fa41ec4af0861 0x115c4bc4b138b36)) (q (w 0xc437497981ae 0x30ae15786088007 0x10d2656c1750349 0x95c14f4cb981a2) (w 0x354612f829e9a9b 0x36162938d850a45 0xabc4374d878bca 0x18226cdc0031b13))) (q (q (w 0xc6cd886f0bde 0xc6668d749b3b 0x17a46708b6e9aeb 0xc2f787e5086a) (w 0x23ec66b4dab81a2 0x335e001870b1366 0x335c57fcaff0851 0x35d44398321064a)) (q (w 0x35d602880f699af 0x112c1e78dcd86c6 0x162c6714dd3889a 0xa7422482f7096a) (w 0x374c5b785e916ba 0x36ac4298cd710ae 0x17bc29d853f10d6 0xc19387e50646))))))) (q (q (q (q (q (q (w 0xc6c4886f1b3a 0x36761ec850099c7 0x2a3c42b4dab896a 0xc8c230845710b6) (w 0x193c4b64a8f864a 0x375e2f882a29bab 0x17bc68a8d711781 0x35ac4354d718006)) (q (w 0x216c42b88531ae2 0xabc232845d08c6 0x338e0018ce310de 0x31126b8c4630c0d) (w 0x1be2622c51108fa 0x209c3068dd984d2 0x156c0a28a990c6a 0x145423e80b510e6))) (q (q (w 0x308c2148d470a22 0xc841928d7110a6 0x308e00185ef064e 0xbdc37c82490539) (w 0x192c43988c70c1e 0x1c6452187991846 0x1c2c3a184bd13fe 0x17bc19383250646)) (q (w 0xc941918a010006 0x376e32586049847 0x35ac4358c2310dd 0xc6c48ce310be) (w 0x11cc2568d729ad7 0x112c22683cf0872 0x115c00185f10826 0x135a6eecd6b10ae)))) (q (q (q (w 0x35d46e54ddf88e6 0x115c209844d1bba 0x215c6cd80030be2 0x2d40774d759ad6) (w 0x378602b83629bbb 0x17a4225844d079e 0x17c414d8de3853a 0x21ca6f2c45d0006)) (q (w 0x150c4318ceb090e 0x27dc18f4863901e 0x218c0c681b519ea 0x117400185f10c12) (w 0x215c6718d9b10de 0x355454c49f79ad6 0xc0c681ad19ea 0x2ddc0c941ad88ba))) (q (q (w 0x379e108845d1aab 0x18244fb8827035a 0x379422e80030be2 0x215c6cd886f10a6) (w 0x175443541ad9ad6 0x182441388630a82 0x214c0d6829f04ae 0x338c6cd80030be2)) (q (w 0x35ac42b886f08ba 0x36bc41341ad9aea 0x1d243c48b8f05be 0x1944435860f182a) (w 0x17bc671885f0c0e 0x216c666887308ca 0x6b600182af035a 0x360c60a87c3101d))))) (q (q (q (q (w 0x15c6e545d590be 0x218e2f4829c8f87 0x21ba4fbc4a10861 0x35c14141ad835a) (w 0x338e06b80f2982b 0x3d6018803b01e9 0x17c4027805119d9 0x35d61c184d69ad7)) (q (w 0x36246c1c0d101e5 0x2bd2547ca8f0006 0x9da6e5c5ef055e 0xdcc54a805b13ea) (w 0x17543ba874d0dde 0x21bc2f7846315ea 0xc1908323029a 0x17566cd850b0c3e))) (q (q (w 0x37962f7854115e9 0x17544078de990de 0x366c547886b0006 0xf46f481708bab) (w 0x95c06b8c151572 0x6b400185d5104e 0x366c2858a8f10d6 0x2c1e2f88b068bab)) (q (w 0xb7c41389831311 0x175416a841f0006 0x14ec57a45d59b36 0x92413849898bde) (w 0x26244374d9b853a 0x21ac2ea885f0006 0x17560018d89151e 0x36641e784991ae5)))) (q (q (q (w 0x104c225844d0866 0x21cc00185f108ae 0x350438e49898baa 0xc9c192832313fe) (w 0x1f0c4c4432782ea 0xc9c42b8413089a 0x17bc2318ccd10b6 0x21bc15785d510e6)) (q (w 0x26e46bb43278006 0x21bc1578463064e 0xc9e2ea88730006 0x30ac29d8cd710d5) (w 0x214c0d680f5069a 0x119400185ef064e 0x1f0e5e085d590b6 0x21ac68a8c2310bd))) (q (q (w 0x214c6a38d5910e6 0x175400185ef064e 0x1c6438e89291576 0x2ddc5b745d58f86) (w 0x30ac29f8dd31372 0x215c22e80f5069a 0xc9c0d687e50baa 0x6b643780030bde)) (q (w 0xc9e0b180c30505 0x6b21a6c1f502dd 0xa020d6c0031b12 0xb7c18c45d5854a) (w 0x3c00c87048f87 0x46a4c4c87f002a 0x29450b4a8f80fa 0xa3c659829305f2)))))) (q (q (q (q (q (w 0x14ec22e8c2a9783 0x13745094c238be2 0xbfc30789d313ba 0x58c12c827e99af) (w 0xd540cd83729a83 0x11ac1be4d4797a2 0xc144b74d59873e 0x117c3014d738606)) (q (w 0x121c30788e09b13 0x374e01e816e91c3 0x37a6292852303e6 0x15c44b686350bbe) (w 0x183c6514deb8c96 0x28cc6334ca3890e 0x2e43354c6783ba 0x121c5524ded816e))) (q (q (w 0x37c616481dc9bdf 0x37ce31c863503f6 0x1894011866b1ab1 0x37d6137862704e2) (w 0x3ca3bbc77704e1 0x116c2244df788ce 0x279c3668bea9bf3 0x2faa6fdc7ff045e)) (q (w 0xd54117853715ee 0x4ec09b853b0ffe 0x25ee1aa897a9bfb 0x11943f84dff826e) (w 0x4e46d44dff9bfe 0xabc0794da9826a 0x112c20386f89c03 0x12d425e87ed0bda)))) (q (q (q (w 0x279c17f86cf1426 0x4e409b8e010fbe 0x292a701c60f0276 0x121c20487710df6) (w 0x118c3f687e9097a 0x4e43078e0308ba 0x1a044ac46fb8276 0x12f467487349497)) (q (w 0x29bc1bb4e038812 0x16c6c987d71862 0x108c09780ef0f3a 0x12f470184e309d2) (w 0x118c3f687e907d2 0x192c3ff860108ba 0x180605a86fb100e 0x19740cf805b01e1))) (q (q (w 0x1f7c11789e70da6 0x4dc15b82af0fae 0x67e07981350272 0x192c3ff8601016a) (w 0x180605a86fb100e 0x1194328819f0ffd 0x67e05a86010fe2 0x2cba300c6df062d)) (q (w 0xc243dd46fb8812 0x1e741748cc08f3b 0xaa412b81330ff2 0x2d5429b41339586) (w 0x1e762a0865685d3 0x4ec09b83550a6d 0x1fe617b8b308f77 0x14cc3aa87970c86))))) (q (q (q (q (w 0x2cbe09d81370b16 0x181c32887ff0c1e 0xaa42f7825708ca 0x2e9a5aac133100e) (w 0xcdc3f48c3188c6 0x1be428a84070662 0x4ec09a813911a2 0x33b46f38ac29c07)) (q (w 0x14dc3f6834f08ba 0x1fd470187510f76 0x2cbc3ff85410a76 0x17bc12b813b026e) (w 0x4cc403860f0552 0x1fa468687ec965f 0x2cbc3048af508ba 0x4cc40382a90bde))) (q (q (w 0x1452099cb550fe2 0x37c41f4b2f866e 0x4ec09a8b2e907f 0x4ce099880296ab) (w 0x34ea6f3cb550fe9 0x2e6421b4d3b8812 0x3816184829a9733 0x2faa703c64d0c39)) (q (w 0x4dc4f34e09845e 0x28d43dd4e0b8272 0xa0a706c139026e 0x299c2204e0f8bd2) (w 0x4cc70687de94cf 0x383430e87ec9c1b 0x1f5a708c803056a 0x192c3ff4e139c12)))) (q (q (q (w 0x1d54299858b1006 0x4e409b89e70da6 0x384409987df0276 0x4dc3258dfa9c23) (w 0x2bac2994dfb8272 0x385615a861c95d7 0xbfc70bc6d10c85 0x4e409b860f13ce)) (q (w 0x384440381330fbe 0x386e1d483489c33 0x195c29d8e030fe9 0xad42f686070c12) (w 0x136470888070c1e 0x1f7c4f386cf08ba 0x4ce09b81390266 0x25c4328858b0ffd))) (q (q (w 0xad470c81330fe2 0x25c625a8b428267 0x4ce0998e0d0fd9 0x380e57a85dd1829) (w 0x2e9609d81371749 0x383630784bd0c81 0x200a708c56b0c49 0x121c47c41338266)) (q (w 0x38761f584ea9c33 0x36a270fc06b01dd 0x388609987db131a 0x1fd4608855d0ffd) (w 0x1f6a711c53f0a82 0x71a712c1331b52 0x1eea0aec07102ba 0x1f7a713ce210ea2)))))))) (q (q (q (q (q (q (q (w 0x26d45aa4e29949e 0x14ec3fa8bd11c57 0x11943054e2d826e 0x17bc15686089c5f) (w 0x38ce54a826e9c63 0x160a4d7c2d5135d 0x3c271ac3af03fa 0x12f42714e3788ce)) (q (w 0x1be43a88ba49c73 0x2e9609d81390c1a 0x1ffa71dc30f04dd 0x1fd45cf8e3d9c12) (w 0xb5431c847d14f2 0x2634494865d04de 0x4e470586cf0da6 0x382e09987db026a))) (q (q (w 0x183437c86cf149d 0x1f6c09d8139026e 0x201c2048e0b0266 0x236c5274e0b9c4e) (w 0x1f5a704ce090d52 0x38fe40182b71c16 0x14fc3fa8e2b0f75 0x38ac6ff860a9c57)) (q (w 0x200c71f8e0b0fae 0xab471586049bff 0x17bc58c4e0b8bde 0x200c6ff87df1c57) (w 0x156c6fe8c109c7f 0x234413782d50c6e 0x2e945f586ab131a 0x38fc71687ff045e)))) (q (q (q (w 0x37fc3ef8e0b0fae 0x1f6c20481350272 0x389c40388030266 0x4e40cf8272974b) (w 0x37fe09987db026a 0x382e363865d17d5 0x37fc716cce90d81 0x19343f884bd0812)) (q (w 0x389c4038803174a 0x33361578ccc974b 0x9bc16a84af0c71 0x1f7c4f386cf131a) (w 0x4e409b85d70bde 0x1fa409987db026a 0x2c747138807174a 0x10da71fcba50fd2))) (q (q (w 0x12bc45f8e418bc2 0xcc42ad82d5016a 0x2c9e05a8b269c87 0x1b3a615c5ef1855) (w 0x24e609b89e71272 0x4cc3ed81350272 0x39146e587de9c8b 0x2e943f48e3f033e)) (q (w 0x391654a87589c7f 0x4d409c87bb04e6 0x181c0cf81330fb6 0x2e943f48463055e) (w 0x37f471f419f8bde 0x304472185148f77 0x2a54468827304de 0x1fd45e887590ea2))))) (q (q (q (q (w 0x4d409c81370a7e 0x1fa409987db0276 0x38fc7138807174a 0x34c471d8bea9823) (w 0x4e435986ad152a 0x1f7c09987db026a 0x34c660887d7033e 0x178431b82d513d5)) (q (w 0x1f5c6fd8139026e 0x201c0cf87df1822 0x1d34289855b1c4e 0x1f6c09a813b1a62) (w 0x2d449c49eb8266 0x145419889eb086a 0x4e42318d310e9a 0x2e943f4813b026a))) (q (q (w 0x4cc3ed819f0fbe 0x67c3dd87f4833f 0x2d020cfcc110fae 0xf2428247bb846a) (w 0x27ae30a86f89273 0x16c20cfc19f1005 0xb4a5d2c39f072e 0x2a5471242d384ba)) (q (w 0x121c30786270f1a 0x1f6c325880705be 0x15043f187f10266 0x1fb43d3819f0fda) (w 0x11743f64c11833e 0x14ec6f34d31833e 0x1b1c3a48d310c06 0x34c60cf87ed0bda)))) (q (q (q (w 0x1ab4518830f17d5 0x1fd45aa874d0d66 0x180c157853b0fbe 0x34c4137845d0c3a) (w 0x17b409a8139026e 0x30443eb819f0fda 0x35225aac1330fb6 0x1fc454a82df090e)) (q (w 0x192c3288dff100e 0x1fc609987db16aa 0x1e344ed847d1ba1 0x201c16f8da9152a) (w 0x1fb43f887e90c96 0x2d5609987db033e 0x68c28a83670a6d 0x1b1c4d9865d0e92))) (q (q (w 0x4ec09a81370d82 0x201c05a89868277 0x1fd409d8da904e6 0x4e45aa8a5f0a76) (w 0x104c09987db026a 0x1fb43f887e908aa 0xadc1684135833e 0x1fa409a87d70a82)) (q (w 0x4d60cf87ed0fe2 0x4e622a84131aed 0x201a09dc19f0fda 0x384a3f8c13b1c4a) (w 0x1fc436387491c46 0x4d43ff8e210d56 0x201a09dc13b100e 0x1fb42098e251aee)))))) (q (q (q (q (q (w 0x1f5c1178e0b033e 0x115409d8af5056e 0x1ffc0cf87ed0bda 0x4d471e413b826a) (w 0x38a23f8c6c70cba 0x4cc3ed81371c62 0x1fc43eb86c111b6 0x1fa429f8de68feb)) (q (w 0x11743fa413b8276 0x1f5c09d819f0fda 0x37fc36387490fe2 0x1f7c70487d68277) (w 0x1f6c09b82af0f4e 0x1ffc0cf87ed0266 0x1fb430e813b026a 0x1672099c13b033e))) (q (q (w 0x4d62df85c70796 0xd2209bc05b13e9 0x148c258813b807a 0x2e7c2ef863d0a4a) (w 0xf2e2528dba833f 0x200a3ebc3ab0695 0xebc6e041338266 0x1f7e1d18dc28fb7)) (q (w 0x34723f4c5ed1285 0xaac6f247ed8c96 0x1fd62a58d588fe3 0x380a193c2b1064d) (w 0xaac70f47ff856a 0x1d8624c87609007 0x33b2403c5a71851 0x4467a49438be2)))) (q (q (q (w 0x27d62a58bf0930f 0xc9a1dfc4c3077d 0x105c065432784b6 0x2d561cb8c548197) (w 0x334a5f5c53b1bd5 0xf741df4bf1897a 0x37b45f78424877f 0xf841ed805d10d2)) (q (w 0x4cc05c836d06e6 0x11fc242837c97df 0x30a62848a369823 0x36322fbc4a90bed) (w 0x18e431e8ab10bc2 0x315606e82f1095e 0x178421b803d195d 0xbc44c08ab10c7a))) (q (q (w 0x10a2676c4af01ba 0x38d40904cf59bb2 0x285a698c63d1a3b 0x81415d80a51866) (w 0xa4c0d0827304de 0x1acc3568a951462 0x285e099817d0496 0x285c0d081e304dd)) (q (w 0x5f412586ad152a 0x258e4b181a083c7 0x2ebc0be82070416 0x30cc0528666840f) (w 0x9cc28a8293004a 0x1aa44c688d111b6 0xa24001824b0d56 0x4cc0be814d0a12))))) (q (q (q (q (w 0x2a5449e81e28417 0x78e14480030496 0x78c3a683670a29 0x1aec10581a303c7) (w 0x81c284817d0a6e 0x2ebc2a6814d0496 0x15340f142078266 0x5f429b81a3175e)) (q (w 0xaec5b241e38a12 0x188c463864103d6 0x290c46e86bf0f32 0x38405388c90e32) (w 0x4cc20482890006 0x7ac15d8c6e8417 0x1e6460d8623118e 0x4cc38c8a4311ba))) (q (q (w 0x38c33388bd127b 0x285e09982890006 0x164435b80fb08e1 0xc14332875b0ad6) (w 0x231c32081eb0576 0x1e6434a8c1b0c46 0x290c502893d11ba 0x82c50b88c90e32)) (q (w 0xcdc20482890006 0x109c09983330672 0x33a43c0870b0c4e 0x33a4385420b8812) (w 0x82e204820b084a 0x1092238c15304e5 0x102419b893d9696 0x17bc1568604942f)))) (q (q (q (w 0x186424e89809697 0x306e2a08dda9303 0x67e3258571033d 0x1452637c70d17a1) (w 0x2aec3a48d599a8e 0x29e438587111366 0x25d26c6c5090812 0x33fc60a49758552)) (q (w 0x181c2ed85dd174e 0x33fe23182b501ae 0x148c29283a70275 0x30426d4c5710fda) (w 0x4cc53c84291bda 0x37062a08b4a9b77 0x370e13989550a29 0xd2a517ca2f0a65))) (q (q (w 0x14c26f2c03d0a3e 0x37ae2848de786aa 0x18f2627c8a3189d 0x3302177c57905de) (w 0x6340e14cc18562 0xd542214dfb80d6 0x2f4463f82929bfb 0x38412982929bff)) (q (w 0x122c54384249c07 0x2ea704c8dd1252 0x2ee099865b0d06 0x339a705c2b11bed) (w 0x30c0794ce781a6 0x38865108b8e9c27 0x388e12582df19ad 0x5400780190035))))))) (q (q (q (q (q (q (w 0x24e427f4e258f66 0x38407180ba9273 0x38a6254863a9c4f 0x38d61fc84a70a01) (w 0x16a42d781e513e9 0x246648c8b429c7b 0x189a2eac2570ba9 0x325c18b4e3f85c2)) (q (w 0x37c264bc2ff0496 0x46c08e821703f2 0x39a0fcc129024e 0x85e148828f0092) (w 0x19026f8c0510891 0x25ba721c6150982 0x391e09984c10986 0x39263c686e9062d))) (q (q (w 0x392e1fd83f5001d 0x3936274839709c9 0x393e2f6864b0c05 0x2d925b8c13316e1) (w 0x4cc6064b658266 0x1de60998778981b 0x196a54dc1331535 0x4cc003465b8266)) (q (w 0x197e099865e800f 0x19aa434c13310d1 0x4cc330466b8266 0x199e09986668cc3) (w 0x1af235dc1330d75 0x4cc35c46bd8266 0x199609986648d73 0x30fa0e6c1330399)))) (q (q (q (w 0x4cc4b74c3f8266 0x956099825492df 0xb9262fc13318bd 0x4cc61642e58266) (w 0x340e0998d02985b 0x35ca5e0c1331781 0x4cc3bb4d738266 0x37d60998df48eef)) (q (w 0x38c2099c1331bd9 0x17b46754ded8a7e 0x118c22b88909ca3 0x1ac0c681c49ca7) (w 0x395e22e88769cab 0x3966442864b1101 0x370272dc4631101 0x3344384e5d8c96))) (q (q (w 0x199c35d4e5f8182 0x395e7298e569cc3 0x398e444814d1029 0x1ee2732c0730379) (w 0x4cc1be4e6787d6 0x16762ce85c09cd3 0x772601c1751805 0x178c30d829f0312)) (q (w 0x199c3514e6b8bae 0x3da737c1571cdb 0x1a9c0c34e7180e6 0x39c43db41878d72) (w 0x39ce22c8cc48d4f 0x16ba4e2c3e91389 0x11fc64f4e7587d2 0x12f43234e77896e))))) (q (q (q (q (w 0x351458488709cf3 0x3c00a87329cf7 0xdf273ec8990032 0x12c1da8e7f8cd6) (w 0x138c012833d014a 0x109c212843f1192 0x1e644948a051262 0x12f420487930f2a)) (q (w 0xf6c1a8836c876b 0x3a0e2e885329d03 0x165c1828e171461 0x17c42254e178306) (w 0x3a1e0a682729d0b 0x6fa744c56712dd 0x482745c1c5005e 0x1442746c1fd03f6))) (q (q (w 0xa9c5dd4e8f96c2 0x3a4e6f880f09d23 0x3a5633a87290919 0x39ba74bc3630891) (w 0x39be13782710046 0x256274cc16b0a55 0xa9454649598cbe 0xa740c48a48951b)) (q (w 0x292615685ef0536 0x2ee606982a71771 0xeb61d683a509f9 0xd2274dc3331cfd) (w 0x17bc67540f581ea 0x68450e87949d3b 0x183c2c5817d0c86 0x28de2e88a36943b)))) (q (q (q (w 0x18da74fc4a90c79 0x1492750c5530ab2 0x154c1c285230276 0x14ac451413b8aae) (w 0x3a960a681a69d47 0x82e30784bd0415 0x3ca753cea11169 0x5f45184ea98182)) (q (w 0x3ab62048bf09d57 0x39fa757c58b1ce9 0x2392758c0e101c6 0x3ad647d8eb38c1e) (w 0x14e275bc58b138d 0x3da75cc5af06d2 0x16c29288b10bfa 0x154c0d081a5028a))) (q (q (w 0x25ba75dc81d0aae 0x17446f34ebd8aca 0x3b0606782829d7f 0x81a761c34f16f9) (w 0x3aac137830303d6 0x26cc46d898d0496 0x1aac46885130d52 0x212a762c509029a)) (q (w 0xcdc6c64ec78536 0x3b2e76281a09d93 0x69a766c35506d9 0x22fc45a49f193e2) (w 0x3b460a285249d9f 0x3b4e2a985590c69 0x374e2928dd30a45 0x3b562ab855303aa)))))) (q (q (q (q (q (w 0x3ba76bc4110df1 0x3842204ed9819a 0x3b7602a812c9db7 0x16f276fc0530259) (w 0x3b8644c865107fe 0x3a8a771c0550599 0x3a8e2a98331066e 0x3b9625e8d4b0889)) (q (w 0x3c406680c10655 0x3ba657980b29dcf 0x3a9e16a82df1d4d 0x223420984570895) (w 0x1492775c4b5097a 0x76c0ec88a3129e 0x112a4a7c5570aa6 0x17246f34eed9372))) (q (q (w 0xa6a777c58b11ca 0x3bce17b8ef18556 0x156416a82df1d9d 0x10f414a4ecf8aa6) (w 0x79c0f585129deb 0x3be6091811c9def 0x22c26a6c5ef1a99 0x192c2014efb88ca)) (q (w 0x19e445688b50482 0x2234204835517e2 0xe2c1c2855508ba 0xbfc201c8990aa6) (w 0xb7435e4efd90fe 0x3bcc2014eff85ae 0x22c443f8efd1096 0x233c45e44039df6)))) (q (q (q (w 0x100a77dc8d511f6 0xc5a201c8b108c6 0x3b4c45a4efd926e 0x35c0db80f89e03) (w 0x37d2781c2b70ffe 0x152430789530986 0x39e26fac24b10ca 0x193445688990b16)) (q (w 0x23746fa88b50c96 0x38407188fb131a 0xc5c64b86df0dc2 0xbfc78188351d9e) (w 0xb44718888d1096 0x325e15b860b0436 0x7543258e71048d 0x22c415b860b03b2))) (q (q (w 0x4cc3fa4df58806 0x18944ed81850b2a 0x28c4321895104e2 0x236c47d898d11ba) (w 0x92c18b86df0dc2 0x3c0e16f860f05fe 0x86c4328df5116a 0x38c44258c9710fe)) (q (w 0x3e264bc8b10806 0x20d476081b7019e 0xadc30485dd192e 0x212a0dbc8b10806) (w 0x3b2a201c2ff1c62 0x223264bc17d029a 0x19442f6889912f6 0x25ee15a860b0c12))))) (q (q (q (q (w 0x86c4518c97106a 0x5f40ec81d5048a 0x25ec76a4df5903a 0x91440e817d1bea) (w 0x212a4bdc1d903aa 0x18244bd8df5855e 0x6dc4bd884b0bde 0x16f423e8db492f7)) (q (w 0x22d439a864b1da6 0xd5445e867911aa 0x21fc44684bd0812 0x154c2aa846308ba) (w 0x6dc122897b1b6b 0x155477081d903aa 0x6dc12282430aa6 0x4920dbc1d903aa))) (q (q (w 0xcdc614497b8226 0x6de0db88b09d97 0x3c025b3c35516cd 0x1b72770c47d090e) (w 0x3046c94f018182 0x3c1e35086b89e0b 0x3c2630884830c45 0x26cc161c2c3051d)) (q (w 0x1c5c7654f0b8d66 0x35342048835087e 0x22341aa8b4910fe 0x325c15a88348e2f) (w 0x228c40e8df50436 0x7640ea82450a76 0x2cfc6c64df5836e 0x2d2425a887f066e)))) (q (q (q (w 0x1c5e21d85ef0e2e 0x323402d846501ed 0x86c6fa87171096 0x228c2dd85b9103a) (w 0x75412283550a76 0x1e6a2ddc1b703b2 0x21fc4678ecf1c66 0x1c5e25e894713fe)) (q (w 0xc5c7658ecf10fd 0x1c8438c86e911a2 0x95c41a814d0e2e 0xa6c14f82f70492) (w 0xd5413d884b0436 0x212c2f7853b1146 0xd542dd889904f6 0x6dc0ec81d5048a))) (q (q (w 0x9ec42582af103a 0x20741aa85bb1132 0x16e4157861c8b77 0x6dc0ec81d5048a) (w 0x20d238bc5bb111a 0x1c5c4258c971c2a 0x228c2dc881d0436 0x7640ea82450a76)) (q (w 0x16ee2dd888d036e 0x13742e58a7910fd 0x23ec18d88e51dd6 0x1d943b186e91252) (w 0x226473a89c50ede 0x86c75b88b51ce6 0x162c29f88a30376 0x6dc2dd8541115a)))))))))) (q (q (q (q (q (w 0xbfc76347178bda 0x6ec38b8b3f85ee 0x29e20ddc1b70b76 0x1c5e250887f0812) (w 0x22d43268ed308fa 0x39d42d588990aba 0x1d444d989290ec6 0x228c284821b1bce)) (q (w 0x1504456858b0a7e 0x11220dbc1b70b76 0x6ec44645bb88ba 0x336407841b7836e) (w 0x6dc45841bb889a 0x336654d81a0836f 0x3bd26fac0b712b1 0x6c40c94e338d66))) (q (q (w 0x15c2264e73809e 0x23544d98b669d8f 0x6cc0d4852496cf 0x3b3e0db85570aa6) (w 0x257a769c58f12dd 0x6dc0d781d91ce6 0x118c22e8cc89dd7 0x441318b770bea)) (q (w 0x7642ac8289032a 0x22c42ab838f03b6 0x332677581b7035e 0x9045368a9f1159) (w 0xd545e887b30eae 0x2264451812f066e 0x21fc0ba84651d9e 0x332442585ef15ea)))) (q (q (q (w 0x22c40db81b3035e 0x764739888d01ee 0x3da54fc1b7035e 0x7647398a9f08ba) (w 0x2a7e0db81af1162 0x6dc0d9845d1c61 0x39ce4588cc91096 0x145477ac26b0639)) (q (w 0x1ba449488d10852 0x2f4428487590ea2 0x102476788a3066e 0x21fc54f8e73111a) (w 0x332442585ef15ea 0x6cc45881750436 0x3bac41a81b7035e 0xd547518a26953f))) (q (q (w 0x21fc4468ee10812 0x1194231845d1132 0x6cc4588a9f0c16 0x6a60db81a9035e) (w 0x228c7658ab7148d 0x6dc0ba821b0a76 0x754122881d1162 0x33da0d7c1a903b2)) (q (w 0x90c32888991b6a 0x75412282af0326 0x6dc0ec81a90322 0x6bc15786051162) (w 0x7640d481910bde 0x10720d7c8b1036e 0x156412b85eb1c2a 0x20d40c885ef0aae))))) (q (q (q (w 0x64c00888b1035e 0xe3c0db81d90352 0x16e457741b3883e 0x95c2f5841d0366) (w 0x107c0d788350552 0x9142ab838f0ab2 0x17bc0c9801103aa 0x6dc0ec81a90322)) (q (w 0x16e46e541af9162 0x6440ea82451162 0x21fc0db81d90352 0xabc6b841b3835e) (w 0x17bc0d7887f0366 0x6dc0ec81a90322 0x154c29241919162 0x2bdc5df41a98aae))) (q (q (w 0x3aac41a41af948e 0x6ce15b82b5103a 0x207446d822f0c01 0xbfc16a82b70366) (w 0x16fc45688b51d42 0x212c2a985550322 0x5140d441b3855e 0x5f45ba8a1d1146)) (w 0xbfc15b881d045e 0x6442df88ad0366 0xabc42585530aaa 0x353)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1491011),(2,1855529781224308756),(3,1805979735667294212),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,657604719426961424),(20,130868728892618215167950853),(74,8191282197671789592710),(78,8892267488468435869836),(85,155037179535383),(86,124824616366432827151122451),(88,9445746397715736682641),(93,2435204416456364179460),(101,1026939476591943827),(122,972894081436393656),(126,1139540462862303411),(136,9076798001593970188423),(153,15089819494550180372486),(154,9445818463007429492910),(155,118759604002825),(156,139104932782293),(157,129208187396308),(170,10773132750418941878276),(171,10773348923201055662084),(172,10773348927599370608644),(174,8560118009301302583429),(179,101167217877125),(183,810742502202318980),(184,1026915284316102788),(185,1026919682631049348),(195,262460819745340580137078677510),(200,1925297),(201,95668787273862),(202,100067236438150),(207,76473745654669071571648700),(212,1153058409576988857),(214,67),(215,4058738588918745473062),(221,9076770979996205957268),(230,1769972931565568044),(241,108209781782894749682049060),(252,70730351792705522896158868),(255,76473450268042321884119185),(259,108202587359051218980012073),(261,4612122918174616887351),(267,93702007797182400056147986),(268,131401304367238),(298,262462330902642123870004674578),(305,837769598330101906),(310,11363464595622852853780),(317,436896997308817449),(331,26297162157932335384018966),(333,104465954168998),(336,2892073),(353,13209264911147591983142),(355,126035017979635242799349786),(358,999899184512622734),(359,138555311210687),(360,1121523864994226360),(361,9224227824150620070047),(370,37480611392548597437677612),(372,3615953696699328020502),(374,1031425482020004013),(375,9445872508950931742893),(378,1135011022027194523),(390,74357571811289139212730516),(399,80273342496835),(403,125906229469331),(404,887298196832829572),(405,896305396087570564),(406,950348591616016516),(407,124804368744580),(420,116561924366468),(421,125358017388676),(422,810740302977540228),(433,13826056326),(440,2695489),(446,15053020595190753755202),(448,923326993851793540),(451,932334193106534532),(454,986377388634980484),(456,119860593524899),(470,1067476821644869837),(474,7768425352015874300990411751727170),(479,227056735150159),(481,1153060609606778941),(482,188573626941510),(485,9445872500154570481852),(495,123314603042287727034376258),(512,72543814246061062355009672),(513,9187537022177634492479),(548,122060287959238),(551,3121521),(567,1531276106215890964),(568,11363649242107861958661),(572,238047958810662),(573,9224385468831423414426),(693,13429734148748914294828),(694,13429788193594314162220),(695,13429788191944442740780),(705,1080994217999302828),(706,1135039063399170220),(707,5192920853161189796119410466226348),(718,72846488539933675269521582),(722,1139548161390158005),(726,15680241429891399680048),(731,5213203265182545509298726564601992),(733,136904097587398),(738,1085480221950484616),(746,846777347407683732),(763,9445872508951536083125),(768,226503556562992),(782,140754200223928),(788,1711436585126035516),(789,37783433323425291303231529),(790,37782916774054983438467132),(813,1751936540138848260),(814,3481897),(815,1769950938648330244),(816,1787965337157812228),(817,1896066026362781716),(818,1751958533056086060),(819,1823994134176776196),(820,3318039),(821,1842008532686258180),(822,29319845709414273399291921),(823,15385147558008749203476),(824,188574432215095),(825,11400650838089163833364),(826,14352044320389790793794),(827,1445717610041311280),(828,563003285574426694),(831,3318029),(832,14499618272979467206722),(834,3252501),(835,3350805),(837,9445818463007429746864),(839,1153060608666992819),(840,3350807),(841,3186971),(842,3318043),(843,3350811),(846,3318049),(848,3252517),(850,3350821),(851,1117011467193098256),(854,3547433),(855,188574432346206),(857,3547447),(858,14794766178158820032578),(859,14942340130748496445506),(860,1783483730447679532),(861,1819512527466643500),(862,1842030525603495980),(863,126035018123768025208995866),(865,1544788004810915872),(866,4612100396326377136148),(869,14056905428455328612372),(870,2548009),(872,3137847),(875,1950092727203282982),(876,129661795582611912733114394),(877,1441214007192395808),(878,129202415255684),(884,3547457),(885,3318109),(888,3023177),(889,1481734860644696132),(890,2941257),(892,1878068121400131634),(893,454911396824776726),(894,14610298737421724516418),(895,80273342496875),(896,756685010740740136),(897,1026900988382969956),(898,954843394345042004),(899,12433582936723997425730),(902,2941269),(903,3579082729299831734292),(905,3984951634066867372068),(907,841875699943132358289165877335),(909,1855536379099578400),(911,309521885785468468857410125844),(913,1134987379439861884),(914,1080944183911415920),(915,963850593599782998),(918,819735405523927094),(921,1008886589873487968),(926,1932097572764778528),(927,810728206269186100),(930,15385071001765033975876),(931,3449189),(932,3481957),(935,3726634162790852771848),(937,3449191),(938,3481959),(944,9445872508950864920789),(948,3481969),(949,14497022085),(952,1860053722890649650),(953,107605761626495690282967060),(954,15385039458423552778281),(955,51177427936563469212387987540404125700),(956,51177427936563469212387987541813526534),(957,68916741540235554669789332),(958,136354073264332),(959,4612194980714644938793),(961,29319919505397767626555414),(962,1544768760739938326),(967,3137877),(968,1724912745834758166),(974,9482761497897642754217),(975,77380587633869427754893516),(979,140754200223913),(980,633901773527669425848832401556),(989,7674633757517367353480),(993,1441220604396478496),(1003,125357547167876),(1005,138554573168781),(1007,9445872495206566863053),(1009,1121528813937500375),(1011,1080968925809049744),(1012,1121520016703504543),(1014,9335174030110769250488),(1016,1121528812662087849),(1018,15053034108739421585474),(1020,136901480038463),(1022,1026919682966593668),(1023,1121523864859746468),(1025,100616656552071),(1027,37480722203630075017445425),(1032,1657393389933207569),(1044,131953475838004),(1054,1139529467276443844),(1055,7859141737249454235781),(1066,3468379745758382317590),(1068,860283745827127432),(1070,15385134050509878386741),(1072,8412706192894945697940),(1073,1108001519562064055),(1075,68916889132204192324452500),(1076,262468981064678267941168398340),(1078,1477242806694608904),(1080,136349240836228),(1082,3579082725450399875080),(1118,188022797295698),(1119,1139548160517644476),(1120,1139548160517644349),(1121,1107989974287311029),(1122,846777897163497605),(1123,210015110283326),(1124,1540282755446382614),(1125,95118830026900),(1126,114860497212369227316109380),(1127,210013029818430),(1128,3416421),(1129,34156213174253781957345348),(1130,3383639),(1131,2810185),(1132,423386198292217864),(1133,3383607),(1134,3416445),(1135,37783433305411993916112928),(1136,4612172460519766794272),(1137,3456759802112509794809503356636015011421011972),(1138,210014909112382),(1139,1032498819066746063026261762116),(1140,8117549264022321381516),(1141,1544786353395785750),(1142,136348636864561),(1143,1013432525396541492),(1144,1540282755446104086),(1145,1130524467246309524),(1146,77380587570808037050065044),(1147,105015374364819),(1148,1531274456680013844),(1149,3383679),(1150,3137917),(1151,563012083076792400),(1152,14094924821460144406590),(1153,8744567407048492089396),(1154,8744711522236567945300),(1155,1153060609405583580),(1156,196819964174406),(1157,990910679573217461),(1158,102767107193236858792738836),(1159,2810197),(1160,209460992016416),(1161,12950091770787864870978),(1162,8892267487367984693388),(1163,3137889),(1164,4501514514075646296096),(1165,1544781406935744532),(1166,12415565864),(1167,549490835746947104),(1168,37783433282875301464260644),(1169,2941271),(1170,2548021),(1171,107606942186586264648056868),(1172,3416405),(1173,2892117),(1174,9335137996365948010692),(1175,29319919527919614859722784),(1176,3514721),(1177,2892097),(1178,1445708813008764960),(1179,2629941),(1180,1153045214430691535),(1181,210015110414430),(1182,3394583760616229994504),(1183,3449173),(1184,25692699239112873404039188),(1185,7969961822626411634854),(1186,14497259656),(1187,1540284404713824326),(1188,29319845709414273399390228),(1189,210015110414398),(1190,228702445502496),(1191,1058473467928977508),(1192,210014908956727),(1193,210015110283319),(1194,2924853),(1195,563012079989424160),(1196,2435213424755130548228),(1197,2629943),(1198,1112492474403037332),(1199,12349513864),(1200,9335178522163913654413),(1201,18740379571081232657989668),(1202,210014103650355),(1203,3137905),(1204,3023207),(1205,136349441753140),(1206,9445872508951536042172),(1207,262470492037476332793191841836),(1208,210021687181425),(1209,9076626847213796270215),(1210,1153058408301519029),(1211,103366442524819),(1212,120960709206197),(1213,855787843720691853),(1214,855785096552456327),(1215,633901773785977887723682726069),(1216,140754468692149),(1217,9999908916),(1218,210014304976958),(1219,136903694934163),(1220,981901280825409620),(1221,1053947328648847525),(1222,3416373),(1223,12416524342),(1224,1153060609002676412),(1225,2793781),(1226,25692699239113973116993556),(1227,1477224662806372369),(1228,2924885),(1229,30528992889958886600376340),(1230,1139511873076895892),(1231,855785096552505513),(1232,3137857),(1233,495447640218402848),(1234,3514709),(1235,1391659019605147668),(1236,9445854497302006636713),(1237,1108004270018969779),(1238,1044936279962443912),(1239,1153060607592603709),(1240,1013428677844189343),(1241,3383655),(1242,2941285),(1243,210013231210558),(1244,116010826260646),(1245,210013029646387),(1246,1013432526134640680),(1247,77380587521269540660576461),(1248,1107986675685179443),(1249,15384967400829514850324),(1250,4169459609949992108080),(1251,4612194985665198800944),(1252,1153060609606820021),(1253,77380587593332631719485609),(1254,14094852755069543628822),(1255,968375087236792486),(1256,118209849352246),(1257,270246217567748128),(1258,3121509),(1259,563000534983172128),(1260,270246217769025556),(1261,208915598639164),(1262,4612100382582146220070),(1263,1121512867863625780),(1264,136901613240372),(1265,1121512867863625782),(1266,210021687181367),(1267,170427993702438),(1268,163281168121894),(1269,1878054926790836274),(1270,226503556562976),(1271,563000535117430816),(1272,1391638675888308232),(1273,34155880916661281571020838),(1274,307042076661112988414421516332),(1275,9335065929974743187652),(1276,2287612460464636952584),(1277,107606942218116409841975316),(1278,1008928926440472731),(1279,1540284404713799750),(1280,1860039978257104966),(1281,1387154318989631508),(1282,3449175),(1283,3137879),(1284,1724930340168548422),(1285,3449161),(1286,3579091732649654616072),(1287,3579082725450534092808),(1288,3579091732649788833800),(1289,4501428926438655279142),(1290,1153058408234655928),(1291,3726656681889508229128),(1292,71637414930176079903924360),(1293,37783433305410893599178784),(1294,37783101106371236756529188),(1295,1387141674270367780),(1296,1603349094557589540),(1297,828762948898160788),(1298,563000536660877332),(1300,2793801),(1301,139102919516319),(1302,76473118411324070242320516),(1303,13209264933137824538662),(1304,1396149973036736550),(1305,1139539361270186146),(1306,197366028582950),(1307,13134536681430517702697),(1308,4501442454832206561312),(1309,2695479),(1310,609137228278080628430688477332),(1311,1932097572764876880),(1312,3121495),(1313,3514711),(1314,1121531562716496053),(1315,10920927384338698674214),(1316,75264266203021708254060706),(1317,2150158270771006118239627001348102),(1318,155035032051733),(1319,170427993727014),(1320,1121531561575596230),(1321,194067963543584),(1322,8855464076159572877366),(1323,1540282755446382662),(1324,2287666510258040504352),(1325,2287666510258040471572),(1326,5192920853161189796119410466488524),(1327,1153058409375523029),(1328,4612235516959716245536),(1329,1333127614860410888),(1330,4169401048307872350216),(1331,28412966863738020437475350),(1332,1711436586065731629),(1333,14020088513050473570349),(1334,3514697),(1335,2695465),(1336,563012080325025845),(1337,1657386792527863856),(1338,12987016787982039646225),(1339,1531279404817883156),(1340,1531279404817883218),(1341,3121493),(1342,9445818464107210014801),(1343,122058542899359),(1344,117658348167263),(1345,1026919676791791668),(1346,1026920776303419446),(1347,14020088513049064480837),(1348,3579082725450534387744),(1349,1531305793096949828),(1350,846777347407683748),(1351,990904628299333777),(1352,1477242806694625288),(1353,990895284665180300),(1354,3547445),(1355,508954592353239062),(1356,1121496924677243028),(1357,262463237744544753136515039236),(1358,633901773084911518939671339176),(1360,114861087508179586625601596),(1361,1053946228801650850),(1362,15385147558010427047996),(1363,3023201),(1364,34156139337732942207516704),(1365,34155881083315910609518624),(1366,1477236208819634246),(1367,1130506872711053460),(1368,77380587498732848476881044),(1369,2924873),(1370,10920981453922841731110),(1372,828761849185280148),(1373,3481929),(1374,3136315826187538694152),(1375,136904097587413),(1376,990895282047819909),(1377,136901949841589),(1378,9335097462319832473764),(1379,12544222866021097775172),(1380,1589824000614875206),(1381,26297162157928486757777430),(1382,176480005619772),(1383,3579082729299630407712),(1384,972894631594008597),(1385,10920927384338228887560),(1386,990895282786042003),(1387,1711436584052031539),(1388,15790975927630359339028),(1389,8449599696438547349637),(1390,963862685744357416),(1391,12138412493203059294216),(1392,4612122917624860950560),(1393,945853788954198163),(1394,117110270582931),(1395,1387176309222187028),(1396,1445708812874547232),(1397,495449841389256742),(1398,1107986675685277735),(1399,1121531562716487864),(1400,936828446616682629),(1401,105015038664851),(1402,1121531562716471480),(1403,2941225),(1404,990912327162519700),(1405,104464276152462),(1406,1153058409375531177),(1407,12544758848802781806660),(1408,1531305793096949842),(1409,14020088513050473963612),(1410,1121531562716471465),(1411,999917878962200759),(1412,118759605215367),(1413,114358941237381),(1414,122056462196878),(1415,1441184868859117585),(1416,15790975944126590918748),(1417,77380144848956864486310063),(1418,563012083076808752),(1419,4501514520122959978537),(1420,1153058410315186359),(1421,1720443783642538039),(1422,1153058410315186389),(1423,197370592026662),(1424,2287643989510319243286),(1425,1121531562716569781),(1426,163282174902280),(1427,990910679572062229),(1428,8302025743849005637831),(1429,37782916814591228576940092),(1430,972895731307806868),(1431,1603336999258464292),(1432,136901949841586),(1433,1612350795784052777),(1434,1130538760897487046),(1435,37783433282889047305846804),(1436,118211795779765),(1437,1860047125082587158),(1438,633901773859715317825550090421),(1439,129204965654591),(1440,7674638264415529607304),(1441,210014909112414),(1442,3137893),(1443,3137895),(1444,9445854497301537136824),(1445,1153058409375260841),(1446,1607853794636169276),(1447,1108004270018969747),(1448,180876240011302),(1449,1062975421308764229),(1450,1878056575655616589),(1451,508954592151912470),(1452,441391250952994824),(1453,9445746394417134698655),(1454,9076694401758298259591),(1455,846777897162416149),(1456,196267523735560),(1457,990895283725705364),(1458,4095582550115855319084),(1459,227055460081702),(1460,188570942341128),(1461,508966136084504593),(1462,4169459615997574381606),(1463,7785354762053456511110),(1464,2535581006945081567480293695553577),(1465,1855545176266244144),(1466,563012082606669862),(1467,118759605198983),(1468,972878686729945221),(1469,1607847196761096240),(1470,196820165500998),(1471,202317723697200),(1472,196820836663366),(1473,309521885785527021148983107625),(1474,1535786853340037188),(1475,7221171720671603680784827072421956),(1476,1153045214161264721),(1477,9445818456959042117839),(1478,1153045214162190541),(1479,14020088513050473963580),(1480,210013365452862),(1481,103366442524836),(1482,1130506872912519316),(1483,6896653167013176954001666823831620),(1484,881479806750528373025441333284),(1485,1108004270019068111),(1486,163284859273254),(1487,9445872513900143747260),(1488,131955623321684),(1489,131955757547591),(1490,1657386791521067056),(1491,972894631594852533),(1492,4612194984565083340848),(1493,1022420481855627428),(1494,1022418282630906004),(1495,1612349146516611113),(1496,9445800442560801079501),(1497,4612194984565083078673),(1498,3210102798083458121750),(1499,999903582626242705),(1500,1031424932129947781),(1501,1107986675685302447),(1502,508954589870039048),(1503,196819964174374),(1504,51509734935508186912649946079026003972),(1505,101167352037439),(1506,101167351193639),(1507,131951059410985),(1508,999900284628361375),(1509,202317723689008),(1510,8892344050210917417096),(1511,990895283188695173),(1512,196819360079910),(1513,1139540462862303355),(1514,136349105922089),(1515,180325745983496),(1516,8855464055267173736489),(1517,9335065929974743187604),(1518,1153045214430691423),(1519,7969952822021810364549),(1520,8560320698772593418404),(1521,1130533264211607716),(1522,77380587570812985120686244),(1523,1135032458745126981),(1524,125355601207437),(1525,76473745654667421699965096),(1526,118209647992979),(1527,462838519510479095907933468170666729873429),(1528,508960090045956158),(1529,4612122919274463871008),(1530,436899197338763296),(1531,1396149973036482579),(1532,1531277205727518788),(1533,1585320401255964704),(1534,1080994217999442092),(1535,1153060607593251003),(1536,307041169708493863709275947074),(1537,196823789477989),(1538,1612342547366469673),(1539,8117540287063797440645),(1540,1117015317564457119),(1541,1396183508611162150),(1542,4259921469269469317458582917785848017274126380),(1543,6494033124102203572359),(1544,123314344747336099095494722),(1545,1603350194404761668),(1546,959367887847833764),(1547,1711436585461653564),(1548,8412706206641659805877),(1549,9335174032860353331369),(1550,972895730905170079),(1551,208915598639163),(1552,210014908588079),(1553,1121528813736091831),(1554,210013029539887),(1555,307042983687519092713074475052),(1556,1603336997244936233),(1557,136904768684215),(1558,307042983687456031321362907180),(1559,195720251220004),(1560,1121513419298078901),(1561,196819158228999),(1562,13209454077727453339680),(1563,195720318328900),(1564,1603336998922854436),(1565,25636462686),(1566,210013029646395),(1567,7748142940296344128765738736795692),(1568,13134536697925876686916),(1569,196819359555591),(1570,881490688558824548731148017732),(1571,14094897793815267631136),(1572,1477234009393643528),(1573,544758000333941088814342766726),(1574,10920657160112907026437),(1575,1026940575633997924),(1576,990909030104334517),(1577,118761684983879),(1578,1153060608197435573),(1579,195720251220036),(1580,210014103388219),(1581,8892262985418564313228),(1582,2271899778577775274351287710793772),(1583,1819512527466668073),(1584,981902380337037398),(1585,1531274456948449348),(1586,139104865722574),(1587,76473266007791356970631330),(1588,1616818657256849416),(1589,3726548577903312142344),(1590,1139548711078707404),(1591,187473511243814),(1592,936845489248256133),(1593,8412688192243149996164),(1594,8892262976071775912072),(1595,9445872508951535780027),(1596,4612122919274463854624),(1597,8634103167071704154309),(1598,579424855201029313284707827860),(1599,2941239),(1600,1616826354777866278),(1601,14942340134597927993410),(1602,14610298741271156064322),(1603,423372453793161254),(1604,1121517267924459668),(1605,170981440864318),(1606,3726557585103036686344),(1607,12987070831177568526368),(1608,3579091726050168807432),(1609,9297978721614351212598),(1610,1032497610029993782375696998468),(1611,454893802491346985),(1612,1589821251701473300),(1613,1589797059492626440),(1614,7933050312383834423430),(1615,29319919527918515347783700),(1616,8620910554218655667772403894468649),(1617,4612181467719021535264),(1618,990904630581035153),(1619,70730019589193056174588066),(1620,194072191680574),(1621,1603350193599430733),(1622,1333157302144147464),(1623,130307430326404),(1624,1607835650211070020),(1625,170427993702447),(1626,1396146124410241031),(1627,196819158704207),(1628,118761551708356),(1629,1711436586065690677),(1630,1585320401456857105),(1631,104465954168871),(1632,103366241173673),(1633,1724945734069534770),(1634,9335174032859279851704),(1635,9335178533710866424028),(1637,7969822194544147578920),(1638,139104932864183),(1639,9335065929974743072916),(1640,9445872513900143747292),(1641,508958440778514494),(1642,1914091971422060592),(1643,4612122900580283072550),(1644,49183585942885490755646020050852397060),(1645,1108009217821393055),(1646,3579091736498750619656),(1647,29319919527919614859411478),(1648,74356907728502485467431047),(1649,118761551495349),(1650,37782510954696409440813088),(1651,972878686729674885),(1652,227055460081746),(1653,9335174032860353593528),(1654,1153060608130326709),(1655,14966907014),(1656,9076770979996205899910),(1657,1108004270019068038),(1658,8458606640825314068308624958464037),(1659,118759605018759),(1660,6678478041342865866792),(1661,34156213124709237045723168),(1662,4169401060405117583392),(1663,9445854490153905987752),(1664,68915560935102388437680260),(1665,562165247648998981496703378317034425663532),(1666,125736181203043051744395304),(1667,92368977051688),(1668,1121496924476006559),(1669,3726665691837676298322),(1670,68725987008597),(1671,9445854497302611009720),(1672,12349218949),(1673,1108004270019092678),(1674,9335174032860353700024),(1675,9445818464107209556049),(1676,307042983687519092713074475045),(1677,4058725100662469214230),(1678,8855504633851362640020),(1679,1724940787072729168),(1680,549501284194697296),(1681,454910297111822356),(1682,1013430876867567764),(1683,197370525368382),(1684,32644723813297375276466196),(1685,6973648462321869226120),(1686,195720318328868),(1687,4612122917624860639254),(1688,77380587588826833874288788),(1689,1387141674270367764),(1690,170427993702422),(1691,8302007727800557535380),(1692,563012082606710825),(1693,15385147561309096288306),(1694,233650919079944),(1695,990910679573217413),(1696,8449455565305607004329),(1697,170980635361318),(1698,118759605215365),(1699,108210962374533060286029861),(1700,237502900961340),(1701,1544788004340949014),(1702,1121497474567413926),(1703,1153058408905818332),(1704,1107986675685179539),(1705,25692699239116721896177684),(1706,972878686260101287),(1707,1013430876733325493),(1708,886472674627797008622060863529),(1709,9335137996365948010660),(1710,1013423728363954335),(1711,1031427680908943508),(1712,1121499673456427156),(1713,8892118853186917335176),(1714,1013431976714764369),(1715,66498963782545536936198277),(1716,180329101443140),(1717,7969961814929762754695),(1718,2287666511357552099350),(1719,99141362954797308329902148),(1720,1153058410315030712),(1721,262470492037476332793527459884),(1722,1008928925903593630),(1723,139102718173394),(1724,999914030134444191),(1725,1860055372158091314),(1726,1657386792661942313),(1727,1441185968370745361),(1728,3579082718850914066440),(1729,14497259704),(1730,70126147164355531113824388),(1731,70126147096801536703266948),(1732,9445854497302006997205),(1733,1724938037689598020),(1734,3726656681889508130857),(1735,1950091627557437460),(1736,1400686560898859058),(1737,101166412365969),(1738,120960776110213),(1739,9335174021313602404500),(1740,972894631594926228),(1741,762645420148292059982511644692),(1742,1153045214564941905),(1743,16980304085),(1744,118761551708365),(1745,999917878962151559),(1746,1387190602873348146),(1747,170427993726998),(1748,626472924403049034315885871288),(1749,1153045214429700177),(1750,1121531562716496041),(1751,14497022133),(1752,71335183677961894706487477),(1753,42540427931310390674857142852433633428),(1755,77380144853461015077814488),(1756,138003609223383),(1757,462801633332184016474644802299873380966406),(1758,990910679572709523),(1759,1108007568822436055),(1760,1153058409979240617),(1761,30528992813381748808515604),(1762,1013431976446263501),(1763,202317723713553),(1764,16711876789),(1765,136904768659639),(1766,118761081856184),(1767,4058720597062372016160),(1768,136903963369685),(1769,71335183677961894102401192),(1770,9335137994716412084412),(1771,968378385771675814),(1772,126035018141776923609833493),(1773,9335174032860353724600),(1774,12349145109),(1775,1008928926910234782),(1776,13826056359),(1777,74356907868117922609553575),(1778,128106796458149),(1779,196819964149847),(1780,71335183677961894706446504),(1781,196819964174423),(1782,1121522215793647785),(1783,15385147560759206117436),(1784,999917878961578119),(1785,633901773896631326170330546338),(1786,210469755947025351500909035524),(1787,9150593984538441351316),(1788,123709958054086),(1789,8560118013149324804231),(1790,188022327492630),(1791,3726634146296836177942),(1792,136903694672020),(1793,1396163716931960851),(1794,828762948495523999),(1795,1139547610023649464),(1796,15385147574503101579341),(1797,74961665921338911348826260),(1798,1720443784515035223),(1799,950360688592978068),(1800,7708216907519667890909367838933036),(1801,118759605313683),(1802,140754200223925),(1803,67073900716079),(1804,12544348973408069525524),(1805,130306356584580),(1806,1585320401322639377),(1807,101166412365959),(1808,940942028867029695485570416676),(1809,563003283426680870),(1810,981897982155816976),(1811,26296571794562482562048004),(1812,1139548160517742780),(1813,140754200363191),(1814,169880855437394),(1815,1153058409375604920),(1816,1121523865061089449),(1817,130869725246509817381969958),(1818,1153054010859307213),(1819,9150593984538441056392),(1820,1585320401323090000),(1821,11363478105322022117412),(1822,61147003104704680988997221355635703874),(1823,1711436586065559597),(1824,1130524467044843668),(1825,210014103625815),(1826,2941237),(1827,262472003526792244406432153644),(1828,209461126332464),(1829,8634089656273022886021),(1830,1585320401457225760),(1831,9335174030110970544343),(1832,9335174030109896794296),(1833,14564368470),(1834,8560118013149794607239),(1835,136903760986196),(1836,9482747966750479745108),(1837,1121528263174127700),(1838,1139547611097129129),(1839,16644219014),(1840,262463237744553761983627837444),(1841,8412679160296561352741),(1842,6789194545579406164113),(1843,1134986279256858705),(1844,2150158272886700134584118252052486),(1845,626473528607488226524034048162),(1846,1319590975911280644),(1847,51177306242105847302383458256748167174),(1848,118759605215377),(1850,1657386792662081584),(1851,29319808824936074953621524),(1852,1720435537305329726),(1853,1117011467193098386),(1854,1008926177124515936),(1855,262470492037476332790507159556),(1856,1477234009930588228),(1857,196819963764774),(1858,999917878962176183),(1859,11363649242107862130708),(1860,20771398479259925572409333558976823340),(1861,8560118009301034123397),(1862,130306893258900),(1863,3984951637364395507720),(1864,135252212621487),(1865,999917878961668231),(1866,262472305979671137239970709570),(1867,999917878962143366),(1868,8707908163811694452869),(1869,2150158272886700103058918511525892),(1870,9335174030109896540343),(1871,1153060608667295932),(1872,140754468823228),(1874,10920927384338698674184),(1875,140753259438133),(1876,14497022099),(1877,1396149973036736553),(1878,508960090045980734),(1879,202317723607088),(1880,2150158273491163044391432973639684),(1881,210015110438974),(1882,227057540669502),(1883,563012082606784560),(1884,111234383782269894365855753),(1885,732938185411856502789257953318),(1886,20771479616327491572077834781940203566),(1887,196819964059699),(1888,101167217918116),(1889,196825936961637),(1890,1337624618357661737),(1891,9076770979996205637767),(1892,454914145738465321),(1893,1603336998385786921),(1894,180325746081860),(1896,1062977070778040357),(1897,2292187139941215097370564656316460),(1898,1058473471150293160),(1899,15385134050510213890067),(1900,12349145221),(1901,12617996332616565317651),(1902,999908531435200647),(1903,999903582089371783),(1904,1153050703733432405),(1905,8191250685120124018823),(1906,436896997308817430),(1907,972886931791741062),(1908,7748492796355052470419),(1910,74357129233564150646890662),(1911,1720571877820915774),(1912,104465886945446),(1913,100616656699455),(1914,11806154924345126027285),(1915,1603336999258267693),(1916,8228238753808459751572),(1917,227055460081726),(1918,169878707732528),(1919,1842030525804879918),(1920,129202616582276),(1921,4612068860683289534512),(1922,101166412357777),(1923,1319612968828518444),(1924,1711436585126027349),(1925,15976740392965643886630)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695792,get4 s2695792 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695792 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x226443f8ead1119 0x22b4232846308ba 0x154c2aa81910b7e 0x18d20d9c1a90c16) (w 0xbfc0d941b78952 0x212c2f786048367 0x2bba0d4c1a90366 0x176c6bb41b38bda)) (q (w 0x90e2318af503ab 0x22f445188d71559 0x102409d83e906aa 0x12f432588ad10fe) (w 0x193444c81b3111a 0x228a09dc2430352 0x3b5441a822f192e 0xadc15a884b103a))) (q (q (w 0x192c456813b055e 0x26cc6f3413b8352 0x13a448c87350b92 0x90e25e858b07d2) (w 0x28fa122c22f1039 0x254c219879908fa 0x2bd406b884b0bb6 0xf6445a84631b96)) (q (w 0x136409d86570b82 0x154c2aa81910352 0xe3e0d9888d097a 0xe3c20ecd0d10fd) (w 0x6cc446813b116a 0x9bc0a281be871f 0x5d40be8a95103a 0x254c1258e230f36)))) (q (q (q (w 0x107246bc2df0322 0x12f446b884b1b96 0x4ec45a81b3111a 0x388a0d9c38f106a) (w 0x207441a838f82fa 0xabc15b82b51096 0x6ce09d88b50366 0x9c414880a51cdd)) (q (w 0x2e3c0c2824b1d56 0x183c16f8a4f14d2 0x23743cd8a950d66 0x107617f8eb30f26) (w 0x2e3c18b894f0489 0xb540678d60848b 0x212c20e88350bba 0x226432888ad0bde))) (q (q (w 0x6a409d88b50366 0x107441a824510ca 0x1e6c3c986e911ba 0x17bc42582ff1d66) (w 0x183c32888ad10ca 0x22d40d481b31132 0x100c75942458276 0x183c5c7878111f6)) (q (w 0x914522883505be 0x226432888ad08ca 0x6a409d88b50366 0x100c3bf881c8807) (w 0xb7c0d48651115a 0x11941228a45106a 0x4ec45a81b31132 0x228c6d68ed48277))))) (q (q (q (q (w 0x11941228a450276 0x2d9209dc1b31132 0x35c443f41a98902 0x9160a282768367) (w 0x23fa201c34b0861 0x14ca3bfc55d07d2 0x23443a98d2d0332 0x26cc3a38ca091af)) (q (w 0x14243c087870f12 0x289e1aa8b7c929f 0x1d4c45e85cf1bcd 0x12f47068795140a) (w 0x29a66f08eec947f 0x2dba54fcec70325 0x3bb4225844900ae 0x2bbe1f48e38956f))) (q (q (w 0x24c457787171131 0x37ac3a887571252 0x223238bc58b08fa 0x156431a87170c3a) (w 0x22b429f88a30aa6 0x23922acc13b0a82 0x1e5c5c785ab061e 0x26cc3aa88dd0ec6)) (q (w 0x183c2c5855d0ea2 0x3acc19b8d8a8e2f 0x5d450a8b3f10fe 0x1c5c6f58bbf111a) (w 0x156445a855d0b16 0x228c2848541115a 0x379a2acc13b0a7e 0x2acc1b64a1592d2)))) (q (q (q (w 0x39c43d94ca18a22 0x5d459f4cc9825e 0x26cc47d8bbf0c8e 0x2ab26c5c4e90e6a) (w 0x11241a78b7d0dea 0x362c25a8abf10fe 0xfa42c5853f1146 0x17f46648243111a)) (q (w 0x22b42ac864d1132 0x156609d881d0a82 0x1da428883650b51 0x3acc3c9879711a2) (w 0x2df45df8175167e 0x156445a855d0e2e 0x228c45685090b16 0x4ec40e853f0a82))) (q (q (w 0x15662e988bc86cb 0x1cd446a89470365 0x138c77081b28deb 0x12f442585ef0dea) (w 0x170c1ec836504f6 0xd540c885530aaa 0x20d20d9c8ad111a 0x69476581751a9a)) (q (w 0x1bdc37786ad11a2 0x2d2443f833706da 0x8b4646884b0bde 0x22641ff87b300c6) (w 0xd9444683550366 0xf6409d853b1146 0x154c45685550b86 0x21fa0c8c61d0322)))))) (q (q (q (q (q (w 0x17f41aa86791b06 0x192c45a86511132 0x6ce09d88ad0322 0xe2c2098dcd0899) (w 0x64409d85fd0be6 0x20d22aac1b3111a 0xb5416f873711ce 0x170e24388df09ca)) (q (w 0xd8c5ae830b1db9 0x1f3c22584490bd2 0xe2c0ed81d9096a 0x261c3b586dc83b7) (w 0x17f409787b319ee 0x64432888990276 0xc2e0d9888d115a 0x155443f83370b85))) (q (q (w 0x22d4307853b1146 0x6cc44681db0c96 0x17cc2fe86511132 0xc2c09d88ad0322) (w 0x1db40ed873c8323 0x223473a85ed08ba 0xd9411782430b16 0x25ba0d9c19107d2)) (q (w 0x3c020edc5610abe 0x90e67b80f30ed6 0x6cc09787b308ba 0x212c65f8b668367) (w 0x271413d876305ee 0x8bc2c583551cea 0x223425e819106ca 0x23c43c841b38366)))) (q (q (q (w 0x29e2185c95311d6 0x170e311855594f6 0x2df237aca091685 0x90c3d9473d8e2e) (w 0x338c43f833716d6 0x20d445188b50aba 0x119466288b51a72 0x6440d988991146)) (q (w 0xb5418b424386ca 0x22d44bf86e90f23 0x2ccc75b88350eb2 0x17bc42582ff192e) (w 0x8bc2cf813b0be6 0x90c45183650322 0x1f3e3a98de68487 0x2d0c37a87950b9e))) (q (q (w 0x1b7243fc3550b16 0x1ecc67b81931aa2 0x3dc3b5805b177a 0x7641aa8b711096) (w 0x7660cb88650a92 0x1ece0cb817d1d75 0x3dc3b58d6b0db9 0x1ab43d9884b130e)) (q (w 0x6441178b430f36 0x183c121860706ca 0x22642328cc5116a 0x3d429446dd8366) (w 0xe1417f8a1d028a 0x3d611785570aa6 0x3d44258a691bf1 0xe2c36e84b5157e))))) (q (q (q (q (w 0x22d412183650322 0x6cc44c8465198a 0x3d40ec888c81eb 0x6441178cc5116a) (w 0x6cc44c846506ca 0x1ba43c88ea081eb 0x14e45b88759116a 0x223417f817d06aa)) (q (w 0x17cc2f785ed1096 0x21942a4858b01ea 0xd940c8822f0276 0x646492826e81eb) (w 0x3aaa0d9c14d04dd 0x2e3a0ecc6df11b6 0x268418b42439c92 0xd8a1c2ceb306cb))) (q (q (w 0xe2e224812d00aa 0x228c755814d0321 0xbfc15b881d0a76 0x92c09d85ff1d4e) (w 0xabc42582b5106a 0x76418b419181ea 0x3a9c0c888ad045e 0x212c40e883505fe)) (q (w 0x17fc15782b7056a 0x10a207ac13b01ea 0x934137413b866e 0x12fc2ca86408323) (w 0x15262418c6283b3 0x130421f4553866e 0x1d6a2abc355081e 0x199c62f45f38cca)))) (q (q (q (w 0x52411281a68dbb 0x1c1e38383f08293 0x13aa3c8c2f70f85 0x1ece1f083351882) (w 0x16ba3e1c2fb18b1 0x198240ec3b70b22 0x29ca41ac6b902f6 0x8bc2d8484b845e)) (q (w 0x2236117831690cb 0x189244cc4110cc1 0x2d0a451c61305b6 0x8ac18b48ad8c1e) (w 0x13a2475c2e1116b 0x1cac24748f187be 0x1cae26186b58d6a 0xdb24bfc48509d5))) (q (q (w 0x1aea1dbc3b70776 0x2392504c30105f6 0x29a62c58a1d9702 0x29ce4d988fb1ddd) (w 0x1de253dc4091c11 0x3c23bcc277028e 0xc421c4b3f80ce 0x3d607a88b098c7)) (q (w 0x14e2458c0db15b5 0x332614d8adb82ea 0x309a6a6c0cf1c15 0x17242994d8b97f6) (w 0x36d62c58b431b5b 0x3b626e6c17d16cd 0x38c3304e0b80e2 0x38e603880ee9c1b))))))) (q (q (q (q (q (q (w 0xc5c518819904dd 0x66637486b3152a 0x1e10b80070d19 0x2b8a346c2ff1d55) (w 0x4bc6bf4e7384be 0x3a8605c86609aff 0x10924e4c64f1391 0x123a620c33d1882)) (q (w 0x102409d437b86f6 0x3a9e2b486249d47 0x68a75bc9290275 0x18343204ebb809a) (w 0x193c2fb4ec78c76 0x1d6c3098e108bef 0x3b3e30986249c23 0x22aa76ac60d1685))) (q (q (w 0xbfc3214ed98b52 0x152c2a88cba9dbb 0xb740a882769dc3 0x3a9e1708ea69dd7) (w 0x267606782a71339 0x3bbe19c83511cfd 0x3c061ad817912dd 0x3c366da8bc51309)) (q (w 0x69a626c01f1899 0x9da787c01f0046 0x37d2788c14705ba 0xdf26fac1ad0172) (w 0x191c32283bd0c2a 0x3c4e0f281a6877b 0x30f278ac1ad12b1 0x21c02c4c3d8606)))) (q (q (q (w 0x1ca41a886749e2f 0x15ba247c39b091e 0x120c37e4f19873e 0x12a444a4f1b8916) (w 0xb7416b8cd89e3b 0x64616d81909e3f 0x1dc216dc37906f5 0x188a162c28f058a)) (q (w 0xa3418b437b8b9a 0xb541228be4851b 0x9162b88dd50c9e 0x3bba6eac4a9112d) (w 0x3aea777c33306ae 0x10c0d14ebb808e 0x3aee75d84430092 0xd325d2cba50d69))) (q (q (w 0x11ac5d24f21806a 0xb7418b446b903a 0x99e1338770974b 0x14e23b8c05b0349) (w 0x3c8e0be8eab0c7e 0x3c961ab805d06e5 0x148a793c17d0a71 0x3845fb4f298bbe)) (q (w 0x77607a81dc97ef 0x16da51ec0f51479 0x3d42c345b781ea 0x28ce07a8a328b0f) (w 0x2972551c0f51545 0x3d44c54a5d81ea 0xc3607a830c9317 0x52007c0f5001d))))) (q (q (q (q (w 0x3d400c401581ea 0x31f607a8c7c8033 0x329a63dc0f518f5 0x3d46f94ca781ea) (w 0x319e07a8c669be7 0x7e2725c0f51c95 0x3d452441f981ea 0x3d607a8e6a9493)) (q (w 0xb12735c39706d9 0x6b405d42c584a2 0x6b405289589e57 0x38c1ab844292b3) (w 0x3cbe007873e9e5b 0x315a798c5090a29 0x643964f33866e 0x162c6be4f35801e))) (q (q (w 0x3ce600c87229e6f 0x3cba487c90f1bf9 0x3cee00c8f2f802a 0x3cf60a0813d0505) (w 0x14f40af85750a55 0x3d063b485aa9e7f 0x3d0e00780190e01 0x3ce27a2c079007d)) (q (w 0xc5a79cc00f002a 0x39be1378e6f03c2 0x3d1e16b82dd0d75 0x18ec03d807d0b05) (w 0x3439645838242 0x1fc3964f49802e 0x474081810103ba 0x3e27a4cf490242)))) (q (q (q (w 0x157428b4f4b80e6 0x3d3e11a80989e9b 0x1cca7a8c0890131 0x7727a9c0c1019a) (w 0x3d227aac237047a 0x7727a4c7e11466 0x47403d8f578206 0x55a7acca330242)) (q (w 0x58c5464f5b8d3e 0xc2418381dc9ebb 0x178c0b185829ebf 0x3d861788281050e) (w 0x160c31d83af0109 0xa1c2f1815b1392 0x23146608d5f0242 0xac615882f1019e))) (q (q (w 0xebe406899d1015 0x1622c1c15b1519 0x18ea02cc18b011e 0x4040fc49c99d1a) (w 0x1afe30886be951b 0x3d8e16e815104dd 0x3cd27a1c0151e85 0xcfc73f4f35802a)) (q (w 0x2142f189609ecb 0x4841408f6102b6 0x267a4b0c8c5050e 0xce474d499f9ebe) (w 0x3d862c986429d37 0x3bc27b3c0171519 0x14246204ef19ebe 0x3cea620c8d11252)))))) (q (q (q (q (q (w 0x37f27b4c4c9099e 0x7a41374f6b9bea 0x190c2d183169edb 0xb7c3128a6b1412) (w 0xfcc2804f6f8c1e 0x29fc0ee4f718c9e 0x3dce79f8a7f9ebe 0xc5a664c2f71991)) (q (w 0x164c2d54c219842 0x3d7c51989c89eeb 0x177c2f382a30612 0x2e43308f1a9393) (w 0x3dde2148425016e 0x398605b80b91cc1 0x3de61aa8b69087d 0x334429e85711e51))) (q (q (w 0x3dee5b286469e53 0x37ec72a83071315 0x3043914f7d92fa 0x3e06584872c9eff) (w 0x3b727c1c4c31d35 0x2a8c2ea4f8591f6 0x2f2407984651072 0x2a640dc80f88bab)) (q (w 0x1efc2f784651646 0x20122eac5d50fa6 0x2a6609e87dd1532 0x17bc51e45d58baa) (w 0x175444e882f0f92 0x3d7c46145d59532 0x2a8c143815b12ba 0x248c5e84a3d9792)))) (q (q (q (w 0x12f42ea4f879bfa 0xc322eac0b5096a 0x1f4c3df8f898bde 0x248c6fe4f8b9532) (w 0x24261aa89091f1b 0x16ba7c7c46501e5 0x2a8c77c4f91954e 0x2a8a77ccbbb1186)) (q (w 0x3be44ae8ab9133e 0x133c264877d094e 0x95c54c8f8b147a 0x267e21d841f1bee) (w 0x2d454c8f89016a 0x20e405a8f8e947b 0x4bc66e4ef9947a 0x364c07787a300b6))) (q (q (w 0x397441b80b507d2 0x3be44178d0d1076 0x175651e88390baa 0xc247af8aa30b05) (w 0x21c40c6829b0fa6 0x20144cf80c701b2 0x2a645dd8aa28b07 0x17bc12b80cf1982)) (q (w 0x2d1c29c45838b06 0x20ba4cfc58b1d66 0x20e41aa86791f1e 0xc243df4a3d8b06) (w 0x20bc32684a91be6 0x1f7472e88371d5a 0x11944174a9985ee 0xd54035867901ee))))) (q (q (q (q (w 0x20ec51e80cd0e7e 0xa7c12f85e31532 0xa6c2c188390bde 0x20c4637890c947b) (w 0x20bc2328608921b 0xd5448686790a7e 0x5d441c85ef0baa 0x251c4174a998b06)) (q (w 0x1d5c5a58a430c9a 0xd5448685390a7e 0x20e472e882902ea 0x28f42ea8a991076) (w 0x1c345be45838b06 0xab415288388bab 0x2e3a2c1c583054b 0x15544ed444f889e))) (q (q (w 0xd545b08514947b 0x96c14181450a12 0x3bc02d807110e2 0x1df254cc0cf1c3e) (w 0xcdc54c4b61892e 0xfd41fd877c9533 0x38760978e1c9d5b 0x141277cc237038d)) (q (w 0x133c3be4f8987fe 0x3e4e19e86b49f17 0x23227cac4cf1ee1 0x29e27cbc4bd1a96) (w 0x21c27ccc409121e 0x3e6e70f80ef00e2 0x2a644538327019e 0x303e0348c0e9533)))) (q (q (q (w 0x33425c9c2f11725 0x162c5c04f9d8c9e 0x15c429e85249703 0x3e862be81dc9f3f) (w 0x7727d1c20f0259 0xe9c1a44ac5958a 0x35045d58ac49f4b 0x70c0e3820d05e2)) (q (w 0x2eae0678f8e958b 0x182a2aac5550c4d 0x3e9e2a08d418ca2 0x3a227d4cbab1531) (w 0x80430886130ad2 0xb5455185551656 0x3cc2595c0cf050e 0x1f840018b2b028a))) (q (q (w 0x1d2464a86ef1d02 0x121c2048a790e22 0x214454288450b06 0x2cae7d4850b0b06) (w 0x1cca64ac5411df1 0x15542438e1f1c72 0x96c14382d50812 0x254a71cc0cf0506)) (q (w 0x183c71c4e8991fa 0x2a3425a8f789c73 0xb5402d855508fa 0x387c399897701de) (w 0x58406784090f92 0x121c1054ef9866e 0x38e43078ef90417 0x33c79e8b2b1f52)))))))) (q (q (q (q (q (q (q (w 0x1c403587229c73 0x32545f888b89df3 0x2a8c12d82ff1df2 0x227c40482870506) (w 0x7c7134c95819e 0x102437d8d231ef2 0x102425e8c95028a 0x227c2858be70006)) (q (w 0x3eae0118e26992b 0x3ea45958e391929 0x18b2595ca990b06 0x149424383310ab6) (w 0x2eb416a88450a4e 0x14fc0b18d5f1756 0x18b60678409108e 0x177403885b70c09))) (q (q (w 0x387c5d682830e66 0x225429f8163064e 0x18b45d5820b019e 0x18b65958a990b06) (w 0xa1a64aceb50f01 0x8346afc0cf1546 0xc9c77c81c70386 0x2024454853f02c6)) (q (w 0x18b654c8b2b0c5a 0x10a2595c4651989 0x21342eac3550baa 0x18d271cc409150a) (w 0x3ad63cf8bb19762 0x2ab27d4c6e90edd 0x14241aa85151566 0x2a14422884d07d2)))) (q (q (q (w 0x2e5a556cc1b1656 0x2ea4cccb871332 0x1d2c5368373003e 0x1bec28a80e101c6) (w 0x102428483551a46 0x160c00180bb866e 0x32c428a4ab3828a 0x5145598aac970f)) (q (w 0x160c54c862d1726 0x24ae4958aee955b 0xbc44ae4ab394f2 0x33c3168aad172f) (w 0x96c70f8702955b 0x32c60b082f11982 0x32c2564cac915dd 0x1d8c6e34aef819e))) (q (q (w 0x2e5e0678b969963 0x18b45c98aad15dd 0x2eb43188524955b 0x26b45624631850e) (w 0xcbc5164ac582c6 0xc9c562807100d6 0x107c556853f02c6 0x70a316c62d1532)) (q (w 0x248c6f54a2d82ea 0xdb42c48a7c9247 0x239253ec3551bd6 0x266254ccdfd140e) (w 0x192c3054aad85e2 0xbc45ca4aef8a82 0x386a2d2c0b50b4a 0xa0c29385250076))))) (q (q (q (q (w 0xa5a01dc5d90bba 0x31625cac35f030a 0x2eb630b82511986 0xa1c12c815b03b9) (w 0x303a660caa30502 0x60c2994c0f8476 0x158c75e4cc38b1e 0xd545b48dfc9c37)) (q (w 0x3e1c0a28a2c9d7b 0x62516c4090df6 0x2bfa7d6c497094e 0x3840718e9b1252) (w 0x2a6426184c10f26 0x183c17f86f51d66 0x11947d38355106e 0x82c41746f58812))) (q (q (w 0x160c41280030dea 0x1bd631688391076 0x2c4257fcb850849 0x109457f89a50b92) (w 0x3ea418d4b118aba 0x11f43868424970b 0x3ad44188a8316fa 0x2bbc2eb853f106e)) (q (w 0x10242328b2b0c16 0x20da386c64d06aa 0x16c2d081c30a82 0xdb4288814502ea) (w 0x1bec4848f871d7a 0x10244188a830a12 0x1bd22d0c3551072 0x1c3631688390e1a)))) (q (q (q (w 0x1c744688abb0b41 0x20bc25e88c90e32 0x30422d0c62d0e1a 0x24a455d8a791d02) (w 0x8438c871d0cd6 0x102405d88bd1ef2 0x3af609787a29213 0x168407080e31211)) (q (w 0x160c4128003097a 0x2a0c418870d105e 0x5947d245838c5a 0x34542ec8f9f0a46) (w 0x187c41b89030fda 0x251a2d0c53f0a16 0x20a46f3490386aa 0x1d543cc8b430b92))) (q (q (w 0x12f4481871d1486 0x107c41c85a10b3e 0x1c3441786f50b06 0x311421245838c5a) (w 0x18b60cb891c8b43 0xd5c5b445838b06 0xccc35a46f59e5a 0x240e25484fe8e1b)) (q (w 0x290c3aa87991201 0x130c2ca843f0e3a 0x1194303490186b6 0x2da66e085ef1136) (w 0x2134622c4651f4d 0x26a26e0cb69108a 0x26a629f81630076 0x142453e855b15fd)))))) (q (q (q (q (q (w 0x2aec38589b3066e 0x29f62048a790e22 0x2ab25b0c4a716c1 0x35a45164aad819e) (w 0x2aec1aa88a917ce 0x28b62048dfd0e3a 0x2bfa4d4c2b31351 0x3eb47974aff866e)) (q (w 0x3afc1484d69892e 0x1c8438e86b30eaa 0x129479d4ebf9bfa 0x24a467a4f2f892a) (w 0x10246fe86fb0e32 0x145237dc509066e 0x234437c842904d2 0x4cc69142699252))) (q (q (w 0x6f467ac37d028a 0x30cc02d8cb702ea 0x1d441b9836d17a2 0x120c37d82690dde) (w 0xd542aa85090916 0x160c20485b9066e 0x33d40e14fa590de 0x30cc02d8cb702ea)) (q (w 0x1d441b9836d17a2 0x1bec1aa82690dde 0xcdc2c184090a12 0x290c7968f7699eb) (w 0x1b3c36a84c31252 0x92c17f829110aa 0x3ec60a989949f5f 0x3c6c1be86610266)))) (q (q (q (w 0x295a7d9c4830916 0x130c1a88953140e 0x3840718fb3140f 0x122c2418cf49f67) (w 0x10247dac55519eb 0xb7c3078fa510de 0x3eba7d2c8a70b06 0xcdc437898f0812)) (q (w 0xcdc2048fb29f5f 0x30861808c209f67 0x9dc77581530eee 0x1b843c98715152a) (w 0x3ebc7d9898e9f6f 0xb7c43784090aaa 0x270c7db4faf8c1e 0x3ebc2c14fb78852))) (q (q (w 0x364a7d2c8a71f4a 0x10a43db8faf816a 0x24fc20483371022 0x3ee63c487690f0e) (w 0x3e9645d8fa50ca5 0x3e3c0608b090e49 0x3dd27ddc4651a8a 0xd7421f4f758446)) (q (w 0x3dd43bb8e4712de 0x120c0a98271049a 0x1b1438f86cb1dd6 0x23543b48f8f016a) (w 0x1e343c08789152a 0x10247dd855d171e 0x183c0d6858305be 0x1b2e15b865106bb))))) (q (q (q (q (w 0x3dc7c780c11df1 0x99c385471f88ca 0x346a133c4291336 0x1c7a68dc4c306b6) (w 0x3e9415b8fa50d96 0x3dc03587028d97 0x11946a280f30182 0x168e2d18cba9df3)) (q (w 0x3e9436582b71df1 0x20145468f9a8d97 0x37ec0af8f5e9f4b 0x304066887112fa) (w 0x13dc27988051f4a 0x3eec7548e7a9f77 0x1b2c329853d0fa6 0x6d46a888709d53))) (q (q (w 0x3eee077880300e2 0x702754c2ab1d51 0x29fa5f0c15f17c2 0x37f27dec237047a) (w 0x102414886d51486 0x2a327dfc2ff0496 0x3cc7cd84f709e6 0x3f0605a8f9b900a)) (q (w 0x3f0e3748a951cdd 0x3ddc4ed84831d35 0x281c7e187150f1a 0xbfc7df80e301c2) (w 0x3dde12582df0812 0x21bc7e2c50b032e 0x22ec7548583109e 0x11947184ea98d96)))) (q (q (q (w 0x1f3c3ca4fc78a7e 0x3f267af8a488f9f 0x3e3c06080cd1f01 0xadc00181971eee) (w 0x3f1c285858308ca 0x1c7a365cea90d96 0x172454c471f856e 0x1d5414d8de705ee)) (q (w 0x37f454b871d02ea 0x1c7a54cc58b0812 0x1954365cea90d96 0x276c52088c89d53) (w 0x82c51e88469483 0x28f624382df0812 0x290624384bd1481 0x290444a860f0df5))) (q (q (w 0xadc67a4f8185be 0x22543078555035a 0x33d62c182df0812 0x12c3c38df50cc5) (w 0xb7c204867913b6 0x3e0467a8663890e 0x33d62a085830512 0x1be4137850d0c49)) (q (w 0x1552286c98d11ba 0x1b3c14885559f66 0x92c30782ff0a1a 0xb7c2048845112a) (w 0x3a24331450d835a 0xb7c25e8a4113b6 0x143424385831d13 0x1b2c2c1865719ea))))))) (q (q (q (q (q (q (w 0x16c5074cf59d52 0x3ece6938bbe9f03 0x198e16f86631481 0x37d44e14a418512) (w 0x28b47bc87190086 0x22a42048337117a 0x22f2516c4bd056e 0xb5c5b289239246)) (q (w 0x121423f8a2d05ba 0xa2445488730812 0x10246854a2d897a 0x150425e8a2d1a17) (w 0x1b2c44f85830cae 0x3f1e7548cf51152 0x16c1a8812f1421 0x3bc6088e670f72))) (q (q (w 0x160c05a81331b26 0xef44a34fcb90e6 0x54c3cc88d50cd6 0x10a44ca89a50e16) (w 0x21cc20484851f96 0x38c07082ff097a 0x3f2e19b85831f2e 0x138c10483e1187d)) (q (w 0x3d8c32389b71d02 0x23ec55d873713ce 0x1c4449486b3152a 0x3f2c53c87150e16) (w 0x92c4398409066e 0x82617f84bd0b06 0xadc45486cb113e 0x33d47e388511d52)))) (q (q (q (w 0x1bd40228aca99eb 0x246c45e46f586ae 0x1cca48dc409066e 0x1f244018a8d1c16) (w 0x3772401c7f3096a 0x108c4018f7900b6 0x3f1e05a840908fa 0x12d41988bc91ee5)) (q (w 0x235449f843f084a 0x276c3c087870f92 0x39527b9c7f30812 0x200c3e48f531f7a) (w 0x2922401c7f3096a 0x191419882f71e7e 0x290c49487990852 0x3f1c401843f0e32))) (q (q (w 0x10241aa8f7308fa 0x1fcc29f82ad05be 0x33d42c186570c1e 0x160c52086cb1d52) (w 0x21147e285829007 0x200c0018cf50d96 0x3dce10681949483 0x1e6a7dec1c70386)) (q (w 0x2c6c0248fc59f86 0x92c7118f9705fe 0x121c16f86c5016e 0xc0cb8fc78cc6) (w 0x4bc7c080ee9f97 0x3f2a7c0c7b507d6 0x200c52085830a16 0x16c7bc480399ea))))) (q (q (q (q (w 0x57c19881c71483 0x2d927e5c23d1e7e 0x3f243ea4fcd85ba 0x14fc32b84bd1f96) (w 0x10241568809113e 0x3aa440186cb19ea 0x3a6c60884249d53 0xb5c65989b70d7a)) (q (w 0x1acc494879905ba 0x1c8438c8a431f86 0x251c48080e101c6 0x65c20482ff1dca) (w 0x3b961aa85830496 0x3aa442888730a16 0x33d440186cb113e 0x200e2c8896e8d97))) (q (q (w 0x33d6245848312dd 0x15aa588c3371621 0x17241e245f38be6 0xf1643f8355117a) (w 0x3c32754c58b097a 0x1c7452187550f32 0x3f3e69188a69f97 0x7140de853d028a)) (q (w 0x25f40c683071eaa 0x3bc6ee80c110e2 0x1f4c1558e0b100a 0x86479f8a5c9fa3) (w 0x2a34093834909ea 0x86608080c11c6a 0x13b42788e8d0b8d 0x3eec0d88f5f0432)))) (q (q (q (w 0x2cc2ed89b9053a 0x97c060810101e6 0x3f44035807310e2 0x22747058805083e) (w 0x2e3a0d8c7d30556 0x183c15582df1f72 0x1edc3b48dc68433 0x162c472823b0f2e)) (q (w 0xbdc7af815f037a 0x304438897d031a 0xaac705880501de 0x8cc5de44ed916e) (w 0x1cc52ec7b709e3 0x229c2768b8f80b6 0x1f4c0d888b70432 0x1b2c45d860f0812))) (q (q (w 0x15547bb41b18b06 0x3efc30782df0812 0x21bc0cb81b1109e 0x1df20d8c5831176) (w 0x1404082821987e6 0x155671a880503f2 0x3cfe4ed88fd1635 0x22ec0d884871d11)) (q (w 0xfe428241b18b06 0x311615b8c449d13 0x14fc5a54fb98362 0xab41ae8ef89f77) (w 0x1b2c0d88fbb1f72 0x229420e88469df3 0x1194305853f06ba 0x6c43658583056e)))))) (q (q (q (q (q (w 0x1c7c7dc8ef9035a 0x41408d435d8362 0x10243078fb48e3f 0xab42c182df035a) (w 0x225277cc1b10a82 0x160c77c8fb58cc6 0x1b2c0d88fbb0512 0x3ee638b8a269df3)) (q (w 0xa242c186631136 0xa242c18fb51df2 0xd7436581b11f76 0x142c28685828cc7) (w 0x142c51e85828a1b 0x3ddc422450d8a1a 0x65c7e38003032e 0xd7428685830006))) (q (q (w 0x1504516450d8cc6 0x12f47548d0b1172 0x22a41ae889f0812 0x160c36581b11f76) (w 0xadc10446638a1a 0xd7444f866310a2 0x2144772850d0362 0x21cc1ae889f0cc6)) (q (w 0x4fc0df41b18a1a 0x26cc5134209827a 0x10247e085d486bb 0x2612286c8b7066e) (w 0x1f4a2eaca27168e 0x6c444e864f0a1a 0x246c09b8f788a1b 0x119c25e83370812)))) (q (q (q (w 0x143420f843b09b2 0x14360978c90826f 0x3ac31d860d09d9 0x29fc7cd8a330afa) (w 0x2f2427b864f100a 0x3bcc47244ed89e6 0x379c29c85c902ea 0x162c1aa89b311f6)) (q (w 0x57c11d81bc89e7 0x3da27bc0731de2 0x193c45b84ed171e 0xd547e5843e89db) (w 0x13b43e94663916e 0x4bc1f586c289db 0x12f420486a7117a 0x13b423384ed113a))) (q (q (w 0xdca276c41f0876 0x2aec47186a78042 0x1c4416e82d70d66 0x26542148d530e2a) (w 0x185443f46c38496 0x3843618e9b0982 0x162c4808ebf01c6 0x1b2e17f840906aa)) (q (w 0x193c45b886f1f82 0x238e2c181b10fa6 0x238c44e886f1dc9 0x6c445384ed109e) (w 0x1141ba4137826e 0x3047be8870808b 0xc6a276cdf71c16 0xc5a471c12f0466))))) (q (q (q (q (w 0x22c04f46778cee 0x19dc10d82330f6e 0x9ac27c81050efa 0xe5c61c80f103f2) (w 0x1ad405a8393073e 0x24a44688a790852 0xcdc44e880510de 0x4cc1f1837c89f3)) (q (w 0x28b63a88a26932b 0x12d426184c109f2 0xbfc2c1861f0812 0x193c45b898f0fa6) (w 0x22740d884a9026e 0x22dc4c782ff0baa 0x22740d881370c9e 0x227432788b7171e))) (q (q (w 0x1bc42d444f98362 0x10941cf839706da 0x38c0998e9b06fa 0x2dc1aa858b1d7e) (w 0x130c17f85830812 0x109a2eac9290982 0x1754378c4290e1a 0x6c430f84091252)) (q (w 0x1b0a386c4c10986 0x10f474d836d132a 0x1c641488bf71e5a 0x130438686cf0dde) (w 0x160c12584090986 0xbfc669470d85fe 0x1c3466949958812 0x193c45b886f0812)))) (q (q (q (w 0x227409b898f05fe 0x1eda27cc1b109f2 0x143602d80730a1a 0x143407880b51235) (w 0x21bc77284bd066e 0x10ec20f84d908ce 0x4de09b898f09f2 0x1c745658abb0089)) (q (w 0x55a022cf2d06ae 0xd5e138827305ba 0x24a42148f93084d 0x143619e8f6489f3) (w 0x10a4213848f0885 0x1b3c36a89291486 0x123e12584090522 0x3ec251ec9eb0f25))) (q (q (w 0x8d40ee433f867e 0x14bc5004b478476 0xed421286470e16 0x240460843b58812) (w 0xbfc2048a4f076a 0x160c7cb80e30266 0x251c24283bc876b 0x24a4521879b084a)) (q (w 0x102436786d50d66 0x26dc3c78bf8877b 0x4cc17f83bd076a 0xed62c18f9701c6) (w 0x238a1dec7851191 0x1e161f7812f126a 0x23ec4a3852f0c8d 0x1c2c3598a4f11aa))))))))) (q (q (q (q (q (q (q (q (w 0xbfc20484290e2a 0x1af473b88f08a5f 0x1e3e20482dd0622 0x17442e682671f6d) (w 0x3dd2133c24f0a1a 0x19841be86b90abe 0xb5c54a84710cd6 0x10a46a9871505ba)) (q (w 0x3adc38c44718a1a 0x11c2286c4091192 0x99e13384f90eca 0x12d41558fa50fa5) (w 0x310436744718952 0x130417f837d0522 0x92c02281330986 0x14041ec8471109e))) (q (q (w 0x160c20480b50952 0x12d409b886f0362 0x243c2144045913a 0x114204833711e3) (w 0x1254252877c808b 0x26cc51388b6921f 0xdb43e986ed0aaa 0x12a419b850107b2)) (q (w 0x24d621e84b5016a 0x1c4455d84a91add 0xcdc4a3c89d0852 0x2274022843d126a) (w 0x12d409b81b10812 0x24d61af8aca808b 0x12f40224a01830a 0x2e3e1558ddc808b)))) (q (q (q (w 0x213c19b84091482 0x232439086b31b4e 0x11428680450b06 0xaac52080ee8a1b) (w 0xdf44f587189483 0x14241aa890114ae 0x1554264877d0726 0x4cc4ca88b71f2a)) (q (w 0x92c17f80e30fa6 0x21bc2048a41109e 0x12a405a8045026e 0x227428683370362) (w 0x11448d450d8b06 0x119c73d450d8a1a 0xcdc1da49eb8182 0x2d46fb898f076b))) (q (q (w 0x1364437843b083e 0x107c4f58df69483 0x14ba4f5c4d90876 0x160c4c7852f866e) (w 0x11428689eb1482 0x15542ea88b6808b 0x12a46d387d30d9e 0x21bc238884f096a)) (q (w 0x160c0d88137016a 0xbfc247450d913a 0x2a6445b448f8982 0x109c198847d1e52) (w 0x37f438c89290852 0x4dc4c7884f0812 0x123c0d88045114e 0x21bc30f85830a1a))))) (q (q (q (q (w 0x2d4238450d8362 0x3e741fc8c6c88e3 0xccc71e45d59f2a 0x162c376876306da) (w 0xf642ea88b709e6 0x229c437861f0a02 0x3d7c1eb812c93d7 0x15c41f989cb0b7a)) (q (w 0x13cc45b49cb8a7a 0x109c3be870b1396 0x27ac23e8495094a 0x102426184c10fa6) (w 0x11c425a88a7100a 0x22da238c43d109e 0x2d425485550e1a 0x11c43e984b510de))) (q (q (w 0x6c409b8045113a 0x11bc7c149cb8a1a 0x1a8c1ab86c9134a 0x272c4a383390cce) (w 0x11c412580e301c2 0x102425a850d087a 0x4dc4378583032e 0x11c644e81b1008a)) (q (w 0x14367ce85df1f3d 0x331c286815f01e9 0x102433184a90ae2 0x2274427898f100a) (w 0x92c17f83bc81eb 0x171c30d8f548a1b 0x14f42b885d51f3a 0x265407a45c7900a)))) (q (q (q (w 0x6c402288a708e2 0x160c43786ca81eb 0x171c07a88b688e3 0x114453889d0fa6) (w 0x6c425481b1026e 0x171e25e80f5913a 0x10ec276853d0cc5 0x107c3e9898f109e)) (q (w 0x136402288a70812 0x2542276c5c701ea 0x25b430682d51f8a 0x198e17f824b19a2) (w 0x10ec20f80b51c6d 0x1e143db807309b2 0x38433186a3916e 0x1144538f9701c6))) (q (q (w 0x65c0d8886f026e 0xbfc2c180f50b8e 0x198c45b847109da 0x4dc43781b1032e) (w 0x38c2e38045114e 0x3d42c18f9701c2 0x3d54589447189da 0x1a2a331c2eb1466)) (q (w 0x15c43318c771eaa 0x229c35186638a7a 0x171c4028137008a 0x12c424e877d05fe) (w 0x3d427681b108e2 0x138c1f38d028d17 0x23ec39b82dd136e 0x1c5438589291f86)))))) (q (q (q (q (q (w 0x198c45b868b084e 0x11f4258849d0efa 0xbfc07180e108e2 0x21bc0d881971f2e) (w 0x1144538137100a 0x3d4276824b0b8e 0x2252022c4090b06 0x17f419b81c702be)) (q (w 0x8ec5c780f70852 0x1d8c6e387af00e6 0x3f24279858b0e16 0x1f2415687f30812) (w 0x114326864b1136 0x1941bb40f58362 0x29e423583970466 0x2aec3b4837d0cf6))) (q (q (w 0x1b4c099865b1252 0x10246d386f50d9e 0x130c0d8861f032e 0x2e405b824b0982) (w 0x4de2c1870d066e 0xfb4238c47d1279 0x1ccc02d87af151a 0xcdc7058ddd1b26)) (q (w 0x102405a8e1f0e1a 0x192c44d885b0fe6 0x3d442287c9096a 0x1140d8864d056e) (w 0x38c133870c89db 0x123c070864b1136 0x211427684c10986 0x114326885b01ea)))) (q (q (q (w 0x10242c181b10c3e 0x226c2048cd284cf 0x211432682ff0c96 0x114326826701ea) (w 0x99e25e80f58362 0x16c1aa83eb06e9 0x13b66c980ef0f6a 0x13b22e3c12f14e9)) (q (w 0x2e8c21f871d1576 0x198e204843b056e 0x198c345c4091d51 0x3d40d880450c96) (w 0x37ea351c0b504ce 0x14fc12e8e551316 0x25f40c688a5053e 0x33406087251236))) (q (q (w 0x213433182b70bde 0x1b2e34580f48cc7 0xfbc1198f910b8d 0x102475486628b8f) (w 0x3d40d880450c96 0x369a331c6a304ce 0x1432351c7210d66 0x14362c1866304ce)) (q (w 0x28345088bf51ddd 0x1ed402d812f07d6 0x6b41338d9301de 0x3d433182ff01c2) (w 0x11432582b70a1a 0x246c772450d8362 0x6b4133850d016a 0x3d636580f50cc6))))) (q (q (q (q (w 0x99e4228c451099 0x99a286c2ad16d1 0x2a32331c50d1f7e 0x1fcc3e483e508e2) (w 0x1cc23287330f5e 0x3cc02d807100d6 0xdf405a82b71bba 0x102433180e30266)) (q (w 0x130426184b5035a 0x12f407a850d04ce 0x1a8a238c0450b06 0x11c474d8f2d01c6) (w 0x130c0d680b70812 0x3d428682670982 0x99e0228583097a 0x11c621283e30d69))) (q (q (w 0x143638586ed06da 0x1eba281c4650a05 0x1f24422889509ee 0x38f41ec85030fe6) (w 0x371c513850d0666 0x1c740ba87630eaa 0x10246fe8a971676 0x130c25a81ad0c3e)) (q (w 0xd54133858b0982 0x11425e80f5056e 0x13c43d744f78362 0x3774021846500e6) (w 0xadc27b895901e6 0x160c05c80b5008a 0x1432278c267097a 0x1c3421e833706ba)))) (q (q (q (w 0x187c20484f1026e 0x130c25e81ad0362 0x2ca09bc2670982 0x40460d85db0bba) (w 0x1194399889b0f92 0x3774079807100d6 0x6c402280b5056e 0xd762c583c484cf)) (q (w 0x13c609b83c58812 0x1eec3d2426784ce 0x11f41ec83eb1e92 0x3de4212836d00b6) (w 0x2aec38c892906aa 0x13de20488bd0e3a 0x13dc198892d1509 0x306c3e085d91c3e))) (q (q (w 0xadc27685411cba 0x102445e871d1576 0x13b41da8ee489db 0x6b405a81b1008a) (w 0x4de2788267026e 0xdcc1b683e500c9 0x19ac377867b06fa 0x1b0c19f84f90cb6)) (q (w 0x10f4133c1ad1d36 0x130424780e301c2 0x160c0cb84090986 0x6b409b81b10c3e) (w 0x19242968a4e867f 0x185435987990df2 0x99c39087191486 0x3841aa890114ae))))))) (q (q (q (q (q (q (w 0xbfc19f83bd01c6 0x102415b8dc10496 0x11430f8583032e 0x99e09b80f50362) (w 0xed60018e5d10d5 0x246c72e8fbb1149 0x211c23e8cd0877b 0x175c1aa891b0e1e)) (q (w 0x21342a084bd0c0a 0x4dc07a83bd056e 0x99c25e81b1008a 0x3b9425e852e877b) (w 0xed409b8583077a 0x99e13381b1008a 0x225419b84f30009 0x162048fbb199a))) (q (q (w 0x182c29f8e39108d 0xadc002884508ca 0x3d402281b10b3e 0x99c7548267026e) (w 0xcfc1ae40058812 0x3aa400282670812 0x1682002c2670812 0x1c64306892911a2)) (q (w 0xcdc2048dfd0df6 0x18342d040f58a12 0x4de49488d104d2 0x6c62d48aa709d1) (w 0x4de2848337026d 0x2802133c9b303c5 0x3c8c21f426981c6 0xcfe46d88d51366)))) (q (q (q (w 0xed60a683371281 0x24d2150c2a1034d 0xfac4cb43bd82f6 0x10244958426891f) (w 0x211c29d884c89db 0x1d0c356826689e3 0x14240a685130e9a 0xb1646d82c484cf)) (q (w 0x2662279c4091565 0x1d546ac44f7866e 0x1c6438e88d11576 0x20c454189ff0a12) (w 0xd54204880b105e 0x14b6754883689f3 0x266a297c7691ce9 0xcdc1da85a18ba2))) (q (q (w 0xc8474d43b5829a 0x9dc4d787728c93 0x19ee5f48aae8cc7 0x2284351c3371a51) (w 0x1b0e30c86388d6b 0x299a047c08f03b9 0x138a0bdc0e302f6 0x1d540f146cb8e6e)) (q (w 0x1bd60a686d30cba 0x1bee4d988fb1b69 0x2d02386c57903b9 0xb4c0ee47738472) (w 0x1bd637a8eaa85a7 0x2494755478585fe 0x24964d089ba9237 0x24ae0d08f5f197d))))) (q (q (q (q (w 0x175c2ec8de9173d 0x24b629d864b0ae2 0x24d66e981ed0a49 0x24f630c849d0c75) (w 0x191432082fb16c9 0x185c5b28de6928f 0x1e6478889470b92 0x121423f8a950eaa)) (q (w 0x1c3c390871d1486 0x217c4c5c355117a 0x263e25e8409076a 0x2bea389c14d0e25) (w 0x22c38187f71ebe 0x3bc3d8806d00ce 0xabc3e58acf025e 0x12743898c4f06aa))) (q (q (w 0x263c05a840908fa 0x1c4e2bb85790ab6 0x19124cacf5f1661 0x22f452187990ff2) (w 0x18e44ccc5e30c1a 0x192c25e84090e26 0x1c4c4cc86368e27 0x1c4e32584bd0812)) (q (w 0x4bc3818c710f61 0x2b3c027825f0426 0x108c0778b310536 0x2fbc1578a330612) (w 0x2aec45087f70f96 0x1c6438e8929026e 0x16cc2da8355117a 0x6b405a84bd0812)))) (q (q (q (w 0x16ce3258e2b131e 0x345a2dac17515a5 0xa6c271820d042a 0xabc51983090846) (w 0x22843fb87cb17de 0x24a409b8abb0e6a 0x22f438c871d11aa 0x6b438985b306aa)) (q (w 0x192c20484bd131e 0x2122106c4d909f2 0x3c941378dbb0496 0x1bbc54a89a51d02) (w 0x145c3ba874d0e96 0xc204814d066e 0x2e1c2e8826e842b 0x19ac38a8c11152a))) (q (q (w 0x1bbc7408f251b76 0xcdc10a87750a96 0x2e40018409029a 0x33a43a14215816e) (w 0x53425e84090a2e 0x11f46854517866e 0x192c28b855b0c7a 0xd5413d4517897a)) (q (w 0x145c389c8470b67 0x102410a83b48a2f 0x85628b82d50e26 0x3e1a27cc4d909f1) (w 0x5f405d890d1f56 0x83410a84f88177 0x8563258e2a841b 0x4dc3778f251be9)))))) (q (q (q (q (q (w 0x10241da833701ea 0x225207ac2890c96 0xfc207ac0f5199a 0xdb416d8063072e) (w 0x13e61aa8d8d06e6 0x29f228bc7851089 0x180c2eb863908fa 0x1c4e28b864b08ca)) (q (w 0x11942548db70c79 0x3d432585170e26 0x1c2439784f88a2f 0x1dd43778f250266) (w 0xed419b851705aa 0xc2cf861f0812 0x2f7227cc20d01ea 0x1b54521843f1e3a))) (q (q (w 0xbfc23283551d56 0x3d427c8847112a 0x3d6106864b0812 0x209227ccccd105d) (w 0x209c41884f90176 0x2ee204820d01ea 0x358a07ac53b033d 0x3914137419f8112)) (q (w 0x14ac28381450a6e 0x67c3d2420d8a46 0x1f840978a33022e 0xd542d98acf0f82) (w 0x11f42048e2b01da 0x192c29d86050c06 0x38aa0cfc41f01ea 0x1c2a27cc64b0a76)))) (q (q (q (w 0x8341988425067e 0x21141aa824b02fa 0x10240cf84f908ca 0x180c2b88beb08fa) (w 0xb54325892d0a76 0x4b20cfc41f01ea 0x16cc417420d9ebe 0x854412846509f3)) (q (w 0x14ec4968603033e 0x27fa05dc64b0176 0x10241aa81370e32 0x12d4281419f8c96) (w 0x1c641b6843f07b2 0x205c1aa81370dde 0x192c2048337033e 0xf2409341379016))) (q (q (w 0x3d0c2cd80930b7a 0x454258849d1466 0x14ec5f580f50f7a 0x1f6409b88190ae2) (w 0x24e20f864b0176 0x26947408f251b75 0x2ee19b840914da 0x22bc05d874b1d95)) (q (w 0x36ac1b640bb90de 0x1d2c46a8a6d087e 0x12a41aa8ecb0e86 0xcdc05d889d0c9e) (w 0x2fbc4e140bb8812 0x1c7455d87191252 0x49403d8f5e826f 0x19c1c381010232))))) (q (q (q (q (w 0x1edc04580f11616 0x2d409783d90fa6 0x1c3c49784e30efa 0x2014204847d0962) (w 0x11fc61f419f897a 0x12f43878f11090a 0x4846ca834c842b 0x2d45f783310a52)) (q (w 0x177c2ca8597042a 0x24f40cf863b1d8e 0x10ec20f84670ae2 0x2a542d9884f06aa) (w 0x2aec38c89290e42 0x1e6446a87350e3a 0x2ec45388bd1486 0x22bc43788391042))) (q (q (w 0x1024049889d097a 0x9c42e681d8833f 0x25ec04e4215842a 0x4bc1ec87b70112) (w 0x854211892f09c6 0x4dc10087d31ebe 0x67c16a82f31466 0x290c54a87350f32)) (q (w 0x22f4427872111aa 0x227425e83550b66 0x201443788af0812 0x4de04988391042) (w 0x2ec45384a912d9 0x11bc395419f8c9e 0x23544d2843f11f2 0xccc12286c10d92)))) (q (q (q (w 0x136430f84090662 0x17454a8778848b 0x9142148abd0e2a 0xec43be42458812) (w 0xd447485d51f2a 0x15c45f2816f0016 0x193c2548cd10c32 0x12d42aa87d2806b)) (q (w 0xfc21a6c355087e 0xe5c384872f05b6 0xdcc1b6813300c6 0x24a455d84251e4a) (w 0xcc41a687190e3a 0xd5412280b5006a 0x12a41798a330402 0x22bc2cf861f0812))) (q (q (w 0x2ec453880510de 0x67c16a864f09b2 0x24c41c8821026e 0x17bc1578606806b) (w 0x2ee0fe81188127 0x4cc35688d51d75 0x67e5bd8d2c826f 0x30ba0fec4cf09f5)) (q (w 0x3da122cc3b168a 0x199c7a342db855e 0x2ad43668a30869b 0x23221cbc2fd02ee) (w 0x263446a86e1051a 0x3d1c13789f30d82 0x8bc204817b0cce 0x5ee1cb824b029a)))))))) (q (q (q (q (q (q (w 0x11042c88cd50e39 0x4cc6fa8c1107be 0x11fc25e81ad0812 0x1aac38c8eba851b) (w 0x1ab45028eba872f 0x200a1f8c79b0f2a 0x17241f886410b26 0x1dd428a82dd05ae)) (q (w 0x11fc146839711a2 0x8bc2048423090a 0x12f40a6824502f6 0x5ee05c80b7035a) (w 0x3e82122ce011089 0x3d7c169428d8c36 0x18d2169c63b0afa 0x374a1f8c57b0962))) (q (q (w 0x3d02233c6350bbe 0x3c642d6446f8b16 0x327c3ad83df0e76 0x199435e878f1cee) (w 0x187c20483010622 0xb5c16e81ad097a 0x16446088c9e8a2f 0xb7428b83110d7a)) (q (w 0xbec0d684bd0812 0xe644fa45178602 0x166e6be85ab0aab 0x25ba2d6ca951e21) (w 0xe943cf45d5849a 0x1c2623285048d9b 0x28cc31c828d0c79 0xd36070834c851b)))) (q (q (q (w 0x1432389c6ad0ee1 0x1b3431a450d9d36 0x1cae1ae88a48d9b 0x251c10a860d0785) (w 0x1e641468f110402 0x11f4242847f152a 0x22f438787211486 0x102440088ab06aa)) (q (w 0x1cac0d68ea9097a 0x85620483b5097a 0x2a543b48f110b35 0xf0e11787150e22) (w 0x1bc22cdc36511c9 0x1c3e26184c10786 0x216c44b858b06ba 0x187c10a889b0e57))) (q (q (w 0x18f210ac409076a 0x1cbe51981dd0b02 0xf0c374863f062d 0x2f2a1e1c22f0e2a) (w 0x1dc62a6854f142a 0x92c0be84790e41 0xd7423cc84d117a 0x119466684ff096a)) (q (w 0x85610a84090952 0x2b220bdc17b09e5 0x39ca279c40906aa 0x1b4033872516de) (w 0x3bc5f784231f02 0x1c7415789291576 0x22f423c87d10e32 0x22ac44d84bd06aa))))) (q (q (q (q (w 0x6b405a84091002 0x16c63485388ef3 0x2a646ee8df50092 0xd541178289055e) (w 0x9a4286478f8b16 0x1e3c422824b067e 0xd7426184c1067f 0x8bc3b8868b06aa)) (q (w 0x2dc30f84090ef2 0x2f7210ac215035a 0xd7223cc4790952 0x102425484ff096a) (w 0x1194666847908ca 0x240a10ac409042a 0xd7440b84b508ca 0x102410a881f1d52))) (q (q (w 0x3c947408e68842b 0x11e6211848508fe 0x3bbc286c05d1521 0x138c25d84b71d36) (w 0x282c4988479084a 0x1d943b3876d1252 0x12de05b83e90812 0x12f443584091315)) (q (w 0x85432687791136 0x27d450486768ef3 0x16b43b7478f8d6e 0x16b611785af0f1e) (w 0x3d7c0ee825d1661 0x200e7d483168f1f 0x10241da868b0e55 0x4da395c64d0c3e)))) (q (q (q (w 0xdf437b86ed028e 0x11fc23c859113ea 0x13cc6be85b1090a 0x8bc30f8409096e) (w 0x4de0bd83e9035a 0x4dc61d89671795 0x2dca09bc22f097a 0x5ee1ee83bf0b22)) (q (w 0x156c4fa81df1ba5 0x8bc6be85ab07c6 0x11e61f1836c877f 0x187c2048355067d) (w 0x130444b81ad016e 0x1cac09b817b078a 0x8543268779045e 0x12de1118f46867f))) (q (q (w 0x854326868b102d 0x21b210ac33f103e 0xcfe00f8f0f14de 0xa32279c4090a59) (w 0x12947b4452d8952 0x119432685050a06 0x3c9c4b48d7c8d17 0x3334345882507b2)) (q (w 0x20bc41483550f7e 0x85441b880b09e6 0x51c1374215806a 0x236c4c68bc109e7) (w 0x5f412586df0dc2 0x1de61358f1e8e57 0x9da474c0cd1581 0x249452d490d9dfa)))))) (q (q (q (q (q (w 0x187c204870e924b 0x11fc76989c48e1f 0x12f42768517090a 0x13b616b82dd02f6) (w 0xf8c18d89970261 0x1ba455d869d0666 0x1c543888f471c8e 0x1c3c37885930c7e)) (q (w 0xb740bd861f0982 0x10241da84ed05ae 0x22bc204835d045e 0x22dc410883910de) (w 0x9c2276c035042a 0x1b8447d898d1376 0x9c228bc3170dbe 0x18fe12582ff1dfa))) (q (q (w 0x51c37289f51e81 0x1bc6117890d062e 0x28240a389f11e21 0x1adc2d6836b0de2) (w 0x13041e184290666 0x5ec276858b06ba 0x22bc30f8409076a 0x2084117883910de)) (q (w 0xed601a8215116e 0xef21e1c06710e1 0x2a6c5ce43bd81c6 0xb5c1aa858b0ef2) (w 0x8bc43788af05ba 0x2e401a88b71042 0x85441c83b5016e 0x16b622b8b0689db)))) (q (q (q (w 0x25f2378c2571771 0xaac6fd470f8556 0x24361558e548ef3 0x30b2434c32510d1) (w 0x17c4776496983ca 0x262e79e8cc092f7 0x76a4c7c54b1c35 0x38c5ca41db8a96)) (q (w 0x266629d8da8932f 0x25824d0cf3d0619 0xc0c5d6496185e2 0x78e0a681e2935f) (w 0x11aa191c3231e01 0x17644e4446b9796 0x272e17889769393 0x14846258009195d))) (q (q (w 0x178c31d85e9086e 0x37414384af0502 0x34fc1a549eb85e2 0x10c41d4860b0a36) (w 0x128431a845f0bb6 0x146e3268b490bae 0xac24f8cc5519d9 0x3047b342b18952)) (q (w 0xb4e51982d293e7 0x26624e4c1431391 0x3b224cccd150bb2 0x31bc09d4a0188fa) (w 0x12a454e4a0d8812 0x174436b4a1585e2 0x162c4c28aeb0f36 0x348c0cd8a0c8daf))))) (q (q (q (w 0x2a1425e8f790812 0x26644ce8845108e 0x2112520c409083e 0x299e42684091d52) (w 0x9944f08a41133a 0x29be5cb8b2a9483 0x290613289e11482 0x33c27b85b31129)) (q (w 0x2664325840905e2 0x39fa27bc41f056a 0x16ba53ac3e300c2 0x16cc44d45558aaa) (w 0x1d8c235842c94fb 0x1d444d986491252 0x2d5c29c84c101c2 0xd544cb8cd30b16))) (w 0x5ec3b885b302fa 0x187c27b8a7d045e 0x290417f81ad0812 0x8d7))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1491011),(2,92915846799445),(3,6287759922768338584462920419164164),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(20,130868728892618215167950853),(26,9335137967774550909013),(29,74659729681894428019957924),(34,1116985623434682453),(44,7305698876043176247431),(71,6862963503626974257287),(73,140754200232119),(74,8191282197671789592710),(78,8892267488468435869836),(85,155037179535383),(86,124824616366432827151122451),(88,9445746397715736682641),(93,1067456477390913684),(101,1026939476591943827),(122,9335174030110769184956),(126,1139540462862303411),(136,9076798001593970188423),(153,15089819494550180372486),(154,9445818463007429492910),(155,626431815611866742573177839637),(156,139104932782293),(157,1531279404348096532),(164,1333121018059104264),(170,10773132750418941878276),(171,10773348923201055662084),(172,10773348927599370608644),(174,8560118009301302583429),(179,101167217877125),(183,810742502202318980),(184,1026915284316102788),(185,1026919682631049348),(189,62128246087728),(195,262460819745340580137078677510),(200,1387177408666705956),(201,95668787273862),(202,100067236438150),(204,130868507639794965915516969),(207,4169459615997775708196),(212,309518561091926601535249137708),(214,67),(215,4058738588918745473062),(216,34156213174251582665654304),(217,11363649245956354228265),(219,1153060609606910177),(221,9076770979996205957268),(230,1769972931565568044),(234,139104798572757),(236,210014908981327),(237,279807395833728110513388732462),(238,102266259734690),(241,13209201877794769248297),(252,8191345249716175847572),(254,77379554481080115717071007),(255,76473450268042321884119185),(259,108202587359051218980012073),(260,1044936280432255139),(261,563003285574426679),(262,8191178622027722645646),(266,9335173996571569872981),(267,93702007797182400056147986),(268,9150670551779823460556),(289,37783433377473434231472176),(290,9187487473781076394038),(298,262462330902642123870004674578),(305,837769598330101906),(307,486444288784637993),(308,391858251249369095),(310,11363464595622852853780),(317,436896997308817449),(326,9445872502353861918882),(331,26297162157932335384018966),(333,104465954168998),(336,1589797059492610056),(338,101717107875892),(344,139103321890985),(353,13209264911147591983142),(354,15237452002731508555814),(355,126035017979635242799349786),(358,999899184512622734),(359,138555311210687),(360,1121523864994226360),(361,626473226191728011716364353695),(365,136903694672008),(370,37480611392548597437677612),(372,3615953696699328020502),(374,1031425482020004013),(375,9445872508950931742893),(378,1135011022027194523),(389,4612109404625277739030),(390,9076626847213997539476),(399,80273342496835),(401,2150158273491089234892741214019623),(403,125906229469331),(404,887298196832829572),(405,896305396087570564),(406,950348591616016516),(407,124804368744580),(415,34155733378734739530358789),(420,116561924366468),(421,125358017388676),(422,17614035677212176345102210519787421700),(427,762659319474213650280250245124),(430,62128715915346),(433,13826056326),(434,210560637960240),(440,2695489),(445,1711436585126035507),(446,15053020595190753755202),(448,923326993851793540),(450,563012079989522480),(451,932334193106534532),(453,8191327264457878913183),(454,986377388634980484),(455,563003283426680873),(456,119860593524899),(459,15348082927576656674823),(470,1067476821644869837),(471,1139503068325773352),(474,9334863241594775707668),(475,180326282944580),(478,3210102794234831904775),(479,275391486826823672731069969965262777278042013725900841),(481,1116972981668618372),(482,62128715915349),(485,9445872500154570481852),(495,123314603042287727034376258),(504,1153060609606852813),(512,72543814246061062355009672),(513,68916889258320926755881092),(526,563012080257916981),(548,122060287959238),(551,13614260143428863828028),(563,5192923327529889708908190853595304),(565,626472923775629974153975898132),(567,233653805088816),(568,3791295482581694333130565232036894920732606530),(572,1477242805352448068),(573,9224385468831423414426),(583,1477234008655208465),(603,14905478176593420918833),(630,9334863241594775707709),(632,9187527987483609169974),(633,11363464594523139973161),(635,5132066196709482324961351008968745),(636,8264952040787253035049),(641,1153058408905818320),(646,12101573072442370629639),(651,3468267142023198670868),(653,1139547610023633080),(662,9445872502354197463202),(663,1914091971422199856),(676,1531292598890307652),(681,1531292599561445461),(682,500916249433740749382317311395753122725932),(683,22951977047),(684,188022797295667),(693,13429734148748914294828),(694,13429788193594314162220),(695,13429788191944442740780),(705,761166616981053492),(706,1135039063399170220),(707,633901471333153050184327233708),(717,549501281107410992),(718,72846488539933675269521582),(720,30528513261094473547677716),(721,114852565098909483380678705),(722,9335174021311656009749),(726,122060220833975),(729,53332152868905),(730,10921224648302719737864),(731,636377351706831180215142916232),(733,136904097587398),(737,37783433354955438108090450),(738,1085480221950484616),(739,508967237542723601),(746,2150158270771006118239079124811820),(761,277331515939669825596911108140),(763,1139543212245655733),(768,226503556562992),(782,140754200223928),(788,1711436585126035516),(789,37783433323425291303231529),(790,12416524340),(792,636377653311096762276567613588),(799,270246217769156628),(804,32039855016569794759639046),(813,1751936540138848260),(814,3481897),(815,1769950938648330244),(816,1787965337157812228),(817,59156893428488453847937601113900220436),(818,1751958533056086060),(819,1823994134176776196),(820,3318039),(821,1842008532686258180),(822,29319845709414273399291921),(823,15385147558008749203476),(824,188574432215095),(825,11400650838089163833364),(826,14352044320389790793794),(827,4169450593402741030960),(828,563003285574426694),(829,75868507742891839291818125),(831,3318029),(832,14499618272979467206722),(834,3252501),(835,3350805),(837,76473745582598280105418804),(838,170427993727017),(839,1153060608666992819),(840,3350807),(841,3186971),(842,3318043),(843,3350811),(846,3318049),(848,3252517),(849,3984951637365402255380),(850,3350821),(851,1477219165248200709),(854,3547433),(855,188574432346206),(857,3547447),(858,68912756696692826124730388),(859,14942340130748496445506),(860,1783483730447679532),(861,1819512527466643500),(862,1842030525603495980),(863,126035128804232467466305562),(865,1153060607593504956),(866,4612100396326377136148),(869,1873550777609060432),(870,77380587633869427754893521),(872,3137847),(875,508958439100571686),(876,129661795582611912733114394),(877,1441214007192395808),(878,262463237744567271133242507268),(884,3547457),(885,3318109),(888,125906363785349),(889,1481734860644696132),(890,454897650916302889),(892,1878068121400131634),(893,227056735207462),(894,14610298737421724516418),(895,80273342496875),(896,756685010740740136),(897,1026900988382969956),(898,954843394345042004),(899,2271892347914856037619194541916176),(900,1153058408905801936),(902,9335137999111840972962),(903,104465886945415),(905,1950133958419488806),(907,197370726719589),(909,1855536379099578400),(911,990912325216272524),(913,1134987379439861884),(914,1080944183911415920),(915,963850593599782998),(917,53337423429713957579675173856389152772),(918,819735405523927094),(919,77380587498742194661343394),(921,1008886589873487968),(926,68727060865094),(927,810728206269186100),(930,15385071001765033975876),(931,3449189),(932,3481957),(935,3726634162790852771848),(937,3449191),(938,3481959),(944,9445872508950864920789),(948,3481969),(949,14497022085),(952,62129588330544),(953,8892267488468435869832),(954,15385039458423552778281),(955,51177427936563469212387987540404125700),(956,1044935730206638215),(957,68916741540235554669789332),(958,136354073264332),(959,563012082607071324),(961,29319919505397767626555414),(962,55529028624425),(967,9187302803108221173919),(968,1441256892508053536),(974,9482761497897642754217),(975,77380587633869427754893516),(979,140754200223913),(980,633901773527669425848832401556),(985,107607384908447333017559072),(989,7674633757517367353480),(993,25636487227),(999,210563859497047),(1003,125357547167876),(1005,138554573168781),(1007,9445872495206566863053),(1009,1121528813937500375),(1011,1080968925809049744),(1012,1121520016703504543),(1014,9335174030110769250488),(1016,1121528812662087849),(1018,15053034108739421585474),(1020,136901480038463),(1022,1026919682966593668),(1023,1121523864859746468),(1025,202864056565808),(1027,37480722203630075017445425),(1032,1657393389933207569),(1038,1657386791655301168),(1044,131953475838004),(1050,17613609726801645310645872814238875652),(1054,1139529467276443844),(1055,7859141737249454235781),(1061,1657386792527863849),(1066,3468379745758382317590),(1068,860283745827127432),(1070,15385134050509878386741),(1072,8412706192894945697940),(1073,1108001519562064055),(1074,1657386792527724585),(1075,68916889132204192324452500),(1076,32039670540121858879045636),(1078,1477242806694608904),(1080,136349240836228),(1082,3579082725450399875080),(1087,67077793366103),(1094,1441214007326769193),(1100,14647106653327127003140),(1105,1711436585125765173),(1110,210015110439006),(1112,1031445275444158597),(1114,1441214007326769197),(1118,188022797295698),(1119,1139548160517644476),(1120,1139548160517644349),(1121,1107989974287311029),(1122,846777897163497605),(1123,210015110283326),(1124,1540282755446382614),(1125,95118830026900),(1126,114860497212369227316109380),(1127,210013029818430),(1128,3416421),(1129,34156213174253781957345348),(1130,3383639),(1131,1042471547653755157064297357353),(1132,423386198292217864),(1133,3383607),(1134,3416445),(1135,37783433305411993916112928),(1136,4612172460519766794272),(1137,1441214009675595793),(1138,210014909112382),(1139,1032498819066746063026261762116),(1140,120958896709765),(1141,1441220607819104301),(1142,136348636864561),(1143,1013432525396541492),(1144,3210116319878328795156),(1145,1130524467246309524),(1146,77380587570808037050065044),(1147,105015374364819),(1148,1531274456680013844),(1149,3383679),(1150,3137917),(1151,563012083076792400),(1152,47834259382334),(1153,1153060607929073880),(1154,8744711522236567945300),(1155,1153060609405583580),(1156,1182076985717155296462739506147717784069619718),(1157,990910679573217461),(1158,1044935730676441223),(1159,1139547060267884750),(1160,209460992016416),(1161,12950091770787864870978),(1162,8892267487367984693388),(1163,3137889),(1164,4501514514075646296096),(1165,1391646373409366057),(1166,12415565864),(1167,549490835746947104),(1168,37783433282875301464260644),(1169,495451490656903250),(1170,97019765291216014468710420),(1171,107606942186586264648056868),(1172,3416405),(1173,6004048859930054122430744116928548),(1174,76473745681695617137934504),(1175,29319919527919614859722784),(1176,3514721),(1177,2892097),(1178,71335183677961894102442152),(1179,2629941),(1180,1153045214430691535),(1181,210015110414430),(1182,139104060399804),(1183,3449173),(1184,25692699239112873404039188),(1185,7969961822626411634854),(1186,14497259656),(1187,115456917202138919411925036),(1188,29319845709414273399390228),(1189,210015110414398),(1190,228702445502496),(1191,14056927951404959309865),(1192,210014908956727),(1193,210015110283319),(1194,2924853),(1195,563012079989424160),(1196,243207025671061508),(1197,2629943),(1198,1112492474403037332),(1199,12349513864),(1200,76473413518673761124294804),(1201,18740379571081232657989668),(1202,210014103650355),(1203,3137905),(1204,37480832969660160073408558),(1205,136349441753140),(1206,9445872508951536042172),(1207,262470492037476332793191841836),(1208,210021687181425),(1209,9076626847213796270215),(1210,1153058408301519029),(1211,103366442524819),(1212,120960709206197),(1213,8191327264456402460838),(1214,855785096552456327),(1215,12986944723789992796192),(1216,140754468692149),(1217,9999908916),(1218,210014304976958),(1219,136903694934163),(1220,981901280825409620),(1221,828761848916811924),(1222,3416373),(1223,309519165997544756919495245870),(1224,1153060609002676412),(1225,2793781),(1226,9187302805307244429471),(1227,391858251719172103),(1228,9335174030110769184952),(1229,30528992889958886600376340),(1230,16980041909),(1231,563012080526409766),(1232,1107986675685302420),(1233,495447640218402848),(1234,3514709),(1235,1391659019605147668),(1236,9445854487954815623337),(1237,1108004270018969779),(1238,1044936279962443912),(1239,495449840583925815),(1240,1013428677844189343),(1241,3383655),(1242,2941285),(1243,210013231210558),(1244,116010826260646),(1245,210013029646387),(1246,1013432526134640680),(1247,77380587521269540660576461),(1248,1107986675685179443),(1249,15384967400829514850324),(1250,4169459609949992108080),(1251,4612194985665198800944),(1252,76472933903327293913424020),(1253,139100570427539),(1254,14094852755069543628822),(1255,968375087236792486),(1256,118209849352246),(1257,270246217567748128),(1258,3121509),(1259,563000534983172128),(1260,270246217769025556),(1261,208915598639164),(1262,4612100382582146220070),(1263,1121512867863625780),(1264,136901613240372),(1265,1121512867863625782),(1266,210021687181367),(1267,170427993702438),(1268,163281168121894),(1269,139102516609205),(1270,226503556562976),(1271,563000535117430816),(1272,140754468642997),(1273,122060555935891),(1274,307042076661112988414421516332),(1275,9335065929974743187652),(1276,2287612460464636952584),(1277,107606942218116409841975316),(1278,1008928926440472731),(1279,1540284404713799750),(1280,995351048825249833),(1281,1387154318989631508),(1282,3449175),(1283,562997787882020919),(1284,222108462866476),(1285,3449161),(1286,454911396824793108),(1287,3579082725450534092808),(1288,3579091732649788833800),(1289,4501428926438655279142),(1290,77380587534781986662424744),(1291,3726656681889508229128),(1292,71637414930176079903924360),(1293,37783433305410893599178784),(1294,14094924823110485590078),(1295,1387141674270367780),(1296,1603349094557589540),(1297,828762948898160788),(1298,563000536660877332),(1299,196820165501015),(1300,2793801),(1301,139102919516319),(1302,228706002706519),(1303,13209264933137824538662),(1304,1396149973036736550),(1305,139100905914530),(1306,197366028582950),(1307,13134536681430517702697),(1308,4501442454832206561312),(1309,2695479),(1310,1724932539460239410),(1311,68726859505751),(1312,626472922188786644348389629972),(1313,3514711),(1314,1121531562716496053),(1315,10920927384338698674214),(1316,9187334333253415149730),(1317,2150158270771006118239627001348102),(1318,155035032051733),(1319,170427993727014),(1320,1121531561575596230),(1321,194067963543584),(1322,8855464076159572877366),(1323,1540282755446382662),(1324,2287666510258040504352),(1325,2287666510258040471572),(1326,1116971880009097224),(1327,1153058409375523029),(1328,4612235516959716245536),(1329,1333127614860410888),(1330,4169401048307872350216),(1331,8855446061758513061942),(1332,1720571877820776510),(1333,14020088513050473570349),(1334,3514697),(1335,1139547610023395509),(1336,563012080325025845),(1337,227056735150142),(1338,18777495598733614479036194473019252742),(1339,1531279404817883156),(1340,1531279404817883218),(1341,15385147574503235821645),(1342,8855446023275605844009),(1343,8191178623127905386655),(1344,117658348167263),(1345,1026919676791791668),(1346,1026920776303419446),(1347,14020088513049064480837),(1348,3579082725450534387744),(1349,1531305793096949828),(1351,990904628299333777),(1353,990895284665180300),(1354,3547445),(1355,508954592353239062),(1357,262463237744544753136515039236),(1359,74356907868128917054619815),(1360,114861087508179586625601596),(1361,103915996954786),(1362,15385147558010427047996),(1364,34156139337732942207516704),(1365,34155881083315910609518624),(1366,633901771461422352232362950724),(1368,77380587498732848476881044),(1370,10920981453922841731110),(1371,609133602681357522099328319650),(1372,828761849185280148),(1373,3481929),(1374,3136315826187538694152),(1375,136904097587413),(1377,136901949841589),(1378,76473118411300978417803400),(1379,12544222866021097775172),(1381,26297162157928486757777430),(1382,176480005619772),(1384,972894631594008597),(1385,10920927384338228887560),(1386,990895282786042003),(1387,1711436584052031539),(1388,15790975927630359339028),(1389,196823789453382),(1390,963862685744357416),(1391,12138412493203059294216),(1392,4612122917624860950560),(1393,945853788954198163),(1394,117110270582931),(1395,1387176309222187028),(1396,1445708812874547232),(1397,495449841389256742),(1398,1107986675685277735),(1399,9335174030109896540329),(1400,936828446616682629),(1401,105015038664851),(1402,1121531562716471480),(1403,2941225),(1404,990912327162519700),(1406,1153058409375531177),(1407,3984951637365872042066),(1408,1531305793096949842),(1409,14020088513050473963612),(1410,1121531562716471465),(1412,118759605215367),(1413,114358941237381),(1414,122056462196878),(1415,1441184868859117585),(1416,4612194980716792684626),(1418,563012083076808752),(1419,4501514520122959978537),(1420,1153058410315186359),(1421,1720443783642538039),(1422,1153058410315186389),(1423,197370592026662),(1424,2287643989510319243286),(1425,1121531562716569781),(1426,163282174902280),(1427,990910679572062229),(1428,8302025743849005637831),(1429,1139547611433017528),(1430,972895731307806868),(1431,1603336999258464292),(1432,136901949841586),(1433,1612350795784052777),(1434,1130538760897487046),(1435,37783433282889047305846804),(1436,118211795779765),(1437,1860047125082587158),(1438,633901773859715317825550090421),(1439,118757189099655),(1441,210014909112414),(1443,837766848812695697),(1445,1153058409375260841),(1446,1607853794636169276),(1447,1108004270018969747),(1448,180876240011302),(1449,1062975421308764229),(1450,1878056575655616589),(1452,441391250952994824),(1453,9445746394417134698655),(1454,9076694401758298259591),(1455,846777897162416149),(1456,136354543149262),(1457,990895283725705364),(1458,4095582550115855319084),(1459,227055460081702),(1461,508966136084504593),(1462,4169459615997574381606),(1463,7785354762053456511110),(1464,2535581006945081567480293695553577),(1466,563012082606669862),(1467,118759605198983),(1468,972878686729945221),(1470,196820165500998),(1471,202317723697200),(1472,196820836687942),(1473,309521885785527021148983107625),(1474,202864056467488),(1476,1153045214161264721),(1477,9445818456959042117839),(1478,1153045214162190541),(1479,100616656453653),(1480,210013365452862),(1481,139100570427556),(1483,139104798310581),(1484,881479806750528373025441333284),(1485,1108004270019068111),(1488,131955623321684),(1489,131955757547591),(1490,1441185969176182829),(1491,972894631594852533),(1492,4612194984565083340848),(1493,136904298660021),(1495,1612349146516611113),(1496,77380587633861180880781517),(1497,4612194984565083078673),(1498,3210102798083458121750),(1499,999903582626242705),(1501,1107986675685302447),(1502,508954589870039048),(1503,196819964174374),(1505,101167352037439),(1506,101167351193639),(1507,131951059410985),(1508,999900284628361375),(1510,8892344050210917417096),(1511,990895283188695173),(1512,196819360079910),(1513,1139540462862303355),(1514,136349105922089),(1515,180325745983496),(1516,8855464055267173736489),(1517,9335065929974743187604),(1518,1153045214430691423),(1519,7969952822021810364549),(1520,70126147164342885991891080),(1521,1130533264211607716),(1523,1135032458745126981),(1525,76473745654667421699965096),(1526,118209647992979),(1528,508960090045956158),(1529,4612122919274463871008),(1530,436899197338763296),(1531,1396163717401862163),(1532,1531277205727518788),(1533,1585320401255964704),(1534,1080994217999442092),(1535,1153060607593251003),(1536,307041169708493863709275947074),(1537,196823789477989),(1538,1612342547366469673),(1539,8117540287063797440645),(1540,1117015317564457119),(1541,1396183508611162150),(1542,4259921469269469317458582917785848017274126380),(1543,779215654939140231),(1544,123314344747336099095494722),(1545,1603350194404761668),(1546,959367887847833764),(1547,1711436585461653564),(1548,8412706206641659805877),(1549,9335174032860353331369),(1550,972895730905170079),(1551,208915598639163),(1552,1720550987703746607),(1553,1121528813736091831),(1554,210013029539887),(1555,307042983687519092713074475052),(1556,1603336997244936233),(1557,136904768684215),(1560,1121513419298078901),(1561,196819158228999),(1562,13209454077727453339680),(1563,195720318328900),(1565,25636462686),(1566,210013029621815),(1567,7748142940296344128765738736795692),(1568,1878056575655624781),(1569,196819359555591),(1570,136905372737705),(1571,14094897793815267631136),(1572,1477234009393643528),(1574,1333088032240345093),(1575,1026940575633997924),(1576,990909030104334517),(1577,118761684983879),(1579,195720251220036),(1580,210014103388219),(1581,8892262985418564313228),(1582,2271899778577775274351287710793772),(1583,1819512527466668073),(1584,981902380337037398),(1585,8117540287059636330629),(1586,139104865722574),(1587,9335115471767049961634),(1589,3726548577903312142344),(1593,8412688192243149996164),(1594,8892262976071775912072),(1596,4612122919274463854624),(1597,1026940575633998021),(1598,68916815471344631917691028),(1599,2941239),(1600,1616826354777866278),(1601,14942340134597927993410),(1602,14610298741271156064322),(1603,423372453793161254),(1604,1121517267924459668),(1605,170981440864318),(1606,3726557585103036686344),(1607,12987070831177568526368),(1609,9297978721614351212598),(1610,209465354625086),(1611,454893802491346985),(1612,1589821251701473300),(1613,1589797059492626440),(1614,7933050312383834423430),(1615,29319919527918515347783700),(1616,3984951637365066612804),(1617,4612181467719021535264),(1618,990904630581035153),(1619,7859141737249454276770),(1620,194072191680574),(1621,1603350193599430733),(1622,1333157302144147464),(1623,130307430326404),(1624,226506979524625),(1625,170427993702447),(1626,1396146124410241031),(1627,196819158704207),(1628,118761551708356),(1629,1711436586065690677),(1630,1585320401456857105),(1633,1612350795582726191),(1634,9335174032859279851704),(1636,13208697519720171618367),(1637,7969822194544147578920),(1638,139104932864183),(1639,9335065929974743072916),(1640,9445872513900143747292),(1643,4612122900580283072550),(1644,49183585942885490755646020050852397060),(1645,1108009217821393055),(1646,3579091736498750619656),(1647,29319919527919614859411478),(1648,74356907728502485467431047),(1649,118761551495349),(1650,37782510954696409440813088),(1651,972878686729674885),(1652,227055460081746),(1653,9335174032860353593528),(1655,14966907014),(1656,9076770979996205899910),(1657,1108004270019068038),(1658,2535563671855448907461402672087084),(1659,118759605018759),(1660,6678478041342865866792),(1661,34156213124709237045723168),(1662,4169401060405117583392),(1663,9445854490153905987752),(1664,68915560935102388437680260),(1666,125736181203043051744395304),(1667,92368977051688),(1668,1121496924476006559),(1669,454915245585653845),(1670,68725987008597),(1671,9445854497302611009720),(1672,12349218949),(1673,1108004270019092678),(1674,9335174032860353700024),(1676,307042983687519092713074475045),(1677,495449840919633942),(1678,8855504633851362640020),(1679,1724940787072729168),(1680,549501284194697296),(1681,454910297111822356),(1682,1013430876867567764),(1683,197370525368382),(1685,6973648462321869226120),(1686,195720318328868),(1687,4612122917624860639254),(1688,77380587588826833874288788),(1689,1387141674270367764),(1690,170427993702422),(1691,8302007727800557535380),(1692,563012082606710825),(1693,15385147561309096288306),(1694,233650919079944),(1695,990910679573217413),(1696,9187564043776003080376),(1697,170980635361318),(1698,118759605215365),(1699,108210962374533060286029861),(1700,237502900961340),(1701,1544788004340949014),(1702,9150593984538441326761),(1703,1153058408905818332),(1704,1107986675685179539),(1706,972878686260101287),(1707,1013430876733325493),(1709,9335137996365948010660),(1710,1013423728363954335),(1711,828761848916770978),(1712,1121499673456427156),(1714,1013431976714764369),(1715,66498963782545536936198277),(1716,8302030241950336450612),(1717,7969961814929762754695),(1718,2287666511357552099350),(1720,1153058410315030712),(1721,262470492037476332793527459884),(1722,1008928925903593630),(1723,139102718173394),(1724,999914030134444191),(1725,1860055372158091314),(1726,1657386792661942313),(1727,1441205211233591313),(1728,3579082718850914066440),(1729,14497259704),(1730,70126147164355531113824388),(1731,70126147096801536703266948),(1732,9445854497302006997205),(1733,479138177930515798609600180125229056884768),(1735,1950091627557437460),(1736,1400686560898859058),(1737,101166412365969),(1739,9335174021313602404500),(1740,972894631594926228),(1741,762645420148292059982511644692),(1742,1153045214564941905),(1743,16980304085),(1744,118761551708365),(1745,999917878962151559),(1746,1387190602873348146),(1747,170427993726998),(1750,196820836663334),(1751,14497022133),(1752,71335183677961894706487477),(1753,42540427931310390674857142852433633428),(1754,1720571877820973094),(1756,138003609223383),(1758,990910679572709523),(1759,1108007568822436055),(1761,30528992813381748808515604),(1762,1013431976446263501),(1763,202317723713553),(1764,16711876789),(1765,136904768659639),(1766,1860038328989442089),(1767,4058720597062372016160),(1768,136903963369685),(1770,139103052849248),(1771,968378385771675814),(1772,126035018141776923609833493),(1773,9335174032860353724600),(1774,12349145109),(1775,1008928926910234782),(1776,13826056359),(1777,74356907868117922609553575),(1778,128106796458149),(1779,196819964149847),(1781,196819964174423),(1782,1121522215793647785),(1783,15385147560759206117436),(1784,999917878961578119),(1785,77380587633858430155210914),(1786,3136189716049103593478),(1787,9150593984538441351316),(1788,123709958054086),(1790,188022327492630),(1791,3726634146296836177942),(1792,136903694672020),(1793,1396163716931960851),(1794,828762948495523999),(1795,1139547610023649464),(1796,15385147574503101579341),(1797,12349415557),(1798,119989097627488584571437060),(1799,950360688592978068),(1800,7870515798429769397531877688434732),(1801,118759605313683),(1802,140754200223925),(1803,67073900716079),(1804,12544348973408069525524),(1806,193520556802065),(1807,101166412365959),(1808,940942028867029695485570416676),(1809,563003283426680870),(1810,981897982155816976),(1811,26296571794562482562048004),(1812,1139548160517742780),(1814,169880855437394),(1815,1153058409375604920),(1816,1121523865061089449),(1817,130869725246509817381969958),(1818,1153054010859307213),(1821,11363478105322022117412),(1822,61147003104704680988997221355635703874),(1823,1711436586065559597),(1824,1130524467044843668),(1825,210014103625815),(1827,262472003526792244406432153644),(1828,209461126332464),(1829,1013429776952729733),(1830,1585320401457225760),(1831,9335174030110970544343),(1832,9335174030109896794296),(1833,14564368470),(1835,136903760986196),(1836,9482747966750479745108),(1837,1121528263174127700),(1838,1139547611097129129),(1839,16644219014),(1840,2150145887743171664255145149112326),(1841,8412679160296561352741),(1842,6789194545579406164113),(1843,1134986279256858705),(1845,1477231810236170308),(1846,1319590975911280644),(1847,435612606965043339685143058709363996901382),(1848,118759605215377),(1849,945856537733267603),(1850,1657386792662081584),(1852,1720435537305329726),(1854,1008926177124515936),(1856,1477234009930588228),(1857,196819963764774),(1858,999917878962176183),(1859,11363649242107862130708),(1860,9445818456959310561485),(1861,8560118009301034123397),(1862,130306893258900),(1863,3984951637364395507720),(1864,135252212621487),(1865,999917878961668231),(1866,262472305979671137239970709570),(1867,999917878962143366),(1868,8707908163811694452869),(1870,9335174030109896540343),(1871,1153060608667295932),(1872,119989023840511190087385094),(1873,1531279404482338836),(1874,10920927384338698674184),(1875,1711436586065633325),(1876,62128917241938),(1877,1396149973036736553),(1878,1117016417277452433),(1879,202317723607088),(1880,2150158273491163044391432973639684),(1881,210015110438974),(1882,633901773896658352168423358680),(1884,111234383782269894365855753),(1886,810727104273874977),(1888,101167217918116),(1889,196825936961637),(1890,1337624618357661737),(1892,454914145738465321),(1893,1603336998385786921),(1894,180325746081860),(1895,1711436585125773371),(1896,1062977070778040357),(1898,210023566155870),(1899,15385134050510213890067),(1900,13577884562641187070032),(1901,12617996332616565317651),(1902,210014909087799),(1903,999903582089371783),(1904,208915598762037),(1905,8191250685120124018823),(1907,972886931791741062),(1908,7748492796355052470419),(1909,1387164214124453908),(1914,11806154924345126027285),(1915,1603336999258267693),(1917,227055460081726),(1918,169878707732528),(1919,1842030525804879918),(1921,4612068860683289534512),(1922,101166412357777),(1923,1319612968828518444),(1924,1711436585126027349),(1925,15976740392965643886630),(1926,14094924862148047675486),(1927,1333091880732368901),(1928,1387137825308483604),(1929,10920963408737201324040),(1930,243207025469734916),(1931,7305658338148032249991),(1932,13429788191944442880044),(1933,119688268305299409180672066),(1934,1139536064882180192),(1936,98967322140813),(1938,1477228511097069575),(1939,1612349144436236329),(1941,234198726703366148),(1942,1540278906819895303),(1943,9335065932723052249140),(1944,195719848296484),(1945,195720251220053),(1946,981897982156128310),(1947,202317723467817),(1948,1135026966690889852),(1949,981897982156111924),(1951,4612122918174616682551),(1953,981897982156013608),(1954,7231862348606625349765),(1955,1819512527668027438),(1957,972878685924393105),(1958,13134644792563807584292),(1959,6457121613859492298888),(1960,6494042131301458346120),(1961,123155302629472),(1962,1085469776657326242),(1963,783720904035393691),(1964,76472675441733133778714769),(1965,14315123785353289572356),(1966,1031427681043259561),(1967,860288145685758111),(1968,1720442135448633391),(1969,1387164214124494893),(1972,8302039248048468779060),(1973,846777284144092543605989875718),(1974,11363685274753373192237),(1975,1000371018179327175831755505717),(1976,9335137992517187502287),(1977,100067437764742),(1981,945814603091547716935980892204),(1983,1134989028707303548),(1986,227057339318327),(1988,9445818456959310561425),(1989,9150598493086273863839),(1990,197368176328726),(1991,136904298659988),(1992,1589832798251384880),(1995,436896998315450390),(1996,454914145738465302),(2001,999896435800662158),(2003,9187564039927108141225),(2006,123709890871443),(2007,101166412341269),(2009,549499634457231398),(2012,68727060865111),(2014,70124486759215669168898182),(2017,71946493676245762537683182017566621702),(2020,9187302802008508219551),(2022,33551012250549086975377461),(2023,9150611928009725476884)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695792 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2852506c17d1419 0x2856235864d056a 0x107c50a82b51331 0x1c8438980f6951b) (w 0x1c4e204817d117a 0x10a2548c7711155 0x3cb45488a998c92 0x236c46a892917ee)) (q (w 0x102418b86df0dc2 0x1c4c26084c31523 0x30c392471385fe 0x2f1c6738cf701e6) (w 0x2cf416a8713045e 0x2a3450a82b508ca 0x11ae520846b0c9a 0xebe2358265075d))) (q (q (w 0x24a44cc813b1031 0x22f41ae8719103e 0xad4204841f097a 0x39b40aa471388d6) (w 0x1a8c35981e917ee 0x142455e87150042 0xd5419b813b1a46 0x33e20aac409132e)) (q (w 0x2de407987a100ce 0x1304548823301ee 0x2cf440f82d506ba 0x24040aa88191332) (w 0xad42328b2b0bba 0xbfc38988170c9a 0x994235880f075e 0x556204841f042a)))) (q (q (q (w 0x18e431e861b0e19 0x212400243af9466 0x152c2a786b488d7 0x315c002461b800a) (w 0xcdc09d87110e92 0x14fc30d46a38812 0x3aa444b461b8812 0x212472e8ccd1156)) (q (w 0x30ea35ac409000a 0x225c42e84bd0f26 0x142a8854f1066 0x55435ac6b50812) (w 0x1c4e15b8e2e8e1b 0x55430d870d0c9a 0x18c407586088e1b 0x2b140b189a90076))) (q (q (w 0x228400246318566 0x186c20f86310d46 0x78a0aac1550e1a 0x3e2a30dc9b30cba) (w 0x1141da46318992 0x26741dac155115e 0x1c3602288208d47 0x1a8e0aa86a3109d)) (q (w 0x21767af8bb714fd 0x353250ac3e31c8d 0x2082520c41f0876 0xed45208a8d8b66) (w 0x29063518155113a 0x2a4638a8f0b0e15 0x22bc3868a0d0d45 0x17dc4534a0d82aa))))) (q (q (q (q (w 0x22dc52083b5141a 0x11e41be43b582aa 0x184388866b1576 0x10f43248abd0852) (w 0xa5c20480e101c6 0xd541ae817d0982 0xbfc43788af0812 0xed4117817b0d46)) (q (w 0x29d41b9429782aa 0xafc07f43b586da 0x22bc14b870c81ff 0x414094415582aa) (w 0xafe4928318852f 0x85223cc61512dd 0x1e1444a46a3933a 0x211c5428aac8e1b))) (q (q (w 0x192c27b89258812 0x283620f82b51332 0x206407183371211 0x294506881b101a) (w 0x266425e8265035a 0x2492484c41f056a 0x192c4cc89091f2e 0x1b5a484c2b5083e)) (q (w 0x16cc533492582fa 0x28341ae881e941b 0x242620484bd1212 0x514124817d12c5) (w 0xad41788b931ac2 0x13dc44d822f05fe 0x1a8c4848817108a 0x13de0aa80b5042a)))) (q (q (q (w 0x20e401a8137116d 0x213a09bc82102aa 0x208409b899d0b66 0x238a09bc4f7113a) (w 0xfbe09783ef15d2 0x2ac227bc06d01e1 0x5f45da46a390c2 0x4dc15a8a6e90c3)) (q (w 0x1dd45164215842a 0x13b401a8337116e 0x242610a88391042 0x234447d8b910a29) (w 0x229a4b1c6ab0d52 0x1a8a484c2151212 0x38a2351c2f10952 0x12a468e81210cf6))) (q (q (w 0x2d4351864f05e2 0x19ee484813702aa 0x1402351cfa30599 0x1d5416149098c62) (w 0xb0e390871d0d66 0x4dc33d85f70069 0x14e40248f14806b 0x1d8c506c9b31676)) (q (w 0x156c33b8d7d05fe 0x73c280846707b2 0x162c254852d096a 0x2e42a3835d06aa) (w 0x102441c84ed016e 0x8bc33d880502aa 0x4dc4108035116e 0xfd43be4035842a)))))) (q (q (q (q (q (w 0x5b42bd80851212 0x73c558863d0242 0x12a429682f11302 0x55405a8035100a) (w 0x1f4c33d8215026e 0x84c1694035842a 0xbdc2ef89c9025a 0x1b7c3b18317077e)) (q (w 0x21bc30f884f141a 0x2084117850b100a 0xc5a042c3550fa6 0x21417f89970e56) (w 0x162c1ae84b50982 0x1024276817b0a8e 0x19ec43788af016a 0x193c45b8821045e))) (q (q (w 0x12a405c80b7006a 0x8540aa8839026e 0xddc30a8470810b 0x24a447d8a6d0c8a) (w 0x3c3c35586a90d62 0x21547138025003e 0x3c3a169c17b0812 0x10f4324801f164a)) (q (w 0x265c43080a51c4e 0xbfc0bd82d30982 0x102430f899d109e 0x21bc45784d902aa) (w 0x193c45b8821045e 0x99410a8137006a 0x36b44724035810a 0x165c6458cb2810b)))) (q (q (q (w 0x9745a3413785fe 0xb4e5a5846a842b 0x12f41f48d1f1875 0x152c2a688971156) (w 0x1ad401a43bf800a 0x146ea8eb488cf 0x1c4c662853f0bae 0x13643268c4508ca)) (q (w 0x119e01a82b708ce 0xd4169864b077d 0xacc5cb8dda85a7 0x2fc44558582877f) (w 0xb4c17f82650812 0xb4e01a8467077e 0x99416988970b05 0x3282169c03508ce))) (q (q (w 0x22841f48355066e 0x152c2a788971156 0xb4c29f8541000a 0x16940aa42d3806a) (w 0xd416984670566 0x8ac11186bc82ab 0x22bc02280348567 0xc44573403582aa)) (q (w 0x125426484fe808b 0x17642f3829c82ab 0xefe067898a85a7 0x119e1788bff03b9) (w 0x25a2235c2d712d1 0x23443314471849a 0x2b8a276c14d131a 0x54c3bb4501882e))))) (q (q (q (q (w 0x3622296ceeb04ee 0xfd427e45478c9a 0x12642558f428b4b 0x12ae7c884e88933) (w 0xa7a331c0390871 0xc6a33bc141027e 0x12de5048319096e 0x19ee03c80db0241)) (q (w 0x133c35ac08b0259 0x4b41e4809e8e57 0x7dc0b947778116 0x10fa42ac1bf1d16) (w 0x83c0ee46af8d5e 0x24261158a08841f 0xc72296cf470a59 0xd2a484c3191212))) (q (q (w 0x7247a349698742 0x3c5a25bc4b71212 0x934138490980d2 0x27260648ad49317) (w 0xc72506c3f51311 0x290616e827703c2 0x299e49c87df1e75 0x29be16e822b0c7d)) (q (w 0xca253ac22d034d 0xd041c880150032 0xcb421b4a9d868e 0x540078c7b0032) (w 0x3bd40d34aa78722 0x352c36889cc955b 0x273625e82ff1b4e 0xc7418c82fb18bd)))) (q (q (q (w 0x1ba43568aac955f 0x196c34180bc955b 0x8c137465b835a 0x7c32d46838cb6) (w 0x2ace2088eda9563 0x110255ec5d304dd 0x2b0632d89590822 0x196a012c025067d)) (q (w 0xf5427e433f814a 0xd1c7258aa715e2 0x105421c8343006e 0x26a553c4610866) (w 0xca44fb4ac5810e 0x3c00c8391065a 0x24e43b083f9002a 0x193c23084a10a0a))) (q (q (w 0x1dd459382769593 0x1a0e3418d32959f 0x360a56ac34b13ed 0x156c5a94ae7855e) (w 0x12a449c898895e3 0x6ca57dc2d50796 0x92c0d94b079dfa 0x2c9e67f860a9627)) (q (w 0x2cae20385cf1731 0x1ddc09289fd0259 0xadc6b847778112 0x34fc657843093fb) (w 0x174c4ff4b3d8c6a 0x1d0c54a88d50366 0x24b43014b418e9a 0x2f4457b8ad2968b))))))) (q (q (q (q (q (q (w 0x118c15b8aee95ef 0x176c2fd8b3c9693 0x173c6a14b3d8bae 0x2c9a149cacb0526) (w 0x9da565c463056a 0x5f45e84b2792aa 0x53c19d85149697 0x26cc5768bd096a7)) (q (w 0x128469f8ad496af 0x2da6231809295ab 0x25b45f585df1b61 0x14ec2b88cd10fda) (w 0x25b616a8da48fdb 0x2b5257ec46315f9 0xfcc0fe4ad58bc2 0x1b343ef8ad483fb))) (q (q (w 0x36cc6cb4ad58942 0xcb25b9c45f0942 0xbbc23343918722 0x119e12081c485df) (w 0x1cfa5bcc21d0635 0x29d25bdc06d00ce 0x2d47204a7580c6 0x2de25c3c4ed0c6a)) (q (w 0xb2c0924b798602 0x2e4611c81dc8597 0xd72559cab30cb5 0x12f41aec87f0b96) (w 0x2e5603380ee90ff 0xc725ccc24f0179 0x8e43bb4b9d844a 0x2eb615389a0973f)))) (q (q (q (w 0x4f409f8e650035 0x6e00b800d0026 0x37aa5dac0e11c19 0x153476c4bb78a9a) (w 0x104478a4bb98a96 0x2f2e17d8a9a9783 0x10ca5f2cf0f12b1 0x17245a14be981a2)) (q (w 0xdb41cc8c2697d7 0x53c0144bef986e 0x2fc629082848053 0x75623181d51639) (w 0x754546ca8d1139 0x2ffe1ae881e83ab 0x30b621d881715ba 0x29f444a8ec51569))) (q (q (w 0x30b427c817d0b66 0x7560ea8a8d0c96 0x22f42228c431781 0xd545c387190ea2) (w 0x310c0308bc094fb 0xc3c0d388bd088a 0x1ab446a89b31df6 0x5343a687431682)) (q (w 0x196a546c4bd06aa 0x9dc5e8824f02fe 0x230454a87550366 0x27fc2f087210e3a) (w 0x12bc0688b2b086e 0x2d4c69683310ab6 0x5341aa8a8d0a2a 0x229c41088390a12))))) (q (q (q (q (w 0x29f2460c035113a 0x29f6198855b095e 0x14545a98d2d0c96 0x12f41ae8a8d109a) (w 0x20344238509029a 0x23046e58845104a 0x28f44db41d583aa 0xecc75848c1881e)) (q (w 0x30dc7a18153066a 0x206c2ad85770a26 0x25b447a4a3d8a12 0x230451e84af0c7a) (w 0x273477d86c10e86 0x2b7440c850905fe 0x23d6125843b102e 0x5f45a58c7f149d))) (q (q (w 0x23d42d9889512db 0x16cc40548f5835a 0x1d8447a882f147b 0x15142a1864b08c6) (w 0x2d4c53e48f583aa 0x12f45468c291a5a 0x20944068509029a 0x167c47a84f1108a)) (q (w 0x150c32584630126 0x14120eac1d50a8a 0x151623084a115aa 0x69c614836b1af9) (w 0x26cc35688d10ec6 0x8bc51387590ea2 0x208445b814d0b16 0x2b242a2864d114e)))) (q (q (q (w 0x2b242a141a783aa 0x193428d8b3d0a8e 0x75425081a71072 0x213a0eac9f1034f) (w 0x2274410827b133a 0x7541aa81a70c96 0xdac32c81d486d7 0x257431984328a8b)) (q (w 0x118c15a8a450bb6 0xdac2a1854501ae 0x2f4a0d3c1a703aa 0x282418b864305aa) (w 0xf742ad85610d6e 0x35f42d58e4307c6 0x1d5437487630f2e 0x162c51387591366))) (q (q (w 0x229c41088b7045e 0x1934327886f115e 0x69e0d384a103aa 0xfac03182a109d1) (w 0x20320eac12f045a 0x1dd44a642a185fe 0x2d9419a8bee86d7 0x30f446786471202)) (q (w 0x1d0c376835d06aa 0xcec75845459df6 0x37ac2ca8bef066a 0x3d8c2a287950ea6) (w 0x3bec36086ed0e86 0xbfc4e688c106ba 0x14241aa824b097a 0x11de23b84b28a8b)))))) (q (q (q (q (q (w 0x48408c83a309ea 0xfa45dc44f58142 0x174c4cd45479156 0x18ce0a683371b86) (w 0x230602a83d106c5 0x233e6eb85e908a2 0x25ec17b84b50c8d 0x154447248f58536)) (q (w 0x11342698de0929b 0xa743e685e90896 0x23ec47a894d05ee 0x225c45585470ec6) (w 0x17c42a68ccd1ca2 0x378a3e6c45d055e 0x253622e82af0be2 0x5d42a6854f15d5))) (q (q (w 0x14d253ec94d05ee 0x12d4224834f1a4e 0x153c2a6855114fa 0x253417b817508ba) (w 0x1e4c46e8ee08a6b 0xa7c12b883311ea 0x11743e688b30a6a 0x22bc2f8854d055e)) (q (w 0x280c21345359092 0x14d629a888a8f9b 0x32ea41ac1771069 0x3c6c32d494d8ab6) (w 0x22e2501c1ad0cc2 0x190a53ec89f0ca2 0x2a5447d878d0b46 0x92c138863f0d82)))) (q (q (q (w 0x133c2d245a38c1e 0x133c6bc84fc8b4b 0x5142838524956b 0x19743aa81a10a66) (w 0xe761ce856a95ab 0x1c403589870e09 0x1134269836295d7 0x6d47184b2b8896)) (q (w 0x1ac382825f053e 0xab42f782db00e2 0xc140c18fb2967b 0x2d4e24a84fe9683) (w 0x2e1e41580351059 0x7140de851d02e5 0x1fbc01a87ea8a3b 0x2f064688c369773))) (q (q (w 0x11325e9c337186d 0xd44c44c2d8be2 0x541b1498998c2 0x132c0584c2f878e) (w 0x2d4e2638b528163 0x2cd2481c4cd1205 0x191a59ac6350bae 0x391a61cc4bf0b22)) (q (w 0x18f2625c2e105b2 0x235c3ca4c558cb2 0x22b42c58b150f26 0x13ca46bc55d0a12) (w 0x2acc5604c5785c6 0x2b0606e8d249567 0x317e195832d088d 0x90e17f860f0485))))) (q (q (q (q (w 0x31a642180351081 0x15be35e875f0add 0x1ab454a8e3b148d 0x20ac5e8814d0eb2) (w 0xa6c461824902ea 0xabc2f782f71662 0xc6c5bc846a98db 0x34b436f83350632)) (q (w 0x12f45468efb1852 0x31be30f8289029a 0x12f423e8efb0e35 0x31bc4158bbb05de) (w 0xabc2f787eb18da 0x21ec30f8e591102 0x1194328897485df 0xb544c182808e37))) (q (q (w 0x1fac186497584ca 0x9944c185ef055e 0x6842f18aec861b 0x2bb616a83150c6e) (w 0xc5c0d9821d08e1 0x1b0419a855b15da 0x30a469686df0d52 0x31b41778a8d1df6)) (q (w 0x345443d814d0512 0x3a7440985ef1cae 0x39641578ccd10f2 0x3974186882b0b3e) (w 0x21e472b84bd110a 0xabc4428ccd1d3a 0x6cc502855885df 0x3bec46386c10f2a)))) (q (q (q (w 0x31b4186882b05be 0x7947878b98866b 0x1a1c2b58f1118ae 0x122435b837d0eba) (w 0x1b043138cbb0902 0x183c16f87810d52 0x2d9c5e28efa88e3 0xcd451f859508e2)) (q (w 0x20ac157887d10a6 0x12f4177859f061a 0x8f40ae870485df 0x1c3c14e8a4904be) (w 0x150415785ef0fd6 0x2434745870482bb 0x97c12e82991eaa 0x7d405042998fd6))) (q (q (w 0xfac3d58073038e 0x57c43d433587b2 0x1cd402d8b57038e 0x12f41aa84e91422) (w 0x17bc0ae8299066a 0xabc17788130a82 0x4bc78287aa866b 0x1fac7e487c488e3)) (q (w 0x11c470587048ab3 0x11c411e833488e3 0xa6414f818d0ab2 0x17bc157854102ba) (w 0x24a0aec2ef1026 0x21e214cc4650ca2 0x1c120aec29902ba 0x261c3b580f71ad6)))))))) (q (q (q (q (q (q (q (w 0x57472b8877055e 0xbbe55b887682bb 0x15ba19ac2df062d 0x35f42d5814707ce) (w 0x6bc35487630342 0xc0414d81750df6 0x21f44e282f705f6 0x12f417743e7845e)) (q (w 0x21e45d083e7096a 0x17bc3f58885199a 0x2204186882b055e 0xbbe59e881302ba) (w 0xa6c12f8b770e09 0x3dc17b802d053a 0xabc2f7838501e6 0x220459e8813045e))) (q (q (w 0x20ac17782df02ba 0x21fc43c42ef861a 0x220417784651cae 0x8bc1c2415d82ba) (w 0xc3622c8fa685df 0xf9e1bf83a10b39 0x2ee2238c53b1b09 0x8222acc51b1c0e)) (q (w 0x50476042098a82 0x1cc1234141827a 0x4c0e881bf1f7a 0x4fe0eb813f027a) (w 0x6e10d82330035 0x1c920e8c7850e05 0x1cfc3f2841d0fc6 0x4c22e85ed148a)))) (q (q (q (w 0x27420ebc017001a 0x3400b872d055e 0x86c78142478026 0xb441048aeb0b3b) (w 0x5f43ec82b7135a 0x75c39287f31c46 0x291439f8247083a 0x4c00680170fca)) (q (w 0x287a0ebc45d0bda 0x1fae0a682ff1236 0x14ec2a087030e02 0x3400b841d0e4a) (w 0x246e16f87e50026 0x1f740a0c2b50281 0x75e12381d71236 0x246e09e82b51725))) (q (q (w 0x8bc2c5852f0da5 0x5c29f87011d56 0x14be17f8013001a 0x1d8c22489b31d85) (w 0x6c4e28e75096a 0x1c0c400858b0a86 0x14bc009800d002e 0x33ac30487f31002)) (q (w 0xbfc22e85ed1c0e 0x34009891b0e7e 0x69200dc247002e 0x19743aa87691d72) (w 0x162c0be8eab0da6 0x1cfc17f8801045e 0xadc38082471236 0x14be00b8013001a))))) (q (q (q (q (w 0x14bc727853b03a1 0x1cfc00d82b70e02 0x91c0eb88091236 0x4c006801708ba) (w 0x3aac63f8b4a8037 0x3bec16f860083a3 0x1fcc10d84bd0a8a 0x1f6415b8c450412)) (q (w 0x1fec3f282ff03a2 0x17bc157867683af 0x4c00680170e5a 0x6c3f781d70413) (w 0x3400981410e7e 0x39ba0ebc805002e 0x293c5fb8eab030a 0x1e3437486b3152a))) (q (q (w 0xbfc307824b0c4a 0x15c440482df0412 0x1fdc29d85250ab6 0x1f940a1813d03ae) (w 0x50439f801b0fde 0x5c0068013100a 0x1fcc2a28702827b 0xadc09f85590a7e)) (q (w 0xa2400d87ef0ff6 0x1f94104841d1012 0x4c40281410e7e 0x4f44008017001a) (w 0x1d543cd80848037 0x5f475586d30d66 0x82417f801b0e02 0x4c0a0873f0b16)))) (q (q (q (w 0x4f44008017001a 0xfec6e2400d900a 0x5e54e834a8027 0x39aa00dc4a30861) (w 0x244c262413d8736 0x5061fd84fc827f 0x50e21c847d0c51 0x11320ebc4bd1d29)) (q (w 0x104c2f885ad19de 0x143c0a1420988ae 0xd4c1b641438662 0x36641a54247996e) (w 0x4fe2ca813e8a5f 0x1a2a2c6b3149d 0x1e12580b70172 0x49a2acc0b71d41))) (q (q (w 0x256224809507a2 0xd8a1e8c47d1605 0x2e1473a4601878e 0x1f9664c84e28cef) (w 0x23323fbc30318b1 0x1b1a3fdc3330ac6 0x10e230dc6c10c36 0xe8c27f48018946)) (q (w 0x183c22785aa900b 0x13fa466c55d0b16 0x246e26389138926 0x26c24d6c4a31581) (w 0x117443849b188b6 0x34196832b089a 0x27442f6887093a3 0x2926241862693a3)))))) (q (q (q (q (q (w 0x10d23fdc48b0ff5 0x121c3bf4a8d88aa 0x2ade24384e28eff 0x3182560c47d18a1) (w 0xe041c389d110fe 0x2e9a575c00d071a 0x1c145758e7d08be 0xcb419486ff0b06)) (q (w 0xe041c389d118c2 0x2bb6132800d071a 0x30c2167c2cf0539 0x2cf60068329065a) (w 0x274459e8989059d 0xaa41c38381071a 0xcb42f782570bd6 0x39f2167c32f001a))) (q (q (w 0x262439184871756 0x274459e8705056a 0x341c683870702 0x192437983b48bd7) (w 0x130420480e301c2 0x17ac1ae8a970986 0xb3c396835502fa 0x2bb43808b3d0e0a)) (q (w 0x2744630831f0dfe 0x341c68381070e 0x1cfc18f841c859f 0x318401a8723059e) (w 0xe341c3838113a2 0x1bfc00243b5801a 0xe041c389d118c2 0x14a22f5c00d071a)))) (q (q (q (w 0x2d8a2c2c16f0b0a 0x119404946f383e6 0xa6c17b838495db 0x16140e78193055e) (w 0xb7c1178d39189e 0xed439685eb0e02 0x1cfc194832f0b3e 0x318401a8723059e)) (q (w 0xe341c0838713a2 0x117c4fb42cf801a 0x117c00d43b59cfa 0xca42c58a3f1cfa) (w 0xe1c4e88c61065a 0x1c14006838d0702 0xed200dc723059e 0xca41c6801b15d6))) (q (q (w 0x341968381070e 0x32e200dc2cf0e0a 0x162c6f342cf88c6 0x6e00d8870876b) (w 0x112a2c2c4611001 0x28a476645eb8996 0x2bfa400c409084a 0x27de31185cb0b92)) (q (w 0x28a606180d30e4d 0x2bae03680670e4d 0x2bfe03580710e4d 0xdcc5aa835910d1) (w 0xb9259ec33706ee 0x10d2160c2c10c1e 0xa1c5a5cd991bca 0x17342e98b3696ab))))) (q (q (q (q (w 0x6ca13ac67304ea 0x19ce4c688dd15ae 0x30d256bc12f161d 0x2dcc3d44b0f8a12) (w 0x234449347a988be 0x14bc61849279252 0x7dc09a452f88c6 0x39d209ac1cf03da)) (q (w 0xf43314b37845e 0x2841e680988cc7 0x2d5e11781a0879b 0x29625b1c4d11b7d) (w 0x2ba456b4a5985be 0xd541494ae987d6 0xf6c3c1429382fa 0x104c54644bb8976))) (q (q (w 0xdb462984e28f07 0x2dce24f8e88951b 0xbd608d82f50241 0x2e16328853b0c15) (w 0x13ea5ccc4c71b7d 0x29125d3c3f30ca2 0x134454e4bab88ba 0x2eee24d84329773)) (q (w 0x2d1629d864b1689 0x3ca2c2c0d10b09 0x313e1578bc588c6 0x360a628c4cd1d2d) (w 0x320c35d4c6d88ca 0x12f463c4c6f96f2 0x11f44c1843298e3 0x2a9c3eb4c77883e)))) (q (q (q (w 0x1e8c4c185850242 0x1da4312881105aa 0x107c3c9879711ba 0x20923ebc8310aba) (w 0x183c4a886450ff2 0x1f5c46e83d0954f 0x20c43078aa70f26 0x34da1e8c5e9096a)) (q (w 0xbfc1c247d78682 0x1a2c0aa8a66954f 0x1a2e231864d0942 0x13fc28283f911dd) (w 0xfe41f98d6894cf 0x23ba63cc46514ce 0x31e4477c503094e 0xf12533c46514ce))) (q (q (w 0x299c41b8503096a 0x2a5a63cc61d105a 0x1bf44128bb502fa 0x200419983390126) (w 0x160c4058837104e 0xf1426084c31066 0x20b42328a67106e 0xf1663c83d90c3a)) (q (w 0xf161e28c6d1055 0x128c3eb8f6909fd 0x1c2254bc46501a2 0x15745d483d90946) (w 0x1a2c41d8a971062 0x24745338837045e 0x2dac3d14a97878a 0x3cec28183f51506))))))) (q (q (q (q (q (q (w 0x20dc25384971ed2 0x20ac1e2891d14ce 0xf645d44a97952e 0x20c42ae8a970e12) (w 0x299c41b891d045e 0x3c1c0ac43c5878a 0x840f38cb305b2 0x6940d0837b0c52)) (q (w 0x1d9435986ad11ba 0x5f411788650ede 0x330c2e88cb283cf 0x840ac869f0cca) (w 0x1ab44d981a50342 0x8bc3b787630d66 0xfd479d402182fa 0x8479b415987f6))) (q (q (w 0xf64285883305b2 0xf640f38565154e 0x86117850b1066 0x209401088ef0e11) (w 0x1c4a010c4650126 0x11f401041e78a7e 0xbfc36b84b509fe 0x20940f3880b02fa)) (q (w 0x14ec41b84650126 0x18746368b868043 0x260c3d4437b9076 0x20ec4168b87006a) (w 0x1122314c53b0042 0x132c6d185030c02 0xbfc2cd471388ca 0x18f431a82d50c1a)))) (q (q (q (w 0x20ec7978f3b0af6 0x23be1e384488b37 0x166a27dc4cb09f6 0x8bc3148b530e26) (w 0x14ec41b80211076 0x24c41281e71016 0x38cc3cd402188ca 0x8bc75986d716e2)) (q (w 0x20cc4138a67106e 0x20b40f3880b02fa 0x209417f86030bda 0x79e01084650126) (w 0x20ec5c3868b0f7d 0x8430185ed03ce 0x3a0c4f3402188ca 0x1e8a0f3c58b02fa))) (q (q (w 0x1da42c58dc71ce2 0x202c232891d0f2e 0x1acc3ca875303ce 0x20ec17f8eb30f36) (w 0x8432888370c9a 0x73434c813083cf 0x1d8c16c82e11b8e 0x162c539838512ae)) (q (w 0x5d40bc8bc3045e 0xbec4c7459b9066 0x3acc72183dd0602 0x1d8c3cb8d7d0b56) (w 0x166c29c89b30eaa 0x8bc2c5882706aa 0x3dc6b589d08b37 0x166c41689870ed6))))) (q (q (q (q (w 0x2784615853f1016 0x119426c81e7104a 0x193441d8651106e 0x129c6b340218042) (w 0x2ecc3d141e78706 0x71c01c80f88b37 0x299a314c0710436 0x1a6641b868b8ca2)) (q (w 0x20a2389cd27175d 0x278417f87130d16 0x183c0108831123a 0x5f461588248d17) (w 0x194441b8717177e 0x8441884650c16 0x70c0a2819e952f 0x2a5c40580710c52))) (q (q (w 0x157438b8bbf02ea 0x182c32888371052 0x8441884650d16 0x2e1c2508d3e8c53) (w 0x193430185db0bda 0x18a623286291076 0x1a2e41681a7170d 0x17e42f08cdb0f7d)) (q (w 0x2d4c79d8bb10c52 0xdec15b868b09f6 0x20ec23280210c9a 0x1efa1bdc83b0952) (w 0x18a42ff83c5878a 0x17e623e837b0042 0xce07c80330141 0x8b43d1806d07fe)))) (q (q (q (w 0x86c2328c451016 0x8bc6a2880a8d17 0x1a2e232868b106e 0x119407c806d0b35) (w 0x157406685f90d16 0x841bd847d1062 0x113c2d8459b8d32 0x48411883ed05aa)) (q (w 0x1574036802b0f46 0x1012015c60f019a 0xb5447481210102 0x8bc12185051272) (w 0xac07c89e10bfe 0x18a4010883108ca 0x3342cf859b06f6 0x14442e785c28057))) (q (q (w 0x8c658187870e8e 0x289c1a78df91059 0x84418871716fa 0xcc3d1440586f6) (w 0x2c541ec83ed0436 0x183c20284b51a42 0xac405891d00e2 0x8441884650aba)) (q (w 0xfe4384402b86f6 0x1a621bdcf3b0067 0x841e2402b8056 0x2e1a1e2c4ef08fa) (w 0x10ec1e2883b0942 0x132c2538f3a878b 0xf1623983c5105a 0x18c4168a171055)))))) (q (q (q (q (q (w 0xd2c3d184c70b0a 0xf641fc83ff1e76 0x194440585051272 0x844188465188a) (w 0x2792202c3c50056 0x20dc581878111f6 0x84418860f080a 0x35ac47c882c889f)) (q (w 0x2d406089830e7e 0x20944f08f8f01ee 0x2c0c3c3893f089e 0xac2328405106e) (w 0x101630780211062 0x1e8c5418b6b1015 0x260c39f806700d6 0x11947c780f70182))) (q (q (w 0x157401589e10042 0x10ca015c0211062 0x8423280d107a2 0xb8467a43d1878a) (w 0x271c121859105b2 0x183c58b82ff045e 0xac1e8882b0aba 0x8441884b5080a)) (q (w 0x1efa015c8271066 0x160c4168405899a 0x20ac015880b1066 0xdea015c69907a2) (w 0x19345c38b530996 0x11941e2802b1076 0xdee015883b1592 0x1b343ef86191e75)))) (q (q (q (w 0x8423285051272 0xac41d864d078a 0x10145c3437b86f6 0xae015883b06f6) (w 0x8cc5d4437b9a9e 0xf6441b88310aba 0x11f428180210f46 0x5621e2c37b0056)) (q (w 0xac28183c5092e 0x180a0acc83b06f6 0x2e1c2f687a70a86 0x566010846502b2) (w 0x56401584a309fd 0x1cf20acca6708ca 0x27821bdc449069e 0x37aa1e2c91d1666))) (q (q (w 0xdec41688290e2e 0x194441b864d1076 0x119401088310056 0x3047c7402182b2) (w 0xbfc58f87128057 0x24740be858b078a 0x10446c8415993c2 0xa8a1bdc2531c06)) (q (w 0x14c40ba834f1356 0x302c38943d18a66 0x2ebc3ac86b302fa 0x113e17f8924880b) (w 0x2e1c43f8b49106d 0x13be51e883b0876 0x34542cdc87f106d 0x39742cd45f99076))))) (q (q (q (q (w 0x2e1c2f785f9034e 0x20922cdc83b0876 0x1fb2277c59b09de 0x21fc41b864b095e) (w 0x20ec21d8b87034e 0x20b2277c4ef0c5a 0x166e41d84ef1b3e 0xa742f4845d1655)) (q (w 0x20943df82ad12fa 0x20b42f682f705fe 0x2c2462f45f989de 0x117415b8e0b13e6) (w 0x20b42f687dd08fa 0x373c3df84b509de 0x18661f4858b0bf2 0x172c4b783330849))) (q (q (w 0x24a447d88e518b2 0x8ac11187370e6a 0x12fc5fa8cfb09d6 0x18a61f4858b1b9e) (w 0x20ac41988270c32 0x39c22cdc5f90b36 0x4bc3d1845d056e 0x2761fe809c8bf3)) (q (w 0x166c41b864b0f4d 0x13bc416883b0bf2 0x20dc4148b368b37 0x1acc3a98a2e8bf3) (w 0xd3c79389e08c33 0x20b42f686070892 0x1a2e2cd880b09de 0x1a66277845d1059)))) (q (q (q (w 0x1a2c366c4b5089d 0x17e43b189b313c2 0x181c5a288371052 0x166c40585ed0d32) (w 0x1a2e41d84ef105a 0x20944f0817511e9 0x25ea389c44f1b6a 0x3c9c0ba882513c2)) (q (w 0x12d4224834f0a72 0x11744d988fb0e26 0x20dc41485f90ec6 0x13bc416868b0c96) (w 0x17e62cd880b1076 0x20b42f681590c11 0x150c41b883109de 0x20b422e85f90b36))) (q (q (w 0x1ecc613415989de 0x5245fc8bd3161e 0x24a446889b30e76 0x1bbc3768abb0d5a) (w 0x1d0a0a4c5090dee 0x21a44b78511058a 0x53c1f0880706b2 0x31ac0f0837706e6)) (q (w 0x5f428489f90292 0x1be477b82c08293 0x279c4e986cf11a2 0x2522160c50904a6) (w 0xb043358f2b1822 0xd3c1b4844d080e 0x2fba160c833104e 0x234453683191dee))))))))) (q (q (q (q (q (q (q (q (w 0x1d643a887570dd2 0x18402e82c10a6e 0x20cc4138bf50292 0x16542cb817d0a12) (w 0x21a20a4c2ff080a 0xb0609d842d090a 0x279c54684dd1375 0x23ec55d873706d2)) (q (w 0x1c444948a910d66 0x2d416087150e16 0x16c030805d01e2 0xbfc202859502fa) (w 0x12c42bb8b348583 0x28ac22484d31e76 0xb141a78b58858b 0x2a0c0a487bf0582))) (q (q (w 0x27846cf817d1056 0x14242cd880b1066 0x192c2cf85f91062 0x17b40ac869919d6) (w 0x52641d84ef105a 0x5260a48021105d 0x138c39a88fb1685 0xfa40a4860f090e)) (q (w 0x121c2048c9e82b3 0x1e6c30c87948583 0x56441542c58c86 0x89e11385b082b3) (w 0x1142130c2610165 0x11746df43698be2 0x23ec50e44ef8bda 0x32d2288c58b1366)))) (q (q (q (w 0x13443df459b9866 0x13442698f3a8bf3 0x111c1a785308c33 0x35d2223c4070b9e) (w 0x2041d8468b86fe 0x2f4c6208d188103 0x2b1a34cc8d1165e 0x19c56247138666)) (q (w 0x12fc1ed84e28eaf 0x1ece32484248f4f 0x165445e88990df9 0x3545ef47df897a) (w 0x226606a8c62900f 0x1e0c6cc8473002d 0x14439f80c51912 0x2afc403844d1736))) (q (q (w 0x115c20988390bda 0x1e0e5e08764802f 0x2512403c8110aba 0x2b1200bc457002e) (w 0x3d5c09348f580a2 0x1660438c0f00b2 0x35fa38fc49b0e3d 0x17245b648f985fe)) (q (w 0x249617f858b058a 0x25f646888dd1541 0x1e0e2c587830b55 0x79e00580cd03cd) (w 0x26ae01b83ab0691 0x24a419b855d13f5 0xadc41149bb91a2 0x28241cf86b6938f))))) (q (q (q (q (w 0x189431384c313a7 0x1e34721893b0c86 0x183c3608a9511f6 0xb240f7820e9277) (w 0x103c62187de841f 0x145445e84450676 0x234450287531956 0x142425e87930f2a)) (q (w 0x1a9a164ca3f06aa 0x12420787df0676 0x22f46f584451956 0x12f41aa82c917a2) (w 0x282c502879311a2 0xb2628487950ea6 0x1e543a981ad176e 0x1cc15b8466881f))) (q (q (w 0xd3c56d82a288cf 0xa8e22584490bd2 0x223a00dc01b0e49 0x6a353c81514c6) (w 0x2052392c0c701b2 0x22423efc813006a 0x295a4f2c883006a 0x120c35f46718ce2)) (q (w 0xe0c26a46bf8816 0x79431249fb86fe 0x2eaa50bc2e1062e 0x13442774a1d8bda) (w 0x1ea632687a8945f 0x119a4a2c4611289 0x29c420e44678a82 0x1cbe258872e883b)))) (q (q (q (w 0x13ea2b7c54b0add 0x165468d44fb88b6 0xf9e1d483e6947b 0x12ea297c0d70a5d) (w 0xcdc49344bb86a2 0x6ee5cd81ba924f 0xf42531c12f15d1 0x6b400343d18be2)) (q (w 0xbd40f98120800f 0x3a3417a4a679e42 0x312c70847db8fb6 0x165c2a6867516ca) (w 0x29c6007801a94db 0xcac1968c2d0e59 0x222401a887a951b 0x25fe1f0897e952f))) (q (q (w 0xaee15e82bb0521 0x36f215ec49709fd 0x14ec3f140c98192 0x13344028b5a958f) (w 0x3dc0288c5095b7 0x22a2574c9b108b6 0x1bd637a8bd91e06 0x2c0e1fa84cb09f9)) (q (w 0x2212584c2d51321 0xad43034b0f800a 0x244e2648912962b 0x12478c40911e1) (w 0x31b458740059166 0x2c3e44988231166 0x1f5258bc4070899 0x2df41a78b1f9362)))))) (q (q (q (q (q (w 0x162c6e387631366 0x2cac73887b89657 0x182445c853f1152 0x2c3c2f68459061a) (w 0x22f2186c9c71046 0x10240be83550586 0xbfc25a830d161f 0xbfc0e8830c9657)) (q (w 0x22a41a085849667 0x31b415a883b1666 0x133c79c8b2b110a 0x2ef2595c7d50992) (w 0x22a2599c22d00c6 0x29f45c284ff1402 0xc3426c8b331172 0x31b444284651656))) (q (q (w 0x33dc70987229403 0xad450087b919ce 0x7444544a0188ca 0x19442ff87db0a4a) (w 0x10cc53384ff0bca 0xad441d80d10946 0xbfc595830d032e 0x10244304a67910a)) (q (w 0x2aec32483729657 0x2c3c48086d30982 0x3c402d83551d56 0x92c1de88b3016a) (w 0x2cd607084091076 0x240454884c11531 0x10240be8355161e 0xef445980e1166a)))) (q (q (q (w 0xc34204883b0496 0x280417f830d1656 0x22145338c6c877b 0x3ce21dec465077a) (w 0x28bc56d8b5b078e 0x214241dc4651362 0x20ec44983bd15da 0x2ef43dc483b8faa)) (q (w 0xef44494a019126 0x106c366844a94cf 0x20ec53e830d0e46 0x1b3623285ed09b2) (w 0x8bc492855b15a9 0x1b4c454858b02fa 0x3dc2ff8eab0f0a 0x29f417f8465061a))) (q (q (w 0x1bd2492c4d91076 0xc401785ff0a4e 0x1794366876b00da 0x1f544d887e900a2) (w 0x11941868873124a 0x299c41d82ff0ca2 0x19c6b58a008d9b 0x3dfc15780f700b6)) (q (w 0xabc11780f30ed6 0x29f423286cd10a2 0xc3618684d91076 0x30c0698b770e45) (w 0x17bc12b89a1053e 0xc340a482b508ca 0xef458f889281a7 0x1dac061872300a2))))) (q (q (q (q (w 0x34c42880f701e6 0x11941868149056a 0x128c6448a6680a3 0x31b4157885101a2) (w 0x1012028c051110a 0x130c32440c38b16 0x16844a040d38982 0xef6082847a861b)) (q (w 0x23e20edc1db0b51 0x83c09244058dd2 0x168612f8b3088f7 0x30fc7a38225062d) (w 0x24044db85970d6e 0x22ea366c4bd1cf2 0x21fc44f46f580a2 0x38c17447e98dea))) (q (q (w 0x8b44fc42e986be 0x1bd413d889e86bf 0x1a6213dc82306aa 0x3b2438c859508fe) (w 0x22a428488bd1246 0x22ec20488730a76 0x227c25e859f1046 0x33c4d046998dea)) (q (w 0x21440a482a90bde 0x2e7241dc8bb04f6 0x2de45fd8c3f05ba 0x1cd439086e90976) (w 0x1c4c521879911aa 0x12f446487191252 0x92427944bb8812 0x22cc18b87f91412)))) (q (q (q (w 0x13cc18886cc89e7 0x22ec20488731166 0x208c41d827b10a2 0x30fa188c6f5113e) (w 0x1adc1888c25044a 0x12f441188731166 0x11c2188c6f5113e 0xcc45f382f705a6)) (q (w 0x28f2279cbf9136e 0xcc45f384710a0e 0x344427983111d02 0x1c4c25d812f0f72) (w 0x2a544948abb0f32 0x1c6438e8a430dd2 0x22cc25e88c90e42 0x1bd444f840910e6))) (q (q (w 0xabc411883b04ca 0xc4645d827b10a2 0x8fc03d804f0131 0x34247af819300a6) (w 0x17bc2f382d3053e 0x2f241f344bb855e 0xd241d489fb126a 0xabc68884bb08e2)) (q (w 0x10c56f8f248753 0x5341868df50092 0x1f541d488a917ce 0x10ec404812f0f72) (w 0x1bd444f8409083e 0x99413d88511176 0xc4618888231076 0x1fe414f89630b69))))))) (q (q (q (q (q (q (w 0x16c033872304be 0x1ee405a8d1101de 0x2f9c0a681d5061a 0x75615785ef1152) (w 0x1ee4733806319b9 0x11c641186f5113e 0x10ec40483a90fa9 0x7542388265083e)) (q (w 0x208c13d88511076 0x12f418884091176 0x75634c86f5113e 0x7560ea87e91171) (w 0x75213dc2a90c11 0x124c6ab4005800a 0xad445d41d5882a 0x118c45d431199c6))) (q (q (w 0x103432443118622 0x11c621684270816 0x3722249c257139d 0x224c45d84bb88ba) (w 0xc461888885000a 0x1c4a279c6571c29 0xe7c43445b5881a 0x1a6619b842d0276)) (q (w 0x1b36241848b0e0d 0x85a014c0770051 0x10341be8d730d22 0x20aa03bc5d30816) (w 0x392476746f5802e 0x20e23f4c2d905f6 0x212c41747f98292 0x1fe42ae88390042)))) (q (q (q (w 0x2bd42ed84349013 0x150c415898308c6 0x167c0cb850b066e 0x234461b83311072) (w 0x1fe42ae88090eca 0x20243b189b3078a 0x5e429943c59072 0x121c37a44358b1e)) (q (w 0x159c24585c28a67 0xd461a88c488b87 0x2e421a1c3430871 0x195c30146f5847e) (w 0x13be2fc84ee8ff3 0x8441785330291 0x181c3ce86088a67 0x842f681490c3e))) (q (q (w 0x2dec07845f98c5a 0x11342038427016a 0x24a447c87a3169e 0x20ac3cd87930dd2) (w 0x84417801712a6 0x202c29985ed0292 0x3552316c4b50bf2 0x11342f4829d0422)) (q (w 0x17e42f682af1286 0x327a316c62d104a 0x1a5420586bf149a 0xb641708a0916ca) (w 0x237c51c8ca30e6e 0x3caa34ac60f09ca 0x53c1b9840d00ba 0x249c5058a7914ee))))) (q (q (q (q (w 0x139439b87391252 0x14cc010882f1506 0x12d42fc880b0a16 0x5c415862d069e) (w 0x2a9416a81188d7f 0x1cfc37781010182 0x3b9c02d806d06e6 0x23d41a781490fba)) (q (w 0x1e8c1fe807d1506 0x13bc0978f3b09ae 0x142c1e288370d7e 0x202c2998021105e) (w 0x20ac31683cf0bf2 0x1a4c07d43c5802e 0x1b64213875b014e 0xe4c62e80770ad6))) (q (q (w 0x307c71f86230f4e 0x24a446e89310c32 0x1e4c3cc87bf0d66 0x308c41289530f36) (w 0x209c4198159106e 0x14cc21d8021105e 0x5c415860f096a 0x1de1e288310292)) (q (w 0x283a053c4050f35 0xcb41a7806d1d7a 0x1f742258449130e 0x8441785330bda) (w 0xfa403b8df100b6 0x33ea07dc021105e 0x20bc1f485331052 0x202c41b822f0042)))) (q (q (q (w 0x1a8c20041598bf2 0xabc773836100aa 0x4bc07b87a30f7e 0x20bc3ee844902b2) (w 0x20dc07d80770042 0x27845ae8b6e81f7 0x1c2c4d98c05104a 0x17a4203834f14f2)) (q (w 0x5c415844b0892 0x3ec29d88310a12 0x202c29985ed0fba 0x31ba07dc0770bf2) (w 0x254c1f0856909be 0x1e2c1b68c1f13ee 0x269437488fb1576 0x29e438a870b0e22))) (q (q (w 0x209c41988311506 0x20bc2fc880b0a66 0x26a0acc1490042 0x15400a8d870756) (w 0x1e8c773800906c2 0xdb4247805b07b2 0xd3c40587dd06e6 0x14cc21287111576)) (q (w 0x36fc010882f0bf2 0x11241a7815901f6 0x1dc2f6844b080e 0x3c204dc0171056) (w 0x149c6c3802f0072 0x27840ac809b0662 0x101c2f2834f0c12 0x17e42f6844b0892)))))) (q (q (q (q (q (w 0x5c41580fb00ee 0xdfc1c484b2802f 0x8944888ea68073 0x3e34602407785c2) (w 0x26e14985d10ba6 0x13e2053c0a71635 0x247400b882d0042 0x19e40a440fb93c2)) (q (w 0x861aa8021105e 0x3ca00bc017105a 0x5e00b898301f6 0x20b423180211055) (w 0x2a2200bc01708ba 0x30da010c3db06a6 0x251c2b48ea713aa 0x3ee30784bd0592))) (q (q (w 0x13da0a4c07b1229 0x4bc65e4159819a 0x285c2608a6c8593 0xe262ca860f118e) (w 0x122427183990c45 0xeae17e86648733 0x1a02113c565044d 0x5c41c43c58912)) (q (w 0xf3e4348a78802f 0x52202c39b150d 0x246a259cb990bd6 0xc0c16344d788a6) (w 0x26fa277c61704a2 0x176c5d644f98c9e 0x1de43fe890c8a67 0x3cc03982b88ad7)))) (q (q (q (w 0x126c57c45eb81e2 0x25bc7b08c5c8bf3 0x186646386430782 0x18b64b7822318b9) (w 0x2d0a340c2b71e09 0x127c1a146939702 0x95c1538c148687 0x1afe20788c6893f)) (q (w 0x1b6644980051109 0xef2160c4bd0581 0x8c55943bd8992 0x28c239fca1f04e2) (w 0x3b5a182c181060a 0x13c14d479d849e 0x1f1c01a87c48f47 0x6a624481a88f7f))) (q (q (w 0x232c29281fb0175 0x2de47a38aae8177 0x193422c8b5283f7 0xd161a2800e8fbb) (w 0x227a3fec5cd1975 0xd4443480980a2 0x121c2048b109017 0x209e64184b6904b)) (q (w 0x4bc2478aad0ded 0xd3c226482980c6 0x1d243c58aa09057 0x1af2416c711134a) (w 0x33c3bd482f85c2 0xcdc416813a8ef7 0x1ff4138482d8aba 0x20b6204882c8ffb))))) (q (q (q (q (w 0x2b3a418c3fb1e85 0x2fa2419c14d131a 0x11f433948378946 0xbec58348399066) (w 0x224a41dc24d05ae 0x344627484b9a72 0x18cc2e7830c90e7 0x23263c48c168c67)) (q (w 0x3882365c9270d95 0x232e2ae88d111ba 0x18ce19b814d0c65 0x1247ac0dd1341) (w 0x462480c0351c32 0x19c196447788ee 0x34aa488c0f102b2 0x10ca48ac2f50116))) (q (q (w 0x246e23182b51c1e 0x10c620984550861 0x2ed2491c93115b1 0x29646b68a5b0046) (w 0xb7c12582890006 0x24d616f8f3e924b 0x17c0238929079d 0x21d439b855f0b22)) (q (w 0x38745558aa919f6 0x8cc097833707d2 0x1e024800680bf 0x2a546d38a4f04e6) (w 0x12612582ff0d66 0x1d8a1e7ce0b0e4d 0x234c2d485c91f0a 0x1acc0038da690eb)))) (q (q (q (w 0xbfc71189db0f1a 0x1c147494185be 0x1acc003c24b0522 0x138c3f287410523) (w 0x64473047e5866e 0x202e40588788323 0x201623288050a05 0x250e2ae833712f9)) (q (w 0x1ef20ccc24b0331 0x157411849638992 0x1bba118c60f066e 0x2eea4dfc48f124e) (w 0x50c46549cf882a 0x50e46e855d12fa 0x204a465cd61002d 0x33c00b497d81a2))) (q (q (w 0x27de5108cba93ab 0x37ba279c4f3002d 0x239e24388e705aa 0x27e601a81a710f5) (w 0x5a4fdc3371025 0x18cc43b44bb8976 0xe4600783909403 0x10be2f4842f17e1)) (q (w 0x301c06f86631c1d 0x288600a8a708cc7 0x125e2538fad092e 0x373a510c0191441) (w 0xf6c6e74a3d8b22 0x3d3416a8b5e949b 0xcdc46889431376 0x26ee55180169287)))))))) (q (q (q (q (q (q (q (w 0x11c21c8c0150721 0x12c45104a679252 0xb5c52d4a6d893a 0x1d243c689f694b7) (w 0xb7c13786c7152a 0x29c625f847093ef 0x298452c855b1da1 0x3db43124a5985be)) (q (w 0x23f460b4a6185c6 0x133444448fd915a 0x128c0644a7d8f96 0x2a1e32686029507) (w 0x29542c5850911a5 0x67a52ac84d108e 0x67e115856102a2 0x1ae4359879b0fed))) (q (q (w 0x2d5a2b0c559000e 0xbe41d547f782fa 0xaf64b182bc8757 0x201428183f31e85) (w 0x1074338881f096a 0x202423282bd0c1e 0xaf61aa84d9006a 0xaf615e8aed1019)) (q (w 0x24ec5bb89c104e1 0x1dac05a81df0036 0x3cc5e4802b14fe 0x20343de85ef055e) (w 0xd7420e858b096a 0xaf4328881f05be 0x11943ec881b101e 0xae26c80351012)))) (q (q (q (w 0xaf600b891d1b5d 0x3a62015c4650056 0xaec172467183e2 0x1e6c3ac8a688577) (w 0x20165c58f4285cb 0x20324b1c4a31271 0x1acc51849c18416 0x2a26565801694d3)) (q (w 0x207a54ccce3002d 0x2b0400b4aa190fe 0x34422b80f29547 0x19ec4e487009553) (w 0x37606e80168cf7 0x2e9a4d6c9ad002d 0xfe427c4aab8996 0x11542098da089f3))) (q (q (w 0x1d5c4c38700955f 0x1e840ac83fd00fa 0x1132559c45d025e 0xabc2f4829b1bc2) (w 0x27bc17b82a11662 0x204c243845d1566 0xdfc16f87bd155e 0xd8a4f7c8230bda)) (q (w 0x387422487a119ee 0x239c34a8737096a 0x203c40989fb090e 0x11741c9837f1036) (w 0x35c63e4ac1856a 0x35e1c1837f0826 0x35c3de8ab31581 0x117450e853b1032))))) (q (q (q (q (w 0x35e41189ef002e 0x1b1440680b51c01 0x385400b82df083a 0x121c40f84d90cae) (w 0x15c64e437f9046 0x15e742897b0892 0x35c22e837f1025 0x2b8407d40d7955e)) (q (w 0xcc41a083551032 0x203c06884ad0872 0x205423183931036 0x326064891081f7) (w 0x1e8406884ad1b32 0x1f6423180fb025e 0x205207dc0d71046 0x3ec40980d71a1a))) (q (q (w 0x5b401f40d79046 0x33c512801681f7 0x25f405a8823090e 0xdfe5618016819f) (w 0x11744c389110375 0x17b43ec812f0f42 0x4b43c8891c8d8b 0x38743a086e901e6)) (q (w 0x230438084f70f42 0x261c2698c1d1b46 0x208c2438a2f1e86 0x117406b80cf0d8a) (w 0x29123c8c8130f7a 0x134c3de497d96aa 0x35c55f84731e86 0x1e4606787911912)))) (q (q (q (w 0x5a4f7c4d31e85 0x3394497425b84b6 0x2b9479f880c948b 0x25f2557c2df0f7a) (w 0xb5448e846312ba 0xd544978407148a 0x24745ca492f802e 0x24be497812f0f42)) (q (w 0x4bc3d08463167d 0xd5449782df148a 0x4bc58587a0925f 0xb7c5578a450e02) (w 0xf561e483d5096a 0xf544aec91d1789 0x11cc7a18355125e 0x33c06b882308fa))) (q (q (w 0xf5625a8791102a 0x17a4304851f1a01 0x198c48584390bb6 0x2474231851f9236) (w 0x14243ce4663802e 0x7844b781570c26 0x1a9405e824f04de 0x33820abc37d0d0e)) (q (w 0x287c40681e1855e 0x55c00e80230e02 0x55e16f881b101e 0x175652085d504e1) (w 0xc6418e820502ae 0x1c8438c86e9152a 0x34bc66f84410912 0x55e16f881b101e)))))) (q (q (q (q (q (w 0xc6418e82050ba9 0x205440d880f1c5a 0x8162198407096a 0x10cc2038ce90dbd) (w 0x184424088de8883 0x205422082048bab 0x81625a82df0baa 0x81424489231c99)) (q (w 0x31c2102c2df096a 0xa8449244418912 0x7438081e1101a 0xdf437e8687017a) (w 0x175410280a50882 0x12d440d880f02ae 0x17a42ed82df083e 0x10cc20384170766))) (q (q (w 0x24443d0401d902a 0x105c7a1801d025e 0x198c2318433082a 0x35c41187d907aa) (w 0x204a00ec791019e 0x2054411801d1a1a 0x3bec4f6401d8f22 0x22f42e98a60817b)) (q (w 0x1b8446a898d11ba 0x21743d041578dbe 0x77c0ab831d0452 0x203c1d986b71412) (w 0x122424087d91036 0x273a0abc0bd0c1e 0x55c7a1820588c6 0x1ef456e80bd0542)))) (q (q (q (w 0x198c40a84871026 0x33c3c8801d01ae 0x208c243881308fa 0x2f416f8662817b) (w 0x121c409847d019e 0xdc48a40bd9046 0x1c0433d8f431132 0x27cc59f8439139e)) (q (w 0x25743d0826508c6 0x121c40980bd025e 0x743de80d708fa 0x24d405ec823019e) (w 0x208c3c88815101a 0x3ca0abc0cf189e 0x118c0ab8229923a 0xabc4e04157819e))) (q (q (w 0x4bc3d08701172a 0xcc407d881887ab 0x207c17a8801104a 0x2641ec83f703de) (w 0x1b403c88e91616 0x204c01c89f307aa 0x1ef426c808b02ae 0x33c3c88815003a)) (q (w 0x4bc3d080bd1046 0x4ac10780988073 0x1f643c789c081f7 0xf645528d048257) (w 0x7bc01f80a10662 0x3ec044812b03e6 0x1b403c811905aa 0x1ef408287a10fb2))))) (q (q (q (q (w 0x23dc05940fb902a 0x21c04484750e02 0x3ec14b812703f2 0x4bc3d087d91026) (w 0x8143de8f43020a 0x35c41180391e86 0x2f400e8791019e 0x139453d8736803b)) (q (w 0x203c56e860f0d2a 0x2f400e88151036 0x275a01cc8230f22 0x3804406822905be) (w 0x33c01c881308c6 0x7600e80bd1046 0xa6a01cc2af00ad 0x119415785a11996))) (q (q (w 0x2d8c0098f42817b 0x43c23d4013899a 0x118406a8342819f 0x3ee1fd8a0c81af) (w 0x98a095c15b002d 0xad400b415784ca 0x7ce13f801682b7 0x5a102c283002d)) (q (w 0x230c00b416782ce 0x98e14080168453 0x5a13fc2a9002d 0xa1c00b4281850a) (w 0xa1646280168507 0x5a06cc0d9002d 0x37c00b40c7818e 0x9f613e801681bf)))) (q (q (q (w 0x5a0b0c161002d 0x95c00b4287854e 0x96612c801684af 0x5a153c2e7002d) (w 0x5a400b416382c6 0x5b60b6801682d3 0x5ba154c2650571 0x9940b9416f84ca)) (q (w 0x9e613c801682e7 0x5a15ac2f1002d 0x2c8c00b42b98b6e 0xbc659c801685cf) (w 0x5a1a1cab9002d 0x2fb400b43d59342 0x11d660c80168883 0x5a065c0cb002d))) (q (q (w 0x219c00b447b994e 0xbb617680168913 0x5a272cd57002d 0x20fc00b45b79c2a) (w 0x184e51180168bab 0x5a33dc979002d 0x17dc00b4327864e 0x1a1e4c080168bef)) (q (w 0x5a34ac7ff002d 0x3a4400b46a593e2 0x1bc637880168e03 0x5a3cec99d002d) (w 0x3d7400b47ff92ee 0xac615880169003 0x5a412c961002d 0xec00b483f9abe))))))) (q (q (w 0x219e5c980168077 0x5a44cc9a9002d 0x2e5c00b48c393d6 0x242e4e58016918b) (w 0x215248ac2651259 0x25d400b485584ca 0x1476132851c9237 0x5a38dc71b002d)) (q (w 0x287400b492392be 0x14be2978016924b 0x5a17ac26505e9 0x1c9400b492d9862) (w 0x1f6e13287da8e4b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1491011),(2,138546787311701),(3,93694924242954495960981525),(6,163),(7,119860593524869),(9,4990029900805916632390291850141736),(10,119860593524871),(11,1474612),(12,119860593524883),(13,131951194325124),(14,1135044006570106920),(16,436899746691973152),(18,4169401036213244305413),(20,589413590693635770808459619814562303377413),(21,9187491950988330967080),(25,9445854494552758124749),(26,16979255381),(28,9187478466586318659752),(29,74659729681894428019818548),(34,11363748326797423681556),(36,15975267724133361164324),(40,138555177050236),(43,8191327264456402460840),(44,549705225506508933673727885447),(47,34156065568773795463471121),(59,4612235513110284541984),(64,8707854109071898083461),(66,14094924823110485524518),(71,6862963503626974257287),(73,140754200232119),(74,67103352950413103117500550),(77,391851654179528726),(78,8892253977669553758348),(83,4612122915423689973777),(85,155037179535383),(86,124824616366432827151122451),(88,9445746394417134690449),(93,8560320698772324827284),(94,9187491963089402003496),(97,508962287391268905),(99,10000425012),(100,66498890031627177114632337),(101,1026939476591665204),(103,6973666486067368468622),(105,32040039493021579400593414),(107,123709353992325),(108,10000310324),(110,14295408692),(111,117107988668468),(122,9335174030110769184956),(125,8302016734450324480084),(126,1139540462862303411),(127,155037179813915),(136,9076798001593970188423),(149,95119098552372),(153,15089819494550180372486),(154,1153054011328667813),(155,51680737902639),(156,139104932782293),(157,1531279404348096532),(158,180326148710470),(159,274854728797776962301364633666),(160,8302034753247350726801),(161,1032507282617245916113484423228),(164,1085481871016599694),(170,9445872500154771898527),(171,837769598262722613),(172,14496702597),(173,16711622708),(174,136903426236500),(176,92919806599220),(177,125905424130100),(179,101166680678452),(180,125905692565556),(182,125905155432500),(183,774711505958502453),(184,1026915284316102788),(185,1026915284114505781),(189,62128246087728),(195,262460819745340580137078677510),(200,419248647384176214040378803629365930401798),(201,95668787273862),(202,100067236438150),(204,15975159623998408925225),(207,508967237810823213),(211,1139536064345866327),(212,37783027477041820805316652),(214,67),(215,4058738588918745473062),(216,34156213174251582665654304),(217,11363649245956354228265),(219,1153060609606910177),(221,1108004270019068052),(230,1769972931565568044),(232,3726634150145462542377),(234,123709756711093),(235,2150170654705387399023387805843522),(236,210014908981327),(237,61146779990768680132836224800051904558),(238,102266259734690),(240,75264709041973067997413511),(241,13209201877794769248297),(243,123708816736389),(249,846777896962129972),(252,8191345249716175847572),(253,14906410421715749642272),(254,77380144799410672119701663),(255,76473450268042321884119185),(258,828760198978109492),(259,108202587359051218980012073),(260,118211795673222),(261,563003285574426679),(262,8191178622027722645646),(263,105016045478050),(266,6752314572629116993681),(267,93702007797182400056147986),(268,9150670551779823460556),(275,13577366650331427348521),(276,1107989974287310900),(280,563012082607030357),(289,4612194980714644955184),(290,9187487473781076394038),(291,1612468993082908740),(298,262462330902642123870004674578),(299,12282388532),(300,12550823988),(301,12013690932),(304,945858736420978835),(305,846777896961998900),(307,486444288784637993),(308,391858251249369095),(310,11363464595622852853780),(314,37782326446705681499455508),(316,103916265316404),(317,9187586561773535682741),(318,101715899752500),(319,136901614297140),(320,846774597487591476),(321,846777896022474804),(322,846777896357896244),(323,12416639028),(326,9445872502353861918882),(328,130869393196104343083196437),(329,391843407506776086),(331,122060489080991),(332,136905372737719),(333,104465954168998),(336,100066832932904),(337,886439425257565840978822488174),(338,101717107875892),(339,12685107252),(340,1116994424628641845),(344,139103321792564),(345,1842034377115516977),(346,16980090932),(348,636377351706831180214337339444),(349,6287854018300545576023058471550998),(350,14495940648),(351,3468267142023198539796),(352,4612122915425703165972),(353,1544773159256252454),(354,549499631839928358),(355,126035017979635242799349786),(356,193520556818449),(357,855787845599879310),(358,999899184512622734),(359,136903493566660),(360,1121523864994226360),(361,124807321944247),(365,136903694672008),(370,237502095474750),(371,1121531562716569652),(372,3615953696698321387527),(374,1031425482019938356),(375,563012079989522473),(376,118211795779636),(378,9298149899635568771125),(386,1396146124611772423),(389,4612109404625277739030),(390,30528513261094473681895444),(392,16912916604),(399,80273342496835),(401,2150158273491089234892741214019623),(403,125905423982644),(404,887298196832829572),(405,896305396087570564),(406,950348591616016516),(407,124804368744580),(410,1441220604396478512),(415,378315014492176388),(417,828760199582089268),(418,1031444175261311109),(420,116561924366468),(421,125358017388676),(422,17614035677212176345102210519787421700),(424,1477234009930588168),(427,762659319474213650280250245124),(430,7584071767),(431,2287580933617575141384),(433,13826056326),(434,210560637960240),(436,999917328870719671),(437,30527885972708529082277920),(440,2695489),(445,4501446954581060010003),(446,15053020595190753755202),(447,136901949841460),(448,923326993851793540),(450,563012079989522480),(451,932334193106534532),(452,520014601475674347708373788524727341957182),(453,8191327264457878913183),(454,986377388634980484),(455,563003283426680873),(456,981900731069595794),(459,15348082927576656674823),(460,114860939934234693262360653),(462,13429734148748914237484),(468,22747306786578689802433291208681592163206190850193),(469,1751958533391704108),(470,1067476821644869837),(471,9445872508950931685538),(474,196820165476439),(475,180326282944580),(478,1126023616599310495),(479,101167217885353),(481,1116972981668618372),(482,973058653721318497156032217154),(485,9445872500154570481852),(486,932341889620869256),(487,7896035218797655801942),(488,108206830817327539433619554),(490,1107986675685031988),(495,123314603042287727034376258),(499,8892375591354717569198),(503,508960090381336593),(504,1153060609606852813),(512,72543814246061062355009672),(513,68916889258320926755881092),(514,1711436586065436741),(519,1724947383538425943),(526,68727060488245),(535,71637304380335269904613557),(536,1121517267924459716),(538,1612350795582660649),(544,118208171499572),(547,108207937653511455196954707),(548,122060287959238),(551,62128715653161),(563,1121528809709158545),(565,307042983687456032970898808878),(567,233653805088816),(568,102762605791365006471888902),(570,8412706206641659805748),(571,623989487800145833646370226316),(572,304565289076457720656460890156),(573,7859141735599918301236),(580,68916889132204191451873332),(583,1477234008655208465),(585,968375087236817062),(587,131956496638158),(588,9335047913926496157736),(591,117110270763172),(597,34156213124710336557350944),(601,74357239914028594649202823),(603,14906410425567597207584),(605,16711868468),(619,1153045214363574485),(626,1013430876733325364),(630,1032519373351505834276999733268),(631,1878034033922203674),(632,9187527987483609169974),(633,9298280541413258747956),(634,5111704550177276009935982604419208),(635,118757189099653),(636,9335137992517187469517),(637,1153045214430683343),(640,959364587836309651),(641,1153058408905818320),(646,12101573072442370629639),(648,227056735010878),(651,3468267142023198670868),(653,1139547610023633080),(654,4807386691198985414621306823934005),(655,616560638454150989234746753172),(662,8194856082979735404881305390972934),(663,9187505486534479478836),(665,116010759135380),(666,7181353014),(674,238047958835238),(675,202326246514785),(676,1531292598890307652),(681,1531292599561445461),(682,500916249433740749382317311395753122725932),(683,22951977047),(684,14647097636781151133702),(688,1226685279933683873623954566785959585837654022),(693,70126110077203802886299780),(694,13429788193594314162220),(695,37480722248663321169739820),(705,761166616981053492),(706,15101239492),(707,633901471333153050184327233708),(717,13209264926540284968967),(718,6530710398780276400181),(720,136901949841555),(721,37783101106373986005458964),(722,8302025743848468373649),(726,122060220833975),(729,53332152868905),(730,1531277205324800019),(731,140754200223796),(733,136904097587398),(737,4612235513112969232461),(738,1085480221950484616),(739,508967237542723601),(746,7859141735599582519348),(757,9150557938147088564369),(761,277331515939669825596911108140),(763,1139543212245655604),(764,986405429000265876),(768,14027382918),(777,828762947757178932),(780,4259612494375747470105333765986047986839797804),(781,1391667813886107689),(782,140754200223928),(788,279806488991798457999376760864),(789,37783433323425291303231529),(790,18112881625602677411431079099358388268),(792,1117016417612955807),(793,454910295165706260),(799,270246217769156628),(804,32039855016569794759639046),(813,378313914779222020),(814,3481897),(815,1769950938648330244),(816,1787965337157812228),(817,75263749797762187867357224),(818,1751958533056086060),(819,1823994134176776196),(820,3318039),(821,1842008532686258180),(822,29319845709414273399291921),(823,15385147558008749203476),(824,8560320682279919001733),(825,126035128835757662777286697),(826,14352044320389790793794),(827,4169459609947844509728),(828,563003285574426694),(829,120960709206068),(831,3318029),(832,136900540260497),(833,762596453855863172515594649606),(834,3252501),(835,140754468692020),(837,123160269267102),(838,170427993727017),(839,1153060608666992819),(840,3350807),(841,1720571877820973126),(842,1121523864859607092),(843,3350811),(844,6896289168210393001981406527668228),(846,3318049),(848,3252517),(849,999899184713949326),(850,140754468642868),(851,89469366052500624518725640),(854,3547433),(855,4501501001627026997318),(857,3547447),(858,999912929481711761),(859,14942340130748496445506),(860,1783483730447679532),(861,1819512527466643500),(862,1842030525603495980),(863,4612140935322375217214),(865,1153060607593504956),(866,75263565127648469001240609),(869,30528956037008634526957604),(870,20771459326487225480858085001590751248),(872,3137847),(875,508958439100571686),(876,138552828133500),(877,1441214007192395808),(878,262463237744567271133242507268),(884,3547457),(885,3318109),(888,125906363392052),(889,120957890240660),(890,1085469776657268881),(892,1878068121400131634),(893,227056735207462),(894,14610298737421724516418),(895,80273342496875),(896,135252212572212),(897,1026900988382969956),(898,954843394345042004),(899,2271892347914856037619194541916176),(900,1153058408905801936),(902,8412724156708336082985),(903,104465886945415),(905,1531277205324841037),(907,197370726719589),(909,1121528813467394100),(911,986405427054018700),(913,1134987379439861884),(914,131951395651636),(915,963850593599782998),(917,1013423728363823249),(918,819735405523927094),(919,9445872489157440684194),(921,1008886589873487968),(926,68727060865094),(927,56830744034722102902679688046939881478),(930,15385071001765033975876),(931,3449189),(932,3481957),(935,3726634162790852771848),(937,3449191),(938,3481959),(939,936836143399403655),(944,9445872508950864920789),(948,3481969),(949,14497022085),(952,62129588330544),(953,8892267488468435869832),(954,15385039458423552778281),(955,554661822141755223577640181896),(956,1044935730206638215),(957,8412688176298285482152),(958,136354073264332),(959,563012082607071317),(961,508966138299318320),(962,55529028624425),(967,9187302803108221173919),(968,9298280527665604337704),(974,16980041780),(975,77380587633869427754893516),(977,855785096552194183),(979,193520556802127),(980,9335174029560744943764),(985,6896281736338511092681136326983686),(989,7674633757517367353480),(991,139102583947422),(993,25636487227),(998,102770058275970783923052564),(999,210563859497047),(1003,8449622214436684669076),(1005,9298240007367075987509),(1006,1139547610023682263),(1007,1139528367697362984),(1009,1121528813937500375),(1010,16783471073276652960167145802463371317),(1011,1080968925809049744),(1012,68726724976688),(1013,454896551404675113),(1014,77380587629366377950445736),(1016,1121528812662087849),(1018,15053034108739421585474),(1019,1333127615799959588),(1020,76171514222287810662760664),(1021,14021056788619625930829),(1022,114859316620748507757060116),(1023,103366442246196),(1024,1031427681043161140),(1025,202864056565808),(1026,5192893613643884288457756852420648),(1027,563012082606833681),(1028,138555176222816),(1029,1139533865390080096),(1032,1657393389933207569),(1038,1657386791655301168),(1042,76473413518673760318816308),(1043,6490650879657526347626970867998752),(1044,29318960121565953266982929),(1045,1108004270019067975),(1046,37783101282029216893206548),(1047,15089999660526044921902),(1048,68010121075104611535298600),(1049,1032508491654038715962998825001),(1050,2150098843603716459575852614696964),(1051,123709555384530),(1052,1032507282617142320124358205481),(1053,454896001514602537),(1054,1139529467276443844),(1055,828757999954968628),(1061,76170222351147474696445993),(1066,586853704731351955505675550773),(1068,860283745827127432),(1070,8191178622027722645649),(1072,3210102798083458146326),(1073,1108001519562064055),(1074,1657386792527724585),(1075,139100570288180),(1076,32039670540121858879045636),(1078,1477242806694608904),(1080,136349240836228),(1081,16711852215),(1082,34156213174253780749287479),(1087,7584096343),(1094,1441214007326769193),(1100,9445854487954815524916),(1105,1711436585125765173),(1110,210015110439006),(1112,1031445275444158597),(1114,1441214007326769197),(1118,188022797295698),(1119,1139548160517644476),(1120,1630351),(1121,139102516609076),(1122,139104798310452),(1123,210015110283326),(1124,1909594969065955388),(1125,1121499673254854708),(1126,563012082606768176),(1127,74357129229046807056924815),(1128,3416421),(1129,34156213174253781957345348),(1130,3383639),(1131,563012082607046697),(1132,423386198292217864),(1133,3383607),(1134,3416445),(1135,37783433305411993916112928),(1136,4612172460519766794272),(1137,1441214009675595793),(1138,210014909112382),(1139,1032497610029993782376032542788),(1140,120958896709765),(1141,1441220607819104301),(1142,136348636864561),(1143,999917878962168015),(1144,391859901388996628),(1145,1130524467246309524),(1146,1108002618671030453),(1147,105015374364819),(1148,1441205210763829265),(1149,3383679),(1150,563012082607046716),(1151,563012083076792400),(1152,1531277205459083284),(1153,9445872500154570563743),(1154,8744711522236567945300),(1155,1153060609405583580),(1156,7305671852796144656519),(1157,139100570148916),(1158,1044935730676441223),(1159,1139547060267884750),(1160,7969943788434276630673),(1161,9445746396066469290143),(1162,76473745681695617137836085),(1163,3137889),(1164,4501514514075646296096),(1165,828760193608687668),(1166,12415565864),(1167,549490835746947104),(1168,37783433282875301464260644),(1169,12349145140),(1170,136904768675892),(1171,1878056576125411364),(1172,3416405),(1173,6004048859930054122430744116928548),(1174,1121513419298078772),(1176,3514721),(1177,2892097),(1179,2629941),(1180,1153045214430691535),(1181,765084727268989092659156451372),(1182,139104060399804),(1183,3449173),(1184,309514329667058989345714642965),(1185,126037305911864476193038421),(1186,15101239432),(1187,115456917202138919411925036),(1188,29319845709414273399390228),(1189,210015110414398),(1190,1711498158918287413),(1191,14056927951404959309865),(1192,210014908956727),(1193,210015110283319),(1194,2924853),(1195,563012079989424160),(1196,243207025671061508),(1197,2629943),(1201,1153045214162231503),(1202,210014103650355),(1203,3137905),(1204,125358352932996),(1205,136349441753140),(1206,454911394811650089),(1207,262470492037476332793191841836),(1208,210021687181425),(1209,9076626847213796270215),(1213,8191327264456402460838),(1215,1585320400853245984),(1217,9999908916),(1218,210014304976958),(1219,136903694934163),(1220,9335034403677772824780),(1221,1387141674538803220),(1222,3416373),(1223,309519165997544756919495245870),(1224,1153060609002676412),(1225,2793781),(1226,9187302805307244429471),(1227,391858251719172103),(1228,9335174030110769184952),(1229,30528992889958886600376340),(1231,563012080526409766),(1233,495447640218402848),(1234,3514709),(1235,1391659019605147668),(1237,14228693133),(1238,123709488275508),(1239,495449840583925815),(1240,123709488152735),(1241,3383655),(1242,2941285),(1243,210013231210558),(1244,116010826260646),(1245,103915527094324),(1246,1013432526134640680),(1247,250093207781356223204140810257),(1249,15384967400829514850324),(1250,4169459609949992108080),(1251,1135044007711178792),(1252,990909028627636371),(1254,436896996302168086),(1255,120411020501140),(1256,118207298977924),(1257,269902968529932452162961924140),(1258,1220660),(1259,563000534983172128),(1260,270246217769025556),(1261,208915598639164),(1262,4612100382582146220070),(1263,1121512867863625780),(1264,136901613240372),(1265,1121512867863625782),(1266,139104865665236),(1267,170427993702438),(1268,163281168121894),(1271,67405658192317795200655400),(1273,122060555935891),(1274,307042076661112988414421516332),(1275,4612172462716038299684),(1276,1139536061325410391),(1277,954855486757838888),(1278,1153058410315030697),(1279,1540284404713799750),(1280,64685353223780758618185748),(1281,309517049787010546424902369284),(1282,3449175),(1283,562997787882020919),(1284,222108462866476),(1285,3449161),(1287,3579082725450534092808),(1288,3579091732649788833800),(1289,4501428926438655279142),(1290,2292174757216165572668443964325932),(1291,14020966716627682312237),(1292,71637414930176079903924360),(1293,37783433305410893599178784),(1295,1387141674270367780),(1296,131956026753228),(1298,563000536660877332),(1299,196820165501015),(1300,963869836059918422),(1301,139102919516319),(1302,228706002706519),(1303,136903896260767),(1304,1396149973036736550),(1305,139100905914530),(1306,197366028582950),(1307,13134536681430517702697),(1308,4501442454832206561312),(1309,2695479),(1310,34155733495845924578508832),(1311,68726859505751),(1313,3514711),(1315,10920927384338698674214),(1316,14020088513048997437500),(1317,2150158270771006118239627001348102),(1318,4058720597062304907296),(1319,170427993727014),(1320,1121531561575596230),(1321,194067963543584),(1322,72543961711899219065339958),(1323,1540282755446382662),(1324,4706086072894101286239884812894240),(1325,2287662006658413101076),(1326,1116971880009097224),(1327,1153058409375523029),(1329,436899745416683537),(1330,4169401048307872350216),(1331,126034427818946618084982790),(1332,1950092727203307558),(1333,14020088513050473570349),(1334,139104328851662),(1335,508936998019768340),(1336,841831266827374617452026691590),(1337,227056735150142),(1338,162730472669201),(1339,1531279404817883156),(1340,1531279404817883218),(1341,15385147574503235821645),(1342,1026944425064693846),(1343,8191178623127905386655),(1344,117658348167263),(1345,123709555384467),(1346,1026920776303419446),(1347,9335174032859749687512),(1348,1153058408100069428),(1349,1531305793096949828),(1350,65289927088805083517845558),(1351,990904628299333777),(1352,1535765960001511462),(1353,990895284665180300),(1354,3547445),(1355,1139536064413335652),(1356,118761551495220),(1357,262463237744544753136515039236),(1358,1031444175731146949),(1359,74356907868128917054619815),(1360,1080956276055924776),(1361,959382182504931380),(1362,15385147558010427047996),(1363,563012079855263792),(1364,14430150840),(1365,75264524615085071064031439),(1366,130868175544350745624223752),(1368,378313914779246598),(1370,8302025743848468627615),(1371,12987070831177568526416),(1373,3481929),(1374,1387154318989631524),(1375,136904097587413),(1378,7674561686727914750087),(1379,1121528813736173783),(1380,139104395993301),(1382,176480005619772),(1384,972894631594008597),(1385,10920927384338228887560),(1387,1441205211099373585),(1389,9445746394417134674079),(1393,945853788954198163),(1394,117110270582931),(1395,136903694917815),(1396,1013428127484280991),(1397,963850594338021462),(1398,140754200305847),(1399,9335174030109896540329),(1400,1031448570488528965),(1401,105015038664851),(1403,3726634145196720570376),(1405,633901772974222062693200330813),(1406,1153058409375506601),(1407,963863238788849750),(1408,1531305793096949842),(1409,8302025743849005637777),(1410,1121531562716471465),(1412,1153060609002676285),(1413,114358941237381),(1414,122056462196878),(1417,11363649245956488470569),(1418,1153058410315055285),(1419,1108004270018969683),(1420,1153058410315186359),(1421,1720443783642538039),(1422,1153058410315186389),(1424,2287643989510319243286),(1426,163282174902280),(1427,1607818055877165076),(1428,8302025743849005637831),(1430,972895731307806868),(1431,1603336999258464292),(1432,136901949841586),(1433,62128245776401),(1437,1860047125082587158),(1438,8458576925428778621188503364501508),(1440,549499634457174063),(1441,210014909112414),(1443,837766848812695697),(1444,1139547611097374889),(1445,8597155632980245651604),(1446,1607853794636169276),(1448,180876240011302),(1449,9445872500154771898583),(1453,9445746394417134698655),(1456,136354543149262),(1458,4095582550115855319084),(1459,227055460081702),(1460,140754200207543),(1463,7785354762053456511110),(1465,9445818456959042101453),(1466,563012082606669862),(1467,118759605198983),(1468,175925014896672),(1470,196820165500998),(1471,202317723697200),(1473,309521885785527021148983107625),(1474,9187564042126735638712),(1476,1153045214161264721),(1477,9445818456959042117839),(1478,1153045214162190541),(1479,100616656453653),(1482,101165003055239),(1484,1108009218089877719),(1485,1108004270019068111),(1487,596754806677513955429988835464),(1488,131955623321684),(1489,131955757547591),(1490,1441185969176182829),(1492,4612194984565083340848),(1495,1612349146516611113),(1498,14647106643980540108804),(1500,69219231389185426411004063),(1507,131951059410985),(1509,262463237929012193873610555396),(1510,8892344050210917417096),(1511,990895283188695173),(1512,196819360079910),(1513,195720318328917),(1514,136349105922089),(1515,180325745983496),(1517,9335065929974743187604),(1518,1153045214430691423),(1520,70126147164342885991891080),(1521,1130533264211607716),(1522,89462503116037843205660678),(1524,120960776315090),(1525,210014305017950),(1529,4612122919274463871008),(1531,1396163717401862163),(1532,1531277205727518788),(1534,1080994217999442092),(1535,1080956275854598184),(1536,307041169708493863709275947074),(1537,196823789477989),(1538,1612342547366469673),(1540,1117015317564457119),(1542,4259921469269469317458582917785848017274126380),(1543,779215654939140231),(1544,123314344747336099095494722),(1545,1603350194404761668),(1549,9335174032860353331369),(1551,208915598639163),(1552,1720550987703746607),(1553,1121528813736091831),(1554,210013029539887),(1555,307042983687519092713074475052),(1556,1603336997244936233),(1557,136904768684215),(1559,119860794851527),(1561,196819158228999),(1562,13209454077727453339680),(1563,195720318328900),(1564,1720437186572705854),(1565,25636462686),(1566,210013029621815),(1567,7748142940296344128765738736795692),(1570,136905372737705),(1571,14094897793815267631136),(1573,309517049860838085356178350126),(1574,1333088032240345093),(1575,136903493345428),(1577,118761684983879),(1578,76473708756679523212951740),(1579,11363757328498919055401),(1580,210014103388219),(1581,8892262985418564313228),(1582,2271899778577775274351287710793772),(1584,981902380337037398),(1586,139104865722574),(1587,9335115471767049961634),(1588,1139528367697477686),(1590,136904298897592),(1592,4612122918174616682528),(1593,8412688192243149996164),(1594,8892262976071775912072),(1595,972894631594008628),(1599,2941239),(1600,1616826354777866278),(1601,14942340134597927993410),(1602,14610298741271156064322),(1603,423372453793161254),(1604,1121517267924459668),(1606,3726557585103036686344),(1607,12987070831177568526368),(1609,9297978721614351212598),(1610,209465354625086),(1611,454893802491346985),(1613,1589797059492626440),(1617,4612181467719021535264),(1618,990904630581035153),(1620,194072191680574),(1622,1333157302144147464),(1624,226506979524625),(1625,170427993702447),(1629,1711436586065690677),(1634,9335174032859279851704),(1636,13208697519720171618367),(1638,139104932864183),(1639,9335065929974743072916),(1640,9445872513900143747292),(1643,4612122900580283072550),(1644,49183585942885490755646020050852397060),(1645,1108009217821393055),(1646,3579091736498750619656),(1647,29319919527919614859411478),(1653,9335174032860353593528),(1656,9076770979996205899910),(1657,1108004270019068038),(1659,118759605018759),(1662,4169401060405117583392),(1667,92368977051688),(1668,1121496924476006559),(1669,454915245585653845),(1671,9445854497302611009720),(1672,12349218949),(1673,1108004270019092678),(1674,9335174032860353700024),(1681,454910297111822356),(1688,77380587588826833874288788),(1689,1387141674270367764),(1690,170427993702422),(1692,563012082606710825),(1693,15385147561309096288306),(1694,233650919079944),(1695,990910679573217413),(1696,9187564043776003080376),(1698,118759605215365),(1699,108210962374533060286029861),(1700,237502900961340),(1704,1107986675685179539),(1709,9335137996365948010660),(1710,1013423728363954335),(1714,1013431976714764369),(1717,7969961814929762754695),(1720,1153058410315030712),(1723,139102718173394),(1725,1860055372158091314),(1726,1657386792661942313),(1728,3579082718850914066440),(1733,479138177930515798609600180125229056884768),(1735,1950091627557437460),(1737,101166412365969),(1740,972894631594926228),(1741,762645420148292059982511644692),(1742,1153045214564941905),(1743,16980304085),(1744,118761551708365),(1745,999917878962151559),(1746,1387190602873348146),(1747,170427993726998),(1750,196820836663334),(1756,138003609223383),(1759,1108007568822436055),(1763,202317723713553),(1765,136904768659639),(1766,1860038328989442089),(1767,4058720597062372016160),(1768,136903963369685),(1771,968378385771675814),(1772,126035018141776923609833493),(1773,9335174032860353724600),(1774,12349145109),(1775,1008928926910234782),(1781,196819964174423),(1782,1121522215793647785),(1783,15385147560759206117436),(1784,999917878961578119),(1785,77380587633858430155210914),(1786,3136189716049103593478),(1787,9150593984538441351316),(1790,188022327492630),(1791,3726634146296836177942),(1792,136903694672020),(1794,828762948495523999),(1795,1139547610023649464),(1796,15385147574503101579341),(1797,12349415557),(1799,950360688592978068),(1803,67073900716079),(1806,193520556802065),(1807,101166412365959),(1809,563003283426680870),(1810,981897982155816976),(1812,1139548160517742780),(1818,1153054010859307213),(1822,61147003104704680988997221355635703874),(1823,1711436586065559597),(1831,9335174030110970544343),(1833,14564368470),(1835,136903760986196),(1836,9482747966750479745108),(1837,1121528263174127700),(1838,1139547611097129129),(1839,16644219014),(1841,8412679160296561352741),(1848,118759605215377),(1849,945856537733267603),(1850,1657386792662081584),(1854,1008926177124515936),(1858,999917878962176183),(1859,11363649242107862130708),(1863,3984951637364395507720),(1865,999917878961668231),(1871,1153060608667295932),(1873,1531279404482338836),(1874,10920927384338698674184),(1875,1711436586065633325),(1877,1396149973036736553),(1878,1117016417277452433),(1879,202317723607088),(1881,210015110438974),(1890,1337624618357661737),(1892,454914145738465321),(1893,1603336998385786921),(1894,180325746081860),(1898,210023566155870),(1902,210014909087799),(1903,999903582089371783),(1905,8191250685120124018823),(1908,7748492796355052470419),(1917,227055460081726),(1919,1842030525804879918),(1924,1711436585126027349),(1926,14094924862148047675486),(1928,1387137825308483604),(1929,10920963408737201324040),(1930,243207025469734916),(1931,7305658338148032249991),(1932,13429788191944442880044),(1933,119688268305299409180672066),(1934,1139536064882180192),(1938,1477228511097069575),(1941,234198726703366148),(1942,1540278906819895303),(1944,195719848296484),(1945,195720251220053),(1946,981897982156128310),(1953,981897982156013608),(1954,7231862348606625349765),(1955,1819512527668027438),(1957,972878685924393105),(1958,13134644792563807584292),(1959,6457121613859492298888),(1960,6494042131301458346120),(1961,123155302629472),(1962,1085469776657326242),(1964,76472675441733133778714769),(1965,14315123785353289572356),(1967,860288145685758111),(1973,846777284144092543605989875718),(1975,1000371018179327175831755505717),(1976,9335137992517187502287),(1977,100067437764742),(1981,945814603091547716935980892204),(1988,9445818456959310561425),(1991,136904298659988),(1996,454914145738465302),(2007,101166412341269),(2012,68727060865111),(2014,70124486759215669168898182),(2017,71946493676245762537683182017566621702),(2022,33551012250549086975377461),(2023,9150611928009725476884)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695792 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5a0eac1d5002d 0x9941d444938926 0xc4618880168753 0x5a497ce0f002d) (w 0x9ec00b449f893e 0x24d6514801684f7 0x5a47ac8f5002d 0x14cc00b43bf877e)) (q (w 0x17ae13285ea8a67 0x15aa3bdc77b002d 0x2c5400b426584ca 0x239e47380168ad7) (w 0x5a217c42f002d 0x147c00b49439286 0x147e15580ee802f 0x231a050c3fd0141))) (q (q (w 0x4fe3078643027e 0x241a4aec0cd1e89 0x209a2fdc5fb10aa 0x3bfc3fa48278dd2) (w 0x1fd66e7831909d6 0x215618a8da51b25 0x21546e784bf0fe9 0x88c40a8891056e)) (q (w 0x39d46be85a90f5a 0x1b0439a876311c6 0xfa442b888b0dbe 0x92c7d782728feb) (w 0x293c0ba81bd028a 0x1c9a42ac07311b6 0x6d40c948e396ee 0x241e07b829f16ee)))) (q (q (q (w 0x257e0be8c81175d 0xa9e12c82a70501 0x20ba4b0c46101e5 0xe8c3be482f85b2) (w 0xa1c11443a388e6 0x263446e87fc92eb 0x18417e834c8ffb 0x7446ff87eb0086)) (q (w 0x21f4125817d15ee 0x220c622881310a6 0x245429d8a8683a3 0x2d4c57d87ea85fb) (w 0xbf443d81d110ee 0x311440984650c9e 0x56c46241d19106 0x220c23281d10ad6))) (q (q (w 0x174460241d18c9e 0x12147c9b3051e 0x19442db4005806a 0x25de2ee8204869b) (w 0x3cc07b80c115d5 0x17c40c78cf292f3 0x24a43e6418f8bd2 0x51c78947cd931a)) (q (w 0x2e2c487850492fb 0x3340608380921f 0xc646d382ba9303 0xaee17f86e90d66) (w 0x223a061c2ff0185 0x267632686511096 0x221c1c78c2b1085 0x180c32586511126))))) (q (q (q (q (w 0x2c623fcc7f9102a 0x17bc26c861f0cae 0x22224d0c38f1086 0x1e1c1d487471d96) (w 0x121c53186270f5a 0x1fe44d08e571ca6 0x183c16f861f0fde 0x210c2f787c709b2)) (q (w 0x3aba1d4c815071e 0x14ec44787f9845e 0x1d1c3b48ecb1112 0x121c31387870f12) (w 0x2baa4d0c60f05be 0x1eb462782db018a 0x222441c86e115ae 0x118c5b486570a76))) (q (q (w 0x21dc26c82df0c3e 0xe3c42183a91342 0x15aa1d4c891102a 0x380241cc15b12ee) (w 0x92410249a188ca 0x236c52789e702b6 0x210c0be81a50d52 0x205402d822d1342)) (q (w 0xbc0388aeb0f5a 0x2e0058887005a 0x1d9419b814310ed 0x3d2c3d68811100e) (w 0xb7c74f8892805b 0x186c2ad8b1305aa 0x1194078414384ce 0x2e26c800b019a)))) (q (q (q (w 0x33344258299111d 0x20544ce81431086 0x39c43d641439112 0x1ff43b288110c37) (w 0xb7c2ae802d016a 0xadc2328ccd1126 0x223a016cc45111e 0xb44218c45083a)) (q (w 0x6de2ad81b6900f 0x8cc54a88550f59 0x1e0c3a687430436 0x175c19b81b717a6) (w 0x31b43268cc510ee 0xb442188071126 0x50c62282b7111e 0xb6448888908ca))) (q (q (w 0x23ec4728c5908f1 0x88c11583dd07c6 0x2f4c3c188d30e86 0x50e2c58509066e) (w 0x6de0ad84651531 0x50c2ae82b11125 0x223c44488571116 0x21da1eec2ff188a)) (q (w 0xf760ad83dd18da 0x257c328858b111d 0x11942ee82490ad6 0xbfc1ee88150ef6) (w 0xf760ad888908ca 0xa7c44787171805 0x17bc12b871b1126 0x56c1ee8843199a)))))) (q (q (q (q (q (w 0xb64448891005a 0xf762e68a351b59 0x223c2c582ff058a 0x210c0be8465170a) (w 0x1d546d6447995da 0x201e36982c50ef7 0x204617f8a4f0b16 0x20540be82fd111e)) (q (w 0x212e23e8bdc85fb 0xbfc30789dd1426 0x92c17e889305be 0x210c0be847902b6) (w 0xbf640a846515da 0x11e60be82ff0589 0xb7c42ac9d507a9 0xa6c12f88e292bf))) (q (q (w 0x257c1c282f7053a 0x11e442182af0bde 0x223c307822f0b16 0xbf432686511126) (w 0xb40058465102a 0x2bfc15c400b9122 0x224c20e82b9864e 0x1824421864d0bb2)) (q (w 0x14fc6f6888f0c16 0xb40058c45056e 0x1eb2005c89108ca 0x29640ba812f08ce) (w 0x2c443824b1c46 0x22442a0860f05fe 0xb630f88910572 0x83c7aa80530595)))) (q (q (q (w 0x71c0f98fbd0386 0x1fbc193816315fe 0xb2e4a08a248573 0x395c24387c70572) (w 0xb42ec85e70c12 0x2c4438289056e 0xb2a016c8910a82 0x269454542b9890e)) (q (w 0x514597874b01de 0x1eb40398241038e 0xcdc47387371c3a 0x2c1443b84870572) (w 0x15040058887056e 0x3da165c8910a12 0x222416585f5056e 0x187c0058657005a))) (q (q (w 0xfac33642fd9122 0xbf403987ad066e 0x195c0168889110e 0xefa17ec61f0016) (w 0x2d47a54327846e 0x1cdc70e82fd0f5a 0xb2c2fa833711ce 0x187c32b802d1112)) (q (w 0x2c4438891056e 0x21dc2ea852e85fb 0x17742ed82b705fa 0x195c01688890596) (w 0xbf6448861f0016 0xbf463b848710ed 0xb2c2fa85db110e 0x2c32b802d1112))))) (q (q (q (q (w 0x31ca17ec8910c3e 0xae443b80d11a8a 0xb2c2ed85f505fa 0x221c32b802d1112) (w 0x187c44882b70016 0x21dc2a08afc805b 0x224420e82b9111e 0x2d2a165c00b110e)) (q (w 0x2bf417ec8390bb6 0xefe72980dd13fa 0x1cc2df8a190b0d 0x387432187ad0b12) (w 0x150419387370f26 0x8c419b888f11ce 0x21dc44c84871112 0x183c01682cb077e))) (q (q (w 0x187c44882b705fe 0x3d6a016c00b110e 0x2a541488a1f0756 0x16c7de42318172) (w 0x145470f8b3d028a 0x1d343678a790f4e 0x1c37b87150e82 0x222c05a80b90522)) (q (w 0x142417f8289056e 0x2c44383371122 0x9c44c98a768597 0x1512165c24b0596) (w 0x2f4c2fd874d02ea 0x18d4175855b1eaa 0x192c3f7847d0c72 0xbae44485d70a82)))) (q (q (q (w 0x2694003859b08e1 0x1d2c36787510766 0x12745e987451312 0x18dc31c855b0aee) (w 0x92c17582cb05aa 0x175c2a0864b1116 0xcdc2848c1b05fe 0x2bbc20f89991112)) (q (w 0x306c4628891056e 0x18a2165c891056e 0x2e543d642eb85fe 0x1c9c0b1888900be) (w 0x219c15a89d5050a 0x224415b888b1216 0x2c44382cb111e 0x11f44ea8824850b))) (q (q (w 0xb2c44882b7050a 0x1c537896e850b 0x236c47d8c3918b2 0x162c40887f50306) (w 0x92c42b888b05fe 0x2c443847f090a 0xc9e14282cb111e 0x1a041a78909079d)) (q (w 0x5d43d685110f8e 0x162c40883ef0fea 0xc9c142824b05fe 0x221c15b82cb111e) (w 0xb444988910016 0x8cc0978676850b 0x2c443861b0597 0x223c15b858b05fe))))))) (q (q (q (q (q (q (w 0x21dc44888931692 0x224401682851cae 0x29dc7d787ac805b 0x1e1c39b893f1c3a) (w 0x121c19b8627154a 0xadc3f888770c1e 0x210c4488ded1112 0xb7c0058887005a)) (q (w 0x1dfc4398876850b 0x2c4438285111e 0xb44218ded1112 0x21cc42142859122) (w 0x3da193c891005a 0x12d454089f315fe 0x11f473887ad0b8e 0xeac02f861a8757))) (q (q (w 0x223c2c5832710ee 0x222414288931cba 0x2c443888b1bda 0xb44218891056e) (w 0xa160a2827480bf 0x121c0a28b8f04e9 0x90444981c705be 0x395c0398c1b0a82)) (q (w 0xb442185ef00be 0x22440058887056e 0xeae039851e864f 0x9d439381450ef1) (w 0xeac05a80cd0182 0x121c3bf88890a7e 0x210c02f8e5705be 0xc9c4478891005a)))) (q (q (q (w 0x6f213ac00b110e 0x1c9c0c6829f042a 0x1cc3f7851f0182 0x2a021d5cd11042b) (w 0x22240b986cb181e 0x9745a3890d0a7e 0x304393818d053e 0xeac0a28d110a3e)) (q (w 0x17c72b80730fde 0xadc01688430bde 0x223c005888707d2 0x37ca193c891064e) (w 0x14fc2fe8173039e 0x178c12e8b47121a 0x1c9c0c6870f053e 0x344428f82150182))) (q (q (w 0x9d4449832708fa 0x17bc15b87ef00e6 0x224402f802d1086 0x1604107851c842b) (w 0x17f43cf86350c72 0x63472e82b704ca 0x1f9c48642658e1e 0x179c132853f17c2)) (q (w 0x634387829f0bc6 0x1fbc07580c10e4e 0x99672e85ef056e 0x395c24388930a3e) (w 0x85423e800b110e 0x2244016884300be 0x28cc579811c84eb 0x97c14f829d0312))))) (q (q (q (q (w 0x224c132827515fe 0x221c3f7847d090e 0x395c2f782b70016 0x210c10a889100be) (w 0x8cc67e405f805a 0x4bc4488e5d111e 0x221c10a87ad07d6 0x17c01688430016)) (q (w 0xb7c3078a1a84cb 0x4bc02f82651126 0x221c10a87ad07d6 0x224415b8e0b0016) (w 0x95c4b9893480bf 0x210c2f7805f07aa 0x17e44882b7005a 0x182a10ac7491e61))) (q (q (w 0x192c29d89991ca6 0x1ab4656829a84cb 0x35f4165876f05ee 0x18c44882af0b16) (w 0x221c1f5805f102a 0xcdc41442758016 0x35c44448e571402 0x223c3258d1519d6)) (q (w 0x2054005888704ea 0x22442f782af00be 0xb743568cd884eb 0x2e405b836b0e9a) (w 0x280441d83371d96 0x35c44448e631cae 0x222c3258d1519d6 0xabc02f881510ae)))) (q (q (q (w 0x1c9a193c8910bde 0x12d407780cd1dbe 0x168414d8f0d15d6 0x1d8c17b89b311f6) (w 0x162c3e38d7d0cee 0x1eb4193888f07d2 0x2054005888704ea 0x9d644882af00be)) (q (w 0x30d45fc897f0d6d 0x26cc4d2893103f6 0x1d343a1874b0dd2 0x395c28483371d96) (w 0x223c68a8ceb1112 0x215c4458275045e 0x17c40a800b110e 0x7ee44885ef055e))) (q (q (w 0x2e545b78e730e4d 0xabc688805f0fde 0x137453842759122 0x24a44d988fb1e1a) (w 0x162c6be87650ec6 0x104132888f07d2 0x30450087271112 0x395c7298275016a)) (q (w 0x1eb43e38d1112f2 0x221c44581fb025e 0xabc02f88150016 0x316c63041fb9122) (w 0x127408b87c70436 0xb54317831707e2 0x1fb448a8b1d01ea 0x1eb40f188890a76)))))) (q (q (q (q (q (w 0x1d5436f864b11f2 0x1b4c46d888f0cba 0x5f417f8a4f1022 0x221c44881fb1086) (w 0x3d602f88150016 0x221c07a83a91125 0x279a07ac05f0016 0x11f449382490d9e)) (q (w 0x12240a288cb02fa 0xad443389d51086 0x205407a815b0f3a 0x994444889100be) (w 0x192c02f8a8910ee 0x3d40ad888f1126 0x395c00b41179122 0x11f4243898310ee))) (q (q (w 0x56c02f800b110e 0x395c54c41fb9122 0x996448815b10ee 0x944112871312dd) (w 0x26dc0ec81a10ba6 0x24fc0be82ff19ae 0x1e1c42186ad11f6 0x804684878d0f02)) (q (w 0x51416a89bb13b6 0x1fbc44582051196 0x17c40a815b10ae 0x7ec3e3860f13aa) (w 0x2c443889101ea 0x25fc18a81a084eb 0x2d9432e8931028a 0x12e436986d50506)))) (q (q (q (w 0x279c16a82e105b2 0xbfc66b8a13058a 0x92412b884302fa 0x2754132860f04ea) (w 0x45c07a815b10ae 0x17c40a800b110e 0x275407941179122 0x224407a815b04cb)) (q (w 0x199c0518aea84eb 0x943d6858f0d76 0x307c70e8e75044e 0x2374498876f08e2) (w 0x1ab41ac83531252 0x1a9c53286ab0d62 0x167c42b888b00b6 0x221c08b83e9045e))) (q (q (w 0x5f407a81fb0016 0x395c02f8843102a 0x2754077889104ea 0x9607a889102b6) (w 0x94051c5ef10a9 0x9644880f502b6 0x9444980f50f39 0xad44ea826283f7)) (q (w 0x9244f487f6844f 0x56c4338227028a 0x94449811701ea 0x210c448881502fa) (w 0x1b4a012c05f03f6 0x201c755405f8ef6 0x96c28040f582fa 0x39e12980e6822f))))) (q (q (q (q (w 0x7ee20b84150721 0x10ca13ac9f50b61 0x7ee21c83a103f6 0x27ba170c0470cd5) (w 0xa1c47a432789a2 0x2afc410436b8be2 0x367c3c88817137a 0x1e3453543919042)) (q (w 0xea63078a951276 0x11f41d5c0dd0cc5 0x3b743c988dd0c4e 0x162c307880d083a) (w 0x37400b43bf9042 0x117c251882104fe 0xbdc05e40179042 0x20842c5860f0c86))) (q (q (w 0x7ec27e40bd877e 0x1e8413885a5016a 0x1da41da8dc70ba2 0x2f43ca87970ea6) (w 0xefc00b83a90946 0x2054407881b0b16 0x5e410845f0722 0x2084328845f09fd)) (q (w 0x5e00b881f0946 0x5c16f84a30755 0x128427f40179042 0x117c00b80510c9a) (w 0x69a00bc7bd1042 0x2a84257864b0fda 0x205400b8817003a 0xd7200bc8210722)))) (q (q (q (w 0xe4440a8017096a 0xf241e985bc817b 0x14ec2b887ed0932 0x2f440f864b002e) (w 0xe4440a81a71042 0x2a54502873e817b 0x284c3cd8795030a 0x107c150860f118e)) (q (w 0x5c25a8391102a 0x92c05e882305be 0x20845b48a89101a 0x1acc5fb8fc283f7) (w 0x254c509879b030a 0x203415082df0496 0x7ec3288bfe8757 0x12d405e801d102e))) (q (q (w 0x20841c88815002e 0x3dc6b58d06802f 0x107440682af01e6 0x4c3de40bd8976) (w 0x1e8422c85ed1606 0xd746e388151042 0x205c3cb87690b16 0x1e4c46e89db090e)) (q (w 0x4e00b8813115a 0x4c16f84650579 0x208430f801d102e 0x7ee2f7827a8027) (w 0x20844d9845d07a1 0xa8417b8b430b92 0x9ee40a858b0c8e 0x8ac13781e90b55)))))))) (q (q (q (q (q (q (q (w 0x3c642d542bd85ba 0x9cc013830f0856 0xc3e15e835704e2 0xc3c05a845d1c01) (w 0x1af435c875f0d42 0x1b043858763057a 0xc04150837f04f6 0x1f0c2e685cb05ee)) (q (w 0x162c40d8b430c8e 0x204c00288151042 0x63c54f427b802e 0xabc14d829d0bd2) (w 0x204c00288150bda 0x1174410418f802e 0x20840c782bd902a 0x4c00b8813000a))) (q (q (w 0x61e0268186831f 0x33dc19389811c01 0x15c16587a10f7a 0x1f6466682af102e) (w 0xbdc15e88210b16 0x144118815031e 0x15e00980171026 0x8ac2d581eb062d)) (q (w 0x1d7c77f84ba831f 0xc542d384e71e32 0x18f432688171cea 0x2054285881b0ab6) (w 0x208c00b8813000a 0x141215ec2d5031e 0xf641f488170c9a 0x117441182bd0b52)))) (q (q (q (w 0x5c4098005102a 0x12ec1188d32857b 0x2054285881b057a 0x2a5400b8813000a) (w 0x1b5c0c186e9031e 0x24c402b880d0542 0x1e6c3cb87990ed2 0x20842c5850b04f6)) (q (w 0x192c3f640138026 0x20541d5815a80af 0x11945638b851856 0x208c00e860f102e) (w 0x142c407853b00ae 0x4e4108013103e 0x8c65638791102d 0xaf603c80d90241))) (q (q (w 0x279a187c3e9156d 0x368c7a143278492 0x1b1422e8a2f1a0e 0x15bc608839305d6) (w 0x204c407881b0d7a 0xe4600e861f002e 0x8ac0f588031ce9 0x16ea0f5c58b0722)) (q (w 0xe463b18511069e 0x208415081eb0b52 0x7ae1f4858b101a 0x10b41d5c0b50d89) (w 0xe21dfc33312fe 0x208401cc1eb08ba 0x7ae25a84bf0f7a 0xf3e2f684591731))))) (q (q (q (q (w 0xa8e17b82a30541 0xf4e2c589b30a22 0x1d8c6e381410f41 0xeec1e78f4307a6) (w 0x11642c584b50766 0x2c0c41841418bda 0x12d4262846909fa 0x73439888170876)) (q (w 0x16bc2d487a103ca 0x205c22c881b1b8e 0x208c32684fe839b 0xa8c3b188fb1d66) (w 0x11642c587631366 0x35940e642a38bda 0x208422c81410546 0x12d428581eb102e))) (q (q (w 0x3d0a0a0c58b0026 0x13f41fd83f5079e 0x208422c8dc70f42 0x162c62c87970ed2) (w 0x12141df41cd85f6 0x24a43b489311c7a 0x1f0c3c987970f32 0x12fc410801d0c3e)) (q (w 0x73440b83e90972 0x12d400b8813101e 0xe4473a41cd8b16 0x7ae2c583010446) (w 0x16ba1c8c4b51042 0x116415182231aca 0x205c2c584b51042 0x142c0e681410722)))) (q (q (q (w 0x15c11840138026 0xccc1f0836c80af 0x7360ba8dd68283 0x31742f983c10f85) (w 0x207c02b88208463 0x17b422540138026 0xd6400f8f2a80af 0x205c01588128547)) (q (w 0x5c3ef8821003a 0x207a009c013102a 0x116c4108ac7017a 0xe4600984a91046) (w 0x5c409802b1041 0xac1c888148057 0xeee02084708723 0xefe2f8841b08a1))) (q (q (w 0xe9e4d583a708ed 0x187c1e0c01d1041 0xe21e9c391102e 0x12d43e187bd03d6) (w 0x23ec410827b0b16 0x204c00288150e6a 0x1f343c9427b802e 0x7ac01c87c305ae)) (q (w 0x205436280b50b16 0x1ef425a84eb000a 0x3d0c1d9827b09c6 0xf4c411849d0962) (w 0xfa4009847d0a16 0xe4440b80171026 0x156423840399042 0x9ee22e8e4e83d7)))))) (q (q (q (q (q (w 0xe440f88210a76 0x5c4098005102a 0x203201cc3d31046 0x27543ce86c505d6) (w 0x204c23e880f1036 0x247468a881f002e 0x208c1c888170026 0x1440a85ed0072)) (q (w 0x208400b881307a6 0xe610580048027 0x162c2e58971088d 0x1d4c4158b7c85d7) (w 0x15c25a8b430f2a 0x206431d85e10c1a 0x1921c8c5ed0026 0x1bf433e83b70592))) (q (q (w 0x11c05b85590cbe 0x2fe4436848506da 0x150c492404787d2 0x19641080130b3e) (w 0x116454380bd1045 0x4c2cf85430bda 0x137460640bd9042 0x270c4ec87370f26)) (q (w 0x11f41c882d50ac2 0x7421d880f1036 0x5c409858b033e 0x26ba00ec0131032) (w 0x12e402b896f080e 0x743f284b5097e 0xa844088183030a 0x203c40d8c2b101a)))) (q (q (q (w 0x157c2ad819f0876 0x5c409858b11a6 0x4c40c83e90a12 0x19405e881708ba) (w 0x27ec2cf88210a86 0x760098819002e 0xf0402bc64b0b6d 0x196410801d103e)) (q (w 0x187415780491019 0x142428a874d0876 0x5c40980131032 0x192c00b89fb00ca) (w 0x206400e881f0782 0x270a05ec8210026 0x30f43cd87930522 0x320c09b8eff0cca))) (q (q (w 0x15b43ad875f0eba 0x314c3f241378496 0x4dc24283e10282 0x1874157880d0542) (w 0x10ec407881b08ba 0x192c30f80171026 0xa460098819103e 0x504389834f162d)) (q (w 0x1adc099852c8723 0x32cc2cd839106fa 0x1874157880d0496 0x204c407881b08ba) (w 0x206428485ed002e 0x26941238bf90026 0x1d2c3598a951366 0xa445e9874d0e86))))) (q (q (q (q (w 0x27ec05e806502a2 0xf0432580171026 0x2064284801d103e 0x1a6205ec8210026) (w 0x166c1bc897f0756 0x2034150824b026e 0x1940a9861d055e 0x1cec5e98f3103d2)) (q (w 0x1acc49488d11366 0x1bdc37786ed1576 0x20843258509017a 0x203c40d83c10c3e) (w 0x5c4fd843b1026 0x7440f80131032 0x133471a88048027 0xf3c00e881f0ca2))) (q (q (w 0x1ef4009881708b2 0xac40a40139042 0xf0440b401d8026 0x5c00987df003a) (w 0x5e01a81d08027 0x1df200ecac913c9 0x3ccc450402b898e 0x2f615b851a80cb)) (q (w 0x1df409bc3f91719 0x193c3b087d303fa 0x1f0c0ed41538942 0x1d8c27e879707b2) (w 0x130c26081830eaa 0x289c2c58a73096a 0x22dc17f835d1022 0x1284144800302a6)))) (q (q (q (w 0xb405e8461114e 0x3ec3d540bd8562 0x1d8c0aa85031b8e 0xd7453987bf096a) (w 0x220423282ff1742 0x2794326802d006a 0xb605e89e5188a 0x5c4fc80c31101)) (q (w 0x4c0058035034e 0x14cc272400b805a 0xf24585401781ba 0x41408084d510e2) (w 0x1c42016c125025a 0x2f653b8337042a 0x3ee31b8bfd0c71 0x4c037806910e1))) (q (q (w 0x264043810a80d3 0x5bc0f681d3023e 0x48408f80af0706 0x75c4a3406f80fa) (w 0x183c6f58ea70b2a 0x26cc47d8084815f 0x2b4431340858b16 0x54e40080128217)) (q (w 0xd7a0aac6111491 0x7c17041a780c6 0xdb20ebc37706da 0x21020edc3770546) (w 0xe9c09041e99926 0x7f61ae889083db 0x280a058c45b0161 0xb7c46e89db04d2))))))) (q (q (q (q (q (q (w 0x2dc05c824b0812 0xf9404b836e842b 0x1a6c37e86490262 0x25445da84c1087a) (w 0xc6418b8da71e5a 0x1b3c37787190f26 0x2e405b82150dc2 0x82c307840905be)) (q (w 0x285c1ce4097940e 0x1d6c09d84291976 0x19d44d286e10f1a 0x122c364898d152a) (w 0x289469985a30906 0xb7c3078a07012e 0x177c31b40978812 0x15c429d864b0a4a))) (q (q (w 0x12ac413876e8277 0xdca105c22f1afa 0x2247a74215809a 0x71e0e38012848f) (w 0x8120b1c1630025 0x772063c0c704b6 0x31fc602426990b2 0xa8619b89be8523)) (q (w 0x98a151c3f70ef9 0x57444142b18bc6 0x1ae035801285c3 0x3b143a189b303c5) (w 0x11744c3435f9d96 0x23740858d3286ef 0x3444b0410b931a 0x70e0e1801286f3)))) (q (q (q (w 0xe0e26984d11cf9 0x27542208b9510e1 0x89435e43919a22 0x3bfc18c831d05f6) (w 0x8c19f431d96f2 0x1e8c1a18f5e8047 0x25dc114433f84ae 0x21c40b3802f1ebe)) (q (w 0x248c2998e73067e 0x275400682871f1e 0xa1c7c787d282cf 0x20fa0b3c16713aa) (w 0x3bc01789770e02 0x8a6006828701b2 0x14cc19f8e730e65 0x3414389d501de))) (q (q (w 0xe9e2f783d4873b 0x8a40b3839d0f91 0xc24044802c8453 0x11ec3e987b7067e) (w 0x59c006825708ae 0xe9c07980ef025e 0xb6143822913aa 0x1f4c3db83911bed)) (q (w 0x4bc4ea83a7005a 0xb60b382870452 0x77437a81f118a9 0x43c08188590132) (w 0x49c096810d08b6 0x19c0438b9519ee 0x27cc1548d110e5a 0x43442c41678fc2))))) (q (q (q (q (w 0x24440338127025a 0x5641958ee300aa 0x11742f684490896 0xd8478b405593e6) (w 0x19c0968f350422 0x484396808900fa 0xad44ea82bd1eb2 0x1f844f9805502ce)) (q (w 0x19c42c40559456 0x47c08d8a331302 0x18ea08fc07d0246 0x1bc319884717c6) (w 0x1f8405a89d5019e 0xe9404380990012 0x19c03e8ac50742 0x1174154406f8026))) (q (q (w 0x4845ca80f1056a 0x4940818b4700de 0x210403380870132 0x3cd408f807d1b3e) (w 0x1be3f08a2b09a6 0x117415a82470551 0x34440ac88e900da 0x264080872c8133)) (q (w 0x1bc4c08f590236 0x134c79a807d0fc2 0x434134406f9456 0x49c0968c0f0206) (w 0x344634806f00aa 0x26604380670fc2 0x91c3dd807d185d 0x28ac037805500b2)))) (q (q (q (w 0x1f8404c8f5900ce 0x31a4231884e80b3 0x19c04c80f100b2 0x118c0648d7680b3) (w 0x1f8463480d1109e 0x1e41238f588133 0x1543968073019a 0x16404c806f13e6)) (q (w 0x3419440558fc2 0x1df4231883c80b3 0xe341c3832d00b2 0x1be391800d0702) (w 0x17b4196832b14a1 0xe3403789890efa 0x341c383810e46 0x2662698da280df))) (q (q (w 0xe0a064c3c90745 0x19e400240cf899a 0x46e1608004821b 0x1208fc06d12b9) (w 0x29ec0024123991e 0x7fe17981fe82cf 0x17ca0f0c5ef03c1 0xb7c48d42298a96)) (q (w 0x9a62cb8b40848f 0x317215ec18505d1 0x281c00242c18a96 0xca616f87fc85d3) (w 0x3082195c4870d99 0x23dc774433f8c1e 0x7960f2862c8707 0x4a1c8c22d1051)))))) (q (q (q (q (q (w 0xe7630582b7856e 0x3e645e986211bb1 0x351c00985830a12 0x19438e87551576) (w 0x234479888f10a16 0x142048dfd0e32 0x15040094065866e 0x8ee11d80128747)) (q (w 0x4a11ec23d0025 0x14fc009412b8256 0xe9e29e8012874b 0x4a156c2ad0025) (w 0x8dc00942418482 0x8d611a8012846f 0x4a039c0730025 0x584009407180e2))) (q (q (w 0xaae155801282c3 0x4a152c2a50025 0x62400941b5836a 0x62e0c580128313) (w 0x4a0afc15f0025 0x6e4009416582ca 0x6ae0d580128373 0x4a0c6c18d0025)) (q (w 0x6f400941bf837e 0x7160e28012837b 0x64a009c1c10025 0x65c0b84193832e) (w 0x5be0cb816e82e3 0x1d20e0c1970a85 0x65c1544075832e 0xaa62a58618832f)))) (q (q (q (w 0x148c29381f702dd 0x117415b860883ef 0xeae49281f70bda 0x14245e889b5165d) (w 0xf0602e86dc876f 0xadc1d184651a81 0x71c05a82848793 0x3894120807301f2)) (q (w 0x276c3c589311c3a 0x1c9a07cc48705be 0x7ec492872d0072 0xe8c1c380f9050b) (w 0xe041678705056e 0x341c68059065a 0x6c43883c90e66 0xd5408640f980de))) (q (q (w 0x3e422e87270703 0xf2439982cf0e0a 0x3419680590036 0xe0438240f990e2) (w 0x119423187270e66 0x3aaa1c6c87108ba 0x236c4d9820705f2 0x2c4c13386c10ad2)) (q (w 0x1cb40fb82df0e06 0x16403782af02b6 0x81e07c8871065e 0x10241cb81911201) (w 0x2e0c54a893f067e 0x1e1c37087930e4e 0x2a340a685090f1a 0xe3c38189db0ce6))))) (q (q (q (q (w 0x1bfc18f81f705be 0x121c30780f9065e 0x16419682cf0e0a 0x182c3288733001a) (w 0x21c400d838d040e 0xb3c382828500de 0x81c30586510e66 0x3419680590036)) (q (w 0x19820c8c38d10e2 0xdec15e8f1b029e 0x1c9c2048ec9076e 0x183c23c859513a2) (w 0x142403786ff063e 0x6c0c8853b0e06 0xcb402c892d0e0a 0x21c407c817d001a))) (q (q (w 0x1c6c243873283ef 0x7dc393872d1d92 0x1bc496870513a2 0x3e4006832d00b2) (w 0x21c40c8853b0e06 0xe5c6fa41f78036 0x10240328775061a 0xb7c3f5814d066e)) (q (w 0x81c1678704840f 0x1643f58a8d0e4e 0x1c0c1c6800d065a 0xb7c00d81910a76) (w 0x21c407c81f700de 0x17c4155829e8037 0x1be12080a080b3 0x13ac27484bf1821)))) (q (q (q (w 0x8f411b81dc8143 0x6464688eca81f3 0x2a6c56983c1148d 0x2dc16b82dd0d56) (w 0x7de31980b9115e 0x1aac02e82150345 0x2af453c42158dde 0x30a43a487110d8e)) (q (w 0x18cc09983531822 0x7dc19b814d042a 0x9ba142c1ad115e 0x1c4454a8749146e) (w 0x21a460884250e2a 0xa141b6814107b6 0x1bbc0fb82150266 0x53419b88af035a))) (q (q (w 0x34ca0a0c6330172 0x354400d41f785be 0xaac038806b036a 0xae265802a836b) (w 0x6400a800f0035 0x6622c8aaa801f 0x85643b84cd0f89 0x6a142c18d0535)) (q (w 0x6a15ec0f70f46 0x30400d42cf80d6 0x12d41a7869285f3 0xc7e16e88b4861b) (w 0xbe2197c07301ed 0xbe607b80f31ad6 0x41c130437b8ed6 0x180c0e082b6820f))))))))) (q (q (q (q (q (q (q (q (w 0x78400d42618c0e 0x344a0f0c5e9082e 0xd1c596438d99e2 0xe5e460812c868f) (w 0xa4475543c18892 0x71412e80f88523 0x144207cc2ab00b2 0x71647d898518a6)) (q (w 0x15ac06e82fd0c15 0x58c34a42fd82b6 0x3640b0828287a7 0x127c0f08b4a87cb) (w 0x6a0fdc1fb01ba 0x104c1c640db81b6 0x7ee37881fa871b 0x372c0ba874f10f1))) (q (q (w 0x1ccc12f81b5053e 0xadc02d806b00e2 0xf4a20bc5ef06aa 0x1ac7a943d3874a) (w 0x10ae15b80f301ee 0x10f60e38f730385 0x111e1d1823d038d 0x73c3f98157107d)) (q (w 0x4615b801103a6 0x377419889a703ed 0x7bc0f881f30a56 0x55e15b83a5038e) (w 0xcdc5e889b51825 0x226c0088157112a 0x5d40ca806b088e 0x21e42048005056e)))) (q (q (q (w 0x21140e7842b08c6 0xe8c11e81be8023 0x226c20e883e82af 0x1fcc422801102ae) (w 0x21e400281cf056e 0x2252008c42b08c6 0x195c302873d074a 0x55e2f781571136)) (q (w 0x15d429285e51ce5 0x111c0758417112a 0xbdc4cf889b0746 0x5d40c687330b42) (w 0xd5415b801102ae 0x21e4002843b1016 0x463e4842b08c6 0x96c0ee818b0035))) (q (q (w 0x1fcc4ea820504b2 0x25c00240eb856e 0x55e0c4878e812f 0x3ac0cac2ff012d) (w 0x118c43c889710b6 0x440ab88450856 0x2252075c7f30f92 0xe8c1d2889b0e7a)) (q (w 0x31c00d806b0386 0x21e40028355056e 0x74e075842b08c6 0x118c43c841d0009) (w 0x16740df41f38856 0x216c0f9889b0746 0x118c43c8005056e 0x74e0e980eb0856))))) (q (q (q (q (w 0x74c4228f5f0535 0xadc3f9801101d6 0x37d469140118f92 0x6c44a804100ca) (w 0x3d7c12b825f02be 0x21142f7829b053e 0x3ae0a284090fe6 0x9bc2848955165d)) (q (w 0x57c16f824b112a 0x6a0e9c1450256 0x4b40808103011e 0xbdc04b408f8252) (w 0x235452b84b5011e 0xb7c125826f0d82 0xd5444b87f310b6 0xa2c6bd41f3800a))) (q (q (w 0x19459783b70e86 0x7cc0b188950a12 0x21e4002840903a6 0x5143e4842b08c6) (w 0x348c44a40658022 0x55c0af81d39bba 0x19442280eb0356 0x1fcc3e48011028a)) (q (w 0x118c43c8409056e 0x5940e940118856 0x21e420482b7028a 0x44038842b08c6) (w 0x141c5a88ecc80cb 0x1ebc292833107da 0x5d411d81f10ce2 0xd541d281c3038e)))) (q (q (q (w 0x12075c4471136 0x55c0e141659f72 0xadc1d1844702af 0xe9407581568357) (w 0x6ac44d8165112a 0x21e415b87f30f92 0x44038842b08c6 0x59444a40eb80ca)) (q (w 0x10f41d183a51136 0x24038806501d6 0x10ac23188790022 0x56c0514011856e) (w 0x7c5928c4c80cb 0x19242148f2b003f 0xba4430899701c2 0xb0c2ab8a910812))) (q (q (w 0x28e0be835505fe 0x28c43c84631531 0x225c0ad8065108a 0x51409d40658022) (w 0x9c4139889f05aa 0x196a051c24b03ee 0x263432e80a3189a 0x1b3c36980e301c2)) (q (w 0x225404b889b0526 0xbfc408824b149e 0x225c42d817d12da 0x14944a6889e812f) (w 0x141c2e4853b1a2a 0x32ec4e983848147 0x313c40540eb93b6 0x1304075889f0277)))))) (q (q (q (q (q (w 0x226c117835d02f6 0x225c42d85c90146 0x211415785ef0876 0x28e0088065012e) (w 0x16bc3e183011429 0x1ba43b18797111a 0xed43ac89b30eaa 0x226c117858b06ba)) (q (w 0x21e2075c89710b6 0x34546e5889f1a76 0x237405180eb0a76 0x25c42282af0bde) (w 0x1922051c01100ca 0x372c1b98879016e 0x14ec0bf819b0b2a 0x225c07585370a62))) (q (q (w 0x51c04b884506aa 0x1c1a0abc0650022 0xdd42c5822d072a 0x1747928539034a) (w 0x22f4261895902fe 0x155c0ab85cf0886 0x1aac37787190ea2 0x5140a581470146)) (q (w 0x216c0d9826f112a 0x19404b8355112e 0x702051c0b50022 0x192c0abc1e11162) (w 0x2da46e584630866 0xb7c44f880b095e 0x211405a80a302cb 0x10ec0088065012e)))) (q (q (q (w 0x77c4ca87c88147 0x25c42287f301d6 0x1744124801100ca 0xa7c027819281d7) (w 0x17bc3e48d0901de 0x211405a8249055e 0x66e0088065012e 0x211421d80b50275)) (q (w 0x4ee0088065012e 0x2f920d5c58b0751 0x14e459d822502fe 0x197436089b31276) (w 0x3c9409941d38d8e 0x19d4394848d0846 0xe7c0e9859506fa 0x227c30789db1976))) (q (q (w 0x2aec3c685570276 0x1b043638a9511aa 0x2d40b2819b0146 0xd5421d889710b6) (w 0x440328097108a 0x190c1cf83888147 0x2374194866f0f2e 0x1d443aa82f70dd2)) (q (w 0x167c29b8b310eb2 0x3ac0a6814b1536 0x9242e8824f049a 0x216c788827104ee) (w 0x25c4228355112e 0xb7c30780a30022 0x3a8c05740eb80ca 0xe7c47d89b30582))))) (q (q (q (q (w 0x183c65d82df13b6 0x24aa057c8d50aae 0x4ee0ef8147044a 0x4ec49d8595015d) (w 0x19744d2878d0f92 0x1b1c3648a950356 0x216c16f80eb0d82 0x211415788970fe6)) (q (w 0x28c0088065012e 0x2be1f189f48147 0x3ae2c5855516fd 0x162c4d98cc90a21) (w 0x1d8c09d80ea82cb 0x13043e481650d52 0x142c117835d02f6 0x372c32581c11136))) (q (q (w 0x28c44f880b16d2 0x19404b8845055e 0x1fcc42d801106aa 0x184a008c89d0876) (w 0x31c00d406582c6 0x25e03580710372 0x376a051c7491191 0x165c4a540eb8746)) (q (w 0x5f4408413b8602 0x15a40a8851282cb 0x66e1718569169a 0x13c0ee812b038d) (w 0x1254007404f8316 0x614238418b894a 0x6ae01e816e830b 0x3a027c04f037d)))) (q (q (q (w 0x114c5c584d716e6 0x244c267800e8373 0x15f40af852483a7 0x7c6038801a83c3) (w 0x63424941f380d6 0x444434259854a 0x9ce159837c84b7 0x75a023c423008d)) (q (w 0x7b2145c0b70846 0x37bc21682d5016a 0x121c49483311356 0x13c0f881c683db) (w 0x275441f82a7046e 0x58c48e80c7074e 0x7c6045800e809f 0x211a11bc1f301ed))) (q (q (w 0xd6428642939d96 0xace1098192853f 0x7740d08145054d 0x3c22153c1750422) (w 0x2374494854915e2 0x3645e7828085c7 0xaf63b582bc81b3 0x732029c0530565)) (q (w 0x51c62b81a10492 0x18942458228839b 0x17432442b38c4e 0xe2616f89208653) (w 0x1ba1cac2df0331 0xecc007406f80fa 0x72c16088a28753 0x115c06e8d988397))))))) (q (q (q (q (q (q (w 0x26e422843b58826 0xd862f88361031a 0x7cc1ba834f077d 0xaac07743b780b6) (w 0x1984052835687c7 0x17140f8809e86af 0xfb6039824103e3 0x7c420bc3f7001d)) (q (w 0x1e920f8c2410b8a 0xf8a02ac85100aa 0x97c0f9801b019a 0xaac2f88285053a) (w 0x153476e85348857 0x4040f9443d8aa2 0xedc1f14443823a 0x19040228646888f))) (q (q (w 0xb747af8d9a808b 0x112229c00d03be 0x134c42e446789ba 0x15ec2be8a2b1442) (w 0x8441664469801a 0x11de1458f1088e3 0x134c089809d001d 0xc24044885d024a)) (q (w 0x345158a3305e6 0x524269820c813b 0x44e00683f70116 0x1374106c31d1821) (w 0x11dc6084489897e 0x121423f859516ca 0x137c18e837c88ef 0x233a18ec4b907c2)))) (q (q (q (w 0x17c4184812d0426 0xdb419483748427 0x32943ab89808653 0x47a1fec07d07fa) (w 0x13419681a3028a 0xcc432483670082 0x11441df8407084a 0x12e418e8329069e)) (q (w 0x13600685f1096a 0x93c05680ff04e1 0x10841ac866b01d2 0x18c24783750672) (w 0xa2c348869708fe 0xff400740ad87d6 0x345158113013a 0x274258800e813b))) (q (q (w 0x8a204eca2b0226 0x39d2074cc570366 0x296a07fc593043e 0x162c33b411f849a) (w 0x16440d8421f84e6 0x156c504896f1906 0x28cc0ee863b03be 0xa6c2f1825d0312)) (q (w 0xc0417d82f7053a 0x12fc51e4271801a 0xa2c08f821e865b 0x1adc25b86e31416) (w 0x121423f832d1822 0x143c2b7421f87d2 0x88c2d489c304ee 0x2a543b483150456))))) (q (q (q (q (w 0x1e6c3c98797138a 0x8ae1f48c390b22 0x271428b85931dfd 0x11fc1158c1104e6) (w 0x262c115c4dd090a 0x9dc05c804684ef 0x2a544948a0b1262 0x1e4c3ca8799062a)) (q (w 0x162c4c289c50f36 0x10ec144853509ba 0xa2429a821f035a 0x39d210fc1ad0876) (w 0x5d437d858b0ec6 0x9c414d84dd0626 0x187c23e821f05ee 0x14d42f8848508fe))) (q (q (w 0x6b41f4843b0512 0x1df41b08e5e843f 0xa343978d311812 0x10ac18483071466) (w 0xaac10f42719456 0xddc0f982da843f 0x87e10f88b708ba 0x8da138c00d04e1)) (q (w 0x9de15b823786ee 0x24c4023428d88ba 0x1b9c4948a0b008f 0xb6e05c86e10dc6) (w 0x9cc4b785930ced 0x151c4b3843c84e7 0x47c5378272862b 0xcb435b84b705b6)))) (q (q (q (w 0x9ce1f4848508fe 0x30f416b8d8f0f35 0x8ae26e824b0456 0x1b544948abb008d) (w 0x1c05c86cf0da6 0x213a023c2730456 0xc023822b851a 0xbfc11540478876)) (q (w 0x187c21d8315008e 0xa3445b4047843e 0xadc1974047808e 0x26441d4896e843f) (w 0x8ae36182d505ba 0x80408f89d905aa 0x9ce00682ff075e 0xbfc18c895b000d))) (q (q (w 0xb5416b822a85b7 0x8ae00683af0402 0x9ce11582db04e5 0x29a213dc3a304f5) (w 0x191c4d1879b0406 0x80e17f84bf0b32 0x320c1ed8b651b9d 0x47c18acf4712de)) (q (w 0xcb64ec82dd05fe 0x32cc0c1805f1c2d 0x1b4a02fc24b16ca 0xc14021804b1a7a) (w 0xb7402f832c8087 0x21bc45789d9023e 0x11fc242804704f6 0x1d04050404b85fe)))))) (q (q (q (q (q (w 0x3bfc4b7804907b6 0x3092024c2d705ba 0x2aec3cd828b09b6 0x10c36986b31642) (w 0x304409983050302 0xb6c13580490406 0x22bc21d804b0846 0x1214023827b10de)) (q (w 0x7c2021c2ff08fe 0x1edc3e980731456 0x9ec0218049825e 0x11c13d884f008e) (w 0x12e17b842a8087 0x12fc4c6845312dd 0xc6415f87d30dc2 0x17e08f886f115e))) (q (q (w 0x22bc02f82dd0629 0x17e08f85f110de 0x2f4c07c83a7114d 0xedc2238e5f031a) (w 0x282c49884e9096a 0x1b8437186e711a2 0x1edc1f582210636 0x1f4c006804b013a)) (q (w 0x167c30f80a1984e 0x12c02f81c910de 0x1214023827b0086 0x12fc52640f988fe) (w 0x12c02f859701f2 0x1214023827b0086 0xfac145405f88fe 0x1b8c04e8a0b0f6e)))) (q (q (q (w 0x22bc77f83190fa6 0x16546e740f990de 0x282099c4bf07b6 0x187c02f80f90392) (w 0x12c0998c110b3e 0x9ec43788af0086 0x17e23f8485008e 0x63472f844307c5)) (q (w 0x28cc2bc80fd00b2 0x3421583091ebe 0x10c155805e80b3 0x1e6c6238c348087) (w 0x10a02fc7410eb2 0x10e023827b0092 0xf641f583ed0f6d 0x10c6cf8882808f))) (q (q (w 0x1bac37484b68143 0x17e600849100be 0x192c1d18e570c05 0x2842f680430876) (w 0x12e430a891881f3 0xd5a02fc3e900be 0x21d410b869f0002 0x61c15d86650d72)) (q (w 0x21418f82230b9a 0x2a5435986770c86 0xd643b188fb0f86 0x1dbc37484b70cd2) (w 0xda2000c3e90b52 0xbfc42082ad10c6 0xd3c00085ed05ee 0x12d43b38a0b027a))))) (q (q (q (q (w 0xe6c1cf81b10b52 0x214c43e843b00be 0x395c10f400187d2 0x17e21d812f0f56) (w 0x2e84440861f0001 0x10c050805f01f2 0xe8c72740019b3e 0x10ec7298be88087)) (q (w 0x220c23e805f8826 0x28600088bb090e 0x8da07cc05f1105 0x1e4a09ec9c708ba) (w 0x9da085c9510216 0x121c050843b1cae 0x77412e829c8303 0x4f20c3c00d1ebe))) (q (q (w 0x600080a10302 0x2860a68b271851 0x7a209ec4d31771 0x3e46e882e1071e) (w 0x423e861f090e 0x220c6cf88ba81f3 0x6440a0418181f2 0x2e54688801a8283)) (q (w 0x1da478882748323 0x8bc37086e5131a 0x726179816e8363 0x23ec26e8ed50c69) (w 0x213c3b1820b08d2 0x19640b287f90b16 0xe4445387b70fa6 0x136423e84230282)))) (q (q (q (w 0x3e445d886f115e 0xfa40c08001090a 0x23ec2334141916e 0x1dbc3b1820b152a) (w 0xfa40a087f90b16 0x604242886f115e 0x35f20a0c001116e 0x1b940d887690b1a)) (q (w 0x4045478c088363 0x2e54688801b13e6 0x1edc3e9809d032e 0x22ec000847d0722) (w 0x108c05a814101f2 0x1ba410642038302 0xb24508874106a6 0x2b2106c3eb00c6))) (q (q (w 0x1b8c608898d1416 0x122425f86df0dc2 0xa2404e87b7041a 0x1f4c43788af0876) (w 0x22ec0a080010302 0x47c7e640ad81f2 0x213c17f80f513b2 0x121423f886f015a)) (q (w 0x2b600082030302 0x185c4c68abb08ed 0x3d450986cf0da6 0x92c0be82ff1462) (w 0x13743db809d109e 0x1f4c056812f09c2 0x22ec43788af0002 0x2b60a0818101f2)))))))) (q (q (q (q (q (w 0x47e22e82af06f5 0x177c6ad81ab0a45 0x6062b8814199a2 0x5940d5c15d1081) (w 0x374444242039102 0x836101847d1b3e 0x85e0e08dcb108d 0x2b407c820d0001)) (q (w 0x87e08f8846841b 0x1a4c0eb83531821 0x13744d988fb1416 0x1fe410587630ece) (w 0x108c05b848507d2 0x59429a858b035a 0x8945d241d78876 0x122461e864716ca))) (q (q (w 0x236c35986df0f36 0x8860be82ff149e 0x75c455811f109a 0x75e0d6848508fe) (w 0x2a5447d89651d0d 0xf7c6be876f0ec6 0xc844cd42239906 0x1aec35e8223064a)) (q (w 0x20ec0cf81af02f2 0x8bc2c5814d0a12 0x2a5447d804482f3 0x1dbc3b1820b0912) (w 0x162c1f487f90362 0x14d423f848502f2 0x6b40eb843b02ca 0x122461e8f7a808b)))) (q (q (q (w 0x263436f879b1e22 0x293c36788db0d66 0x47c426817d05fe 0x11fc022886b1156) (w 0x410681d7090a 0x11aa022c0ad01f2 0x99c64b87eb073e 0xebc100861d13c6)) (q (w 0x3224442859f1cb2 0x5e6006847d016a 0x21ec482853b0281 0x39641d781cf02f2) (w 0x11f405a8c89110a 0x1a320a0c00d0b3e 0x57427688410d9e 0x167c6e888851cb2))) (q (q (w 0x2b4022814108fa 0x393a0a0c00101f2 0x3744442887b0a76 0x3e423e814108ba) (w 0x6020a0c045015a 0x11da0bcc64b0a76 0x1bdc3cd8c3d131a 0x66427084dd0d9e)) (q (w 0x9cc07a822b149e 0x211c450817d05fe 0x606242847f08fa 0x18cc1c880550f81) (w 0x14ec0c08785150a 0x10ec3258e4f0126 0x6060d6845d08fa 0x107c611822103d1))))) (q (q (q (q (w 0x22cc0d6848508fe 0x47c42841998302 0x6644548785033f 0x2b402281410302) (w 0x21ea000c00101f2 0x282022c8950372 0xcc41a580b51612 0x10c422a8c891a7e)) (q (w 0xebc0e781790826 0x13e2056c00d0c96 0x116400c800f042a 0x10ec0568879079e) (w 0xebc0e78179008a 0x21e2022c00d0c96 0x1141d18a5f0fc6 0x4f43e440458c96))) (q (q (w 0x374410140ad912a 0x3744703887881f3 0x11f402280f9056e 0x2b1c53e40458002) (w 0x2d4050843b015a 0x2afc2188c890662 0x4dc00740a185be 0x116400c8651079e)) (q (w 0x28409bc87901f3 0x2114307810a8143 0xb4425a87e3055a 0xb7c2098abf08aa) (w 0x28605081370746 0xb7c44d88fd0159 0x1f42056c4b51012 0x12d416f8a7d11fa)))) (w 0x132c26384cd153a 0x10ec55f8431015a 0xad9012 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,118204010307637),(1,1491011),(2,8322211925),(3,93694924242954495960981525),(5,1139536065151549495),(6,163),(7,14631420108),(8,15033172055),(9,8560081975006121230376),(10,119860593524871),(11,1013430876733104180),(12,9187564039927376830671),(13,9798992004),(14,1139547061341659350),(15,2582850437636537098245),(16,436899746691973152),(17,378322711207911430),(18,1753174),(20,589413590693635770808459619814562303377413),(21,1117016417613045964),(22,12281348129),(25,9445854494552758124749),(26,16979255381),(28,53332153114679),(29,74659729681894428019818548),(33,9335174030109896794152),(34,9335174015807990169653),(35,74962293128622673287061544),(36,76473708761171569443930145),(37,118209781424168),(38,139884360449071973678944164527625657533264346342372011147851538450),(39,1085493415149731880),(40,138555177050236),(41,11208351785),(42,8117387134983880491024),(43,1139547611097391156),(44,626472622171540079763596238888),(47,14765711573),(50,8449437548705657290792),(52,1116972981668618280),(53,9195020328),(55,1085480219870036008),(56,9195003944),(57,9731907624),(58,648593671881523241),(59,4612235513110284541984),(64,8707854109071898083461),(66,227056734945318),(71,8191210147225114239108),(73,140754200232119),(74,67103352950413103117500550),(75,1049439877441421352),(76,972895730904850567),(77,391851654179528726),(78,9335137987017011617937),(80,616566985462286893385547153461),(81,1607853794032132156),(83,4612122915423689973777),(85,155037179535383),(86,623997044287530734725685313589),(87,2515298598248603967193475201908780),(88,1153045214095073425),(93,8560320698772324827284),(94,454914145603846164),(97,62129185415209),(99,101166076813364),(100,136354408931537),(101,1026939476591665204),(103,1004420928095117408),(105,32040039493021579400593414),(107,123709353992325),(108,990895284060987444),(109,117107988775046),(110,14295408692),(111,117107988668468),(115,10256777044790457065478),(116,419248647505930095806747381927993737068585),(117,9335174032860353331240),(122,495430047562637353),(124,1121528813467697367),(125,77380587633869427754631340),(126,1139540462862303411),(127,1657386791789256745),(131,115461271486611),(134,53332153114694),(136,9076798001593970188423),(137,8892299031259624235153),(139,959354141737639988),(141,436896998315261972),(143,16711868599),(145,12986944728738264948768),(149,95118829191208),(153,53331616055328),(154,1153054011328667813),(156,139104932782293),(157,25636610095),(159,7748189985644835847037650700091454),(161,34156139378270286991867966),(164,1085481871016599694),(169,1031427681042202664),(170,1711436583985127484),(171,41377089724056940142051577373050175529),(172,14496702597),(173,16711622708),(174,136903426236500),(175,125905692565544),(176,90718635196456),(177,125905154768936),(178,62126098391081),(179,1878068120661958733),(180,125905692565556),(182,125905155432500),(183,774709854475821097),(184,1026915284114505769),(185,1026915284114505781),(188,626472924403035518565576253481),(189,62128246087728),(194,841831266642862133020062965780),(195,9076626847213527859359),(196,100617059360808),(197,139103322218702),(198,100616522227752),(199,13578244852260778000429),(200,101165003063441),(201,95668719894569),(202,3911101603527679991861),(203,1116994424627699753),(205,4612235513113841410093),(207,1135044009724444726),(211,279245719435739153),(212,37783027477041820805316652),(213,136903425425462),(214,67),(217,11363649245956354228265),(218,1108013613719822376),(219,136904298897460),(220,1153054010859249877),(221,1108004270019068052),(222,6789194543930004275240),(223,8560118009300832780328),(224,131957033566249),(225,8560118003803140194344),(226,1860105407789146174),(227,8560118009300698333224),(228,9334903772345174237225),(229,63140865378312755687914631901024313397),(230,51181281963333589622458583370992820265),(232,9335137992516515299383),(233,77379554494590914934702239),(234,123709756710964),(236,210014908981327),(237,12101424437710540677138),(238,102266259734690),(240,9335097462319832473640),(241,13209201877794769248297),(242,2211045120312826832450082897870897),(243,123708816736389),(245,8052958443916356020440079561826310),(246,1032518163355739087357042499669),(248,8892312515667676954664),(249,9799016488),(251,1387177408398270484),(252,8191345249716175847572),(253,9187509991783576035380),(254,136353804066910),(255,9335137965575863828625),(258,828760198978109492),(259,4612140929824212820009),(260,118211795673222),(263,105016045478050),(265,999917327058591903),(266,1013432525932642388),(267,75264487735103866450395177),(268,9150670551779823460556),(271,1121521665970044982),(275,139100570402868),(276,33853944789819433645621292),(280,519970068058180081307268407388601273663532),(282,97318524297256),(285,97318390079528),(286,132503030833192),(288,132503030603816),(289,4612194980714644955184),(290,9187487473781076394038),(291,828760196360339517),(298,262462330902642123870004674578),(299,12282388532),(300,968374534258720808),(301,15034138720),(304,9445854497302543892696),(305,846777896961998900),(306,14497022004),(308,67076987740207),(310,11363464595622852853780),(312,42540427928837834957800346203433721896),(315,136903694934056),(316,103916265316404),(318,101715899752500),(319,136901614297140),(320,846774597487591476),(321,846777896022474804),(322,855785096552177704),(323,12416639028),(326,16711868456),(327,124833028171822224678133798),(328,3615877124509539934249),(329,107602810480701473154310185),(331,122060489080991),(332,136905372737719),(333,104465954168998),(335,1477242806694387719),(336,30528956027997584028368913),(337,9150670547930928742545),(338,101717106917416),(339,6004066187765873646367578333249577),(340,519972228317351984283084773371408185507884),(341,12416639016),(342,136901614297128),(344,1130506872912248884),(345,63140865403075183620047479161483542572),(346,16980090932),(347,16711622696),(348,4612122914875947540533),(350,972881985466196114),(352,277331515718263861816842534956),(353,1544773159256252454),(354,549499631839928358),(355,126035017979635242799349786),(356,193520556818449),(357,508967237542461457),(358,999899184512622734),(359,80273543823400),(361,124807321944247),(368,14228578388),(369,126038966321514534566322261),(370,237502095474750),(371,1121531562716569652),(372,47834460708919),(373,115465624749958132241670227),(374,1031425482019938356),(375,563012079989522473),(376,118211795779636),(378,9298149899635568771125),(380,972895729361543300),(382,1153058408301764660),(389,4612109404625277739030),(390,1720571885203808369),(391,12987070839973862948949),(392,16912449588),(398,6490633545776819408144616527405097),(401,2150158273491089234892741214019623),(403,170436315242534),(404,6652892820490043647825519931891730),(405,2535578531065224425210870703341584),(410,1441220604396478512),(415,1720550987905073199),(417,828760199582089268),(418,1031444175261311109),(419,8449581681490282053765),(420,116561924366468),(421,125358017388676),(422,1121528813467656244),(424,1477234009930588168),(430,7584071767),(431,454910295300022313),(432,67103316020909904520863784),(433,13826056326),(434,210560637960240),(436,999917328870719671),(437,118211795673140),(440,2695489),(443,16711868563),(444,15101239480),(446,15053020595190753755202),(447,136901949841460),(448,6510272597),(449,945860936786411667),(450,563012079989522480),(451,932334193106534532),(452,4612235508163019161636),(453,8191327264457878913183),(454,1108004270019092614),(455,563003283426680873),(458,15975443351874444894249),(459,122059146903711),(460,114860939934234693262360653),(462,1153058409375531048),(465,136905372803112),(466,136904835899432),(467,132506789388328),(469,75264192591709441269203076),(470,1067476821644869837),(471,9445872508950931685538),(474,118211795853364),(477,102763675765575525170003988),(478,1126023616599310495),(480,999917878962012319),(481,1116972981668618372),(482,973058653721318497156032217154),(484,136905372737576),(485,9445872500154570481852),(486,932341889620869256),(487,136904298946775),(488,108206830817327539433619554),(489,1121522215591247912),(490,1107986675685031988),(494,67627347533862),(497,100615247167528),(498,846777893941313576),(499,8892375591354717569198),(503,508960090381336593),(504,1153060609606852813),(512,72543814246061062355009672),(513,68916889258320926755881092),(514,1711436586065436741),(519,1724947383538425943),(523,1085487370991141009),(526,68727060488245),(533,118210252169256),(535,71637304380335269904613428),(538,1612350795582660649),(544,118208171499572),(547,99140108531142854498189352),(548,122060287959238),(551,62128715653161),(567,233653805088816),(568,8191214656322635292814),(570,8412706206641659805748),(572,67077591719977),(573,7859141735599918301236),(583,1477234008655208465),(587,131956496638158),(591,117110270623796),(601,74357239914028594649202823),(605,16711868468),(631,1878034033922203674),(632,9187527987483609169974),(633,9298280541413258747956),(634,5111704550177276009935982604419208),(635,118757189099653),(637,1153045214430683343),(653,1139547610023633080),(665,116010758864948),(666,7181353014),(681,1531292599561445461),(683,22951977047),(693,1153058410315055156),(706,15101239492),(726,122060220833975),(729,53332152868905),(730,1531277205324800019),(731,140754200223796),(737,4612235513112969232461),(738,1085480221950484616),(757,9150557938144941056053),(763,1139543212245655604),(764,986405429000265876),(768,14027382918),(789,37783433323425291303231529),(792,1117016417612955807),(793,454910295165706260),(799,270246217769156628),(804,32039855016569794759639046),(814,3481897),(816,1787965337157812228),(820,3318039),(825,126035128835757662777286697),(829,120960709206068),(831,3318029),(833,762596453855863172515594649606),(834,3252501),(835,140754468692020),(837,123160269267102),(839,1153060608666992819),(843,3350811),(846,3318049),(849,999899184713949326),(850,140754468642868),(854,3547433),(855,4501501001627026997318),(857,3547447),(858,999912929481711761),(859,14942340130748496445506),(860,1783483730447679532),(861,1819512527466643500),(863,4612140935322375217214),(872,3137847),(876,138552828133500),(877,1441214007192395808),(884,3547457),(888,125906363392052),(889,120957890240660),(890,1085469776657268881),(892,1878068121400131634),(894,14610298737421724516418),(896,135252212572212),(900,1153058408905801936),(902,8412724156708336082985),(905,1531277205324841037),(907,197370726719589),(911,986405427054018700),(914,131951395651636),(917,1013423728363823249),(919,9445872489157440684194),(926,68727060865094),(931,3449189),(932,3481957),(935,3726634162790852771848),(938,3481959),(948,3481969),(949,14497022085),(952,62129588330544),(953,8892267488468435869832),(955,554661822141755223577640181896),(958,136354073264332),(959,563012082607071317),(961,508966138299318320),(974,16980041780),(977,855785096552194183),(979,193520556802127),(980,9335174029560744943764),(985,6896281736338511092681136326983686),(999,210563859497047),(1003,8449622214436684669076),(1005,9298240007367075987509),(1006,1139547610023682263),(1012,68726724976688),(1020,202317723607081),(1021,14021056788619625930829),(1023,103366442246196),(1028,138555176222816),(1029,1139533865390080096),(1032,62126098391078),(1038,1657386791655301168),(1046,37783101282029216893206548),(1047,1842040974185308206),(1049,1032508491654038715962998825001),(1050,2150098843603716459575852614696964),(1051,123709555384530),(1055,828757999954968628),(1061,1153045214161264733),(1068,860283745827127432),(1070,8191178622027722645649),(1072,3210102798083458146326),(1074,1657386792527724585),(1075,139100570288180),(1080,136349240836228),(1087,7584096343),(1094,1441214007326769193),(1112,1031445275444158597),(1118,188022797295698),(1119,1139548160517644476),(1120,1630351),(1121,139102516609076),(1123,210015110283326),(1126,563012082606768176),(1130,3383639),(1131,563012082607046697),(1132,423386198292217864),(1133,3383607),(1134,3416445),(1135,37783433305411993916112928),(1136,4612172460519766794272),(1138,210014909112382),(1141,1441220607819104301),(1142,136348636864561),(1143,999917878962168015),(1145,1130524467246309524),(1148,1441205210763829265),(1149,3383679),(1151,563012083076792400),(1153,9445872500154570563743),(1155,74357535061916729759645870),(1157,139100570148916),(1159,633901773822875877823341060304),(1160,7969943788434276630673),(1163,3137889),(1166,12415565864),(1167,549490835746947104),(1169,12349145140),(1170,136904768675892),(1171,1878056576125411364),(1172,3416405),(1175,950360687451996212),(1176,3514721),(1177,2892097),(1179,2629941),(1180,1153045214430691535),(1182,139104060399804),(1183,3449173),(1185,126037305659656299185086516),(1186,15101239432),(1187,115456917202138919411925036),(1188,29319845709414273399390228),(1191,14056927951404959309865),(1193,210015110283319),(1195,563012079989424160),(1200,123709353820308),(1201,1153045214162231503),(1203,3137905),(1204,125358352932996),(1205,136349441753140),(1206,454911394811650089),(1207,262470492037476332793191841836),(1210,135252682399796),(1211,1112490274037334068),(1213,8191327264456402460838),(1214,10920963413135516311560),(1223,309519165997544756919495245870),(1227,391858251719172103),(1228,9335174030110769184952),(1237,14228693133),(1238,123709488275508),(1240,123709488152735),(1241,3383655),(1243,210013231210558),(1244,116010826260646),(1245,103915527094324),(1249,15384967400829514850324),(1252,990909028627636371),(1254,436896996302168086),(1255,120411020501140),(1258,1220660),(1259,563000534983172128),(1261,208915598639164),(1262,4612100382582146220070),(1263,1121512867863625780),(1264,136901613240372),(1266,139104865665236),(1267,170427993702438),(1273,122060555935891),(1275,4612172462716038299684),(1279,1540284404713799750),(1281,309517049787010546424902369284),(1282,3449175),(1284,222108462866476),(1285,3449161),(1287,3579082725450534092808),(1289,4501428926438655279142),(1291,14020966716627682312237),(1293,37783433305410893599178784),(1298,563000536660877332),(1301,139102919516319),(1302,228706002706519),(1303,136903896260767),(1305,139100905914530),(1308,4501442454832206561312),(1309,2695479),(1311,68726859505751),(1313,3514711),(1317,2150158270771006118239627001348102),(1319,170427993727014),(1321,194067963543584),(1322,72543961711899219065339958),(1326,1116971880009097224),(1331,126034427818946618084982790),(1334,139104328851662),(1337,227056735150142),(1338,162730472669201),(1339,1531279404817883156),(1343,8191178623127905386655),(1345,123709555384467),(1346,1026920776303419446),(1352,1535765960001511462),(1353,990895284665180300),(1354,3547445),(1355,1139536064413335652),(1357,262463237744544753136515039236),(1358,1031444175731146949),(1361,959382182504931380),(1363,563012079855263792),(1364,14430150840),(1366,130868175544350745624223752),(1368,378313914779246598),(1370,8302025743848468627615),(1373,3481929),(1375,136904097587413),(1379,1121528813736173783),(1380,139104395993301),(1382,176480005619772),(1387,1441205211099373585),(1389,9445746394417134674079),(1393,945853788954198163),(1394,117110270582931),(1395,136903694917815),(1396,1013428127484280991),(1398,140754200305847),(1408,1531305793096949842),(1414,122056462196878),(1421,1720443783642538039),(1428,8302025743849005637831),(1433,62128245776401),(1445,8597155632980245651604),(1453,9445746394417134698655),(1456,136354543149262),(1458,4095582550115855319084),(1459,227055460081702),(1460,140754200207543),(1465,9445818456959042101453),(1466,563012082606669862),(1471,202317723697200),(1474,9187564042126735638712),(1476,1153045214161264721),(1482,101165003055239),(1484,1108009218089877719),(1485,1108004270019068111),(1487,596754806677513955429988835464),(1489,131955757547591),(1492,4612194984565083340848),(1498,14647106643980540108804),(1507,131951059410985),(1509,262463237929012193873610555396),(1510,8892344050210917417096),(1514,136349105922089),(1515,180325745983496),(1517,9335065929974743187604),(1521,1130533264211607716),(1525,210014305017950),(1529,4612122919274463871008),(1540,1117015317564457119),(1551,208915598639163),(1553,1121528813736091831),(1557,136904768684215),(1559,119860794851527),(1561,196819158228999),(1563,195720318328900),(1565,25636462686),(1567,7748142940296344128765738736795692),(1573,309517049860838085356178350126),(1574,1333088032240345093),(1578,76473708756679523212951740),(1581,8892262985418564313228),(1586,139104865722574),(1587,9335115471767049961634),(1592,4612122918174616682528),(1593,8412688192243149996164),(1594,8892262976071775912072),(1595,972894631594008628),(1602,14610298741271156064322),(1603,423372453793161254),(1606,3726557585103036686344),(1610,209465354625086),(1613,1589797059492626440),(1617,4612181467719021535264),(1618,990904630581035153),(1620,194072191680574),(1624,226506979524625),(1629,1711436586065690677),(1638,139104932864183),(1639,9335065929974743072916),(1645,1108009217821393055),(1646,3579091736498750619656),(1647,29319919527919614859411478),(1653,9335174032860353593528),(1659,118759605018759),(1668,1121496924476006559),(1669,454915245585653845),(1671,9445854497302611009720),(1672,12349218949),(1673,1108004270019092678),(1688,77380587588826833874288788),(1690,170427993702422),(1692,563012082606710825),(1700,237502900961340),(1709,9335137996365948010660),(1710,1013423728363954335),(1723,139102718173394),(1726,1657386792661942313),(1728,3579082718850914066440),(1733,479138177930515798609600180125229056884768),(1742,1153045214564941905),(1743,16980304085),(1744,118761551708365),(1745,999917878962151559),(1756,138003609223383),(1759,1108007568822436055),(1763,202317723713553),(1766,1860038328989442089),(1771,968378385771675814),(1774,12349145109),(1775,1008928926910234782),(1784,999917878961578119),(1787,9150593984538441351316),(1792,136903694672020),(1794,828762948495523999),(1795,1139547610023649464),(1796,15385147574503101579341),(1803,67073900716079),(1806,193520556802065),(1812,1139548160517742780),(1818,1153054010859307213),(1823,1711436586065559597),(1831,9335174030110970544343),(1833,14564368470),(1835,136903760986196),(1836,9482747966750479745108),(1837,1121528263174127700),(1839,16644219014),(1849,945856537733267603),(1850,1657386792662081584),(1858,999917878962176183),(1863,3984951637364395507720),(1865,999917878961668231),(1874,10920927384338698674184),(1875,1711436586065633325),(1877,1396149973036736553),(1878,1117016417277452433),(1881,210015110438974),(1893,1603336998385786921),(1917,227055460081726),(1928,1387137825308483604),(1930,243207025469734916),(1931,7305658338148032249991),(1933,119688268305299409180672066),(1934,1139536064882180192),(1958,13134644792563807584292),(1960,6494042131301458346120),(1964,76472675441733133778714769),(1967,860288145685758111),(1973,846777284144092543605989875718),(1975,1000371018179327175831755505717),(1976,9335137992517187502287),(1988,9445818456959310561425),(2012,68727060865111),(2023,9150611928009725476884)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2695792 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f1417b8ab50715 0xb7c21d82ef042a 0x1802085c88108b2 0x25ec27e8449031a) (w 0x10744208215055a 0x21e408584590876 0x202405080ad1102 0x116000847d008a)) (q (w 0x10c42281790e19 0xebc0e7845d0126 0x3a021c00d0c96 0x10c00c87dd0066) (w 0xbfc0e240198c96 0x59408f88448067 0x117413b889b0087 0x28623e80010032))) (q (q (w 0xe841e581c917c5 0x9840f3857b07e2 0x17b438484fb001e 0x116432689030fba) (w 0x640508e07056e 0x4fa00cc00108fa 0x225c17f8a4f0da2 0x47c422817d10b6)) (q (w 0x120c22e82770876 0x400c88090916 0xfec00740a1808a 0x2a1452a40ad87ea) (w 0x17fc05a83ab0c7e 0x2474983a1178e 0x30bc1ec80ad15d2 0x13f42f28b2906c6)))) (q (q (q (w 0x336c4d88a2f09fe 0x116416f85ed099a 0x1f02056c0f9023e 0xb7c3e8822f154e) (w 0x11f407c811f015a 0x400c8809008a 0x28422c82770142 0x7840c481868033)) (q (w 0x3a022c2d30536 0x193c2668e351ee2 0x2e642eb83bc8143 0x84c51940ad8832) (w 0x3a142f086530c76 0x24dc19a410b801a 0x43c71488bb03ee 0x36e409382f7016a))) (q (q (w 0x180446083971d26 0x22dc119810b109e 0x3c3db83f9075a 0x13f459480ad1d5a) (w 0x116c26689b109fe 0x13fc1fc802a815b 0x1f4a015c64f121e 0x1cc037410b815a)) (q (w 0x4085889c80df 0xbe2000c01908fa 0x66155876b0556 0x3a087c2351ea1) (w 0x1df209bc4ad0936 0x1ba418e413d98b6 0x286c46f878d07b6 0x4fe16f860f13b6))))) (q (q (q (q (w 0x188c20583330581 0x24a446e8427085a 0x17a40298dd68283 0x772029c8c106d2) (w 0x345194179801a 0x61e00689ba8303 0x11ea0ccc00d070d 0x3463341af801a)) (q (w 0x72600681f88363 0x20fa0e7c00d1ebd 0x3453f41d7801a 0x786006872e83bb) (w 0x3d620f3c00d10b9 0x3410741e9801a 0x80e00686f483f3 0x23a105c00d1221))) (q (q (w 0x34027408f801a 0x3600682a6809f 0xd1a029c0530259 0x362c61b40d581aa) (w 0x843a4873707c2 0x54438889291292 0x8605e8a77066e 0x14ac03883e70691)) (q (w 0x73c11e815f038e 0xaac1d380450612 0x8445340458ae2 0x167c437861f008a) (w 0x230409340219106 0x11620d810108a2 0x1e41e38f1710e1 0x1a8c0808859013e)))) (q (q (q (w 0x22c35a8127059a 0x2a4c0f0407189a6 0x1df403e810f0302 0x28ac039807118ca) (w 0xfbc45d81750f6e 0x213c17f82b91022 0x115c44180010876 0x397c0f983e2817b)) (q (w 0x31946048361008a 0xaac2f8827103c2 0x5462158309060e 0x22ec16f8c9513b5) (w 0x405e804b02a2 0x21c20040bd916e 0x17ac10d80711cbe 0x1d8c3db85af00e6))) (q (q (w 0x204401982cb02ea 0x2f400c884f05fe 0x22dc2c5889d07d2 0x16d402640338cb2) (w 0x7ac25c87b70dfa 0x138c14f8e1d1106 0x21bc00084570f4e 0x59442783e9115e)) (q (w 0x24a43b786ad0dd2 0x24c43b38a0b0eca 0x2faa05ec7f90eda 0xbdc02983d1096a) (w 0x26cc47d80bd038a 0x5943fc884f0ec6 0x22dc2c587d30066 0xeec72f4033913a)))))) (q (q (q (q (q (w 0x7ca029c8af016a 0x2f607b80f30182 0x5460ec89170f4d 0x6060dd841b0415) (w 0x293c09980070309 0x134c223400785fe 0x1640108c65016a 0x282c003884f0be2)) (q (w 0x1cdc39c86b31252 0x28ac02384eb0e82 0x22bc000843b0092 0x7ca010c4571106) (w 0x14c25a83e3008a 0x12c47d893f118e 0x213c3c087870be2 0x183c15c89db02a2))) (q (q (w 0x10ec01088bb05be 0x8622b88830002 0x12d46048393187d 0x7fc0bc8089024e) (w 0x51420d81070202 0x68c438821b044a 0x16c033806d034a 0x38744db80ef0f6e)) (q (w 0x1974498879b00a6 0x1acc2ca85971252 0x3d436786d30daa 0x92c17f819713ce) (w 0x22bc3e9828902fa 0x299a022c00110de 0x1cdc1ac8353155a 0x4bc70e8a0f0e82)))) (q (q (q (w 0x12e03183eb045a 0x1f4c022809d109d 0x4457804b0f6e 0x69402e81ea808b) (w 0xc4c0e68a9b0d72 0x13432282f705f6 0x23ec49f8a0b0276 0x1e1c37486ad152a)) (q (w 0x2dc05c878d0f02 0x4fc4ed8151109e 0xb7c30782b9144a 0x12c3db80451176) (w 0x115c44187d30042 0x22bc43780010876 0x302408080948043 0x12b42f581f300d6))) (q (q (w 0x1f4c02f801901e2 0x24a4003404d81a2 0x13ac3a087370d66 0x22ec0248a2b008e) (w 0x1f4c00c884f0572 0x421d804d1106 0x17c40dd4007915e 0x104c45d838f109e)) (q (w 0x60200ccd9f01a2 0x289442780b50be2 0x1143db88bb0572 0x1c00c88830096) (w 0x22bc000843b0042 0x24f2003c89d0066 0x397a00cc8a70ae2 0x2b45b080f10132))))) (q (q (q (q (w 0x2c340f9402188b6 0x13344d880211182 0x12a40154021800e 0x8601087d28057) (w 0x12a4617865316b5 0x2e6405689b1094e 0x840b2884f0be2 0x1f4c003845b116e)) (q (w 0xc5c0898bd48067 0xf0407982f7032e 0x2d842658da31cbe 0xb7c4ed878d0dd2) (w 0x22ec010810b0002 0x1c22d80330056 0x32a418740078fa6 0x344c1868abe8043))) (q (q (w 0x1a015c9b311f6 0xac3b14033851a 0xae22e85ed0ff2 0x1e9c38981eb1909) (w 0x24c4175829f09c6 0x24a44d988fb1416 0x1d943b187670eda 0x14d40d583e90ff2)) (q (w 0x17b421d802b02ca 0xae02181ad08ba 0x26c45ad8adb185d 0xb7c1ca8d488087) (w 0x594019404585fe 0x193402187c0808f 0x1261e7845d199a 0x1594098869d1411)))) (q (q (q (w 0x1da436d8b7f1b8e 0x276c3c687890dd2 0x12402882df070a 0x14d411784d90b16) (w 0xcc01580470876 0x6a015c001000e 0x6040ac80b50776 0x23e43da8d9f1102)) (q (w 0x236c2ca89290dbe 0x22e44f380f50d9e 0x92c1c7817d05fe 0x22ac1bb845d0bda) (w 0x12608f884c808f 0x1f42023c89b008e 0xf3c22e864d0086 0x1340228050809b))) (q (q (w 0x12400380330002 0x1c000802b008e 0x377c201402b8066 0x16b45cd80090d16) (w 0x11742f684130412 0xadc1d186088013 0x52019c45d0bda 0x104c1c68b9b1b42)) (q (w 0x56517845d0bda 0x11e14885c91425 0x112c22684b5069e 0x82a024c17d0496) (w 0x23e443d87b11602 0x1d5436f840703c6 0x236c02489290cba 0xbfc75586cf0da6))))))) (q (q (q (q (q (q (w 0x2d40c087a4809b 0x13c431980538096 0x10ec02685351082 0x14ec1bb845d0bda) (w 0x13600a80330b3e 0x1240c084071601 0x1b3c02589290f72 0xe3c75588851166)) (q (w 0x14c512404985fe 0x12429a88511082 0x17b40268e4f0876 0x12600a803308ba) (w 0x1e1c3a38ecb043d 0x67c025c2df13b6 0x308c675815d0512 0x17b400a8049055e))) (q (q (w 0x1f5200ac03308ba 0x22024c7c1071e 0x136409c80491846 0x1f2a004c0150066) (w 0x1b4c32e875503c6 0x14ec3e082ff1d56 0x11743258e4f0126 0x572026c0150066)) (q (w 0x1f541448c230096 0x2400a80330092 0x19440214009809a 0x33a00aca2f08ba) (w 0x11742098abf1b42 0xd7c44a40338012 0x393c049853b108a 0x912021c45d0c96)))) (q (q (q (w 0x20245128045016a 0xa3401988790086 0x56004845d002a 0xce3e486510371) (w 0x78c44a84a901f1 0x3aac369865d0eaa 0x1174727853b05fe 0x3e24058818a8087)) (q (w 0x1d343568a750f4a 0x2104423814d1d96 0x24c29d8043108a 0x10e22e864b1c9e) (w 0x1264228ac70525 0x1246118ecb0f95 0x1e1c02287470356 0x10c40482df13b6))) (q (q (w 0xa3400480150066 0x600080070056 0x1e041857f0761 0x5ca004c3091ab9) (w 0xe640744015826a 0x1e0436087350c4a 0xce0f980ee8057 0x11a021c77703d1)) (q (w 0x116125835502fa 0x11470b83030055 0x183c25e824b1b9a 0x443f8890808f) (w 0x294c1644049916e 0x2ac41b7404b825e 0x3bec36086ed04da 0x4c0a282ff06aa))))) (q (q (q (q (w 0x10dc198834b074e 0x84403c83d9082a 0x10c087877303e2 0x9040f4806f00e6) (w 0xbfc25e804b0f6e 0x38c0708049000a 0x279406884af139a 0x224426c87d31176)) (q (w 0x3bec39a40138002 0x7cc0f887b70592 0x4c16a89c90bf2 0x12bc02482ff097a) (w 0x1f4c45d89e501a2 0x22442d980011122 0x38c01140138002 0x2a544e681f704de))) (q (q (w 0xb7c58d879b0072 0x4448824b0026 0x8e06280da8027 0x3441558ae50065) (w 0x434019c8830fa6 0x213c000889106aa 0xfac66e40438026 0x24cc56b404b80c6)) (q (w 0x1b41e1404d8592 0x16663a813680a7 0xbd411f85c50279 0x2e7a02fc0d10e3e) (w 0x12bc0f4406d8612 0x16602c805e80df 0x5e404381030249 0x1e403d8871039e)))) (q (q (q (w 0x14c036806f00b2 0x43444180d115ca 0x1343e987b706aa 0x2244009884f097a) (w 0x10c02484d90002 0x12e097804a809b 0x14c10183090eed 0x272408e810300de)) (q (w 0x1f4c4f280d1095e 0xb7c45d804b0f6e 0x124021804d05aa 0x444884bd09b2) (w 0x5e2009c013109e 0x4a43be80890212 0x23a021c6b5025a 0x220a003c081000e))) (q (q (w 0x86427e4049832a 0x35c01b86310e3e 0x3442c284a308c2 0x251454181f2806f) (w 0x4c44e804d88c2 0x17e08281c880b3 0x22bc43780590091 0x12642780011122)) (q (w 0x29cc65840338066 0x6f411d87b70b16 0x20b4453406d82be 0xa6c17b81cf00da) (w 0x3bc6ee8e5f031a 0x224400282df0556 0x2972036c0490002 0x2244036805b00e6)))))) (q (q (q (q (q (w 0x22dc01987d30002 0x5140af8fce8067 0xa6c0e7823d037a 0x37740778e5f031a) (w 0x220c20482ab0fa6 0x2244024803300b2 0x1d3c45340338002 0xa740ba81cf0176)) (q (w 0x176c2f289b9036a 0x1f4c0808e5f0166 0x16c02c88830556 0x7cc1aa825f00d6) (w 0x444880490066 0x1265da8f1a8067 0x21bc0ca83791105 0x4c44e8891115e))) (q (q (w 0xcc0cb8001109e 0x18c402f877c80b3 0x10942ab864880bf 0xd542048a910586) (w 0x2b940298a5c80d7 0x402c88b71122 0x22743e9894500b6 0x1ada036c8830026)) (q (w 0x1e5c7b787fb02aa 0xb7c37287890e22 0x12d46ce8d7c80df 0x1bc3b481fd0b16) (w 0x21bc329822f02f6 0x22dc0028035115e 0x4448806d0066 0x1caa01ac013113a)))) (q (q (q (w 0x1ba43db888d05ee 0xb7c4ed878d1666 0x1401a847d092e 0x4c44e8033116e) (w 0x1b43e980011122 0x3a9441986aa806b 0x17c1f984fc80db 0x1f4c45383410c62)) (q (w 0x34445d82df00da 0x118456484a30b0a 0xd4019822d00c6 0xaca02fc013113a) (w 0x59c47d81cb067e 0x1bb417186e911ba 0xdcc28c86f70dde 0xfc0f783310b82))) (q (q (w 0x1fc0b580ed0242 0x397c0c9801b0536 0x167c096809107ae 0xb7c307806306aa) (w 0x77c4f983f30766 0x2426781dd0aea 0xd410388a70fa6 0x1402c8013113a)) (q (w 0x2244019805f1106 0x32ea01fc86f0002 0x23740b385570582 0xc5c36f86e111aa) (w 0x7740ef803f05ee 0x167c1d984cf0012 0x183c4378207045a 0x4448800505be))))) (q (q (q (q (w 0x1f4c009889d006a 0x164019805f1106 0x270c46a8f6a807f 0x21c437786ed0082) (w 0x1c198834506e6 0xa5c3be83f90ae6 0xb7c20483550512 0xd40008891000a)) (q (w 0x27cc02c8013113a 0x8c465d40078fa6 0x23740b385570276 0x1b8446a88fb1df6) (w 0x73c18b81df0dbe 0x1416f860f05ee 0x5540a3894680db 0x1ab446e879914ea))) (q (q (w 0xe4c39087191486 0x21bc25a8631117a 0x1416f860f0812 0x2244019805f1106) (w 0x1fe009889d0002 0x18c003803f1569 0x14103806d114e 0x16401a859f045a)) (q (w 0x44488013113a 0x1f4c03f886f115e 0x1e019805f1106 0x77c18b8bcb0349) (w 0x2e40ee86e90d5a 0x2894004878d016e 0x1c23e8b6113b6 0x1416f87d300fe)))) (q (q (q (w 0x18c116805f1106 0x444888af10de 0xcc02c8013113a 0x2a0c1058432800f) (w 0x4c44e80d108c2 0x1ec11f8bcc8013 0xfe4f981e700a6 0xdb432083b90655)) (q (w 0x2aec3cc8331084a 0x1c7452183b11252 0x22f403e85730e32 0x229c01f84b50c62) (w 0x220c20482070fa6 0x167c457886f0012 0x16400e88bb0c1e 0xcc000889106aa))) (q (q (w 0x227400387b707fe 0x79a004c0350026 0x1f4c318808b0292 0xffc00484a716c2) (w 0x227401a80070f6e 0x572003c0590026 0x11bc037400996d2 0xbec0bd84c1131e)) (q (w 0xb7c1ae82ef0602 0x21fc0124013845e 0xd6000825b0067 0x30aa01fc2b70179) (w 0x213202cc0d102ae 0x35dc01f80590b66 0x22e444084af1cb6 0x9400280351136)))))))) (q (q (q (q (q (q (q (w 0x1ea202cc001000e 0x2a02fc05101a2 0x1194326839d074a 0x6ac0b2806f8356) (w 0x164028805f1102 0x1c0008025000a 0x166231803e80a3 0x1c20f8e5b007d)) (q (w 0xb7c023405f806a 0x11c700884c808f 0x96c028802500be 0xd472d80d10002) (w 0xde2023c41f000e 0x17e0238007056e 0x17fc29286f302dd 0x273c4588a9d1272))) (q (q (w 0x117c25184330bca 0xde410b87db00f7 0x59425180d10b0a 0x14430f805f1a72) (w 0x229203ec047000e 0xabc03d884d12da 0x3442c283790fb6 0x128c028861f00be)) (q (w 0x1f44478007008e 0x2e8c08640478002 0x226c000888f1102 0xfa01ac035008e) (w 0x1c01a803f88ca 0x8bc3b8801280bf 0x144023841d0356 0x940d6800700be)))) (q (q (q (w 0x2bb43e040138002 0x33dc5e3806c80bf 0x304066801b057a 0x21343e882af1c02) (w 0x22ac4358195040e 0x11c440803f08ca 0x1440098001111e 0x74a009c035000e)) (q (w 0x117c25184ff16e6 0x153c3e78c3a806b 0xbec114403f8a9a 0x101419f88c712fa) (w 0x1ab446e87991976 0x1c8438c8a430dd2 0xb7c1aa88d9088a 0xd6c35740478c1e))) (q (q (w 0x1a0a028c4c30b2a 0x38407186c10496 0xb7c17f89cd1df6 0x1b60008025097a) (w 0x71a02cc059000d 0x1cc6888241002a 0x1cd44cc82c90f56 0x1b477d8e59110a)) (q (w 0x6ac25e82b705fe 0x4012859f00b2 0x5600380130746 0x1b0424088fb187d) (w 0x27dc0d983890ace 0x401284bd035a 0x1660a6860f05be 0x27fc0d486730e31))))) (q (q (q (q (w 0x66c02c85d3049a 0x401281ad0a12 0x16542cb860f05be 0xac0548f1080b3) (w 0x1bf40e582c10cc2 0x189c31283990902 0x235454a88dd0e6a 0x17403087210e32)) (q (w 0x4c2cf8047088a 0x183c16f84bd035a 0x28fc02c85950b2e 0x11e000802506aa) (w 0x52c34483c50711 0x1760d68f1501ca 0x1cd401583990395 0x1740bf8b670f02))) (q (q (w 0x167c2ab89ff0822 0x16cc25e81ad0026 0x16542cb860f05be 0x941aa8a3f00b2) (w 0x231a02cc0470002 0x290c015879905f6 0x4c2cf805911aa 0x165c30782df097a)) (q (w 0xae0008025147e 0x16cc42884af00a9 0x401284bd0096 0x33dc0118e0080ab) (w 0x2da4157864b0f72 0x1c231801300aa 0x401284bd0096 0x30cc2408a4a8047)))) (q (q (q (w 0x1d5439a89db0732 0x1c6438e88d511ba 0x174c127859513fe 0x11c0158a3f0ba2) (w 0xfc01182df0c1e 0x540d683550b66 0x8e0008025097a 0x1f02015c5b30355)) (q (w 0x8c2d9846315ce 0x9400a80070056 0xf2400940158002 0x8e003800104b6) (w 0x1c0098ac91011 0x11201fc00104b6 0x92c17f89dd1096 0x94022c17d05be))) (q (q (w 0x117c00986510002 0x194401a4047800e 0xfc02380090f82 0x8c00380130ca2) (w 0x26000801504b6 0x6ac011c6510089 0xf242328001004a 0x7444048013000e)) (q (w 0x5412d80090356 0x260008013000e 0x5600080250702 0x400a83c904b5) (w 0x4a01ac013000e 0x119401280050046 0x96c0038009006a 0x17a011c001002a)))))) (q (q (q (q (q (w 0x24e41fc800f0992 0x11f401184ff0a0a 0x1c23280130ca2 0xfe000801504b6) (w 0xca2022caed1091 0x282c2ab88bd1712 0x1e043c380b711aa 0x183c02889db144a)) (q (w 0xb7c00986510812 0x1c2328009000a 0x941aa801504b6 0x11401f80350002) (w 0x96c00986510046 0x60038001002a 0x17bc003cd09120d 0x28ac0504009855e))) (q (q (w 0x56259801a8027 0x6a011c4d30d69 0x3040cc40358222 0x3cc3b58ae91be2) (w 0xfe22d84cd01ee 0x19ea022c0670035 0x11e0008311095e 0x58c48e89771735)) (q (w 0x4209845701ba 0x15e000805680ab 0x16626c86590d49 0x17600082b5117d) (w 0x402e82b5085d 0x19e00083d280bf 0x448e816310cd 0xbf2039c5b300db)))) (q (q (q (w 0x1ee000864b08c6 0x1ec039879d109d 0x402c80738002 0x423181fa80b3) (w 0x1ec43f884c80f7 0x1b403980590b66 0x23cc02f4059804a 0x11842508ccf17b6)) (q (w 0x406e805904b6 0x11e0008311008e 0x36fa02cc9ad1139 0x19ec4bb800f08e6) (w 0x37448e805508ae 0x41da800102c6 0x40274055804a 0x3bc03487b680bf))) (q (q (w 0x183c17f891f025e 0xb54000891d097a 0x37448e8283018e 0x1540008163008e) (w 0x1a4026825a80d3 0x1eda02ac0550876 0x3c4059812f00a6 0xa0416a811513ae)) (q (w 0x37409b8b9b0bba 0x104c22b8c770cf6 0x32447740698002 0x1a45a585210b7a) (w 0x5f41628589026e 0x19ec17f80dd0c1e 0x11c209845705e2 0x162c23c40698002))))) (q (q (q (q (w 0x183c03488b700e7 0x195402a8025008e 0x1a6023861f09b2 0x1a4012800100b1) (w 0x1a6000811680b3 0x4143b985c50545 0x1ee09382cd0d46 0x128c27e86310fa5)) (q (w 0x75400783f308c2 0x118406e87d70002 0x1f600085b30022 0x1f4329846112c5) (w 0x75400780470c3e 0x4423080dd0fae 0x15402c80010b66 0x16646d828e80ab))) (q (q (w 0x1e8a03ec00106d5 0xa940df81c303f2 0x64203fc001031a 0x12f402587b700d2) (w 0x22443e9828700ca 0x15442780dd00fa 0x258412d404b8002 0x37403e82870096)) (q (w 0x12e0008055109e 0x14ec02ac0011249 0x195a040c04b00d3 0x15ac1bb83b5002a) (w 0x354023861f0102 0x402585ed0826 0x12c20f8e57004a 0x11e033804a802b)))) (q (q (q (w 0x12c2d981b704b5 0x402380150876 0x11e1aa809a802b 0x118c06e89e101e5) (w 0x5600a80010096 0x1840d1802706e5 0x2472013c6ed0d52 0x219c188404b8002)) (q (w 0x19e000804b02c6 0x1da460f81e51ce9 0x1e4c3cb84b911ba 0x5442c588e50042) (w 0x183c1f488ff0ac6 0x213c45b848705fe 0x142c0338883115e 0x19e02f8003002a))) (q (q (w 0x279c29481ed0d9d 0x156c14082490bce 0x544ed862305aa 0x4307848709b2) (w 0x94c61987b28103 0xa544db85d10ba6 0x26cc47d893f13ce 0x1e343c087870d66)) (q (w 0x28ec0ed408385fe 0x38242e9840d13ce 0x4199860f0282 0x279c0738294811f) (w 0x6c020808f0d9e 0x8a40b6866907c2 0x38fc31180810d76 0x11e42cb8083183e))))))) (q (q (q (q (q (q (w 0x121c285817d02a2 0x4188860f05fe 0x213c3e9844113aa 0xc00a8883115e) (w 0x106000859f00ce 0x7a465284170ee5 0x20600082b513aa 0x123c01883cd0f6d)) (q (w 0xcc44d583491576 0x16e42588c650da6 0x3f44f38d5b0a52 0xa0412485e70d1e) (w 0x542b889d5056a 0x27a018c17d0002 0x175c1fb818101da 0x18ec0078239011a))) (q (q (w 0x69a041cca50362 0x302403d408d825e 0x20c02980870962 0x643e984410036) (w 0x9f40b485710a16 0x1edc018816d04f2 0x213c17f817d011a 0x6603380410002)) (q (w 0x18c1168c9b1c39 0x18e00088668063 0x5f40188b950f6d 0x5b407e801b08fa) (w 0x219c15a82271216 0x104000857113aa 0x22440338019109e 0x134c0b680348033)))) (q (q (q (w 0x29b414085d70bc2 0x110462a868f0c6e 0xc600089d5056a 0x162c039817d07b9) (w 0xaa44b380fe806b 0x159430782d9105e 0x2b3444640418ac6 0x12e42b1837d0082)) (q (w 0x121c0108ba9097e 0x32010c3e9045e 0x1dbc02180710d5a 0x15ec4328c09001e) (w 0x1a1c029855b0afa 0x1edc4ea84410062 0x213c45b822f11f2 0x3600084d90cb2))) (q (q (w 0x1da4432855b0061 0x84188800d0dca 0x142c17f86590fa6 0x213c45784d90006) (w 0x22dc1f480151106 0x19c00c88910002 0x220c01c884e801b 0x2662006c00d002a)) (q (w 0xc4400a888113be 0x4132400f8002 0x92010c45d0033 0x3400780050976) (w 0xac027400f8002 0x14ec4928025002a 0x249401283810002 0xc6000800d0a76))))) (q (q (q (q (w 0x220401c84f30049 0x3c30f8031109a 0x400684d9002a 0xbfc0be8084801f) (w 0x3400084ba8063 0x92006c00f0066 0x11945c2400f800a 0x400a89df0067)) (q (w 0x5444088791106 0x41024041801a 0x13e00082628087 0x372033c0010501) (w 0x406f40838002 0x23600080be810b 0x5b2047c00104ad 0x415a40918002))) (q (q (w 0x256000896a8127 0x278204cc00106fd 0x40c3409b8002 0x27e00082e6813b) (w 0x1102050c0010685 0x423a40a98002 0x2c600080ca815b 0x6ba059c00104a9)) (q (w 0x417640b78002 0x2ee00085b68173 0x1bc205ec0010bed 0x43ce40bf8002) (w 0x31600083d48183 0x75a064c0010ffd 0x401d40cb8002 0x33600089228077)))) (q (q (q (w 0x24ba067c0011545 0x424f40d18002 0x35e000831081ab 0x230a06dc0010a65) (w 0x414340dd8002 0x396000827e81bf 0x2752073c00102b5 0x439240e98002)) (q (w 0x3ce000894281db 0xd3207ac001044d 0x44bb40f98002 0x3fe000816281fb) (w 0x582080c0010561 0x401641058002 0x5e0008016805b 0xbf2083c0010255))) (q (q (w 0x438041098002 0x31e00080c68217 0x54a04bc001012d 0x4032410d8002) (w 0x43e00083e480cb 0x362088c00104b1 0x41da40d98002 0x600089748227)) (q (w 0x2f440580571139 0x15e06b800d002a 0x223c45b80e71c0d 0x35c00680571136) (w 0x227202bc041000a 0x1a6006825b00d2 0x3a407881590089 0x19c46d8326808b)))))) (q (q (q (q (q (w 0x13f40d281150d52 0x1edc3008091045a 0x3a4c093805b00ea 0x2a446080f1008a) (w 0x3a43e989b1099a 0x2460be80f908b6 0x313205ec0e71709 0x10a450186f70d5a)) (q (w 0x34c035805b06e6 0x10fc4cb80e101e2 0xba402382c31522 0x5f405e88af06aa) (w 0x2f607482ff0812 0x1ac214801f1405 0xb0c548843f01a6 0x22bc1aa80e301c2))) (q (q (w 0x5f4232805110c2 0xbfc05e860f0812 0x5f402c401f804a 0x1a4048801e80b3) (w 0x7e020805700be 0x122019c0e70065 0xbfc02c806b004e 0x10240be860f00a2)) (q (w 0x11c07080e306aa 0xe9401d809e804f 0x22dc02580ff002a 0xee00f800d1136) (w 0x39c44d803f0fa1 0x9c447403f801a 0x22ac01d88b7007e 0x1040018057003e)))) (q (q (q (w 0xee0a28066803f 0x176c0748ae30035 0xcc427403f8bba 0x3400f8845109a) (w 0x63c40e80ae803f 0x1d8c6be85ab0c2a 0x162c22780730dbe 0x7c11782ff0062)) (q (w 0x1b4018c50b0006 0x2ec44e403381ae 0x167c019861f0cae 0x3412d800d003e) (w 0x116c02580188067 0x34d2023c0330083 0xb6427786970156 0x1264b7837d04a2))) (q (q (w 0x22ea018c031008d 0x1cc02340519012 0xc600f80310c1e 0x1acc47587fb0091) (w 0x1e0438587930306 0x3acc16282e50dbe 0x162c1aa8a730982 0x183c0fe82ff05d2)) (q (w 0x279444188af0db2 0x7c0018015004a 0x119400c401f8062 0xcc023c0e70063) (w 0x26c018401f803e 0x3400f8845109e 0x7e1d3807e801b 0x3fc05f80c70035))))) (q (q (q (q (w 0x7c019c00d0556 0x3408680ff116e 0xe9403f8032803f 0x43407f801f0067) (w 0xc24142401f801a 0x1943e9809d01da 0x7c2cf810d0556 0xbdc04c401f801a)) (q (w 0x3fc019801e80af 0x31200fc00d021a 0xce2f880df01d2 0x2e40e7405f801a) (w 0xb5402740658132 0x3940324069816a 0x17c0124065801a 0x3400a82e080bf))) (q (q (w 0x121c03488de802b 0x3404784bd0236 0x312034c0050c1e 0x3bc0e787a3007e) (w 0x23c3e980e90142 0xfe00680df017e 0x194403480650f91 0x3942f7802d1a1e)) (q (w 0x17c00a800d007e 0x1194003809e80cb 0x1943e880691136 0x3942f7802d011e) (w 0x17c00a800d007e 0x8bc02b8956800f 0x1c00a8005007e 0x7c006802d00be)))) (q (q (q (w 0x41416780ee800f 0x12c03180a901d2 0x1edc27b8c72801b 0xd3c02c86df11f2) (w 0x2aa4604804b0892 0x104c72980830226 0x1c427888305fe 0x2b200ac7d3004a)) (q (w 0x7e0038093095e 0x6a00ac0151139 0x414021403f821e 0x1f44414043810a) (w 0xb3200ac891002a 0xfdc269808b0ee6 0x16c2438d8080b3 0x64407780d70f6e))) (q (q (w 0xcdc05480e9001a 0x1f4c003804b114e 0x2a40748190801b 0x1f4c006812f0f6e) (w 0x3194040400d8096 0x17e05480531456 0x19647c8371091d 0x174c20688351425)) (q (w 0x249c2128c1f029e 0x254c3c9892911ba 0x1a6307833705fe 0x46427a81030405) (w 0x21c04e801b00f2 0x1a425a807b0112 0x35c30784870c56 0x14c022805900be))))))))) (q (q (q (q (q (q (w 0x1edc3e980a901d2 0xc20f800d00ca 0x229c19b88af109e 0x3ea006c007116e) (w 0x12c0318101020e 0x166003809301d2 0x22c011847100e1 0x14c6988c6509a6)) (q (w 0x1943e987b70152 0x213c074809300b2 0x196406b80070b3e 0xcdc006859f0efe) (w 0x1c44e88a7002a 0xe0c04e803e801b 0x408580e901b6 0x8e08882ab0be2))) (q (q (w 0x6a01fc0c101ad 0x344406d8b950706 0x42c00080df01d2 0x121c15040018be2) (w 0x406b81450f6e 0x229c04780f50196 0x8c2f8810b01be 0x54006889d000e)) (q (w 0x2d406240019122 0x5600387ca801b 0x8e30780571471 0x202bc08318e5) (w 0x84000405981ce 0x70402a400180b2 0x600080248043 0x37202cc007114d)))) (q (q (q (w 0x35c00288830096 0x103c58d405f8002 0x17e02c805f0002 0x17c06b80c1109d) (w 0xa6c17b86be80c7 0x2dc02584bd0312 0x1be2032c08f0096 0x1cdc2cb85690166)) (q (w 0x23845f98cdf014a 0x121c08d81231946 0x142403288830812 0x229c457860f097a) (w 0x18c003884f005a 0x381202fc05f0002 0x35a031c2ab0312 0x19602f82b701ba))) (q (q (w 0x220407585dd01e9 0x3c15b80650db2 0x196000843b00be 0x1774003804300ad) (w 0xe8c15b86090bb6 0x195c084404388c6 0x187c02f80431cb6 0x2aa021c41f00ca)) (q (w 0xdf416c84ef0d2e 0x3a9c2ca8b65088a 0x21f451f83550aae 0x24c41cc803910f6) (w 0x1e543cc88dd140a 0x183c25e89530f26 0x400382890006 0x8a02bc0650086))))) (q (q (q (q (w 0x342c4234023805a 0x1ae00385ef00d3 0x8c034c00700d1 0x8e0d58487097a) (w 0x2006c00d0235 0x19402b80430046 0x15e40b8402380be 0x17a402e806701b2)) (q (w 0x24c257801f0bc2 0x1404a88b7000e 0x220c01180d70002 0xa200fc001000a) (w 0x19fc04680610676 0x1ae435d8685176a 0x122014c0e1035a 0xc5c236819d06a2))) (q (q (w 0x321c12882c7183e 0x29c0d6802905b2 0x285c3ca8a0b0d66 0x1e4c46e879b0dd2) (w 0xbfc30784bd12a6 0x684124803a8053 0x8740bb809d1426 0x24c41cc80290402)) (q (w 0x1e6418586ad11ba 0x254c17f879b0f26 0x229c20f8095115e 0xa6003860f097a) (w 0x31c401e80db019d 0x354050824702e2 0x213c047802d01be 0x107c00080950052)))) (q (q (q (w 0x7e00f8023000e 0x3a442780df1bed 0x421d88830072 0x16cc000401f803e) (w 0x26c23180188053 0xa600f80230052 0x3e21d800f0055 0x1a404d802d0019)) (q (w 0xac243803900d6 0x8c00084bd001e 0x443f8029003e 0x340088000801b) (w 0x136478e80128003 0x222400087cb000e 0x1c4548007114a 0x2a5c073851a801b))) (q (q (w 0x22a4006843b00b2 0x229a006c0070002 0x444488a501f2 0x104000400f800e) (w 0x4e02680008023 0x211c084802710f5 0x217c14c83c908ca 0x1c00086511142)) (q (w 0x2294006800f114e 0x25c07b400d800e 0x1edc1168c8c801f 0x2a4078804500b6) (w 0xd3c07c845b01d2 0x407c87d31362 0x22da00fc011001a 0x1c008801f0042)))))) (q (q (q (q (q (w 0x213c06f8018803f 0x8200cc00108b6 0x4400f801901f2 0x4601280070002) (w 0x12200cc3790001 0x15a435989290aa6 0xdcc74786f70dde 0x9a41aa80cd00b6)) (q (w 0x183c2e183370a12 0xba4002800d0812 0x324167401f8022 0x86025810f019a) (w 0x27400f8063109d 0x12c45781ad0042 0x8600988830fa6 0x36403381f502e1))) (q (q (w 0x8e00380830242 0x7621d801d0001 0x23b446382d506c9 0x17a44a284b50046) (w 0x20dc4b4801b09fa 0x2c401b84a30b0a 0x1f4c003800108c2 0x44010801d01ae)) (q (w 0x9c441401b85fe 0x35c457884f0036 0x21bc0088021003a 0x6606f80188037) (w 0xc6c3718a0b17ad 0x1d401780fc803b 0x9e04787a3053a 0x8b401382f70039)))) (q (q (q (w 0x7602d802d0f6e 0xcdc00e8e7300a5 0x1f4c07480db01de 0x6c06f80191106) (w 0x360108011001a 0x2008c5e90045 0x22dc006c00d008e 0x6c07383788037)) (q (w 0x39c00f401d8002 0x220400d88ab10d6 0x1f4200ec00d003a 0x4232809f0012) (w 0x7442685ef011e 0xd4006c01b001a 0x9400080410037 0xcc012401d909e))) (q (q (w 0x6c423401d803a 0x704007401f800e 0x342cf80e700aa 0x400e802508b2) (w 0x6c420400f800e 0x7600f80128037 0x32005c00b109d 0x3d32010c00f1f72)) (q (w 0x13c0a282d50146 0x10e42f480d10662 0x342518083106e 0x2a011c00108be) (w 0x1c000800f0876 0x128c00888368017 0x1184028824305aa 0x7426c884f0016))))) (q (q (q (q (w 0x34009822f0002 0x146c01180508017 0x426c800b01ce 0x1014625400b803a) (w 0x235c466894f086a 0x162c28487170f06 0x1bc44140119092 0x426c800500a2)) (q (w 0x50a00ec00f0876 0xbfc44188af0006 0x34453855d109e 0x76003800b003a) (w 0x7402580310001 0x8bc0018010803b 0x6c002855d0c1e 0x7c006800f0016))) (q (q (w 0x7400f80c3003a 0x5c0004003801a 0x14444184a10006 0x3c00084d9000a) (w 0x220c0798a2c800b 0xc00782ab0026 0x1c0068005114e 0x4600c80028017)) (q (w 0x1e0c260833d0645 0x3c46b873d16ea 0x1dc0088883115e 0x1fa43078003005a) (w 0x342ae800b045e 0x1600388a7000a 0x54010803f0005 0x11940048c2a800f)))) (w 0x14001808f0002 0xe 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h14 h15 h28 h32 h36 h44 h51 h52 h58 h59 h63 h64 h75 h76 h78 h80 h96 h100 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695792 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4010,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1129,(R Z2058 u100 100),Z3097⟩,⟨⟨(R u78 Z291 78),Z4120,(R u78 Z291 78),(R u78 Z291 78)⟩,(R Z1337 u122 122),Z2332,Z3401⟩,⟨(R u78 Z645 78),(R u63 (R u32 Z1562 32) 63),(R Z2485 u80 80),Z3668⟩,⟨Z953,(R u101 Z1890 101),Z2799,Z3873⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4031 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u32 Z1190 32),Z2122,Z3166⟩,⟨⟨(R Z405 u80 80),Z4142,(R Z405 u80 80),(R Z405 u80 80)⟩,(R Z1392 u75 75),Z2367,Z3491⟩,⟨(R (R u78 Z723 78) u80 80),(R u37 (R u1 Z1666 1) 37),Z2586,Z3724⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1932 101),Z2862,Z3900⟩⟩,⟨⟨⟨Z88,Z4054,Z88,Z88⟩,Z1227,(R (R Z2193 u44 44) u59 59),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨(R u78 (R u76 Z486 76) 78),(R u21 Z1456 21),(R u63 Z2394 63),Z3563⟩,⟨(R u85 (R u65 Z873 65) 85),Z1755,Z2691,Z3764⟩,⟨Z1038,(R u37 Z1972 37),Z2908,(R Z3965 u15 15)⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4088,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u121 Z1280 121),(R u76 Z2262 76),Z3321⟩,⟨Z528,(R u32 Z1515 32),Z2450,Z3615⟩,⟨Z923,Z1809,Z2766,Z3823⟩,⟨(R u21 Z1077 21),(R u36 Z2022 36),(R u121 Z2940 121),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4014,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1142 21),(R u57 Z2067 57),(R Z3102 u122 122)⟩,⟨⟨Z334,Z4125,Z334,Z334⟩,Z1341,Z2343,Z3424⟩,⟨Z660,Z1596,(R u57 (R u51 Z2490 51) 57),Z3696⟩,⟨Z967,(R u101 Z1895 101),Z2806,Z3877⟩⟩,⟨⟨⟨Z61,Z4037,Z61,Z61⟩,(R u32 Z1196 32),(R (R Z2141 u44 44) u58 58),(R Z3182 u64 64)⟩,⟨⟨(R u1 Z414 1),Z4146,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1424,(R u78 Z2371 78),Z3508⟩,⟨(R (R Z773 u75 75) u80 80),(R u101 (R u65 Z1692 65) 101),(R Z2592 u122 122),Z3742⟩,⟨Z1016,(R u101 Z1937 101),(R (R Z2880 u52 52) u64 64),Z3905⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4059,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1235,(R Z2218 u75 75),(R u63 (R Z3237 u59 59) 63)⟩,⟨(R u78 Z492 78),(R u85 Z1475 85),Z2412,Z3569⟩,⟨Z896,(R Z1760 u100 100),Z2700,Z3780⟩,⟨(R u21 Z1044 21),(R u101 Z1986 101),(R u57 Z2923 57),(R Z3972 u15 15)⟩⟩,⟨⟨⟨Z173,Z4094,Z173,Z173⟩,Z1296,Z2276,Z3326⟩,⟨(R (R Z537 u12 12) u15 15),Z1533,(R (R Z2460 u44 44) u64 64),Z3619⟩,⟨Z927,(R u36 Z1825 36),Z2771,Z3829⟩,⟨(R u21 Z1083 21),(R u36 Z2028 36),(R u121 Z2944 121),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4021,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1166 85),(R u57 Z2080 57),(R u57 Z3111 57)⟩,⟨⟨Z344,(R Z4130 u60 60),Z344,Z344⟩,(R (R Z1364 u28 28) u59 59),(R Z2354 u14 14),Z3430⟩,⟨(R u78 Z704 78),(R u32 Z1609 32),(R (R Z2562 u52 52) u58 58),Z3712⟩,⟨(R Z984 u115 115),(R u101 (R Z1904 u69 69) 101),(R u63 Z2814 63),Z3881⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4042,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1201,(R Z2164 u122 122),Z3199⟩,⟨⟨(R u65 Z449 65),(R Z4157 u60 60),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u76 Z1434 76),(R u78 Z2375 78),Z3514⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),Z1712,(R (R (R u51 Z2615 51) u52 52) u59 59),Z3752⟩,⟨Z1021,Z1957,(R (R Z2885 u52 52) u64 64),Z3910⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4063,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u57 Z1248 57),(R Z2222 u75 75),Z3307⟩,⟨(R u78 (R u76 Z498 76) 78),(R u85 Z1490 85),Z2421,Z3575⟩,⟨Z901,(R u36 Z1770 36),(R u37 (R u21 Z2720 21) 37),Z3786⟩,⟨(R u85 Z1061 85),(R u101 Z1997 101),(R u57 Z2927 57),(R Z3977 u15 15)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4098 u60 60),(R u76 Z181 76),(R u76 Z181 76)⟩,(R (R Z1311 u28 28) u58 58),Z2299,Z3333⟩,⟨(R (R u76 (R Z613 u75 75) 76) u80 80),(R u78 Z1545 78),Z2466,Z3654⟩,⟨Z932,(R (R u36 Z1841 36) u52 52),Z2790,Z3833⟩,⟨(R u85 Z1106 85),Z2035,(R u121 Z3041 121),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4026,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1171 85),(R u121 Z2102 121),(R u121 Z3137 121)⟩,⟨⟨(R Z400 u80 80),Z4136,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1378,Z2361,Z3470⟩,⟨(R (R u78 Z718 78) u80 80),(R (R u32 (R Z1629 u28 28) 32) u64 64),Z2570,Z3718⟩,⟨Z990,(R u37 Z1908 37),(R u63 Z2826 63),Z3885⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4047 u60 60),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1218,(R Z2169 u122 122),(R Z3207 u122 122)⟩,⟨⟨Z479,Z4163,Z479,Z479⟩,(R Z1442 u96 96),(R u63 Z2385 63),Z3521⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1727 36),(R (R (R u51 Z2619 51) u52 52) u59 59),Z3760⟩,⟨Z1031,(R u37 Z1961 37),Z2903,Z3916⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4084,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u121 Z1268 121),Z2255,(R (R Z3315 u96 96) u127 127)⟩,⟨(R u78 Z502 78),(R u32 Z1504 32),Z2435,Z3591⟩,⟨Z908,(R u51 (R u36 Z1775 36) 51),(R u101 (R u85 Z2746 85) 101),Z3792⟩,⟨(R u85 Z1068 85),Z2011,(R u121 Z2936 121),Z3982⟩⟩,⟨⟨⟨(R u78 Z284 78),Z4115,(R u78 Z284 78),(R u78 Z284 78)⟩,Z1325,(R u101 Z2317 101),Z3341⟩,⟨(R (R u76 Z617 76) u80 80),(R u32 Z1554 32),Z2478,Z3661⟩,⟨(R u51 Z943 51),(R u37 Z1873 37),Z2794,Z3854⟩,⟨(R u85 Z1110 85),Z2051,Z3087,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4011 u60 60),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1130 21),(R Z2059 u100 100),(R Z3099 u122 122)⟩,⟨⟨(R u78 Z293 78),(R Z4121 u60 60),(R u78 Z293 78),(R u78 Z293 78)⟩,(R Z1338 u122 122),Z2335,Z3412⟩,⟨(R u78 Z647 78),(R u63 Z1566 63),(R Z2486 u80 80),Z3670⟩,⟨(R u51 Z954 51),(R u101 Z1891 101),Z2802,Z3874⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4032,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u32 Z1191 32),Z2135,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z406,Z4143,Z406,Z406⟩,(R Z1393 u75 75),(R u78 Z2368 78),Z3495⟩,⟨Z766,(R u37 (R u1 Z1672 1) 37),(R Z2588 u122 122),Z3735⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1933 101),Z2863,Z3901⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4055,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1229 u96 96),(R (R Z2194 u44 44) u59 59),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨(R u76 Z488 76),(R u21 Z1458 21),(R u63 Z2399 63),Z3564⟩,⟨(R u85 (R u65 Z875 65) 85),Z1756,(R (R Z2696 u100 100) u115 115),Z3775⟩,⟨Z1039,(R u37 Z1974 37),Z2909,(R Z3967 u15 15)⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4091,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1282,(R u76 Z2265 76),Z3322⟩,⟨Z532,Z1518,(R (R Z2456 u44 44) u64 64),Z3616⟩,⟨Z924,(R (R Z1814 u100 100) u115 115),Z2767,Z3826⟩,⟨(R u21 Z1078 21),(R u36 Z2023 36),(R u121 Z2941 121),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4017,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1144 21),(R u57 Z2070 57),(R Z3104 u122 122)⟩,⟨⟨Z335,Z4127,Z335,Z335⟩,Z1355,Z2346,Z3425⟩,⟨(R Z670 u69 69),(R (R Z1601 u96 96) u127 127),Z2541,Z3707⟩,⟨Z968,(R u101 Z1896 101),(R u63 (R u51 Z2811 51) 63),Z3878⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4039,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u32 Z1197 32),(R Z2142 u58 58),(R Z3183 u58 58)⟩,⟨⟨(R u1 Z417 1),Z4154,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u76 Z1428 76),Z2372,Z3509⟩,⟨(R Z774 u80 80),(R u101 (R u65 Z1698 65) 101),(R Z2593 u122 122),Z3746⟩,⟨Z1018,(R u101 Z1938 101),(R (R Z2881 u52 52) u64 64),Z3907⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4060,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u57 Z1239 57),(R Z2219 u75 75),Z3301⟩,⟨Z495,(R u85 Z1481 85),Z2413,Z3570⟩,⟨Z897,(R Z1761 u100 100),(R u37 (R u21 Z2710 21) 37),Z3782⟩,⟨(R u21 Z1046 21),(R u101 Z1987 101),(R u57 Z2924 57),(R Z3973 u15 15)⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4095,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1305,(R u37 Z2278 37),Z3327⟩,⟨(R u76 Z606 76),(R u78 Z1536 78),(R (R Z2461 u44 44) u64 64),Z3620⟩,⟨Z928,(R u36 Z1831 36),Z2776,Z3830⟩,⟨(R u21 Z1085 21),(R u36 Z2029 36),(R (R u121 Z2945 121) u122 122),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4023,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1167 85),(R u121 Z2093 121),(R u57 Z3112 57)⟩,⟨⟨Z346,Z4131,Z346,Z346⟩,(R (R Z1365 u28 28) u59 59),Z2356,Z3441⟩,⟨(R u78 Z705 78),(R u32 Z1614 32),(R (R Z2563 u52 52) u58 58),Z3713⟩,⟨(R Z985 u115 115),Z1905,(R u63 Z2815 63),Z3882⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4044,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u32 Z1202 32),(R Z2166 u122 122),Z3200⟩,⟨⟨(R Z455 u75 75),Z4158,(R Z455 u75 75),(R Z455 u75 75)⟩,Z1435,Z2376,Z3515⟩,⟨Z830,(R u36 Z1723 36),(R (R (R u51 Z2616 51) u52 52) u59 59),Z3756⟩,⟨Z1022,Z1958,Z2897,Z3913⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4081,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u57 Z1251 57),Z2250,(R (R Z3312 u96 96) u127 127)⟩,⟨(R u76 Z499 76),Z1496,Z2426,Z3577⟩,⟨Z903,(R u51 (R u36 Z1771 36) 51),(R u101 (R u85 Z2736 85) 101),Z3787⟩,⟨(R u85 Z1062 85),(R u101 Z1998 101),(R u57 Z2928 57),(R (R Z3978 u15 15) u60 60)⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4099,(R u76 Z184 76),(R u76 Z184 76)⟩,(R (R Z1312 u28 28) u58 58),(R u101 Z2304 101),Z3337⟩,⟨(R (R u76 (R Z614 u75 75) 76) u80 80),(R u78 Z1546 78),Z2467,Z3656⟩,⟨Z934,(R (R (R u36 Z1842 36) u44 44) u52 52),Z2791,Z3835⟩,⟨(R u85 Z1107 85),Z2045,Z3083,Z4000⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4028,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1182,(R u121 Z2106 121),(R u121 Z3138 121)⟩,⟨⟨(R Z401 u80 80),Z4137,(R Z401 u80 80),(R Z401 u80 80)⟩,(R Z1388 u75 75),(R u78 Z2362 78),Z3471⟩,⟨(R (R u78 Z719 78) u80 80),(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2579,Z3719⟩,⟨Z992,(R u37 Z1910 37),Z2842,Z3886⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4048,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1220,Z2170,(R Z3209 u122 122)⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R Z4165 u60 60),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,(R u21 Z1449 21),Z2387,Z3524⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1728 36),Z2684,Z3761⟩,⟨Z1033,(R u37 Z1969 37),Z2904,(R Z3961 u15 15)⟩⟩,⟨⟨⟨Z141,Z4085,Z141,Z141⟩,(R u121 Z1271 121),(R u76 Z2256 76),Z3317⟩,⟨(R u78 Z503 78),Z1507,Z2437,Z3598⟩,⟨Z920,(R u51 Z1782 51),Z2753,Z3810⟩,⟨(R u85 Z1073 85),(R u36 Z2016 36),(R u121 Z2937 121),Z3983⟩⟩,⟨⟨⟨(R u78 Z287 78),Z4116,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1326,Z2325,Z3351⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u63 (R u32 Z1557 32) 63),Z2482,Z3663⟩,⟨Z944,(R u37 Z1879 37),Z2796,Z3861⟩,⟨(R u85 Z1111 85),Z2052,Z3088,Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4012 u60 60),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1131 21),(R Z2060 u100 100),(R Z3100 u122 122)⟩,⟨⟨(R Z296 u69 69),Z4122,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1339 u122 122),Z2340,Z3415⟩,⟨(R u78 Z648 78),(R u63 Z1571 63),(R Z2487 u80 80),Z3680⟩,⟨(R u51 Z956 51),(R u101 Z1892 101),Z2803,Z3875⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4034,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u32 Z1193 32),(R (R Z2138 u44 44) u58 58),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4144,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1422,Z2369,Z3496⟩,⟨(R (R Z771 u75 75) u80 80),(R u37 (R u1 Z1677 1) 37),(R Z2589 u122 122),Z3737⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1934 101),Z2869,Z3902⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4056,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1230 u96 96),(R (R Z2195 u44 44) u59 59),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨(R u76 Z489 76),(R u21 Z1462 21),(R Z2404 u15 15),Z3566⟩,⟨Z883,Z1757,(R (R Z2697 u100 100) u115 115),Z3776⟩,⟨Z1040,Z1983,Z2910,(R Z3970 u15 15)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4092,(R Z162 u12 12),(R Z162 u12 12)⟩,Z1288,(R u76 Z2268 76),Z3323⟩,⟨(R (R Z533 u12 12) u15 15),(R Z1525 u14 14),(R (R Z2458 u44 44) u64 64),Z3617⟩,⟨Z925,(R u36 Z1819 36),Z2768,Z3827⟩,⟨(R u21 Z1080 21),(R u36 Z2024 36),(R u121 Z2942 121),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4018,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1156 85),(R u57 Z2074 57),Z3105⟩,⟨⟨Z336,Z4128,Z336,Z336⟩,Z1358,(R Z2351 u14 14),Z3427⟩,⟨(R u78 Z702 78),(R (R Z1603 u96 96) u127 127),Z2548,Z3708⟩,⟨Z970,(R u101 Z1898 101),(R u51 Z2812 51),Z3879⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4040,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u32 Z1199 32),(R (R Z2143 u44 44) u58 58),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z429,Z4155,Z429,Z429⟩,Z1429,(R u78 Z2373 78),Z3510⟩,⟨(R (R Z775 u75 75) u80 80),(R u101 (R u65 Z1703 65) 101),(R u51 Z2607 51),Z3747⟩,⟨Z1019,(R u101 Z1939 101),(R Z2883 u64 64),Z3908⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4061,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u57 Z1242 57),(R Z2220 u75 75),Z3302⟩,⟨(R u78 (R u76 Z496 76) 78),(R u85 Z1487 85),Z2415,Z3572⟩,⟨Z898,(R Z1762 u100 100),(R u37 (R u21 Z2716 21) 37),Z3783⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1988 101),(R u57 Z2925 57),(R Z3975 u15 15)⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4096,(R u76 Z178 76),(R u76 Z178 76)⟩,(R Z1309 u28 28),(R u37 Z2285 37),Z3328⟩,⟨(R u76 Z611 76),(R u78 Z1543 78),Z2462,Z3652⟩,⟨Z929,(R (R (R u36 Z1839 36) u44 44) u52 52),Z2777,Z3831⟩,⟨(R u85 Z1103 85),(R u36 Z2030 36),(R u121 Z3028 121),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4024,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1168 85),(R u121 Z2096 121),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R Z349 u69 69),Z4133,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R Z1366 u28 28) u59 59),Z2358,Z3447⟩,⟨(R u78 Z707 78),(R u32 Z1620 32),(R (R Z2565 u52 52) u58 58),Z3715⟩,⟨(R Z988 u115 115),(R u37 Z1906 37),(R u63 (R u51 Z2823 51) 63),Z3883⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4045,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1214,(R Z2167 u122 122),(R Z3205 u122 122)⟩,⟨⟨Z459,Z4159,Z459,Z459⟩,(R u76 Z1436 76),Z2382,Z3517⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1724 36),(R (R u51 Z2617 51) u52 52),Z3758⟩,⟨Z1025,(R u37 Z1959 37),Z2898,Z3914⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4082,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1256,Z2252,(R (R Z3313 u96 96) u127 127)⟩,⟨(R u76 Z500 76),Z1500,(R Z2429 u127 127),Z3578⟩,⟨Z904,(R u51 (R u36 Z1773 36) 51),(R u101 (R u85 Z2742 85) 101),Z3789⟩,⟨(R u85 Z1064 85),(R u101 Z1999 101),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3979 u15 15)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4100,(R Z190 u100 100),(R Z190 u100 100)⟩,(R Z1313 u58 58),(R u101 Z2307 101),Z3338⟩,⟨(R u76 (R Z615 u75 75) 76),(R Z1548 u96 96),Z2472,Z3658⟩,⟨Z936,(R (R (R u36 Z1843 36) u44 44) u52 52),Z2792,Z3837⟩,⟨(R u85 Z1108 85),Z2046,Z3084,Z4001⟩⟩⟩,⟨⟨⟨⟨Z35,Z4029,Z35,Z35⟩,(R u32 Z1187 32),Z2112,(R Z3155 u127 127)⟩,⟨⟨(R Z403 u80 80),(R Z4138 u60 60),(R Z403 u80 80),(R Z403 u80 80)⟩,(R Z1390 u75 75),(R u78 Z2365 78),Z3473⟩,⟨(R (R u78 Z720 78) u80 80),(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2580,Z3721⟩,⟨Z995,(R u37 Z1911 37),(R (R Z2858 u115 115) u127 127),Z3898⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4051,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1221,Z2188,(R Z3210 u122 122)⟩,⟨(R (R Z481 u12 12) u14 14),(R u21 Z1452 21),(R u63 Z2388 63),Z3525⟩,⟨(R u85 (R u65 Z862 65) 85),Z1729,Z2686,Z3762⟩,⟨Z1036,(R u37 Z1970 37),Z2906,(R Z3963 u15 15)⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4086,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u121 Z1274 121),(R u76 Z2259 76),Z3318⟩,⟨(R u78 Z504 78),(R u32 Z1511 32),Z2439,Z3613⟩,⟨Z921,Z1783,Z2764,Z3816⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u36 Z2017 36),(R u121 Z2938 121),Z3984⟩⟩,⟨⟨⟨(R u78 Z288 78),Z4118,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1328,Z2329,Z3352⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u32 Z1558 32),(R Z2483 u80 80),Z3665⟩,⟨(R u51 Z945 51),(R u37 (R Z1888 u5 5) 37),Z2797,Z3866⟩,⟨(R u85 Z1112 85),Z2053,Z3095,Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4013,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1133 21),Z2064,(R Z3101 u122 122)⟩,⟨⟨Z331,Z4124,Z331,Z331⟩,(R Z1340 u122 122),Z2341,Z3420⟩,⟨(R u78 Z650 78),Z1591,Z2488,Z3689⟩,⟨Z957,(R u101 Z1894 101),Z2804,Z3876⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4036,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1195,(R (R Z2140 u44 44) u58 58),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u1 Z411 1),(R Z4145 u60 60),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u76 Z1423 76),(R u78 Z2370 78),Z3501⟩,⟨(R (R Z772 u75 75) u80 80),(R u37 (R u1 Z1678 1) 37),(R Z2591 u122 122),Z3739⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z1936 101),Z2875,Z3904⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4057,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1232 u96 96),Z2217,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨(R u78 Z491 78),Z1470,Z2409,Z3568⟩,⟨Z894,Z1758,(R (R Z2698 u100 100) u115 115),Z3778⟩,⟨Z1041,(R u101 Z1985 101),Z2911,(R Z3971 u15 15)⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4093,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1293,(R Z2270 u100 100),Z3325⟩,⟨(R (R Z534 u12 12) u15 15),(R u78 Z1532 78),(R Z2459 u64 64),Z3618⟩,⟨Z926,(R u36 Z1822 36),Z2770,Z3828⟩,⟨(R u21 Z1081 21),Z2025,(R u121 Z2943 121),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4020,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1157 85),(R u57 Z2076 57),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z343,Z4129,Z343,Z343⟩,(R (R Z1363 u28 28) u59 59),(R Z2353 u14 14),Z3428⟩,⟨(R u78 Z703 78),(R u32 Z1608 32),Z2560,Z3710⟩,⟨Z979,(R u101 Z1901 101),(R u51 Z2813 51),Z3880⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4041,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u32 Z1200 32),Z2152,Z3194⟩,⟨⟨(R u65 Z437 65),(R Z4156 u60 60),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u76 Z1430 76),(R u78 Z2374 78),Z3512⟩,⟨(R u32 Z797 32),(R u101 (R u65 Z1704 65) 101),(R u51 Z2613 51),Z3749⟩,⟨Z1020,(R u101 Z1941 101),(R (R Z2884 u52 52) u64 64),Z3909⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4062 u60 60),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u57 Z1245 57),(R Z2221 u75 75),Z3304⟩,⟨(R u78 (R u76 Z497 76) 78),(R u85 Z1488 85),Z2417,Z3574⟩,⟨Z899,Z1765,(R u37 (R u21 Z2719 21) 37),Z3784⟩,⟨(R u85 Z1060 85),(R u101 Z1995 101),(R u57 Z2926 57),(R Z3976 u15 15)⟩⟩,⟨⟨⟨Z179,(R Z4097 u60 60),Z179,Z179⟩,(R (R Z1310 u28 28) u58 58),(R u37 Z2287 37),Z3331⟩,⟨(R (R u76 (R Z612 u75 75) 76) u80 80),Z1544,Z2464,Z3653⟩,⟨Z930,(R (R u36 Z1840 36) u44 44),Z2778,Z3832⟩,⟨(R u85 Z1104 85),Z2031,(R u121 Z3029 121),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4025,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1169 85),(R u121 Z2100 121),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z370,Z4135,Z370,Z370⟩,(R Z1367 u59 59),(R u78 Z2359 78),Z3449⟩,⟨(R u78 Z717 78),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R Z2567 u52 52) u58 58),Z3716⟩,⟨Z989,(R u37 Z1907 37),(R u63 (R u51 Z2824 51) 63),Z3884⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4046,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1215,(R Z2168 u122 122),(R Z3206 u122 122)⟩,⟨⟨Z469,(R Z4162 u60 60),Z469,Z469⟩,(R u76 Z1440 76),Z2383,Z3519⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1726 36),(R (R (R u51 Z2618 51) u52 52) u59 59),Z3759⟩,⟨Z1027,(R u37 Z1960 37),Z2900,(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4083,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u121 Z1265 121),(R u76 Z2253 76),(R (R Z3314 u96 96) u127 127)⟩,⟨(R u76 Z501 76),(R u32 Z1501 32),(R Z2432 u127 127),Z3579⟩,⟨Z906,(R u36 Z1774 36),(R u101 (R u85 Z2745 85) 101),Z3791⟩,⟨(R u85 Z1065 85),(R u101 Z2000 101),(R u121 Z2935 121),Z3981⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u14 14),Z4114,(R (R Z271 u5 5) u14 14),(R (R Z271 u5 5) u14 14)⟩,(R (R Z1314 u28 28) u58 58),(R u101 Z2311 101),Z3339⟩,⟨(R (R u76 (R Z616 u75 75) 76) u80 80),Z1553,Z2473,Z3660⟩,⟨Z941,(R (R (R u36 Z1844 36) u44 44) u52 52),Z2793,Z3839⟩,⟨(R u85 Z1109 85),Z2047,Z3086,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4030,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1189,Z2117,Z3158⟩,⟨⟨(R Z404 u80 80),Z4139,(R Z404 u80 80),(R Z404 u80 80)⟩,(R Z1391 u75 75),Z2366,Z3488⟩,⟨(R (R u78 Z721 78) u80 80),Z1659,Z2583,Z3722⟩,⟨(R Z1010 u28 28),(R u37 Z1913 37),Z2859,Z3899⟩⟩,⟨⟨⟨Z87,Z4052,Z87,Z87⟩,Z1224,(R (R Z2191 u44 44) u59 59),(R u63 Z3231 63)⟩,⟨(R (R Z482 u12 12) u14 14),(R u21 Z1455 21),(R u63 Z2390 63),Z3557⟩,⟨(R u85 (R u65 Z868 65) 85),Z1732,Z2688,Z3763⟩,⟨Z1037,(R u37 Z1971 37),Z2907,(R Z3964 u15 15)⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4087,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u121 Z1277 121),Z2261,Z3319⟩,⟨Z505,(R u32 Z1513 32),Z2444,Z3614⟩,⟨Z922,(R u51 Z1785 51),Z2765,Z3817⟩,⟨Z1076,Z2019,(R u121 Z2939 121),Z3985⟩⟩,⟨⟨⟨(R u78 Z290 78),Z4119,(R u78 Z290 78),(R u78 Z290 78)⟩,(R Z1336 u122 122),Z2330,Z3378⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u63 (R u32 Z1560 32) 63),(R Z2484 u80 80),Z3666⟩,⟨(R u51 Z946 51),(R u101 Z1889 101),Z2798,Z3868⟩,⟨Z1128,Z2057,Z3096,Z4009⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
