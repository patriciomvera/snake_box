import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2733144 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087604776) (lf 57349) (lf 57349)) (lf 1925295) (lf 8781650092566125265038) (lf 1153060609606910172)) (node (node (lf 95118293082253) (lf 139653412798566) (lf 95118293082253) (lf 95118293082253)) (lf 12282388627) (lf 68725987057755) (lf 3326235)) (node (lf 10537361555) (lf 8389107765) (lf 6913040483) (lf 3539273)) (node (lf 125906229469349) (lf 12027736550504854511622) (lf 17114718415) (lf 3441021))) (node (node (node (lf 2483101701) (lf 12080472116) (lf 2483101701) (lf 2483101701)) (lf 11611185293) (lf 5839151123) (lf 1153061709118554302)) (node (lf 44533509398537) (lf 34638307680295) (lf 139103322218701) (lf 3506473)) (node (lf 121508719763613) (lf 1135011022429913244) (lf 129757741613220) (lf 3359067)) (node (lf 56627600613383) (lf 180325276221448) (lf 130857723101360) (lf 125353990062096))) (node (node (node (lf 4764917767) (lf 15033983072) (lf 4764917767) (lf 4764917767)) (lf 16040468655) (lf 14765719748) (lf 3187075)) (node (lf 14161207443) (lf 855785096552431766) (lf 12913153249393756520526) (lf 3424565)) (node (lf 999903581619568782) (lf 140200551833775) (lf 893035) (lf 3375461)) (node (lf 8486322024707362447522) (lf 7315529805) (lf 1728691) (lf 10469859356))) (node (node (node (lf 73733) (lf 126458870415456) (lf 73733) (lf 73733)) (lf 97318390276241) (lf 16711885015) (lf 3293455)) (node (lf 47832446984199) (lf 12685107379) (lf 17114587351) (lf 3408193)) (node (lf 1859747) (lf 6778560517) (lf 15906676909) (lf 3211631)) (node (lf 101716168335497) (lf 5436465223) (lf 16980598971) (lf 15033720928)))) (node (node (node (node (lf 1106053) (lf 126455112319016) (lf 1106053) (lf 1106053)) (lf 1417261) (lf 5436448785) (lf 1153060608667254972)) (node (node (lf 918828892453707908) (lf 16913358972) (lf 918828892453707908) (lf 918828892453707908)) (lf 4094074917) (lf 53332555702301) (lf 3178789)) (node (lf 12550627475) (lf 68723570810925) (lf 55531981545509) (lf 3260747)) (node (lf 125905692565637) (lf 127008023044231) (lf 140203773452463) (lf 3383707))) (node (node (node (lf 4630814725) (lf 139650057355316) (lf 4630814725) (lf 4630814725)) (lf 15906218125) (lf 1728659) (lf 141304359002361)) (node (lf 97317584773261) (lf 1396149973036711958) (lf 14832738461) (lf 3244331)) (node (lf 990895282853224588) (lf 4228341815) (lf 1612349146651181094) (lf 3293533)) (node (lf 88859811084653856798556166) (lf 1695949) (lf 1007715) (lf 138548129792016))) (node (node (node (lf 11208351879) (lf 2031811) (lf 11208351879) (lf 11208351879)) (lf 16040583343) (lf 1540282755446358086) (lf 3260675)) (node (lf 434195) (lf 136901614297257) (lf 15101321435) (lf 3359031)) (node (lf 15100813469) (lf 4228358193) (lf 1941739) (lf 3506533)) (node (lf 1384489) (lf 7315628109) (lf 17181909176) (lf 139648446742556))) (node (node (node (lf 2751602697) (lf 138553498501216) (lf 2751602697) (lf 2751602697)) (lf 797232803100295312) (lf 1794139) (lf 3293461)) (node (lf 118209782145171) (lf 12819325083) (lf 53332690051153) (lf 3522881)) (node (lf 55528357437477) (lf 15369543813) (lf 139104127590573) (lf 3342703)) (node (lf 828759099802173604) (lf 7449731143) (lf 9372081034554964132026) (lf 15436374118)))) (node (node (node (node (lf 1204359) (lf 138549740404776) (lf 1204359) (lf 1204359)) (lf 7315267629) (lf 15101206735) (lf 1720444884832075838)) (node (node (lf 11745239183) (lf 17047683198) (lf 11745239183) (lf 11745239183)) (lf 103915996995749) (lf 12839492372788972978204) (lf 3211559)) (node (lf 1286173) (lf 139100906021045) (lf 13134568224772871192612) (lf 3277139)) (node (lf 8412490009117514285188) (lf 1035945575395639430) (lf 16040960209) (lf 3539327))) (node (node (node (lf 11074117765) (lf 125356540198966) (lf 11074117765) (lf 11074117765)) (lf 4228259887) (lf 14832836819) (lf 141304358969569)) (node (lf 7674638256168252850316) (lf 101717107957927) (lf 1826911) (lf 3178801)) (node (lf 14966595735) (lf 8523341871) (lf 127008828350631) (lf 3318163)) (node (lf 127005338443943) (lf 1695939) (lf 811059) (lf 92369446043676))) (node (node (node (lf 13356032135) (lf 125358687682646) (lf 13356032135) (lf 13356032135)) (lf 3288719401) (lf 122610110881991) (lf 3350935)) (node (lf 1243022086335774724) (lf 136351858475176) (lf 140202833862863) (lf 3506487)) (node (lf 1335331) (lf 21475344432) (lf 1941613) (lf 3424615)) (node (lf 10920688686960707141640) (lf 14832738501) (lf 2056315) (lf 12080930868))) (node (node (node (lf 92368171745412) (lf 15772450916) (lf 92368171745412) (lf 92368171745412)) (lf 3557187603) (lf 14967087323) (lf 3375385)) (node (lf 118209782145159) (lf 9224227824150620029082) (lf 193520556818512) (lf 3293509)) (node (lf 55528894275589) (lf 6912860231) (lf 69826438291535) (lf 3424627)) (node (lf 828759099802157192) (lf 16040730831) (lf 1711436586065690716) (lf 2031651)))) (node (node (node (node (lf 1597587) (lf 117659824472116) (lf 1597587) (lf 1597587)) (lf 12685025453) (lf 15101206673) (lf 141304358985919)) (node (lf 113811198697607) (lf 101167217918116) (lf 139103053766813) (lf 3375401)) (node (lf 121506840682651) (lf 139100905971869) (lf 129757741859012) (lf 3424599)) (node (lf 30239724216359) (lf 180325276237892) (lf 17248919729) (lf 100065222246416))) (node (node (node (lf 1105927) (lf 16644489270) (lf 1105927) (lf 1105927)) (lf 4228243471) (lf 120960776290500) (lf 17249050849)) (node (lf 188435) (lf 105015642742935) (lf 69825498701911) (lf 3326257)) (node (lf 14966841499) (lf 12819325111) (lf 127008761233574) (lf 3473761)) (node (lf 100617059360903) (lf 1053962173398220994) (lf 2056403) (lf 117658213859356))) (node (node (node (lf 2751537159) (lf 16644751446) (lf 2751537159) (lf 2751537159)) (lf 3288670225) (lf 972895731106496662) (lf 3514795)) (node (lf 3691175943) (lf 4228341811) (lf 14967070935) (lf 3277117)) (node (lf 811043) (lf 1728707) (lf 13429720636300764741676) (lf 3178861)) (node (lf 1333091880732491784) (lf 14832738445) (lf 8523833435) (lf 1597603))) (node (node (node (lf 42333143965709) (lf 15435915366) (lf 42333143965709) (lf 42333143965709)) (lf 12282405043) (lf 16846151899) (lf 3490073)) (node (lf 1269787) (lf 8389107771) (lf 9445746397716005126304) (lf 3408201)) (node (lf 99517413531813) (lf 6912794631) (lf 13503584176538449985582) (lf 3219847)) (node (lf 1532077) (lf 13893165199) (lf 1711436585126035516) (lf 17046683683))))) (node (node (node (node (node (lf 155653) (lf 117659019165736) (lf 155653) (lf 155653)) (lf 1532067) (lf 1712209) (lf 1153060609606910140)) (node (node (lf 112710479126669) (lf 2031723) (lf 112710479126669) (lf 112710479126669)) (lf 12550824083) (lf 53332555816989) (lf 3391773)) (node (lf 12550643867) (lf 4094009373) (lf 15504023779) (lf 3162443)) (node (lf 125905424130181) (lf 127008023109831) (lf 17114718383) (lf 3506557))) (node (node (node (lf 4630585349) (lf 15772057652) (lf 4630585349) (lf 4630585349)) (lf 15906218149) (lf 1522266157846519826) (lf 1153061709118423230)) (node (lf 10035244958226898321416) (lf 30239992635415) (lf 123709890863261) (lf 3522857)) (node (lf 990879889489084556) (lf 1135011022429847708) (lf 1892455) (lf 3391835)) (node (lf 56628540203047) (lf 745549) (lf 1153052362329948336) (lf 126453501706256))) (node (node (node (lf 10134560903) (lf 15302418532) (lf 10134560903) (lf 10134560903)) (lf 12819226791) (lf 1761367) (lf 3195139)) (node (lf 12013756563) (lf 855784546461073558) (lf 12913288357382577635406) (lf 3473717)) (node (lf 999903581619536014) (lf 17114325175) (lf 909419) (lf 3391845)) (node (lf 8486285992611741450374) (lf 5436448781) (lf 137454121795762) (lf 15771861020))) (node (node (node (lf 2751537157) (lf 15033262176) (lf 2751537157) (lf 2751537157)) (lf 11879686313) (lf 136904298930391) (lf 3457297)) (node (lf 10256777044238822162438) (lf 12685107355) (lf 17114587343) (lf 3440961)) (node (lf 1351717) (lf 1459221259950268420) (lf 16980484301) (lf 3244399)) (node (lf 101716705222821) (lf 6376005711) (lf 17114816731) (lf 15301640227)))) (node (node (node (node (lf 1204357) (lf 11275165736) (lf 1204357) (lf 1204357)) (lf 3288703013) (lf 53331750395921) (lf 2089087)) (node (node (lf 1216014783430647814) (lf 17046683755) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 1387141674136125476) (lf 68725987057693) (lf 3227941)) (node (lf 14698111123) (lf 68723570810909) (lf 1603340847750594628) (lf 3293515)) (node (lf 125906229436549) (lf 1035945575865442498) (lf 140203773255855) (lf 3408255))) (node (node (node (lf 9463472261) (lf 13087719478) (lf 9463472261) (lf 9463472261)) (lf 8707709976289488437388) (lf 14698602707) (lf 17249067261)) (node (lf 6493974569610265067656) (lf 1396146124410372118) (lf 16980353181) (lf 3260715)) (node (lf 10805797015) (lf 8523341883) (lf 1612345298024710182) (lf 3342685)) (node (lf 88859811120685952352403462) (lf 1679555) (lf 1007699) (lf 139647641436176))) (node (node (node (lf 13355835527) (lf 16913031292) (lf 13355835527) (lf 13355835527)) (lf 16040452239) (lf 1540282755446358038) (lf 3293443)) (node (lf 237573) (lf 136901614280873) (lf 123710025162959) (lf 3408183)) (node (lf 15100813457) (lf 175926021685296) (lf 1958123) (lf 3539301)) (node (lf 26940786663461) (lf 14027432133) (lf 140754200232120) (lf 11274616867))) (node (node (node (lf 335881) (lf 139653010145376) (lf 335881) (lf 335881)) (lf 1466419) (lf 6376104027) (lf 3227927)) (node (lf 12282159239) (lf 16845889723) (lf 1585320401457348688) (lf 3547567)) (node (lf 55528894308389) (lf 1026932878448541828) (lf 130307497500845) (lf 3482023)) (node (lf 792726454291169416) (lf 7449862223) (lf 2072701) (lf 1925155)))) (node (node (node (node (lf 1335431) (lf 139649252048936) (lf 1335431) (lf 1335431)) (lf 7315234853) (lf 14027448465) (lf 1720444884831944766)) (node (node (lf 13892722831) (lf 139654889193596) (lf 13892722831) (lf 13892722831)) (lf 103916265447589) (lf 15101305051) (lf 3227943)) (node (lf 4093878299) (lf 139100906021021) (lf 1603340847750348836) (lf 3342675)) (node (lf 8412526037914533249156) (lf 5436399685) (lf 16040960177) (lf 10939924496))) (node (node (node (lf 13221601413) (lf 126456051843126) (lf 13221601413) (lf 13221601413)) (lf 7449485359) (lf 14564352197) (lf 17249067233)) (node (lf 7674638256168252850312) (lf 105015777091751) (lf 53332690034775) (lf 3211569)) (node (lf 14966595727) (lf 69823216705591) (lf 131407143297191) (lf 3375457)) (node (lf 100616656707719) (lf 1794255) (lf 679987) (lf 98966515908636))) (node (node (node (lf 7305658333200028598407) (lf 126458199326806) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288719377) (lf 119311441649815) (lf 3416479)) (node (lf 1237015) (lf 136351858458792) (lf 15101321423) (lf 3522871)) (node (lf 303139) (lf 21475328048) (lf 68726792429645) (lf 3457383)) (node (lf 1333091880732508196) (lf 15906480325) (lf 8523849851) (lf 12214255651))) (node (node (node (lf 92368641532038) (lf 16644866148) (lf 92368641532038) (lf 92368641532038)) (lf 3959873587) (lf 14832853203) (lf 3408153)) (node (lf 963870385950048390) (lf 1548349) (lf 193520556802128) (lf 3342661)) (node (lf 88253503491431971867082756) (lf 5302181895) (lf 69826438291503) (lf 3252619)) (node (lf 385069) (lf 14027448463) (lf 1711436586065690684) (lf 2031779)))) (node (node (node (node (lf 873787397950718084) (lf 123157382692916) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879686285) (lf 1008921229322190992) (lf 140204578824415)) (node (lf 13892968591) (lf 103366241173668) (lf 15101305037) (lf 3408169)) (node (lf 103914386186381) (lf 139100905906333) (lf 129757741858980) (lf 3473751)) (node (lf 56628003282983) (lf 1477224662940811272) (lf 15906513073) (lf 13087408144))) (node (node (node (lf 2617319431) (lf 138550679928886) (lf 2617319431) (lf 2617319431)) (lf 7449600047) (lf 14765719762) (lf 17249018081)) (node (lf 417811) (lf 855785096552530086) (lf 69825498701903) (lf 3227955)) (node (lf 855771900466610318) (lf 140200551866551) (lf 130857387475110) (lf 3490145)) (node (lf 127005875364007) (lf 1679437) (lf 2056371) (lf 123155772080156))) (node (node (node (lf 73735) (lf 138552827412566) (lf 73735) (lf 73735)) (lf 11215841098488869093392) (lf 999917878962077846) (lf 3547567)) (node (lf 5838659591) (lf 4228341787) (lf 17114587355) (lf 3277119)) (node (lf 1351843) (lf 1859779) (lf 13429788191944845393964) (lf 3244397)) (node (lf 97318121824421) (lf 15906480269) (lf 8523833403) (lf 14362001443))) (node (node (node (lf 42334217805837) (lf 15772467302) (lf 42334217805837) (lf 42334217805837)) (lf 12550840499) (lf 16846119067) (lf 3522841)) (node (lf 1270046982634954770) (lf 68723570860085) (lf 9445746397715736690848) (lf 3424585)) (node (lf 95119098552453) (lf 56630687948871) (lf 17114718439) (lf 3375485)) (node (lf 1925293) (lf 16040845519) (lf 141304224768221) (lf 17046986878))))) (node (node (node (node (node (lf 155655) (lf 123156577386536) (lf 155655) (lf 155655)) (lf 1925307) (lf 6510223439) (lf 1153060609606779068)) (node (node (lf 95118293049477) (lf 2031851) (lf 95118293049477) (lf 95118293049477)) (lf 6863008549520194945170) (lf 68725718605853) (lf 3490077)) (node (lf 14698127515) (lf 8389107757) (lf 8634112179769926238370) (lf 3195211)) (node (lf 99517413499013) (lf 118211393151111) (lf 16040714415) (lf 3539325))) (node (node (node (lf 303109) (lf 16644472884) (lf 303109) (lf 303109)) (lf 12684992653) (lf 1761491) (lf 1153061708313116862)) (node (lf 10035389090457605750796) (lf 34638307581975) (lf 139103322218653) (lf 3162411)) (node (lf 990895282853224602) (lf 1135011022027194524) (lf 61029808136231) (lf 3178845)) (node (lf 56628540137479) (lf 745551) (lf 140753461969072) (lf 9664552976))) (node (node (node (lf 11208302727) (lf 15436636262) (lf 11208302727) (lf 11208302727)) (lf 11745419407) (lf 52232641470487) (lf 3227907)) (node (lf 945853788618670227) (lf 101717107974313) (lf 123710025195735) (lf 3506485)) (node (lf 999903581216882830) (lf 17114325167) (lf 876643) (lf 3424613)) (node (lf 8486322021408760414342) (lf 6241755205) (lf 141303956054201) (lf 16644276252))) (node (node (node (lf 2751602697) (lf 15772418144) (lf 2751602697) (lf 2751602697)) (lf 11879686289) (lf 16711950553) (lf 3522833)) (node (lf 12282159251) (lf 16845873339) (lf 9371954918371161194702) (lf 3473729)) (node (lf 29140078370853) (lf 15369609413) (lf 16980484269) (lf 3285391)) (node (lf 101716168319113) (lf 7449747535) (lf 17114816699) (lf 15302156388)))) (node (node (node (node (lf 1335429) (lf 15771959336) (lf 1335429) (lf 1335429)) (lf 4094042157) (lf 6510223377) (lf 69826438225983)) (node (node (lf 9731956871) (lf 17047576702) (lf 9731956871) (lf 9731956871)) (lf 103916265447603) (lf 68725718491165) (lf 3309861)) (node (lf 14698373275) (lf 95509714816837451367415836) (lf 1603340847750594596) (lf 3342667)) (node (lf 6641602578041397330052) (lf 963883583311200390) (lf 9372022478413690945710) (lf 3441023))) (node (node (node (lf 11074084997) (lf 117659958689846) (lf 11074084997) (lf 11074084997)) (lf 1433647) (lf 14430134419) (lf 141304359002337)) (node (lf 7674566190327676371080) (lf 1396149973036613654) (lf 139103053652125) (lf 3309867)) (node (lf 12819112091) (lf 4228309039) (lf 1612349146650951718) (lf 3211615)) (node (lf 100617059377319) (lf 1794253) (lf 1007667) (lf 10469269532))) (node (node (node (lf 11208417415) (lf 17047249022) (lf 11208417415) (lf 11208417415)) (lf 8781505959783715618958) (lf 1540278906820018198) (lf 3318163)) (node (lf 434205) (lf 101717040857256) (lf 140202833862871) (lf 3424567)) (node (lf 123705863938193) (lf 175926021685296) (lf 1925347) (lf 3359079)) (node (lf 26940786663433) (lf 14832771277) (lf 16711876792) (lf 11275624488))) (node (node (node (lf 92918464454791) (lf 126459138850916) (lf 92918464454791) (lf 92918464454791)) (lf 3691421747) (lf 6376087635) (lf 3277079)) (node (lf 14429642887) (lf 12550824091) (lf 193520556818524) (lf 3178821)) (node (lf 55528088969221) (lf 1630279) (lf 9298226494919463764140) (lf 3359091)) (node (lf 828755251310133384) (lf 14027448519) (lf 68727732019293) (lf 1335403)))) (node (node (node (node (lf 1597575) (lf 100067638165556) (lf 1597575) (lf 1597575)) (lf 7315365933) (lf 15101206733) (lf 1720444884026638398)) (node (lf 11745222791) (lf 846777897163571364) (lf 16980353243) (lf 3309863)) (node (lf 6241624093) (lf 103915996946589) (lf 125909316706469) (lf 3359063)) (node (lf 8412526040113556504708) (lf 4765294601) (lf 17248936113) (lf 92368640737296))) (node (node (node (lf 13221798021) (lf 12214689846) (lf 13221798021) (lf 13221798021)) (lf 4228243495) (lf 14832787653) (lf 17249050873)) (node (lf 7674638256168252833928) (lf 101717107859607) (lf 69825498701915) (lf 3244337)) (node (lf 14966546583) (lf 69823216672815) (lf 130857387704518) (lf 3408225)) (node (lf 127005875314855) (lf 1925327) (lf 1666398938913718322) (lf 100066027552796))) (node (node (node (lf 1122313) (lf 14362173526) (lf 1122313) (lf 1122313)) (lf 3288703017) (lf 999917878962176198) (lf 3449251)) (node (lf 3691175955) (lf 1531963) (lf 17114603743) (lf 3359035)) (node (lf 319523) (lf 1614019) (lf 68726792429613) (lf 3506535)) (node (lf 1333088032240467976) (lf 13758931085) (lf 8389615707) (lf 12215148598))) (node (node (node (lf 92368641532036) (lf 138553766936676) (lf 92368641532036) (lf 92368641532036)) (lf 3691405331) (lf 16846135515) (lf 3424537)) (node (lf 188425) (lf 4094124085) (lf 9445746397716005191888) (lf 3227975)) (node (lf 88255274378863047984037892) (lf 6912925767) (lf 69826438094895) (lf 3449251)) (node (lf 10994736881380318609442) (lf 14966972615) (lf 1711436586065559612) (lf 16912449571)))) (node (node (node (node (lf 1089541) (lf 125356405981236) (lf 1089541) (lf 1089541)) (lf 15906250925) (lf 1728595) (lf 140204578693311)) (node (lf 927837190414786694) (lf 103366442524836) (lf 16980386013) (lf 3424553)) (node (lf 121506572230797) (lf 851282596235411612) (lf 125909249589412) (lf 3490135)) (node (lf 30239321546759) (lf 180324605132808) (lf 140753462198480) (lf 117657408552976))) (node (node (node (lf 4764803079) (lf 139650191573046) (lf 4764803079) (lf 4764803079)) (lf 11879702695) (lf 14497235140) (lf 1157564759124410592)) (node (lf 1812127763) (lf 855785096552530070) (lf 69825364451415) (lf 3375413)) (node (lf 999887088542466190) (lf 17114325179) (lf 1071983720075411622) (lf 3514795)) (node (lf 127005875298439) (lf 5436448837) (lf 1859795) (lf 125354795368476))) (node (node (node (lf 2751537159) (lf 139652339056726) (lf 2751537159) (lf 2751537159)) (lf 11879702697) (lf 999917328870719638) (lf 3383707)) (node (lf 5838921751) (lf 94905178124558541550665754) (lf 140202699579599) (lf 3350935)) (node (lf 1368227) (lf 1613893) (lf 16980484325) (lf 3309933)) (node (lf 101716168335525) (lf 8707854109071898083468) (lf 17114833147) (lf 14362632278))) (node (node (node (lf 86321394720901) (lf 16644882534) (lf 86321394720901) (lf 86321394720901)) (lf 12148170899) (lf 9224371956933029675162) (lf 3244315)) (node (lf 1270064574820999186) (lf 4094074925) (lf 9445746396616225063072) (lf 3457353)) (node (lf 125905692598437) (lf 47834057990151) (lf 16040911055) (lf 3391869)) (node (lf 1433763) (lf 14966972559) (lf 139105067049149) (lf 98967321215016))))) (node (node (node (node (node (lf 1161947396767268868) (lf 125355600674856) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 1053944579064430754) (lf 6510223437) (lf 1139548160517701820)) (node (node (lf 112711552966797) (lf 16912449643) (lf 112711552966797) (lf 112711552966797)) (lf 1482805) (lf 68725987057741) (lf 3522845)) (node (lf 120409073885339) (lf 8389107741) (lf 1876069) (lf 3244363)) (node (lf 125906229502117) (lf 127007486173319) (lf 140203773452495) (lf 3359103))) (node (node (node (lf 565253) (lf 138550545711156) (lf 565253) (lf 565253)) (lf 15906349229) (lf 1794259) (lf 1148555359906676926)) (node (lf 10035389090457605734408) (lf 1396149973036711974) (lf 16980353229) (lf 3195179)) (node (lf 990895282651873420) (lf 1564735) (lf 1612349146651181126) (lf 3277149)) (node (lf 88858040197222780681601030) (lf 1486246157188972620) (lf 140753327751344) (lf 16644177936))) (node (node (node (lf 13355786375) (lf 1597547) (lf 13355786375) (lf 13355786375)) (lf 16040452263) (lf 52232641372183) (lf 3252619)) (node (lf 237587) (lf 136901614297269) (lf 140202833862875) (lf 3522869)) (node (lf 10805813393) (lf 1144019321196298414) (lf 1007723) (lf 3457381)) (node (lf 8486322024707295297670) (lf 7315497029) (lf 17181909208) (lf 138548935098396))) (node (node (node (lf 139273) (lf 16644833376) (lf 139273) (lf 139273)) (lf 11879653521) (lf 136354476007638) (lf 3277077)) (node (lf 14429642899) (lf 12819325107) (lf 1843297) (lf 3506497)) (node (lf 24741763391493) (lf 13758931077) (lf 15906480301) (lf 3309935)) (node (lf 6789194545579406164104) (lf 6375989319) (lf 16846119099) (lf 15435874339)))) (node (node (node (node (lf 1597573) (lf 16644374568) (lf 1597573) (lf 1597573)) (lf 3288702989) (lf 12396644407632502292496) (lf 1720444884832075870)) (node (node (lf 96216999387271) (lf 16913465468) (lf 96216999387271) (lf 96216999387271)) (lf 101716973740197) (lf 12839366271999406604316) (lf 3326245)) (node (lf 981886983818403986) (lf 103916399665309) (lf 1603336999258325028) (lf 3178833)) (node (lf 8412526040113757855906) (lf 1035941177349128326) (lf 17248936173) (lf 3506559))) (node (node (node (lf 13221568645) (lf 123157516910646) (lf 13221568645) (lf 13221568645)) (lf 3288719399) (lf 14698569875) (lf 17249067257)) (node (lf 7674638247921714299016) (lf 11437260579116744491030) (lf 9298167940976811278492) (lf 3326251)) (node (lf 12819112087) (lf 8523341879) (lf 13208364209366475784230) (lf 3293535)) (node (lf 96218610196615) (lf 1925325) (lf 811091) (lf 10940022812))) (node (node (node (lf 13355901063) (lf 123159664394326) (lf 13355901063) (lf 13355901063)) (lf 1450033) (lf 1540282755446259734) (lf 3326211)) (node (lf 434181) (lf 136351858475188) (lf 15101321431) (lf 3473719)) (node (lf 123156108116112) (lf 21475344444) (lf 2056427) (lf 3408231)) (node (lf 26940786647049) (lf 15906513101) (lf 140754200232120) (lf 12080021539))) (node (node (node (lf 92918464454789) (lf 15301697636) (lf 92918464454789) (lf 92918464454789)) (lf 3959857203) (lf 104576584825608357357961242) (lf 3293463)) (node (lf 14429905047) (lf 16845856923) (lf 1585320401457348688) (lf 3260741)) (node (lf 55528894341157) (lf 5839118407) (lf 1957999) (lf 3391859)) (node (lf 828759099802173576) (lf 14966989007) (lf 68726792364093) (lf 1925283)))) (node (node (node (node (lf 1335443) (lf 13087703092) (lf 1335443) (lf 1335443)) (lf 11879686309) (lf 14027432081) (lf 141304358985951)) (node (lf 13892706439) (lf 103366442524850) (lf 14832853149) (lf 3326247)) (node (lf 10478164998020038606860) (lf 139100905971885) (lf 130307497435301) (lf 3408215)) (node (lf 1368103) (lf 5436399625) (lf 17248919761) (lf 98965710602256))) (node (node (node (lf 882795696314450053) (lf 15772074038) (lf 882795696314450053) (lf 882795696314450053)) (lf 7449468967) (lf 14832836805) (lf 141304224751841)) (node (lf 1204243) (lf 105015642841255) (lf 53332690001999) (lf 3309873)) (node (lf 14966546575) (lf 11732696719070832541742) (lf 130857387704486) (lf 3440993)) (node (lf 127004935774343) (lf 1794243) (lf 2056419) (lf 13087506460))) (node (node (node (lf 1140924423) (lf 15772336214) (lf 1140924423) (lf 1140924423)) (lf 3288702993) (lf 999917878962176150) (lf 3482023)) (node (lf 5838659603) (lf 4228358203) (lf 140202699612375) (lf 3391803)) (node (lf 417827) (lf 1630403) (lf 68726792233005) (lf 3539303)) (node (lf 1333091880732508168) (lf 15906611405) (lf 8389615675) (lf 1597475))) (node (node (node (lf 1155085) (lf 139653278580836) (lf 1155085) (lf 1155085)) (lf 92484965266054652776169490) (lf 14967070931) (lf 3473689)) (node (lf 18790662152) (lf 4094124061) (lf 9445746397716005191840) (lf 3375433)) (node (lf 88255274414894044026257412) (lf 5839052807) (lf 13503516619794991923246) (lf 3187075)) (node (lf 1433773) (lf 16040714439) (lf 14020088513050138345532) (lf 16912769148)))) (node (node (node (node (lf 73733) (lf 126455917625396) (lf 73733) (lf 73733)) (lf 12684992677) (lf 6107619411) (lf 1153061709118554334)) (node (lf 1187857) (lf 1499191) (lf 15101304989) (lf 3457321)) (node (lf 121508719730843) (lf 1135011022429913260) (lf 1062975421309026468) (lf 3539287)) (node (lf 56628540153895) (lf 180325276237832) (lf 140753462198448) (lf 123154966773776))) (node (node (node (lf 2617434119) (lf 14362894422) (lf 2617434119) (lf 2617434119)) (lf 12819243183) (lf 14765670596) (lf 3162371)) (node (lf 12013723795) (lf 828762948696850582) (lf 69825364418639) (lf 3391797)) (node (lf 999903581619568790) (lf 12819292335) (lf 1925227) (lf 3539297)) (node (lf 6715398561535624495238) (lf 6241787981) (lf 1859763) (lf 126454307012636))) (node (node (node (lf 2751537157) (lf 125359358771296) (lf 2751537157) (lf 2751537157)) (lf 11879702673) (lf 15101272279) (lf 3211535)) (node (lf 47832446984211) (lf 12819341499) (lf 14967038159) (lf 3375425)) (node (lf 1466531) (lf 6778626117) (lf 15906676941) (lf 3342701)) (node (lf 101716705222823) (lf 1695823) (lf 16980599003) (lf 15033172003))) (node (node (node (lf 112709673787525) (lf 138553901154406) (lf 112709673787525) (lf 112709673787525)) (lf 12550856883) (lf 1810525) (lf 3293467)) (node (lf 1270064576834265106) (lf 4094074909) (lf 1859683) (lf 3490121)) (node (lf 99517145063557) (lf 56630687883271) (lf 16040911023) (lf 3416479)) (node (lf 1532079) (lf 16040714383) (lf 141304224522429) (lf 100066832859176))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x112244ac3750891 0x1cda44bc37b096e 0x226e33a88998eea 0x22760c283150539) (w 0xa7244fc2790579 0x174c30948a182fe 0x22962d586129147 0x113a453c77f0e85)) (q (w 0x3dc338865d0e2a 0x22ae3c487149153 0x16c415548ad8dee 0x19643a986d10a56) (w 0x113c38d871d0cae 0x1b2232bc375033e 0x22c633888af8f12 0x1cd4459c77f0ef9))) (q (q (w 0x13b445bc5f1116b 0x22ee2a984871173 0x22f61ea83d1024d 0x22fe02c805f000d) (w 0x187a460c5bf0a6d 0x109c21d48c38b72 0x184c2d682a8918b 0x19643c686d1118f)) (q (w 0x232638c871d0caa 0x10ea465c5b30895 0x233e30088cd8b72 0x1802468c26d0551) (w 0x1e243c348d38bba 0x43a46bc77b11ab 0x234a46cc28104fe 0x140429348db8c52)))) (q (q (q (w 0x1a0e3bf868291bb 0x1c1246fc77f0dc1 0x177430248e18ef2 0x23963c4873291c7) (w 0x23a627888e78f0e 0x1db632e876d0b69 0x1b02475c345040d 0x1dac38d48ed8eea)) (q (w 0xd0c16048ef8ea6 0x23ce2d7850e91e3 0x1c5247ac3430579 0x1cf439d48e591ca) (w 0x1afa47cc6e711ef 0x23f61a588fb91be 0x183a47fc4cf08ad 0x19643c749018b56))) (q (q (w 0x24163bf87349207 0x81a483c5dd0c05 0x56c0bc818110e2 0x242e19786129213) (w 0x238a486c7890dbd 0x22bc36f490f8c5a 0x244e1a882a71223 0xa9a48ac179040d)) (q (w 0x157430449178d92 0x1936326866e9233 0x1c2a337c6590d09 0x7d41d386ad0e62) (w 0x152c2c182068d0b 0x247613e82969237 0x247e2ae85830b3d 0x1aba490c2f30c09))))) (q (q (q (q (w 0x10ea357c1f50ca2 0x22942244923884a 0x249e2d8850e924b 0x19aa494c3190c09) (w 0x12ac21d466b8ee6 0x125c25483b89257 0x24be47c8350925b 0x85c103493189e2)) (q (w 0x24d63bf86be9267 0x21263f988490035 0x12b625685630c11 0x81a49bc1ad0581) (w 0x24343c3433b8676 0x172249dc3511273 0x1544304493d8596 0x25063c4874c927f))) (q (q (w 0x176430949438e82 0x251e2ae859c928b 0x13d24a4c5c1057d 0x1ab40fa44a18942) (w 0x243e24e890e8d5b 0xee24a5c1b703dd 0x112a4a6c47107a2 0x88c2cf494f914a)) (q (w 0x254e488834e92a3 0x255632e86c90555 0x10ea476c8ed0f01 0x1dd43c0492d925a) (w 0x23b647685f492af 0x16824acc48b0be9 0x93c1a9495b8ada 0x10f44a6843a92bb)))) (q (q (q (w 0xda41b3895a929b 0xd5c073801b087a 0x22bc3bd495f884a 0x174c19785f5054e) (w 0x258e19782a692c3 0xa9a4b2c6df069d 0x1df24b3c32f12a6 0x25a61a788df91be)) (q (w 0x25ae34e87750dc5 0x17ee2e185fb0875 0xa2a4b6c5e70b85 0x23b6185848b11da) (w 0x1d824b7c2b30289 0x25c62bb83a711c2 0x109449649738662 0x25d60288357071a))) (q (q (w 0x19643c6871d1249 0xa9c36686d10caa 0x1c6232cc32f0972 0x25de3c689258eea) (w 0x16b42d9890b0892 0x1bea32cc4b90cb2 0x25ee39b89798eea 0x25fe278897d873e)) (q (w 0x177430f498180d2 0x1e343ba86cc9307 0x261630982a70d9b 0x1aa44c3c7730c89) (w 0xc5c1034989800e 0x26363ba869c9317 0x262a4c7c47f087d 0x261c383498b8622)))))) (q (q (q (q (q (w 0x15da4c3c3a7000e 0x174c451860f0662 0x5140a388d89323 0x17ca46cc2bd0286) (w 0xbbc2f449938aa2 0x265e45a85f4932b 0x1dec2f9499989e6 0x245648a82989337)) (q (w 0x14324cec26d0515 0x9e414c499f8b52 0x268e25c84489343 0x245a4d2c06f03e1) (w 0xcbc48949178cba 0x41424c847c9227 0x26a613d8206934f 0xa9a4d5c32f06a1))) (q (q (w 0x9b415349ad8b62 0xc4c18d8206935f 0x26c60b5850e8627 0x193a4d9c8e70c25) (w 0x9f4062464f8ca2 0xce410f82068ca3 0x9e444f8299052e 0x26de13f85c2936b)) (q (w 0x1c720c4c1890a39 0x26ee36889b98e7a 0x2286450891d0035 0x13b24dec27f040d) (w 0x1c5432e89bf8e66 0x26ba4e1c4491383 0x241435f49c5865e 0x22d645a84f2920b)))) (q (q (q (w 0x13b44e3c8f9069d 0x272e4b485f49393 0xee247dc8fb069d 0x16942cf83ed0ace) (w 0x273e0ef89cd86ae 0x16724cbc99709d9 0x171a10ec5a5043a 0x20405749d188c2)) (q (w 0x27560a380b293a7 0x275e2ce821d0ad9 0x178c10389cf0b91 0x1440ae81bf0a9e) (w 0x27661fa838c939f 0x90c19e89cf0c3e 0x273e221805106ae 0x276e11e81df037d))) (q (q (w 0x273c4ecc9d90c49 0x273e221805106ae 0x17224ecc35713b1 0x110c4e789d90566) (w 0x81a4e7c53300a2 0x187c11e89d98bca 0xfb41fa85a5043a 0x273c4e88857071a)) (q (w 0x14cc028815d06ae 0x277646f85f2939f 0x20644efc30106a6 0x77c2a881bf058e) (w 0x5742d2859d049e 0x9b4180896693c3 0x27862e989e093c7 0x27844f2c23d0b49))))) (q (q (q (q (w 0xd5c42e838d07da 0x25fa4f0c53300a2 0x26ec15549e780d6 0x374136844f13d3) (w 0x16924f6c4b913d7 0xd5c1c689ef87da 0x5740df823d13e3 0x87410349f380a2)) (q (w 0x25742d249f58206 0x122c4fa87b30602 0x257636f873309da 0x10744cac9950b85) (w 0x257432e87150892 0xed41f683f5028a 0xdb41ab838d0766 0xb1c1c683f90bd6))) (q (q (w 0x6ec15982b50562 0x5741ab84b913e6 0x14cc4f0853100a2 0x1f24066882892bb) (w 0x81c0df8103058e 0x5742d2821d047a 0x1cf437f49e1911a 0x25ba4fac6a113e7)) (q (w 0x278411e81bf056a 0xfe41f683f50b4a 0x5741ab895d071a 0x27c24aec53300a2) (w 0x14cc028895d03be 0x25be0a3813e92bb 0x257233dc65b0cf5 0x136422b495d93a2)))) (q (q (q (w 0x25764e7895c93c3 0x3da4fbc06b073d 0x25742e449f981a6 0x27ee322800692bb) (w 0x11ec06249fd8c8e 0x16941e7856c93ff 0x40c09f4a018b3e 0x281603280f69407)) (q (w 0xe72503c42b12d9 0x1abc3b44a0980d6 0x28362a885a09417 0x1ac3d84a0f8806) (w 0x284e13c82969423 0x5740dd89bd0579 0x195437d8398942b 0xa5237dc4f30e6e))) (q (q (w 0x226434e4a1784f2 0x9fc17585c29133 0x6ec0ae8207142a 0x1a8e32d86a29433) (w 0x81a369c65b0da5 0x196c3634a1b8362 0x1b1e4c481f48cb7 0x13ca4c4c2c71341)) (q (w 0x18bc4144a1d92f6 0x1aa635481f4943f 0xe9a510c5a90a15 0xc3c1034a238e0e) (w 0xb2c4508a25862a 0x28a646f85f8944f 0x1f22515c62f1119 0xb9448a4a2d8c5e))))))) (q (q (q (q (q (q (w 0x1eaa48ac54f0b76 0x18d44494a2f881a 0x26da519c62f1463 0x77c10381bf0bc2) (w 0x5742d2821d047a 0x11f6082847c946b 0x146a51bc5e309b6 0x1dfc3394a398aba)) (q (w 0x229c37c4a3b8d7e 0x28fe0a380b4947b 0x1c2520c8a70d35 0x87c14b4a43805a) (w 0x1bf63b586fc948b 0x30c1424a478cee 0x258c2d6890a8187 0x292632e86c90f0e))) (q (q (w 0xa6a525c4f10e66 0xb1c50b4a4d84d6 0x29463718350949f 0x1e52529c10305e1) (w 0x22fa52ac06b00ce 0x227a52bc6470c8a 0x15a428d4a59858e 0x297631a85c894b7)) (q (w 0x184a52fc6350b8d 0x298e4b18a618b5a 0x299615688b101ed 0x18fe320863f000d) (w 0x3da320c06b03a9 0x289414b4a678ce2 0x29ae13c82c714d3 0x1a7a060c0c10b85)))) (q (q (q (w 0x29b633b869f8ed6 0x9b44f4c9e90899 0x34c2274a6f81ba 0x29ce1a1862694e3) (w 0x189a4ecc54f13b1 0xd3a53ac5e309b6 0x6ec5354a77860e 0x289c0df4a6b82ba)) (q (w 0x36407b4a2782ba 0x191445f800714f3 0x17ac51946478c8e 0x29ee3ba8674917f) (w 0x27044d14a7d8dc6 0x17743104a7f8972 0x276e0ae89da9503 0x2744541c3570719))) (q (q (w 0x1444f7c9ef150b 0xc72543c23d0a66 0x180418982e3044e 0x2a262e184310c0a) (w 0x8ec2bb832b1415 0x27c2505c60f0c26 0x2a240a24a8b8886 0xad451aca350b72)) (q (w 0x5740df82b30562 0xed41fc83ed07ea 0x1442218357071a 0xd4c48687149513) (w 0x171c2988a88921b 0x57454381bf058e 0x2a2629985c900a2 0x14454481df1515))))) (q (q (q (q (w 0x27ba544c5c90a66 0x1724299805103be 0xfb41fa8a3493df 0x1184541885707f2) (w 0xb1c15a82b30562 0x2a1c54489ef037e 0x14c4299805102ba 0x13b24f7c5c90b8e)) (q (w 0x11fc21d4a35822a 0x2a260a38128950f 0x18d44f74a8b8102 0x10fc017801a93df) (w 0xa640f885c104fa 0x2a3645081790432 0x170c0bf84290035 0x12bc54689a90532))) (q (q (w 0xea41d983b5144e 0x173448a8461071a 0x6d40d882cb1142 0xd5c0ae80510a62) (w 0x107453f88129143 0xb9416f85c30c4e 0x1ec410f848b040e 0x9e45358989052e)) (q (w 0x1440ae836d037e 0x26a640685310a66 0x1c6432a878d1215 0x19c4ea87948e33) (w 0x275632e867101ee 0x1b22513c0dd0e2a 0x11342d982ab13aa 0xa645218323144e)))) (q (q (q (w 0x27563ff80dd06da 0x174c25c8719089d 0x27542dd86271026 0xfb41fc881106da) (w 0x3741ab838d07ea 0x270238cc8030ffe 0x12e421f844f08fe 0x189c00d8813006a)) (q (w 0xa742dd85c104fa 0x1ffc06e8719052e 0x7fc121823d0376 0xe341fa89a903ee) (w 0xdb42e684611006 0x5740288533032e 0x139c450881106ae 0x16cc155471993de))) (q (q (w 0x18bc40949a9889a 0x27561b688030cb2 0x189c13589671025 0xc1c1dc84750b86) (w 0x10ec21e87b107a2 0xe0c212892d129a 0x14c4299819706ae 0x47c0a04a27901a)) (q (w 0x2752090c43b0242 0x6fc3ff8243144e 0x257438c85c5058e 0x57402881971022) (w 0x1c6627389ef1142 0x17a431285c50241 0xecc4f785330b72 0x1441ab838d07ea)))))) (q (q (q (q (q (w 0x27561b4851c8243 0x10a4513c01b12b6 0xa4c19181210b86 0x5742988533051a) (w 0x9140ff81f713de 0xfb41d4823d0486 0x1441008357071a 0x289e13e8a268243)) (q (w 0xe341f683a90532 0x62c4ad4a6b86ae 0x10a4546c01b12b7 0xe341f683a90b86) (w 0x484535829106ae 0x27bc0fb8201047a 0x57402885330a62 0x1b2438a89a894d7))) (q (q (w 0x2a3e03580f68d93 0x18bc2f44a918ce2 0x27bc09085c914d6 0xd5c1c683b303fe) (w 0xc8a090c0510402 0xe0c2308425125a 0x7dc4f783570242 0x257a090c20103fe)) (q (w 0x195439b84f30806 0x11fc06980f70cea 0x253421d845700d6 0x14cc1c18461084a) (w 0xd5c0ae805113de 0x80411e81f70e32 0x14cc2e289f092bf 0x9f454649f180a2)))) (q (q (q (w 0x289a535c297053a 0x145c2d04a27851e 0x644214843d151b 0x289c14d895b0036) (w 0x14c42998a6b13e2 0x139c4f788a102ba 0xea4090823d03ee 0xd5c4af838d07da)) (q (w 0x3da090c0510402 0x1ac4adc35314fa 0x27c64b581d092bf 0x15b42d0824f12bd) (w 0x10a4069801b0316 0xb9416f85c314b2 0xea41da83ed040e 0x87c23082f3071a))) (q (q (w 0x9e44c485cd052e 0x1c6409081bf058e 0x57427383571142 0x27bc298853300a2) (w 0x174c19789ca8243 0x228618085f28e33 0x13c42f9824f141d 0x1b7c399877b06a6)) (q (w 0x283e0b581d492bf 0x1ed2513c953135d 0x109441b892d019a 0xbfc49687c694d7) (w 0x9b44f189671112 0x11840cb835714d6 0x24b64f78383084a 0x27b642d89ed1075))))) (q (q (q (q (w 0x27b2535c1010249 0x65c4f7892d13c6 0x1445414a7d86da 0x17a406185c29527) (w 0xfe41fa81450206 0x3343da8a930766 0x228c20e80d3064e 0x1c543c389a3089e)) (q (w 0x12e4180895f0cba 0x174c53e8837105a 0xdb4305892d13da 0x14c4299819702ba) (w 0x2c2061c12113de 0x16b42fa492d8102 0x2a4c230897494fb 0x30c317883c92eb))) (q (q (w 0x2c1b5843c952b 0x170c0ee82850a36 0xe3423084250b9a 0x6fc028815d06ae) (w 0x8141d785490a9e 0x1440ae89750402 0xc0451343af8a62 0x17cc1278a0c944f)) (q (w 0x197436f877b06a6 0x29bc06e85ab0d92 0xfb41c1862f10ba 0x14cc0cb836d075e) (w 0xc0454a80c30242 0xebc0618a2c875f 0x30e0618a33019a 0xebe22788e509e1)))) (q (q (q (w 0x2c2506ca4701ed 0x10344c04a2d84ca 0x23661b688d90f52 0x1a64507818910e9) (w 0x268c00d87150cba 0x170c20e84290866 0xadc19c85e9040e 0xdb41ab85cd11b2)) (q (w 0x2224028819702ba 0x11020c4c85b0972 0x283c43a82b786d2 0x1c5423f865d0d32) (w 0x10a44d18a7f0036 0x1ac1b68357083a 0xacc1588145132a 0x22a406981890b8a))) (q (q (w 0x1ac3178a330972 0xdb41d983f907ea 0x14c4028819702ba 0x6d440888890376) (w 0xe344f7885b0186 0x1f1a0c4c05106ae 0xe0c4ba88d9819a 0x6264f788890312)) (q (w 0x115c2e1854f1299 0x10942e682b50562 0x14c41ab838308c2 0x11e427249818186) (w 0x17a230bc3f50c2e 0x286415e81f90c32 0x26562dd85b90a9e 0x1b8c1a9824f0b41)))))))) (q (q (q (q (q (q (q (w 0x49233ac6750caa 0x9a450881270152 0x17a40fc82ef05ca 0x19d407b862f0b42) (w 0x17d42f9847f0aa2 0x2a606985d10a9e 0x16842f481f90ad9 0xda433ac54f0c5e)) (q (w 0x16cc226879c9423 0x58c018828b015e 0x13cc05086750a3a 0x6c508843f08fe) (w 0xd4c02a824f01ca 0x1b8439a86c101ee 0x194c32a87150ce6 0x1dec3be87810cba))) (q (q (w 0xdb41ab80d30152 0x50a054c5b90602 0x10ec25781450232 0x2a44ca85c50566) (w 0xea41d983f907da 0x139c2dc86171526 0x14c4299805102ba 0x30c0dd81b513de)) (q (w 0x21da054c9810312 0x58c0b581198a3a 0x16b42e9828b1026 0x93c2d085510be6) (w 0x1af436f877b06a6 0x51c3d546178602 0xd4c19382590286 0x58c08c465d869e)))) (q (q (q (w 0x1afc34e828b141e 0x1b8437186530caa 0x16b422680d30cba 0x1f2428c89930b56) (w 0x1a7450780cd10ee 0x1b8c3bf87750efa 0x46603583010dc2 0x2c4059802b0035)) (q (w 0x93c32e814701ca 0x194e1a982590f56 0x194c32ac0cd0f91 0x65c409885d0232) (w 0x1e2438a830102ba 0x34c0a141198c2e 0x1ee4035814701ee 0x10744c746538f3a))) (q (q (w 0x1cd425c89a309da 0x194a32ec77d0efe 0xfe41fa8259019a 0x1df43bf86730706) (w 0x93c2d085510be6 0x174c180853307da 0x17cc32e88030312 0xc9c12785a10aa2)) (q (w 0x1c54180834f06a6 0x4642e986170f12 0xfb41fc83830186 0x144298853307ea) (w 0x194e0c4836d06ae 0x201c25c85551415 0x15042e987cb1006 0x19d620e843e8cbb))))) (q (q (q (q (w 0x2144360c06b141d 0x146432e86751346 0x17cc2fa855108fe 0x1dfc3ba877d0d3a) (w 0x174c32986e10dc6 0x1e2438a87870232 0xdb429181970c2e 0x14cc298805106ae)) (q (w 0xfe41f683f507be 0x62418080c30706 0x12e440941198c5e 0x18bc50486179006) (w 0xdb437c873509da 0x194e08c835d0706 0x146c40989b110ed 0x154414581630c5e))) (q (q (w 0x17e42d685a90ba6 0x1afc3a1877d0bea 0xc0429886530efe 0x194e08c835d0312) (w 0x197621482810b85 0x1ac50489f5141d 0x35c06d89fa8ceb 0x12e438388a90ee6)) (q (w 0x1f8c4378851074e 0x19d6035867510ee 0x1e243b087871321 0x174c382895f0ef2) (w 0x202c4098617074e 0x6c1b4801d0cea 0x1204054862f0cba 0xd74329848b090e)))) (q (q (q (w 0x30c0c483010232 0xdb4291815d032e 0x14cc298805106ae 0x29fa054c38307be) (w 0x282a08cc481083e 0x265c39e83050f1e 0x12e42e984ed0e76 0x14c608080c48313)) (q (w 0x6c329c4290502 0x1dcc3228007003a 0x121c3d983a70e0e 0x36c08c81890916) (w 0x205445480d301ae 0x18bc41486590972 0x1f3c41087fd00d6 0x65c0548819104e))) (q (q (w 0xd5c1b6852302ba 0xf7c09089ef00a2 0xcf431340a98706 0x205432c8a1e8233) (w 0x2a40da80c31032 0xe0c090836d032e 0x19c4e987a88153 0x78406680f70f8e)) (q (w 0x1e2410381bf0ce2 0x189436485e50486 0x276c44980dd0c3e 0x5740cb89ed1076) (w 0x51c46c40c390b6 0x169410e82690286 0xb240dd82b3056a 0x25742e488270186)))))) (q (q (q (q (q (w 0xfb41fc83830152 0x1441b683b507ea 0x2a609089ef0a66 0x109415a894d08ad) (w 0x1441ab838d08c2 0x1c6450f40c39046 0x2054413848b060e 0x208c4ba87b30186)) (q (w 0xe3423085cd1302 0x2a1409089ef06ae 0x1a62054c0510152 0x18d42d240c38f12) (w 0x62608281248243 0x115a0f0c8fb0515 0xbb42e1438d884a 0x1cec27942ed85de))) (q (q (w 0x1b9c177c73d081a 0x19d612c83530c8b 0x1a761d388e10e59 0xb8c18f46bf8986) (w 0x4662f281188d93 0xd4a04ec2450139 0x13cc39d873d0dce 0x1c5612c83528e0f)) (q (w 0xabe15789bb0899 0xc92396c21f0645 0x242a190c32103f2 0x244415643258ba6) (w 0x11942e3473b86a2 0x2a44e7886b0e87 0x236616385c88efb 0x2a4470c63b10d5)))) (q (q (q (w 0xd7422049118efa 0x1df43178910929b 0x2446212843c8efb 0x1d024aec30706a5) (w 0x4240a2495f8f12 0x14324bac33901ca 0xf3c2cf49818b62 0x11842e649918b4a)) (q (w 0x265603581d69327 0x273e22685af0a4d 0x172a4e9c4650b95 0x24405949ed88c6) (w 0x1e1e4af878693df 0x228a4afc7750f19 0x18ec2e449039206 0x2846281853893f7))) (q (q (w 0x11524abc9570e89 0x131422a4a198996 0x3a44244a1f8856 0x29be26a8622948f) (w 0x2a560278051057d 0x4a254bca3d0739 0x15cc3424a998442 0x16bc2954a9b8ae2)) (q (w 0x2a7e456839c953b 0x1d12550c5030a6d 0x255c28647458eea 0x17de2aa81690bee) (w 0x1d42551c5510c05 0x1dac3a9495f92be 0x2a9620884fa8ea7 0x2a9e20884cb09f5))))) (q (q (q (q (w 0x14f2061c0c30e99 0x34c15f474d86da 0x1dac3a34aa9832e 0xa5c16f872c8e8f) (w 0x244126472d8532 0x18142dd82969557 0x65c1b68538955b 0x2ac60dd82ba955f)) (q (w 0x143a1c6c45f0719 0x15743014ab386ba 0x24ce11f8932956b 0xe7a55bc0470a71) (w 0x188237fc73d0dfe 0x16fc14c4ab98b6e 0x193e32780069577 0x50a55ec0690741))) (q (q (w 0xd0419d4abf8122 0x2b060ff83228677 0xaea561c18b0531 0xd043108ac5848e) (w 0x90c15f4ac78bba 0x185244fc279113e 0x14042944ac99272 0x291652282989597)) (q (w 0x2d2374c6eb0dd1 0xc40944acd8832 0xdd4280852a959f 0x26d644f89b495a3) (w 0x17d2569c2590f4d 0x24c2004ad58ba6 0x9e4563898a95af 0x1c76481871c95b3)))) (q (q (q (w 0x240e02280490155 0x1d4256dc04d0575 0x127421d47518eea 0x2b7e281853495bb) (w 0x1ed2570c5d30c21 0x2762571c83b060e 0x2b9631286230b06 0x2b9e43f83070f7d)) (q (w 0xaa4574c3270c45 0x2b92575c5ad0ba2 0x23ae2bd811911d6 0x188a576c5b70a3d) (w 0x2bbe4ec8207067a 0x2bc601882210321 0x2bc204ec0490139 0x5740e24af182b6))) (q (q (w 0x7060ae81c0838b 0x17a2142c15f0509 0x152c2c645e98a9e 0xe2e1ab838a8b1b) (w 0x14121c7c357071d 0xd541b5450586b6 0x6fe0ae81be86d7 0x70a0e3c15d038d)) (q (w 0xd5c1c841c382ba 0x15b62a4856c8723 0x6320c8c15b0321 0x56c0c9418d82b6) (w 0x6560ad81948327 0x24ca0c7c15b031d 0x15042ad493382b6 0x15662a085588ab7))))))) (q (q (q (q (q (q (w 0x6aa0d3c155034d 0x5540d441ab82aa 0x9de0ab82768353 0x15e20b9c15302e5) (w 0x150c2bb45798a86 0x5d60a981748aef 0x284a0bbc15302ed 0x18dc4e94a13858e)) (q (w 0x27360fd89cc93a7 0x1a54dc5431535 0x190c003464b8c96 0x1e32480068c87) (w 0x7d2324c6a503e9 0x1aac0fa46a58d4e 0x9de35d827683eb 0xb72353c6d505b9))) (q (q (w 0x1c0c1d342dd8dae 0x1aee38283a68d57 0xe9a36ac709074d 0x1c341d346d78e16) (w 0x1c0e3888422874f 0x11ba211c7130845 0x1c8c23747058e42 0x1c263b785b488df)) (q (w 0x1a9a2dac7710b69 0x1e2438246a78f12 0xb763bf82dc8e0b 0x1c22237c77f08dd) (w 0x1dac33147098efe 0x16d63ba85b48cc7 0x1a1a33cc73d0cf1 0x1bac33246878dd6)))) (q (q (q (w 0x19263bb86488ccb 0x190a355c7770d55 0x1de435246438ef2 0x1aee3bc86ba8d4b) (w 0x1a4a345c7730d15 0x1dcc37a46938ee6 0x9de3b982768dd7 0x1a377c7650ddd)) (q (w 0x1d940fa40078eca 0x1b563b286d483eb 0x19a2330c7310cc1 0x1cc433f46698e62) (w 0x1bc639886f08cff 0x1cba37ac7310e51 0x1cc4325470b8e62 0x1b5e39886d68c97))) (q (q (w 0x1a02347c6dd0d1d 0x1b7434b46818dba 0x1ae636e86b88d2f 0x6a1d8c3b10035) (w 0xd5400d435986b2 0x1b763eb801a86ab 0x6a386c8470035 0xd6c00d435786ae)) (q (w 0xeae1d5801a86b7 0x6a1dbc3b70035 0x210c00d47119002 0x1c86425801a8e27) (w 0x6a391c84d0035 0x20ac00d4729907e 0x1cc6422801a8e5f 0x6a39ec8410035))))) (q (q (q (q (w 0x1e6c00d4765902e 0x6e3db801a8ed7 0xee200cc0190771 0x3c1dc476f8fb2) (w 0x5600a83b8801f 0x14121dcc7ef0edd 0x54436e450582c2 0x1c363f6870c8dbb)) (q (w 0x1c421adc16106b5 0x1f9438947118f9a 0x1c863fb87208e27 0x1ca2391c7fb0e45) (w 0x1f5439747298fba 0x1cc63f487308e5f 0x1d9239ec7e10e79 0x1e4c3b547658fa2))) (q (q (w 0x6e3d7801a8ed7 0xd623b7ca150581 0x230c2c08015001e 0x5ac28947718852) (w 0x5ac493828a8ee7 0x21223bac935114e 0x221400780150032 0x1de64c0828a8eef)) (q (w 0xaa23bfc1b50a71 0x18123c4c7910da6 0xc8c14b4793844e 0x1e6e2dd85e5148a) (w 0x150410883c70d09 0x207a3dbc50d0a1e 0xddc4fe47d786ea 0x1f66225844f0842)))) (q (q (q (w 0x1fb618083070f65 0x13443f7c41109e9 0x1b0c3a3850c9003 0x20ae2558608902f) (w 0x10fa41fc47f09d9 0xbcc1a9484186ba 0x211627089829087 0x17c2423caf10251)) (q (w 0x229c459850d0b52 0x213650e83a09097 0x1b1a461c1630a1d 0x188a4c0c19b0342) (w 0x9ec14b4a158bba 0x2bce06a89fc943b 0x3f24a2c4b51289 0x67c56540bd817a))) (q (q (w 0x1c33680e295eb 0x2bde13d8a528cdb 0x2be607b82a503ad 0x187a4c3c0d5130d) (w 0x1b1a57dc56f0962 0x754153816d04e6 0x5540a981d295fb 0x136421589a695ff)) (q (w 0x39c06249a78bbe 0x40413e8b01885a 0x1a8c33d8af89607 0x2c1601f866c95f3) (w 0x193a583c0d90c9d 0x13b2584c05f00b2 0x3541544b0b91ce 0x664357864f04e6)))))) (q (q (q (q (q (w 0x75c0b68169033a 0x9d41544b0d83b2 0x2c32588c0d5161f 0x13b2584cb111612) (w 0x14243844b0d896a 0x3dc0ec81d70546 0x2c4e26b87768547 0x2c565408a1507f6)) (q (w 0xa6a58bc5b30551 0x1ac57c4b1982c6 0x2c762f086049637 0xc3618681f50db1) (w 0x1b664c68b1903b1 0x36458fc0070ccd 0x764588802501a2 0x19ec3698af901ee))) (q (q (w 0x120c5864b218d46 0x2c8e1ea8088961b 0x75c06380cb1609 0x2c16351867b01ee) (w 0x1aa2592c03506d5 0xca41968af914ae 0x1ba41a9830306a2 0x295e06386a315fe)) (q (w 0x14aa593c3d31649 0x2c241d34b29833e 0x1b4c3518b089657 0x2cbe1eb8604965b) (w 0x2c562ee8907162a 0x2cc626f84d90eed 0xd4a599c0c70c95 0x16b41534b358dd2)))) (q (q (q (w 0x3c00a8722966f 0x14343f14b39911a 0x2bca3f1c15302b2 0x32c5834af381b2) (w 0x231a583c0c701ee 0x1ccc36988c791aa 0x17cc4434b3b8e7e 0x8aa59ec5410a8e)) (q (w 0xcc1b54b3f830a 0x2d06094843f07aa 0x1afa5a1c5470be1 0x17d25a2c5f50baa) (w 0xc1c3e24b478bae 0x39c07688489693 0x291e0788a469697 0x2d3611882330c21))) (q (q (w 0x2d3e11882330c29 0xa7414d827905a1 0x3dc01f81d496a3 0x2d4e351867b00b2) (w 0x156a5aac3431429 0xf045abc6ab0eb2 0x2d5a5acc5410422 0x2d325abc2110a82)) (q (w 0x2cde118822f166e 0x144a5adc5770c1d 0x1aac3874b5d804e 0x2d7e108855a8e1f) (w 0x260a555c33f1555 0x7341554b618c56 0x73633d86d301ee 0x28525b1c5450a19))))) (q (q (q (q (w 0x9dc3544b658c56 0x3a4390427785b2 0x1ae41d342d981e2 0x8c411782ac96cf) (w 0x2dae0b681d496d3 0x1c225a1c5411685 0x54c0ea4b6d8a02 0x8342fc4b6f82aa)) (q (w 0x2d1a5b9c55516e3 0x1ac5b74b7585f2 0xef451085f096ef 0x2c7c0684b798aa6) (w 0x2dee0b18b50963f 0x149a5bec0410a55 0x193a1f3c3e707d6 0x73c0b680f70172))) (q (q (w 0x2df601f8b7c839f 0xa9a35ac9fd0d69 0x15ec2d24b7f864e 0x2e0e280850a9703) (w 0x288a5aec16d16b9 0xf242894b85880a 0x31c2484b87878a 0x288c36a89fd0e4e)) (q (w 0x9c4c381cc9713 0x143428985b10a8a 0x2d4c5c38b570fc6 0xa6c2dd8604839b) (w 0x2d7c357875e930f 0x150c3074b578a82 0x176c3094b878a8e 0xf242854b8b8656)))) (q (q (q (w 0x2e3e2808b7c971b 0x18025c8c425087d 0xf943074b938aa2 0x2d8a5cac4bb09e2) (w 0x8342f94b638a82 0xcac1a74b978aaa 0x2e6e21288409733 0xe7a510ca210be5)) (q (w 0x2e458f4b9d880a 0x2e8601a8354973f 0x6ac34a864d01c5 0x9c0ea850f0a02) (w 0xd3a001c00300be 0x75428982a50bde 0x10341d045ef804e 0x15544cf8b969747))) (q (q (w 0xc640a38b40974b 0x2c645a94ba7884a 0x29e602c8a789633 0x7525d4c0d3151d) (w 0x12ac5d34bab804a 0x2dc61088b70975b 0x7625d7c57b0c4d 0x2e7a02fc16d00be)) (q (w 0x2bfc0eb80f7007e 0x2ece2bd853a9763 0x7625dac5a91729 0x211c5a84bb796f6) (w 0x2e860ad8ba0908f 0x2ee633d86a31761 0xb0a5ddc05f1761 0x1a8c5db4bbd81de))))))))) (q (q (q (q (q (q (q (q (w 0x1d8c2bb4bb78392 0x2f0625d8612977f 0x8d4354866b01c5 0x1ba41a88b7515f2) (w 0x75c01f8b4315fe 0x19ec07b80b90d46 0x2bfe2ed86108cd7 0x2f0e21e83d1095d)) (q (w 0x241a5e2c5811305 0x81a5e3c3170aca 0x99412f8a1d943a 0x4f408e80b09793) (w 0x23400a84df0826 0x104c0584bcb81da 0xe0c2004bcd8126 0x137c04984130afa))) (q (q (w 0x2f4631588e2979f 0x2f4e36b875d0ab1 0x3da5eac7690aed 0x2c341d34bd79136) (w 0x2f6605c8b9f0c9e 0x260c5edc5831315 0x2e625eecbd10c56 0x9543564b9985f2)) (q (w 0xcc43424bdf84a2 0x14da5f0c351060a 0x2f1a5f1c57f0376 0x543944be58c56) (w 0x2f9e42b8019001e 0x94458f81630005 0xa1c5db8b1916a2 0x1be445386a30392)))) (q (q (q (w 0x1c0433d80f70172 0x2fa60a387a68007 0x211c00183a1081a 0x9e443987f10392) (w 0x1ac5c8835d1072 0x216423f848b0f8a 0x13c44bd83a08007 0x3bc0a38abe92f7)) (q (w 0xd0412c87a709c2 0x29ec4c68bba97d7 0x22425ddc3530dc6 0x122c3e2883917d6) (w 0x1ba45cc4beb90b2 0xe84342870117db 0x120424384e90976 0x1b7c46a861297df))) (q (q (w 0x1a141958b9917e3 0x174c5f7897b080a 0x8b45dd825517d6 0x1ac00182f3144a) (w 0x12043e28b9106ba 0xa1c23f848b090e 0x221444187f10fe6 0x342001c85910e6)) (q (w 0x213407b80270172 0x19ec143811100d6 0x2dd45ef86690e7e 0x220c27987351166) (w 0xcdc1a74beb8fe2 0x2fac3e2830717df 0x22cc5ba81f50db6 0x13cc39f87350dd2))))) (q (q (q (q (w 0x95412888830fe2 0x2d44818a4297e7 0x159c115490395e2 0x240c10387770102) (w 0x50c08180910126 0xd0c0a3813f0586 0x101c35f846901de 0x221444187f30392)) (q (w 0x12c4448827910b2 0x100c12c87a7049e 0x1c2c5ef490387c6 0xd3c08b82db0986) (w 0x17e43c286e90d0e 0xf8c1d185530786 0x2c6433642db860e 0x19ec07b80b90196))) (q (q (w 0x17542fa806b0f0a 0x1f1418382db0d7e 0x1fc45f983e31206 0x20e413c88731106) (w 0xc1c0358bb085b7 0x19ec351835300be 0xa1c279873f0dd2 0xcde36d83368747)) (q (w 0x1f42b38265167d 0x40c4248777040e 0x4fc04680910126 0xd0c0a384690286) (w 0x1fcc35f8b0301de 0x224442c88851106 0x20e41d183e30962 0xd4c36c86e28787)))) (q (q (q (w 0x1e9c1e187c5060e 0xe8c0358407081a 0x20e413c887305b6 0xe8e5f983a285b7) (w 0x1041ce85090b69 0x75413b816d0cda 0xd3c07b81970172 0x19ec35189790586)) (q (w 0x1e0407783430dd2 0x11b42ea85f50f0a 0x95403584070d7e 0x220c3f8828704a2) (w 0x224441c827910b2 0xf0e1d183e305e6 0x101c37088b31689 0xe8c1f183c306a6))) (q (q (w 0x21cc44182db05e6 0x1cfc3748bee85b7 0x2dd412881f50db6 0x220c27687351166) (w 0x3421d1c2550fe2 0x3dc05c80e30002 0x19341d1830700d6 0x1fc41438bdf0cd2)) (q (w 0x2dd439f867b1106 0xb6c27687351166 0xe8e035866a81c7 0x22cc0718353060a) (w 0x13b439f87350dd2 0x2e6434240e385b6 0x213439f835f0dd2 0xb6e25a84bb09e6)))))) (q (q (q (q (q (w 0xf0e5ba88df1731 0x1a14035840705b5 0x220c3f8825104aa 0xb6e25a84bb0786) (w 0x130e1a8896b03ad 0x19ec3518b051761 0x13cc426873f06c2 0xbcc56a45b580d6)) (q (w 0x1b8437188b30db2 0x19345f083528c9b 0xb6c03585b5080e 0x1fc414384bb096a) (w 0xf0c41c82791106 0xe8c1a488a285b7 0x1ccc18288b311aa 0x13b44cb873f0e6a))) (q (q (w 0xc07185d305b6 0x5b42f7400390e6 0x229c53c80f7173e 0x1be4374867b0d46) (w 0xd7403583a10e02 0x11fc24584e91722 0x192a071c7f1050e 0x2dd416dcbdf0196)) (q (w 0x19ec4598a79018e 0x1f141a4c73f0e6a 0x220c3f884f317d6 0x1aa45b589fc8747) (w 0x3dc19480d5054a 0x19ec351834f14f2 0x17be2fa87850dd2 0x2f2c5788a430169)))) (q (q (q (w 0x51c4238b510952 0xbcc18387c50c9b 0x1afc23485d50bde 0xe8c20183e3080e) (w 0x94412a87a700d6 0x220c3f8824f04b2 0xc07181c9110a 0x2d12334c87310b2)) (q (w 0x1b8445388b316f2 0x2ec2335c3e306a6 0xd8433d86a314ae 0x1ac279884d0e7e) (w 0x66419684c28db3 0x11a45e4864c8db7 0xbcc18387c50d7e 0x101c206866b0f4e))) (q (q (w 0x19a436c840307c6 0x220c3f9828701c6 0xb444398859110a 0x38e0e48003053e) (w 0x29ec07b80d501f9 0xd3c36f86e30d4e 0xbe42eb832904e6 0x2eec18286ac81fb)) (q (w 0x1a0407e8bdf0db6 0x25ec20286d7074e 0x12045c8835d00d6 0xa1c23f848b090e) (w 0x11ba326c8830fe2 0x3ec0b6802711e6 0x1b5c06a85d513fa 0x19fc035840501ee))))) (q (q (q (q (w 0x2f7c1a486a916f2 0x1fc412882550746 0x19ec53c88a71106 0x1cd44598b750e7e) (w 0xd4207dc64d09da 0x1cfc37480fb1636 0x21cc071864d09da 0x2cb2071c00310b2)) (q (w 0x1a0438080fd17be 0x13a436b83a70742 0x121c245832f0976 0x2f7a07dc06b0902) (w 0x1ba459086d71732 0x242c4bd8791080a 0xd7403580fb01fb 0x122c24384811722))) (q (q (w 0x220c3f8828708fe 0x2d744fe43a38ba6 0x19ec3a28b1114f2 0x17c43c287810da6) (w 0x95435486850aa6 0x154c1d3446f84a2 0x22cc4c685f11612 0x1b7c37086e3115e)) (q (w 0x12ec25a846f06a2 0xf0e1e1832f0ba6 0x11be1e18b0b1215 0xc07185d30746) (w 0x216443988830fe2 0x38e2db86268007 0x18ac5e3833b0c45 0x1ba41a743a38bba)))) (q (q (q (w 0x1c0419582f70be3 0xdb4244839f0d0a 0x10945d3845d0f8a 0x193623f88830fe2) (w 0x1f1418c8147108d 0x95432687a68cd3 0x1936035825904a2 0x19ae3748843176d)) (q (w 0xdb433fc42508b9 0x19343358701073e 0x12ec258806b09d2 0x25f4279464d896a) (w 0x14040d0852a8d4f 0xe0c43e80cb0c9e 0x2e4425384950eee 0x3dc1ce80b906ba))) (q (q (w 0x1b8c4a08a7b12f2 0x1f1417b834f0dbe 0xe9c342832b175a 0x11741b686a7080e) (w 0x21cc44187f1084a 0x1e9c12a825100d6 0xc0c356470b84b2 0xd441a9832b0662)) (q (w 0x75c01f8bd89087 0x1b8c53d898d01ee 0x2eb41b087c51086 0x1cfc3d386d7073a) (w 0xdb420684070e02 0x1c2c22e85b50cd6 0x12d4077864d084a 0x12c41d188910976))))))) (q (q (q (q (q (q (w 0x220c3f887f3050e 0x21cc001888f110a 0xe8e42c883900d6 0xcec5408bdb1629) (w 0x22143f9862b178e 0x2fc41a745b5911e 0x1244385c2f70c9b 0x1a14392832b0bb6)) (q (w 0x65c0ea48f38d56 0x25f635182c31207 0x120c582cbad0f89 0xefc20288f31617) (w 0x2c6e5cd897a962b 0x223c44187f1162a 0x95412c87a708fe 0x1ac2da889104a2))) (q (q (w 0x2cfe3c88612962b 0x17c0eb803f1711 0x1b8c53d898d01ee 0x1b5c39284911086) (w 0x2c2c421c06b0d56 0x21cc44788830fe2 0xefc20684050f4e 0x2c54335873f09e2)) (q (w 0x2c562da889100d6 0x1a9c1b080410cd9 0x19ec07b80b9109a 0x2d1603584ed0e7e) (w 0x21f25a8cb8b0d09 0xe740dd85090a56 0x2d4c58c80411316 0xc9c161866d032e)))) (q (q (q (w 0x9e444287f10fe6 0x3dc05c80d31072 0x1c12284c06b0cf6 0x1424452834f0226) (w 0x23544a086e90196 0x101c5a88b050bb2 0x9543d38b45080a 0x23544bc825904a2)) (q (w 0x1cfc39987370cd6 0x16d44488b1509da 0x220c3f888390746 0x21cc001888f10b2) (w 0x262c50e411380d6 0x168c1e686008747 0x137411f87770ac6 0x160c4c1862109ae))) (q (q (w 0x17743158bc70746 0xe8e44788850fe6 0xbdc53d86e3069d 0xe9c3428509960e) (w 0x9543d386690912 0x1fc40e4825904a2 0x16d623f806b1106 0x1c041d083c51085)) (q (w 0x1fc427485b50cd6 0x1ac439888f1106 0x16d625a84bb065e 0x19ec5118b110c8d) (w 0x1cfc1b0835f0da6 0x191e03584f3109a 0x1e9c34285091609 0x1fc412c825104aa))))) (q (q (q (q (w 0x142644183a700d6 0x1b8c457898d1611 0xe9c28483510dbe 0x12d42da8647080e) (w 0x223c44187f10976 0x23ca284c32f10e6 0x1e9c585825504a2 0x223c44187f104b2)) (q (w 0x2caa2dac3a31122 0x1b8c4a288af131a 0x19ac1a887910dbe 0x2c6c1df84050b6a) (w 0x21cc44187f108fe 0x2244284832f00d6 0x72414f82d10746 0x176c16d830c8b6b))) (q (q (w 0x29e412882551216 0x19ac46a834f1622 0x1ccc37486d30cf6 0x14242da84ed0e7e) (w 0xb441d18891065e 0xa1c0358113053e 0x216444187f10392 0x235430a40038006)) (q (w 0xb6e56483508227 0x231a1d1c5e10c0d 0xd4436f8509915e 0x19a606181d68b6b) (w 0x19ae33b86fd0741 0xe72382c0f7081a 0x29040ea48c786c2 0x2876280819f0a1e)))) (q (q (q (w 0x2bd43758a790701 0x1834511867b1282 0x191c1af873f0e66 0x1ac353884d09e6) (w 0x752323c4b50976 0x67c0ea4a418186 0x2c162b7860e9593 0x14e429a8247040d)) (q (w 0x18142b285b70bc2 0xf441b54b078c12 0x2c584c43b087a 0x12bc0a380ac9617) (w 0x2c561d980930826 0x180a4b4c96915a9 0x22c45884b198bc2 0x2cae16389929163))) (q (q (w 0x7525a2c57f0a75 0x15943014b5394da 0x23625aec2071316 0xd741ce4b6b8c6a) (w 0x3dc33b86fd087a 0x115c22a80d306da 0xc035842508c2 0x2e2e2e9899696f3)) (q (w 0xdaa5d3c0151741 0xf445924bad801e 0x2eb41e8843a964b 0x137c41b8bb1887a) (w 0x2cac212846109b2 0x14da595c00316f2 0x18bc2bd861f0b6e 0x187c2db8534976f)))))) (q (q (q (q (q (w 0x2edc2bd80a91777 0x1b4c3ab4bb78c5e 0x9ac56582a71793 0x2f2e30f85c30ade) (w 0x28945ecc34515c9 0xc1c4e54bdb862a 0x27741a749cb8916 0x12ec25a86d693bb)) (q (w 0x3ee07d83c297c3 0x2cb453c81cf03a9 0x1b6a0e7c67b0d46 0x12d451143c384a2) (w 0x2f7c15146db8976 0x16cc139867b0d46 0x25144c287910f16 0x292c2028a230bb2))) (q (q (w 0xd7c579864b0db6 0x299406c80d506c2 0x95457e42a3865e 0x1c0459086d30d46) (w 0x101c32383a10912 0x299406c80d50786 0xe025f5c2a3065e 0x5b4380839d143a)) (q (w 0xe9c3758af3039e 0x12ec25a8beb0db6 0xa8c1978a6501b2 0x143c0b48afc839f) (w 0x16c436986a3114e 0x184c4c287910f16 0x244c106868495fb 0x16b42ed85d912ce)))) (q (q (q (w 0x292c202840715fa 0x35406c82a3039e 0x73e1e1832f14ca 0x2bcc4fe88b101ed) (w 0x2c4451a8b1e9163 0x1ba436988f7069e 0x25fa51ac7910f1e 0x185451183e9080a)) (q (w 0x22c436d8a35128a 0x22c6197836106be 0x2cb446a8aff17bd 0xe0450487010dee) (w 0xe9c3b386eb0aee 0x12ec1978be10db6 0x72c0e64a35896a 0x1c0437c8b21114e))) (q (q (w 0x101c32383a10912 0xf0c25d84b5146a 0x73c0ce88b1033e 0x1a14586830c839b) (w 0x81c3c782d511ee 0x15942b7857f0c2a 0x83412785a70b4a 0x2ce2186c34f06a2)) (q (w 0x3da323c88d0032 0x44c3994a3596a6 0x292e230843c8227 0x137c5d84afd884a) (w 0x1184270888d09b2 0x2c861978aff884a 0x22341fa84d91761 0x109423084e108b2))))) (q (q (q (q (w 0x22bc46a8a62965b 0x1094230843a94c7 0x13b45f5c47f1673 0x2cb4531873317df) (w 0x12c45908a6501a6 0x18bc4e84a638006 0x13b412a88f2965b 0xd444a288a3170e)) (q (w 0x1bf437488d50e72 0x1852479c7010dee 0x19ec2bb8bf18f22 0x1bac069876301ee) (w 0xe061b6838108b2 0x101c1c088f31411 0x2bf41ae897b080a 0x12c4001842508c2))) (q (q (w 0x5540cc819d15fe 0xc531819f1642 0xe065bc8b2b00d6 0x14aa375c8f909d9) (w 0x19a6280819f0cd2 0x241a479c0ef11e9 0x29b407b48f98c52 0x189a536c1d714c7)) (q (w 0x102c2794aff87ee 0x2c8624584ec8817 0xa560af815b0529 0x2c2237c5d308dd) (w 0x22bc1544b2b84be 0xd3c2d68b798dbe 0x2fd618389cb17e7 0xd4a514ca2906a5)))) (q (q (q (w 0xcbc28448df91be 0x14d412381be8a13 0x29ec5284bf78a72 0x14162a6850494a3) (w 0x16d25fcc6df06a1 0x67c26145b5865e 0x2a8e1798aa297f7 0xd625fec4750bd1)) (q (w 0x19ec3ab4bff885a 0x13b4473860e9803 0x300e2e9860e91cf 0x2764103833d0c41) (w 0x2ee2602c26504be 0x1b641b0873f0916 0x2ee6035897b09e2 0x2f1c540834504d1))) (q (q (w 0x1e742068bb910b6 0x2f9c4c8824f180a 0x15ec25884e309b6 0x215c0e48287176e) (w 0x236441688550fba 0x16044eb4bc78c5e 0x125c5f3841313af 0x2802602c8570952)) (q (w 0xc542e1861b04be 0x2d041468bdb144a 0x20c094428d828e 0x51c5ed87710c37) (w 0x160c3104771884e 0x4a40918a250272 0x1dc42718be70106 0x301414685b9084e)))))))) (q (q (q (q (q (q (q (w 0x4e63ee8857028e 0x17ba146cae91795 0x295a2f7c3c30bee 0x1afa1a4c73f0692) (w 0x13b42798405080e 0x122c2f785d50692 0x1afa1a4c06b060e 0xdc424385ef8902)) (q (w 0x9643348bb90db2 0x1ee409c879d081a 0x1f6c143885b0692 0x1724305806b10aa) (w 0xc31788d9105a 0x4e61c088510a02 0x1774146843117b9 0x158c25388d2851b))) (q (q (w 0x138c26d8be70693 0x14140cf8139051a 0x23644168bc710a6 0x21443ee88570c5e) (w 0x171a09cc3810006 0xc09c828d8c5e 0x97c04880b08273 0x160c1a286208bef)) (q (w 0xb1c56c8a128db3 0x295e19f8ab08ee3 0x1e1452c867b13f1 0x122c4e58ad5064e) (w 0x2d4a558c5d3060e 0x58c15d80f7032e 0x26d44c4833f01a6 0xb1c55887b914d2)))) (q (q (q (w 0x1f7442b800304f2 0xe0409c885d00d6 0x1ac07d80fc9563 0x121c2e9832f1396) (w 0x22c207dc46f0902 0x20b407d82a3033a 0x21543ed82871562 0x4e442e885100d6)) (q (w 0x95442140fb8702 0x23dc4a28b5109da 0xc3436f86e711aa 0x25ec2018405080e) (w 0x67c0ce88531162 0x1f7442b81cd039e 0xf0c42d88550fb6 0x20b4197885100d6))) (q (q (w 0x3ec42d863511b2 0x4e442e8003050e 0x1a7c48140038702 0x23405540fb8576) (w 0x4e6314877081fb 0x73657885c10535 0x2e8a0e7c27d0535 0xbcc52642a380ce)) (q (w 0xd7c2a9850a861b 0xf0e1b684548703 0x13c2237c3d306d5 0x15e4293477187ce) (w 0xcb40d182a69087 0x240e0d282aa9163 0x1ab4354864b15e6 0xf941f08526949b))))) (q (q (q (q (w 0x1d842bc47718ee2 0x2cc01580b09563 0x2ba612b835295b3 0x5ca5a9c4d708a9) (w 0x1df429b4ba38426 0x2ee630585350efb 0x186630c82eb0bd1 0x13c25e3c7590ab1)) (q (w 0xac0444bcb881a 0xd3a015c0b10166 0x18c42e54bdd865e 0x301e31c8600980b) (w 0x1802604c49d0881 0xfb45414c0b8aba 0x2ade0228ab6981b 0x112a607c37512fd))) (q (q (w 0x23942254c118b56 0x16ac4cb48e589da 0x115c1fa838e9827 0x16ac4724c1588b2) (w 0x22d42fc4c17932e 0xa645228190916b 0x306e213843e9833 0x225260ec8c10575)) (q (w 0x61c28d4a9d953a 0x2a429b4c1f8ac2 0x140c28d4c218a6a 0x309631785c89847) (w 0x2b12613c5030a31 0x3ac3884ac58492 0x109422c4c2981ca 0x30b60de8a109857)))) (q (q (q (w 0x2b6e13c8adb14b1 0x13b2617c04d0385 0x140c61049b39366 0x35c06d864e9863) (w 0x30ce51183a70fb2 0x30d622788ef0a4d 0x248a61bc8ef0a55 0x25044e7492388be)) (q (w 0x8f40e149cf9156 0x30ee24e86089873 0x30aa4afc95f0c21 0x14042864c3d81e2) (w 0x4c409a8122987f 0x310620f88e48263 0xd4a621c4810966 0x31161828b7196e2))) (q (q (w 0x170a623c0dd0899 0x9f45d04c498a06 0x312e21f829d052e 0x313625c832f1191) (w 0x13e2627c5830c49 0x314e31c8c518832 0x187a62ac09b0285 0x13443124c578af6)) (q (w 0x63262dc58118b3 0x145c21f4c5d8446 0x31861b4843e98bf 0x189262ac4d318a9) (w 0x138c3124c6389aa 0x12ac3034c658b02 0x31a62ee86d898cf 0x31ae22b83f508b1)))))) (q (q (q (q (q (w 0x23fa636c46108ad 0x18a450a48ff88c6 0x31c634d81d898df 0x10f2639c46515b9) (w 0x10ea1e8c43b07a2 0x2de41a74bc39786 0x264263bc30118eb 0x15bc2934c7984c6)) (q (w 0x31f6183871898f7 0x265263fc32f0c21 0x32061a886e3131a 0x115a641c6310b8d) (w 0x116a642c455009e 0x3212643c0ed070a 0x1172644c42508c2 0x18ec2e34c8b81da))) (q (q (w 0x311a647c463191b 0x22b6035839d115a 0xaa2648c14909ed 0x32561368c93865e) (w 0x13d264bc2930a35 0x3741554c9989a6 0x327603380f69937 0x327e3ab86d312c5)) (q (w 0x117232cc19f0cb1 0x133427a4ca1870a 0x3296214843a9947 0x167258cc55d1631) (w 0x8fc2d14ca78af6 0x32ae281851c9953 0x10e4656c5b90c01 0x3252657c3cb079e)))) (q (q (q (w 0x10ac6424cb181ba 0x32d64bc86e29967 0xa2a65bc3010bf1 0x1b4c5f84cb98602) (w 0x32ee474861497e3 0x32f620b80830169 0x167a65fc62b18d1 0xe3c22a4cc18b0a)) (q (w 0x278621589e09987 0x1462662c42b08ad 0x7b262ec51d18ba 0xd0c1614cc7836a) (w 0x332e31c89189993 0x17742ae862b0c01 0x333e12c81d8999b 0xafa668c49d0871))) (q (q (w 0x13445e24cd3836a 0x3356110818c978b 0x335e16281811341 0x275a66cc301069d) (w 0x275e31983a90822 0x2bda66dc8cb0555 0x27645128af7867a 0x3376132825f040e)) (q (w 0x116c22b838917fd 0x15fc12e859e88b7 0x7ba5ffc6090626 0xe9a66fc1b104ba) (w 0x632670c3c908d6 0x146410f8ce3806a 0x18042db851b19cb 0x339e31a855d1232))))) (q (q (q (q (w 0x149c2958237034d 0x81c18983a299d3 0x33ae21486508747 0xaa2676c33b1501) (w 0x22ac45780dd1196 0x89c16f820699df 0x2d4a678c6050c02 0xc2c4ac4b538856)) (q (w 0x15ac28f430b8ba6 0xa2c10985f88ad7 0x256645989350612 0x33ce19784b9129d) (w 0x33d60a981571971 0x33de3f581511369 0x1f3c18088fb19e9 0x27b631d89ec91f7))) (q (q (w 0xdd456888ef089d 0x3dc0698cf699f3 0x1a7c5b74cf7858e 0x122c183899699f7) (w 0x1ac5318b6e99fb 0x28d60358a3496df 0x33da5b7c0d316dd 0x1b8c0f78a7b00aa)) (q (w 0xc9c16f834f1266 0xb1c13c87eb0576 0x1414060493385e6 0x6b40da86dd122a) (w 0x335c0bf8933009a 0xa5c0a88b6f0f96 0x30613c82c71312 0x1fac0a88a250e59)))) (q (q (q (w 0xb1c13c889f16d6 0x9e414b80c114b2 0xdd429540c1858e 0x1fc20acc15902aa) (w 0xcfc16040c18182 0x10fa48ac1ad0dbb 0x6ec55049339566 0x2ace2a8850c9543)) (q (w 0xa62480c9010895 0x3742274b6b8b82 0x1ac67d86ce96df 0x1b3c34f864099af) (w 0x33de0e482d08c83 0x2fe267dc57b1501 0x9044604bf9915e 0x1fe432089628483))) (q (q (w 0x55c0aa85c70c5e 0x1f4c16587cb02a6 0x1842320c4610182 0x117267fc32f0d9a) (w 0x1732680c6270b72 0x326a320c4610c82 0xaaa681c15702aa 0xb2c3e580dd19ae)) (q (w 0x1f4c0ab815513f6 0x335e32087db0182 0x34162e984b90c1d 0x1fe43e5862f1279) (w 0x1e4407b8cf300d6 0x1b4436986791372 0x335c3ef80dd1a06 0x3043e986410fb6))))))) (q (q (q (q (q (q (w 0x103427940c18fe2 0x2d160d88b448c83 0x2a0a66bc0d308b9 0x342629b8d0787ee) (w 0x3043e7893519e9 0x342e34d8b7699eb 0xb243e58d0d99ea 0x326c3e94d0f8fe2)) (q (w 0x1b2c0ab81551a1e 0xc9c60e415599ea 0x1f2c1a7856f036a 0x340c6858d050fa6) (w 0x1f7c31787f90602 0x5643f389fb0b92 0x1b2c37080c10f9e 0x55467a878b0e9e))) (q (q (w 0x2ddc3e541558fe2 0x1f9e2bd8bb882b3 0x24fa5bbc2c90b99 0xa2a3f1c7e305e6) (w 0x18dc3a1493f9242 0x326e0aa87f5183b 0x27ae25c837513d5 0x33cc3fc85dd127d)) (q (w 0x1e4406687ad0956 0x1b4436989351372 0x55c68180dd0d96 0x1fd406087cf02a6) (w 0x31a4189493f82aa 0x3343d684ab0c0a 0x3043e787eb02a2 0x5460aa87f50bba)))) (q (q (q (w 0xa2a3d6c437184d 0x13b423f8ce70fc6 0x1a8449a88a711ee 0x1fe425c81590d36) (w 0x24fc3e982c902a2 0x1f3c0a981570b92 0x1f7c0aa87f50182 0x16e421f41519936)) (q (w 0x1fd431a815082a7 0xefc248415182aa 0x5460a887f082ab 0x2e541f085ab1345) (w 0x56613f8a5282af 0x12c43e7c40309e1 0x30606088fa8fbf 0x1f8e2e987850be9))) (q (q (w 0x274431a8d0d0fe9 0x1fd23f5c1510fb6 0x18d43fc832f0182 0x2ddc4e8828d0fa6) (w 0x1f6c23087eb0f96 0x1632060c7f102a2 0x5462cf85a707e2 0x1822288c35d0a21)) (q (w 0x10542d347cb8aca 0x117c56e47d38ac6 0xb1c56d47db884a 0x1fc62128c6c8fd7) (w 0x20023fac62b19f5 0xf3465747f98c66 0x23ee2a08ce09003 0x1e6a49fc4951189))))) (q (q (q (q (w 0xed44eb479b8bba 0x2b6e1058ba493af 0x1d256ec3a91629 0x2c2a039c0730012) (w 0x14044d840758852 0x3040658b329617 0x261c2dc8c5e962b 0xc6425586050c12)) (q (w 0x2e9600c8ba69667 0x18242dc8b27087d 0x12ac18c8929130e 0x2e45be86c6964f) (w 0x74c145823105ae 0x1a8c32d89af0556 0x3040cf826d0da6 0x74c106828a8d8f))) (q (q (w 0x9b4351865b0d8e 0x143a363c01f033e 0x150c363874b072a 0x67c29581d515ea) (w 0x1d8c2bc43958a02 0x68402c81d48d8f 0x31463198c50974f 0x169a62fc2c90b91)) (q (w 0x24a2634c56504ca 0x170a494c5df0932 0xb1c2e54c6d8a0a 0x22bc4558cda8b97) (w 0x108406b844c9937 0x1ad412d4caf86ea 0x26b429446b58182 0x336e1ba8526935b)))) (q (q (q (w 0xc5c3044ce18a02 0x35c2254cf58aca 0x340e1ba844c99f7 0x342e5688bc90555) (w 0x343606f82750555 0x10fa0bbc20b02ed 0xe2c0294d0f86d6 0x189a125c24b0b0a)) (q (w 0x18a44c14d118b12 0x105425184f89a27 0x334622f8cd08947 0xcbc1368b790699) (w 0x176425e860e96f3 0x12f425f86849a2b 0x16f421f4d178182 0x13c41df84ec9a33))) (q (q (w 0x282e0608a0a9a37 0x260254dc0c11535 0x3043db49818182 0x18fe060863e8f6f) (w 0x190a003c0c1000d 0x30432746438182 0x27f606089fc8c9f 0x1ab2325c0c10c95)) (q (w 0x30435746ad8182 0x1aa606086a88d5f 0x1a92324c0c10c91 0x3040fa46a58182) (w 0x1f6606087d883eb 0x2d42336c0c10cd9 0x3043424b518182 0x9de06082768d0b)))))) (q (q (q (q (q (w 0x2e225efc0c117bd 0x30458f4b898182 0x2e7e0608b9e963f 0x2bca5abc0c116ad) (w 0x3045264af38182 0x3060608c32949b 0x1a12619c4030b4d 0x18d462f4d1d880a)) (q (w 0x348668d83a69a3f 0x348e32586950351 0x554692c6d50e4d 0x349e32586ac82ab) (w 0xddc2bb89fd0ec5 0x1d8e44a89a307d2 0x34a628181b50a6d 0x34ae428816b1005))) (q (q (w 0x1682696c40d0f51 0x17c43c84d2f8b1a 0x14341e3855a8be3 0xf1e0b585011616) (w 0x156e11182170b41 0x34c60ba864b0d19 0x6400780150e79 0x193c1d34d3390ca)) (q (w 0xd4c1948bde9a6b 0xb40f44d37869e 0x16ec3004d3983de 0x8a411381289a77) (w 0x286e0ae8a1a9a7b 0x2a5c2854d3f8a76 0x1aac392848e952f 0xa2c0128d308e4b)))) (q (q (q (w 0x7d60fa83369a63 0xcde0db83890a71 0x350625b84b31445 0xb0415e81ad1379) (w 0xcec31349bd8592 0x1d360cb874c9a87 0x351613680dd0551 0x14d26a3c0471505)) (q (w 0x152c6a4c53700a2 0xe246454d4b8a9a 0x32242128cc29917 0x353e2d88cda9a9b) (w 0x30be15d8c2f0579 0x29c26a8c0dd1935 0x1f0a538c2c306da 0x14623e1c88918ce))) (q (q (w 0x7ec6a9c51b19c6 0x112a6aac54d0a92 0x10642ce4d5781be 0x30846acc8650c76) (w 0x22142a685490a96 0x356e10081fb04d2 0x16d625c80dd0b69 0x357625c8c4d089d)) (q (w 0x146a6afc49f09f1 0x81410088711212 0x2212484c54d0a92 0x15342a588651842) (w 0x358e58b8c469ac3 0x77c2e684631505 0x221429b8d4b0a6a 0x356c2a683b50a96))))) (q (q (q (q (w 0x109466843b59ac2 0xbfc18087c299a3 0x1f0e2a4854f05e6 0x5ca6a5c32d0d09) (w 0x12ac18e4d5b804a 0x23e43148601127a 0x1524102854f03f6 0x215c6a28836840b)) (q (w 0x1b7c45789d118be 0x208c1938301069a 0x152c2a7893d0c42 0x18bc1028889049e) (w 0x11944424205910a 0xbd417e86ae91f3 0x113c3e1890c9ac3 0xb0413c80d31046))) (q (q (w 0x2252486c24f0576 0x359645588d5114a 0x243419383510dbe 0xdd42da88370592) (w 0x219423088570972 0xed443d824f11f2 0x23e6102888d110a 0x16d46b3c63b10c9)) (q (w 0x2fbc4324d6990ae 0x10943f888ff0962 0x34c06e88f710ae 0x1f0c1a68b790dce) (w 0x20dc197824f1046 0x173c4c98d6891ff 0x2ddc41b88ff0596 0x81444688f9049e)))) (w 0x205910a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1026920227353051177),(3,220453289377796),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(21,515044718053547161499015979150),(47,1333121018260430853),(57,11275468937),(58,15302590611),(78,113260906021007),(84,1121523314164293729),(94,1270064574820999191),(96,846783026873813153361980653572),(97,2941225),(113,1148548762098712766),(125,1052306464158231004266264559624),(126,6493974569610130817159),(137,1589840494832894014),(140,140203706269883),(144,1139547610896007344),(152,1004423673720004748),(156,77078356174458869278744738),(168,9445877009802451091630),(169,16846127300),(170,307041169708493862060008505372),(171,945892588104301574292467490895),(172,9224227824150620070045),(185,10773132750418941878276),(186,10773348923201055662084),(187,10773348927599706152964),(196,990912327162527901),(198,810742502202318980),(199,1026919682631073957),(200,1026915284316102788),(201,1026919682362613892),(202,1026919682631049348),(211,10846928735012546469894),(212,10847144907794660253702),(213,10847144912193109417990),(223,819750800968704134),(224,1035927981531660455),(225,1035923583082487942),(226,1035927981128999046),(227,1035927981531652230),(230,8412665660499171803277),(231,103366241058963),(240,279256165802983460),(250,38085074311363111413989420),(258,129204495917222),(270,140753461969069),(288,1040429932092973222),(293,591804859909034297331337461895),(315,262462330902642123870004674578),(322,837769598330101906),(326,17114800344),(330,103366442524835),(337,180326417072145),(343,215426352397781691466688806934),(347,125908847100037),(364,9298127387684947132540),(365,572017632124321840),(366,126035017979635242799349786),(374,124258908332187),(375,235851754471441),(389,14020097521897922011165),(390,99516808667187),(393,9335106447525364908189),(400,138551150149788),(402,1720444885033271351),(411,1040455773166313607),(413,9408893424920318804130),(420,140754603188429),(426,887298196832829572),(427,896305396087570564),(428,950348591616016516),(429,124804368744580),(437,125358017388676),(448,1603350193599430733),(453,126458200178887),(454,123709958054038),(455,126457663250566),(456,126458200121478),(458,886454532439467932373360123940),(465,626468995135826796303411855517),(467,1837526928123871308),(469,923326993851793540),(471,3579091736498750930966),(472,932334193106534532),(474,15772475569),(475,986377388634980484),(476,119860593524899),(481,999917878962176071),(483,901327947572958998693593579561),(488,14497235149),(499,1612345298024915023),(517,1585320401323008017),(529,1837518131762454546),(557,69823657410009289765077124),(567,130307430326404),(574,9224371956933029675165),(592,77380587521269540660576461),(593,9445746397714998100125),(598,1153060606586618013),(609,279249567927812104),(642,15436906723),(644,1860056471401062422),(648,13134969048988199436324),(664,945853788819996819),(684,1639370194458083372),(685,130855843766437),(693,8449626711987856973988),(694,1135037413527748780),(699,1648378493358686254),(700,1648386740299874350),(710,1144045712428351662),(730,572010484828921904),(741,1153058408301519029),(756,1144052860663316666),(759,2555893127110045134517148888711244),(760,25703202876),(763,936844940499099788),(765,9482765988851745439922),(779,9371909852130196578344),(780,1157563659545428159),(781,8117490733720645378193),(799,213856219611140),(800,193520556802065),(801,216055242866692),(802,176478126571537),(803,1144034165945630846),(804,1751958533056086060),(805,222652312633348),(806,572024229194088508),(807,224851335888900),(808,945855437886111891),(809,100615851262099),(810,139648446742581),(811,3800452665381587591190),(812,38387195238940657773371433),(813,3547445),(814,137454121574547),(816,3318031),(817,3481873),(818,3547409),(820,31133566412661804285370376),(821,154486752968712),(822,3173083187703512612868),(823,3514653),(826,436899745416683537),(828,3514649),(829,3547417),(831,122060220711062),(832,3350811),(833,3416349),(834,32039854985043497118449708),(835,3547421),(837,3252517),(839,3350821),(841,3252519),(843,3350823),(846,1580821749363753036),(847,3481897),(849,3547433),(850,1769972931565568044),(851,436899746759098376),(852,1783483730447679532),(853,1751958535203831884),(854,1819512527466643500),(855,1842030525603495980),(858,121332028120386467543837097988),(860,3350833),(861,1769972933713313868),(863,38085074455495893823635532),(864,1333121018595975206),(867,1783494729120989230),(868,1135011022027194523),(870,3137847),(873,3547447),(874,1806001730732277836),(875,1824016129241759820),(876,140754603163823),(877,14610393321811267543116),(878,828762948495523990),(884,3547457),(885,176478126587996),(887,3285317),(888,3318085),(890,3318109),(893,436899746759098436),(894,3481929),(895,235850613440520),(897,1801489334743490578),(898,436886548726816776),(899,436899746759016496),(900,1878068121400131634),(901,4686022485557973049373),(902,80273342496875),(903,1517771354580566092),(904,756685010740740136),(905,1026900988382969956),(906,175925887311889),(908,572025878327296055),(910,1544804499565822014),(912,1134987379439861884),(913,1143994578694602878),(914,32040076413534073967443996),(916,963850593599782998),(918,9298019301845659697308),(919,819735405523927094),(920,1035908187637710950),(925,279253416688271382),(926,1008886589873487968),(929,17181909217),(930,3449189),(931,3481957),(934,1071983720074371111),(936,3449191),(937,3481959),(945,56827072960676825969641413021031088132),(946,810728206269186100),(949,657604719426961424),(950,1860053722890649650),(951,70730683699002957085638806),(952,13209454080476299665487),(953,13134568224770857803817),(954,15385039458423552778281),(955,136354073264332),(956,107605761626495690752827428),(958,9187550532427432124542),(959,1040455772025577641),(963,3137893),(964,1724912745834758166),(969,9445872513899875238061),(973,1148555906038276252),(982,1062976521022185689),(987,7220787912409933663545093641322532),(993,15771082805),(997,1153060607593250989),(999,193528073035870),(1001,1153060607928934576),(1003,1035926876180766772),(1004,14648255077280829849604),(1005,16980386007),(1007,193529013477473),(1009,1945624866401779772),(1011,140204444541154),(1013,1121500773102297223),(1014,98966516506685),(1015,9445746397716005191887),(1016,136904097587350),(1018,140204712976574),(1020,1148541614803321039),(1024,1153060607324987597),(1035,1391671665264181284),(1045,1153060608666992797),(1055,193528878342238),(1056,14765670469),(1057,906280312266797301755026128942),(1058,1153061709319880919),(1059,614087176374680818892150145181),(1060,136349240836228),(1061,15385147566807594008612),(1062,436899746759081992),(1098,1540287703718486098),(1099,12618036870511105556559),(1100,2892073),(1101,2892057),(1102,828761848849604741),(1103,828762948898250902),(1104,1711436586065690677),(1105,1720444885033271358),(1106,1720444882952806462),(1107,3416421),(1108,423386198426435592),(1109,3383639),(1110,3210102802482377187369),(1111,3383607),(1112,1396172513025081391),(1113,3416445),(1114,4612172460519632535612),(1115,1589839396126687324),(1116,4612235516962065334364),(1117,4612235513113774637133),(1118,923346238124040346),(1119,141304224751742),(1120,130857387319462),(1121,1603372183831986244),(1122,14765744344),(1123,1477236207812411397),(1124,12655038443398636167190),(1125,1540282755446104086),(1126,16846127320),(1127,1153060608667255000),(1128,1396149973036736534),(1129,1153061709319864540),(1130,3383679),(1131,3137917),(1132,140754199961781),(1133,1148557009912430812),(1134,1612349146651205702),(1135,25568968752),(1136,1157564758922084448),(1137,1153061709319733436),(1138,3579091739247999860758),(1139,4686022494356415168604),(1140,210562987049040),(1141,77380661348783180349800610),(1142,37783433305389451108974621),(1143,2941271),(1144,1148519072331514006),(1145,1148536114828992690),(1146,1148519072331612310),(1147,3514721),(1149,1837528577726980174),(1150,169878707732528),(1152,115465033918161135642271766),(1153,11437445226701466550279),(1154,2892085),(1155,1153061709319864508),(1156,129204764352612),(1157,1720444884831944759),(1158,4766836729690411001964385270423622),(1159,140204712927420),(1160,14497276100),(1161,571987392601653286),(1162,828762948495548566),(1163,1860020734655873062),(1164,1153060608197492924),(1165,1148549309102653602),(1166,103366442524819),(1167,9445881522747860189359),(1168,1153060609606778941),(1169,15101296855),(1170,3449175),(1171,1603336997244919844),(1172,1153060607526084765),(1173,139102718148765),(1174,62870636653085369849487502),(1175,23689936944),(1176,436900846270660656),(1177,13135072687854721974308),(1178,3416373),(1179,7010591510958125162646),(1180,3137857),(1181,25703202864),(1182,140754199945385),(1183,16980336856),(1184,3383655),(1185,2941285),(1186,1720444883154198590),(1187,1153060608801546448),(1188,950360688727212182),(1189,8523224521153614774407),(1190,14765719621),(1191,115465033918152339079282710),(1192,1153052358303129765),(1193,20871364668),(1194,1860016886029533206),(1195,3121509),(1196,15385147558008279416877),(1197,32988570238984),(1198,175930249445405),(1199,1616862093402554430),(1200,38388006873147058443141158),(1201,1396185707164614694),(1202,27649359932),(1203,571990141716283430),(1204,572025878327312444),(1205,2629929),(1206,1017933926403367090),(1207,8191210138978240086161),(1208,33551602663466231273193518),(1209,314470321581150056055650746431),(1210,999901933895573646),(1211,3137879),(1212,3449161),(1213,436900846270709768),(1214,1072113504749881067125931802632),(1215,436900846270726152),(1216,262474420308376188456381071364),(1217,1153061709319880926),(1218,38387896201690914952200230),(1219,9445872497403912167588),(1220,136901480063140),(1221,9335106447525834768546),(1222,3449129),(1223,14094467165),(1224,140753461944496),(1225,16711868600),(1226,162730942472230),(1227,4612235510914550038588),(1228,4612235510914415722556),(1229,1855551774141546556),(1230,1387141674270367780),(1231,1603349094557589540),(1232,101167352160420),(1233,12618144956902162448454),(1234,6789194545579271790725),(1235,139102919516317),(1236,103374594950228148538884118),(1237,175930383720496),(1238,108210298332287599078989862),(1239,1396149973036736550),(1240,13134536697924198768681),(1241,4686022487209388245054),(1242,8633904989444968300694),(1243,1126024165750956215),(1244,3514711),(1245,2810167),(1246,616564868735153834017265303702),(1247,226505905651804),(1248,188572754493532),(1249,3579091739247999860806),(1250,1396185707164639270),(1251,23689936956),(1252,436900847075967036),(1253,563017030140674077),(1254,9445804942310728138925),(1255,15237506057473788264470),(1256,17181909207),(1257,139104932864184),(1258,125909249327237),(1259,1148556458747240655),(1260,1148555905367113890),(1261,833265998501306502),(1262,563017030878871612),(1263,563017030878797872),(1264,120411020517526),(1265,572025875844210726),(1266,1153052360450629799),(1267,436900846270726185),(1268,26297162157928486757777430),(1269,38387195238940656766722086),(1270,136904298913976),(1271,7674638264415596716168),(1272,11843025890646184722440),(1273,3514697),(1274,2695465),(1275,180325276237865),(1276,18791718920),(1277,16711950520),(1278,218254266122244),(1279,9261251928781256573075),(1280,77380550686334786272100524),(1281,8191210155471317213334),(1282,153934379532305),(1283,1017933926738911410),(1284,180324605132841),(1285,945824577910286286126261583916),(1286,22078996488),(1287,10920927384338228887560),(1288,127008962560166),(1289,136901815623861),(1290,1153061709319749822),(1291,846777897297813668),(1292,8302007728900404797638),(1293,8634116660276118233255),(1294,31133566403654604560826376),(1295,1013430327178879174),(1296,114861087508179586625601596),(1297,1783483732595425356),(1298,8633927506343123763357),(1299,562984041973194790),(1300,563009333223718960),(1301,141303956201598),(1302,7674624745369370738828),(1303,1143993478645817425),(1304,1157564758922084476),(1305,141303955308668),(1306,22542538801174),(1307,1148538865957093533),(1308,139103590695076),(1309,2531609),(1310,2924873),(1311,7674638254518985392264),(1312,1616814808764809224),(1313,92370050818182),(1314,101167217918125),(1315,1117010917370028164),(1316,1860056471401062438),(1317,136903627784388),(1318,51509735027116656698627264127892078596),(1319,1121499673590669476),(1320,18858098736),(1321,9224227824150620029085),(1322,11275468809),(1323,1040432681274720431),(1324,1121500773102297238),(1325,1139536614974136484),(1326,16980582584),(1327,16980582616),(1328,1720444882952634419),(1329,19931512840),(1330,279253416017051656),(1331,27649032200),(1332,70728949664524332602507421),(1333,990895282853224595),(1334,216195324652470280),(1335,1153061709118447806),(1336,846811137941312940441556729943),(1337,1148555359906676919),(1338,140203706245310),(1339,175930249560093),(1340,153935319212039),(1341,3449113),(1342,1711436584052031539),(1343,4685909894469455069254),(1344,1153061709319880894),(1345,117661570228358),(1346,1153058407630561414),(1347,14497235037),(1348,990895282651799692),(1349,990895283725639825),(1350,8781681617762845589669),(1351,18790817814),(1352,27649187862),(1353,117661570228391),(1354,896317493198864519),(1355,3984951637364395507720),(1356,8117414164280978440349),(1357,38387490413869084560539692),(1358,108211478892378172974219302),(1359,188570942341128),(1360,1071983720276615343),(1361,1153060609605869629),(1362,9445746397715736682656),(1363,9445746394417134690464),(1364,828762948695810071),(1365,8781474434586324025489),(1366,9445872497403912192181),(1367,127008760193063),(1368,1765480330611507246),(1369,1603411766250586148),(1370,1153060609606852796),(1371,127008760733831),(1372,1153061708313157822),(1373,124806919266468),(1374,1477224662806372369),(1375,8191210148874247389329),(1376,1135011021691650204),(1377,1031425481885761669),(1378,1076461478293684399),(1379,77380661434325732129390767),(1380,10920936392636995239944),(1381,1612349146651205670),(1382,8301827554674377588872),(1383,8117414159882596360325),(1384,1612345298226176038),(1385,136349105922089),(1386,1711437685778513980),(1387,8781650092566125265041),(1388,7674638256168252850309),(1389,14021128846212858257453),(1390,76170591772475986719899784),(1391,130857387729094),(1392,1720444885033402430),(1393,1135007172124975158),(1394,9445881505702812680354),(1395,1135033560404377661),(1396,175925887344657),(1397,93701196901639459355156502),(1398,1130533264211607716),(1399,77380661348778229326250146),(1400,125355601207437),(1401,218256749289476),(1402,13208364209366676987945),(1403,9408965480865357799581),(1404,15975164124848787365896),(1405,1153061709117513823),(1406,16711868612),(1407,9408965499558397796542),(1408,118209446625427),(1409,118209647976595),(1410,1720506457818873950),(1411,633901773306322005013212659874),(1412,125358822801540),(1413,13134545706772720951337),(1414,1585336894333083677),(1415,1396149973036482579),(1416,170428463505427),(1417,9408956492909435797708),(1418,27179327494),(1419,1396161518378606614),(1420,1153060608197230779),(1421,8117535719684710203400),(1422,1153060607593251003),(1423,234202574994063364),(1424,1585335794821480477),(1425,887303695062114436),(1426,125359158239397),(1427,1153060608130064541),(1428,13208332681418425950249),(1429,7674633752568625479820),(1430,17114800343),(1431,9445872513899875115196),(1432,136354408882380),(1433,1153060608197173405),(1434,29058629680),(1435,14094708658021262041135),(1436,16711909591),(1437,13023973324872827199510),(1438,208924121587772),(1439,1945624866200469566),(1440,8412706204990915739805),(1441,208915598762076),(1442,127006881996969),(1443,1711436584052031547),(1444,136349911851069),(1445,136353871487108),(1446,1720444884831576111),(1447,1720444882952527919),(1448,7748194937404919201578057411706924),(1449,1148538315999994054),(1450,1153061709319749815),(1451,37480722140567033904218156),(1452,4575283472122811891761),(1453,945896811412547758550583722030),(1454,633901773896631307477961785506),(1455,1639378441399271473),(1456,140204713033950),(1457,195720251220004),(1458,140204712902846),(1459,1373656166504710220),(1460,1396146124343336982),(1461,116010826244260),(1462,15385134053259932745778),(1463,1540282755446259767),(1464,14020966716625669029933),(1465,14020088501504192159789),(1466,208915598639163),(1467,136903694672041),(1468,4685743240939995267094),(1469,1116996073828974629),(1470,1612345298024325127),(1471,1396220891536703526),(1472,1153061707843240112),(1473,1603340847884836932),(1474,14610298741270820560972),(1475,210015244607582),(1476,307041169708493860410606272516),(1477,4686035998008270356540),(1478,13134536697925876686916),(1479,1612345298225651719),(1480,14765711556),(1481,1153060609606778989),(1482,14094897809210108289103),(1483,14020088513049668231213),(1484,175930384293947),(1485,14765711429),(1486,1477234009393643528),(1487,234202575329607684),(1488,108312969494662),(1489,10773389459995748507652),(1490,8634058124478226407589),(1491,1333122117302255623),(1492,18791718953),(1493,1333088032240238597),(1494,8634103167071704154309),(1495,1148555359436914878),(1496,8634103167072375292110),(1497,140203236311206),(1498,14094897809208564785231),(1499,1148554809681100897),(1500,1148554810150936802),(1501,9445881514501657575622),(1502,968378385771675814),(1503,1783486482179801134),(1504,14093884496543492988990),(1505,9298167939327409668252),(1506,1153061709319774415),(1507,1747456585514975276),(1508,2941239),(1509,193520556818449),(1510,932341890627543180),(1511,127008023109777),(1512,140204712886460),(1513,32947139744651717431099436),(1514,1837529677708247086),(1515,23689609224),(1516,9445881505701806047394),(1517,633902377769191262887582384285),(1518,175930383761463),(1519,1819512527466668073),(1520,14942434715138039472204),(1521,127008761110703),(1522,140204712566957),(1523,981902380337037398),(1524,136350247657488),(1525,16711868509),(1526,238052791263291),(1528,1400689310483333182),(1529,553976843054014486),(1530,4612122901679794528278),(1531,8523413684433464918150),(1532,20871364656),(1533,3800308532600855928840),(1534,1144052860663341242),(1535,5192923327529963504891684208263325),(1536,2941209),(1537,1720444885033402462),(1538,1148554809278398648),(1539,1139548160517742812),(1540,139103322177732),(1541,1153060609606852828),(1542,117661771554950),(1543,3800466180030908203016),(1544,1540298698834763798),(1545,4612122919274464043068),(1546,8486475169637499846790),(1547,37782510954696409709248534),(1548,8412544059460740776068),(1549,14765744324),(1550,16980582625),(1551,125909249466541),(1552,1121527164602957921),(1553,129757876101284),(1554,17114800312),(1555,129757876101316),(1556,824251100920053800),(1557,118761685827734),(1558,1040457421293019271),(1559,69520245219352135872135336),(1560,1121527164602982497),(1561,140753327489105),(1562,33249260510085932839911446),(1563,1544791303614152742),(1564,1035925232349929606),(1565,1153060608667295932),(1566,972895730301067399),(1567,1603340847884836900),(1568,3579091739248268337174),(1569,563003285842878486),(1570,1711543788650594349),(1571,1540278906820018231),(1572,1126026915805282482),(1573,8117513251720393040006),(1574,12655038445049581330454),(1575,1153061707239112879),(1576,9408852909568585629841),(1577,9335065933273747423377),(1578,8301967182757513920662),(1579,1153061709118496990),(1580,9445881514501254799550),(1581,1153061707440578750),(1582,8449626707038980866180),(1583,140754199961769),(1584,125908847050885),(1585,1153061708313141438),(1586,140754602811582),(1587,1139548160517439645),(1588,1153060606787821713),(1589,972895731106570390),(1590,1126026365982359730),(1591,1148557009912316094),(1592,1873523836016951304),(1593,139104932864210),(1594,279256165937201174),(1595,4611965271844411818006),(1596,1153052360249286825),(1597,1612420065151172678),(1598,572025878327255069),(1599,1720444884832075831),(1600,34088082022438),(1601,140204444491992),(1602,999917878962176135),(1603,999917878962151559),(1604,136904097587335),(1605,1040453574143393927),(1606,16711950552),(1607,16711950551),(1608,9445746397716005191837),(1609,1396185707164614678),(1610,1396185707164639254),(1611,8707894651363075236021),(1612,9445746396616225063119),(1613,15237433991081509568534),(1614,18790662161),(1615,1616862088905768998),(1616,8191322758109539254407),(1617,77380661308244735987212496),(1618,14765719699),(1619,1153061708178972880),(1620,9445804952206936891567),(1621,127008962543780),(1622,1153060608667254995),(1623,188023401275411),(1624,1396185709312139317),(1625,999919528296767623),(1626,2695489),(1627,1711436585126035509),(1628,1387177408264028196),(1629,4685968444013859700798),(1630,7563957791726800871560),(1631,17114833071),(1632,1153051260871901359),(1633,69521425955105635693084806),(1634,999919528296767638),(1635,8523224525001905701000),(1636,1148518522240155798),(1637,1139536614907412668),(1638,140204712960220),(1639,1333088032106094600),(1640,139103322169540),(1641,8523224525002509721750),(1642,810740302977540228),(1643,999917328870719511),(1644,175930249560117),(1645,1612349146651181143),(1646,77077654891907956163715217),(1647,1040432680737775752),(1648,1612349146651205719),(1649,887308094182588581),(1650,71335072983966311997833381),(1651,9335174023513095176360),(1652,886453927976544622506294968326),(1653,99516138307731),(1654,633902378470239620021729198242),(1655,1860038328989499447),(1656,633901773896631326170330546338),(1657,115465033918153988346667030),(1658,1153060607593193645),(1659,136351858475049),(1660,3800484194429417340950),(1661,1540282755446358035),(1662,563017030140936221),(1663,1400689311288770615),(1664,77077802650529023699435670),(1665,1540287703248683030),(1666,14093884498193632993367),(1667,131406002446470),(1668,8523413693230698774662),(1669,31133566489222998084861974),(1670,1396163716931960851),(1671,1026941675414061188),(1672,9408965504507206680751),(1673,1148557009912447198),(1674,1720444884026613847),(1675,314468810017979606455237853228),(1676,15235514564),(1677,193520556818509),(1678,262472608100405039658971807788),(1679,139104932520105),(1680,123323420585954960468557902),(1681,30829305680793252013326340),(1682,1571814550109012044),(1683,32038674249289996760563716),(1684,1071983720276615337),(1685,8412679160296561352741),(1686,1134986279256858705),(1687,76775497444674020832575662),(1688,6247229764068414440926157362839558),(1689,1008926177124515936),(1690,32039854985043494433767428),(1691,14906410421716219519017),(1692,828759099802173573),(1693,1153060608667254963),(1694,1067474069577007261),(1695,71939720383737310022566057),(1696,14610298741271156154444),(1697,631424986680973997978596769954),(1698,1396163717401862197),(1699,117661570228361),(1700,130857387704455),(1701,262470492037476331143924473900),(1702,9187514498681939878094),(1703,1612349146651090995),(1704,1860038328989442086),(1705,8707894651362471149736),(1706,129207985668264),(1707,12617996332616565317651),(1708,9187550535176814731360),(1709,1315079681447624741),(1710,4685909891719534927894),(1711,9445746397715199426717),(1712,1842030525804879918),(1713,103374594950228149008785430),(1714,15237582618667923464254),(1715,141303956201568)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733144,get4 s2733144 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733144 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23e61978b77106d 0x18ec43285b50005 0xa7c12782cd0b8e 0x215a47fc5cd101a) (w 0x21942da8bef884a 0xa3c2e385c30c76 0x23fc28d8d550b9a 0x93c2a685490a9e)) (q (w 0x9bc138898091ff 0xa2c02f81d304e3 0x1b8c2aa8935131a 0x5ac1a989df0dc2) (w 0x222443885d30602 0x93c29f86351aaa 0x208c40683b510f6 0x20dc16385c703a7))) (q (q (w 0x23fe10285cd11fe 0x2df406489fd0db5 0x3dc06784f106be 0x250433c88f70a1e) (w 0x1a6c34c86a1114e 0x21c4280816b03b2 0xb1c4118d5500d6 0xed443d824f0a7e)) (q (w 0xcbc640453f901a 0x219429f8837033e 0x17142ce84030832 0x21ec12785490a96) (w 0x7ec134880d076a 0x12e4607453f8402 0x35ae23088569ad3 0x1ac1da887b1ad2)))) (q (q (q (w 0xc9c49d88a29adb 0x12e41ba8837121a 0x18d44448d6b0b6a 0x152c6b684030b3a) (w 0xed443d824f0a92 0x81447f880d0a7e 0x9a42a4854b1ab2 0x23fe10081fb040a)) (q (w 0x1aa2486c3050d09 0x23fc442493b8ae6 0x356606982c291ff 0x152c20c86330b39) (w 0xdd454e4d6d8a92 0x12c42018930953b 0x188430f859d064e 0x35b443288850c5e))) (q (q (w 0x81413488ff111a 0x8042a5854f03f6 0x29ba0fdc24f0a92 0xc9c63142058686) (w 0x23fe03581d884d3 0x2a72498c8ab1a05 0x146a537c8ab1282 0x7ec2a6854903b6)) (q (w 0x8044c481c6953b 0x7ec44281db076a 0x93c4898a2a9adb 0x35b40d98837032e) (w 0x77c14c893d04d6 0x76e44281fb03b6 0x244e5688b350ead 0x264a515c28906a5))))) (q (q (q (q (w 0x2cd644281fb03be 0x21ec12787c31225 0x208c0fd8197076a 0x215c54e887103b6) (w 0x29bc34c41db966a 0x35ac03584b903ae 0x21940cb824f0b9a 0x21ec317888d0c76)) (q (w 0x203444283b503f6 0xb1c0e947c383b6 0x2214317888d0f86 0x7ec10081db0382) (w 0x188444641d3876a 0x17242e382b30a7e 0x76c0e0854b0a9e 0x22141da81fb0402))) (q (q (w 0x152428d41d383a6 0x74c2cf41db8a9a 0x35120fdc5490a96 0x1e2430a420192a6) (w 0x3741978c4d1196 0x18d40fd42b38972 0x14fe31781fa876b 0x33a43e1c64b0d29)) (q (w 0x250406e80d71227 0xebc02d806100d6 0x14041ba8d690e66 0x12e443d840309e2) (w 0x219442b8c210b42 0x15242a584651326 0x254e44681d30a9a 0x25ea54ec53f0b9a)))) (q (q (q (w 0x168425c806b0806 0x11944c9886510ae 0x22340e985490a96 0x242428c880d06ba) (w 0x15342a48a9d10e2 0xa2a484c5cd0a7e 0x9ac20184f1120a 0x215c2e185a10972)) (q (w 0x11944c9843310ca 0x22340e9854b0a9e 0x14641da88890602 0x76c0b185490a9a) (w 0x2424411895310e2 0x2612432c53f0b9a 0x31346ae88cb0a4a 0x37419782b30972))) (q (q (w 0x20dc4068003120b 0x174c43282c70596 0x308443d83b51112 0x14fc446854d0a96) (w 0x2b6c54d8d049213 0x22cc46a8b9906a6 0x1ccc24086e9114e 0x22ec4cb873f0e6a)) (q (w 0x21ec2e984b909e2 0x100c446854d1842 0x152c0e9853f0b42 0x242441183010a92) (w 0x254e1da88890a0e 0x20dc54eca870e31 0x154c2408a9a966b 0x14342778353172e)))))) (q (q (q (q (q (w 0x23dc37087850a4e 0x196c19589410e8e 0x1af436186c5126a 0x12c41b6828b03c2) (w 0x20343f8845902d6 0x9ac59a82c901de 0x254c42b84250b86 0x140448488230602)) (q (w 0x21942e2854f0a0e 0x308443d88890ba6 0x1684201888d0a9a 0x74c0fd853f076a) (w 0x2fba0e9c5490a96 0xa3c41b85c3120a 0x174c432854f058e 0x308443d83b51112))) (q (q (w 0x153429f888d0a96 0x13be0e9887103b6 0x20dc47c826d03c1 0x208c6aa83010592) (w 0x21c40ed816309de 0x17141da888903a6 0x14fc44681fb10ca 0x336a0e9c1fb1ace)) (q (w 0x24943a888950b5e 0x76e25c8d050f1a 0x7ee2858a3d0731 0x1e221dac6eb06a5) (w 0x13be19288c91196 0x1526197853f81ba 0xa2a2a5c75119b5 0xcbc5fd454d82d6)))) (q (q (q (w 0x1bae4b581d88a9f 0x12c1c7478986a6 0x208e0648a4c901b 0x142a41bc4b916dd) (w 0x34d242bc50f1746 0x9bc14548658192 0xa9e13982a690e3 0x21ee25d85710c1d)) (q (w 0x27da444c027173d 0x12f4224488d86da 0x1d6247cc375083e 0x9540ec47598c92) (w 0x1c3c207416982d2 0xa040728530881f 0xf14279470f8852 0x143a484c4070742))) (q (q (w 0x13ca4a9c361004a 0x28f6203835f171a 0x18402d86430d65 0x74c4424b3584b6) (w 0x221603583a083a7 0x2dbe354819d13f9 0x27f2446c88d08b9 0x36c3274b8d8842)) (q (w 0xddc4fe4b9781ae 0xf401d89a89747 0x119c49549a981ba 0x6a4352869097df) (w 0x3556077838c97f7 0x359e198832b0d59 0x17e2294c5a90a51 0x120468e4d698782))))) (q (q (q (q (w 0x35ae20384f29a3b 0x35be3428d6d890e 0x27f2205c4870815 0x72c4d740e181c2) (w 0xfa46014d71869a 0x31426b9c4bf0892 0x18cc3124c5189aa 0x18962bd84d50686)) (q (w 0x17ca02cc05901ed 0x8bc0d54d758aaa 0x75a6bbc1d503b2 0x22820bbc1d502ee) (w 0x359a6bcc5410a8e 0xc146ba4d7b82d2 0x16241a28a809aeb 0x35fe2df82c29afb))) (q (q (w 0x2eaa6c0c1bd0a71 0x1a446bb4bab803e 0x36162ec83a69b07 0xb5e2ed82d70c25) (w 0x221a6c3c57b15bd 0x21c26c4cb3d0602 0x8e4045487185f6 0x8e666688268117)) (q (w 0x14da66ac03119a9 0x36362818d8b8af6 0x1761bb805d0739 0x14626c7c19f0a59) (w 0x37c5874d918b6e 0x364e08a834e961f 0x1dba103c1d3040d 0x74c4da476f83a6)))) (q (q (q (w 0x28060e98a00936b 0x2892189c1d30625 0x74c4754a2583a6 0xcee0e9833a91d7) (w 0x2bba4c5c1d31315 0x74c0074aef83a6 0x560e98014801f 0x2c1a00cc1d30031)) (q (w 0x74c5ae4b0783a6 0x2ec60e98bb096bb 0x2eb25edc1d317b5 0x74c5344bad83a6) (w 0x4e60e9813894d3 0x33b2678c1d319e1 0x74c5ff4ced83a6 0x33760e98cdc97ff))) (q (q (w 0x2e921d1c1d30745 0x74c4de4ba583a6 0x350e0e98d42937b 0x286a69fc1d31a7d) (w 0x3c3b241d383a6 0x365607582c09437 0x1cba6cbc32d0d59 0x1c826ccc00f0032)) (q (w 0x543984d9b8032 0x286a6cec00f0032 0x146a50dc019002a 0xa626cfc17d0ac2) (w 0x14826d0c15f02b6 0x1c426d1c17d0ac2 0x2bba6d2c00f0032 0xd146274da78db2))))))) (q (q (q (q (q (q (w 0x81a6d5c98b1b53 0x246c3134dad868a 0x33a248dc5bb04f6 0x1f401b4b7d96fa) (w 0x33a62d6828a806f 0x366e00780151b35 0x36be17a82fd0d59 0x17d26d8c3070f61)) (q (w 0x160c4c54ce999d2 0x36d6280850e9b67 0x2f42688c3451a21 0x2aa6d5c62b1b56) (w 0x15c07b4db78122 0x97413182069b73 0x36f608182069b77 0xc4c09481250102))) (q (q (w 0xcfc19c82069b7f 0x6400a801a9b83 0x138c6994dc3801e 0x5bc1454dc589b6) (w 0x546d24dc785fa 0x366600a8d989b4b 0x6a26e4c27919a5 0x343458781a9846a)) (q (w 0x34360da82ba846b 0x1cf254bc551152d 0x21826e5c0e501d6 0x164429d4dcd86ea) (w 0x84e109828a9b9f 0x18e46e8c41109f1 0x370450182069ba7 0x375e5a6834c9bab)))) (q (q (q (w 0x1fa254fca9f0891 0x2a7a6ecc15f19a6 0x15746c84a9f86ea 0x31fa6edcc0b1b23) (w 0x3944244ddd91aa 0x23bc5684ddf81d6 0x342429c48ef9a06 0x378619f82ba9a13)) (q (w 0x7ba471c62911c5 0xfdc10382631a8e 0xb04460877f0492 0x378e15f827f0b7e) (w 0x209252dc17d14b5 0x1e9a6f2c2c9058a 0x15fc29b4de780ce 0x81c4ec8af69bd3))) (q (q (w 0x30de61b8c4695ef 0x1dda6f5c1a30d09 0x134c6e94ded89a6 0x37c626d87769bdf) (w 0x2a7a6f9c6391815 0x289457b4a9f8962 0x37d64fe8d4095ef 0x24f26fbcbc91595)) (q (w 0xcc44514df98c52 0x9ec0bc82069bf7 0x28946fec297053a 0x38064d480f69bff) (w 0x345a701c0090329 0x294407b4e058aaa 0x162e2c5862694a3 0x2bba335c66b01ed))))) (q (q (q (q (w 0x13443bb4bd997b2 0x138c6f84e07898e 0x81c0e98de89be3 0x1d4c6a782a89c13) (w 0x340c38f871b0da6 0x382e2588da69a9f 0x344c193856f1a9d 0xcc46eb4d4f98de)) (q (w 0x38362b7853a9baf 0x30d2707c1b51bc5 0x3422708c4bf06f6 0x152c3c64e13836a) (w 0x38566e089bc8a97 0xd5a4afc95f1595 0x111c2954acb952a 0x38660cb82aa9c2f))) (q (q (w 0x386e07280eb0e41 0x280a3acc7590ab1 0x10443bb4a03867a 0x387e19f82c29c3b) (w 0x384a710c41509f9 0x13546484e1381d6 0x388e08281229923 0x20f2712c17b1b81)) (q (w 0x5740f44e27984a 0xdec69a4e2982b6 0xdb47064e2b86fe 0x86010839c9c1b) (w 0x2242716c0930165 0xfc43bb4e2f8c56 0xca41968d269c63 0x14f6541853c9a4f)))) (q (q (q (w 0x81a6cbc3291b2d 0xb0c2df827f1bd2 0x2d544484e339b82 0x383a71ac4b10972) (w 0xc4c5834e0f8592 0x138c6cc4b07968a 0xc4c3024e3789b6 0x38ee0a380aa9c73)) (q (w 0x308271ec15b1471 0x25041ca4b05960a 0x226644c81d89c7f 0x14d40cb836d13d1) (w 0x103455e4e418a6e 0x1d043518e3e957b 0x14040b5850d0e96 0x18841fd8a149c7f))) (q (q (w 0x341c5fb4a158bba 0xdb40cb8a109a0f 0x391612382c09c87 0x49a529ca53040d) (w 0x81a723c1290256 0x11c43bb4e49812a 0x393602685389c97 0x204a2c4c5890a6d)) (q (w 0x294a48fc807123e 0x3692529c2c30376 0x74c2c44e4f8ac6 0x158c2d34589840e) (w 0x1bae12c86ea9ca3 0x394e2bd857d0c8d 0x81a529cdc114a5 0x2f8c3048e558aca)))))) (q (q (q (q (q (w 0x395e30285b70bc2 0x167a72cc33d040d 0x27ba72dc5650432 0x8f42cf49ef84be) (w 0xb0c12389e49cbb 0x33b24f2c2071b82 0xc4c18d8e5f8b06 0x39761238e5c9cc3)) (q (w 0x259c1a7893914c1 0x392c3114a61865e 0x158c676833b0b02 0x1fcc48386050aca) (w 0x2d52725c62b0bba 0x85c2d34e639be2 0x146a732cd530a36 0x3832733cd53042e))) (q (q (w 0xcac54d4e0d832e 0x36b2734c6130c1e 0xdd432c4dad867a 0x17845f182068cb3) (w 0x37040a14e6b8b6e 0x39be061852a9cdb 0x2c162db85d11609 0xbcc2a888170515)) (q (w 0x13f60a484fc902f 0x2d8a3b7cdc10edd 0x36ba3c3cb870f0e 0x8b43424e718c96) (w 0x39d626d8d9c9ce7 0xb7c18e4e77942a 0x24862e88920863b 0xa2a70fc1bb1c3d)))) (q (q (q (w 0xcc5914e7982ca 0xb161628dc89647 0x1f4a316c62d1789 0x52c62847d38c72) (w 0x31460b08e3c978b 0x35325abc21116ad 0x36846ff4d4d88c2 0xa5614a8dfc9b93)) (q (w 0x26d26fec62b1cc1 0x15fc1254dff9b42 0x1600282348497 0x282a11ac16b0729) (w 0x242374395970e 0x10fc28b8c4b1417 0xa5c2dd86070b82 0x312e18c829d0956))) (q (q (w 0x246a593cb33164d 0x91c125491b82be 0x2cce54a8c2c8497 0x30ba71ec5030fcd) (w 0xb1c3148ac70686 0x38dc6d34ac784f2 0x2d7619e8b5c985f 0x39526d3c3ed0a69)) (q (w 0xc4c30286090bc2 0x250434f82349cab 0x39862dd82c2846b 0x39526f6c4c91bd9) (w 0x2afc6ea4e7b9b52 0x2f242954abf9b82 0x392c6d98cec9cfb 0x33b65f2862b0fe6))))) (q (q (q (q (w 0x1fd26d9c4d51b55 0x18ac2ee8d7d16ba 0x241e597890696bb 0x27a2597c9550ce1) (w 0x30de06e8c370b62 0x742528c06514a1 0x28145f441d197be 0x1c7c23f867b0252)) (q (w 0x2bba502c44b11ca 0x260c2c085830772 0x392e2588be98c52 0x162e27183450b15) (w 0x39fe3fa82431b19 0x2ee628185871771 0x3a060a48ded09f1 0x3a0e1a88cef0dbd))) (q (q (w 0x22bc4558a7b1c01 0x22c2700c6df0dc6 0x2fc6197857317e2 0x308a742c5bf0579) (w 0x1852672c50319ca 0x16fc2b782c3064e 0xdb406985390a76 0x22ac46a89a30896)) (q (w 0x12945ff4e878972 0x3a2631c8c510aba 0x2d72745c0eb0e45 0x2c741034b5d8faa) (w 0x362c3fd4b1d9316 0x34fa6c5c15d02c2 0x7fc2bf8cdf1a8e 0x64007835a9a7f)))) (q (q (q (w 0x16dc3024e8d802a 0x180c2b28a529d1f 0x2d5e17a8b5694a7 0x22943078b9512e5) (w 0x1cfc3c88d1b170e 0x307444849738b56 0x2e541ca4e9190d6 0x14c621485309d27)) (q (w 0x217a74acd67069d 0x201274bc873183a 0x339a74cc80f183a 0x3a6e52f855d0f5a) (w 0x332a74ec2510d09 0x3692665c55d19ca 0x24aa74fc495094e 0x1e4c4694ea18852))) (q (q (w 0x12ac3d747938bba 0xc4c2b286068f5f 0x57415f4ea38ede 0x4a23b7c76f02be) (w 0x24c0a14ea580fa 0x378a754c4d31d4f 0x6d429182c91bb2 0x34e411181949bb3)) (q (w 0x107c4b94de383d2 0x1dda755c4b90896 0x81a756c495094e 0x15bc4804eaf847e) (w 0x1ccc29d88ab11aa 0x12e41d784f106da 0x19ec4558eaa9d63 0x129c6e14eab8ce2)))))))) (q (q (q (q (q (q (q (w 0x3ad62558eb3892a 0x3ade281818313a9 0x15bc29d88c114e1 0x16ac452860f064e) (w 0x235445584b91d0e 0xd6c1ab877e94e3 0xbdc18186ac9d0f 0x249e1b089269d73)) (q (w 0xd4275dc3cb06d5 0x38344804ebd84a6 0x22ac46a88371936 0x2cfa41bc4b901ba) (w 0x36f40a04b3f8da6 0x326e1f883ef049a 0x1ed26dec4ab1c71 0x5740da81b11caa))) (q (q (w 0x7ac6a3853a9c73 0x13e46e9859b0b22 0x4c6dd87d28b23 0x10fc2be8a83175a) (w 0x17842ef85370a72 0x166e24e85b70b72 0x374c2c88e031505 0x30322c8c4f91b9e)) (q (w 0x15fc71985a501d6 0x2c1c72a831b04ba 0x303625581b51cae 0x351e41787e10f76) (w 0x13241dc8c0d1b31 0xc6c0a48def0b22 0x166c30085630c0a 0x1f147448443093a)))) (q (q (q (w 0x351c066849d1c72 0x314a2c8c0cd0886 0x5ac3bc459b8296 0x28ae51581d88ef3) (w 0xee400a801906a9 0xb02629c36906ca 0xd6421f4d47837a 0x540078bad0032)) (q (w 0x6ec72a4bad8772 0x16fc075853c9b33 0x52452b876f1bde 0x39542bf81bb03ee) (w 0x127422188390fe6 0x219c06682d30f8a 0x6d4538453d8b22 0x1dbe12e8de28b23))) (q (q (w 0x2ffc72a8e390aba 0x1f543da82cf0956 0x1fcc60687c49b9f 0x303606684431b9e) (w 0x10ea6ccc15d1b31 0x395452b85c108ce 0x20e43f987c50956 0x3342218c0d05a6)) (q (w 0x2efa29ec53d09ce 0x113c48087d907d2 0x303602782c0977f 0x373e02d83771151) (w 0x219a6e9c16b1aed 0x181a6f1c53d0c72 0x37a429b83130b1e 0x12ac5f785b90b7a))))) (q (q (q (q (w 0x110c0da87f30f8a 0x2fbe066883909ce 0x34544a283310ec5 0x1d8e20280c1083e) (w 0x34c6ef80331409 0x1fcc52b8ea30626 0x10ec2dc85c1083a 0x139c22184670882)) (q (w 0x3343e2880f0956 0x28165f788390972 0x28123b1c4b90ec5 0x14f46f18bef05a6) (w 0x28163218d828a7b 0x373a02cc0db00b1 0x14f44124bef81b6 0x112c11d88a48a7b))) (q (q (w 0x11f2452cbbf1202 0x2efe25585df084e 0x39545ff81b10edd 0x33ca3b7c6391d12) (w 0x38747404d1581ba 0x181425685df1b07 0x21cc0b5828b05e6 0x18e43b7880f1996)) (q (w 0x26e43c88d1510ce 0x1b2c36886d3126a 0x1fcc3e284ab192a 0x1dbe06e826d019a) (w 0x2092665c19d163d 0x14f414f82cf0ede 0x1ed42c887ba8a7b 0x26fe25c89be8edf)))) (q (q (q (w 0x11fc25587bb0ede 0xdac0048a848edf 0x15740908d1907da 0x2a1612e8de90ac6) (w 0x39545ff8b070afe 0x317c71c87d50f6a 0x33460e876f0c6a 0xd7454b476f8a7a)) (q (w 0x13fc68c860106da 0x2f8c54bce6b0a76 0x3a5c6cc81f70afe 0x3a6c03584ab1caa) (w 0xb3474c87bb0fc2 0x297c52e863508ca 0x378e3b780cd0a7a 0x23dc484876309e1))) (q (q (w 0x1d8e25c8b8713e6 0x35dc14481651d29 0x2e1c3b186e70d42 0x190c348864b0972) (w 0x229406d80cf0192 0x6ec6de87b100d6 0x23545388b0502ba 0x33c06685231156)) (q (w 0x1e3c5ad42898972 0x26e43b085d9045a 0x113c3218b891caa 0x101440587cd0f62) (w 0x17ac03583971b9e 0x12e406480cf019a 0x13c468d80f708fe 0x2d6e25c852309da)))))) (q (q (q (q (q (w 0x380e6cc8c691c65 0x38763e687b10f2a 0x1f943de8e030f41 0x380c3e18dd29c07) (w 0x3d42918bcb1c3a 0x11fc20180d301b6 0x1ccc27684f116b6 0x3a6c14486710d32)) (q (w 0x12e452e8635059a 0x33c066853d1bc6 0x294a144c76f0192 0x6ec15882b50626) (w 0x297446a8a71160a 0x1dbe25c853d0c6a 0x325462686cd129d 0x2292366c4b9065e))) (q (q (w 0x2a123e1c8ab11aa 0x15fc5ff8b070362 0x229631a84ab1caa 0x1eec3f0894f859a) (w 0x1b3452f846514ba 0x37414f80cd0a7a 0xd7450442898512 0x1bdc29d8d1906da)) (q (w 0x1dbc0dd857f17c6 0x229472a87fd059a 0x307440d87d10956 0xa2429e863514ba) (w 0x1f0e3e18a668edf 0x22961a7832b17bd 0x65c37386a1132a 0x22ac46a8a710ec6)))) (q (q (q (w 0x22941a94a5380d6 0x294e52986df114b 0x13b46b38bdf125d 0x294c08a830305ee) (w 0x1ac3e180db162a 0x208440a8c5f0ffa 0x31c29186350972 0x206c3b787b30196)) (q (w 0x456144853d183a 0x346c58684051711 0x373c39984f109da 0x32c08a80dd106e) (w 0x20842f5876f0f66 0x14f460e881b0972 0x35f46de41158512 0x37f425642898bba))) (q (q (w 0x1f1431582888a7b 0x33408a87f31122 0xd40178cc68edf 0x384c07587231a32) (w 0x24be1648dd901ca 0x28ae37486a31455 0x15fc6f48a9710ed 0x39546cc8e9b03ee)) (q (w 0x24bc4098a3300d6 0x1f2425585eb0886 0x4543b787fb019a 0x24bc4a78a5c925f) (w 0x33408a87fb0f92 0x138c689492f8ede 0x3aca529c587129f 0x1fd46c58cf10512))))) (q (q (q (q (w 0x17740668d7d14a6 0x1dbc08a892f0c52 0x24be2538a1a8edf 0x1b6467884db09c6) (w 0x1f4431587f518ae 0x1dbc08a88290bba 0x24be24a892e822b 0x112a529ccad087d)) (q (w 0x2a5e25e8a85883e 0x36fa582c4211aad 0x2c345c24b07828e 0x2b25adcd1b09e2) (w 0xfc400a4b85811a 0x21043ba4b898796 0x25364a687749083 0x15325eac6af17a9))) (q (q (w 0x64414d48fd91fa 0x1254213843897ff 0x10742d78932995b 0x81c19e8c649267) (w 0x37c46d58da91d5a 0x331e3f9834917ca 0xee46abc4270b85 0x170a6bec15f02c2)) (q (w 0x54103835905c2 0x14141dc8019001e 0x31bc3fa8c6509b6 0x2fa26d5ccbf0bba) (w 0x33c46be83b309c6 0x33343c986051b56 0x2fa665f83490bba 0x3aca4a7c581129d)))) (q (q (q (w 0x2fa44a784ab019a 0x17741a28cf09b57 0x36fe2d989a2868b 0x1d0432d88ab0a9a) (w 0x34c67c4de38e96 0x380e15d82bd032e 0x9b471f8aa30a99 0x34ec40b86049547)) (q (w 0x205e1618e6104d6 0x387656880c3141d 0x12ac72a833f102d 0x22a406680d30f92) (w 0xdd43fd850102d6 0x38e60358e1d032e 0x20f413680dd1a15 0x20c44f588769c7f))) (q (q (w 0x395e21b851893d7 0x35146e383291045 0x1c7c03086d30cb6 0x374136844f1152) (w 0x28341cf482386ea 0x376c2ef8c52941b 0x177c6054ddb9816 0x309c2be843718a6)) (q (w 0x3a2652f855d1862 0x27a415585af1cf9 0x386670c853893d3 0x353a73ec0670f55) (w 0x195c4f484b10b66 0x2ffa32bc375033e 0x90c4c581bf0012 0x9ac6ab8da497ff))))))) (q (q (q (q (q (q (w 0xc9c2bc82a907be 0x2c543698a810ece 0x33e438f856f046e 0x17746e7844f186a) (w 0x148c282837501ba 0x382a67cc8070a02 0x8fc48f4d4f8f9a 0x2ad474f898b142a)) (q (w 0x353c67c8507199a 0x177432b87cd0f62 0x3745938be50692 0x234c505843e847f) (w 0x2ecc1fa8e9f1506 0x1fd42df85bd17fe 0x110c4048bb70fce 0x39da32bc29f17ca))) (q (q (w 0x31b2469cc6f0fea 0x392c1358bb7084e 0xc9c67782a90962 0x3dc33888af11a6) (w 0xd242ee865700d6 0x148232bc0dd17ca 0x2ad41468293086e 0x234e2ee8ccd0aba)) (q (w 0x247e0b087e70fd1 0x234c61246578cae 0x234c11f865691a7 0x2b1c3ea8c2e847f) (w 0x234e5f285dd0a46 0x247c09c8b5d1065 0x8fe1a4823f11a6 0x234e61b85b313d1)))) (q (q (q (w 0x154421f835d0ee5 0x2acc60347738b72 0x21042a685b90b62 0x247e0b588a7093a) (w 0xbcc61d87730c09 0x1dce453849d123e 0x315a48fc3fb0b45 0x24d43b944c7898e)) (q (w 0x27a60cf8ad08ee7 0x2c72505c4e31b51 0x33d43168d7d1cbe 0x18b61a485dd093a) (w 0x16c413981cb0f6d 0xaa425f84bd0696 0x229c4578cef0dce 0x299433986710cf2))) (q (q (w 0xcbc06e806b01ee 0x5b41b0850e9567 0x113c5548ad0958f 0x2aa61ba88ab1282) (w 0x2d7624a84a71a65 0x296c6dd8cc1040d 0x296e2ae85b70bc2 0x24fc46785631759)) (q (w 0x301e1c8840097ff 0x67c469c0dd11a5 0x67c1ba88d2985f 0x31b620f8d34986f) (w 0x17f614b85fd0b85 0x246467385b7192d 0x24662ae8c0b14ba 0x10441ae8a9f09e9))))) (q (q (q (q (w 0x31cc5ff8c09083a 0x326227ac465093a 0x12745ff8a9f8822 0x31ce1dc835897ff) (w 0x22bc455836d1ac5 0x3dc0cb86710a76 0x2c7264bc0dd14ca 0x99c0f74c9999ea)) (q (w 0x31945058e589983 0x353e2718e7499f3 0x373e27684071a81 0x382e0fb825f0055) (w 0x2c7469b822d1d71 0x11fc24186d719ea 0x13c42768d1b080a 0x392e75c8d36963b))) (q (q (w 0x3966203848909e5 0xcb472fc25106a1 0x1b5c725ce4b1ceb 0x2c7425b84b31cb2) (w 0x39de44587fb0f92 0x762667c069199d 0x18c28983a116b2 0xd7c02e864b02da)) (q (w 0x2d543da43a18dae 0x1f2427185138f92 0x2c525aac4ab1d66 0x2c5475c4b5980b2) (w 0x397e1988e5e9d2f 0xae05882250055 0x81a058c3751411 0x24c0a04e9984be)))) (q (q (q (w 0x1de42dc8b929d37 0x4a23bcc8a71082 0x12420e6cb41039a 0x55c27848419a4a) (w 0x382a0abc8d51156 0x10142784b938122 0x12ac18c88469a4b 0x382e5cb8768908f)) (q (w 0xf843c689251345 0x9541a94ea3972a 0x1f41b54eb38606 0x183c11d85769d7f) (w 0x1bb631f86ec8c1f 0xdd42d78b7d089d 0x21ec5114ec1912a 0x3b042d5841f0d26))) (q (q (w 0x2e1c4a088ab112a 0x37c0704ec191aa 0x3b0e01d89fc81c3 0x3b162a18ce110f1) (w 0x2b4435d82371561 0x169a35dcec519c2 0x8c1b14ab1849e 0x3862011c39f0732)) (q (w 0x193a223c36d088e 0x113a70cc0cf0192 0x39646a084f1072e 0x7c06389fd1d8b) (w 0x39ee3158e7a9d8f 0xf47638421163d 0x3dc225844f003e 0x3b1e067864a807b)))))) (q (q (q (q (q (w 0x286a745c0e51d15 0x1f3c2d24ec9892a 0xf3c1e585188f9f 0x19c42a1803c879f) (w 0x20dc1598b3b1192 0xf606e84b9065e 0x211a765cb1517bd 0x52c27c4847828e)) (q (w 0x9a62b7826889f3 0xb0a51bc427146d 0x2c5c6814ecd81d6 0x192c07089029d9f) (w 0x240e1948d970d52 0x231a768c60d19c1 0xdfc22748c780c2 0x108467d4ed381b6))) (q (q (w 0xdd4657891299f7 0x160472d831c9227 0x273c152852c863b 0x2c5434a452d9282) (w 0x14d454985369cb7 0x3b560de8ecc9527 0x3b5e10181ff1931 0x224432d85dd1545)) (q (w 0x20944f486590eae 0x219c439880f10fa 0x21f432c8e2e93d3 0x398a551c867101e) (w 0x30dc3fe4e2f8692 0x30dc4024e63903e 0x36ac4f44ed990c2 0x204c5f8882293d3)))) (q (q (q (w 0x202440588070c2e 0x27aa411c26d0886 0xa7c0cf86591c7e 0x27ae06e86cc8cb3) (w 0x3b6441186591102 0x1962411c9e90cb3 0x398c4118aa30c52 0x22ac4a089128cb3)) (q (w 0x16c03087331047 0x27a61ba897f09e2 0x19646d58e2f1071 0x36ae32486b09547) (w 0xcac1988e3f84b6 0x14341a7835302de 0x1804302855105e6 0x169c2c28e4e9cc7))) (q (q (w 0x31a4103825f0242 0x398c2f085df0f9a 0x1ccc3a084ed08fe 0x103476087950dbe) (w 0x14044f48403080e 0x202c40386171026 0x31a6221880f1012 0xf1c38f86a302d1)) (q (w 0x36bc20f8de31346 0x1014203875b1446 0x66c4bf89fd0c96 0x12e406480cf0342) (w 0x20c441a883d1c3a 0x30fa1e3c06b06ea 0x1d041a7835116ae 0x66c0b58d650dbe))))) (q (q (q (q (w 0xdd44bf84071c3a 0x31b453f475b80d6 0x1d6c193881708fe 0x101c0698e390f0e) (w 0xdd44bf88a9080a 0x33c064816b0a02 0x38740d081970bd6 0x34c506475b80d6)) (q (w 0xcfc5118817080e 0x222c5aa8e5513fa 0x12dc25985130ff6 0x6843ad84b10972) (w 0x387406480cf032e 0xdd4280816b019a 0x3984302451380d6 0x4ec038811b0372))) (q (q (w 0x97c4f78ad90bee 0x51c72a833f0122 0x3343de875b8956 0x100c20680d30f42) (w 0x21dc25c897f1152 0x1ac1e385130fca 0x1de21e3c5eb06ea 0x36bc6e9869b126a)) (q (w 0x36c116864b0d2a 0x1efc3e184ab1caa 0x1ac06680c9019e 0x1fa443688810972) (w 0xf1e63483c710f2 0x229c45589331a05 0x34c07b86730ce2 0x1f8472a833f102e)))) (q (q (q (w 0x38740cb816b0a02 0x1ac06687bb0956 0x218442f8805105e 0xf1e32c8aa3078e) (w 0x65c06989491255 0x33470e88a90f8a 0x2244169806b0972 0x21cc40784671072)) (q (w 0xdd422186350c56 0x21f2289c3c70cb2 0x144e1e385130c6a 0xf1c289863510cd) (w 0x2fa44a78ec8878f 0x270a289c6350692 0x2e5c1d3841f0906 0x1d6c3d986958196))) (q (q (w 0x101c20680d30f2e 0x25fc4548403080a 0x18d428988290972 0x1ac3e88821104a) (w 0x206c3eb88150ffa 0x31c21e3c659078e 0x5ac3b9825900d2 0x144e31c88730f4e)) (q (w 0x196631c8743101d 0x13d6035863909e9 0x3954127856f1555 0x1f140cb81d919c2) (w 0x3874289869b0e9e 0x20e40b58773019a 0x30dc27a87f310e6 0x127431c865900d6))))))))) (q (q (q (q (q (q (q (q (w 0x307443e4513878e 0x1ff2289c3c70a26 0x144c412881f09ea 0xc9c4b243c7878e) (w 0x22a227ace031552 0x1014289c4070d2a 0x30bc41c8e3512fe 0x220c40787c500d6)) (q (w 0xf1c593837510ce 0x1d6e11f88128cb3 0x2ab23b9c0dd1ab9 0x13d41798733107e) (w 0x1ffc16382791552 0x201c3ad84b90ee6 0x2b4227ac375100a 0x34c0cb80f71802))) (q (q (w 0x32646e0889f0576 0x17f23bcc27919ea 0x172c13c87790862 0x20f43fd8431858e) (w 0xdd4617806b047e 0x20d434a87b48bfb 0x101c20288a9185e 0x1ac1ba84b912fe)) (q (w 0x1e1e1638dfe8ef3 0x12e445480d30ef2 0x2c9c1ba85050bfa 0x20ba2fec06b078e) (w 0x14142fe87e10862 0x13d41ba8c2f00d6 0x26d2218c3c70cb2 0x21dc25c88a901a6)))) (q (q (q (w 0x1f9441882c70272 0x1ac617843110be 0xdd41e3865909ea 0x211c34a87c48863) (w 0x1014203840d0f4e 0x12e403588a912fe 0x219c441880f1122 0xdd41e386350c56)) (q (w 0x235467944318862 0x3dc4408671189a 0x13d643e80dd0cae 0x32c4da80d30f85) (w 0x195e2028b508bfb 0x4e444084b90bf9 0x1fa427a8833058e 0x1ac59387bf10c2))) (q (q (w 0x10c41e3880910fa 0x4e6218887d0c6a 0x304211fc60b047d 0x12e406e8905189a) (w 0x13d619586848863 0x1a8c6b28b151af5 0x22a406d87010dee 0x27922fec06b06ea)) (q (w 0x34c2fe89f70806 0x33d476b88831152 0x2c9c3e282790fe6 0xdd40358ced1122) (w 0x250476883508bfb 0x196638086f70dd2 0xe9c75c8b9712b5 0x2c41af83610dae))))) (q (q (q (q (w 0x166c3d382590cb2 0x17f425884bf097a 0x30dc41c8ced1122 0x127464c822d00d6) (w 0x1f143f988830272 0x203c43983c7164e 0x11945ff43c790fa 0x4e431c8139078e)) (q (w 0x1a444c84f08273 0x17f608a8138878f 0x23541a789211215 0xcbc39f87330dd2) (w 0x2d441cb81688cb3 0x22ac46a898d1346 0x1b8c3748973080a 0x2c342788d1b0dbe))) (q (q (w 0x32641168659163a 0x25141d046598972 0x23544bc80df1c96 0x2cec37486a3114e) (w 0x1cfc39a87330e6e 0x11fc75684ed07be 0x220c2f5832f0cb2 0x12e459387c50fe6)) (q (w 0xe8675580f681bf 0x5a475c8d671391 0x1ba43518e5f162a 0x326423f84ed0e7e) (w 0xe8406980db1c3e 0x37c41c827900d6 0x148c66388910972 0x203c43987f31106)))) (q (q (q (w 0x4e42fe8b270f8a 0x10341e340df90ce 0x17645a843c784b2 0x9bc0f045fd872a) (w 0x9be12a8bdf1ace 0x4e432cc2870229 0x1e9c5bd83c68ef3 0x12ac18c81cd028e)) (q (w 0x17f20e6c4b9101e 0x17f637488d51cbe 0x1cfc399835f06de 0x12e4278897b12fe) (w 0x1cfc2fe87328f43 0x397c75c834e8bfb 0x2c3412886568fcb 0x7640b48e5909e2))) (q (q (w 0x1b9c46a898d11ee 0x1f9232bc6df0dc6 0x17f458686d71ace 0x12e43d08405080e) (w 0x5b43b145fd9d66 0x1b9c32b88ab11aa 0x17f403584b90dbe 0x1ac1d080d70bfb)) (q (w 0x4e429181cd0f8a 0x224440788731106 0x37c3158779104a 0x1ac1d040df90ce) (w 0x20d42fe87b4839b 0x1ac06b80dd1062 0x45446c8523039a 0xf43ff41cd8c6a)))))) (q (q (q (q (q (w 0x236459381cd050e 0xf631a8139022a 0x15f42bf8b5d1931 0x20bc035832f192e) (w 0x236401e87e1100a 0x37c31a8139022a 0x1ac1938c96807b 0x3a44417857b0fea)) (q (w 0x18d408a88d9100a 0x1b9c39f8e76839b 0x37407b86790cf6 0x8fc3ad883d00d6) (w 0x2c9c46c803d039a 0x4e406f8635022a 0x204c19787fe807b 0x73660e803c81bf))) (q (q (w 0x12c41a9859b15a5 0x7433c87c30dce 0x387c0698ddf01ee 0x8fe035852304f2) (w 0x21cc11f8ab31071 0x1fcc64c822d101e 0x4546638891093a 0x181473582d0847f)) (q (w 0x33d411f82f3155a 0x7343f98139022a 0xf431c803d093a 0xd3c6228d968273) (w 0x1a0c33786e10f06 0xb4645988a0847f 0x11521d0c8a11041 0x18422cdc42508be)))) (q (q (q (w 0x2b142d145fd9272 0x19be2be8ade8caf 0x1a0e41a8d5510a9 0x1a0a3adc8d71141) (w 0x2e42341c855099e 0x3bc3f847638956 0x18d474447798962 0x15045f588b88f43)) (q (w 0x118452f45478a8e 0x1de42a388870fcb 0x250c5b145479106 0x1de62a1816b11ba) (w 0x2154341854710c5 0x6645b74683906a 0x1fd62a888a08fd3 0x2a0a40bc63b10d1))) (q (q (w 0xafc2be8453152a 0xaaa41fc5370a72 0x32406787e915e6 0x68c4af484784da) (w 0x1440df4335866a 0xd1a44cc5370a6a 0x5842e143478492 0x144161489f82be)) (q (w 0x283c11781d891af 0x168a490c16b00d6 0x8846a9493387ee 0x541c749438a36) (w 0x1ac5eb494987da 0x28da4b9ce5912bf 0xe0c29a49e5892e 0x3a41aa49f78b0e))))) (q (q (q (q (w 0x7c07b4a3781e2 0x6941bf88d2803f 0x9541828788952b 0xc1417c8d168f13) (w 0x2c4400f864e9547 0x1b7c37188af14f6 0x3dc05084f09553 0x37467786710e66)) (q (w 0x7c76180f69557 0x1b4c33d8b11055a 0x12dc1d3840b0e7e 0x94c35486af1556) (w 0xd3c1a8830505f2 0x34d2555c0dd1886 0x7c07b840b0076 0x23dc58882ad096e))) (q (q (w 0x1b9c4578cef14f6 0x310c55586df0dc6 0x2dd4354403b81ba 0x1446c6440b988a) (w 0xc2473c4aab9b0e 0x62c55d89d4955b 0x42608483229567 0xe9a171c2e30645)) (q (w 0xd6422a43238902 0x122c4e44ac586ae 0x2c76206897e95a7 0x22ac4e78afb089d) (w 0x340c23686ba95f7 0x229c45589410702 0x2834339867107c6 0x140429188a901ee)))) (q (q (q (w 0xb1c2e6446d86ea 0x3dc0698dfe96ab 0x2d761318dc096af 0x12fc47d4b639a72) (w 0xea41e58d2e96df 0x2f5e2b685a096f7 0x308a5f4c0031005 0x4c6844bff8aba)) (q (w 0x1c92600c16102ba 0x1a7426047258792 0x1a762f18d7c8983 0x30460b0815b0a35) (w 0x31a62ee862b1569 0x5840ad855d0a3d 0x31c62b884c098db 0x50c1fc83ff1a01))) (q (q (w 0x1bfe37f875487ff 0xe3a1e1c4b10785 0xa6c3e84cc787da 0xecc1d6869c99db) (w 0x33ce1938cd88d3b 0x8d635e82350d85 0xe325fccbf90551 0x36843e84cf5899a)) (q (w 0xbcc1808cec9a03 0x13da0afc15b02be 0x34be2628ced8926 0x248a69ac0ef1991) (w 0x3bc55f4923893e 0x31de1368c769af7 0x121c24084b70d09 0x18c63188c909afb))))))) (q (q (q (q (q (q (w 0x2a62602c4651809 0x147e69e851f043e 0x16bc22280dd13d1 0x6e066801a888b) (w 0x113254cc4c51909 0x222407b4c918b56 0x34f62f18d569113 0xd426d0c9190399)) (q (w 0xbe41828bdf1b2e 0x3dc33c86e71a6e 0x204c41e806b01ba 0x2fe26e9c93d11b2) (w 0xa5c5ef8d9704d6 0x34dc17982f9060a 0x37407b86790dce 0x387e06486429bc7))) (q (q (w 0x2c3e5878d45163d 0x33a271acc371079 0x29f42a64ce99166 0x33a253ec9351166) (w 0x16a42fa4ce9926a 0x8c41948d7c9c73 0xd4c1a784f309e2 0x311c46389129afb)) (q (w 0x1d24455894113e6 0x244e1ba85010e82 0xafa727c2cb0b99 0x250435d4e639d16) (w 0x101420386710966 0x148c50680f71152 0x33043d54e7986ea 0x65c73c805500ce)))) (q (q (q (w 0x20a416580dd11a6 0xdd443b846510d6 0x208a73cc46110ba 0x3852411c06100b6) (w 0x20f4744c7fb1d16 0x330273cce791d23 0x14444c74eab8596 0x1cfc6be84f30aaa)) (q (w 0x19e433d88a70dce 0x222c51980f70ce6 0xbcc06e886b1122 0x2da456d825a8a23) (w 0x19c445388b3115e 0x256c35c80f70ce6 0x101c5198c43074e 0x22444458511080a))) (q (q (w 0x144617980dd10d6 0x13fc15581971a11 0x22bc0e485110b62 0xb2c2e480f70ce2) (w 0x144642e80dd1122 0x265a35cc06d1295 0x365c2d6807b1a82 0x1ee24582ad0556)) (q (w 0x1b444dc88f71d89 0x8fc07f811700f6 0x19f416a87c90916 0x192c0cb81d314d2) (w 0x1840f78cdf13fa 0x10a4288805500b6 0x310c35c8723016e 0x222c3fd8a3304ce))))) (q (q (q (q (w 0xbcc3d5885d01ba 0x21ac44882cb0b92 0x5e40bf81630522 0x1184232818110ee) (w 0x3aaa03dc8911c9e 0x2474391806d036e 0xb2c0bf87ab00f6 0x90414a407b9122)) (q (w 0x2adc0f782cb052e 0xa5439185bf0362 0x2de165891d052e 0x19ec373873f1af9) (w 0x95c07b8a330cf2 0x19c05b82f312b6 0x3a4406e807b081a 0x217473c88810b92))) (q (q (w 0x393c232846110d6 0xb2c0c0817f02f2 0x1ee44888291116 0x256c12a8d7d1465) (w 0x1b9c17988911116 0x3dc33d873f0cf2 0x1b5c69b40b781ba 0x10142038a331886)) (q (w 0x3dc33c86e7016e 0x21ac42e806b01ba 0x17342e4846508c2 0x2de17988911116) (w 0x101420386d71bc5 0x3744458c4300d6 0x204c14980b681ff 0x19dc6e080fa816f)))) (q (q (q (w 0x87c0b187fb01ee 0x204c03582910526 0xa4c3fd89b501a6 0x23fa05bc0b7107a) (w 0x272a07dc6e3131a 0x12dc36b423f8ba2 0x2c8469b89731886 0x1cfc73b8893060e)) (q (w 0x3dc33c867b0dce 0xb1c2e2883d01ba 0x906088806b1116 0x25cc621836f0dad) (w 0x3fc06e8de3141a 0x172413c8a33107a 0x21ac4458241052e 0x1ac230885d08ca))) (q (q (w 0xdbc45440ff9026 0x35b436b4241896e 0x19ec621873f0482 0x224c07b8dd30527) (w 0x171441e8b2701ba 0x1194435888b058e 0x3da16ac46110ba 0x20f406e8de30526)) (q (w 0xa5c52e82791126 0x222c07f87c905aa 0x118442e846510d6 0x19ba07fc81300d6) (w 0x322439142938706 0x2f0c6298b0309be 0x171c2e185fb08ea 0x10940c5843d0a2a)))))) (q (q (q (q (q (w 0x204c42e80031672 0x51c74d42d589ce 0x13b420684b10f56 0x19ec081873f09e6) (w 0x17a45e1861918a6 0x170c035847501ee 0x139c4098515086a 0xdb4617451188fe)) (q (w 0x5444080970802 0x165c2c7855f1842 0x239428c87230962 0x10742de8429084e) (w 0x204c23f8511087a 0x394c618409781ba 0x19c44558d031102 0x109c1b2806b01ee))) (q (q (w 0x25c21d8441083a 0xb5406e88130316 0x1eac04680ae812f 0xf2c5bd840d156e) (w 0xd74035836b0cd6 0x6440fb82170446 0x16f421480350e46 0x2bc4409843b0882)) (q (w 0x154c74e81d88a23 0x22cc425869f16ea 0x3dc3c486730cee 0x107447284b700d6) (w 0x144423f8b25087a 0x58c445809710ee 0x224c06e8c431026 0xa3c16a82c7107a)))) (q (q (q (w 0xb5661b8880812f 0x54204bc0970b8d 0x5460fb82170446 0x25c2f58a330b8d) (w 0x110204bc82901fe 0x1734448451188fe 0x1ec05b809701fe 0x1d0a03dc8911052)) (q (w 0x2de43580978c76 0x191a03dc89100f6 0x12a422c87f107ea 0x3dc3e480d3092e) (w 0x1ac3398425019a 0x224c1808ce881ff 0x165e06687c90956 0x204c23f816301fe))) (q (q (w 0x11fc2cb40ff9122 0x13ca2fdc1630b2f 0x32406d89fd1b9e 0x19cc39a80f7019e) (w 0x222c07f885d0bf6 0x21ac409806b08fe 0x110207fc891012e 0x65c4f845fb806a)) (q (w 0x1eac161871504b2 0x4a40a3812d0256 0x33418087c9024e 0x204c14385c1059a) (w 0x339c44985cd0876 0x63410f822100d6 0x58c07f85fb0326 0x3fe4488813050e))))) (q (q (q (q (w 0x165c19386e119b1 0x14645198d191d0a 0x20f474581510b8a 0x58c6138881186e) (w 0x4ae111846110ba 0x1c043d586e90e29 0x394a33ec0b1028e 0x220435ccc21020a)) (q (w 0x28cc43583010cfa 0x54233ec0cd0f92 0x4a4093867d0d72 0xd7421b851506ca) (w 0x63410f82210256 0x217404b886b050e 0x204c06687c908c2 0x145637587148257))) (q (q (w 0x51c04984130159 0x157c00785150f56 0x10fc68c84270a32 0x1eaa056c36900d6) (w 0x1b84007871515ba 0x2b42cb84970952 0x3343e485eb0602 0x224c2558ce6815b)) (q (w 0x4ac0168031015a 0x3343e48097050e 0x3a056c81302c6 0x4ae24b84a915ba) (w 0xc0428a87ab1512 0x64c449821f005a 0x2b4578803d031e 0xa1c0b180cd0f92)))) (q (q (q (w 0x1ac230885d012e 0x28ec07b403d9026 0x1462056c0dd133a 0xf407f418f8abe) (w 0xc040f0403d9122 0x64e12b8d9681ff 0x1fec7318e250575 0x165e62f883c8a2b)) (q (w 0x273c47b87710d8d 0x267435e86c51282 0x68c32589fd1b5e 0x9b42808d0b152a) (w 0x267233ec37501ba 0x1ae606e89cf0d7a 0x1b1e25b8405075d 0x224c02d83010159))) (q (q (w 0x167c3b0855d0c86 0x3da321c56f0af2 0x16c0d286eb965e 0x190c6d786b8834b) (w 0x1b1c445867d10ee 0x3740d2864b06ea 0x8cc297464384da 0x1b3c5fc85af0ea6)) (q (w 0x68c458832d055e 0xdd432182af81ba 0x348c4aa452f84da 0x2674196805b0d7a) (w 0x224c18080ff015a 0x3742978881022a 0x274443581e310ba 0x32406787430b92)))))))) (q (q (q (q (q (q (q (w 0xa1c0b1859704da 0x165e470852f8392 0x1dc42bc8e0b08d9 0x7246708823019e) (w 0x19f2321c5011282 0x190c06e801f0192 0x32469146439116 0x2b4155801f1352)) (q (w 0x3a2a33ec26d01ba 0xb240da8e0f1a72 0x190c440867d107a 0x22bc0e487fb10ba) (w 0x1c8a321c3011156 0x2f2a33ec0e701da 0x96c33e87f10962 0x65410486a50d66))) (q (q (w 0xd452541959116 0xca40ca86b9884a 0x190c2308b77107a 0x21dc0e4828702c6) (w 0x33641a98231049e 0x23dc3708a330602 0x1af436289350cf2 0x1ec01e85970a5e)) (q (w 0xf4432341959122 0x165e3f884df09b2 0x118421286b90cfa 0x6cc13585148c87) (w 0x194c18087230516 0x33445f87c91126 0x28c228ac1630592 0x1452323c99d0602)))) (q (q (q (w 0x58c323883d1d16 0x1f242558e468a2b 0xbcc18082ff1126 0x6d447788808ca7) (w 0x9ac2d982bb032e 0x26f406986530516 0x191c41e82c91b82 0x217428a803102f6)) (q (w 0x1fec43b81950c86 0x1ec01e852f02c6 0x16ac68141959122 0x240c1088a331142) (w 0x145606489a91a46 0xaac07b801f06a6 0x22ac33c86e10f0a 0x1b1449a865b115e))) (q (q (w 0x804196899d0d7a 0x222c069867d10ba 0x7c28a464384da 0x9b406e82ab01ee) (w 0x19e435e88ab115e 0x8c432d87850d8a 0x24d4370834f06a6 0x118421285968a2b)) (q (w 0x222c28a899c8b2f 0x14542cb885c8a2b 0x14bc0e481630c86 0x60c0be8e89107a) (w 0x224403d803d032a 0x10e426f8c528a2b 0x109433e87f1134e 0x39c2297c4ab08c2))))) (q (q (q (q (w 0x69415780c9019e 0x220406e826d06ea 0x1f24297885d022a 0x145418082ff1126) (w 0x60c0be8e89107a 0xa1c448888b032a 0x314a01ec07b007a 0x116c22c847107ea)) (q (w 0xfec22a407b884a 0x1ac56441958a6a 0x16c01f80f688b7 0x14be7268bf68a2b) (w 0x165e0358a63141d 0x190e2548497001d 0x2c22323c3831431 0x4cc05a4653884a))) (q (q (w 0x126c7104133815e 0x212e214843c8d8b 0x36aa45fcb151c95 0x96a470c25b0652) (w 0x192c35980db1b72 0xd3c11886ad0d4a 0x8c40fa46a586a6 0x252e0cb8d5891df)) (q (w 0x1b2609186c90251 0x33124aac3bd06c5 0x13646294973898a 0x26d6064864a9353) (w 0xda4f8c4970875 0x1df456f4a1986d2 0x18cc5c0477d8a06 0xea41d984ae9463)))) (q (q (q (w 0x298e25c8b8a9477 0x113a4afc95f09e1 0x3744558d51155e 0x2b265418bf6955f) (w 0x207a56dcbf313b9 0x18a44e84af1822a 0x26f440a4b25904e 0x140461a80d301ba)) (q (w 0x73408a881f0fae 0x12c42b7892f0f26 0x1f446378a81142a 0x2c9440c88270c52) (w 0x1f441a241cd903a 0xd144a7892e868b 0x7360e688270c52 0x7321a2c3431029))) (q (q (w 0xc7455a42398472 0x8e4255892f142a 0x73441386290bba 0x8e616685c8839b) (w 0x1d2218ec249040d 0x10c440f479391ee 0x285652e8826937b 0xf7c035851313cd)) (q (w 0x2464255892f0f66 0x12e441083750c6a 0x4e43fe81cd1052 0x144e4138af1104e) (w 0xb2408a89bd1029 0x20a44138a150a26 0x1f9440c41cd839a 0xe6a0e6c827039a)))))) (q (q (q (q (q (w 0x1632289c6770dfa 0x105c728492f979a 0x28560778cd2937b 0x26b2578cc6b1761) (w 0x2ce24d6c6d30ea2 0x30744134b258956 0xc720e6c1cd1036 0xb7c2d385a5044e)) (q (w 0x209e55c8c20863b 0x18443c889ad0f19 0x14fe25c853e935b 0x14d429b805113b5) (w 0x1ec05f85c293b7 0x109421d843d08ea 0x157c613407b8a06 0x32cc1c740bf98a6))) (q (q (w 0x3bc22e447596a6 0x18402d89fc965f 0x361c5558a8296a7 0xd1606e83449703) (w 0x1fb25c5c4611049 0x3bc40a8719092e 0x1184212845497e7 0x164444888497f3)) (q (w 0x137c50d488980d6 0x13745b04c2f89b2 0x183c3094b618b02 0x31be0a38d7a8c1f) (w 0x13ae25d840509d5 0x116219bc503066d 0x3a415f4cb38712 0x2e345114cc58502)))) (q (q (q (w 0x2e3625c8571112a 0x115c1b684b112fd 0x15546f54cd388b2 0x2e0c1c08b750a56) (w 0x1ccc45388b31282 0x19a266fc5010e6a 0xf44617466984b2 0x28240b94d0b884a)) (q (w 0x229c4bc868b0a1e 0x1cd439b82f90d52 0x13b44cb82150ae6 0x14042e988b911ce) (w 0x1e5c66f8640842b 0x12d40778add102a 0x740178033042a 0x208450d83df1612))) (q (q (w 0x18ec40d81cd0bd6 0xf441b6881d13a2 0x10ec23f843d06ba 0xecc6a64215884a) (w 0x1fc45fc881f042a 0x39c1ab42159a16 0x1f445fc8c890fe2 0xf4421e8369185e)) (q (w 0x32ca10ac215084a 0x286a345c42501da 0x2fe43f8838317e6 0x10ec617847f039a) (w 0x2094212821507a2 0x8ec16b890c842b 0x8ee2e986131806 0x288a16bc49708f9))))) (q (q (q (q (w 0x125c711447d95e6 0xab45888cca8c27 0x243636d8b5a9173 0x852085c10b1601) (w 0x3ae40aa42159716 0x2c1a580c6d7060a 0xda45c84b8b8bee 0xd26315834897e7)) (q (w 0x188c67882491305 0x30be31589838bba 0x288a650c0ed1941 0xa344144ccb96a6) (w 0x33c6230821519bf 0x11443134d0b904a 0x229c4598a2088a3 0x35460678e1e9443))) (q (q (w 0x3aba0abc4b902ad 0x26226acc2df0432 0x3343dc4d7b82fe 0x1aea6dcc8191b57) (w 0xfb45eb46bb8a46 0x9745a28d3f0752 0x264c61085bf14d2 0x2e3c5c64bd78596)) (q (w 0x22542278361083e 0x24943a883810a1e 0x12e43c5878d114e 0x143e0ed83750a02) (w 0x107c5c683610041 0x33842278381007e 0xdd42878ad1112a 0x24943c588a70972)))) (q (q (q (w 0x14043c6875112f2 0x11242d78b7c8043 0xfe4a088ab089e 0x112654183f515fd) (w 0x1fe1b3807f07b9 0x19421eec42f12d9 0x10be13c8297056a 0x6ec55082490585)) (q (w 0xfdc0748a828377 0x4429c85370586 0x9e421485c305d6 0xbb4172842f0a06) (w 0x9e428184290b86 0x146c113829a8493 0x3940dd442f830e 0x5c124842f040e))) (q (q (w 0x2ffa0ddc2790a06 0x2122124c7f702b6 0x1fca217c58f11b2 0x52287c58f11b2) (w 0x170c2138c53031e 0x2a0c02782c305d6 0x307c10382790a66 0x15f4600850317c6)) (q (w 0x6f40c588488ca3 0x14744ea83548ea3 0x163c46c875092db 0x194429c81bd12da) (w 0x146460085030376 0x14e40de896d1742 0x30040dd85030ca2 0xd5c0c5896c8ca3))))))) (q (q (q (q (q (w 0x140c29b8535037a 0x19463288c010376 0xd5c28c842f0a69 0x6ec4b6818b1742) (w 0x143c29b41bb8a06 0x140c0dd815d1822 0x10be1c48d808377 0x6ee28186510376)) (q (w 0x143e0c383170535 0x522b5c1870ad5 0x1462328c5871a7a 0x7fc2f4475198a6) (w 0x2bfe12c895c92db 0x17e411883c10d09 0x31145ba8353069e 0xea41d684e48783))) (q (q (w 0x32c02c89fc96fb 0x13b468e84f099c3 0x6a41554d1d9a36 0x8442f941a98552) (w 0x1dda1a6c305069a 0x371269ec4930936 0x133c6aa4d8189aa 0x37160a58ea89aab)) (q (w 0xb5a54cc42b1531 0x18ac31642d7884e 0x296e6288a5a8c5b 0xffa628c62911b1) (w 0xe0c0ca43ff89c6 0xc766ac831c832b 0x38425eac54317a9 0x51c55f4dcf8ae2)))) (q (q (q (w 0x2dee1e98b7a957f 0x2942363c36f0d8d 0x7dc69f4a5184b2 0x5561df81549a7f) (w 0x6921dfc3f31935 0x1ac41141a581b2 0x102e5a1840a87e7 0xf0211dcb870475)) (q (w 0x87c09443c19686 0x390210fccd50d92 0xe82411c0dd04da 0x8f444c43a18a82) (w 0x131a5a1c5a10a6e 0x2b92263c6330bc6 0xc145744c9b8676 0x276411e853695d3))) (q (q (w 0x12f43074dd38b6e 0x183e6c28769074e 0x17d2560c1f71581 0x14326c2c5d508d6) (w 0x30dc4304de38416 0x2bf46558deb909e 0x19ba705c18b06d2 0x140c0c78015070e)) (q (w 0x127c23286308cdf 0x8d611a899c8c63 0x3212708c32f1359 0x17c463f4c85899a) (w 0xd343f445f1865e 0x9d413985ad0542 0x1fa620c8b2a84eb 0x200449f84111b39))))) (q (q (q (w 0x13f443e84650c6e 0x21f423284a50c6e 0xaa413a82ac89fb 0x346428e4275865e) (w 0x367c1034b2b86d2 0x24de74289371c3f 0x387e2df827f1c3d 0x24de15e827f126d)) (q (w 0x25561cf89550739 0x13ea676c4c919d9 0x299a27bc4f7079a 0xcbc06e806b19de) (w 0x14dc2b78c7e89f7 0x2ee65dc8b8094cf 0x2552710c28d1125 0x1bc70d46ed8dda))) (q (w 0x1b4c3748d709c47 0x20fe0da883e9ae3 0x19c433d873f02ad 0x295e52b8a249c4b) (w 0x22c44814e41852e 0x391e12c84c29207 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1026920227353051177),(2,93702598165064096694992915),(3,220453289377796),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294197),(15,18790662149),(16,948300458099537511668542873687),(17,12102523333613684621382),(21,515044718533180521813973803150),(27,7231862353554427674757),(29,37782843009597784906457105),(30,17047003262),(31,1022627332297918447693611843624),(44,153937466695687),(46,1477228511097069575),(47,1333121018260430853),(57,11275468937),(58,15302590611),(61,571997517233665424536315781252),(63,8707854109071897665669),(69,1216014784571498502),(75,2040033),(78,113260906021007),(84,1121523314164293729),(86,3210003715043231039496),(88,1477237308465381417),(91,139654687866976),(94,1270064574820999191),(95,1040457422635385037),(96,846783026873813153361980653572),(97,2941225),(111,1144014372185038888),(112,1787976884513071108),(113,1148548762098712766),(125,176474837819428),(126,6493974569610130817159),(127,562984041838952484),(132,9298010288047657279635),(133,120410953105555),(137,1589840494832894014),(138,139103724535895),(140,140203706269883),(144,1139547610896007344),(149,623989487799898103228050505861),(152,1004423673720004748),(153,8228184702363708260488),(156,139103523110999),(168,1153061158020030629),(169,16846127300),(170,37480611536681379645997084),(171,15238595941778422685775),(172,9224227824150620070045),(175,10939768893),(180,1333121018059104264),(185,10773132750418941878276),(186,10773348923201055662084),(187,732948758531360015135107252228),(196,990912327162527901),(198,810742502202318980),(199,125909249663172),(200,1026915284316102788),(201,14905446627756126642193),(202,8523413694331284504783),(210,56628540227591),(211,10846928735012546469894),(212,767611684168060962188527058950),(213,10847144912193109417990),(221,127008962437301),(223,819750800968704134),(224,1035927981531660455),(225,1035923583082487942),(226,1035927981128999046),(227,1035927981531652230),(230,136901278269492),(231,103366241058963),(232,1000345016164209719624771862536),(233,1040433780048076967),(237,4686036005155699957847),(240,279256165802983460),(250,38085074311363111413989420),(253,3984951637365066612804),(256,391847256468676661),(258,1153061709118447799),(259,102266259734690),(265,11363685274753373192237),(266,118209580621876),(270,140753461969069),(271,76170444013854373186896029),(282,31133566367625808347209764),(284,1153058406019793064),(285,945824578020912700774846922813),(287,1130472232456798237),(288,436896997912526856),(292,127008962273404),(293,8818507533770757832839),(308,1153061707439792191),(311,1000293939048340015339203272740),(312,262474420123940274566078980100),(314,63144820938417884861338463624692416516),(315,262462330902642123870004674578),(322,837769598330101906),(324,9445881522747994292381),(326,17114800344),(329,127008962699471),(330,846777897163538601),(337,180326417072145),(339,1396149973305188390),(343,3800421130838347235375),(345,572017632325853239),(347,125908847100037),(354,1040432131384615062),(360,1878069772278399029),(362,9371981886633818906665),(363,137453853434013),(364,9298127387684947132540),(365,572017632124321840),(366,126035017979635242799349786),(369,1135011021490192539),(374,124258908332187),(375,235851754471441),(389,14020097521897922011165),(390,99516808667187),(393,1139514621251829917),(398,1153035866635477154),(400,138551150149788),(401,123315045764145496264917068),(402,1720444885033271351),(410,38387896273771052065546287),(411,1040457422433755271),(413,1148522920622260386),(418,9408699764082584485911),(419,1144045709810942134),(420,17114833101),(422,14020966716627682312237),(426,887298196832829572),(427,896305396087570564),(428,950348591616016516),(429,124804368744580),(437,125358017388676),(448,1603350193599430733),(453,126458200178887),(454,123709958054038),(455,126457663250566),(456,126458200121478),(458,115457101795687044351639596),(464,1711466822836895851),(465,76473265944715673285705885),(467,1837526928123871308),(469,923326993851793540),(471,3579091736498750930966),(472,932334193106534532),(474,436900847075950640),(475,986377388634980484),(476,119860593524899),(479,4239536171769933726358021562695837),(480,940931148534558578333876600892),(481,972895731105652807),(483,436900843653201937),(487,125909249695949),(488,14497235149),(494,1017933924859789459),(499,1612345298024915023),(505,15237474529527617470473),(511,9408807865323961450646),(517,14611532850166615474222),(519,32040076400018327283007504),(529,1837518131762454546),(535,1040455773166428295),(536,572013784035156023),(546,31133418915285803584520215),(547,767592648161374726387134816306),(548,9408965495159814340742),(552,77078245444445487419154622),(557,1333122118241820708),(566,38085775467805539186163720),(567,130307430326404),(570,77077507502626044578029774),(574,32039854985043496916934660),(592,77380587521269540660576461),(593,9445746397714998100125),(598,1153060606586618013),(608,32040076422541273759072332),(609,279249567927812104),(611,140203236532443),(629,1585336894333091919),(631,38388006882169101574660118),(634,314468809833471633321831546924),(635,9445746397715736666272),(636,9445746397716005126289),(637,572008835561480233),(638,1139537164662710374),(642,15436906723),(644,1860056471401062422),(647,1139536611954278573),(648,14497120349),(649,1265555480454397960),(650,18790801415),(655,69219342092158518741434525),(660,1612356293946564646),(662,124825649622825273462874167),(663,8523413684433464918167),(664,97867072192659),(670,77380661434337277001351325),(671,4686035998007800348727),(675,118209781784673),(676,572025878461734967),(677,1724939137335443543),(678,11363649245956354228265),(679,4685936895723636596744),(684,1639370194458083372),(685,130855843766437),(693,8449626711987857039533),(694,1135037413527748780),(699,1648378493358686254),(700,1648386740299874350),(708,77077544414110445611589794),(709,140204511453359),(710,1144045712428351662),(712,124830114095224165166227543),(715,454892702174330902),(717,123709958054086),(730,572010484828921904),(741,1153058408301519029),(756,1144052860663316666),(759,2555893127110045134517148888711244),(760,572024230267813943),(763,936844940499099788),(765,120960775921797),(766,1445725307562475582),(775,1010274529158593933767529316428),(777,120407261945996),(779,9371909852130196578344),(780,1157563659545428159),(781,8117490733720645378193),(786,140203236532407),(790,1148557008301383861),(792,140204444491933),(799,213856219611140),(800,193520556802065),(801,121509860581509),(802,176478126571537),(803,8523409190731657134287),(804,1751958533056086060),(805,222652312633348),(806,572024229194088508),(807,224851335888900),(808,77077839584555615481380999),(809,125358822842500),(810,139648446742581),(811,633896634412146261481529671855),(812,139103723774005),(813,3547445),(814,137454121574547),(816,3318031),(817,3481873),(818,3547409),(820,31133566412661803815411720),(821,43985028694024),(822,3173083187703512612868),(823,1040457422635303047),(826,436899745416683537),(828,3514649),(829,3547417),(830,1144032512986611838),(831,122060220711062),(832,3350811),(833,7181353014),(834,32039854985043497118449708),(835,3547421),(837,127008090284167),(839,3350821),(841,3252519),(842,2150175606767665274446907208605719),(843,3350823),(846,17114554531),(847,3481897),(849,3547433),(850,53174799168555242062818745920212058116),(851,436899746759098376),(852,1783483730447679532),(853,1751958535203831884),(854,1819512527466643500),(855,1842030525603495980),(858,121332028120386467543837097988),(860,136903627415685),(861,886403153092134329877170602060),(863,38085074455495893823635532),(864,1333121018595975206),(866,1153045214162165920),(867,53332153065494),(868,76170444013856571874582668),(870,4685909891718528278550),(873,3547447),(874,1806001730732277836),(875,1824016129241759820),(876,140754603163823),(877,14610393321811267543116),(878,828762948495523990),(884,3547457),(885,247725469846388744),(886,99135606872476204293734404),(887,3285317),(888,3318085),(890,3318109),(893,436899746759098436),(894,3481929),(895,197367706468360),(897,1801489334743490578),(898,436886548726816776),(899,436899746759016496),(900,1878068121400131634),(901,4686022485557973049373),(902,80273342496875),(903,12282208403),(904,756685010740740136),(905,1026900988382969956),(906,175925887311889),(908,572025878327296055),(910,1544804499565822014),(912,1134987379439861884),(913,1143994578694602878),(914,32947139726638968994381852),(916,963850593599782998),(918,9298019301845659697308),(919,819735405523927094),(920,1035908187637710950),(925,279253416688271382),(926,1008886589873487968),(929,17181909217),(930,3449189),(931,3481957),(934,1071983720074371111),(936,1062975421309206734),(937,3481959),(940,32947139744644019507281964),(941,1724947384947802165),(945,139102650925213),(946,810728206269186100),(949,657604719426961424),(950,1860053722890649650),(951,1139537711398051893),(952,13209454080476299665487),(953,572010484829044791),(954,15385039458423552778281),(955,136354073264332),(956,3948067158065498464297),(958,1121527164602982526),(959,1040455772025577641),(963,136901480063126),(964,562974695184695304),(969,2924897),(973,1148555906038276252),(976,1139547610426417249),(982,1062976521022185689),(983,139103053307932),(987,7220787912409933663545093641322532),(993,38387158331941708250546180),(997,1153060607593250989),(999,12987660880249826844766),(1001,139103322087600),(1003,1035926876180766772),(1004,14648255077280829849604),(1005,16980386007),(1007,193529013477473),(1009,1945624866401779772),(1010,16980582615),(1011,140204444541154),(1012,8301823051074750234764),(1013,1121500773102297223),(1014,98966516506685),(1015,9445746397716005191887),(1016,136904097587350),(1018,1711498158918287413),(1020,1148541614803321039),(1024,1153060607324987597),(1030,126457663250575),(1035,1157563659410440288),(1041,71939609680693839752781877),(1043,77380661416341023655182433),(1045,1153060608666992797),(1051,15238051006223510855735),(1055,69823804988448438048145577),(1056,37480611536681379444654108),(1057,906280312266797301755026128942),(1058,1153061709319880919),(1059,983018086854583054675883687977),(1060,136349240836228),(1061,14497120403),(1062,436899746759081992),(1067,881501563282706316697627066372),(1074,32039854985043496782577668),(1080,1387177408666705956),(1085,14093884496543895789647),(1090,180325276221481),(1092,99142247776938021211152412),(1094,99140108531157698039382057),(1098,1540287703718486098),(1099,12618036870511105556559),(1100,8781690634856698331304),(1101,2892057),(1102,828761848849604741),(1103,16778936483),(1104,1711436586065690677),(1105,1720444885033271358),(1106,14906410433264178659369),(1107,3416421),(1108,423386198426435592),(1109,3383639),(1110,3210102802482377187369),(1111,3383607),(1112,1396172513025081391),(1113,3416445),(1114,4612172460519632535612),(1115,1589839396126687324),(1116,767541564736515855020206505988),(1117,4612235513113774637133),(1118,923346238124040346),(1119,11806393618973935771654),(1120,130857387319462),(1121,1603372183831986244),(1122,14765744344),(1123,180326685523973),(1124,12655038443398636167190),(1125,1540282755446104086),(1126,16846127320),(1127,1153060608667255000),(1128,1396149973036736534),(1129,463918595073040422),(1130,3383679),(1131,7342659925882862485639),(1132,140754199961781),(1133,1148557009912430812),(1134,1612349146651205702),(1135,25568968752),(1136,262462330939522098469628346384),(1137,1148557009912299708),(1138,3579091739247999860758),(1139,4686022494356415168604),(1140,210562987049040),(1141,9445881510652762488994),(1142,37783433305389451108974621),(1143,38085074311363111414013996),(1144,1148519072331514006),(1145,1148536114828992690),(1146,1148519072331612310),(1147,3514721),(1148,1540300898462031959),(1149,1837528577726980174),(1150,30527664611779644701933609),(1151,162730942472228),(1152,115465033918161135642271766),(1153,51509735027125421705989895565921632260),(1154,4686022490508124414007),(1155,9445881522749269713084),(1156,1585447395251560456),(1157,1720444884831944759),(1158,119696643221691613122756637),(1159,140204712927420),(1160,14497276100),(1161,107900429884796234633641990),(1162,828762948495548566),(1163,1860020734655873062),(1164,9445872513349582553256),(1165,9408839381174900383916),(1166,103366442524819),(1167,9445795937860856701104),(1168,1333121018596024361),(1169,15101255837),(1170,3449175),(1171,1603336996103946245),(1172,1153060607526084765),(1173,139102718148765),(1174,62870636653085369849487502),(1175,628945781760990156851004973196),(1176,1860043276791988246),(1177,9445795929614452318384),(1178,3416373),(1179,69218013764448477974380694),(1180,3137857),(1181,119688342114800850189107244),(1182,140754199945385),(1183,16980336856),(1184,3383655),(1185,8707894651362471116941),(1186,1720444883154198590),(1187,1153060608801546448),(1188,1035947775090065607),(1189,855784546460033047),(1190,126038634235050572542025769),(1191,140204713124047),(1192,1153052358303129765),(1193,195719848542213),(1194,12102523333613012975620),(1195,3121509),(1196,15385147558008279416877),(1197,32988570238984),(1198,175930249445405),(1199,436900846270488598),(1200,38388006873147058443141158),(1201,1396185707164614694),(1202,27649359932),(1203,571990141716283430),(1204,572025878327312444),(1205,2629929),(1206,1144052860663316655),(1207,8191210138978240086161),(1208,33551602663466231273193518),(1209,1013430327178879126),(1210,999901933895573646),(1211,3137879),(1212,3449161),(1213,436900846270709768),(1214,1072113504749881067125931802632),(1215,436900846270726152),(1216,262474420308376188456381071364),(1217,9445881522747390787746),(1218,38387896201690914952200230),(1219,9445872497403912167588),(1220,136901480063140),(1221,1139514621721690274),(1222,3449129),(1223,14094467165),(1224,140753461944496),(1225,16711868600),(1226,162730942472230),(1227,4612235510914550038588),(1228,4612235510914415722556),(1229,1855551774141546556),(1230,1387141674270367780),(1231,1603349094557589540),(1232,101167352160420),(1233,12618144956902162448454),(1234,6789194545579271790725),(1235,139102919516317),(1236,1031446924644434117),(1237,175930383720496),(1238,38387896273771049448300582),(1239,1396149973036736550),(1240,13134536697924198768681),(1241,4686022487209388245054),(1242,222654661443588),(1243,1126024165750956215),(1244,3514711),(1245,2810167),(1246,1153060606586519697),(1247,1855552871975321687),(1248,188572754493532),(1249,3579091739247999860806),(1250,1396185707164639270),(1251,23689936956),(1252,436900847075967036),(1253,563017030140674077),(1254,9445804942310728138925),(1255,15237506057473788264470),(1256,17181909207),(1257,139104932864184),(1258,125909249327237),(1259,1148556458747240655),(1260,1148555905367113890),(1261,8781690634856899723441),(1262,563017030878871612),(1263,563017030878797872),(1264,120411020517526),(1265,572025875844210726),(1266,17114554525),(1267,436900846270726185),(1268,255045270354460631542750691368),(1269,572010484828921909),(1270,136904298913976),(1271,936844940499099784),(1272,120411020476573),(1273,3514697),(1274,2695465),(1275,1148544913740849359),(1276,18791718920),(1277,16711950520),(1278,218254266122244),(1279,9261251928781256573075),(1280,9445868003702573760684),(1281,9408839379524223475862),(1282,6003845798770920023015486570676228),(1283,1017933926738911410),(1284,180324605132841),(1285,140754602811567),(1286,43985162911752),(1287,10920927384338228887560),(1288,127008962560166),(1289,136901815623861),(1290,8523364137141049639081),(1291,846777897297813668),(1292,8449347462419258081413),(1293,981897982156111924),(1294,31133566403654604560826376),(1295,1013430327178879174),(1296,15385147566807593812028),(1297,1783483732595425356),(1298,851279847053607069),(1299,562984041973194790),(1300,563009333223718960),(1301,1950087778931122184),(1302,7674624745369370738828),(1303,1143993478645817425),(1304,1148544913673683120),(1305,141303955308668),(1306,22542538801174),(1307,7932987261437885997188),(1308,139103590695076),(1309,1135030266232430748),(1310,13135667103081949831245),(1311,7674638254518985392264),(1312,1616814808764809224),(1313,92370050818182),(1314,101167217918125),(1315,1117010917370028164),(1316,1860056471401062438),(1317,136903627784388),(1318,51509735027116656698627264127892078596),(1319,1121499673590669476),(1320,34087612104721),(1321,1153060608667254980),(1322,11275468809),(1323,571985426684048555606573072541),(1324,1121500773102297238),(1325,9445872514449094074537),(1326,16980582584),(1327,16980582616),(1328,572008833749540902),(1329,4686035998008136097852),(1330,279253416017051656),(1331,115460939186863923771949111),(1332,6789217068525882196125),(1333,990895282853224595),(1334,216195324652470280),(1335,1860043277261791270),(1336,124830114095222515898785879),(1337,1148555359906676919),(1338,140203706245310),(1339,175930249560093),(1340,153935319212039),(1341,3449113),(1342,126035128835757662777286697),(1343,4685909894469455069254),(1344,1153061709319880894),(1345,117661570228358),(1346,1540282755714834454),(1347,14497235037),(1348,990895282651799692),(1349,990895283725639825),(1350,8781681617762845589669),(1351,18790817814),(1352,27649187862),(1353,1071983720075542734),(1354,56630687752199),(1355,1540300897656692758),(1356,1013430327178879111),(1357,38387490413869084560539692),(1358,7969939265591651565623),(1359,1153045214430691535),(1360,1071983720276615343),(1361,314474552821487180410968842286),(1362,9445746397715736682656),(1363,9445746394417134690464),(1364,15090882341863350779910),(1365,140203236565127),(1366,11363757328498919055401),(1367,15238051060649135104055),(1368,140753327751217),(1369,125906430894213),(1370,1153060609606852796),(1371,127008760733831),(1372,1153061708313157822),(1373,124806919266468),(1374,1477234008655208465),(1375,67102135271651103778979985),(1376,138551150108828),(1377,1031425481885761669),(1378,67103352950414751847989380),(1379,1603336999258103813),(1380,69823804974949733726748806),(1381,60150848751903525773131908),(1382,8301827554674377588872),(1383,8117414159882596360325),(1384,1612345298226176038),(1385,4612122919272450588701),(1386,1711437685778513980),(1387,8781650092566125265041),(1388,7674638256168252850309),(1389,4612172441276031361046),(1390,76170591772475986719899784),(1391,130857387729094),(1392,1720444885033402430),(1393,1135007172124975158),(1394,9445881505702812680354),(1395,1135033560404377661),(1396,175930249420817),(1397,93701196901639459355156502),(1398,1130533264211607716),(1399,9445881505701738938530),(1400,8412697201092008231062),(1401,218256749289476),(1402,13208364209366676987945),(1403,9408654724793481052317),(1404,15975164124848787365896),(1405,1022615853111144877463259627542),(1406,16711868612),(1407,1441220602986995729),(1408,2150165702038203810861193722445869),(1409,118209647976595),(1410,1540282755446136851),(1411,9335043388883439165585),(1412,125358822801540),(1413,13134545706772720951337),(1414,1585336894333083677),(1415,93694961032856001847541764),(1416,170428463505427),(1417,9408956492909435797708),(1418,27179327494),(1419,1396161518378606614),(1420,1153060608197230779),(1421,8117535719684710203400),(1422,436900845599203336),(1423,234202574994063364),(1424,1585335794821480477),(1425,108313439338637),(1426,139104932782237),(1427,140754468380829),(1428,13208332681418425950249),(1429,125908846674053),(1430,17114800343),(1431,999917328870719671),(1432,136354408882380),(1433,8523427187535832825991),(1434,14811038588914363713847305),(1435,14094708658021262041135),(1436,16711909591),(1437,13023973324872827199510),(1438,208924121587772),(1439,1400689311288639550),(1440,8412706204990915739805),(1441,71939794170728999500038312),(1442,127006881996969),(1443,1711436584052031547),(1444,136349911851069),(1445,136353871487108),(1446,1720444884831576111),(1447,1720444882952527919),(1448,7748194937404919201578057411706924),(1449,26642366473),(1450,136903694672053),(1451,1261109063015899144),(1452,1824111786551746589),(1453,119696643221691613122904093),(1454,860288146021359778),(1455,1639378441399271473),(1456,140204712845519),(1457,57732997112669319889961093),(1458,140204712902846),(1459,1373656166504710220),(1460,1396146124343336982),(1461,116010826244260),(1462,15385134053259932745778),(1463,15053115181229429989463),(1464,14020966716625669029933),(1465,14020088501504192159789),(1466,208915598639163),(1467,136903694672041),(1468,4685743240939995267094),(1469,9371981930071911170222),(1470,1144037465621446861),(1471,1396220891536703526),(1472,1148544913942167758),(1473,1603340847884836932),(1474,7674566190327542120583),(1475,210015244607582),(1476,1076480171736342663),(1477,626464158473056429477840691340),(1478,465527381693886843984461657378965591998468),(1479,1612345298225651719),(1480,14765711556),(1481,7674764365205163180177),(1482,14094897809210108289103),(1483,224855966539780),(1484,175930384293947),(1485,14765711429),(1486,1477234009393643528),(1487,234202575329607684),(1488,108312969494662),(1489,1787976885586771972),(1490,981897982156251301),(1491,1333122117302255623),(1492,18791718953),(1493,162730472685573),(1494,1026941675950948556),(1495,1148555359436914878),(1496,1026940576305135822),(1497,140203236311206),(1498,14094897809208564785231),(1499,1148554809681100897),(1500,1148554809681158358),(1501,9445881514501657575622),(1502,968378385771675814),(1503,139103120875677),(1504,14093884496543492988990),(1505,9298167939327409668252),(1506,140202833838225),(1507,1747456585514975276),(1508,2941239),(1509,193520556818449),(1510,932341890627543180),(1511,127008023109777),(1512,140204712886460),(1513,32947139744651717431099436),(1514,4095636594410358423596),(1515,343046002905460259560323355973024113467489),(1516,1153061707238965410),(1517,77380661294716892325626013),(1518,175930383761463),(1519,1819512527466668073),(1520,14942434715138039472204),(1521,127008761110703),(1522,140204712566957),(1523,981902380337037398),(1524,8412679167448890220630),(1525,16711868509),(1526,238052791263291),(1527,6308945927),(1528,4685936917164583174191),(1529,125908847091845),(1530,4612122901679794528278),(1531,8523413684433464918150),(1532,136904097587398),(1533,262474118076930293647676858374),(1534,1144052860663341242),(1535,139103724937380),(1536,15503900835),(1537,1720444885033402462),(1538,140204444491960),(1539,589328980125787105439928926342),(1540,139103322177732),(1541,1153060609606852828),(1542,7342659926432953974919),(1543,3800466180030908203016),(1544,15839568035),(1545,4612122919274464043068),(1546,8486475169637499846790),(1547,37782510954696409709248534),(1548,8412544059460740776068),(1549,14765744324),(1550,16980582625),(1551,125909249466541),(1552,1121527164602957921),(1553,129757876101284),(1554,17114800312),(1555,129757876101316),(1556,824251100920053800),(1557,118761685827734),(1558,1040457421293019271),(1559,1148557008100360354),(1560,1121527164602982497),(1561,140753327489105),(1562,33249260510085932839911446),(1563,56630687752233),(1564,1035925232349929606),(1565,1153060608667295932),(1566,972895730301067399),(1567,1603340847884836900),(1568,3579091739248268337174),(1569,563003285842878486),(1570,1711543788650594349),(1571,1540278906820018231),(1572,1126026915805282482),(1573,139100570427549),(1574,12655038445049581330454),(1575,1153061707239112879),(1576,1148557009911996597),(1577,125908712800453),(1578,8301967182757513920662),(1579,1153061709118496990),(1580,9445881514501254799550),(1581,1153061707440578750),(1582,8449626707038980866180),(1583,140754199961769),(1584,125908847050885),(1585,1153061708313141438),(1586,140754602811582),(1587,1139548160517439645),(1588,140204712960188),(1589,972895731106570390),(1590,139103590449315),(1591,67103315912816914985099409),(1592,2576140874392818179726982886637644),(1593,65894242622850078675615876),(1594,279256165937201174),(1595,562984041973194774),(1596,1153052360249286825),(1597,1612420065151172678),(1598,572025878327255069),(1599,1720444884832075831),(1600,34088082022438),(1601,140204444491992),(1602,9408852906269715611783),(1603,999917878962151559),(1604,136904097587335),(1605,1040453574143393927),(1606,16711950552),(1607,16711950551),(1608,1540298698364862486),(1609,1396185707164614678),(1610,1396185707164639254),(1611,8781690558432586162184),(1612,9445872497403442348194),(1613,9445881505702342918306),(1614,18790662161),(1615,1616862088905768998),(1616,999917328870793351),(1617,77380661308244735987212496),(1618,14765719699),(1619,1153061708178972880),(1620,9445804952206936891567),(1621,127008962543780),(1622,139102919524548),(1623,188023401275411),(1624,1396185709312139317),(1625,8523368657784918950023),(1626,2695489),(1627,1711436585126035509),(1628,1387177408264028196),(1629,4685968444013859700798),(1630,7563957791726800871560),(1631,17114833071),(1632,828755251309977736),(1633,69521425955105635693084806),(1634,968375087236694163),(1635,126457864577158),(1636,1148518522240155798),(1637,3911115110478942191625),(1638,140204712960220),(1639,162730472669201),(1640,139103322169540),(1641,65289927304980062171430920),(1642,98967322140813),(1643,999917328870719511),(1644,175930249560117),(1645,1612349146651181143),(1646,9408654726442077364369),(1647,1121515066551681076),(1648,14647975850252555231250),(1649,887308094182588581),(1650,8707903660211597377704),(1651,9335174023513095176360),(1652,15385147558008749203492),(1653,99516138307731),(1654,1153045214363582624),(1655,1860038328989499447),(1656,136903627538484),(1657,175934679261237),(1658,140202833797270),(1659,136351858475049),(1660,1153061706232332450),(1661,188022797295635),(1662,563017030140936221),(1663,1400689311288770615),(1664,12349366324),(1665,1540287703248683030),(1666,14093884498193632993367),(1667,72241841135667322746634374),(1668,1040455773099180166),(1669,14429880372),(1670,8523251547150365376681),(1671,1026941675414061188),(1672,1148555359436914863),(1673,1148557009912447198),(1674,14094852773212156780599),(1675,314468810017979606455237853228),(1676,15235514564),(1677,193520556818509),(1678,871547570499917315161912098860),(1679,139104932520105),(1680,123323420585954960468557902),(1681,30829305680793252013326340),(1682,193520556818511),(1683,32038858757263130502414340),(1684,1071983720276615337),(1685,8412679160296561352741),(1686,1134986279256858705),(1687,9445746396066469306528),(1688,6247229764068414440926157362839558),(1689,1008926177124515936),(1690,1148536114761842854),(1691,14906410421716219519017),(1692,828759099802173573),(1693,1153060608667254963),(1694,136354543149262),(1695,8523359645636117258409),(1696,14610298741271156154444),(1697,77078245444448234050519202),(1698,1396163717401862197),(1699,8523251547150365147271),(1700,130857387704455),(1701,262470492037476331143924473900),(1702,1121522765952377038),(1703,1148544363783618662),(1704,26374217734),(1705,8707894651362471149736),(1706,15101255863),(1707,137454121869490),(1708,105016045478050),(1709,1315079681447624741),(1710,4685909891719534927894),(1711,9445746397715199426717),(1712,1842030525804879918),(1713,103374594950228149008785430),(1714,15237582618667923464254),(1715,1819524075560099884),(1716,14020088496555651866684),(1717,193520556802125),(1718,193522435891277),(1719,7139717697535322627802981325979692),(1720,130868507639794965915443237),(1721,115465033918169381509677135),(1722,1711436586065633325),(1723,732949363068065805943653335046),(1724,208915598762037),(1725,1121496924677283973),(1726,58492522495126516876928237622383796268),(1727,1022421581300023446),(1728,140202699489376),(1729,77380403053827704187617437),(1730,1711436584253612092),(1731,140203236565190),(1732,208924121587765),(1733,15503483006),(1734,140203236565158),(1735,13208364209364596613161),(1736,139105067114692),(1737,175928102076445),(1738,855785096552431751),(1739,1819512527802261548),(1740,77380587548290036698243229),(1741,1135026966690889852),(1742,1035947774888738918),(1743,125909249401001),(1744,9445872513348978147415),(1745,125907236135081),(1746,981897982156013608),(1747,1071983720075501775),(1748,140754602934447),(1749,117658213859381),(1750,140200551743650),(1751,1819512527668027438),(1752,756690507694317608),(1753,9408979012007419617442),(1754,1603338098971279396),(1755,6494042131851214160008),(1756,117659825045590),(1757,102266461036706),(1758,9445872513895646904477),(1759,12618144956902162350131),(1760,105015642783906),(1761,981897982155915292),(1762,1013423728363749521),(1763,1387164214124494893),(1764,828761848916811933),(1765,1008906931979452512),(1766,1035951066040688711),(1767,4685936919365754150934),(1768,9445746397716005118112),(1769,77078282337941328869294242),(1770,549700692219197857197966205078),(1771,14094753694022032130095),(1772,9187518997881305768086),(1773,1153060608197492942),(1774,1860056473280561207),(1775,136351724003460),(1776,828762948696924326),(1777,13134568224772871036973),(1778,101717107875892),(1779,16644177929),(1780,127008761045158),(1781,8486511197877111808041),(1782,136354543165644),(1783,1139534415548506272),(1784,140204377366732),(1785,1139548160047980764),(1786,262472608284899501991146864644),(1787,1400679964164792358),(1788,1148557009911980201),(1789,1720444885033271343),(1790,9408978992213727133853),(1791,101167352160406),(1792,1445703312832905223),(1793,470472832268456805746699124823),(1794,21104030004188964766253810777286197294),(1795,1148554259522642124),(1796,8523413677835724071074),(1797,616563358832248884098415124521),(1798,127001042673703),(1799,75264155630643656852258966),(1800,4686022494356817502246),(1801,8523413693229625057431),(1802,9187302802008508219542),(1803,108202661326193491427246103),(1804,27447959558),(1805,1135007721545826428),(1806,31133566489221897969254408),(1807,8449433042908752453794),(1808,1135044009791570044),(1809,76169078905243975587799164),(1810,1265581320789745743),(1811,1121497474499854390),(1812,101166882300067),(1813,262474421489161483201370275844),(1814,7674777876553801015432),(1815,1153061709319962807),(1816,1117024113858846924),(1817,8523220015354763034774),(1818,9371765713852779126825),(1819,1148540514217672758),(1820,1711436584522055740),(1821,6493961058811382956168),(1822,140204444541157),(1823,32038674262801896899411984),(1824,69822255308822209512095901),(1825,127008961519655),(1826,8818399452329718177942),(1827,279245719435616264),(1828,837764099563708551),(1829,14906410421715883859997),(1831,136903694655657),(1833,1076487319165960318),(1834,9445872497402972487837),(1835,1062975421309231321),(1836,193520556679197),(1837,19797352454),(1838,140753327480999),(1839,175930383654953),(1840,1130507972356915350),(1842,77379960349987631531458728),(1843,8707894651362471190696),(1844,945824577910272770929064509484),(1845,9335183031809378451618),(1846,67102135271651103980306574),(1847,1337625720755109926),(1849,52894415723250505335914540),(1850,175925551816745),(1853,9408979010358152020125),(1854,139647641436169),(1855,1148557008704413871),(1856,77380403053827703516528797),(1857,423386197889835056),(1858,1022421581367271574),(1859,69822218352273219801628804),(1861,1144014920800567422),(1862,124809201172684),(1863,1153060608063275196),(1865,945892580172179107348673708076),(1866,14906410433264178659372),(1867,477415098693165062),(1868,837766849014022289),(1871,1139532215585407016),(1872,139102717714579),(1873,871548175553122928988525305935),(1874,8117414157133615865989),(1875,8191286718314249896081),(1880,69821590973787791239544854),(1881,175924880678941),(1882,139103053660188),(1883,127008962322565),(1884,1819512527667970077),(1885,125358352932996),(1886,175926021578769),(1887,8412634140247971733645),(1891,222654661541894),(1893,3910970979345599012870),(1894,855784546461073543),(1895,103374595022295088895549462),(1897,1540287703718486023),(1898,1040435979809603719)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2733144 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x209e317857b104d 0x39362f184db0c45 0x95418285551451 0x8a41ed856c9453) (w 0xf6e25c8dfa8453 0x167a728c5d114e5 0xdbc5ce4e639cce 0x12e44fd881a973b)) (q (w 0x73461288290a92 0x39c60e482cd102a 0x31d273bc4b90a91 0x380273cc2f904e6) (w 0x22ac6b14e0181ba 0xd9c2204d63915e 0x3a463c88c7e9d13 0x1a9a74cc2651d31))) (q (q (w 0x29fc66f4e9b881a 0x25c40d8d0b1032 0x2dd4765895c94ff 0x19ec45989791112) (w 0x1cfc39a87370dd2 0x20841bb839309e6 0xdde04b881b039a 0xddc53f841d0879)) (q (w 0xdde685881906ba 0x1a5406b8ce11a81 0x208402c8a8f173e 0xdda1c9c0971036) (w 0x337a1bbc35d0a22 0x206c0e688151cee 0x2ddc6858819012e 0xdde1bb87fd0d2b)))) (q (q (q (w 0xfa45ea827716d9 0xbe419880d70e6a 0x26cc47284ed1386 0x174c4738a2914c6) (w 0x35cc5a842778972 0x22ac46a8e5f1aea 0x1cd439986e91166 0x1e421f4c5d30e7e)) (q (w 0x22265a8868517da 0x29fe25c8ea309e1 0xc1412a88df1ae9 0x2db649c8e5e91bf) (w 0x1b5c6b388891146 0x9dc24083e914fe 0x22ec738829f1042 0x206c2e988df0972))) (q (q (w 0xf6a5f6c1cd012e 0x55a6b9ce5f1272 0x39c636f86e711ee 0x10ec1e884971435) (w 0x107c6b9888907be 0x1ecc46f8bed083a 0x174c25c88bb19fa 0x1a543fe88191042)) (q (w 0x73404b881b1a16 0x59c3c44cdf99be 0x101c3428b8d02cf 0x107c25c8ed312fe) (w 0x35cc41089a39346 0x21ec451832b1156 0x300c2b78c31103e 0x23542e988190972))))) (q (q (q (q (w 0x337c40e828d1052 0x73468586950ffa 0x30c43eb80971036 0x12e446a8c030ade) (w 0x337c40e828d1052 0x206404b881b039a 0x15f46184b8d9a16 0x109c00a80b1103e)) (q (w 0x329421d83650eca 0x2e7c23f8441003a 0x16407b84ed1642 0x2e3433886f70e66) (w 0xa3441484b906ee 0x1a543fe8cdf103a 0x206404b881b039a 0x1a543fe806b1a16))) (q (q (w 0xc1c245870686ef 0x15842db8e628d2b 0x138c5058aef0c3e 0x100c10e47078b02) (w 0x940d581d09417 0x1a5c73b8d731732 0x384c70741ab8002 0x3045a981ab0ffa)) (q (w 0x10141d386d71446 0x249447b8cfb09e2 0x120424386e90d46 0x239c3c8878d0f1e) (w 0x2054610856f1a0a 0x20a42e98e770972 0x20843e888190fce 0x148c04b881b039a)))) (q (q (q (w 0x230c0f441d199e2 0x24943ec826706c2 0x10343c68a230f2e 0x228c62188bb0e82) (w 0x174c25c85911d62 0x34c41483270d8e 0x6d4707862f1a1a 0x20843e88c5f0592)) (q (w 0x20640e680971036 0x10141b7897e9187 0x107c5c6c88906df 0x2fb46b988df1176) (w 0x73441085d30972 0x2fb603580971036 0xd1419d8a0b12bd 0x2edc2bd88270962))) (q (q (w 0x1ff45f688290c5e 0x25c40d87d11186 0x1f3a461c819103a 0x3a0c677824f0e66) (w 0x15ec41384b1064e 0x20a43e7c62f176e 0x206446188151cee 0x118404b881b039a)) (q (w 0x7442df84ff0a06 0xc9c70141d186ee 0x12e401088151146 0x208410a88191cee) (w 0x207c0e680971036 0x1ff210ac81d03a2 0x39dc5f6881518be 0x230e04b881b039a)))))) (q (q (q (q (q (w 0x230c505c4611031 0x20741bb82150b8a 0x10141b886fa842b 0x1bdc4a086ba8df7) (w 0x215c21089129187 0xe74463805b16a6 0x208451188c30162 0x25c40d86fb0a02)) (q (w 0x101c2a981fa90af 0x12cc20f89c29227 0xe9c347885697db 0x140441086fb1226) (w 0x25c40d81cd17da 0x1a9c1f987328d1f 0x1b1c20284ed01ba 0x1aea1f9c501096e))) (q (q (w 0x11b237dc71b0ea6 0x2e5c37d8caf16a6 0xd841f983a71446 0x20845f6868f06be) (w 0x1c6e04b881b039a 0x2fbc42bc4e91419 0x337e5cb864f16a6 0x288c66f86fb195d)) (q (w 0x12044108487074e 0x73404b881b0e36 0x1bec46188c68df7 0x73438d84870902) (w 0x27a237dc0971036 0x1b1c20280dd13ce 0x20643eb86fb096e 0x140404b881b19e2)))) (q (q (q (w 0x1bee0e8881f103a 0x8411d4215842a 0x1a3c11dca630972 0x244c41083f317da) (w 0x73404b881b0a02 0x35d44ab8b828d1f 0x12e40108e690aaa 0x1a3c24086fb0ba6)) (q (w 0x206c0e688211226 0x1f5c40e8501012e 0x74440f8cf11032 0x8542e0898e8043) (w 0x1c6a10ac02106ba 0x8541f98bed0476 0x25c40d81cd1042 0x207c67888190fae))) (q (q (w 0x2074010835f03a2 0x63c2db8afa8043 0x2a3c6298a1b0ce2 0xd0c3fe87071c9a) (w 0x85631787d118be 0x12c40f18c33075d 0x368c2af8ae50a42 0x31947268c531436)) (q (w 0x309404b881b0fa2 0x279462941e38c5e 0x167c1a785810fda 0x36ec2b08da30dbe) (w 0xc9c19e8dad1ac6 0x85440a82cd03c6 0x18bc61281cd0fa2 0x65c5208cda83c7))))) (q (q (q (q (w 0x58c3108cc90ade 0x14842db85bf09fe 0x1ff42af818f00d6 0x393462f8c531436) (w 0x3741a2881518ca 0x78e31781e301a6 0x1bdc1c980270161 0xcac4d142158ce2)) (q (w 0x101410a88ab1aca 0x35cc4bf81db080e 0x73441087fd00d6 0x85604b881b0972) (w 0x122c3b2870f0f65 0xafc1b489b30366 0x24dc70f8da3064e 0x206c3e889151c2a))) (q (q (w 0xb240e685d3012e 0x1e5c13389a48477 0xebc3b2840d0306 0x8ec06980eb01ca) (w 0xb2404b881b0972 0x174c4828815042a 0x7343eb81e31052 0x74440f80971036)) (q (w 0xc1454d40218042 0x8450541cd85f2 0x12c45db402186ee 0x78e0408a2c83a3) (w 0x85622e85330c4d 0x122c18383c109e5 0x113c00f8e2a8477 0x860108824867b)))) (q (q (q (w 0x25c21a2c32d0c91 0x1140e343778902 0x179c6cf8e088727 0xfe440643f38a06) (w 0x1a3e2f382f08a67 0x23b237dc639128d 0x13446e847078ba6 0x1c6e2818c1e89a3)) (q (w 0xb723b2c45f1a5d 0xb762ed82730666 0x51c0a0811b0bed 0x18e4250411b8122) (w 0x12e44658c748283 0x125c0c44333989a 0x196c6b8899c8313 0x199633287008943))) (q (q (w 0x8226ec4dd1625 0x3244c047978f36 0x164e2c98e668f37 0x1b6a3d9c57b0ef9) (w 0x16ac4d947d195e6 0x2c5a3ebc4b911ca 0x30e46db47ed8da6 0x137c59747fd8386)) (q (w 0x4fc1fe813a901b 0xf5e1eb856c87fb 0x23e0dc808f0499 0x47403880eb07f9) (w 0x24c5e680b315b2 0x346c420411d8826 0x20662818d9e902b 0xe2446a8d051059))))))) (q (q (q (q (q (q (w 0xa0c145872f0d7a 0x109c50885c304d6 0x3adc0b181dd07e6 0x163c2be851b0ea2) (w 0x20bc1808c210ade 0x18ec704883d1076 0x8440c862f0c6a 0x171c3ea85030596)) (q (w 0x109c3a842838b9a 0x15f4473847f0876 0x12e4610856f0b1e 0x18ec41e882f0ba6) (w 0x171c281882d0c5e 0x14bc65948199076 0x314c425452f8712 0x6543ea872f00f6))) (q (q (w 0x140c14184250a5e 0x65435c89d4832b 0x171c31a88190a06 0xa0e232882e832b) (w 0x652297c1950f42 0x9ac65c42838506 0x6041f98c490042 0x1d4432d843302c6)) (q (w 0x163c3c885190a36 0x1f5441e8d050afa 0x30842b7852f1076 0x118441685030506) (w 0x6542e28c25032a 0x2066067886487e7 0x20f42e9875b1a09 0x8441d85510fce)))) (q (q (q (w 0x24946df828a8eb7 0x34143c8878d0cb6 0x19441738e4c9037 0x5440d883d0b12) (w 0x2844684836d07ee 0xd940b1817d03ba 0xc043ad85190a36 0xfcc2e4893d0042)) (q (w 0x6543ea8461105a 0x30842b7852f1076 0x87a173c5030506 0x11fc3cc83f3828e) (w 0x163c2fa87150a36 0x174c17387ff0602 0xc2c3da87910dd2 0x15bc682878b1166))) (q (q (w 0x20f401085031842 0xa0c297883b1c7a 0x20b211cc2e70472 0x65411c830b88c2) (w 0x162623081948473 0x1f9c41e84b911cd 0x140c1418c210ade 0x20f22c4c589105a)) (q (w 0x20ec2c485d30f66 0x6ac1d345898a5e 0x13c42028b1f0dae 0x33ec2be8ac90072) (w 0x1ba4351892511ee 0x12e43c8878d0f1e 0x1ac71e883d1a0a 0x12042438461105a))))) (q (q (q (q (w 0x20d429185890916 0x15bc297883b032a 0x1ffc28182831842 0x65611c828705ce) (w 0x6ae72f8daf1149 0x235447b8d1b0c1d 0x6ac36f86e71ce2 0x33c064864b0c9e)) (q (w 0x118442d84b917de 0x171c4088239910e 0x6ec010852318be 0xa0e28187e71126) (w 0x1d44173c42713e1 0x148c11c80cd0f8e 0x163c3f388930afa 0x842818c210506))) (q (q (w 0x20fa141c8110376 0xb245bb852f9c3e 0x140c5f182490506 0x1654714852e8493) (w 0x140c5f182c918be 0x6f46068c2c8507 0x3fc5d083270a5f 0x6ec010826b0502)) (q (w 0x17f466c458982c6 0xd5407282bd064e 0xf42e985891666 0x171428c851b006a) (w 0x30843f3856f0b1e 0x16260dd80210a06 0x2e9421989ff0cb9 0x169c5d083cb01ca)))) (q (q (q (w 0xa0c2c9857d0a36 0x17f62818c210376 0xd521eec3dd0031 0x157c10383dd06d2) (w 0x15f45f185fd0ac2 0x1ee22fec5031842 0x58c01e81271036 0x154428d8ce51286)) (q (w 0x174423d89dd1396 0x10dc2198c531892 0x13c161836d064e 0x17f40de842f185a) (w 0xc042be87e70ade 0x842818c210506 0x355a23dc5890376 0x158400782070bce))) (q (q (w 0x11ec6138c5d031e 0x3084141857d17c6 0x1ee223dc1bb0a06 0x206c38380ab028e) (w 0x106c2178ab70096 0x2e840b1803d0796 0x146428d85a71286 0x81c508856106da)) (q (w 0x9ac140827f0562 0x139c2c485c908f6 0x15f45f187e70ade 0x308414185930602) (w 0x12e0dd80210a06 0x92402584611801 0x13c41f08bd28097 0x22cc47b8b3d0be6)))))) (q (q (q (q (q (w 0x1e2c3c78481090e 0x341425c881b14c6 0x27c43dc42b18ba6 0xf863a88427019a) (w 0x312422b84790bd1 0x28dc5d08281085a 0xf415883e1085e 0x58c01a81f90412)) (q (w 0x146428d8d5302b6 0x12c5bb85c70b1e 0x1f9c2be82490602 0x15bc0dd80210a0e) (w 0x3762025c5031842 0x1e8402542499c26 0xa0c5bb404b832a 0xac615a84588507))) (q (q (w 0x24621f0c09710d1 0x18d42ae8a5f1cae 0xfcc3dd44598a06 0x39942be841b019a) (w 0x140c733859f0a36 0x3141aa43f38042 0x38cc13f82ed037a 0x14ba062cbe3040e)) (q (w 0x87c093873d025a 0x171406687bb0e1e 0x146c672894307e6 0xda46e580c50ac2) (w 0x1f841b284370866 0x6ec01084590a06 0x4ac36440c588ca 0x1ba438a879f028e)))) (q (q (q (w 0x228406687850f76 0x15442b08cd5005a 0x3146138cab18ba 0x201443583010ba6) (w 0x1f9c0dd802108ca 0x31622c83e10a06 0x49e2f384731891 0xbc423b8abf0641)) (q (w 0x370408685e7136e 0xadc39e412b84fe 0x34cc1fa83f912ea 0x1ba438a879f0256) (w 0x14d476a8785056a 0x163c13f88a10a6e 0x81c6e085510abe 0x1f842818be31aa6))) (q (q (w 0x6ec0108301100a 0xe1c46280148257 0xd94652873d185a 0x158428c851b006a) (w 0x174c2e385cd0256 0xf8428187e710d6 0x4ae0628c8d08b2 0xa2c13584350b85)) (q (w 0x2ff428c851b02c6 0x1e1432d81f90ac2 0xc04435847f15aa 0x51c08e412d87c2) (w 0x9fc0938d33095e 0x81c6e0855f0b32 0x1c543cf812d1aa6 0x11fc56a87850dd2))))) (q (q (q (q (w 0x201443583010256 0x3142e38c8d0fc2 0x1f9c5f1845907c2 0x6540dd80210a06) (w 0xa0c694404b8096 0x922025c1950096 0xb042df877f08a6 0x2ddc0da82c90576)) (q (w 0x4764e0844e818b 0x33c0648ba319bd 0x4b667d8ce08257 0x1a455e8a2b0e01) (w 0x87e14382cc832b 0x29f2124c3050d5d 0x2c7a141c94d08fe 0x239400f85ab19fa))) (q (q (w 0x22ac67d873f0cf6 0x2e3215ac4ed0e66 0x298c6b988bb0902 0xe9a178c4b90ba6) (w 0x1014095ca230256 0x13b42788d1b0902 0x16448480cf1bea 0xa0c33986f90e6a)) (q (w 0x1eda190c0c900d6 0x2e7449088ff0b62 0x2634438854d0902 0x24d44538a7d12f2) (w 0x1ac0b586e10dc6 0x2d4c3638a2287e7 0x11721fac0c901ea 0x28321fcc38309be)))) (q (q (q (w 0x334c069895f0786 0xc01043c380d6 0x27845e78bb08837 0x1b8438a879f01de) (w 0x205c18084250506 0x217c2308a5f13a2 0x1c5222cc82f0096 0x72409c83e10602)) (q (w 0x1a40ec869f0dca 0x11ce42f816b04b2 0x1746bb8d510d21 0x1760b5806b0a46) (w 0x2a0c3218d190a71 0xe439e807d179a 0xd741b080c9140a 0x65c0a3870f00ba))) (q (q (w 0x1be447f81d5049e 0x5ac41785230d36 0x24b202ec06b109e 0x1b2469982650126) (w 0x11de0a3807d00fe 0x2e14719821b0165 0x372c0de808d156e 0x15440a384770e7a)) (q (w 0x10fc4508429084e 0x11fc1ae85ad1a32 0x22cc67487750a9a 0xa1c3f0805d126a) (w 0xc04239879f02d6 0x20bc42f813907c2 0x7240258459109e 0xd7460d8d32837b)))))))) (q (q (q (q (q (q (q (w 0x1dd4209841708fe 0x1eec02e81bd19d2 0x4e41f08301019a 0x116442784730f3e) (w 0x12c42f816b0392 0x6f6164899280bb 0x383c0628b631b95 0xb240da87e1037a)) (q (w 0x176417805d100a 0x6f66bd8dcb0589 0xaec0cb80d31469 0x6f44028a5d0e5a) (w 0x26240b18279058e 0x9e43f08a1314ae 0x20bc02e8021058e 0x20bc02e80210f0e))) (q (q (w 0x1f9c2bd8ab880bb 0x17604b805c837b 0xa1c0e482cd1c4d 0xc043c482f08437) (w 0x20c40b5883500d6 0x86e10d805d0096 0x86c41682cd1325 0x29fa10dc1c9050e)) (q (w 0x120444482c587d2 0x9dc6b988df1176 0x2bda13bc5d30972 0x25fc20186d9043a) (w 0x254450043e98faa 0x3204512824f0536 0xdb429d81970486 0x15ec03587d507d2)))) (q (q (q (w 0x2b8c56943e9864e 0x16fc19383e90f6a 0x1f9c41384b10c3a 0x20d413b883d176e) (w 0x12c20d85eb1062 0x116602e821b0042 0x18bc41e883504ed 0x17410d841b08b2)) (q (w 0x2e3213bc04b1062 0x237c25c8d731176 0x33f41f487b488b3 0x209c258861d0b7e) (w 0x20f45db862f0fce 0x106c20f806b08b2 0x17ac41a805d0042 0x9dc2d5804b1062))) (q (q (w 0x39c466c421b8436 0x193c32583a71ace 0x174c45d80cf0192 0x298c24084b917de) (w 0x2e544b842778602 0x1e0c46a88f71a0a 0x9dc0f98d750ef6 0x12e453188bb0902)) (q (w 0x20d41808993105a 0x22ec1bb43e98ba6 0x34141ed815709da 0x1dec46a85d30972) (w 0x2f5a0abc78311ee 0x37240fb83778afe 0x20b425c8cfd0f6a 0x174c1f480211326))))) (q (q (q (q (w 0x17ac3ea85231c4e 0x86c3ff804b1062 0x55c6ba43e980ba 0x100c653427784ee) (w 0x1b9c2a888f709e2 0x12c41938cd913ba 0x20f45db862f104e 0x20c441a852304ee)) (q (w 0x84180805d0096 0x86c3ff83e90596 0x23dc69280c0883f 0x1b9c24381711156) (w 0x33644e480ff0dbe 0x2edc41384b1064e 0x16b42e985d5107a 0x12c4188835083e))) (q (q (w 0xb2c010830100ba 0x30610d87ff07d2 0x7aa20fccfd0f69 0x1e64054826700de) (w 0x2664258840d17f2 0x10ec35c847f132e 0xa3441e85d30ca6 0x3044168461084a)) (q (w 0xfa416580210602 0x12c02e821b0ffe 0x4e416581148183 0x30441d8a5d0096) (w 0x14ec0ef89908437 0x297c10d830a83bf 0x317c060c0c11076 0x34744848be08437)))) (q (q (q (w 0x1e240d58e5f0617 0x2a415843e980d6 0x2ea2054c0c100ba 0x14343a58e330cf6) (w 0x39ac27f86010aa2 0x366472a81f717c6 0x34ac06687b90956 0x12c08a880310a2)) (q (w 0x30410d88d90042 0x8429182388563 0x2364158821b1022 0x3044e885c71802) (w 0xd0c413445980ba 0xac422c889308e7 0x30402e89d11802 0x33641f481f48563))) (q (q (w 0x1b9c39f88711242 0x19ec49a869f0dfa 0x1e2433986770cf2 0x1454502445980d6) (w 0x23ba23bc06b141e 0x21c466c835307d2 0x24d44f988f70dca 0x11dc34d86a10d3e)) (q (w 0x1e2406480cf08b2 0x2144695830100d6 0x17402585231006 0x236401082b10436) (w 0x171c23086830182 0x304239805c88f3 0x1cd43c58e9288e7 0x33c1be864a88f7)))))) (q (q (q (q (q (w 0x21c41d086ad0d0a 0x120423d89351166 0x265c46f8d731176 0x12e42e983010192) (w 0xb121bec02102d6 0x21c42a68bd50b66 0x22ec2a1847b126a 0x5ac1be881b11be)) (q (w 0xc044cb84811ae6 0xb1625c80210ba6 0x25c40d589391a09 0x6aa1becd730dae) (w 0x39c405c83a19d8e 0x121c240837d0482 0xb144cb8bef10de 0x12e42e980210602))) (q (q (w 0x9dc40342c580d6 0x12c29182779016 0xac423c85d30436 0x17406088d90042) (w 0x1740258523058a 0x11e415880c111b2 0x14be49a887086fb 0x11dc11881f50d36)) (q (w 0xfcc0678cd906a6 0x1ac0fac4590f12 0x21dc445816b0192 0x86c02585231026) (w 0x2364010830108f2 0x174060837d0562 0x100c1d7421b88e6 0xac6321843a8463)))) (q (q (q (w 0xdf62be83830a75 0xd5a239c2791c81 0x1dfc21785951a72 0x331410d805d1842) (w 0x28542df80c10592 0x19cc34d8476885f 0x1b941f4447982d6 0x1a8434f89f311ee)) (q (w 0x24d4438845908ee 0x5ac06480cf08f2 0x3bc4f08af087d3 0x3040258461084a) (w 0x200c1f4841a88ef 0x12c291847710a2 0x3a1a1f4c68300ba 0x39407580c516c6))) (q (q (w 0x6d416487dd1c1e 0x30416489930182 0xac458443e987d2 0x1094054837d08ef) (w 0x3343e3899308c2 0x216c02580030042 0x2a602e821b0c6a 0x204416481b5085d)) (q (w 0xfa43fb885b0152 0x2a610d86350182 0x2f2c3d48e231981 0x6d42c88e0f0e66) (w 0x110c60084b90592 0x86c31a80c10152 0x743e1437d80ba 0x9e46ff8c1901a6))))) (q (q (q (q (w 0x17425c804b0a46 0x2a41be881100d6 0xfa610d86350182 0x17341f482390041) (w 0x18d41be88110a46 0x6aa11cc05d0436 0x33c3258a0512d6 0xb1c010816b0192)) (q (w 0x20440358bef0472 0x148c43a888706fa 0x86c31a80c10096 0x8e602e80a90972) (w 0x33ca13bc5d304ed 0x1742c880c50dbe 0x9dc11c80a90182 0x8e40258523058a))) (q (q (w 0x9de02e80a9050e 0x3041638c0108e5 0x1f642d78952858b 0xe543c689250896) (w 0x34c3638c431446 0x35d423d88a71bfe 0x1ef43e088bb02ae 0x33f42e984b90a46)) (q (w 0x9dc01082c7058a 0x110c25c82390ba6 0x30402e804b0152 0x336449c88a28153) (w 0x8e655b872282af 0xc8213bc04b0ca5 0x204c16380210602 0x28cc0608b770b9a)))) (q (q (q (w 0x174445804b10ee 0x18bc054827710ba 0x2e423c42778436 0x1ac22c80f70506) (w 0x2ddc00e881302d6 0x21dc02e852304ee 0x84180888b0096 0x2a451980c116aa)) (q (w 0x8205cc21b0c5e 0x262406042779bfe 0x86c31780a9007a 0x5ac06481f48507) (w 0x1ac14180210602 0x222c291846110ba 0x2e402588771466 0x17410d862f0152))) (q (q (w 0x7a45ae80c48097 0x2e42e28d8b007a 0x2a40258813036a 0x12e060821b0c5e) (w 0x3a3c02ec1b11bd1 0x2e62c7877c8153 0x196032825912b5 0x7aa060c2270ad9)) (q (w 0xd9c1ac81b7156e 0x8441185951ca6 0x10742de8429084e 0x1fec21d8e4f0b8e) (w 0x12c59c885d007a 0x99c73e895a818b 0x65c37541f5849e 0x86e0f881e900aa))))))) (q (q (q (q (q (q (w 0x454449830103ea 0x89e06e828704da 0x74a11cc02f0471 0x8e40f681f10432) (w 0xa6414e827b04fa 0x171411380211576 0x7d20e9c03d0096 0x1a920f6c0dd0602)) (q (w 0x7c1a980c90416 0x24d433c86df0516 0xca436586d1115e 0x9b406e830118ea) (w 0x1a142038d7c83eb 0x19ec10586e70e7e 0x3dc4ad80ad0cf2 0xaac0cb81eb00aa))) (q (q (w 0xcb419481ed03ea 0x224c1808c4318ea 0x24f4010811504da 0x37436380c503a6) (w 0x12c01e888b1026 0x3164358b3910ba 0x256c45781cb0555 0x3dc1808671015a)) (q (w 0x45403580dd1126 0x12c0e5c02104da 0x74e0628b3910ba 0x394c69b83bb0dad) (w 0xa6c6108c4305e6 0x17042de84271466 0x904445843b0b8e 0x1ac07b86790dce)))) (q (q (q (w 0x2ce442e803d01ba 0xc34223420b8096 0xeec36b8a091a6e 0x22bc1ae888b1ca6) (w 0x19e437386770dfa 0x1ac07b8671155e 0x179c624421981ba 0x343c38d820704f6)) (q (w 0x15fc0048219075a 0x1fec14f8c211a0e 0x37403582410392 0x2ce442e804b007a) (w 0x1b5a105c20b0866 0xa6c1798d371212 0x904445820b0b7e 0x19e437386770dfa))) (q (q (w 0x1ac07b867b0e7e 0x2ce442e803d01ba 0x12cc542420b8096 0x19c4455820b0433) (w 0x74c03580dd01ee 0x21ac59c885d018a 0x2fe2062c0970096 0x146a0e9c38309be)) (q (w 0x146a05cc5030172 0xf405c420b8b1e 0x392c6cb88b88173 0x19e436b88af0dce) (w 0x2a3c62184070ce2 0x28a406e8241109a 0x222c010806b0006 0x38e44d8423990ee))))) (q (q (q (q (w 0x1b0c32d87470f0a 0x8e413683010a9a 0x365c63a423990ee 0x175451186d715e6) (w 0x32dc2fa85550aa6 0x2382141c30104da 0xd4c6e38641065a 0x1ba432d88f719b2)) (q (w 0xf7c14187850f06 0x9b418087c90c86 0x204c7278021019a 0x21dc584801d0472) (w 0x171c4358a330172 0xd74445804b191a 0x31421a843708fe 0x109423084388173))) (q (q (w 0x2f7c0cc8c80818b 0x242436b86851b2e 0x1cfc5148c4316ea 0x19ec44988b30dfa) (w 0x2a3c09c86730cee 0x21dc44581c900d6 0x35f211cc0dd0d8e 0x1cfc68e828309d2)) (q (w 0x5c40b788b30dce 0x2b433986790cf6 0x65c0f5805501ee 0x3514155832d0652) (w 0x224c0fa830103da 0x2b6010811504da 0x21dc4458813127a 0x1b1c01e80b91956)))) (q (q (q (w 0x1d0c435804b01ba 0xd4208ac9d110ba 0x34dc6cb82f917be 0x310c24381690dae) (w 0x19e4449869f0dce 0x2a3c11c81390cee 0x1b1c08a81c900d6 0x1d0c42e886b01ba)) (q (w 0x21dc445804b13a2 0x45601e80b91956 0x2b20b8c0b915f9 0x21dc44581c91c9e) (w 0x1b1c01e80b91956 0x3234435804b01ba 0x8e2056c17110ba 0x12c05688130a22))) (q (q (w 0x21ac01e80b91956 0x2b60b8885d191a 0x72c11c8b6b131d 0x2e4655804b1026) (w 0x17140b8885d007a 0x2b4232886b022a 0x9ec6dd821a8173 0x843fd829904d6)) (q (w 0x4542e2803d044e 0x5c442e80ad01ba 0x3a22056c0b90096 0x2dc205cc00f0c86) (w 0x19cc33c88b30dce 0xca473c4115860a 0x31d401280e082e3 0x96180826d01fe)))))) (q (q (q (q (q (w 0x299a070c1810539 0x25843bd819711aa 0x31620e5c5d315aa 0x23f42ac41ed8b0e) (w 0x25c43ae81f304a2 0x11ac1e483eb0dae 0x2cf42f983250c22 0x12843c2879115aa)) (q (w 0x7ce180826d0ba6 0x276c44c81f71401 0x7ce19781f283eb 0x2eda07cc0f9022d) (w 0x5ac07f411789b6 0x209c056421b84da 0x8e6193832f044f 0x7ca141c99f1141))) (q (q (w 0xa4430341f38bd6 0x177c24a84271892 0xb1631489828523 0x17c2186cd630dbd) (w 0x3c639437d860e 0xf8463e87ba872b 0x1ca43b98d8a87d3 0xd5e1b683570e7a)) (q (w 0x2042217c32f0fad 0x20dc4df44359b62 0x109c5c48534888f 0x112e21d84410b7a) (w 0x11ce40288ad109d 0x2a0c1ae83f71842 0x10742de84250882 0x393c025836d0876)))) (q (q (q (w 0x10ec2de8bf687ef 0xfdc727804b053e 0xf5455b8b8487ef 0x110422585bd06d6) (w 0xf5600481471612 0xc1c64b856f0be1 0x29443cf83d50f76 0x18bc05685d3065e)) (q (w 0x1ac09c80dd07c2 0x393c0258805109e 0x2a421eac5c707ee 0x2b2225c0dd106e) (w 0x2fa42258479851a 0x2b2225ce4f0096 0x112c4088e770c5e 0x12c5f481390b8e))) (q (q (w 0x352c01d444b9c9e 0x1e540b886c71886 0x11ee06e880b1022 0xfdc345844b07a9) (w 0x15f4629866e87ab 0x2b7c21d84270a23 0x11021eac3f707aa 0x112c239456d98a6)) (q (w 0xe1c213856d06ba 0xf541b683f70712 0x11040258e4f083a 0xdf43dc43898876) (w 0x15bc64b437d8ba6 0x10ec2fd8b6a87ab 0x112e18387b887ef 0xe260108c8d0711))))) (q (q (q (q (w 0x49a239cbe9109d 0x308c3a88207051e 0x140c2bf858f1822 0x30c41f441278e36) (w 0x28ec23f804b024e 0x12a147c62f015a 0x10d438c43e987d2 0xfa422380031022)) (q (w 0x171c31780ad051e 0x323423f85cd14be 0x12c0108e4f0712 0x26cc2588bf8851f) (w 0x20446d285d30706 0xcbc22384730006 0x18bc0568e4f0096 0xf5c5a140038b8e))) (q (q (w 0x14d444c83ed03ee 0xd421e43d78afa 0x16fc2de829b1612 0x34cc38c82f307ae) (w 0x323423f800307c2 0x2b4025829f1c9e 0x3122001c5c70c5e 0x7fc13e842917fa)) (q (w 0x15f46a488990e7a 0xa7c4028e0b1a66 0x49a1ebc5030096 0xc1eb8c310afa) (w 0x393c2e3862f0b9a 0x3742174003991a 0x125c2548002824f 0x841c4828f0956)))) (q (q (q (w 0xab47218c468007 0x1e443c686d3124a 0x12c06e832f18fe 0xa3c3f68790851f) (w 0x12c06e832f18fe 0x6f4056428f8ba6 0xe260258327065e 0x1b4c056856f1d21)) (q (w 0x13fc15487e703ea 0x12c14f85b10b52 0x15ec64b41f58712 0x213c402838900d6) (w 0xc232804b08c2 0xe240358c9687af 0x12c230884f100a 0x9d2217c00308ca))) (q (q (w 0x1b4c45388b3158e 0x7d43c8878b0dd2 0x15bc1478c7f10be 0xf5c05685d3085e) (w 0x213c06e88630b92 0x20142f5804b08c2 0x2b1a0fac00308ca 0x22cc15482750b62)) (q (w 0x1e2c37486d3114e 0xa3c63f885f0f22 0xcbc2e980dd10c6 0x2b419783d50096) (w 0x201403581f50c5e 0x11940258461109e 0xb8414c41f58006 0x1c6c07081811c12))))))))) (q (q (q (q (q (q (q (q (w 0x380455440e18a06 0x1eec24683a7069e 0x841798a2507d2 0x17ac06e88630fc2) (w 0x152425e84bf065e 0x1194230884f0096 0x17414a82758006 0x841658c25015a)) (q (w 0xfb406085a080bb 0x9742bf8d3f0752 0x16fc14b8275168a 0x309405680e100ba) (w 0x842f581f50596 0xc23284610fc2 0x15743d6891880bb 0x297431a82cb0272))) (q (q (w 0x213c010805d07c2 0x176001846508c2 0x2a3c4088e77044d 0x37402e80c18ce2) (w 0x345405641f58096 0x89e45588d5104e 0x1740258b2703ea 0x89c02541f58042)) (q (w 0x171462580c100ba 0x12c06e802103ea 0x2c9a060c05d0006 0xdda0facc4b0b8a) (w 0x372460081f701c2 0x17422181f50596 0x30606080210006 0x109c13d82ed0d1d)))) (q (q (q (w 0x15fc2888a25040e 0x140c38d8c311a0e 0xa7c23087dd17d2 0x17400180210096) (w 0x7f41bb40c18182 0x841658a5d03ee 0xb2c6e4805d0182 0x30c2070c0c10042)) (q (w 0x17428181810416 0x384105c021127a 0x29145eb40c18182 0x17461085bf02c2) (w 0x82c01082cb14ba 0x3842bf8dc881c3 0x2c12070c0210596 0x2c3c58f86d11372))) (q (q (w 0x58664b8bef00c2 0x840b084e108e5 0x304193811109ce 0x182c3d9804b01c2) (w 0x1745db84b10af6 0x82e45e818e82c3 0xf74113c0150729 0x140c62484270416)) (q (w 0xbac16f802104f6 0x11ca105c0c105d2 0xd1c105827588c2 0x139c00180210afa) (w 0x304070804b053e 0x9d2105c16100ba 0xc010820b1862 0x82e02e80e109ce))))) (q (q (q (q (w 0x7d43388a8f1021 0x37425c853f19de 0x3840b080ad0416 0x8402580c1064e) (w 0x2b2060c05d0006 0x325c677857b0972 0x8e4070c05d0096 0x174547867100d6)) (q (w 0xe220b0c04b01ba 0x2d4c05680e10c5e 0x22ac46a80051a2a 0x12c02e8523115e) (w 0x31c5a940058d26 0x288c002867101ee 0x1ec4405804b01ba 0x120c62040058182))) (q (q (w 0x74446540e18966 0x3dc02d8e5b0352 0x2b4369867b1156 0x3964093873f0e66) (w 0x1b1c07080050912 0x148c06e81610f62 0x1602e80c10096 0x1e84056837d10b5)) (q (w 0x2fa4618856f1772 0x174010804b000a 0x1600184610182 0x1ee419785d31395) (w 0xe5c6ae416190b6 0x19c439980f709e2 0x58406e88370972 0x309452e80ad08c2)))) (q (q (q (w 0x17406080030096 0xe00280210596 0x12a002c11309d9 0x348a02ec003192a) (w 0x72472a822d019e 0x148c52e8635059a 0x12c0018287053e 0x258c06687b90956)) (q (w 0x9b402e80d501b2 0xa1c3b7804b0fba 0x2a4166405d8006 0xa7c52e86351caa) (w 0x12ac00182870096 0x3341a787b905e6 0xa1c3b787dd065e 0x22bc36f804b0006))) (q (q (w 0x1dbc6dc405d80ba 0x1f741448003050e 0x18a400182870ede 0x32ea02ec05d015a) (w 0x118402e40a98aea 0x3640ce859680bb 0x44e1af8a228183 0x5ac691416193fa)) (q (w 0x31d40f080d5019e 0x297a0cec26d065e 0x334001405d80ba 0x74626c8d328353) (w 0x7d62e98cff1929 0x1c842c7807b0ea1 0x3adc6188293066e 0x171c02e87f70a06)))))) (q (q (q (q (q (w 0xa1c025829f059a 0x1ee23085cd0006 0x109423081d30561 0x10942308b0883a7) (w 0x1ec11cc1d30417 0x349a03dc05d0f8e 0x86c06080c90f12 0x306067806b02d6)) (q (w 0x196c3a387850505 0x86e180828b0d86 0x9d607b80c916a5 0x2ce423f871908f1) (w 0x1ec025830108c2 0x1eea03dc0030352 0x38f411ccc8f0472 0xb3419b83548507))) (q (q (w 0x74c4c980c5194a 0x2b40e5847f08c2 0x1f843dd83010506 0x12c1368287053e) (w 0x140c001805d07c2 0x6a403d8c8f0472 0x174c19789dc80f7 0x31fc49c8cd88353)) (q (w 0x2b20e5c5d3065e 0x30c42b781cb1772 0x12c001805d10b6 0x74e03d8097109e) (w 0x36b41668c791d19 0x209c317811709c6 0x1f9c612857b176e 0xc143804b053e)))) (q (q (q (w 0x1ec04b884f0fba 0x8dc06c819c822f 0x72c4f1832f18ea 0x45c056826d0602) (w 0x216c02580030a46 0x1ec0e9885100ba 0x45e5a980f680f7 0x12a0cec8470d51)) (q (w 0xf8403d81cb8f9e 0x1b3405641d380ba 0x17400183e103a6 0x176025807b01ba) (w 0x74e18482130be5 0x17403d8e770095 0x8e604b88628427 0x25c445083c915a9))) (q (q (w 0x12f425f82331166 0x32c42a481f50d96 0x174c06e830116f2 0x9b4556819c83eb) (w 0xc29181f4833b 0x2b410982390096 0x72c02ec07b00ba 0x77c6c040ad80f6)) (q (w 0xdb42bd8c25015a 0x351436889b9089e 0x12c400181bd064e 0x18bc3f385b718ae) (w 0x17403d804b01ba 0xa1c14f8c25059a 0xe02e804b0006 0x2142025c2cb0041))))) (q (q (q (q (w 0x174c4ef405d899e 0x10b4073845680f7 0x6f61978c76815b 0x204a0e5cdf71389) (w 0xd120efc8051906 0x1ff415d41f58652 0x30a46e08a4300fa 0x26246ff8a4501d6)) (q (w 0x51c13c80030f9a 0xa0e31a88108427 0x171a144ce9915b1 0xa0e2f5828308a6) (w 0xa2e3ca8a550e09 0x1aa2147c3cb0b4d 0x2ce430b42958bb6 0xac640985d3132e))) (q (q (w 0x712165c2e50bd1 0x314c21c41c5809a 0xb7e36989ae859b 0x3a9a14bc2970041) (w 0x16e421e42e189c6 0x2cc56c807085cb 0x2ac0238cc685d3 0xbae2998081125a)) (q (w 0xba62998cc705d1 0xbb67528a6b0e21 0x13c05987df0285 0x2eb2184c08d008e) (w 0x2e445f983670c26 0xcde0a3864300fa 0xd4a1a2cd850781 0xd1e68e825b05f2)))) (q (q (q (w 0x93c0a3830905d1 0x2c041a78353064e 0x122c3d88003068e 0x1b5c35b840d0f2a) (w 0x12044058487080a 0xc261ba803e85d3 0x309a0a0c4150281 0x18821a3c55d18a6)) (q (w 0x1aa21b3c5831952 0x13845ec43779162 0x118421283d086fb 0x15466e8a3e8713) (w 0x37421888131152 0x8400188090f9a 0xb1c10943958f62 0x20c1ca87ff072f))) (q (q (w 0x100c1ba8bcb0f2a 0x202459084f10f62 0xe5640180210006 0x34c06e87870ffd) (w 0x22ac67d833c8783 0xe5439f87330cf6 0xeec1e08c431016 0x200c00188090042)) (q (w 0xcf46128616867b 0x11ea1cac3891022 0x2bdc10480871512 0x1f343178da917b6) (w 0x12a41c488030776 0x1ffc19e86170962 0x844088395058e 0x82457240878712))))))) (q (q (q (q (q (q (w 0xd3c1938d970c5e 0xb1c3ff8087086a 0x185c25b86d7072a 0xf04621833d0962) (w 0x8440187cd1016 0x21e40883bb0712 0x3dc3638caf1995 0x22ac53d83c11886)) (q (w 0x8404386df0dc6 0x200c1dd88111016 0x21e00188090712 0x288c2fa8b5310ad) (w 0x202c363844f1922 0xcf665783750776 0xe561d380cf172d 0x11121eac3bb1016))) (q (q (w 0xcf41ea8897080a 0xcf600188090602 0x34921ebc48117d9 0xe5408b43dd896e) (w 0x19ec47b83dd1446 0x32bc19e87850f06 0xdd41eb83bb1016 0x3da08bc0031012)) (q (w 0x1ccc1ee83d507ea 0x45c38f88ab0cf6 0xeec405837507ae 0x204404380031012) (w 0x82043c3891006 0x291464d411794b2 0xcf631782c704f2 0xe266328e4d1b49)))) (q (q (q (w 0xe561d984d708e9 0x11c41eac4df1b49 0xcc56e828a87bb 0x34c0738711005e) (w 0xf743f88c891a9a 0xd7404384e70006 0x204a073cb3915fa 0x138c409428b94c6)) (q (w 0x9f613e802087bb 0x4721f4cc131385 0xc40483750782 0xc041f4442d8042) (w 0x11fc1ba842d0962 0x202407388031022 0xf72217c4b10006 0x173416387ff0862))) (q (q (w 0x202421d84271b4a 0xe221eec0210006 0x10c45878813064e 0x202416385c50ffe) (w 0x14a21cc0210006 0xbb41748135026e 0x70451288b1024a 0x51c10989ef0ffe)) (q (w 0x12c400188090f9a 0x10e4201848b0f62 0x2ec37486d30e66 0x2d4c52a871f1156) (w 0x113c511805500c2 0x122c24383af1152 0x10b41ba8bef0d8e 0x841e08c4307ba))))) (q (q (q (q (w 0x12c400188091016 0x2ee1fa88a880c3 0x33c327836f074d 0x121c05d80d717de) (w 0xc041ba83d707d2 0x121c05d80f5026b 0x202c1ba83d707d2 0xc0425880031012)) (q (w 0x17542408996826f 0x10bc09b80608383 0x39c40180871022 0x4741bf82b480c3) (w 0x121c240812a826f 0x27946d283df1016 0x2592095c48b0f62 0x16cc0e942139aca))) (q (q (w 0x22ac49a88b3112a 0x30a20e9c6df0dc2 0x24c2098abf15b2 0x93c12b8795028e) (w 0x359c10481d306a6 0x1f3440583df0dae 0x122c3d884870902 0xc40482130ba6)) (q (w 0x2954069896e83a7 0x369408281350176 0x84c19380df03a6 0x202c09588130c2e) (w 0x122c3d884870902 0x200c001880906ea 0x1ffc1cb8a548177 0x204c30b85491152)))) (q (q (q (w 0x200c001880906ea 0x51c66e8e2c81bf 0xebc02a8a550806 0x4ae1ba87cd1152) (w 0x2041df8c290389 0xb8405580b300fa 0xd3c1a98327049e 0x2d4c657871f0dd2)) (q (w 0xc40487cd00aa 0x20241ba8a0d0126 0x295450640ab8006 0x200c001880906ea) (w 0x51c055413581ce 0x369409584e9026a 0x1b1c51180df13ca 0x202c05d80210782))) (q (q (w 0x18404380031012 0x121c24080e71006 0x2ae408848b0f62 0x2bdc2748a8b0269) (w 0x1a146d2822d0256 0xf0406f86c713ca 0xc0418282f90042 0x1f3440580ab05e6)) (q (w 0x200c04380031012 0x121c240847f01ce 0x2ae408848b0f62 0x185c21683010561) (w 0x369440189e5092e 0x37e3178c648177 0x298c4098201064e 0x200c04380bb0602)))))) (q (q (q (q (q (w 0x4ae40880ab01ce 0x4ac3ff834301bd 0x2ec1808a631026 0x200c40880ab010e) (w 0x51c5e6412b81ce 0xa6c3ca82170442 0x36b43ff85bb0076 0xcf430f8bdb064e)) (q (w 0x202c2c0862f01be 0x185c09b403b8f9a 0x4ac01083c10076 0xc40480870176) (w 0x2044073880300c2 0xc9c11f403b8156 0x160431780df0c3e 0x2ee4018c170c2e))) (q (q (w 0xdd4095c30d069d 0xcf431187ff064e 0x20243e685e30c5e 0x2ec6d2828b0006) (w 0x2ee01088030782 0x175c01288af06ed 0x1ffc10486df0b5a 0xd0c6d6834f1396)) (q (w 0x202c3178389064e 0xa2c00188090f9a 0x10d43d888030176 0x39c03080ab0076) (w 0x82012c811010e 0xd0c726403b9426 0x370c1838d9a80c3 0x2ae18a8020810f)))) (q (q (q (w 0x8205dc1850041 0xa1c142413582f2 0x5e614c8020826f 0x820c2c89d0041) (w 0xa6c01041c5858e 0x85e14e802083a7 0x820bfc17f0041 0x9ec010423f84f2)) (q (w 0x9ee187802084f3 0x82142c3110041 0x61c01041818302 0x62e0c58020830f) (w 0xb3a145c28705a5 0xa1c0c64299850e 0xa6e143831e831b 0x8214ec3190041))) (q (q (w 0x24f401042b1862e 0xb1e50b8020856b 0x82167ca4f0041 0x262401042d3944a) (w 0xba646c802085c3 0x82176ca450041 0x262c010430d8e5a 0xc465618020861f)) (q (w 0x8218acabb0041 0x2f9401043179606 0xc7e4c380208633 0x8219eca690041) (w 0xa1c67343778fd6 0xe5e67580208713 0x821dfc9a10041 0x24a401043c199ba))))) (q (q (q (q (w 0xfd6593802087bb 0x82216c28719c5 0x2bdc010442f9236 0x10f648e80208873) (w 0x82222cdf90041 0x36cc01044479896 0x11c6316802088a7 0x82239cc990041)) (q (w 0x2acc010447596ae 0x11ee628802088f3 0x1b22288c5cb0041 0x15ac0104287850e) (w 0x15b660f80208ad7 0x82287c50f0041 0x2dac01041bb8376 0x73e0e780208b0f))) (q (q (w 0x822c4c71b0041 0xfdc01042918522 0x3ac07287288043 0x16466c88ab487ef) (w 0x164e2f282790b85 0x165613c827b03a5 0xb3622f84250599 0x4b2124c2f90491)) (q (w 0x1b7c37188ab14f6 0xd3c7598d66825b 0x12e436b8a23025a 0x359a2cbc4890906) (w 0x38941a78eb316b2 0x2d422cbc5971ce2 0x235439f8b0d1a36 0x3acc338867b1c4a)))) (q (q (q (w 0x333409c45af9cbe 0x223c276847f0392 0x16bc39f88911642 0x220c0968ce10cf6) (w 0x16ac67e412d818e 0x123423584c08b57 0x12162428c708983 0x378a251c1490945)) (q (w 0x135c30f45af8422 0x12045e945b38bc6 0x17d42f9887b090e 0x346c51145bd8ba6) (w 0x31d22e2c0cf13fa 0x17c22e5c26d05fe 0x17561978c750b5a 0xde45d389f512a9))) (q (q (w 0x179603586f10c96 0x17940d5826f01f5 0x16f207dc0cf0192 0x1b7c37088d51166) (w 0x22841e4855884df 0x34722dec3010bea 0x23dc18545e597c2 0x16f43c0878312f2)) (q (w 0x6ac5cc86af0ebe 0x3ec0b2826f1cbe 0x3ee18085d300d6 0x2e9a137c19f13c5) (w 0x3243368b8f0186 0x5ac22c8a8f019e 0x30e42a826f01f6 0x14a2137cb950d09)))))))) (q (q (q (q (q (w 0xc2e4d685ad193e 0x2c222dec19f1c21 0x35642cf45fb8852 0x3acc27a45fd9502) (w 0x14c227ac34f1cbe 0x15743a8453184fa 0x89a257c4af1d1a 0x235a113c429084e)) (q (w 0x61c290404f809e 0x10c443f44278ac2 0x18460638ce08c1f 0x16470c461794f6) (w 0x19dc34f8ba68c3b 0x240230ec61d0c9e 0x187e46a88ab0972 0x316a316c6c51b49))) (q (q (w 0x33b431646518c66 0x2ac05d81d28c5b 0x194e0c381d28177 0x2f32337ca4d17f5) (w 0x3272345c3c100fa 0x13641ea468f95e6 0x186e254861a87ab 0x10ea352c0cd0f61)) (q (w 0x10945fc84df1d3e 0xf5235bc80f08c2 0x203c230842507a2 0xf54141845687ab) (w 0x203c23084250d6e 0x39c23081de8507 0x1ffa0efc80f0506 0x77c40887191aaa)))) (q (q (q (w 0x2ce424f843508fe 0xa0c40780e7100a 0x77e65a839e81cf 0x3a7a141c097101d) (w 0x18a468989830b02 0xa0c40280250f9a 0x334174439f901e 0x202421887ff0c6a)) (q (w 0x203c01288030006 0x2014073839f1026 0x3684401439f8506 0xe7c3d884ab01ce) (w 0x203c1418805004a 0xa0c40280250c6a 0xfec2ce4283901e 0x157448c8e9f07de))) (q (q (w 0x4e440786350506 0x204a1cfc0e71006 0x1ffc14184b10a92 0xe7c40880e71006) (w 0x94402828309aa 0x1a92073c80f073e 0x1444269862d0292 0x2014232828301ce)) (q (w 0x18ec407839f004a 0x203c1cf8025100a 0x39e31a8918804b 0xe3a141c41909f1) (w 0xe7e2318a1f1532 0xf565a6822f0a51 0xe7e00183b3073d 0xd161f183010689))))) (q (q (q (q (w 0xece3bb80031b39 0x369a1f1c4c50eed 0x12c52e43f187e2 0x14340b1831e886b) (w 0x3a5a154c2a90b62 0xd3c4d58b4d00b6 0x19e436f879101ee 0x37436888af0da6)) (q (w 0x2cdc74b405b865e 0x23541a789ab0a2a 0x1d2c3a086e90cf6 0xaa406e832f055a) (w 0x22443e2832f00b6 0xfd406e888310e6 0x154442c86050ba2 0x10d424e8c3b121e))) (q (q (w 0x12c4e9405b8c72 0x1fcc22988908553 0xd3c197849d0552 0x1fcc24e8452863f) (w 0x3b3c25f857688a7 0x224419785090baa 0x1fcc187822d08a6 0x22bc06e82f30552)) (q (w 0x380458a87671156 0xc7e179831f0dbe 0xa7418f82a90f89 0xaa442c405b80b6) (w 0x381c6d4405b80b6 0xa0a154c6390692 0x327422787a70962 0x358c36886711372)))) (w 0xaa4448832f1962 0xdd43e286391caa 0x196443e80dd019a 0xa0e24e8c1d0fe6)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2040039),(2,4685968444013859799102),(3,220453289377796),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294197),(15,18790662149),(16,990910677626429492),(17,12102523333613684621382),(18,1376296),(21,515044718533180521813973803150),(27,7231862353554427674757),(29,136901815623732),(30,17047003262),(31,1022627332297918447693611843624),(37,136901614182452),(39,896320791733747847),(44,153937466695687),(45,76472970819350482100084788),(46,1026944425064693846),(47,1333121018260430853),(48,140754602909879),(50,32988100476945),(57,11275468937),(58,15302590611),(61,572025879400980528),(63,8707854109071897665669),(67,9298140911131769929789),(69,1216014784571498502),(71,71938096854073946101915783),(75,2040033),(78,113260906021007),(84,38386973864497126689980463),(85,103915459944500),(86,122060287959187),(88,1477237308465381417),(91,139654687866976),(92,981903479848280197),(93,801735851964932148),(94,1270064574820999191),(95,1040457422635385037),(96,4612163455516917801001),(97,529876724821065464654214897705),(98,136903963369668),(111,140204444344510),(112,436899197472710678),(113,1148548762098712766),(115,1139547610292125864),(124,10478448742390829391884),(125,314474552821523216356222607401),(126,6493974569610130817159),(127,562984041838952484),(132,9298010288047657279635),(133,120410953105555),(137,14610298743469843791941),(138,154489773064237),(139,1121500773102043188),(140,140203706269883),(141,67103057689934427164221585),(142,3579091739247999762454),(144,1139547610896007344),(147,572010485164728375),(149,3210048754888265359382),(150,119995037618713352267440157),(152,1004423673720004748),(153,8228184702363708260488),(154,95119098552372),(155,837769598262722613),(156,139103523110999),(160,1139534415682797773),(168,1153061158020030629),(169,16846127300),(170,37480611536681379645997084),(171,572025878461530165),(172,9224227824150620070045),(175,10939768893),(176,262473817026211139638289022980),(179,562974695184465925),(180,1333121018059104264),(184,68723436609558),(185,10773132750418941878276),(186,10773348923201055662084),(187,732948758531360015135107252228),(188,101167016476724),(191,92919806599220),(192,125905424130100),(194,828757449729155124),(195,125905692565556),(196,120409141018781),(197,125905155432500),(198,774711505958502453),(199,125909249663172),(200,1026915284316102788),(201,14905446627756126642193),(202,3578974624214593904657),(206,6288309585979060459612792408096809),(210,56628540227591),(211,10846928735012546469894),(212,572025879401037879),(213,14906410433264178602025),(221,127008962437172),(222,572025875844210710),(223,819750800968704134),(224,563003286044237884),(225,1035923583082487942),(226,136901614297140),(227,1035927981531652230),(229,38387453520386983046062118),(230,38388006958739093212201021),(231,103365100068916),(232,8265145765950108827744),(233,103366039732276),(237,4686036005155699957847),(239,176476985540616),(240,279256165802983460),(241,7674624745370176069774),(246,9445881510652964102334),(249,4686036000754431860777),(250,1751958533391704108),(253,3984951637365066612804),(256,391847256468676661),(258,1153061709118447799),(259,102266259734690),(261,136904500240516),(265,4685936917166730756156),(266,5172633488774476053746941877870742),(267,103366442385460),(268,1540284404982276118),(269,4612172462716038299684),(270,140753461969069),(271,101717040758837),(275,14161658060),(276,138554371768461),(280,7711175923657333063702),(282,31133566367625808347209764),(284,16710983776),(285,940940827135494306750597283869),(287,12282388532),(288,436896997912526856),(292,1842040974185308206),(293,8818507533770757832839),(308,1153061707439792191),(311,520009945263176617543905237798495042519084),(312,262474420123940274566078980100),(314,218271849029654),(315,101167351906356),(316,12550823988),(317,103916399468596),(318,12013690932),(321,1139534406621782069),(322,139100906020916),(323,76170443977821177584386101),(324,62871005538427247334113413),(325,136351858360373),(326,17114800344),(327,1153051260737855664),(328,76473265994285508910686260),(329,127008962699471),(330,14610393331157719957548),(331,103366442500148),(332,136351858475061),(333,1135011022429847605),(334,139100905775156),(337,180326417072145),(339,1396149973305188390),(343,3800421130838347235375),(344,139100905906228),(345,572017632325853239),(346,140754199846964),(347,125908847100037),(354,9408979025201693687970),(355,846777897297674292),(357,1144052860663316669),(358,8449622216636043550926),(359,1121499673590530100),(360,1878069772278399029),(361,851275997957562420),(362,9371981886633818906665),(363,137453853434013),(364,9298127387684947132540),(365,572017632124321840),(366,15385156547615750807578),(367,1950092727203307558),(368,136901479923764),(369,1135011021490192539),(370,16846094532),(371,14698610845),(372,140754199961652),(373,69520577224711166858862737),(374,101167016550452),(375,235851754471441),(376,21104029996759813225657014609173094408),(388,124832438024648248009343016),(389,4685968447310246895654),(390,9298019301845458190388),(391,1139514621251829812),(392,1031425481684066356),(393,1139514621251829917),(394,124806919127092),(395,118208037281844),(396,140204712501300),(398,1153035866635477154),(400,4381309991438843055628890155687977),(401,123315045764145496264917068),(402,1720444885033271351),(409,38386973832962032418611222),(410,38387896273771052065546287),(411,968387180119597189),(413,1148522920622260386),(414,6789203555527171481652),(418,114859759342599132108431413),(419,1139537714687459534),(420,17114833101),(422,14020966716627682312237),(426,887298196832829572),(427,571996005891846866384056254519),(428,950348591616016516),(429,124804368744580),(435,9445881521099062771887),(437,125358017388676),(439,436900846740561928),(443,1121500773101920308),(446,1153061706769203362),(448,1603350193599430733),(452,9335174023513095077941),(453,126458200178887),(454,123709958054038),(455,126457663250566),(456,126458200121478),(457,1035927981531652233),(458,1148544363515281623),(459,84672462872628),(463,136904298946775),(464,96718751519575756513624070),(465,76473265944715673285705885),(467,1837526928123871308),(469,923326993851793540),(471,3579091736498750930966),(472,932334193106534532),(473,119860593524838),(474,436900847075950640),(475,986377388634980484),(476,119860593524899),(479,101167352021044),(480,9408636703796895031348),(481,7969961829217642086441),(483,436900843653201937),(487,125909249695949),(488,14497235149),(490,115465624213971494951591983),(491,563003285842878534),(493,14093884498192760496175),(494,1153060607525888052),(496,138555176222816),(497,9150598493086072553676),(499,1612345298024915023),(500,37782510954696409709330492),(504,127008761323727),(505,794795287879756293532914458665),(506,140754468184116),(507,963870935705747542),(508,1040449725517127830),(510,932349587209011350),(511,9408807865323961450646),(517,14611532850166615474222),(519,32040076400018327283007504),(525,1026874047126208553),(527,55011880739633654970171446),(529,1837518131762454546),(531,125907236134964),(534,887303695867617333),(535,9408839381174766108724),(536,572013784035156023),(538,139104932405300),(540,9408623198495906701364),(542,103366442246196),(546,1148557009911881780),(547,139100570230836),(548,9408965495159814340742),(549,963856090553565245),(552,77078245444445487419154622),(556,5699666615676201633167319077560356),(557,1333122118241820708),(566,38085775467805539186163720),(567,130307430326404),(568,1148557008301383732),(569,9445872497402972487732),(570,1261109063014842376),(571,1026939476390822045),(572,125906430500916),(573,1148557009911996468),(574,32039854985043496916934660),(578,172884213834880819176954398069029784354845),(592,15975159623998408925225),(593,1153045214564819101),(598,1153060606586618013),(599,69219268309697920373457052),(608,309517049897767611647807569949),(609,279249567927812104),(611,140203236532443),(616,9445881507354093674656),(622,1148554259388358860),(629,1585336894333091919),(631,38388006882169101574660118),(634,6490685541978368007296442041704477),(635,9445746397715736666272),(637,572008835561480233),(638,1139537164662710374),(642,15436906723),(644,1860056471401062422),(647,1139536611752910900),(648,1153058408301518900),(649,1265555480454397960),(650,18790801415),(655,69219342092158518741434525),(662,124825649622825273462874167),(663,1878069768050090020),(664,86321730314292),(665,15436669071),(670,77380661434337277001351325),(671,4686035998007800348727),(675,118209781784673),(676,572025878461734967),(677,1724939137335443543),(678,11363649245956354228265),(679,4685936895723636596744),(684,1639370194458083372),(685,130855843766437),(693,8449626711987856973876),(694,125909249400884),(699,1648378493358686254),(700,1648386740299874350),(707,116010826104884),(708,127008962355252),(709,140204511453359),(710,1144045712428351662),(712,1153060608197296316),(713,1148542163887808564),(714,102815344336948),(715,314468810091793610395288412189),(717,123709958054086),(725,563003286044172317),(727,1603336999258169389),(729,1153061708313092311),(730,572010484828921904),(734,4686022494356817502249),(738,7139670653093636008755176923086854),(741,279253417023741974),(754,67299307009266404275240643420846669868),(756,1144052860663316666),(759,2555893127110045134517148888711244),(760,572024230267813943),(763,936844940499099788),(765,125358822285444),(766,77380661434355422500200610),(775,76170812710020873307480119),(776,1788082989532782621),(777,120407261945996),(779,1896233702019899421),(780,1157563659545428159),(781,923341288442667153),(782,1012666085185268323716849352708),(783,15237582622516415488022),(786,140203236532407),(792,140204444491933),(799,213856219611140),(800,193520556802065),(801,121509860581509),(802,176478126571537),(803,8523409190731657134287),(804,1751958533056086060),(805,222652312633348),(806,572024229194088508),(807,224851335888900),(808,140202833731774),(809,1031427680707649588),(810,139648446742581),(811,633896634412146261481529671855),(812,139103723774005),(813,3547445),(814,137454121574547),(816,3318031),(817,3481873),(818,2695441),(820,31133566412661803815411720),(821,43985028694024),(822,3173083187703512612868),(823,3456759795133839690623293922477205027643506692),(826,436899745416683537),(828,3514649),(829,3547417),(830,1144032512986611838),(831,122060220711062),(832,3350811),(833,7181353014),(834,32039854985043497118449708),(835,3547421),(837,631411987924174739402013057076),(839,1788082987385102340),(841,3252519),(842,563003285104361501),(843,3350823),(846,17114554531),(847,3481897),(849,3547433),(851,436899746759098376),(852,1783483730447679532),(853,1751958535203831884),(854,1819512527466643500),(855,1842030525603495980),(858,121332028120386467543837097988),(860,136903627415685),(861,886403153092134329877170602060),(863,38085074455495893823635532),(864,1333121018595975206),(866,1153045214162165920),(867,53332153065494),(873,3547447),(874,1806001730732277836),(875,1824016129241759820),(876,140754603163823),(877,14610393321811267543116),(878,828762948495523990),(884,3547457),(886,99135606872476204293734404),(887,3285317),(890,3318109),(893,1139541562978214096),(894,3481929),(895,197367706468360),(897,1801489334743490578),(900,1878068121400131634),(901,4686022485557973049373),(902,80273342496875),(903,12282208403),(905,1026900988382969956),(906,175925887311889),(908,572025878327296055),(910,1544804499565822014),(912,1134987379439861884),(913,1143994578694602878),(914,32947139726638968994381852),(916,963850593599782998),(919,819735405523927094),(920,1035908187637710950),(925,279253416688271382),(926,1008886589873487968),(929,17181909217),(930,3449189),(934,1071983720074371111),(936,1062975421309206734),(937,3481959),(940,32947139744644019507281964),(945,139102650925213),(946,1153045214363574432),(949,657604719426961424),(950,1860053722890649650),(952,13209454080476299665487),(955,136354073264332),(956,3948067158065498464297),(964,562974695184695304),(969,2924897),(971,1148555906038071348),(973,262474420308416722502429237252),(983,139103053307932),(997,1153060607593250989),(1000,314468810091802611546893508612),(1001,139103322087600),(1005,16980386007),(1009,1945624866401779772),(1010,16980582615),(1012,8301823051074750234764),(1015,9445746397716005191887),(1016,136904097587350),(1018,1711498158918287413),(1020,1148541614803321039),(1024,1153060607324987597),(1030,968389382498730167),(1034,7139715221655244075065078522167324),(1036,3911115110478942478342),(1045,1153060608666992797),(1056,37480611536681379444654108),(1057,906280312266797301755026128942),(1058,1153061709319880919),(1060,136349240836228),(1061,14497120403),(1062,436899746759081992),(1080,1387177408666705956),(1085,14093884496543895789647),(1090,180325276221481),(1094,99140108531157698039382057),(1101,2892057),(1103,16778936483),(1104,1711436586065690677),(1105,1720444885033271358),(1107,3416421),(1108,423386198426435592),(1109,3383639),(1111,3383607),(1112,1396172513025081391),(1113,3416445),(1114,4612172460519632535612),(1115,1589839396126687324),(1117,4612235513113774637133),(1119,11806393618973935771654),(1120,130857387319462),(1123,180326685523973),(1124,12655038443398636167190),(1126,16846127320),(1127,1153060608667255000),(1128,1396149973036736534),(1129,463918595073040422),(1130,3383679),(1133,1148557009912430812),(1134,1612349146651205702),(1135,563017030408970281),(1137,1148557009912299708),(1139,4686022494356415168604),(1140,210562987049040),(1141,9445881510652762488994),(1143,38085074311363111414013996),(1144,1148519072331514006),(1145,1148536114828992690),(1146,1148519072331612310),(1147,3514721),(1148,1540300898462031959),(1149,1837528577726980174),(1153,51509735027125421705989895565921632260),(1155,9445881522749269713084),(1156,1585447395251560456),(1157,1720444884831944759),(1158,119696643221691613122756637),(1160,14497276100),(1163,1860020734655873062),(1167,9445795937860856701104),(1169,15101255837),(1170,3449175),(1171,1603336996103946245),(1173,139102718148765),(1175,628945781760990156851004973196),(1176,1860043276791988246),(1177,9445795929614452318384),(1181,119688342114800850189107244),(1183,16980336856),(1184,3383655),(1186,1720444883154198590),(1188,1035947775090065607),(1189,855784546460033047),(1191,140204713124047),(1194,12102523333613012975620),(1195,3121509),(1196,15385147558008279416877),(1197,32988570238984),(1198,175930249445405),(1199,436900846270488598),(1201,1396185707164614694),(1203,571990141716283430),(1204,572025878327312444),(1205,2629929),(1206,1144052860663316655),(1208,33551602663466231273193518),(1209,1013430327178879126),(1211,3137879),(1212,3449161),(1213,436900846270709768),(1214,1072113504749881067125931802632),(1215,436900846270726152),(1216,262474420308376188456381071364),(1217,9445881522747390787746),(1218,38387896201690914952200230),(1222,3449129),(1223,14094467165),(1225,16711868600),(1226,162730942472230),(1227,4612235510914550038588),(1228,4612235510914415722556),(1229,1855551774141546556),(1235,139102919516317),(1236,1031446924644434117),(1237,175930383720496),(1241,4686022487209388245054),(1242,222654661443588),(1244,3514711),(1245,2810167),(1246,1153060606586519697),(1249,3579091739247999860806),(1250,1396185707164639270),(1251,23689936956),(1252,436900847075967036),(1253,563017030140674077),(1254,9445804942310728138925),(1255,15237506057473788264470),(1256,17181909207),(1257,139104932864184),(1258,125909249327237),(1259,1148556458747240655),(1260,1148555905367113890),(1262,563017030878871612),(1264,120411020517526),(1266,17114554525),(1268,255045270354460631542750691368),(1269,572010484828921909),(1270,136904298913976),(1271,936844940499099784),(1273,3514697),(1275,1148544913740849359),(1276,18791718920),(1277,16711950520),(1278,218254266122244),(1281,9408839379524223475862),(1282,6003845798770920023015486570676228),(1283,1017933926738911410),(1286,43985162911752),(1287,10920927384338228887560),(1292,8449347462419258081413),(1294,31133566403654604560826376),(1296,15385147566807593812028),(1297,1783483732595425356),(1299,562984041973194790),(1303,1143993478645817425),(1304,1148544913673683120),(1305,141303955308668),(1306,22542538801174),(1308,139103590695076),(1309,1135030266232430748),(1310,13135667103081949831245),(1315,1117010917370028164),(1316,1860056471401062438),(1317,136903627784388),(1318,51509735027116656698627264127892078596),(1320,34087612104721),(1321,1153060608667254980),(1325,9445872514449094074537),(1326,16980582584),(1327,16980582616),(1328,572008833749540902),(1329,4686035998008136097852),(1330,279253416017051656),(1333,990895282853224595),(1334,216195324652470280),(1335,1860043277261791270),(1336,124830114095222515898785879),(1337,1148555359906676919),(1338,140203706245310),(1339,175930249560093),(1340,153935319212039),(1341,3449113),(1347,14497235037),(1350,8781681617762845589669),(1351,18790817814),(1353,1071983720075542734),(1354,56630687752199),(1355,1540300897656692758),(1357,38387490413869084560539692),(1358,7969939265591651565623),(1359,1153045214430691535),(1360,1071983720276615343),(1361,314474552821487180410968842286),(1362,9445746397715736682656),(1363,9445746394417134690464),(1365,140203236565127),(1368,140753327751217),(1375,67102135271651103778979985),(1376,138551150108828),(1378,67103352950414751847989380),(1379,1603336999258103813),(1381,60150848751903525773131908),(1382,8301827554674377588872),(1383,8117414159882596360325),(1384,1612345298226176038),(1386,1711437685778513980),(1387,8781650092566125265041),(1388,7674638256168252850309),(1389,4612172441276031361046),(1390,76170591772475986719899784),(1392,1720444885033402430),(1393,1135007172124975158),(1394,9445881505702812680354),(1395,1135033560404377661),(1396,175930249420817),(1397,93701196901639459355156502),(1398,1130533264211607716),(1399,9445881505701738938530),(1400,8412697201092008231062),(1401,218256749289476),(1402,13208364209366676987945),(1404,15975164124848787365896),(1406,16711868612),(1407,1441220602986995729),(1411,9335043388883439165585),(1412,125358822801540),(1413,13134545706772720951337),(1414,1585336894333083677),(1415,93694961032856001847541764),(1416,170428463505427),(1418,27179327494),(1420,1153060608197230779),(1421,8117535719684710203400),(1422,436900845599203336),(1424,1585335794821480477),(1425,108313439338637),(1426,139104932782237),(1428,13208332681418425950249),(1429,125908846674053),(1430,17114800343),(1431,999917328870719671),(1432,136354408882380),(1434,14811038588914363713847305),(1435,14094708658021262041135),(1436,16711909591),(1437,13023973324872827199510),(1439,1400689311288639550),(1440,8412706204990915739805),(1443,1711436584052031547),(1444,136349911851069),(1445,136353871487108),(1446,1720444884831576111),(1447,1720444882952527919),(1449,26642366473),(1453,119696643221691613122904093),(1455,1639378441399271473),(1456,140204712845519),(1458,140204712902846),(1459,1373656166504710220),(1460,1396146124343336982),(1462,210564999929897),(1463,15053115181229429989463),(1465,14020088501504192159789),(1469,9371981930071911170222),(1470,1144037465621446861),(1471,1396220891536703526),(1472,1148544913942167758),(1473,1603340847884836932),(1475,210015244607582),(1477,626464158473056429477840691340),(1480,14765711556),(1481,7674764365205163180177),(1483,224855966539780),(1484,175930384293947),(1485,14765711429),(1486,1477234009930588168),(1487,234202575329607684),(1488,108312969494662),(1491,1333122117302255623),(1493,162730472685573),(1495,1148555359436914878),(1496,1026940576305135822),(1497,140203236311206),(1498,14094897809208564785231),(1501,9445881514501657575622),(1502,968378385771675814),(1503,139103120875677),(1504,14093884496543492988990),(1505,9298167939327409668252),(1506,140202833838225),(1507,1747456585514975276),(1508,2941239),(1509,193520556818449),(1510,932341890627543180),(1511,127008023109777),(1512,140204712886460),(1513,32947139744651717431099436),(1514,4095636594410358423596),(1518,175930383761463),(1519,1819512527466668073),(1520,14942434715138039472204),(1521,127008761110703),(1523,981902380337037398),(1525,16711868509),(1527,6308945927),(1528,4685936917164583174191),(1529,125908847091845),(1530,4612122901679794528278),(1532,136904097587398),(1534,1144052860663341242),(1535,139103724937380),(1537,1720444885033402462),(1538,140204444491960),(1539,589328980125787105439928926342),(1540,139103322177732),(1541,1153060609606852828),(1543,3800466180030908203016),(1546,8486475169637499846790),(1547,37782510954696409709248534),(1549,14765744324),(1550,16980582625),(1553,129757876101284),(1554,17114800312),(1557,118761685827734),(1559,1148557008100360354),(1562,33249260510085932839911446),(1563,56630687752233),(1566,972895730301067399),(1567,1603340847884836900),(1569,563003285842878486),(1570,1711543788650594349),(1575,1153061707239112879),(1577,125908712800453),(1578,8301967182757513920662),(1579,1153061709118496990),(1583,140754199961769),(1584,125908847050885),(1585,1153061708313141438),(1587,1139548160517439645),(1588,140204712960188),(1589,972895731106570390),(1590,139103590449315),(1591,67103315912816914985099409),(1594,279256165937201174),(1595,562984041973194774),(1597,1612420065151172678),(1598,572025878327255069),(1599,1720444884832075831),(1600,34088082022438),(1602,9408852906269715611783),(1603,999917878962151559),(1604,136904097587335),(1605,1040453574143393927),(1606,16711950552),(1607,16711950551),(1609,1396185707164614678),(1610,1396185707164639254),(1611,8781690558432586162184),(1613,9445881505702342918306),(1614,18790662161),(1616,999917328870793351),(1617,77380661308244735987212496),(1622,139102919524548),(1623,188023401275411),(1624,1396185709312139317),(1629,4685968444013859700798),(1630,7563957791726800871560),(1631,17114833071),(1633,69521425955105635693084806),(1634,968375087236694163),(1635,126457864577158),(1636,1148518522240155798),(1638,140204712960220),(1639,162730472669201),(1640,139103322169540),(1643,999917328870719511),(1644,175930249560117),(1648,14647975850252555231250),(1652,15385147558008749203492),(1654,1153045214363582624),(1658,140202833797270),(1659,136351858475049),(1660,1153061706232332450),(1662,563017030140936221),(1664,12349366324),(1665,1540287703248683030),(1672,1148555359436914863),(1673,1148557009912447198),(1674,14094852773212156780599),(1675,314468810017979606455237853228),(1676,15235514564),(1677,193520556818509),(1678,871547570499917315161912098860),(1679,139104932520105),(1680,123323420585954960468557902),(1682,193520556818511),(1685,8412679160296561352741),(1686,1134986279256858705),(1688,6247229764068414440926157362839558),(1690,1148536114761842854),(1693,1153060608667254963),(1694,136354543149262),(1696,14610298741271156154444),(1697,77078245444448234050519202),(1698,1396163717401862197),(1699,8523251547150365147271),(1700,130857387704455),(1702,1121522765952377038),(1703,1148544363783618662),(1704,26374217734),(1706,15101255863),(1708,105016045478050),(1709,1315079681447624741),(1711,9445746397715199426717),(1712,1842030525804879918),(1713,15237402456538739040278),(1714,15237582618667923464254),(1715,1819524075560099884),(1716,14020088496555651866684),(1717,193520556802125),(1718,193522435891277),(1719,7139717697535322627802981325979692),(1722,1711436586065633325),(1723,732949363068065805943653335046),(1724,208915598762037),(1727,1022421581300023446),(1729,77380403053827704187617437),(1730,1711436584253612092),(1731,140203236565190),(1732,208924121587765),(1734,140203236565158),(1735,13208364209364596613161),(1737,175928102076445),(1738,855785096552431751),(1739,1819512527802261548),(1748,140754602934447),(1749,117658213859381),(1750,140200551743650),(1751,1819512527668027438),(1754,1603338098971279396),(1758,9445872513895646904477),(1760,105015642783906),(1762,1013423728363749521),(1763,1387164214124494893),(1765,1008906931979452512),(1766,1035951066040688711),(1767,4685936919365754150934),(1769,77078282337941328869294242),(1770,549700692219197857197966205078),(1771,14094753694022032130095),(1773,1153060608197492942),(1774,1860056473280561207),(1775,136351724003460),(1776,828762948696924326),(1778,101717107875892),(1779,16644177929),(1780,127008761045158),(1781,8486511197877111808041),(1782,136354543165644),(1783,1139534415548506272),(1784,140204377366732),(1785,1139548160047980764),(1789,1720444885033271343),(1790,9408978992213727133853),(1793,470472832268456805746699124823),(1794,21104030004188964766253810777286197294),(1795,1148554259522642124),(1798,127001042673703),(1803,108202661326193491427246103),(1804,27447959558),(1805,1135007721545826428),(1806,31133566489221897969254408),(1808,1135044009791570044),(1810,1265581320789745743),(1811,1121497474499854390),(1813,262474421489161483201370275844),(1815,1153061709319962807),(1816,1117024113858846924),(1817,8523220015354763034774),(1818,9371765713852779126825),(1819,1148540514217672758),(1821,6493961058811382956168),(1823,32038674262801896899411984),(1826,8818399452329718177942),(1827,279245719435616264),(1828,837764099563708551),(1829,14906410421715883859997),(1830,140754602909886),(1832,1148548761762848891),(1834,9445872497402972487837),(1836,193520556679197),(1838,140753327480999),(1839,175930383654953),(1840,1130507972356915350),(1846,67102135271651103980306574),(1847,1337625720755109926),(1848,1445725305884565583),(1849,52894415723250505335914540),(1850,175925551816745),(1851,572025878663061559),(1853,9408979010358152020125),(1855,1148557008704413871),(1856,77380403053827703516528797),(1858,1022421581367271574),(1861,1144014920800567422),(1866,14906410433264178659372),(1867,477415098693165062),(1868,102266460979345),(1869,436899746087575560),(1872,139102717714579),(1881,175924880678941),(1882,139103053660188),(1884,1819512527667970077),(1885,125358352932996),(1886,175926021578769),(1887,8412634140247971733645),(1894,855784546461073543),(1898,1040435979809603719)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2733144 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16c1418c1d10b1 0xa942108d0280b7 0x2a7c5f342839206 0x24fc60488cf07a6) (w 0x4e442c863708ca 0x212202dc05b093a 0xa96012806f00da 0x18fa154c0691c8d)) (q (w 0x180a18fc0d501b2 0x157431a851b0b6e 0x106020866c87a7 0x1d2c351879b141d) (w 0x1ac41585510a1a 0x214c280863510aa 0xbfc3dc816b0006 0x108617982f505fa))) (q (q (w 0xf4c2c881510859 0x54631a800318d2 0x54442880cf0841 0x36aa1e9c1c905e6) (w 0x2e9c4da44218956 0x1d2c37486a30356 0x182442e85510a1a 0x1404067842111c6)) (q (w 0x21540a888511a56 0x18d40e4800310a6 0x1a8c5d383a082a3 0x1544529442d8dd2) (w 0x1d2c5858c3f06ba 0x20b46fe885d085a 0xe244288d2b046a 0x21540648dab0956)))) (q (q (q (w 0x72400188530fba 0x5460a883d30c6a 0x157429084370b8d 0x3074427841b01ce) (w 0x8d631a81510392 0x29e425588bf0f71 0x1a8434f86790dca 0x20b411a816308b6)) (q (w 0x54420d82e901ce 0xc42988550392 0x54660e884f0c6a 0x8d66058a5b1bb5) (w 0x9431a84210569 0xa543b642b582a2 0x78457986df02de 0x21740b7cc75069e))) (q (q (w 0x48419383ef058a 0x6bc04c8585049a 0x10742148359044e 0x2154116825d087e) (w 0xc42985010fba 0x20b41368851019e 0x11bc2b184351a3e 0x18d43008151004a)) (q (w 0xc4c6d54099856a 0x54401284350fba 0x78615a86350c0a 0xb1442e832f02dd) (w 0x89c2c2812107de 0x2c09b85c3083a 0x7fc116825d0132 0x2154300856303c2))))) (q (q (q (q (w 0x214c28085050fba 0x18d442880cf0006 0x10d468f882d04da 0x2e0a88025056a) (w 0x23543b689450e05 0xd3c06a86df000e 0x177442e832f18ea 0x1404067800b0ba2)) (q (w 0xc42981a510a2 0x10d41368c1d109e 0x5440128d1f105a 0x8b44da8dae800f) (w 0x33c17f87b91caa 0x9b40d28235000e 0x1f7442a82b5086a 0x20b400188530c6a))) (q (q (w 0x1e0a880251a3e 0x7c4012400b90b2 0x4de0c080248133 0x1cea0a8cbc91651) (w 0x15842d1416f8332 0x74626f81d08303 0xd4c19582550d5d 0x78672f8d61069e)) (q (w 0x214a0f8cb3f11a1 0x190c09842358006 0x714602413189c6 0x1fa40418dec852b) (w 0x4ea08dc11b0122 0x177448342b5811a 0xbfe3198ca2858b 0xe261aa80970fe5)))) (q (q (q (w 0x7021e9c6330e85 0x2ff421d44219b0a 0x227c2308203051a 0x17ac1aa8203884a) (w 0xd5410587f2886b 0x714680420b8e52 0x1be43ea88a71616 0xc39880b1186e)) (q (w 0x82c389835506ba 0x19c3b544539092 0x2e8402a81eb04ce 0xd54229802502ba) (w 0x374236872088b7 0x10dc237872f11b6 0x1fec317828d18be 0x114c012820b0e26))) (q (q (w 0xd543f980030e62 0x1ce45e5443788b6 0xe7413386fd0ed6 0xd741b5837516f6) (w 0x1cc4229802503fa 0x116c1aa87f30006 0xe2439e84b90c16 0x7a20fec4370416)) (q (w 0x1f5462f82c90b32 0x393406f8c528417 0x8043fd83270c5e 0x57c28d85510352) (w 0x1c841aa84350e52 0xd6c5d081fd1472 0x146c1aa815d0416 0x5765d0835b03fa)))))) (q (q (q (q (q (w 0x2c42e882d10df1 0x27442198729113e 0x3ec3fd862f051a 0xe2439e835d0e1a) (w 0x1c8400187310a0e 0xd6c28d85511472 0x940fe83551742 0x7143ea415d82ba)) (q (w 0x5743918d010862 0x1cc41c4873d0c5e 0x28e410187290006 0xd540fe835b1742) (w 0x234c0cf802482bf 0x3404174804b0e5e 0x28e4101872906ea 0xc398835b1742))) (q (q (w 0x5740af81fd06aa 0x1ebc5c8415d9092 0x334439e841b019a 0x57e0ae8c6d0886) (w 0x57463681390e51 0x57e390802502be 0x6a639087e50fe5 0xd2434e894f0771)) (q (w 0x10c402d873c83fb 0x1cc439781fd0e46 0x1ca43f980031a3e 0x574636815f0352) (w 0x12d4420415f8e42 0x2f2c51e877109e6 0x6a628080cd081a 0x1cbc0fec4310e45)))) (q (q (q (w 0x39a101cd1f088a 0x1cf41018139095e 0x18d41fa83b308ca 0xeac1d883b70eee) (w 0x1ddc52f872102be 0xec41db83ab0e42 0x3ad421f40e782be 0xd640ae80e7019a)) (q (w 0x39e390815f0762 0x39c3948a4b1091 0x39e0ae815f06b2 0xfda09cc4df190d) (w 0x133c0e8415f81de 0x80e0018d4c83a3 0x2fa105c63309a1 0x3414440bf8752))) (q (q (w 0xb462a087588513 0x25c219ac5730669 0x15045e943558a86 0xcce19783328713) (w 0xf521b7c4b706dd 0x174c6eb43b38466 0xf56006868a8773 0x2f4a1fbc62b0bf9)) (q (w 0x9640ca44338422 0x9861308024832b 0x92131c2630049 0x4d4012417b82f6) (w 0xb261648024826b 0x92133c2670049 0x1bc012425d84ba 0x1b6036802480df))))) (q (q (q (q (w 0x920bfc17f0049 0x6b401244359bca 0x6be0d78024835b 0x920d8c1b10049) (w 0x6d401241b7836e 0x5f60be8024836b 0x920c1c1830049 0x79401241dd83ba)) (q (w 0x6ce0d9802483cb 0x92025c04b0049 0x79c01241e983d2 0x7be0f7802483cf) (w 0x6fa012c1eb0049 0x7240e141bf8392 0x6460e481908387 0x1ca0c6c1c90319))) (q (q (w 0x72403840738392 0x7ae0e4828a80e3 0x19fa0e4c1c9043d 0x4dc28e421f89c2) (w 0x57457e88488517 0x1474111818c886f 0x7742e442238a32 0x21c53144459092)) (q (w 0x57411f833d131e 0xeac1ac80e70bd6 0x21e0ad83b1076e 0xeae180898f14c5) (w 0x39dc39781ad010e 0x18ec317873d0e46 0x7744c98729088a 0x56c1ac815d01ce)))) (q (q (q (w 0x25b42e141dd9092 0x1cbc1d5823f010e 0x264c39187291cee 0x17ac1ad815d0c5e) (w 0x56c1db835901ce 0x90c0df40878e7a 0xeae180871882b7 0x57400d849f0881)) (q (w 0x11165748e948037 0x6e00d84651091 0xe9c13885530435 0xf5c3c48e1d06de) (w 0x32430e837500d6 0x88c389816b019e 0xd6c0ae870d0437 0x6c39e84370e52))) (q (q (w 0x88e001873101ce 0xfc2d0877b0fe9 0xe9c3b5869704ce 0x100c202840d0ade) (w 0x1c4c28089e903b6 0x121c2e480870a3a 0x174c21884b914c6 0xdd41eb8c250e46)) (q (w 0xd6c0ae870d0446 0x39c00d873d0602 0x10dc39480030e62 0x121c2ab88b4807f) (w 0xe9c6cb8087880e 0x694363864f0c96 0x310c111c0cf0192 0x1cbc13680dd18ea))))))) (q (q (q (q (q (q (w 0x1cf4180870d0592 0xc39880e70036 0x86c01f84370e52 0x57438680030e62) (w 0x1cf421b872906b6 0x6e42480e70036 0x7f201fc2e90e5d 0x1cc400d804b184a)) (q (w 0xc3988c370006 0x30dc02585ce83fb 0x7f439e84650c76 0x7f600187310036) (w 0x77201fc01b007e 0xaec0ff82cf0386 0x170c30c85e90596 0x18bc6808359076e))) (q (q (w 0x1cbc11f81c5007e 0x39c2f5835b03fa 0xfe00d88490006 0xfe01f84370e51) (w 0x2baa073cb4d1c7d 0x53456641dd8da6 0x86e03e81fd84ce 0xfa165c1b50049)) (q (w 0x3a14160865d0366 0x16ec05d42cf8592 0x220c00188788177 0xd6e2b888dc86b3) (w 0xede131825d040d 0x14f21f1c4cb07c5 0x3c01f44378c56 0xe7c007c019002a)))) (q (q (q (w 0x118c31d84f7154e 0x157c1b28520802b 0x68401486ec8033 0x2634657899503b2) (w 0x2c40358375124a 0x34643a841d992f2 0xeb61d683a90abe 0x10fa229c49b06ca)) (q (w 0xa34433445b8b0e 0x12a41b28440895f 0x16c45bf862689a3 0x25046c78b290ade) (w 0x26227bc19f115e 0x60c4ea44f984ce 0xda4488451d8a06 0x2b2c61e803e8a53))) (q (q (w 0x150635c82e08a7b 0x30aa2c3c4251829 0xc2128c15008e 0x167601789108b23) (w 0x331415e82430385 0x81a121c28101d2 0x392401f4281835a 0x4fc0a181010206)) (q (w 0xefe09b83be8b47 0xa9a141c2a10505 0xa8612a8bdf1b2e 0x3f2153c5a90be5) (w 0x1bc27c40fd80da 0xcc42b98ae089f3 0x170e1648a5c8b63 0x24ca2e3ccaf16a5))))) (q (q (q (q (w 0x247c22e43ed87da 0xc3c1e683668bab 0x17742b182c50c02 0xd9e1c7867e858b) (w 0x11410381350131 0x12a45c843cd835e 0xfb42ea45e998a6 0x17f60d88de88bab)) (q (w 0x326a300c4cb0fdd 0xd40c646038f96 0x148609b8520831b 0x18162668c851985) (w 0x15ec518821d1ba5 0x21fc61b883a8c13 0x18761e681e88c33 0x2a9c3b286c5001d))) (q (q (w 0x134c007462d88be 0x5f428d44d399da 0x4d4163417d8ad2 0xe9a158c4350562) (w 0xbac6d645699ac2 0x36b42c786268c6f 0x148421385b706fa 0x74a1bec4e10516)) (q (w 0x393400745218b82 0x189e31986510b1f 0x398231fc093001d 0x1264301467f8366) (w 0x10dc6fe800f09ae 0xfa21bc62b16c2 0x3600b800d0026 0x4e15c8d5903cd)))) (q (q (q (w 0x34d200bc62b1089 0x3a0f3c1b51182 0x16dc30489f7082a 0x131c31984cd18ae) (w 0xb142d9800e8573 0x2d2162cb610c56 0x9860a3808104c2 0x12662fe85b71a21)) (q (w 0x135e0da83430575 0x23ac5dd83b71399 0x131c2bd84d50232 0x39146a145b38c66) (w 0x70a301c1f70682 0x170410a4609848a 0x23cc07785bb11e2 0x164e2c98206842b))) (q (q (w 0x194a345cacf03a5 0x9e450340ab8156 0x3d434481768ca7 0x18220bbcbab063e) (w 0xd0c41d40498092 0x3634555815a863f 0x188c2f1800e82b7 0x133626686330ca2)) (q (w 0xc3a17dc2fb168d 0xb1663482c50b06 0x1a1416882a70ee1 0x196c369819c854f) (w 0x12820cec32d0652 0x19c59a44a18602 0x125624a800e8c13 0x1bc09181010035)))))) (q (q (q (q (q (w 0x32f4254808300da 0x20c07e401b84ce 0x3f619b800f007e 0x92080c36906f9) (w 0x1340218025826e 0x3f2026c38508ba 0x60c50c40fd828e 0x514008810e8247)) (q (w 0x38c2fe89d8821f 0x60e006857b175e 0x140c2c481b10b25 0xae20d8c00d1b1a) (w 0x67425042b9801a 0xbae1758b2e833b 0x14430182150385 0x2cbc47988f10b76))) (q (q (w 0x164a10ac34301de 0x314c00785030ad6 0x50c1ff85330122 0xdf6006842508ba) (w 0xcde0a383d5066d 0x3b422e863706f9 0x51c19b803f1916 0x279418b84250782)) (q (w 0x314c5c84337801a 0x32f431f80b286fb 0x104c00740b3828e 0xe161338cbd0166) (w 0x24c0f184df1cd9 0x340a380ef0826 0x101c0f083a68783 0x40c1fe41e1896a)))) (q (q (q (w 0x82413f828087ab 0x168a140c2bd0582 0x3403e80811b5a 0xe160a3838487ff) (w 0xb6c3c8822f05bd 0xcbc25d85750c2a 0x10142b88cba85bf 0x2ed43b8456b8976)) (q (w 0x15d639f87570f22 0x181c1d185b702f9 0x3418988730aba 0x16141e7800e82fb) (w 0xe8e2d3859f0b6e 0x34617834909b9 0x164e06786b4879f 0xd3c1a88bcb05fa))) (q (q (w 0x1e3c06a86e911ee 0x25145f881f10f22 0x69419784b50bb2 0x1824484460384da) (w 0xd444588b111b8e 0x1b4c32d89f311ee 0x2e0c3a587490dd2 0x335c335460784da)) (q (w 0x104c4a486159bce 0x2cc43bb85850b42 0x15740be825d134e 0xf141e4860710e6) (w 0x180c42081550776 0x4442f5887d0ad6 0x224419784251106 0x271a1e4c47f079e))))) (q (q (q (q (w 0xb7c39584f11ac2 0x210424884bb080a 0x8bc2c942df865e 0xd3c1a88bcb05fa) (w 0x35406c86e911ee 0x7c44c287910f1e 0x9b425a85d9128a 0xe0c30a40d5865e)) (q (w 0x269c5988777179e 0xeec1e2840703e3 0x17ac1e480d505be 0x224421288830222) (w 0x8a06ac47f079e 0x38ca011c37106b6 0xd3c6b380ef0412 0x2a216fc00d1106))) (q (q (w 0xb7c17e8d611ace 0x25e4011887d036a 0x1ccc39b86e91282 0x1bd427886ef0e7e) (w 0x12ec20287270e56 0x8e44188410922 0x1c3c13383c101f9 0x379c2068b1a8153)) (q (w 0xb7e05480fd8f4e 0xf3c4488469096a 0x2fcc0d488728707 0x1bf445389410e72) (w 0xa8c01f86f90dee 0x2cc43bb87a71942 0x17ac4d3870f0152 0xf3c44884251106)))) (q (q (q (w 0xf261198bd48353 0x101c0d481f110f9 0xe0c01183bb078a 0x4442f580d51072) (w 0x11fc1e78891084a 0x3343e240238fca 0x11fc59c802301ab 0x17b438486f88047)) (q (w 0x21cc28081fb0732 0xf7c202837106fa 0x2e44511842306ba 0x32406789fd0c9e) (w 0x20e413681a513ca 0x120424388830886 0x223c245887d0f8a 0xd9a0d4c47f0046))) (q (q (w 0x19b435f803907be 0x32740678bcb0192 0x1c0437e867b0e72 0x10345c8835d0736) (w 0x50c0a387a71bce 0x3bc597836d0a66 0x220c22184e10686 0x6a414f8891084a)) (q (w 0x22443e28481090e 0x11fc011888f0916 0x7a40cb8a268353 0x3fe13680ff02c6) (w 0xdcc1ae851301ed 0x54c5798b53080a 0x2ebc35486850c96 0xc9c19683291b2e)))))))) (q (q (q (q (q (q (q (w 0xa6406780c901fe 0x79c44788831072 0x12641db82070412 0x6a42bd84e10232) (w 0x1204243847f1122 0x3fe0068023111e 0x6f42b580cf08f9 0x136416f41a9865e)) (q (w 0x145429541e78962 0x250453d89fd0a02 0x1b7c3718a230712 0x277410480cf0192) (w 0xc9c6e08cd90ad6 0x7ee00685d30602 0x27f41f68039071d 0x33c0648a230aa2))) (q (q (w 0x174c180856b13ba 0x1ce4574826e8533 0x1bdc37e86e911aa 0x2e441ae839b0e02) (w 0x103414c832b0662 0x51c1db87a71bce 0x7ec0a281430206 0x79c22e836d0a66)) (q (w 0x21f40d4883901de 0x342e984251106 0x55c06787d08353 0x2e420f3c32f037a) (w 0x2cc42b385a70796 0xb2c0178b9083f7 0x7ec645803f02f6 0x1c3c0778e3304c6)))) (q (q (q (w 0x6a40f38839036a 0x6a600684251106 0x11fc07f860b0c7a 0x1f14240848709ce) (w 0x2fac011888f0916 0xc9c1408d668047 0x138410a40ff801a 0x2fc3bb41fb801a)) (q (w 0x5943c440bf8526 0x1cfc3ab8785054e 0x289c0ce832d0652 0x21cc05f887d033e) (w 0x27940fd88390182 0x7ac03584250602 0x2fcc439419d9106 0xe428a803f0d82))) (q (q (w 0x33c54780c90cda 0x856221898d14f6 0x6ac72f82550bc9 0x1b8c39b8b9906a6) (w 0x79c41c870f042a 0x220c180819d1122 0x724612419d8f8a 0x120459c819c84df)) (q (w 0x11fc011848b090e 0xa0626f89a8833b 0x51c04184171715 0x2cc414cc00d01fa) (w 0x67444784b10f8a 0x3461742a788fe 0x2f3c14c800e8597 0x7c214cc9a701fa))))) (q (q (q (q (w 0x12ec42083bb078a 0x224414c84b509d2 0x11fc43e82a70596 0x67444784251106) (w 0x1ba41d041f18f8a 0x223c23f83ce8533 0x11c03842df833a 0x104c2c280b30802)) (q (w 0xdf45f9825f0136 0x11e00689a7160e 0x31bc0b58a1d1071 0x11c1ae81f710e6) (w 0x11e0068b91160e 0x1f14447847f01fa 0x6740f882a700d6 0x11c3d343678046))) (q (q (w 0x12ec42083c5032a 0xb7c4488367096a 0x8c23f806b054e 0x1f140ce888f1106) (w 0x1462011c0cd03e2 0x302c2db8a39031a 0x2fac01140478aba 0x11e31a80468047)) (q (w 0x90a0c6c4fd10c1 0x31ba008c0030022 0x51c21584d905d6 0x10945434195801a) (w 0x2fac011886708be 0x676036803e8047 0x82c31984a3001d 0x180400741f18292)))) (q (q (q (w 0x50631c8141127e 0x105400784c70729 0xe8a105c2ff0ff2 0x2062121cc0b0aba) (w 0x90a153c37106f2 0x23a443d42438bbe 0x2bcc07b42df880a 0x379c58e42eb96a6)) (q (w 0x132c16642ff8f4e 0x125c00742cd898a 0x101c2b443678952 0x26ac27984eb045e) (w 0x1cfc4e28945069e 0x19ec45788d50dce 0x8be19786710cf2 0x1b9c36d88f71ad5))) (q (q (w 0x31d41a789c915e6 0x39cc5834373865e 0x13ac3d384b5080e 0x220c32084ed09e6) (w 0x364337437d801a 0x26ac64a89c5166e 0x1ccc37486d311aa 0xbf417a837d0e7e)) (q (w 0x12ac06780c906e6 0x220c01183ab111e 0x12ac1e7438384da 0x13b41a284f2872b) (w 0x19ec45986e70e7e 0x2f321a2c6730cf2 0x1bc0078b4b07fe 0x27940a380b30036)))))) (q (q (q (q (q (w 0x1e9c258840304ce 0x8c32084ed09e6 0x13845d7887c8733 0xc9c19685d1149a) (w 0x256466c82fb0bea 0x1cd437486d31166 0x33c06483990e7e 0x22441ca888f0602)) (q (w 0x219c44180230706 0x269c054438384da 0x3274020839a8747 0x1cfc39b867b12f2) (w 0x1e9c6f38641081a 0x2e6c41c84430746 0x125c05440418956 0x101c20681a90f4e))) (q (q (w 0x174c4cb8999096a 0x104447863d0602 0x8c30580cf0192 0x1061c1883910ce) (w 0xd4c17d8c4511dd 0x1cd437488b319b2 0x220c01183990e7e 0x224421b888f0602)) (q (w 0x219c020800d1072 0xdf2020c0d50706 0xbf417a86e711ee 0x8bc1b98a790742) (w 0x782054c88304da 0x1cdc27684f309d6 0x20e438782150dc6 0xe5425588910152)))) (q (q (q (w 0x782054c8830046 0x265c3c284050dd2 0xc042e98ad51332 0x7862f4800e8353) (w 0x3a640608bcd10e6 0x7ec1ff8a031072 0x6a444889e509c2 0x19d406987a7028e)) (q (w 0x223c1a28301151e 0x109444180230152 0x33c06481eb001a 0x106020886701aa) (w 0xf04054c9e1001d 0x170402482c28183 0x81a024c533165e 0x344ec41fb801a))) (q (q (w 0x8560068312840f 0xcea117c00d05a5 0x3418742c3801a 0xbd60068aee85a7) (w 0xec217dc00d15c9 0x3419e42fd801a 0xc4e0068dc0861f 0x375219dc00d0871)) (q (w 0x34719433d801a 0xe0e0068e5486fb 0x37f21cac00d157d 0x346de4399801a) (w 0xe8e00684728737 0xc721d8c00d1589 0x346d6431d801a 0xf2e0068982878b))))) (q (q (q (q (w 0x374a1e7c00d1935 0x3474c43ff801a 0xfde00683f68803 0x33e220ac00d1cf5) (w 0x342d14423801a 0x10de006853c8857 0xeda009c00d0025 0x3430e43b7801a)) (q (w 0xf3600683cc8873 0xb12239c00d0b65 0x3408042c5801a 0x12741668140801b) (w 0x248c020410188be 0x1240a1404181aa 0xecc0eb414381de 0x14a41d841d78336))) (q (q (w 0xbf21d8cc89015a 0xa0405681398272 0x21846aa883285fb 0xb3424d800e8767) (w 0x12843f142cd8996 0x1fc223ec32f0602 0xe4c04c44918502 0xeac43f439383d2)) (q (w 0x314a24bc8811066 0x14a43e382e705fa 0xeac33e849085fb 0x3342948afd05fa) (w 0x12c41d842fd88c2 0x20ec18085d3132e 0xbf623082fd107a 0x21ac1f083ab105d)))) (q (q (q (w 0x297c16482fd0763 0xbf664784611326 0x124644081a910fd 0xf443e382d90181) (w 0x109469680cd0a52 0x34c06087c885b3 0xd1400c8a8f019a 0xb640d4803d0f56)) (q (w 0x297c21283c3081a 0x110c14f868308c2 0x30617e89930392 0x3bc3f883d103a1) (w 0x11844c981c90182 0xe52060c2fd084a 0x65626c819504ca 0x36bc2b981a30395))) (q (q (w 0x33c06483730c96 0x20ec443826d034a 0x72e001849710ea 0x18344a082a711b9) (w 0x20c43bd8407096a 0x26644b489970d06 0xc041d585d315aa 0xc24b84430396)) (q (w 0x34c64e87aa8397 0x1674321858715ba 0x2c243e480330012 0xd140668afd1672) (w 0x297c16481cb1126 0xc21284611326 0xec2019c0c109ce 0x264c52f8c8f0592))))))) (q (q (q (q (q (q (w 0x102019c03308c2 0xf0423b41d18fca 0xf0c69680cd0f8e 0x8c0e585470352) (w 0x7440208461084a 0x8c02080330182 0x34c1a28a8e8353 0x11dc5928c6b1126)) (q (w 0x11840d480cd0f92 0x10401980c1084a 0x3343df41a98046 0x2c943dd418d831a) (w 0x72e06687db0082 0x7240e8c9fb105d 0xbf66aa885e85b3 0x21c40648ac71301))) (q (q (w 0x5ac28086c102d2 0x1d141d982d905fa 0x1e0434186a30cb6 0xc0456a847d0f0a) (w 0x110c03581cb07c2 0x30402080030046 0x6a401180410066 0x10424f8b388047)) (q (w 0x6a4011886b0caa 0x21fa011c041165a 0x7ea019c83303e6 0x1b1c40c40418206) (w 0x12dc40c40c197de 0x33a20d4c37507ae 0x23c020417582ea 0x2b646ef884907fa)))) (q (q (q (w 0x106209809303c6 0x72e1d484111d01 0x7ce64e889b1795 0x235430f83db06a9) (w 0x38c216cc6711c4a 0x24fc2cf85a71002 0xd563158e2e85fb 0x28e21b9cd6d1a81)) (q (w 0xb0412581e51afe 0xcfc0d68095049a 0xadc0be8ddf007e 0x5f62558ea10a0e) (w 0x2d465e8ebf1959 0x51c20182a50166 0x21cc28082ff13d2 0x3a8442c837502fa))) (q (q (w 0xce40ac40b39072 0x9741db82150bc2 0x10c425c88390166 0x37c420a40b390b2) (w 0x12ac05988910692 0x121c40c40b3911e 0x12e453182df17de 0x31da0acc3010ba6)) (q (w 0xc0413680dd0446 0x8c42c837507ae 0x19fa0bec87d1106 0xb941b4815d1bbe) (w 0x13443bb858114e6 0x576387834313ca 0x79602a83851bcd 0x22a443984b102b9))))) (q (q (q (q (w 0x79442c837508da 0x119c059889113ca 0x219c06687c50046 0x26642c08e5082bb) (w 0xeec24384070eee 0x216444184b10352 0x1f144f283010046 0xa941c24215819a)) (q (w 0x36c10a82ff0447 0x5f441c870f02ba 0xf5c0ac889113ca 0x220c06687c50166) (w 0x21f41ba886708ce 0x3472059c02310b2 0x34c399837d0412 0x121c0da80c114e2))) (q (q (w 0xcc419588390382 0x39dc25c8a6302ae 0x196444783011106 0xd120aec02310b2) (w 0x365c07b86d7090e 0x220c41c80dd18ee 0x14da0bec02310b2 0x5f40da834301c6)) (q (w 0x126408c81fb0412 0x223c25884b3096e 0x15ec01188590cb2 0x93624380c08497) (w 0x220c41c80dd182e 0x8c18081c110b2 0x13c2db84488673 0xd0c5d985371182)))) (q (q (q (w 0x7941258339036a 0x574448857b13ca 0x8c42c8659111e 0x219c05980cd0f8a) (w 0x57620388188167 0x57447c82990e3d 0x2fbc454897f01ae 0x1ac1b783750972)) (q (w 0x92e1cc8bd0836b 0x1f1425581b51122 0x21f461b8839019a 0x2164441888f0cb2) (w 0xa6605988670046 0x2a3c50684e90689 0x36c10a437d80d6 0x30dc41c837506fa))) (q (q (w 0x220c19080fb1122 0x216423388670602 0x3ee05982990046 0x3ec5f7815d12fd) (w 0x21f41ba83d706de 0x1ac01188591106 0x3ee43382990166 0x5f406e825512b5)) (q (w 0x12dc25983011072 0x27520bec02310b2 0x1c3c0fd88490ab6 0x4641f8817d1542) (w 0x22442bd8aab1702 0x3ec28184b10972 0xc04441832110e6 0x3343e2885908ce)))))) (q (q (q (q (q (w 0x219c059806b0532 0x351c01f417d8046 0x11fc19382b71bbe 0x8c42c8a6302ae) (w 0xb9210ac70f0602 0x212422482b786d2 0x22446c38aab0686 0x5f419c870f042a)) (q (w 0x220c190887303d6 0x3ec42c84670602 0x2cc14c80cd0f8a 0x360a059c02310ce) (w 0x3343e28bbf0946 0x12c40598639093a 0x2efc3bb40fb911e 0x9743e9817d9bda))) (q (q (w 0x127406a83830396 0x85644780b30c72 0x34ec2298e0310e5 0x72c19f817d0ac6) (w 0x3541c18639093a 0x8540f58c371072 0x127431c887d01f6 0x8c42c888f0cb2)) (q (w 0x27940f840fb8166 0x6f4448817d893e 0x8c42c883901ba 0x1aba0e5c0fb0166) (w 0x7ae1a988fb0422 0x2b542f985b11732 0x19e445988d50dce 0x7c62e986730ce2)))) (q (q (q (w 0x6242f382250535 0x315210ac2d70c26 0x23ec4ee4299867e 0xcf41048d6712d2) (w 0xeec10a87770532 0x36c5cb864b074e 0x3dc06780c901a6 0x52418085eb1106)) (q (w 0x174c25881cb0166 0x216425f84bd01f6 0xee40f5429b8046 0x1b9c56a85f31732) (w 0x19c433c88b311aa 0x174c25f829b0ce6 0xc0401188591106 0x128c31341eb81f6))) (q (q (w 0xcf214dc6330686 0x106413089ef1bbe 0x7ac02a8de70436 0x12c40e5829b1122) (w 0xb5e05980d50292 0x88e38782150445 0x174c56a87250be5 0x1ac0f580d485cb)) (q (w 0xa6c0e541eb85ae 0x7ac44880d50397 0x22a0f5c4b10166 0x300c05180a707ca) (w 0x1b7c37288d50cc6 0xcc4356844504ae 0x28e2e9864d0656 0x1e9c111801b1bd9))))) (q (q (q (q (w 0x82414380770146 0x192c32f849f0d5a 0xcac06780c91aa2 0x220c5f7864d0662) (w 0x3540a483010bd6 0x152441c85d30166 0x8c42c80fb03d6 0x377c152821a80ef)) (q (w 0x13540e540a381ca 0x2cc03b889101cb 0xe942bb407781aa 0x33a42478c030162) (w 0x155c46a897906c6 0x1b8437188df02ca 0x6ac6b3807b0dbe 0x1d84379872b17be))) (q (q (w 0x3246a88e190c96 0x1934198832b019e 0x1ee2e9830117de 0x216444180d50222) (w 0x3ec05984e70046 0x2ca03bc07703d6 0x35403b889101ca 0x28c264839480ef)) (q (w 0x20e406a838504c2 0x3ec01188590a92 0x1064035805503d6 0x28e05980771bce) (w 0x53465e8e071abd 0x28c448863301aa 0x379c035841904ce 0x1de059807700aa)))) (q (q (q (w 0x38ac12987671085 0x1b9c24383530dae 0x19c433c83451282 0x3482051c5010602) (w 0x22ac39f8e190432 0x19c433d8e2506fe 0x239a059c0f71152 0x103460740d597aa)) (q (w 0x16ac4e1406980d2 0x64c1a940e58916 0x92a07dc30119b2 0x175c4e541658956) (w 0x64e36b86851b2e 0x216a0e5c4d50535 0x22ac10c41eb800e 0x86e40a84ec8433))) (q (q (w 0xeba111c0eb007d 0x3740d286c702ba 0x21c354424b84da 0x33c06489fd0352) (w 0x3740d282af02e2 0x1a9a043c30104da 0x1dea12bc487080e 0x9862a18d79139e)) (q (w 0x6f214dc8b305c9 0x76437141bd81ba 0xb5e0118daa83b3 0x79e0f384870755) (w 0x1112190c4bb05bd 0xe1219cc40d03be 0xcf6037807d0c26 0x1ca419c879d028e))))))))) (q (q (q (q (q (q (q (q (w 0x288c70c8b530072 0x120415386d7074e 0xb5c3878301090e 0x20b406485d30642) (w 0xc42981eb03ce 0xb5e011885500ee 0x1b5c5a989f901fd 0xd1425a84071446)) (q (w 0xb5c4b489971332 0xc42983210192 0x20b416485d30602 0x8c42a81eb03ce) (w 0x25c42741e780ee 0x8c03b81e705af 0x19c0ef80fa83cf 0x1e740a3801a83bf))) (q (q (w 0xf7c202800f03be 0x121c24082a7074e 0x7ac6d589e510aa 0x386406480cf0c96) (w 0x18bc3a1884f034a 0x20b4136800310a6 0x79c42e8c250592 0x3ea0efc02300ee)) (q (w 0x138c56b40fb8c8a 0xe4400785810826 0xe140a3806d0036 0x192c0ef80fb0f3a) (w 0x36ac06780c913ca 0x213c416826d034a 0x18bc61287430592 0x214c42a81e710ba)))) (q (q (q (w 0x1dc01181eb0006 0xc06188528037 0x8c03b81eb0036 0x6c14f826e8187) (w 0x8c03b80c310ba 0x3c62983ac81f7 0x18bc030834301be 0x6847378ba683bf)) (q (w 0x140422c8a8f0cda 0xa9c0ef885102d6 0x33c23f84870902 0x215406480fb105a) (w 0xc42980c310ba 0x8c03b81eb0036 0x1fc2b3828683cf 0xe420b80830e52))) (q (q (w 0x51c336800f06ce 0x1841a1870f01be 0x20b403b862f000e 0x19d4547879d0046) (w 0x3ec06481e7068a 0x217406780cd0f72 0x7ac180801b0186 0x1dc16b802300ee)) (q (w 0xb242e440078046 0x26640ee873e8037 0x121c2038d6d0962 0x1b1c62183a70496) (w 0x67203fc0dd06ea 0xcf401f40c380de 0x16142098c0681f7 0xe14007809100da))))) (q (q (q (q (w 0x99c4de8bbf0706 0x1e7c25883e10956 0x327422781bd0f76 0x3740118375019a) (w 0x345400188610cf2 0x1b444dc86d30f22 0x67603b80071962 0x7761938d4f16c9)) (q (w 0x1efc17984ab17a1 0xd240ee85cb0402 0x1dc001887f1102 0xe6a0eec00701ba) (w 0x16dc51c41e7997e 0x14b435e426f9816 0x365c13788771b8e 0x1da46d785790402))) (q (q (w 0x6943638e190c96 0x21ac3e484ab055e 0x9b4449888b007a 0x1c06e80cd06ea) (w 0x163a143c0c9019e 0x36bc1008327129e 0x80603b80070f82 0x97425882310241)) (q (w 0x12ac1cd82cb0b06 0xabc0d2864b0402 0x374066837504da 0xd242ee8077000e) (w 0x4840f387ba8243 0x1ea2090c0cd0bba 0x79e02a8067070a 0xbd415582090505)))) (q (q (q (w 0x36a445788ab1ac6 0x22a407b84b10ce2 0xdd406e89e503ce 0xa1c09087c7110e) (w 0x33413680cf0192 0x486003819d03ba 0xdd40438c430495 0x374440888b10d6)) (q (w 0x12c410482fa810f 0x3c1dd80c10d0a 0x21e43df89e501be 0x1c36380770006) (w 0x3864130807e83bb 0xcb40ee8375034a 0x310c63b8171064e 0xc0400380dd04da))) (q (q (w 0x68c12d407f819a 0xd2c64e8d3115a2 0x1b7c33886bd0ea6 0x365c6a28d630d9e) (w 0x9b40d2837501ba 0x19c1c2879e83bb 0xbec25888a900aa 0x77410489e5078a)) (q (w 0x6946a8864b0d66 0x32406780dd04da 0xdd406687bb10c6 0x1c043807f10c2) (w 0x48418080770006 0x16bc1a9407f833a 0x140453786df0e82 0x20c41218c0a8243)))))) (q (q (q (q (q (w 0x69c1098d670242 0x354432586911b5e 0x8b412e80cf0192 0x3343da84ab0706) (w 0x20d4001883317de 0x1c41784b900ee 0xf2c2c084948243 0x38dc0cec3491a26)) (q (w 0x20ec090883d0692 0x562090c07f00ee 0x20cc00384b90382 0xc0403b88350006) (w 0x23dc13a8372834b 0x336437186e714f6 0x54c2b3828e834f 0x37c3118367001e))) (q (q (w 0x54e4f28da905ea 0x36c47b8d6d0351 0xc9c66c81a70dce 0x98c06687b502a6) (w 0x1c2588da905ea 0x20f441a80031066 0xe9a0a9c077034a 0x3d670c80f506de)) (q (w 0xfa45f784870182 0xc041ba83d702a6 0x20bc41988350242 0x1dc001800700fe) (w 0x1fc3a1807680ff 0xf8200dc0770036 0x20ca03fc83b13d6 0x18d403f8003037a)))) (q (q (q (w 0x48603b80070036 0x20bc1ba83d702b1 0x18ec03f81bd106a 0x1dc003801b0c6a) (w 0x21c41e407f8242 0x18bc001807f1466 0x1c03b801b0c76 0x79c234815480ff)) (q (w 0x1b1c059811d075e 0x1f1c1ba84b9110e 0x2d3c4bb88f8810f 0x1ccc6d783510b8a) (w 0x35942b582130dbe 0x33c32580d301fe 0x21c25c8bef0192 0xf8443f8887019a))) (q (q (w 0x1c00d86350006 0x21e03b807f0592 0x192c2dd801d059d 0x34c06b80ff057a) (w 0x2fbc24383270182 0x12e453181570382 0xb24001887910c2 0x84407340b38602)) (q (w 0x22cc3c783531142 0x1c5c4dc82610dd2 0xc0422781f30e3e 0x55c19583750ba6) (w 0xbc04c40e78972 0x10fc1db81fb02f6 0x170413f81ad059e 0x34c15e82c10b76))))) (q (q (q (q (w 0x55c23f832701ce 0xc0416484b914c6 0x18ec03f80870166 0xbe00380770036) (w 0x1540a382150709 0x7c464e80f70f3e 0x3343dd84b1097e 0x217a04cc30110c6)) (q (w 0x1e7c6ba8dcb0246 0x19c35480ff1166 0x27f4325871700aa 0x113c45483310656) (w 0x32404c821317de 0x174c06687bb019e 0x266180886306ea 0x84c4ee8b6f12d1))) (q (q (w 0x33c70c864b01fe 0x26406980d701b6 0x18d4059802f10c6 0xb24003801b0c76) (w 0x174c180807700fe 0x28c64e402f810e 0x13e44ea87ab10ee 0xaf474285bb059e)) (q (w 0xdd41eb803d0592 0x220406480cf0d8e 0x1fc0d383270006 0x18ec435888b1466) (w 0x1dc00d862f005e 0x11fc5954087800e 0x3274236834510ee 0xf427c87ab00ce)))) (q (q (q (w 0x26474580868133 0x28cc43580031102 0x18ec03f82c9005e 0x1c03b801b0c5e) (w 0x1fc126811c80ff 0x28cc1ba83d71116 0xbc440863b10d6 0x1dc00d862f0006)) (q (w 0x155c0ba407f800e 0x22d439a868d0aa6 0x121c2038d6d0c96 0x21e18081a9019e) (w 0x21c1f4848701e9 0xf5c03f80d701b6 0x2204445830106ea 0x18ec0178a3310d6))) (q (q (w 0x1dc001801b0c5e 0x2a94007401b800e 0x11943628ced09a6 0x20cc41a81b4805f) (w 0x634019407f93d6 0xc003801b00fe 0x30dc0e8403380ee 0x724001807f0066)) (q (w 0xce03b80070036 0x1fe0078c53031d 0x1dc0018c251101 0x21e00d81c90066) (w 0x1dc0438c371c4d 0x6c0e480070066 0x19c410c815c8067 0x2fbc3638a8f12be))))))) (q (q (q (q (q (q (w 0xa24047803e810f 0x41400783ef0b0a 0x2441ca813b16fa 0xf1c3d1814704be) (w 0xc4c387886d02d6 0x34c0fb81ff008e 0x18d425580870706 0x139c30580330046)) (q (w 0x21e406687bf0972 0x1dc00180070036 0x192c73881aa8047 0x3045cb80d7074e) (w 0x12442438481019e 0x12e45f7802310fe 0xc43c860b0036 0xba011c00700ee))) (q (q (w 0x3343df80878292 0xc01188610c76 0xc6c023402380ee 0x1dc31a84ab1056) (w 0x152c5c340478aba 0x6d4047c5430a8a 0xef436b40998972 0x1bf437380b10356)) (q (w 0x283407b86770cf2 0x12fc25e837500d6 0x11c3a187ba8147 0x2ce03b86350036) (w 0x2cc42f80870f79 0x6c0118099019a 0x2ce03b8635000e 0x2c447c835b0225)))) (q (q (q (w 0x1c0438f875713fa 0x32421681a1019e 0x1ac059816b1c3a 0x8c00383750036) (w 0x33414d86e08167 0x28c06b80db0742 0xc0404c84bd097e 0x28c066807a8147)) (q (w 0x24bc2cf407b8132 0x7dc13285610102 0x2cc03d83e08147 0x6c011809900ee) (w 0x6c04c8239000e 0x8e011800700ee 0x3343df83671a31 0x37c030807f18a6))) (q (q (w 0x220431780330686 0x1dc001886d0046 0x1a6c2978bde80f7 0x16450283530c96) (w 0xc0422c80cf07e6 0x3243df816510fe 0x220403d816b019a 0x1c03b800310f2)) (q (w 0x1ac0118033053e 0xdf4454407b8036 0x95c1d3409980d6 0xf5c0678099172e) (w 0x3343e480471126 0x8c445887706de 0x1ec1ba801b00d6 0x253c75a40b3800e))))) (q (q (q (q (w 0x77a060c7c7199a 0x11c18f80df06ce 0x6c019829f0182 0x5943de404780ee) (w 0x11e019804710ea 0x95c4598d89074d 0x2e5c37989550df2 0xf5c04c80cf06de)) (q (w 0x11a04cc06b0bd6 0x1ec1ba8099019a 0x11e05980070036 0x196c0b482710a99) (w 0x2e7442140998d46 0x36bc04c87010eae 0x33c327864b0ed2 0x1de4064819b0342))) (q (q (w 0x8c02385011c3a 0x1ec1ba801b00d6 0x72c3df4047800e 0xc4408861019a) (w 0x11c01180770066 0x34c4be875680f7 0x12c42b78c350a4e 0x64311862102c6)) (q (w 0x3c2db85bf09fe 0xd0c03080df00fe 0x3343de40b38c5e 0x2dc059885f0396) (w 0x1ac03d83750046 0x11c003801b0066 0x18ec04340b380ee 0x2de43587c9010f)))) (q (q (q (w 0x39843ab8c7b0c41 0x11b406780d30132 0x65c1ba87790a02 0xf84180806b1c3a) (w 0x18406f800f0692 0xcc05b862f0686 0x11c03d80b3019a 0x1dc003801b0046)) (q (w 0x160410e82c2800f 0xc9c38e401b8ca2 0xce2fd803e8047 0x216a023c1ad0575) (w 0x99c0f440778016 0x50203dc1970f56 0x3a04cc45f093a 0x349436b40b39bde))) (q (q (w 0x2de72c8b0d17c2 0x1252060c293068d 0x6c0ad40c9894e 0x18cc5c0841103da) (w 0x3361898bbc8037 0x5f2067c4870645 0x149463f40df89aa 0xc4c1ea81fa81cf)) (q (w 0x3d6049841303c6 0x3fe0c4861b001d 0x1f418982b5007d 0x1c3c08286130102) (w 0xe5468c851e80fb 0xd9c03e84e518a6 0x2dc75c84f480fb 0x1c14e8c668227)))))) (q (q (q (q (q (w 0x4860038652823b 0x17f41458c5303f6 0x1c28185890526 0xf040ca81e08247) (w 0x4ee00380ef0376 0x14740d8842906ad 0x5060038aab1b0e 0x8fc47a83111c35)) (q (w 0x10d41df4153800e 0x55e00381d282ab 0x9740d7806d0049 0x1c0aa4159800e) (w 0xa74290892a82bb 0xa445ff4165800e 0x306003855d0182 0x8f459180af029d))) (q (q (w 0xfc03881c3062e 0x50c024804f198e 0x10941b48281165e 0x8fc066831301de) (w 0x233408e416b800e 0x12c2e641758956 0xf64062417b800e 0x31ac1408133001e)) (q (w 0x34c4f087f10b22 0x29942018d2d049e 0x109403583c31902 0x21fc230817b033e) (w 0xcbc44783e10006 0x31644784611c42 0x7142a08011086d 0x5ec062883b047e)))) (q (q (q (w 0x316003888f08c2 0x251472c82eb1445 0x32c46a8a7b11ee 0x1b7c37186e7018e) (w 0x55c3e282f3069e 0x16dc2df856b023a 0x15740918a3910fa 0x1c09b8883065e)) (q (w 0x4ce230817a823b 0x20e4162811d1121 0x314003815d0266 0x4060808866823b) (w 0x4760628133023a 0xa5c1358e9712cd 0x299406c854f04a2 0x1c035832f033e))) (q (q (w 0x2f744b5817682fb 0x111c3e2817d05e6 0x67c1978cf714ca 0x1ac4418507053e) (w 0x30443e82c51122 0x5f6003811d018a 0x139c3b180ab02d5 0x8fc08e80c50182)) (q (w 0x636003817d1072 0x70c0a7825f015d 0x50c0248cc700e2 0x2cc4044880d1942) (w 0xc4c21f84a70192 0x62c523816b019a 0x47421281d30a1e 0x8fc06280c109ce))))) (q (q (q (q (w 0x1c0c6817d1072 0x2c3472c81128093 0x1b9c39f857503ae 0x19ec4a088d50d3e) (w 0x22633886770cf2 0x3242ff83ed1019 0x5ac066843f047a 0x8fc287804905a6)) (q (w 0x1574060817d1072 0x139c08e80c5084a 0x1f940628101000e 0x55441c4049818a) (w 0x3060038431015f 0x4dc0608bff10f9 0x18e413740c1800e 0x219c24e8007026e))) (q (q (w 0x223c02488590182 0xbf414283b68183 0x1c2ae862b18d2 0x223c02484e708ce) (w 0x3332062c0c11122 0x22440628867093a 0x1932060c88f0182 0x1aa474b8d670bb6)) (q (w 0x1ba47598e5f162a 0x2fbc0968b5b0e7e 0x21f2062c8830972 0x20e41698c371cfe) (w 0x314448835518d2 0x1c2ae81750f8a 0x12442c84e708ce 0x1bea060c0c1111e)))) (q (q (q (w 0x10fc62984110b0a 0x37cc1d185b90bbe 0x304433849d0c72 0xefa060c007111e) (w 0x224a080c0070096 0xc43f8431184a 0x20ec003804b07c2 0x30402481eb0202)) (q (w 0x44e06982768203 0x4041ba806b1152 0x10c441d81c50972 0xc43f804903d6) (w 0x47600380c107c2 0x7ac30c81c502a5 0x40406080030092 0x4744494101800e))) (q (q (w 0x12c52e41018202 0xfec064411d800e 0x31a4666819d07ee 0x3020a1c6290aba) (w 0x2c620a7c101023a 0x169a0a9c007050a 0x303c3cc84030802 0x1a60358c3700d2)) (q (w 0x12e403484fb1065 0x218461b882e80d3 0x18d4174815300d2 0x1c60e80030aba) (w 0x30402481eb029e 0x38d444040698202 0x18d408e814305d2 0x17220a1c0070006)))))))) (q (q (q (q (q (w 0x50a0a7c0070096 0x3040f5810100d2 0x1c29840498092 0x30613e810a80d3) (w 0x4066b1874d0559 0x42e003818b13a9 0xfc1b4806f006d 0x51c05181fb02b2)) (q (w 0x1c09b83170b2a 0x1be13e8178806f 0x15b2051c5710981 0x16c435641438b7e) (w 0x235436b8b99069a 0x1bdc24386e91166 0x213425a87010df2 0x2e7c013897b0546))) (q (q (w 0xdc3d38de7081a 0xcbc305888301b2 0x48c43e85d30642 0x54e00387c50092) (w 0x54c07b80371bcd 0xde3e2860b0246 0x25145cc834d1add 0x2354373873f0b62)) (q (w 0x19c433c867b1166 0xcbc44180370ce6 0x48c43e85d30642 0xcbc31e89cb0092) (w 0x1242e9860b0bd6 0x1343bb403790ce 0xc5c00689e51092 0x10943e28595076e)))) (q (q (q (w 0x1c09b801909ba 0x51410780f8809b 0xd3c4ae83271b2e 0xc1c24586e90d0e) (w 0x74c171814481f3 0x146c10485bf078a 0x35b42fc85510ab2 0x1d7407c873f0f0a)) (q (w 0x36422e8b150a66 0x220c2f5850701a6 0x6426e8123084a 0xc1c2458111026e) (w 0x3e60038049009a 0x21240e38ac1039d 0x345a5845d00a2 0x48c212829f0bd6))) (q (q (w 0x44409b801909ba 0x92006c0070092 0x1c02a8de704ce 0x9407c80f6804b) (w 0xb42006c04d001a 0xd3c6b68329065a 0x22cc373873f0bf2 0x19cc33c867b022a)) (q (w 0x1342458307001a 0xdc44880490a0e 0x109454e400d90ce 0x1f14024830708be) (w 0xde42c800d1246 0x2124663831d039d 0x18cc2668c850b36 0x48c1f180371122))))) (q (q (q (q (w 0x14a421281370032 0x1c42c800d08be 0x22445a58cf4801b 0x10ec23f8114806f) (w 0xcb46b6841d0d0a 0x22ac6b1873f089a 0x79407b86710cf6 0x119c44187c505ce)) (q (w 0x1b1c62181710886 0x1a12026c86701ba 0x9407b8257022a 0x220c46981970346) (w 0x3743638c4302e2 0xdd4026848b06ea 0x2244221814110fa 0x219c00680491cee))) (q (q (w 0x146003806e804b 0x3dc179818903c9 0x52436f8671069e 0x1be06e832f1ac6) (w 0x1be03780df1121 0xc9c19786271121 0x1bc5a4812a81f3 0x1241ba806f81ba)) (q (w 0x4dc00c80f9001a 0x14e2091c007004a 0xbcc0e78849036e 0x3740378adb06da) (w 0x308c28e8551000e 0x3e4091887d0a06 0x3409b80490032 0x171a006c007004a)))) (q (q (w 0x7c3548b0f1376 0x4ac338830501ee 0xdd406e81711ac6 0xe344b982cc803f) (w 0x35b45f0402588be 0x22bc52488f70542 0x29940bb86990d42 0xcbc035819f0a9e)) (w 0x6f800e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,2040039),(2,4685968444013859799102),(3,53),(5,16980295766),(6,136354810224680),(7,14631420108),(8,9187446923794593243177),(9,472950223541218124266982146088),(10,1121520017173307552),(11,140204713033943),(12,15369609380),(13,9408879935014976536617),(15,2535563674877837171410628289724422),(16,990910677626429492),(17,1544839684072382558),(18,125909182636182),(21,515044718533180521813973803150),(23,140754200305824),(25,125358822178948),(27,1117016417075495038),(29,136901815623732),(30,17047003262),(31,9798992004),(32,41210895595382668150459099492113334417),(35,7010591510958326538280),(36,1876092),(37,136901613223976),(38,614085963943524905665316585500),(39,896320791733747847),(40,12349374611),(44,153937466695687),(45,1139536065151549495),(46,1026944425064693846),(47,1333121018260430853),(48,140754602909879),(50,32988100476945),(52,10537320595),(54,79723788034088),(55,314474552821523216356222623785),(56,75325540171817),(57,9664798761),(58,15302590611),(59,14362312790),(61,76773578686007688514822160),(62,42207634092632137929305508971711479953),(63,125909249769678),(67,16711950493),(68,695760689384330146686714486792),(69,1216014784571498502),(71,572015983461122135),(75,2040033),(76,139103322226903),(78,113260906021007),(81,21104030009140724997186816170535862301),(84,972895730838110358),(85,1031422182813835316),(86,122060287959187),(87,1117018605293568040),(88,1477237308465381417),(89,9335065932174101938336),(91,14943448036599673921565),(92,981903479848280197),(93,1130498624762978356),(94,1270064574820999191),(95,1117019716550607063),(96,120410952851508),(97,80274080735272),(98,9150157071044766408733),(100,16980353230),(102,968374537145385126),(103,15053106172381042024526),(106,21103969139626272919885149391475294252),(111,17114603677),(112,436899197472710678),(113,1148548762098712766),(114,4612122919274128392221),(115,115457101795687592563761191),(122,62568663457102344116945041),(125,5903665249002634395688),(126,9150575970685123567710),(127,927844888070037649),(128,8377402761072106501554490648748054),(132,9298010288047657279635),(133,15369781381),(135,549711270910478342657527627911),(137,101167351103511),(138,154489773064237),(139,1121500773102043188),(140,140203706269883),(141,5030594717594445920247897218326673),(142,16980582440),(144,124259512541371),(147,572010485164728375),(149,3210048754888265359382),(150,119995037618713352267440157),(152,9408843866630572310661),(153,16711868456),(154,95118829191208),(155,125905154768936),(156,972895730904744068),(157,1031442524450037905),(161,125906095284276),(167,17181909032),(168,11474338738489728098345),(171,12617924772),(173,9408879935012694573097),(174,15369429032),(175,100615448461398),(176,262473817026211139638289022980),(178,139102717771933),(179,562974695184465925),(180,1333121018059104264),(181,569521637339557591229790519337),(183,2287643989510923296790),(184,68723436609558),(185,10773132750418941878276),(186,139104060375197),(188,101167016476724),(189,16711876648),(191,90718635196456),(192,9445804948358646071469),(193,9408879931164336685096),(194,828757449729155124),(195,125905692565556),(200,1026915284114505769),(201,20771337609744868921526405522405031965),(214,100617059360808),(217,100616522227752),(221,127008962437172),(223,819750800901324841),(225,1035923583015108649),(226,136901614297140),(229,140202833535133),(230,38388006958739093212201021),(233,103366039732276),(236,11843273621064571551785),(237,4686036005155699957847),(242,1117012564891729929),(245,136903559970902),(247,828759099600601128),(248,695760690085319935588718723132),(249,53332622360593),(250,1751958533391704108),(253,12483674284),(254,8301741978034784763944),(257,136904097587406),(258,1153061709118447799),(259,140204578291884),(261,1148541614803321047),(267,103366442385460),(269,871547268268462411506766168092),(271,140202162569366),(273,100615448576132),(275,14161658060),(276,138554371768461),(279,103915527053364),(282,136903559790678),(285,940940827135494306750597283869),(287,12282388532),(288,436896997912526856),(292,1842040974185308206),(299,563003284903215112),(302,11879702568),(307,11879456808),(308,1153061707439792191),(315,101167351906356),(316,12550823988),(317,103916399468596),(324,7674683292164526555269),(326,17114800344),(329,127008962699471),(330,1148554809278128180),(331,103366442500148),(332,8301967178909223223446),(334,139100905775156),(338,1116972981668618280),(340,34087612235793),(344,1139511322648936488),(345,572017632325853239),(347,138004078985349),(348,140203236532439),(353,140200551833772),(355,846777897297674292),(357,140204712902876),(358,1031448024693031127),(361,139100905914420),(362,9371981886633818906665),(364,5699671573178793311365848164302870),(365,572017632124321840),(366,15385156547615750807578),(367,4686022490508124471375),(368,136901479923764),(370,7707630123940456252785615486550044),(371,14698610845),(372,140754199961652),(373,1788082987385110532),(374,101167016550452),(375,235851754471441),(376,21104029996759813225657014609173094408),(378,1153061707238981804),(381,1153061707239112876),(383,1116971878935412806),(388,124832438024648248009343016),(389,4685968447310246895654),(390,9298019301845458190388),(391,828760199649271860),(392,1031425481684066356),(393,12819292332),(394,124806919127092),(395,118208037281844),(396,140204712501300),(400,572024229798355023),(402,1720444885033271351),(409,4685909891718863839254),(410,4686022490508392587311),(411,77077470609135694175674420),(413,1148513574035103796),(420,17114833101),(426,140204713115831),(427,571996005891846866384056254519),(428,876646),(429,13208440770560342483014),(435,14832746653),(437,125358017388676),(439,53332153065480),(443,1121500773101920308),(448,1603350193599430733),(450,981871040161447976),(452,4021840617514677665836),(453,126458200178887),(455,126457663250566),(457,69520023849412203543560232),(459,84672462872628),(463,136904298946775),(465,1153060607593136180),(467,1837526928123871308),(474,436900847075950640),(475,12483698728),(482,17114325164),(484,4095636594410358448172),(486,56221839806624734437081128),(487,1153061707239055532),(489,17114800353),(491,563003285842878534),(494,1153060607525888052),(496,138555176222816),(499,1612345298024915023),(504,127008761323727),(506,140754468184116),(508,1040449725517127830),(511,9408970011955728621740),(517,14611532850166615474222),(519,32040076400018327283007504),(525,1026874047126208553),(527,55011880739633654970171446),(528,1711436584387829820),(529,140754602811564),(531,125907236134964),(533,67102393526067036201074820),(535,9408839381174766108724),(536,572013784035156023),(537,32947139744651717431099441),(538,101717106917416),(539,65289927187904619238015108),(540,56221839806623085169639464),(542,103366442246196),(547,139100570230836),(548,9408965495159814340742),(549,963856090553565245),(552,77078245444445487419154622),(553,15369773261),(557,990899682510405684),(566,38085775467805539186163720),(567,130307430326404),(568,1148557008301383732),(569,140203236532264),(570,1261109063014842376),(572,125906430500916),(573,1148557009911996468),(578,172884213834880819176954398069029784354845),(588,1148544913472086056),(598,1153060606586618013),(599,140202766696544),(609,279249567927812104),(614,1148541614467678398),(616,125908578574493),(619,9408879910273146044456),(631,38388006882169101574660118),(635,1022615550695096432278163087401),(637,572008835561480233),(642,15436906723),(644,1860056471401062422),(648,1153058408301518900),(660,125908578656389),(671,4686035998007800348727),(672,1121514516997251124),(676,572025878461734967),(693,572013784035090494),(708,127008962355252),(709,140204511453359),(710,1144045712428351662),(715,314468810091793610395288412189),(727,1603336999258169389),(730,572010484828921904),(734,4686022494356817502249),(737,139104932519976),(746,633896634670517785849616531606),(754,67299307009266404275240643420846669868),(759,2555893127110045134517148888711244),(760,572024230267813943),(763,936844940499099788),(770,77077507516135194125549774),(772,1807988108998335414281),(775,76170812710020873307480119),(776,1788082989532782621),(779,1896233702019899421),(780,9298194941127789568041),(786,140203236532407),(787,140202833707198),(790,140752589611168),(792,140204444491933),(800,193520556802065),(803,8523409190731657134287),(804,1751958533056086060),(806,572024229194088508),(808,140202833731774),(811,633896634412146261481529671855),(814,137454121574547),(816,3318031),(818,2695441),(820,31133566412661803815411720),(821,43985028694024),(822,3173083187703512612868),(826,436899745416683537),(828,3514649),(829,3547417),(830,1144032512986611838),(832,3350811),(834,32039854985043497118449708),(837,66497856856305024539598900),(839,1788082987385102340),(841,3252519),(842,563003285104361501),(843,3350823),(847,3481897),(851,436899746759098376),(852,1783483730447679532),(853,1751958535203831884),(854,1819512527466643500),(855,1842030525603495980),(861,886403153092134329877170602060),(863,38085074455495893823635532),(867,53332153065494),(873,3547447),(874,1806001730732277836),(875,1824016129241759820),(876,140754603163823),(878,828762948495523990),(884,3547457),(894,3481929),(895,197367706468360),(901,4686022485557973049373),(903,12282208403),(906,175925887311889),(908,572025878327296055),(945,139102650925213),(952,13209454080476299665487),(955,136354073264332),(969,2924897),(971,1148555906038071348),(1000,314468810091802611546893508612),(1001,139103322087600),(1005,16980386007),(1056,37480611536681379444654108),(1060,136349240836228),(1061,14497120403),(1062,436899746759081992),(1090,180325276221481),(1094,99140108531157698039382057),(1105,1720444885033271358),(1107,3416421),(1108,423386198426435592),(1109,3383639),(1111,3383607),(1112,1396172513025081391),(1113,3416445),(1115,1589839396126687324),(1117,4612235513113774637133),(1119,11806393618973935771654),(1123,180326685523973),(1124,12655038443398636167190),(1129,463918595073040422),(1130,3383679),(1135,563017030408970281),(1147,3514721),(1148,1540300898462031959),(1156,1585447395251560456),(1157,1720444884831944759),(1158,119696643221691613122756637),(1163,1860020734655873062),(1169,15101255837),(1171,1603336996103946245),(1173,139102718148765),(1176,1860043276791988246),(1181,119688342114800850189107244),(1183,16980336856),(1184,3383655),(1186,1720444883154198590),(1189,855784546460033047),(1195,3121509),(1197,32988570238984),(1198,175930249445405),(1199,436900846270488598),(1201,1396185707164614694),(1205,2629929),(1222,3449129),(1223,14094467165),(1225,16711868600),(1226,162730942472230),(1229,1855551774141546556),(1235,139102919516317),(1237,175930383720496),(1241,4686022487209388245054),(1252,436900847075967036),(1253,563017030140674077),(1257,139104932864184),(1259,1148556458747240655),(1262,563017030878871612),(1264,120411020517526),(1266,17114554525),(1268,255045270354460631542750691368),(1270,136904298913976),(1271,936844940499099784),(1275,1148544913740849359),(1277,16711950520),(1278,218254266122244),(1286,43985162911752),(1296,15385147566807593812028),(1297,1783483732595425356),(1303,1143993478645817425),(1306,22542538801174),(1309,1135030266232430748),(1315,1117010917370028164),(1320,34087612104721),(1326,16980582584),(1328,572008833749540902),(1329,4686035998008136097852),(1330,279253416017051656),(1333,990895282853224595),(1334,216195324652470280),(1337,1148555359906676919),(1338,140203706245310),(1339,175930249560093),(1341,3449113),(1350,8781681617762845589669),(1351,18790817814),(1353,1071983720075542734),(1354,56630687752199),(1355,1540300897656692758),(1357,38387490413869084560539692),(1361,314474552821487180410968842286),(1365,140203236565127),(1368,140753327751217),(1376,138551150108828),(1379,1603336999258103813),(1384,1612345298226176038),(1386,1711437685778513980),(1392,1720444885033402430),(1393,1135007172124975158),(1395,1135033560404377661),(1396,175930249420817),(1398,1130533264211607716),(1400,8412697201092008231062),(1401,218256749289476),(1402,13208364209366676987945),(1404,15975164124848787365896),(1407,1441220602986995729),(1412,125358822801540),(1416,170428463505427),(1418,27179327494),(1424,1585335794821480477),(1435,14094708658021262041135),(1436,16711909591),(1437,13023973324872827199510),(1440,8412706204990915739805),(1446,1720444884831576111),(1455,1639378441399271473),(1459,1373656166504710220),(1460,1396146124343336982),(1462,210564999929897),(1465,14020088501504192159789),(1480,14765711556),(1481,7674764365205163180177),(1483,224855966539780),(1484,175930384293947),(1487,234202575329607684),(1495,1148555359436914878),(1496,1026940576305135822),(1504,14093884496543492988990),(1505,9298167939327409668252),(1506,140202833838225),(1507,1747456585514975276),(1509,193520556818449),(1518,175930383761463),(1519,1819512527466668073),(1520,14942434715138039472204),(1521,127008761110703),(1523,981902380337037398),(1525,16711868509),(1527,6308945927),(1530,4612122901679794528278),(1532,136904097587398),(1547,37782510954696409709248534),(1549,14765744324),(1554,17114800312),(1563,56630687752233),(1569,563003285842878486),(1575,1153061707239112879),(1578,8301967182757513920662),(1579,1153061709118496990),(1584,125908847050885),(1585,1153061708313141438),(1589,972895731106570390),(1598,572025878327255069),(1600,34088082022438),(1604,136904097587335),(1605,1040453574143393927),(1606,16711950552),(1609,1396185707164614678),(1611,8781690558432586162184),(1614,18790662161),(1623,188023401275411),(1630,7563957791726800871560),(1636,1148518522240155798),(1639,162730472669201),(1648,14647975850252555231250),(1658,140202833797270),(1659,136351858475049),(1662,563017030140936221),(1675,314468810017979606455237853228),(1677,193520556818509),(1678,871547570499917315161912098860),(1690,1148536114761842854),(1694,136354543149262),(1700,130857387704455),(1706,15101255863),(1709,1315079681447624741),(1713,15237402456538739040278),(1714,15237582618667923464254),(1715,1819524075560099884),(1716,14020088496555651866684),(1718,193522435891277),(1722,1711436586065633325),(1723,732949363068065805943653335046),(1731,140203236565190),(1737,175928102076445),(1738,855785096552431751),(1748,140754602934447),(1754,1603338098971279396),(1762,1013423728363749521),(1765,1008906931979452512),(1766,1035951066040688711),(1767,4685936919365754150934),(1774,1860056473280561207),(1775,136351724003460),(1776,828762948696924326),(1780,127008761045158),(1781,8486511197877111808041),(1782,136354543165644),(1789,1720444885033271343),(1793,470472832268456805746699124823),(1794,21104030004188964766253810777286197294),(1798,127001042673703),(1803,108202661326193491427246103),(1821,6493961058811382956168),(1823,32038674262801896899411984),(1829,14906410421715883859997),(1830,140754602909886),(1836,193520556679197),(1838,140753327480999),(1839,175930383654953),(1848,1445725305884565583),(1850,175925551816745),(1851,572025878663061559),(1867,477415098693165062),(1869,436899746087575560),(1881,175924880678941),(1884,1819512527667970077),(1885,125358352932996),(1886,175926021578769),(1894,855784546461073543),(1898,1040435979809603719)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2733144 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x3974424851700a1 0x7ec2bf8de91a92 0xd9c23c81211836 0x140c1498589017e) (w 0x182c31e806f10fa 0x220c02485eb0a0e 0xa7c67b892310ce 0x223207cc007001a)) (q (w 0x320457c80d30e02 0x1e9c206825914da 0x1ac0cf84e1066e 0x248c4338425001a) (w 0x48600380f91122 0x56c2f1845105cd 0x21f405f8d870af6 0xa7c07c88910242))) (q (q (w 0x22fa07cc7c5001a 0x13da090c0d90dbe 0x87c1b681210f2e 0x1c270811101a6) (w 0x17e46b68bc68243 0x454459873f03ea 0x3dc53286730cf6 0x31f467b88910242)) (q (w 0x1ac441829f060e 0x124283819f0916 0xfa090c00d01f2 0x42c26c8c8b0182) (w 0x1c2818425017e 0x2fe42c812110fa 0x1234235843313b9 0x1c6453084c307d6)))) (q (q (q (w 0x67c183832f0b7a 0x1ac44180c18ba6 0x340248507006e 0x219c22f852901f2) (w 0x10ea01bc859017e 0xdc43e86471a7a 0x109405f886708be 0xe1c29d403790b2)) (q (w 0x2a32022c071008a 0x1124028884b07fe 0x56c67b83f106ae 0x39dc4488aab1b0e) (w 0x1242c4857d0216 0x30dc43e8503053e 0x1344173800f001a 0xdc22184e708ce))) (q (q (w 0x15bc6ee40bf800e 0x37407b8c970ce2 0x27bc0df40f9865e 0x2a4c6a480450a6e) (w 0x15f411780fe808b 0x1e9c20c80450afe 0xa7c1978a510292 0x2244281810b01ba)) (q (w 0x2fc43384430036 0x3401b8c3710fa 0x174c07c401b800e 0x30dc43e806b0092) (w 0x1122022c00d006e 0x361c0ad8cf70f2e 0xa7c02288911556 0xdc61b887d0886))))) (q (q (q (q (w 0x36003801b001a 0x14a407480f1007d 0x3b3200dc45f004a 0x96003823f0372) (w 0xe2c07f807300a5 0x7ec14c81b9012a 0x52424f81250206 0x34057403781d6)) (q (w 0x263c33a4045800e 0xbcc09d816b0f4e 0x219c212804503a6 0x8fc05581bb0036) (w 0x14e003800d1072 0x333c23f82ef0d41 0x4ec0b587a71722 0x1f14055805302c6))) (q (q (w 0x219c0dd8045047e 0x1c00688390036 0x6042ea858c80a7 0x70c066856104ca) (w 0x1ce003823f0376 0x97c06682470b49 0x1a9c201807303ee 0x19b4069803906f2)) (q (w 0x32c54787a7018e 0xc1c24580890cea 0x17ac305863d00a6 0x114035823f1106) (w 0x219c21281bb10fa 0x3441c88590036 0x3a6a01cc0070092 0x5ac3d3836d131e)))) (q (q (q (w 0x2ac077813b043e 0x6ec022806b047e 0x20e400d8867084a 0x2e42029c007001a) (w 0x70c51d81f702d6 0x34d410f804f071e 0x1242f580ef0686 0x20e400d823f0376)) (q (w 0x22440298007001a 0x6e42c80450072 0xc4c07a825f0081 0x51c055806900fa) (w 0xbfc2b787c501a6 0x12e40ed80c51152 0x139c221823f0c16 0x6ec43e83750092))) (q (q (w 0x1ac00d800d1072 0x212201cc007008a 0x1ddc012858b056e 0x1344173870f0676) (w 0x20e41a1823f0156 0x17e2012c007001a 0x19cc08a88b30712 0x1f14183848b0c22)) (q (w 0x141c01c8891004a 0x288c22184e708ce 0x220c1ba825707ae 0x6ec43e804906de) (w 0x20e400d804500d6 0x2122012c007001a 0x127c11f80370d16 0xde00381490e1e)))))) (q (q (q (q (q (w 0x3154215822718c1 0xe62298149093e 0x10fc338841d1261 0x34c6ef80f706d2) (w 0x37b401b822f0072 0x2ac24f84530626 0x1ac0dd887d047e 0x20e400d8443008a)) (q (w 0x1c0128867001a 0xe60868776806f 0x10612c81d915fd 0x52c09f8dc50071) (w 0x12346b440399bda 0x12fc25e840f1166 0x3dc4548a0d0ce6 0xc4c01c81fa809f))) (q (q (w 0x89c63080708073 0x23404980b51a7a 0x9940e9802b044a 0x114c5c98039030e) (w 0x10640068839047e 0x13c06980070296 0x1f1418380410f4e 0x220c0248507006e)) (q (w 0x6c1ba804500d6 0x3441c81bb10fa 0x6e003802510ce 0x189a015c0070155) (w 0x8141a18aed06ca 0x18cc1e781870ac2 0x20e400d889109aa 0x1c0128867001a)))) (q (q (q (w 0x3224056803e801b 0xd9a00dc39f059a 0x109421d83170272 0x150c2de4025800e) (w 0x1efa01bc5d300de 0x174c01b80251396 0x943dd4039865e 0xe443088630182)) (q (w 0x27845e1403980d6 0x1ed40448a8f01a6 0x20cc417806b004a 0x17ac2838039106a) (w 0x14a409984250006 0x6c024800d08c2 0x6e00684610a52 0x6433e8c6b0151))) (q (q (w 0x14a4212828d007a 0x6600d800d08c2 0x213a00dc17b0019 0xa3442e8037191a) (w 0xc42980490a0e 0x64416801b001a 0x9e42cc8438804b 0xc540bc814f0a36)) (q (w 0x12c0288479007e 0xe60038137001a 0xae00381430055 0x108c36c85b700fd) (w 0x18bc4f2802b0676 0x2132015c007001a 0x9941ae85a70806 0x1160038561084e))))) (q (q (q (q (w 0x105c2af8ab10769 0xbec7268be70962 0x1e7402283c50846 0x1ee4225848b0cea) (w 0x34024862f0056 0xe4035803710ba 0x214c0128465109e 0x1242838019105a)) (q (w 0x4aa00cc00d0006 0x37419783331b9a 0x9ec12e8438804b 0x1a5201bc007045e) (w 0xe4c1278267145e 0x21ac01b87c91582 0xc02485eb184a 0xfc00d8465042e))) (q (q (w 0x12c23c813700a2 0x9401cc007001a 0x119417980190006 0x12c00d8137042e) (w 0x1ed2012c007001a 0xdd425c80e5006e 0x94419882f0072 0x85c23c8465007e)) (q (w 0x4dc025801b00a2 0x3400180190092 0x21c430401b800e 0x6c29f8003186e) (w 0xcbc00c8049001a 0xfac12a83c8804b 0x17c44ad84ef02e2 0x9461b8ae700d6)))) (q (q (q (w 0xc00c85eb01ba 0xcbc02485d30036 0x30dc00d4025801a 0x392c3df40378032) (w 0x1cfc6b6802b0dae 0x310c33c867b0dce 0x2184035824101ee 0xb541e9803706b2)) (q (w 0x6c00680030092 0x9600c80dd004a 0x92432681671acd 0x15cc36b83a7172e) (w 0xc841eb82571152 0xdd403584b903b6 0x1043cc40378ba6 0x21c01787b50296))) (q (q (w 0x20d401b882f0c76 0xbd201cc0031066 0x12c43cc8da9008a 0x1ed424580e50082) (w 0xf4c317882f0056 0x1ac1ba8039107a 0x6c00c80490a0e 0x3400180251066)) (q (w 0x754014839c8033 0x6e37b869900c6 0x96003815f04ed 0xa625c808f006d) (w 0x94014803d05c1 0x8fc1888c2502ba 0x1240068019038a 0x101c16c4029800e))))))) (q (q (q (q (q (q (w 0x12e46218a8f12be 0x9401488810226 0x8fc18880030092 0x340ae81c5184a) (w 0x9da014c0070032 0x8fc18889fb1b96 0xa400c800d038a 0x16b448b400d800e)) (q (w 0xc1c4e5834f0dbe 0xa600382168033 0x612015c00702f1 0x1c14b4039800e) (w 0x11600380d08083 0x8fa024c00702e5 0x1c13c404f800e 0x14e003829c80a3))) (q (q (w 0x45a031c007058d 0x1c13b4069800e 0x1c6003822e80df 0xea039c00705c1) (w 0x1c174403b800e 0x1fe00382ec80fb 0xb4a047c0070619 0x1c18b4093800e)) (q (w 0x2a60038796812b 0x2e7a055c0070631 0x1c20d40ad800e 0x2d6003830e815f) (w 0xe5a05fc00706ed 0x1c1ee40c5800e 0x34600383f4819b 0xcea074c007085d)))) (q (q (q (w 0x1c21e40eb800e 0x3c6003847081df 0x11d207ac0070745 0x1c23d40f9800e) (w 0x42e00385108207 0x712086c007088d 0x1c0104113800e 0x12e003804a8043)) (q (w 0xa5208ac00702fd 0x1c21a4117800e 0x48e00381348243 0x116a09ac0070561) (w 0x1c6ad4137800e 0x4ee00385408273 0xf3205dc0070175 0x1c345413f800e))) (q (q (w 0x50631d814e800f 0x324a097c12f0999 0xbe416e8681017a 0x2f634283a704e6) (w 0x21620a1c3e1111d 0x2b040e1414f846a 0x4f4082838482a7 0x51c076808d00da)) (q (w 0x2365e083c880db 0x142c28683610091 0x2d7c75c8b4d0b52 0x19c1af884c8093) (w 0x26cc12d8be1081a 0x192435680cf0d62 0x174c2b583350d5e 0x174c0468ae081db))))) (q (q (q (q (w 0x35b42f286ac811b 0xfe40a380fe820b 0x2da412980d30f4e 0x1e3c36988f7020a) (w 0x3b443e808d0f22 0xd3c5cc820d05e6 0x1f1444184251356 0x174c19788731396)) (q (w 0x249c022408d801a 0x1a2411b89630272 0x1b5435580bd0cce 0x2b845e08d751ada) (w 0x22cc47b8b11128a 0x1b9c45788d5114e 0x220c04686df0dc2 0x174c19788731396))) (q (q (w 0x740564045801a 0x210406c83bb06d6 0x12d425d884d0cd6 0x51c3d380fd081a) (w 0x1d8c5a081e506ba 0x109408884ab134e 0x76006888f1106 0x2c5407b800115e5)) (q (w 0x2cdc75c86090d52 0x834369867b1622 0xcbc1a782f71356 0x1a343ae80488003) (w 0x1cfc3a580b71cb2 0xd3c4d5820d0002 0x1f445b44001865e 0x32c6c98eb909da)))) (q (q (q (w 0x1b4c47b80b71cb2 0x1f1400087910f1e 0x1144398883003a 0xcbc1a782f31356) (w 0x14c00e4001801a 0xbac486401d911e 0x12647b8e590196 0x2c44024801d0f89)) (q (w 0x1b8c37388af14f6 0xcbc02280010dbe 0x3405788391106 0x1b407d400190b2) (w 0x4433401d812a 0x11608a802a8003 0x4840228a4700dd 0x34000804f015e))) (q (q (w 0x6b404980408003 0x13c09a83130582 0x442c406d8242 0x2c44024400190ce) (w 0x1b8c37388af14f6 0x30c1c240498dbe 0x29402b808a811b 0x28407b4057814e)) (q (w 0x1b7c33884f106a2 0x22e19785091676 0x3bc01f81150051 0xd601a81908053) (w 0x2861c087931ad9 0x2962a988b71ad9 0x1b842aa88af0179 0x9241a789dd0dbe)))))) (q (q (q (q (q (w 0x29e0508335074e 0x347205bc1330001 0x23dc020826b1162 0xbcc17c83050da6) (w 0xc9432687910f1e 0x7ac2e988550096 0x29a05ec32f029e 0x44405e84b50976)) (q (w 0x14040f585d310aa 0x341978851029e 0x6b46f040a78002 0x13c01d8071017b) (w 0x12c05b80a7105a 0x11401240a78002 0x1ba45ee882d009e 0x112c2458ad50f0a))) (q (q (w 0x29c05b81eb0f72 0x213a012c0010096 0x9601280010266 0x29e59c8a3b0405) (w 0x2de00680af0049 0x13c061c13b086d 0x54415640d988c2 0x115c22a80d306da)) (q (w 0x1e4448540ed833e 0xab407686d30962 0x30a077c32f033e 0x20bc02781130022) (w 0x31ac2e980d301de 0x10ec495836707c2 0x217c280842508c2 0x400180b710c2)))) (q (q (q (w 0x1212061c00d004a 0x1c641858a610aa6 0xcbc2e9830713ba 0x24fc57840ef833e) (w 0x34c006842508c2 0x3bc434806b14ca 0x218c42f832f033e 0x1eec000800310c2)) (q (w 0x3401280b70186 0x44c00880d88187 0x2dc01280c3105e 0x2bc42740018002) (w 0x600680250002 0x346c54b83e516cd 0x2cec46484f104b6 0xccc045820d0466))) (q (q (w 0x220c2da82b3065e 0x4600080dd0972 0x9609081ad0db9 0x22e09081b31b29) (w 0x13c0228ddf00d9 0x223c41c812100db 0x3aec32b40b78022 0x11fc233844108de)) (q (w 0x10412e82f314c6 0x42218045016a 0x1f140068121009e 0x174c31e883919fa) (w 0x182c00880b70bd6 0x364a008c0010972 0xcbc3df88790092 0x40018431024e))))) (q (q (q (q (w 0xc000860f021a 0x2d2024c0110096 0x380c047804f067e 0x21d441d887f009e) (w 0x3402580030972 0x124000804b14ba 0x39dc00040498022 0x8c15d40b78092)) (q (w 0x2d406981ad089e 0x20c4027806f06ea 0x266a011c00d10da 0x1a5c2d083090aa2) (w 0x76c06784030ade 0x20cc28082df13d2 0x298c2e984b9106a 0x97417980bd0187))) (q (q (w 0x12e401180b50082 0x76c1eb81cc817b 0x20cc1db83750186 0x22ec05e804f00a2) (w 0x174c02580030046 0xdd407240238972 0x2f6006886d0f7a 0x33f43df808f1c05)) (q (w 0x8c20f804f017a 0x17ac02580030972 0x12400880010ba6 0x159401a4011816e) (w 0x12ac0ba81650882 0x33845114023801a 0xed201acd1b0436 0x12e412a83030b2e)))) (q (q (q (w 0x1417b893a8093 0xcac35440059392 0x94416d40b78662 0x120c17b8a9b0d52) (w 0x1425c84890b2e 0x1c2a002c0490972 0x251401a40bd8bb6 0x39c446a8a7b11ee)) (q (w 0x397c36f86e30dce 0x12e406380bd0d52 0x4b402480b70092 0x8a01ac8830972) (w 0x223c01a87c508ce 0x8e00880010886 0x35201acb6d1bf5 0xdbc17c8249019e))) (q (q (w 0xd4035803705e2 0x12e4441887311be 0x4400680010ba6 0x1fc0c840238046) (w 0x425c84fa806b 0xc9c6b28670816f 0x44c0358e0301f2 0x21d443f883b009e)) (q (w 0x2f600680030972 0x2c546708d670009 0x2fbc06380490112 0x20d441987b500d6) (w 0x65c51a40058972 0x34c049833f0576 0x1cc037804102c6 0x3440028113009e)))))))) (q (q (q (q (q (q (q (w 0x2dc05e80030c6a 0x1601180110002 0x39dc41a80371065 0x1efc3e080368093) (w 0x2262e984b919fa 0x38ec3d280370f45 0xc9c15d823d048a 0x1934018802d00ca)) (q (w 0x1bc179819101a6 0x1cc05a804100fe 0x12402781130112 0xc00880010972) (w 0x3400285d30046 0x462e08b08800b 0x3a5a011c00d10e5 0x234c0958a950346))) (q (q (w 0xcbc016c0dd06ea 0x1eec001886110c6 0x4433863501a2 0x58201bc00510d2) (w 0xd6c05888c70342 0x1bf465788f915a2 0x19c433b88ab1282 0x170c035837501f2)) (q (w 0x217c01b882f0226 0x219c001886110c6 0x3400288690002 0x358c07382ac806f) (w 0x406e88af11aa 0x14409f4049865e 0x154014804103de 0xd3c07b824f05e6)))) (q (q (q (w 0xcbc00080dd1356 0x12433886df0096 0x174c002800310c2 0x21840008c37006e) (w 0x1ba024c0050006 0x13c00280451b96 0x385c45140518226 0x1a415f8327032e)) (q (w 0x2504089804f01a6 0xbcc0f8405591aa 0x373c22780f70076 0x140443188ab00aa) (w 0x2184000837510be 0x600680050006 0x1ac000867101f1 0x124417811300a2))) (q (q (w 0x6002803710ce 0x262002c48d1c09 0x34428800100ba 0x27b201bc00d10ea) (w 0x20c201dc8730226 0x21b4089804b186e 0xdc011800313a6 0xde006800110ea)) (q (w 0x1ac06089230f79 0xc4f6886d0096 0xdc437800110e6 0x20c201bc00d10a2) (w 0x442880370076 0x88c0124037801a 0x13c02280b50e1e 0xee02585ce804b))))) (q (q (q (q (w 0x431d8465186e 0x21cc006800310da 0x20c201bc00d006e 0x431d803700fa) (w 0x2ca01bc00d10e6 0x14c06684ad0292 0x2ec2024c639094a 0x1094323843b0926)) (q (w 0x50a028c00d08be 0x2c00084e70fb6 0x2e00084e70286 0x7ec00781070249) (w 0x16842bf857d00e2 0x7f465e82290102 0x340a682670832 0x156491800080a7))) (q (q (w 0x17c432680a310f9 0x1f1418380510e32 0x174c00084e700aa 0x146197800b1106) (w 0x1c64573850101d9 0x2ce423f85eb065e 0x18ec01d8003084a 0x540a4800108c6)) (q (w 0xdc0008051099e 0x355441c40518016 0x2fac2fa40558002 0x1e6457f86e11166) (w 0x5240a58ae30f6a 0x18ec01d80150216 0x144267805508c6 0x2c2e985eb0002)))) (q (q (q (w 0xee31d807c802b 0x400a808710b1 0x1560a0800080a3 0x15400084e701dd) (w 0xdc00580510f72 0xec416814f10aa 0x2e00a800110b2 0x34090805b1071)) (q (w 0x2774002864c802b 0x1f1418381710e32 0x174c19788830016 0xe045514005806e) (w 0x358c3bd874105ca 0x15246e78375097a 0x140419a80050222 0x374441800109ce))) (q (q (w 0xdc2e9832f0016 0x29ac152805280a3 0xb9464e82f30f4e 0x220c273877b0ce2) (w 0x127c0a48111111e 0x383457040538002 0x22bc46a8d63055a 0x14c53b87c480ab)) (q (w 0x12fc25e80550dbe 0x374028887d0a92 0x544478051865e 0x20e4000800b0886) (w 0x1b441c40158242 0x4273814300b6 0x142029c00d0886 0x2c00a80530bd6)))))) (q (q (q (q (q (w 0x1fc08480c480a3 0xa60228029007e 0x377c014808f0115 0x20e40278045004a) (w 0x5402985eb00a2 0x2c546b340158016 0xa62e08b40804b 0x1c0ab82210321)) (q (w 0x16a003c00d0252 0x9440b74051801a 0x2d2002c32f000a 0xa600680710052) (w 0x20c1b58191026d 0x7fc04885f70512 0x1e9c20c802903ee 0x340a4849f14a2))) (q (q (w 0x33dc028888f000a 0x542218001065e 0x16005883901ba 0xa600680350055) (w 0x154c37186171445 0x27741a784bf097a 0xdc2e9800b0c9a 0x252c528402b860e)) (q (w 0xd619f804f0552 0x52c12f87d31725 0x3aca028c0490832 0x92029c16912d6) (w 0x15a012c00b17de 0xd7c03c88850cca 0x9425f8d170812 0xcac0298d670cc2)))) (q (q (q (w 0x1443d38259006a 0x3d4024822d0f8a 0x220c0058639093a 0x1ac01b80050002) (w 0x1640564025802a 0x263453d805f193a 0xd612c87150dc6 0xd43d384190235)) (q (w 0x1c1798071067e 0x13c3e28149093e 0x1a7c6da8d76800f 0x19dc0b68361114e) (w 0x2fbc67089fd0ce6 0xd6349806b018e 0x19cc07b80d719c1 0x345c2a9835f1442))) (q (q (w 0xcc419586a9006a 0x237c00383070056 0x1ac012888f0ba6 0x220c00a800b006e) (w 0x25c0028001053e 0x54c02040018002 0x13c00180bf0576 0x136c16540058226)) (q (w 0x2ac21180c9001e 0x223c003c3490c56 0x17ba005c0011122 0x43208bcb0ee2) (w 0xbe4194834e802b 0xae1968ebc804b 0x3f41b886ff07cd 0xd6441847f019e))))) (q (q (q (q (w 0x1cfc013867b0d1d 0x1aa401a8641109a 0x1034574802b0d5e 0x9e0128883013e) (w 0x763d381470039 0x279427081e5004e 0x20e4448800b0a02 0xae000802310b2)) (q (w 0x23dc00a84e10039 0xac36f86e71282 0x28442c88911106 0x400580230a02) (w 0x760338026802b 0x38fc2d7895716e5 0x2574012801d065a 0x20e44418501069e))) (q (q (w 0x122c011830710b2 0x7600580150f8a 0x108459087710d7d 0x1b9c4a088b311ee) (w 0x418386df0dc2 0x28400a87c5003a 0x8c441800b0a02 0x181400689d6802b)) (q (w 0x17ac291842508be 0x216400a88670016 0x39200ac0011122 0x8ea00ec4b706f6) (w 0x1d5437488b311ee 0x28435d87570e9e 0x1404072801d0966 0x7a00ec00106ea)))) (q (q (q (w 0x234c0d18a95005a 0x19c236401f86ea 0x139c02640278002 0x20e4088800b06ea) (w 0x37c433402b802a 0xae00088910056 0x22445e286511a79 0x1f1400e88670002)) (q (w 0x220c00f83270056 0x20e406e80270f4e 0x2e011800b002a 0x5601f80a90cb9) (w 0x4840278341008d 0x48c0098062803f 0xafc15d80430586 0x11405a80150366))) (q (q (w 0x224400f8121009e 0x429185050016 0x27dc007400b801a 0x55c11585bf0ace) (w 0x1c41db8115010a 0x126408c803f01d6 0x13844f280951916 0x2244005887d0af6)) (q (w 0x3e0008859084a 0x19ec45982eb0815 0x1cfc39a82530dd2 0x190434a80cb018e) (w 0x38fa009c48b081a 0xd3c0128353065a 0x101435f4015860e 0x10845908e5909e6))))))) (q (q (q (q (q (q (w 0x1b8437388b311ee 0x7ec1048013002a 0xc1c27084990232 0x220c00787c50916) (w 0x15ec00b888f1072 0x224442c82b910ce 0x3e000800b10fa 0xc9c0f984b1175d)) (q (w 0x14d464b87a70b6e 0x27941b681e5011a 0x223c06e87c5009a 0x2c43e857b000e) (w 0x119c03a88911072 0x34273800f0886 0x29434240138002 0x2ebc0c185d10412))) (q (q (w 0x305c193832d0962 0x4c183848b17ea 0x223c0b88c430d8e 0x21f44398883000e) (w 0x20e406e88910016 0x3e0068001001e 0x2244005847310f9 0x3e000800f10ce)) (q (w 0x48444884d710f9 0x4005800f009e 0x2c08e88928017 0x9c03d400f8002) (w 0x217406e837511a6 0xc440804b1326 0x3c41e88770016 0x3e0068001007a)))) (q (q (q (w 0x3a009c4e1014d 0x3e005804b184a 0x2c007803d00e5 0x2c0258c250002) (w 0xcb40cc80188017 0xc4098400f8016 0xa40378341189e 0x13c3178073016a)) (q (w 0x2a00ac00b0226 0xc44840179cea 0x20f443580af05aa 0x66006800b0002) (w 0x6400080731121 0x34200cc001007a 0x44014401f8c56 0x512008c00b001a))) (q (q (w 0x3ac020809b023e 0x3cc27183c501d2 0x2401080b90072 0x3403a82e70022) (w 0x26005846719ee 0x5a448480170d09 0x1a7c37e86e70e7e 0x21b433b86790cf6)) (q (w 0x9040b88c4306b2 0x1ac06e8c37151e 0x46006800b015e 0x27f43a788a7158d) (w 0x35c06d8a230d76 0x11b41b780a107ae 0x20c4419850106ea 0xc30c8011106a))))) (q (q (q (q (w 0x1ac05784430012 0x34000800b003e 0x213c23084ae8013 0x219c0018861186e) (w 0x2c00c8009105e 0x19ec39f8d6c8013 0x3841b78a8f0326 0x1f1406e8053001e)) (q (w 0x220c4398839111e 0x3400580af00d6 0x1ed400e8832801f 0xc30c80111062) (w 0x2c00680af001e 0xc0098dea801f 0x1c007882f10ce 0x1e00580190012))) (q (q (w 0x6a004c10306a9 0x33244a089fd032e 0x35c06d86bb1446 0x11b405083d701a6) (w 0x13c43e850106ea 0x1ac439836f1106 0x3e00680010016 0x38c05d8be3040d)) (q (w 0xcc05c84e314e6 0x13c76a857b13ca 0x2f7a008c00d0686 0x33f41da8b150bae) (w 0x16e45d784b117de 0x1f145e1848b060e 0x3c2bd801114ea 0x244418467111e)))) (q (q (q (w 0x2c05784430686 0x54002400f801a 0xd0c004800f000b 0x14433400f8016) (w 0x1c0048343001e 0x4ba002c00b0032 0x1e105862d0936 0x2fe43d5836d0cd1)) (q (w 0x217431684cf0296 0xc31d888105aa 0x21dc035883d1122 0xe00680010016) (w 0x14001803b1121 0x117c00340038002 0xd2a003c63319ea 0x25043728af504d2))) (q (q (w 0x9644ca86990d3e 0xbc225814b0f3a 0x214403b819f0c62 0x18cc42c882d029e) (w 0x1e006800b000e 0x19c419388af0201 0x315c07b8c630b6e 0x374319887d0af6)) (q (w 0x1ac61b83d309aa 0x25c41c40098016 0x1400180070012 0x27408781c2800f) (w 0x72c1a180611992 0xf3c5e281f703f2 0x275c26a80d31a7a 0x18cc035887d08da)))))) (q (w 0x139c0788143009e 0x34005811710e6 0x355442c86250002 0x1c0028003022e) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  intro h10 h12 h16 h28 h32 h33 h36 h44 h52 h56 h58 h59 h64 h79 h100 h106 h116 h120 h122 h123 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2733144 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4021,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1068 85),Z2009,(R Z3205 u122 122)⟩,⟨⟨Z287,Z4153,Z287,Z287⟩,(R u121 Z1277 121),Z2332,Z3449⟩,⟨(R u79 Z645 79),(R u32 Z1513 32),(R u57 Z2490 57),Z3660⟩,⟨Z924,(R Z1791 u33 33),(R u120 Z2840 120),Z3876⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4044,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1108 85),(R u57 Z2080 57),(R Z3259 u123 123)⟩,⟨Z372,Z1352,Z2369,Z3514⟩,⟨Z713,(R Z1549 u96 96),(R (R Z2593 u116 116) u122 122),Z3733⟩,⟨Z946,(R (R (R u36 Z1844 36) u44 44) u52 52),(R u120 (R Z2908 u116 116) 120),Z3910⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4086,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1159 85),(R (R u106 (R Z2169 u74 74) 106) u122 122),Z3318⟩,⟨(R u65 Z447 65),(R Z1392 u123 123),(R Z2404 u15 15),Z3566⟩,⟨(R u79 Z774 79),Z1597,(R u37 (R u21 Z2710 21) 37),Z3775⟩,⟨Z984,(R u37 Z1908 37),(R u121 Z2944 121),Z3955⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z4134,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,Z1220,(R u106 Z2252 106),Z3388⟩,⟨Z532,(R u85 Z1478 85),(R u79 Z2427 79),Z3615⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1728 36),(R u120 Z2792 120),Z3820⟩,⟨Z1023,(R u37 Z1959 37),(R u121 Z3138 121),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4027,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1076,(R u36 Z2024 36),(R Z3210 u122 122)⟩,⟨⟨(R Z298 u69 69),Z4159,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u10 Z1305 10),Z2344,Z3488⟩,⟨(R u79 Z656 79),Z1518,Z2551,Z3666⟩,⟨Z928,Z1811,Z2850,Z3881⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4049,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1112 85),(R u121 (R u106 Z2100 106) 121),Z3291⟩,⟨Z393,(R (R Z1364 u28 28) u59 59),(R u106 Z2373 106),Z3521⟩,⟨(R Z723 u74 74),(R u32 Z1554 32),(R (R Z2616 u52 52) u59 59),Z3747⟩,⟨Z959,(R u101 Z1889 101),(R u57 Z2923 57),Z3916⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4098 u60 60),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1170 85),(R (R Z2191 u44 44) u59 59),Z3323⟩,⟨(R u12 (R u10 Z462 10) 12),Z1429,(R u79 Z2412 79),Z3572⟩,⟨(R u79 Z807 79),(R u32 Z1608 32),(R u101 (R u85 Z2736 85) 101),Z3782⟩,⟨Z989,(R u37 Z1913 37),(R (R (R Z3100 u116 116) u122 122) u123 123),Z3960⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4139,(R u36 Z160 36),(R u36 Z160 36)⟩,(R Z1229 u96 96),Z2276,Z3418⟩,⟨Z554,(R u85 Z1487 85),Z2437,Z3619⟩,⟨Z896,(R u106 Z1758 106),Z2797,Z3825⟩,⟨(R Z1037 u116 116),(R u37 Z1970 37),Z3155,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4032,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1080 21),(R u120 Z2045 120),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u79 Z334 79),(R Z4166 u60 60),(R u79 Z334 79),(R u79 Z334 79)⟩,Z1319,(R Z2354 u42 42),Z3500⟩,⟨Z671,Z1533,(R Z2566 u58 58),Z3703⟩,⟨Z932,(R Z1815 u100 100),(R u120 Z2888 120),Z3886⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4057,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1131 21),(R u106 Z2144 106),Z3296⟩,⟨Z403,Z1369,Z2382,Z3545⟩,⟨(R u79 Z757 79),(R u32 Z1562 32),Z2636,Z3756⟩,⟨Z969,(R u101 Z1894 101),(R u57 Z2927 57),Z3943⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4125,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u32 Z1187 32),Z2201,Z3328⟩,⟨(R (R u10 Z484 10) u42 42),(R (R Z1445 u76 76) u96 96),Z2416,Z3578⟩,⟨Z830,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2753,Z3787⟩,⟨(R Z1010 u28 28),(R u101 Z1936 101),Z3105,Z3984⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4143,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R u57 Z1245 57),(R u101 Z2304 101),Z3432⟩,⟨Z558,Z1496,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3639⟩,⟨Z903,(R u36 Z1771 36),Z2823,Z3837⟩,⟨(R Z1041 u116 116),(R u101 Z1987 101),(R (R Z3179 u58 58) u64 64),(R Z4011 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4040,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1104 85),(R u120 Z2057 120),Z3241⟩,⟨Z345,(R (R Z1338 u74 74) u122 122),Z2365,Z3508⟩,⟨Z701,Z1545,(R (R Z2588 u116 116) u122 122),Z3719⟩,⟨Z941,(R (R (R u36 Z1839 36) u44 44) u52 52),(R u120 Z2900 120),Z3902⟩⟩,⟨⟨⟨Z88,(R Z4062 u60 60),Z88,Z88⟩,(R u21 Z1143 21),(R (R u106 Z2164 106) u122 122),(R u120 Z3304 120)⟩,⟨(R u10 (R u1 Z408 1) 10),Z1384,Z2388,Z3551⟩,⟨(R u79 Z766 79),(R u79 Z1591 79),(R (R Z2644 u116 116) u123 123),Z3761⟩,⟨Z979,(R u101 (R Z1904 u69 69) 101),(R u121 Z2940 121),Z3951⟩⟩,⟨⟨⟨(R u12 Z149 12),(R Z4130 u60 60),(R u12 Z149 12),(R u12 Z149 12)⟩,(R u32 Z1199 32),(R Z2220 u123 123),Z3337⟩,⟨(R u12 Z520 12),(R u21 Z1458 21),(R u79 Z2421 79),Z3602⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1703 65) 101),(R Z2776 u56 56),Z3810⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z1940 101),(R u57 Z3117 57),Z3992⟩⟩,⟨⟨⟨Z262,Z4148,Z262,Z262⟩,(R u121 Z1265 121),(R u101 Z2316 101),Z3437⟩,⟨Z618,(R u32 Z1504 32),Z2485,Z3653⟩,⟨Z920,(R u36 Z1775 36),(R Z2830 u56 56),Z3868⟩,⟨(R u85 Z1062 85),(R u101 Z1997 101),(R (R Z3184 u58 58) u64 64),Z4015⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4024,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1069 85),Z2011,(R Z3206 u122 122)⟩,⟨⟨Z288,(R Z4156 u60 60),Z288,Z288⟩,(R u121 Z1280 121),Z2333,Z3452⟩,⟨(R u79 Z647 79),(R u32 Z1514 32),(R u121 Z2516 121),Z3661⟩,⟨Z925,Z1808,(R u120 Z2841 120),Z3878⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4045,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1109 85),(R (R Z2086 u33 33) u42 42),(R Z3260 u123 123)⟩,⟨(R Z374 u16 16),Z1355,Z2370,Z3515⟩,⟨(R Z719 u74 74),(R Z1550 u96 96),Z2594,Z3735⟩,⟨Z954,(R u37 Z1875 37),(R u120 Z2909 120),Z3911⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4088,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1166 85),Z2170,Z3319⟩,⟨(R u65 Z449 65),(R Z1393 u123 123),(R Z2408 u15 15),Z3568⟩,⟨(R u79 Z775 79),(R u79 Z1598 79),(R u37 (R u21 Z2716 21) 37),Z3776⟩,⟨Z985,(R u37 Z1909 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3956⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4135,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u120 Z1221 120),Z2255,Z3395⟩,⟨(R Z538 u15 15),(R u85 Z1481 85),(R u79 Z2428 79),Z3616⟩,⟨Z883,(R (R Z1737 u33 33) u42 42),(R u120 Z2793 120),Z3821⟩,⟨Z1026,(R u37 Z1960 37),(R u121 Z3143 121),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4028,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1077 21),Z2026,Z3211⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4160,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R (R Z1310 u28 28) u58 58),Z2345,Z3491⟩,⟨(R u79 Z657 79),Z1519,(R (R Z2562 u52 52) u58 58),Z3668⟩,⟨Z929,(R Z1812 u100 100),Z2852,Z3882⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4052,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1128,(R u121 Z2102 121),(R u120 Z3292 120)⟩,⟨Z400,(R (R Z1365 u28 28) u59 59),(R u106 Z2374 106),Z3522⟩,⟨(R u79 Z751 79),(R u32 Z1557 32),(R (R Z2618 u52 52) u59 59),Z3749⟩,⟨Z962,(R u101 Z1890 101),(R u57 Z2924 57),Z3917⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4100,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1171 85),(R (R Z2193 u44 44) u59 59),Z3325⟩,⟨(R u12 (R u10 Z470 10) 12),Z1435,Z2413,Z3574⟩,⟨(R u79 Z812 79),(R u32 (R (R Z1627 u16 16) u28 28) 32),(R u101 (R u85 Z2742 85) 101),Z3783⟩,⟨Z990,(R u101 Z1932 101),(R (R Z3101 u122 122) u123 123),Z3981⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z4140,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,Z1235,(R u37 Z2278 37),Z3425⟩,⟨(R u79 Z555 79),(R u85 Z1488 85),(R (R Z2456 u44 44) u64 64),Z3620⟩,⟨Z898,(R Z1761 u100 100),Z2798,Z3830⟩,⟨(R Z1038 u116 116),(R u37 Z1972 37),Z3158,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4033,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1083 21),(R u120 Z2047 120),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u79 Z335 79),Z4167,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1325,(R u106 Z2356 106),Z3501⟩,⟨(R u10 Z677 10),Z1536,(R (R Z2567 u52 52) u58 58),Z3706⟩,⟨Z933,(R u36 Z1819 36),(R u120 Z2889 120),Z3899⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4058,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1133 21),(R u106 Z2145 106),(R u120 Z3298 120)⟩,⟨Z404,Z1372,Z2383,Z3546⟩,⟨(R u79 Z759 79),Z1566,Z2639,Z3758⟩,⟨Z970,(R u101 Z1895 101),(R u57 Z2928 57),Z3944⟩⟩,⟨⟨⟨Z139,Z4126,Z139,Z139⟩,(R u32 Z1190 32),Z2205,Z3331⟩,⟨Z512,(R (R Z1446 u76 76) u96 96),(R u79 Z2417 79),Z3579⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2770,Z3789⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1937 101),(R u57 Z3106 57),Z3985⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z4145 u60 60),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,(R u57 Z1248 57),(R u101 Z2307 101),Z3433⟩,⟨(R Z562 u76 76),Z1500,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3641⟩,⟨Z904,(R u36 Z1772 36),Z2824,Z3854⟩,⟨(R u21 Z1044 21),(R u101 Z1988 101),(R (R Z3180 u58 58) u64 64),(R Z4012 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4041,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1105 85),(R Z2059 u100 100),Z3251⟩,⟨(R u79 Z346 79),(R (R Z1339 u74 74) u122 122),(R u106 Z2366 106),Z3509⟩,⟨Z705,Z1546,(R (R Z2589 u116 116) u122 122),Z3721⟩,⟨Z943,(R (R u36 Z1840 36) u44 44),(R u120 Z2901 120),Z3905⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4063,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1144 21),(R (R u106 (R Z2166 u74 74) 106) u122 122),(R u120 Z3307 120)⟩,⟨(R u10 (R u1 Z414 1) 10),(R Z1389 u123 123),Z2390,Z3557⟩,⟨(R u79 Z771 79),Z1592,(R (R Z2645 u116 116) u123 123),Z3762⟩,⟨Z980,Z1905,(R u121 Z2941 121),Z3952⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z4131,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,(R Z1205 u56 56),(R Z2221 u123 123),Z3339⟩,⟨(R u12 Z521 12),(R u21 Z1461 21),(R u79 Z2424 79),Z3610⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R u65 Z1704 65) 101),(R Z2777 u56 56),Z3813⟩,⟨Z1016,(R u101 Z1941 101),(R u57 Z3118 57),Z3997⟩⟩,⟨⟨⟨Z267,Z4149,Z267,Z267⟩,(R u121 Z1268 121),(R u101 Z2322 101),Z3439⟩,⟨(R (R Z639 u5 5) u15 15),Z1507,Z2486,Z3654⟩,⟨Z921,Z1782,(R u120 Z2837 120),Z3873⟩,⟨(R u85 Z1064 85),(R u101 Z1998 101),Z3187,Z4016⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4025,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1073 85),(R u36 Z2016 36),(R Z3207 u122 122)⟩,⟨⟨Z290,(R Z4157 u60 60),Z290,Z290⟩,Z1282,Z2339,Z3456⟩,⟨(R u79 Z648 79),(R u32 Z1515 32),Z2537,Z3663⟩,⟨Z926,Z1809,(R u120 Z2842 120),Z3879⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R Z4047 u60 60),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R u85 Z1110 85),(R u121 (R u106 Z2093 106) 121),(R Z3262 u123 123)⟩,⟨(R Z377 u16 16),Z1358,Z2371,Z3517⟩,⟨(R Z720 u74 74),(R Z1552 u96 96),Z2613,Z3742⟩,⟨Z956,(R u37 Z1879 37),(R u120 (R Z2910 u116 116) 120),Z3912⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4090,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1167 85),Z2183,Z3321⟩,⟨(R Z455 u74 74),Z1422,Z2409,Z3569⟩,⟨(R u79 Z776 79),(R u79 Z1599 79),(R u37 (R u21 Z2719 21) 37),Z3778⟩,⟨Z986,(R u37 Z1910 37),Z3097,(R Z3958 u60 60)⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4136,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u120 Z1224 120),(R u106 Z2261 106),Z3399⟩,⟨(R u79 Z550 79),(R u85 Z1482 85),Z2429,Z3617⟩,⟨Z894,(R u106 Z1755 106),(R u120 Z2794 120),Z3823⟩,⟨Z1029,(R u37 Z1961 37),(R u121 Z3144 121),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4029,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1078 21),(R u36 Z2029 36),Z3231⟩,⟨⟨(R u79 Z331 79),Z4161,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1315,Z2349,Z3495⟩,⟨(R u79 Z660 79),Z1525,(R (R Z2563 u52 52) u58 58),Z3670⟩,⟨Z930,(R Z1813 u100 100),Z2858,Z3883⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4055,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1129,(R u121 Z2106 121),Z3293⟩,⟨Z401,(R (R Z1366 u28 28) u59 59),Z2375,Z3524⟩,⟨(R u79 Z753 79),(R u32 Z1558 32),(R (R Z2619 u52 52) u59 59),Z3752⟩,⟨Z967,(R u101 Z1891 101),(R u57 Z2925 57),Z3941⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4102,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1180,(R (R Z2194 u44 44) u59 59),Z3326⟩,⟨(R u12 (R u10 Z471 10) 12),(R (R Z1441 u76 76) u96 96),Z2414,Z3575⟩,⟨Z818,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u101 (R u85 Z2745 85) 101),Z3784⟩,⟨Z995,(R u101 Z1933 101),(R (R (R Z3102 u116 116) u122 122) u123 123),Z3982⟩⟩,⟨⟨⟨Z173,Z4141,Z173,Z173⟩,(R u57 Z1239 57),(R u37 Z2287 37),Z3427⟩,⟨(R u79 Z556 79),(R u85 Z1490 85),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3632⟩,⟨Z899,Z1765,Z2804,Z3833⟩,⟨(R Z1039 u116 116),(R u101 Z1985 101),Z3166,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4034,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1085 21),(R u120 Z2051 120),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u79 Z343 79),(R Z1336 u122 122),(R u106 Z2361 106),Z3505⟩,⟨(R u10 Z690 10),Z1543,Z2577,Z3716⟩,⟨Z934,(R u36 Z1822 36),(R u120 Z2894 120),Z3900⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4059,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1140 21),(R u106 Z2148 106),(R u120 Z3301 120)⟩,⟨Z405,Z1375,Z2385,Z3547⟩,⟨(R u79 Z763 79),Z1571,(R (R Z2641 u116 116) u123 123),Z3759⟩,⟨Z971,(R u101 Z1896 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3945⟩⟩,⟨⟨⟨Z141,Z4127,Z141,Z141⟩,(R u32 Z1193 32),(R Z2217 u123 123),Z3333⟩,⟨(R u12 Z515 12),Z1447,(R u79 Z2418 79),Z3589⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1692 65) 101),Z2771,Z3791⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1938 101),(R u57 Z3111 57),Z3986⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4146,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,(R u57 Z1251 57),(R u101 Z2310 101),Z3434⟩,⟨(R u12 (R u10 Z567 10) 12),(R u32 Z1501 32),Z2482,Z3645⟩,⟨Z906,(R u36 Z1773 36),Z2826,Z3861⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1995 101),(R (R Z3181 u58 58) u64 64),Z4013⟩⟩⟩,⟨⟨⟨⟨Z35,Z4042,Z35,Z35⟩,(R u85 Z1106 85),Z2064,Z3253⟩,⟨(R Z349 u69 69),(R (R Z1340 u74 74) u122 122),(R u106 Z2367 106),Z3510⟩,⟨Z706,(R Z1547 u96 96),(R (R Z2591 u116 116) u122 122),Z3722⟩,⟨Z944,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u120 (R Z2906 u116 116) 120),Z3908⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4064,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1156 85),(R (R u106 (R Z2167 u74 74) 106) u122 122),(R Z3313 u96 96)⟩,⟨(R u1 Z417 1),(R Z1390 u123 123),Z2394,Z3563⟩,⟨(R u79 Z772 79),(R u79 Z1595 79),(R Z2646 u123 123),Z3763⟩,⟨Z982,(R u37 Z1906 37),(R u121 Z2942 121),Z3953⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4132,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u120 Z1215 120),(R Z2222 u123 123),Z3341⟩,⟨(R u12 Z522 12),Z1470,Z2425,Z3613⟩,⟨(R u85 (R u65 Z868 65) 85),Z1712,(R u120 Z2790 120),Z3816⟩,⟨Z1017,Z1957,(R u121 Z3132 121),Z3998⟩⟩,⟨⟨⟨Z284,(R Z4151 u60 60),Z284,Z284⟩,(R u121 Z1271 121),Z2325,Z3445⟩,⟨(R (R Z640 u5 5) u15 15),(R u32 Z1511 32),Z2487,Z3656⟩,⟨Z922,Z1783,(R u120 Z2838 120),Z3874⟩,⟨(R u85 Z1065 85),(R u101 Z1999 101),Z3194,Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4026,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R u85 (R Z1075 u69 69) 85),(R u36 Z2022 36),(R Z3209 u122 122)⟩,⟨⟨Z293,Z4158,Z293,Z293⟩,Z1288,Z2343,Z3458⟩,⟨Z654,(R u32 Z1516 32),Z2541,Z3665⟩,⟨Z927,Z1810,Z2849,Z3880⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4048,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R u85 Z1111 85),(R u121 (R u106 Z2096 106) 121),(R Z3263 u123 123)⟩,⟨(R Z379 u16 16),(R (R Z1363 u28 28) u59 59),(R u106 Z2372 106),Z3519⟩,⟨(R Z722 u74 74),Z1553,(R (R Z2615 u52 52) u59 59),Z3746⟩,⟨Z957,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u120 (R Z2911 u116 116) 120),(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4093,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1168 85),Z2188,Z3322⟩,⟨(R u12 (R u10 Z460 10) 12),Z1424,Z2411,Z3570⟩,⟨(R u79 Z805 79),(R Z1601 u96 96),(R u37 (R u21 Z2720 21) 37),Z3780⟩,⟨Z988,(R u37 Z1911 37),(R (R (R Z3099 u116 116) u122 122) u123 123),Z3959⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),(R Z4138 u60 60),(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,(R u120 Z1227 120),(R (R Z2274 u76 76) u100 100),Z3417⟩,⟨(R u79 Z551 79),(R u85 Z1484 85),Z2435,Z3618⟩,⟨Z895,(R u106 Z1756 106),(R u120 Z2795 120),Z3824⟩,⟨Z1036,(R u37 Z1969 37),(R u121 Z3150 121),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4031 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1079 21),(R Z2035 u56 56),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z332,(R Z4165 u60 60),Z332,Z332⟩,Z1316,(R Z2351 u42 42),Z3496⟩,⟨(R Z669 u69 69),Z1532,(R (R Z2565 u52 52) u58 58),Z3689⟩,⟨Z931,(R Z1814 u100 100),(R u120 Z2887 120),Z3885⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4056,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1130 21),(R u121 Z2109 121),(R u120 Z3295 120)⟩,⟨Z402,(R Z1367 u59 59),Z2379,Z3525⟩,⟨(R u79 Z756 79),(R u32 Z1560 32),(R Z2620 u59 59),Z3755⟩,⟨Z968,(R u101 Z1892 101),(R u57 Z2926 57),Z3942⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4124,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1182,(R (R Z2195 u44 44) u59 59),Z3327⟩,⟨(R u12 (R u10 Z473 10) 12),(R (R Z1443 u76 76) u96 96),(R u79 Z2415 79),Z3577⟩,⟨(R (R Z829 u76 76) u96 96),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R u101 (R u85 Z2746 85) 101),Z3786⟩,⟨Z1001,(R u101 Z1934 101),(R (R Z3104 u116 116) u122 122),Z3983⟩⟩,⟨⟨⟨Z179,Z4142,Z179,Z179⟩,(R u57 Z1242 57),Z2299,Z3428⟩,⟨(R u79 Z557 79),(R u85 Z1493 85),(R (R Z2459 u16 16) u64 64),Z3637⟩,⟨Z901,(R u36 Z1770 36),Z2806,Z3835⟩,⟨(R Z1040 u116 116),(R u101 Z1986 101),Z3178,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4037,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1103 85),(R u120 Z2053 120),Z3240⟩,⟨(R u79 Z344 79),(R (R Z1337 u74 74) u122 122),(R u106 Z2362 106),Z3506⟩,⟨(R Z695 u16 16),Z1544,Z2586,Z3718⟩,⟨Z936,(R u36 Z1825 36),(R u120 Z2899 120),Z3901⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4060,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u21 Z1142 21),(R u106 Z2154 106),Z3302⟩,⟨Z406,Z1378,Z2387,Z3550⟩,⟨(R u79 Z765 79),(R Z1579 u15 15),(R (R Z2642 u116 116) u123 123),Z3760⟩,⟨Z972,(R u101 Z1898 101),(R u121 Z2939 121),Z3948⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4128,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u32 Z1196 32),(R Z2219 u123 123),Z3335⟩,⟨(R u12 Z516 12),(R u21 Z1449 21),Z2420,Z3591⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1698 65) 101),Z2773,Z3792⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1939 101),(R u57 Z3112 57),Z3990⟩⟩,⟨⟨⟨Z247,Z4147,Z247,Z247⟩,Z1256,(R u101 Z2313 101),Z3436⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R u32 Z1503 32),Z2484,Z3652⟩,⟨Z908,(R u36 Z1774 36),(R Z2829 u56 56),Z3866⟩,⟨(R u85 Z1060 85),(R u101 Z1996 101),(R Z3183 u58 58),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4043,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R u85 Z1107 85),(R u57 Z2076 57),(R Z3258 u123 123)⟩,⟨Z353,Z1341,(R u106 Z2368 106),Z3512⟩,⟨Z707,(R Z1548 u96 96),(R Z2592 u122 122),Z3724⟩,⟨Z945,(R (R (R u36 Z1843 36) u44 44) u52 52),(R u120 (R Z2907 u116 116) 120),Z3909⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4084,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1157 85),(R (R u106 (R Z2168 u74 74) 106) u122 122),Z3317⟩,⟨(R u65 Z446 65),(R Z1391 u123 123),Z2399,Z3564⟩,⟨(R u79 Z773 79),(R u79 Z1596 79),Z2700,Z3764⟩,⟨Z983,(R u37 Z1907 37),(R u121 Z2943 121),Z3954⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4133,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u120 Z1218 120),(R u106 Z2250 106),Z3384⟩,⟨Z528,(R u85 Z1475 85),(R u79 Z2426 79),Z3614⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1724 36),(R u120 Z2791 120),Z3817⟩,⟨Z1020,Z1958,(R u121 Z3137 121),Z3999⟩⟩,⟨⟨⟨Z286,Z4152,Z286,Z286⟩,(R u121 Z1274 121),Z2329,Z3447⟩,⟨(R (R Z644 u5 5) u15 15),(R u32 Z1512 32),Z2488,Z3658⟩,⟨Z923,Z1785,(R u120 Z2839 120),Z3875⟩,⟨(R u85 Z1066 85),(R u101 Z2000 101),Z3200,Z4018⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
