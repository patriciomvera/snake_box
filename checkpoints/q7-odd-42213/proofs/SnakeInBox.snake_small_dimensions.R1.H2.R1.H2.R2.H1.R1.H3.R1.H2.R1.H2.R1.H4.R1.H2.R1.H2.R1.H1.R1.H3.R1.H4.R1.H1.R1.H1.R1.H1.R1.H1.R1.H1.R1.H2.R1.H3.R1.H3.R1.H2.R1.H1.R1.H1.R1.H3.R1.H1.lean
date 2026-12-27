import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2753631 : Store4 := (node (node (node (node (node (lf 155655) (lf 4228243495) (lf 14027448465) (lf 68726725247036)) (node (lf 11745239183) (lf 846776247694688404) (lf 6510321755) (lf 3162439)) (node (lf 270233571573268492) (lf 17114325179) (lf 57731139018789) (lf 704547)) (node (lf 127005338443943) (lf 14564237449) (lf 13503584176538449985582) (lf 1597547))) (node (node (lf 4630585349) (lf 35737416622121) (lf 6107619411) (lf 1148555360443678910)) (node (lf 1812127763) (lf 1531963) (lf 139103322218709) (lf 3293521)) (node (lf 4362346513) (lf 106115557171361) (lf 56631493189671) (lf 13087604776)) (node (lf 468400752277356552) (lf 1679555) (lf 130857723101360) (lf 15033172054))) (node (node (lf 2617319431) (lf 11879686313) (lf 121510330671253) (lf 3326217)) (node (lf 5704425477) (lf 4362575925) (lf 140202833862875) (lf 3211631)) (node (lf 29140078370853) (lf 1859779) (lf 57731273498665) (lf 123157382692916)) (node (lf 876589) (lf 14027432133) (lf 2056403) (lf 15301697636))) (node (node (lf 1140924421) (lf 12550824083) (lf 136354476007636) (lf 3309867)) (node (lf 1543675913) (lf 864795044787683500) (lf 123710025212065) (lf 116557896908816)) (node (lf 99517413499013) (lf 47834057990151) (lf 68726792429613) (lf 15772155968)) (node (lf 7315234853) (lf 7449862223) (lf 8523849851) (lf 138555109113976)))) (node (node (node (lf 1335429) (lf 7449600047) (lf 15101206733) (lf 139105000063164)) (node (lf 13892968591) (lf 4161159206) (lf 68725987057749) (lf 3293511)) (node (lf 12819112087) (lf 35738356260897) (lf 468429893160960036) (lf 15302156388)) (node (lf 1035923583015338118) (lf 114362498449544) (lf 17114718415) (lf 16913031292))) (node (node (lf 9463472261) (lf 26941055115281) (lf 14295916691) (lf 9408965512754617893054)) (node (lf 7748434236364146507923) (lf 8254906427) (lf 1135030266232520908) (lf 3244383)) (node (lf 15100813457) (lf 869299194305118368) (lf 4058752127208773959718) (lf 125355600674856)) (node (lf 101716705222821) (lf 1925327) (lf 1007715) (lf 1925206))) (node (node (lf 4765048839) (lf 106114751733905) (lf 990909030104334484) (lf 3277083)) (node (lf 117110136283269) (lf 8389140541) (lf 17114603743) (lf 3342703)) (node (lf 55528088969221) (lf 11953868503918561476612) (lf 1621361843598311464) (lf 15772057652)) (node (lf 1433773) (lf 15906480325) (lf 1728691) (lf 139653278580836))) (node (node (lf 9731907719) (lf 29140413874196) (lf 6241869851) (lf 3309873)) (node (lf 1476558856) (lf 69823350956091) (lf 8302034753247350751392) (lf 9664552976)) (node (lf 8412490009117514285188) (lf 15503843527) (lf 16980484325) (lf 14227767363)) (node (lf 11879686285) (lf 14966989007) (lf 8523833403) (lf 11879686285)))) (node (node (node (lf 1597575) (lf 16040468655) (lf 1843409) (lf 2089087)) (node (lf 7674566190327676371080) (lf 106115288703145) (lf 8389402717) (lf 3244363)) (node (lf 999903581619536014) (lf 292768064666468384) (lf 129757741858980) (lf 1925283)) (node (lf 57727112241189) (lf 647245) (lf 140203773452463) (lf 123159530176596))) (node (node (lf 10000375941) (lf 11215841098488869093392) (lf 50583239802948) (lf 3227907)) (node (lf 5704425491) (lf 1548349) (lf 53332690001999) (lf 3211625)) (node (lf 319523) (lf 1597507) (lf 131407143297191) (lf 136350717116456)) (node (lf 6789194545579406164104) (lf 1679437) (lf 811059) (lf 125359358771296))) (node (node (lf 13355786375) (lf 1466419) (lf 51682885648454) (lf 3309861)) (node (lf 188435) (lf 8389107757) (lf 53332690051105) (lf 3219847)) (node (lf 88253503491431971867082756) (lf 15369674949) (lf 876643) (lf 12885450816)) (node (lf 1532079) (lf 15906480269) (lf 17114783975) (lf 138553901154406))) (node (node (lf 11342585993) (lf 99517816152213) (lf 14967087323) (lf 3277119)) (node (lf 1270064576834265106) (lf 8523341883) (lf 1013430876934635680) (lf 139647641436176)) (node (lf 2751782919) (lf 14027382981) (lf 16980484269) (lf 15033172035)) (node (lf 15906218149) (lf 13893165199) (lf 16980598971) (lf 15906218149)))) (node (node (node (lf 1089541) (lf 16040583343) (lf 1728595) (lf 69827176546366)) (node (lf 7674638256168252833928) (lf 105565532881064) (lf 123709890978005) (lf 3178833)) (node (lf 794657) (lf 106115691421873) (lf 1892455) (lf 17046986878)) (node (lf 57727649128457) (lf 745551) (lf 16040960177) (lf 15772319828))) (node (node (lf 13221798021) (lf 106114751783057) (lf 121510599237843) (lf 3326211)) (node (lf 3556941829) (lf 4094124085) (lf 69825364418639) (lf 3195245)) (node (lf 1368227) (lf 811075) (lf 1108012517094375590) (lf 12080144436)) (node (lf 828759099802173576) (lf 5436448781) (lf 2023651) (lf 136354475212896))) (node (node (lf 13356032135) (lf 483379) (lf 15101272277) (lf 3162411)) (node (lf 712727) (lf 106115557138605) (lf 53332622934048) (lf 98965710602256)) (node (lf 125905692598437) (lf 125908377182341) (lf 1925347) (lf 123158187999296)) (node (lf 3288703013) (lf 7449747535) (lf 16712122552) (lf 16912449643))) (node (node (lf 9887797121270329483268) (lf 103915996881045) (lf 9224371956933029675162) (lf 3195205)) (node (lf 4093911067) (lf 140200686117051) (lf 15504023779) (lf 548899)) (node (lf 6912598055) (lf 14027382921) (lf 1957999) (lf 15435874371)) (node (lf 1433647) (lf 53331750395921) (lf 2072701) (lf 1433647))))) (node (node (node (node (lf 286727) (lf 3154436111) (lf 15101206735) (lf 139105067180221)) (node (lf 13892722831) (lf 846777897163456660) (lf 68725718605909) (lf 3211591)) (node (lf 414348759649124364) (lf 17114325167) (lf 59930162274341) (lf 1335382)) (node (lf 127004935774343) (lf 14564335753) (lf 17114718439) (lf 1925315))) (node (node (lf 2483200005) (lf 26941189333009) (lf 5839151123) (lf 1148555360443547838)) (node (lf 3025491222364862709779) (lf 4228358203) (lf 139103322218701) (lf 3342673)) (node (lf 6509830161) (lf 106115288670369) (lf 61029808136231) (lf 116559507521576)) (node (lf 97318121824421) (lf 1925325) (lf 130857723101360) (lf 15301640278))) (node (node (lf 4764803079) (lf 106114751766673) (lf 990910679573217476) (lf 3195149)) (node (lf 5704687637) (lf 68723839311925) (lf 15101321435) (lf 3244399)) (node (lf 55528357437477) (lf 1613893) (lf 66527500754985) (lf 125356405981236)) (node (lf 385059) (lf 14832771277) (lf 2056371) (lf 15772450916))) (node (node (lf 2751537157) (lf 1482805) (lf 1794139) (lf 3326251)) (node (lf 2214780937) (lf 1135012671898730668) (lf 123710025113761) (lf 9664380944)) (node (lf 125906229502117) (lf 56630687883271) (lf 59930162339885) (lf 136352327729216)) (node (lf 7315365933) (lf 7449731087) (lf 8389615707) (lf 139654620758136)))) (node (node (node (lf 1597573) (lf 4058562945784431820814) (lf 1712333) (lf 139104999932092)) (node (lf 2951695242168969052168) (lf 4161159190) (lf 6510321749) (lf 3342663)) (node (lf 12819112079) (lf 35738221944865) (lf 486444291670442020) (lf 15435874339)) (node (lf 1384489) (lf 118760544960648) (lf 17114718383) (lf 17046683715))) (node (node (lf 10000343173) (lf 35737416605713) (lf 14698569875) (lf 3162371)) (node (lf 1220629) (lf 12819341499) (lf 1826911) (lf 3318163)) (node (lf 15101075617) (lf 869299194305052832) (lf 468430992672604198) (lf 126455112319016)) (node (lf 97318121808009) (lf 1794243) (lf 1007699) (lf 16643981398))) (node (node (lf 9597689991) (lf 12953460905) (lf 990910679573102740) (lf 3293467)) (node (lf 98966046916740) (lf 4094074925) (lf 17114587355) (lf 3252619)) (node (lf 55528894341157) (lf 11953940561512599404548) (lf 1925227) (lf 136351522422836)) (node (lf 1417379) (lf 13758931085) (lf 1126035161941164210) (lf 15435915366))) (node (node (lf 11342520455) (lf 32988905898004) (lf 6376087635) (lf 3326257)) (node (lf 2147663880) (lf 4362592303) (lf 1013431976714764448) (lf 15771762704)) (node (lf 8412526040113556504708) (lf 13893165191) (lf 15906676941) (lf 14228676692)) (node (lf 15906250925) (lf 16040730831) (lf 114248139091603012690067514) (lf 15906250925)))) (node (node (node (lf 1335443) (lf 12819226791) (lf 15101206673) (lf 69827243532351)) (node (lf 7674638247921714299016) (lf 136902151184565) (lf 68725718556749) (lf 3260747)) (node (lf 1318945) (lf 35738289045536) (lf 125909249589412) (lf 16644333688)) (node (lf 26940786663433) (lf 630851) (lf 140203773255855) (lf 125358553464916))) (node (node (lf 11074117765) (lf 11215908654132681342992) (lf 50583239802900) (lf 3252619)) (node (lf 172037) (lf 35738222026805) (lf 69825498701911) (lf 3228009)) (node (lf 417827) (lf 565315) (lf 1108016365720846534) (lf 138549740404776)) (node (lf 828759099802173604) (lf 5436448837) (lf 679987) (lf 126458870415456))) (node (node (lf 11208351879) (lf 434227) (lf 51682885648406) (lf 3211559)) (node (lf 5838659603) (lf 106115557187765) (lf 53332689952801) (lf 3342715)) (node (lf 88255274378863047984037892) (lf 14295801989) (lf 1007723) (lf 13087801408)) (node (lf 1532067) (lf 1695823) (lf 139654621749478) (lf 139653412798566))) (node (node (lf 756683911430455428) (lf 103916265447589) (lf 14832853203) (lf 3309887)) (node (lf 14698111123) (lf 8523341871) (lf 1859683) (lf 11275624488)) (node (lf 6912548903) (lf 14564253893) (lf 15906480301) (lf 15033983072)) (node (lf 12684992653) (lf 16040845519) (lf 17114816731) (lf 12684992653)))) (node (node (node (lf 872488965) (lf 16040452239) (lf 5839167571) (lf 69827176415294)) (node (lf 1204243) (lf 136352328261812) (lf 139103322218715) (lf 3211601)) (node (lf 4362346513) (lf 106115691389105) (lf 57731273482279) (lf 98967321215016)) (node (lf 468400752277372964) (lf 876635) (lf 15906513073) (lf 136353669906516))) (node (node (lf 7231862348606289805445) (lf 12953460911) (lf 117112149942421) (lf 3350935)) (node (lf 5704425477) (lf 68723570860085) (lf 12913153249393756520526) (lf 3309933)) (node (lf 1466531) (lf 1614019) (lf 1108016365720617126) (lf 13087703092)) (node (lf 828759099802157192) (lf 6241755205) (lf 2023635) (lf 138553498501216))) (node (node (lf 1122313) (lf 417811) (lf 136904298930389) (lf 3195179)) (node (lf 5838659603) (lf 139101174472885) (lf 53332622835744) (lf 105562780467216)) (node (lf 99517145063557) (lf 8412670172895966150788) (lf 2056427) (lf 125357211287616)) (node (lf 4094042157) (lf 6375989319) (lf 136905708208312) (lf 16913358972))) (node (node (lf 112709673787525) (lf 846777897163571364) (lf 1810525) (lf 3227973)) (node (lf 4093911061) (lf 12953575599) (lf 8634112179769926238370) (lf 1335363)) (node (lf 6912532487) (lf 14564253833) (lf 69826438291535) (lf 15436636262)) (node (lf 3288719399) (lf 1513254010252525584) (lf 68727664902236) (lf 3288719399))))) (node (node (node (node (lf 9518817198302440767492) (lf 7449468967) (lf 123709085573265) (lf 139104127525053)) (node (lf 113811198713999) (lf 4228276263) (lf 8389369947) (lf 3227975)) (node (lf 414364153214615564) (lf 1581121) (lf 486445941139456068) (lf 15033720928)) (node (lf 127005338427527) (lf 118761216065732) (lf 16040911055) (lf 16644595832))) (node (node (lf 4630683653) (lf 35737416622097) (lf 102157552558725185994768402) (lf 1148555359906676926)) (node (lf 10134659219) (lf 4094124083) (lf 139103053717709) (lf 3277139)) (node (lf 6510092321) (lf 7121298999747529801888) (lf 495453140528414790) (lf 11274993704)) (node (lf 101716168335525) (lf 1695939) (lf 15973613744) (lf 15435874390))) (node (node (lf 2617434119) (lf 12953460909) (lf 990910679573217428) (lf 3326221)) (node (lf 46732801122309) (lf 4362575917) (lf 140202833862863) (lf 3285391)) (node (lf 29139809902597) (lf 55531042086981) (lf 66527500738601) (lf 126455917625396)) (node (lf 483375) (lf 15906513101) (lf 1859795) (lf 136354743648356))) (node (node (lf 2751602697) (lf 32988906012708) (lf 6376104027) (lf 3178801)) (node (lf 17593662603272) (lf 1564735) (lf 123709890961617) (lf 123154966773776)) (node (lf 125906229436549) (lf 12027664488512300269574) (lf 13429720636300764741676) (lf 138551351017536)) (node (lf 11879686309) (lf 4058707078566841466894) (lf 8389615675) (lf 139654889193596)))) (node (node (node (lf 1204359) (lf 11879702695) (lf 14027432081) (lf 1139548160517701820)) (node (lf 97317584773257) (lf 3355754518) (lf 68725987057741) (lf 3162443)) (node (lf 999887088542466190) (lf 35738289143856) (lf 486445941139210276) (lf 15436374118)) (node (lf 26940786663461) (lf 118761216065672) (lf 16040714415) (lf 17047249022))) (node (node (lf 11074084997) (lf 35737416572945) (lf 1744981) (lf 3187075)) (node (lf 172051) (lf 12819325083) (lf 53332690034775) (lf 3342687)) (node (lf 123708011454609) (lf 869299194036617376) (lf 495453140528185382) (lf 11275165736)) (node (lf 101716168319113) (lf 1925339) (lf 1007667) (lf 16912449622))) (node (node (lf 10134560903) (lf 11879653521) (lf 52232641470535) (lf 3178789)) (node (lf 116558232961156) (lf 68723570810925) (lf 17114587343) (lf 3187075)) (node (lf 55528357404677) (lf 14295867589) (lf 893035) (lf 138550545711156)) (node (lf 1925293) (lf 15906611405) (lf 17114800375) (lf 15772467302))) (node (node (lf 9731907717) (lf 103915996995749) (lf 6376087579) (lf 3211583)) (node (lf 2147647496) (lf 8523358271) (lf 1013431976714698912) (lf 136349106503696)) (node (lf 1368103) (lf 15503777927) (lf 15906676909) (lf 704579)) (node (lf 12684992677) (lf 14966972615) (lf 17114833147) (lf 12684992677)))) (node (node (node (lf 1597587) (lf 11745419407) (lf 1712273) (lf 69826438225983)) (node (lf 7674638256168252850316) (lf 136901614280873) (lf 8389369941) (lf 3293515)) (node (lf 270353) (lf 35738154827808) (lf 1062975421309026468) (lf 16912769148)) (node (lf 57727649128487) (lf 745549) (lf 9372022478413690945710) (lf 126458065109076))) (node (node (lf 13221601413) (lf 106114751783081) (lf 46734747664404) (lf 3260675)) (node (lf 434197) (lf 4362575931) (lf 69825498701903) (lf 3342697)) (node (lf 811043) (lf 581699) (lf 1108016365720846502) (lf 139649252048936)) (node (lf 792726454291169416) (lf 6241787981) (lf 67076786634802) (lf 15033262176))) (node (node (lf 13355835527) (lf 3959857203) (lf 47834259308566) (lf 3227943)) (node (lf 188423) (lf 139101174472891) (lf 53332622934096) (lf 10939924496)) (node (lf 88255274414894044026257412) (lf 15369543813) (lf 1941739) (lf 116561118134336)) (node (lf 1053944579064430754) (lf 5436465223) (lf 2039929) (lf 16643981419))) (node (node (lf 1155085) (lf 103916265447573) (lf 16846135515) (lf 3350935)) (node (lf 14698373275) (lf 11732696719620923932718) (lf 6913040483) (lf 12080930868)) (node (lf 56627600613383) (lf 13356277897) (lf 139104127590573) (lf 15301640259)) (node (lf 15906349229) (lf 8781650092566125265038) (lf 17114816699) (lf 15906349229)))) (node (node (node (lf 1409359877) (lf 8781505959783715618958) (lf 6107603027) (lf 69826371108926)) (node (lf 1543675923) (lf 136351858458792) (lf 139103053766869) (lf 3244369)) (node (lf 6509830161) (lf 106115691389089) (lf 61029942616135) (lf 105564391079976)) (node (lf 468396903785332744) (lf 12175328519692063703106) (lf 15973843152) (lf 138552693194836))) (node (node (lf 1105927) (lf 11879702673) (lf 121510599237829) (lf 3178761)) (node (lf 5704687637) (lf 8389107771) (lf 12913288357932669026382) (lf 3342701)) (node (lf 1859747) (lf 1630403) (lf 9076870067985174806694) (lf 116560312827956)) (node (lf 385069) (lf 7315497029) (lf 2023603) (lf 139653010145376))) (node (node (lf 1140924423) (lf 12550840499) (lf 16711885013) (lf 3244331)) (node (lf 5838659591) (lf 139101174472877) (lf 53332488618016) (lf 9664225296)) (node (lf 125906229469349) (lf 1630279) (lf 1941613) (lf 126456722931776)) (node (lf 7315267629) (lf 7449731143) (lf 16711876792) (lf 17046683755))) (node (node (lf 112161729912964) (lf 846777897163571348) (lf 53332555817045) (lf 3293509)) (node (lf 6241394709) (lf 140200686117039) (lf 1876069) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 14564335813) (lf 69826438291503) (lf 876611)) (node (lf 4228259887) (lf 15101206735) (lf 68727664902204) (lf 4228259887))))) (node (node (node (node (lf 1106053) (lf 4228243471) (lf 14027448465) (lf 139105000063196)) (node (lf 13892706439) (lf 4228177943) (lf 53332555767885) (lf 3260743)) (node (lf 12819112091) (lf 35738356260913) (lf 486445941139456036) (lf 15301640227)) (node (lf 783718705347707014) (lf 972891882010476680) (lf 16040911023) (lf 16912449603))) (node (node (lf 4630814725) (lf 35737416605737) (lf 14698586323) (lf 1148553160883421374)) (node (lf 10403094675) (lf 4228341787) (lf 1008927827197329612) (lf 3211615)) (node (lf 12953329809) (lf 869299194305118384) (lf 495453140528414758) (lf 123156577386536)) (node (lf 101716705222823) (lf 1794255) (lf 15839396016) (lf 876630))) (node (node (lf 4764917767) (lf 11879686289) (lf 972894631594852500) (lf 3244315)) (node (lf 117110136283283) (lf 68723839311917) (lf 15101321423) (lf 3309935)) (node (lf 55528894308389) (lf 55531042021381) (lf 1621353597059760168) (lf 12080472116)) (node (lf 10994736881380318609442) (lf 14832738501) (lf 1859763) (lf 138553766936676))) (node (node (lf 9740061023700435124228) (lf 32988906012692) (lf 8255152219) (lf 3211569)) (node (lf 2147663892) (lf 4362592315) (lf 1013431976714764496) (lf 126453501706256)) (node (lf 6641602578041397330052) (lf 12027736546106338197510) (lf 13429788191944845393964) (lf 139650862661696)) (node (lf 12685025453) (lf 14027448519) (lf 8523833435) (lf 12685025453)))) (node (node (node (lf 1335431) (lf 12819243183) (lf 15101206733) (lf 139104060407996)) (node (lf 6493974569610265067656) (lf 4161060886) (lf 6510321741) (lf 3195211)) (node (lf 999903581619568782) (lf 35738289143840) (lf 129757741859012) (lf 1335403)) (node (lf 22542605918217) (lf 118761216049288) (lf 140203773452495) (lf 14227783764))) (node (node (lf 13221568645) (lf 11215908654132681343016) (lf 51132995510293) (lf 3195139)) (node (lf 3556941843) (lf 9224227824150620029082) (lf 69825498701915) (lf 3228003)) (node (lf 303139) (lf 869298094524989600) (lf 135805726941383) (lf 15771959336)) (node (lf 101716705222793) (lf 1053962173398220994) (lf 811091) (lf 17046683734))) (node (node (lf 11208302727) (lf 12953460881) (lf 52232641372183) (lf 3227941)) (node (lf 1237015) (lf 8389107765) (lf 1843297) (lf 3195259)) (node (lf 55528894275589) (lf 15369609413) (lf 909419) (lf 139650057355316)) (node (lf 1433763) (lf 14832738445) (lf 16712130791) (lf 136354877866086))) (node (node (lf 11342520453) (lf 103915996995733) (lf 4501428942933745877018) (lf 3244351)) (node (lf 6107127827) (lf 69823350956079) (lf 1013431976446263456) (lf 138548129792016)) (node (lf 3154452519) (lf 1035941177349128326) (lf 16980484301) (lf 1597526)) (node (lf 11611185293) (lf 16040714439) (lf 16980599003) (lf 11611185293)))) (node (node (node (lf 873787397950718084) (lf 16040452263) (lf 15101206673) (lf 69827176546398)) (node (lf 7674638256168252850312) (lf 136902151184553) (lf 8389369933) (lf 3342667)) (node (lf 532513) (lf 106115691421881) (lf 129757741613220) (lf 17046683683)) (node (lf 26940786647049) (lf 876621) (lf 16040960209) (lf 14227955796))) (node (node (lf 11074183301) (lf 11879702697) (lf 50583239688212) (lf 3293443)) (node (lf 696341) (lf 68723839311931) (lf 69825364451415) (lf 3178861)) (node (lf 1351843) (lf 680003) (lf 1071983720075411622) (lf 105565196386356)) (node (lf 828755251310133384) (lf 7315529805) (lf 2056439) (lf 15772418144))) (node (node (lf 13355901063) (lf 3557187603) (lf 51682885550102) (lf 3309863)) (node (lf 5838659591) (lf 139100906021045) (lf 436900847076114464) (lf 92368640737296)) (node (lf 99517413531813) (lf 125908377247941) (lf 1958123) (lf 12885606464)) (node (lf 1417261) (lf 6376005711) (lf 16712122584) (lf 16644923512))) (node (node (lf 5167521805) (lf 101716973625493) (lf 14832853147) (lf 3178821)) (node (lf 119859250946194) (lf 12953575611) (lf 106993846205060452603936802) (lf 12886237248)) (node (lf 3154436103) (lf 14564335815) (lf 9298226494919463764140) (lf 15302418532)) (node (lf 15906218125) (lf 1712209) (lf 16846119099) (lf 15906218125)))) (node (node (node (lf 2483101701) (lf 1450033) (lf 5704933395) (lf 1148555360443678942)) (node (lf 5570207763) (lf 136352328261800) (lf 123709890928845) (lf 3260753)) (node (lf 6510092321) (lf 106115557171377) (lf 57731273252903) (lf 11274838056)) (node (lf 468400752277372936) (lf 1695949) (lf 15973843120) (lf 139652204838996))) (node (node (lf 1543577607) (lf 106114751766697) (lf 121510599237781) (lf 3211529)) (node (lf 3556941829) (lf 35738221977645) (lf 12913288357382577635406) (lf 3162479)) (node (lf 1351717) (lf 1728707) (lf 66527500755045) (lf 12080300084)) (node (lf 483373) (lf 7315628109) (lf 2056419) (lf 126459138850916))) (node (node (lf 2751537159) (lf 12148170899) (lf 16711950553) (lf 3260715)) (node (lf 2214780949) (lf 139100905971885) (lf 123710025212121) (lf 13087408144)) (node (lf 125905424130181) (lf 56630687948871) (lf 68726792429645) (lf 12885778496)) (node (lf 4094009381) (lf 5302181903) (lf 2056315) (lf 17047576702))) (node (node (lf 9731956871) (lf 828761849185206420) (lf 68725987057755) (lf 3342661)) (node (lf 6241624097) (lf 17114341567) (lf 59930430971973) (lf 14228414548)) (node (lf 96218610196615) (lf 14027366537) (lf 13503516619794991923246) (lf 1925187)) (node (lf 7449485359) (lf 1712335) (lf 68727664771132) (lf 7449485359))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x39a2f5c5530bd5 0x178430d47e7817a 0x1fae20d84528fd3 0x1fb62fd85ab0861) (w 0xbe617c82fd03a9 0x94c3f7c0bd04cd 0x14ac2d8828c8fe3 0x17c03180048fe7)) (q (w 0xbcc0b782888feb 0x193432e8153038e 0x18ac318862d0c66 0x171c29a47f7800a) (w 0x36407347f98b7a 0x16ec2e0861e8ff7 0x1ffe2d6828a8ffb 0x200626384c3075d))) (q (q (w 0xa2a401c5b308a5 0x17b4303480584a6 0x202620d8432900f 0x202e0648353088d) (w 0xb04406c0b504cd 0x1d342b48742901f 0x1e742b487929023 0x20562db86069027)) (q (w 0x205e3dd812b0ec9 0x206617b82fb03a9 0x1cf240dc4f50a49 0x1d5240ec74b08ba) (w 0x182a40fc76308ba 0x4ac3b148218bda 0x106c22848238f72 0x209e2b48806904b)))) (q (q (q (w 0x20a639a87330e52 0x139a415c6d10d1d 0xb6c410482d8822 0x20c618181d4905f) (w 0x143a419c5cf0bad 0x185a41ac3510ad2 0x20e622888378b56 0x182241dc34d0885)) (q (w 0xbb430d483d8bda 0x210614a85dc907f 0x9f2421c53f0f61 0x8fc0ea48458b7a) (w 0x81c1018288847f 0x81e1a6844a8407 0x9a2423c24b065d 0x17343d7484984a6))) (q (q (w 0x21362b4860e9097 0x1a52427c5c30c11 0x71c1ce86610d56 0x214e2c581d490a3) (w 0xb5416e88558aae 0x31c12f827c90af 0xf7c1f1883890b3 0x20e6125832687c7)) (q (w 0x182a42dc58b0b3d 0x18ec331485d85b6 0xbe41934663838e 0x142242fc2db02ae) (w 0x17c40ea48618b62 0x2196172831290c7 0x1e163898785002d 0x1762433c4b309b5))))) (q (q (q (q (w 0xa542ec48698b9a 0x21b612581ba90d7 0x21be09b8139036d 0x10d2438c55d0c1d) (w 0x179c30d48738836 0x21de2b4859c90eb 0x71a43cc5b30869 0x128441046618cc2)) (q (w 0x21f626484ee90f7 0x165243fc1830371 0xf242ce488187de 0x11c41e383ae9107) (w 0x221627784f107da 0x221e2b882410b4d 0xa3a444c24b0371 0xb04133488b85da))) (q (q (w 0x124416785fe911b 0x22461298266911f 0x224e1fb805b071d 0x17fa44ac47b0bfd) (w 0xbb418948978bc2 0x226e17682889133 0x172a44ec3510a25 0x16b42ff489f8bee)) (q (w 0x228e2d982669143 0x1142452c2e50511 0x20ac36048a78966 0x22ae2bf88a9873a) (w 0x187a456c5ad107d 0x1b2c31848af8bda 0x22ce002865d1163 0x22d616b82df03a9)))) (q (q (q (w 0xe7400288b10d21 0x22de12982649163 0x141a45cc6cb0d21 0x94c14448bb8b52) (w 0x22fe0a38508917b 0x2a231cc63b0c71 0x2ac21b40a984be 0x23062ae85fa8c77)) (q (w 0x230e21885af0a09 0x66a462c5e11181 0xbb445e48c7828e 0x232e06184329193) (w 0x16b414448cd8916 0x234609f8268919f 0x17fa469c21f0629 0xddc2d248d58586))) (q (q (w 0x236609284d891af 0x236246dc56b0a1d 0xac419548dd8912 0xf9c2b983ae91bf) (w 0x238619e85a50b3e 0x238e2d281eb0b39 0x61a472c59d0aee 0x176446b820d034e)) (q (w 0x173c02c81390bae 0x17d40ea41a78a62 0x235e16183148a63 0x12cc473c0d908ad) (w 0x235e10f88d691d3 0x17ea475c3f709b9 0x230428848ed8bc2 0x18cc318800491df)))))) (q (q (q (q (q (w 0x23ce2d9843291e3 0xc9a0c3c139030d 0x9a247ac213041a 0x19407548f391e6) (w 0x23e633186c891ef 0xc4a47dc3bd0bf5 0x6040ea48fd843e 0x240605e884891ff)) (q (w 0x99a459c8b3038d 0x235416180bd0b5a 0x197632e81c691ab 0x17ea481c2e50c51) (w 0x17ea482c4330b56 0x16a428249078b5a 0x242e08980ec9213 0x752348c6910739))) (q (q (w 0x16ac2ff490d85a6 0x1442488c431121f 0x7b413e49138ad2 0x245e05e8268922b) (w 0xa0248cc2970bb1 0x18c43fa491b84a2 0x15d428846318c66 0x18ce2e785d88aeb)) (q (w 0x186a3fac0b7086d 0x18ac002491d8b5a 0x122c219462b8c5a 0x247e06c84548c5b) (w 0x2dc490c48b1011 0x249624584d89247 0x2022493c11909b1 0x247a494c489017a)))) (q (q (q (w 0x156c298492b8836 0x24b605b84328a63 0x24be2f984cb0c51 0x1362498c42b0b95) (w 0x19437149338956 0x24de1a18430926b 0xc9249cc0d501d5 0x2ac073493b824e)) (q (w 0x24fe2f68620927b 0x23e24a0c41b08a9 0x186c104857f05d2 0x94c14648f98c2e) (w 0x251602d80ea9287 0xa324a3c059030d 0xd744a4c4550b66 0xd64289494b81b2))) (q (q (w 0x253e25984d8929b 0x25224a8c0b901d9 0x1784447495381b2 0x255610f85a0911f) (w 0x255e39284b30e69 0x175a4acc3010c51 0xb3c3f7495b88ba 0x29e053810c8fdf)) (q (w 0xc524aec0ab0865 0x20ac353495f845a 0x12fe25f882b873a 0x24324acc5f512b1) (w 0x1574300490d85b2 0x258e09f826a92c3 0x2dc4b2c1170ff5 0x25a608b831492cf))))) (q (q (q (q (w 0x12542ff496b8592 0x25be2d8850692db 0x1254404497184d2 0x16941e2859e92e7) (w 0x11542d7852492eb 0xca411c890c92ef 0x2dc4b94979865a 0xcbc12182f892f7)) (q (w 0x79413d497d8652 0x25fe0f586090b86 0x25a4c0c23b0659 0x125421949838102) (w 0x173c27c8538930b 0xb6c3ed890c930f 0x262e055827c9313 0x19e24c6c245065d))) (q (q (w 0x263e34d86798da2 0x21424b6c5e112d9 0x14aa4c8c57b0afa 0x10441c749938b5e) (w 0x265e22f85dc932b 0x13c24c6c2d91319 0x266e25189998812 0x200639d87491001)) (q (w 0xca419782451031 0x14f61ae853c933b 0x243440c820d0659 0x90c40c499f85b2) (w 0x8724d0c329065e 0x267c40c82390102 0x8764d082d9121a 0x14aa16cc99308a9)))) (q (q (q (w 0x90c04b499386ba 0x15e4299499f825a 0x26962b486089347 0x188229cc0510a71) (w 0xbe44c049a78b7e 0x26a62c1861e9303 0x16924d5c5c704fd 0xf4403e49ad8822)) (q (w 0x18e631c800487a3 0x9fa4d7c5d10a69 0x13d429349b182ca 0x245648a827e9367) (w 0xfd24dac4f50a55 0x14c431049b78106 0x111c1a881689373 0x10441c649bb84fe))) (q (q (w 0x4ac40c832c937b 0x27062508444937f 0x270e16e82d503a9 0x26124d1c35d1345) (w 0x178430c49c58186 0x27261b689bc938f 0x189c311858b0a61 0xe7445c867a9397)) (q (w 0x20c44e548b98696 0x20c62e8858312b2 0x273630385bf0a29 0x14c40ea83010c45) (w 0x18942db8626939f 0xcc0f781688c4b 0x155c2ca4033826e 0xdbe19e836e8b2b))))))) (q (q (q (q (q (q (w 0xd6a27dc34109f5 0x4e40c4435b8676 0x15de2aa85768313 0x59a0b4c13702d1) (w 0x4dc0b54167826e 0x189e2ab888082d7 0x15922b3c54d0acd 0x4c40be45658a9a)) (q (w 0x109619b842482fb 0xd921a5c3330695 0xcd41b34365866a 0x546097815086cf) (w 0xd222c0c54f0b01 0x153c2bf43498666 0x13de2a884f68aff 0x5520a9c12f02a5))) (q (q (w 0x1ac43f4155825e 0x220616f897e90ff 0x2382442c33b1109 0x49c4d048e1839a) (w 0xf8e25c83e292ff 0x8724c8c54f1321 0x4dc42f421d824e 0x1fde09787f690bf)) (q (w 0x1231bc6370009 0x18d4002462f8c5e 0x18d632c81c6800b 0x71a32cc65b038d) (w 0x1a341ce41c78cbe 0x197e347839c8cb7 0xe72346c6930739 0x1a5c1ce468f8d2a)))) (q (q (q (w 0x10963528424873b 0x17aa27bc6af09ed 0x1b3c2f546938da6 0x1a0636686808bd7) (w 0x18d234ac6cd0d7d 0x1b3432d46358d9a 0x190e36886428cb7 0x18ba34bc6d10d71)) (q (w 0x1b4432c462f8da2 0x197e368865e8cb3 0x193a2f5c6d10bd5 0x1b2c32a464f8d96) (w 0x19ee365867a8cab 0x1aca342c6cb0d09 0x1b2c27b46a58d96 0x1a1e362868689ef))) (q (q (w 0x1234fc6c50d3d 0x1b140e340058d8a 0x1a36362868c838f 0x19f2325c6ab0c95) (w 0x1aac344467d8d56 0x1a8635586a08d13 0x1a3a31bc6ab0c6d 0x19d4320468f8d56)) (q (w 0x191633a86448c83 0x5a335c6750cd5 0xe9400b46758f06 0xcfe19f8016874b) (w 0x5a19dc33b002d 0xcc400b46ab8f02 0xcf619e80168663 0x5a1a0c341002d))))) (q (q (q (q (w 0xeac00b43a18742 0x1abe39080168757 0x5a359c777002d 0x1d4c00b46b98ed6) (w 0x1b163c480168d7f 0x5a365c78d002d 0x1dec00b46cd8ede 0x1b463b980168d9f)) (q (w 0x5a369c73b002d 0x541d740178dbe 0x1b7e37e83ae802b 0xeba005c00b075d) (w 0x1c4436f40118022 0x19d63888674875f 0x1aaa27dc13d09f5 0x1bec19846ab8e1e))) (q (q (w 0xd0609e83408663 0x1aba27bc13509ed 0x1c2435946af8de6 0x1ae637f86b88d67) (w 0x1b1235fc6f70d7d 0x1c6436546c58e2a 0x1b3638186cc8d97 0x1b42367c70d0d9d)) (q (w 0x1bd436946d18e0a 0x5e36a80168da7 0x25c236ac29110bd 0x51c28646df828e) (w 0x51c43082648df7 0x10a41a9833e8dfb 0x1c4625084450896 0x1c8612b82551165)))) (q (q (q (w 0x1cee1358267028a 0x1d4e2088351071d 0x9fc48a802d02d1 0x4400a87848ed7) (w 0x423b7c7d70016 0x182a3b9c4c1098a 0x97c13f477783ea 0x1e060ad827e8ef7)) (q (w 0x1e0e262840309cd 0x9ea3c4c3430891 0x19dc1a4478d806e 0x141c2d485fa90bf) (w 0x107c20e88b090c3 0x1fd624587f492e3 0x25c24d0c0b701d9 0x21e413349d180be))) (q (q (w 0x182c0f5886290f3 0x17b431141eb8c1e 0xdc0f8816890c7 0x182c2e1827b04fa) (w 0x8e40ea49d38c1e 0x34447842438486 0x21d6257887493ab 0x26ca4ebc0b301d9)) (q (w 0xa1c0cf49d982e6 0x4bc0cd49db81d6 0x18c4e849dd8262 0x122c05b80ed0866) (w 0x277e06a863893a3 0x3b407580bb0162 0x34405880e693c3 0x18c02f863893c7)))))) (q (q (q (q (q (w 0xa2a4f0c9e313c2 0x279606889e384b6 0x13624f3c16f0cb9 0x27ae23e89e9895e) (w 0xa2a4f6c47b09b1 0x17c430549ef8b66 0x27a624089e893e3 0xd221e5c3cb00f9)) (q (w 0x27ce28285070292 0x39a4fac0ad0205 0x19724fbc0d1015a 0xb9c17589db0c62) (w 0x277418a82c50626 0xf34305463193ee 0x27ee252883a93f3 0x1afa4fec0ad0c6d))) (q (q (w 0x27fe0058011002a 0x1b2a500c1710519 0x280e3ef800b0022 0xcaa502c47b0865) (w 0x141c3e44a0785fe 0x4d428387069413 0x3544ea4707825e 0x3ac05989de93ab)) (q (w 0x13724efc0ed13ee 0x17f43ec4a0b8912 0x19c2506c54d0aa6 0x71e15182f5038e) (w 0x17ea507c2e50655 0x178c25f4a118aa6 0x1862509c8970bfe 0x1a3c25f86610546)))) (q (q (q (w 0x14340318348942b 0x17942ff4a178342 0x186215ec2bd1433 0x10c250dc1fd03fe) (w 0x168a50ec3370666 0x288630c8a1f8af2 0x3b2511c9e10739 0x27843514a258156)) (q (w 0x8b43af8a22944f 0xa0a514ca2707f6 0x1944d04a2b853e 0x289e51383fb145b) (w 0x159a514ca1d1451 0xedc517c65b0d6e 0x28ba518c54d03ba 0x20641954a2f8a9a))) (q (q (w 0x28d60ee8a2e9467 0x7f40fd88cf1435 0x8cc31a8664919f 0x28e6012850c946f) (w 0x28ee1fd865b0d31 0x27ca51ec2f10511 0x1a6c33c865f0672 0x6341444a3f87f6)) (q (w 0x2906282850d0b62 0x29040ec82f1146d 0x290e51f83b30a1a 0x28f2522c1dd0acd) (w 0x142431a818d04b2 0x1be419983390d6e 0x28f62a68a2f0ace 0x941a486390cfd))))) (q (q (q (q (w 0x5244584a478666 0x141428685510672 0x35451e8707148e 0x27ca458c4af013a) (w 0x1a5c5228a3f0aa2 0x1a5e1fd869b0cf2 0xfe407688b101d5 0x246e09f891a9163)) (q (w 0x28c417683b31481 0x15442834a3d8d2e 0x155c10b88b49483 0x8a44584a498272) (w 0x12bc1eb8a4300ca 0x15fc30c4229919e 0x290e2d8852a9163 0x157c119866b0739))) (q (q (w 0x17ec50d81db0a9a 0x178444b84af096a 0x7f40fd828e8cd7 0x28dc15285b49497) (w 0xcdc37c877d0672 0x225c3358a1b03b6 0x1534508466b8bc2 0x674032866a8df3)) (q (w 0x4c4099812f1136 0x1be450e839d13c2 0x157c25784dd07ae 0x2882508c5e10bf6) (w 0xc1e2f0821f060e 0x9642bf84f50b69 0x1a3c3638851142a 0x4c4097819c8d8f)))) (q (q (q (w 0x1a3421286c6942b 0x142448d85b4884b 0x291c21283370672 0x2ac04e80d5142a) (w 0x19ac03280ed01d6 0x15742af8a11060e 0x17ec50d82b103b6 0x1be42f08897095e)) (q (w 0xc1e26e83d707ee 0x1584212c1db0c01 0xf5c37c89d08cd7 0x230a346ca1d09ba) (w 0x1a34363c55f068a 0x246e35083fa8d1b 0x1a340e182330cd2 0x1b1c26e83d70cd6))) (q (q (w 0x8ce48d86608387 0xf5c37c8a13056e 0xadc50c468d943a 0x1a3634684dc9237) (w 0x1c2c4e8c5830b41 0x1a541b285810a52 0x15741fd86990d02 0xc09a87170e0e)) (q (w 0x70c110868d0262 0xf5c1fb866b043e 0xe51686c709ba 0x190c317807913e9) (w 0x18c02f83fb0d36 0x23c434e83fa826b 0x190e0938a068387 0x14143bc855d13a1)))))))) (q (q (q (q (q (q (q (w 0xccc19c878b0a52 0x24242fd4529866a 0x8ca340c55f0766 0x137434083d70df2) (w 0x263c1fd42339236 0x1a5609f8a2a8d1b 0x26ca34cc0470a55 0x3b2363c1ff03f6)) (q (w 0x141a383c0630176 0xd144b8470b89ea 0x1c5e50e8433086e 0x1de61ed83e10a49) (w 0xd2234cc0450d31 0x49c51949098766 0x263e38c87df0de2 0x14124e8c5830b49))) (q (q (w 0x52451c49f589ea 0xe641ca83fa940f 0xeec1df850c8733 0x1a4405688f09423) (w 0x27cc2178504942b 0x28662b8881893e7 0x286e14085c30c15 0xefc51a4a2185b6)) (q (w 0xba436088b09467 0x16a42a888510cbe 0x22c650885070e16 0x153452286630d79) (w 0x154c2a786169473 0x27cc2d48616948b 0x19fc240885107b2 0xc3c1748a390cc6)))) (q (q (q (w 0x3b40558a2b0562 0x62c09f812f032e 0xed41138221060a 0x4be522812509b6) (w 0x28e451982e910e9 0x1c2c2d488f890eb 0x21d652288750a0e 0xba42d48a390a0d)) (q (w 0x21d41ec861d0c2e 0x13d44f94875876a 0xba42f486190afe 0x1a4442886c10cf6) (w 0x17a430d467b8cbe 0x4bc43a49f385d2 0x20bc3ee412f89b6 0xe7243ac7d90ebe))) (q (q (w 0x35431c8481091e 0x1892519c0eb01a2 0x15e44ec4a398b06 0x293e20a8388949b) (w 0x275a528c2b1061d 0xf6430b49d780c6 0x2902529c4b509b6 0x76c2fe4a418a9a)) (q (w 0xba41874a558ac2 0x296601c833a94af 0x22ee2b088bb14a9 0x24e252ac57102d1) (w 0x8c0ce493980be 0x5400886b294b7 0x7742124a5d8016 0x297e2c18628884b))))) (q (q (q (q (w 0x29860a480630341 0x1b12531c18f0519 0x1c544c44a658192 0x2ac34a498985b6) (w 0x296234ac0ed0342 0x276c1894a59826e 0x1a560c5869493b7 0x14324ffc76113fd)) (q (w 0xb444f34a67827e 0xfec0328a13033e 0x24e44fb88f10d3a 0xaf426e84d907ae) (w 0xecc1db88c28d3b 0x17c03281c29187 0x2dc21980ed083e 0x137426c83d71186))) (q (q (w 0x70e4ee8707143a 0x1bc24f3c2a30515 0xb2418a4a13849e 0x4d6236813494d3) (w 0x1a3648483b30d19 0x290428483390c61 0xfec32286a294d7 0xfea03cc3b900f2)) (q (w 0x192434f80050726 0x40c050846d01e2 0x28ac05580e700f2 0x1a341628a6b027e) (w 0xa8c34a805f00ca 0x62c18a83130562 0x13641eb8a6113ba 0x287c294400589ba)))) (q (q (q (w 0x1b74284824f031e 0x1a6c2ae865f0672 0x19434683fb147e 0x1544282407987ee) (w 0x17a430c40a18a9a 0xee62c488ae8727 0x11b616f85711079 0x14a61d983b70fd9)) (q (w 0x191634786bb0ac9 0x169a324c6c90afd 0x17fa346c32b1432 0xb9449f46958bc6) (w 0x22d4158858b061e 0x1ea424887ad1042 0xc4a34dc7570e06 0x1b0c2c082210412))) (q (q (w 0x26d41ee83650d0a 0x1e9449c817313b2 0x1a7e30885450ba2 0x2084457858b1169) (w 0x88411382328dbb 0x29a42a284d9045a 0x12ac36e87ad0467 0x1ea434f869b09b2)) (q (w 0x1a6e3ab87010e06 0x19824eec2b714ad 0x214250cc221044e 0x287e18982c705de) (w 0x1a3c4ee8a19062a 0x1784246847f14a6 0x8842a2812e947f 0x19ec076412f844e)))))) (q (q (q (q (q (w 0x151451a88b1032e 0x119425a82270442 0x4be44c8a3f025e 0x1e9c3b68701091e) (w 0xbbc189467b8eae 0x1a041838a1e9163 0x1db438088971236 0x12bc26e83d70f4e)) (q (w 0x287e3d1854509b2 0x287c002822d1479 0x136426e83d7095e 0x10b434d87af0cf6) (w 0x1e8c2a287570eda 0xc36e87ac8cf7 0x122c0e184d90956 0x1c0c3d486110d3e))) (q (q (w 0x1e3c3d185450eae 0x121c097469b8cf6 0x4be3d3876d0e02 0x230c11683d71475) (w 0x4bc0e184d909ba 0x1e3c34d87af13d6 0x1d5c3d3876d0cf6 0x8ca097c7a30a8a)) (q (w 0x1e92119c7570e02 0x15e42c1867b93b2 0x1a7c34dc545115e 0x136425582330f5a) (w 0x1e8c3ab812f08f6 0x28ac30285a68467 0x4fc0cb80ed0156 0x28c434b83b30a1a)))) (q (q (q (w 0x1db40c5821f045a 0x12bc26e83f707ae 0x15143ab847b09b2 0x10b400287ad085a) (w 0x162a2875708f6 0x1e3c0e188c31451 0x1ebc50f84af000a 0x136426e83d70466)) (q (w 0x1c043ab812f08f6 0x1eb2002c7a30a8a 0x4be23d882f0922 0x18c032813500f1) (w 0x1e62a2868107ae 0x1a8c32e82230731 0x12fc49c89df11e2 0x3ac076809d0166))) (q (q (w 0x1db438082bd00f2 0x13641eb86110f4e 0x4bc33584dd0d02 0x136430880030a8a) (w 0xe3d1812f0a8a 0x1e9c3b687010d39 0x151453084dd0d02 0xe3d18003025e)) (q (w 0x18942e885790cf5 0x1b3203cc5450d36 0x1ea400a800b0022 0x4d623884cd025f) (w 0x1c0c23682f900f1 0x20f41e681350f52 0xc3d682db105e 0x27dc47840038f46))))) (q (q (q (q (w 0x1a043488a611272 0x136426e84af060e 0x1c042f08a530922 0xc3d787a70eda) (w 0x1e63d18545000a 0x15140768a071465 0x1f40188a20826b 0xffc04280930066)) (q (w 0x4d402d80650dc6 0x4bc0ea8a530476 0x15c42ef85f10bde 0x183c305855d0ade) (w 0x1c0c3d4818b08f6 0x1e8c3d3876d0e02 0x1514114408585b6 0x4d44618a22826b))) (q (q (w 0x1e9c3b687011462 0x12bc26e83d7060a 0x15143d6808509b2 0x4d600187af0f46) (w 0x4bc0ea858d0b49 0x15bc2b885f10bde 0x1c0c3d4860f0c16 0x20642c288e2832f)) (q (w 0x49c27a832b0f4a 0xfe41d986e30a0a 0x27dc4788691076e 0x65c252849d025e) (w 0x1db438087030f52 0x13641eb82db0f4e 0x24e453084dd07ee 0x277c1ce41978a8a)))) (q (q (q (w 0x93c371806507f2 0x1e9c3b68701032e 0x65e26e84d907ae 0x65c3c788c3144d) (w 0x13741eb84af026a 0x1e43d6808509b2 0x1c0400280030f5e 0x4643d185450eda)) (q (w 0x162af86008007 0xc4a03cc065033d 0xb9c187408585d6 0x124426c4135856e) (w 0x70e2df8628832f 0x97c06389151375 0x107421842239016 0x17c05b87168453))) (q (q (w 0xa2a119c9a100c6 0xbe44e542bd915a 0x8ec17c89b8860f 0x13d428443cd848a) (w 0x19ee1db85fa8cd7 0x13d406a83650a55 0x1a5e348868502e6 0x1a6e12781270655)) (q (w 0x93c20a81270d19 0x27641ee852a8d1b 0x1a760b984f50a82 0x160c1e6858312e9) (w 0xe644618a3a8d3f 0xc9a1ccc9e10d46 0x102c3b746a385ca 0xc3d546dd87fe))))))) (q (q (q (q (q (q (w 0x22b61d384a88007 0xe62461c5f10c11 0xf5c26c43998a82 0x1fa21ccc4dd0732) (w 0x161c29d49a185da 0x22d42b886089373 0x87c2d249bb83aa 0x4452c49df8af2)) (q (w 0x187c2df853493c3 0x16fc29949f78b06 0x160c0d38a078c3e 0xb242ff49f793ee) (w 0x8840424a1f8922 0x12d42578690810b 0x288e12c82889443 0x280e3ef80151405))) (q (q (w 0x1362513c5e1143d 0x8644864a298912 0x49c4bf821d12f2 0x25e617f8326843b) (w 0x121c4bfc3f909b9 0x12d425780eb0d2e 0x8ec0ea469789b2 0x4dc13d4a2b848a)) (q (w 0x11b417c4a318276 0x28d612786ea9467 0xcf251ec2c9061d 0xbb415e4a3f818e) (w 0x295e25584da857b 0x298603484150719 0xe1227dc55909f5 0xe12017c38d005e)))) (q (q (q (w 0x31c2234a6986b6 0x1e363c6827c94d7 0x185a4fcc9f91079 0xc043104a6d8bc2) (w 0x91c11e853103aa 0x29c62c488e494df 0x29ce2b784a5100d 0x29d62c583030c41)) (q (w 0x169253bca270ead 0xe643d24a6f94de 0x1b8c20a8a6f0b06 0x1c0438187a900ca) (w 0x27da1ccc7a70eda 0x173409289339266 0x87c52685a494f3 0x122409284dd07ee))) (q (q (w 0xe6453c87a513b6 0x175c22e878f0912 0x1d5c09280030b9a 0x24cc3d243998f46) (w 0x1e3c24483990a82 0x1d5c09285d708ba 0x1eb400185cd0f46 0xe6453b87ae8733)) (q (w 0x17342eb43998f5a 0x182c13a84449267 0x175c2ee85b70b76 0x122c3c749db88ba) (w 0xa02526c47b13b6 0x5a41c284418882 0x16942b8860507de 0x202c2de89db0b4e))))) (q (q (q (q (w 0xffc22e85d70b76 0x29e410f863094f3 0x173c09787a50a82 0x276c2eb84a5093a) (w 0x1e9c3b6818b08ba 0x11cc2e546318f46 0x4bc27d825d1042 0x16242c189bb116a)) (q (w 0x169c2d2856f0b16 0x87c11686e3082a 0x17b42e687030f52 0x2196432893e93b7) (w 0x27e42e58473025d 0x22d427d825d1042 0x162c2c485831376 0x17342f689db10ca))) (q (q (w 0x8ca432c7030f52 0x1e9c3808925096a 0x1ebc318878f0f46 0xc1cc8a4d10ca) (w 0x1a5a119c757024a 0x48c22e878f0912 0x150410e86e300ca 0x17742e7884b0f4a)) (q (w 0x1db438187a90bb2 0x8cc14987a30f4e 0x295413d43998006 0x16dc2de86090f1a) (w 0x1eb416d85d90c63 0x8cc149818b0732 0xb1c18a40038006 0xe6605b89848467)))) (q (q (q (w 0x1a5e17586c70625 0x1aea3bcc77909b5 0x1e362b2834b0cfa 0x219621981e3004a) (w 0x1fb24edc4ff0451 0xa223f6c55f068a 0xa324fcc2eb02f2 0x18dc4ea8a4d82f6)) (q (w 0xd9252ac6610cba 0x149253cc52502f6 0x1de4292c3d907aa 0x25c01480948ef3) (w 0x29f6115831494f7 0x10da53fc1e102a1 0x14d2540c3470176 0x17340d3c533034e))) (q (q (w 0x2a1616185fc9507 0x1772543c35102d1 0xa403e4a8988ba 0x13ba014c095012e) (w 0x1f2545c4c707fa 0x25c0f48031079e 0xfb41b740318122 0x2a362b48606879f)) (q (w 0xf32547c03902d1 0x22521e6c5d10b06 0x157428b48958562 0x14e602785389523) (w 0x1412549c56b0b4d 0x20f254ac4f50aba 0x162c4e183270b32 0xbe41944a97927e)))))) (q (q (q (q (q (w 0xd4c5434a99931a 0x18ac33b834a950f 0x9fc48a81689537 0x2a7e2138448953b) (w 0x2a862b681630a21 0x143a551c4f90a21 0x2a1c2254aa589f2 0x2a5e5198a96954f)) (q (w 0x2aa62e784f9034d 0x17621f1c3e307c9 0xc921f2c569102a 0x110a192c1270486) (w 0x2a9a40ac45906a2 0x183a553c27f08b2 0x10442d34aab8942 0x11fc25684d8955b))) (q (q (w 0xb1c2128314955f 0x2ace20884ee9563 0x11ae232846b0865 0x2ad619b8335123d) (w 0x172a423c291108d 0x5cc1464ab789f2 0x2aee08c80e69573 0x13724b6c2c912d9)) (q (w 0x122450e4abd8232 0x2afe05a80e6943b 0x4940734ac18232 0x2b1655a876c9587) (w 0x2032563c58b0c49 0xa02564c60b0562 0x105c2764acb82ba 0x297e2e88a5e959b)))) (q (q (q (w 0x163c567c3690a65 0x17444d44ad18ba2 0xcdc19a88a69353 0x2b5612985b495a7) (w 0x18920d1c1a30a69 0x2b662c48ad7898a 0x94c446c0c31119 0x2b760f8816695b7)) (q (w 0x189256fc351088d 0x13343124ae18992 0xbc5344ae38b12 0x2b96129880c94d3) (w 0x2b0a407c253101d 0x17b453a4ae78156 0x2bae05e87fa95d3 0x1fea576c2ed061d))) (q (q (w 0x116c4e04aef8232 0x2036167880c95e3 0x8b41894af384a6 0x2bde24f844a95eb) (w 0x27da57cc12909dd 0x160c54149f78b9e 0x182c13a89c09507 0x175c2ee85b70b76)) (q (w 0x9cc2884afb8942 0xa2a57fc60915fb 0xd442874b0181b2 0x2c1612685a49607) (w 0x2682583c0d901d5 0xb945634b098966 0x2c362cc832a9617 0xc3a587c47b124d))))) (q (q (q (q (w 0x2c4e1648b11822e 0x211a58ac24b0b4d 0x57413f4b1785b6 0x2c6e03280ec9633) (w 0x230a58ec3510895 0x131c27748c38ad2 0x2c8610785a2963f 0x144a591c42915bd)) (q (w 0x131c2744b2589f2 0xfa41f58624964f 0x2cae1b483849653 0x110c596c5c10c0d) (w 0x1fba1e0c3c1078a 0xbb414543c584a6 0x2be62648af8965f 0x1762598c48911a9))) (q (q (w 0xffc2d24b338526 0x167a59bc58d166b 0x224c26e4b3987d6 0xd441c2489381da) (w 0x2cf609f85169677 0xc3a59fc58d0b3d 0x2ca42d14b41823e 0x2d162e2850e9687)) (q (w 0x2b762898add0a1d 0x15b428b4b478b8a 0x2d2e10285809693 0xee25a6c4a10885) (w 0x1b41c343b9898a 0xbc1e4835a969f 0x100c5384b51870a 0x200c1464a71873e)))) (q (q (q (w 0x2c00a86b896a7 0x22ca5aac7990022 0x27e414682e7013a 0x97413d49f98512) (w 0x8fa5acc15d16af 0x8dc0dc423f846a 0x1441b74b5b8302 0x2d761c2838f07de)) (q (w 0xe725afc5d10a65 0x14ea5b0c3bf08ca 0x21425b1c5830ba2 0x175a5b2c2f105e6) (w 0xe40b34b6788b6 0x2dae28781ed16d3 0x181c2df8b6d8a22 0x26da5b7c569109a))) (q (q (w 0x122448844018802 0x10a406380a8936f 0x29605280a68153 0x42053c2ad01ed) (w 0xa2a07bc3fd0812 0x2dc606c82ad9006 0x181c0fa82ab03a9 0x1c841334b738c16)) (q (w 0x20ee24f883a8e43 0xb3413281e10c01 0xa34024845496eb 0xf541b34b7781ba) (w 0x2dee06c828c96f3 0x225a5bec4b30fd5 0x3243c04b7f88f6 0x65e08f81968f03))))))))) (q (q (q (q (q (q (q (q (w 0x136a5c0c11701cd 0x12ac2294b838246 0x20de41b8452970b 0x1faa5c3c56f1079) (w 0x4c45bd4b8981b2 0x15d2098c7010266 0x174449f413382c6 0x18925bdc5830e03)) (q (w 0x2e362bc8b8b8956 0x2e3e2f084b30c2d 0x6725bec0d916f9 0x6044dc4b9180b6) (w 0x2e4e08c8a289373 0x2d62111c4290445 0x3b25acc29105a6 0x26044864b95822a))) (q (q (w 0x9a24c0ca99131a 0xd442244a99816a 0x2cd62c48b34972f 0x175a5ccc45d1265) (w 0x12242194b9b88be 0x21c61588870973b 0x23625cfc58b1385 0x11642784ba18966)) (q (w 0x16ac4534ba38822 0xc525d2ca5307aa 0xfac2ca4ba7824a 0x169a5d4c59f0b4e) (w 0x13ba5d5c56f081e 0xce427b4bad882e 0x13de2e68b328673 0x1d4a5d7c5d10bb1)))) (q (q (q (w 0x14fc4da475388b2 0x26ce29f89b2936b 0x69a321c24f0c85 0xf0c1e041a78b9e) (w 0x2ec62e686228783 0x1c425b0c54d16c1 0x14fc385471188b2 0x88e00982229767)) (q (w 0x29c23f6c4930fd9 0x174434f4a718752 0x2ed60908af48d3f 0x19aa4ecc54113b1) (w 0x76445d4bb78a82 0x22b61cf88ac9177 0x2a9a5dcc1191249 0x16e429d4aa7922a))) (q (q (w 0x116c57d45378a6e 0x1a7e1d1869e8a77 0x14a2340c3b50d01 0x15143df45298926) (w 0x51c4244afb8a86 0x11f4243839c9777 0x22fe27a88be977b 0x27f609880b313f9)) (q (w 0x22fa4f0c01513c1 0x1a644594bbf8a7e 0x9940fe82a3013a 0x22f4146819b04d2) (w 0x22ce098817304a6 0x22cc0cd81db04c9 0x9a2459c17304a6 0x2b1412988b3003a))))) (q (q (q (q (w 0x5cc2a088b3833a 0x9a25e0c14709ea 0x4c454d4bc3829e 0x2f1612385a69537) (w 0x2ba44e74bc78ae2 0x12cc3b385cd08da 0x2f263b086f70956 0x36422f87590fd6)) (q (w 0x2f2e2ea881f0eae 0x2f364d285bf0a21 0x1d5a5e7c6a10d75 0x5cc5a94bd19012) (w 0x207c2eb85cf0eba 0x2f2421685d50e3a 0x1d5c06c853b0eb2 0x14ec14a8a888a77))) (q (q (w 0x2f4e20984f08a77 0xe34277805b1215 0x12ac5e487590822 0x2f2c48f87eb06ba) (w 0x1d5406c841b016e 0x115229dc7570a76 0x13b25e4c42301a6 0xa941444bcb8822)) (q (w 0x3640744bd58546 0x2f662f68a5e97af 0x183a52ec7c314b9 0x139a16fc57105be) (w 0x291a5edc41108b2 0x4c407680eb013a 0x2f7e069845297bb 0x12f25f0c5450e69)))) (q (q (q (w 0x1f745f1c65f0d4e 0x32451f4be58f16 0x36c12d828c947f 0x124c47d843097cf) (w 0x2fae0ec815497d3 0x2d4a0aac64d02a9 0x12443774bed81b2 0x2fc62c8862897df)) (q (w 0x440058015002d 0x48453e4bf38dd6 0x2d3e1a98b4e94fb 0x2fd62f384b70c2d) (w 0x18625fbc1290219 0x1a2c1b34bf98ffe 0x12dc25c885097f7 0x17142244bfd8262))) (q (q (w 0x136c1da84d897ff 0x23e609888f8876b 0x1cea4c8c1311321 0x4c4315473b8262) (w 0x18be098862e8c57 0x18e24b8c13112e1 0x4c447846398262 0x18de098863691e3)) (q (w 0x198a330c1310cc1 0x4c432e46638262 0x18d609886348cbb 0x1c5a32cc1310cb1) (w 0x4c442847178262 0x28660988a1890a3 0x285251bc131146d 0x4c45234a158262)))))) (q (q (q (q (q (w 0x71e09881c6948f 0x29524eac13113a9 0x4c44fc4a558262 0x2d960988b6493f3) (w 0x5f2098c1310e41 0x1982390c6370cae 0x23c43614c018c6e 0x1e8c0a387249807)) (q (w 0x159e1de8566980b 0x51c27a88bf0a0e 0x7c40f285a0980f 0x19c315863c9813) (w 0x303631b86509817 0x1f4a607c5cd115d 0x1b42608c5cd0b9e 0x1edc00a800b0022))) (q (q (w 0x15bc205859c8f6f 0x305631c839c9827 0xc3c18a82e71431 0xa342d88526982f) (w 0x5e417988bc9833 0x30762b485a69837 0x24fa60fc14704d1 0xb40d94b9f973e)) (q (w 0x4e447f4c218372 0x7240e882e091ff 0x12c4256869085c3 0x7fe0ff857e9847) (w 0xd4c225802b070d 0x309e0648448984b 0x2cca29ec16d0a79 0x94c5804c298b9e)))) (q (q (q (w 0x15642ab81a69857 0x30be125872e985b 0x10442ce4c318a8a 0x2c0a619c5550aae) (w 0x1fa2581c5590aaa 0x30ac3d44c358966 0x30e61728c2a986f 0x167461dc37d0a1d)) (q (w 0x15542ab8c310f86 0xb9461b4c318ab2 0x5b43fc827a986f 0x155c0d0819f027e) (w 0x9ec1288b008343 0x1cbc03281a0987b 0x87c127824b17e6 0xc6c1d683a90746))) (q (q (w 0x30c418c8c370e92 0x68a0d0cc2d0fae 0x14ca0d1c5590aae 0x111c52c853500b2) (w 0x9f42de85c904be 0x30b62ac85570506 0xb941388c3d0f51 0x1bac12481689863)) (q (w 0x36407381151606 0x734618827b0f52 0x68461680c90156 0x30dc3a4831b0632) (w 0x1bae05589848343 0x2616348868506cd 0xf745f48b7108d6 0x152c06c89c71282))))) (q (q (q (q (w 0x178420d85190efe 0x1f6c20d86ea985b 0x156c304827d0f52 0x1d2418c831b0aaa) (w 0x1bae0d08799186e 0x68e0e681a302d1 0x68c14180ab1859 0x2fa4348833909fa)) (q (w 0x152c20d84b70b6a 0xf400385190efe 0x1fa42f0861907c2 0xeb41d483a3025e) (w 0xbfc3ef41a385ca 0x6843cc831b0346 0x1f6c61b874904a2 0x15542ad83190c12))) (q (q (w 0x15fa0d0c6eb0b7a 0x1fa44e383e1040a 0x275417f86c30fbe 0xb943bf82890516) (w 0x18243ed82510a32 0x642aa855b0632 0x1bac12f81a10cea 0x18220d0cc370e92)) (q (w 0xa220d1c5550ab6 0x5cc0cf41cd82e6 0x73612981cc8633 0x28d219cc543185d) (w 0x5cc0cf854b80ca 0x1cbc0d087cd043e 0x1f3419c86758496 0x150461743398342)))) (q (q (q (w 0x6860d087cd0cea 0x1f0c2ce8c3b0bb9 0xc6c19c87d70342 0x6862ac85550aae) (w 0x1edc08e848b09b9 0x1e641d683a30752 0x156609184dc8673 0xfdc6198b030671)) (q (w 0x2fcc2aa85570b3a 0xe8c1d683a9049e 0x5cc5f643398f86 0x1b0e2a083188ceb) (w 0x87c361854b0e5d 0x231a19cc3390e5e 0x1854147454b82e6 0x19d406c89d90d87))) (q (q (w 0x92c19c46eb82e6 0x1cbe09684f08673 0x14da3a4c5d10c41 0x115c0b6877f86ba) (w 0x1edc25980d916a6 0xea41d687a91866 0x1f343a487df0746 0x156c2ab81a10672)) (q (w 0xce62598bec8343 0x19221d1c63917f5 0x5b44a543a98cc6 0x143a1d6c5350a66) (w 0xaf22adc51116d2 0x1f6a324c4b301b2 0xc5415882c90346 0x68e0d08761043e))))))) (q (q (q (q (q (q (w 0xc4a3ccc3d71829 0x247414447a9824a 0x1f364f7891e8f87 0x48418947d781b2) (w 0x1f7e227828e8fb7 0x8c0a848c7936a 0x77c0f185069297 0x28d610f87a893df)) (q (w 0x226a2a5c5410a95 0x1a2a521c1731486 0x37416c4b038c72 0x193c32e42d986c6) (w 0x178c24185fa8c9f 0x30b61728ae097f7 0x30be0b988c70ce9 0x9ea47ec2ed11f9))) (q (q (w 0x5cc1474c318b7a 0x1d8408b81a29867 0x1f7c3e141a18342 0x68e0b982ed1486) (w 0x26f23b0c6630d91 0x17842fe47c388b2 0x290e0a382648fbf 0x10c261bc2c3116d)) (q (w 0x155c2cf4c3d8836 0x19720d0c1a10aaa 0xac4133455593aa 0x30fe06880e68aaf) (w 0x29fe2848a7f0a09 0x1422620c6350d6d 0x26d2621c149068e 0x2bb20bac17506c6)))) (q (q (q (w 0x5c44784c458562 0x35c31c4c478cba 0xb943124c4981a6 0x31361a188729897) (w 0xa2a493c491124d 0x1044a44c4f93aa 0x194a4a4c0d90086 0x1982628c17d0cb2)) (q (w 0x2fa2629c2ef05d2 0x5b41474c558836 0x316620b85a298af 0x25fa62dc5a90a4d) (w 0xb945c5497f891a 0x317606e88f09717 0x149a16cc17b05b1 0x99262fc2010412))) (q (q (w 0x94c18688bd031a 0x51c27a88b2831b 0x31861648b409167 0x22f2631c0550219) (w 0x6d2632c2e502da 0x2c0c5bc4c6782d6 0x18e41b184549607 0xf745364b799892)) (q (w 0x31ae25c845118d3 0x25c1f8807f06dd 0x120c34a43f18712 0x31b62b085fc8d2b) (w 0x3052637c3450861 0x5cc4ec8be70a9e 0x63c520865e98e3 0xe8c1b38be70d06))))) (q (q (q (q (w 0xeec1a3894918e2 0x10cc21a8bd708d6 0x106c48f83db156a 0x2ef2638c0d90fd6) (w 0x134425880e71892 0x3a2639c41b0866 0x1240ce4c7580be 0x31de06b805f08aa)) (q (w 0x31c263cc66d05e9 0x4540334c71816e 0xd1c4a4839d0c82 0x1fec5eb846b0776) (w 0x247c1ed8433086a 0xd1e06c87eb0836 0xd1a320c2ff17b1 0x31c438f872d016e))) (q (q (w 0x1ba4209838897b3 0x19426888b90f6a 0xd741ed805b00c6 0x36422a80e901ce) (w 0x11ac1a183330776 0x2f6420d8433086a 0xecc26e46e99712 0x16d25decbbd0862)) (q (w 0xbb430c4c718a42 0x6745f5819e98f7 0x1ba605b86e8833f 0x3a41ed80211171) (w 0x840764beb88aa 0x10d42198c7309a2 0x11ac5f54c738836 0x10cc21a83bb0fd6)))) (q (q (q (w 0x1c7c5f5c0d90836 0x1ba63748bd90e5a 0x2fe45ecc523051d 0x1a9c25e82ed18fb) (w 0x1a9e1ed862f0746 0x1ba25decbbd0739 0xb0413546e9816e 0x1d1c05b8c7298ff)) (q (w 0x31b2639cb890e72 0xc0c49f4c6d858e 0xe12640c5d10b22 0xb6c1974c838822) (w 0x286c2ae8a66990b 0x7452d4a1b8c1e 0x154c2a885b494b7 0x94c0a087f694cf))) (q (q (w 0xa8c30d4c87828e 0x13e45af45e98bd2 0x120c3484c898b06 0x15a428b4c8b8926) (w 0x323e3028514991b 0xa24154c2a90b69 0x21d643a87469923 0x2692649c9070511)) (q (w 0x258c4e64c9585b6 0x258e2b4884d0562 0x272c45782ab10a5 0x143c09b81ed0b72) (w 0x17b44d28569191a 0xb2c13548538342 0x36c0514c978282 0x32662c187488147)))))) (q (q (q (q (q (w 0x326e30083bd0ac9 0x174427c85830a69 0x327e0b9852c993b 0x143a33ec67d0ca1) (w 0x36c4f14ca18b7e 0x9c010819c93c7 0x1d12651cbe70c72 0x32963a1874f193a)) (q (w 0x1892653c17306cd 0x14ac2bc85b1114a 0x3272452c173193e 0x2a9264fcbe702da) (w 0x32a63a187451022 0x75217cc1a105f1 0x68444241d58342 0x20660d08818910b))) (q (q (w 0x243236ac1a10da9 0x684472490d8342 0x26760d0899c91cb 0x26fa418c1a11061) (w 0x6844e149bf8342 0x22d60d088b49387 0x2a4e7c1a1139d 0x6844be400b8342)) (q (w 0x7ae0d081ea92fb 0x42121c1a10485 0x68400a40118342 0x1dce0d08772802b) (w 0x26ea346c1a10d19 0x68418349bb8342 0x2a5e0d08a96860f 0x28aa10ec1a10439)))) (q (q (q (w 0x6845374a2b8342 0x26060d0898094df 0xf32519c1a11465 0x68419243cd8342) (w 0x2dce0d08b72864b 0x3da11fc1a1047d 0x6844f040f78342 0x23fe0d088fe93c3)) (q (w 0x32420d0c1a1173d 0x19043a24b9f84b2 0x1f62320c7370e9e 0x4ac5d64c918df2) (w 0x1b4e00586d2975b 0xb1c655c2eb0cc1 0x32b650c8c170626 0x1b12657c4950c01))) (q (q (w 0x3dc0058cb1802a 0x1b3a07bc40907fa 0x32ce00580150022 0x5cc2bc8c4b118d) (w 0x62c37448c793b2 0x312e2c5890c8dd3 0x32d6125898d137d 0xbe2625cc4b064d)) (q (w 0x443694cb78ada 0x5645a44cb9802a 0x1b5412e823e9693 0xb6c518828304fa) (w 0x28c451988388dab 0x54357483985b6 0x29d44e746af8016 0x32f61818ac69977))))) (q (q (q (q (w 0xc0c0ea4cbf916a 0x97442a86289983 0x158430046298b86 0x330e161860090ab) (w 0x32c2662c5ad04c9 0x1982658c00b0022 0x17fa663c2b3057e 0x26d2662c503198a)) (q (w 0x9fa5a5c81b1696 0x2fc2664c13b026e 0x18925f8c5d10606 0x32fc4104ccb8af2) (w 0x33360ae8b24997f 0x3aa047c081011d 0x9040ea405d80ba 0x33460da8ccf846e))) (q (q (w 0x2dc1a3c34717d5 0x334e125832a97d7 0xdbc1f683ef0c3d 0x169c10888b499ab) (w 0x15bc2058c130c12 0x132c26689fe99af 0x2d8c6328b7a99b3 0x336e09f850698cb)) (q (w 0x1aba188c6c70621 0x8040be46af8022 0x33765f389e30d8f 0xed462483d50739) (w 0x37c05d84db13d6 0xd1a4f5c3350966 0x2d744d64cdf958a 0x1ba466f4ce18496)))) (q (q (q (w 0x8fc0dd4ce3816e 0x752672c15d16b2 0x2ec31c4ce78be2 0x76418a4ce98162) (w 0x33b6104857e99d7 0x7fe30c81ff0619 0x3282677c40309d9 0x33c65468ca18ad2)) (q (w 0x32d2679ca2b0655 0x1d7c65ac2910256 0x186425982ed0f6a 0x153c2a9870f0c2e) (w 0x1d1c3748ce30e5a 0x262c21a4cf599c6 0x1a9c0108bd699ef 0x16d412d877d0736))) (q (q (w 0x106c22a85510aa6 0x12241588cf7085e 0x1d1c2a685fb0bfa 0x106c2a985b504a2) (w 0x2c6267bcce30aa2 0x28421a87c10156 0x9fc66d8a9a9633 0x32fa66dc0ab004a)) (q (w 0x11ec25587dd0e1e 0x336c404c80919f3 0x153467b87d91632 0x1ba4396877d072e) (w 0x96c1288cf50e8e 0x338c2a885530b6a 0x2f5a1cbc0d90836 0x154c2a685fb085e)))))))) (q (q (q (q (q (q (q (w 0x22d44c54cdb99c6 0x17b467c8bf10866 0x10c3e58cdb0fb2 0xe5c06e845506c6) (w 0x12ac67a87dd0e1e 0x154c2da82511632 0x106c374872d0aa2 0x17ea1cbcce30e8e)) (q (w 0x262e2a9854d092a 0x1f6423d895d0da9 0xe5c3af898b10ea 0x1d1c374872d0836) (w 0xe5e6718cf50fba 0x10bc0508acb0f81 0x8435340a18156 0x28421a80e91292))) (q (q (w 0x17f42fd82b10912 0x1d7c3be839b0a9a 0x1d1c49580d90522 0x96c12886e90e5a) (w 0x106c2a983970b6a 0x2022050cce30aa2 0x33d405087d9016e 0x2865c48ce30e8e)) (q (w 0x154c1cbc41b15a9 0x2860508ce30aa2 0x1142217c25314cd 0x16d620d87eb13d6) (w 0x15d2374c489129d 0x84c087457582b2 0x484075410f842a 0x21d62c385349013)))) (q (q (q (w 0x25761258c4b0c49 0x33ba4c5c4c70edd 0x16342d149eb898e 0x2b2e45a8605046e) (w 0x189258cc4cb0edd 0x23c46114bf18996 0x336e02483a29897 0x21aa671c0b710e5)) (q (w 0x55c0ea4cef8b9a 0x33d613e828304ba 0x2ff267bc1230de1 0xbfc5d84cf98ac2) (w 0x11ec4964bb18956 0x15e02b8c6299f7 0xe8a631c1130ff5 0x247c30c80490a46))) (q (q (w 0x33fe2018aca99fb 0x34062c785d1115d 0x340e2b5834f0a2d 0x2c62682c4f91225) (w 0x15c440c4b19899a 0xc9c3048a311a0f 0x14ec12585b705b6 0x169a684c2950bb2)) (q (w 0x128c65c4c3b9876 0x94c5974d0b8936 0xe2c1ae84509a1b 0xe3c1f3836e9a1f) (w 0x15e429b43e78716 0x9e01388789a23 0x336a689c5b90a25 0x11543f5828d07b6))))) (q (q (q (q (w 0x5b41464cdb8836 0x345e10081c69a2b 0x31042b24d19851a 0x25ce05e89729883) (w 0x169a68dc2b10fe1 0x3646864d1d8816 0x2ace22f8ab29a3f 0x348602d835d0711)) (q (w 0x1fc43f383091855 0xb3468b47e781b2 0x349632a8c229a47 0x349e09b81390365) (w 0xca2351c6a31855 0x1fec15882e50226 0x94c06c87f10516 0x2ec65d88b889a53))) (q (q (w 0x30561b1835f1829 0x25a688c35d1a21 0x193c0a94d2b8106 0x34b620d88cc8c9f) (w 0x34be17382eb1801 0x32aa698c57103a9 0x7c1354cab85ce 0x34d617288de9a67)) (q (w 0x6bc4898bab06b5 0x26f40178385035a 0x4dc48941ad8822 0x12ac61c86229a6f) (w 0x30e62f685cd0fd6 0x232c23d8d1b0c15 0x17642db88cb8836 0x34a605e8d289a73)))) (q (q (q (w 0x12ac5028c6309d5 0x34ee20d845f0fd6 0x7aa643c145190d 0x51c28341eb841e) (w 0xfcc4314d3d89ea 0x182a69fc5ed0c42 0x18c26a0c41b140a 0x220440c4d43934a)) (q (w 0x1cda440cc850652 0x48c58d4c858a76 0x351e09188f69a8b 0x1c9a6a4c1471201) (w 0x63c0744d4b88be 0x364129828d1202 0xb745b44d4d817a 0x2da64d2850f0a22))) (q (q (w 0x350a6a7c6750e89 0x13aa6a1c29305b6 0x266c4008a8b1a16 0x354e095845f1aa3) (w 0x24040b78141038d 0x94c146828b0fe2 0x325c39d4d5581b2 0x1cd406c8c388e77)) (q (w 0x325e06c89429873 0x1b7e13588710dbd 0xe22438c5850a6d 0xbe26abc04f06b6) (w 0x355461c4d598ae2 0x30e62ec829716fa 0x30e43a785ed1761 0x32125d8cb3316fa)))))) (q (q (q (q (q (w 0x352a5d8cbb11a5a 0x117c3a04c398a82 0x2ccc2eb8d4b1a9a 0x352e5d885d9052e) (w 0x355664b81911201 0x175c6a5845f0eb1 0x341c1934bb19762 0x92c61d4d4b8c12)) (q (w 0x2df46084c3b8ad2 0x1d146a4872a9ab7 0x1ecc4cb8293052e 0x35765d885cf1ab6) (w 0x1c9c6afc12b1565 0x1cd45c48b7d0956 0x1cd26b0c5cd052e 0x31ca6b1c5cd16fa))) (q (q (w 0x15046b18d2d1a12 0x358e0508bb11aba 0x34246b2c9970e81 0x17746b18c391a72) (w 0x2846ae85411ac2 0x35343954c399762 0x265c14982970e8a 0x34e62e78d5b0f66)) (q (w 0x35543a1881116d1 0xa4c2dc85b70bf2 0x146c56a4811852e 0x1fac615828d0c26) (w 0x1cd438d80d904a6 0x106c14982971022 0x359228dcd390b9a 0x62c2db8d4318e6)))) (q (q (q (w 0x1772309c51b1aaa 0x146c69448119876 0x2b560508bb11872 0x16dc3948c950e35) (w 0x2044684874296d3 0x184c56a85b916d2 0x2ec40508c390a36 0x62c29d82988a37)) (q (w 0xa5446587368c27 0x146c2db86130e3a 0x34b439b46139762 0x184c4cb853b0eb2) (w 0x10bc3a3451b8a36 0x106c2e78b330a77 0x106c149853a8c27 0x34241cb87469023))) (q (q (w 0x15442a985410e5a 0xe5c64a87469197 0x17642db88cb0f82 0x1d7c30987cb1022) (w 0x28428d85530aa2 0x146e6ac883c872f 0x14da309c5850b49 0x35642cf4811841a)) (q (w 0x232e1e6858316f6 0x2b561aa81650a25 0xd3c4f083ff0b4d 0x144428785ef1456) (w 0x1c9c2a287b096d3 0x167c20885691763 0x244c3844c398b4a 0x4dc09e86f30a8a))))) (q (q (q (q (w 0x21bc11f81b89877 0x230c2df8b6890df 0x1eca5b4c569134a 0xb545158aad119a) (w 0x1cac57d856916d2 0x2f843e448cd8e1a 0x31ce5b488cb17c3 0x15a43e44c959876)) (q (w 0x1cd42c385450b3e 0x30ec51588cb1386 0x16443804d0985aa 0x32566848c948e03) (w 0x216a2c8c5910a69 0x269416a89c31456 0x17b43868afb0ad2 0x1d0c2a2871a90b7))) (q (q (w 0x1f4c42d872a9a13 0x3040238b0290b7 0x229c3f584d5013a 0x122c259841b0866) (w 0x1bcc5b48728813b 0x229e131829c8183 0x12ac581c47b1795 0x1ee441187eb0866)) (q (w 0x2dc06c841b0c5a 0x1945ca4d29872e 0xb7417c87009a73 0x5cc64b47019386) (w 0x2c0e5818432992f 0x30726a1c2911071 0x2da43d84c1d8822 0x209619a88249aab)))) (q (q (q (w 0x216a61dc18b1875 0x4ac5814d5998e6 0x2dc255841b1607 0x30ec5c484b31aaa) (w 0x62c6ac80a10a8a 0x35660508c3b0a86 0x30e651585871871 0x62c466c41b119a)) (q (w 0x150c412809d1876 0x30e43a24d5b8142 0x62c04e8d5b1873 0x20940508c3b0a86) (w 0x325664a885a904b 0x2844e182d51199 0x325441284b31872 0x356416a82db1386))) (q (q (w 0x2840c585431876 0x233616f8818904b 0x304639853f10b5 0x2da43e4485b8de6) (w 0x283e0898a0e9873 0xa74393812b1339 0x212428088729877 0x161468545018142)) (q (w 0x1d0409589ad1796 0x30ec12585010e8a 0x12ac25980b7104a 0x30ee050853f1712) (w 0xcac40c8411110d 0x3046aa824b0256 0x1c9c05b8b0298e7 0x2dc63188469607))))))) (q (q (q (q (q (q (w 0x12cc255841b1606 0x12cc4128c731876 0x14ec1a348479712 0x1c22581c41b156a) (w 0x1bd405b85011a6e 0xa445184c3b827a 0x211c3798c3b18c7 0x2dc5814847904a)) (q (w 0x30ee69488251607 0x11ec0ea85f110b9 0x26b421988870b0e 0x248c3de80b70822) (w 0x106c12588390fa6 0x28429f885b0522 0xa4441c8c3890b7 0x1bca060c85b0182))) (q (q (w 0x211c61d80c118c6 0x3061cb8d29104a 0x21cc1a18a0519e1 0xb6c58148398836) (w 0x30669480c1104a 0x28aa412c47b12c5 0x2f428048479186 0x216e1b488708a03)) (q (w 0x140606085010e6d 0x2f428088390eb5 0x1642280c0c10e6e 0x16462e881d511fe) (w 0x169a309c3ff0c25 0x184c4ff840b0ade 0x1bdc2f785f1199e 0x20e405b8d409073)))) (q (q (q (w 0x151438e853f0eba 0x3041cb87630142 0x26b404e875890e3 0x21c445a8587046e) (w 0x1c7428086f70ea2 0x28429f875d0a8a 0x27606083970ec6 0x2743b38cd91351)) (q (w 0x1c743ae883919ae 0x28437b85450a7e 0x14041cb80c10ec6 0x161c1ff859c813b) (w 0x230c2f781d513fe 0x20e62b486f7134a 0x16742cf83711021 0xd3c41c88b50b0e))) (q (q (w 0x1d7427c81330a1e 0x4ce2b486f70a86 0x169c524837f19a1 0x22d416b82370b3e) (w 0x323428885bf134a 0x15a4099871d02ba 0x28437b809d0eb6 0x14041cb80c10ec6)) (q (w 0x160c2c28a02813b 0x4ce18081d48183 0x2b3a1b8c23d1305 0x8342cf437f8b0a) (w 0x14062a08d3c872f 0x1c2a408c47b11b1 0x16342ce470b8a82 0xe5e10b83969073))))) (q (q (q (q (w 0x169a438c147116d 0x156c288837d03ca 0x16e45b689a48ab7 0x143a443c5690b6e) (w 0x5b4688455b8ab6 0x185c17489909307 0xc0466049918c36 0x29262e78b9a940b)) (q (w 0x2b3e1fe84c709cd 0x1aba581c637198d 0x17c0754b6d8996 0x318e2658cb29877) (w 0xf2a639c14104c9 0x150445f4035806a 0x1b5614886d48797 0x25c245fc13d1a6d))) (q (q (w 0xccc54d4337866e 0xc662a1831892e3 0xe8a54dc5f91951 0x96c05143a3866a) (w 0x32561488ce48147 0x22e2654ca3119e9 0xcd44c248b98666 0x2576148895c930b)) (q (w 0x3052314c5bd0c51 0x15046034c15866a 0x60008cdc980f 0x23e21c9c2f10725) (w 0x2ad466d48f9948a 0xcd619a86a69983 0x28a353c45b0bb9 0xa544cb40a38846)))) (q (q (q (w 0x18a609d8628998f 0x334617284ab16e1 0x26ea66dc45f1265 0x1c241818cdd8602) (w 0x15a457f4ce58bda 0x2764b3809c95ff 0x259e261849b09cd 0x182c30785f11a61)) (q (w 0x342e1b5838899eb 0x732688c15d1225 0x130c4c54d2985ca 0x320466e8b7a9317) (w 0x3d41574c818bda 0x34de0a282689a63 0x216c309820d030d 0x3506003800b1a7b))) (q (q (w 0x7524a2c9450711 0x47c5764d598b1a 0x202603288089ab7 0x18926aec57913b1) (w 0x167c253820f08e2 0x162c546856919ae 0x335e2f689a5116a 0x13043b980150da5)) (q (w 0x1dce45a8ca88da7 0x2bec394853f0e55 0x1c9c2a187b295f7 0x1cd42a187d29ac3) (w 0x22d42c5859c9ac7 0x17b466b89a50822 0xff45934cd78ad2 0x13e45b58aa287fb)))))) (q (q (q (q (q (w 0x333c47085909547 0x2c9e1ae89408b23 0x2dae3e4853f0fa5 0x169a421c8430f65) (w 0x359618a821f11d6 0xe8a6b3c2b1023e 0x3ac6b4c4b11292 0x4945c480d9123e)) (q (w 0x35ae20d80b10176 0x35ac1d9853f12e1 0x247c07584dd0086 0x284058812501b2) (w 0x106c2198431004a 0x338e1a18ce29ad7 0x27c645a89f103a9 0x35b6384853f0e19))) (q (q (w 0x4f438c8583135d 0x2c1a049af8272 0x182a6b7c011002a 0xf744c24d718b7e) (w 0x1b7e0a386de9ae7 0x1e426bac0d301cd 0x35e63cd8d779492 0x13e441985690ab5)) (q (w 0x127425286ae8ab7 0x12ac25986409af7 0x173c4ad8d788c83 0x35f638088209af3) (w 0x93c4e185870b49 0xdc225468d8d1a 0x36061ac894d1aff 0x208c4cd898b09d5)))) (q (q (q (w 0x201a6c1c4590f72 0x1a323bbc5ed0eee 0x1a363788719082a 0x22c26c2c3dd0745) (w 0x11645e948b18442 0x361e08b871c97a7 0x44626380830221 0x362624d84a316a9)) (q (w 0x35426c5c4f91139 0x7ac1974d5188b2 0x7c40b541eb8652 0x1dba610c1b31842) (w 0x7526c6c49d094a 0x15e441b4d8f841e 0x364e2e78b669b23 0x7526cac2970c65))) (q (q (w 0xb143304d9783da 0x179c2374d99856a 0x27ea237c4b70842 0x1f5a596c56f165a) (w 0x3645fc85790efe 0x1cda3bfc0d918ae 0xbb43bf4d9b92ca 0x6da6cfc7371b3b)) (q (w 0xa345eb816d00b6 0x3641298849027e 0x6de2ea829b1b36 0x19626cdc4230e41) (w 0x1c84329842314ce 0x25240ef82a302fa 0x2f5c4488201003e 0x94c4248c2b051a))))) (q (q (q (q (w 0x20da533c0d9158a 0x23a45a98da19306 0x35443a086411b47 0x36428c80e70226) (w 0x354604e873d060a 0x14640c58a67036e 0x32e417f8d3e9b4b 0x17446be849d094a)) (q (w 0x1cf437a8da50e9e 0x2740c581b714ce 0x298c53341b78a32 0x298e06c82531092) (w 0x2f5c5318d510e6d 0x1c044be4d3f8a32 0x259439b8d3f0e9e 0x1c6c37a80650db2))) (q (q (w 0x2f5c073811314c6 0x14642ea81b7053a 0xbcc6cd41b781b2 0x2b145b88b5308a6) (w 0x33ac135470181b2 0x3646d1497d857e 0x207c4194a638966 0x2740db89650ec6)) (q (w 0x1e6c2508d8292cb 0xc1404e84cf1b2a 0x33ac57787b899d7 0x33ae0db89651b2a) (w 0x7ac19682d51455 0xc1461582e51046 0x2743cd84a1099e 0x2aec3dc4d3f8e26)))) (q (q (q (w 0x6dc06c829d1a7e 0x256a4b2c96519d6 0x2bbc6bc4ceb8b9e 0x25964b2809d036e) (w 0x25943a58ceb0e79 0x115a0dbc09d036e 0x37414689658092 0x2c7622c8b1c9a7f)) (q (w 0xebc00880150675 0x3aa1acc35906ae 0x10642294d518226 0x20dc02f8d849af3) (w 0x30ea6c1c0eb08ae 0x36164fe8c3b81ae 0x20dc1ee84211475 0x12cc22b8d4708a6))) (q (q (w 0x6dc05a8d9e87bb 0x367e05a81b69b37 0x113414784b919f9 0x2b1406c87d716e2) (w 0x2d4c4b2870099fb 0x12ac5ed470181b2 0x12840c585190e02 0x1d04059809d0e7a)) (q (w 0x4646c1496594c6 0x190422984230166 0x26fa320c30501b2 0x7ac16e82d51456) (w 0x19043a084a10256 0x1bd44b2829d0e36 0x2746cd8d9f0e7a 0x16920dbc1b70a32)))))))))) (q (q (q (q (q (q (w 0x298c3a041eb847a 0x6dc04e873d1b26 0x35a422a41b79b3e 0x804390464188a6) (w 0x35a62668c0e92cb 0x132c26684a51971 0x2dec4d48a7516e6 0x29d62e885ed0dea)) (q (w 0x6dc3a7809d0e7a 0x108422941b79b3e 0x2f7a6c9c4b71b07 0x5bc45e4bdf8846) (w 0x1fc0484d9b85e6 0x37606e8a009b47 0x15740a3896f1485 0x25be54686070f62))) (q (q (w 0x1b7c37e80ab0f11 0x36961608a429403 0x15a41a88b4515bd 0x2fe05f8bc2968b) (w 0x369e1358257148d 0x36a624e84270885 0x1fea0e3c2cb038d 0x3645604dab816a)) (q (w 0x36be1298ab89b5b 0x132c41088570c49 0x2b8c53986af1af6 0x127452e485785fe) (w 0x29cc2f68821134a 0x36ce0a38bb29b63 0x1cea551c5691545 0x168a39dc0b501ae)))) (q (q (q (w 0x39a6dac6f1080e 0x232a39dc0b50e76 0x1b226dbc611135e 0x1692364c5811946) (w 0xa441934db986fa 0xb941564dbb8496 0x7542658cbc9b7b 0xb7416a86f51972)) (q (w 0x36fe17f8ae305b6 0x189448484ab09ad 0x276465185790cfe 0x2ecc0a4850505b2) (w 0x13d429f8ac502e6 0xebc08e8d4310ae 0x15745f98cb31972 0x190c6d8847b093a))) (q (q (w 0x2b8c6df8821107a 0xbfc04e8a731b6e 0x52606c8d46823b 0x36ec34d87350de2) (w 0x9ea26bc74f05b6 0x1cd2484c29102ae 0x26ec2e18909185e 0xb9440c82f705f6)) (q (w 0x1d3c16d871909ae 0x1106220851485ef 0xb6c38c82f71871 0x170c48442f78e9e) (w 0xa446dd8d4b1032 0x1a3226bc2db0496 0x1f4c39a80d91a8e 0x1d3c38c84d705ee))))) (q (q (q (q (w 0xc0457142f7823a 0x14564dd89ff0603 0x1a362248db90889 0x68616e82f90341) (w 0x35a217cc5cd0a36 0xc0c5b9451b8b12 0x2d460f43038bda 0x33c42f7835897e7)) (q (w 0x2a0c3864c2f951a 0x36cc3d94c39827a 0x1d043dc87270f62 0x28042e0896e9947) (w 0x11241a186fa92df 0x182c30785c10aba 0x1b7c055896f0562 0x3e40108bdc8dbf))) (q (q (w 0x1adc23780ef0c56 0x301c0ba83bd145e 0x1dc43d98ca3177e 0x1ec40a388b70596) (w 0x3be3a087b90e4e 0x1eca4b7c5c10885 0x44c39d4a019a52 0x1ed43b88819065a)) (q (w 0xb7415887410e4e 0x270c0fc82d51456 0x211c35142d58e0a 0x1d04382829d05aa) (w 0x11240558962853b 0xb7664b87be85ab 0x2052351c4c11351 0x19d24b1ca8d0b82)))) (q (q (q (w 0x1624517c6250956 0x36dc24e87b30f6e 0x1c9c382882f1466 0x7ac3724c0794e6) (w 0x1124075837d00ca 0x36407380ab088a 0x2ba20f5c58b022e 0x1c1445a81eb0b76)) (q (w 0x168c1078ae283d7 0x127430287b707fe 0x1c1445a858b03d6 0x334445741eb94e6) (w 0x162414f8631127e 0x7ac410849d0f6e 0x1c9c5398c070eb2 0x1b9440c869a83d7))) (q (q (w 0x3552318c705022a 0x2ba627e870505b6 0x1b92603c4cd1979 0x87c11685a3080e) (w 0x2704089893c9947 0x334625084591746 0x170416d87891435 0x2241fa478990ba)) (q (w 0x27042e48aa69437 0x270c67a4cf18942 0x85c1a98c6699eb 0x1114224868d0702) (w 0xac45724c678392 0x319c2e0860b1a53 0x1d043828cf50496 0xac431880e698cf)))))) (q (q (q (q (w 0x33d40e480d91122 0x319c05587410e0a 0x2b8a633c70509ae 0x283c0734d4385fe) (w 0x2b22507c0d91856 0x2b263a082530bda 0x1a3420c8b850ff9 0x45c06c80e70156)) (q (w 0x2b244f882370b16 0x1a363ac87050eee 0x1d6408b8dab0e81 0x1ecc1f489a88eef) (w 0x4fc0d48bb30b4a 0x20f412e855d0502 0x301c45a87731376 0x45c2f680e70156))) (q (q (w 0x6a62c4870501b2 0x2b2624e84a50f6d 0x2cfc0ea4d4b985e 0x16fc2f88575199e) (w 0xbf456b45758ad2 0x2cfe0958ba295af 0x15d46174d558942 0x35a645f8c2f951a)) (q (w 0x2b5a6d8c17312a5 0x2e1443145938b26 0x2ac22485bb0832 0x364615889105ca) (w 0x25dc1728cca90c7 0x139a56bc0d90fae 0x2bf2204c4590812 0xf944268b6f0b7e)))) (q (q (q (w 0xcfa1f2c569151a 0x12ac22b4afd875e 0x2e162628d0096df 0x362416fc2df13e1) (w 0x27c637f85850b0e 0x2b5e06c8b6f15ad 0x2d52459c1731165 0x21c1fa4b6f8ade)) (q (w 0x290a043cd3d06d2 0x157441e82b11b4e 0x5d41e58507077a 0xf2e04e84f5028e) (w 0x4ca0f5c1eb0e81 0x2e32099cae3180e 0x132c52e4a4385ca 0x36943954ccb899a))) (q (w 0x132c6d286ae9a03 0x17b468089a9099a 0x332c4d44d0194e6 0x17b41298d010f7e) (w 0x7bf94e6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1324114371378741267),(1,1026920227353051177),(2,563005484933161020),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,657604719426961424),(19,3136216737647807332357),(20,62871669684270893737582734),(23,118761216065669),(24,66800826099900788803485832),(25,125355601207437),(26,13221855373),(43,999908529421893767),(46,17593662578695),(60,468400752277372945),(66,35737282355232),(67,8781690632659420176552),(71,6494042131851214160008),(78,16979255381),(80,6980034645),(81,47830500802579),(82,999887088206897294),(83,119859586490514),(84,959366236768223379),(95,55528894382085),(96,1076487319165960318),(110,47832111587335),(119,22655840274701566920845962736213251715475805208654),(123,1135030815786934396),(135,999895335752171674),(136,8301967182756507205777),(142,631425892452816802149168767028),(151,119860593524822),(152,2150098844208105591415719610859524),(153,140201625485474),(154,68723839295520),(164,53332152754193),(168,10773132750418941878276),(169,10773348923201055662084),(170,14315123789751604518916),(179,810742502202318980),(180,1026915284316102788),(181,1026919682631049348),(186,4464575992130506661895),(190,10847144907794660253702),(195,95668787273862),(196,126455515504774),(198,292768064666509353),(203,68725987065921),(207,722988418703555085364703068164),(208,9408979023550479835298),(209,4685941425714160476201),(211,136905171460322),(212,347130055638496243801489886926648143175745),(214,626465972489218372897659625641),(219,139103724535895),(225,9408947493957323702462),(227,38085074315869460290248750),(230,56629010014249),(234,102266259734690),(245,42374274429361093843793463021864149044),(255,906210496653136089734894305340),(257,3355828239),(259,990910679573176468),(270,869295895300292753),(273,7969952807730374049939),(276,50583642480708),(281,562985690770808864),(287,869296994543542434),(289,869296994543485073),(334,5132063717202626349451242076110935),(340,441397847687389234),(342,51682885484566),(350,69825297129494),(362,76473007690320084379140149),(364,57181517570055),(366,8486529149602854510633),(367,1139531664151920802),(368,105565801316527),(379,626462042299307630634409320500),(380,9408979025199747293346),(384,17114456251),(385,1148557007965905058),(387,9408947485158948569250),(392,257522661737749244834262409248),(396,544992182982221832),(402,58337681405932864185581713),(408,80273342496835),(410,1947346557761475254684861759275012),(411,32039670540121858879045636),(412,69825498636326),(413,887298196832829572),(414,896305396087570564),(415,950348591616016516),(416,124804368744580),(419,3911101603527679868948),(420,1459212463857246212),(421,1459221259950268420),(428,1031444175731146949),(429,1026937276964839556),(434,1468220762757849094),(435,1468229558850871302),(439,126457663250566),(440,936844940499099784),(447,135255434215631),(457,8523726907),(459,15839125671),(460,8389304402),(462,15053020595190753755202),(464,923326993851793540),(465,3763487110841554223108),(466,932334193106534532),(468,33551602663459632861003820),(469,986377388634980484),(470,1108016365720846423),(471,119860593524899),(474,53332622811168),(476,1148557009711014095),(480,1139529467276435661),(482,8389304373),(485,5172640883164897790561804951658537),(486,1148544911525945506),(487,126458804101254),(488,130303671771268),(494,2576128492271751868416518164652054),(497,38387453479846891496267846),(498,1139547610292125864),(499,1035946674705465478),(504,69520909356178135445545096),(510,1013430876934627488),(512,1071978770998018193),(516,1013431976714739917),(530,68725651152941),(535,7181320245),(544,4787215711312250152694669966196900),(565,52232909922324),(566,140204712566957),(567,572007736318550042),(607,311992929939422362203222278210),(619,1139516820744904866),(635,140204444229813),(637,15436906723),(640,486445391383273513),(650,42374274434309830948421616160027721792),(653,140204713124047),(658,468430992672694351),(660,68725181653069),(664,1148555905367113890),(667,130857387475110),(668,1108012517093875847),(669,12080472146),(670,9076870067985173766183),(677,463926290513526825),(682,32038969451239472898433028),(683,103907406004244),(684,53332488618001),(685,9335174024613210783912),(690,1639370194458083372),(691,1639378441399214124),(698,9335183030711477412002),(699,1135037413527748780),(703,1648378493358686254),(704,1648386740299874350),(712,5172603778213680792077685275041954),(713,1148541613930717359),(714,1144045712428351662),(730,38387305919408949462474773),(756,69825297096763),(757,14499708363666732302394),(777,15503843504),(786,140203706269886),(787,1144045712428294318),(788,9408839381174900383916),(789,1751936540138848260),(790,53332018872340),(791,1769950938648330244),(792,8265010643115598151713),(793,16711999672),(794,1751958533056086060),(795,1823994134176776196),(796,1842008532686258180),(797,81919790981188),(800,252569087675446006927650267140),(801,140200686092433),(802,269902968788186869195566759980),(804,69825498636353),(805,3318043),(807,262473513614020486333089488900),(810,3252519),(812,1769972931565568044),(813,14352044320389790793794),(814,1783483730447679532),(815,14499618272979467206722),(816,1819512527466643500),(817,1842030525603495980),(821,468430992873914404),(826,56631157776425),(828,3219781),(829,563017029805285453),(830,2662693),(832,563007134804615245),(834,3252551),(835,3285319),(836,3318087),(838,5172640914299017785709599109414999),(839,14942340130748496445506),(840,14610298737421724516418),(841,15053110685878018850874),(842,68725584339004),(843,3837386693622905561120),(844,468430992672219143),(845,106115624304785),(846,56631627472937),(847,1148544912331382946),(848,3318097),(849,1148555359436939483),(850,3252585),(851,136904298897592),(853,80273342496875),(855,981897982156013608),(857,1026900988382969956),(860,954843394345042004),(863,864771401797632064),(865,572018181947047958),(866,1134987379439861884),(867,10847144917140509089798),(868,171520758076180525216486153157226900275206),(869,1143994578694602878),(870,80273342496854),(871,1035908187637710950),(872,1008886589873487968),(873,77077323039681759478710324),(874,9408978994412616229012),(878,136354073288824),(879,5132004293360251327831707287461929),(884,4686035998007800537120),(885,572013784303591465),(892,8389484636),(893,3984965149812410720297),(894,3837377668281373466665),(896,4685932413567103205380),(899,46731995906053),(901,486445391383175204),(904,9335065928322052685958),(907,262473817100029646078455365636),(912,252559716987521837668862312452),(919,8302025743848535761041),(925,262469584900317699310612717600),(932,1148555359906750654),(937,125909182619784),(944,1652879341253935148),(949,68915560935102388437680265),(951,1117012568181407864),(953,76471347307691621823561876),(955,1008911881727639639),(956,3837386691975785865248),(957,828761848245551251),(959,127002116546622),(960,7859141737249454235781),(961,1148541614803321039),(962,1116972980930379896),(964,626464158657663493347652468837),(966,4021840609817492029444),(972,2150170653798360943369593620054020),(980,53330676531248),(987,1008926177124515936),(991,631425893006309222191861342261),(993,123709353934984),(998,47833453936662),(1003,5839044670),(1005,35738289045521),(1007,69827377856572),(1011,47834460594229),(1012,69827377741886),(1013,51682885672982),(1014,68726255427661),(1015,68725181423666),(1016,5704745013),(1017,468430990793293846),(1018,6510256196),(1019,172881056695185275556332245608118544809988),(1020,130857387319462),(1021,5838733332),(1022,140203706269907),(1023,8254898198),(1024,1013432525396541492),(1025,51682885394454),(1026,4161183766),(1027,140204713017564),(1028,35736879546385),(1029,972894631594729605),(1030,8389042226),(1031,532533),(1032,121502545199169),(1033,1067469668241670228),(1034,1031448024491663570),(1035,1134995625105686592),(1036,106115691282594),(1037,495453140528439366),(1038,977380083239649332),(1039,977386680309416000),(1040,140204712886460),(1041,1116981226327769152),(1042,9335083933370082041876),(1043,140204712960220),(1044,8117324066447155822632),(1045,12950091770787864870978),(1046,123709958095064),(1047,1148557007965921461),(1048,1148544913472061602),(1049,16711999704),(1050,139103590695125),(1051,572017632124526614),(1052,129756332417199),(1053,1013428677710069965),(1054,140204713017532),(1055,69827176415297),(1056,136903694655657),(1057,8486529217774857560160),(1058,1112492474403037332),(1059,9335083931727190958242),(1060,3557064724),(1061,136905774579798),(1062,139103590645948),(1063,139104060145843),(1064,262470492037476332793191841836),(1065,1148557008570138820),(1066,563005484933021741),(1067,77078356012306741698248744),(1068,959370087072440467),(1069,15503843494),(1070,1139548159443738805),(1071,1747442840008957956),(1072,4612172464368527310884),(1073,631425892711161332404664631349),(1074,269901155104287026273338302525),(1075,572010484829126688),(1076,17114800312),(1077,136905707921577),(1078,869295894495002760),(1079,7121280983148990349448),(1080,55529364168745),(1081,47834460618772),(1082,1108012517094187174),(1083,139104194699472),(1084,382843355748802580),(1085,1148557008301629628),(1086,1148541614534820000),(1087,1040432680804884615),(1088,76471679380615644350529696),(1089,130855844028613),(1090,8302007725051375820960),(1091,1139546510780170408),(1092,869295894495019144),(1093,69823350751254),(1094,46733606690866),(1095,69827377766453),(1096,4026966036),(1097,7969876198701979140116),(1098,121508719468666),(1099,69827377725500),(1100,69823350833184),(1101,69823350849574),(1102,125909249728676),(1103,9076816018191502762162),(1104,68725651243059),(1105,45633759518740),(1106,9408839333890665005097),(1107,136351858360373),(1108,13540387581146570522690),(1109,274854729019115366590001463342),(1110,138553499295951),(1111,1148557009711120606),(1112,571992889958408224),(1113,3911178174619298734121),(1114,1139514621721690274),(1115,4026966052),(1116,32040223973969267557703684),(1117,563007134804353069),(1118,4161183782),(1119,16980418723),(1120,130300517498972),(1121,139103590383803),(1122,130300651741276),(1123,631416519883108544248793456681),(1124,69823350874150),(1125,1148557008704118946),(1126,9335043399330745983138),(1127,8523227183),(1128,90713266470932),(1129,97311141625888),(1130,563000536660975669),(1131,797205857883824160),(1132,53332622934081),(1133,125909249663172),(1134,563003286044188737),(1135,869299193499615293),(1136,1071976571437711533),(1137,15973613741),(1138,1135037963283595468),(1139,6308945990),(1140,69825498636358),(1141,114905475416096),(1142,69827377856604),(1143,8449626689443103457372),(1144,1787965337157812228),(1145,414377898519330836),(1146,869298094524981415),(1147,22542136033297),(1148,38387896237737305700835372),(1149,563017029805252677),(1150,97315302416416),(1151,1040433780048076967),(1152,5704687652),(1153,9408965512754617892927),(1154,563009333223923732),(1155,68726725247027),(1156,7121289988699581685929),(1157,10804690952),(1158,869298644079460514),(1159,68725651431484),(1160,563000536661000252),(1161,139103590695076),(1162,828761849185280148),(1163,46732801359908),(1164,136905708019881),(1165,68725651284027),(1166,69825297104947),(1167,5839142982),(1168,53332153114644),(1169,6510272597),(1170,53332622876704),(1171,8389402718),(1172,563003285574426677),(1173,5839167558),(1174,6174711890),(1175,1148553160883396798),(1176,9224480046622621188243),(1177,17114800344),(1178,79170608898057),(1179,108308070047826),(1180,2751725575),(1181,7121298999747529801873),(1182,9999482902),(1183,1148557009711120574),(1184,47834460635158),(1185,3557081110),(1186,936857587297812502),(1187,109413085282471),(1188,5838544903),(1189,10773132750418941878293),(1190,1031448573777313925),(1191,572010485164728352),(1192,29139205685253),(1193,5839044646),(1194,130857723101233),(1195,1144006670839177256),(1196,1148553160883421371),(1197,16712122581),(1198,77077212224100530763669666),(1199,292766963879641105),(1200,130300517253180),(1201,1139536614907412693),(1202,252559717614711136174987067396),(1203,1139534415481471184),(1204,4362567728),(1205,8389140528),(1206,69827377668161),(1207,1130524467246309572),(1208,3689691126247949647876),(1209,68725315903541),(1210,15973589168),(1211,4058752127208035762198),(1212,1148524020469530800),(1213,8389320789),(1214,292763115857379348),(1215,563003284902903825),(1216,9408708773487171616928),(1217,127001042673703),(1218,32040297760945562395926534),(1219,1121523316177813670),(1220,869298644079460476),(1221,1117016417612955768),(1222,869295895300382880),(1223,76773910835514902993420304),(1224,2576168108166656024956687278940204),(1225,896273507364388902),(1226,123709555245192),(1227,16711950520),(1228,1013430876934611104),(1229,1139534415280054432),(1230,869298094524874912),(1231,68009752068147399820951688),(1232,69827377741889),(1233,1108012517093662791),(1234,139105000005820),(1235,1148553160883462334),(1236,140204511650014),(1237,1022418282630906004),(1238,15973753008),(1239,15503483006),(1240,8449437547608159715461),(1241,544996034964398118),(1242,544992186539229222),(1243,563003285440069692),(1244,1108012515215138985),(1245,9335178503470605254818),(1246,123709555261576),(1247,8301904129064263057570),(1248,9335065929974743187604),(1249,1139516821281816738),(1250,68725181661237),(1251,69827377872958),(1252,1040455223477338247),(1253,9408947485158747242658),(1254,9335115476717939490980),(1255,9408947485157673500834),(1256,140203236393136),(1257,76472970796818191319736488),(1258,218257487486980),(1259,2751725573),(1260,60480052568105),(1261,4021863141561068118101),(1262,572025876515348512),(1263,13959553073),(1264,981897982156251301),(1265,5838979091),(1266,507923),(1267,33539064479766),(1268,69825498669088),(1269,123709823770784),(1270,121502545199136),(1271,468429893160902701),(1272,76473376674747751675109460),(1273,69825297129531),(1274,486445941273698372),(1275,140204444541150),(1276,17614360195767043513140630773060124676),(1277,1139529467276443853),(1278,222655533981702),(1279,981897982156210240),(1280,8486511185232728072233),(1281,1144034165945630846),(1282,140200551743650),(1283,9408947493957592137926),(1284,76775201828339497806086180),(1285,563003285440167968),(1286,16912310332),(1287,7121289985944694726676),(1288,468429892825489444),(1289,1144020420103487504),(1290,262470492037476332790708486148),(1291,6571768138067424790125688861827108),(1292,14905446628855839596585),(1293,8781650092566125265071),(1294,68725986992195),(1295,68727664812097),(1296,119688342092277903713206338),(1297,4161232934),(1298,9999482888),(1299,69827377766465),(1300,563003286044188704),(1301,106115355779234),(1302,46731995906065),(1303,9408911438763703066665),(1304,103366442524835),(1305,9408978994413287415970),(1306,97313289150526),(1307,32038895664264827462058000),(1308,140203236507838),(1309,32039854998555396720312336),(1310,68723839320096),(1311,7859209291242790887558),(1312,58830852235300),(1313,140195182403647),(1314,8523702366),(1315,3099395315889445421062),(1316,16711999713),(1317,3288719382),(1318,56628204453895),(1319,108864805675144),(1320,103908211408928),(1321,572024229395554336),(1322,2150190453584585924434242635448324),(1323,122602056712224),(1324,108312969494662),(1325,468396903785209861),(1326,1026940575633997924),(1327,1148555359436914878),(1328,118760544542855),(1329,127002116628567),(1330,76170185763930494244798588),(1331,459414994304696340),(1332,8412688191693260423366),(1333,7969952822025031950483),(1334,69827377872990),(1335,9408947493956048142481),(1336,1148556458747240655),(1337,140204712829133),(1338,9408979015305484730420),(1339,864760955832901718),(1340,807170154911494033511581073447),(1341,7674638256168252850309),(1342,35738154803217),(1343,722988418740655753939327975428),(1344,55531511914501),(1345,140204444541154),(1346,563017030878896181),(1347,959375034069352613),(1348,16711852216),(1349,123709555335328),(1350,139105000005852),(1351,1026929028479910053),(1352,125907236061293),(1353,125908041703600),(1354,1067410293204492356),(1355,77078356160925530475372706),(1356,3557179428),(1357,9334935305786890158132),(1358,68915560935102388437680260),(1359,990912328840544404),(1360,125909249466541),(1361,9335092958717722132648),(1362,129757876101316),(1363,557139516457641665558668968084),(1364,136905171460325),(1365,1139540463198052540),(1366,15839535280),(1367,563003285842878496),(1368,563000535318634528),(1369,136904298971296),(1370,712771),(1371,9224480049372071608498),(1372,56628204609558),(1373,6509740052),(1374,6510313552),(1375,3557031958),(1376,6509994006),(1377,53330676203540),(1378,67),(1379,140202632265903),(1380,9335061429123894853728),(1381,626464460704714011062895452322),(1382,1013431976714305681),(1383,123709823844559),(1384,140203236540623),(1385,69825498636355),(1386,125909249466501),(1387,1148475086497046598),(1388,140202833731774),(1389,5704785973),(1390,8449626707038980866180),(1391,1031443076219551892),(1392,140203706294462),(1393,17114456254),(1394,491573),(1395,81920126361622),(1396,9335083948769956765792),(1397,47834460495904),(1398,69823350931488),(1399,6510272532),(1400,9335174021313602404500),(1401,1024053),(1402,292768063391268881),(1403,8302007727800557535380),(1404,1148541614534819985),(1405,1035953269896061033),(1406,65894242622850078675615876),(1407,9335178527113125241013),(1408,5838979122),(1409,2150098845719558045365482201071620),(1410,130855843733649),(1411,5838733320),(1412,572025878663061569),(1413,140202632142911),(1414,8818611126460476784800),(1415,14831853662),(1416,4362584124),(1417,8389140542),(1418,129756332302505),(1419,1139516820744904864),(1420,1148554259388268664),(1421,22542136016913),(1422,1031448024491663508),(1423,1013428677374501024),(1424,1071986467646464175),(1425,1031443076219043987),(1426,127008962543780),(1427,109407246131222),(1428,140201759989950),(1429,1040450275138724036),(1430,1139531666501050573),(1431,69823350849558),(1432,563003285440045109),(1433,136905708019893),(1434,17114456240),(1435,13892976815),(1436,129756399526064),(1437,1031443076219535558),(1438,129757741613093),(1439,123709823819969),(1440,53330676531260),(1441,9408911464059450671280),(1442,1139536614303375508),(1443,8449559153044570308740),(1444,125907236135081),(1445,906210194384796718875747663942),(1446,9335065929974743187652),(1447,7969952820925654245509),(1448,8744783630414852522182),(1449,51682885287958),(1450,981901280825409620),(1451,846779546632364196),(1452,1031430430090764457),(1453,1040432680737775752),(1454,1076486769275961540),(1455,1148548762367180998),(1456,15053034108739421585474),(1457,140203236311206),(1458,314468809833471633322033012780),(1459,136905708282069),(1460,1139536612759666850),(1461,9371981942711529709673),(1462,9408843893572164190248),(1463,9335119974269716119636),(1464,6308945982),(1465,9335178522162974015650),(1466,563000534513369133),(1467,47834259144711),(1468,123616465476733269268643844),(1469,140204712976574),(1470,69825498636373),(1471,121504558719036),(1472,4362256404),(1473,53332622835729),(1474,1148557008704381135),(1475,140204712763580),(1476,6308946005),(1477,140203705229375),(1478,140200484135007),(1479,572025879535558743),(1480,617050326306177060),(1481,68725987065941),(1482,1342316552),(1483,1031445275242807444),(1484,17114800341),(1485,16712122593),(1486,563003285440184340),(1487,53881573171238),(1488,572010485164728385),(1489,123709823819936),(1490,4685909891720273322016),(1491,53330676514864),(1492,1144044063160664238),(1493,139103322087600),(1494,1013431976446140561),(1495,140204444541112),(1496,8412724196295184293984),(1497,544994935452770340),(1498,35738288988177),(1499,463926291520102436),(1500,6510329941),(1501,55528894308372),(1502,8275485590897981956027835883208736),(1503,4464575992129231691817),(1504,477438192128532521),(1505,454892702778163205),(1506,129756332138641),(1507,139102180974737),(1508,5839044627),(1509,123709958095008),(1510,1139540463466283172),(1511,2990417),(1512,864741711694790676),(1513,1013430876732915857),(1514,4094124070),(1515,5838635016),(1516,499956188252192790),(1517,123709958095061),(1518,3099395315890183536646),(1519,6308945939),(1520,9371972902526926135401),(1521,311992929976338370547801489474),(1522,76771438557433324471173196),(1523,5838782483),(1524,563017029335531597),(1525,477429394961874984),(1526,6308945958),(1527,1134986277444886544),(1528,140203706245310),(1529,55528894382121),(1530,69826371084375),(1531,8302034716959037333646),(1532,69826370846742),(1533,68726725238869),(1534,2576128491667288936085707345477676),(1535,1022438075987951764),(1536,262463237744553761983627837444),(1537,1652857348336697348),(1538,1026913079789002789),(1539,17114456239),(1540,130855843766437),(1541,19948751844240868136501252),(1542,1319590975911280644),(1543,1148557009912447198),(1544,136905774579814),(1545,16980492493),(1546,262474421489161483201370275844),(1547,14905446628855973748768),(1548,495453140527923222),(1549,69825901010991),(1550,139103590686896),(1551,454892702778335252),(1552,71637267356225689452093606),(1553,119687567288493311217205314),(1554,8117540287063663362181),(1555,8117526774614708363397),(1556,136904701386933),(1557,5838979125),(1558,140203706294335),(1559,9335083946572275589282),(1560,1112492474403037348),(1561,56629009915926),(1562,572025878663061566),(1563,68723839246372),(1564,140204443983974),(1565,47831507533831),(1566,50583374045252),(1567,2147647507),(1568,32947139744644019507281964),(1569,3837377684775725506565),(1570,103912372183072),(1571,2150098843603384418182525842767876),(1572,1842020080779714564),(1573,2150175607069896720337864199553028),(1574,108307734503444),(1575,1787965340110962692),(1576,262474118076930293647676858374),(1577,14905541226988472623148),(1578,563017029469773901),(1579,11207688214),(1580,1071986468787191953),(1581,554003234286264358),(1582,14647106643978392584196),(1583,468430992672546863),(1584,68725986828350),(1585,9408875428115539132518),(1586,1148557008704159797),(1587,5132014198089750175848509406445655),(1588,572025878461669447),(1589,572025877991931983),(1590,563017030409134125),(1591,454914145604223053),(1592,4501469469831491633191),(1593,270245118056177705),(1594,22541464928263),(1595,3837314625581896466439),(1596,14462814842529937571886),(1597,69827176546369),(1598,572013782290120726),(1599,35737684967444),(1600,1148557008704020642),(1601,123709555261636),(1602,1139547607807819828),(1603,2576128482901506729126833940480006),(1604,140203236565190),(1605,119688268305299409180672066),(1606,139103590449316),(1607,76473007717346079250292900),(1608,16912310364),(1609,563009333223735334),(1610,8449478080004202184840),(1611,56630687735849),(1612,140204511649982),(1613,110016861721360227189096492),(1614,140203236565158),(1615,1148544913941127187),(1616,139105067114692),(1617,589330793588271916898956222505),(1618,6641575533349660557364),(1619,12027628455864977121286),(1620,6936804533563708219540),(1621,1819512527936544812),(1622,122106119944513272555053088),(1623,68726725189692),(1624,1135026966690889852),(1625,1035947774888738918),(1626,1013416031178530978),(1627,9408906956610593087650),(1628,981897982156111924),(1629,9408965512753543741602),(1630,17114579119),(1631,9408979010358152175778),(1632,30830818516475327010717700),(1633,563009333223759925),(1634,37782953708079374922121269),(1635,136904298635433),(1636,101167217795220),(1638,1040457421158785193),(1639,102266461036706),(1640,1139534415078768662),(1641,869299194304995488),(1642,9408965512754080833670),(1643,9408979014205906002082),(1644,1148540514217754688),(1645,17114800353),(1646,77078356178938829271842978),(1647,477429394961661972),(1648,69521536635566228720066729),(1649,13221158997),(1650,9408979013654740901988),(1651,1139548706112372898),(1652,1842018981268070406),(1653,16711999701),(1654,1648378493358686271),(1655,140204444131497),(1656,626465669925708549720408129684),(1657,7121298999747663904928),(1658,1139531664957227170),(1659,1143993478645817377),(1660,172884213794315999365151217887529065201710),(1661,14831755346),(1662,4686022481709682016260),(1663,626465670110148971608518500514),(1665,15369609380),(1666,139103724937380),(1667,1139541010806202530),(1668,8412526037911579992116),(1669,936862535100989575),(1670,69823350874134),(1671,7969876220142590550098),(1672,1139536614974202025),(1673,135805055565988),(1674,11207589910),(1675,38085074315869460290175015),(1676,311992928795602618697516417046),(1677,12684271669),(1678,15839371440),(1679,69824827367477),(1680,114362363207689),(1681,311998672742776795077575876647),(1682,89162190343223924555874370),(1683,101166882300067),(1684,1548341),(1685,7674777876553801015432),(1686,53332153114677),(1687,262463238002884740209226858500),(1688,9224358429639392583858),(1689,270245116042616837),(1690,869291495843684413),(1691,238718270792957957),(1692,2751627281),(1693,9187491906457975308308),(1694,127007485919366),(1695,51682885386247),(1696,1040451374381596805),(1697,17114456257),(1698,53329065574417),(1699,53329065590801),(1700,55531041890345),(1701,9335083948771299147872),(1702,47834460495913),(1703,8486312973522205835305),(1704,10804707336),(1705,9335174021312259981364),(1706,139103322153153),(1707,564564738657337358550276563076),(1708,1076474122878681250),(1709,69825498456124),(1710,131398552559657),(1711,136904298971329),(1712,8486511172590022500448),(1713,9371981909726180876393),(1714,8707300102536660746272),(1715,1062953422418575425),(1716,1139536614571810985),(1717,4464548965584940474433),(1718,1035953269560516713),(1719,124809201172684),(1720,139103456428220),(1721,33551602663466231138934790),(1722,47830903455763),(1723,1121523315036127316),(1724,116004785676310),(1725,9335047913926496157736),(1726,9408979015305954599074),(1727,8117540287062857785477),(1728,8449626720235536687237),(1729,51683154124822),(1730,14942254549158953484309),(1731,105564390883361),(1732,9335065932723455115348),(1733,127008962683044),(1734,9335169515514951745656),(1735,860289795288826018),(1736,1076430136238858262),(1737,69825095983126),(1738,136904701386921),(1739,851282595832701090),(1740,1819512527936528430),(1741,69822545518633),(1742,127002116546625),(1743,1139537711398051893),(1744,69820151979125755559075862),(1745,7674566190327542120583),(1746,454899300049502249),(1748,1139531116745236676),(1749,5838905376),(1750,6510272565),(1751,56628405936150),(1752,56630687875113),(1754,76775571258671361665515536),(1757,869299194305093801),(1758,105009669398550)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753631,get4 s2753631 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753631 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32ca631c4cd18c5 0x32f424e89bb0602 0x1c343a28c63197e 0x32fa180ca730bda) (w 0x297424e8c638996 0x332e3a18ce515c6 0x29060a38a411165 0x33961298da50e69)) (q (w 0x3aa17bc2f70ecd 0x8f40144d018232 0x305a6d3c1c91b4b 0x123c26e4c179b32) (w 0x2160428c169b67 0x1c7437988570e69 0x2cc291872090af 0x2d4c41b804905e6))) (q (q (w 0x23a408c8b7101ce 0x215c2598bdf01b2 0x47439b48578e3e 0x32fa6dbcdad05ee) (w 0x29cc41786f719b2 0x336465e85149b73 0x29cc2f68db9093a 0xbdc131811d0dee)) (q (w 0xc208ecdb704c6 0x3641ee40318106 0xed426d84b3148a 0x215c08c84b315a6) (w 0xf2c3d942f7823a 0x1c142ea88cb03d6 0xf765d887b10e4e 0x11ec56483d301dd)))) (q (q (q (w 0x17e413186df036e 0x2ec439385d5013a 0x1d641ee87bd0f62 0x49c69540ef85ee) (w 0x1b94564824f082a 0x2ac02d80650f12 0x2fe228ac0e701d6 0x1a6c2d182e50af2)) (q (w 0x1b941228571082a 0x36428a81150c62 0x1c9c077874105b6 0xf743de87b11762) (w 0x2d02077c2f70eb2 0x2b8c160824585ca 0xd0c43142f79af6 0x182c2ae82b10a0a))) (q (q (w 0x13d452082f7100e 0x33942f687bf0a7e 0x301c66e42f781de 0x318a1eec5ed15c6) (w 0x29cc1ee86af1af6 0x145637987350e36 0x1b044ec869d0b01 0x32e42bc8bf08c63)) (q (w 0xc0c3a28ae313b2 0x1d3c37a8a7314ea 0x1a7436485048607 0x13d40ba817313b2) (w 0xb941758b7b0602 0xac45a08545156a 0x141640388210aba 0x36449c89fd1585))))) (q (q (q (q (w 0xb7c08f81f9182e 0xc0c28287dd0e32 0xc02181c515156a 0x17b425589a9118e) (w 0x305a282c47b11b2 0x1bc417583f90d1e 0xd742278401051e 0x5cc4ec89b50af2)) (q (w 0xf4c08f87dd156a 0x21a200c4ad0956 0x12ac20087d30182 0x47c1ff84d909ba) (w 0x127425285051406 0xc0e28a830308f6 0xc0a200c4f50ef1 0x29f217bc0ef05ee))) (q (q (w 0x2e9451d8851058a 0x3bc32482f68607 0xc54110873a85ef 0x1dd43e085058582) (w 0x332c07782f70e52 0xbdc092870914e6 0x8b451d451581de 0x2e9416089e9062a)) (q (w 0x1dd43e084db076a 0x1b2625981250e52 0x136c1da89e90605 0xb7c0fc84b313e6) (w 0x4943ba87090f82 0x12cc4f686c90e86 0xbdc09285150f92 0xf2c3df42f781de)))) (q (q (q (w 0x2ec439385d503d6 0x7ae07782f70f62 0x184c4ba85ef0f6d 0xac410f85870c16) (w 0x68c18783130f66 0x1b7c3a082df05da 0x1ec45d887270e0a 0xbdc0f587bd01de)) (q (w 0x1ecc10f86128607 0x2b2417681a30626 0x3bc5d887270606 0x45c17b81eb0f7a) (w 0xfdc2ce40ef81de 0x15e408c84db03d7 0x15a454685df0c2e 0xa217bc11d0966))) (q (q (w 0xbda014c09503e6 0x3bc08e84b3161e 0xc541fb8954823b 0x15e409281f389b6) (w 0xd4416a42f78c2e 0x112216aca8d0b82 0x36d2181c9cd04f2 0x163418a821f045a)) (q (w 0xb7c08f830306b2 0x17e4414874f0e32 0x1704413856909fa 0x21341588a8d0bde) (w 0x177c2b482f68797 0x12cc42682b1151a 0x359217bc2d50796 0x15a46b343cb8562)))))) (q (q (q (q (q (w 0x141228ac2f708f6 0x1cd43ee878b023e 0x2e842b48515107a 0x2d0a282c2f708f6) (w 0xc54187821f05ca 0x15a43a78cb90b12 0x2e2c0f945158562 0xebc45a858b061e)) (q (w 0x7ce15885691406 0x16342c487191169 0x87c47585a28d93 0x14540f986c9062a) (w 0x129424e847b0ad2 0x7ce17b85050562 0x7542c681eb09b9 0x280c3a7844102c6))) (q (q (w 0x20f42df85c30e32 0x47c0f989a51186 0x129424e847b0ad2 0x11ec5d0850505ee) (w 0x476077811d05ee 0x3bc2ea8ae90539 0x1c141ee41eb823a 0x2a8c5008ae283e7)) (q (w 0x20f456481f30e82 0x1c9c0778569104e 0x8f40ea41f3823a 0xa7616a80ee847b) (w 0xd642c68ca312d1 0xa743a088b50606 0x15a454685c10bde 0x1d64393870501de)))) (q (q (q (w 0xa76158811d03d6 0x1ed43b888b10e75 0x1c9c3a081170562 0x101c6d342d58eb2) (w 0xc54089811b0dca 0x22d42c68ca30112 0xa742528ac905aa 0x1c1407785690562)) (q (w 0x1ef40f587590e4e 0x169a14ec11d03e6 0xc5410f8ca307d6 0x369c5e381d485ab) (w 0x46c37284070106 0x15a416082d50226 0x101c6d242d58e0a 0xc4c089811b0dca))) (q (q (w 0x1634651808905da 0x1d04220816303aa 0x170c2528ac905aa 0x2694461884d0b7e) (w 0x1d640f987bd053a 0x474382872703d6 0x323a077c0ef0ad2 0x2c1ac80150682)) (q (w 0x46e252849d0022 0x1bd208ec96f0c15 0x5cc60c41eb9462 0xa7626780ee83e7) (w 0x2cc076801b0201 0x4060318c488037 0x2bba16aca450fb9 0x36422942f78156))))) (q (q (q (q (w 0xf7667686168607 0x114422980471309 0xd74227894487d7 0x172c1388b96880f) (w 0x1106089832c84e3 0xf2a227c0db18b9 0x17b441389a508f6 0x1b543a343cb8ad2)) (q (w 0x120450a45058ebe 0x13641da845707aa 0xfe46d9448189b6 0x18fc03384811846) (w 0x7405688f10c5e 0x2ac4a485050a2b 0x2b140c580e701d6 0xa746d6811901b2))) (q (q (w 0x141408f8daa8a0b 0xc045d987c08b83 0x194464083cb02a2 0x153438781c10e8e) (w 0xa740c5851513fa 0x252456280eb003a 0x170406c8ac301d6 0x54628281250a0a)) (q (w 0x14520e0c2d50901 0x740e084b30fba 0x36407380eb1292 0x544562829d0316) (w 0x706344865682a3 0xe220a8c11902a1 0xe5c444429d86a2 0xe5e05a8a668603)))) (q (q (q (w 0x2b2c2c483e9115d 0x209c4d2811b0b72 0x17b40ae8d11117e 0x2d4c28f84568237) (w 0x1d7429f875a8797 0x120620a8a6e87d3 0x1934315877d0c69 0x95412b80d702a6)) (q (w 0x39c4be826b03fa 0x2d418a830f04ce 0x34cc07642578582 0xb0405a82570a0b) (w 0x1ec4459874084af 0x14563da87b30e4e 0x2f6c2558d7919a1 0x1d722e0c0d90942))) (q (q (w 0x12ac095871d0cea 0x3bc2508ba317b6 0x5442e085148b87 0x10ec2e5451595f6) (w 0x180c2c58b5d0ba6 0x104422c8aad0b4a 0x33c4158826f11a6 0xb7c089829f13a6)) (q (w 0x3bc25084591746 0x17542e183050a2a 0x1704382426f89f6 0x12844b1815104de) (w 0x4ac38e426f81de 0x11642508b2c8877 0x14564fe8d9889f7 0x170e1c780510709))))))) (q (q (q (q (q (q (w 0x283a2e9c70509ad 0x2d41ff85a70c0a 0x319c56485d30e82 0x54413787590496) (w 0x27fa301cd550ba7 0x104422c8967159e 0x174c30184a109f6 0x2b240d487768ba7)) (q (w 0x1ec418287bd0d1a 0x31f43eb41a982a2 0x6a4301c0d905da 0x174e2e9826f0b82) (w 0x185e06b836308ad 0x30ba12bc11704ad 0x14b231fc8bf0942 0x352a143c977050e))) (q (q (w 0x15a41258b151672 0x95a296c1510eb2 0x95e29684fd0316 0x54412b811b0e81) (w 0x46c30187bc8237 0x115a08dc1510a5a 0x3643eb89770c2a 0x174c31f811a84af)) (q (w 0x130c659411b84de 0x11645ed84fb159e 0x46c0a887b30942 0xa2c12889088237) (w 0x24ea137c2e51032 0x60443742498492 0x2ac02d877303a2 0x1b9408a87fb01d6)))) (q (q (q (w 0xa4406c826f0492 0x1d6407781b705b6 0x5460a887050236 0x9be042893913f9) (w 0x542296c1171702 0x33f2077c0ef0352 0x3643fd87ff0166 0x3bc17689e3022e)) (q (w 0xd2077c5c102a2 0x74416f403583d2 0x8440da415183a6 0x23fc0ea85390ff2) (w 0x16f412f825d0676 0x46c27c88348353 0x98c0db40ef81de 0x14e609280ea8237))) (q (q (w 0x28322e0c2ed0e69 0x3244d845d38562 0x153c2a185268c07 0x228c21946578aa2) (w 0x5be0b78c468d13 0x1a36261849909d1 0x1eec3ce87530f8d 0x1b564ea828c8d93)) (q (w 0x1b7e29a89470a65 0x26fc384c2d31455 0x20b2387c98d133a 0x3bc3ab473b8936) (w 0xfc07647738eaa 0x1dde04e873e8eeb 0x27435c477d8e7a 0x3c381878981de))))) (q (q (q (q (w 0x18623dfc0130012 0x15143d147c198b6 0x2d523fcc7250f56 0x32e23ffc12f013a) (w 0x740734807881e 0xd8c4a9401d81d6 0x534283482982f6 0x8ce1138232829b)) (q (w 0x3272416c12d012d 0x31ca41acc8900b2 0x26ac4a64857859a 0x292c189486382ca) (w 0x9640208c009147 0xa2c147801d01d6 0x1d5a020c9e51146 0x15e45c748b38142))) (q (q (w 0x234e090895e918f 0x23ae05a82cf04d5 0x1e4247fc0b51701 0x32a2484c09d01de) (w 0x1c9249dc291121a 0x251e39f89458006 0x253639f80ef0ef9 0x19624a9c24b1a4d)) (q (w 0xd9419b8683173e 0x1c2c0ee819a866f 0x96432c43658286 0x160434c86c1051a) (w 0x12ea19bc0a1066e 0xbb45fc470b9056 0x257e23d86009057 0x22724b1c5ed1349)))) (q (q (q (w 0x266209ec13d026e 0x243c2194969893e 0x1bd416d81ea92df 0x267653c85269333) (w 0x7aa4d8c297132d 0x74e0e981cb05c6 0xeba0f5c49909d5 0x18da4dfc49f0932)) (q (w 0x9224e6c0b10176 0x16445af49d385fe 0x160c2df85f30bea 0x16ac22a45919352) (w 0x72417e82e28beb 0x105c39742e38556 0x1cbe655831285fb 0xc424f6c0af0c5d))) (q (q (w 0x368a188c4f518be 0x34945ef49f380d2 0x12243f240018002 0x280622e879e93ff) (w 0x2102507cc2309b1 0x28063f1874f1402 0x2a1c22385bb0bb5 0x11740f6827304f2)) (q (w 0x177c50f41ed8fc6 0x28c61ae8db084e7 0x278406083ff1811 0xe3c20a86f08183) (w 0x2ea24f0c05b00ca 0x29060e481e503e2 0x16ec2e78447150e 0x1d3c22e827712b6)))))) (q (q (q (q (q (w 0x21142ed4a758f3e 0x1d3c3f180d9127a 0x7b453a845d0f5e 0x1e7c3f1874f1402) (w 0x2edc3e441ed8232 0x30442238adf0686 0x9dc5b387350b76 0x1ef422e8997027e)) (q (w 0x1f8c3a78a0103da 0x4ac54541ed8f3e 0x24f601c8d7e8bb7 0x280656f8351168d) (w 0x29d6129813f1531 0x2dac33541ed83da 0xc5253cc7c90fa6 0x36ea551c1e303ba))) (q (q (w 0x2ad60ab87191032 0x291a565c7191031 0x29e45d98ad3877a 0x16c4a48b5b0fa6) (w 0x4fc07380eb015a 0x7b43d787c901b2 0x8d456582910882 0x55c55a8719121a)) (q (w 0x10a4535444182ba 0xa3469188b6956b 0x36418287dd1856 0x4fc07787e504a6) (w 0x1ebc3cf84410e9e 0xaec0b7444183da 0x215c05780b91597 0x94c1468849116e)))) (q (q (q (w 0x1e2c3ee874f15d3 0x36407787e5027e 0x3f43004afb8e6a 0x27840758bd701f6) (w 0x36407787e508b2 0xdb4034838893c3 0x49c40c88de961f 0x1bc450984910c02)) (q (w 0x15744f087bd1a8e 0x58c27c83510a1e 0x1f9438c8d6317c2 0x2bec39a80d901de) (w 0x1804158898e91bf 0x263e5098aa50aba 0x1f4c1f881731721 0x284c20a8127131e))) (q (q (w 0x11643de8d470de2 0x31c5cb8a6b08f6 0x36407787e50852 0x16021f8c3510f5e) (w 0x306452580631806 0xd7c5f3819b033a 0x160606c8db102e6 0x1ef24c7c415161d)) (q (w 0x263c37889e11a8e 0x16043e98aa50aba 0xd441f886cb007a 0x4fc3c5816302ca) (w 0x320a1f8c7af01b2 0x351c3de89e188b2 0x292e1b6898f0de2 0x11544c2c3db1309))))) (q (q (q (q (w 0x157c2318b0f88a6 0x142428680c10b5e 0x5a45258343069a 0x4fc3ee8007007a) (w 0x2cb628c87c90e6a 0x157c23180dd161d 0x143406085b10b5e 0xd0c543834d0a12)) (q (w 0x3402060c519027e 0x1054093809900b6 0x11643de8d470de2 0x584365842914d6) (w 0x49c04c416183ca 0x1bc450984150133 0x1ef422c899483cb 0x5a401681e51a8e))) (q (q (w 0x1f7459680c102c2 0x1f2406c80ef0fca 0x2bec46f83f10066 0x16020b0c7350f5e) (w 0x1f240b087d302ea 0x1cd409f878b07e2 0x5863d788df15f6 0x2b7c1a185090f91)) (q (w 0x5d620c85af088e 0x7b43cf844102c1 0x7964fe808482c3 0x5843b3812504dd) (w 0x1f22137c7dd0f16 0x1f4c64183510182 0x4fc3c587dd0b02 0x62c06c80ef0fca)))) (q (q (q (w 0x115463b835d08b2 0x9bc3de845902ea 0x1ebc09f80d90156 0x1d9c5c0879f03da) (w 0x3063d780d902c2 0x21645cb82b112bd 0x15743658429018e 0x5941a88aa51496)) (q (w 0x1f940608d6317c2 0x175414f80d901de 0x1ebc0c58afb02c2 0x2d82060c79f03da) (w 0x57450441758cc6 0x22dc2fe874f0b52 0x2ddc4c2426f827e 0x16ac23385f508a6))) (q (q (w 0x13fc30085fd0776 0x17f42d4850a87e3 0x252408b80ea8883 0xa3432c86530d8e) (w 0x36414582eb05ce 0x15841f8844088cf 0x14fc06c8467058e 0x110608c88a287e3)) (q (w 0x1f942d682c90bf9 0x1d9c3d7879f01de 0x1f92285c1ed02c2 0x1102286c7670592) (w 0x11943318be305d6 0x157c28685ff16c2 0x11541ed850b0ac2 0x16b42d982591006)))))))) (q (q (q (q (q (q (q (w 0x3643c587dd07e2 0x30dc3a7815d0f92 0x3bc3f281610ece 0x4fc0f687af0f3e) (w 0x291a1f8c0c10e6a 0x96c28585090abe 0x1d3c0ae87c90b62 0x46407589491586)) (q (w 0x4fc61b80c10e6a 0x3bc3f283f101b2 0x5843b387af0f3e 0x4390444183da) (w 0x64308bb31422 0x157c233840110a1 0xb9c17580010ac2 0x2524220828b051a))) (q (q (w 0x46455780eb003a 0x1f2406c878b0fba 0x1d9c61b874f02ba 0x1e7c07787e502c2) (w 0x1cd409f81ed0f5e 0x1682000c3f10182 0xd0c4ca8b5d0356 0x119c208851914f2)) (q (w 0x1f243ee855d0ac2 0x1d9c61b874f02ba 0x1ebc07787e502c2 0x30439a813f03da) (w 0x1e7c00087bd08b2 0x2ecc16384668803 0x1f243ee840104de 0x1d9c61b874f02ba)))) (q (q (q (w 0x1e7c07787e502c2 0x1cd409f81ed0f5e 0x320a137c3f10182 0x142422a834306ba) (w 0x116413785b10b66 0x1f241f880010f7a 0x1cd461b874f02ba 0x1f9409f80d90182)) (q (w 0x1d9c3d7879f01de 0x111a000c1ed02c2 0x17411840c18852 0x196431b866701ae) (w 0xc5418781fd0cc2 0x13641eb83fa80bb 0x3464145416189ba 0x10cc1a1882483db))) (q (q (w 0x31c222426f886a 0xb2457643f18852 0x122429484dc8803 0x11062b98d1c886b) (w 0x20021abc35715ed 0x119e27584f1081e 0x752285c9330e9d 0x2e643be450d8432)) (q (w 0x1ddc3a645298e9a 0x354c19c87408b03 0x1d140b985290e9e 0x1c6c2c0873d19d6) (w 0x2a2414c873f0e9a 0x2f6a19cc5810e7a 0x2d9c2dd89fb1002 0x207439e874d0942))))) (q (q (q (q (w 0x1cda329c5d50b02 0x1d3c2ee82970c92 0x1cfc2ea881d0a52 0x194c3a085810672) (w 0x14a600380ca8673 0x119a2c0c403100d 0xe14534812b078e 0x117c2088db106ba)) (q (w 0xd3c46d44678e36 0x4ac55988010ca7 0x1cfa333cb9b0b72 0x20046af446788ce) (w 0x175c2dd84671076 0x1d144d8845f0cce 0x16940fa850c88cf 0x69a0fac2ab0b4e))) (q (q (w 0xce20d3c5cd134e 0x1cf439f874b12f6 0x1434216881c8a1b 0x353a286c74b1266) (w 0x12cc14b871b1066 0x1cfc3a5850d0e9e 0x199c2ee874a8ccf 0x1cfc2598b928ccf)) (q (w 0x12cc1e54777903a 0x200e08c894e9003 0x14343a787770ccd 0x1cf2286c74b0672) (w 0x173c39f8b6712f6 0xce4286874108ce 0x25ec3a644678e96 0x268c228450d813a)))) (q (q (q (w 0x143439f466794da 0x1dde2058a928a1b 0x201e11d89c3108d 0x3aa412c56b1549) (w 0xdc22448478246 0x15b4476816708f6 0x2a94289874d0aba 0x13e428c84fd1536)) (q (w 0x57e0af889c90c3 0x104436c85590e81 0x156623d83f7082a 0x2a9246dc1251415) (w 0x1a6452648df8ada 0xce44a6874a8d33 0x9445c495f8bf2 0x49c04080289173))) (q (q (w 0x105458240298472 0x8e61ee861a8103 0xf76277855909d5 0x13ae035836b0539) (w 0x1cda30dc24f18b1 0x26162ea8467144e 0x14a24d1c49f1971 0x76c1894529801a)) (q (w 0x49417680411ab6 0x1ea40ed8040934f 0x8644574a099682 0x284e2f6862316e6) (w 0x27b24d1c4991345 0x79c6c749ed8172 0x7c42441e78556 0x20b24a8c9510172)))))) (q (q (q (q (q (w 0x2d439f4a4b8486 0x17a41048760949b 0x12dc5fa87e90472 0x841a442398bc2) (w 0x1e1c07787688bd3 0x10ae215889e8ec3 0x341244fc2c90ea9 0x1c92535c715026e)) (q (w 0x143a53cc723013a 0x1fbc399435986b2 0x2743d547ef8e46 0x14a42234a938f36) (w 0x127c3574a9b884e 0xd4446f4aed8932 0x7f41db885091bf 0x246c18a830f0c02))) (q (q (w 0x7043634af79562 0xb1402041c186ce 0x45c17686c7861e 0x3bc3cb85f90ec2) (w 0xcaa57dc0d9013a 0x2f2c11d84ab1b7a 0x1bfc16d80d905be 0x355a582c0ef013a)) (q (w 0x2da46a0885b06d2 0x126c2018b2d9a7a 0x2c5c58284a31b12 0x2740db82db0dfe) (w 0x181a582c12b01de 0x187c6c484c116de 0x1e7c2f685d1170a 0x27c4582875515f6)))) (q (q (q (w 0x6de077809d036e 0x220609582db1101 0x23c24f8c0b51729 0x22a257dc9d71876) (w 0x225c2fe81ff077e 0x17842ff84650bc2 0x7fe4e387e907c2 0xb94187811310f9)) (q (w 0x104422c82c90dee 0x1e2438a8c610e0a 0x2400982e50e06 0x2c4a3c4c6f7001e) (w 0x1b3243ec6f705ca 0x1bfc43e8715013a 0x3c00480130f12 0x26a410785308f13))) (q (q (w 0x37c187420f93a2 0x2c1606c828e90fb 0xadc16383a9040a 0xbb439c874703fe) (w 0x1cfc2f0883f07c2 0x17f20ffc94d0e9a 0xade163830d03ba 0xc363f4820914d9)) (q (w 0x2ce624c849f0edd 0xfd40298215030d 0x128456440538a6e 0x1cee260873a842b) (w 0x1022088c1290221 0x3244314409893e 0x20ee22c883a90c7 0x2cea436c29710d9))))) (q (q (q (q (w 0x22fc2ba4ac988ba 0x7d60f381f48aeb 0xea20e0c0490381 0xb040e343a98a9e) (w 0xd962a08364838f 0x6a2451c2eb1145 0x1be457b41a98276 0x1f4429f87c695ef)) (q (w 0x2d0e255895c9677 0x299a5afc41113a1 0x94c14688490322 0x64606c80a1017a) (w 0x21cc05585d30501 0x36743f245d3813a 0x32242188c8b0eca 0x2744a0835d06c2))) (q (q (w 0x31241488ac50836 0x2ac05d8ce904fe 0x62c2a386a50d6a 0x174c562851909fa) (w 0x13e456a8aa10352 0x57466683430142 0x6a6666834310e6 0x1d3a1b0c4b90cbd)) (q (w 0x12dc1b041918322 0x1d1c2f08b8918aa 0xd86562809d0e9a 0x16441ae84ab11cd) (w 0x14644d781911912 0x2f453341918352 0x1ac40d4819106c2 0x28427e818b0a8e)))) (q (q (q (w 0x1be445c41918a32 0x2a920d4c4310866 0x14641f58bfb0aba 0x6a21b0c41b18d6) (w 0x151e20d84b7092a 0xfac1b08483126d 0x315429d8c6b0a8e 0x146427e841b0bc2)) (q (w 0x1ccc6a6874c86c3 0xd860c8809d06c2 0x10442c284c7010d 0x14ee1a78824810f) (w 0x61c0798129021d 0xe2402786c500e6 0x104459384c30a6e 0x21c29d8cb101b2))) (q (q (w 0x6441b084f915aa 0x14bc49840f3813a 0x33ea087c36d067a 0x3544276452f8836) (w 0x43c1c4805b0a5e 0x161c0ea825d0bee 0x36438a841101e6 0x21c29d8cb10986)) (q (w 0xd8427c8aa115aa 0x3ce671809d0322 0x14642a382d507d5 0x31ac2f08c550c22) (w 0x78c11c410f8836 0x43c1cd869517f6 0x13f420d80f318d6 0x219411440f38a32))))))) (q (q (q (q (q (q (w 0xe54241869517f6 0xcf4644410f8836 0x280c00a80110016 0x3cc4d78191010e) (w 0x17cc35140878a76 0x2744bd87e48323 0x16b45bb8ce88453 0x124c5f486ad0866)) (q (w 0x25041ed8be5097a 0x1e2c20d84cf1712 0x64406c809d0fca 0x21e079808708c6) (w 0x2743ec80b719bd 0x21c3e8854301e7 0x21e4bd809d0142 0x43a16ac2c714f9))) (q (q (w 0x2842418bfb13b6 0xd862648590821f 0xe6e3e385450e65 0x274225ec88311c9) (w 0x25ec079452f879a 0x25ec1cd40f38316 0x21c04e80a101e6 0x14c41068534810f)) (q (w 0xfd2079c5d10b7e 0x150c39145478806 0x11942ff45918f2a 0x2743c944658bc6) (w 0x141a34ac7a30ba7 0x21c3ab41d983b2 0x144a351c7630eaa 0xa944f3435586aa)))) (q (q (q (w 0x1ab606c8b0e854b 0x247a35ac51f1981 0x273465648258a3e 0x3a2432cc3b0ff6) (w 0x1e52441c0630176 0x31a245cc09d01de 0x3f444b48e787b6 0xf5c53640fd81f6)) (q (w 0xa4412443d987b2 0x1ccc07787228493 0x7ae26181ea9263 0x1d9249bc0d90f59) (w 0xa543a6829711fe 0x1ccc4cb87ad01b2 0x276e24f8cb0939b 0xf1e1c283c714d1))) (q (q (w 0xbb44f3c1731609 0x20cc3f287d10f5a 0x2c3e4e6845f1266 0x94c19c82930e1d) (w 0x1d9438a828d102e 0x27340b984cf161e 0x29243e849cd926e 0x5cc3f949cd939a)) (q (w 0xaa44f247f38a86 0x18d43158259013e 0x8c0f08a7f0c9a 0x8e27a866b13ea) (w 0x2d43628ad50e99 0x12642e28cb106d6 0x2c741ab8b2315be 0x21c3ce84590156))))) (q (q (q (q (w 0x27e3d689cd0fc2 0xaa621384991029 0x1f8404387530f39 0x16c5eb4357939a) (w 0x27e3d6809f06ae 0x115c30a8ad70fc9 0x27c59d87d712ee 0x1f8406c851906ba)) (q (w 0xe3204fc7ad139a 0x44c1abc0eb00b6 0x36424c84c309d2 0x1f84043879d08b2) (w 0x26f21c6c411139a 0x13bc08980eb00b6 0x21c3ce845901b2 0x13a620889cd0fc2))) (q (q (w 0xd3425e83f31961 0x10441c684e9070a 0x1f84043879d08b2 0x3dc1c2438d939a) (w 0x27c1c683510552 0x1f84043879d08b2 0x6ca04fc7ad139a 0xa440ae8b59047e)) (q (w 0x13a609186ee871b 0x18ae02d807101d6 0x12cc326c523106d 0x7240ac0d904ae) (w 0x19b43c3862f0232 0x31c256bc30505ea 0x108c33684550bd6 0x3641428ad705ea)))) (q (q (q (w 0x1d32142c30502f2 0xab4255880512ba 0x1f9417f80d90e2a 0x17ae06c82ad0966) (w 0x2b5a142c4ad0509 0x20a406c828517be 0x19aa142c81502f2 0x1f1c27a85070ace)) (q (w 0x16c35d81b102ba 0x46457780eb13fa 0x8fc45b874d0522 0xa1415081bf0546) (w 0x36438a878702da 0x2b5a142c7331052 0xa345f384b304b2 0xa1460c820917da))) (q (q (w 0x1ccc2f5882901b2 0xa860928a08850b 0x1982162c2c50ec9 0x1f64162856793fa) (w 0x1d9417382eb0f0e 0x5f43498c70858b 0x96c22a8193095a 0x19542118be717be)) (q (w 0x198432e86630c6e 0xb1418a82e705d6 0x269c00e80eb1292 0x1e1c06c82a101ce) (w 0x5f63b281250fb2 0x29f40c9c0ad1815 0xb1418a817d044e 0x39c075801d1292)))))) (q (q (q (q (q (w 0x1f643b281250542 0x1f820bec0d90f0e 0x343a150c9cd010e 0x8424388f11846) (w 0x10cc06980d700b6 0x21cc1a180e701da 0x118420d87870fb2 0x34e15087bb085a)) (q (w 0x11c1ea847d1429 0xed426d87eb09b2 0x106c3c387d908a2 0x11e05d82a10f76) (w 0x31245bc864101d5 0x12c42568bbd0836 0x34c05d80b1008e 0x1eec20d87870fb2))) (q (q (w 0xa843dd81190542 0x250428f81c0808f 0x28406d8be713c6 0x69c1728b7081a7) (w 0x35e4fb85830956 0x188a06dc583034d 0x1eea0d3c5f30996 0x23a150c2a11246)) (q (w 0x298c3f2408f8486 0xdec3d687bb1912 0x59c0638b2308b2 0x237c6c5806d0d8a) (w 0x1f441cd8351131e 0x1f92162c7330a86 0x97c55b85d111d2 0x28fc54f86c508ea)))) (q (q (q (w 0xd4427c871515aa 0x1d321dac42706ba 0x1eb465883b51b5a 0xb14364838906d2) (w 0x10b41a8853b131e 0x150c3e885450736 0x1eb2162c733082a 0x1754162879d008e)) (q (w 0x10440a487ba808f 0xb1639980470dde 0x1ccc02381490ddd 0x11645958cb0808f) (w 0xb1402387bb0552 0xa843ce83510a76 0x1ccc2a187d10736 0x12ac5a940478f5a))) (q (q (w 0xffc2c2805302da 0x298c3dd405390b6 0x3640298cb10552 0x1eb4150879d0a76) (w 0x1d32029cc890fca 0xaa43dd83b51582 0x1e7429d8cb101b2 0xda41b687ad0542)) (q (w 0x27f461f405380a6 0x45c4eb80850c6e 0x3b40308230858b 0x8c624685fa80c3) (w 0x282a1cdc53f13e9 0x106c09284310766 0x1cf439f877d0542 0x30ec4788a0e876b))))) (q (q (q (q (w 0xed409287390e8e 0x106c21980bb0162 0x3b2058c73f0e7a 0x1f7a080c0e70202) (w 0x225a1dac56113de 0x11fc23784d901f2 0x12cc18643d58966 0x1604471820e861b)) (q (w 0x1bd42c181910c4a 0x10c632d885e841f 0x2c621684890161 0x2f74080867f0bd1) (w 0x31ea230cc3b148e 0x11d62bc846f8bc2 0xd745b185370e9e 0x119c39b833908aa))) (q (q (w 0x11f606c816d0baa 0x69c12084411971 0x173437a8ae31396 0xf740898a3c8883) (w 0x1d3c17689a10956 0x1cdc19c845b1266 0xa3a1eec5d508ce 0xbb406c841b104a)) (q (w 0x106c23e828e890f 0x121c3a282ed01b2 0x175423387370142 0x1d3a1eec3dd0e7a) (w 0x8f21eec3dd19b6 0xfbc472423d848e 0xf761ee873e848f 0xf743a089850671)))) (q (q (q (w 0xb444e447d8a16 0x30f2243c5c5168e 0x35c3a7450b8912 0x1d0419c873f1612) (w 0x1754233873707ba 0x15ce2b985a08b03 0x2fea2f5c56d1789 0x195635e839d0aca)) (q (w 0xce423388dd0e6d 0x175440e83dd0e82 0xb94582469388fa 0x147c34984ab0882) (w 0x1c6c05086e90e9e 0x207439f81250162 0x1cdc1ee874108fa 0x247c19c85d508ce))) (q (q (w 0x175440e873f0836 0x12ac4fb40b188fa 0x2c42c087448673 0xf7655187de8163) (w 0x2af20cfcc0d033d 0x15b455644418922 0x11f623d88c488cf 0x12441648af709b9)) (q (w 0x160600e8c148a3f 0x19ee246867b09a9 0xa7620a80710539 0x18d2286c50d0e79) (w 0xddc49e469385d6 0xf344e881670ab2 0x1bd446f8d8b1912 0xbfc5c68c188ab3))))))))) (q (q (q (q (q (q (q (q (w 0x1d140b980d917da 0x1d3c3a1871b0ab2 0x69c65c45598e7e 0x350c37a85d10d3e) (w 0x15e451746bb85fe 0xbfc35d874513b2 0x1c6c28685590e7e 0x2d8c3a245598e9e)) (q (w 0x49449c82c48d77 0x1d1c2ac8737058b 0x156638d87410e72 0x23a433a88e71155) (w 0x1d1c5c7830d0966 0x1cfc259867b0e72 0x1c6c39f83d50bc2 0x297a186c7410ab2))) (q (q (w 0x32e410985f30996 0x1d3c6528ad1030e 0x1c29d84f90a8a 0x1d1446f8d8b02ce) (w 0xc34684871b0a86 0x2c43a5895f0e9a 0x106433343d58a1a 0xf5443084b30b76)) (q (w 0x1d141a884f90e7e 0x1d3418685431a12 0x1d0438d850d12be 0x1cfa186c0b10e96) (w 0x2d4a1eac74114c6 0x364286c3cb102a 0x1cfc25983d50e8a 0x15ac2d043d58e82)))) (q (q (q (w 0xd741af86ba8ab3 0x3645f6845702da 0x1d041ea874f0962 0x62c39c819287ab) (w 0x252400e80e7061a 0x28520c9c0d901d6 0x744a4819307f2 0x1d1c55780eb01ce)) (q (w 0x1d0406c83d50e72 0x2c43a5894d0e9a 0x1d0455e87410232 0x1d2c4a6874d0922) (w 0x147a0c9c7410162 0x64c39f430d823e 0x7de0fb83d08327 0x271c147817303fd))) (q (q (w 0x1cfc4a680d90e9a 0x2c43a5873705da 0x2dc439f41ff8e36 0x1d3c0c9820f0956) (w 0x30b40c9420f83fe 0x1d3c2c1820f07a3 0x36439f420f83fe 0x5cc1e8828f07ab)) (q (w 0x15e41ea8c1887f3 0x1d2c2a1817307f2 0x1d3c10787450162 0x6220ffc71b03fe) (w 0x5640d981bb009e 0xd3436941598482 0x104422c8b5d17b6 0x1cfc043873d1346))))) (q (q (q (q (w 0x64c058874b0b12 0x87c3ed86d8841f 0xf440ff89ad0102 0x83e39b820f0326) (w 0xf464e38bd90fad 0x1cfc4a680d90e9a 0x1d3c17680b10e96 0x83e39b8745041e)) (q (w 0x1cdc176877f0e7d 0xd843a743d5841e 0x1bd40ff820f07aa 0x2cfc39e41ff8326) (w 0x1d2c0ff8193010e 0x268a107c73f0162 0x21c39e84590bb6 0x1d2c107819303fe))) (q (q (w 0x2fb2058c73f0162 0x1e820c9c0d90d86 0x1c2419641ff9772 0x201c60e420f8652) (w 0x183c0f385a286c3 0x13e436f41e78ade 0xc621eac5d10b06 0xfe610f824f126a)) (q (w 0xd822b5c90d0161 0x2fcc3d145db8e06 0x176e12987250bb6 0xcac3818d070c1d) (w 0x199e2ed8d290496 0x53c40280d50e2d 0xf4c05e87a711e6 0x1e8c2ba89a48d77)))) (q (q (q (w 0x126c25187ff0d76 0xb943c7866708f6 0x176c694824b0656 0x128417d8cf48ccf) (w 0x176c125832b0cce 0x16922edc7031a52 0x33cc09782190806 0x5442b785ef0476)) (q (w 0x1284555885d05be 0x233210cc2db0e06 0x16cc34c423b8e06 0x1e9438b843309ea) (w 0x1ffc1e98613016e 0x11ec24d84a31502 0xb6c3d3832b0476 0x2cb43ff423b8f1e))) (q (q (w 0x5443d2849b0946 0x104411d8a2b07f2 0xb6c38187a30ff2 0x175410c8b170e4a) (w 0x8ee5bd87a48433 0x2c2297c4110a5d 0x1044670461396b2 0x138c27081e68ccf)) (q (w 0x160c5c289a9025e 0x17b43818b7b0322 0x126c251812e83cf 0x1a6616d80b089c7) (w 0x22421ddc3bb11f5 0x1c0c48680b1149a 0x131409746bb8562 0x2dc4b746bd8982)))))) (q (q (q (q (q (w 0x1c541c646c3892a 0x31c0bf86c4871b 0x9ec13f87811312 0xe340b6828d04a2) (w 0x57414880ef01b2 0x24ec42c8a64871b 0x1b261488715121a 0x28fc1bd83750181)) (q (w 0x161c03785370d8a 0x21fc3648b5b0302 0xa4438a8b3b0496 0x3ac08a86ee8183) (w 0xdd6437805b00e2 0x8d411f890d16ad 0xa14315813f0362 0xe3404f80c10f76))) (q (q (w 0x3bc38a818b01b2 0x6c607787d10522 0x1f942598cb50f75 0x1fea11ac0ef0e2a) (w 0x274c05586ef022a 0x1c54148890d1276 0x604364423f81de 0x8fc11a42858306)) (q (w 0x8d46de437b97da 0x454377823f0492 0x243449d80ab01ce 0x8d6077871501b2) (w 0x74406c829106e9 0x7460778285046a 0x64c5f68b430fc9 0x1f4438a80c11832)))) (q (q (q (w 0x84c07780d902da 0xdec1c681d10362 0x3060e881b102da 0x20620d8c0c714c9) (w 0x1bbc03f8413133e 0x1fec5eb811500b6 0x1eb438a8aef0f76 0x20620e8c0ab0362)) (q (w 0x7460e88715122a 0xb9411acb010f59 0x202a0e8c1d104a2 0x103404c423f88b2) (w 0x1c54121807b00da 0x1c54192407b84ba 0x41415380f08133 0x464036803b00ea))) (q (q (w 0x118c478864706a6 0x9b457784a9015a 0x1e1c23d80990562 0x37411a801904ba) (w 0x1eec6a386ef04a2 0x112201dc7ad01b2 0x1bbc03d803b06a6 0x36411f87bb1a8e)) (q (w 0x172412f86c50f5a 0x34452a403b8362 0xf0c07b84a880db 0x1eb448f835d070e) (w 0x1d620c84730872 0x142428383bd08c1 0x16bc27a864080f7 0x46405680eb00f6))))) (q (q (q (q (w 0x1eb43dd80d915de 0x1f1c03a844708b2 0x64301802d0072 0x9fc09f8787085a) (w 0xa3200cc1b10076 0x5cc58282f504b2 0x36422986410966 0x19cc226803980c6)) (q (w 0x39c03ac9fd17da 0x5cc4148db101d6 0x46406c80530fa2 0x88c22c87bb0f5a) (w 0x26604d87330f0e 0xc1400c86c5153a 0xec13e898903f2 0x6c4399804703a2))) (q (q (w 0x45404786ee8033 0x1b12047c7150226 0x7e418286030132 0x74401d827d1312) (w 0x3aa04cc1b10e66 0x1dac019808f126e 0x2624169827f0132 0x1ccc0e8803b04fa)) (q (w 0x19cc01c40338362 0x36407380ad13fa 0x112408c84190f5a 0x17c5538a870f76) (w 0x9fc3c383050066 0x9f44c481f9122a 0x6c439981d10076 0x2b403a40198032)))) (q (q (q (w 0x306407580e70412 0x1e1c0b98db1160a 0xce3dd811901b2 0x16bc146818f00f5) (w 0x2a7432082510073 0x39c03180ab015a 0x1f4402987c701d6 0x1e1c3dd81190066)) (q (w 0xee06c80470e66 0x1fc4f980351059 0x1bbc0968413070e 0x292a01ac05b00ca) (w 0x1fc209806904ba 0x45405586ef153a 0xdb401a80eb17ae 0x116404f87d100a6))) (q (q (w 0xec06c87330e2a 0x64003803d0f5a 0x10c200cc42d060a 0xe441a44035804a) (w 0x18e41d185090cfe 0x2f7c22b818f0b5e 0x3645f6867508a6 0x2a8201dc06300be)) (q (w 0x27c019403d89f2 0x276a019c7ad1052 0x11645458bd303d6 0x104c25584ee80eb) (w 0x3ac03286ef0076 0x10b422c80530f8e 0x36402387330f0e 0x11c01987d10f5a))))))) (q (q (q (q (q (q (w 0x1bba01dc3050e66 0xee01d811500ea 0x2b432085b30071 0x1f1c07580e700c6) (w 0xec3dd811900a6 0x1eb401980d90fa2 0x1ccc3c38305085a 0x49c3774033808e)) (q (w 0x44c06c80eb00ca 0xce39980330f5a 0xcc3f082931511 0xe6245879c8067) (w 0x294201dc0ef0ba5 0x31ac1f54075824a 0xa843ce407b8966 0x2064107407f8f5a))) (q (q (w 0x332047c293131a 0x2466485dd08ba 0x2c4149808f0026 0x2660328a36811f) (w 0x222443682131b2d 0xcbc15581f50706 0x92c4a985dd065a 0x32dc2d3409f852e)) (q (w 0x33612784150656 0x1c0c0668d450dc5 0x1972066c09f0e4a 0x1e940b98c1b0daa) (w 0x1ebc2f088ef09f2 0x4fc6028145019a 0x240442b82b10576 0x1e9c24480bd1122)))) (q (q (q (w 0x24a4129809f0e4a 0x2c3441e40cd958a 0x3de17c81a1127e 0x1c0c5b48c051201) (w 0x1fc1298557013a 0x33604f80bd019a 0x2d4c53181730f29 0x1e3c082c4b301b2)) (q (w 0x6c655c87948343 0x6c207bc5cd01ed 0x1c8c17f80d901b6 0x6843cf8253013e) (w 0x27c066878f0e46 0x68664b8734819b 0x2fca0e8c7af0fa6 0xdc56e41f984a6))) (q (q (w 0x11741a88adf113a 0x83c67582dc841f 0x98c4ad85b90b76 0x27c06681f90447) (w 0x94c54c4235811e 0x3a40918066847f 0x295431e80af1aea 0x8fc0a5814f0c6a)) (q (w 0x1cb461582f305e2 0x1cac30b80d904a6 0x2b1425982350e52 0x83c6758b9903a2) (w 0x3344ad85b90b76 0x19e0478263013e 0x22f410f8d3510e1 0x1c943d281730a96))))) (q (q (q (q (w 0x16ec10780670f46 0x334675895b0b72 0x19e047809f04c6 0x7746cd8bd50131) (w 0x152c438819d0a9a 0x5cc0a385410a02 0x33612987ee8133 0x22141e780511329)) (q (w 0x68442542358822 0x6865cd89331822 0x27c0d089330f79 0x106c4e287ba8343) (w 0x1e443d080f7047f 0x68422f87050f7a 0x68622d893281ef 0x27c6758b9903a1))) (q (q (w 0x3de047806701ee 0x1abc52e80991965 0xe1456484bd07e6 0x11c467584a1046a) (w 0x2acc22f841109e2 0x1fac5458b548487 0x104427884710956 0x90c06c8ab308be)) (q (w 0x2732121c09f060a 0x90c124c99b101a 0x922121c45f04a6 0x2a2c097424988be) (w 0x11c412982430492 0x2acc22f841109e2 0x3646d787268487 0x92441987b28493)))) (q (q (q (w 0x27411f42498f42 0x92422e87a10f22 0x23c033809f0486 0x2eec3d1406781ee) (w 0x10b405e809d14f2 0x367c06c81b0811f 0x98c391878f04a6 0x7e411187a2813f)) (q (w 0x3dc6d5872481ef 0x23e089808f013e 0x221c5b483210bb1 0x23e131808f117e) (w 0x1c9c39289290e45 0x2cd40d38b54813f 0xc7449481050f3e 0x3de4ad83230eee))) (q (q (w 0x44c07b8aeb0f21 0x1b8a07bcb9b12b6 0x1e8405e8d45024e 0x27c07b81b18f1e) (w 0x3de4ad8b9b00fe 0x1e420fcc3c50f1d 0x1e7a111c9730256 0x4161118929020a)) (q (w 0x27a0fcc5cd03f2 0x83c03f81f90876 0xc1407b85b90b76 0x41403340f784c6) (w 0x1fc04f81b1020b 0x3dc544899710d2 0x1e3a04fc067011e 0x1e7a07bcc051202)))))) (q (q (q (q (q (w 0x4120d8c79501b6 0xb940b981b10c22 0x3645758c2b051a 0x1fc07b811304a6) (w 0x334033809f011e 0x1f42066c067011e 0x2bcc39987c70132 0x3346758b9903a2)) (q (w 0x19c182808f013e 0x1e844bd8790811f 0xa5c54489b1111e 0x1ac0b5886c8133) (w 0x4fc45b409f800e 0xac42d2838310da 0x27c0c488f5042e 0x92c1318c210ae2))) (q (q (w 0x27e14b8d950bba 0x169c5d483830601 0x15a404f40cd8496 0x26403f8d95019a) (w 0xa5c2ee8a890c22 0x2743cf4099811e 0x27e2ec88691096 0x1ebc3cf89290f79)) (q (w 0x2a2404f807f1362 0xa5c43440f7852e 0x23e047809901ee 0xa4c544897b00fd) (w 0x3de25989268133 0x1fc4cb80990f22 0x1e7a04cc2931512 0x2a2403f809912f6)))) (q (q (q (w 0x1e4204cc29309ee 0x27423d879f129e 0x2ccc2db809910ba 0xa4c544899709ee) (w 0x19c04781130162 0x1b8c05b8d4480cf 0x1e3c1498703043a 0x1fc24588ec8133)) (q (w 0x15743c7870309ae 0x1ebc04c8725019a 0x17744cb84f70f42 0xa4c31980671512) (w 0x672033c08f0162 0x354643884901c2 0x22f46d782f101a2 0x20545f6408f82e6))) (q (q (w 0x25444ea40998966 0x5e4467820a819b 0x38617982030afa 0x115a082c14715d1) (w 0xef43c6416b91ce 0x6c624f82068313 0x1e620e8c36b0709 0x107401083b301aa)) (q (w 0x39c26e80ed083e 0x2dc31687f5124a 0x1a42010c1190916 0x10d40b041f992fe) (w 0xb3c24888a082c3 0x2d40584203901a 0x1c9451686e2840f 0x4ac277420b8f1e))))) (q (q (q (q (w 0x85e05e88f2841f 0x8763d780870f3d 0x88e2ae83431679 0x8fe37f80870e05) (w 0x1e520d8c4590361 0x2c2121c7a5010e 0x2f3c2b242499376 0x62128c3b707f6)) (q (w 0x663d6807f0182 0x1e92060c579138d 0x24243d0426d9172 0xa9e01d87a2850b) (w 0x2ecc33583bd0bd1 0xb4e21580148557 0x1eea16ec5ad1509 0x2743d042f9939a))) (q (q (w 0xb7616e82668603 0x2cc4001c0030161 0xc8e46986e2863b 0x21aa192c2290f5d) (w 0x119428f43498b9e 0xc94675879e86eb 0x97c063828086f7 0xe361618890870f)) (q (w 0xa821c8c4ad1b05 0x2eba1d1c09d12f6 0x36a1d9c0b1052a 0xecc1bd8c2b05ca) (w 0x2ebc1bd43b386f6 0xc06180879087d7 0x99456282cd1595 0xce619c837a87f7)))) (q (q (q (w 0x2b140c680dd1a5d 0x2c57e440d84a6 0x107e16487328827 0xb243ab442b8e3a) (w 0x2440f4807c8873 0xf84385407d812e 0x1d5404e87568123 0x14d40b68b04812f)) (q (w 0xdec176846f0af2 0x1e8418082a11506 0x173c22f87910eb2 0xdea0f4c4f91066) (w 0x11362bc8a8308de 0x279449c87071801 0xbb456289dd1162 0x202424086e488c3))) (q (q (w 0x36438285cf0b06 0x315c29b44658f42 0x31ec1ae82ed0af2 0x11941bd85e11256) (w 0x1e8406c82a10e4e 0x197c6458c6e88cb 0x12dc2a486b10d4a 0xa8456289a10972)) (q (w 0x28414a83eb0836 0xc043d884650316 0x17543da87590f42 0x7a60f480b10a32) (w 0x7a21f5c16d16c5 0x36c1bd41e99492 0x35da232c2e505da 0x30a4419845d03d2)))))))) (q (q (q (q (q (q (w 0x298c1bd41e98162 0x104e008841288df 0x2c2239ca770f59 0x2c243c7448190d6) (w 0xd261a480b0895b 0x7a42c18a350b49 0x2024370841508de 0x1c8c3c780d908ca)) (q (w 0x19c40f834903d2 0xdea1a4c8330baa 0xd2206bca6301ae 0x7a21a4c83308ba) (w 0x161c6734465928e 0x2aa4535803d15fe 0x18cc14a846509f2 0xd2405885f9013a))) (q (q (w 0x13e42268aa888cb 0xd24216846500fe 0x2ebc239837a889b 0x2c42268945052a) (w 0x11360f4846500ce 0x12245be833911b1 0xd24216846500fe 0x1d5a19cc44d03d2)) (q (w 0x7a4033833901ae 0x7a622e878e81af 0x26e219cc45d00fd 0x20845b981f506ee) (w 0x146c3ff43498bda 0xa64609834908e2 0x18cc2c180db13ee 0x98c22e85cf00ce)))) (q (q (q (w 0xdec28c8c3901ae 0x367c22f87a081b7 0x261a1a4c0d704c6 0x341455281a506e6) (w 0x98c319855b0ad2 0x7ec44c41a581ae 0x226c4f280d50e42 0x1d5c09282ed1a1a)) (q (w 0x307c5e18c051b2a 0x94c5628519122e 0x98c6cf87a3017a 0x19c3ab437781ae) (w 0xd240d2837686f7 0x98c6cf81e901b6 0x203c3aa40db81ae 0x36e06d8832834b))) (q (q (w 0x1002130c26105a5 0x2cc41bd42d3822e 0x35a1a4c7a10f1e 0x19c40f43779a92) (w 0x175413282c30803 0x51c06d833904a6 0xdde419837701ae 0x114c1ed81c10515)) (q (w 0x35c129851908aa 0xd220e0c37701b2 0x20cc19c845d08be 0xa321a4c0d701b6) (w 0x94c1a480d90382 0x2c2420041c181ae 0x106c3c887230766 0x17541bb81c10692))))) (q (q (q (q (w 0x20cc19c845d08be 0x231c1d941c181b6 0x1e443c987231552 0x20cc19c845d08be) (w 0x1d621bbc1c101b6 0x1c9c3f882c31232 0x117c2e783771252 0x35c06d88330672)) (q (w 0x313459243778692 0x2404494813f0f62 0xce422f80d7017a 0xd240e080db1066) (w 0xdcc68a89868767 0x36406b82530803 0x11741d987930692 0x2c92226c1c11066))) (q (q (w 0x35c129844d11a2 0x20cc22e83b30f26 0xfec146444d8382 0x36c19c813f04a6) (w 0x1e5c1a480d906ee 0x2bc419845d0766 0x36e06b844d0172 0x1e4c06d84011649)) (q (w 0x94c1a480d90766 0x704419845d01ae 0x36e103889081af 0xa820e0c0af01cd) (w 0x2c2103c09d12e6 0x131c2ca4339852a 0xf3c3e181af135a 0x1114305852905c2)))) (q (q (q (w 0x15bc1ad42e18942 0x1ac3038a8d132a 0x8d41b784e1000e 0x16ec17081ad07da) (w 0x35c2eb85b70b72 0x6b622f8841132e 0x189a11ac4c30021 0xf2425e85a70422)) (q (w 0x26544de8235069e 0x104422f80d700d6 0x6b666d8067035a 0x73c19d84c30029) (w 0x26b455685950792 0x26f41c2802f035e 0x336c06b81ad079e 0xbe22f89970822))) (q (q (w 0xfcc4de81af1359 0x117c4cb802f07da 0x7242bb8aac805f 0x29a447286270422) (w 0x343405841ad8822 0x117c4ca41af81b2 0x73e42080b08393 0x1e7c11ac7af0fce)) (q (w 0x336c4d8876708be 0x12841238a0285c3 0x10444de8bdb0932 0xb841a6835108be) (w 0x72666d802f0392 0x26c43b3845f0469 0x31c3bd423599b6 0x3643d74247852a)))))) (q (q (q (q (q (w 0x91c05880b501ca 0x48411a879f0002 0x1c403586f10d96 0x1d9c0e4805b00de) (w 0x2f42072ccdb1362 0x2b6c20884e708f6 0x117c4d8802f017a 0x6ba0e4c45f039e)) (q (w 0x1e3c4d88755198e 0x2c2072c0e50392 0x6be22f884115e6 0xbe40e4c4a117b5) (w 0xbc26780e5035e 0x3961738692805f 0x1aba0d7c2930161 0x10ec0f589691516))) (q (q (w 0x15c1b741cf860a 0x8d666a8c2480af 0xa4e396871f0041 0x12c447881f91815) (w 0x2abc00e80ad1292 0x46457780eb124e 0x24c4396871f01b2 0x1c9414980670e62)) (q (w 0xa4e5ba8d1683f3 0x31542fd84ff0351 0x1ad414641a98836 0x250401281a90b5a) (w 0x284285892101a6 0x124439940d38912 0xa562668b6c8353 0x13bc27884c515d9)))) (q (q (q (w 0x21c39242e188b2 0x10ec20882e10e46 0xc1439a81f90e4e 0x73a0fcc0670e62) (w 0x1c94043872308b2 0x2482170c0670e62 0x249c49843498b6a 0x1cb439289570692)) (q (w 0x1cc417087270c22 0x1c92170c1f900ce 0x314a1a4c7230142 0x49438e437787ba) (w 0x10aa1eec2e10767 0x2c8431043ed8bf2 0xbdc39243fb8b16 0x32ac0eb89ca8803))) (q (q (w 0x1a3c2158b1105ca 0x12ac4ab84b10b9a 0x1c7c0928aaf124e 0x19c38e86f30e5a) (w 0x10ee39983b10e4a 0x1cd21d9c0670765 0x97c058444d929e 0x19c408871c84bf)) (q (w 0x133439a44658956 0x111421386af0c92 0x119422e80670e3a 0x100639284010876) (w 0x12ac03388d90e39 0x1ccc20087230912 0x1624139861e8803 0x1c7426c89570b9a))))) (q (q (w 0x914311427380ce 0x19c38e85cd0be6 0x1c9413986af089a 0x10040d483b30856) (w 0x6a603387330876 0x9163ec80ef0f2d 0x2c2139c1b70509 0x36e15882db01b6)) (w 0xb945fc8bd904ad 0x1b84321869b0f3e 0xb6e04e80d9022a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139649050722388),(1,1026874047126208553),(2,563005484933161020),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,657604719426961424),(12,9298028309044913995897),(13,32987496529925),(14,2147663877),(16,58280626528322),(17,144297005627761386033050421403847577739270),(19,3136216737647807332357),(20,7674764375102714142865),(23,16711950505),(24,66800826311576018872311944),(25,9298118385985264091260),(26,262470492258846274375257702421),(28,1135023662652203101),(29,1139536058171293783),(30,127008962420909),(32,32038969482773466383122454),(35,1134999473396588649),(41,1135034115059679356),(43,8486502186286723629210),(46,144294180267732053650733324581469654499332),(48,752682354924100121503320932357),(51,2040001),(54,2150190453584585924434242635489284),(58,103910358917182),(60,468400752277372945),(61,2576175536713881281387383289954380),(62,62871669612198455084646532),(63,16913170556),(64,15973294225),(66,1819512527936364576),(67,123703179010133),(71,38387305950939093246844969),(72,274854728797776962301364633666),(75,139102449565760),(76,572014334193705047),(78,16979255381),(79,1139547609150980222),(80,6980034645),(81,47830500802579),(82,999887088206897294),(83,119859586490514),(84,959366236768223379),(88,1474612),(95,55528894382085),(96,131400163369022),(102,1787965339506835479),(105,309514329593276516652047204374),(107,2040039),(109,16980123837),(110,47832111587335),(112,69825900986415),(114,1751958533525987372),(119,139102516093015),(121,77078282337941328869294242),(123,69827377766487),(126,69827377242133),(128,15089828501748629897236),(130,37782843027600637939752982),(135,68725584355413),(136,1013423728363749521),(141,139103723774005),(142,9335043411976606220476),(151,119860593524822),(152,2150098844208105591415719610859524),(153,140201625485474),(154,68723839295520),(158,15369674915),(164,53332152754193),(166,3984965149814423920645),(168,139102986395829),(169,10773348923201055662084),(170,14315123789751604518916),(172,8486533699387809702057),(175,1031448573777354885),(176,101554380970547025157554192),(179,810742502202318980),(180,1026915284316102788),(181,4686035996358533046294),(183,262463237744544753136515039236),(186,2211045118801780238390740591689772),(190,1135012667535925335),(195,95668787273862),(196,490947339595644932),(198,292768064666509353),(200,140203236532443),(201,69826438160422),(203,68725987065921),(207,17281992349588074248921233700893540356),(208,140204444491989),(209,4685941425714160476201),(210,116561118134325),(211,140204243116222),(212,1135044006570106920),(214,628949710770138119617751187660),(215,136902151184436),(216,123709353992340),(219,1139537714418229335),(224,29139205799955),(225,9408947493957323702462),(227,4649056922774018629678),(228,139103322226901),(230,56629010014249),(231,8302007727799751999528),(232,972891882614456455),(233,1135012671562997812),(234,102266259734690),(236,3984965149814423953453),(242,32038969482761920705634310),(243,9408979015306289881174),(244,136903760986196),(245,1013430327178862752),(246,38085074315868360040349718),(249,495453140527947798),(250,114362028630178),(251,15905955972),(252,106114147401768),(255,123151611248725),(257,8389402677),(259,5839167541),(261,954855489643659296),(263,1013431976446263489),(266,1139532216055480416),(267,50583239565348),(268,626466576952024580375836565590),(270,1144038014638342265),(273,125901396811813),(276,139646433157205),(280,563017030879158349),(281,562985690569449504),(282,42374213577181127046990060350835048581),(284,2576175536713881254364135654137900),(285,1148557005951909974),(286,102266460979345),(287,123709286539385),(289,1035951623581409382),(290,558512881428783188),(291,9187437914945131675795),(292,9335178503470135394356),(296,4021840612566875078672),(299,572014334193623110),(303,12013690932),(304,9076816011044274528403),(310,139103656943718),(311,9335083872346448502804),(312,5071211536631588105249930264092837),(313,1139537707438702679),(322,139103254290528),(323,4058752127208035762239),(329,20937876497283977440856711105467531303),(330,1148540514217558056),(334,1031441425945141393),(336,138546787311701),(338,4094124054),(339,139103522725988),(340,125909182669013),(341,802221719300356454291347898377),(342,51682885484566),(347,563017027993190445),(350,69825297129494),(354,477434891244937257),(361,8523849793),(362,68723839180817),(364,57181517570055),(365,626461740068131940808566431777),(366,4612172442925298786324),(367,1139531664151920802),(368,12953387048),(369,1148556456263917743),(379,10000015447),(380,138555176222816),(382,1013430876934512785),(384,139103255036000),(385,6308946002),(387,9408947485158948569250),(390,4612122917074501124161),(392,31435871794158843229233184),(396,544992182982221832),(398,68913383840948738905874473),(401,648565629703913513),(402,17046683733),(408,80273342496835),(410,1947346557761475254684861759275012),(411,94294533977181262300711623239246915224621961246457860),(412,136901614182452),(413,887298196832829572),(414,896305396087570564),(415,950348591616016516),(416,124804368744580),(419,3911101603527679868948),(420,116559507685416),(421,1459221259950268420),(426,125909249327237),(427,972891882009133078),(428,8707894651365021622478),(429,1026937276964839556),(432,1139536614907191458),(434,463926289976598566),(435,1468229558850871302),(439,126457663250566),(440,936844940499099784),(442,309514329777703414546263670816),(443,1000293939749523462321034723360),(445,16710811712),(447,135255434215631),(451,959370086870974611),(454,68723839246356),(456,53332421566486),(457,8523726907),(459,56080931921960),(460,8389304402),(461,544994935452770372),(462,15053020595190753755202),(464,923326993851793540),(465,712789),(466,932334193106534532),(468,4095636594410358423596),(469,986377388634980484),(470,1108016365720846423),(471,119860593524899),(474,4686036001857030864941),(476,1148557009711014095),(477,68727664648261),(480,1139529467276435661),(482,8389304373),(483,8412710711890688999622),(485,472934592031678486),(486,1148544911525945506),(487,126458804101254),(488,4686036001306335232022),(490,1148544913941840040),(492,69827377635407),(494,92365486620705),(497,38387453479846891496267846),(498,1139547610292125864),(499,1035946674705465478),(500,8486529200182671515712),(501,140203236311079),(502,864783495820976168),(504,990910679572979859),(508,7121240416113297899561),(509,9408965512754483560623),(510,1013430876934627488),(515,7674728292422779461664),(516,123709958037709),(518,2150150839201171137847782577160196),(521,981900731069595794),(527,1134999469436674088),(530,68725651152941),(533,1135012670488420392),(535,7181320245),(536,262470492258846274375257702404),(538,563003285440143392),(540,105561505579069),(544,8389402704),(551,1787976885251268612),(560,314474552821442132317919584288),(563,125909182316717),(565,52232909922324),(566,140204712566957),(570,131400163369025),(574,130306959990909),(576,136905707823156),(579,69218862436280206116585609),(598,7821991513131512922177),(606,1135037963283595461),(607,311992929939422362203222278210),(619,1139516820744904866),(625,1139534415615606870),(628,1134986279256858657),(629,8449568166842706763911),(637,139103322153165),(642,270245116848013317),(645,563003285574426692),(646,4685936918816468164630),(650,32038969482772916761436166),(655,37782510936674313209126944),(658,468430992672694351),(660,12080816263),(662,477417848747401238),(663,1148544913673560226),(664,1148555905367113890),(667,130857387475110),(668,53330676203528),(669,15504023757),(670,9076870067985173766183),(675,8781663611061588770958),(682,32038969451239472898433028),(684,1071982619355881648),(691,32038969451239472898416646),(693,869298643609600052),(697,1071971074282225837),(698,1139548709803647145),(699,1135037413527748780),(703,1648378493358686254),(704,2150190460839210870385626239385618),(712,8486457129394494054484),(713,1148541613930717359),(714,1144045712428351662),(736,1144006668691431464),(737,118761216049287),(749,9335065917326801682485),(757,125908041441425),(762,67625804152854),(777,1031430430090666036),(781,1071986468787331217),(786,140203706269886),(788,9408839381174900383916),(791,1769950938648330244),(792,14462814863972964352041),(794,1751958533056086060),(795,1823994134176776196),(796,1842008532686258180),(797,81919790981188),(799,1139536614907355305),(800,252569087675446006927650267140),(801,140200686092433),(802,269902968788186869195566759980),(804,69825498636353),(805,3318043),(806,38387195225429858958237718),(807,262473513614020486333089488900),(809,15369781453),(810,8275532635339926829490472726577196),(811,544994385696464934),(812,1769972931565568044),(813,14352044320389790793794),(814,1783483730447679532),(816,1819512527466643500),(817,1842030525603495980),(819,8486515702582962823337),(821,468430992873914404),(826,56631157776425),(828,3219781),(829,563017030140936269),(830,2662693),(832,563007134804615245),(834,3252551),(835,3285319),(836,414377898989232148),(838,8302021240249244057760),(839,14942340130748496445506),(840,14610298737421724516418),(842,139103523471460),(843,3837386693622905561120),(844,139101174472756),(846,56631627472937),(847,1148544912331382946),(848,3318097),(849,1117016416874659904),(851,136904298897592),(853,80273342496875),(854,32040297760950510600945670),(855,981897982156013608),(857,1026900988382969956),(860,954843394345042004),(861,106115557081174),(862,1148541615004549206),(863,864771401797632064),(865,8389304380),(866,1134987379439861884),(867,3911007016940120309782),(869,1143994578694602878),(870,80273342496854),(871,1035908187637710950),(872,1008886589873487968),(878,136354073288824),(885,572013784303591465),(892,8389484636),(893,3984965149812410720297),(894,3837377668281373466665),(896,4685932413567103205380),(899,46731995906053),(903,8301904129064598519968),(904,9335065928322052685958),(907,262473817100029646078455365636),(912,252559716987521837668862312452),(919,14905446628855168466976),(925,1148557008301678808),(932,1148555359906750654),(937,125909182619784),(944,558512880086581315),(951,1117012568181407864),(953,1139516266961862720),(954,17593729712135),(955,15369609392),(956,3837386691975785865248),(959,127002116546622),(960,7859141737249454235781),(961,1148541614803321039),(962,1116972980930379896),(964,1148523470914871417),(980,53330676531248),(987,1008926177124515936),(991,16979878009),(992,4685968447862754230310),(993,123709353934984),(998,47833453936662),(1003,5839044670),(1007,69827377856572),(1012,69827377741886),(1013,51682885672982),(1014,68726255427661),(1016,5704745013),(1017,544992184458616854),(1018,6510256196),(1019,172881056695185275556332245608118544809988),(1020,1117018063188598870),(1021,5838733332),(1022,140203706269907),(1023,1139530566720929996),(1024,4685945929314459115542),(1025,69825498677335),(1026,4161183766),(1029,972894631594729605),(1030,8389042226),(1031,532533),(1033,1067469668241670228),(1035,1134995625105686592),(1036,106115691282594),(1037,495453140528439366),(1039,977386680309416000),(1041,1116981226327769152),(1043,140204712960220),(1044,6912925703),(1045,69826370871318),(1047,1148557007965921461),(1048,1148544913472061602),(1050,140203236565127),(1051,572017632124526614),(1052,129756332417199),(1053,123709354033357),(1055,69827176415297),(1057,8486529217774857560160),(1058,1112492474403037332),(1059,53327790481416),(1060,3557064724),(1061,136905774579798),(1062,139103590645948),(1063,139104060145843),(1064,262470492037476332793191841836),(1065,1148557008570138820),(1066,563005484933021741),(1067,562979093835259945),(1068,959370087072440467),(1073,1031441425005715589),(1074,2535563670042060123995713625727008),(1075,572010484829126688),(1076,17114800312),(1078,1121502421430075528),(1082,1108012517094187174),(1083,139104194699472),(1084,382843355748802580),(1085,1148557008301629628),(1086,292768064666263573),(1088,9335065917328413073570),(1089,46731995824133),(1092,869295894495019144),(1093,69823350751254),(1094,46733606690866),(1095,69827377766453),(1096,4026966036),(1097,7969876198701979140116),(1098,121508719468666),(1099,69827377725500),(1100,69823350833184),(1102,125909249728676),(1103,954868682508107837),(1105,35737282281494),(1106,9408839333890665005097),(1107,136351858360373),(1108,13540387581146570522690),(1109,274854729019115366590001463342),(1110,138553499295951),(1111,1148557009711120606),(1113,105560096284736),(1114,1139514621721690274),(1115,4026966052),(1117,563007134804353069),(1118,4161183782),(1120,130300517498972),(1121,139103590383803),(1124,69823350874150),(1125,1148557008704118946),(1127,8523227183),(1129,35738154770449),(1130,563000536660975669),(1131,797205857883824160),(1132,53332622934081),(1133,563003285440168001),(1136,1071976571437711533),(1137,15973613741),(1138,1135037963283595468),(1139,69827377619015),(1140,69825498636358),(1141,8389042212),(1142,69827377856604),(1144,1787965337157812228),(1147,22542136033297),(1148,38387896237737305700835372),(1150,97315302416416),(1151,4362510358),(1153,9408965512754617892927),(1154,563009333223923732),(1155,68726725247027),(1156,1139533859148005463),(1157,10804690952),(1159,68725651431484),(1160,563000536661000252),(1161,139103590695076),(1163,46732801359908),(1165,68725651284027),(1166,69825297104947),(1167,5839142982),(1168,53332153114644),(1171,8389402718),(1173,5839167558),(1174,6174711890),(1175,1148553160883396798),(1176,6198664521646495924264),(1177,17114800344),(1180,2751725575),(1185,3557081110),(1187,1026913080527470644),(1188,5838544903),(1189,10773132750418941878293),(1192,3557031941),(1194,130857723101233),(1196,1148553160883421371),(1197,16712122581),(1200,130300517253180),(1201,140204712960188),(1202,252559717614711136174987067396),(1203,1139534415481471184),(1204,1013428677710028960),(1205,8389140528),(1206,69827377668161),(1208,3689691126247949647876),(1210,15973589168),(1211,4058752127208035762198),(1212,1148524020469530800),(1213,8389320789),(1214,292763115857379348),(1215,563003284902903825),(1216,9408708773487171616928),(1217,127001042673703),(1221,1117016417612955768),(1224,2576168108166656024956687278940204),(1225,896273507364388902),(1226,123709555245192),(1227,16711950520),(1228,1139516820946182196),(1230,98531513050719486512644174),(1234,139105000005820),(1236,140204511650014),(1237,1022418282630906004),(1238,15973753008),(1239,15503483006),(1241,544996034964398118),(1242,544992186539229222),(1243,563003285440069692),(1247,1013431426489106595),(1248,9335065929974743187604),(1249,1139516821281816738),(1251,69827377872958),(1252,1040455223477338247),(1253,9408947485158747242658),(1254,138555177050236),(1255,9408947485157673500834),(1256,140203236393136),(1258,218257487486980),(1259,2751725573),(1260,60480052568105),(1262,572025876515348512),(1263,13959553073),(1264,123709353935044),(1266,507923),(1267,56630687809577),(1268,69825498669088),(1269,123709823770784),(1270,1769950940997263366),(1272,3556909064),(1276,17614360195767043513140630773060124676),(1277,1139529467276443853),(1278,222655533981702),(1279,9372080965826292457557),(1280,69218973125743050730143876),(1282,140200551743650),(1283,9408947493957592137926),(1286,16912310332),(1288,468429892825489444),(1289,9408979023552426246306),(1291,6571768138067424790125688861827108),(1292,14905446628855839596585),(1293,8781650092566125265071),(1294,68725986992195),(1295,68727664812097),(1296,119688342092277903713206338),(1297,4161232934),(1298,9999482888),(1299,69827377766465),(1300,563003286044188704),(1301,106115355779234),(1304,109408319889449),(1305,9408978994413287415970),(1308,140203236507838),(1309,32039854998555396720312336),(1310,68723839320096),(1312,139653413183653),(1313,140195182403647),(1314,8523702366),(1319,108864805675144),(1321,572024229395554336),(1322,2150190453584585924434242635448324),(1323,122602056712224),(1324,108312969494662),(1325,468396903785209861),(1327,1148555359436914878),(1328,118760544542855),(1329,127002116628567),(1331,459414994304696340),(1334,69827377872990),(1335,9408947493956048142481),(1336,1148556458747240655),(1337,140204712829133),(1338,1351733),(1341,7674638256168252850309),(1342,35738154803217),(1343,722988418740655753939327975428),(1344,55531511914501),(1348,16711852216),(1349,123709555335328),(1350,139105000005852),(1351,1026929028479910053),(1352,125907236061293),(1353,139104865648760),(1354,1067410293204492356),(1355,77078356160925530475372706),(1357,8080646798915438805127),(1358,68915560935102388437680260),(1359,990912328840544404),(1360,125909249466541),(1361,59927746158624),(1362,129757876101316),(1365,1139540463198052540),(1366,15839535280),(1367,563003285842878496),(1368,563000535318634528),(1370,972894630655205523),(1373,6509740052),(1374,6510313552),(1375,3557031958),(1376,6509994006),(1377,53330676203540),(1378,67),(1379,140202632265903),(1382,1013431976714305681),(1383,123709823844559),(1384,140203236540623),(1385,4021768548371941965830),(1386,125909249466501),(1388,140202833731774),(1389,5704785973),(1391,1031443076219551892),(1392,140203706294462),(1394,491573),(1395,81920126361622),(1396,37782842869967503350857750),(1398,8302030245798761267240),(1400,9335174021313602404500),(1401,1024053),(1402,292768063391268881),(1404,1148541614534819985),(1405,14647106643979600658450),(1409,2150098845719558045365482201071620),(1411,5838733320),(1412,572025878663061569),(1413,140202632142911),(1416,4362584124),(1417,8389140542),(1418,129756332302505),(1419,1139516820744904864),(1420,1148554259388268664),(1421,22542136016913),(1423,1013428677374501024),(1425,1031443076219043987),(1428,140201759989950),(1431,69823350849558),(1432,563003285440045109),(1434,17114456240),(1435,13892976815),(1436,9150598491986426708088),(1437,9298194966416557285481),(1440,53330676531260),(1442,1139536614303375508),(1443,8449559153044570308740),(1444,125907236135081),(1445,906210194384796718875747663942),(1446,9335065929974743187652),(1447,7969952820925654245509),(1448,8744783630414852522182),(1449,51682885287958),(1450,981901280825409620),(1454,1076486769275961540),(1455,140203236532400),(1458,314468809833471633322033012780),(1459,136905708282069),(1460,1139536612759666850),(1467,47834259144711),(1469,140204712976574),(1470,69825498636373),(1471,121504558719036),(1472,4362256404),(1473,53332622835729),(1475,140204712763580),(1476,6308946005),(1478,140200484135007),(1483,1031445275242807444),(1484,17114800341),(1485,16712122593),(1486,563003285440184340),(1488,572010485164728385),(1489,123709823819936),(1491,53330676514864),(1493,139103322087600),(1494,1013431976446140561),(1498,35738288988177),(1501,55528894308372),(1503,4464575992129231691817),(1504,477438192128532521),(1507,139102180974737),(1508,5839044627),(1509,123709958095008),(1510,1139540463466283172),(1515,5838635016),(1516,499956188252192790),(1517,123709958095061),(1519,6308945939),(1523,5838782483),(1524,563017029335531597),(1525,477429394961874984),(1526,6308945958),(1527,1134986277444886544),(1530,69826371084375),(1531,8302034716959037333646),(1532,69826370846742),(1533,68726725238869),(1534,2576128491667288936085707345477676),(1535,1022438075987951764),(1536,262463237744553761983627837444),(1538,1026913079789002789),(1540,130855843766437),(1541,19948751844240868136501252),(1543,1148557009912447198),(1545,16980492493),(1548,495453140527923222),(1550,139103590686896),(1553,119687567288493311217205314),(1555,8117526774614708363397),(1557,5838979125),(1558,140203706294335),(1560,1112492474403037348),(1561,56629009915926),(1562,572025878663061566),(1563,68723839246372),(1565,47831507533831),(1568,32947139744644019507281964),(1569,3837377684775725506565),(1570,103912372183072),(1573,2150175607069896720337864199553028),(1575,1787965340110962692),(1576,262474118076930293647676858374),(1577,14905541226988472623148),(1578,563017029469773901),(1586,1148557008704159797),(1589,572025877991931983),(1590,563017030409134125),(1594,22541464928263),(1596,14462814842529937571886),(1597,69827176546369),(1599,35737684967444),(1600,1148557008704020642),(1602,1139547607807819828),(1604,140203236565190),(1606,139103590449316),(1608,16912310364),(1609,563009333223735334),(1610,8449478080004202184840),(1612,140204511649982),(1613,110016861721360227189096492),(1614,140203236565158),(1615,1148544913941127187),(1616,139105067114692),(1619,12027628455864977121286),(1621,1819512527936544812),(1623,68726725189692),(1624,1135026966690889852),(1626,1013416031178530978),(1629,9408965512753543741602),(1630,17114579119),(1631,9408979010358152175778),(1633,563009333223759925),(1634,37782953708079374922121269),(1639,102266461036706),(1641,869299194304995488),(1643,9408979014205906002082),(1655,140204444131497),(1659,1143993478645817377),(1660,172884213794315999365151217887529065201710),(1663,626465670110148971608518500514),(1664,6509740040),(1665,15369609380),(1669,936862535100989575),(1670,69823350874134),(1673,135805055565988),(1675,38085074315869460290175015),(1677,12684271669),(1679,69824827367477),(1680,114362363207689),(1686,53332153114677),(1688,9224358429639392583858),(1691,238718270792957957),(1692,2751627281),(1693,9187491906457975308308),(1695,51682885386247),(1697,17114456257),(1699,53329065590801),(1700,55531041890345),(1706,139103322153153),(1708,1076474122878681250),(1709,69825498456124),(1710,131398552559657),(1712,8486511172590022500448),(1713,9371981909726180876393),(1716,1139536614571810985),(1717,4464548965584940474433),(1718,1035953269560516713),(1719,124809201172684),(1720,139103456428220),(1721,33551602663466231138934790),(1722,47830903455763),(1725,9335047913926496157736),(1726,9408979015305954599074),(1728,8449626720235536687237),(1730,14942254549158953484309),(1731,105564390883361),(1733,127008962683044),(1734,9335169515514951745656),(1736,1076430136238858262),(1737,69825095983126),(1740,1819512527936528430),(1741,69822545518633),(1742,127002116546625),(1744,69820151979125755559075862),(1748,1139531116745236676),(1749,5838905376),(1750,6510272565),(1751,56628405936150),(1752,56630687875113)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753631 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36c16d81b704d9 0x135c3758722836f 0x1e4c0db8dab0162 0x26414286ff06c2) (w 0x26604e8795013a 0x25c41585230325 0x1e5406c82570132 0x15e44154099813a)) (q (w 0x192414284110b3a 0x200418041b781b2 0x204c0db809706c2 0x1e5404c853f054e) (w 0x36404e86ff0bf2 0x26453182728133 0x45c05a897c8133 0x6d413b81b8836f))) (q (q (w 0x55e0ab80b084af 0x2c2139c27b0161 0x9f4058427b84fe 0x9fe14080b084fb) (w 0x32a140c2830161 0x31c05840cb84c6 0x9d613a80b0818f 0x2c2064c0c90161)) (q (w 0xa44058427784ee 0x56e0ad80b08507 0x2c212ec25d0161 0x574058429185ae) (w 0x58e0b180b082bb 0xa620b2c1650161 0x98c14d429984c6 0x59e13181668537)))) (q (q (q (w 0x2c213cc2790161 0x26ac05842d7916a 0xd8623680b085b7 0x2c21d9c80b0161) (w 0x2a5c0584401905e 0x11364c080b08877 0x2c2232ca330161 0x2a4058446d8f02)) (q (w 0x11be1318b468153 0x2c2239cc270161 0x18a405844c39862 0x13c665f80b089c3) (w 0x2c227bcc950161 0x32d405844ff962e 0x146e42280b08a03 0x2c229accef0161))) (q (q (w 0x3204058454999fe 0x155e56a80b08a97 0x2c22adccd70161 0x135c058427184e2) (w 0x5460a880b089af 0x2c216fc2df0161 0x1c3c058456590c6 0xfc61f880b08afb)) (q (w 0x2c22c3ca9d0161 0x216405845b5956a 0x173e44080b08b93 0x2a6a2e9caa10161) (w 0x98c29445e984c6 0x121e13184868a53 0x2c200cc0190161 0x98c5004387870e))))) (q (q (q (q (w 0x86610c80b084c7 0x2c2019c0330161 0x91c058403d807a 0x2c612b80b0848f) (w 0x95e3cd80d70f29 0x1e92301c2ff0ea9 0x2a2c27143d587aa 0x187e06a8c748c2f)) (q (w 0x45402d80310dc5 0x82a313c0e701d2 0xc602d80e30062 0x20c5fb80a5014d) (w 0x3b408a86e30222 0x2dc31380cf0062 0x97c13f40318f1e 0x2064053809503de))) (q (q (w 0x4440418bf70636 0x1b8c08a820a812b 0x29e27c8354814b 0x1f43d287a302ca) (w 0x220c02d81730e2e 0x25406780e9051a 0x187c01880a50106 0x2dc21985cf0b66)) (q (w 0x1e9c27f86990e4a 0x126c23d878f0e06 0x137c27183d30946 0xc62ed861709ca) (w 0x176c34c884d0431 0x2142018c12b0062 0xf8423587a30fda 0x18643f48467040a)))) (q (q (q (w 0xcac1728819117a 0x1db438187a70496 0x2f409585e10f1e 0x1fc416682bb0562) (w 0x1f63c7803100fe 0x1f410e82ff19a5 0x1e3c09587f10562 0x1fa203ec7030a02)) (q (w 0x20e2f086190122 0x1e3c018849500fd 0x1aa405d8c4e8123 0x2fa425d84370b66) (w 0xe6204ac3950776 0x133c04a8083083a 0xf84048876d0f4e 0x17843c786190fd2))) (q (q (w 0x29204ac03100fe 0x254172832b049e 0x17fc158807d0256 0xc403f85e10122) (w 0x874381852e8123 0x1c940b987a50122 0x16cc496409580fa 0x12543c780950512)) (q (w 0x2563c7803100fe 0x2ee1e683f90f49 0x1c9409587030656 0xb94048821d00fa) (w 0xac4361407d812a 0x1e3c018807f00fa 0x314013826a8063 0xcbc17d86ba804f)))))) (q (q (q (q (q (w 0x1f6125812b065a 0x176c048c80d0f59 0x1c9403e828304a6 0x3f4075407d8256) (w 0x31665089a4812b 0x1e92067c0b91a6d 0x9fa071c257013a 0xa42b540e98562)) (q (w 0x3f616d85128053 0x9a40bc801f0c9d 0x35d2088c253051a 0x13245ed4165815a) (w 0x8661258aac83df 0x9a627783210b0e 0x1bfc17685010ea9 0xc1444f8b10859b))) (q (q (w 0xb6a166c2cd05b7 0x29f465542db85da 0x2f2417586370a2a 0x148c3ca42fb8fae) (w 0x2d4c5318457106e 0xc6e3c784b301b2 0xcbe5a98da108ad 0x2d542fb825d1a61)) (q (w 0x161451588a70762 0x16742d3832916ca 0x17fc2ae82b103c6 0x12dc276847b11da) (w 0x4ac19784ab0972 0x1dfc6ce82e50eaa 0x3643b486ff0f2e 0x1e742f084110baa)))) (q (q (q (w 0x64c60c43298132 0x16441aac1730327 0xca40c580d90f2a 0xc6c3c8878f0316) (w 0x86423e8bca8653 0xb3668f82cc872b 0xe544d684ab1b21 0xb343aa812b0496)) (q (w 0x1e7406c831b0f22 0xcba166c78f0132 0xc6e06c877f0c2a 0xb3619482cd0e45) (w 0x135a0ecc1dd03b1 0x2fb43c743958dfe 0x27642bc86250956 0x11945bd879502e6))) (q (q (w 0x2da43c983290f3e 0xe5439186990dfe 0xe5634c8b688653 0x9ea150c09d0541) (w 0x7c40b343998b7a 0x344c2878447006e 0x145a1fcc5b90b76 0xbb43e0441d82ba)) (q (w 0x150c1ea87f8888f 0x22f21eac7250baa 0x258a104c2050412 0x119621c87ad0562) (w 0xb2e15c82cb0aa9 0x92c141856b12f1 0x19ac0578ad288cf 0x14fc48b85071092))))) (q (q (q (q (w 0x22a235c25309ea 0x267429283df022a 0x18e4334868b045e 0x1b8c366809b0c6e) (w 0x16c037807100d6 0x4fc0a5814f036a 0x5e40bd846708d6 0x13d44d9881b02da)) (q (w 0x62c3b687030a7e 0x162c2bc87570496 0x242045c5830f4a 0x24612986bb12c6) (w 0xa0c309815903a9 0x162c04587a30122 0x22e3ab87030b06 0x169437183f71705))) (q (q (w 0x132c09740818102 0x189425580808137 0x22c03e87a105fe 0x1f63ab818b0496) (w 0x1894594840b0135 0x1c0c05d408185fe 0x2042d2408b8e4a 0x1940cf40818116)) (q (w 0x190c08986e313ae 0x1e8c048856b0656 0x35406882ff13b2 0x1e941ea81731832) (w 0x2042bc85830b16 0x1c0c03e87250116 0x1eaa03ec7570eda 0x1f63ab807d00ce)))) (q (q (q (w 0x1d5a040c12b0af9 0x12c41ba408b8582 0x1c94393842b09b2 0x137408980568123) (w 0x35bc2b4835880af 0x27c437740bb8952 0x53e4f886e48297 0x53c02d82030295)) (q (w 0x10541ff80bb093a 0xe1402d83c30822 0x224a0a5c3510716 0x11ec1a880b50232) (w 0x5662508284829f 0x362c0cfc13f11d5 0x52c3dd88ad06de 0x16920a7c14f02b2))) (q (q (w 0x59c00a81ab07de 0x2b7c01681f10196 0x16e42dd8d130a1e 0x127c154841106a2) (w 0xac03941598ea6 0x13bc243812d15be 0x10441a883cf0cce 0x5419e412d8ea6)) (q (w 0x13e46c5837f005a 0x242c277402d827a 0x16920f8c05b0822 0x7c2046c4ef011a) (w 0x4f419e8b230156 0x127c0ac802d079e 0x52c0a787530552 0xac2438ade805b))))))) (q (q (q (q (q (q (w 0x1d4c016835100de 0x6ac0b3402b829e 0xac0cf87e0805b 0x302401685a0829f) (w 0x1b7401b83ef07ce 0x2d142b48d8d0236 0x52c1a8814f1b52 0x1692016c02b0f56)) (q (w 0x4b43b1811711ae 0x1f841bc88ad07de 0x362c64683e706de 0xac0a58351005a) (w 0xbc1fc895a8057 0x21dc456402d86a2 0xdbc1bc83ef005a 0x52c01580d707ce))) (q (q (w 0x1d4c254402b86a2 0x98c2e2806b0ca6 0x14a42f48adf168a 0xae1a8802b000e) (w 0x17142148d810195 0xd4401584430896 0xcfc1ff84ea8057 0x4f4214841308de)) (q (w 0xffc0e8402d86a2 0x104405d40378022 0xe9419f83850886 0x16d409e833d0742) (w 0x170a065c3510056 0xeca01bc0370816 0x32a096c5570b8a 0xac0968351006e)))) (q (q (q (w 0x1b9469c8726806f 0xe9c1fb80570197 0x11ec56f80ab0552 0x13e42e1841508ee) (w 0x16d409e812d0756 0xd44015844308e2 0x2c202bc037084e 0x16402b841d0b36)) (q (w 0x4b41d585c300a2 0x109c56f85b5027a 0x1461a8802b006e 0x12c07681130219) (w 0x1441c5805b009a 0x11dc2388adf0156 0xdc1d584270886 0xac2da813d025a))) (q (q (w 0x2af4065404b86a2 0x1054025889d02ba 0x2ac23d85c307ee 0x109c1d58adf0886) (w 0x16d409680370552 0xae1a8813d0056 0x32c201bcb1b0e65 0x12e1ff840b0922)) (q (w 0x2ac5f78491006d 0x11ec08c804b153e 0x10541fb8351157a 0x48c5128b96806f) (w 0x1b8c2e28065093a 0x3bc2878725025e 0x10541a880370ad2 0x137201bc3ff0816))))) (q (q (q (q (w 0x1102025c8ed19ee 0x127405d404d87ee 0x3bc09186e280a3 0x2b1c0ea405789d2) (w 0x17cc502847901ea 0x1eb465884b30fca 0x136c23d84ab1ad2 0x102c1fb813d09ba)) (q (w 0xd4401b8b4907fe 0xde20a804d00ae 0x13621484270825 0x2f5c0ef82bb0221) (w 0x36453388911092 0x62c3da84fd016a 0xdc3d082850f76 0x116420583ff009a))) (q (q (w 0xcd417d40578056 0x1fec075801d1292 0x5b45f38bed01b2 0x1d642cd8121036a) (w 0x15c0ae84f7083a 0x1dc41c18351027a 0x1e8420a86e50f6a 0x13401b87b708c6)) (q (w 0xac22c840b07fe 0x19408a8b0680af 0x1c9c20a86e50f42 0x102c1ff804d006e) (w 0xde02b802b08b2 0x16b409f8a910bf9 0xd44167880d11d6 0xac22c82850f76)))) (q (q (q (w 0x2c410f896a80af 0xe2427b80590eb2 0x11cc06386d100d6 0x11641a8813d172e) (w 0x3a430040598056 0xdc02c847b087e 0xac22c82850f76 0x171c1a8841d0aba)) (q (w 0x16602b815d113a 0x2c61d2806b1a15 0x194c0af802d02b9 0x1642e28427113a) (w 0x256404481d480b3 0x2262c484cd07ea 0x16fc2f986530f6d 0xda43f987b28177))) (q (q (w 0xdc09e808906ba 0x1e8406c80590e4e 0xa3a065c02b08b2 0x2fb42bc84ab1206) (w 0x1ecc6b081731832 0x172a074c0d90e4e 0x155c026833d04be 0x13e429d88351912)) (q (w 0x4f406580bb01d2 0x16401584590f42 0x58c28b40bb80ae 0x34840ce40cb8ada) (w 0x358406c81730fe6 0x344c2e8813f0f66 0x1c9c3d080370176 0x32c015845900b2)))))) (q (q (q (q (q (w 0x1fea05dc35100ae 0x11ec5cb80ab01fe 0x143c2ae88ed0bfa 0x1e841a885b90b76) (w 0x1eec05d87bd0bc2 0x3a60158459050a 0x1c9c3d98d6106a9 0x61443a40ff81b2)) (q (w 0x17dc06381d50da2 0x23b423d8271172e 0x155c2ae87b7009a 0x362c29d8aa506fe) (w 0x1ef407480ff09f2 0x16402b80cb0176 0x4f43d082850f76 0x136015845906a2))) (q (q (w 0x20dc47385231155 0x11fc5f688e9148a 0x30d447682f3091a 0x15e06c84b3158a) (w 0x1343d6849111d9 0x15a02cc5690aba 0x15e02680590aba 0x23a441b85230fa1)) (q (w 0x15c06c8a6317da 0x1342b480590966 0x23a4326870080af 0x16625980d917da) (w 0x16205dcb150115 0x9940c580bb0172 0xdc20e82531092 0x15c28b813f009a)))) (q (q (q (w 0x3484295405986a2 0x150c05dc173033a 0xd52074c7250f4a 0x35ca07fc0d90a86) (w 0x23a41c8883702e2 0x1f442f08b530cf6 0x36425980ff0f96 0xb84324871c821b)) (q (w 0x16407480ef021a 0x2a9428b84f3027e 0xdc1a880570a1e 0x16cc3204057809a) (w 0x6745f3828d00c6 0x78c0b7405981b2 0x12342ff85fb054a 0x2f242fa88f11846))) (q (q (w 0x18c1c4835d08ae 0x5c406c8ac500b6 0x1f4402c80e99a02 0xdc1a880bb0f96) (w 0x16606c80ef009a 0x1ccc38e87790a3d 0x16417083dd0e56 0x3bc562804d0722)) (q (w 0x12c428f405981b2 0xf74395871d0796 0x11c1c88ac505c2 0x25aa05dc0d901de) (w 0x36409280eb0332 0x93c3bb8028821b 0x2ba4086875d0c86 0x5242a187cb0dce))))) (q (q (q (q (w 0x1640238d630176 0x13401b813d01b2 0xa60778057158a 0x148435682310fa1) (w 0x36448f828d0722 0x15442d785a90b62 0x13cc5bb850f0aba 0xd4401485b10b5e)) (q (w 0x101a014c0ef009a 0x16cc483891f09a2 0x11e06c8bed051a 0x3a439a82951975) (w 0x1662ae804701b2 0x1643e581730e59 0xca02cc55d008e 0x1ccc0be87d11b5e))) (q (q (w 0x16fc2b680d900b2 0x344c681889d0a2e 0xd4409e8029027e 0x3bc02b804d006e) (w 0x32740b680468053 0x2a9402980010aba 0xd4421680291b16 0x3bc02b804d006e)) (q (w 0x16741f980508053 0x15a45398853104e 0xce015845906a2 0x132023c5b90385) (w 0x1f43d38725058a 0xa456280570f5e 0x4fc61b815c8053 0x14e266804680a3)))) (q (q (q (w 0x69c09780598b12 0x1446898d03113a 0x1f401987ad140a 0x15c01b813d0f5e) (w 0x2ee1a880291692 0xa45a4813d1409 0x35ba02cc05906a2 0x16e46818059034e)) (q (w 0xd440148b49140a 0x1441494059827a 0x574129813f04ca 0x16453a815c80a3) (w 0xa7402540598052 0x114c1ae840709a6 0xdc2fd85ab0bea 0x145c2ae80d9009a))) (q (q (w 0x1f941a8842d0002 0xa405d80ef00ae 0x13402c87e50922 0xde05d80ef00ae) (w 0x31e2016c4270059 0x29540bd82bf13da 0x11ec64880510fa2 0xa8c0b68c9d172e)) (q (w 0x30ac4a182650402 0x212405580af0172 0x409f80ef158a 0xb4129842d00ae) (w 0xa40af889d02ba 0x2ec06c80370ca6 0xb64b085168053 0x255201bc0b518fd)))))))) (q (q (q (q (q (q (q (w 0x3d4254404b8af2 0x7542b58653055e 0x138465e85b70b72 0xac22c813d060e) (w 0xc9a028c3510196 0x11a02bc2770b32 0x1661b783cf0b12 0x2ee5848a050fc5)) (q (w 0x3a605d88190ec5 0x32c22c87b9027a 0xa422e87ab06a2 0x1ac27b410d8056) (w 0x1540fb80928223 0x1bb412780690712 0x4f408887310292 0x145c3d584590f72))) (q (q (w 0xac22e800706a2 0x2b9c07e40558052 0x2c40d3801080d3 0x2c243f18069053e) (w 0x3640868055103e 0x10b409e800d000e 0xa43d584590f72 0x340c689802b08ba)) (q (w 0x2243b7400d86a2 0x2ec3f18059034e 0x4f440f87ab1612 0x362c68980cb085a) (w 0xa43dc800d1a06 0xd44015845908ba 0x200c3f14055913a 0xc5c23889cb00b3)))) (q (q (q (w 0x31c5ff827b0952 0x1a62e387b9070e 0x52410d8a7b0dd9 0x15ac190831f0b4a) (w 0x324141827f0e62 0x15403487850aca 0x1ee409e800d0922 0x344c2fc80cb08b2)) (q (w 0xa43d58d0306a2 0x22742e3802b08ba 0x188443387e2801b 0x16fc3d58d13021a) (w 0x48c28b859707ee 0x117401487b90dda 0x2274006841508b2 0x1ee2006c02b06a2))) (q (q (w 0xac22e84590922 0x28c41c440558052 0x13e43e7853900b6 0x2584287406981b2) (w 0x1cc402a82c900d2 0x1eac1a8800d02ba 0x117401484590f72 0x15ac02b40558056)) (q (w 0x32f4312850f172e 0x14418385b90b76 0x17e425584b30fc6 0xd44065800d01d2) (w 0xa422c87b90f56 0x249c09e802b08ba 0x11643dc80550ec6 0x146015845d0052))))) (q (q (q (q (w 0x14420a8d470dd9 0x364006815d0e62 0x116422e87b90f56 0x1832006c02b0052) (w 0xb5a028cb9704f2 0xcc02c40559072 0x14423d8d8d07fe 0x323428785bf0b8a)) (q (w 0xd4400687e10ad2 0xa43d584590f72 0x1ee2006c02b08ba 0x343d584591b5a) (w 0x36015845d0052 0x402014c2c305b9 0x1cca015cafb015a 0x1c7408f871f0122))) (q (q (w 0x133c39984910e4e 0x14653982948067 0x1c7c4c881dd12d5 0x17842ff87df077e) (w 0x166150893080af 0x11a402b40699626 0x107c08b801b0bfe 0x18dc02c85e10bf2)) (q (w 0x343948c6d18a6 0x185428e8bdf0692 0x1642f0871f0e5a 0x5d2034c06906c6) (w 0x45c2ff87df1546 0x17e438f872d083e 0x22617482ef0bc2 0x24602c8a6d0972)))) (q (q (q (w 0x114421083ed00ad 0xc14048861500d2 0x15e02c8b1300b2 0x2c7a034c377061d) (w 0x23e2048c4050252 0x1642f080570112 0x15c56c873480af 0x1c7458982d505ca)) (q (w 0x1c9402c83d305c2 0x6a02bc0910dae 0x8ac4ee805d01e2 0x59403483150c96) (w 0x118c34681290dae 0x10ac02c871f0e5a 0x73c38e872501de 0x31ac20c84428037))) (q (q (w 0x17fc03484850d1e 0x1abc1d8834d0bc2 0x16438f872d0036 0x3bc215805715da) (w 0x10440e7871d0e4a 0x6c0e78d868037 0x6c0f787348037 0x6e22c805715da)) (q (w 0x6c39380f700b1 0x15c0fc803280af 0x6e00d872701de 0x65a019c2090c31) (w 0x178c26e830d07ae 0x16624880578bfe 0x2f6a00dc01b0e49 0x1cc4033842b16fe)))))) (q (q (q (q (q (w 0x1cd2034c5f90036 0x1a400d87310342 0x1a40e489cc80d3 0x35ea034c01b0e62) (w 0x17346078a130b12 0x1a439381a90de6 0x1c92044c01b0e62 0x1cc4033871d0c92)) (q (w 0x1c9c04487350036 0x14439a406980d2 0x1cc4033871d0c92 0x14603487250036) (w 0x16ec305827515e1 0x12842eb82990b6e 0x144393845b0d4e 0x14600d873100ce))) (q (q (w 0x12ac39a85c10fd1 0x1cc4033871d00d2 0x132402887330036 0x1440d4872700d2) (w 0x195200dc01b0e62 0x16cc137405187ae 0x1862034c0c3111a 0x1c8a025c3130096)) (q (w 0x22f200dc01b0746 0x2012044c2f302ee 0x9fa022c8bd008a 0x33144db40918c76) (w 0x24e24482c31986 0x3643f584b101a5 0x6c39240b18542 0x3bc03387e28037)))) (q (q (q (w 0x2ee3d7809d0f3e 0x16ec2148235067d 0xf040d8883b0a52 0x270c39d85930ede) (w 0x21ec22c84011afa 0x17b454987130942 0x27401840c380ce 0xc1403e40d3885a)) (q (w 0x224410081c681d3 0xca405a88051286 0x3bc06c85f9048a 0x2ec06180e901a6) (w 0x2ec04c80308177 0x2ec0338a928177 0x138c50940bb9aaa 0x1ebc42583b90992))) (q (q (w 0xbcc01940c38e06 0x15ec25c83e28067 0x122448240d387b2 0xe6248803881d3) (w 0x3f63cf809d0f5d 0x15143fc80d701c5 0x40634a818b0a82 0x286a03ac2ed00e9)) (q (w 0xdcc1be84ab0b1a 0xd3c2eb84d90ffe 0x11ec2db85ef03aa 0xf944d288c3018a) (w 0x62c092870302c6 0x4362b48bcc818b 0x152088c94700ea 0x4341f284e30806))))) (q (q (q (q (w 0x170a086c7030ad2 0x2d441e7800706b6 0x35c30384e70ade 0x117c2eb85b70822) (w 0x1c4c983c6800f 0x40427a845f0822 0x1e940e6810d0d2a 0x2652003c18b01ae)) (q (w 0x30742088bc7151e 0x8b402d86e308be 0x62c0cd819d043e 0x2ec3ab8007027e) (w 0x1e943d1854102e6 0x9d4305410d81ae 0x16ec08689c10942 0x265c22f85d70b6e))) (q (q (w 0x43606b87a5039a 0x290443b88c31ab1 0x734003840300aa 0x15a41f284a109c6) (w 0x1c0c30882ed021a 0x5cc0c580bb0eae 0x1e06180d70f4a 0x1c061c02f0035)) (q (w 0x43614c85dc800f 0x11ec21e86890f1d 0x30142b483e50a2e 0xb0405a8037027e) (w 0xde0c58305021a 0x10f4088855b0f5d 0x145c28885b90bae 0xc1f285690e06)))) (q (q (q (w 0xdc0c580070f42 0x1ebc03a80c48223 0xc381800d0ab6 0x44401b80070f42) (w 0x6c19c8a88806f 0x22dc1608075806e 0xce203ac13f00ea 0xdc00d85dd101e)) (q (w 0xce41cc8480818b 0x6c062843f101e 0x1b32062c075006e 0x333c23681b302fe) (w 0x91c0a882df0b7a 0x44638183390902 0xdc00d807515ca 0x31408882c1018a))) (q (q (w 0x1d601b801b00ea 0x333c0978b3703a9 0x17bc2f8856f0ae2 0x6c381860b0c1e) (w 0x12d438b40c5806e 0x13645408ae701aa 0x120428d809f0156 0x4943d382c10672)) (q (w 0x1d43c780370036 0x31423d80070f42 0x194c097409f8562 0x16fc2f78575018b) (w 0xac404f87a3134a 0x14d204fc0370036 0x6c6ad87af0fe2 0x27c00387a1006e))))))) (q (q (q (q (q (q (w 0x1e1bd80750f1e 0x213415881290645 0x1af45ed40378942 0x1d5a03ac4a114e6) (w 0x9b204fc0bb188a 0xd0c097839b06fe 0x4742ae85b70bde 0x27c5558d710c16)) (q (w 0x2e8c22c84fb0226 0x1d43d784a10f46 0x20fc2558acc813f 0xdc18781210dc6) (w 0x213400d85df0562 0xbb404f8d69151a 0x1d5c25080750f5e 0x45c3ab40758176))) (q (q (w 0x163416b409f8176 0xc5410f85a300d2 0x1d5c38184e30806 0x1a615885690176) (w 0x16fc2f789eb0189 0x1343c78069151a 0x27c00387ab099e 0x82c3448548809b)) (q (w 0xac43818129016e 0x1e3c271847b0226 0x6a034c04d0942 0x2ec3ab863f006e) (w 0x333c5d5812e806f 0xdc094820b0aea 0x1a454685ef0be2 0xde381804d0226)))) (q (q (q (w 0x1c0c052823d1839 0x213427185751186 0x15a401b8aab134a 0x13603e87ae806f) (w 0x6a034c1bb0035 0x57400d409f8496 0x31628582a0814b 0x1eda088c8890035)) (q (w 0xf344ba89d11652 0xbfc31085f30e0a 0xfaa08ec5830ba2 0x1f5c147812d86ba) (w 0x3641d6804705ca 0xea2097c5d10b06 0x16b448e8c7b07c2 0x6dc0fe81308297))) (q (q (w 0x39c18a803f061e 0xfe05a82c101da 0x20e24184930105 0x1b8c37680870dc1) (w 0x53e09286e48263 0x5462af83bb0735 0x12c4611802b0739 0x178c30084d9076e)) (q (w 0x46400d84dd0bfe 0x2f04001402b8922 0x5761f989be82b3 0xc7c1348ba30b46) (w 0x2ac2c3827f053e 0x4ec0758bd70226 0x4f42ea841101b2 0x57417e415f88b2))))) (q (q (q (q (w 0x74a0aec61b175a 0x19400b815d053e 0x1acc2bb810502be 0x8fc09e834d08b2) (w 0x6c19886ab0baa 0x17e419d81cb14b2 0x1b2a032c6cd01b2 0x1bdc0b989331116)) (q (w 0x35c033845f0d9e 0x1b3406c80650e26 0xcea032c33b0036 0x8640324105827a) (w 0x2ec36281050aee 0x4161a6833b0396 0x116434683fd075d 0x44c176804a82bb))) (q (q (w 0x178444b847b02ba 0x41437b82c90822 0xcec0e585f90aee 0x1e243c2404b869a) (w 0xcec4df893315b2 0xeba0aec459020a 0x5745ed87830982 0x57622c834d0676)) (q (w 0x43430582751381 0x265c01785b70b76 0x3bc250871312b6 0x574365804b0e2a) (w 0xcec08286cd08b2 0x192025c33b027a 0x21c38982a1005e 0xcec366804b0d72)))) (q (q (q (w 0x1b441a187f4805f 0x8e2025c6b9005e 0x16bc4d7807b18d6 0x142438681e30abe) (w 0x51c5df86fd0df6 0x9fc158802a80cb 0x3bc362806505ee 0xcc435580670f0a)) (q (w 0xcec09d8a590686 0x1b3401786d10d66 0xaa032c04b0316 0x1aac07786c50592) (w 0x12c0c586cd0662 0x19437b802f0da2 0x1924365402b8676 0xac389845d1266))) (q (q (w 0x12c19d80650dee 0xae366802f0da2 0x1c406c8847002d 0x296412581b500b6) (w 0xac00d833b0272 0x19601786d10d9a 0x364075805b0369 0x4941648ba7043e)) (q (w 0x3bc36280650dee 0x12c19d813914b2 0x6c366802f0da2 0x2e6438c40658056) (w 0x16c43686f70c92 0x1b3401786d114b2 0x1c4c015801b0096 0x1b3203dc33b00ca)))))) (q (q (q (q (q (w 0x1bda03dc07b160e 0xbc36880670c92 0x19438981058d9a 0x49403d410d8676) (w 0x1c6443482970d7e 0x6c0328713021a 0xbc368833b0056 0x35b45cc87128057)) (q (w 0x414032c719135e 0x1ee19d804b0056 0x1ec3c28a631ad9 0x12c366802b00ca) (w 0xae01786d10676 0xac19d813d0095 0x11ec5d086d08057 0x16ec3658443169a))) (q (q (w 0x1c4c22e895b1266 0x1bdc01586cd0f7e 0x1ae415086cc805f 0x1c4a017c6c5005e) (w 0xbc36287bf00ce 0x1b1407786cc805f 0x12c033876e8097 0xbc1d083ab074a)) (q (w 0x3bc22e876e8097 0xbc1d083a50756 0x173436540658d8a 0x11ec10a8ba10bae) (w 0xcfc01580650886 0x3bc3b7804b0d7e 0xe941d583a10d8a 0x1b143ff86cd005e)))) (q (q (q (w 0xbc1d583a1074a 0x12e1508760805f 0x38a032c2a10489 0x4840a7407b84da) (w 0x41622c896881c7 0xa82086c9990875 0x342ad413998aa 0x4f607780988277)) (q (w 0xa820a7c54d1881 0x153c455410f821e 0x57e2a6864482bb 0xd20b2c3330861) (w 0x14fc5a540358666 0x23620b808c82cf 0x34a02ac60500a9 0x90400d40d386be))) (q (q (w 0x55e0ab801a82df 0x6a0b8c2970035 0x93400d41758506 0x5ee11b801a82ef) (w 0x6a038c0710035 0x56c00d406b80d6 0x5f60bf801a82b7 0x6a0bfc1810035)) (q (w 0x1bc00d41818306 0x60e19c801a80df 0x6a0c2c1b30035 0x62c0c3401b8372) (w 0x5a60c58168830f 0xa62039c18b00e5 0x3440e0418b8316 0x67647686ca8333))))) (q (q (q (q (w 0x144a0cfc55d120d 0x1c452741a1814a 0x6a6109818680e3 0x14ca0cecc890339) (w 0xd042c189af067a 0x2bcc01741ab8d96 0x6ae2e881aa8363 0xe1403983cf0119)) (q (w 0x117c0c1838f16ba 0x6c401589970822 0x4d4432407381ae 0x21a40c1808d824a) (w 0x19c35f86490d96 0x1aac19880730da2 0x1b2a0d9c1b1005e 0x117435f89331612))) (q (q (w 0x6cc35c802f00ce 0x6cc03986d08367 0x52a039c6cd0f0a 0xa2c1478259040a) (w 0x1b3c19e819c8297 0x143c2a181370aba 0xd0401581a10a26 0x1b4424480a10362)) (q (w 0xbc3668073010e 0x6760d586ca826f 0x1acc29f86cf16fa 0x28404386d1026e) (w 0x83a09bc6cd00e6 0x1afc25584590822 0x298c6ce832f0da2 0x1b3409b86b901b2)))) (q (q (q (w 0x1cc29f86cf033a 0x27c0ba832c8343 0xb9436886bf0256 0x6743bf8a631b3a) (w 0x29fa0d5c6cd0362 0x7c5eb416582ca 0x6ce36681b11296 0x19ac155803517ad)) (q (w 0x194433b81650366 0x1aac198868f0cb6 0x13d41da81370362 0x1b3c06985e102a2) (w 0x1b3401781a10356 0x12dc18140d380e6 0x34e36680d30842 0xe441ae89e10da1))) (q (q (w 0xac21080d9123e 0x59609b86b90d9a 0x1b4409181510b01 0xd74038801713c2) (w 0x16b42d9825b123e 0x4dc35c802b0d56 0xbc0d586cf02ca 0x6ce36680d900e6)) (q (w 0x1fec4bf80350045 0x278400b86d10246 0xcc41ae835f00e2 0x1ae40d8802b0d56) (w 0x5e416c8165026e 0x1b3c06c81b3051a 0x1b3401781a10356 0x5444548166802f))))))))) (q (q (q (q (q (q (q (q (w 0x25dc2fa845707c2 0x1aac19880d9002e 0x6ac36780d302ca 0x1cc366802f0342) (w 0x19d4521828e802f 0x8e06c817313b2 0x1b3c2c185d10759 0x1b3400b83410046)) (q (w 0x31ec636814a8047 0x1b3a015c5e105da 0x8c36580ff0efe 0xd600b80730d9a) (w 0x1c6367831b0d99 0x34e2af849711d9 0x22ec0a18677142d 0x34c5fe865b0ac2))) (q (q (w 0x1c45fa8a6d0972 0x3fc01a82f305e2 0x68400b80230d96 0x1b3401786ab0662) (w 0x34359813700e6 0x6200bc1370d72 0x27c034402382ea 0x1a344b48cb0805f)) (q (w 0x116420888171516 0xd63dd830500fe 0x2d41608505007d 0x5d4193403f822e) (w 0x5bc0bd81d480e3 0x48e2448cc280e7 0x1d620a5c0870599 0xb9452f4151823a)))) (q (q (q (w 0x151464487b082cb 0x14da0b3c0d70f72 0x9f20bcc36d0302 0x114a0d0c445112a) (w 0x288a0d5c45507b6 0x6c61138a191956 0x27c0d9c2ff00e1 0x6de14287ba836b)) (q (w 0x181c16b83c307f5 0x6e62f6856f170e 0x5e20ddc80f0eb1 0x55c03441798b06) (w 0x13e0be804f03aa 0x21d2034c00d1675 0x2ec3aa417f82fe 0x3ce47180f28383))) (q (q (w 0x6120e1c58313a2 0x1304276404f809e 0x2c00b41c78932 0x100c005c0150022) (w 0x64404f89d112ea 0x131c00540118b06 0x1314005401583d6 0x41420881c709de)) (q (w 0x54277410588b2 0x22cc3aa401592d2 0x6e60dc800a838f 0x7ec1448251120d) (w 0x198c1758313044a 0x2ac426e83d70caa 0x246c50e84d9086a 0x72e09284890df2))))) (q (q (q (q (w 0x1da4248889f00ad 0x3a4111843680af 0x3a624480bd042e 0x1e720e6c1a70015) (w 0x820e7c1c115e6 0x33407341d18ebe 0x19f40a940cd958a 0x124c0f085030696)) (q (w 0xa4013826b10f2 0x1eec05e82c311aa 0x3a403f4027850a 0x71c04b875907d2) (w 0xa62ea8adb0d46 0x15e3aa811f00ad 0x69204bca7d1815 0xb940d340298052))) (q (q (w 0x244c2dc84a71682 0xac445b813f1a06 0x3a63c88963104e 0x820a9c2c90d85) (w 0x2843d381a5958a 0x2420d3c0a10f42 0x145c28883430b8e 0x32ba0e9c55d0123)) (q (w 0x4cc27141dd8872 0x1fc1b084c909e2 0x69c11f81c702a6 0x4da0d3c0290142) (w 0x4de0098009001e 0x2e720e3c7cb0041 0xb20f5c489121e 0x1e8a016c9110686)))) (q (q (q (w 0x43c05841ef8a7e 0x2c40f787a48163 0x4ec0f7410f9086 0x7be09b809d04da) (w 0x72c3da8beb0f41 0x43c562807f09fa 0x43e0d3802903de 0x1d643af87510041)) (q (w 0x1254016410f821e 0x7bc052807f08ca 0x21c121853f0f46 0xa601481a7021e) (w 0x29f202bc0570f39 0x1b1c6058cab1b32 0x2cc4fe88a301d6 0x20a408b8b81015a))) (q (q (w 0x1da43cb875501b2 0xa601487950f1e 0x74a059c0870061 0x10bc1a3410f8562) (w 0x2b1405e807d0836 0x1e3a05ec029060a 0x73c05e87911b5a 0x2f605e8029060a)) (q (w 0x2b1c4ba84cb0015 0x2cd42b582e30b16 0x4dc37f41a78d32 0x27c0d381b4826f) (w 0xa609b8029017a 0x304c63283690135 0x1744150807f115e 0x9a04dc0290b06)))))) (q (q (q (q (q (w 0x1d5a013c09b1662 0x9e01387591a5a 0x70c4718a050c41 0x9c2c185d10822) (w 0x26a2013c1370052 0x17ec26a85df0956 0xfdc2ae807f0912 0x4744e8859f1196)) (q (w 0xa409b809f0b06 0xa40138011004e 0x26e2e88a06804f 0x5ec3d4853102c9) (w 0x15742d0821f02de 0x12ac1eb84bf17f6 0x236c26c843507ee 0x160c5628611024a))) (q (q (w 0x1fa05ec4891922 0xa401381370a96 0x754130819c82cb 0x14ec053817f15a2) (w 0x184427c803d014a 0x2f201ec1790ba2 0xa409b85f90162 0x2c43ab40a782ca)) (q (w 0x12ac09740a7814e 0xa405387a11712 0x180415881b2814f 0x167c03f855d0912) (w 0x27c2c1811d021a 0xa42e880a702ea 0xee40dc40a7804e 0xf609b803c817b)))) (q (q (q (w 0x16742ae808703b9 0xf4538800b081e 0x160c0c880bd00fe 0x9c01485d1026e) (w 0xa40538011014e 0x250c69f8964804f 0x30ac25580b9015e 0x94c0978a6701b2)) (q (w 0x9c3b485190f1e 0x1cc470403d8052 0x13244ac88310136 0x26e0c885830ba2) (w 0x1e4402bc54b00ad 0x4dc014803d060a 0x4dc014809b004e 0x1e4452b812e814f))) (q (q (w 0x2744008811307ee 0x1d540ba809f089a 0xa401e878f014e 0x2122008c027026e) (w 0x8ec03f4027831e 0x215c1de814e8053 0x94c0498123136e 0x3940aa403d8586)) (q (w 0x122464d89b68127 0x136402884dc814f 0x1adc0538309086a 0xb9c56280e50cc6) (w 0x17e42448c9105d6 0xd94621833680a3 0x276434e84f5136a 0xb1c5d340af82e6))))) (q (q (q (q (w 0x1b205cc54500a2 0x2b141298daf0282 0x66c00f82eb05ce 0x1b618c854302e6) (w 0xb9c32c86310125 0x77c5d340bd85d6 0x66c00f806d017a 0x1e9c2a1831902e6)) (q (w 0xb9430882a10052 0x13f4001406d8022 0xb9c175803d00a2 0x47c558403d8142) (w 0x440368489007a 0xf6008806d0172 0x14601e82a100f9 0x26dc30080250311))) (q (q (w 0x10d2036c48903d6 0x241c06e897101f6 0x1b468b818917ce 0x17e42448c910c22) (w 0x31401280a10a8a 0x372036c0111242 0x115409c83670b5a 0x1a1c227834b0356)) (q (w 0x19b4338866f0cf2 0x1b40df81bd05ea 0x3142a18545004a 0x1f4050841b1242) (w 0x2b14308803d00a2 0x24ac3d0403d8022 0x150c3d9816706ba 0x2843d040518022)))) (q (q (q (w 0x2d7a01ec03d00a2 0x10442c18c9901e6 0x24c1c6807e8173 0x1e8c00f89f9006e) (w 0x27640cd80430b62 0xc640b988a50a4e 0x2b842bc85830486 0x2b1417287a70992)) (q (w 0xf4043807d0022 0x150c05c82428087 0x1fa049c011026e 0x66c01b81e103ba) (w 0x90c4ec81730f46 0x132457088310af2 0x24c02181d70166 0x4dc172803d010e))) (q (q (w 0x10e3d4803d8022 0x2ce64e88350351 0x215a05cc0a100f9 0x78c2fd40bd84a6) (w 0x45c18940dd8bfe 0x396050807d007a 0x10e072804300a1 0x3940288543038d)) (q (w 0xa22079c011158a 0x32740b68aa5033e 0xbfc6a181cc81f7 0xd0c07d875b0d3e) (w 0x1f415080c50912 0x14402180f30ba2 0x3942a2803d026e 0x150c121403d8022))))))) (q (q (q (q (q (q (w 0x10e01e80e50022 0x10c079c0b30f45 0x151401e80870126 0x58201ec01101ca) (w 0x1a8435b80a70616 0x122448d86610c6a 0x10c27e831c8087 0x2d042558b0a8127)) (q (w 0xac468d82d703fe 0x29e050813712c6 0x1fc05381590f45 0x440db87a50f4e) (w 0x24a053c0b90142 0x3244050822d0442 0x24e24484250bf2 0x17e42448c910349))) (q (q (w 0x29e05080a70f42 0x109411682210085 0x1f2c0d240438912 0x324a05cc0110a86) (w 0x31403680250312 0x142012c07d1242 0x152a036c0a70172 0x1fc05986951a92)) (q (w 0x1b428c81370052 0x1f2053c0110142 0x4401e80a70126 0x24e05087a10142) (w 0xa8428c80f30051 0x44049854500da 0x109402180248053 0xa42fc84891922)))) (q (q (q (w 0xf404981950a8a 0x9604980510022 0x2bc2d383451529 0x1a5420b8b5f0486) (w 0x1fc09880370202 0x175411682210f4e 0x21c01e821f0c22 0x21c03e8011004a)) (q (w 0x21c03e8153004a 0x3a43c94025804a 0x943cb80111782 0x2e1c07a800a8053) (w 0x2814099825d055e 0xa41b0824905ae 0x1e5409b85ed197a 0x296c3fd4029804a))) (q (q (w 0x6c4397403d82e6 0x10c01e86368087 0x2f9c3b487970466 0x9400882d902e6) (w 0x1e54014879d024a 0xa6012878f0f22 0x5cc01484ab17d9 0x9400887950f1e)) (q (w 0xb94160818c8053 0x327c206403d96f6 0x2f40a381450f26 0xf43ce8c370586) (w 0xa401287970f1e 0xc1409b80570022 0xa601480250f22 0x7cc14785791859))))) (q (q (q (q (w 0x940b9878f01b2 0x1e3a01ec0110052 0xf43ca84c9025e 0x1562014c029004a) (w 0x834497800b0816 0x160c2e880b3030e 0x32241b48835193a 0x150c3ca85450f26)) (q (w 0xa601280110052 0x2fb40f982ff1719 0x150c0b9878f01b2 0x4401487550f2a) (w 0xa43014011804a 0x14f422b4029804a 0x1d2425585bf17da 0x174406c80291472))) (q (q (w 0x943c780110b06 0x9624e800a8023 0x2b14014c2c900b1 0x3c00b403d824a) (w 0xa2004c0130012 0x5fc298400f823e 0x242c18a5f008e 0x154c2a78c7a8027)) (q (w 0xbcc104861c8053 0x6340228b028087 0x1772023cd9b05da 0x27fc3cf405182e2) (w 0x166004881880af 0xb5a036c0090ad5 0x244e740938012 0x2be0048710814f)))) (q (q (q (w 0x29ba059c0090d3d 0x2422640b98012 0x3160048cba817b 0x4ea072c00909e1) (w 0x2416f40e98012 0x3d600481f481e7 0x20207dc0091409 0x241ca40818012)) (q (w 0x15600480548203 0x69a086c0090265 0x24039411d8012 0x13e004804e80e7) (w 0x1f82004c0090135 0x127c005409b95e6 0x2ec56087b8823f 0x1eac06c809b0ec6))) (q (q (w 0x104422c80148137 0x48e1d187aa802b 0x26c098c0d911fd 0x724549409b8f56) (w 0x4cc27d898a8267 0x2cc58c8a388267 0x179450f40b385fe 0x1284549413790a2)) (q (w 0x4ee00387ac8273 0x1be037806b002d 0x2e6a0a0c37b0135 0x24cc3cf41459096) (w 0x223c3d0414788be 0x1d5c3d7805108b6 0x14604d813b00fa 0x2d404d838d0275)))))) (q (q (q (q (q (w 0x4ea028c78f00a2 0x177203ec09b0406 0x1e8422d809b0316 0x1440a0830500fa) (w 0x4ea028c09b0f1e 0x14604d8051078a 0x1d9c03ec4b30a19 0x1d643ae893301b2)) (q (w 0x14406b8067103e 0x259c00541418136 0x16ec4fd8411159e 0x53e22d8b670942) (w 0x26c0a089cd0382 0x81c028409b95e6 0x4c4028409b8136 0x265c18040518136))) (q (q (w 0x5a04dc2f91512 0x4c620a8b4f14c2 0x50604e81c10601 0xdba098c35d0261) (w 0x31420aac3850b86 0x21f41334045808a 0x58613687d082b3 0x11a0b2c0bb0ead)) (q (w 0x1e72023cd0d01a2 0x5943d641678382 0x5be48487ba82cb 0x23a0b8c7730ec9) (w 0x23e02881730cae 0x5e644881df1091 0x2242012c4a50049 0x2d456080bf0596)))) (q (q (q (w 0xae413340bf84a6 0x1dd455f417f84aa 0x5943d04187816a 0x3b44a88c0a82cb) (w 0xbb402288c881db 0x25440cc87f6808b 0x46405f817f030e 0x40a05fc84904a6)) (q (w 0x2884078848f00ee 0x46406680ed0c8e 0xbcc04485e713ca 0x2fc0e280330086) (w 0xce0268165016a 0x4fc0c281770dc5 0xc4c09080df1092 0x5b41598045119e))) (q (q (w 0x2324686829b02b2 0x1442ea825305da 0x2d02021c033060a 0x1ebc5bd82e50116) (w 0x412022c7a5060a 0x6ec3d7801103ce 0x10c3d287ad008a 0x1e9c0288033060a)) (q (w 0x14a019c397158a 0x5e2021cad10b1e 0x11a019c033016a 0x1165628253019e) (w 0x21243d1813f1b15 0x46c023c0b51776 0x14c010878e80a7 0x1db4019804502ca))))) (q (q (q (q (w 0x1440b0811b0f4e 0x1ebc0238010808b 0xcc02280510236 0x2f5a022c05102c2) (w 0x2d406c8943004e 0x9e02280330f5a 0x412019c2e51769 0x25446004045902e)) (q (w 0x5fc0bc80d501a2 0x2b1405a8ac10232 0x1343d3825301c2 0x4f407e4047804e) (w 0x14402380ef0022 0x1943d34047901e 0x1de00880fc80a7 0x59404380ef02cd))) (q (q (w 0x203c0288089850a 0x28c6054047808e 0xb6407c8115003e 0x212444887fb17ae) (w 0x1a43d68787016a 0x23a00fc0510a32 0x7c3c3851900d2 0x11c013879d00a2)) (q (w 0x7c216807e803f 0x36b43d6401f808e 0x1140084027808e 0x9c01f87bb00a2) (w 0x7c3f287d90f0e 0x443cf401f808e 0x560958014804f 0x2f6a00fcaf3003d)))) (q (q (q (w 0x47a01fc00b0932 0x345ed8a710932 0xc43ab40458992 0x1461d18790808f) (w 0x11643d78af90dc5 0xd4c00b40698822 0x116403789951392 0x23e10885948117)) (q (w 0x9ea040c01f0101 0x302a051c25f018e 0x252431b866105aa 0x7409a88a3015a) (w 0x2d608b8b8101d6 0x329a051c01f0145 0x108c5f38bc90356 0x364562868511e2))) (q (q (w 0x3361db815e817f 0x25606c809517ad 0x30cc0f98a4317d9 0x43c47640cf82e6) (w 0x1e3a016c01f005a 0xa401040d1801a 0x1f7401040df81a2 0x4406880df01c3)) (q (w 0x1e7a068cac5001a 0x15a06fc0110c92 0x37c04e8d6b16fa 0x15e00680d10022) (w 0x213201cc00d0071 0x1d5423d80390d32 0x33201cc01f001a 0x294c26c84dd095e)))))))) (q (q (q (q (q (q (w 0x225c47681e30232 0x443cf84fd0bc2 0x3419440cd801a 0xe406640d1803e) (w 0x343aa80d10f3a 0x2b1402b848b0073 0xe46488020819b 0x860668ac500ae)) (q (w 0x2b1402b81d10071 0x8600f80210202 0xac400f88c10121 0x7c2f080a5112e) (w 0x225c16384608073 0x48c3cd4057824a 0x8600680210123 0x174c07d810d0399))) (q (q (w 0x3f2066c01f0ca6 0x1e74074813b0c92 0x7c033800d0eaa 0x37e150813a81a3) (w 0x1e7a068c02101a2 0x340c18869095a 0x12ac46c40e9803e 0x10542df85eb018a)) (q (w 0x227c46986e1019a 0x289c3cf85cd0922 0x316006875501d2 0x21a419284890071) (w 0x7c03380c50306 0x122437c80568073 0x1f7404687ae80af 0x19c062803900ae)))) (q (q (q (w 0x188c01986e280af 0x33405385bf0bd6 0x28a41fb84ab197a 0x49403380c511b6) (w 0xce02b85cd0072 0x32c13f837d01e9 0x171c053862302c6 0x2ac0668cbd0b7e)) (q (w 0x106c46c84330956 0x15c2e689330066 0x7c03380c50912 0xe61d187568067) (w 0x2b1403380c50066 0x9ca010c0d10042 0x7c0d74033803e 0x23600f827e80af))) (q (q (w 0x31a053c01f0501 0x7c13a40ab803e 0x31e00f80c8818b 0xa42064c01f04bd) (w 0x7c03640cb803e 0x24e00f809280db 0xeca066c01f06c1 0x7c00140d1803e)) (q (w 0x2f600f80bc8007 0x3212054c01f0151 0x7c26140e9803e 0x39600f80e481db) (w 0xfc2078c01f01e5 0x7c2e440f3803e 0x6600f801881eb 0xe6202ac01f00a9))))) (q (q (q (q (w 0x7c0c140f9803e 0x29600f80a481f7 0x56a07ec01f02e9 0x7c0ab4101803e) (w 0x8e00f80228207 0x472038c01f00e1 0x7c0d0410f803e 0x7e00f804e822b)) (q (w 0x1e82027c0570101 0x8402840578746 0x46e01087a1001a 0x271c2a780830059) (w 0x84562800d05b6 0x25b43cd402185da 0x87404c8036805b 0x1182041c00d0022))) (q (q (w 0x21c01080a5022e 0x178415b854f059a 0xbb4041807f138e 0x46c0068011043a) (w 0x51c47e8c1c8043 0xdc549809d022e 0xb201bc00d00fe 0x8401b80c3001a)) (q (w 0x279c3c7402d8236 0xb44b682ed04ae 0x46c0108037001a 0xde0068090805b) (w 0x51c041c9330451 0x3401b845f028a 0x8608d8021005a 0x1d54016c0fd0101)))) (q (q (q (w 0x8740a58046806f 0x34ea023c00d0022 0x1a8c3ab80d9016e 0x1e6a048c00d0eaa) (w 0x11c03387ab12f6 0x24400680bb00fe 0x1f82006c11b0042 0x37c549402185f2)) (q (w 0x111c0b3404780fe 0x266013879a8123 0x2763d580110f5d 0x29600880870f79) (w 0x11e03f8077008d 0x2754332851500c1 0x10432e863501aa 0x233c01481db056a))) (q (q (w 0xa61768899061e 0x340928003158a 0x5a020c7a10eae 0xa2030c0ab018e) (w 0x18dc0424029822e 0x1de08b87071272 0x1c205bc0fd0221 0x29a05dc0db013e)) (q (w 0x29e00b80c70202 0x29a063c0ab0229 0x60405b40a781ea 0x213c01940d580d6) (w 0x2ec02c81030ae2 0xa019c0db01fa 0x2d940604059801a 0x27c2ae855f0b42)))))) (q (q (q (q (q (w 0x27a41fb85fb01ba 0x464220849114a6 0x1e9c3b687ad0bc2 0x1043d187a10006) (w 0x1e840018033001a 0x2bd2020c00d0082 0x1e205dc6e501c6 0xdac00b4079845a)) (q (w 0xa843248170802f 0x36e32487628183 0x10406d80f70181 0x3cc1c084488183) (w 0x1ac03780610852 0x6e078817b0036 0x3a2035c6490ec9 0x10406c84b3057a))) (q (q (w 0x1ae060804100d6 0x1ac060c0f70081 0x36e2b8816880d7 0x38e3b180ef0ec9) (w 0x15430480db0119 0x344222802507fe 0x8c3f04055801a 0x3fc3e840238066)) (q (w 0x1f43e740338fc2 0xcbc06c803301de 0x1ac01184b301b2 0x643f040238082) (w 0x8e06080228033 0xa843cd813d00fd 0x10407b80230082 0x1f1a011c06b00ce)))) (q (q (q (w 0xce00687c5054e 0x36c405d80ab0261 0x16dc2dd85bd00aa 0x26c22e895b01f6) (w 0x1ee406b87b305da 0x8c3dd804102de 0x154033875880ab 0x8c020816f0f72)) (q (w 0x1f345ec802a80ab 0x1ec406c82ed1056 0x3402080230eb2 0x5b40c9402b80aa) (w 0x14fc04a805b016e 0x10401180d90f62 0x125c67c406b801a 0x1dc43d888970fbe))) (q (q (w 0x3402080230f6a 0xac406a80a680fb 0xcbc1c982f300fa 0x1ac3d9831b0efe) (w 0x15406c802b01fa 0x1ae01187b90082 0x1a440a18a1101b9 0x2fa03ec5450cba)) (q (w 0x1fe06c8939003a 0x25402f8063017d 0xe4c17984b900fa 0x1dc418d877f065e) (w 0x1546c985e10f6a 0x3fc3d987b101b2 0x1ac00680230082 0xac03380230f72))))) (q (q (w 0x8e011804100a2 0x1a52015c00d0f45 0x8c3e38033029e 0x68a020c2d3001a) (w 0x543c940518a86 0x1043ad802b010e 0x1d6a015c00d0046 0x1f140118041009e)) (w 0x15c00d0056 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139649050722388),(1,125350835830825),(2,563005484933161020),(3,16980582486),(4,140203236532264),(5,14631420108),(6,229),(7,68725986836545),(8,17114497145),(9,77078097838970447452274728),(10,15101239489),(11,113812809334916),(12,1135043458492727420),(13,9335043410325392375848),(14,2147663877),(15,6863017554519419576360),(16,138546787582048),(17,1835135),(18,139103053717710),(19,116556689252436),(20,69823418081320),(21,1040484),(22,15101075496),(23,869295894159228968),(24,1013426477343907926),(25,16644014180),(26,138551418126432),(27,1013426470028574760),(28,12885598272),(29,1139536058171293783),(30,8389402689),(31,1013431976244920524),(33,140203236384958),(34,140204645818581),(35,116556689277013),(37,68177841807427),(38,8456421440),(39,16711950529),(40,4686017986907825774633),(41,8322490475),(43,15033172053),(44,6510264361),(46,144294180267732053650733324581469654499332),(48,14295408774),(50,68177841971287),(51,2040001),(52,1013427022603141136),(54,12953559214),(55,9799016488),(56,869299194305052712),(57,12483698728),(58,1139534415078039638),(59,3911092585882997563410),(60,468410098126209041),(61,139103657689190),(63,218258896920608),(64,15101075640),(65,1121515062927482965),(66,1819512527936364576),(67,123703179010133),(68,1139478883566616640),(69,1040455223276093480),(71,1144045712428351665),(72,4564067085786252907372585562046502),(73,16980091054),(74,69827377684488),(75,1338799984181665028756208254763012),(76,136353669955668),(78,136353669955670),(79,12953460776),(80,6980034645),(81,117110337732755),(82,7821987007332795211861),(84,117108324352147),(87,1139534415078260870),(88,53332153114664),(89,1148554259925049464),(90,37782842964550243961864214),(92,1148553160883306641),(94,140200686059680),(95,1787976883573407748),(97,16711950376),(98,12685090965),(99,534854480019640028915823517818),(100,1466515),(101,16980091067),(102,17114833069),(103,9408307908583805493270),(104,118761551708293),(105,69827377799245),(107,2040039),(110,68727664771117),(111,16711123029),(112,1143983581094912066),(113,9150544432842005995584),(114,140204712902876),(116,139104932593728),(118,135802304004260),(119,139102516093015),(120,16980345006),(121,120960776315027),(124,135802035404948),(125,16711622696),(126,12953526312),(130,140202833780896),(134,17114456236),(135,140200686100656),(150,140203235270695),(151,140203236507735),(153,1139547060267819128),(154,68723839295520),(155,20771337609744868921526411570994069548),(156,1139547060267884664),(160,1139527260400443456),(162,136904298184790),(164,53332152754193),(166,3984965149814423920645),(168,1148544913605656640),(169,8389304385),(170,1035946675511345348),(174,33551455035463848864268334),(176,126452159684710),(179,1013426472713093184),(181,4686035996358533046294),(183,1008874494372872279),(189,11879702568),(190,96218475716648),(203,68725987065921),(213,47834259382294),(214,628949710770138119617751187660),(236,468429893160804397),(242,32038969482761920705634310),(244,136903760986196),(246,38085074315868360040349718),(299,116556286443604),(323,4058752127208035762239),(342,51682885484566),(358,116556756361300),(361,8523849793),(364,57181517570055),(392,31435871794158843229233184),(402,17046683733),(407,1040401339219894294),(427,972891882009133078),(435,1468229558850871302),(440,936844940499099784),(456,53332421566486),(465,712789),(468,4095636594410358423596),(474,4686036001857030864941),(488,4686036001306335232022),(500,8486529200182671515712),(516,123709958037709),(540,105561505579069),(544,8389402704),(570,131400163369025),(606,1135037963283595461),(650,32038969482772916761436166),(662,477417848747401238),(675,8781663611061588770958),(691,32038969451239472898416646),(697,1071971074282225837),(703,1648378493358686254),(791,1769950938648330244),(801,140200686092433),(832,563007134804615245),(840,14610298737421724516418),(843,3837386693622905561120),(849,1117016416874659904),(867,3911007016940120309782),(878,136354073288824),(912,252559716987521837668862312452),(959,127002116546622),(993,123709353934984),(998,47833453936662),(1003,5839044670),(1021,5838733332),(1022,140203706269907),(1041,1116981226327769152),(1044,6912925703),(1045,69826370871318),(1053,123709354033357),(1066,563005484933021741),(1076,17114800312),(1105,35737282281494),(1138,1135037963283595468),(1142,69827377856604),(1147,22542136033297),(1155,68726725247027),(1167,5839142982),(1171,8389402718),(1175,1148553160883396798),(1177,17114800344),(1188,5838544903),(1196,1148553160883421371),(1197,16712122581),(1205,8389140528),(1217,127001042673703),(1227,16711950520),(1251,69827377872958),(1254,138555177050236),(1263,13959553073),(1266,507923),(1278,222655533981702),(1286,16912310332),(1309,32039854998555396720312336),(1310,68723839320096),(1337,140204712829133),(1353,139104865648760),(1366,15839535280),(1367,563003285842878496),(1373,6509740052),(1377,53330676203540),(1378,67),(1388,140202833731774),(1400,9335174021313602404500),(1405,14647106643979600658450),(1416,4362584124),(1431,69823350849558),(1436,9150598491986426708088),(1458,314468809833471633322033012780),(1472,4362256404),(1484,17114800341),(1517,123709958095061),(1526,6308945958),(1532,69826370846742),(1548,495453140527923222),(1553,119687567288493311217205314),(1565,47831507533831),(1573,2150175607069896720337864199553028),(1576,262474118076930293647676858374),(1608,16912310364),(1710,131398552559657),(1730,14942254549158953484309),(1737,69825095983126),(1742,127002116546625),(1752,56630687875113)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753631 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x279403b876d0051 0x8c3d680750f1e 0xa617687a70eda 0x1d5c17684391621) (w 0xc2014c7570052 0xa60118029002a 0x1d8a018c061015d 0x1c3d5404181d2)) (q (w 0xa401184cf0042 0xb4c0278756800f 0x8c01487ab000e 0x148c6ce8160800f) (w 0xbb45fc828f0fae 0xa600382d301b2 0xa341da828718a1 0xbc42d985af0c2a))) (q (q (w 0x1f5c48f845705e6 0x13e00380d90056 0x2524027835d0f85 0x38c027c09500b6) (w 0x8c01486a30ebe 0x2d9202ac0fd000e 0x11ec47680dd0abe 0x364c19780f30972)) (q (w 0x1164045877f0bc2 0xfa43af80e301b2 0x2b1402a80290d46 0xac003802301fa) (w 0x640714055801a 0x21c26781670112 0x1c02780228033 0x8c04080290ebe)))) (q (q (q (w 0x32421480c6809f 0x13c1f484590116 0x178401480230102 0xa400c8037001a) (w 0x1c011808700aa 0xa60998a928033 0x1f341478983138d 0x3641e840378f9e)) (q (w 0x36401b800705da 0x1c01487e105da 0x3f43b180298046 0x5f400d40378032) (w 0x4e454980f10062 0xb4c01184cf0042 0x1d8a00dc019006e 0x8c00c801b005a))) (q (q (w 0x158c0a6862e8033 0x5742bf83a90d82 0x12410285b104b2 0x2cbc6c9828f07b6) (w 0x27943eb882b055a 0x12c06c805105da 0xb4c003802b0a8a 0xd4071401b8032)) (q (w 0x21c26781670112 0x8600d80070046 0x5aa018c0150ebd 0x2fc01886910972) (w 0x254069805f00c6 0xac01180d91b26 0x841668ac5000e 0x1c01180870036))))) (q (q (q (q (w 0x6e01480198032 0x6400d80150ec5 0xe8c3cd401b8046 0x6600c80070036) (w 0x182a00dc0230186 0x8657884a1018a 0x844e6847511c9 0x256c2db85bb1076)) (q (w 0x8c00c89970822 0x277c1894021801a 0x5cc04882ed022e 0x273406f807b0a82) (w 0x8400d80d70056 0xa600c80230822 0xf2425e808f1559 0xc60d6839f02aa))) (q (q (w 0x117c20880290bf2 0x8c00c80d70c22 0x2392010c00d0042 0x1043ae883b1aba) (w 0x10444ad80670b76 0x6c2ea80d70056 0x3401180190042 0x117c20880308037)) (q (w 0x3401180d70c22 0x6c01184cf0282 0x1e00380190042 0x4400780450f61) (w 0x343d1803b0f92 0x2b143e28033000e 0x132c0724019801a 0x33408680250016)))) (q (q (q (w 0x1c3d7801b94e6 0x25c02e40218f5a 0x7456180ad0a2a 0x3ac17380d9024a) (w 0x19409286970d8e 0x8e06c853f1052 0x1f94011804502dd 0x2b14010800701de)) (q (w 0x11c04c40218032 0x1f8a010c0070042 0x1f840038a930036 0x8e01e80218042) (w 0x1c2fc80450f5d 0x940a98098804b 0x1c01187a10042 0x4d40ec85668047))) (q (q (w 0x25ac5c08a0d0622 0x17e427a82c9022e 0x2b1406c88290a7e 0x9601180190042) (w 0x4da014c4b1032d 0x1424882c910aa 0x28f417584910592 0x1ee2002c029155e)) (q (w 0x2b1408b8005008a 0x1f5401085f90032 0x1c01180250fc6 0x641d180988033) (w 0x1eba00cc0070046 0x2c40524021800e 0x2d2011c007085a 0x3bc3f280d90fba)))))) (q (q (q (q (q (w 0x840118099000e 0x1eb2010c007158a 0x8e008800f0036 0x2b1401180090f41) (w 0x8600c87a50042 0x12ac5f6812d08ad 0xd9a011c0d9025e 0xa342d9891f0356)) (q (w 0x252431787210d06 0x3ac451801d015a 0x6406c81171702 0x1eac010c021158a) (w 0x2c0398572804b 0x10c4ac80130dba 0x136417284ab125e 0x4942e88491147a))) (q (q (w 0x1f3c2c1801b0fc2 0x1c01087e30032 0x2c1d182568017 0x2e00c8021004a) (w 0x1f8c00c80090f9d 0x1c010800b0f72 0x32c0bd801e8013 0x3e407680610126)) (q (w 0x243f280fb0bb2 0x45c002400b800e 0x1f7456289970f7a 0x1ebc3e480010016) (w 0x1c00480fb0f3e 0x2407d8869001a 0x3ec4348007064a 0x3f401740098012)))) (q (q (q (w 0x407e80a300de 0x26400380090ece 0x1e2c0704001800e 0x1d9a000c001000e) (w 0x1ef40038009005a 0x312a000c0070002 0x249c00e80ad0d02 0xb6408c8abb0882)) (q (w 0x364011875d07d2 0x34004875f0eb6 0x4562800901c6 0x1c2005c0070132) (w 0x4e04f810f05fe 0x24000804d0016 0x4c3b1400b800e 0x4004800b0033))) (q (q (w 0x2402287588017 0x134077800b0026 0x1c04c80090002 0x3f441180bc8027) (w 0x400480130ec6 0x4400c400b8016 0x4004800b085a 0x3ec43487668003)) (q (w 0x19c00380090002 0x1a0461140018002 0x2bec49380098882 0x3bc07387e5015a) (w 0x1f243c587dd0a8a 0x408c800301b2 0x2005c00d000e 0x10541ab401380f2))))) (q (q (q (q (w 0x36c41ae80130de2 0x1f4c3b3854102e6 0x1f8c06b806708ba 0xc06c81190016) (w 0x3400080070f92 0x1e2c3ee852c8017 0x1d9a00cc0070002 0x1ebc06c8019002a)) (q (w 0x1c00587bd000e 0x3c3ec80848017 0x4945618c3b13fa 0x34000800301b2) (w 0x249c2a280088033 0x38c3ad875f00fe 0x400185d50232 0xdc40364009801a))) (q (q (w 0x16c00ec643024e 0x1bbc08c841501d6 0x4001814901b2 0xb440f6401f801a) (w 0x28ec1db8601120e 0x11044938c9107ae 0x64004801f0922 0x2b1406c81490722)) (q (w 0x1c005800301de 0x2e02001c00d0002 0x36408b80851b0a 0x33c3d940098002) (w 0x3642a2800902a2 0xc3d887b50f42 0x34000800b158a 0x2602c80008007)))) (q (q (q (w 0x49400d80050fc1 0x2e643e287d5158a 0x16006800b0012 0x1bb402d84150039) (w 0x46406c814901d6 0x40058b990ec6 0x160018009000a 0xc0028b990f71)) (q (w 0x8b403440038016 0x1d43d682c9062a 0x1600080070f56 0x2b1402981e50ff5) (w 0x102401f40098002 0xc3c1728ad90992 0x1461d80090592 0x45cc81050226))) (q (q (w 0x2a40688016800b 0x42c08387fd0a8e 0x2ce456c85890212 0x2e6422c84c917b6) (w 0xc0058005020a 0x1b6c06c88f6800b 0x41408980150252 0x2c002804d0002)) (q (w 0x3062001c0070006 0x1b8420a80b90af2 0x7a406c81730026 0x173449985410eaa) (w 0x1e7c12b879300ce 0x1c0018099004e 0x272002c001001a 0x1c00280030746))))))) (q (q (w 0x3c02b80048013 0x140048ac501be 0x22005c0050072 0x3e003800b028a) (w 0x24007845f0105 0x2600280070016 0xc3e480110f89 0x272005c007001a)) (q (w 0x2c2a0800d8142 0x24003800500ce 0x32007c0010006 0x19c00587e30a8a) (w 0x140018009000e 0x2cc3e740018002 0x19c00780010022 0x90006))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  intro h12 h14 h15 h27 h28 h36 h44 h58 h59 h64 h76 h78 h79 h91 h100 h107 h116 h120 h122 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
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
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753631 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1140 21),(R u100 Z2044 100),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z334 79),(R Z1339 u122 122),(R u14 Z2333 14),Z3642⟩,⟨(R (R u14 Z692 14) u142 142),(R u79 Z1595 79),Z2557,(R Z3997 u107 107)⟩,⟨Z969,(R u100 Z1859 100),(R Z2830 u56 56),Z4093⟩⟩,⟨⟨(R u1 Z39 1),Z1187,(R u57 Z2076 57),(R Z3259 u128 128)⟩,⟨(R u1 Z417 1),Z1447,Z2367,Z3694⟩,⟨(R u12 Z794 12),Z1644,Z2610,Z4021⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1890 101),(R u120 (R Z2908 u116 116) 120),(R Z4124 u107 107)⟩⟩,⟨⟨(R u1 Z91 1),(R u120 Z1221 120),Z2161,Z3359⟩,⟨(R u14 Z477 14),(R u14 Z1512 14),Z2411,Z3820⟩,⟨Z894,(R u101 (R u65 Z1704 65) 101),Z2651,Z4041⟩,⟨(R u21 Z1048 21),(R u101 Z1932 101),(R u121 Z2940 121),Z4142⟩⟩,⟨⟨(R u12 Z152 12),(R u121 Z1280 121),(R (R Z2272 u76 76) u107 107),Z3524⟩,⟨(R u12 Z567 12),(R Z1547 u78 78),Z2465,Z3907⟩,⟨Z926,Z1783,Z2771,Z4074⟩,⟨(R u21 Z1083 21),(R u37 Z1972 37),(R u57 Z3106 57),Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1144 21),(R u100 Z2048 100),(R (R Z3206 u122 122) u128 128)⟩,⟨(R u79 Z346 79),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2341,Z3649⟩,⟨(R u79 Z756 79),Z1609,(R (R Z2565 u58 58) u178 178),Z4002⟩,⟨(R Z988 u91 91),(R (R u100 Z1867 100) u116 116),(R u120 Z2840 120),Z4100⟩⟩,⟨⟨(R u65 Z62 65),Z1194,(R u121 Z2100 121),Z3263⟩,⟨Z455,(R u21 Z1462 21),(R Z2379 u78 78),Z3753⟩,⟨(R u79 Z812 79),(R Z1655 u128 128),(R Z2617 u179 179),Z4026⟩,⟨Z1026,(R u101 Z1896 101),(R u57 Z2923 57),(R Z4128 u107 107)⟩⟩,⟨⟨(R u1 Z104 1),Z1225,(R Z2168 u122 122),Z3446⟩,⟨Z505,(R u14 Z1516 14),(R u79 Z2418 79),Z3825⟩,⟨Z899,(R Z1734 u36 36),(R (R Z2672 u36 36) u56 56),Z4045⟩,⟨(R u85 Z1060 85),(R u101 Z1937 101),(R u121 Z2944 121),Z4147⟩⟩,⟨⟨(R u100 Z174 100),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2285 37),Z3550⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1557,Z2483,Z3912⟩,⟨Z932,(R u100 Z1797 100),(R u120 Z2790 120),Z4081⟩,⟨(R u85 Z1105 85),(R u101 Z1986 101),(R u57 Z3118 57),(R u85 Z1105 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1159 85),(R u120 (R u100 Z2054 100) 120),Z3211⟩,⟨Z401,Z1431,(R u14 Z2345 14),Z3665⟩,⟨(R u79 Z775 79),(R (R Z1630 u64 64) u160 160),(R (R Z2589 u116 116) u122 122),Z4008⟩,⟨Z993,(R u37 Z1873 37),Z2850,Z4115⟩⟩,⟨⟨(R u65 Z66 65),(R Z1205 u56 56),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3321⟩,⟨(R u12 Z463 12),Z1500,Z2387,Z3794⟩,⟨(R u21 (R u1 Z842 1) 21),Z1659,Z2639,Z4031⟩,⟨Z1036,Z1905,(R u57 Z2927 57),Z4133⟩⟩,⟨⟨(R u65 Z118 65),Z1235,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3495⟩,⟨(R u27 (R u12 Z515 12) 27),(R u14 Z1520 14),Z2439,Z3868⟩,⟨Z904,(R u100 Z1752 100),(R u37 (R u21 Z2719 21) 37),Z4065⟩,⟨(R u85 Z1066 85),(R u101 Z1941 101),(R u121 Z3036 121),Z4152⟩⟩,⟨⟨(R u100 Z186 100),Z1322,(R u101 Z2304 101),Z3610⟩,⟨(R (R Z644 u5 5) u15 15),(R u27 Z1566 27),(R Z2487 u128 128),Z3917⟩,⟨(R u27 Z944 27),(R u100 Z1845 100),(R u120 Z2794 120),Z4085⟩,⟨(R u85 Z1109 85),(R u101 Z1997 101),(R u121 Z3138 121),(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1170 85),Z2064,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z405,(R (R Z1441 u76 76) u91 91),Z2356,Z3689⟩,⟨(R u14 (R u12 Z790 12) 14),Z1634,Z2594,Z4016⟩,⟨Z1008,(R u37 Z1879 37),(R u120 Z2889 120),Z4119⟩⟩,⟨⟨(R u65 Z71 65),Z1216,Z2144,Z3327⟩,⟨(R u12 Z473 12),(R u14 Z1506 14),Z2399,Z3811⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 (R u1 Z1678 1) 37),(R Z2644 u116 116),Z4036⟩,⟨(R Z1040 u116 116),(R u37 Z1909 37),(R u121 Z2936 121),Z4138⟩⟩,⟨⟨(R u65 Z130 65),(R u57 (R u27 Z1248 27) 57),(R u100 Z2260 100),Z3517⟩,⟨(R u27 (R u12 Z522 12) 27),Z1537,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3901⟩,⟨Z922,Z1758,(R u101 (R u85 Z2745 85) 101),Z4070⟩,⟨(R u21 Z1077 21),(R u37 Z1961 37),(R (R (R Z3100 u116 116) u122 122) u128 128),Z4158⟩⟩,⟨⟨(R Z270 u5 5),Z1331,Z2325,Z3633⟩,⟨(R u14 Z674 14),Z1583,(R u121 Z2516 121),Z3989⟩,⟨(R u27 Z954 27),(R u100 Z1851 100),Z2806,Z4089⟩,⟨Z1129,Z2026,Z3158,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u21 Z1141 21),(R u120 Z2045 120),Z3193⟩,⟨(R u79 Z335 79),(R Z1340 u122 122),Z2335,Z3644⟩,⟨(R (R u14 Z693 14) u142 142),(R u79 Z1599 79),Z2560,(R Z3998 u107 107)⟩,⟨Z972,(R u100 Z1862 100),(R u120 Z2837 120),Z4094⟩⟩,⟨⟨(R u1 Z43 1),Z1188,(R u57 Z2080 57),(R Z3260 u128 128)⟩,⟨(R Z429 u137 137),(R u21 Z1449 21),Z2369,Z3696⟩,⟨(R u12 Z795 12),Z1649,Z2613,Z4023⟩,⟨Z1016,(R u101 Z1892 101),(R (R u120 Z2909 120) u128 128),(R Z4125 u107 107)⟩⟩,⟨⟨(R u1 Z92 1),Z1222,(R Z2164 u122 122),Z3373⟩,⟨(R u14 Z478 14),Z1513,(R u79 Z2412 79),Z3821⟩,⟨Z896,Z1712,Z2656,Z4042⟩,⟨(R u21 Z1049 21),(R u101 Z1933 101),(R u121 Z2941 121),Z4143⟩⟩,⟨⟨(R u12 Z155 12),Z1288,Z2276,Z3525⟩,⟨(R u12 Z570 12),(R Z1550 u78 78),Z2470,(R Z3908 u107 107)⟩,⟨Z927,Z1785,Z2772,Z4076⟩,⟨(R u21 Z1085 21),(R u37 Z1974 37),(R u57 Z3111 57),Z4166⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1154 u151 151),(R u120 (R u100 Z2049 100) 120),(R (R Z3207 u122 122) u128 128)⟩,⟨(R Z378 u136 136),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u14 Z2342 14),Z3651⟩,⟨(R u79 Z758 79),Z1620,(R (R Z2566 u58 58) u178 178),Z4003⟩,⟨Z989,(R (R u100 Z1868 100) u116 116),(R u120 Z2841 120),Z4101⟩⟩,⟨⟨(R u65 Z63 65),Z1196,(R u121 Z2109 121),Z3317⟩,⟨Z459,(R u85 Z1475 85),Z2382,Z3756⟩,⟨(R u79 Z813 79),(R Z1656 u128 128),(R (R Z2618 u59 59) u179 179),Z4027⟩,⟨Z1027,(R u101 Z1898 101),(R u57 Z2924 57),(R Z4130 u107 107)⟩⟩,⟨⟨(R u65 Z115 65),(R u120 Z1226 120),(R Z2169 u122 122),Z3447⟩,⟨(R (R Z506 u76 76) u78 78),(R u14 Z1517 14),(R u79 Z2424 79),Z3854⟩,⟨Z901,(R Z1735 u36 36),Z2700,Z4047⟩,⟨(R u85 Z1061 85),(R u101 Z1938 101),(R (R u121 Z2945 121) u122 122),Z4148⟩⟩,⟨⟨(R u100 Z177 100),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u37 Z2287 37),Z3551⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u27 Z1558 27),(R Z2484 u128 128),Z3913⟩,⟨Z934,(R u100 Z1798 100),(R u120 Z2791 120),Z4082⟩,⟨(R u85 Z1106 85),(R u101 Z1987 101),Z3129,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1166 85),(R u100 Z2055 100),Z3227⟩,⟨Z402,Z1433,Z2346,Z3666⟩,⟨Z777,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2591 u116 116) u122 122),Z4012⟩,⟨Z995,(R u37 Z1874 37),Z2852,Z4116⟩⟩,⟨⟨(R u65 Z67 65),(R Z1206 u56 56),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3322⟩,⟨(R u14 (R u12 Z470 12) 14),Z1501,Z2388,Z3795⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 (R u1 Z1666 1) 37),(R Z2641 u116 116),Z4032⟩,⟨(R Z1037 u116 116),(R u37 Z1906 37),(R u57 Z2928 57),Z4134⟩⟩,⟨⟨(R u65 Z126 65),(R u57 (R u27 Z1239 27) 57),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3500⟩,⟨(R u12 Z516 12),Z1527,Z2444,Z3872⟩,⟨Z906,(R u100 Z1753 100),(R u37 (R u21 Z2720 21) 37),Z4066⟩,⟨(R u85 Z1069 85),Z1958,(R (R Z3050 u91 91) u107 107),Z4153⟩⟩,⟨⟨(R Z188 u76 76),Z1325,(R u101 Z2307 101),Z3611⟩,⟨(R u79 Z657 79),(R u27 Z1571 27),Z2488,Z3982⟩,⟨(R u27 Z945 27),(R u100 Z1846 100),(R u120 Z2795 120),Z4086⟩,⟨(R u85 Z1110 85),(R u101 Z1998 101),(R u121 Z3143 121),(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u85 Z1171 85),(R u57 Z2067 57),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z406,(R (R Z1443 u76 76) u91 91),Z2358,Z3690⟩,⟨(R u14 Z791 14),Z1637,Z2598,Z4017⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1885 37),(R u120 Z2901 120),Z4121⟩⟩,⟨⟨Z87,(R u120 Z1217 120),Z2152,Z3328⟩,⟨(R u12 Z474 12),Z1507,(R Z2404 u15 15),Z3816⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 (R u65 Z1692 65) 101),(R Z2645 u116 116),Z4037⟩,⟨(R Z1041 u116 116),(R u37 Z1910 37),(R u121 Z2937 121),Z4139⟩⟩,⟨⟨Z141,(R u57 (R u27 Z1251 27) 57),Z2261,Z3519⟩,⟨(R u27 Z528 27),Z1539,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3903⟩,⟨Z923,Z1763,(R u101 (R u85 Z2746 85) 101),Z4071⟩,⟨(R u21 Z1078 21),(R u37 Z1969 37),(R (R Z3102 u116 116) u122 122),Z4159⟩⟩,⟨⟨Z286,(R Z1336 u122 122),Z2329,Z3635⟩,⟨(R u14 Z683 14),(R u79 Z1587 79),Z2537,Z3991⟩,⟨(R u27 Z956 27),(R u100 Z1853 100),Z2823,Z4090⟩,⟨(R u21 Z1130 21),(R (R Z2034 u36 36) u56 56),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u21 Z1130 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1142 21),Z2046,Z3204⟩,⟨Z336,(R u27 Z1352 27),(R u14 Z2339 14),Z3645⟩,⟨(R (R u14 Z695 14) u142 142),Z1606,(R (R Z2562 u58 58) u178 178),Z4000⟩,⟨Z981,(R (R u100 Z1865 100) u116 116),(R u120 Z2838 120),Z4098⟩⟩,⟨⟨(R u1 Z44 1),Z1190,Z2086,(R Z3261 u128 128)⟩,⟨(R u65 Z434 65),(R u21 Z1452 21),Z2372,Z3703⟩,⟨(R u12 Z796 12),Z1653,(R (R Z2615 u59 59) u179 179),(R Z4024 u107 107)⟩,⟨Z1017,(R u101 Z1894 101),(R (R u120 (R Z2910 u116 116) 120) u128 128),(R Z4126 u107 107)⟩⟩,⟨⟨(R u1 Z102 1),(R u120 Z1223 120),(R Z2166 u122 122),Z3380⟩,⟨Z479,(R u14 Z1514 14),Z2416,Z3823⟩,⟨Z897,Z1729,Z2662,Z4043⟩,⟨(R u21 Z1050 21),(R u101 Z1934 101),(R u121 Z2942 121),Z4145⟩⟩,⟨⟨(R u12 Z158 12),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 Z2278 37),Z3545⟩,⟨(R (R (R u12 Z586 12) u28 28) u140 140),Z1553,Z2472,Z3909⟩,⟨Z929,(R Z1787 u36 36),(R Z2776 u56 56),Z4077⟩,⟨(R u85 Z1103 85),(R Z1983 u167 167),(R u57 Z3112 57),Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1156 85),(R u100 Z2050 100),(R Z3209 u122 122)⟩,⟨Z396,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2343,Z3661⟩,⟨(R u79 Z772 79),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2567 u58 58) u178 178),Z4004⟩,⟨Z990,(R (R u100 Z1869 100) u116 116),(R u120 Z2842 120),Z4102⟩⟩,⟨⟨(R u65 Z64 65),Z1199,Z2117,Z3318⟩,⟨(R u14 (R u12 Z460 12) 14),(R u85 Z1487 85),Z2383,Z3757⟩,⟨Z823,(R Z1657 u128 128),(R (R Z2619 u59 59) u179 179),Z4028⟩,⟨Z1029,(R u101 Z1901 101),(R u57 Z2925 57),(R Z4131 u107 107)⟩⟩,⟨⟨(R u65 Z116 65),(R u120 Z1227 120),Z2181,Z3488⟩,⟨(R (R Z507 u76 76) u78 78),Z1518,(R u79 Z2428 79),Z3866⟩,⟨Z902,(R u100 Z1749 100),(R u37 (R u21 Z2710 21) 37),Z4048⟩,⟨(R u85 Z1064 85),(R u101 Z1939 101),(R u121 Z3026 121),Z4149⟩⟩,⟨⟨(R u100 Z180 100),Z1319,(R u37 Z2291 37),Z3608⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u27 Z1560 27),(R Z2485 u128 128),Z3915⟩,⟨Z936,(R u100 Z1801 100),(R u120 Z2792 120),(R Z4083 u107 107)⟩,⟨(R u85 Z1107 85),(R u101 Z1995 101),(R u121 Z3132 121),(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1167 85),(R u120 (R u100 Z2056 100) 120),Z3231⟩,⟨Z403,Z1435,(R u14 Z2348 14),Z3668⟩,⟨(R u14 (R u12 Z788 12) 14),(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2592 u122 122),Z4014⟩,⟨Z996,(R u37 Z1875 37),Z2858,Z4117⟩⟩,⟨⟨(R u65 Z68 65),Z1213,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3323⟩,⟨(R u14 (R u12 Z471 12) 14),(R u14 Z1503 14),Z2390,Z3800⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R u1 Z1672 1) 37),(R Z2642 u116 116),Z4033⟩,⟨(R Z1038 u116 116),(R u37 Z1907 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4135⟩⟩,⟨⟨(R u65 Z127 65),(R u57 Z1242 57),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3501⟩,⟨(R u27 (R u12 Z520 12) 27),Z1530,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3899⟩,⟨Z908,(R u100 Z1754 100),(R u101 (R u85 Z2736 85) 101),Z4068⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1959 37),Z3052,Z4156⟩⟩,⟨⟨Z247,Z1326,(R u101 Z2310 101),Z3613⟩,⟨(R u79 Z660 79),(R Z1577 u15 15),(R u57 Z2490 57),Z3984⟩,⟨Z946,(R u100 Z1848 100),Z2797,Z4087⟩,⟨(R u85 Z1111 85),Z2009,(R u121 Z3144 121),(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1180,(R u57 Z2070 57),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z408 1),(R (R Z1444 u76 76) u91 91),Z2361,Z3691⟩,⟨(R u14 Z792 14),Z1638,Z2600,Z4019⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 (R Z1888 u5 5) 37),(R (R u120 (R Z2906 u116 116) 120) u128 128),Z4122⟩⟩,⟨⟨Z88,(R u120 Z1218 120),Z2154,Z3351⟩,⟨(R u12 Z475 12),(R u14 Z1510 14),(R Z2406 u15 15),Z3817⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 (R u65 Z1698 65) 101),Z2646,Z4039⟩,⟨(R u21 Z1044 21),(R u37 Z1911 37),(R u121 Z2938 121),Z4140⟩⟩,⟨⟨(R u12 Z146 12),(R u121 Z1268 121),(R u100 Z2263 100),Z3521⟩,⟨(R u27 Z532 27),Z1541,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3904⟩,⟨Z924,Z1765,Z2753,Z4072⟩,⟨(R u21 Z1080 21),(R u37 Z1970 37),(R (R (R Z3104 u116 116) u122 122) u128 128),Z4160⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R Z1337 u122 122),Z2330,Z3639⟩,⟨(R u14 Z684 14),Z1588,Z2541,Z3992⟩,⟨Z959,(R u100 Z1855 100),Z2824,Z4091⟩,⟨(R u21 Z1131 21),(R u100 Z2042 100),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u21 Z1131 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1143 21),(R u120 Z2047 120),(R (R Z3205 u122 122) u128 128)⟩,⟨(R u79 Z344 79),(R u27 Z1358 27),Z2340,Z3647⟩,⟨(R u79 Z753 79),Z1608,(R (R Z2563 u58 58) u178 178),Z4001⟩,⟨(R Z983 u91 91),(R u100 Z1866 100),(R u120 Z2839 120),Z4099⟩⟩,⟨⟨(R u1 Z45 1),Z1193,(R u121 Z2096 121),(R Z3262 u128 128)⟩,⟨(R u65 Z437 65),(R u21 Z1461 21),(R Z2377 u78 78),Z3752⟩,⟨(R u79 Z811 79),(R Z1654 u128 128),(R (R Z2616 u59 59) u179 179),Z4025⟩,⟨Z1020,(R u101 Z1895 101),(R (R u120 (R Z2911 u116 116) 120) u128 128),(R Z4127 u107 107)⟩⟩,⟨⟨(R u1 Z103 1),(R u120 Z1224 120),(R Z2167 u122 122),Z3445⟩,⟨Z495,Z1515,(R u79 Z2417 79),Z3824⟩,⟨Z898,Z1732,(R (R Z2670 u36 36) u56 56),Z4044⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1936 101),(R u121 Z2943 121),Z4146⟩⟩,⟨⟨(R Z164 u36 36),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u37 Z2284 37),Z3546⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u27 Z1554 27),(R Z2482 u128 128),Z3911⟩,⟨Z930,(R Z1788 u36 36),(R Z2777 u56 56),Z4078⟩,⟨(R u85 Z1104 85),(R u101 Z1985 101),(R u57 Z3117 57),(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1157 85),(R u120 Z2051 120),(R (R Z3210 u122 122) u128 128)⟩,⟨Z400,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u14 Z2344 14),Z3663⟩,⟨(R u79 Z774 79),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2588 u116 116) u122 122),Z4007⟩,⟨Z992,(R (R u100 Z1870 100) u116 116),Z2849,(R Z4114 u107 107)⟩⟩,⟨⟨(R u65 Z65 65),(R Z1204 u56 56),Z2135,Z3319⟩,⟨(R u12 Z462 12),Z1496,Z2385,Z3769⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1658 u128 128),Z2637,Z4029⟩,⟨Z1032,(R u101 (R Z1904 u69 69) 101),(R u57 Z2926 57),(R Z4132 u107 107)⟩⟩,⟨⟨(R u65 Z117 65),(R u120 Z1228 120),Z2188,Z3491⟩,⟨Z512,(R u14 Z1519 14),Z2435,Z3867⟩,⟨Z903,(R u100 Z1750 100),(R u37 (R u21 Z2716 21) 37),Z4049⟩,⟨(R u85 Z1065 85),(R u101 Z1940 101),(R u121 Z3027 121),Z4151⟩⟩,⟨⟨(R u100 Z183 100),Z1320,(R Z2299 u173 173),Z3609⟩,⟨(R u14 Z625 14),Z1562,(R Z2486 u128 128),Z3916⟩,⟨(R u27 Z941 27),(R Z1817 u107 107),(R u120 Z2793 120),(R Z4084 u107 107)⟩,⟨(R u85 Z1108 85),(R u101 Z1996 101),(R u121 Z3137 121),(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1168 85),(R u120 Z2057 120),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z404,Z1438,(R u14 Z2349 14),Z3670⟩,⟨(R u14 (R u12 Z789 12) 14),Z1633,(R (R Z2593 u116 116) u122 122),Z4015⟩,⟨Z1001,(R u37 Z1876 37),(R u120 Z2888 120),Z4118⟩⟩,⟨⟨(R u65 Z69 65),(R u120 Z1215 120),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3325⟩,⟨(R u14 (R u12 Z472 12) 14),Z1504,Z2394,Z3810⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 (R u1 Z1677 1) 37),(R Z2643 u116 116),Z4035⟩,⟨(R Z1039 u116 116),(R u37 Z1908 37),(R u121 Z2935 121),Z4136⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z1245 57),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3505⟩,⟨(R u12 Z521 12),Z1533,(R (R Z2457 u44 44) u176 176),Z3900⟩,⟨Z920,Z1755,(R u101 (R u85 Z2742 85) 101),(R Z4069 u107 107)⟩,⟨Z1076,(R u37 Z1960 37),(R (R (R Z3099 u116 116) u122 122) u128 128),Z4157⟩⟩,⟨⟨(R u14 Z262 14),Z1328,(R u101 Z2311 101),Z3632⟩,⟨(R (R Z669 u69 69) u78 78),(R u79 Z1582 79),Z2511,Z3988⟩,⟨(R u27 Z953 27),(R u100 Z1849 100),Z2804,Z4088⟩,⟨(R u85 Z1112 85),Z2011,(R u121 Z3150 121),(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1182,(R u57 Z2074 57),(R Z3258 u128 128)⟩,⟨(R u1 Z415 1),(R (R Z1445 u76 76) u91 91),Z2366,Z3692⟩,⟨(R u14 Z793 14),Z1643,Z2604,Z4020⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1889 101),(R (R u120 (R Z2907 u116 116) 120) u128 128),Z4123⟩⟩,⟨⟨(R u1 Z90 1),Z1219,Z2156,Z3352⟩,⟨(R u14 Z476 14),Z1511,(R Z2408 u15 15),Z3818⟩,⟨Z883,(R u101 (R u65 Z1703 65) 101),Z2649,(R Z4040 u107 107)⟩,⟨(R u21 Z1046 21),(R u37 Z1913 37),(R u121 Z2939 121),Z4141⟩⟩,⟨⟨(R u12 Z149 12),(R u121 Z1271 121),(R u100 Z2266 100),Z3522⟩,⟨(R u12 Z566 12),Z1544,Z2462,Z3905⟩,⟨Z925,Z1782,Z2770,Z4073⟩,⟨(R u21 Z1081 21),(R u37 Z1971 37),Z3105,Z4161⟩⟩,⟨⟨(R u79 Z331 79),(R Z1338 u122 122),Z2332,Z3641⟩,⟨(R u14 Z687 14),(R u79 Z1589 79),Z2553,Z3996⟩,⟨Z968,(R u100 Z1857 100),(R Z2829 u56 56),Z4092⟩,⟨(R u21 Z1133 21),(R u120 (R u100 Z2043 100) 120),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u21 Z1133 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
