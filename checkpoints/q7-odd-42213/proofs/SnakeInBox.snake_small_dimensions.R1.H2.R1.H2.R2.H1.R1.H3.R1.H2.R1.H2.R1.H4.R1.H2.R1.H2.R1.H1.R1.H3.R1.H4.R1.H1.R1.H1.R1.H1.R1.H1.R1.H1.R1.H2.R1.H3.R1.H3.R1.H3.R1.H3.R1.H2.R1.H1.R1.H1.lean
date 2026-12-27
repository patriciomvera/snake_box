import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s2720959 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139653412798566) (lf 57349) (lf 57349)) (lf 97318524493969) (lf 1728595) (lf 1007715)) (node (lf 26939175837705) (lf 4228358203) (lf 14967087323) (lf 3187075)) (node (lf 14698373275) (lf 292768064666468384) (lf 1843297) (lf 3244399)) (node (lf 128104447402149) (lf 57179973910536) (lf 8121032807) (lf 13087801408))) (node (node (lf 2483200005) (lf 3959857203) (lf 50583239802948) (lf 16712007896)) (node (lf 12013723795) (lf 4362575931) (lf 53332555767885) (lf 3326245)) (node (lf 270353) (lf 565315) (lf 8302034753247350751392) (lf 126453501706256)) (node (lf 876603) (lf 1053962173398220994) (lf 876643) (lf 15033983072))) (node (node (lf 2617434119) (lf 29140413874196) (lf 52232641470487) (lf 9372081034554964132026)) (node (lf 3556941829) (lf 139101174472891) (lf 139103053717709) (lf 3277107)) (node (lf 417827) (lf 97926681115943859833552900) (lf 486445941139456036) (lf 1925155)) (node (lf 7315234853) (lf 8707854109071898083468) (lf 15906480301) (lf 125358553464916))) (node (node (lf 73733) (lf 12819161239) (lf 999917878962077846) (lf 139104060407996)) (node (lf 14429642887) (lf 140200686117051) (lf 123710025195735) (lf 3293515)) (node (lf 810742502202318980) (lf 127008023109831) (lf 495453140528414790) (lf 16912810108)) (node (lf 7449600047) (lf 13893165199) (lf 140203773452463) (lf 126458870415456)))) (node (node (node (node (lf 1106053) (lf 16913358972) (lf 1106053) (lf 1106053)) (lf 11879702673) (lf 6107619411) (lf 811059)) (node (lf 7674638256168252850316) (lf 8254906427) (lf 14967070931) (lf 3260675)) (node (lf 414348759649124364) (lf 35738154827808) (lf 53332555735073) (lf 3252619)) (node (lf 128104984289445) (lf 647235) (lf 128108608659625) (lf 125357211287616))) (node (node (lf 10000343173) (lf 12550840499) (lf 121510599237843) (lf 2056315)) (node (lf 1220629) (lf 8389107771) (lf 6510321741) (lf 3309863)) (node (lf 6510092321) (lf 1614019) (lf 1013430876934635680) (lf 138548129792016)) (node (lf 1925293) (lf 7315529805) (lf 1925347) (lf 15436636262))) (node (node (lf 11208302727) (lf 103916265447589) (lf 51682885648406) (lf 68726792364093)) (node (lf 117110136283283) (lf 139101174472877) (lf 1135030266232471756) (lf 3309887)) (node (lf 55528894275589) (lf 125908377182341) (lf 125909316706469) (lf 12080971828)) (node (lf 12685025453) (lf 7449747535) (lf 1957999) (lf 136353669906516))) (node (node (lf 92368171745412) (lf 104465954029718) (lf 136904298930391) (lf 69827243532351)) (node (lf 1543675913) (lf 12953575599) (lf 140202833862871) (lf 3227987)) (node (lf 1324083581831888902) (lf 963883583311200390) (lf 131407277777095) (lf 13087703092)) (node (lf 12819226791) (lf 6510223439) (lf 16040960209) (lf 138553498501216)))) (node (node (node (node (lf 1597575) (lf 139654620758136) (lf 1597575) (lf 1597575)) (lf 106114751766673) (lf 14698586323) (lf 2056403)) (node (lf 1543675923) (lf 16845873339) (lf 9224371956933029675162) (lf 3244301)) (node (lf 10805764239) (lf 106115557171361) (lf 53332622835744) (lf 98965710602256)) (node (lf 8560081976655523119240) (lf 1695949) (lf 16712016101) (lf 136352327729216))) (node (node (lf 13221601413) (lf 12550824083) (lf 119311307415701) (lf 8523833435)) (node (lf 5704425491) (lf 4362575917) (lf 8389369941) (lf 3244331)) (node (lf 53330676293649) (lf 1613893) (lf 15504023779) (lf 12885426211)) (node (lf 128655344124076) (lf 7315496973) (lf 68726792429613) (lf 16643981379))) (node (node (lf 11208417415) (lf 846777897163571364) (lf 122610110881991) (lf 68726725247036)) (node (lf 1237015) (lf 1135011022429913260) (lf 53332690001999) (lf 3227973)) (node (lf 95119098552453) (lf 5839118407) (lf 1062977070778040516) (lf 14228455508)) (node (lf 15906349229) (lf 7449862223) (lf 13503584176538449985582) (lf 125358687682646))) (node (node (lf 112161729912964) (lf 16711622837) (lf 136354476007638) (lf 69827176415294)) (node (lf 2147663892) (lf 17114325179) (lf 17114603743) (lf 3342687)) (node (lf 15503532199) (lf 7047012421) (lf 1071984270166999238) (lf 125356405981236)) (node (lf 16040583343) (lf 12396644407632502292496) (lf 15906709713) (lf 15772450916)))) (node (node (node (lf 872488965) (lf 12953460905) (lf 14698569875) (lf 1728691)) (node (lf 10134659219) (lf 16845856923) (lf 6510321755) (lf 3178789)) (node (lf 999903581619568782) (lf 869299194305052832) (lf 123709890961617) (lf 116557896908816)) (node (lf 368675) (lf 1695939) (lf 1117020816129425576) (lf 14228676692))) (node (node (lf 1105927) (lf 29140480991253) (lf 990909030104334484) (lf 16980598971)) (node (lf 696341) (lf 68723570810925) (lf 139103053766869) (lf 3178801)) (node (lf 123708011454609) (lf 5704818693) (lf 55531981545509) (lf 14362001443)) (node (lf 3288702989) (lf 14832738501) (lf 15906676941) (lf 17046683715))) (node (node (lf 1122313) (lf 846777897163456660) (lf 122609976533143) (lf 139105000063196)) (node (lf 1237139) (lf 1432179870104240174) (lf 69825364418639) (lf 3162443)) (node (lf 125905424130181) (lf 6912794631) (lf 1062977070777794724) (lf 15436415078)) (node (lf 4228259887) (lf 14966989007) (lf 17114718415) (lf 136353804124246))) (node (node (lf 11745222791) (lf 106115288703145) (lf 6241869907) (lf 140204511576254)) (node (lf 1269787) (lf 2089151) (lf 140202699579599) (lf 3244397)) (node (lf 15503515783) (lf 57179973926980) (lf 1071983720075411622) (lf 136351522422836)) (node (lf 35737416622097) (lf 15101206733) (lf 1071986469257216176) (lf 15435915366))))) (node (node (node (node (node (lf 548871) (lf 16643981419) (lf 548871) (lf 548871)) (lf 11879702697) (lf 5839167571) (lf 1007699)) (node (lf 44533509398537) (lf 4094124083) (lf 14832853203) (lf 3195139)) (node (lf 119859250946194) (lf 35738289143856) (lf 53332690051153) (lf 3285391)) (node (lf 101716705222823) (lf 647245) (lf 8121032805) (lf 116561118134336))) (node (node (lf 4630683653) (lf 3557187603) (lf 50583239802900) (lf 16712007864)) (node (lf 14161207443) (lf 68723839311931) (lf 68725987057749) (lf 3211559)) (node (lf 532513) (lf 581699) (lf 1013431976714764448) (lf 9664552976)) (node (lf 10994736881380318609442) (lf 1679437) (lf 1007723) (lf 15301640259))) (node (node (lf 4764917767) (lf 32988905898004) (lf 47834326425623) (lf 2072701)) (node (lf 5704425477) (lf 139100906021045) (lf 1135030266232520916) (lf 3309875)) (node (lf 811043) (lf 125908377247941) (lf 468429893160960036) (lf 16643981347)) (node (lf 4094009357) (lf 1695823) (lf 139104127590605) (lf 126458065109076))) (node (node (lf 139273) (lf 104465954128038) (lf 999917328870719638) (lf 2089087)) (node (lf 1761431) (lf 12953575599) (lf 140202833862875) (lf 3342667)) (node (lf 1026915284316102788) (lf 118211393151111) (lf 495453140528414758) (lf 17047027838)) (node (lf 11879702695) (lf 16040845519) (lf 131407143362735) (lf 15033262176)))) (node (node (node (node (lf 1204357) (lf 17046683755) (lf 1204357) (lf 1204357)) (lf 106114751766697) (lf 5839151123) (lf 679987)) (node (lf 7674638256168252850312) (lf 12819341499) (lf 16846151899) (lf 3293443)) (node (lf 414364153214615572) (lf 106115691421857) (lf 53332622934096) (lf 3187075)) (node (lf 101716168319113) (lf 876623) (lf 16712016103) (lf 126456722931776))) (node (node (lf 11074084997) (lf 12148170899) (lf 119311307530437) (lf 8523849851)) (node (lf 172051) (lf 35738221977645) (lf 8389402717) (lf 3326247)) (node (lf 4362346513) (lf 1630403) (lf 1859683) (lf 139647641436176)) (node (lf 1532079) (lf 6241755205) (lf 2056427) (lf 876611))) (node (node (lf 13355786375) (lf 103916265447573) (lf 47834259308566) (lf 68727664902236)) (node (lf 117110136283269) (lf 139100905971885) (lf 1826911) (lf 3326271)) (node (lf 10773132750418740527108) (lf 954875284410613892) (lf 130307766132933) (lf 12886278208)) (node (lf 15906250925) (lf 6375989319) (lf 69826438291535) (lf 138552693194836))) (node (node (lf 1155085) (lf 104465551376534) (lf 136904298930389) (lf 69826438225983)) (node (lf 2214780937) (lf 140200686117039) (lf 15101321431) (lf 3211615)) (node (lf 11745435815) (lf 1035941177349128326) (lf 128108608413863) (lf 116560312827956)) (node (lf 11745419407) (lf 53331750412305) (lf 16040960177) (lf 139653010145376)))) (node (node (node (node (lf 1597587) (lf 139654889193596) (lf 1597587) (lf 1597587)) (lf 12953460909) (lf 14295916691) (lf 2056371)) (node (lf 1812127763) (lf 12819325083) (lf 1810525) (lf 3277079)) (node (lf 14966595727) (lf 7121298999747529801888) (lf 53332488618016) (lf 105562780467216)) (node (lf 8560118005452542083208) (lf 1679555) (lf 15638241449) (lf 138551351017536))) (node (node (lf 11074183301) (lf 1482805) (lf 990910679573217476) (lf 8523833403)) (node (lf 46732801122323) (lf 68723839311917) (lf 8389369933) (lf 3260715)) (node (lf 12953329809) (lf 5704884293) (lf 1053968771944571074) (lf 548899)) (node (lf 1417261) (lf 14027432133) (lf 13429720636300764741676) (lf 16644595832))) (node (node (lf 13355901063) (lf 846777897163571348) (lf 122610110881943) (lf 139105067180221)) (node (lf 5838659603) (lf 1564735) (lf 69825498701911) (lf 3293509)) (node (lf 125905692598437) (lf 6912860231) (lf 1062977070778040484) (lf 14362673238)) (node (lf 8707709976289488437388) (lf 7449731087) (lf 17114718439) (lf 126458199326806))) (node (node (lf 9731956871) (lf 12953526441) (lf 136354476007636) (lf 69826371108926)) (node (lf 1476558856) (lf 17114325179) (lf 140202699612375) (lf 3309923)) (node (lf 127004935774343) (lf 4765294601) (lf 1071984270166999206) (lf 126455917625396)) (node (lf 16040452239) (lf 15101206735) (lf 15906709681) (lf 136354743648356)))) (node (node (node (lf 1409359877) (lf 11879653521) (lf 8043744303020015894674) (lf 137454121795762)) (node (lf 10403094675) (lf 9224227824150620029082) (lf 68725718605909) (lf 3227941)) (node (lf 999903581619536014) (lf 869299194036617376) (lf 123709890961569) (lf 117657408552976)) (node (lf 483373) (lf 1794255) (lf 1925227) (lf 14362001475))) (node (node (lf 1543577607) (lf 33538661720085) (lf 990910679573102740) (lf 17114816731)) (node (lf 3556941829) (lf 8389107765) (lf 123709890928845) (lf 3211569)) (node (lf 123158188531856) (lf 6778560517) (lf 57731139018789) (lf 15033172003)) (node (lf 7315267629) (lf 15906480325) (lf 15906676909) (lf 17047249022))) (node (node (lf 1140924423) (lf 12416606375) (lf 999917878962176198) (lf 139105000063164)) (node (lf 14429642899) (lf 1432213954964701230) (lf 12913153249393756520526) (lf 3195211)) (node (lf 125906229502117) (lf 56630687948871) (lf 1892455) (lf 1376363)) (node (lf 7449485359) (lf 16040730831) (lf 17114718383) (lf 138552827412566))) (node (node (lf 13892706439) (lf 136902151184565) (lf 8255152219) (lf 140203706269886)) (node (lf 1270064576834265106) (lf 17114325167) (lf 14967038159) (lf 3309933)) (node (lf 1035923583082487942) (lf 43985163288584) (lf 1908841) (lf 138550545711156)) (node (lf 35737416605713) (lf 14027432081) (lf 130857723101360) (lf 15772467302))))) (node (node (node (node (node (lf 548883) (lf 16644923512) (lf 548883) (lf 548883)) (lf 106114751783057) (lf 6107603027) (lf 1007667)) (node (lf 114909770817677) (lf 4228341811) (lf 16846135515) (lf 3227907)) (node (lf 6241624097) (lf 35738289143840) (lf 53332690051105) (lf 3309935)) (node (lf 101716168335497) (lf 630851) (lf 15638257893) (lf 117660629778496))) (node (node (lf 4630814725) (lf 11289668610479358230546) (lf 46734747664404) (lf 16711876792)) (node (lf 14161240211) (lf 4094124085) (lf 6510321749) (lf 3227943)) (node (lf 794657) (lf 680003) (lf 1013431976714698912) (lf 15771762704)) (node (lf 1433773) (lf 5436448837) (lf 1941739) (lf 15302418532))) (node (node (lf 4765048839) (lf 103915996995749) (lf 52232641372183) (lf 68727732019293)) (node (lf 5704687637) (lf 106115557138605) (lf 1135030266232520908) (lf 3211583)) (node (lf 1351717) (lf 117111747289221) (lf 486444291670442020) (lf 16912449571)) (node (lf 7315365933) (lf 5436465223) (lf 139104127590573) (lf 14227955796))) (node (node (lf 92918464454791) (lf 104465954128022) (lf 123709622509781) (lf 69827243663455)) (node (lf 14429642887) (lf 1581247) (lf 15101321435) (lf 3178833)) (node (lf 1026919682631049348) (lf 127007486173319) (lf 468430992672604198) (lf 105565196386356)) (node (lf 12819243183) (lf 16040714383) (lf 9372022478413690945710) (lf 15772418144)))) (node (node (node (node (lf 1597573) (lf 17047576702) (lf 1597573) (lf 1597573)) (lf 97318390276241) (lf 102157552558725185994768402) (lf 67076786634802)) (node (lf 7674638256168252833928) (lf 12685107379) (lf 14698569883) (lf 3326211)) (node (lf 414364153214566412) (lf 106115691323553) (lf 436900847076114464) (lf 3219847)) (node (lf 6789194545579406164104) (lf 876635) (lf 15638257833) (lf 12885778496))) (node (node (lf 13221568645) (lf 1532083) (lf 121510330785941) (lf 8389615707)) (node (lf 3556941843) (lf 4362575925) (lf 68725718556749) (lf 3162411)) (node (lf 6509830161) (lf 1728707) (lf 6913040483) (lf 1376291)) (node (lf 1925295) (lf 7315497029) (lf 1941613) (lf 1925187))) (node (node (lf 11208351879) (lf 101716973625493) (lf 51682885550102) (lf 68727664902204)) (node (lf 98966046916740) (lf 864795044787683500) (lf 53332690034775) (lf 3350935)) (node (lf 10773348923200854310916) (lf 1026932878448541828) (lf 128108474179749) (lf 1376323)) (node (lf 12684992677) (lf 7449731143) (lf 69826438291503) (lf 139652204838996))) (node (node (lf 9887797121270329483268) (lf 12953526453) (lf 123159866687700) (lf 69827176546398)) (node (lf 2214764553) (lf 17114341567) (lf 140202833862863) (lf 3293535)) (node (lf 127005338443943) (lf 1035945575395639430) (lf 127008828350631) (lf 117659824472116)) (node (lf 16040452263) (lf 6510223437) (lf 16040927441) (lf 126459138850916)))) (node (node (node (lf 106662426886276) (lf 11879686289) (lf 14698602707) (lf 1859795)) (node (lf 3422740499) (lf 16845889723) (lf 53332555817045) (lf 3244315)) (node (lf 14966513807) (lf 869299194305118384) (lf 123710025212065) (lf 9664225296)) (node (lf 8560118009301034123400) (lf 1794253) (lf 136904835899561) (lf 139650862661696))) (node (node (lf 13221666949) (lf 33538661834789) (lf 990910679573217428) (lf 17114833147)) (node (lf 172037) (lf 8389140541) (lf 123709890978005) (lf 3309867)) (node (lf 15100813457) (lf 6778626117) (lf 1876069) (lf 1597475)) (node (lf 3288703013) (lf 14832771277) (lf 13429788191944845393964) (lf 16912449603))) (node (node (lf 13356032135) (lf 828761849185206420) (lf 119311441649815) (lf 139105067049149)) (node (lf 5838659591) (lf 69823350956091) (lf 69825498701903) (lf 3342661)) (node (lf 99517145063557) (lf 6912925767) (lf 1044961022799544484) (lf 15033761888)) (node (lf 1433647) (lf 4058707078566841466894) (lf 16040911055) (lf 14362173526))) (node (node (lf 11745239183) (lf 16711688377) (lf 1794139) (lf 140204511707358)) (node (lf 2147663880) (lf 1564847) (lf 14967070935) (lf 3342691)) (node (lf 11745419399) (lf 5436399625) (lf 1044962122311188646) (lf 12080472116)) (node (lf 8781505959783715618958) (lf 123709085573265) (lf 130857723298000) (lf 138553766936676)))) (node (node (node (lf 2483101701) (lf 12953460881) (lf 1744981) (lf 2039929)) (node (lf 12013707411) (lf 1548349) (lf 6241869909) (lf 3260709)) (node (lf 999903581216882830) (lf 869298094524989600) (lf 123709890896033) (lf 123154966773776)) (node (lf 876589) (lf 1925327) (lf 893035) (lf 14362894422))) (node (node (lf 2617319431) (lf 32988906012708) (lf 1761367) (lf 17114816699)) (node (lf 5704425477) (lf 8389107757) (lf 139103322218709) (lf 3244337)) (node (lf 303139) (lf 55531042086981) (lf 59930162274341) (lf 15301640227)) (node (lf 4094009381) (lf 13758931085) (lf 16980484301) (lf 117661971955796))) (node (node (lf 73735) (lf 12819308711) (lf 999917878962176150) (lf 139104999932092)) (node (lf 14429642899) (lf 12953575611) (lf 12913288357932669026382) (lf 3244363)) (node (lf 125905692565637) (lf 56630687883271) (lf 61029808365639) (lf 1925288)) (node (lf 4228243495) (lf 14966972615) (lf 16040714415) (lf 139652339056726))) (node (node (lf 13892968591) (lf 136902151184553) (lf 6376087635) (lf 1148555359906676926)) (node (lf 12550627475) (lf 1581121) (lf 17114587351) (lf 3342701)) (node (lf 97318121824421) (lf 57179302821896) (lf 66527500755045) (lf 139650057355316)) (node (lf 1369121227842879504) (lf 15101206673) (lf 130857454665904) (lf 136354877866086))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16912449643) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12953460911) (lf 5704933395) (lf 811091)) (node (lf 7674638247921714299016) (lf 4228341787) (lf 14832853147) (lf 3252619)) (node (lf 270233571573268492) (lf 35738289045536) (lf 53332689952801) (lf 3342703)) (node (lf 128105521160359) (lf 745549) (lf 136904835916005) (lf 123158187999296))) (node (node (lf 9463472261) (lf 1482931) (lf 50583239688212) (lf 136904768684216)) (node (lf 7748434236364146507923) (lf 68723570860085) (lf 68725987057741) (lf 3260711)) (node (lf 6509830161) (lf 811075) (lf 1013431976446263456) (lf 136349106503696)) (node (lf 1532077) (lf 6241787981) (lf 1958123) (lf 15435874371))) (node (node (lf 10134560903) (lf 99517816152213) (lf 51682885648454) (lf 68727731888189)) (node (lf 46732801122309) (lf 139101174472885) (lf 1135028616763703500) (lf 3277119)) (node (lf 55528894341157) (lf 125907840311429) (lf 486445941139210276) (lf 17046683683)) (node (lf 11879686309) (lf 6376005711) (lf 139104127393965) (lf 15772319828))) (node (node (lf 92918464454789) (lf 101167016493206) (lf 136903762043093) (lf 69827243663423)) (node (lf 2214780949) (lf 17114341567) (lf 123710025162959) (lf 3293521)) (node (lf 1368103) (lf 127008023044231) (lf 495453140528185382) (lf 12080144436)) (node (lf 16040468655) (lf 1712209) (lf 16040960233) (lf 136354475212896)))) (node (node (node (node (lf 1204359) (lf 138555109113976) (lf 1204359) (lf 1204359)) (lf 11879686313) (lf 14430150867) (lf 2056419)) (node (lf 1204243) (lf 12685107355) (lf 16846119067) (lf 3350935)) (node (lf 10805797015) (lf 106115557171377) (lf 53332622934048) (lf 11275468816)) (node (lf 8560118009301034123428) (lf 12175328519692063703106) (lf 136904835915945) (lf 15772155968))) (node (node (lf 11074117765) (lf 1466515) (lf 121510599237829) (lf 8389615675)) (node (lf 5704425491) (lf 68723839311925) (lf 6241820749) (lf 3195179)) (node (lf 6510092321) (lf 1859779) (lf 106993846205060452603936802) (lf 12080021539)) (node (lf 1925307) (lf 7315628109) (lf 68726792429645) (lf 1597547))) (node (node (lf 13355835527) (lf 103915996881045) (lf 119311441748167) (lf 68727664771132)) (node (lf 116558232961156) (lf 1135012671898730668) (lf 69825498701915) (lf 3178821)) (node (lf 99517413531813) (lf 1630279) (lf 130307497435301) (lf 1597608)) (node (lf 15906218149) (lf 5302181903) (lf 13503516619794991923246) (lf 123159664394326))) (node (node (lf 112709673787525) (lf 12416622761) (lf 136354006221012) (lf 69827176546366)) (node (lf 17593662603272) (lf 1564859) (lf 15101321423) (lf 3318163)) (node (lf 11342766215) (lf 5436399685) (lf 131407143297191) (lf 123157382692916)) (node (lf 12819226767) (lf 6510223377) (lf 16040730801) (lf 15301697636)))) (node (node (node (lf 1089541) (lf 106114751733905) (lf 14430134419) (lf 1859763)) (node (lf 5570224147) (lf 12550824091) (lf 68725987057755) (lf 3277083)) (node (lf 999903581619568790) (lf 869299194305118368) (lf 123710025113761) (lf 13087408144)) (node (lf 8560118009301034107016) (lf 1925325) (lf 16712016041) (lf 14227767363))) (node (node (lf 13221798021) (lf 33538661834773) (lf 972894631594852500) (lf 16980599003)) (node (lf 434197) (lf 4094074925) (lf 139103322218715) (lf 3326251)) (node (lf 15101075617) (lf 6778691653) (lf 59930162520133) (lf 14227767331)) (node (lf 4094042157) (lf 15906513101) (lf 16980484325) (lf 16913031292))) (node (node (lf 7305658333200028598407) (lf 846776247694688404) (lf 118211661586583) (lf 139104127525053)) (node (lf 1252047976952643590) (lf 69823350956079) (lf 69825364451415) (lf 3211591)) (node (lf 125906229469349) (lf 5839052807) (lf 1062975421309026468) (lf 15302197348)) (node (lf 3288719399) (lf 14027448519) (lf 16040911023) (lf 15772336214))) (node (node (lf 13892722831) (lf 16711622825) (lf 6376104027) (lf 140204511707326)) (node (lf 2147647496) (lf 17114325167) (lf 17114587355) (lf 3178861)) (node (lf 15503581351) (lf 5436383241) (lf 1071984270166769830) (lf 15772057652)) (node (lf 1450033) (lf 14027448465) (lf 130857723297968) (lf 139653278580836)))) (node (node (node (lf 4630585349) (lf 1466419) (lf 51132995510293) (lf 136904835801273)) (node (lf 14161191059) (lf 35738222026805) (lf 8389369947) (lf 3309861)) (node (lf 1318945) (lf 1597507) (lf 1013431976714764496) (lf 125353990062096)) (node (lf 876591) (lf 1794243) (lf 909419) (lf 15033172035))) (node (node (lf 4764803079) (lf 32988906012692) (lf 52232641470535) (lf 16846119099)) (node (lf 5704687637) (lf 106115557187765) (lf 139103322218701) (lf 3227955)) (node (lf 319523) (lf 55531042021381) (lf 486445941139456068) (lf 15435874339)) (node (lf 3020201997) (lf 15906611405) (lf 16980484269) (lf 123159530176596))) (node (node (lf 1140924421) (lf 12416508055) (lf 972895731106496662) (lf 1139548160517701820)) (node (lf 1237127) (lf 12953575611) (lf 12913288357382577635406) (lf 3260747)) (node (lf 125906229436549) (lf 98531217821735768159698950) (lf 61029808136231) (lf 16644374648)) (node (lf 7449468967) (lf 16040714439) (lf 140203773452495) (lf 125359358771296))) (node (node (lf 927837190414786694) (lf 1116998273120764072) (lf 8255168603) (lf 3162371)) (node (lf 14698111123) (lf 35738356260897) (lf 17114587343) (lf 3211631)) (node (lf 101716168335525) (lf 57179973926920) (lf 7047274597) (lf 12885450816)) (node (lf 106114751783081) (lf 1008921229322190992) (lf 129757943038128) (lf 138553901154406))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x99240ac355088d 0x18ac3384817844e 0x206e20184489033 0x207632586030841) (w 0xb8617082eb0361 0x8fa175c6030ce1 0xd54226481f817e 0x208e0f9807e9043)) (q (w 0x19d2412c6170ae5 0xd41a648278c22 0x196421984350b6e 0x3d2414c4110c6e) (w 0x182c224482b80c6 0x19643088434905b 0x20c631a8658905f 0x8fa419c4030845))) (q (q (w 0x20de1568835816e 0x8b408148398c16 0x1c0c353483b845e 0x1dec2db87708d4f) (w 0x1fa409b8792907b 0xb7c17481b0907f 0x2106296856085bf 0x1e42421c6350cb9)) (q (w 0x20c2422c7e7026e 0x1c3436d48478b6e 0x212e17686789093 0x150a426c2f904d1) (w 0xbe4132484f8c0e 0x214e2db855090a3 0x117242ac8510f29 0x180c336485789d6)))) (q (q (q (w 0x196a42dc44710b3 0x89c428485d8c6a 0x21862be87de90bf 0x6c2431c14f0361) (w 0x19b416d48658416 0x1982433c6050442 0x184c32d48698b6e 0x1ad437786e090d7)) (q (w 0x6c2436c1a3071e 0xb0416485a70bb6 0x21c60b7826690df 0x21ce064822b04a5) (w 0xf3e1e783d310b5 0x19721e9c2d304c9 0x1a3c35b485b858e 0x5bc13446b78346))) (q (q (w 0x18242a1487585ca 0x21e631c81b090ef 0x5243dc1c70361 0x134c28847b38f66) (w 0x21fe0b8857690fb 0x6c2440c16b04d1 0x186421c42f185e2 0x16b4330488384ae)) (q (w 0x221e2018424910b 0x17d2444c6310ce1 0x1864133488b8b6e 0x223e31b8490911b) (w 0x1092448c4bf0a3d 0x1ad40d148938c16 0x22561ef85e48d6b 0x225e2df820f0bfd))))) (q (q (q (q (w 0x43244cc2eb0891 0xab411f410d8956 0x227615d864e9137 0x47c184489f8956) (w 0x16b42fc48a183ee 0x2296315864e9147 0x186a453c6290c9d 0xaec11e48a98c7e)) (q (w 0x22b6302864e9157 0x8fa313c2710c4d 0x134c22348af8c16 0xe3c42486fe9163) (w 0xc2245ac5cf1167 0x4c428848b7855a 0x22e631a86748263 0x1ac445dc7090d09))) (q (q (w 0xb2c0d848bd800e 0x22ec36e48bf8586 0x193245dc38f000e 0xa6432048c18b5a) (w 0x230e309867c8c83 0x1502431c86304a9 0x89c12a48c58c02 0x232619b8420918f)) (q (w 0x29a346c68f0d19 0x16b4325468f8456 0x2336303853e9197 0x7340d848cf8842) (w 0x205c12a825305de 0x8b430d48d1844e 0x154246ac63f11a7 0x6c246bc4210662)))) (q (q (q (w 0x31421148d9845a 0x193a46ec4a511b7 0x4bc28748df855e 0x238e19b878891c3) (w 0x2382472c5b90aa1 0x17041d048e78946 0xcac2fe85f707ae 0x17f40e585f491d3)) (q (w 0x19ec228862091d7 0x23be233862091db 0xcac33d83dd06d1 0x23c412e862291e3) (w 0x15bc2b58055087a 0x23b612e88ec91e3 0x78c479c63d0361 0xf742fe88eb0cea))) (q (q (w 0x23b43eb836907ae 0x15419588f10c46 0xc22476c56f0ad6 0x1db409788f1855e) (w 0x7dc13a82710f0a 0xcac1b483d70bfa 0x23d62b5856f00aa 0xcac1b483d70bf9)) (q (w 0x1004320861a91ef 0xe741ee811d088e 0xd3c19583690736 0x96c1b483e10c86) (w 0xcac269825d04be 0x190647a856d00aa 0x1d8a47ac0b701ed 0x60c47b46418c82)))))) (q (q (q (q (q (w 0x15ac2b780550c82 0x7dc46085f68c83 0x1dac157812f11e2 0x18ac2b7856b04e2) (w 0x9ec44f876a91ef 0x1f3431588f70f06 0x19062b5864111de 0x190247bc62b113d)) (q (w 0x34407a464191da 0x15ac320862291f3 0x23ee1f385128c83 0x154a47ec62b0c95) (w 0x1a1400348cb9196 0x182c21146858d0e 0x23b40b887628d0f 0x23fe19b842691db))) (q (q (w 0x23b4251862b1139 0x1a1c12046418c82 0x7a40f183188d0f 0x24061728264913b) (w 0x240e05f84a311fd 0x3da247c48f014d 0x9c43a44905825e 0xdf2320c1710c82)) (q (w 0x19043114907866e 0x105445446418ad6 0x242e19b87709213 0x3c2486c6b70e0d) (w 0xeb4325490f81a2 0x19bc0ed83069223 0x5dc46c82649227 0x245e1138250922b)))) (q (q (q (w 0x6c248cc2950c35 0xb4c337491b82da 0x22f645e81a2923b 0x8fa48fc271118d) (w 0x237c15780bf0c0a 0x24863a5874911bf 0x8c631e82310c35 0x192a358c6b10345)) (q (w 0xe3a491c4230c06 0xafc0d846dd8dba 0x184c1488862924b 0x180c32748638b56) (w 0x234a494c421124f 0x23ac0f181b10c72 0x16407b492b8bfa 0x24be2db8552925b))) (q (q (w 0x94a498c8930481 0x73412949338066 0x24de05f8240926b 0x1c3a49cc271122d) (w 0x9c440b493b80c6 0x17162e28552927b 0xed447481c90cc1 0xe840d885c71256)) (q (w 0x16ac2e3c6370c72 0x188c195825b0c36 0xd842b6856f0ad6 0x113c310493f82ee) (w 0x109a49fc56b127e 0x181433849418172 0x251603080f69287 0x1a4a3c4a10841))))) (q (q (q (q (w 0x1d8233fc6810cfe 0x1a06320893f02e2 0x20ca49fc4a50845 0x252e05c8949894a) (w 0x143a189c29d0625 0x494287494d894a 0x25461738676929f 0x11324a9c0bf1065)) (q (w 0xbe433e495581a2 0x23ce2d588f292af 0x143a4acc0b90845 0x2a4078495b8996) (w 0x257e31a867692bb 0x1a042b5846d0c41 0x112a340c501083a 0xcac1b449618806))) (q (q (w 0x25960e882cc92c7 0x259e32e8659051e 0x2432214c61b0852 0x19c40f085cf05aa) (w 0x10a408e490d8cda 0x97c214c92b0c22 0xf5c1ee825d04b6 0x11b41b4839d07c2)) (q (w 0x15421e85010656 0x188c13886210ada 0x10a21b4c56f0ad6 0x10a61f083d707ba) (w 0xd8422785c70c35 0x140419587c708da 0x96c2b6856f0ad6 0x258c3eb8428889f)))) (q (q (q (w 0x97412d844f08ce 0x5dc1b4827104be 0x1a042b6856f00aa 0x9d42b586230c42) (w 0x155212dc56b0c46 0x134c28743698692 0x113e05d80f68853 0x8fa2b6c2af1181)) (q (w 0x87c11f45c7915a 0x2306157823e8d03 0x46a495c3ef0a21 0xfbc098496985ca) (w 0x25ae255850e8263 0x134c3b1496d8996 0x8bc30d496f8ea6 0x102445849718826))) (q (q (w 0x25d60b8874a92e7 0x25de31182770ec1 0x96e12d856b0c82 0x193a2b5c0c51291) (w 0x103c22e46418946 0xa6414b861a92f3 0xe3c42486ea852f 0x1fa26fc4df1093)) (q (w 0x344225407f83d6 0x2496162892492f7 0x188a4bec1cd059d 0x514121497f84e2) (w 0xad409183089303 0x2616258864e9307 0x12c441949878576 0x17da4c5c0c51313))))))) (q (q (q (q (q (q (w 0x15824c6c5fd076e 0x26224c7c44b0c0e 0x164431149898172 0x264e23486249323) (w 0x196c30981c704a1 0x81c18d49958396 0x266603a808a932f 0x18924cdc4b10845)) (q (w 0x162c311499d88d6 0x26862988574933f 0x139c22d49a38b0e 0x89c4998938934b) (w 0x1054270845a9267 0xcdc4278424934f 0xb9c27486789353 0xb1c40489249357))) (q (q (w 0x26be2788678935b 0x10924d8c2130639 0x18ac4c249b391c6 0x21560688854930b) (w 0x69c114816304a1 0x14c02a8266936b 0x172c2e6886c936f 0x26ee30385649373)) (q (w 0x5ea4dec5310ae5 0x1864446826503d2 0x27060b38562937f 0x26c24e1c2071249) (w 0x84c16f49b1858a 0x10924e2c317063a 0x149a4e3c4031216 0x139c29349c989d6)))) (q (q (q (w 0xd3c2bc49cb87e6 0x34413349cd8b92 0xa2c4be49cf82ce 0xc6a4bec25504a6) (w 0x84416f49d183c6 0x7d24e9c317063a 0x5dc13149d580ea 0x276616e81b093af)) (q (w 0x25e24edc2e704c5 0xcc42a149dd88ca 0x27862db865a93bf 0x21ea4f1c3550895) (w 0x94c12c822903ca 0x183c33b487b863a 0x279e170899693cb 0x19d24f4c61704a1))) (q (q (w 0x185c12a49eb8ba6 0x1a36346800693db 0x15d24f7c4e908c1 0x98a4f8c5310b0a) (w 0x24924e8c2e313a2 0x27ce18e831b05c6 0x952178c2f705e1 0x7b413149f582be)) (q (w 0x18d417b867713ef 0x205c0f4826693f3 0x18e40d881e9844e 0x27f6296856293f7) (w 0x186a49ac93504a9 0xb4c13149ff8522 0x280e17888169403 0xd54502c52d0ac9))))) (q (q (q (q (w 0x23460f488d0940f 0x22fa504c2e7102d 0x19da4fcc22713f2 0xb7c18d4a0b91e6) (w 0x240674a0d826e 0x1441314a0f801e 0x284e25e84349423 0xb040d882e3132d)) (q (w 0xb040d849978592 0x3144cd4a158592 0x28663098676942f 0x9a250dc5310ae1) (w 0x18ac3374a1d85ca 0x19e42ed88f2943f 0xad43ff4a218cf6 0x27cc4e189c49447))) (q (q (w 0x196430785569387 0x6c4179867893e7 0x169432d42f391e6 0xc5c129887b0c26) (w 0xcdc3fa487b858e 0xf961f2882291e7 0x1792026c04d00fd 0xcac1b5407f8b4e)) (q (w 0x14ce197853286d7 0xd2a20dc32d0835 0xca41a6434b8652 0xdb6195836c869b) (w 0x28222f2c5a71129 0x16742da482384da 0x16ce2ce85b28b6b 0x8920b4c13f02d1)))) (q (q (q (w 0xc9420642258282 0xd061908340881b 0x52a1afc32306bd 0x167c2e8414b827a) (w 0x173e2cf85ce8ba3 0x532297c5a10a5d 0x37c43a414d827a 0x2256138893290eb)) (q (w 0x2652499c57f140d 0x6a447449958596 0x20a61cf882891d3 0x26e21e7c4d9079d) (w 0x1a2c00349b98b3e 0x1a0e34180068d17 0x68a003c689000d 0x1abc0d146898d5a))) (q (q (w 0x68e35981a28d5b 0x892357c6bf0449 0x1b0c11246b38d82 0x1afe36c838e844b) (w 0xe3a360c6db071d 0x1b841c746c38dbe 0xe3e371838e8db3 0x14ba206c6e90819)) (q (w 0x1bcc29746db8dea 0x1a2638586888a5f 0x1a0a35fc70b0d7d 0x1c3435646838e1a) (w 0x1b0638686c08d5b 0x1a9234dc7090d35 0x1c2436846a58e12 0x1abe38486ae8da3)))))) (q (q (q (q (q (w 0x1a72206c7090819 0x1c0c003469d8e06 0x68e38181a2800f 0x1b4a361c7030d85) (w 0x1bbc37346d38dde 0x1b8637786ec8dbf 0x1b62345c6ef0d15 0x1b3436546d98dde)) (q (w 0x1a8636686a08d97 0x52355c6cd0d55 0xcb400a43998732 0xca61948014865b) (w 0x52366c7350029 0xc7c00a46e38f5e 0xcae1958014863f 0x52197c32f0029))) (q (q (w 0xe7c00a43938726 0x1b9e3a78014873f 0x52374c7a50029 0x1e0400a46ed8f32) (w 0x1bce3db80148ddf 0x5237ac7bb0029 0x1ea400a47038f3a 0x1c2e3d080148e13)) (q (w 0x52386c7690029 0x4c1d040158e2e 0x3600683a08027 0x21d2008c0110741) (w 0x50c36d43a184e6 0x14be0a1852e8db7 0x20a238bc91504d1 0x18241204735872a)))) (q (q (q (w 0x88c11088bc8e9f 0x4400987b28ed3 0x15d23c0c805001a 0x83c166479982e2) (w 0x198432c85ff0c72 0x19723cec5930b6e 0xb3c12947a183a2 0x1e96309863d126a)) (q (w 0x21b23d4c2f104c9 0x150c2ce81bb075a 0xd543b947af8a82 0x102c1ab86848f6f) (w 0x1fda3ddc449089a 0x55412a4829866e 0x1fda45ec22710eb 0x160c3e049158b06))) (q (q (w 0x28261f9851e940f 0x1fd2512c5830ee1 0x5c42b94a278b06 0xb8c18d4a298ba6) (w 0x274c50a82051457 0x28be1988438945b 0x18a42bc85c90cdd 0xcc1284a318c1e)) (q (w 0x6c44da82291467 0xc7418b899503ca 0x101445d49b590f6 0x12944a04a35880e) (w 0x28e605c80f6946f 0x181c12c81450a85 0x28ee21384210152 0x21e251ec893047d))))) (q (q (q (q (w 0x72e330865d0396 0x19e243cc4670c49 0x38c40b4a3f8c6a 0x26d616389b49483) (w 0x94c01981cf02c5 0x198432e861304a2 0x84410281b09487 0x222626788888423)) (q (w 0x3da522c6670c19 0x36c0534a47816a 0x1c3494a49882e 0x38c480400781ae) (w 0x1a4e113826d01af 0x109229bc5370c19 0x12542104a4b8152 0x293e267850e949b))) (q (q (w 0x9b448b4a51892a 0x2956249850e94a7 0x197252bc4f30f01 0xbb451f4a598c72) (w 0x293a52ec4fd14b7 0x13d43c04a4f8932 0x2ac3454a5f89f6 0x4400986ee94c3)) (q (w 0x4437a4a63801a 0x108a532c80d001a 0xbb418c4a678926 0x29ae136826494d3) (w 0x1cf2536c06f0119 0x29be09e81430a82 0x144a538c0e50de9 0x19344034a738946)))) (q (q (q (w 0x192a53ac59d0b46 0x18bc3274a778b46 0x1eca53dc2a914f3 0x19ba53ec0db01c2) (w 0x108253fc1d903b6 0x19ca540c3250642 0x17ea541c1d903b6 0x3da542c66f0b92)) (q (w 0x89c12b4a878152 0x2a2e17c8a3e9513 0x2a3635f86f70b69 0x2a3e2ce81bb0752) (w 0x2a32548c337119d 0xd3c1bf4a8d8b3a 0x1ae634486b89527 0x16d2372c6bf0dc9))) (q (q (w 0x9b41294a958376 0xbd44ea4a97844e 0x2a662d0854093ab 0xa14357c6af0d61) (w 0xc541628a209537 0x29da54ec26d05ce 0x6dc3284a778b3a 0x16bc19e88ce953f)) (q (w 0x29e61518a789543 0x193a534c13314d1 0x10c2b24aa3856a 0x76c0eb89fc954b) (w 0x2aa62968540954f 0x108c213833d1469 0xf442b04a819502 0xb1c54b4aab8796)))))))) (q (q (q (q (q (q (q (w 0x2a960208aa4955b 0x17f235ec6850d79 0x14b429f4aaf8ba6 0x2ace1f486dc9563) (w 0x2ad613682c7122d 0x2ade2ed82f712bd 0x2a3255cc2e70629 0x2ac3424abb875e)) (q (w 0x38c1354abd8dba 0x2b06309865c957f 0x167454a86b70df9 0x168c2cf866c952b) (w 0xb5431986709587 0x2b1e1d7853e958b 0x2a92564c5d30cf5 0x103c21c4acb8a5a))) (q (q (w 0x2b3e14e8304959b 0x135428883c90cd9 0x2a662ce8a9895a3 0x2b4e2d881b70c99) (w 0x29aa56ac2d50609 0xdc1944a6b844e 0x2b661f7838095af 0x23162d888c515a5)) (q (w 0xcc33085bf02c5 0x2b4e1638ab5155a 0x2b6e05780970845 0x3400980110dd1) (w 0x2a7e0dd8a9e95bb 0x15da56fc0cb0de5 0x132c40c4ae18ba6 0x2b96169867095c7)))) (q (q (q (w 0x298a573c4cb08c1 0xea44674a638f1e 0xd3c5734ae9874a 0x16742d0853e95cf) (w 0x2bb62ec88b895d7 0x2bbe16585bf10b9 0x207248ec5c91239 0x16ca578c3a50752)) (q (w 0x714579c6d90df6 0x2bde38385ce95eb 0x2be633e826108c5 0x2b5257dc62d0c9d) (w 0x5dc2b94ad58546 0x84c5104afd8bae 0x1c0a54ec2e7153a 0x1f5c009800d0022))) (q (q (w 0x2c06171831495ff 0xb9418a4b0384da 0xb6a583c26d160b 0xfb428942db8d8e) (w 0x2c26307867c8d8f 0x18d457782f10cf1 0x2c36562886c9617 0x2882587c4050841)) (q (w 0xb845054b1185c2 0xdf2505c213040e 0x14b42a14b138676 0x2c5e1d4864a962b) (w 0x2c6610e81330631 0x10d421b83b90699 0x2c7600580c91637 0x196a58fc39b0989))))) (q (q (q (q (w 0xf1c2874b218c72 0x245c44a81629647 0x175c2bb4b2584e2 0x2ca6198837c964f) (w 0xd32595c01115ad 0x10dc1dc8b2d801a 0x12ac5514b2f886a 0x135426786d89663)) (q (w 0x135426786dc9667 0x2cde1f48510966b 0x1b1a526c4051499 0x4c53246c78942) (w 0x119c21a4a65901a 0x128c2874b39881e 0x2cf607188509677 0x6c259fc3df0cf9))) (q (q (w 0x118a109c213040e 0x2d0e0688b41869e 0x2d1623186150ae9 0x28ee51d829d1251) (w 0xcaa5a3c2b50609 0x16a42994b498192 0x115e22b89be8a67 0xcb24dfca3304a5)) (q (w 0x18ac3364a33882e 0x2d361138b3c9697 0x2d3e2de84c11061 0x2d462ed82fb0ced) (w 0x2d4e13889f91649 0x24e24ebc2f513ad 0x27e45a9865b039e 0x2b625a9c2710c6a)))) (q (q (q (w 0xf2c2884ad980c6 0x9bc3ab4b5586f2 0x2d66350814a96af 0x3d25aac3e916a9) (w 0x2e44cd4b5b80ba 0x2d7e081811c96bb 0x14fa5b0caa7060d 0xd325b1c3350b5e)) (q (w 0x5140c84b658776 0xde402e835e96cf 0x2da61a9837886bf 0x14421afc35f0701) (w 0xcf440e4b6b9556 0x2c8c289481d8b5e 0x1ae635c81fc9647 0x2db61e483c50ac1))) (q (q (w 0xddc07b4b6b96d6 0x2dc637f85d096df 0x2dce191832106f1 0x2dd604580270111) (w 0x98a0fdc1fb0611 0x13cc22d4b7782d6 0x2dee0e0814a96f3 0x109a514c58d1451)) (q (w 0x15ca5bec33f017a 0x23b6331857111da 0xdaa5bfc2af0c99 0x15a62b48b8187be) (w 0x14c1ee845912c5 0x13241ca84c288b3 0x1326096892a8987 0x224045802700e1)))))) (q (q (q (q (q (w 0x226094894c804f 0x19625c1c4cb0ce1 0x2e1e31b8b858b6e 0x282a4cbc9971389) (w 0x16b429f4a0b8ba6 0xc542f5885c9713 0x2e2e4af85db142a 0xdaa5c6c5bf0cc1)) (q (w 0x117c5c7c45d07ba 0x26c417083169723 0x2e562c087589727 0x2e5e01b854d02c5) (w 0x9a40b389bb1029 0x26ee41082d301a2 0x2e662dd815b0aa5 0x96e2b8825b0ae5))) (q (q (w 0x15425cdc5310aa5 0x27da5cec5870a62 0x37c37349f783e2 0x103c22f4b9f81b2) (w 0x2e8e0b389329743 0x2e9606580c90dcd 0x24f24d1c1791345 0x2502508c2271422)) (q (w 0x1440bd4941866e 0x161c298825a974f 0x2eae0e08a8c9753 0x1eec06980d50d19) (w 0xf525d6c6dd071e 0x1a6c36e43cf879e 0x150a5d7c14b07ab 0x1a4c4b74bb1866e)))) (q (q (q (w 0x2ed60f1817a9767 0x28b25dbc4bd0cc1 0x12c44a04a2d8272 0x2eee0728ba09773) (w 0x125c5dec4cd0a1d 0xacc54f8308977f 0x11dc23e8422953f 0xdec03187149783)) (q (w 0xc8419183e707fa 0x2f1605f84249787 0x27625e3c321064a 0x10924ecc3151606) (w 0xc841928b038172 0x2f2e298861a9793 0x2f3621980350869 0x2e45e7c12501e1))) (q (q (w 0x2f4e15a898497a3 0x18c0ca82170e29 0x2dc078421780b2 0x22925ebc12517ab) (w 0x134c0444bd9856a 0x2f762ed867a97b7 0x22c25efc3fd0a49 0x112a5f0c3250646)) (q (w 0x19ea5f1c3250646 0xc7a5f2c5d909da 0x226a5f3c013001a 0x9e412c489b818a) (w 0x13fc33d4be982ae 0x2f243cb4beb8bb2 0x2fb615683049793 0x3da5f7cbc70f2d))))) (q (q (q (q (w 0xf7422f4bf180c6 0x119c22e4bf388ba 0x2fde13d825297eb 0x10da5fcc2bb1069) (w 0x26325fdc4350772 0xa4c33c4bfd841e 0x17242b042938532 0x2ffe2c586208533)) (q (w 0x1882600c5870c41 0x4d42934c038b22 0x116c029845c980b 0x30261b18460980f) (w 0x302e2078467180d 0x1882606c0e108c5 0xfe42944c0f88d2 0x23b62e988ec9823))) (q (q (w 0x196c609c2490aa5 0x305e265851e982b 0x172438a821b0bf9 0xde42b083e707de) (w 0x306619383210646 0x301a60dc36308c5 0x48c1824c1d8c22 0x27c2610c2b5183f)) (q (w 0x1492611c36702e6 0x8642ff4c2589e2 0x2f9e0088be6984f 0x2f9a590c5b71641) (w 0x13bc2934be78f5a 0x30ae0f285fa9853 0x223a616c5310aa9 0xc8c1be4c2f89c2)))) (q (q (q (w 0x18ec2484c318642 0xf6c33d4c3389c6 0x301c1954c3587b2 0x30e63088658986f) (w 0x30ee1d983b70866 0x301a602c4f11809 0xabc11e4c3d882a 0x310625188de987f)) (q (w 0x1d32621c27b0c45 0xf6c2fb4c458b26 0x1eac39986b8988f 0x31260a285588d73) (w 0xc12625c5dd0bed 0xdac22d4c4d8252 0xc842be853e989f 0x105422e4c51864e))) (q (q (w 0x31562dd855898a7 0x183462bc21f04d5 0x316e0ef85d098b3 0x20c262ec4bd0865) (w 0x5c41334c5f897a 0x318e340826498c3 0x257a632c4930cbd 0x13a433a4c678b92)) (q (w 0x2bb62768aec98d3 0x1592635c50108e1 0x59c0b887a70b02 0x1582636c3270646) (w 0xc9c1918c6f8b02 0x9ac10f883698e3 0x1b7c354483798da 0x1734031816907e2))))))) (q (q (q (q (q (q (w 0x31c42b28b7306fa 0xc1c483230b02 0xe161c283270642 0x162436fc5bb0aa5) (w 0x54c1c287a70a62 0xbd417787b90362 0x31ac3a6883705f2 0x112c068861d0f5a)) (q (w 0xe163cd8323064a 0x5c40fb858d0321 0x1640758145116e 0xc8c2c1837d0a86) (w 0x112c3a683270642 0xc1241bc323064a 0x8fc30680e70512 0x1a8c356829f0442))) (q (q (w 0x150c0ef814702d2 0x1e9c2be8a050ac2 0x112c1c287a3106e 0x1eac39983250646) (w 0x1e6c19383210006 0x19944ab87b88513 0xe162e484cb0c52 0x2a6c18282830d5d)) (q (w 0xa0e00287ab0e66 0x66c35986a702d1 0x77c00280030506 0x14075837c800b) (w 0x15842b283850c1a 0xc9c19083250646 0xc8c22584470b02 0x16144879b064a)))) (q (q (q (w 0x1d32141c2f904d5 0x1d9c113826704de 0x1d32144c0d10512 0x143d3828902e2) (w 0x1e6c19283230896 0xa261378252800b 0x6c45f3863f12e1 0x15440a9834315ae)) (q (w 0x2f9a1c2c7ad0aa6 0x16ec2dc81b111aa 0xd841b385d7070a 0x1eb429889f10ae6) (w 0xe160b8858d081e 0x1c542a1821b16cd 0x160c618805900c6 0x16340b883850f46))) (q (q (w 0x19963a683270642 0x1abe62885ad0bf5 0x1abc3d18c451831 0x2dcc10d85c907ce) (w 0x30c403187150ac2 0x1d3433287a70b02 0xc9c19184650f3e 0x55c4634005800a)) (q (w 0x2c0c3cb466584de 0x161908325000a 0x112c63680d11439 0x1abe13983250646) (w 0x1e9c10b85811861 0x31b43cd83850b26 0x1dfc3a682730d5e 0x230c1414217800a))))) (q (q (q (q (w 0x15942b081670b92 0x85e10b8bc8870b 0x1abe19383210a85 0x8640c680591861) (w 0x31b4357814504e6 0x85c3d1874d0b06 0xc12002c0050efe 0x4c3764217855e)) (q (w 0x1abe3e38011001a 0x118422e83671465 0x20de0ff88648e2b 0x21960b682030329) (w 0x230e1d78477071d 0x58246ac46b0c41 0x15440e689f1806e 0x19643078553143b))) (q (q (w 0x5a2519c5b710d2 0x2a6e2b0856503be 0x1442581c5310f31 0x1a32075c37f01d6) (w 0x24a2059c0b3018e 0x32434749298946 0x10546174b678826 0xbc44af4b73896e)) (q (w 0x74414581b09793 0x6325f3c65d0cb2 0x8fa60cc0330052 0x10545bc47698ed2) (w 0x544106819096f3 0x1624581406780ce 0x8f40e086509607 0x134c40d4c2f8572)))) (q (q (q (w 0x188c2cb872c988b 0x9c44c84c5184e2 0x31b606f86cc98d7 0x3c2638c1c91831) (w 0xd542b24c738246 0x31de169830498eb 0x31d263cc2e316ed 0x229263ac143027e)) (q (w 0x164c3964c7b8926 0x31f45d8873c98fb 0x31fe2bd8143027a 0x10dc5dd80cb0d99) (w 0x32c43a4bbb963a 0x7a4431825290eb 0x9bc11380dd0192 0x21c6072887090c7))) (q (q (w 0x186c43a88630d9a 0x1cfc2998c750e72 0x1004396826f0b1a 0x31fc39b8c7d0c1a) (w 0x89c0a181410c56 0x24d450148638af6 0x21c436680dd0192 0x31f613782270e82)) (q (w 0x24d40c082f104c5 0x9bc113874104aa 0x5bc06f826698ff 0x9bc63f80c90d9a) (w 0x1cb44318747044e 0x4a44b54c818e6e 0x32c63f872c92d7 0x218c3a387371902)))))) (q (q (q (q (q (w 0x3206137872c98ff 0x2ec60a1813d1761 0x1cfc63a8b3d0e71 0x89c5d8873d0b12) (w 0x320443187470af6 0x2762431c72d18fe 0xb1c55a814f0312 0x9bc43187450e82)) (q (w 0x1d1c0918a4e8313 0xd4c43a8c7d151a 0x159439b83ad0e72 0x2ec4537854318ea) (w 0x164c2c6873d0e7e 0x6640a1813d027e 0x218c2bd82270e66 0x1cb40c4873104de))) (q (q (w 0x103c2328bba8313 0xcc439b8739069e 0x150c5d889330aca 0x164c2c6873d0e7e) (w 0x15ec0a1813d027e 0x4fe39681890e76 0x55c0d885331231 0x24b20c4c741029e)) (q (w 0x72439881970246 0xbbc0d88251124a 0x4fc3a0809f0312 0x5c440b81e90152) (w 0x626137822704ce 0xbbc0d881c9137d 0x1b340aa8029032e 0x7a440b816f0312)))) (q (q (q (w 0x4fc113874104ce 0xa40c9418984de 0x4fc1308c6d02aa 0x1cc20ccc09904de) (w 0xa40cb8c730432 0x98c02886cd02aa 0x62406880990332 0x2a4137813f044e)) (q (w 0x5ac17a8268827f 0xcc42c185428313 0x12c420087370872 0x18ac452860d0926) (w 0x1d040a088bf0e8a 0x50e14e8143027a 0xbd413480d918d9 0x9540aa814302d6))) (q (q (w 0x1cf4137822704a6 0x31443a1813f0cca 0x37c45e86cc8287 0x50c3a3885101b2) (w 0x4fe09f826f044e 0x118a0a1c1771379 0x3194210419981c6 0x4fe09f872c8d9b)) (q (w 0x1932396c8590891 0x16f442e4731856a 0x1cde0ad85c48e67 0xde239cc5d312bd) (w 0x165c311473b875a 0x1cfe1dd834a8e7b 0x19b23a0c61108b9 0x28ea3a1c62b09a6))))) (q (q (q (q (w 0x2c9a3a2c3370b06 0x48407b416d82da 0x26c44f389248e8f 0xf7c4b148599726) (w 0x9024dec57310c7 0x4fc397813d016e 0x26f43cc413d8282 0x5062518422827f)) (q (w 0x2852397c42f1739 0x8044cc49bd8bb6 0x279e1ec852893b3 0x2382537c6310c19) (w 0x180c45848e189a6 0x23b2568cad1078a 0xf6c03f48ed8b16 0xd2a593c5f70bfe))) (q (q (w 0xfe42ff4b3d806e 0x11945094b938b7a 0xc9c2974bb1881e 0x1b6e19386da8a5f) (w 0x2fd2508c2711421 0x9bc45e4bbb881e 0x28162be8a04917b 0x2b2a5fac57d13f9)) (q (w 0x8745344c518afa 0x30ee1da8c3a94d3 0x230a432c58d10c9 0x16340b648c38b3a) (w 0x1cd625c873482db 0x2aa23d2c6350f49 0x12b440e4aa98afa 0x270e13689c2903b)))) (q (q (q (w 0x2c7a462c1b51189 0x4944a64b1f8722 0x2c762098b1c98db 0x2ba2550c4ad1541) (w 0x16445194ae9874e 0x2bc62568af09467 0x31d638f857d0e41 0xe3a63ec14f1569)) (q (w 0x298224ac4950942 0x2caa530c13d016a 0x5241204b2b8026 0x320613b862298ff) (w 0x186a641ca670cb1 0xeec3304c858a66 0x32261f3837e990f 0x1d2a645c2710c49))) (q (q (w 0x2cf2646c97f0b2e 0x32462a98c8f8772 0xd5420580d30895 0x32562cb8c809927) (w 0x1af264bc46f0a45 0x1ae609e81fd0d72 0x2fec01b854d0699 0x1af61aa85608a9b)) (q (w 0x1fc456e4c998a5a 0x326e31a861a95bb 0x32762df82cb0cc1 0x22ea64fc0d30891) (w 0x206c22380d306b6 0x1bac26e48bb827a 0x1ee440586eb8d82 0x2d260658b489943))))))))) (q (q (q (q (q (q (q (q (w 0x328e25689110841 0x12ac1f781270a25 0x340098014824f 0x148a652c7250022) (w 0x13a423149e793ce 0xb941398268994f 0x32ae2328c5c9953 0x193a144c2270511)) (q (w 0x4ac0fd4cad8566 0x11c025846083f7 0x13ac06d8714995f 0x135c3364cb18016) (w 0x136443646318c62 0xde2659c13d09ae 0x88440f4cb58b06 0x32de30a8438903f))) (q (q (w 0x32e628883a70a1d 0x26e2486c13d1219 0x4f43d749b9827a 0x19fe09e867e8f5f) (w 0x28d2341c13d0d05 0x4f43464a35827a 0x1a1609e86848d1b 0x1ad2345c13d0d15)) (q (w 0x4f435b46b5827a 0x1ac609e86b08d6f 0x1ab2344c13d0d11 0x4f40d146ad827a) (w 0x1eee09e87ba8347 0x1a540c13d1501 0x4f45864007827a 0x21b609e886c961b)))) (q (q (q (w 0x2a5255ec13d1579 0x4f45d64a95827a 0x1da609e8768975b 0x1ad2059c13d0165) (w 0x1aa40b4413d8d16 0x32ee0488aa50d16 0xd5c2e786850e01 0x32f640a88b1079a)) (q (w 0x14c40b885890ae5 0x330603f85f8997f 0x18e4133816b0361 0x1a940b44cc38c26) (w 0x443854cc58d62 0x331e3f28013001a 0x1172664c68d071d 0x321a665c41701ba))) (q (q (w 0x26f44af4c878772 0x654015818e937b 0x333e3098658999b 0x1182668c91b0aed) (w 0x111a669c71506d6 0xb3266ac4d906a2 0xb6a66bc1a50356 0x51c11e41a38346)) (q (w 0x3366137891685b7 0x336e0b983670ae9 0x337626884cd0db9 0x236266fc1db0b9d) (w 0x236613487a902d6 0x338625880c50b8d 0x21d2671c3331991 0x8643ae487584de))))) (q (q (q (q (w 0x16942d5865a99cb 0x33a6025896299cf 0x3032675c5850ae5 0x26e43374c0d86ce) (w 0x33be05f80f299db 0x302e605840f189d 0x25462d585a712a1 0x2e9e1318ba704c9)) (q (w 0x16a42d5840f0c35 0x46a678c227189f 0x1adc57b4cf3826e 0x9ac1a7895495ef) (w 0x6b44d68ce692ab 0x27c42a841ad9012 0x339c4044cf58aa6 0x7dc184829d056a))) (q (q (w 0xc1a67bcce50f1e 0x103c6554cf9825e 0x12f42078bcc9957 0x33f624988e099f7) (w 0x98a4efc9df0871 0x16ac6344cff844e 0xbac40a45ab8b4e 0x3406071846098d3)) (q (w 0x9fa681c2d31841 0x34161358269044e 0xb4c683c0d104d5 0x18b424d864a9a13) (w 0x343617c89ae9a17 0x118a687c4bd1709 0x33da446c0e3111a 0x3396672878f0246)))) (q (q (q (w 0x8f267bc05506d5 0x18ac3264d11828a 0x16942d385f69a27 0x1a2c3544d1599ca) (w 0x26e268cca9b1a2f 0x49407b4d1b892e 0x34542cb875c9a3b 0x6a416883149a2b)) (q (w 0x1af20d7cce5035e 0x142a168c8150c0e 0x2fc51e4d1f89a6 0x348e30588149a43) (w 0x20d2692c04f06d5 0xcdc2124835853a 0x144a694c0bf1a4f 0x1f940928d2b8956))) (q (q (w 0xd543eb4d2d87ce 0xffc03185ab06fe 0xf9c1ce83970e4a 0x6b669681ac872f) (w 0x169c2fb858d0eb9 0x339a1cecce50b4a 0x52400343ff906a 0x3c412184d318a2)) (q (w 0x88c09280b70a22 0x1eb467383ff053a 0xffe68a88050fca 0x20222d5c2e50635) (w 0x1fc43bb83ff11ee 0x17dc1f38593035a 0x17ec4a8880d0fca 0x1d7467285a50b4e)))))) (q (q (q (q (q (w 0x1f5a0d6c7fb0f1e 0x15ec1bf83550d26 0x1c9403183e70bee 0x16942d385fb07fa) (w 0xb4c57143ff99ca 0x103c40481af08b6 0xcdc3e38cab08ca 0x17dc2c982730fe2)) (q (w 0xcc467285a50b4e 0x20d60198160835f 0x11942078557086e 0x6a62d485a50352) (w 0x88c18c829d047d 0x3dc08f800705ca 0x1f1c05f833901e6 0x1f5c0d785990352))) (q (q (w 0xd3c1ac83550662 0xffc3bb837f0702 0x6b41fe872500c6 0x15ec1f3839d0ff6) (w 0x16942d385f70bf6 0x25444068ce50f5a 0x1d120d4cd150f1e 0x25c30641ad8946)) (q (w 0x1a14056822301e6 0x31fa0d7c3810676 0x2dec29f439d8176 0x88411e43ff8a86) (w 0x13542e5866c8b53 0x254667887c68f1f 0x18c07a8c51035d 0x1ac435686bb03fa)))) (q (q (q (w 0x166c56a830914fe 0x19342d8852d0f5a 0x18ac68a8805055e 0x2fc19b8a3c835f) (w 0x13ac232852095c7 0xe0419b89508a43 0xd4c2d88bae92a3 0x126c1bc853f0a86)) (q (w 0x33c43e383371476 0x166c4a8806104de 0x1ddc2968b630f5a 0x18402e8d188eef) (w 0x1f5c1aa8c9306fe 0x1dde29687ad0eee 0x254619b849b161d 0xd5420484d7088d))) (q (q (w 0x2c3e34486f69477 0xfc25bdc223000d 0x111454d43f18dca 0xe3a372c52d18a2) (w 0xff43924baf89b2 0x339e097812b0fca 0xe5c40681af0eed 0x15ec67383e707fa)) (q (w 0x164c3f8858d0ff6 0x33942fb85fb0eba 0x1f920d7c5a50b4e 0xf9c67381af1a56) (w 0x33942d285a70bf6 0xeac28941af8352 0x150a1cbc3ed0702 0x244342833b0042))))) (q (q (q (q (w 0x1eb407a80f718a2 0x1dde2968d15100a 0x28d419b80af0849 0x2a6a402c7ad0b36) (w 0x33c635280d11682 0x103c67880ab01e1 0x17434288050f8e 0x166c59a877700c2)) (q (w 0x1f5c265852d0f5a 0x2b1c289480589a6 0x1f5a563c3ed066a 0x1f1c40a821f189e) (w 0x11ec52884790c1a 0xdd454d44798a1e 0x1b74354877700ba 0x201428884790db2))) (q (q (w 0x166c2968b6b158e 0x1aea23cc12f0f5a 0x7f4030805d0d06 0x1f1c65587d688f7) (w 0xdfc198833706aa 0xff439280630702 0x132c45c459b87ce 0x1f9423c8511101a)) (q (w 0x339c3fd87f10b36 0x15ec2c6859307ce 0x20243ae85f70bf6 0x16942d381a9035e) (w 0x2b6c00341a999ca 0x18b423b864a835f 0x206c073883288f3 0x34c06a868c8b37)))) (q (q (q (w 0x169e14e86608b4b 0x258a392c26f102d 0xcc4443475d80a6 0x85e09782168eef) (w 0xc6a3d6c4ab129d 0xb5435a47c784e6 0xb943e347d785ae 0x1f96026811a8f8f)) (q (w 0x159a3f8c4031945 0xff42fd47fb82ce 0x20263008562900b 0x20360ee81e10ac5) (w 0x213a56dc339084d 0x2372427c8c9066e 0x2a2a627c89b0c16 0xd742254ca389e2))) (q (q (w 0x1832672c5a50d1a 0x1ace2d181a10d66 0x111c673c3cd1695 0x48c07b4cf189b2) (w 0xff409a85289a2b 0x34b62018d269a57 0x2f7a697c0d118e5 0xbe433d4d3189e2)) (q (w 0x34d62e984f11a67 0x1aca69bc2f90e71 0x16c432646b38b42 0x29ae1728a6a9a73) (w 0x34ee3c38ca30f29 0x2ab455a8033019d 0x3c42d284949a7b 0x100c211850509a2))))))) (q (q (q (q (q (q (w 0x35060688a6a9a7f 0x19326a1c2c71485 0xe94289462f8c5e 0x111c1b98d149a8b) (w 0x3ca68ac403084a 0x3da6a3c44b06e6 0x108c69f8505003e 0x1d8a69fc403084a)) (q (w 0x7c65185a5175e 0x48c4cd80f70ec2 0x2f046a38d3f0eaa 0xeac3ad874d1a2a) (w 0x2ebe2018423084a 0x34562018d470849 0x2e45d7874b1a82 0x35063248242975f))) (q (q (w 0x16742d18b7f0f19 0x1dbc651877c9a8f 0xab41214d498ef6 0x41608282429a97) (w 0xe3a6a6c68b0449 0x353e19185a506a2 0x354615581470485 0x21443b0821f1181)) (q (w 0x34a43a448c19946 0x12746a74d538806 0x35561d5875b1a9f 0xc640e5889d04d5) (w 0x94082489d8352 0x111c1b980f71aaa 0x2fc21184251036 0x4165d784030e92)))) (q (q (q (w 0x113a6aac0bf1a59 0xe3c2d2801f0246 0x344460876309b2 0x1d343a5827f1a2a) (w 0x108c21283ab0eb6 0x4145e087550806 0x18745d78749017e 0x230409b8c969183)) (q (w 0x10743aa81050996 0x2fc2118493087a 0x18745d784030e92 0x4165d787490ad6) (w 0x7841c786cb05b1 0x2ebe1598d389183 0x2f062e984f11171 0x34e619c83511991))) (q (q (w 0x15d24fdc1a913f5 0x2b941324d5782f2 0xb7c1324ae58c52 0x12bc6644d598352) (w 0x1832061c0c3093a 0x201a6adc5a30b42 0x22726aec59d11fa 0x1cc02b489d9582)) (q (w 0x18cc140867080af 0x16142e98a1a8c67 0x357e36c852e9583 0xbc25e4c1a91791) (w 0x126c36e42f18352 0xa9c2d44d61895a 0x204c556877c8b53 0x26064c089f29ac7))))) (q (q (q (q (w 0x35962db8869053a 0x34e619983571a71 0x16ca6b3ca8b0fd5 0x174c6754d69875a) (w 0x296c3b24d6b8a62 0x183c2a84d6d8efa 0x2c605880c29adf 0x15426b8ca8b0ef9)) (q (w 0x20f46b9c5310b0a 0xb826bac7710ee6 0x6a40d842e18352 0xb7e0d482de8363) (w 0x234238bc1a90e2d 0x6a449248d18352 0x27160d489c4924b 0x28324e1c1a91385))) (q (q (w 0x6a450a4a0d8352 0x22fe0d488be942b 0x27e2179c1a905e5 0x6a450149f98352) (w 0x1ea60d487a89407 0x26d2006c1a90019 0x6a44e949b58352 0x72e0d481ca93a7)) (q (w 0x42108c1a90421 0x6a400940118352 0x2c2e0d48b0a8027 0x2c42597c1a9165d) (w 0x6a45964b118352 0x2e2e0d48b8a965b 0x2d4a109c1a90425 0x6a442c4b538352)))) (q (q (q (w 0x282e0d48a0a90b3 0x28b24cbc1a9132d 0x6a45f34a2d8352 0x20de0d4883697cf) (w 0x3342595c1a91655 0x6a448d4cd18352 0x26f60d489bc9237 0x330a46cc1a911b1)) (q (w 0x29dc40341a98352 0x35de006870c9987 0x18326bcc0df04d1 0x191429b4d7b9a9a) (w 0x35f6302864c8c8b 0x10926b6cd6d0ef5 0x4d45ef40b18162 0x4c00887089aff))) (q (q (w 0x33941c74d81801a 0x361617c82629b07 0x1f1a6c3c40312b1 0x4dc4e14d898432) (w 0xc5c15f88369b17 0x1df26c6c2ed0636 0x26c45064d8f91b6 0x5ac4924d918432)) (q (w 0x4c0088d769b27 0x36560a986de9aef 0x54c62a4d978b26 0xec1bf4c558b26) (w 0x366e1788a209b33 0xe0e1c1838709b9 0xe1e1728137062d 0x1b9a26ec2c1106d)))))) (q (q (q (q (q (w 0x20da6cec00d0026 0xb7618e831705ba 0xb0450a88371455 0xbec5ee42dd85ba) (w 0xa6a515c8bf106f 0x23640d8822d021e 0x1814688855891b3 0x2a6a5eec64f0b5a)) (q (w 0xabc3284d11954a 0x1a3401f844a9b3f 0x4bc05785a501ea 0x181411e4da18806) (w 0x369613781049b47 0x1ad2616c5891859 0x1dea6d3c29f0556 0x3643744da9817e))) (q (q (w 0x36b637e85b29b57 0x14f46d7cda30c9d 0x36ce0ea88be9b63 0x28126dac5db117d) (w 0x15626dbc84118b6 0x36ee2c98db98b6e 0x210a6d0c0bd1b41 0x55c6164a2b9456)) (q (w 0x5c42b387e0985b 0xf2c1e8826302ce 0x12bc3cf86eb05f2 0x36941138d8708ee) (w 0x21426dec94b0eaa 0x47c6dfc0f101a2 0x48c6df4dc1844e 0x328c6e08d8d0f26)))) (q (q (q (w 0x4146d282270172 0x1baa6c6cdbd1312 0x368469f4dbd88ee 0x128c545877a9b43) (w 0x36fe6c68d870996 0x361a02dc05b01e9 0x26246a44dc19b7a 0x6c26c6cd8d1b7e)) (q (w 0x34fa6dfc203041e 0x370e6c68bc7017e 0x370c3f484cb1acd 0xe843794d679312) (w 0x34ea6e1c7610f26 0x325c280883f026e 0x1b40fc88b69b8b 0x3ec08381bf0ed2))) (q (q (w 0x9434286910d2a 0xab4091881f0486 0x112c06a80d31b8a 0x2f1c21286eb0796) (w 0x1874201843d083a 0x140423b84930996 0x12c46c680c51ace 0x33620fccd87095e)) (q (w 0xbbc0d8481f82ae 0x14b454d42ef85ea 0x363658188009acf 0x216c0d480991a79) (w 0x10743be8d6318fa 0x1e5413988130926 0x4dc26e87c69ac7 0x34fc3f584dd870e))))) (q (q (q (q (w 0x1e541398d63017e 0x204c3dc87631b0e 0x12523e3c1f91312 0x207a24ac4d11b42) (w 0x159c3fb81691b66 0x1a0c40086a30dca 0x354069801f18c2 0x3dc1e583d101a2)) (q (w 0x48c6e0842501e2 0x89c6d284af0172 0x262440987630806 0x7e43dc87c7092a) (w 0x20403644af9b0e 0xb4c0838301037e 0x1a4434a826b01f6 0x7c400868502e2))) (q (q (w 0x88407b82430ac2 0x48c156821f0c12 0x34406a80d31136 0x37041e583d10896) (w 0x1df405f84250756 0x100c3e38495095e 0x1ee43b18d8708ee 0x208c42a406d83f2)) (q (w 0x12942cd850e8103 0x36941398764837f 0x6fe03681be83f3 0xc540ff820b11b1) (w 0x1a8c6b3420b85ce 0x13dc27f8a628603 0x36fc2ed85fa892b 0x196c1da82c3117e)))) (q (q (q (w 0x12be31a85bd0cb2 0x20606882270101 0x206c04084b11a91 0x6fc03681f91b0e) (w 0x34442f4081820a 0x1eda2cdc06d1036 0x344223884d02e2 0x1b4201859b1036)) (q (w 0x14b43b9459b820a 0x18a42e987710c1a 0x28844d7867b18aa 0x29e405e83311a9a) (w 0x10c19184230842 0x13c40698403088e 0x352417c84b11036 0x1b42cd8da50ede))) (q (q (w 0x2060828081037e 0x6fe27b84ff198d 0x2c22cdc4f11455 0x127420183511a72) (w 0xb6e15582da8163 0x1a46068890110a9 0x2c234ac0bf0101 0x2f1c34a842301a6)) (q (w 0x206c20184470086 0x17da040c06d0102 0x2c62c685d3041e 0x200234ac0111b39) (w 0x344630844706aa 0x9cc20182271036 0x12946c746e58ec6 0x1b420187eb0dca)))))))) (q (q (q (q (q (q (q (w 0xb9439246e58102 0x1d8c3be881b01a2 0x1f1e040806d1316 0x1f1c4098a15070d) (w 0x206c0688ca902d6 0x1d8c03682730dca 0x1e621c3c0810f2a 0x1b9663086170b1a)) (q (w 0x127407b801f1175 0x109421183ab0246 0x89c63088010172 0x1d8c201877d1b4a) (w 0x35406880810f72 0xe1e1c3806d1036 0xd3c1aa8d8d1051 0x111c1c380bf084a))) (q (q (w 0x2043b1806d0806 0x2061138c6080db 0x32e42d283c5071d 0x39c05e851114a2) (w 0x206c1c3c32309a6 0x100c03688b109a6 0x98a24ec403127e 0x26438647c78c2e)) (q (w 0x2156556883e9053 0x89c6ac80d91b85 0x9640a7815510f6 0xb8c0b58cfe90bf) (w 0x215642a885f135a 0x32a414d816b0361 0x26404d81a905be 0x10741138c7d1a7a)))) (q (q (q (w 0x21544e1883f058e 0x41424e8989107f 0x37c06c86ee90ab 0x22fc0b582f504d2) (w 0x360a42fc8bd0512 0x14b42a1833d067e 0x23c04c80810f16 0x26fc3c48145019e)) (q (w 0x100c20e881f19b2 0x89c03684d909ae 0x80c60c433d8efe 0xbd41348099019e) (w 0x107419e88bf02d6 0x5bc6bc433d90be 0x215419e8792867f 0x1dea19ec989020a))) (q (q (w 0x1dbc3b2885589ba 0x262424e8105067a 0x14ba19ec10503f2 0xa14322860d0aba) (w 0x18ac33686330c5e 0xf3419088c08c5f 0x18bc20184470cda 0x19b419083cd0db2)) (q (w 0x12b424d8425088e 0x100c31588191066 0x127441f462f80da 0x2e4317810504f2) (w 0xa6c0d84645867a 0x1bbc0b5809b107f 0xbbc0d4833f04d2 0x89c66c89bf029e))))) (q (q (q (q (w 0xbbc44041a990be 0x22ee165887b917e 0x206c0d4c0d10352 0x236602c818c9183) (w 0x2e431788c10f25 0xcf4082864503f2 0x2e431788548c8b 0x19143b7876503f2)) (q (w 0x416082849d067a 0x1c2a0fcc33919c5 0x1a3219ec0d901be 0xc2224ec0af017a) (w 0x19160de862f836a 0x7e242ac0b91a29 0x2e421281f98642 0x100c42a80d301aa))) (q (q (w 0x215603684d909ae 0x230666c814f05dd 0x26b645f81e50319 0x173a460c8bf1181) (w 0x24406145cf83c2 0x206c02184250842 0x100c66a84470646 0x1b6c53740c380da)) (q (w 0xcdc69c85a51a9a 0xd5406180d30672 0x111c0218323158a 0x41442a881b0806) (w 0x100c5e2406d80da 0x337c18140c380da 0xfcc29241058cde 0x29be53f83029457)))) (q (q (q (w 0x164c5e2c5b71add 0xeac6a74cdf970a 0x206c20184470672 0x63a061c0c310aa) (w 0x19ca0b2cccd02ca 0x1a9436e48559372 0x1b4061895299c7 0x30e0de814c80db)) (q (w 0xde24a9c241047e 0x84c18c43a7874e 0x36404087f899ff 0x5c0b486e30ac6) (w 0x6843598d4d0d4e 0x1eac2d0859f033e 0x31ca353c7750eb6 0x1fe269cc0d3015e))) (q (q (w 0xd3c1ae87ef1606 0x3540a5844b1532 0x1acc353869d0002 0x1e320cec75b033a) (w 0x12c440384dd1a72 0xcfc0ce80af1066 0x19bc26982d30fc6 0x168c201860d0cda)) (q (w 0x36943ad85a10b3e 0x1fe20cec06d0eea 0x167c0b381710ac6 0x1d6c6c2869d8b42) (w 0x3694113819d1016 0x99a0cec06d0eea 0x1d6c40d80d10d3a 0x280433746a780da)))))) (q (q (q (q (q (w 0x167c2d18ca31016 0x202a359c75b0d3a 0x1f8a54cc4d31b0a 0x285c4038a990d66) (w 0x183410f875b0d3a 0x100c0ce85a10b46 0x183410f86a700da 0x1b42d084030b46)) (q (w 0xb4c6838c728d4f 0x1f8c651880b0cde 0x2fc34e821f0b3e 0x9cc3c68b7f100e) (w 0x1684201860d0d4e 0x16742d1819d0eb6 0x34414146a780da 0x141440580f10d67))) (q (q (w 0x1a7410f86a709a6 0x183405f875b11b6 0x6742d084030b46 0xa0c405419d80da) (w 0x67440d866d01a2 0x100c306821f0d3a 0x1d6c2d0859f0b46 0x3643d9406d80da)) (q (w 0xe1c223419d81be 0x1bba1c3c4031036 0xbbc06c82631b26 0x2492353c22701be) (w 0x24d443d4a1798f2 0x6744cd880f04a6 0x1b420188bd044e 0x26b612789ac90f7)))) (q (q (q (w 0xb0c0b58dbf1831 0x89c0ce89bf117e 0x2a660368bd3101e 0xbbc4fd8881107d) (w 0x3364067814f0136 0x107454c88bb137e 0x1b45e9880f044e 0x203a04dc0b910f6)) (q (w 0x22f40ce483f9336 0x21ee113885100da 0x1b420188bf107d 0xbe4131816b137e) (w 0x89c20e8099019e 0x204443d88511177 0x89c05c806d0136 0x98463882ee8137))) (q (q (w 0x26e64a809a90a3 0x25f22c7c58f1901 0x20fa43dc253117e 0x21146c8483f955a) (w 0x204440d84d30fce 0x1e4441f80d11176 0x1e44535840300da 0x554353481b80da)) (q (w 0x89c48f8253126a 0x22fc4cd87928d4f 0x2144131816b107f 0x1a9c04c80cf112a) (w 0x206c1138403083a 0x249416f8b768d4f 0x21461138bf7126a 0x33a45dc227142d))))) (q (q (q (q (w 0x214404c88bb112a 0x1a9e40d841d0d4e 0x6c241fc403107d 0x53c299809f1232) (w 0x225449c881f0dde 0x24f4040887b107e 0x206c133816f03d2 0x53c49c483f844e)) (q (w 0x1a9c41f88bb1ab2 0x2e4113809b1036 0x1a9e24988328137 0x320240dcce90329) (w 0x1b43bc89c70b2a 0x171204dc0b90136 0x9bc3bc459582a6 0x26e036809b04ee))) (q (q (w 0x1e022e2c5d70ae5 0x13bc515483389de 0x21462ee85fa907f 0x21ee45f86570406) (w 0x154a48fc4f70f01 0xd2a49cc5b70b26 0x1cfc2a9493d8772 0x154c01a873e938f)) (q (w 0x53c0d8473f8aaa 0x8a612982590452 0xc7250bc12101dd 0xc7609b8a0d039a) (w 0x1c424acc49312b1 0xfcc43d4a9987fa 0x247e27f891e90f7 0x27a65f489e90e7d)))) (q (q (q (w 0x24fa5f4c06306fd 0x12fc6bb4bf78172 0x36fc40d4c19896e 0x1b94116882507be) (w 0x29ba40dc17118c2 0xcc45254a6f85ae 0x35402e80f29497 0x32062e4857698e3)) (q (w 0x28f2683c3571991 0x26dc1954d39804a 0x36406f86f29a7f 0x12b424d886c9a9b) (w 0x14e629c8424895b 0x9aa587cb0f0b65 0x262c04d4d4f85ea 0x358e64a806d101e))) (q (q (w 0x33226c1c11f01e1 0x32026c3c35d06b6 0xaac0a64c81869e 0x6c26c6c23f0482) (w 0x1f5a100c20d0402 0x12fc3c0420d8d16 0xf9c1bc4d8f896e 0x364e4b185789b23)) (q (w 0x19846cec5bf0361 0x2e1430789389b43 0x236e24988da9b4b 0x26c6d9c2ad15c5) (w 0x370e2e281b09b83 0xbbc1358617045a 0xfcc1fc8b2a9b8b 0x36943ce8cdf0c6e))))))) (q (q (q (q (q (q (w 0xbf41198dc7970a 0x37043f38d630fe6 0x100c533806d0136 0x90a6e0c09b017e) (w 0x23746e04dc9803a 0x13726e0c09b0806 0x1e446b184dd84e6 0x1b43f3806d1b82)) (q (w 0x16fc16f83149ac7 0x82a6e5c2730432 0x82e13982dd0c6a 0x100c05f893f1ac5) (w 0xfbc1bf409b8136 0x3541ae898e9ac7 0x162c2c887ec9b9b 0x19dc1f18a3e9b9f))) (q (q (w 0x146c5214dd18c6a 0x1d92521c2c7136a 0x2641334c8d991a 0x283c0d280cf02f6) (w 0xc6c16082109ba7 0x274e172813313a6 0x10742368137132d 0x375613a8625087a)) (q (w 0x2e2a6ebc275133d 0x1a9c5194dd985ce 0x32546aa87890466 0x37546468dd5017e) (w 0x376e2df82e09bab 0xdf26eec0bf1905 0x12043c04ddf869e 0xd2c1648c869bc3)))) (q (q (q (w 0x15442a9803713e2 0x27c629885b70b0a 0x174c39c8ddb0bed 0x321c1a54ddb9416) (w 0xc626f2c15f1bc7 0x17844af4de7942a 0x17862f0857292bf 0x154c2a882c71bc9)) (q (w 0x27c629885b713e2 0x37962bd8b950eae 0x16dc0ac8de30aa1 0x235a6f1c5311272) (w 0x21a44f084930c1e 0xb9418c48d78b6e 0x15ac42282dc9bd3 0x26545834deb84e6))) (q (q (w 0x98a4cacab502c6 0x5c463e8ded85be 0x257a6f7c279044e 0xb8650a82c905c2) (w 0x86418a8c7d05bd 0xb7c67f495f84f2 0x2c161398b0498fb 0x596139816b02c9)) (q (w 0x221c1988a6719bd 0x124c6b24a678806 0x1de46f5875e99ff 0x175c50a4deb9baa) (w 0x20f410c8de30bee 0x15ec3218a250ee6 0x206c53387ec907b 0xb7408f80f101a2))))) (q (q (q (q (w 0x1b42bd843d04e6 0x1b42c18de50b02 0x379441e80bf083a 0x37ac03685830b02) (w 0x2c84109483d883a 0x56c16f831514cf 0x2c8655a826d058e 0x9b411389bf132a)) (q (w 0x9e40ab89e8932b 0x15fc6f787fc93d3 0x26c2bd89e90fe6 0x20f4163841d0ebe) (w 0x37bc3f6409b9baa 0xb1c20e8de513d2 0x1b42c0857b0b06 0x26f204dc83d0136))) (q (q (w 0x26f6105883d85ce 0xd2c1d983b90f39 0x14c449c855102b2 0x16043c4878b0b6e) (w 0x1b43a5857b0b06 0x26c20e8dd50f22 0x2c62df80b08773 0x17860d8891b0bc1)) (q (w 0x1e443cec58300d9 0x1e2a4f4cdd50136 0x154c2988de38b02 0x1e242db874b02ae) (w 0x1e44036857b13d2 0x26e1dc8dd50136 0xee62e985d514c9 0x183c31c8afd1b41)))) (q (q (q (w 0x2f6c04d49e98cba 0x16fc0e485f69b43 0x266610489989bab 0x37726f2c1e30bed) (w 0x195e32c84030cae 0x19e26eec1ed1bc9 0x2f2417885d91bc2 0x217432e85bf0b7a)) (q (w 0x247c5454de18c6a 0x179e2f38bc8923f 0x17fa6f2c2230481 0x32445ce4deb838e) (w 0x154a648c5910a62 0x154a6f5ccf51bd6 0x179a6f7ccf5038e 0xb544dc45e78b7e))) (q (q (w 0x17da6f8c6710cda 0x2bf40d84b899712 0x37d630786391be7 0x221624988850a7d) (w 0x15442a98c871679 0x16442db89e10c1e 0x100c05c8c82990f 0x107464386550b6e)) (q (w 0xbbc08d46559466 0x354c32a87569907 0x100c46d88688cab 0x2e6a46dcd550fe6) (w 0xcc451e4b9b8b0a 0xb340e689f31aa7 0xbf43538b850c72 0x35543f985b70136)))))) (q (q (q (q (q (w 0x1de406288db053a 0x23743ef41cd8caa 0x1a9e277851e8cab 0x144246dc2ef0e2d) (w 0x6fc54543eb87d6 0x19643078cf4837f 0x8f6433823c9bef 0xb32433c49317cd)) (q (w 0x5dc6a74df98516 0x294246841a9a9f 0x29611688d30536 0x1f403c81f31b25) (w 0xa6e113887480f3 0x202246c46519f5 0x4d4698408184de 0x28d61928a3490eb))) (q (q (w 0x2a5267dc4fd1615 0x119c6054a958376 0x34c63218d749817 0xb7245dc2791175) (w 0x328c0df42dd84e6 0x217e556885e837f 0x1e2556c3231b0d 0x184c572407983d6)) (q (w 0x26b612589ac95cb 0x243240dc58d1035 0x15fc64c490d9586 0x338615d8ce09933) (w 0x1a4242fc26f10bd 0x374c59246918cc6 0x89c138889504a6 0x2c962db8c14912b)))) (q (q (q (w 0x30564bf8d271b9d 0x278c06881e9117d 0x267c4c88895182a 0x2256201841d04e2) (w 0x73260ac2ef04c5 0x367244acc95112a 0x35d632e86610c72 0x2fc26c3c1571271)) (q (w 0x184c1354d938256 0x20ce27288329b3b 0x1fcc2db86571bc1 0x18d469b87fd0afe) (w 0x26c6e087791022 0x26c0e687e717b6 0x25646e34657912a 0x100c32b8d2d0fe6))) (q (q (w 0x225404d81cd05fa 0x206c1ef875c839b 0x197a32bccbf1606 0x206e24983311ade) (w 0x22544088da10fcd 0x2f6e44a875e92b3 0x207c6d2887b1b1d 0x34b43f98bdb02ae)) (q (w 0x25664ac8895039a 0x2bbc6f08db51791 0x2e444a81cd12b2 0xfd61fa8524839b) (w 0x108a44ac8bf0451 0x15ec20188871036 0x1d5a40dc1cd00da 0x73403689598b06))))) (q (q (q (q (w 0x1cdc6fa8b2497b7 0x15ec5ed8b950a62 0x26c17e827f00da 0x196a592c1cd0c3a) (w 0x174c17885bf1baa 0x1b326b7c6350e72 0xecc1a546cd8b6e 0x22fc6fa86cc9b1f)) (q (w 0x16dc2a883310e6e 0x1712366c53115fa 0x185c1324da19bba 0x14c450e8b9a9b6b) (w 0x16dc2bd8b95143b 0x37043668b949b83 0x15ec2018bdb11ae 0x1df2366c1cd00da))) (q (q (w 0x34dc3f58d370ad6 0x1ce405882f091af 0x36fc47485e08163 0x3441a7896097b7) (w 0x15ec0b88dc50f32 0x24540364dc180da 0x235e46b8bc1039a 0x20025e0c1010921)) (q (w 0x169a6e7c7f70afa 0x14ec6c082430b7a 0x108c24986550afa 0x374403680bf110e) (w 0x100c54584f705f2 0x15f43b945a7839a 0x169c6e746558ee2 0x73403688d70caa)))) (q (q (q (w 0x195643087e08b4f 0x235c2d38ca31b9d 0x19ca2d3c1cd00da 0x185c2e4826b05a6) (w 0xd3c06885750aee 0x218626988b10892 0x100c0b8879d0fbe 0x235e366806d0af6)) (q (w 0x7322d3c1cd0b4e 0x124c695479d8f3a 0x11bc6c984230e3e 0x100c21e841d017e) (w 0x1e743b885a70c3a 0x1fb22d3c1cd0136 0x1e740368d2b8b02 0x37022d3c1cd0b4e))) (q (q (w 0x169c36685310b2a 0x1e760e6806d0af6 0xc240fb88fb0bfd 0x90c0a28dba91f7) (w 0x206c212829d0662 0x206e2db86cd0806 0x206a6e0c0df0de9 0x1dca2d3c5a7017e)) (q (w 0x1e742d3881b8b02 0x24522d3c1cd00da 0x12246c0479d8162 0x2c2c2578bc907c6) (w 0x122456e4dd395de 0x2c2c2578bc907c6 0x326c5778dd30afa 0x89c3ce85331b9e)))))))))) (q (q (q (q (q (q (w 0x169c36681cd00da 0x1e762c187de895f 0x235e0e688d7095d 0x221c07b83731161) (w 0x26c6e9c403025e 0x2e40e6806d0caa 0x7a246bc8d7095e 0x22fc01a80cf0132)) (q (w 0x36ec137881f0cca 0x1b3420e88d702ae 0x219c21140358b4e 0x25841a7816d1462) (w 0xb4c04080d10806 0x9bc0b8822704c6 0x2252067c6cd0b4e 0x33c1a780a902da))) (q (q (w 0x9bc04080d112c2 0x33e25786cd0b4e 0x5b645f8a590361 0x9a41fe81ef004d) (w 0x47c09580d118ea 0x65402c80f701e6 0x5b40b582031726 0x124c64e826f0af6)) (q (w 0x100c06780b90846 0x1b342d3803500da 0x34aa013c1cd0136 0x33a4668409b8b06) (w 0x33e0d585d710ca 0x44009800d065d 0x183c4f0887b039b 0x369449c84b7097e)))) (q (q (q (w 0x169c01a802702ae 0x183c32e40278d9a 0xc146a887d6806b 0x1d6c3ab868b055a) (w 0x34c06a80610e9a 0x1d2409780f101ee 0x1d7a0f7cd6f0ec6 0x9c3a8875511aa)) (q (w 0x162c3af41ef83de 0x34c07841ef83de 0x90c0a48768895f 0x1cbc23645a79aa2) (w 0x1b365ff85b71466 0x28cc36688d51921 0x21a2366c5870b6e 0x1cbe2c285b7143a))) (q (q (w 0x219625c84c10d29 0x7bc21e86cd0ebd 0x4844e9871c83df 0x132c52d896e8d9b) (w 0x7bc6eb874a8e3b 0x219e170884283df 0x1d7a46bc5d70bf9 0x8140e541ef83de)) (q (w 0x134c57242058632 0x29662658a8a9463 0x31d6470850f0ec6 0x1e8631a87a11061) (w 0x28c432e81d10cb1 0x31d424987a10ec6 0x9fc07880d111b6 0x20c60f7861d05fa))))) (q (q (q (q (w 0xfa41ba89731759 0x219c3b1897380c2 0x143c65c85110926 0x1d6c3a5871d01ee) (w 0x494418843d0e9a 0xb7c0bb8c568e3b 0xa741648a15047e 0x219e2df8bb69063)) (q (w 0x7441828ccf07a5 0x236c25e8867053a 0x9c3a8874b0eaa 0x1c7430e827f01a2) (w 0x1d2a0f7c0f103de 0x46a0f7c1ef0246 0x219e27783d380ee 0x236e25b84bf0d5d))) (q (q (w 0x3672518c0270ea1 0xc6432e81cb02ee 0xc6638e87548397 0x34417288310395) (w 0x12f4102893a8397 0x132c5ef870e840b 0xa7411f882d0242 0x12f40e582e5040a)) (q (w 0x1d240e580f101e6 0x28c418c8137097a 0x31dc13541cb83de 0x7960f281b083df) (w 0x63a09fc171027d 0xc3416f865b039e 0x9cc63082690c26 0x2852102c2dd02e2)))) (q (q (q (w 0x86432b82c902ca 0x59625e827313d2 0x1dbc3be8cfd13d1 0x31cc6848304861b) (w 0xc6611f821f0246 0x5c4186871d855a 0x124c4a7430d8162 0x1e544f484d31463)) (q (w 0xc36058830d0f0e 0x371218cc1710631 0x14441f38897121e 0x1dbc3be812f09a6) (w 0xc6605881710632 0x1e1c3ca88af10c1 0xc3414e83190eca 0x1c72186c1710162))) (q (q (w 0x5641b4431982e2 0x20944aa4c578a62 0x19b416985c90aee 0x134c430860305d6) (w 0xc3618681ca90c3 0x15da4aac60f17cd 0xd3c0c885250bde 0x20b422580590996)) (q (w 0x1e622f7c60b01e6 0x2a623ccc32f0656 0x5c46e288971b26 0x375218cc3191a5e) (w 0x225e6e2826b123a 0x344078811f0bdd 0x87c3028145112e 0x27a414e823f0486)))))) (q (q (q (w 0x12f42808d3b02e2 0xc643b280270f06 0x42186c30d0396 0x369c2d3431986ca) (w 0xb5c17f85a686cb 0xa8415886b485ff 0x31fc19d88768bdf 0xecc1a648778292)) (q (w 0x72c2c6830c912f 0x3444188204861b 0x81616e811f01e2 0x1df2105c2e10415) (w 0x5c4102876f10c2 0xc342c6820b09ba 0x7c2a141cb8396 0x5c42c68860840b))) (q (w 0xb86110823e8417 0x172416987c70af1 0x113439682eb069e 0x18bc121430d8892) (w 0x36fc5c9462f8556 0x15cc21c85d5165a 0x183c30886390c6e 0x396c58d097a)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14563614787),(3,3173137230899041058820),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,657604719426961424),(19,16979255381),(26,139103456428220),(38,113260906021007),(43,7305658333200229924999),(45,17593662578695),(51,8560068465856640852101),(54,66527433515093),(60,1040455773099253903),(63,1144045712428351662),(64,127005741097110),(68,53332622876737),(77,126459139006569),(82,75566202618122521378521275),(88,140204712976553),(89,15089819494550180372486),(97,1315106070867517444),(103,574474001590633498625774551209),(107,118210453504178),(117,3837359668177857462295),(130,906210496653136089734894305340),(134,4612122900578739322892),(147,8389402641),(152,53332622712849),(158,262463237744553761983627837444),(159,8560329705974331154566),(160,563003285440184340),(161,1071984270167023791),(165,1315079681447600132),(166,1315106069726666756),(178,5132024103725869115171643105640617),(180,161631296610310),(182,1139531664151920812),(196,101166815191190),(204,122060220809414),(206,136349576364152),(209,4649056922773817245740),(212,76471642469111448348393495),(214,55617265986644105547751509),(215,27808467073959402814881796),(216,12483674284),(223,140204712755296),(229,1139537711398051860),(230,124809201172684),(242,105015844151468),(244,101167217893526),(247,6567788570246478528544),(252,32039855016569794759639046),(253,35738154803217),(256,102266461036689),(258,3837377684772436910085),(261,1040424431178752087),(262,2576128482901765028581510140182532),(264,106115355779217),(265,12953534641),(267,563003284097843253),(274,1819486138784964626),(276,6936804533563708219540),(280,1148542163887808659),(286,787363113913812902760973451300),(301,9187550532977523703905),(321,140199679279254),(324,103366241099924),(329,140202632241307),(331,124258908332187),(332,1076417492459208774),(333,117110136447109),(360,495453140528382039),(365,454899300049502253),(366,139101174309024),(367,12953575596),(368,32989308690452),(373,69825297276990),(375,1564844),(376,17114325164),(377,140202632134828),(383,21103644618587364169443817899631476742),(384,14462715784781162397702),(390,69822255232231323395088406),(393,7121298997547969544253),(396,1040451374381850759),(398,1013416031379914917),(399,80273342496835),(404,108311694327940),(405,109411205955716),(406,116008275722372),(407,124804368744580),(414,123155436830816),(415,104465954054279),(416,11953940565911115702276),(421,116561924366468),(422,125358017388676),(431,98531291680774055686422596),(434,8194355953691415560143200380420102),(436,8560320698775009263749),(437,126457663250566),(438,126458200121478),(449,1576329145255452749),(450,631416522428970897253002395718),(451,38387305919408949462474773),(455,15053020595190753755202),(457,112709740839044),(459,468427692728123400),(460,113809252466820),(462,55528894382085),(463,120406322233476),(464,12953395335),(467,468425493705179204),(476,1076487319165960318),(487,38387453479846891496267846),(489,8191286718314249896081),(490,10810269458237556883522),(498,131401304367238),(501,436900846203306001),(504,262472305868950137102397882384),(506,8302034753246746378385),(511,88255422209552704338296836),(518,14647120165776485146642),(525,981902380739747986),(532,572010485164728352),(551,29139205685253),(555,69521167678161807784345734),(556,14966907031),(572,68726725271643),(573,19949084011750378241654793),(582,1139534415213011077),(583,75868175800576053846638739),(586,1148540514217754688),(590,1842018981268070406),(598,2535563671855448907461402672087084),(599,47830903455763),(609,138553499295956),(612,6510329873),(622,139103321989289),(623,311992929939422362203222278210),(656,8302025743299115614368),(663,222108194734179),(665,15436906723),(667,4501496501875354673202),(668,3726688205987186515988),(678,70427898945374174525563028),(692,131407277514886),(693,53332153114677),(694,1067421839351357493),(711,16711999657),(714,9335097462319832473769),(717,1148557008301686965),(722,1842020080779714564),(723,2150185501824687082370019671310342),(724,68723436593188),(725,106115221553312),(729,1639370194458083372),(730,1639378441399271468),(738,1044962122311000230),(739,563000534983155732),(743,1648378493358686271),(744,1648386740299874350),(752,77077581330138582339649705),(754,1144045712428294318),(755,140204713025769),(759,1819512527936528430),(787,136904768684213),(791,292763115857379348),(792,69826371084375),(793,69825297096763),(800,563017030140862524),(802,35737148104736),(810,8486529217774857560160),(811,1040457422366769321),(818,125906229469332),(831,1751936540138848260),(832,98410317651988),(833,1769950938648330244),(834,1787965337157812228),(835,414377898519330836),(836,1751958533056086060),(837,1823994134176776196),(838,1842008532686258180),(839,7748447747163028619411),(840,1148519071995133975),(841,14429986997),(842,119860593524904),(845,3252517),(846,92919940604008),(848,3350821),(850,3252519),(851,1013430876934635727),(853,3350823),(854,1769972931565568044),(855,981901280825409620),(856,1783483730447679532),(857,140199679279127),(858,1819512527466643500),(859,1842030525603495980),(860,143615855595693014157250052100),(862,495453140528414807),(863,14352044320389790793794),(864,14499618272979467206722),(865,14794766178158820032578),(867,53332018831392),(869,3350847),(870,9335061413728785006625),(872,3252549),(873,3318085),(876,14942340130748496445506),(877,224307217989731),(878,14610298737421724516418),(879,1044961022799356068),(880,3318111),(881,80273342496875),(882,1040440377923149974),(883,92368775725188),(884,1026900988382969956),(885,311992929976338370547801489474),(886,954843394345042004),(887,864771401797632064),(889,1134987379439861884),(890,1143994578694602878),(897,963850593599782998),(900,1035908187637710950),(901,1008886589873487968),(902,810728206269186100),(906,8523395679932774531204),(907,1040435979876663446),(910,91263827615764),(914,104465752727702),(918,5132071145447472689626125820018836),(919,9335092958719802507432),(920,68727664902209),(921,140204712763580),(922,139102919524565),(923,9335097462319832539309),(924,140204712976574),(925,490949539357368390),(926,16711614633),(927,8560320698774942154901),(928,1130525566757953686),(929,572025879535558743),(930,55617265986644105547710549),(931,1342316552),(935,54429382639636),(942,117661570228375),(948,2150098844208105591415719610859524),(955,108307734503444),(960,1117012568181407864),(967,572024229798355023),(972,8560329674633686073476),(974,1026943868463816800),(976,140204712886445),(978,9408969986663807099028),(980,1148519071996018838),(982,8389402718),(983,17282012711237326575327518455906025508),(985,1116972980930379896),(987,1035926876180766772),(989,14647138180723541983236),(995,124807321944230),(1003,14905541226988472623148),(1010,67102983902946036691419280),(1016,563017029469773901),(1021,752161617890566214),(1026,1071986468787191953),(1028,554003234286264358),(1030,468430992672546863),(1034,56631157776466),(1035,104465954152598),(1036,69827377741886),(1037,1035926878462746676),(1038,68726255427661),(1039,125906699329705),(1040,56631157776406),(1041,140200686035094),(1042,1071984270166614182),(1043,140203706269907),(1044,6641507992001781465140),(1045,2147663889),(1046,51682885394454),(1047,9335115471769868869780),(1049,1117016417612955768),(1050,810742502202318997),(1051,17114579119),(1052,5570568245),(1053,14631198875),(1054,140204712665277),(1055,123709823770784),(1056,495453140528439366),(1057,140204712886460),(1058,1116981226327769152),(1059,140204712960220),(1060,12950091770787864870978),(1061,140204511576257),(1062,140200081932438),(1063,468429892758446116),(1064,1062963875161702575),(1065,1139538264443338948),(1066,2576121063724932449364843182899244),(1067,1013428677844287638),(1068,1148524020201070752),(1069,1139548159443738805),(1070,140204713017532),(1071,1139510222869659712),(1072,8560329672983143260247),(1073,131406002446470),(1074,1139532216055480488),(1075,8301967182756507205777),(1076,139103590645948),(1077,139104060145843),(1078,262470492037476332793191841836),(1079,1148557009240989885),(1080,968375086901174407),(1081,959370087072440467),(1082,140202833838225),(1083,468429890140667909),(1084,136903627808952),(1085,76472860120867794385805481),(1086,572010484829126688),(1087,1071984270166769833),(1088,855785096015585430),(1089,66498779274588898083504276),(1090,76471494534826903252738116),(1091,47834460618772),(1092,69825498669118),(1093,1139541563179573456),(1094,999917328065298598),(1095,9335052421375286984858),(1096,9335065933273479381197),(1097,46733808001044),(1098,9334881263145949929620),(1099,125358352932996),(1100,572008835561537558),(1101,46733606690866),(1102,76472675527316921807798422),(1103,68727664812085),(1104,97317584117820),(1105,1071984268623085677),(1106,69827377725500),(1107,137997098647612),(1108,1017933926403367090),(1109,68723033915428),(1110,68725651243059),(1111,45633759518740),(1112,572010484829143110),(1113,13540387581146570522690),(1114,274854729019115366590001463342),(1115,35737685065760),(1116,140204713033950),(1117,106115557138601),(1118,99517144924293),(1119,139100905971886),(1120,1139515721233318057),(1121,15053034108739421585474),(1122,563007134804353069),(1123,101167217803412),(1124,55531511914578),(1125,70126147164337935236415580),(1126,486445941139333188),(1127,3984965149814021595204),(1128,101167217688724),(1129,137454121795771),(1130,136904768757973),(1131,1044962121103048879),(1132,6789194545579406163977),(1133,9335065932723455115348),(1134,53332018872373),(1135,563000536660975669),(1136,572010485164728385),(1137,1026926273861558336),(1138,1044961022799618244),(1139,563003286044188737),(1140,8781695134059420057773),(1141,130857454665901),(1142,140204444541154),(1143,136904768676053),(1144,562985691106377760),(1145,1135032458745126981),(1146,3557031944),(1147,69827377766453),(1148,10133700616),(1149,71335183083413068291997728),(1150,69827377856604),(1151,55531511914516),(1152,106115221569686),(1153,563005485268770869),(1154,53330676187144),(1155,468429892288561160),(1156,1017933926738911410),(1157,1026919676791791668),(1158,38387896237737305700835372),(1159,10133700628),(1160,563017029805252677),(1161,4686022469615054348320),(1162,1144039658134380649),(1163,103366442524836),(1164,1017928977325973682),(1165,1040433780048076967),(1167,1148557009845059704),(1168,7084360464604760604757),(1169,563009333223923732),(1170,106115557138606),(1171,68725651431484),(1172,563003285440069692),(1173,53332622442513),(1174,9194176532),(1175,1139538264443338916),(1176,382843355278901268),(1177,56631627538470),(1178,828761849185280148),(1179,46732801359908),(1180,1139536614974103716),(1181,11275468809),(1182,121510263562372),(1183,53332018872340),(1184,6778749013),(1185,69825297104947),(1186,2147647493),(1187,436895898602676292),(1188,53332153114644),(1189,6510272597),(1190,53332622876704),(1191,6510329948),(1192,68726255476821),(1193,10773348928149528936452),(1194,1139535515060002990),(1195,140204511707358),(1196,125355600846953),(1197,122602056810528),(1198,9999482902),(1199,1139516821214765225),(1200,47834460635158),(1201,117661570228358),(1202,1067458677488173236),(1203,9335178522163041173659),(1204,999905230886977678),(1205,68725987065921),(1206,122603935899680),(1207,1144031964371361887),(1208,137454121820307),(1209,2576128492272010149857897312960521),(1210,127006479278144),(1211,138555177107580),(1212,999917878962200726),(1213,83018967040070),(1214,76169411045734638519992468),(1215,16712007861),(1216,626468994951359367653427159060),(1217,8389140528),(1218,69827377668156),(1219,68727664713781),(1220,8389320789),(1221,68725315903541),(1222,130857454641328),(1223,4058752127208035762198),(1224,16711983288),(1225,136904298913976),(1226,1139516821214765224),(1227,139101174431904),(1228,936844940499099784),(1229,68725181661204),(1230,136904298897592),(1231,16711999672),(1232,1044962122512515238),(1233,1121523316177813639),(1234,8302007728900404797638),(1235,1013430327178879174),(1236,468429892288282644),(1237,1148555359034204353),(1238,626455393059973521956687487112),(1239,140204511600830),(1240,869295895300382880),(1241,8412580035474758303764),(1242,76472970675218802156044448),(1243,109413756452999),(1244,314470321470415540720478142508),(1245,55614425088962718127931455),(1246,140204712665257),(1247,846777897163571333),(1248,752161617890566242),(1249,12953493664),(1250,106115490054304),(1251,70126147164364328347664516),(1252,1013428677844271264),(1253,1013428677844263072),(1254,1040455769877504071),(1255,101167015452695),(1256,869295895099072672),(1257,139101174431889),(1258,1071953480082833553),(1259,127005942497455),(1260,7674633757517434462344),(1261,1148524020201046182),(1262,1013431976379195542),(1263,544758000333760900843413717028),(1264,139105000005820),(1265,56630687973398),(1266,140203706310846),(1267,1013430876934627488),(1268,1139538264577507516),(1269,140204511650014),(1270,1022418282630906004),(1271,9408852906269715513494),(1272,76473118420332918764740776),(1273,9335115476717939490980),(1274,8449437547608159715461),(1275,131403989008559),(1276,1148557005885472949),(1277,9335183005970720981142),(1278,495453140528439334),(1279,1017928977191755954),(1280,101167016493119),(1281,1148519072197345430),(1282,544992186539229222),(1283,1026937271394050132),(1284,1013431976714764495),(1285,140203236270257),(1286,1013416031379914924),(1287,14228299911),(1288,136901949825159),(1289,9335065929974743187604),(1290,139101174472878),(1291,12095970222088),(1292,140203706007731),(1293,1071984270167023814),(1294,71335183686970743228629160),(1295,69827377872958),(1296,140202632265900),(1297,1135033556780195901),(1298,1026919679208005684),(1299,1135032458745421929),(1300,140203236540585),(1301,1013431976714690720),(1302,1139534413736378513),(1303,990909030103941189),(1304,14831853662),(1305,9335174023513095176360),(1306,32039670540121858879045636),(1307,6510256196),(1308,5704515592),(1309,69825901322327),(1310,382843355748802580),(1311,140204712902846),(1312,118210252177589),(1313,626466576952132673365574328488),(1314,4685972948162437439538),(1315,2147549189),(1316,968371786755506323),(1317,108311895253074),(1318,53332421550148),(1319,69825498669088),(1320,572010485097603104),(1321,106115490029732),(1322,121502545199136),(1323,77078171589914098054824056),(1324,17114832991),(1325,140204712902849),(1326,140204712845505),(1327,1117015317564457080),(1328,222655533981702),(1329,981897982156210240),(1330,1144034165945630846),(1331,1139536612759666865),(1332,140200686092433),(1333,12953493654),(1334,62871706577752443080212613),(1335,572024227247915055),(1336,9371914346387263750270),(1337,563003285440167968),(1338,16912310332),(1339,8389484636),(1340,68725651284027),(1341,8389361723),(1342,1117010915222388856),(1343,69827176046639),(1344,262473817100029646078455365636),(1345,69825296998447),(1346,8707800048278948495422),(1347,9999482888),(1348,103366241058964),(1349,17114833118),(1350,37480722203628425615786028),(1351,37480722203630075017445425),(1352,486445941139406933),(1353,109408386940936),(1354,4575283464424686755886),(1355,106115490029716),(1357,10847153946333888954374),(1358,140202632290485),(1359,563000535318634528),(1360,563007134804648013),(1361,68727664771137),(1362,468430992672219143),(1363,468430992873758767),(1364,544994935452770340),(1365,468430992672809039),(1366,262474421489161483201370275844),(1367,1148545463832150192),(1368,486445941273698372),(1369,119687567288490562035482690),(1370,139101174407332),(1371,17114833071),(1372,1148524020469530800),(1373,37480722217145821701881900),(1374,262470492037476332790708486148),(1375,118210252128422),(1376,140203236565190),(1377,8523702366),(1378,69825297129531),(1379,3837377684776531107872),(1380,140203236507838),(1381,468430992873545735),(1382,990910129817288852),(1383,103908211408928),(1384,4685909891720273322016),(1385,9335079442971306139816),(1386,572025876515348512),(1387,108312969494662),(1388,57181114761233),(1389,50583239294981),(1390,1026940575633997924),(1391,76170185763930494244798588),(1392,1148545463832068262),(1393,55531041947701),(1394,1130504671607119966),(1395,972895727079120967),(1396,468429892288651341),(1397,58830852235332),(1398,140204712927439),(1399,140204712566957),(1400,68725181653069),(1401,269902968788186869195566759980),(1402,269902968788186869195566759997),(1403,33551602663459632861003820),(1404,631424986680919950936589779111),(1405,68725651497020),(1406,127558852821167),(1407,981902380337037398),(1408,869298094524989615),(1409,127008962560169),(1410,106115489988777),(1411,106115490029744),(1412,1148548762098712766),(1413,140204712902837),(1414,21103644601263457654040081686669410348),(1415,32947139744644019507281964),(1416,140202632290476),(1417,468429891281420293),(1418,468430992873914404),(1419,563017029805285453),(1420,106115624304785),(1421,8412688192243149996164),(1422,1026939476591943827),(1423,138553499295951),(1424,139103590424757),(1425,53332488609824),(1426,1139512421825306709),(1427,9372008966515296960686),(1428,108308875231240),(1429,981897982156251301),(1430,1026940575633998021),(1431,68916815471344631917691028),(1432,68727664812097),(1433,122408425186410819356295234),(1434,119688342092277903713206338),(1435,53332622827552),(1436,1121517267924459668),(1437,563003286044188704),(1438,116561924366501),(1439,9408965499558397796542),(1440,999917328870326343),(1441,999917328869679127),(1442,70126220933327874010955926),(1443,68723839320096),(1444,959376134184804486),(1445,69827377872990),(1446,140202162454709),(1447,140204712829133),(1448,17114808495),(1449,9408979025202096021672),(1450,468427692862636064),(1451,125356742189156),(1452,1842000837849948164),(1453,2147663879),(1454,8389304402),(1455,67103426624814250410000526),(1456,31435871794158843363450912),(1457,563007134804754509),(1458,130307430326404),(1459,959366236768223379),(1460,468430991464718404),(1461,3837386691975785865248),(1462,468430992672694351),(1463,44534851698708),(1464,1765480330611507246),(1465,1139534415481462938),(1466,7674638256168252850309),(1467,855785096216961193),(1468,1148538315999994054),(1469,25994340330651076257693700),(1470,55531511914501),(1471,563017030878896181),(1472,131407076188294),(1473,122604070322238),(1474,139105000005852),(1475,139103590645979),(1476,71939646349011352927617092),(1477,1148557006153957560),(1478,139102986404013),(1479,69521204589670402033369222),(1480,8486475169637499846790),(1481,1139538264174731440),(1482,126455112474729),(1483,1049447026616762533),(1484,1044961022799421613),(1485,129757876101284),(1486,1121526065091354820),(1487,11275526276),(1488,972895731307823254),(1489,91816133959767),(1490,959366237707739270),(1491,8486358059002610696360),(1492,1121527164602982497),(1493,37480722203628425615786021),(1494,262471701406067351385574752260),(1495,563017030409134125),(1496,1139534415213011092),(1497,9371815283689612124255),(1498,1035925232349929606),(1499,1139540463198052540),(1500,8389435477),(1501,1121518367436087446),(1502,436899747497435168),(1503,563003285842878496),(1504,9224371956933029675195),(1505,15101206595),(1506,1139548710005153988),(1507,5704802357),(1508,140204713033900),(1509,1126026915805282482),(1510,990910679573217413),(1511,6509740052),(1512,6510256150),(1513,69827377668161),(1514,3557031958),(1515,6509994006),(1516,69827377725505),(1517,5172603778516096750461322916217001),(1518,574473396463276071850569334837),(1519,1013431976714305681),(1520,69825498636355),(1521,5839020054),(1522,140202833731774),(1523,1139548159443722414),(1524,57179973926929),(1525,17114456254),(1526,35738289086496),(1527,14227628085),(1528,2147647505),(1529,972895731106570390),(1530,544996034964398118),(1531,6510256210),(1532,8389042226),(1533,972894631594926228),(1534,1071984268421734569),(1535,16711999704),(1536,136904701681880),(1537,16711983320),(1538,1148541614534819985),(1539,999917878962176135),(1540,8191327264457945694343),(1541,9187514498681872752846),(1542,1040453574143393927),(1543,136904768757975),(1544,1013430876934611104),(1545,71335183677961894706487477),(1546,101167016542374),(1547,1013430876934635615),(1548,9335065932723052249140),(1549,8191322758109539254407),(1550,1130525566757953671),(1551,4362584124),(1552,8389140542),(1553,1040457422433755271),(1554,1148541614803255456),(1555,1062977069368484009),(1556,1013428677374501024),(1557,1071986467646464175),(1558,1040457421158785193),(1559,563000534513369133),(1560,6979870728),(1561,9408852908469007302810),(1562,140201759989950),(1563,67103352950441143683924100),(1564,139104060408019),(1565,1139529467276435661),(1566,999919528296767623),(1567,562985691106394148),(1568,563003285440045109),(1569,136904768495797),(1570,572010484829167638),(1571,1062977069435707568),(1572,1062977070777794597),(1573,1062977069301235887),(1574,53330676531260),(1575,53332018733109),(1576,544992186538844167),(1577,999919528296767638),(1578,125907236135081),(1579,8560329707623531487365),(1580,7010510428019333283922),(1581,1648386740299874343),(1582,9335065929974743187652),(1583,1148557009039925461),(1584,1040432680939102358),(1585,7010591492808464834580),(1586,1139548160517439581),(1587,140204712640623),(1588,572013783833829438),(1589,16711983285),(1590,6510329941),(1591,544996034964373574),(1592,5838635015),(1593,4362256404),(1595,105007723020320),(1596,869295895099072681),(1597,121504558719036),(1598,869298094659174560),(1600,1044962118283944007),(1601,999893686014886030),(1602,1126026365982359730),(1603,1139547610292060348),(1604,114905944997896),(1605,16711876789),(1606,136902083084340),(1607,121510263562405),(1609,6912925715),(1610,2039977),(1611,74961702850860256048349344),(1612,60480052568151),(1613,1148557008368713906),(1614,139102986346669),(1615,51682885648403),(1616,76771438557433324471173196),(1617,17114833121),(1618,981897982155816976),(1619,9408852905719624155286),(1620,106114214838422),(1621,1139534415213011140),(1622,563017029805154349),(1623,999917878961578119),(1624,1040455223477985427),(1625,2576128491667288936085707345477676),(1626,544991085618315332),(1627,1022438075987951764),(1628,53332622811168),(1629,2109625644048984270390312673910788),(1630,21103746020740325405992512624756146180),(1631,130857387729065),(1632,628944875140655635248625090734),(1633,16912310364),(1634,3910970977696532979718),(1635,1008926177124515936),(1636,262470492037476332790507159556),(1637,122060287959187),(1638,8560118009301034123397),(1639,139104060407987),(1641,67103352950438941372235908),(1642,69824827506767),(1643,105565801316527),(1644,103366241099940),(1645,8560329705974398263431),(1646,119687567288493311217205314),(1647,1139536614571671721),(1648,8389304373),(1649,10884056434532395089986),(1650,123616465476733269268643844),(1651,572025878461669447),(1652,117661570228361),(1653,1071983720276967590),(1654,2576168108166508387948204992708652),(1655,46732801130504),(1656,572025877991931983),(1657,8302034738402198470798),(1658,71335183677961894102401192),(1659,126457663250599),(1660,53330676531248),(1661,140204712845493),(1663,9335083933370082041876),(1664,122060287959238),(1665,12818817089),(1666,9150449856153273024662),(1667,2150158273491163044394182490865668),(1669,68726725238869),(1670,17114808545),(1671,1139548160047980757),(1672,10847153946333888954391),(1673,69827377856572),(1674,47834460241940),(1675,1328598175166021636),(1676,257522661627091300586346299396),(1677,21104030009139818081447655068085469228),(1678,6509723656),(1679,572010485164728400),(1680,46733808074805),(1681,56631157776435),(1682,126457663250575),(1683,55531042127892),(1684,55531042127925),(1686,55531176370196),(1687,10133970964),(1688,9334935305786890158132),(1689,17114710238),(1690,17114652897),(1691,17114833127),(1692,3136216737647807332357),(1694,1139527266910773394),(1695,896317492863058052),(1696,4612176961917619044372),(1697,76472970796820940098805928),(1698,436899746557763616),(1699,105561505751093),(1700,810717210481524788),(1701,35737684967444),(1702,138548599619708),(1703,127005539819670),(1704,454899300049461268),(1705,887255859863134228),(1706,55531176370229),(1707,1044962122311188615),(1708,869295895099048086),(1709,7181320242),(1710,138546988802140),(1711,262474119626695511910847709250),(1712,119688268305299409180672066),(1713,468427692258238472),(1714,9335083946571133788180),(1715,10847153946334090280966),(1716,1639370194458026028),(1717,140203236565158),(1718,8191165085937522180148),(1720,1139532763596046388),(1721,129757876101316),(1722,139102986404014),(1723,981897982156111924),(1724,104465954029703),(1725,2474696632678618259810439525351428),(1726,68726724984883),(1727,123709958094993),(1728,1035947774888738918),(1729,10804707348),(1730,140200082030758),(1731,1139536614974202025),(1732,12953395360),(1733,15101075637),(1734,88255274473445787856699396),(1735,116562259910788),(1736,114905944997956),(1737,4362240017),(1738,1044961022799356073),(1739,125909249401001),(1740,468418346409451527),(1741,17114579116),(1742,138001461330070),(1743,563009333223759925),(1744,1062977070912258223),(1745,67623992074276),(1747,14905446628856040955950),(1748,1135006070466060309),(1749,1026903737162039396),(1750,1837528578062385196),(1751,563000534983155748),(1752,37782953708079374922121269),(1753,55531041988661),(1754,124807321944214),(1755,906210194384796718875747663942),(1756,1139538264443093156),(1758,311992929976338372197068931138),(1759,12483698857),(1760,1143997328278978686),(1761,8560329705972452130982),(1762,1044962118687047830),(1763,76473007712841929598599337),(1764,270245116042616837),(1765,1139541010806177961),(1766,495453140528324615),(1767,9371981942711529709673),(1768,140204712779966),(1769,4685909891720541642772),(1772,140204712665272),(1773,1148557008771539137),(1775,109408386842632),(1777,1035933475532513344),(1778,29139474219027),(1779,9334921800490532847776),(1780,106115489988768),(1781,71335183677961895981514920),(1782,869295895099048102),(1783,71335183677961894102442152),(1784,2576168108166656024956687278940204),(1785,1044962122311090348),(1786,1139548710005170348),(1787,626468995062080377694524375208),(1788,864796144500637868)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720959,get4 s2720959 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720959 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20c666785f11049 0xd0c00880130651 0xcb421c491d8692 0x440068b2d0026) (w 0x2cb60b888609533 0x341a63ac0b70395 0x31fe1c0837f066a 0x2f8a648c0d90f31)) (q (w 0xc942234cd181d2 0xb5c65e4cfd8646 0x2eb420486311112 0xe0265ec4d307d2) (w 0xdc0c840ed81da 0x4fc3868059196e 0x34406f80d901ea 0x7441848dc503ee))) (q (q (w 0x1cb44f48659053a 0x12f40b88dc70b1a 0xdf2396c7650246 0x1cb43a44d07874a) (w 0x1dac0e580a9087a 0x1d220e5c02718ea 0x72c3b7872d8416 0x3545ad41cb98ea)) (q (w 0x594105876e96b7 0x9c3b5843d0b1a 0x59663a81cb0e92 0x2b0c1cb8cbd0a21) (w 0x72e05d80ad09a6 0x1bd2105cc950e91 0x28bc1be4cbd845e 0x13fc2608d76945f)))) (q (q (q (w 0x27ac5a88be709ee 0x9c3b586350e72 0x59663a81650efa 0x32e42888a4f1565) (w 0x27364e684469567 0x197432c822d12c9 0x19ca4b2cd9d04d6 0x169a175c2eb139a)) (q (w 0xb7c38b49cd855a 0x18e42df8c7c8e2f 0x31725a8c65d0cc2 0x10442194c75869a) (w 0x21bc33d4c7d8972 0x1a5443284f71086 0x21be1768beb169e 0x18d45a784950cf1))) (q (q (w 0x16dc2c28a1c892b 0x34263038446943b 0x494139890f1101 0xb2450a82df016e) (w 0x21ba582c219160a 0x53c12849bd937a 0xb1c4af4d2b84f2 0x34ee031872692bf)) (q (w 0x2656163895f1329 0x17ea6b7c28d0c35 0x36961ec85bf0392 0x440d8832d1add) (w 0x13dc2998013001a 0x18d451f873917d6 0x1e8432e8be7156e 0x2adc5a78635108e))))) (q (q (q (q (w 0x2d3c5f58694956f 0x325455bcab70972 0x33421c4d6f85f2 0x4c0068011065a) (w 0x2f9a2e1c5c3123a 0x98a17dc63505f6 0x2fc43874ba39746 0x49413a89d31b77)) (q (w 0x10bc2a84dc7816e 0x337c31b891c9bab 0x2e1c48e4cdf970a 0x2ea45ce85d5085e) (w 0x15625c3cbff0b6e 0x27843108249085e 0x18d442385b70b22 0x18925a9cb531322))) (q (q (w 0x4c0664ba984f6 0x377663887689baf 0x285412181d5028e 0x21dc09b8b51053a) (w 0x160c3ad874d016e 0x378608f88f496a3 0x375e54c800d1bad 0x14a44f3873507f2)) (q (w 0x35924f3c4bd0622 0x17ea6b2c4390152 0xfcc5158dfb87c6 0x155c41a84389bfb) (w 0x285410988508aaf 0x2d3c0df42c18582 0x2f246d288b8837f 0xa3c16648358bb2)))) (q (q (q (w 0x2f2627189ea90a3 0x58a6d2c8470ec5 0x89c55a826d137e 0x12f42cd4163858e) (w 0x35d650a8d749bff 0xd5422689cf1265 0x38061768bea939f 0x380e25c84c1198d)) (q (w 0x312c0d84e0599be 0x183c31c85951b7e 0x20aa2cac5930b6e 0x21dc6ee482b8242) (w 0x2a62625c243028e 0x20be39a882f0b7a 0x30cc14788370361 0x1e84421841109c6))) (q (q (w 0x12f45a78dd7097a 0x139442884909533 0x104432c865d0b7e 0x2002428c4bd0c6e) (w 0x17ec2c685c91932 0x18e46df8c339726 0x29942de83f90cb2 0x12f454c87f710a2)) (q (w 0x93c46c80f69533 0x5ac1a684390152 0x104432e829b04de 0x80c25e83950c6e) (w 0x16f41fc8c3291b3 0x1e5409188d914ca 0x5b41018dff0fee 0x1e2a46cc4bd193a)))))) (q (q (q (q (q (w 0x17ec2c685c91932 0x18e46df8c339726 0x298c2de83f90cb2 0x21463c484bd10a2) (w 0x9bc177833f0ddd 0x139424880ff0536 0x12f464e86370822 0x16f41fc8c329baf)) (q (w 0x80c3c48dd714c6 0x12f44288c9d02da 0x1e5441a88429867 0x13b46fc867a906b) (w 0x12f442185d90f42 0x1cac05b8d929baf 0x1df42778a2b026a 0x20d625e88351bae))) (q (q (w 0x1694672847d0f75 0x1bfc38387010d82 0x210419d83350ba2 0x14b41aa853f1926) (w 0x1fdc40587b91002 0x16b42bd858d0b36 0x80c2ee85fb0bfa 0xfcc1e1816d03aa)) (q (w 0x11f625e8835193a 0x166e25e8bcd18e9 0x4d405b8bf10e25 0x1d942778a2b023e) (w 0x259c24847bb897a 0x20d625e86370822 0x27e24b3c59519bd 0x2640664c7584de)))) (q (q (q (w 0x377641e88429baf 0x304a47ac12311e9 0x26444348a330c1e 0x28ce2c885b7170a) (w 0x1b3605b86cd01ed 0x19742de86110b35 0x279e25e89e7176e 0x2d94609c61118b9)) (q (w 0x92c0658bb70cba 0x179e2f38c5e9bf3 0x16f42f886a70d29 0x17ea62fc735097a) (w 0xe4461d81c900fe 0x18e466b859b059a 0x317c5db86590c22 0x188417e84bd0bce))) (q (q (w 0x1a9a2f3c46b17fe 0x1a9e25e882f07e6 0x304a417c4bd1bf1 0x12f45db865d0a96) (w 0x170c61c8c5c8a97 0x11322e1c4bd123a 0x9cc55c4c138996 0x30a61f98c289573)) (q (w 0xb0261ccc9d02d9 0x319c64c4c5d87e6 0x13dc56e4c5f85f2 0x2d3c62f8a8b09fe) (w 0x317c69b875898bf 0x3ac1f686c098bf 0x344420485cb0d46 0xd5441088151932))))) (q (q (q (q (w 0x1d343ad876312de 0x319e296857d087a 0x319c11981650eb1 0x319e3ab8c5f0eaa) (w 0x182c69bc2db1989 0x1d244ca874a9bf3 0x12a4289499598ce 0x22c2703c3ed1bff)) (q (w 0x151c2a0836f0c0e 0x17bc1848a95036a 0x32740b681d510da 0x143c1f484930db2) (w 0x4a45278e070a22 0x1d6c3b1896f158a 0x160c21e86430e9a 0x317c63389950e92))) (q (q (w 0x1d8a0b6c7570eaa 0x1e2a437c74b10de 0xb4c6264995937a 0x2a5411c8aa898bf) (w 0x364211cc3090b4e 0x24742bd82c106aa 0x155c6fb87590662 0x18dc16482c7143a)) (q (w 0x2e14434860f0c22 0x134c51882c18b6e 0x21be0b6874b10de 0x183c16482c719e9) (w 0x319e2db8b8510d2 0x36726c8c4d3129d 0x7dc2fd4df782ce 0x4bc288830907ce)))) (q (q (q (w 0x10e2704c66d0b92 0x3822127c9f3049e 0xa745c286290b6e 0x27ce6d284d310d2) (w 0x21940948c7717d5 0x38264f9829d0ec6 0x16dc704885d0ec5 0x21bc4f9849311c2)) (q (w 0x98a0b6c75502da 0x14040b6486f82f2 0x25cc5238bac91c3 0x293c65c851115a2) (w 0x3dc00c810693e7 0x2b442884019816a 0x2b46561880a948f 0x19b2523c4d3148d))) (q (q (w 0x344422645cf8b9e 0x2eb640a83550c0e 0x382626684990a1d 0x21da705c0110659) (w 0x1e3c36e40c18182 0x2eb430184090d4a 0x17ba706cac3102a 0x1ce43fc4e0f9506)) (q (w 0xbec24a4e119016 0x167c64c87f885f7 0x1b040ef8b70892b 0x125624a8c991266) (w 0x2784249829d11f5 0x23ee2db8635108e 0xdfc1bc801f0681 0x14441ba844c96e3))))))) (q (q (q (q (q (q (w 0x2ac3428e0719ba 0x2c143ca4e138036 0x158270ac8e1160b 0xbea70bc607087e) (w 0xbee2878493137a 0x33f44708e0d1609 0x38324dec2fb1972 0x1df43b38b059972)) (q (w 0xbee17d89bd1c1b 0xb8c440897311f1 0x9cc3d387f91aea 0x144465c88e10f16) (w 0x2654400850f0926 0x1af217dc2fb02ca 0x3470548f98b92 0xa3427b861b132b))) (q (q (w 0x19dc6e885db0362 0x31344b882d3147e 0x211c3d0829d0a66 0x18d40b28b4f1086) (w 0x1e8641c8814851b 0x143c146c4930519 0xfc70949bd85f6 0x33f407a80f1089a)) (q (w 0x113c0a482049c17 0x26f43d08e0c8293 0x72c07b420585f6 0x32e42888cfd12e6) (w 0x1fe43b989bd1002 0x72e0b282fb040a 0x169400e874f1a21 0x1aac07880f7088a)))) (q (q (q (w 0x2ec0568ce4840b 0x296c3c64205840a 0x35b452c8e1485f7 0x72c26984cb0c86) (w 0x1ae2146c28d088b 0x88c06a8083003a 0x3dc31781d9050a 0x3134121823f01e2)) (q (w 0x20e45b82ad016e 0xa1670b8c5b0ac9 0x1bfc1028607087e 0x144a102c6c1071e) (w 0xa36222828d0106 0x1ee410280831bfd 0x1344269828d1016 0x35c422281cb099a))) (q (q (w 0x20e0e584d30996 0x134c0418a8b1001 0x20e0b281cb0996 0x197421685331935) (w 0x89c63a8253103e 0x156c0e5c63504de 0x210a102c8e10106 0x9bc0d4428d98ea)) (q (w 0x2384041895f1042 0xb4c44088be8353 0x10b6137829d189a 0x245c0a789fb0cb9) (w 0x34421fc26f085a 0x2b442878e0b0926 0x20c47082050352 0xe8406486f48353))))) (q (q (q (q (w 0x72c3ca829b10be 0x51419888828397 0x197c2d68aa90a7e 0x243c3d442058a5a) (w 0xa2448b80a9029e 0x1116137822718ea 0x3702227c8e10106 0xbbc19f46b981b2)) (q (w 0x3240a783990e9f 0x1304144891714ca 0x1ae421f842d0972 0x72c227826f0536) (w 0x20c47081a909a6 0xbc413141a98ab6 0x2044f988008397 0xa345688e0b01a2))) (q (q (w 0x20c0d4850f0926 0x1ae4040428d91c2 0xa3426984451002 0x6a404188e10536) (w 0x1e9c4bd8080851b 0x6a41468323064a 0x20e09288e10106 0x6a61db83b30aa1)) (q (w 0xa363c5857d0f11 0x20a192c5830f11 0xcbc2a843b78136 0x4c48e800d0022) (w 0x17dc39a8c3b07b6 0x378c2db8219184e 0xedc2bd861d08e2 0x20c4708501087a)))) (q (q (q (w 0x30e410188d6885b 0x20406f8c90887f 0x20c2bd81650536 0x10b6470842d088b) (w 0x36aa227c0b70e39 0x30e41778881067e 0x200238ec26f193a 0x4a447d47a18b02)) (q (w 0x6d42e4823c8f53 0x2a0c3eb86cb0bf2 0xe3c36c83e703ee 0x144465c8309060a) (w 0x4a41568e09148e 0x1e842698ac317c2 0x20c2bd881b0f52 0x8f61db85b7085a))) (q (q (w 0x185c6da817f04d5 0x36fc0b5818e885b 0x55c40f82c3117e 0x23841db823d04de) (w 0x238422280830af6 0x19fc3d586888107 0x88c06a814d0d32 0x18bc12181d90442)) (q (w 0xc24182823f01e2 0x3da11ec2ad016e 0x2dc11e82c39b92 0xb043a5423d855a) (w 0x51430889de8583 0x8162968a89040a 0x1d241608b510ead 0xede0b684bd0e96)))))) (q (q (q (q (q (w 0x12f464e81630e95 0xb040b1c16d076e 0x312a160c16d097a 0x1d6c3a6829d016e) (w 0x326449981df0e92 0x184c60a43b78eae 0xedc5db865d0b7e 0x1d643ab893302ce)) (q (w 0x187417e827f097a 0xede5ca816d0582 0x20fc03181350e1d 0x3594198891d06fa) (w 0x18443ac874906aa 0xedc25e8b850c6e 0x1c3a1dbcb9502da 0x17f44ea83e717d2))) (q (q (w 0x364c0548204888b 0x824184870f053a 0x17240b3844503ee 0xd5464c89330246) (w 0x12f43ac87571872 0x2e540b683b70582 0x17ea102c61d0b32 0xbbc6ce85dd03c6)) (q (w 0xfcc64e8b9f1872 0x18dc1278349123a 0x16dc4348b850c22 0x5b425e83b7040a) (w 0x81609b874a83c7 0x9aa127ca610bdd 0x1eec42842c181be 0x17413986cc876f)))) (q (q (q (w 0x312c15282b7198a 0x77c3f1879f016e 0x1dbc29686bd1266 0x19543ef878712be) (w 0x78a222c08303c6 0x1776222859989ba 0x30cc03e82f503e9 0x59c1db8c390406)) (q (w 0x78c64c89330b92 0x17743c48445097a 0x3264335882080fb 0x1a8c1118682876f) (w 0x203433481690c1a 0x177623e88d8888b 0x14b41aa8d11076d 0x20c0df87ea8cd3))) (q (q (w 0xd743028d36837f 0xb544fe88410cda 0x31446fc46cd85ae 0x157e2af844d088e) (w 0x111466280bb1aa1 0x27f44208e1706ba 0xb5c16a852d0cd6 0x22040648894888b)) (q (w 0xa6c19f833d0e16 0x2dc4e647a984de 0x1b342af856506ba 0xb5c3d4876f088a) (w 0x1f8c3cf82d305aa 0x4f2222c0830a5a 0x173416d8c5101a6 0x19cc56289431132))))) (q (q (q (q (w 0x19ce0918bec827b 0x4f64a1839d0279 0x23021cec4450ce5 0x1dba222c7a905ea) (w 0x1f7c0df8445073a 0x8cc54c41bf8106 0x17746a4839d88fa 0x6fc17e80830c86)) (q (w 0x83223ec1e300fa 0x1124416840b05b6 0x2aa41d68238841b 0xd940a380e70a86) (w 0x1a2c30687d71b4e 0xd7410680d30886 0x1b34333855f0aca 0xb5c16a852d1586))) (q (q (w 0x8363358c98828f 0x40a480bb05fd 0x14b41068ac3028e 0x1460b8cfc828f) (w 0x51e0a381499786 0x3d209ecac30279 0x4ac0318d931976 0x183422080f0841b)) (q (w 0x1ebc31482350476 0x2a9c14e829f0cba 0x8d62968307060a 0x14941fc88351949) (w 0x47c0958bdf1456 0x132c26c84d7046a 0x8cc25e82fd027a 0x12f40a48643028e)))) (q (q (q (w 0x19a46288d168257 0x2c4a09ecc93076e 0xd5409e814780c2 0xdf209ec4bd0292) (w 0x18c6c9820d0046 0x17342658d7f0e22 0x1edc64c8c691266 0x5143d7420d8a5a)) (q (w 0xc1414e82a119b2 0x172c26b8123060e 0x83464c8c690b9a 0x4f429684bd0292) (w 0x1f40df847d0256 0x2ec11f412b83c6 0x1a8c35686830556 0x20545d680d50c16))) (q (q (w 0x7ea09ecc931042 0x1c7c06a8cc50556 0x19ac6bf898f0ace 0x5241aa813d0996) (w 0x4f616b82d50fde 0x19ca0a4c29b0e39 0x4ac0a48771027a 0x78c0df84bd08fa)) (q (w 0x113203ec09b00fa 0x327a095c0d506ba 0x324c68c413d8816 0x1d3c37a414986aa) (w 0x836091823c837f 0x8d625e89671709 0x8646138c471c09 0x20c3c385930b6e)))))))) (q (q (q (q (q (q (q (w 0x8e429a820c8473 0x8e4222876e8473 0x78c03e82350106 0x1a0c530894480fb) (w 0x1f8211cc6a30d52 0x8f603e80830b32 0x1f8411e839d03c5 0x1dca150c08300fa)) (q (w 0x200442182a118ea 0x20c3f084bd03c6 0x3542d342a180fa 0x2dc1568bd505ae) (w 0x1e9c16dc1230ce6 0x1e2c15087ed0ff2 0x2762150c07d047a 0x1c8402c83fd026a))) (q (q (w 0x30e4091882b01ea 0x1d3c38442ff897a 0x225466c80c9029e 0xa6c1378189117e) (w 0xa843b982ff01a2 0x1f840f1823d0f16 0x78c11a808300fa 0x1f6041807d0fc2)) (q (w 0x15c42b9805512c5 0x78e0b2807c8313 0x78c041844502d9 0x17f445085248107) (w 0x244b183f307ba 0x196465b829d16ca 0x37d457e89e90aee 0x5dc2eb84bd087a)))) (q (q (q (w 0xbd408a81f482db 0x7d208ac1771a9e 0xc14169826b0222 0x4542924111823e) (w 0x17c42f9829d0222 0x5dc2eb86590cba 0xc240fb81f48223 0x5dc09182f500f2)) (q (w 0x10e45cb8a89053a 0x5b4088860f0c22 0x327421e8c390bae 0x12f40b1822700fa) (w 0x275a03cc1e30106 0xcaa088c2270496 0x18dc2de85790632 0x44432e8661006a))) (q (q (w 0x32c61c85d702ee 0x12f403e80790192 0x1a2a03cc08303c6 0xb02088ca61128a) (w 0x6ac61c411582f2 0x33a4124819082c7 0x175c1f98577019e 0x163461c843f1b7e)) (q (w 0x33e64e81631236 0x33c2eb80350ae5 0x32740b1891b1872 0x12f403e843d0b1a) (w 0xd603c81e30106 0x14c42c285b71b41 0x78c01a807d117e 0xd404184bd10d2))))) (q (q (q (q (w 0x1e65a7891e806b 0x371c3a5407d806a 0x20e01a87550ebe 0x4943be83ef10f9) (w 0xb944e98b8b0e22 0x1de43b7876504ea 0x1f2041c0350106 0x4bc582407d9ade)) (q (w 0x1d344b787630afe 0x33e21e87590eae 0x1d520b1c3ed06fd 0x1f6041807d019e) (w 0x26742f389e70e95 0x1f401a875f08d6 0x20e11389ce80fb 0x1d8a067c0350ebd))) (q (q (w 0x9c4041416d96a6 0x1d543ab816d09a6 0x20e3ac807d019e 0x11ac4ce882f0d4d) (w 0x1f6041807d019e 0x592041c23302c9 0x1f4067858b12fe 0x15c447481b0819f)) (q (w 0x183c31d863d15fa 0xb9c2e98a0b0cee 0x201c15a8a7482db 0x208c17c878d1c22) (w 0x2c440341e39016 0x78e07181e28163 0x1fe4405858d02d9 0x1e345bf80b0847b)))) (q (q (q (w 0x168c2ce875b047a 0x1dd2058c7f91016 0x2c63ea80b103c6 0x158c1a781671119) (w 0x16042d0859f0ac2 0x38c3ea41e389d2 0x92e06589f4847b 0x245c59882cb100d)) (q (w 0x208c501878d02b6 0x270413442a18b46 0x2dfc3c682e70b02 0x167c2d1859d100e) (w 0x37643c642c18b42 0x15ec47d42ff9016 0x158c0b3844e8633 0xb0417f812f0632))) (q (q (w 0x16842cf82a10eea 0x1a7442642a19016 0xa843f7857d0eb6 0x2c40f187e3047a) (w 0x1d6a0f1c7d51016 0x78c11ec803192a 0xa8613b875a83c7 0xb0640384ab1985)) (q (w 0xbfe14e84931085 0xdbc55889e10fdd 0x18d42ce82ff0a26 0x16842cf85810ac2) (w 0xa84160829d1006 0xbfe05881e31016 0x1e3418cc2730eb5 0x2e1455887ee86bb)))))) (q (q (q (q (q (w 0x143c288849306de 0xc141698a3f0996 0x16042b082ff06ba 0x18d42d0859f0b3a) (w 0x202c15088030582 0xbea17fc1e30162 0xb0417f812f09fa 0x1b8a160c7d51016)) (q (w 0x2f9c25f8011001a 0x28fc31a8ccb18a6 0x186414142fb89d2 0x158c1a78167194e) (w 0x11a440185810ac2 0xbfe3f185a10b3e 0x28fc1ef82f705f5 0xbde4f784e91172))) (q (q (w 0x1dd217dc26f0eb5 0xbdc40382fb16fe 0x1e342d1859d05fe 0x116a17bc7e30632) (w 0xbda17fc40f08ca 0x1f540f182c101c6 0x2baa058c0b11016 0x27dc2fd41e3866e)) (q (w 0x35d461d8ccf040e 0x32ac25e859b16ca 0x1f142078465091a 0x24720f1c53503c6) (w 0x32ac39a854b18ba 0x1f12160c5b708ca 0x78c3f782c11472 0x18c4cb811f0af6)))) (q (q (q (w 0x319a160ca2d0e46 0x28e43e284bd046a 0x1fbc2c181e2846b 0x47c03182c1046a) (w 0xc6451689970e46 0x3c402e81ae83c7 0x2e424987ab01ee 0x25140d7c4bd0f8a)) (q (w 0x47c25e87c50172 0xb0605c8d92846b 0x78c3c681350e46 0x11a423288030f8a) (w 0xfcc3ea82350a3e 0x48c56d81ae846b 0x1f1405c81e30f1a 0x11a423284931006))) (q (q (w 0x1f5411a89cb1456 0xd842ea8578835f 0x1fe43f781710a62 0x78e2c085830eb6) (w 0x1fe211ac5d51435 0xbfc1a783610ac2 0x167c6ae84b10f8a 0x78e0f188070b42)) (q (w 0x147c07189dd098d 0x11a41cd839107e6 0x2c40d781e31006 0x38c4ee41af8faa) (w 0xb4c392875a83c7 0xb6436586f085ef 0x67c0d0838b09b6 0x16745bf819f871a))))) (q (q (q (q (w 0x38c17b41a18b46 0x287c5a581a10eea 0x201c05887d50b3e 0x5f418a41a18a02) (w 0xbde1b5846282fb 0x21c406e84170102 0x98a18cc26f044e 0x22fc014816b135a)) (q (w 0xc6437189bf117a 0x1d6c113826f10e2 0x67c10f889a8053 0x2b442cf85a30cde) (w 0x1dd407189dd0f8a 0x198c0d781a10052 0xa628087d50162 0x5c434e85810ff1))) (q (q (w 0x1d6c014826b033f 0x168c071866f05a6 0xa63ea80b10b3e 0xa440182a11325) (w 0xa63ea84eb0faa 0x19bc16980e304c9 0x89c17d859f0b46 0x167c63741a18faa)) (q (w 0x20e430641af8b42 0x9ac654821f0f1a 0x19bc16985a1033e 0x67e071859f0b46) (w 0x1184231840f08e5 0x1dd40cf875a8543 0x2c605887d50342 0x34020cfc8af0845)))) (q (q (q (w 0x2c411e41a18996 0x2db41e38d088163 0x283415f8212847b 0x1f2215fc9b1138a) (w 0x43c62942fb8e6a 0xbec01387d916e6 0x2ac217dc4b70a46 0x188218cc3370afe)) (q (w 0x18dc25b86590be2 0xbee25b851f05f6 0x2d41bf835118fd 0x1f0450380f70156) (w 0x1c643cb8b8500c6 0x11d401380350f8a 0xd761f384b70c6e 0x2dcc0878a9308c1))) (q (q (w 0x1c643de8063140e 0xf9c31b8735170a 0x47c09a82fb06ba 0xd9625b851f0a46) (w 0xe2e38d80b917e1 0xbec1ae810f18a6 0x148c09a8365023e 0xe2a087c4b70a3e)) (q (w 0xbec1ae810f16e6 0x148c09a8365023e 0x1e12087c4b70a3e 0xdfa17dc783006a) (w 0x2dea1aec0f51686 0x3dc11f803b00c2 0x13743a9436581e2 0xa3c0e882cd0717))))))) (q (q (q (q (q (q (w 0x104432e86590922 0xe3625b86370f7a 0xd425b861d192d 0xb6c106439d871a) (w 0x1f341ce81370f06 0x1f143cb876b1946 0x2dda106c38d006a 0xb6e137822705de)) (q (w 0x197445f82cb0ea2 0x83401a8637096e 0xb2c16d8752871b 0x18dc25b865d117e) (w 0xd92106c20d071a 0x353c67b42db816e 0x197411388bf04d6 0x38c23182db0ed6))) (q (q (w 0xc143cb843d05a6 0xe3414e865c871b 0x1c6409c8bde871b 0x1dac05b80f700c6) (w 0xe361c6878310b6 0x48429283fd0e31 0x1054232838d023e 0x12dc31b839b041a)) (q (w 0xec07b420d821e 0x7ac679827e871b 0xbd4135826502d6 0xe7602a826a83d7) (w 0x379a1dbc2c91719 0x9aa108c0750422 0x84402683e51062 0x46c231804f06d6)))) (q (q (q (w 0xe6c08082e501c6 0x12dc2928b73082a 0x1db2026c13709c2 0x212a108c76b004e) (w 0x139464b43e589c6 0x83221fc4b7083a 0x1f6421f820d89ca 0x4dc4cb804d04ea)) (q (w 0x10fe16e875e809b 0x189423582dd0ea1 0x9c09b843f04ea 0x134013820d009a) (w 0x83601a8750809b 0x10fe16e826d1369 0x8343e48275132d 0x1f621f816500fa))) (q (q (w 0x16dc62e444185ba 0x2e1422088db13c2 0xb7c18b44438882 0x2ad413682c702b6) (w 0x11046878442862f 0xc3c6fe891c8883 0x285432989d10aae 0x183c16e804d0592)) (q (w 0x184425e83170c26 0xb743a884bd10d2 0x4dc16e807d0882 0x1ef46658d3c80fb) (w 0x350c52184bd0a2a 0x1f41368b21087e 0x32ac5b28bb685bb 0x3746ac82c90ea2))))) (q (q (q (q (w 0x1f43a9822f0016 0x12340668a128593 0x1d443a9840f08ca 0xb2616e807d0592) (w 0x1d443a9846513cd 0xb2603e82dd0592 0x30da187c2751325 0x170c27382ff1996)) (q (w 0x1d4c2078465091a 0xb741648751009a 0x98a03ec4dd00fa 0xcdc55842c98d02) (w 0xc5e1ef85fa85bb 0xe2e03e80270715 0x1d7a21fc0270ea5 0x11061c5830f09ba))) (q (q (w 0x137403e89410ead 0x16b446644438926 0x348414e8661084a 0x25643a48757066e) (w 0x2b4c220807d0172 0x36ea220c4dd0886 0x2602221c139023e 0x198414e8d210662)) (q (w 0x2852222c0b90b6e 0x45c44e883b03d6 0x13ac09b82e501c6 0x2c841c5830f009a) (w 0x2c843a441eb8882 0x532187c4dd0882 0x1b7411f869b056e 0xce4199860b080a)))) (q (q (q (w 0xf0c34384270846 0xa402686950e9a 0x2e425f84930a6a 0x9c26e844103d6) (w 0x1aba014c30f00fa 0xdaa026caff004e 0x35da03ec3d70022 0x138408741eb87f2)) (q (w 0xdb622a836c861f 0xe2e2ef83610ae1 0x11065a58c81088d 0x6e07a801b01e1) (w 0x112654f8a790d61 0x3c407b803b1501 0x1546b5447d96fa 0x12ec21944c79582))) (q (q (w 0x117228ac91d09bb 0x150e30886291706 0xb3a07ec0fd059d 0x7c51a428f851e) (w 0x3dc21384230076 0xfc2b242cf81e2 0x152e62880f5007a 0x15522abc06d0f09)) (q (w 0xb945d1455f8b0e 0x166615d82428af3 0x4dc6c4459b816e 0x170e64a87508b47) (w 0x514302856d0ab1 0x15b61578243047e 0x1efa2eec0b718e5 0x8a22f3c027006a)))))) (q (q (q (q (q (w 0x842114c279124a 0x2e6a108c76d006a 0x11dc22345f18b6e 0xeac1d345f38812) (w 0x189642484da874f 0x2782329cb6d16d1 0xf2c43646618c6a 0x18442ec82f68ccf)) (q (w 0xdaa334c6790cf6 0xa74493467387ae 0x249c21146818846 0x1a0605486808d3b) (w 0x8fa353cb330fad 0x148a323c6050c8e 0x12d429146cb876a 0xa0e07182828d9b))) (q (q (w 0x326a38ec46908b5 0x2f4345471f844e 0x119c21b4723815e 0x98c0be8cd88e4b) (w 0x5f613c82271176 0x301a38ec4e90e39 0x2f6c2b8474f89c2 0x1634307863b0c7a)) (q (w 0x276a3d4c9eb0ba6 0x89c136882300a2 0x226c062889280a3 0x1a0e05686828f57) (w 0x2d823d7c52d0a96 0x21b43ddc52d101a 0x18402e81488fdb 0x208e3148b308293)))) (q (q (q (w 0x20be1f684a70a25 0x2c9a11ac3610469 0x20c60d281c7039e 0x17da2a6c54d086d) (w 0x73c0e388310772 0xee613a8990838f 0x1132418c59111c9 0x32543b1483589a2)) (q (w 0x1c9241fc8111073 0x36c5384725881e 0x71c0c082669093 0x196c26084b90c26) (w 0xb7c1718dcb1aea 0xa7415d83151026 0x1d8a0c0c2730432 0x15ec3d0853119b6))) (q (q (w 0x247426e8a64838f 0x137620784e709c2 0x71c3b181590de9 0x6c414a826a838f) (w 0x2bf4117897102e2 0x55c3b1465b81ba 0x214601980cc909b 0x1d8c0a982731ab1)) (q (w 0x214404c82ad0f2a 0x1df41208243043e 0x21360548145109a 0x117c24083dd1239) (w 0x247238ac40f0e2a 0x28430d8485046a 0x103c3d081c70e2a 0x2122428c549006e))))) (q (q (q (q (w 0x21342078437006e 0xf8c230485b8f9a 0xfdc2fa485f87be 0x2b9c285487d8e56) (w 0x32bc043488386f2 0x8240f98cd300e2 0x2cac03f8481034a 0x220c1f385f510be)) (q (w 0xcc45fd8ad90e56 0x153442884930a9e 0xdc42d8715107e 0x21342078437086a) (w 0x13744ee40718f9a 0x1f3442d80710fd6 0x184047868480e3 0x23c66441a580ba))) (q (q (w 0x1841f483ed08ea 0xde459586f500ba 0xd3c1b0836706fa 0xcc43dc880b08c6) (w 0x2d041be4209806e 0x13763e6840f0662 0x7540b4847519c5 0xf7c2f285671656)) (q (w 0xfb410d85f90b92 0xd3c1bc83e707d2 0xcc43dc880b08c6 0x137402e87631002) (w 0xcc456c872b0a9e 0x11943f583430412 0x8263e6840f00e2 0x2caa26ec3e310f9)))) (q (q (q (w 0x2b642a784dd09ea 0x119410487eb0662 0x82603887cd0686 0x196a053c613014d) (w 0x1e840e3876302a6 0x1f3441f85490412 0x1d8c0e7865a8413 0x1e840e385311ae6)) (q (w 0x1df454b8794838f 0x194414e82bb056a 0x124c2d685b71026 0x1f34104884d159a) (w 0x17402080f4839f 0x1c1c3558a9b09bb 0x15942b081df0ba2 0x132c5558463069e))) (q (q (w 0x124c20781250a1e 0x15446b9852b1002 0x213456681c7039e 0x1c423287eb0412) (w 0x1d8a038c7cd107e 0x1c607180710b26 0x20020e3c3611349 0x373c58a41cf962a)) (q (w 0x44c04642099002 0x113c3ca4113810e 0x20465485498efa 0x1fdc0a281cf02e2) (w 0xdc48a88490662 0x82610487f6839f 0x20fc03881cf0ec5 0x15360548598839f))))))))) (q (q (q (q (q (q (q (q (w 0x93412388710de9 0xcc2a6877d0192 0x10dc3e68763028a 0x91e3e681cf081e) (w 0x1df22a6c4bb1821 0x21240c0454f92be 0x2a40a2854f0486 0x6063e687630066)) (q (w 0x132c37a80d11811 0x1df42878b1d01e2 0x6043ca8d4b0252 0xcc24984c114ca) (w 0x10dc21987eb0152 0x91c4098cab18fa 0x1c40e7840f028a 0xd9c65e41818f9a))) (q (q (w 0x1c5c0a886e518c2 0x144a123c27301c6 0x1a8c2498a9b06de 0x90405487af159a) (w 0x1ee410f82270efa 0x153e296854b0676 0x132c28684970b69 0x1a1423186dd0df6)) (q (w 0xd3c1b783530d16 0x1bd40d98565011e 0x99c4388d5902ce 0x1ee4405854b0a9e) (w 0x2aa42968273081e 0x514092833b066a 0x6c219ac9150fee 0x356416f822d1102)))) (q (q (q (w 0x38c139833502a2 0x51412388010412 0x230a0a8c4650fd6 0x144c2888a9b0d56) (w 0x91e5b5837706e6 0x3dc07a8091000d 0x2aa42a5833b048e 0x1ee440082090a5a)) (q (w 0x202104c12f0fee 0x5c42a481551092 0x5140a887950412 0x60423287eb087a) (w 0x1c43b181cf122a 0xc22038c7cd107e 0x1ae20a8c1c50376 0x166a0c0c76302aa))) (q (q (w 0x1f7401a8813028a 0x20fc0c081cf8efa 0x73a0c0c0710f9a 0x20fc3e6818114d6) (w 0x1adc461418180e2 0x9bc06481be839f 0x9bc35c88d0837f 0x53c0aa877d037e)) (q (w 0x16c0fe42098efa 0x1ab434586bb01aa 0xc2418281d90d6a 0xf2c23b8ca080b7) (w 0x4bc073882d0896 0x36bc05d805b048f 0xabc11182210486 0x1ee440587630412))))) (q (q (q (q (w 0x1f7401a8813028a 0x16c42d7860b0f2a 0x1f743e680351026 0x16e41f818100e2) (w 0x68a104c60b048d 0x544184830503b2 0x90c6d783af0412 0x55c3be82af0442)) (q (w 0x202c02d87f70ec6 0x1f3401a8813028a 0x6043ca80710fba 0x204c3028731107e) (w 0x1c43ee87cd006a 0x16e41f81810f2a 0x1bd4144828f16cd 0x55419f81bf0d72))) (q (q (w 0xb4c3b1826f029e 0x1df409182b5060a 0x6043ca805b187e 0x1f7401a8813028a) (w 0x16e41f87cd00e2 0x33fa038c3a50681 0x60621284230662 0x1fda0dfc4e118a5)) (q (w 0xcc4121856d0a76 0x204403688870af6 0x157a104c2af017e 0x2bc428942478a62) (w 0x29a43b242898946 0x35da147c29d056a 0xcd624083d9076a 0x6c219fc4b51aed)))) (q (q (q (w 0x3254067435383e2 0x143613e873c86df 0x2c6a29dc0090199 0x30446bb45499bae) (w 0x153e18789cb1832 0x28e20f5c3f303d5 0x374386455f823e 0x11a4601456181ca)) (q (w 0x16d627585228b33 0x184460e85690e39 0x17f40e883528ad3 0xcfa1a9c28b0bfe) (w 0x11942da89cb0a9a 0x16d619b8a36867f 0x2d2a32dc9e504b5 0x12ac6c846a38b92))) (q (q (w 0x1c5e10587788d73 0x299a38ec4fd0ef9 0x35da103c207142a 0x26421a45158a2a) (w 0x1c3428a84b5037e 0x71c3a48cdb18ae 0x119440d8a250a62 0x186a398c57b081e)) (q (w 0x26404e845d0916 0x1c54050861a813b 0x27421a8437090a 0x35ca04ec531081e) (w 0x35dc050c91d0b72 0x315c386809d046a 0x206c298874919b6 0x1242242ca250af6)))))) (q (q (q (q (q (w 0x247427a80ff014e 0x29e2078431085e 0x16b431584ab0c95 0x10be69885510ef6) (w 0x8d42c08583014e 0x336c62b870d01b6 0x206c29887490af6 0x1782242c485144a)) (q (w 0x12143be42318462 0x315c3868d950462 0x2894298874919b6 0x12162bd840f1036) (w 0x121624287310edd 0x1d3c21a8bcd1051 0x71c28a84b5037e 0x36c05341bf881e))) (q (q (w 0x14d4232876f085e 0x8c43be82350ab6 0x336c62b870d081e 0x29e29885851b2a) (w 0x2743b7891d085d 0x156c29a80a7037e 0x103c118877d046a 0x365466d8c570e1a)) (q (w 0x2763a485310b0a 0x29e5bc8c3d06d5 0x1840dfc05d0d09 0x1dba118c35d038f) (w 0x14742a7442f824a 0x10bc289448b8a32 0x1246280849307ce 0x844248848b0edd)))) (q (q (q (w 0x258a28ac4c30917 0x206c5128ac1098e 0x1ea45ec877c898f 0x1dec19a84930e92) (w 0x45a2a7c81b0916 0x18c07780d105ca 0x7ac24380b90242 0xff4388851d066a)) (q (w 0x153c3b2876b0a2a 0x3bc25a81ea81df 0x122c1da84c48243 0x347c3be448b8242) (w 0xf9c245839b098e 0x1db4090876f0926 0x2fa2077c0ef090a 0x1db422d8121869e))) (q (q (w 0x12d4241876b00da 0x14641fe81eb0e22 0x3be077833507ce 0x3be07784910edd) (w 0xcd631584931545 0x29ca077c0ef0e2d 0x103c22d448b825e 0x13ec6bb449188ce)) (q (w 0x13e445c44c789ea 0x2b1442a45158bb2 0x147619989468a33 0x19c211ac5850469) (w 0xf341bc454f8b9e 0xf3626a83e90cda 0x142a2e7c1eb0a3d 0x151a2f0c4d507d2))))) (q (q (q (q (w 0x1d9409781510c8a 0x844093877a8c8b 0x149c07785228e2b 0x2f451a84208a4f) (w 0x1cc609285108843 0x1cf611780dd04cd 0x124c2558d750ef5 0x201610e88048f5f)) (q (w 0x10ec1988ddf08bd 0x12f432e4829881e 0x23bc2cb8748905b 0x212658f8c0a907f) (w 0x28c2426c5930bf1 0x12ec6bb48518996 0x1204428876f09ce 0x44c10d874890a3))) (q (q (w 0x1c442b0882900b2 0xecc1de834515b2 0x12143b7843b0662 0x21560de85469053) (w 0x21442758829098d 0x1172414c83f0ef2 0x20a4207885181c6 0x143c26588509053)) (q (w 0x124c25d876f024a 0xacc16c485b881e 0x2d2c0f0863310da 0x1b64364862b0ce2) (w 0x86c49681128d93 0x4940078cd30e92 0xef456c8711019a 0x10cc5e683310766)))) (q (q (q (w 0x1de4242840f0ede 0xe4441480a9107e 0x44e207885710b6 0x360c42d83f90a41) (w 0x20a408980d10152 0x14845e7876e8a43 0x20a4054811301a2 0x1486007853a8227)) (q (w 0x49407880d112f1 0x44c26388290152 0x13842738d768a77 0x14ec3b7811303c6) (w 0xde41a781988227 0x119c3bc8485081e 0x5c40c8453b8226 0x40410088298b1a))) (q (q (w 0x1dcc1b08d77111e 0x2b3406680331ace 0x1dec1a0808f0332 0x1a9436886850e22) (w 0x1841b984930956 0xec59a805900c6 0x3dc28985110e92 0x1d9c09280f11c0e)) (q (w 0x1214207841d0eea 0x11943b784670ef2 0xce29d83310226 0x1c341b5802f1051) (w 0x234045807300ee 0x19c6e2402f8436 0xdac033c1710b1a 0x23603980770e1a))))))) (q (q (q (q (q (q (w 0x17bc3eb8a83060d 0x42408385030562 0x1d94046808700d6 0x24c0cc802f0266) (w 0x18410d8685011e 0x1d24068803b00b2 0x3c407b86dd0db2 0x1dd43b38125149e)) (q (w 0xfa41f683e7081e 0x1dbc01983ef0e22 0x2d7a017c11308ca 0x8bc1b5839b07c2) (w 0xe844808171045a 0x1b72019cca905ca 0x2ac52780f5037e 0x1d9c1f683e9024a))) (q (q (w 0x2cd2035c0170eea 0x2ac70385110462 0x1dd43b3806b024a 0xbc2b080d1081e) (w 0x1de4232876f090a 0x2aca035c11308ce 0x381c342808d966a 0x6c07a805d0156)) (q (w 0xbc3ba8767024a 0x6e08984650ede 0x3fe11780ff1491 0x3fc38680670e91) (w 0x28143b983611aee 0xdfc1be819900e2 0x1a1401c84dd0086 0x1dd43b38b350da2)))) (q (q (q (w 0x1ac054840f083a 0x39c07483970122 0x11943b7802f0036 0x44c2338779090a) (w 0x10c5948acc80d7 0x143c55984930d0a 0x1dbc24287750ece 0x44c233877908ca)) (q (w 0x1c440218d6281ff 0x3fc59a806b0d0a 0x2a43ba8767016a 0x39c07483970122) (w 0x11943b7802f0036 0x44c2338779090a 0x23f411285368037 0x2b32017c62b14f6))) (q (q (w 0xd04017877b0982 0xdfc1be85030662 0x3d407f80431666 0x1b44206868500ba) (w 0x2ac05a8a4f011a 0x1dd43b380a9024a 0x1dbc242841d087a 0x44c233877908ca)) (q (w 0x3da017c01b0746 0x1dd43b38b35038e 0xe8c08984650ede 0x71c559406b8036) (w 0x1dd43b3806b01ff 0x11943b7812501ee 0x232035c02f0226 0x6c1d187750ece))))) (q (q (q (q (w 0x44c232876f024a 0xce1398032811b 0xd0c1b585211599 0x2762608391013a) (w 0x27456683350ef5 0x359c29087710686 0x1de4242877306d6 0xd3c1c8811308ce)) (q (w 0xd9c033870c813b 0x6640198765013a 0x23435280f101a2 0x3dc02e806b011e) (w 0x1dbc20781250e92 0xbc00d811308ca 0x18c1f7835c8037 0x103c00d8711025a))) (q (q (w 0x1de4232876f090a 0x1eba00dc11308ce 0x2a1c566402f85c6 0x383a019c33106ee) (w 0x22241838c4d0db2 0x1b642f740678a12 0x1564216855080d7 0x2762c9891d011b)) (q (w 0x2743b880330c89 0x1d24689877b0b7a 0x2c3403583090376 0x142424984fb09ea) (w 0xfa403382d705a6 0x132c22984c70746 0x11943b784850036 0x1dd408984670ef2)))) (q (q (q (w 0x3672019c7650ece 0x35d42fd865903da 0x1eb43bd40678b7a 0xcc10e802f00ce) (w 0x1c442498509149e 0x131c26584530992 0x11943b783e70036 0x11943b7894f0226)) (q (w 0x1cc400d84cb0226 0x11943b7801b0996 0xcfc217401b8226 0x37743bd402f823e) (w 0x124c00d877d0956 0x1c441f381208067 0xbfc293851f0272 0x6c3be846509d2))) (q (q (w 0x2b32033c717090a 0xcc3b7406b8692 0x1fb2019c49300ce 0x6c38e4067918a) (w 0x2f9c0f888b8813b 0x173a080c6350cf2 0x41e04e849308ca 0x1dbc25581010ef5)) (q (w 0x124c04e801b0efa 0x48616986788227 0x18ec087877b168e 0x119401987650246) (w 0x6c3be809d0226 0xd2a04ec113020e 0x1a0a018c031077a 0xf1411e41078176)))))) (q (q (q (q (q (w 0xa2c0e481e4821f 0x15dc22c826a8227 0x6fe2c68171104a 0x1252079c93b01e5) (w 0x1fec55f41c98ab6 0x11742308619069e 0x181c68841e581c6 0x2cfa0f6c44d088e)) (q (w 0xf02100c96307ba 0x1e5a037c34500de 0x22a2112c7b5006a 0x97c34742318832) (w 0x9aa11ec22704a6 0x97e0bb814303e2 0x3c29888630ae9 0x97412942b1882e))) (q (q (w 0x1552145c2270516 0x29440b8249138e 0x104c308800b0a62 0x15ca005c0a3082e) (w 0x27c005828b0562 0x3744b1400b8a62 0x15d42b9826b07be 0x2c30d8295001e)) (q (w 0x1cfa04fc531044e 0x32404c8817049a 0xa4414a809f047a 0x14c4005861b052e) (w 0xad43c1400b844e 0x5dc5cc81b0813f 0x1b7a051c00b0a62 0x97c13381b1049a)))) (q (q (q (w 0x28c00582270132 0x74412b40998a62 0x370c0e8c15b0aa6 0x14c400580a30132) (w 0x1cfc4fa400b844e 0x106c4ff409982be 0x16ec1cd82570362 0x57c2a989630e7e)) (q (w 0x24f42a840a38012 0x22fc2db8df50cba 0x5e42ba805304be 0x8f62988737044e) (w 0x8f43768b250e05 0x311211ec26f0016 0x1c0c37a870b01a2 0x21bc40b80990dda))) (q (q (w 0x89c29882e504da 0x1d0c38542498016 0x15d40bc87030dea 0x89c29880991a7e) (w 0x1d0c3aa424d8016 0xa24436428b84de 0x193c26784d50566 0x128c59d82d505ae)) (q (w 0x1e6c3e7812f143e 0xa2c3ea87bd0f0a 0x9bc3b182490c56 0x37d4052424d849a) (w 0x89c4eb88bf0362 0x296298873705de 0x50c2f189630ae9 0x1cfc12b88bf02ee))))) (q (q (q (q (w 0x29411e800902be 0x374a052c2270a62 0x1fa42698807070e 0x204c3e587db0f26) (w 0x296124824d014a 0x50c0bc80a30655 0x89c29885730ae2 0x50e2e980a38016)) (q (w 0x14c40ad873f03a1 0x17a428f41d1844e 0x120c1ca834b0aa2 0xa5430d841b0912) (w 0x9c4135846f014a 0x5e42ba89b700a6 0x172400582270a62 0x1e64373423d8146))) (q (q (w 0x6c4005823d0493 0x147a11ec1d10286 0x186c00684890906 0x11bc14885d50bd2) (w 0x9c41a38257014a 0x2642aa85530e7e 0x6c40a1823d02be 0x28c2e482270a62)) (q (w 0x1d742ba409983a2 0x2640bb85e304be 0x26605182270a62 0x104448e88e50021) (w 0x14c13582950c36 0x6c4113856f12c6 0x2642988afd1732 0x57c37340a38baa)))) (q (q (q (w 0xca20a1c179014b 0x50a11ec55506d2 0x15d40bc823d1606 0x264298800b0146) (w 0xcac0af823c8147 0x14c42b9857102f2 0x26605180990016 0x2c11e81570149)) (q (w 0xd9c6ab40a38a62 0xd1c2ea800c8287 0x2942aa423d8652 0x7440d88909047a) (w 0x15d4581857102ee 0x50c051800b044e 0x37ca052c5310132 0x15541a3800d1212))) (q (q (w 0x89c0e8832b02be 0x14c40a180a30016 0x161404c80a506c2 0x26615a869c8017) (w 0x1542051c43f0ea1 0x1b43b640a5923a 0x1f620afc76b0ef2 0x19c20e8c7c9004e)) (q (w 0x1bdc35f8a1f07a2 0x11dc45a423d8b66 0x19c433781db07a2 0xebc3218a750606) (w 0xabc452862b16fe 0x12d425d8694849b 0x7641d4886c84af 0x29e418483050ca2)))))))) (q (q (q (q (q (q (w 0x2dc3a3425f953e 0x35cc64785f08517 0xebc45942958b6e 0x18ac452864d020a) (w 0xf44315864f08ee 0x349a082ca1f1032 0x1a7c33f8723080e 0xac602e80610d32)) (q (w 0x109a181c27318f1 0x5a42b343358842 0x180414c867c82d3 0xcec1bc42998c52) (w 0x167c36c83c90b66 0x23f41d4873a8677 0x3664342433f874e 0x102c436833b0792))) (q (q (w 0x2d2c22684470812 0x1adc3588cb30dfa 0x7845a5433b8d6a 0x1e021a3c819068b) (w 0x380a1c3c4b50976 0x14c1b64395897a 0x78e27581e286db 0x219a1d0c2c51a55)) (q (w 0x18ec1f243a9826a 0xf1620a874e8783 0xd4a1eec583120d 0x167c57b43538226) (w 0x102e1a8883487cb 0x1122206c0ad1bc9 0x15f42a5441994ee 0x108656186c88837)))) (q (q (q (w 0x1ffa12fca7704bd 0x1ddc2b6442d8b02 0x367a217c06d0af6 0xabc198841f17ba) (w 0xb4c0688c58887f 0x100c3158a1f12c2 0x34462a8dc48893 0x15ec44389610662)) (q (w 0x2c0c1a7817100da 0x16841938d5e88b3 0x18c431584490fe2 0x120e201844709b2) (w 0x44006832b1581 0x2f22242ca650026 0x8243ca44898c76 0x199452585588413))) (q (q (w 0x16b4689449582ae 0x207c24a84b5853a 0x2a43328da8892b 0x7ee15981fa89bb) (w 0xfe4242858315b9 0x174c24488eb07e6 0x19e2242c6630af6 0x138c0c8819704ba)) (q (w 0xd2c006802d0c76 0x54c2ff83f307f2 0x26c10785bb18aa 0xb62bd8485172a) (w 0x1b401684f11b35 0x16046c0402d883a 0x356c6af860c84bb 0x30b40ab89c6890b))))) (q (q (q (q (w 0x172422445098a62 0x11265818cbf069e 0x82222cc4dd08b1 0x10f4409865704e6) (w 0x120c22c4209804e 0x2c0c65f834f0b92 0x82429a855b004e 0x82601681730c3a)) (q (w 0x135c36c852f0891 0x18ac3f8844119aa 0x1dd43be877b0ece 0x10740b985090412) (w 0x1b42bd8403004e 0x14d4004855b005a 0x112600587488413 0x10bc3a582e50229))) (q (q (w 0xc8424d8485043e 0x14d42ad88870846 0x1d84678862b0fe2 0x10be2248403004e) (w 0x135c11b8a75071d 0x1c1c36d854f0c1a 0x11242178bc70166 0x100c31587f119e2)) (q (w 0x1d8429a80390ab6 0x8243b180270412 0x9345124039805a 0x4543c4808105a6) (w 0x25642ad85a301be 0x1e8c242821f0f46 0x18ac3f8855b0b06 0x100c22084d719e2)))) (q (q (q (w 0x5cc0138a270af6 0x1b4016891512b2 0x2540fc40398072 0xdc424d8961090a) (w 0x1fc420188870846 0x153a059c06d0b06 0x5ce383838f09ae 0x1e8c0b9849d0165)) (q (w 0x100c67885830fde 0x9c513862b0fe2 0xb42ad806d122a 0xd5c06a896082e7) (w 0xc84059417382e6 0x100c678862b110e 0x10f409f87608167 0x1b42bd81730a62))) (q (q (w 0xe601389890072 0x2fc68a80d50165 0x16043fc84951036 0x26c5ca857b0806) (w 0xe43d08027085a 0x310a016c02d00da 0x11dc32740398b2e 0x9c3e040b38c5a)) (q (w 0x1502104c7d102e7 0x37417b4237836a 0x9b46f642f7801e 0x1e0c01687848643) (w 0x1b2c4e443578f22 0xd43e1437189d6 0x139c504442f804e 0x11261e58ce68883)))))) (q (q (q (q (q (w 0xf261e483c71695 0x185c1168d970361 0x130425c825c88b3 0x309c2fb83db19be) (w 0x86404d857b0b6e 0x8343b0425d972a 0x7740f08566841b 0xdfc038837c83bb)) (q (w 0x15946fb895680e3 0x139436644778b92 0x1d842cb89768907 0x12565d4820a890b) (w 0x234222bc9b708ad 0x3534134449b84e2 0x1214016880e89bb 0x14262e9865a89cb))) (q (q (w 0x13de31d84f70cf1 0x1396272894b0fd1 0xd5426989bb18d1 0x101420381f88a4f) (w 0x99a297c4270846 0x15f45584537844e 0x150626983468a77 0x2bea2a5c2ed1591)) (q (w 0xfbc38884df051e 0x10f43b3877507da 0x143c1e3801b0efa 0xbe019802f0a26) (w 0x1dec00d8a5d0ef9 0x181c142402f805e 0x192c31489568067 0x129c1f68379075a)))) (q (q (q (w 0x1d9c3ba86ff0d82 0x1df426684d10996 0x132c699428589a6 0x1d22147c4d30efa) (w 0x59c3b8826b08b2 0xa3c2e485671932 0xa3e2c0835503aa 0x159c0b38d9d0cf1)) (q (w 0x34426585810b92 0x1df41aa82f913c6 0x1fec6ce43ad89a6 0xeb414289570ba2) (w 0x278c06882f9051e 0x10f4108877b0b02 0x1df426884cb06aa 0x71c0b1428589a6))) (q (q (w 0xcc37f87010d82 0x134c26884cd050a 0xd542c087670eea 0x1a940f640339926) (w 0x3ac08783ed0dba 0xcc40a844d0812 0xd542c087670eea 0x71c683837e8067)) (q (w 0x174437f87010d82 0x58e4fb8ba681d7 0x147a0f6c5ed0a3d 0x134459b428589d6) (w 0xeb60a88d12851f 0x158636c87050a9d 0x9aa2b7c72d0ef9 0x1d242c68171104a))))) (q (q (w 0xb4c2e4844d01a2 0x1dec40c8b4b0892 0x344a224c4d902ca 0x1f5c36c85af056a) (w 0x6cc3b885a30eca 0x6c422c86310cde 0x8b441285c50b92 0x18ac3b387750c2e)) (w 0x1dec0b8858d0892 0x5a182ca 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14563614787),(3,3173137230899041058820),(5,15504023733),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,657604719426961424),(12,32987496529925),(13,968391029953650740),(19,16979255381),(20,16980385985),(22,123703179010133),(23,7933059324530689581108),(24,14228693133),(25,6641372858721709514804),(26,139102516093015),(28,136902151151785),(38,9335034403677772824780),(40,140200686035079),(43,7305658333200229924999),(45,139649050722388),(51,11419163622717781669795143494039650787678883291168),(53,8449599695888791535749),(54,66527433515093),(55,71334740884036637108084869),(56,97926828761958441661038596),(60,1148557009845133432),(62,1035947775090065607),(63,1144045712428351662),(64,127005741097110),(65,139103723774005),(68,53332622876737),(70,71335183677945402099048598),(76,563000536660975636),(77,126459139006569),(78,968391029953372212),(79,954868682508107837),(80,8523427206229543993549),(81,139102583947432),(82,71335183677961896652873934),(83,77077507502626044578029774),(88,876630),(89,68725852823612),(96,57181383073797),(97,1315106070867517444),(103,1139536064345866327),(107,118210453504178),(117,20937592543553154054227870507455594514),(118,468418346275315733),(119,121510062096436),(121,92368640589844),(126,9298023808193461969043),(127,314468810091798102448164454409),(128,140204712902876),(130,314474552821518694062750154812),(131,1769950940997263366),(134,4612122900578739322892),(135,468430991934496847),(136,1823994135116398598),(137,12819341489),(138,127006345150599),(144,140204511576127),(147,8389402641),(149,56631157776391),(152,53332622712849),(158,6308945939),(159,8560329705974331154566),(160,563003285440184340),(161,1044962122311327879),(163,57181383213061),(164,3837386691975114670089),(165,1315079681447600132),(166,1315106069726666756),(168,59927746158624),(175,9150548947440507879476),(177,8818579599613415014568),(178,139103724535895),(180,88860106493802451235618822),(182,140203303690433),(185,1139536064278200407),(190,106115624247465),(192,9335083872346448502804),(196,8781695141208057888974),(204,122060220809414),(206,136349576364152),(207,414377898989232148),(208,118761685827679),(209,4649056922773817245740),(210,218262923657225),(212,1044961022799651021),(214,55617265986644105547751509),(215,66527634972742),(216,12483674284),(223,1071983719874019497),(227,218257487446025),(228,311992023466418580665611681858),(229,1148519071996018854),(230,124809201172684),(231,2211045118801780238390740591689772),(232,1139547059529613432),(238,468430990793498671),(241,15101255893),(242,67103352950430142594613351),(244,101167217893526),(245,1013429776953016372),(246,8818593129656301093080),(247,6567788570246478528544),(252,32039855016569794759639046),(253,68723839180817),(256,9408965495159814340742),(258,123706333732928),(259,139103590424753),(260,1139536064413335652),(261,16711581748),(262,756672915240050772),(264,1139528365549494324),(265,12953534641),(267,563003284097843253),(274,558512880086581315),(276,869294245563146388),(280,1017933924859789459),(282,127008962699471),(283,3984965149814423953453),(284,1328598176105644038),(286,172884214057994753364200401150315172708396),(291,1121523316177797284),(292,1044962116941955204),(293,8449568153646822473861),(294,38388006918186353922916405),(295,32038969482772916761436166),(299,1013431426489106600),(301,9187550532977523703905),(302,9335088446322269692009),(303,2535529008627506978150144409042976),(321,140202162405542),(322,1013430876934693072),(324,563003285440143392),(325,3556909064),(326,8486529200182671515712),(327,53332153065504),(329,140202632241307),(330,1139537714687484116),(331,124258908332187),(332,77077212210552893074104390),(333,117110136447109),(336,9150593988936689303702),(344,1319610221861552137),(351,1013416031379955872),(352,5704785937),(353,270245116848013317),(356,7010591501604557856788),(359,32039928803546090067722260),(360,495453140528382039),(365,387345855864545312),(366,486445941273698389),(367,12953575596),(368,32989308690452),(373,69823804758733514997424190),(375,1564844),(376,17114325164),(377,140202632134828),(379,8486502191235264528531),(381,9335016377178527531072),(383,1013431976379195590),(384,14462715784781162397702),(385,106114818891945),(390,69822255232231323395088406),(391,1139534415481471191),(393,7121298997547969544253),(395,1062963875161890992),(396,59380540940373),(398,1013416031379914917),(399,80273342496835),(400,869294245831606438),(402,1026926276277772352),(404,108311694327940),(405,109411205955716),(406,116008275722372),(407,124804368744580),(410,32039928803546090068017158),(413,1416267479403036674224540755152299273803382828),(414,123155436830816),(415,572025879132741702),(416,11953940565911115702276),(418,572025878461538351),(419,69827377741871),(421,116561924366468),(422,125358017388676),(425,127557309030589),(427,9150598488138068787264),(430,67103316034376716024807432),(431,98531291680774055686422596),(434,3173137251242355195924),(436,8560320698775009263749),(437,126457663250566),(438,126458401448087),(439,1139547610224959575),(440,1013428677844246688),(449,1576329145255452749),(450,631416522428970897253002395718),(451,9150598491986426708088),(453,9408884439714182652111),(454,17593729712135),(455,15053020595190753755202),(457,112709740839044),(458,1139532216055480416),(459,468427692728123400),(460,113809252466820),(462,896320791397974151),(463,120406322233476),(464,869294245831614633),(467,57180846399558),(468,1013423728363749521),(470,4686035980413802225696),(475,139102986444973),(476,16711983297),(480,140202833830081),(482,1013430327178879111),(484,69827377635407),(486,4686022491057880162372),(487,38387453479846891496267846),(489,8191286718314249896081),(490,10810269458237556883522),(494,544991085953859592),(498,4095636594410358423596),(501,436900846203306001),(504,262472305868950137102397882384),(506,8302034753246746378385),(511,88255422209552704338296836),(517,53332153065494),(518,3557064723),(524,14610384306913283522592),(525,4464575992131244785671),(528,314474552378742799696000467005),(532,572010485164728352),(534,1135033558257049705),(535,1139537157682937943),(543,574473393843658247406673633301),(544,1013430876934693071),(545,1013416030306050068),(546,1139536614570762293),(548,8523206479811567018036),(551,11140603957),(555,69521167678161807784427688),(556,125906095292585),(571,5172564151738129621822343108902982),(572,68726725271643),(573,19949084011750378241654793),(574,32040260876468462656159764),(577,1013430327178862752),(578,16913473660),(580,140203236532443),(581,563003285440168001),(582,1139534415213011077),(583,75868175800576053846638739),(584,1121518367436087494),(586,136903694753844),(589,136901345591444),(590,1842018981268070406),(598,2535563671855448907461402672087084),(599,47830903455763),(602,130304812507261),(609,138553499295956),(611,1004420928095289396),(612,6510329873),(622,9298014798245025316988),(623,311992929939422362203222278210),(626,138546787311701),(635,17114554558),(644,9408961001457939103841),(646,16711688361),(650,140204712845519),(652,2576121063724932449364843384258604),(654,53332018872397),(656,12080816263),(659,6788973833459308699735),(663,3911124121526621863942),(665,15436906723),(667,101167217819798),(668,3726688205987186515988),(669,544994935452770372),(672,572025878663061551),(673,9261238420729274294334),(676,68916741670855886916214916),(677,140203236507841),(678,1013428677710028960),(679,13503588686185123004494),(683,7896071221203576725568),(687,10805223432),(688,2576168109073645555594934409068610),(692,5172635970095348083144870864814295),(693,53332153114677),(694,70126147029208501911461908),(695,9371986419920931577908),(700,7121271972646771007575),(711,16711999657),(714,1139548709803647145),(716,136904567431383),(717,8389042212),(720,571996306868833113680466599988),(721,15101075625),(722,1842020080779714564),(723,2150185501824687082370019671310342),(724,68723436593188),(725,106115221553312),(729,1639370194458083372),(730,6778789973),(737,16711843924),(738,1044962122311000230),(739,563000534983155732),(744,1648386740299874350),(750,4362510358),(752,69825498677327),(754,1144045712428294318),(755,1139533859148005463),(759,1819512527936528430),(760,139103724937380),(761,51133398310982),(786,262472306053458114634320543810),(787,136904768684213),(791,292763115857379348),(793,69825297096763),(800,563017030140862524),(803,563017579627978772),(809,468430992672677956),(810,8486529217774857560160),(816,140204712960188),(819,2150170653798176453410861072367660),(820,77077507502623843809411206),(825,126457864577158),(831,1751936540138848260),(832,851262251578654805),(834,1787965337157812228),(835,414377898519330836),(836,1751958533056086060),(837,1823994134176776196),(838,1842008532686258180),(840,1148519071995133975),(841,14429986997),(842,119860593524904),(845,3252517),(846,563000536660934676),(848,3350821),(849,131400163369054),(850,3252519),(851,2576128492272046993798201755557932),(853,3350823),(854,1769972931565568044),(855,981901280825409620),(856,1783483730447679532),(857,140199679279127),(858,1819512527466643500),(859,1842030525603495980),(860,69827377766487),(862,495453140528414807),(863,14352044320389790793794),(864,14499618272979467206722),(865,14794766178158820032578),(867,53332018831392),(872,3252549),(873,3318085),(876,14942340130748496445506),(878,14610298737421724516418),(880,3318111),(881,80273342496875),(882,1040440377923149974),(883,92368775725188),(884,1026900988382969956),(885,311992929976338370547801489474),(886,954843394345042004),(887,864771401797632064),(889,1134987379439861884),(890,1143994578694602878),(897,963850593599782998),(900,1035908187637710950),(901,1008886589873487968),(902,810728206269186100),(906,7896017178007578247185),(911,1148557008368713909),(913,1824004582758588422),(914,1121514519011033236),(919,9335092958719802507432),(921,140204712763580),(922,139102919524565),(924,140204712976574),(926,118209849376915),(928,1130525566757953686),(929,572025879535558743),(930,55617265986644105547710549),(931,1342316552),(948,2150098844208105591415719610859524),(960,1117012568181407864),(967,572024229798355023),(974,1026943868463816800),(978,9408969986663807099028),(980,140203236507817),(981,46733808115765),(982,8389402718),(985,1116972980930379896),(987,1035926876180766772),(989,3837386693622905561120),(995,124807321944230),(1003,14905541226988472623148),(1010,67102983902946036691419280),(1026,1071986468787331217),(1028,554003234286264358),(1030,468430992672546863),(1034,56631157776466),(1035,104465954152598),(1036,69827377741886),(1037,1035926878462746676),(1038,68726255427661),(1039,125906699329705),(1040,56631157776406),(1041,137997098688577),(1042,1071984270166614182),(1043,140203706269907),(1045,180241),(1046,1139548159779446972),(1047,68725986926624),(1048,1121522216464916676),(1049,1117016417612955768),(1051,17114579119),(1052,17047691390),(1053,14631198875),(1054,140204712665277),(1056,495453140528439366),(1057,140204712886460),(1058,1116981226327769152),(1059,140204712960220),(1060,623997043918613871498832306389),(1061,140204511576257),(1062,8781713154505847472297),(1063,468429892758446116),(1064,122060287959250),(1065,1139538264443338948),(1066,3984965149812410785837),(1068,1148524020201070752),(1070,140204713017532),(1071,1076479072627450006),(1072,8560329672983143260247),(1074,1139532216055480488),(1076,139103590645948),(1077,139104060145843),(1078,262470492037476332793191841836),(1081,959370087072440467),(1082,140202833838225),(1083,468429890140667909),(1084,136903627808952),(1085,76472860120867794385805481),(1087,1071984270166769833),(1090,76471494534826903252738116),(1092,69825498669118),(1093,1139541563179573456),(1096,9335065933273479381197),(1099,125358352932996),(1101,46733606690866),(1103,68727664812085),(1105,1071984268623085677),(1106,69827377725500),(1107,137997098647612),(1109,68723033915428),(1110,68725651243059),(1112,572010484829143110),(1116,140204713033950),(1117,106115557138601),(1119,139100905971886),(1123,101167217803412),(1124,55531511914578),(1125,70126147164337935236415580),(1127,3984965149814021595204),(1128,101167217688724),(1129,137454121795771),(1130,136904768757973),(1134,53332018872373),(1135,563000536660975669),(1137,1026926273861558336),(1139,563003286044188737),(1142,140204444541154),(1143,136904768676053),(1144,562985691106377760),(1145,1135032458745126981),(1146,4362510344),(1147,69827377766453),(1148,1076417492459208791),(1149,77078356097894921062064160),(1150,69827377856604),(1151,55531511914516),(1153,563005485268770869),(1154,53330676187144),(1156,1017933926738911410),(1157,1026919676791791668),(1158,38387896237737305700835372),(1159,10133700628),(1160,563017029805252677),(1161,4686022469615054348320),(1163,103366442524836),(1164,1017928977325973682),(1166,1031444175731146949),(1168,7084360464604760604757),(1169,563009333223923732),(1170,106115557138606),(1171,68725651431484),(1172,563003285440069692),(1173,53332622442513),(1175,1139538264443338916),(1176,382843355278901268),(1178,828761849185280148),(1179,46732801359908),(1180,1139536614974103716),(1181,11275468809),(1183,53332018872340),(1184,6778749013),(1188,53332153114644),(1190,53332622876704),(1191,6510329948),(1192,68726255476821),(1193,10773348928149528936452),(1194,1139535515060002990),(1195,140204511707358),(1196,125355600846953),(1197,122602056810528),(1198,9999482902),(1199,139101174407337),(1201,117661570228358),(1202,76472675522813321643606166),(1204,999905230886977678),(1205,68725987065921),(1206,122603935899680),(1207,1144031964371361887),(1208,137454121820307),(1210,127006479278144),(1214,76169411045734638519992468),(1215,16712007861),(1217,8389140528),(1218,69827377668156),(1219,68727664713781),(1220,8389320789),(1221,68725315903541),(1222,130857454641328),(1223,4058752127208035762198),(1224,16711983288),(1225,136904298913976),(1226,981900731069595794),(1227,139101174431904),(1228,936844940499099784),(1229,68725181661204),(1230,136904298897592),(1231,16711999672),(1232,1044962122512515238),(1233,1121523316177813639),(1235,1013430327178879174),(1236,468429892288282644),(1237,1148555359034204353),(1239,140204511600830),(1241,8412580035474758303764),(1244,314470321470415540720478142508),(1247,846777897163571333),(1249,12953493664),(1253,1013428677844263072),(1257,139101174431889),(1259,127005942497455),(1264,139105000005820),(1265,56630687973398),(1269,140204511650014),(1270,1022418282630906004),(1272,76473118420332918764740776),(1276,1148557005885472949),(1277,9335183005970720981142),(1280,101167016493119),(1282,544992186539229222),(1284,1013431976714764495),(1285,140203236270257),(1287,14228299911),(1288,136901949825159),(1290,139101174472878),(1291,12095970222088),(1292,140203706007731),(1294,9335092958717722132648),(1295,69827377872958),(1296,140202632265900),(1297,1135033556780195901),(1298,1026919679208005684),(1299,1135032458745421929),(1300,140203236540585),(1303,66498779337617297465982984),(1305,1139547610292125864),(1306,32039670540121858879045636),(1307,6510256196),(1309,69825901322327),(1310,382843355748802580),(1311,140204712902846),(1312,118210252177589),(1314,4685972948162437439538),(1318,53332421550148),(1319,69825498669088),(1320,572010485097603104),(1321,106115490029732),(1322,121502545199136),(1323,77078171589914098054824056),(1325,140204712902849),(1326,140204712845505),(1327,1117015317564457080),(1328,222655533981702),(1329,981897982156210240),(1334,62871706577752443080212613),(1335,572024227247915055),(1338,16912310332),(1340,68725651284027),(1342,1117010915222388856),(1343,69827176046639),(1346,8707800048278948495422),(1348,103366241058964),(1350,37480722203628425615786028),(1351,37480722203630075017445425),(1352,486445941139406933),(1354,4575283464424686755886),(1358,140202632290485),(1359,563000535318634528),(1360,563007134804648013),(1361,68727664771137),(1362,468430992672219143),(1365,468430992672809039),(1366,262474421489161483201370275844),(1367,1148545463832150192),(1369,119688342092277903646015520),(1370,139101174407332),(1371,1148557007496134824),(1372,1148524020469465257),(1373,37480722217145821701881900),(1374,262470492037476332790708486148),(1375,118210252128422),(1378,69825297129531),(1379,3837377684776531107872),(1380,140203236507838),(1381,468430992873545735),(1382,990910129817288852),(1383,103908211408928),(1384,17046528094),(1386,572025876515348512),(1387,108312969494662),(1391,76170185763930494244798588),(1392,1148545463832068262),(1393,55531041947701),(1394,1130504671607119966),(1396,468429892288651341),(1398,140204712927439),(1399,140204712566957),(1401,269902968788186869195566759980),(1402,269902968788186869195566759997),(1404,631424986680919950936589779111),(1406,127558852821167),(1407,981902380337037398),(1408,869298094524989615),(1411,106115490029744),(1412,1148548762098712766),(1413,140204712902837),(1415,32947139744644019507281964),(1416,140202632290476),(1418,468430992873914404),(1419,563017029805285453),(1420,106115624304785),(1422,1026939476591943827),(1425,53332488609824),(1428,108308875231240),(1429,981897982156251301),(1430,8560329674632410701911),(1431,68916815471344631917691028),(1433,122408425186410819356295234),(1434,119688342092277903713206338),(1436,1121517267924459668),(1437,563003286044188704),(1438,116561924366501),(1442,70126220933327874010955926),(1444,959376134184804486),(1445,69827377872990),(1446,140202162454709),(1447,140204712829133),(1450,468427692862636064),(1451,125356742189156),(1452,1842000837849948164),(1453,5838733319),(1454,8389304402),(1457,563007134804754509),(1458,130307430326404),(1459,959366236768223379),(1461,3837386691975785865248),(1462,468430992672694351),(1463,44534851698708),(1464,97926828761958442332684358),(1466,7674638256168252850309),(1470,55531511914501),(1471,563017030878896181),(1472,131407076188294),(1474,139105000005852),(1475,9335174024613211054177),(1476,71939646349011352927617092),(1479,69521204589670402033369222),(1480,8486475169637499846790),(1481,1139538264174731440),(1482,126455112474729),(1484,1044961022799421613),(1485,129757876101284),(1486,1121526065091354820),(1488,972895731307823254),(1489,7010591508204513697879),(1490,959366237707739270),(1493,37480722203628425615786021),(1495,563017030409134125),(1496,1139534415213011092),(1497,9371815283689612124255),(1498,1035925232349929606),(1500,8389435477),(1501,1121518367436087446),(1502,436899747497435168),(1503,563003285842878496),(1504,9224371956933029675195),(1506,1139548710005153988),(1507,5704802357),(1509,1126026915805282482),(1510,990910679573217413),(1511,6509740052),(1512,6510256150),(1513,69827377668161),(1515,6509994006),(1521,5839020054),(1522,140202833731774),(1525,17114456254),(1527,14227628085),(1528,2147647505),(1529,972895731106570390),(1530,544996034964398118),(1531,6510256210),(1532,8389042226),(1533,972894631594926228),(1534,1071984268421734569),(1535,16711999704),(1536,136904701681880),(1538,1148541614534819985),(1541,9187514498681872752846),(1542,1040453574143393927),(1543,136904768757975),(1545,122601385541654),(1549,8191322758109539254407),(1550,1130525566757953671),(1551,4362584124),(1552,8389140542),(1553,1040457422433755271),(1554,1148541614803255456),(1556,123709555335328),(1557,1071986467646464175),(1559,563000534513369133),(1560,6979870728),(1562,140201759989950),(1564,139102986346670),(1567,562985691106394148),(1568,563003285440045109),(1569,136904768495797),(1572,1062977070777794597),(1574,53330676531260),(1575,53332018733109),(1577,999919528296767638),(1578,125907236135081),(1583,105009870544956),(1585,7010591492808464834580),(1586,1139548160517439581),(1587,9335097462319429984424),(1589,16711983285),(1590,6510329941),(1592,5838635015),(1593,4362256404),(1595,105007723020320),(1597,121504558719036),(1599,144297005587169337887797071298041693143044),(1601,999893686014886030),(1602,1126026365982359730),(1603,1139547610292060348),(1604,114905944997896),(1605,16711876789),(1606,136902083084340),(1609,6912925715),(1610,2039977),(1617,17114833121),(1621,1139534415213011140),(1622,563017029805154349),(1624,1040455223477985427),(1625,2576128491667288936085707345477676),(1626,544991085618315332),(1628,53332622811168),(1631,130857387729065),(1632,628944875140655635248625090734),(1634,3910970977696532979718),(1635,1008926177124515936),(1637,122060287959187),(1638,8560118009301034123397),(1639,139104060407987),(1640,47833252274185),(1643,105565801316527),(1646,119687567288493311217205314),(1648,8389304373),(1650,123616465476733269268643844),(1653,1071983720276967590),(1654,2576168108166508387948204992708652),(1655,46732801130504),(1658,71335183677961894102401192),(1659,126457663250599),(1660,53330676531248),(1661,140204712845493),(1665,12818817089),(1666,9150449856153273024662),(1669,68726725238869),(1670,17114808545),(1672,10847153946333888954391),(1673,69827377856572),(1674,47834460241940),(1677,21104030009139818081447655068085469228),(1678,6509723656),(1680,46733808074805),(1681,56631157776435),(1682,126457663250575),(1683,55531042127892),(1684,55531042127925),(1686,55531176370196),(1687,10133970964),(1689,17114710238),(1690,17114652897),(1692,3136216737647807332357),(1693,136349106503689),(1696,4612176961917619044372),(1698,436899746557763616),(1699,105561505751093),(1702,138548599619708),(1705,887255859863134228),(1706,55531176370229),(1708,869295895099048086),(1712,119688268305299409180672066),(1713,468427692258238472),(1715,10847153946334090280966),(1716,1639370194458026028),(1717,140203236565158),(1721,129757876101316),(1722,139102986444974),(1723,981897982156111924),(1724,104465954029703),(1725,2474696632678618259810439525351428),(1726,68726724984883),(1727,123709958094993),(1728,1035947774888738918),(1730,140200082030758),(1731,1139536614974202025),(1733,15101075637),(1734,88255274473445787856699396),(1735,116562259910788),(1737,4362240017),(1739,125909249401001),(1741,17114579116),(1742,138001461330070),(1743,563009333223759925),(1745,67623992074276),(1746,1139536614571442302),(1750,1837528578062385196),(1751,563000534983155748),(1752,37782953708079374922121269),(1753,55531041988661),(1755,906210194384796718875747663942),(1756,1139538264443093156),(1757,92368640671764),(1758,311992929976338372197068931138),(1759,12483698857),(1762,1044962118687047830),(1766,495453140528324615),(1767,9371981942711529709673),(1768,140204712779966),(1770,71335183677961896854233301),(1771,98966181159044),(1772,140204712665272),(1773,1148557008771539137),(1776,10804961288),(1780,106115489988768),(1781,71335183677961895981514920),(1783,71335183677961894102442152),(1784,2576168108166656024956687278940204),(1786,1139548710005170348),(1789,1062972121566273712),(1792,17114456257),(1795,6510190624)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720959 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19bc1698115027d 0x163421e85730b92 0xeac2a2413f82e2 0x16bc00b864b0296) (w 0x32cc06c870d0d36 0xb5c13581150d62 0x1d9c3ba82d305aa 0x1d9200bc62b175e)) (q (w 0x14ac00b81159842 0x24342d08171027e 0x1d942248771175e 0x5943bd862b0ab6) (w 0x5c298813e802f 0x16840b2877b0c56 0x15bc3b787490b46 0x228c29f40178efa))) (q (q (w 0x37141078cb507ce 0x5c42b9852b01c6 0x82c3bc8a25069e 0x14d42c6887f1216) (w 0x1b9209fc01b0ed6 0x333438680e506ce 0x5c413982190e7a 0x11cc22f44498b1a)) (q (w 0x15d45a2861509d6 0x82c3bc83dd069e 0x1c8c3eb45458ed6 0x1804303866f1a4e) (w 0x289448583fe8adf 0x18402e82b10ade 0x38c6e281b30a8a 0x1dd429a813f0b92)))) (q (q (q (w 0x5c400d876b0ece 0x1de422487650b1a 0x2464135413f8416 0x6c420b80dd045e) (w 0x11260ac81530e1a 0x287c1698459157d 0x172422485f10ef6 0x14c465f8c230b8a)) (q (w 0x5c42c6813f0ee2 0x1d243be80170eda 0x229431983e4802f 0x181c1ff413f8bc2) (w 0x3dc69380610562 0xbe40df867c8893 0x5c51485d30c1e 0xc40e940178e92))) (q (q (w 0x2a7c57988fc8063 0x128c528878f0512 0x206a22cc62b025e 0x15161058779002e) (w 0x35ea046c5930119 0x1dcc3b3852d0836 0x15be1058779002e 0x15bc3b8808d0e91)) (q (w 0x342c52685ad0662 0x2f4057862d080a 0xf1c53c82cf09be 0x2cec24584a30512) (w 0x1b43b38775025e 0x28fc3bd80e30ef2 0x57c3be84fd05f2 0x236105841d0a8a))))) (q (q (q (q (w 0x18446ce8cf708c5 0x1dbc144c9af17d6 0x1df417c84fd011a 0x15140af80e3002e) (w 0x35da046c20b083a 0x1c441d4813514da 0x60c0c2870d0582 0x9940f5827f02de)) (q (w 0x186420b841504d6 0x15140af80e305fa 0x1c420c1c20b083a 0x7ae1d481858582) (w 0x13c08d81350309 0x60c23181eb06d6 0x57c27580e3002e 0x13e105841d0a8a))) (q (q (w 0xcc44858c550e91 0x21320c1c06306fa 0xac41ff41858b76 0x242c296814707ba) (w 0x1de43b381850ee2 0x8543a481858416 0x17940c1871107fa 0x57c3b98463069e)) (q (w 0x1dbc331820b083a 0x186413f84568307 0x1a6c6b0877a83d7 0x2f4249814b0cb2) (w 0x232458a86530b5a 0x242c29682dd1a4e 0x1d9c3ba8d970ee2 0x100430a87490366)))) (q (q (q (w 0xbd417781830c22 0x1dcc3b784eb009e 0x15140af80e3002e 0x13e046820b083a) (w 0x1b1c22e84cb0a31 0x140420e876708e6 0x60e105812f14a2 0x207456a878f00cd)) (q (w 0x4bc528862b08b2 0x17940c281ea80cf 0x197c0d080ef069e 0x60c36385430a32) (w 0x19c3bd85bf08e6 0x31340d981f7053a 0xb4c17a82ef19f2 0x38c17e87670eea))) (q (q (w 0x198c20e854502be 0x13c0978a510a02 0x23410580170ee6 0x6162008bf681df) (w 0x33e462681b70306 0x10742a2815f01c6 0x82c00b8773009e 0x5fc49c4183811a)) (q (w 0x1854135826504fe 0x132c4a6417f8c32 0xb743b8817f08ba 0x19c3bd8a9508e6) (w 0x1dcc17e87670eea 0x15140af80e3002e 0x4bc280820b083a 0xb5c16a80ef009e)))))) (q (q (q (q (q (w 0x3192033c08d0306 0x33dc28785bd1b3a 0x117c5f984cb098e 0x614071801708ba) (w 0x15140af877b08e6 0x4bc280820b083a 0x3be14e80ef009e 0x3bc59d82b30d4d)) (q (w 0x1d9c3ba80670612 0x60c027812f011a 0x13e027812f0d8e 0xb5c0dd8cb31be1) (w 0x1dd408a898305aa 0x12cc31582fd0ece 0xad44528d13093e 0x1dec3b680170ee6))) (q (q (w 0x13c3b5801b0422 0x144a00dc20b0ef2 0x12ac15a806784be 0x274019876c811b) (w 0x3be10587790a1e 0x28fc23f8aa30ef5 0x1d9c3ba82f909be 0x3bc265801b0efa)) (q (w 0x27428983e907da 0x1dcc027876b0eda 0xcc3b7812f002e 0x1dcc10587790ede) (w 0x21d438840ef802e 0x36f4087837f00c6 0x6c3be87670eea 0xe9c24980ef0a02)))) (q (q (q (w 0x1dac04e876d06aa 0x82c3bc8581009e 0x40204ec0170ee6 0xbfc3b64115897a) (w 0x159a0afc34f0f6e 0x36da0bfc1d703b6 0x60e2c0852d1556 0x2dc423c83c70dd5)) (q (w 0x1c1c0c186fd0b66 0x1b4453c8a9f0d6e 0x1bc41c185810832 0x14043b387750d6e) (w 0x82c3bc8a9f14f2 0x7740bf83068307 0x1de42c08183030b 0x4543bd81230416))) (q (q (w 0x132c0af809d0ee6 0x1dac00d877d01de 0xc1204ec017009e 0x78c3b541158242) (w 0x1af2027c0ef009e 0x181c06882f908ee 0x16041aa88151042 0x82c3bc80170ee6)) (q (w 0x1db404e801b0efa 0x6c3be84f1009e 0x2c5c285401b81de 0x12943b5404f894e) (w 0xfbc38a8513005e 0x1d9408f81330e22 0x27610587790036 0x1dac3bd802f0421))))) (q (q (q (q (w 0x82c3bc84a50956 0x1de2077c01b0eca 0x5c3b9820b0066 0xdac23984608067) (w 0x38c08d807700e6 0x1c44019876d005e 0x143c28984cb07de 0x82c280801701de)) (q (w 0x27400d876505ca 0x168c3b24017824a 0x1d2400b876f0036 0x6e266808c802f) (w 0x1122017c1290119 0x28d421240338246 0x1de1f08d2480e7 0x2bfa04ec925002d))) (q (q (w 0x5a077c4b7097e 0xeac4884121858e 0x138c2768afe82bf 0x12c405c869c8307) (w 0x8a44398ade8343 0x13720dbc279124a 0x9e411383a105be 0x6da0f5c0350536)) (q (w 0xd40f5816b02de 0x7ae0648ade836f 0x34ca105c4a50f95 0xd40b942118ba6) (w 0x8560978ace82e7 0x13c408b851b08b9 0x1600287b0822f 0x298a114c4f914ad)))) (q (q (q (w 0x1e9400b425f8142 0x1f6c27287ca84f3 0xa6e27e884a84ff 0x1d4a158c5eb1bdd) (w 0x314a160c75111de 0xf1c28942c789e6 0xbfe591847c85eb 0x2fe415d84ab1159)) (q (w 0xe3c66e83ea8707 0x9b613680168753 0x5a1d5c4e91b35 0x2fc34343eb9b16) (w 0x16b41988c488803 0x2bfc01686ae884b 0x115e4e180168893 0x126024804704d1))) (q (q (w 0x11663e9802d0f85 0x201223bca9d002d 0x5a23ecb19096a 0xaec34e447f8d26) (w 0x16dc10385fe896b 0x1b1416c44c78b0a 0x13360e0824285b3 0x1d8226ec2b91a26)) (q (w 0x6de3ed827f036e 0x1f3a217c42f0fa5 0x129417f44e38bce 0x13b60b987d085ff) (w 0xb6228cc4a71a35 0xa5451942d98d5a 0x1516029811a8a87 0x1d822a1cb870a85))))))) (q (q (q (q (q (q (w 0x123c4b845678b1e 0xd2c59584310856 0xdc56b83b301b2 0xac42ea85530bfe) (w 0x14c412d800b192a 0x8c400942b18b0e 0x34484846c8463 0x6c411883290692)) (q (w 0x140415885bb0b72 0x14c412d85d515fa 0x14c0f742318b0e 0xabc11881791346) (w 0x7be0058017025e 0x16b402d862b16fd 0x23b40f78b9d048e 0x2c00b8c410a62))) (q (q (w 0x154c0a288aa83df 0x87c11681b10b76 0x161c2988afd03de 0x30042b3800b002e) (w 0x7bc64a854283df 0x325450e8c8683df 0x242400642318016 0x6c40b085b9045a)) (q (w 0x363c6f5416199ea 0x5842dd815d0aa2 0x2c600846d1196 0x1e4c315858715fa) (w 0x14c447687950462 0x1d0c3c2415d8772 0x1754280815c82c3 0x128c298858704b6)))) (q (q (q (w 0xee43c182310f26 0x1724233816082bb 0x2e1c3c9858704b6 0x300429888ed0f2a) (w 0xee40f78c9502ba 0x5863028b7e82bb 0x2ffc5198dd50461 0x7be2c385310b6e)) (q (w 0x5a118c46b0ea9 0x1214005875119c2 0x5745ff823103de 0x31c42d3415d992a) (w 0x8c615986b683df 0x1b720b0c161047d 0x2b407481c70816 0x96e1728d78848f))) (q (q (w 0x5a158cc950ea9 0x35543a9434992fe 0x9dc2e180170eae 0x162c46a897f133e) (w 0xac460782b102ba 0x129447f42b18b16 0x32541588757017e 0x5742c5897f002e)) (q (w 0x32545ff84670ea2 0x25fc0b2875282bb 0x5742428c950b16 0x59617c850882bb) (w 0x1d42205cc950ea5 0x102c233874b1882 0x9d45ff8c950562 0x25fc00b815d133e))))) (q (q (q (q (w 0x162c0b2440b8b16 0xd4419d41658562 0x1ae4205433b921a 0x59441c82b102ba) (w 0x17541b0857682bb 0x236059808c82cb 0x1d42158c29d1251 0x197a1a8c8a50946)) (q (w 0x12e42088bcb048a 0xcdc3a842458c6e 0x10ae006832c8817 0x1d2c218c2b50ec1) (w 0x123e15a878488db 0xbfa284c46d1149 0x18dc5e542ff824a 0x13d466345438822))) (q (q (w 0x19e42b4867a8acf 0x15b22b4c4e908d2 0x24ec6b1456d8662 0x13d45e0456f8e1e) (w 0x33ec00b4415882a 0x164447f87568b0f 0x1d445e887548b17 0x38041768c0b0ad2)) (q (w 0x1c3a2c7c15d09fa 0x184c5d145a187fa 0x23e417382750cee 0x168e0ae87590a5a) (w 0x1d5425180b90b15 0x1d446ec87610ad2 0x17fa2b4c62310f2 0x84c2dd88310766)))) (q (q (q (w 0x183c31e8b110d2a 0x13f470082ed09ee 0x5c48187570536 0x84e21e82c11886) (w 0x1ccc160c4f30d29 0xece28a883d14b6 0x1d541d982130ec1 0x15fc2d14213981e)) (q (w 0x5743ac83b90eae 0x187c22e43b38ea6 0xa6c17686110ad2 0x13f4109858f01a2) (w 0x9ec00b42138766 0x1d4425589408537 0x15a615489b88767 0x12ac109896f129d))) (q (q (w 0x9ec44f80168b17 0x1d8c315858b10f2 0xecc3ab458b8426 0xece3aa858b0772) (w 0x2e422c5c5b50ea1 0x21942908bcd0a92 0x119c207815d165e 0x2fca2a4c0cf0ea6)) (q (w 0x49405b8549121e 0x119c13d84950e6a 0x33c3a98879081e 0x162c29a87610eaa) (w 0xc4408c427b8eaa 0x321c4c881f103e6 0x219403f8481090e 0x17dc1da83db0d2a)))))) (q (q (q (q (q (w 0x28cc2db82070bfe 0x1d8413d87570b22 0x4661d9821302ba 0x1a520f8cbcd0dcd) (w 0x814241854d1852 0x46423581f385fa 0x84e09b8118840f 0x1d4c051898b0ec1)) (q (w 0x84c15f80171326 0x81c3a882750232 0x81e48e84328233 0x84e2bd816d1729) (w 0x29743a980350145 0x1d8213ac1190ebe 0xc4613a827b8956 0x5a1d9c38308ed))) (q (q (w 0xecc3b043db937e 0x49428782750996 0x13fc1e942758622 0xece30884368623) (w 0x322213ac2750ec5 0x95c3ac852506aa 0x13c41768e011592 0x1d4c3b182fd040a)) (q (w 0x9d449d875508ca 0x2f9412b887487a7 0x1d7c10983d305ce 0x1d8c13a87550232) (w 0x7ce13a875503e6 0xbdc2928103022d 0x184434a83f901c6 0x26ac7008ac909ee)))) (q (q (q (w 0x69c17e820505da 0xb43a984e91622 0x4643af81f30ea2 0x45e3b182750eaa) (w 0x28dc2528d45059d 0x1d520f9c75b0172 0x14e449b42138706 0x9d605f86090c0e)) (q (w 0xbde5ca823512b1 0x3134183817f0bdd 0x1c40d2810282ff 0x3e400c8a050356) (w 0x4742f7816702f6 0x5fc16982d71a0a 0x1afc36c86dd0d9e 0x1d2c0978e07149e))) (q (q (w 0xe6c30e875b0e9a 0x25a200cc7590786 0xf842b780190266 0x6641a7836106c6) (w 0x103c20e84fb01c6 0x22c5ba806881f3 0x1dc1b183d70266 0xfec03e4069843a)) (q (w 0x4cc08d808b09ea 0x1a41b5804b00a6 0xd3c03b856f043a 0x1b43d6820c80d3) (w 0x1f6331875312de 0x45c03e82e500d1 0x1d4a034c1190ebe 0x23f203ec75100da))))) (q (q (q (q (w 0x128c19f864115ea 0x22e26a84cf0c56 0x161404589f10ec1 0x45c3ad874d0eae) (w 0x140c19a417b883a 0xf741bc805d07da 0x1d6c26a817b066e 0x5ee08c875f022e)) (q (w 0xfb451a8abd1a4d 0x29341bc805d07d2 0x6ae19b814707ba 0x2d2c47e85c91145) (w 0x142c1f384c70ec2 0x6ac3ab8585094a 0x1d6c3a6821d02f6 0xd3c08b80690ade))) (q (q (w 0x4fa0bdc1190ebe 0x133c4448b4b03c2 0x6ae5d98016827f 0x4fc21086630706) (w 0x22940e2874d0ab6 0x45c2f0833f11fa 0x7d209fc069069e 0xba42eb807502ee)) (q (w 0x219403ac21d1aea 0x1d84106875306c2 0xd3c034856f027e 0x5ec3a881190ebe) (w 0x124c03a856e827f 0x4fc1a780690ec2 0xfa4281856080d3 0x4fc255806880eb)))) (q (q (q (w 0x4fe1d687d680d3 0x5c0bbc2ad06c9 0xffa0bdc0a91692 0x1804035875702ee) (w 0x1d8c047854f0dce 0x404350868d0dfe 0x140c1c786c1157a 0xde45aa806100ba)) (q (w 0x10d4198845106fa 0x1d6c3a6817b159a 0xe9c249855b025e 0x10f4034874b069e) (w 0x1d8424c840f06ce 0x12943a8406b8956 0x12ac106406b80d6 0x1d7c035875300da))) (q (q (w 0xab416d406b82ba 0x6d42a3875682ef 0x1f5c0058331151e 0x1d8c56684cf1666) (w 0x2343b08cfb10ca 0x1d6c3a68309189a 0x6941be41e1825e 0x2b3459a833115ae)) (q (w 0x2a2467d88650ec6 0x1d6c3a6829d0862 0xd841f6850f069e 0xfa40f9875106ce) (w 0x1d2c097806b0a26 0x5c0bd81e100d2 0x10f41b0836702ee 0x1d441f6850f0e9a)))))))) (q (q (q (q (q (q (q (w 0x1ac28983e903e6 0x5ee034874b025e 0x5ec3a9801b0419 0xfa4287874d03e6) (w 0x1d2c097806b0a26 0x6e0ae875f00d2 0x14540808b4f0581 0x137c335817e80d7)) (q (w 0x8320bdce070db2 0x2dbc28941a580da 0x78625280b9146e 0xb4c3b18b3302fd) (w 0x2d2402a8d0505f2 0x124c2198acd08aa 0x18743ad83770a26 0x381c1a7801b0eb2))) (q (q (w 0x103c3a68177002e 0x1d2c09781e10ea2 0xcc40d2875300d2 0x1d8c1b1801883eb) (w 0x3445668cfb10ca 0x7d407b80f50152 0x6c03b834f0662 0x5dc00b84cb0ea6)) (q (w 0x1d443b0874d034a 0x1a43a5812f03c2 0x1aa40c281688033 0x1d8c2678b3302f6) (w 0xdf45aa805d19f6 0x381c0bb80170032 0x1d64097875b0e9a 0xd3c034874b0036)))) (q (q (q (w 0x660d287530ec2 0x34468280f919ed 0x5fc078876305a6 0x1d4436c8abd00d6) (w 0x1d6c3a6894d0932 0x6c3ac861d069e 0x32e40d287530ec2 0x14441f4850f0926)) (q (w 0x1a43a5812f0032 0x1d420bbc05d00c2 0xcc4054841f159a 0x124c0bb837d01ee) (w 0x6943a980190a1e 0x1a43a5812f069e 0x1b3c56583408033 0x125c1c786bf0d1a))) (q (q (w 0x35a20bbc50f1676 0x1a1423c86fd1596 0x2a7c20c886d0d6e 0x2440bb850314f2) (w 0x3d41cb83e90046 0x6141be837f01ee 0x12ac00c4023825e 0x1bf46b385b28123)) (q (w 0x21b435b86a508f2 0x2a7c20c83e907da 0x614048851314f2 0x64011805d025e) (w 0x1a43a5801b0eb2 0x25ac3a6875b069e 0x66034874b0032 0x6e3ac815d0ebd))))) (q (q (q (q (w 0x2612011c12f0e95 0x11b2034c64308da 0x95c0f640918c86 0x13c417c8beb0cf6) (w 0x5ee1fc889082ef 0x6962ed8c2b0ced 0x1d4408c8c410e95 0x2df41ea83fe83db)) (q (w 0x14b459181f592a2 0x1d6c3a6840b0afe 0x4bc251815d0eb2 0x1d2c1d1875103da) (w 0x13f46cd42c18232 0xb04635875685b7 0x302a0f6c1ed002e 0xe440ae81ed09fa))) (q (q (w 0x87c67b826a83db 0x2e8418282d3047e 0xabc1c8815d01c6 0x2a408c874b0ec2) (w 0x4bc233840f17f6 0xabc1a881190e96 0x7b43b181190e96 0x102c0fa42c18ec2)) (q (w 0x15ec2c887570a5a 0x5743ac875b0e9a 0x135431387510946 0x5c3a884a30a1e) (w 0x7d608c874b025e 0xe440fa896d1815 0x7b43b1815d0746 0x7d608c874b025e)))) (q (q (q (w 0x229415982a319d9 0x2902159c4a30c56 0x133c15982d304e2 0x119c3a884a30a1e) (w 0xb0400b812f03ea 0x1d843a681ed0ec6 0x4643a5815d0eb2 0xb4c50841ed8746)) (q (w 0x2445d2812f060a 0x7d600b81190e96 0x452159c0d10935 0x4643a5846d0f4a) (w 0x25bc08c874b025e 0x1d840fa87ad0996 0x5c13881ed002e 0x12ac05b85c6822b))) (q (q (w 0x4643a582af0583 0xd0625585c685d3 0x4563b082e90229 0x2f40578aad0895) (w 0x24841598423177e 0x4643a5875b025e 0x100c0ae87590746 0x4543a887610946)) (q (w 0x1d4a057c1ed0ea6 0xd4605482e99292 0x2ba1b1c2af0b8d 0x7b408a875106a2) (w 0x2fcc27a8694815f 0x7b608c8068822b 0x13e442f882717e5 0x4bc48782c70d2a)))))) (q (q (q (q (q (w 0x1d8a163c1190e96 0x2bc3b082c703da 0x4545dd41ed8152 0x1d4405780e3081e) (w 0xb4c27b411583da 0x2443a5812f060a 0xa4c08141ed8232 0x1ec18282d3023a)) (q (w 0xb0400b8ba50192 0x4bc0f6869509fe 0xba43a880910e96 0x1d0a03dc1190152) (w 0x10a416a862f0a32 0x1ec3b181f5042e 0xba43a880f101a2 0x5743ac874d0ea6))) (q (q (w 0x4643a5812f0152 0x1d8c169866880f7 0x11b45078069189a 0x1d2c3a880d102ba) (w 0x1ec08a84670232 0x4bc4ad8761015e 0x4643a587510946 0x2bc03d811508ce)) (q (w 0x4bc05480f10ec2 0x8a034c1190e96 0x38c24d40238232 0x1d8425181191242) (w 0x29a03dc75100d2 0x1a52053c39b09e6 0x2124240811589f6 0x2ce4057850102ba)))) (q (q (q (w 0x1d8a03dc06900f6 0x8ac00b41ed8852 0x5c159882083eb 0x8ae265815d0eb2) (w 0x91e078824701e9 0x2ec346828f071d 0x91c0698b5b120a 0x4bc5df850f094e)) (q (w 0x71c14786dc8527 0x129c12380d30526 0x1d340978bbf0a1e 0x4643a584cb0eb6) (w 0xa4e24b850e848f 0x1a43b082470455 0x19d2034c07b0ea6 0x143c4b785d91046))) (q (q (w 0x19e2115c1190e96 0x4643a5863b18be 0x1d4c115869503da 0x1a413d802308da) (w 0x4643b080af00f6 0x4d46c9870e8047 0x1a608c874b0a52 0x1f12057c2f909ed)) (q (w 0x18ba0f6c807006a 0x368a115c123016e 0x5441848b7f036a 0x53c00b41b58556) (w 0x91e1288016829f 0x5a128c255002d 0x94c00b4255902e 0x9c6138801684a7))))) (q (q (q (q (w 0x5a13dc2c5002d 0x8cc066425984b2 0x3260648016819b 0x5a065c0cb002d) (w 0x9bc00b415582aa 0x89e113801684df 0x5a155c2330599 0x56c00b415782ae)) (q (w 0xace165801682b7 0x2482160c917002d 0x234400b42c58466 0xb2e49a8016858f) (w 0x5a166c97d002d 0x27e400b42e9917e 0x7a60f4801686a3 0x5a1b3c9ed002d))) (q (q (w 0x2c2c00b4391956a 0xe9e5778016872f 0x5a1d6ca53002d 0x2c7400b43d3960e) (w 0x107e5ab801687c3 0x5a210c859002d 0x2d9c00b4437969a 0x11de46380168897)) (q (w 0x5a243c745002d 0x8cc66b44959692 0x6b60d68016892f 0x5a24dc9fb002d) (w 0x20400b44c79176 0x13de40f80168103 0x5a27fc87b002d 0x8cc4b245199b0e)))) (q (q (q (w 0xe861d080168a53 0x5a29cc95f002d 0xafc00b45479872 0x15266458016857f) (w 0x5a2a7c2331bad 0x21cc00b417d82fa 0x14602880168ac3 0x5a2b7c71f002d)) (q (w 0xe400b400b8016 0x162e5cc80168073 0x5a290c2330a41 0xc8400b424b8496) (w 0x8ce119872e8643 0x5a29bc537002d 0x7ac00b41b7836e 0x5e122801683d7))) (q (q (w 0x7600f801d1261 0x7e3e4815d0f85 0x90a122c137057d 0x1c0a15fc0c71a72) (w 0x115a06cc0df01b2 0xa413f813719c2 0x18c145458f8f7a 0x168e1fe871b0517)) (q (w 0x60c40286a30fb9 0x4e429285ad0996 0x181438d84930c9a 0x2dc5fc828b0b8e) (w 0xa43ed82bb0b46 0x2d2c61287dc8b47 0x149440284cb0b92 0x1c6c32681390b5a))))))) (q (q (q (q (q (q (w 0xaec5fc828b0c0a 0x12ec1fc80290fb6 0x5f225dc58f0b46 0x89c3a983a105be) (w 0x181c2b1417d8976 0x16445e289e08743 0x185457c85768977 0x13e41c585df0c1e)) (q (w 0x9c3e9436186c2 0x103c103401f803e 0xd9c2aa420788ca 0x8c6151823086cf) (w 0x8da151c0ab095d 0x13cc33a42378376 0x32e436e438b8c76 0x39e05d80e70d0a))) (q (q (w 0x1f2c3f481e30fb5 0x139601384e4895f 0x1e442c1825f0f11 0x86455c425f82ba) (w 0x2dfc1d785b289f3 0x24a22b1c2af0c9e 0x128c1b182af087e 0x15de51a8d28887f)) (q (w 0x168e50a83830fb5 0x168c2ed8a190605 0x1f3c3a984f9098e 0xc0e3c2817d05ce) (w 0x11b428784d10119 0xd02046c7530eaa 0x16dc05243418576 0x26520e6c4c5039a)))) (q (q (q (w 0xe72208c4130822 0x56c2ac439d80a6 0xbc433b415b8b76 0x58615781608827) (w 0x4a43a6808d0ec1 0x1d8425587550e96 0x2adc051408d8a02 0x11ac0bb44c585f2)) (q (w 0x261c3a8417791aa 0x18a43b0827102ee 0x19ec33c861302c6 0x2343aa84f10422) (w 0xbe43318117098a 0x373411c816882c7 0x36ec0c280ab02d3 0x21d45ca812306aa))) (q (q (w 0x1d7c016875104ae 0x2fac33d85c902c6 0xbe43a682110eb2 0x1d5427887530e96) (w 0x198c08b84c5011a 0x6ec4c1416383c6 0x344c1d7874d1be2 0x8320bbc62b0c9e)) (q (w 0x5440e741bb89ca 0x10c4091864f1a26 0x18ac321874d0eb6 0x13640e7c2d505ae) (w 0x5da106c1bb1696 0xd5422384090122 0x6ec17e820d0cd6 0x307a048c1bb1842))))) (q (q (q (q (w 0x190c26c8431039e 0x4fc18241778376 0x58e0b18762827f 0xad45ad8111027e) (w 0x4f43a6875b0246 0x4460dd87ad0eaa 0x1c3c145820508ad 0xb4c23e813d8e96)) (q (w 0x45c5a588190b92 0x1eb43aa81110e96 0x153434a41118376 0xbdc0508694827f) (w 0x4f2050cb9512b2 0x120c09f413d85fa 0xd546498168827f 0x17242e98759172a))) (q (q (w 0x132c0bb87630cf6 0xc1416981d90222 0x1d3423689830246 0x78c3a981bb006a) (w 0xaec1f541698e96 0x5a40f187530376 0x14941fe813c82ef 0x81408884930996)) (q (w 0x45c0bb862b0c9e 0xbf40f187530376 0x1ae40dd411182d2 0x23209ec1110eaa) (w 0xd421e813d022e 0x84a046c1110eaa 0xd14444413d8222 0x1bec57986891666)))) (q (q (q (w 0x19242d985e10dee 0x45627a811482d3 0x45c33181ab0f59 0x4f609e81110eaa) (w 0x28604680a10ea5 0x144c01783c712d5 0x12ac017c64f0c5a 0x1d2c097846d02ef)) (q (w 0x4443aa874d027a 0xb9458c413d8c86 0x2dc3878365053a 0x1d4c23f874d0516) (w 0x4443aa8125011a 0x1ac28a88648357 0x2dc092836480d7 0x1d54046874d055a))) (q (q (w 0x6ee0d5874b0222 0x1d84046806b0ea5 0x132c559406b827a 0x6407a8199038e) (w 0x73e092874d0eb6 0x2842db80170be1 0x4f43b08959172a 0x10c51740178376)) (q (w 0x2ac0e780e9000e 0x3e443280a9016a 0x5c0468753081e 0x4443aa806b0ec6) (w 0x10e09e87610e9a 0x1f5c31c81b30361 0x1d64174817f0cbe 0x1b9c02b817902ea)))))) (q (q (q (q (q (w 0xfa41ba806f0db2 0x14441fd85bd011e 0x1742658115000e 0x2f3c02c80611276) (w 0x3dc703819901c6 0x3e452788650086 0x1ac3b180170032 0x4940d5874b0376)) (q (w 0x1d4c207874d0eb6 0x1d5409e8761011a 0x21940f840178222 0x117c27d80e101b6) (w 0x1d7c233840f0922 0xb4c1ce4043802e 0x333c32c86290ce2 0x21941b584330776))) (q (q (w 0x13f427d81150ec6 0x10c233840f0996 0x214400b875f02ba 0x5c3af8467081e) (w 0x1ec0f187548087 0x10e00b875f0086 0xd54219833106f5 0xf9c1fc893b0822)) (q (w 0x2824291851f026a 0x10c3a9815d0eb2 0x1ae00b875f08d6 0x1d7c08c846d18f6) (w 0x2360b18643002e 0x23424284bd00d5 0x2192035c0170ebe 0x8c45c81010bb2)))) (q (q (q (w 0x5c3af806b0eaa 0x33c52a8a32811b 0x1d2c09480230ea6 0x25bc00b875f0232) (w 0x1ac3aa8043011a 0x18842c880ce80d7 0xf641f185f4811b 0x16442db8a3310ca)) (q (w 0x33c00b875f00d6 0x1a2021c0430ea6 0x4fc12b8517016e 0x11ac035854909de) (w 0x1d7c02180230eaa 0x1ec3aa4017802e 0x16842fa40438b32 0x2dfc25685ad03f6))) (q (q (w 0x172c3aa8349058a 0xb542c880230b92 0x20643af862b1696 0x28c04884e5068e) (w 0x1d443a6875b0ea6 0x1422034c2fd002e 0xbf43a6875b095a 0x1ae3b080170ea2)) (q (w 0x18ac03584b11959 0x1d4416a82d70ec2 0x20645a585cb002e 0x2243a8406b8ec2) (w 0x2ed42fd407b802e 0x9ac23180550ce6 0xb4c2e484eb01c6 0x184431486710cda))))) (q (q (q (q (w 0x1ec3aa8659199e 0x156c034806b0b6e 0x1a605c844280ab 0x1d4427383f30a4a) (w 0x5c08c875f00fa 0x1d442af852480d7 0x254079407b802e 0xe3c0fc860d093a)) (q (w 0xccc1ac855d146a 0x11d41c0837f0672 0xfe41fe86951276 0x1d443a6875b07ce) (w 0x4e449d408f802e 0x13ac03dc52500f6 0x2d2c2e5806b011e 0x1f401487610c56))) (q (q (w 0x1d7c00b855b172a 0x15602a874b0232 0x13c14081c502d1 0x206432084a311fa) (w 0x31b43aa404f8c56 0x15600b875100aa 0x1d8c42388e70ec1 0x1d4402a81170e96)) (q (w 0x13a4080407d802e 0x682047c0170146 0x1d8400b875108da 0x23e08b808f0123) (w 0x1f43aa80550ec6 0x2fc2b68d2080ab 0x79c2a3407d855e 0x6a45c9888b0466)))) (q (q (q (w 0x78204ac5310b0a 0xd2c04a8755025e 0x319c6b9874b006e 0x5c3a885b70be2) (w 0xde02a87590b0a 0x25ac3a5804f022d 0x1d4429a874d0eb6 0x13ac3a9404f802e)) (q (w 0x25600b8751005a 0x15c42b984550fc9 0x20645a582d30b92 0x45c291852507fa) (w 0x1d4c11a80950a62 0x1d840278755005a 0x5c3a88585006e 0x1543ac815d0ebe))) (q (q (w 0x1d4403e800a812b 0x1a404a40a1802e 0x13c3aa80a10e96 0x1d642c280370ec2) (w 0xde00b875100aa 0x13e05f8d410801 0x15600b8ce10ea1 0x154c19881451261)) (q (w 0x1d82034c0bf0aa2 0x2e00580550466 0xdaa02ac6d706bd 0x25623489a7078a) (w 0x10a050c47303c9 0x85432f40439466 0x2d633786290147 0x160405a82d30141))))))))) (q (q (q (q (q (q (q (q (w 0x140400b87590ebe 0xccc1f683788143 0x11cc00c845a816b 0x1844280875f002e) (w 0x1d643af85810996 0x132c050866b0146 0x286062819e8033 0x21a4252829d0242)) (q (w 0x1d4401b80190e96 0x16dc0058043002e 0x226c30581808033 0x35fc6dd40a3818a) (w 0xa43a580b90246 0xdc26580190eaa 0x189200cc0170ea2 0xdfc1c083cb0666))) (q (q (w 0xff434a893b08ea 0x1ac03d83e707f2 0x132c3a6875b0122 0x1d7c2c0843d006e) (w 0x1d4400587590086 0x1ae2808019002e 0xccc1f680ed0d8d 0xd640e2852f15e6)) (q (w 0x128c320808b11fa 0x18ac2c084cf09aa 0x1ec035875480f7 0x10c3af80190ec2) (w 0x5c3a8874d0eb6 0x2c3ac80370a6a 0x29fc0eb88088017 0x7cc25282f48033)))) (q (q (q (w 0x2ca021c0170ea2 0x1d343ad84df08da 0x122a035c761022e 0xdc3b0806b07da) (w 0x2c08b874b087a 0x1d8c42380170ea2 0x2c6d240378016 0x1ac245876080d7)) (q (w 0x5c3a8803707d2 0xde00581170e96 0x1d8c01b808f0ea9 0x2624272400b8016) (w 0x1ae00b8751006f 0x252005c00b0ea6 0xd2203dc15d0736 0x16443a984e51316))) (q (q (w 0x22e00b87510b32 0x124c00b80990ea1 0x2e54406408f8016 0x1d6c6b98b0f0eb2) (w 0xccc11e85ad0a6a 0x109c30384050662 0x193c15e82a91336 0x23c3a581170c56)) (q (w 0x14d43a6875b1246 0x22c3af800b0926 0x1d4405c80170ea2 0xec297408b802e) (w 0x2e409180f101ee 0x1d2c00b87510eb6 0x12dc34a83c30052 0x124c0458761097e))))) (q (q (q (q (w 0x173450f408b8016 0x101419983d4811f 0x109c048c025029a 0x25605f84010846) (w 0x367c0a686a11b59 0x19043018daf0a3a 0xd8c06382af0a6a 0x2643028c2e8133)) (q (w 0x130a04cc2af0c82 0x5c045800b0c86 0x16dc0d282e8818f 0x4a428983e713c2) (w 0x22c3aa800b0926 0x1d2c06387610c6a 0x67a06dc663022e 0x5c3a880c5055a))) (q (q (w 0x36c33181170e96 0x24206dc00b0926 0x6f446e84270bc2 0x1d6c0628687033e) (w 0x2c24985350e9a 0x5c3a8808b0eaa 0x1d4a048c0db0ec6 0x5c3a884e508fe)) (q (w 0x1f5c48985ee81db 0x1d6c076874b0252 0x3ec092810881db 0x31c076819b0386) (w 0x1b6420386030122 0x109c19986c30d2e 0x17843ad893f080a 0x22c3aa800b0926)))) (q (q (q (w 0x36c3b180170ea2 0x49408540ed8e9a 0x3132079c19b01f6 0x3cc23f874b0fae) (w 0x1b0c36c869701da 0x109c20384050666 0x1d4c3a6875b127e 0x178404880c709ca)) (q (w 0x22c3aa800b0926 0x5c3a880db0ec6 0x2e00b87510172 0x1d4409780431299) (w 0xe941674043802e 0x36c4494408b884e 0x24625182af1b3e 0x313418481d90b4d))) (q (q (w 0x1b0402a40c7825e 0x8411d8b5880ab 0x213c5268427071e 0x17844ac85af0b62) (w 0x128c3af88fd114a 0x1d343ad87610046 0x1d4400587570816 0xfc33f4023802e)) (q (w 0x2ba405a86990702 0x842038a8d0296 0xfe0e288548043 0x178421380211191) (w 0x152010ca4d119e 0x180425083cd00ea 0x293416e853f1522 0x25642bf801a80ab)))))) (q (q (q (q (q (w 0x109a00dc00b0eae 0xa43b040758c92 0x1d4400587571772 0x2e401940b5802e) (w 0x2d43a580338f56 0x1d5c3a6840b0036 0x2d600b87510016 0x10e05a80430ea9)) (q (w 0x23fc0e080c50041 0x8c02a8643109e 0x1d2c08b840b0036 0x2d43aa84a50086) (w 0x5c3a8874d0eb6 0x2e035800b0eae 0x1f6200bc4ef07e9 0x2e43a3401b9042))) (q (q (w 0xf402283dc8043 0xf62de85fa8047 0xf242e584d9079d 0x11627b800a8087) (w 0x82a02ac4a31245 0x3254005406b8956 0x1d4c0cf84fe816b 0x3bc249829d0172)) (q (w 0x2bfa062c4bd0f7a 0x16542c98dbf1726 0x2e1431b86390ea6 0x16543a940c5818a) (w 0x3144f0886901de 0x36e18187dc818b 0x2a076c1970015 0x55c00540ef8432)))) (q (q (q (w 0x1b1c26f850e81e7 0x3ee2cb800a81f3 0x152a084c1930015 0x30d4663411189fa) (w 0x18ec505898d155e 0x4562e982ed0cee 0x45408bc58d0015 0x331c5fe82f0822b)) (q (w 0xd842e984f3037e 0x183c2e989570b1a 0x1acc22641199452 0x4643e787a90996) (w 0x5c443f8825069e 0x46600585d30b1a 0xf9209ec4fb0acd 0x3143e8413f87a2))) (q (q (w 0x7643b4414b8b06 0xc2401d83050456 0x2dc15680f701e2 0x12041df8afe82af) (w 0x5a6138899c82c7 0x57e2d7815f0a75 0x340bac32b0331 0x37440b141798856)) (q (w 0xbc4421839710ba 0x6062c9885282ff 0xa4a0c9c1371849 0x2cb400541978166) (w 0x143c26581788337 0xca406684390926 0xe4c1cf8399065a 0x14e40054179824a))))) (q (q (q (q (w 0x1c0c014870b02f2 0xdba0bcc6f3006a 0xca439287030772 0xe641cf81790f02) (w 0x33a0d4c6f30726 0x12ec43c87030072 0x6a406681210536 0xe6419481790f02)) (q (w 0xe63798393073e 0x33c51985910399 0xd43c0846b192a 0x1bcc1c98399073e) (w 0x33c64a808c819f 0xe4c37980350f02 0x23ba046c399073e 0xcac23140cf81f6))) (q (q (w 0x2046c04179865a 0xe3c35083ff0a5a 0x144424c83e906ee 0x381c0bc84cb0a1e) (w 0x2f3c07b80d100c2 0x2c28c86e90b06 0xe6418f832f0dc6 0x1ecc0978393073e)) (q (w 0x1bbc655870b019e 0x1c0c37983290072 0x161c37a4081811a 0x34407a81c7166a) (w 0xfb428784cb02f2 0x4bc18f86e30a26 0xe43778cab0e16 0x124c04687030156)))) (q (q (q (w 0x1bcc04080a90872 0x2a040c329065a 0x33e194832f0302 0x3c401d82ad018d) (w 0x1b8c06786e901ee 0x32ac385812f063e 0xe4377808d0e06 0xca43798081016e)) (q (w 0xe7c071804c8073 0xe41cc83930de6 0x134196832b08be 0xe641c986f3073e) (w 0x1874280803908e6 0xab409183648103 0x139418f80bf011b 0x20438580290dde))) (q (q (w 0x20637980390dda 0xe7c04080b50f01 0x2a040c3990726 0x139411240c78a1a) (w 0x5e627281ec819f 0x10520c0c4e90305 0x38c06c41838c7e 0x7e217801e81b3)) (q (w 0x5a09ec4eb0279 0x89c1904017826a 0x6ae2ce8b0e8353 0x620ddc59d15e5) (w 0x15f46db401983b6 0x6fe3158a6e837b 0x72021c35b0085 0x14b420d401d817a))))))) (q (q (q (q (q (q (w 0x70e107800a817b 0x2a0a7c14f0015 0x164c00541c583fe 0x73e2c4800a839b) (w 0x2a0ebc2770015 0x9cc00541db84fa 0x79610d800a83c3 0x2a0f3c2030015)) (q (w 0x554005406580ca 0x7b6137800a82ab 0x2a0c3c1870015 0x5c4005416b82d6) (w 0x54e0a9800a82e3 0x2a0acc1590015 0x5bc005418b8316 0x63e0c7800a82df))) (q (q (w 0x2a0c6c18d0015 0x6440054195832a 0x64605c82fe8017 0x132075c59f01d5) (w 0xe41cc839f02ea 0x136379832d0726 0x132c06c81ed15c9 0x186c3768027009a)) (q (w 0x15bc37a82270072 0x1bcc040832d065e 0x132c3d6813c804f 0xe4c196832b0332) (w 0x3cc2aa4039804e 0x2066708026809b 0x65209ec1710ae9 0x734026417581de)))) (q (q (q (w 0xc6403a8ae2809b 0x34820f8c0bf066e 0x2fc027853d00ea 0x5c40f08268809f) (w 0xe0c013407585ca 0xaec24985c683e7 0xca4066843b016e 0x1bb40f9870b08ca)) (q (w 0x1bd2040c0270102 0x9c15d88a509e2 0xca4066843b0926 0x229442586f483f3) (w 0x10ec1d982bb0926 0xca401381f9019a 0x2dc249836283f3 0xca401380cd0876))) (q (q (w 0x6aa0fcc1f90dde 0x21d437a81bf03de 0x7041d780150442 0x5846c9823f0486) (w 0x1b8c18f82af06c6 0x560408703004e 0x70607781e10635 0x7ee09b81ef85ca)) (q (w 0x5605b80150dde 0x2dc1b181ef0ddd 0x7e400a84930a36 0x7cc3854015804e) (w 0x129c1d44015802a 0x1a3435d841903fa 0x2ec05681070d0a 0x4bc15781970b4e))))) (q (q (q (q (w 0x1ba2056c21703b2 0x2fc0eb89911a5a 0x20438180150dda 0xb42b5870a832f) (w 0x5437680810e06 0x540cb87b2802b 0x5407d8348802b 0x2cc03340818f66)) (q (w 0x202059c513078e 0x45c12441978b06 0x1024672870683af 0x324c1aa81c9037a) (w 0xe3c2d2882a837b 0x149c51d81f387e2 0x7b41bf8b6d037a 0xd545b181470292))) (q (q (w 0x14b400a86e3063e 0x9c0cb81d70e12 0x1ba404080390e06 0xca41978015009a) (w 0x1c641fe8c04802b 0x9e23787cd0f7e 0x1360b881170015 0x2684216408183ca)) (q (w 0x54c0054197944e 0x75e6e2800b8386 0x10b40cb80530096 0x75a029c16f144e) (w 0x1cf401c41d781c6 0x2e6a015c02b0316 0xac6e2818b8b76 0xf7c4b181d701c6)))) (q (q (q (w 0x10b40cb85310ae6 0x7840ba402b944e 0xab4161815682eb 0x14c0154157816e) (w 0x55a029c1710057 0x1ed440381978246 0x7e60e685f883af 0x6c20ffc26d0629)) (q (w 0x1102101c1c303ce 0x7342ff420588d2 0x82e1fc85b901de 0x7a106c6d500e1) (w 0x7e21e8083006a 0x99c169861705d5 0x5c418680d104d2 0x8465a78cc6841f))) (q (q (w 0xda2109cb8f1741 0x5660e7853102b2 0x11da0e7c40f0425 0x45c0ca421381e6) (w 0xa9c170419582e2 0x98c089818e842b 0x23e16b808e8433 0x21045a5880d0ccd)) (q (w 0x18ac29689b90cde 0x4ae269812a8437 0x842110c5810fc1 0x8461ca810109e6) (w 0x118a112c3d7062d 0x784132422b9bf6 0x2dc173823f043e 0x6a2119c0e3053a)))))) (q (q (q (q (q (w 0x6a613d809d02d6 0x3bc18a42338466 0x8cc11ac1e105ce 0xba41da81a48467) (w 0x18d42de87330cb2 0x84628a8210834b 0x8443df8db30fbd 0x28c3c387e909c6)) (q (w 0x138c10887bf0f0e 0x176c1c540a38fd2 0x14540d282e914c6 0x2843c14211907a) (w 0xa7424984b90143 0x1984108883d108e 0x298c5a780a08473 0x211c14e84930472))) (q (q (w 0x1984108883d0a2a 0x8461b582a08143 0xc6458a86531755 0x34463142398a5a) (w 0x1caa11dcbd7016e 0x894115423d8516 0x8ae08b8afc844b 0x3400880130071)) (q (w 0x2cf201cc4bf096e 0x80c2a8892f1726 0x21a45c282910c1e 0x2e22124c1cd0b6e) (w 0x175c11581e70a56 0xa43c541e7822e 0x95e01487828457 0x1014329803f1575)))) (q (q (q (w 0x14b45718319084e 0x11143c488e31366 0x16043bf8643017e 0xadc4a08094807f) (w 0x17fa04ac0b9033e 0x67e0e685bb0386 0xcd401183591409 0x1e242968aa10ca6)) (q (w 0x8e2c0878d11c6 0x51c1bf810f0379 0x16041aa814916c6 0x3400a410f8a5a) (w 0xfcc006c0130022 0x3bc557898d0023 0x4e2e98489022e 0x6f61fc85c10bf5))) (q (q (w 0xdc424189cb0019 0x16aa09bc465026e 0x6a41e941398272 0x1240c6426d81de) (w 0x62e0a9818a84df 0xb02138c1530aa5 0x5541284273829e 0xf7c1ce821084ef)) (q (w 0x11744ab84610c32 0x14da108c4fd05f2 0x3960f6816f01ca 0x9ce0f682b304e5) (w 0x128c04880990fa1 0x155c3c1409180da 0x24604887bc8133 0x184460e8b8108b5))))) (q (q (q (q (w 0x8e213dc6790cf6 0xd440bf427d949a 0x53434d86f882ff 0xa460e688fa8503) (w 0xac213ec33704f9 0x3cc1b382590662 0x6940064293839a 0x5fa0d2c515014e)) (q (w 0x13b20bfc3a703da 0x4bc14886c704fa 0x313c0d287d30f36 0x1b430e84730c86) (w 0x13f43a0821084fb 0x9fa108c61d01c6 0x187423982110122 0x10da048c27d00da))) (q (q (w 0x56c16d421183da 0x25443e8415b839a 0x2cc07c829d008a 0x2cec24584a3078e) (w 0x9fc3ea879b025e 0x1b413e80910422 0x132c51040918cc6 0xed40cf83530112)) (q (w 0x211c3308515001a 0x226053809b0af6 0x139404485810fa5 0x26c2bd843f085a) (w 0x76414381aa8113 0xc2408581b90762 0x2a402a810d060a 0x48c0228213053a)))) (q (q (q (w 0x128c04d858303da 0x2240d280b3885a 0x10ba07cc61d08e6 0x22407c80b30b02) (w 0x22630e84730122 0x1e5c255809f005d 0x7242f98bbc805f 0xa3c0b9852d158e)) (q (w 0x16041aa86630522 0x1f140ab81a48123 0x1f2a04fc12f0f2e 0x1874239809f005e) (w 0x2dc2017c089025e 0x1b4416880670a06 0xe3c36e80eb0462 0x6144178bbf0392))) (q (q (w 0x324c048828f0f96 0x4bc01787bd06aa 0x1f143cb87c30b02 0x29a017c6630112) (w 0x8e41d18a6308e6 0x2844718789149a 0x1dfc30e86430a2a 0x1e0c3c585810132)) (q (w 0x10942134067805e 0x128c05f840100aa 0x114340829280ab 0x73402a84a303da) (w 0x19c3c984a30046 0xbe01787830f16 0x7c43ef81cd00f9 0x1f3a02ac7870146)))))))) (q (q (q (q (q (q (w 0x1efc2c0806d0422 0xbc3df87e100aa 0x1745528cee805f 0x88c0a686990cfe) (w 0x2b8c11f82430c12 0x6cc5e382bf017e 0x328c3ff40558756 0x2bb401c405580aa)) (q (w 0x15602a802e80cf 0x26c21680670491 0x13b202ac055005e 0x15413f80c515c6) (w 0x156156802f005a 0x191c033c2810ac5 0x2fc57188df0486 0x58203ec2af057e))) (q (q (w 0xabc05f807d099a 0x1f6108805580aa 0x70c2dd803102b5 0x19242434089829e) (w 0xa7402287d10632 0x5fc13f81a103da 0x15403e8459005a 0x38c1444055805e)) (q (w 0xbc03ec4e905f2 0x2660ef8cc48123 0x364c30780b70b15 0x13c4686883705e6) (w 0x43c3e081cd004e 0x2443de8ca30f96 0x187402a87970f86 0x9e01785010cc6)))) (q (q (q (w 0x14542c38039007d 0x1563c1861d06ae 0x12c414e80890045 0x1e4c67082db0342) (w 0x1e0c1ab878b00aa 0x8e30e802f004e 0x11cc17684fd04f5 0x9e03e80230c3a)) (q (w 0x1b405f89490441 0x9c01182fd0606 0x8d414e823a805f 0xbc3df82e503c2) (w 0x82c224402f8046 0xb9c1e087c117ca 0x1e5c12b87cb021e 0xbc2c78459005a))) (q (q (w 0x9c01182fd0cc6 0x16a2011c02304da 0xad40d0402780ce 0x128c4938140805f) (w 0x984089818c80ab 0x1f614a884680cf 0x22601181711ad5 0x174c0b888250505)) (q (w 0x27e0118091822e 0xfdc0b189550311 0x1c6c0f285fd0bee 0xcdc2c181e70262) (w 0x22e403e84cb0fa2 0x139413f87cf0e72 0x310401181170ba6 0x1b4044879c80fb))))) (q (q (q (q (w 0x1f604f807d0f9e 0x1f43c3856b0f09 0x70c0de407d813e 0x183c33a84130302) (w 0x45c2e981710ae6 0x1f6011807d005a 0x174c1c583610019 0x18a426589ea8113)) (q (w 0x9fc251864b0a16 0x376c1f385ad0112 0x45455785f7131a 0x8c07785d3022e) (w 0x8c03e801300fa 0x7b40b88d848027 0x8c009807d844e 0x2c2406a8c128027))) (q (q (w 0xc140da82d3015a 0x4bc3e588f1055e 0x15cc04187c1069e 0x5c43c18d6b15c2) (w 0x1efc3cb87c502da 0x1ef401181170ba6 0x8c69a8013013e 0x306a009c02300fa)) (q (w 0x18c23d402381c2 0x40425c800c8113 0x5da04fcb4f0a2a 0x15141b540a1856a) (w 0x4a405040a380ee 0x7dc02c818c8143 0x4740078102814f 0x3e03b836d06d6)))) (q (q (q (w 0x88404f83830859 0x16ec13840ad8026 0x14b43fa81cd1b36 0x27c3ff83850a56) (w 0x38c0cc834f05f2 0xe0c059c013081e 0x68c2968026818b 0x2ec0da8299070a)) (q (w 0xabc0c2830506ca 0x3143f082330f0e 0x1408d811f0166 0x66422e834f00ee) (w 0x198c30e82f901c6 0x10f40588013081e 0x24605680278122 0x2c2416982170231))) (q (q (w 0x35ac2b9802b064a 0x2442e9811102e2 0x4c04f80270af6 0xb1c24a8462804f) (w 0x32c13b4091881e 0x39404880dd002a 0x4c013822703da 0x1e4a013c01303c6)) (q (w 0x3c0cc409183ae 0x212c31d8b11034e 0x19ec2ec8ac904f6 0x2474566400f85ce) (w 0x9e27e8026813f 0x1032056c4a50f99 0x15dc34d81c70186 0x17400e84d5166a)))))) (q (q (q (q (w 0xfa41bb8072803b 0x2c400e40738a22 0x1b1c5e3843d06ca 0x1ca00ec0bf01ee) (w 0x14ba00ec01d15a2 0x7440580ad1646 0x3dc030805d0d8e 0x274a00ec027016e)) (q (w 0xa2c3c1871903c2 0x23dc3e580b7011a 0x10f400e87cd0f2e 0x5ac50a401d804e) (w 0x76092801c80e7 0x36e2056c1450819 0x1fcc1988145039a 0x2fc5718a3d0486))) (q (q (w 0x4045a782288167 0x31649587268187 0x9940b581871981 0x25c418282d31b3a) (w 0x1972070c22f0a66 0x7e4307807f092e 0x15a052c1cd014a 0x38202bc06502de)) (q (w 0x19615682fd014a 0x1940b88c77157d 0x1bc02b8015045e 0x3142de83fb03ca) (w 0x13d427d845108a6 0x30c09484cb14be 0x5ac1354057855a 0x6cc41d82970362)))) (q (q (q (w 0xc1416987d7023a 0x38c09482ad0a66 0x1ec41e186d90736 0x4ec64140659006) (w 0x7e2052c1e50386 0x19cc1ef80650b6e 0x1960cc807706d6 0x21c169813b0145)) (q (w 0x225c1a683bd060a 0x4a4156850105fa 0xaac32f408780ee 0x27c00586370306) (w 0x2b3404381cd0b6e 0x1484011816f0096 0x1dc05280650012 0xbf40cc80e30a02))) (w 0x260618811081e 0xb4c00a822f157d 0x31418283fb00de 0x47))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,16644776003),(3,3173137230899041058820),(4,23112760245796188298174226048157509870228439834677),(5,1044961019242528904),(6,14631420108),(7,1148539965200285889),(8,123709689569484),(9,17114497145),(10,9798992004),(11,123709823770769),(12,572014334193311791),(13,9150548896857805537302),(14,968390476238168117),(15,1139477233024032821),(16,5704392712),(17,185597191504254009828648835096503023891674747797733408),(19,17114521721),(20,16980385985),(21,9298203939530951565417),(22,123703179010133),(23,8389304385),(24,71334445664062866655125668),(25,3837377677627759280193),(26,139102516093015),(27,712789),(28,1139534415615680718),(30,1139541561568764080),(31,626464157882575940193498955829),(33,572025879065714767),(34,15369470004),(36,104465953792135),(38,127005405511816),(39,563009883583717429),(40,140200685658164),(41,9298203975265079468137),(42,563003285440004116),(43,344406965915381158240761965979036444794933),(45,139649050722388),(51,7047507517652698587272),(52,8707908163813706997813),(53,138552692973661),(54,66527433515093),(56,97926828761958441661038596),(57,139101174472871),(58,15503728790),(60,1148557009845133432),(61,136904298946775),(62,17114652724),(63,1144045712428351662),(64,127004600049800),(65,139103723774005),(68,2435190919403122343945),(69,32039928803547739469381652),(70,387345856200089620),(71,572025879065534511),(72,138551351017525),(74,3911124121526622240821),(76,4095654597812812046342),(77,126459139006569),(78,106115557081140),(80,68725986836545),(83,828753601907531785),(86,11073396755),(87,2089179),(88,876630),(89,9335169459981023412277),(90,249),(94,544992186538917895),(96,57181383073797),(99,2040001),(100,117107988783156),(101,117107988668468),(102,81923415244853),(103,68177841807427),(107,118210453504178),(108,10134519894),(109,117656200593472),(114,14429511732),(115,144295842370696156140246871918623695454214),(117,2555858464184223903071265800699922),(118,1044936280432214152),(119,1581233),(121,15369281588),(125,2040041),(126,9298023808193461969043),(127,314468810091798102448164454409),(130,314474552821518694062750154812),(131,1769950940997263366),(132,1044936279761125512),(135,38085775548871432930517058),(137,12819341489),(139,1908967),(144,139101174472756),(147,8389402641),(149,572013784035155975),(155,123709488275649),(156,1013416031379914897),(158,127558852821190),(159,4095636603756207259692),(161,1044962122311327879),(163,57181383213061),(164,3837386691975114670089),(165,9335065928869056684118),(166,1315106069726666756),(167,11611185204),(168,59927746158624),(169,15369347237),(170,11074052148),(172,127008962683013),(174,2040039),(175,4612235524109293625421),(178,1044962121573064870),(180,136904298897460),(181,1433767),(182,140203303690433),(183,1368199),(184,1892519),(186,127556302192776),(188,68177841971287),(189,1139534415682797773),(190,123709421002838),(197,15504023725),(199,1044936280432230564),(200,58280895062101),(201,1148541614803255489),(202,127005942481032),(203,58278545989685),(205,1044962115666583639),(206,136349576364152),(208,8389304380),(212,12953559092),(213,4021840609816753848364),(214,55615199933282456183676980),(215,66527634972742),(216,12483674284),(219,9298122889581065871412),(221,32946918338680239438708780),(223,572025876515356719),(224,12953567392),(225,1450157),(226,12953460911),(229,1148519071996018854),(230,1908965),(231,8486475169637701173382),(232,1139547059529613432),(237,16711688377),(238,468430990793498671),(240,1581241),(241,15101255893),(242,1450129),(244,101166815035444),(245,9298118361792853803060),(246,1515572),(247,1581216),(249,2150173129678660897583627032346628),(250,12013690932),(253,1843393),(255,869299194305052724),(256,9408965495159814340742),(257,1523889),(258,1121520017039089871),(259,69219305198682468769243342),(260,1139536064413335652),(262,123314270973865654329868292),(263,1040432677515935831),(265,125906430623796),(266,68723436593172),(268,8560140531697821466788),(269,172884213733463819398723349341585698930732),(274,71334556403085101264928918),(275,1466420),(277,1139537164662259776),(281,17114521793),(283,468429893160804397),(286,139647641436213),(290,123708011642932),(291,846777896962129972),(292,1139536614907412692),(293,8449568153646620778548),(294,38388006918186353922916405),(295,32038969482772916761436166),(296,828760198978109492),(297,846777896961998900),(298,104465953898548),(299,1139534415010627648),(300,846777896022474804),(301,106115221471367),(302,9335088446322269692009),(303,69823509822540955417124928),(311,7010591507109230444679),(313,16979959860),(314,55531981676597),(316,9408969986663806828596),(319,138552828133500),(322,1013430876934693072),(325,434193),(326,8486529200182671515712),(330,1139537714687484116),(337,5838733331),(352,103366442385460),(355,101165137297460),(356,7010591501604557856788),(357,828760199582089268),(358,76169411045734638318420020),(360,495453140528382039),(364,3910998008641085620268),(367,12953575596),(372,139100905914420),(375,1564844),(376,17114325164),(381,9335016377178527531072),(384,14462715784781162397702),(391,1139534415481471191),(392,9408771827179080302737),(393,7121298997547969544253),(398,1013416031379914917),(402,1026926276277772352),(413,778601282009826237391265603347612465114491582186443358252),(414,123155436830816),(415,572025879132741702),(416,68725986730004),(419,69827377741871),(430,67103316034376716024807432),(434,3173137251242355195924),(449,8389402677),(451,9150598491986426708088),(454,17593729712135),(456,139101174267956),(462,109414159106183),(464,495453140528291878),(470,106115489890356),(475,139102986444973),(493,846777896961876020),(496,1026939476591665204),(504,262472305868950137102397882384),(518,3557064723),(520,117112150016204),(527,125356741525556),(528,1148524020200898612),(532,572010485164728352),(534,1135033558257049705),(535,1139537163924217958),(539,140202162454580),(544,1013430876934693071),(549,959351393092788276),(551,11140603957),(572,68726725271643),(575,14429986868),(578,16913473660),(579,55615199933282455848132660),(582,1139534415213011077),(583,963875881762865213),(589,9335183005970116821044),(599,1134975282261442644),(602,563000536660877332),(612,6510329873),(614,490925348289355796),(622,572025875709927444),(625,1139533865389334624),(630,1139536064412590180),(656,10000326709),(659,6788973833459308699735),(660,76472675522813320703950901),(665,15436906723),(667,101166211055668),(669,544994935452770372),(672,572025878663061551),(673,9335092958719735668914),(679,83023128199221),(688,959370087072161844),(692,2576175538225075417860921794994220),(693,53332153114677),(700,7121271972646771007575),(717,8389042212),(722,1842020080779714564),(739,563000534983155732),(744,1648386740299874350),(750,4362510358),(755,1139533859148005463),(760,139103724937380),(791,292763115857379348),(810,8486529217774857560160),(831,1751936540138848260),(837,1823994134176776196),(840,1148519071995133975),(845,3252517),(853,3350823),(854,1769972931565568044),(856,1783483730447679532),(858,1819512527466643500),(860,69827377766487),(862,495453140528414807),(873,3318085),(880,3318111),(926,118209849376915),(929,572025879535558743),(948,2150098844208105591415719610859524),(960,1117012568181407864),(989,3837386693622905561120),(995,124807321944230),(1003,14905541226988472623148),(1030,468430992672546863),(1036,69827377741886),(1040,56631157776406),(1042,1071984270166614182),(1046,1139548159779446972),(1049,1117016417612955768),(1056,495453140528439366),(1058,1116981226327769152),(1072,8560329672983143260247),(1077,139104060145843),(1078,262470492037476332793191841836),(1082,140202833838225),(1083,468429890140667909),(1090,76471494534826903252738116),(1099,125358352932996),(1106,69827377725500),(1107,137997098647612),(1112,572010484829143110),(1124,55531511914578),(1129,137454121795771),(1135,563000536660975669),(1137,1026926273861558336),(1145,1135032458745126981),(1146,4362510344),(1147,69827377766453),(1184,6778749013),(1193,10773348928149528936452),(1198,9999482902),(1208,137454121820307),(1210,127006479278144),(1217,8389140528),(1223,4058752127208035762198),(1227,139101174431904),(1228,936844940499099784),(1236,468429892288282644),(1244,314470321470415540720478142508),(1257,139101174431889),(1259,127005942497455),(1265,56630687973398),(1280,101167016493119),(1282,544992186539229222),(1291,12095970222088),(1295,69827377872958),(1297,1135033556780195901),(1299,1135032458745421929),(1309,69825901322327),(1314,4685972948162437439538),(1319,69825498669088),(1327,1117015317564457080),(1328,222655533981702),(1338,16912310332),(1342,1117010915222388856),(1346,8707800048278948495422),(1350,37480722203628425615786028),(1369,119688342092277903646015520),(1375,118210252128422),(1378,69825297129531),(1386,572025876515348512),(1387,108312969494662),(1392,1148545463832068262),(1396,468429892288651341),(1406,127558852821167),(1408,869298094524989615),(1428,108308875231240),(1433,122408425186410819356295234),(1442,70126220933327874010955926),(1454,8389304402),(1458,130307430326404),(1461,3837386691975785865248),(1471,563017030878896181),(1495,563017030409134125),(1496,1139534415213011092),(1500,8389435477),(1507,5704802357),(1510,990910679573217413),(1513,69827377668161),(1515,6509994006),(1521,5839020054),(1527,14227628085),(1528,2147647505),(1530,544996034964398118),(1532,8389042226),(1538,1148541614534819985),(1542,1040453574143393927),(1560,6979870728),(1567,562985691106394148),(1590,6510329941),(1593,4362256404),(1595,105007723020320),(1599,144297005587169337887797071298041693143044),(1602,1126026365982359730),(1606,136902083084340),(1609,6912925715),(1617,17114833121),(1621,1139534415213011140),(1624,1040455223477985427),(1625,2576128491667288936085707345477676),(1626,544991085618315332),(1634,3910970977696532979718),(1637,122060287959187),(1640,47833252274185),(1648,8389304373),(1653,1071983720276967590),(1660,53330676531248),(1665,12818817089),(1672,10847153946333888954391),(1673,69827377856572),(1674,47834460241940),(1678,6509723656),(1680,46733808074805),(1681,56631157776435),(1687,10133970964),(1690,17114652897),(1693,136349106503689),(1699,105561505751093),(1702,138548599619708),(1705,887255859863134228),(1708,869295895099048086),(1721,129757876101316),(1722,139102986444974),(1724,104465954029703),(1726,68726724984883),(1727,123709958094993),(1734,88255274473445787856699396),(1737,4362240017),(1762,1044962118687047830),(1767,9371981942711529709673),(1776,10804961288),(1780,106115489988768),(1786,1139548710005170348),(1792,17114456257),(1795,6510190624)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720959 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x5c418282d30a51 0xab402b80e30012 0x8a004c2fd0252 0x132c52f81710b7a) (w 0x14840668ccb039e 0x245e6843514fa 0x1f242078129055a 0x124c25284a90932)) (q (w 0x3ec3104009816a 0x153c29081ce8047 0x15e255880e8097 0x1562004c0b50012) (w 0x70c2dd81530062 0x6c411682648063 0x16dc034406585de 0x8a034c5310b0a))) (q (q (w 0xfe4142406f88d2 0x1de102807b001a 0x1f9c25881e30f91 0x3203dc0b50012) (w 0x21e0bd830f0882 0x13ac043807b101d 0x124c05a80090fce 0x12c4059880e80f7)) (q (w 0xab403d84650f92 0x2605a80090fce 0x1e0a03dc12d17e1 0x240638787094a) (w 0x2c02011c02308ce 0xb2204fc1c503c2 0xb7c04f816b053a 0x35d41db80b703c2)))) (q (q (q (w 0x2401187910926 0x30340ac8014813f 0x27c02b40a3881e 0x81a011c0230fce) (w 0x1f2202bc4e109ce 0xa440784b1026e 0x2600487910046 0x8c004846900ed)) (q (w 0x1cc18a40098926 0x38c172802384d2 0x784011407383c2 0x1ce07780728047) (w 0x23dc40884fd001d 0x203c0f080d70c32 0x42a007c7e700e6 0x2421e80070126))) (q (q (w 0x3dc01d80610f62 0x2dc156812f18e6 0x3e3f3800f0f22 0x1e4203bc341101d) (w 0x12d2049c00f026e 0x1e44014880f0012 0x24c3e480bf001e 0x27e46f87c88127)) (q (w 0x119425e8057010d 0x15c05987c880af 0x78c0074087801e 0x21c407809f001f) (w 0x21e04982ad0012 0x1fcc4a0800f0f91 0x2605a8009010e 0x3e3938d3b142d))))) (q (q (q (q (w 0x135c40c834705b1 0x14c40b88cea810f 0xa45eb87e68127 0x134c00d409f8f22) (w 0x6e00487d90ffa 0x4e2007c0b7001d 0x1f9c007821d03c2 0x3e40887910036)) (q (w 0x113426588a70cf1 0x1f641aa84ab0576 0x64a00dc2ed0012 0x296700838707f2) (w 0x1e04052801b0fcd 0x203c0078e01015e 0x3e3c887fd013e 0x5c408b87c70279))) (q (q (w 0x1e44226834f03c2 0x243ec881109a6 0x6e3c8800f05ca 0x1e4400d811702d9) (w 0x21140f7400f801e 0x3452007c791001e 0x1f2400487d9017e 0x3bc011400f801e)) (q (w 0x27e10f8bf88037 0x49421488110d22 0x78400d880f0956 0x1e4400782e501a2) (w 0x702007c0090fb2 0x1e44172800f108a 0x7840b8818e801f 0x134c07f80f68037)))) (q (q (q (w 0x177406980b7025e 0x29403c8810814b 0x3c40187b103a2 0x2dc03b80090fb2) (w 0x183c10040778fce 0x2b842b98825073a 0x20ca03cc17105f2 0x35fc4cc807f007a)) (q (w 0x4d41fe801703ca 0xa2c07b872700b2 0x3c09180b71946 0x20c03b81d1097a) (w 0x5e00487d9101e 0x1f5a01ec8f5001d 0xa8c182868b0c5e 0x200c3d88123016e))) (q (q (w 0xf4030805d055e 0x5c00780090fb2 0xc441c3846e802f 0x4d443a8c0505f2) (w 0x48c05b80f101a2 0x34ec1fe800f0012 0x1dc00b8811007a 0x3e0b88dc48013)) (q (w 0x96a00bc05f0d15 0x2201ec01502de 0x16941064009816a 0x1de0ef856480bf) (w 0x1d203fc2ef04c9 0x132c1ae407581c6 0x10bc3ff40838992 0x2be0148784814b)))))) (q (q (q (q (q (w 0x3dc02e80610ed1 0x30e12b87ca8167 0x30a057c0af0fb5 0x30c2062c0af1762) (w 0xa2c39040c799a2 0x3866be823e819b 0x14fa02fc0e900bd 0x287a027c275009e)) (q (w 0x3a616c8819027e 0x26e443681dd143d 0x10c51d833f09ba 0x2410a83550b02) (w 0x20a07dc0b701f3 0x1e14207812d07de 0x1f4a041c0630f0e 0x3fe00487e1003a))) (q (q (w 0x243df801d0f79 0x109c13a88848203 0x40e06188e30f12 0x42e40080270fa5) (w 0x4c3f5801d0fb9 0x65c3c5410d8012 0x1e9c3ff80730223 0x1c0568080822b)) (q (w 0x30407b803b00b2 0x4943c480b717ae 0x38c389800f0316 0x1d408b87870106) (w 0x1dfa01dc115032e 0x1d40b8803b089e 0x2343c3403b822a 0x40400e8075017e)))) (q (q (q (w 0x2401d8bef01fe 0x265c02c8de08077 0x1f6c3c281e102ea 0x5c408b879b032e) (w 0xee004803b014a 0xa405b808d0f15 0x40a040c7a70ffe 0x238c05f8d21053a)) (q (w 0xe4124844f0186 0x45c0b8816500ea 0x20403a81e30122 0x113c05740838076) (w 0xec04081710106 0x974088403b8162 0x2063d3800901fe 0x1e9c04081970455))) (q (q (w 0x35ca040c009085a 0x17c4117814315ae 0xc942a185310b6e 0x594227857b04be) (w 0x15ec0b880750056 0xae01d80810012 0x17540d8841111a5 0xd0c0498afd1bea)) (q (w 0x14c42db818b1ae6 0x15ec01587db0fa2 0xec04080090b06 0x1fa403487de8057) (w 0x1f6c03487d08107 0xac0808083003a 0xec04080090b06 0x17fc31c8202803b))))) (q (q (q (q (w 0x15c5b288970cb2 0x52c65584bd091a 0x32c4051402b8af6 0x1f6c513846509d6) (w 0x922015c0090056 0x113c1924057852a 0x52c02b817100ea 0x7401580530012)) (q (w 0xec2bd80090102 0x204c01387da803b 0x76058801c8057 0x2421e819b0149) (w 0x4e414587288077 0x244029c0ef03c2 0x45c00f803b0fd2 0x2400e843d014a))) (q (q (w 0x15e2e980788077 0x10f405281171026 0x7400f803b0012 0xf9c65a401d8012) (w 0x6ac2ff853d069e 0x6cc0e18c3f027a 0x2afc007821f0c2e 0xb4c2d683af01c6)) (q (w 0xb5c16a8b7f114a 0x1d43c382af049a 0x1f843e7811702e2 0x7431588f70f3e) (w 0x5f43c2401f8012 0x1d409c80cc8077 0x1562034c0ef03c2 0x54c2dd80591652)))) (q (q (q (w 0x238c027400b8016 0x1562005c00b0f12 0x54c2dd829d1aa6 0xd3c00583250062) (w 0x24071800f168a 0x1e0c05f811712ea 0x1a43c581e309d6 0x2e00f801d0076)) (q (w 0x2c40f18bef032d 0x3c3cd8196801f 0x2e00f80b10016 0x3e26e821501d1) (w 0x1e1c4ba811710c1 0x27c131401f8f16 0x7842a087e102e2 0x1d0c3f1403185ca))) (q (q (w 0x2dc007404f8b3e 0x74027801f0062 0xc740c7401f8016 0x4e4066811702e2) (w 0x31fa018c0ef03c2 0xfc402c858310ee 0x12cc0f2804d0376 0x344c3898223028a)) (q (w 0xa2c5fc859b114a 0x854043877f0576 0x136400484dd1a8e 0x351c280800f068e) (w 0x7c05b80310f16 0x65a005c00b003a 0x113a007c2fd1a8e 0x3e00787a702e2))))))) (q (q (q (q (q (q (w 0x1e12005c01d0016 0x1f7200fc795004e 0x7c08b816d00ea 0x24005810b0012) (w 0x1f3c01387ea809b 0x65a027c0090706 0x13c69a880b0f72 0x7402680090216)) (q (w 0x16c00d404d8016 0x1faa00dc8010ad6 0x45c077801b0062 0x1f8200dc8010f2a) (w 0x45c02b404f8706 0x13421e801d009e 0x34d4018878a809f 0x134005801b009e))) (q (q (w 0xd92005c01d001e 0x78417281330626 0x1cc3da8729024a 0x3e05b80ef00f6) (w 0xa2c0f089d30e35 0x14ea007c00f0fb6 0x21045b58373151a 0x2aca00dc5810a5a)) (q (w 0x53434f869b1666 0x1c4dc840d0036 0x17403082b7054a 0x381c52780f706ca) (w 0x1dfc09280b717ae 0x3e004800b001e 0x1fa43e780730f0d 0x8a007c0b1001e)))) (q (q (q (w 0xa4029401b85be 0xf0c04a401d801e 0x2401f84930072 0x123402540318efe) (w 0xc406180c508ca 0x2c401d801d0f26 0x3e005855b001e 0x12e404282250019)) (q (w 0x16fc1db81d30982 0x8c00d89970616 0x3c439580d103c2 0x2dc092805b00f6) (w 0x4343f5841d081e 0x36c07780270052 0x24007802b003e 0x35a007c383001b))) (q (q (w 0x3c3e781e1013e 0xfe4008400f801a 0x11d423c85ad150a 0x206437085cb09b6) (w 0x18ac16c86b5143e 0x2fe2008c0b10a02 0x173450f880d0c12 0x160426e82150022)) (q (w 0x3c05b80ef0012 0x1e0a007c00d0016 0x1e1c3c281e319c2 0x3e006800f0706) (w 0xe0c3f581390479 0x9c00f80ef03c2 0x34007800901b6 0x2fd45228cf8801b))))) (q (q (q (q (w 0x1aec6c681fd0a5a 0x1ac43568cc50d36 0xb5c67c400f8012 0x25c00740118032) (w 0x2cc003829f0446 0x18bc0788d930162 0x4bc07b806100ba 0x1e00485810022)) (q (w 0x117466284cb1589 0x1e6c3cb8565081e 0xc8c1938005178e 0x34402e8011000e) (w 0x4bc07880f70c5e 0x2405885810c3a 0x340588196800b 0x1e6c0f18796800f))) (q (q (w 0x14003879f178e 0x1605b800d0016 0x1c3cd80270f71 0x3472002c009000a) (w 0x160445886070292 0x1fa2003c00906aa 0x14c3c9400d8bce 0x3e00680c3006a)) (q (w 0x160403680f9000e 0x1e0048355035e 0xb4441085cb01cd 0x324c2c084d30256) (w 0x2451d8355035e 0x3e00780088023 0x1b4003801101f6 0x241aa81af0b02)))) (q (q (q (w 0x241aa81af032e 0x14b434f8952800f 0x1840a4868b0c12 0x160407880f701aa) (w 0x1e4a008c0091926 0x10f400481ef05f6 0x8fc2828d228033 0x348c120401b8b8e)) (q (w 0xdf41bf80250a0e 0xd54004858100c2 0x1b4c02e8070803b 0x8e34c869f0cfe) (w 0x15944f180410131 0x904304860b0d7a 0xd540d78581029a 0x8c15c80318012))) (q (q (w 0x854087801b003a 0x324c2c0806d0032 0x47c003800906aa 0x1b400740198022) (w 0x1592007c0090b02 0xae430486bd0132 0xdf401282430482 0x6bc2c0800100c2)) (q (w 0x6004821506aa 0xc415c84cd01c1 0x85408780010046 0x324c2c0806d06aa) (w 0x4bc00c40018012 0x65c00740118022 0xd540d780010022 0x3aa000c0070012)))))) (q (q (q (q (q (w 0x181c20483d100ee 0x160441089e3131e 0x3e0048c9306aa 0x35402f81070601) (w 0x1c00080bb001e 0x242c0806d06aa 0x1c1c26e85d08003 0x8540ef86ab198a)) (q (w 0x31c35e85651a22 0xc19380cf17c6 0xd540d780010712 0x240058581000a) (w 0x32cc2c1833a8003 0x3562001c62b0356 0xa002c0dd045e 0x22940df82d5075e))) (q (q (w 0x1fd2001c1051a26 0x3c2003c7df0052 0x2bc3e74009871a 0x9c01487ea8017) (w 0x2afa007c02b0016 0xd4061401185de 0x2e271800b005a 0x5a007c00f003d)) (q (w 0x3c407b800901a6 0x5e00987cc8013 0x1efa00cc1e30f05 0x160c3e8401b806e) (w 0x7e2c08526803b 0x942011c0010489 0x9600081f50192 0x344c25981510355)))) (q (q (q (w 0x44c0244027914a 0x5bc0f6818f0212 0x29c07b40318002 0x40f681231306) (w 0x540e680308073 0x89c0f6824b004a 0xc600080f3008a 0xee40782b500a9)) (q (w 0x91a01fc4d50115 0x412840418002 0x12e00082548093 0x962026c00104a5) (w 0x4064404f8002 0x15600080ca80a7 0x48202bc001044d 0x4160405d8002))) (q (q (w 0x18600082c680bf 0xb2a034c0010139 0x416640718002 0x1d600082e880e7) (w 0x11fa03bc00103d1 0x413c40798002 0x206000839080f7 0xf82041c0010759)) (q (w 0x420f40858002 0x22e0008420810f 0x10da046c00107b5 0x422540918002) (w 0x25600084868127 0x6b204bc0011919 0x424d40998002 0x27e0008560813b))))) (q (q (q (q (w 0x14da028c00100a1 0x40db40a38002 0x2b600081ea814f 0x552057c00101e5) (w 0x40b440b38002 0x2ee00081ec816f 0x11205fc001029d 0x410940458002)) (q (w 0x31600081fe8183 0x392063c00104e5 0x40d440c98002 0x6000807c8197) (w 0x1e0a03ecbd30f91 0xe845ae40cd83f6 0x356242880e81a7 0x35e13f80b503a1))) (q (q (w 0x1f7200bc0170f91 0x1faa070c7d90026 0x862072c013005a 0x39e0e6807502d6) (w 0x3dc02c81cd01d9 0xa74057830903ee 0x2ec06080a9008a 0x5ac0c740c18246)) (q (w 0x1e0c0e680ef00d2 0x11405d80af0062 0x39c3c940318182 0x2ec05780570196) (w 0x682057c0c1008a 0x2bc0188045053a 0xc8c19385648063 0x27c0468014808b)))) (q (q (q (w 0x14c02a8014815f 0x2ec064806100a7 0x2843e540c181c6 0x2ec03b8065018e) (w 0x19607180c10f2e 0x39e02a80b30091 0x5ac0b78075015d 0x15c06382ef04d2)) (q (w 0x2843ed40af8176 0x2ec07380d9015e 0x15c03287bd0f36 0x1efc06087ce80cb) (w 0x3043c2406580ca 0x144a032c0650f06 0x1ac054850f007e 0x2fc063829d009e))) (q (q (w 0x99416982ef060a 0x15c20e80bb01c6 0xfe09180650162 0x1f8450283730065) (w 0x28c0b381710caa 0x2e407880f701a2 0x1e7c3ef81230176 0xfe032803f0062)) (q (w 0x2ba40d0856901a5 0x6cc06385130f26 0x25d4177878b051a 0x38c051826502ce) (w 0x4942528c6d099e 0x1e243bf87870176 0xc402b8065007e 0xbbc063803a807f)))))))) (q (q (q (q (q (q (w 0x2ec05c80e304ca 0x15c01f87910fce 0x6443e7403b80ca 0x19401d87d10faa) (w 0x3bc062403b8062 0x2cc027403f80ba 0x52027c01500aa 0x78405f80b3000a)) (q (w 0x1e401d40058192 0x13e04f804e80ab 0x2fc2df886b0081 0x1740f0803f05be) (w 0xa740998de8807f 0x3bc09388a50e36 0xfc3ed405d8956 0x15401d87cf00ba))) (q (q (w 0x2ec03b403b816a 0x7e05d801e807f 0x15605d816f1af1 0x2ec00f820f0149) (w 0x13a00fc4d3087a 0x2ec0b5816f00ea 0x10f405781d080bb 0x15c073819d0076)) (q (w 0xec21e81d10176 0x7e01d801f101e 0x2d400f86b90075 0x1e4401a8792803f) (w 0x1ae053880e80cb 0x78402b80e70079 0x1fcc27687f4807b 0x2d43f3409f8062)))) (q (q (q (w 0x3600f803b001a 0xad418282d30095 0x15c05d80e7067a 0x7c3c3800d0246) (w 0x11c4042803c801b 0xc4006803b087a 0x7c2bc87de807b 0x1f8401880570076)) (q (w 0x3401e815d03b6 0x7c01d801b003e 0x3c4068807e801b 0x15c04380c70172) (w 0x48c3e881e30f82 0x3428080070f12 0x822003c0310fea 0x1c21e809f016e))) (q (q (w 0x1e018800d0fea 0x48c56a82b5004d 0x1c15a81bf000e 0x1c0fd8788800f) (w 0x3212003c031001a 0x37439e809d02e2 0x31c0468015082e 0xc402b80bb0192)) (q (w 0x12bc47980328037 0x1d200fc0310f6a 0x31c00d801102d6 0x140400f801180ae) (w 0x289a00fc007001a 0x7e00f80110062 0x2ec0718d030095 0x64006401f803e))))) (q (q (q (q (w 0x1e4a00cc01f00f2 0x18c01040118022 0x3bc01481390e52 0x7c006801103c2) (w 0x640038bb90032 0x1ef404e882c8023 0x2a407889a901a2 0x15c02f804d028a)) (q (w 0x22200cc0bb018e 0x31cc07a82370156 0xfc3e980d10a5a 0x1d418481d513ae) (w 0x1e6c05d8019053a 0x343ed812300ae 0xc40038011003a 0x1640fb81948033))) (q (q (w 0x34409180f5060e 0x5c413182d304ce 0x229200fc0570176 0x57c10d848f093e) (w 0x1f543cd801f0fa6 0x1e145d7812315aa 0x1e1400c801d0c56 0x7ec0188011000e)) (q (w 0x25c3c84011801a 0x1dc05c8d2e8033 0x2ec06080750f92 0x3406a806f0036) (w 0x740148018803b 0x66006801101aa 0x6400ec0b50fb1 0x1f43c840198022)))) (q (q (q (w 0x1bc006807903c6 0x6600c8011001a 0x4600c80110039 0x1aec530800903f9) (w 0xb5411b86ad0d6a 0x1c00883050612 0x93c0a480f68013 0x1eec05e852d0012)) (q (w 0x1c008857d0246 0x5e4067801f014a 0x11200cc011087a 0xad453a8009198a) (w 0x190c296808f017a 0x1c56a862b175e 0x1fe43d380028013 0x48c00f80091446))) (q (q (w 0x443158baf0c86 0x26a001c019000e 0xe0188003003e 0x30c005806b00c9) (w 0x26016843d0a02 0x28ec1bf814703e5 0x57c021814906aa 0x1c00885010a5a)) (q (w 0x8c3c6877f0c56 0x14a003c003001a 0x98c133807301be 0x15c003878b12ea) (w 0x3401186430006 0xc0068023064a 0xc00480cd0062 0x44006802d0176)))))) (q (q (q (q (q (w 0x39c0ce80ae8007 0x10f406a81d100ae 0x1c407e8092800f 0x39c0278053002a) (w 0x2463b80548013 0x48c07382b5033a 0x1c17e864300ae 0x1f400880030176)) (q (w 0x4400180bb000e 0x1c0fd8790800f 0xe05a800d0006 0x25c2003c0cb009d) (w 0x72a004c01500f6 0xac3ee80c700ba 0x2e00180bb00ae 0x99c030816f0159))) (q (q (w 0xd46a680bb00ae 0x2ec07380c10016 0x14c004400b80ae 0x14c0b780388013) (w 0x15c02d80490152 0x36001841d0176 0x98c068895d00e5 0x34004816f04ce)) (q (w 0xbf4073800b0c86 0x2ec02b855b0a66 0x2802005c0310246 0xa7403a830502d6) (w 0x48c05d80570036 0x340178812801b 0x4c6e7806d0fba 0xc2ad800b002e)))) (q (q (q (w 0x19c02f400b8062 0x98c02382f1017e 0x39c004816f04ce 0x382004c0bb00ae) (w 0x204400480bb0122 0x2c17e855b0a66 0x5c01b80310006 0x14cc00588110012)) (q (w 0xc400182fd0ab6 0x200400480128017 0x7c01880030a66 0x19a006c2fd0016) (w 0x940208015008e 0x1ff2008c0bb00ae 0x2c00688110002 0x9ba000c0b50006))) (q (q (w 0x1a40b781c505c6 0x39c0418025002a 0x1e540f0801700b6 0x2e00180570002) (w 0x1404080991025 0x20442c1806d01b6 0x43ca81e10fee 0x1601880030016)) (q (w 0x39400784b10129 0x784005841d000a 0x43ca88110fee 0x22a002c0310006) (w 0x2fc008400b908a 0x5c4131826705e2 0x3605d805701ce 0x14cc0048051000d))))) (q (q (w 0x1400b80bb001a 0x1e42001c0030062 0x107400980010466 0x1fca003c003000a) (w 0x1f9c25184031192 0xc002841d0026 0x1c3ec80d70062 0x14001841d0026)) (w 0x1c280800a800f 0x4c000879103c2 0x2d40028003083a 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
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
  intro h12 h14 h15 h20 h28 h36 h44 h58 h59 h64 h76 h78 h79 h81 h91 h100 h120 h122 h123 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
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
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2720959 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4153,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1214,Z2064,(R u57 Z2923 57)⟩,⟨Z365,(R u21 Z1449 21),(R u101 Z2304 101),Z3318⟩,⟨(R u79 Z660 79),(R (R Z1627 u28 28) u160 160),Z2435,Z3821⟩,⟨Z1019,(R (R (R u36 Z1844 36) u44 44) u164 164),(R u36 Z2655 36),Z4066⟩⟩,⟨⟨(R u1 Z43 1),(R u57 Z1242 57),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨(R u65 Z446 65),(R u14 Z1503 14),Z2340,Z3496⟩,⟨(R u14 (R u12 Z788 12) 14),(R u37 (R u1 Z1666 1) 37),Z2483,Z3911⟩,⟨(R u21 Z1057 21),(R u101 (R Z1904 u69 69) 101),(R u37 (R u21 Z2719 21) 37),Z4086⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2183,Z3155⟩,⟨(R u14 Z476 14),Z1530,Z2372,Z3559⟩,⟨(R u21 (R u1 Z847 1) 21),Z1737,(R (R Z2563 u58 58) u178 178),Z4006⟩,⟨(R u21 Z1083 21),Z1957,(R u120 Z2795 120),Z4116⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u91 Z1384 91),(R Z2221 u123 123),(R (R Z3210 u122 122) u128 128)⟩,⟨(R u79 Z556 79),Z1583,Z2409,Z3668⟩,⟨(R Z930 u81 81),Z1808,(R (R Z2615 u59 59) u179 179),(R Z4032 u20 20)⟩,⟨(R u21 Z1144 21),(R u101 Z1997 101),Z2850,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4159,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u120 Z1218 120),(R u57 Z2076 57),(R u57 Z2927 57)⟩,⟨Z403,(R u21 Z1462 21),(R u101 Z2313 101),Z3323⟩,⟨(R (R u14 Z693 14) u142 142),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2450,Z3854⟩,⟨Z1028,(R u37 Z1878 37),Z2677,Z4071⟩⟩,⟨⟨(R u65 Z63 65),(R u121 Z1268 121),Z2144,Z3105⟩,⟨Z459,(R u14 Z1510 14),(R u14 Z2344 14),Z3505⟩,⟨(R u14 Z793 14),(R u101 (R u65 Z1692 65) 101),(R Z2487 u128 128),Z3916⟩,⟨(R u85 Z1064 85),(R u37 Z1908 37),(R u101 (R u85 Z2745 85) 101),Z4090⟩⟩,⟨⟨(R u65 Z117 65),Z1325,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3178⟩,⟨Z495,Z1541,(R Z2381 u78 78),Z3611⟩,⟨Z903,Z1758,Z2577,(R Z4017 u20 20)⟩,⟨(R u85 Z1104 85),(R u37 Z1961 37),Z2806,Z4121⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R (R u91 Z1392 91) u123 123),Z2255,Z3227⟩,⟨(R u12 Z567 12),(R u79 Z1587 79),Z2414,Z3701⟩,⟨(R (R Z957 u20 20) u27 27),(R Z1813 u100 100),Z2626,Z4037⟩,⟨(R u85 Z1166 85),(R u36 Z2016 36),(R u120 Z2888 120),Z4139⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4166,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1222,(R u121 Z2096 121),(R u121 Z2940 121)⟩,⟨(R u1 Z408 1),(R u85 Z1482 85),Z2325,Z3375⟩,⟨(R u79 Z755 79),Z1644,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3901⟩,⟨Z1038,(R u101 Z1889 101),(R u120 Z2684 120),Z4076⟩⟩,⟨⟨(R u65 Z68 65),(R u121 Z1280 121),Z2158,(R u57 Z3117 57)⟩,⟨(R u14 Z466 14),(R u14 Z1514 14),(R u14 Z2348 14),Z3521⟩,⟨Z797,Z1712,(R u121 Z2516 121),Z3987⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1915 37),Z2771,Z4097⟩⟩,⟨⟨(R u65 Z128 65),(R Z1336 u122 122),Z2201,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z512,(R Z1551 u78 78),Z2387,Z3635⟩,⟨Z921,(R u36 Z1770 36),(R Z2588 u122 122),(R Z4023 u20 20)⟩,⟨(R u85 Z1111 85),(R u37 Z1972 37),(R Z2830 u56 56),Z4125⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u91 Z1424 91),(R (R Z2274 u76 76) u100 100),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u91 Z1592 91),(R u79 Z2418 79),Z3757⟩,⟨(R u91 Z971 91),(R u36 Z1821 36),(R Z2641 u123 123),Z4042⟩,⟨(R u85 Z1170 85),(R Z2035 u56 56),(R u120 Z2897 120),Z4143⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u120 Z1226 120),(R u121 Z2109 121),(R u121 Z2944 121)⟩,⟨(R u65 Z434 65),(R u85 Z1493 85),(R u14 Z2333 14),Z3488⟩,⟨(R u79 Z774 79),(R Z1656 u128 128),Z2472,Z3907⟩,⟨(R u21 Z1045 21),(R u101 Z1894 101),(R Z2697 u100 100),Z4082⟩⟩,⟨⟨Z88,Z1296,(R Z2168 u122 122),(R u121 Z3138 121)⟩,⟨(R u14 (R u12 Z472 12) 14),Z1518,Z2361,Z3545⟩,⟨Z823,(R u36 Z1727 36),Z2551,Z3997⟩,⟨(R u21 Z1079 21),(R u101 Z1936 101),(R u120 Z2791 120),Z4101⟩⟩,⟨⟨Z141,(R Z1340 u122 122),Z2214,(R (R Z3205 u122 122) u128 128)⟩,⟨(R u91 (R u79 Z550 79) 91),(R (R Z1574 u15 15) u27 27),Z2399,Z3661⟩,⟨Z925,(R u36 Z1775 36),(R Z2593 u122 122),(R Z4027 u20 20)⟩,⟨(R u21 Z1131 21),(R u101 Z1986 101),(R u120 Z2840 120),Z4130⟩⟩,⟨⟨(R u79 Z343 79),Z1431,(R u37 Z2281 37),(R (R Z3260 u123 123) u128 128)⟩,⟨Z618,(R u91 (R u79 Z1598 79) 91),Z2425,Z3813⟩,⟨(R u91 Z982 91),(R (R (R u36 Z1839 36) u44 44) u164 164),(R Z2646 u123 123),Z4047⟩,⟨Z1190,(R u120 Z2051 120),(R u120 Z2908 120),Z4148⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4156,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u120 Z1215 120),(R u57 Z2067 57),(R u57 Z2924 57)⟩,⟨Z372,(R u21 Z1452 21),(R u101 Z2307 101),Z3319⟩,⟨(R (R Z669 u69 69) u78 78),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2437,Z3823⟩,⟨Z1020,(R u37 Z1873 37),(R u36 Z2661 36),Z4068⟩⟩,⟨⟨(R u1 Z44 1),(R u57 Z1245 57),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨(R u65 Z447 65),Z1504,Z2341,Z3500⟩,⟨(R u14 (R u12 Z789 12) 14),(R u37 (R u1 Z1672 1) 37),(R Z2484 u128 128),Z3912⟩,⟨(R u21 (R Z1059 u5 5) 21),Z1905,(R u37 (R u21 Z2720 21) 37),Z4087⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2185,Z3158⟩,⟨(R u14 Z477 14),Z1533,(R Z2378 u78 78),Z3560⟩,⟨(R u21 (R u1 Z849 1) 21),Z1755,(R (R Z2565 u58 58) u178 178),Z4011⟩,⟨(R u21 Z1084 21),Z1958,Z2796,Z4117⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R (R u91 Z1389 91) u123 123),(R Z2222 u123 123),Z3211⟩,⟨(R u91 (R u79 Z557 79) 91),(R u91 Z1584 91),Z2411,Z3670⟩,⟨(R Z932 u81 81),Z1809,(R (R Z2616 u59 59) u179 179),(R Z4033 u20 20)⟩,⟨(R u85 Z1156 85),(R u101 Z1998 101),Z2851,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4160,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1219,(R u57 Z2080 57),(R u57 Z2928 57)⟩,⟨Z404,(R u85 Z1475 85),(R u101 Z2316 101),Z3325⟩,⟨(R (R u14 Z694 14) u142 142),Z1635,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3866⟩,⟨Z1029,(R u37 Z1880 37),(R u120 Z2678 120),Z4072⟩⟩,⟨⟨(R u65 Z64 65),(R u121 Z1271 121),Z2145,(R u57 Z3106 57)⟩,⟨(R u14 (R u12 Z460 12) 14),Z1511,(R u14 Z2345 14),Z3506⟩,⟨(R u12 Z794 12),(R u101 (R u65 Z1698 65) 101),Z2488,Z3917⟩,⟨(R u85 Z1066 85),(R u37 Z1910 37),(R u101 (R u85 Z2746 85) 101),Z4091⟩⟩,⟨⟨(R u65 Z118 65),Z1326,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z505,Z1544,Z2382,Z3612⟩,⟨(R Z904 u20 20),(R Z1760 u100 100),Z2579,(R Z4019 u20 20)⟩,⟨(R u85 Z1106 85),(R u37 Z1969 37),Z2823,Z4122⟩⟩,⟨⟨Z247,(R (R u91 Z1393 91) u123 123),Z2261,Z3231⟩,⟨(R u12 Z570 12),Z1588,(R u79 Z2415 79),Z3752⟩,⟨(R u91 Z967 91),(R Z1814 u100 100),Z2630,Z4039⟩,⟨(R u85 Z1167 85),Z2020,(R u120 Z2889 120),Z4140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4167,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u120 Z1223 120),(R u121 Z2100 121),(R u121 Z2941 121)⟩,⟨(R u1 Z417 1),(R u85 Z1487 85),Z2329,Z3427⟩,⟨(R u79 Z759 79),Z1653,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3903⟩,⟨Z1039,(R u101 Z1890 101),(R u120 Z2686 120),Z4077⟩⟩,⟨⟨(R u65 Z69 65),Z1288,(R Z2164 u122 122),(R u57 Z3118 57)⟩,⟨Z469,Z1515,(R u14 Z2349 14),Z3522⟩,⟨(R u79 Z811 79),(R u36 Z1723 36),(R Z2537 u81 81),Z3989⟩,⟨Z1076,(R u101 Z1932 101),(R Z2776 u56 56),Z4098⟩⟩,⟨⟨(R u65 Z129 65),(R Z1337 u122 122),Z2203,Z3193⟩,⟨(R u12 Z516 12),Z1553,Z2388,Z3639⟩,⟨Z922,(R u36 Z1771 36),(R Z2589 u122 122),(R Z4024 u20 20)⟩,⟨Z1128,(R u37 Z1974 37),(R u120 Z2837 120),Z4126⟩⟩,⟨⟨(R u79 Z331 79),(R u91 Z1425 91),(R (R Z2275 u76 76) u100 100),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u79 Z1595 79),Z2420,Z3773⟩,⟨Z972,(R u36 Z1822 36),(R Z2642 u123 123),Z4043⟩,⟨(R u85 Z1171 85),(R u120 Z2045 120),(R u120 Z2898 120),Z4145⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u120 Z1227 120),Z2112,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R u65 Z437 65),Z1496,Z2335,Z3491⟩,⟨(R u79 Z775 79),(R Z1657 u128 128),Z2474,Z3908⟩,⟨(R u21 Z1046 21),(R u101 Z1895 101),Z2700,Z4083⟩⟩,⟨⟨(R u1 Z90 1),Z1305,(R Z2169 u122 122),(R u121 Z3143 121)⟩,⟨(R u12 Z473 12),(R u14 Z1519 14),Z2366,Z3546⟩,⟨(R (R Z829 u76 76) u78 78),(R u36 Z1728 36),Z2557,Z3999⟩,⟨(R u21 Z1080 21),(R u101 Z1937 101),(R u120 Z2792 120),Z4102⟩⟩,⟨⟨(R u12 Z146 12),(R u91 Z1369 91),(R Z2217 u123 123),(R (R Z3206 u122 122) u128 128)⟩,⟨(R u79 Z551 79),(R (R Z1579 u15 15) u27 27),(R Z2404 u15 15),Z3663⟩,⟨Z927,Z1782,Z2594,(R Z4028 u20 20)⟩,⟨(R u21 Z1133 21),(R u101 Z1987 101),(R u120 Z2841 120),Z4131⟩⟩,⟨⟨(R u79 Z344 79),Z1433,(R u37 Z2284 37),(R (R Z3262 u123 123) u128 128)⟩,⟨(R (R Z644 u5 5) u15 15),(R u79 Z1599 79),(R u79 Z2426 79),Z3816⟩,⟨(R Z985 u81 81),(R (R (R u36 Z1840 36) u44 44) u164 164),Z2647,Z4048⟩,⟨Z1196,(R u120 Z2053 120),(R (R u120 Z2909 120) u128 128),Z4149⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4157,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1216,(R u57 Z2070 57),(R u57 Z2925 57)⟩,⟨Z394,(R u21 Z1458 21),(R u101 Z2310 101),Z3321⟩,⟨(R u14 Z687 14),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2439,Z3824⟩,⟨Z1023,(R u37 Z1874 37),(R u120 Z2674 120),Z4069⟩⟩,⟨⟨(R u1 Z45 1),(R Z1256 u27 27),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨(R u65 Z450 65),(R u14 Z1506 14),(R u14 Z2342 14),Z3501⟩,⟨(R u14 (R u12 Z790 12) 14),(R u37 (R u1 Z1677 1) 37),(R Z2485 u128 128),Z3913⟩,⟨(R u85 Z1060 85),(R u37 Z1906 37),(R u101 (R u85 Z2736 85) 101),Z4088⟩⟩,⟨⟨(R u1 Z104 1),Z1319,Z2188,Z3166⟩,⟨(R u14 Z478 14),Z1537,(R Z2379 u78 78),Z3608⟩,⟨Z883,Z1756,(R (R Z2566 u58 58) u178 178),Z4013⟩,⟨(R u21 Z1085 21),(R u37 Z1959 37),Z2797,Z4118⟩⟩,⟨⟨Z173,(R (R u91 Z1390 91) u123 123),Z2250,Z3225⟩,⟨(R u91 Z558 91),(R u91 (R u79 Z1585 79) 91),(R u79 Z2412 79),Z3689⟩,⟨(R Z934 u81 81),Z1810,(R (R Z2618 u59 59) u179 179),Z4035⟩,⟨(R u85 Z1157 85),(R u101 Z2000 101),Z2858,Z4136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4161,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1220,Z2086,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z405,(R u85 Z1478 85),(R u101 Z2320 101),Z3327⟩,⟨(R (R u14 Z697 14) u142 142),Z1640,(R (R Z2457 u44 44) u176 176),Z3868⟩,⟨Z1036,(R u37 Z1885 37),(R u120 Z2680 120),Z4073⟩⟩,⟨⟨(R u65 Z65 65),(R u121 (R u91 Z1274 91) 121),Z2150,(R u57 Z3111 57)⟩,⟨(R u12 Z462 12),(R u14 Z1512 14),Z2346,Z3517⟩,⟨(R u12 Z795 12),(R u101 (R u65 Z1703 65) 101),(R u57 Z2490 57),(R Z3981 u20 20)⟩,⟨(R u85 Z1068 85),(R u37 Z1911 37),Z2753,Z4092⟩⟩,⟨⟨(R u65 Z126 65),Z1328,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R Z506 u76 76) u78 78),(R Z1547 u78 78),Z2383,Z3613⟩,⟨(R Z906 u20 20),(R Z1761 u100 100),Z2583,(R Z4020 u20 20)⟩,⟨(R u85 Z1107 85),(R u37 Z1970 37),Z2824,Z4123⟩⟩,⟨⟨(R Z270 u5 5),(R u91 Z1421 91),(R (R Z2271 u76 76) u100 100),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z576 12),(R u79 Z1589 79),Z2416,Z3755⟩,⟨Z969,(R Z1815 u100 100),Z2636,Z4040⟩,⟨(R u85 Z1168 85),(R u36 Z2022 36),(R u120 Z2891 120),Z4141⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u120 Z1224 120),(R u121 Z2102 121),(R u121 Z2942 121)⟩,⟨(R u1 Z420 1),(R u85 Z1488 85),Z2330,Z3445⟩,⟨(R u79 Z768 79),(R Z1654 u128 128),Z2465,Z3904⟩,⟨Z1040,(R u101 Z1891 101),Z2688,Z4078⟩⟩,⟨⟨(R u65 Z70 65),Z1293,(R Z2166 u122 122),(R u121 Z3132 121)⟩,⟨(R u14 (R u12 Z470 12) 14),(R u14 Z1516 14),Z2356,Z3524⟩,⟨(R u79 Z812 79),(R u36 Z1724 36),Z2541,Z3990⟩,⟨(R u21 Z1077 21),(R u101 Z1933 101),(R Z2777 u56 56),Z4099⟩⟩,⟨⟨(R u65 Z130 65),(R Z1338 u122 122),Z2205,Z3194⟩,⟨(R u12 Z521 12),Z1557,Z2390,Z3641⟩,⟨Z923,(R u36 Z1773 36),(R Z2591 u122 122),(R Z4025 u20 20)⟩,⟨Z1129,(R Z1983 u167 167),(R u120 Z2838 120),Z4127⟩⟩,⟨⟨(R u79 Z334 79),(R u91 Z1427 91),Z2276,(R (R Z3258 u123 123) u128 128)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u91 (R u79 Z1596 79) 91),(R u79 Z2421 79),Z3774⟩,⟨(R u91 Z979 91),(R u36 Z1825 36),(R Z2644 u123 123),Z4044⟩,⟨Z1180,Z2046,(R (R u120 Z2906 120) u128 128),Z4146⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u120 Z1228 120),Z2117,Z3052⟩,⟨(R u65 Z440 65),Z1500,(R u14 Z2336 14),Z3493⟩,⟨(R u79 Z776 79),(R Z1658 u128 128),Z2476,Z3909⟩,⟨(R u21 Z1048 21),(R u101 Z1896 101),(R u37 (R u21 Z2710 21) 37),Z4084⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2170,(R u121 Z3144 121)⟩,⟨(R u12 Z474 12),(R u14 Z1520 14),Z2367,Z3547⟩,⟨(R u21 (R u1 Z836 1) 21),Z1729,Z2560,Z4001⟩,⟨(R u21 Z1081 21),(R u101 Z1938 101),(R u120 Z2793 120),Z4114⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u91 Z1372 91),(R Z2219 u123 123),(R (R Z3207 u122 122) u128 128)⟩,⟨(R u91 Z554 91),(R u91 Z1580 91),(R Z2406 u15 15),Z3665⟩,⟨Z928,Z1785,Z2606,(R Z4029 u20 20)⟩,⟨(R u21 Z1140 21),(R u101 Z1995 101),(R u120 Z2842 120),Z4132⟩⟩,⟨⟨(R u79 Z346 79),Z1438,(R u37 Z2287 37),(R Z3263 u123 123)⟩,⟨(R u79 Z656 79),Z1606,(R u79 Z2427 79),Z3817⟩,⟨Z1016,(R (R (R u36 Z1842 36) u44 44) u164 164),Z2649,Z4049⟩,⟨(R (R Z1205 u20 20) u56 56),(R u120 Z2057 120),(R (R u120 Z2910 120) u128 128),Z4151⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4158,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u120 Z1217 120),(R u57 Z2074 57),(R u57 Z2926 57)⟩,⟨Z402,(R u21 Z1461 21),(R u101 Z2311 101),Z3322⟩,⟨(R (R u14 Z692 14) u142 142),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2444,Z3825⟩,⟨Z1024,(R u37 Z1875 37),Z2675,Z4070⟩⟩,⟨⟨(R u65 Z62 65),(R u121 (R u91 Z1265 91) 121),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z3102 u122 122) u123 123)⟩,⟨Z455,Z1507,Z2343,Z3503⟩,⟨(R u14 Z792 14),(R u37 (R u1 Z1678 1) 37),(R Z2486 u128 128),Z3915⟩,⟨(R u85 Z1062 85),(R u37 Z1907 37),(R u101 (R u85 Z2742 85) 101),Z4089⟩⟩,⟨⟨(R u65 Z116 65),Z1322,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3168⟩,⟨Z479,Z1539,(R Z2380 u78 78),Z3610⟩,⟨Z901,Z1757,(R (R Z2567 u58 58) u178 178),Z4015⟩,⟨(R u85 Z1103 85),(R u37 Z1960 37),Z2799,Z4119⟩⟩,⟨⟨Z179,(R (R u91 Z1391 91) u123 123),Z2252,Z3226⟩,⟨(R u12 Z566 12),(R u91 Z1586 91),Z2413,Z3694⟩,⟨Z936,Z1811,(R (R Z2619 u59 59) u179 179),Z4036⟩,⟨(R u85 Z1159 85),Z2011,(R u120 Z2886 120),Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4165,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u120 Z1221 120),(R u121 Z2093 121),(R u121 Z2939 121)⟩,⟨Z406,(R u85 Z1481 85),(R u101 Z2322 101),Z3328⟩,⟨(R u79 Z751 79),Z1643,(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z3900 u20 20)⟩,⟨Z1037,(R u37 (R Z1888 u5 5) 37),Z2682,Z4074⟩⟩,⟨⟨(R u65 Z67 65),(R u121 (R u91 Z1277 91) 121),Z2154,(R u57 Z3112 57)⟩,⟨(R u12 Z463 12),Z1513,(R u14 Z2347 14),Z3519⟩,⟨(R u12 Z796 12),(R u101 (R u65 Z1704 65) 101),Z2511,Z3983⟩,⟨(R u85 Z1073 85),(R u37 Z1913 37),Z2770,Z4093⟩⟩,⟨⟨(R u65 Z127 65),Z1331,Z2198,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R (R Z507 u76 76) u78 78),(R Z1550 u78 78),Z2385,Z3632⟩,⟨Z920,Z1765,Z2586,(R Z4021 u20 20)⟩,⟨(R u85 Z1109 85),(R u37 Z1971 37),(R Z2829 u56 56),Z4124⟩⟩,⟨⟨Z286,(R u91 Z1422 91),(R (R Z2273 u76 76) u100 100),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R (R u12 Z587 12) u44 44) u140 140),(R u91 (R u79 Z1591 79) 91),(R u79 Z2417 79),Z3756⟩,⟨(R u91 Z970 91),(R u36 Z1819 36),Z2639,Z4041⟩,⟨(R u85 Z1169 85),(R u36 Z2029 36),(R u120 Z2895 120),Z4142⟩⟩⟩,⟨⟨⟨Z35,Z1225,(R u121 Z2106 121),(R u121 Z2943 121)⟩,⟨(R u1 Z421 1),(R u85 Z1490 85),Z2332,Z3446⟩,⟨(R u79 Z773 79),(R Z1655 u128 128),Z2470,Z3905⟩,⟨Z1041,(R u101 Z1892 101),(R u120 Z2691 120),Z4081⟩⟩,⟨⟨(R u65 Z71 65),Z1294,(R Z2167 u122 122),(R u121 Z3137 121)⟩,⟨(R u14 (R u12 Z471 12) 14),(R u14 Z1517 14),Z2358,Z3525⟩,⟨(R u79 Z813 79),(R u36 Z1726 36),Z2547,Z3995⟩,⟨(R u21 Z1078 21),(R u101 Z1934 101),(R u120 Z2790 120),Z4100⟩⟩,⟨⟨Z139,(R Z1339 u122 122),Z2211,Z3204⟩,⟨(R (R Z538 u15 15) u27 27),Z1562,Z2394,Z3644⟩,⟨Z924,(R u36 Z1774 36),(R Z2592 u122 122),(R Z4026 u20 20)⟩,⟨(R u21 Z1130 21),(R u101 Z1985 101),(R u120 Z2839 120),Z4128⟩⟩,⟨⟨(R u79 Z335 79),(R u91 Z1429 91),(R u37 Z2278 37),(R (R Z3259 u123 123) u128 128)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u91 Z1597 91),(R u79 Z2424 79),Z3810⟩,⟨(R u91 Z980 91),(R u36 Z1831 36),(R Z2645 u123 123),Z4045⟩,⟨Z1182,(R u120 Z2047 120),(R (R u120 Z2907 120) u128 128),Z4147⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1235,Z2135,Z3098⟩,⟨(R u65 Z441 65),Z1501,(R u14 Z2339 14),Z3495⟩,⟨Z777,Z1659,(R Z2482 u128 128),Z3910⟩,⟨(R u21 Z1052 21),(R u101 Z1898 101),(R u37 (R u21 Z2716 21) 37),Z4085⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2181,(R u121 Z3150 121)⟩,⟨(R u12 Z475 12),Z1527,Z2369,Z3557⟩,⟨(R u21 (R u1 Z842 1) 21),Z1732,(R (R Z2562 u58 58) u178 178),Z4003⟩,⟨(R u21 Z1082 21),(R u101 Z1939 101),(R u120 Z2794 120),Z4115⟩⟩,⟨⟨(R u12 Z152 12),(R u91 Z1375 91),(R Z2220 u123 123),(R Z3209 u122 122)⟩,⟨(R u91 (R u79 Z555 79) 91),(R u79 Z1582 79),(R Z2408 u15 15),Z3666⟩,⟨Z929,Z1791,Z2613,(R Z4031 u20 20)⟩,⟨(R u21 Z1142 21),(R u101 Z1996 101),Z2849,Z4133⟩⟩,⟨⟨(R Z349 u69 69),(R Z1446 u76 76),(R u37 Z2290 37),Z3317⟩,⟨(R u79 Z657 79),Z1609,(R u79 Z2428 79),Z3820⟩,⟨Z1017,(R (R (R u36 Z1843 36) u44 44) u164 164),(R u36 Z2650 36),Z4065⟩,⟨Z1213,(R Z2059 u100 100),(R (R u120 Z2911 120) u128 128),Z4152⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
