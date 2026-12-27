import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2695783 : Store4 := (node (node (node (node (node (lf 155653) (lf 1396149973036711974) (lf 1153045214564942032) (lf 3293515)) (node (lf 1812127763) (lf 175925887369248) (lf 132507057823917) (lf 3187075)) (node (lf 55528894341157) (lf 15906480269) (lf 8389615675) (lf 2031779)) (node (lf 3288719399) (lf 136354475983060) (lf 3211543) (lf 138552693194836))) (node (node (lf 4630683653) (lf 16845873339) (lf 1062977070778040484) (lf 3440987)) (node (lf 1252047976952643590) (lf 55531042021381) (lf 132507191861423) (lf 9663963152)) (node (lf 30239321546759) (lf 8781650092566125265038) (lf 139105067049149) (lf 100067638165556)) (node (lf 1450033) (lf 68725987057749) (lf 3309863) (lf 15436906596))) (node (node (lf 13356032135) (lf 8389107757) (lf 136905372803303) (lf 3309923)) (node (lf 121508719730829) (lf 5436399685) (lf 132507057856721) (lf 117658213859356)) (node (lf 162730472685604) (lf 123709085556881) (lf 1720442135247568958) (lf 123157516910646)) (node (lf 1466419) (lf 139103322218653) (lf 3424565) (lf 16913358972))) (node (node (lf 918828891648401540) (lf 4228341815) (lf 1958123) (lf 3285391)) (node (lf 1297089471455658000) (lf 1794243) (lf 2056403) (lf 14228414548)) (node (lf 1053944579064430754) (lf 1761367) (lf 3318163) (lf 1884355)) (node (lf 33538661720085) (lf 14967070935) (lf 3473729) (lf 33538661720085)))) (node (node (node (lf 1106053) (lf 105015642841255) (lf 1876069) (lf 3391829)) (node (lf 29139004465171) (lf 1614019) (lf 139104127590573) (lf 3416479)) (node (lf 125905692598437) (lf 7449747535) (lf 16980598971) (lf 100066832859176)) (node (lf 7449600047) (lf 14967087323) (lf 3326231) (lf 14362173526))) (node (node (lf 1613957) (lf 12550824091) (lf 128108608413863) (lf 3342685)) (node (lf 10537361555) (lf 1026937276964839618) (lf 1974385) (lf 116557896908816)) (node (lf 100617059377319) (lf 62128917192783) (lf 1153060609606910140) (lf 117659824472116)) (node (lf 3288703017) (lf 68725987057693) (lf 3424553) (lf 16644866148))) (node (node (lf 1187973) (lf 95509714816837451367415836) (lf 132506789388457) (lf 3424613)) (node (lf 990895282651873420) (lf 22012362822) (lf 9445818464107209818288) (lf 131951865233436)) (node (lf 15637749927) (lf 14698602707) (lf 141303956250849) (lf 131953610063926)) (node (lf 3959873587) (lf 9298167940976811344076) (lf 3359031) (lf 3959873587))) (node (node (lf 11745239183) (lf 516143) (lf 68727060930661) (lf 3441009)) (node (lf 417827) (lf 7315529805) (lf 1728691) (lf 15033720928)) (node (lf 4094009381) (lf 188022327394326) (lf 3449251) (lf 2031683)) (node (lf 11363464594523139899412) (lf 53332690051153) (lf 3227975) (lf 11363464594523139899412)))) (node (node (node (lf 1204359) (lf 135252212596902) (lf 1603340847750594628) (lf 3539285)) (node (lf 46731190509573) (lf 1613893) (lf 9298226494919463764140) (lf 3539325)) (node (lf 99517413499013) (lf 100949364644900102929432590) (lf 68726792364093) (lf 117659019165736)) (node (lf 12819243183) (lf 9224371956933029675162) (lf 3178785) (lf 138552827412566))) (node (node (lf 1105927) (lf 4094124085) (lf 9076870068535266394278) (lf 3408225)) (node (lf 12550627475) (lf 5839118407) (lf 1657386792662171728) (lf 15436218384)) (node (lf 127005338427527) (lf 62128917192781) (lf 8255299679) (lf 12080472116)) (node (lf 3288670225) (lf 105181121531399715726917660) (lf 3162411) (lf 16108011632))) (node (node (lf 92368641507460) (lf 103915996946589) (lf 1080992019110461608) (lf 3178861)) (node (lf 12751945870) (lf 12175328519692063703106) (lf 1007667) (lf 11275624488)) (node (lf 368675) (lf 1744981) (lf 141303889133792) (lf 14228676692)) (node (lf 12148170899) (lf 53332690001999) (lf 3506487) (lf 12148170899))) (node (node (lf 13892968591) (lf 12819292335) (lf 68727060930605) (lf 3539313)) (node (lf 1466531) (lf 7315496973) (lf 16577781975) (lf 1884323)) (node (lf 11879686285) (lf 1761493) (lf 3547567) (lf 117661971955796)) (node (lf 12617949362) (lf 1585320401457348640) (lf 3424585) (lf 12617949362)))) (node (node (node (lf 1597587) (lf 8254890043) (lf 130307766132933) (lf 3473751)) (node (lf 10182981046450943836164) (lf 6778691653) (lf 7449731119) (lf 3441023)) (node (lf 6641602578041397330052) (lf 16040714439) (lf 14020088513050138345532) (lf 11275165736)) (node (lf 12819226767) (lf 53332555816989) (lf 3178789) (lf 15772418144))) (node (node (lf 1368199) (lf 4094074925) (lf 9076870067985174806694) (lf 3514795)) (node (lf 33537319477269) (lf 127008023109831) (lf 1657386792527724592) (lf 92369446043676)) (node (lf 1384489) (lf 62128917192721) (lf 210014909087838) (lf 12214362166)) (node (lf 132503030849705) (lf 139103053766813) (lf 3326251) (lf 16108052592))) (node (node (lf 95118293082253) (lf 851282596235411612) (lf 909419) (lf 3342701)) (node (lf 122058542629006) (lf 1925325) (lf 2023651) (lf 12215148598)) (node (lf 1417379) (lf 186922681532436) (lf 3227907) (lf 15033983072)) (node (lf 6863008549520194945170) (lf 6376054863) (lf 3350935) (lf 6863008549520194945170))) (node (node (lf 14026940557) (lf 175926021685296) (lf 110016824881924623630434348) (lf 3506547)) (node (lf 55528357437477) (lf 14832738501) (lf 140754200477928) (lf 1925283)) (node (lf 12684992653) (lf 16711950549) (lf 3457297) (lf 14227955796)) (node (lf 1499191) (lf 15101321425) (lf 3162443) (lf 1499191))))) (node (node (node (node (lf 286727) (lf 1396149973036711958) (lf 1859683) (lf 3342667)) (node (lf 12013756563) (lf 565315) (lf 139104396091597) (lf 3219847)) (node (lf 55528894275589) (lf 1695823) (lf 1007707) (lf 16912449571)) (node (lf 4228259887) (lf 6376104027) (lf 3227927) (lf 123159664394326))) (node (node (lf 9592613182896179609605) (lf 12819325107) (lf 1044961022799544484) (lf 3490139)) (node (lf 50029725442067) (lf 125908377247941) (lf 131407143362735) (lf 92368640737296)) (node (lf 30239724199943) (lf 1712209) (lf 141304224653501) (lf 12080144436)) (node (lf 3288719401) (lf 53332555767837) (lf 3326247) (lf 15301697636))) (node (node (lf 1187975) (lf 8389107741) (lf 132506789404841) (lf 3342691)) (node (lf 103364630364300) (lf 180325276237892) (lf 9445818464107210014928) (lf 123155772080156)) (node (lf 162730942472230) (lf 132505178579089) (lf 141304224751857) (lf 125356540198966)) (node (lf 3691421747) (lf 139103053717709) (lf 3473717) (lf 16644964464))) (node (node (lf 1171471) (lf 516155) (lf 1925347) (lf 3342703)) (node (lf 1335331) (lf 1925339) (lf 2056371) (lf 14362001443)) (node (lf 1417261) (lf 52232641372183) (lf 3326211) (lf 1597547)) (node (lf 1387141674136125476) (lf 14967038159) (lf 3506497) (lf 1387141674136125476)))) (node (node (node (lf 1204357) (lf 104465887019174) (lf 59930162520133) (lf 3424597)) (node (lf 46731190509587) (lf 1630403) (lf 130307497500845) (lf 3441021)) (node (lf 99517145063557) (lf 7449731143) (lf 16846119099) (lf 11274838056)) (node (lf 7449468943) (lf 14967070931) (lf 3244315) (lf 15772336214))) (node (node (lf 11074117765) (lf 16845856923) (lf 127008828350631) (lf 3211615)) (node (lf 12550643867) (lf 954875284410613892) (lf 62129856946257) (lf 117657408552976)) (node (lf 127005338443943) (lf 6510223437) (lf 1153060609606779068) (lf 123157382692916)) (node (lf 62125695672361) (lf 68725718556749) (lf 3457321) (lf 138553766936676))) (node (node (lf 11342585989) (lf 103916399665309) (lf 136904835899561) (lf 3457381)) (node (lf 120958896808076) (lf 22012362820) (lf 9445818464106941382832) (lf 16644276252)) (node (lf 15637749925) (lf 14430134419) (lf 141304157634800) (lf 16644489270)) (node (lf 3691405331) (lf 1826911) (lf 3408183) (lf 3691405331))) (node (node (lf 13892722831) (lf 4228341815) (lf 62129722662989) (lf 3457393)) (node (lf 811043) (lf 6241755205) (lf 1126035161941164210) (lf 15301640227)) (node (lf 7315365933) (lf 1540282755446259734) (lf 3482023) (lf 2031811)) (node (lf 1387141674136010772) (lf 53332690051105) (lf 3342663) (lf 1387141674136010772)))) (node (node (node (lf 1335431) (lf 135252682399910) (lf 1603340847750594596) (lf 3359063)) (node (lf 46732801187861) (lf 5704884293) (lf 1957999) (lf 3359103)) (node (lf 125906229502117) (lf 14027448519) (lf 1711436586065690716) (lf 123156577386536)) (node (lf 12819226791) (lf 1810525) (lf 3211553) (lf 125359358771296))) (node (node (lf 2617434119) (lf 4094124061) (lf 8781695141208057757862) (lf 3440993)) (node (lf 14698111123) (lf 5839052807) (lf 1657386792662171696) (lf 131951059927056)) (node (lf 127005875298439) (lf 7584096337) (lf 8255299647) (lf 131953475846196)) (node (lf 7583703081) (lf 139103322218715) (lf 3195179) (lf 2031846))) (node (node (lf 1155085) (lf 139100905971885) (lf 1117024664621465768) (lf 3195245)) (node (lf 14899429518) (lf 1695949) (lf 811059) (lf 12080021539)) (node (lf 483363) (lf 51132995510293) (lf 3162371) (lf 14362001475)) (node (lf 12550856883) (lf 6510338135) (lf 3522871) (lf 12550856883))) (node (node (lf 927837190414786694) (lf 105015844192430) (lf 68726792429645) (lf 3359091)) (node (lf 1859747) (lf 14027432133) (lf 16577781943) (lf 876579)) (node (lf 12684992677) (lf 16711950551) (lf 3383707) (lf 123159530176596)) (node (lf 12148162724) (lf 1585320401457250336) (lf 3457353) (lf 12148162724)))) (node (node (node (lf 873787397950718084) (lf 94905178124558541550665754) (lf 130307766132901) (lf 3490135)) (node (lf 47832446984211) (lf 5704818693) (lf 13503521126143666798638) (lf 3473791)) (node (lf 8412490009117514285188) (lf 13893165199) (lf 1711436585126035516) (lf 131952670539816)) (node (lf 16040583343) (lf 68725718605909) (lf 3309861) (lf 131956428636256))) (node (node (lf 1630343) (lf 4094074909) (lf 132506789404901) (lf 3539297)) (node (lf 51131384602653) (lf 118211393151111) (lf 132507192107241) (lf 98966515908636)) (node (lf 26940786663461) (lf 132506252353743) (lf 210014909087806) (lf 13087719478)) (node (lf 132503030849681) (lf 123709890928797) (lf 3359023) (lf 2031723))) (node (node (lf 112710479126669) (lf 1135011022429913260) (lf 876643) (lf 3162479)) (node (lf 2214830097) (lf 1695939) (lf 2023635) (lf 548899)) (node (lf 1532077) (lf 1531274456545656852) (lf 3252619) (lf 15301640259)) (node (lf 1482805) (lf 12913153249393756520526) (lf 3375425) (lf 1482805))) (node (node (lf 936845489248256140) (lf 175926021685280) (lf 110016824868412175078228012) (lf 3539315)) (node (lf 29139809902597) (lf 15906480325) (lf 2056315) (lf 16107044899)) (node (lf 15906349229) (lf 1843413) (lf 3522833) (lf 15772319828)) (node (lf 34638307680279) (lf 17248821471) (lf 3195211) (lf 34638307680279))))) (node (node (node (node (lf 286739) (lf 1396146124410372118) (lf 13060772240729089523746) (lf 3359055)) (node (lf 14161240211) (lf 581699) (lf 139104396091565) (lf 3375485)) (node (lf 88255274378863047984037892) (lf 5436465223) (lf 1007675) (lf 16912769148)) (node (lf 7449485359) (lf 6376087579) (lf 3277079) (lf 125358687682646))) (node (node (lf 1155205) (lf 12819325083) (lf 1062975421309026468) (lf 3178845)) (node (lf 1270046982634954770) (lf 125907840311429) (lf 1080995317913600174) (lf 98965710602256)) (node (lf 10846892702916925472774) (lf 6510223439) (lf 139104127525053) (lf 13087703092)) (node (lf 62125695688745) (lf 68725987057741) (lf 3375401) (lf 15772450916))) (node (node (lf 11342585991) (lf 68723570810925) (lf 136904835915945) (lf 3375461)) (node (lf 120956816408716) (lf 180325276237892) (lf 9445818464107210014896) (lf 125354795368476)) (node (lf 162730942472228) (lf 132506252353681) (lf 141304224751841) (lf 15436529718)) (node (lf 3959857203) (lf 139103053717661) (lf 3506485) (lf 138554572243056))) (node (node (lf 1216014783430647814) (lf 4228309039) (lf 2056427) (lf 3375473)) (node (lf 303139) (lf 1053962173398220994) (lf 1859795) (lf 14362632278)) (node (lf 3288703013) (lf 188022797295686) (lf 3350935) (lf 16107044931)) (node (lf 1387141674136125460) (lf 1008928926708973774) (lf 3522881) (lf 1387141674136125460)))) (node (node (node (lf 1335429) (lf 1107989974220161190) (lf 59930162520101) (lf 3473749)) (node (lf 46732801122323) (lf 1728707) (lf 8855504637150434525356) (lf 3473789)) (node (lf 125906229469349) (lf 5302181903) (lf 1135045110511911098) (lf 13087604776)) (node (lf 91277957943850287122137102) (lf 14967070875) (lf 3293467) (lf 131955757547606))) (node (node (lf 13221601413) (lf 9224227824150620029082) (lf 131407143297191) (lf 3318163)) (node (lf 14698127515) (lf 1026932878448541828) (lf 62129856946225) (lf 123154966773776)) (node (lf 127005875314855) (lf 7583965261) (lf 1139548160517701820) (lf 125356405981236)) (node (lf 3288702993) (lf 51132995575837) (lf 3506473) (lf 1884267))) (node (node (lf 1384581) (lf 139100906021045) (lf 136905372803241) (lf 3506533)) (node (lf 12819062927) (lf 647245) (lf 9445818463007429755056) (lf 138548935098396)) (node (lf 1044931881915957412) (lf 14698569875) (lf 141304157634784) (lf 138550679928886)) (node (lf 12282405043) (lf 53332690034775) (lf 3424567) (lf 12282405043))) (node (node (lf 11745222791) (lf 4228309039) (lf 62129722662957) (lf 3482023)) (node (lf 1351843) (lf 7315497029) (lf 16712130791) (lf 15302156388)) (node (lf 11879686309) (lf 1108007568553951430) (lf 3514795) (lf 16912449603)) (node (lf 103915996995749) (lf 53332689952801) (lf 3375433) (lf 103915996995749)))) (node (node (node (lf 1597575) (lf 1107989974220161190) (lf 1603336999258325028) (lf 3408215)) (node (lf 46732801122309) (lf 6778626117) (lf 7584211023) (lf 3383707)) (node (lf 125905692565637) (lf 14966989007) (lf 1711436586065690684) (lf 125355600674856)) (node (lf 11745419407) (lf 53332555817045) (lf 3244321) (lf 15436873824))) (node (node (lf 4764917767) (lf 8389107771) (lf 9076843046387410583718) (lf 3473761)) (node (lf 1286173) (lf 47834057990151) (lf 13577312605488510795824) (lf 16644177936)) (node (lf 6715398561535624495238) (lf 6510223377) (lf 8255168575) (lf 16644472884)) (node (lf 62125695639569) (lf 123709890977949) (lf 3244331) (lf 16913318012))) (node (node (lf 9887797121271134789636) (lf 139100905971869) (lf 1117024664621449384) (lf 3244397)) (node (lf 14899724442) (lf 1679555) (lf 203417839222834) (lf 12080930868)) (node (lf 10994736881380318609442) (lf 186923151433796) (lf 3187075) (lf 14362894422)) (node (lf 12282388627) (lf 6510338127) (lf 3391803) (lf 12282388627))) (node (node (lf 82209907429036952849072140) (lf 4228358177) (lf 68726792429613) (lf 3391859)) (node (lf 1351717) (lf 14832771277) (lf 16577650871) (lf 1925155)) (node (lf 11611185293) (lf 1843415) (lf 3178765) (lf 125358553464916)) (node (lf 103366241173668) (lf 1585320401323032608) (lf 3490121) (lf 103366241173668)))) (node (node (node (lf 1089541) (lf 12819341499) (lf 130307497435301) (lf 3539287)) (node (lf 47832446984199) (lf 6778560517) (lf 132507192058063) (lf 3506559)) (node (lf 1368103) (lf 16040845519) (lf 141304224768237) (lf 16644374568)) (node (lf 16040452239) (lf 51133398294557) (lf 3211559) (lf 16644833376))) (node (node (lf 11208351879) (lf 8389107765) (lf 136904835916005) (lf 3195235)) (node (lf 51131384569877) (lf 127007486173319) (lf 141303419363565) (lf 100066027552796)) (node (lf 1333091880732508196) (lf 123709085573265) (lf 210014908956734) (lf 116560447045686)) (node (lf 132503030833321) (lf 139103322218701) (lf 3375413) (lf 2031851))) (node (node (lf 95118293049477) (lf 1135011022429847708) (lf 1007723) (lf 3211631)) (node (lf 6509830173) (lf 1794255) (lf 2023603) (lf 1597603)) (node (lf 1433763) (lf 14832804037) (lf 3260675) (lf 15302418532)) (node (lf 33538661834789) (lf 15101321435) (lf 3408193) (lf 33538661834789))) (node (node (lf 1204243) (lf 1441185969645944864) (lf 139104396091621) (lf 3252619)) (node (lf 55528894308389) (lf 13758931085) (lf 1024123) (lf 16107462768)) (node (lf 15906218125) (lf 2040021) (lf 3178773) (lf 131955623329876)) (node (lf 30239992635415) (lf 15101305041) (lf 3244363) (lf 30239992635415))))) (node (node (node (node (lf 9518817198302440767492) (lf 1396149973036613654) (lf 15504023779) (lf 3375445)) (node (lf 115460667555987) (lf 811075) (lf 139104127590605) (lf 3391869)) (node (lf 99517413531813) (lf 6376005711) (lf 16980599003) (lf 98967321215016)) (node (lf 7449468967) (lf 12765696389844770185242) (lf 3293463) (lf 15436791894))) (node (node (lf 1351813) (lf 16845889723) (lf 1062977070777794724) (lf 3277149)) (node (lf 1270064574820999186) (lf 125908377182341) (lf 1076488969238724782) (lf 100065222246416)) (node (lf 10846928735012479320070) (lf 7583965263) (lf 1153060609606910172) (lf 116560312827956)) (node (lf 7583703087) (lf 53332555702301) (lf 3408169) (lf 131956697071716))) (node (node (lf 1384583) (lf 68723570810909) (lf 136905372803301) (lf 3391845)) (node (lf 120958896808090) (lf 22012280900) (lf 8892402629997261095088) (lf 15436316700)) (node (lf 11342766245) (lf 14295916691) (lf 141304224686305) (lf 12214689846)) (node (lf 3557187603) (lf 139103053652125) (lf 3522869) (lf 16913465468))) (node (node (lf 9731956871) (lf 516151) (lf 1941613) (lf 3408241)) (node (lf 319523) (lf 6241787981) (lf 1859763) (lf 15033172003)) (node (lf 7315267629) (lf 188022797295638) (lf 3416479) (lf 16107724912)) (node (lf 1387137825643986964) (lf 1843297) (lf 3547567) (lf 1387137825643986964)))) (node (node (node (lf 1597573) (lf 135252682399922) (lf 59930162274341) (lf 3490133)) (node (lf 29139004465157) (lf 1859779) (lf 9298240007368015970476) (lf 3506557)) (node (lf 125905424130181) (lf 7449862223) (lf 2072701) (lf 116559507521576)) (node (lf 11879702695) (lf 14698569883) (lf 3326235) (lf 16644751446))) (node (node (lf 13221798021) (lf 1548349) (lf 9076870068535266394310) (lf 3375457)) (node (lf 120407060603027) (lf 1630279) (lf 62129722499121) (lf 125353990062096)) (node (lf 127005875364007) (lf 5436448785) (lf 1153060608667254972) (lf 15436513332)) (node (lf 7583703085) (lf 68725718556701) (lf 3522857) (lf 1925350))) (node (node (lf 1384593) (lf 139100906021021) (lf 1117024664621465828) (lf 3539301)) (node (lf 14966546575) (lf 745551) (lf 1007715) (lf 11274616867)) (node (lf 385069) (lf 8043744303020015894674) (lf 141304157569248) (lf 14227767363)) (node (lf 12550840499) (lf 6510338139) (lf 3473719) (lf 12550840499))) (node (node (lf 13892706439) (lf 12819325111) (lf 68727060930637) (lf 3506545)) (node (lf 1368227) (lf 7315628109) (lf 16712130743) (lf 1884195)) (node (lf 12685025453) (lf 16711868629) (lf 3522821) (lf 16913031292)) (node (lf 103366241173668) (lf 1585320401457348688) (lf 3408201) (lf 103366241173668)))) (node (node (node (lf 1335443) (lf 4228358203) (lf 1603340847750348836) (lf 3424599)) (node (lf 10182836931262867980292) (lf 5167947781) (lf 7584210991) (lf 3408255)) (node (lf 125906229436549) (lf 14966972615) (lf 1711436586065559612) (lf 15436415016)) (node (lf 16040452263) (lf 68725987057755) (lf 3326241) (lf 15033262176))) (node (node (lf 4765048839) (lf 68723570860085) (lf 9076870068535266164902) (lf 3490145)) (node (lf 33537051025429) (lf 12027664488512300269574) (lf 1657386792661942320) (lf 138548129792016)) (node (lf 8486285992611741450374) (lf 7583965201) (lf 7449862207) (lf 138550545711156)) (node (lf 7583703057) (lf 139103053766869) (lf 3309867) (lf 16107044971))) (node (node (lf 86321394720901) (lf 139100905906333) (lf 893035) (lf 3309933)) (node (lf 14899724430) (lf 1794253) (lf 2056439) (lf 12214255651)) (node (lf 1433773) (lf 186923151433748) (lf 3195139) (lf 15033172035)) (node (lf 12550824083) (lf 6376087639) (lf 3309885) (lf 12550824083))) (node (node (lf 10035389090458612408332) (lf 4094042145) (lf 110016382146554406048989228) (lf 3424627)) (node (lf 29140078370853) (lf 15906513101) (lf 17249018089) (lf 1335403)) (node (lf 15906218149) (lf 2040023) (lf 3211535) (lf 15436775508)) (node (lf 12617949348) (lf 15101321437) (lf 3539273) (lf 12617949348)))) (node (node (node (lf 2483200005) (lf 12685107355) (lf 1062977070778040516) (lf 3359067)) (node (lf 1252030384766599174) (lf 55531042086981) (lf 132507192058031) (lf 3539327)) (node (lf 30239724216359) (lf 16040714383) (lf 141304224768221) (lf 138549740404776)) (node (lf 8781505959783715618958) (lf 53332555767885) (lf 3227943) (lf 138553498501216))) (node (node (lf 13355835527) (lf 4094009373) (lf 128108608659625) (lf 3228003)) (node (lf 51131384569869) (lf 963883583311200390) (lf 141303419363505) (lf 116558702215196)) (node (lf 1333091880732508196) (lf 132506252353741) (lf 210014103650366) (lf 117659958689846)) (node (lf 132503030833297) (lf 123709890863261) (lf 3391797) (lf 16912449643))) (node (node (lf 112711552966797) (lf 1564735) (lf 1941739) (lf 3244399)) (node (lf 6509830161) (lf 1925327) (lf 2056419) (lf 14227767331)) (node (lf 1532079) (lf 120960574963908) (lf 3293443) (lf 1884227)) (node (lf 33538661834773) (lf 15101321423) (lf 3440961) (lf 33538661834773))) (node (node (lf 1543675923) (lf 175926021586976) (lf 132507057823949) (lf 3449251)) (node (lf 55528088969221) (lf 15906611405) (lf 8389615707) (lf 2031651)) (node (lf 1433647) (lf 2040033) (lf 3227925) (lf 16644735060)) (node (lf 34638307581975) (lf 17248821469) (lf 3260747) (lf 34638307581975))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x84a3e4c3c50d95 0x18ca105c20b09ba 0x9440fb42138cfe 0x73410747cb8222) (w 0x1f3e08581f68f9b 0xd523e8c4fd0a79 0x15ae325856b0c1a 0x11a43e9c299082e)) (q (w 0x191e34486468fab 0x17b43ebc6950c25 0x1f6e34a85c88fb3 0x18c43eec6890d0d) (w 0xfc43f0c5130fbf 0x1f9623983a50fc7 0x554136811f0401 0x156c2cc85b5020a))) (q (q (w 0x1c2a985590aaa 0x137427384308b33 0x14f426882028fcf 0x15b434c85d10fd3) (w 0x1fae30b861b0ad2 0x1fb61ef83dd05c9 0x1fbe0eb81d504e5 0x1a143f8c6950d25)) (q (w 0x1fd63ee86668fe7 0x1ccc39b847d0e59 0x1fe626b85268fef 0x184c3fdc6950c0d) (w 0x1ffe34485dc8ffb 0x18ba400c6830bf5 0x201634988038d2a 0x19cc26a480787e6)))) (q (q (q (w 0x19fc2e046738ae6 0x20263ed85bc8b83 0x18c4405c6890c11 0x200e4018612901b) (w 0x18e431b480f86ca 0xfcc409c5e31023 0x16fa40bc27d102b 0x19fc30548198ffe)) (q (w 0x2076133853c9037 0x27a40fc6950bb5 0x1f6c2ed48218b02 0x209626e81f09047) (w 0x14ba413c6950cc9 0x15842c3482988fa 0x161e27185288ac3 0xb442db862d0c01))) (q (q (w 0x7440f8482b82aa 0xc361868364905b 0x16e2417c22f0a55 0x10522dcc1550aca) (w 0x954295483189a6 0x160e33e85829067 0x9fa41ac1cd03e1 0x20e61f988379026)) (q (w 0x16fa2c4c5650b11 0x1dac00d483b8d12 0x120c297476b8e02 0x18e42e2483d878e) (w 0xd640f3883f8c1e 0x1832421c1c31083 0xd64422c64b0cda 0x20341fa4847882a))))) (q (q (q (q (w 0x212e12a81f09093 0x9fc40fc81f0d25 0x213e31c860e909b 0x14f2428c4670a5d) (w 0x13a410848538a06 0xe4c295485589b6 0x16de2db815490af 0x12dc413c8270d25)) (q (w 0x14ea42dc53f10b3 0xf04419485d904e 0xd34057839090bf 0x12140de84cc90c3) (w 0x212e0e6884a90c7 0x1a2a432c82304f5 0x131c2a748678cfe 0x13f428b48698922))) (q (q (w 0x21b6210877490d7 0x1a12437c7f30a29 0x99c28b82010fb6 0x99c100487189fa) (w 0x99c432820090e7 0x1ffe3ff868690cb 0x1a242d3487584f6 0x6cc0f1813f0b7e)) (q (w 0x19fc2ef45bf81fa 0xe341f248778b52 0x21e606b80d1062e 0x126c16888010cb9) (w 0x15b430d836490f7 0xf4c100887d8ba2 0x19fc30b487f84ce 0xd94441c6991103)))) (q (q (q (w 0x1344443c81d110b 0x17c243fc3d310fe 0x222e31988898cfe 0x1732446c3f30592) (w 0x8042e6c6990cfe 0x19f42ac488f8a7a 0x123a448c0070b6a 0x224e20f842302ee)) (q (w 0x16a244ac25302c1 0x4fc33488978cfe 0x108c23380f50972 0x93444a4899883e) (w 0xfba44dc1f1112b 0xe961d287e18fc2 0x22762b386870a2d 0xfd43efc7df0a2d))) (q (q (w 0x22860e181e2913f 0x7ca451c4cf0825 0xf4c1b248a5839a 0x182434485ee914f) (w 0x2b41dc83909153 0x22b624384209157 0x582457c1c30401 0x1052127c24f04ae)) (q (w 0x201429e48b181fa 0x34c11282729167 0x15942b148b581ae 0x15960e880868ac7) (w 0x22de2b3860906a9 0x7c4137817302c1 0x73445cc7cd03e6 0x22f60e984ea9177)))))) (q (q (q (q (q (w 0x22fe1aa8291083d 0x186a460c7d70d09 0x23162e888c38c72 0x582463c0fd027d) (w 0x9d43e848c983a6 0x1a1434c83f10a2e 0x15cc2b488cb8c5e 0x13f41b286130c2e)) (q (w 0x99c45745738742 0x233e133888e919b 0x23461d1809306ad 0xfc4469c81304f5) (w 0x203e40783f091ab 0x1d2246bc23d03c9 0x145a46cc74308d2 0x206413d487590ea))) (q (q (w 0xfd246ec1e511b7 0x1f7c1f848df8666 0x16b40d9814291c3 0xccc16485f50ada) (w 0x2316462820491c7 0x1452472c87f0e91 0x23a611e88e788e2 0x16b42fac6390be9)) (q (w 0x3d407e886c91d7 0xce41f9486d83c6 0x23be14c835491db 0xd5a478c81b0d15) (w 0x15b62e2856d0c1e 0x15662ad8559000d 0x156e2b4860b06ad 0x229a2b4c5170d16)))) (q (q (q (w 0x23ce1ab860f8ffa 0x131426582f70921 0x23d605580d485ef 0x3622b9c3d30ae5) (w 0x36628684eb010a 0x198a47bc2990e59 0xa643a148f98b72 0x23f6176851291f7)) (q (w 0x3bc09788c9041d 0x84e10985a891ff 0x23fc0e9822709d5 0x89e09780ef02c2) (w 0x174a2d4c5710b5d 0x74400d45af8ae2 0x240609581608ba7 0x171a481c3330591))) (q (q (w 0x22440aa45c78ae2 0x241644583f49123 0x1344483c56d03c9 0x16d62da81549213) (w 0xb42485c4cf0821 0x92c0b045fd8bfa 0x42c2e9424b84a2 0x19aa2e9c1f703e2)) (q (w 0x243631a866b8cda 0x7d2487c2990585 0x6cc463491189c6 0x245632385a69227) (w 0x179425c85710ce1 0x245e0b981f08ae3 0x76248cc66d0be5 0x22a41ac40838106))))) (q (q (q (q (w 0x2476055822c9237 0xd6248fc4890841 0x14f2490c4230522 0xe7c1aa492389a2) (w 0x15542a98006924b 0x159c30483568aa7 0x159e33685aa8aab 0xda22d5c3a307e1)) (q (w 0x18c446f4609918a 0x1a1e343886a91bf 0x203a493c0ad05c9 0xa2c15f480f87a6) (w 0x126c13188f89253 0x24ae29c853d0312 0xa2c2658313057d 0x58428e88bc925b))) (q (q (w 0x24c6199878c925f 0x3bc09588950ba5 0x4d40e6889a9267 0x45c434489b81de) (w 0x7c40fb81d10036 0x99c43a486989f2 0x8f428a493589fa 0x24e607e8140926f)) (q (w 0x24a249dc0a9018d 0x16403d493d8082 0x25062688516927f 0xfca498c2b91261) (w 0x1ea4a1c36b1006 0x56c2864945837e 0x89e2708465044e 0x13aa4a3c3d30e21)))) (q (q (q (w 0x24e24a4c34703aa 0x1a74495494b91d6 0x18dc47086390482 0x25361e984fd07e2) (w 0xfd24a7c0a9010d 0xa4444c49519026 0x243c0d9872d0586 0x1a5409685ed0e0e)) (q (w 0xccc43f86130e42 0x1ca42a18733114e 0xabc08e87270e6e 0x10a41bb837d0856) (w 0x1d2447187089133 0x238c3c6495390fe 0xddc4a989558e22 0x24cc44d812f0a86))) (q (q (w 0xafc16f82af023a 0x226e145804106ee 0xabc08e887f0e99 0x73409788b89267) (w 0x226444d87911266 0x3bc1bb82bf05be 0x13e4020828b09da 0xd3a44cc42909da)) (q (w 0xe8c479489b810a 0x31c36688b98126 0x8ac3c087910792 0xf261f385090442) (w 0x229a499c5ed121d 0x17ce2f9866d0c32 0x255e14c89538586 0x2c1a783c909d5))))))) (q (q (q (q (q (q (w 0x12040b0811903a6 0xa44449841f0846 0x3bc4ab87ab12a6 0x76c215828b055e) (w 0x10a4276812f1132 0x4621e4c12d0f22 0x107c21184810092 0x256402482aa92b3)) (q (w 0x1a542d289390f56 0x1adc3e288a70c26 0x1c7c1e483350666 0xb4c0ed80ef0f22) (w 0x10414582bf05ba 0x4b4214842b06ee 0xf2644c811d055e 0x108448f834f125d))) (q (q (w 0xaa4155802f0016 0x24be1a784ea8553 0x58408c81d30016 0x107c211851d0912) (w 0x1e1445c86c492b3 0x1b24199895692b7 0x82443c48b99172 0x93c065851f09d6)) (q (w 0x22e44ad451f81de 0x944aa851f1173 0xc6c1f3800b069e 0xb4c15489590a86) (w 0xb7408e82af0792 0x4bc1bb8041057e 0x10ac44c81db025a 0x3bc276828b0852)))) (q (q (q (w 0x243c4758912804b 0x1c443c689310f0a 0x2a4069451f855e 0x6c28f88b91263) (w 0x150c1548959004a 0x4bc0ed80ef0792 0xc6c18b82dd05a6 0xddc020828b057e)) (q (w 0xabc44c812d0856 0x9621484ed023a 0x1c3c2a188e30ef9 0xabc08e80250f02) (w 0x10a427684f9025a 0xaa61bb82be804b 0xa2c1be802505be 0x70c46740258082))) (q (q (w 0x172434a85a48793 0x1c422e4c9130a3f 0x1e3244cc70910fe 0x13c35548b991ca) (w 0xc6c18b88b4919f 0x4ac020828b057e 0x22e2472c377004a 0x132a45cc2af11c6)) (q (w 0x22640c788b90a86 0x3bc08e88e5026a 0x942168429055e 0xa2c1bb82bf0626) (w 0xddc3c844cb8082 0xabc08e887f1133 0x9626580250e9a 0xe8c265c84911a1))))) (q (q (q (q (w 0x91c04989069093 0x239604985689173 0x7a246dc8db03c5 0x11a428941e98ada) (w 0x2a4104892e920f 0x82614580d310f2 0x824360824711c9 0xafc16e831b044e)) (q (w 0x10414584ed06ee 0xd4428783e70856 0x13aa472c0250742 0x894041850d1136) (w 0xc6c145887901a6 0x1e2c041c2bf05ba 0x10414580ef06ee 0xd440ed850f07ce))) (q (q (w 0x13b41e583d311ca 0x89601284fd0856 0x4741bb83c90e7d 0x3ac47c43c989fa) (w 0xc240c484d50936 0x5ac255823703be 0xfbc29c87d108ae 0x1a6433c85130a2e)) (q (w 0x19fc31c86850c5e 0x184c30b861b0d2a 0xe8427e88a711e6 0x239418b82a88c27) (w 0xabc11286130792 0x9427e80410516 0x91c06e88e0844b 0x89c10486bf0752)))) (q (q (q (w 0xafc16e83170636 0xa2c276837d06ee 0x143c1f3842b0082 0xddc0414209804a) (w 0xa2c077837d0ef6 0x20e0ed83e70082 0xc5c020828b0551 0xaa61be877a844f)) (q (w 0x13b410482270105 0x9427e850f0856 0xddc3b84083844a 0xf4c113c37d0413) (w 0x13aa041c2250106 0xfd2112c22b0452 0x178c31c83350c6e 0x18aa114c1b10502))) (q (q (w 0x96a115c2d11002 0x654039421f843e 0x18e42f1828084b7 0xa021e4c3f50c6e) (w 0xabc2b946138362 0x1ca41be8727004a 0x972041c08306ee 0x21fc39e461782e6)) (q (w 0x153a30dc11d025e 0x143c1f3862b8952 0xea406e894d004a 0x3bc30d824b0d7e) (w 0xc0c16f8025055e 0x1dc4020828b057e 0xdf436f877906ee 0x63c434461b8106)))))) (q (q (q (q (q (w 0x73400d81350222 0x174c0fb81f103a2 0x182c1aa411181de 0x108c34582910cfe) (w 0x131c23384910a36 0x8bc28781ed0a9e 0x7cc013801a83db 0x63c0c981ed01b2)) (q (w 0xb74215815702be 0x44430d83a10636 0xb7c16983170626 0x20c0778377057e) (w 0x10a421683e70a1e 0x94276828b0082 0x13c45d813481b3 0x18c41fa83350d56))) (q (q (w 0x1a1c360868901ba 0x92c2b983a101de 0x444117861b01b2 0xafc16f82d30626) (w 0x13b407783770106 0x10a4020828b055e 0x9428783e7085a 0x20e27684f8804b)) (q (w 0x2072012c0250852 0x4461e980d989fa 0x7b613f8823040d 0x35c06a831b124d) (w 0x108215fc28b0fda 0x23c41aa442985f6 0xa64216c51b0857 0x182e1d788b88ba7)))) (q (q (q (w 0x104a30dc6950c89 0x1a1e0f3863789a6 0x91c04983af0ad1 0x200642e84b28fdb) (w 0x1a4a20dc41b03dd 0x216429c461b8c36 0x11042a484f890b3 0x101c21a485d89da)) (q (w 0xb2a434c4ed087a 0x219c324487f9152 0x226e20b851510cf 0x1292454c0f503ed) (w 0x5d406548b98632 0x23ce3ec82c691cb 0x12da47cc67f0cd1 0x19fc32449278cca))) (q (q (w 0x24be42284108c93 0x1a4a4a6c4670a51 0x13f442c46938ff6 0x216647b83588ff7) (w 0x10e24aac4690a29 0x25662498957855e 0x11a444d495b823a 0x219c28c489b8532)) (q (w 0x19b43254519882e 0x7c410e86168c97 0x23e42f8461783e6 0x67e034819e8be3) (w 0xe4c29584e303e1 0x253420b486786aa 0x7dc0f880f509c6 0x2536097820c91f3))))) (q (q (q (q (w 0x14a24aec0ab018d 0xec21a495f88fa 0xf2c30a836492c3 0x144c3fa84b892c7) (w 0x259e19b82ca92cb 0x1a4b4c4e703e5 0x13f44b245638ac6 0x25b603480d692d7)) (q (w 0x7ca4b7c15f04b9 0x64c1084971822e 0x14fa4b9c1cd0f9a 0x13cc3e64975903e) (w 0x245e48b81f292ef 0x17924bcc91b058d 0x25ee13e85e58bce 0x9c4105819501ad))) (q (q (w 0x25fe19b84b892fb 0x22ea4c0c02b0195 0x6c435a48bb92e6 0x260e203842e92e7) (w 0x1f424c2c4930871 0x13f429d486f90de 0x262626f8424930f 0x46a4c5c2990f55)) (q (w 0x96a4c6c02b02ea 0x3b44c6403d807a 0x76607881d884b7 0x129a286c4650a19) (w 0xa341a744a788c2 0xaae14482aa869f 0x4d2156c2890559 0x3bc09b413581de)))) (q (q (q (w 0x129623084a4826f 0x123a246c45f0919 0x117c248448f88be 0x46e076811a8923) (w 0x13e208cc0ed0231 0x118445c498d89de 0x11ee22b847a9173 0x11da23cc45708f1)) (q (w 0x39c093447788ae 0x4960738124824f 0x126a15bc285056d 0x116c202449b88b2) (w 0x4160728104880b 0x23fa4c7c4ef041d 0xf6418648ff89e6 0x16660728598861b))) (q (q (w 0x1a2afc55f000d 0x157400345578aae 0x8e2b78022800f 0x5522aec5b102a9) (w 0x16ec0c641558b66 0x86e2ea821a831b 0xb422b7c5f905a1 0x17fc16845b18bf6)) (q (w 0x16ee30082d08b67 0xc42168c60305a1 0x187c1c343118c0a 0x17e631183868bab) (w 0x10121c3c621070d 0x190c20245fb8c7e 0x180631e84048bff 0x1352202c6410809)))))))) (q (q (q (q (q (q (q (w 0x19dc26a46038cea 0x187e33d84d48c0b 0x63226ac67909a9 0x1a54188418d8d2a) (w 0x175634a85d48623 0x180a10dc6890435 0x19b42bc46038d12 0x181633f86048af3)) (q (w 0x15ea2fcc6390bf1 0x179c011457b8bce 0x179e340865a8047 0x15ba2aec6810ab9) (w 0x1a0c329456f8d02 0x155e34185568c43 0x16c20aac68302a9 0x1a0c30045b18d06))) (q (q (w 0x15fe33e857e8c03 0x17a22cfc67d0b3d 0x19f42fd45e98cfa 0x1e33080068bf7) (w 0x16322d9c6610b65 0x18b42af458d8c5a 0x16ee31685ba8abf 0x168a2c7c5d90b1d)) (q (w 0x17642cb45a38bb2 0xb6e16d801a8b2f 0x6a146c28d0035 0x1d8c00d42898512) (w 0xa2e145801a8bb3 0x6a147c28f0035 0xb8400d42d585aa 0x188e386801a85c3)))) (q (q (q (w 0x6a316c75d0035 0x1dbc00d46398ea2 0x18fe3b3801a8c7b 0x6a320c7550035) (w 0x1d8400d46438e76 0x196e3ac801a8ca7 0xb9200dc7250035 0x1b7417240198032)) (q (w 0x3e00782e48cc3 0x198200ac01505c9 0x1bdc2ec42e58df2 0xa3e079828e8bb3) (w 0x10122ffc0eb0bfd 0x3ac300440581d6 0x17ee07585fa8c03 0x18b2311c6d10c45))) (q (q (w 0x1b8431c462d8dda 0x18f6382863c8c73 0x190231fc6fd0c7d 0x1b6432146418dca) (w 0x194e37886528c87 0x6a32dc6e90cb5 0x23fc105401b8daa 0x19b607e86868cc3)) (q (w 0x78a33ac0fd082d 0x224233bc0fd1062 0x3ec33cc1c7038a 0x46a33dc1eb03ca) (w 0x19f60f98917004e 0x19de41d86470ced 0x3c00a80190ed5 0x18dc0f1467f8f7a))))) (q (q (q (q (w 0x1a2c2e386490c6f 0x3f423485150d22 0x1a0e27984348d03 0x16bc1014687825a) (w 0x4340e881f28d13 0x6dc234897e8d2b 0x1bde3f583668dbb 0x133c2e1864b0825)) (q (w 0x11a407e868103c6 0x1c36148835e8df3 0x1a0634084d10df1 0x13ec21c84930a75) (w 0x141440e46f989be 0x1cee12d80ca8e4b 0xccc165475183ee 0x1d6648282ca8eab))) (q (q (w 0xd623aec5a90289 0x24242b447619016 0x1d8e08e813e8ad3 0x214a3b3c1cf03e1) (w 0xcc4168476f879e 0x20405348318652 0x1234271852c814f 0x96c02c805b03ea)) (q (w 0x116425948538196 0x39409f489188ae 0xd2445548ff81ce 0x21a455c50707c2) (w 0x2a40e889058696 0x16ec32b847a9213 0x1dbc40283f092ff 0x80a4c8c395079e)))) (q (q (q (w 0xe541aa49938396 0x265e1e783f0932b 0x14242954999872a 0x265e1cc89969337) (w 0x267617d802f0559 0x19fa4cfc5f10595 0x8024d0c3e307c2 0xe7c41549a389a2)) (q (w 0x14f41f784950a0a 0x8124d2c76f0a7e 0x119c25842058242 0x3ac20986ea934f) (w 0x1fc43f449a981ca 0x1fa631d862f0b5e 0x115c22e85150f7d 0xbf401682ac9357))) (q (q (w 0x144a4d6c0cb06be 0x61429d49af88ba 0x61429f49b18306 0x194423c49b38306) (w 0x59c17489b58ade 0x115c4da49b788ae 0x6044d189b0936b 0x8420b49a38306)) (q (w 0x67e138819e9373 0x104a4ddc58905a1 0x60c10049bd88b6 0x26be22b89ae8307) (w 0x26fe07380e50281 0x10524e0c29f116d 0x3fc4dc49c38042 0x271619285fc9373)))))) (q (q (q (q (q (w 0x271e17582ef082d 0x27260fa84e30a55 0x272e22e84590a71 0x273613185050a79) (w 0x149a4e7c2ef0821 0xc2429c49d188ce 0x26f2184c3d507e6 0x98c13d49bd88ae)) (q (w 0x2756485851493a7 0x5024ebc02f0511 0x5431649d9803e 0x14f24edc00f0032) (w 0x3b44eb49dd84be 0x277e282853a93af 0x27862dd865708ed 0x274a4f1c6630935))) (q (q (w 0x6a42db49d3846a 0x4bc21849e58346 0x5432049e7893e 0x27a63c58019001e) (w 0xfcc4f5c88b0595 0x274e2f289d293db 0x27be2ed87f10a79 0x21de13f88770285)) (q (w 0x20aa4f8c9ef04f5 0x1fc429f49cd939a 0x25d64ba827e93e7 0xb1a4fac5090a59) (w 0x24540a049f7853a 0x27e6283867e922b 0x1d9a4fdc26d0b6d 0x142429449fd8442)))) (q (q (q (w 0x280624f843693ff 0x3e412084750a31 0x280e27e88e08a33 0x21d2502c00f0559) (w 0x16ea43ac3a90486 0x17f2503c3d5079e 0x18ba504c3d5079e 0x204c1f849f393e6)) (q (w 0x28361d483f09417 0x283e07880ed03dd 0x22da4f5c9eb07dd 0x5431f4a118742) (w 0x80a509c7b90032 0xa0250ac5db0fb6 0x65c09a4a178ffe 0xd5a50cc435085e))) (q (q (w 0x28761f88a1b901a 0x287e1f888050a71 0x32a510c4fd0a71 0x9c44a64a2380b6) (w 0x289e12581f0944b 0x1f52514c8050fa1 0xbec1564a2b8742 0x28be15782c2945b)) (q (w 0x16aa518c33507e5 0x66403945ab81ba 0xb741ee80d501a6 0x28ce301869680e7) (w 0x200623484fd1001 0x12da51ac47d0a4d 0x267c36e4a378cd6 0xe44b0499f866e))))) (q (q (q (q (w 0x28e64c2853e92c3 0x28ee1f8880306cd 0x1a5a51ec4670821 0x1f4444ec4fd113a) (w 0xfd251fc3a9048e 0x46a520c4b7121a 0x20aa521c1f3122e 0x14f418584970a0a)) (q (w 0x1f5c3f883650a7e 0x12040898420948b 0x13b422084f8948f 0x212606e88489493) (w 0x9621780250861 0x1082525c271131d 0x111c27c4a4d880e 0x10f4203841e949f))) (q (q (w 0x21a2529c46714a3 0x150c5274a558266 0x22ce45983f0949f 0x13b421e84070049) (w 0x13b421e84f894af 0xac4186831094b3 0x293a186c7d7092a 0x12c2188c47d0ff2)) (q (w 0x17b416447f9904e 0x24be497835894b7 0x80252ec38306ad 0x13aa52fc0e701d2) (w 0x70c0f24a61880e 0x1a0611e868094c7 0x7dc0f881d113ad 0x99c3f54a6586be)))) (q (q (q (w 0x11043af47eb87a6 0x29a63eb88a694cf 0x1d6c535c49314ad 0x1a743af890f0a7e) (w 0x10ac4354a6d9232 0x29c61d7824314df 0x7922d5c3d30b55 0xd142004a73907e)) (q (w 0x1c406b4a758a8e 0x29e608681f694ef 0x29ee20083230585 0x1d6253ec09303c9) (w 0x5dc08c4a7f866a 0x2a0e20e835e9503 0x14b2542c3df14ed 0x1a2430e4a87878a))) (q (q (w 0x2a2e2e381e49513 0xddc1aa860f0ea5 0x792307c283050a 0x1332546c6730b7a) (w 0x8bc0f84a8f8686 0x2a4e50a827a9523 0xb1a54ac1b104fd 0x99c29d4a979232)) (q (w 0x2a6e23e84209533 0x2a7645682ab0845 0x70c54fc2670405 0x229c44181109543) (w 0x220e14285430eda 0xa0c142833312a5 0xaee15d836c92a7 0x27fa551c1c30c05))))))) (q (q (q (q (q (q (w 0x5f424749ff88fa 0x2a9e2038422954b 0x239a539ca7306b1 0xcdc25b48e78482) (w 0x5ec2474aa9836e 0x2ab6276875e9557 0x1da2557c8890bbd 0x6cc25b4ab186fe)) (q (w 0x2ad611e851a9567 0x29b225ac66b0969 0x1d3c30c88c30666 0xf4c142837d06ca) (w 0x1ce4558875704ce 0x29b41bb875294db 0x201e403853e94db 0xddc3a9888309f1))) (q (q (w 0x2ac43ab8a6d0eca 0x29b43b28a670e72 0x3d42134739955a 0x299e06e827a9107) (w 0x50a39cc7390ed1 0x7541084a6d823a 0x108c540841e955b 0x10441c989d09503)) (q (w 0x2ade2a184f89563 0x2adc3b683a10c1d 0x1d7c220837d0e9e 0x254c3b2876909de) (w 0xddc3b4460f8e72 0x1d5a307c60f0ea6 0x512307c60f06fe 0x183c3b4475f8362)))) (q (q (q (w 0x254e09682108c1f 0x18e255cc1c103c9 0x1dec00a800f0032 0xefc02d80c49577) (w 0x21c41f5888e957b 0x2afe13384fd10ca 0x93c24f81b90989 0x13cc10644c58a5e)) (q (w 0x22f627988bc841b 0x2b06135826d1055 0x1f8e1d084fd0fc5 0x5cc561c02f0231) (w 0x2b1e2108ac5883e 0x287a564c4070d0d 0x27d250fc3a109fa 0x158a565c161049e))) (q (q (w 0x582566c08d012a 0x3c5094acf843a 0x19e40f24a138f72 0x2b2621f8ac88cf3) (w 0x1bba568c43d0ddd 0xa6420a4ad389da 0x1354461836695ab 0x2b5e07580e907a6)) (q (w 0xe8433986051195 0xdf437186df07a6 0x3ac07484fd06ee 0x27c24a89ba9197) (w 0x207429c839f072a 0x2b5c317869907de 0xc07486730c0a 0x1bcc36d80eb000a))))) (q (q (q (q (w 0x26fc367460587a6 0xabc47786eb1592 0xe7c2d888209377 0xd9c36b86ef1376) (w 0x1f5c1868873114e 0x18bc2d785a91016 0x3a4073863b0c62 0x1bcc36d80050006)) (q (w 0xccc302850307a6 0x26fc47582ca8007 0x37c350804f0d9e 0xc1f783f306a6) (w 0x1b8c36f833307a6 0x150c37d837706fa 0x1b9a001c8cb0e06 0x9e2001c00306fe))) (q (q (w 0x21cc13387db0bb6 0x23fa002c0e901ce 0x90c47046058366 0x97c4c746a18752) (w 0x3ac07486029197 0x1bd407188ba9377 0x39456a40e389de 0x289237ac6eb01d6)) (q (w 0x38c37f49bf89e6 0x28961bf86fe81c7 0x1bba569cad309f1 0x2b665698ad7888a) (w 0x1bec56dc4410ddd 0x173c2b388ff0366 0x2b4e5698ad90d9e 0x2b7607480e710e5)))) (q (q (q (w 0x2b4e07186d715a6 0x1bfa371c3770dc5 0x181437d4ad395a6 0x14fc1e986e28c0b) (w 0x39c43985af0d3e 0x99c51286e701d2 0x92256fc0e30dae 0x1dbc06e85bb0bae)) (q (w 0x16bc2ed869f04fe 0x39c43980050fb6 0x1b6c0a9815101d2 0x1b9c28781db0de6) (w 0x38c36b8267144a 0x12544d484ad08d6 0x1bac56985430df6 0x1b9c56f849314ae))) (q (q (w 0x16bc52f4005944a 0x1b5c13380050c9e 0x1637786ff01c6 0xaaa0a8c333096d) (w 0x13f44dd415385f6 0x172c00287030493 0x3a407186d710e6 0x13740f9400581ce)) (q (w 0x13f41e9853881c7 0x1b6e34b881c8baf 0xfd2379c3a106ad 0x4ac50049bb866a) (w 0x289618c89289403 0xdf437f4a5f8862 0x9242e54ad38dbe 0x3a40f4424995ba)))))) (q (q (q (q (q (w 0x7a600286d301ca 0x1b5c2778ad109f1 0x13e256fc6ff0492 0x1bac51586fb15b6) (w 0x3941bf86e715be 0x1b5c37f84ef15a6 0xc0f442498492 0x8f41bf86e70742)) (q (w 0x92456980050da6 0x8bc42841e98dfe 0xc040be848c8493 0x1bbc56486ea90a3) (w 0x1bbc21e86f49457 0x3a427d86730c8a 0x257c30246ef81d6 0x14ac1c988ef0dd6))) (q (q (w 0x202c2b381e3045e 0x2b742e585cf1076 0x1436980e501d2 0x180c2e588cc8c0b) (w 0x3ac07480e709f6 0x1c0c30280050da6 0x2b6436740eb83d2 0x13e2075c6ff01d6)) (q (w 0x1b5a302c4ef15ae 0x1bae37f80eb131a 0x14a42338ad11351 0x20ec32381e3045e) (w 0x6cc37788ff0b4e 0x1b3c3758adb0df6 0x3a407586d70c0a 0x1bfc00286d301ca)))) (q (q (q (w 0x79a075c1e90e06 0x1b4c07280e90006 0x159c47f40e5800a 0x1bec0d980e50b86) (w 0xabc14c8a2a81d3 0x233445383590dae 0x17143ed87d7109e 0x39c07280030b7a)) (q (w 0x3a436780050da6 0x3ac2a285430dce 0xe0f487030dfe 0xe001837d0dbd) (w 0x1bfa002c5030c05 0xc1445340038006 0xbbc17384b881cb 0x3a60e9891c81cf))) (q (q (w 0x78a001c0030dc5 0xaaa075c5670b86 0xcfc26641e9805e 0xc37f46058906) (w 0x101614384048007 0x17fa2fdc2870bf5 0xa1c30045ff850e 0x18061808aa4850f)) (q (w 0x2982012c4ed0049 0x150c18846cf89da 0x1b4e2218a008623 0x2702257c4af136d) (w 0x115c4bf46d78756 0x1b8e06e88748dbf 0xc32373c4d70df1 0x110c262430d87b2))))) (q (q (q (q (w 0x10cc26c8436898b 0xc36193830c8867 0x32617c82fd0191 0x10de1ca839f05a1) (w 0x14bc4e484e11505 0x1bae12a83c50a56 0x14bc270899d06bd 0xf1412a88331392)) (q (w 0x1bd642880ca8ddf 0x17ec2da46f98a5e 0x14e40b58189042e 0x1a744d785130fa2) (w 0x185446187dd0c06 0xc0e5809b06ce 0x62410b85b48df7 0x144c3e8853902d6))) (q (q (w 0x230c3ee869d135e 0xacc04e83690c2a 0x1ce42be857f0aa6 0x27ea2bfc00303f2) (w 0x144c3e8816b042e 0x230c3ee869d135e 0x16d237fc0030c2a 0x1a144e5851302d6)) (q (w 0x9b430186730d2e 0x1c0e00181fb042e 0xb4404b80b70bf1 0x1f7430189af03be) (w 0x1c0c29e86970d3a 0x1bfc1b282b10bfe 0x2742ac855f0ac6 0xc2bf81f90e72)))) (q (q (q (w 0xe1c05b80a48aff 0x194423b84950b76 0x5ac10b826d0aba 0x26bc28987d10a72) (w 0x1bfc3ee869d0b1a 0xd9c30a88c31102 0x7e439c86fb0afe 0xc149829b0532)) (q (w 0x158c2ff8672816f 0x1f44159809b03f6 0x1f5c3f8836506ce 0x15fe00181f90e72) (w 0x181c28b80b706ad 0xa6414d857f0d0a 0x17fc234849a816f 0x5ac26a85b90cc6))) (q (q (w 0xac40fd821704da 0x14e44e585130a2e 0x1a3c1b283670fa2 0x181c42787d70fe2) (w 0x2de00180b706aa 0xd520b5c10303cd 0x85e14c81fb90fe 0xd5c26ac83f03d5)) (q (w 0x149c2948393045e 0x163624e80248aff 0x17e628383b91065 0x14ba37dc44d156d) (w 0xbe40f446ff85f6 0xc4420f84210e07 0x2b3421b483388fa 0x214600188ef06b2))))))))) (q (q (q (q (q (q (q (q (w 0x276a43ac44d1319 0x94c297487f8f4a 0x23f41aa4253890a 0x23f63ee880b0756) (w 0xc2a9857d012d 0x70c11e8abe812f 0x26c04e809691ff 0x26761e0852c92ff)) (q (w 0x26a619f83bf0801 0x26be0c08187096d 0x12c425b81670dbd 0x70c50a8278936f) (w 0x5e456749c184ce 0x34c06280c70332 0xcc050417981aa 0x14e20ccc2030402))) (q (q (w 0x20aa4edc50307ae 0x27ee00183d707b2 0x280634885e504f1 0x28561f982e707e1) (w 0x2692495c0031255 0xc33d49a58006 0x154e00185528cf7 0x155a003c003000d)) (q (w 0xc2b145578006 0x156600185588ac7 0x16da2afc0030abd 0xc2dc45b78006) (w 0x16d600185b48b73 0x5522aec0030ab9 0xc4e641558006 0x20ae001882a939b)))) (q (q (q (w 0x29124f2c00313c9 0xc5604a2b8006 0x19e60018678948b 0x1e3a001c0031599) (w 0x1e82530c37d06e2 0x1d12541c4450896 0xdf43be4aa589da 0x21d62a18874957f)) (q (w 0x2b062af85a10249 0x197a566c55f0b6d 0xc2c159849b0ab2 0x11143d8465f914e) (w 0x1f9c1084acf889a 0x4b421f843095a3 0xcd435b4ad3880e 0x2b6600182d095af))) (q (q (w 0x166a253c4a7098d 0x14fa56dc1050abe 0xccc42d4add87b2 0xf341ca8a1c95bf) (w 0x2b8e1e9853e95c3 0x6400780150cb5 0x158c1684ae58f32 0x1fc01a830515cf)) (q (w 0xd9c1f78021053e 0x20441ab835506ca 0x1a6434e880b1102 0x2792574c3d30d2e) (w 0x9ec1408aeb84c2 0xc9415882c295db 0x283606e8a0c95df 0x79a37fc2f90dfd))))) (q (q (q (q (w 0x11cc4154af181fa 0x2bd6013814c95e7 0x182a57bc4e30a4d 0x32a305c7ed09a2) (w 0x24020bdc17d02f6 0x2406219817d81de 0x78c0f2801f15b5 0x2be60f0841695b7)) (q (w 0x2bee15980030bfd 0x25a410c5571041 0xf342fe4afd80fe 0x61424d4aff87a2) (w 0x83c09488c89603 0x29f2464c4ef0416 0xa4c5734a7d8476 0x254e27989529607))) (q (q (w 0x10e24abc11d12ad 0x13cc5694b05823a 0x2c261e987d0960f 0x512585c03b1251) (w 0x1042174b0d81fa 0xf4c05b4b0f8862 0x2745734b1189fa 0x11c44154b138136)) (q (w 0x70c0758144962b 0xe8415440eb81fa 0x21fc23484fd0fc2 0xaa616f82d905c6) (w 0xb662108ac3083d 0x35a16fc09b06cd 0x844bf42e3807e 0x7040f747e186aa)))) (q (q (q (w 0x8c411c85b89587 0x206640c8278962f 0x2c6627f839b0a25 0x2082561c0f51585) (w 0xaac2124b1b811a 0x2c7e0f08280963b 0x22fa590c0250f5d 0x118459048bf9016)) (q (w 0xdfc3cc446188c6 0xfba230c46108c7 0x1eba3ccc33307a6 0x1ee63dc84610882) (w 0x20aa505ca0b0501 0x85a590c46d08d6 0xdf4293877b0726 0x118422f846509ee))) (q (q (w 0xaa43e087b90666 0xf4c3dc83330f4a 0x1eba154c3770f16 0xaa623082a9087a) (w 0x144c22fc8f111dd 0xaa6154846288c3 0x2552231c0fd03c5 0xa641ac44659402)) (q (w 0x1dee07a84248a27 0xd523c5c1c503c5 0x19423d2c2990736 0x6a40a247af8aba) (w 0x7544a747b981f2 0x1052478c3470f83 0x277a4aac0ff0542 0x4842ac4b2384c6)))))) (q (q (q (q (q (w 0x6cc25c4b258b6a 0x2ca60d98278964f 0xfd2595c83107e5 0x5542ce4b2d873e) (w 0x98c2db4b2f824a 0xaa43de4b3184d2 0x1ef608e82068553 0x1562599c0dd07e9)) (q (w 0x4ec4574b35813a 0x1c2c2413b84f2 0x4842af40078332 0x2cde14c88b68b0b) (w 0x156254ac0df1529 0x3e42db4b39812a 0x12da59ec5bb1677 0x9e2183c30f060e))) (q (q (w 0x2742b140b98172 0x217e2a3885e967f 0x106e12a841b1339 0x273e14f89cf06a9) (w 0xf641b2830b1441 0x16cc31383b09683 0xb3e16783b08b67 0x49a313c4750a29)) (q (w 0x2d0e0a081450302 0x14e25a2c0370281 0x14525a3c52d09f6 0x12c43db4b498a02) (w 0x2d3614982d09697 0x2d3e16882b30ac5 0x2d4622b845d126d 0x2d4e11c810103d5)))) (q (q (q (w 0x16da313c2410c4d 0xac45734b558392 0x8643394b578536 0x2d662b184368433) (w 0x135c27d89dd041d 0xe741d68ae696b7 0x7c0a24b5d8122 0x117422d867296bf)) (q (w 0x3dc11c81ea96c3 0x183c04a8b1a96c7 0x2d9628182d09637 0x2d9e29f853d0616) (w 0x2d5c57d85030ce5 0x2da604682990526 0x1662410c60f1041 0x166607e81c301ee))) (q (q (w 0xec431282b10add 0x16ec20242eb85d6 0x2dae177847a8c4b 0x2db61d5839b0bf9) (w 0xb3a3c5c2370f15 0x1fc41042cd859a 0xb442d18126859f 0x2d341aa41278562)) (q (w 0x2d360ff82788b47 0x1be41dc83c71425 0xacc5ab4a138d92 0xcc0a04b578526) (w 0x3825a2cb4506d2 0x2cc413c827b0362 0x12e25b7c0f703c2 0x39c2d94b7185da))))) (q (q (q (q (w 0xb42073c3070706 0x2d12183c83116e2 0x16ec2cb800316de 0x7743394b6f85a2) (w 0x271c1c183b083bb 0x271e15982c68763 0x2d725b8c4df083d 0x10ec20f4b738116)) (q (w 0x264e04d899296eb 0x2dd25bbc4890231 0xaa40b04b75880e 0x1986154866082c3) (w 0xbda45dc2a91175 0xaa412742f78552 0x92e154824a849f 0xafa449c2a91125))) (q (q (w 0xaa444a42bf8552 0x3e154800e912b 0x6200ac2a90029 0xaa450240198552) (w 0x289e1548a26940b 0x2b2a262c2a90989 0xaa40bc4acb8552 0x232615488c882f3)) (q (w 0x5f2480c2a91201 0x724339417d8552 0x8660e482188553 0x2d5a154c5010551) (w 0x9942db46738c1e 0x6ec24f819e96f3 0x73433e4b7b825e 0x2dfe2af8b3a96fb)))) (q (q (q (w 0x3c00c80150ca5 0x42424084209703 0x3b40f94b838892 0x643114b8581e2) (w 0x13440f14b87801e 0x6bc23684b89713 0x2a9e21f8aa69717 0x78c56d816504f1)) (q (w 0x8c411c85b682cb 0x2e265c4851695b7 0x2e3604e82b306d1 0x14b402c805b0919) (w 0x11a420b448d8196 0x2e460868aa6971f 0x2e4e0dc81bd02c1 0x31c02c80ab02c1))) (q (q (w 0x5825cac24f0196 0x1825cbc27104de 0x217c246852d0602 0x32c0fb84e3020e) (w 0x9543e781f114f2 0x12360bd852c8603 0x5e23e7c0df11d9 0x4040f1485f8152)) (q (w 0x124c55448ed8472 0x2e6e55480e09733 0x2b9a5c3c015170d 0x7344a94b9d8542) (w 0x93c4ae8160973f 0x254c273868692bb 0x2dcc2b185a29743 0x4922d1c0910116))))))) (q (q (q (q (q (q (w 0xa6c5814ba3830e 0x14ea5d2c2831607 0x5c42f4ba7892e 0x2eae5cb820a9753) (w 0x2b4a002c5ff0009 0x2b4e2798ac91172 0x9e25d6c4cf0a79 0x23a4598853b095a)) (q (w 0x2ebe27e823d0a2a 0x2ec62a3833b0801 0x23d65cb88f502c1 0x12ca4d8c9b104f1) (w 0x93c2464bb3892e 0x139c10a8271172e 0x15645b6448d89be 0xd641aa808d012a))) (q (q (w 0x2ede2218ba0976b 0x28d4224847d16e1 0x2ee613a81ea96e3 0x79c0f281690209) (w 0x22bc5d1853e820b 0x2c0c2b1800482d3 0x2c0a002c29b0532 0x2e8c2a04bbb87b2)) (q (w 0x4b43974ba3915e 0x111452f8434977b 0x2efe45c843094bf 0x1eca486c90d096d) (w 0x262c20a4b9f973e 0x66c45c4bc18f56 0xe8c50d4bc38416 0x3bc45d4a1b8b56)))) (q (q (q (w 0x13bc5e2c1cd0422 0x2c2a5cfcb9f178f 0x1f9c34383198632 0x13bc10884e7088a) (w 0x1cd41b0872f1793 0x2e7e5cf8bbd173e 0x20a46fc80b11bd 0x29ac3974bbd888a)) (q (w 0x117c4354bcb8a72 0x2f3e12183af179b 0x1ecc5e8c49f0861 0x7cc125814b028e) (w 0x21c26d84e503e2 0x1dac3e181d10152 0x13c35a804d133e 0x19fa4cfc701008e))) (q (q (w 0xa644cf4bd3876a 0x2f565e786ca933f 0x37c4dd499f933e 0xc0618087c69377) (w 0x36c5ebc04f0d69 0xe4c3ce83010d96 0x2f6e1ef867e97b3 0x1e725eec29f0b65)) (q (w 0x2402180c3930602 0x52c3d9849f125a 0x11c3b581d103e6 0x225412681b9009a) (w 0x2ec2496c70106c2 0x120c33f8bb187be 0x24b4295852f0a0e 0xd62496c54704a6))))) (q (q (q (q (w 0xc344058b8d0b46 0x9f42ed85dd0fae 0x62c554427d84ce 0xc3433580751056) (w 0x1844303860d0af6 0x8fc11980bf06b2 0xcdc0db827d017a 0xa645eb839d075a)) (q (w 0xe4c49687c30d96 0x1f1c5ec83010f3a 0x1ce0598072817b 0x7cc33f814b0c09) (w 0x11c3b581d100e6 0x1c0444a81b9009a 0x19fa039c7c70a8e 0x14ac29785070906))) (q (q (w 0x1f1c2a38bb100e6 0x1d2c39c80bc80e7 0x1ce02780728167 0x14940dc84a10991) (w 0x19fc19d88f9112a 0x151c03983b3077a 0x1ad2039c7c70e02 0x1cc3e1804f12ce)) (q (w 0x23bc30689190c96 0x1ce059879d0532 0xd84059c3e70701 0x237c47740bd86a2) (w 0x191c4e78b66817f 0x18c426785631016 0x2ba4407853d0122 0x286c2d5899107a6)))) (q (q (q (w 0x62e06e83a304ce 0x9f61e987eb06cd 0x2e7c4cf80bd00e5 0xc061eb85a280e7) (w 0x1286023804d0ed5 0x1ce03987a90d2a 0x181618682b114b5 0x28d23f5c25503ed)) (q (w 0x112421048df8a8e 0x12240b0492d88fa 0x267e0c880d692cf 0x145a4e7c2f90555) (w 0xdfc039445f88be 0x140423a8af294b7 0x117c2e9817f09fe 0x14060fb822f0496))) (q (q (w 0x23642e9c90b120d 0x24aa46cc4090e92 0x105c267847507a6 0x1ce428080f5082a) (w 0x17bc57786970db2 0x1a3c46c84a9116e 0x23bc306864b109e 0x1af223acb9f0742)) (q (w 0x23ec3a08475179e 0x296c2048b9f0e9a 0x11c026865a88eb 0x8bc22f83a10a03) (w 0x13f40f981d103ee 0x13945e887948db3 0x1594125814709b6 0x11c32d80a9105a)))))) (q (q (q (q (q (w 0xe8458844e58216 0x226c272879a91b3 0x196c416822f0296 0x3d427e88d9008e) (w 0x11d452d86d90216 0x2f3c361414b970a 0x1a3c2e944e591b2 0x11a4306884f0c96)) (q (w 0x52c27246d991de 0x18f20a5c47514b6 0x744272c04d008e 0x51c21a489b83e6) (w 0x10544538403055e 0x1a5c34c86471102 0x3d41e984ed103a 0x51c21948fb889a))) (q (q (w 0x229c29f82af0926 0x99c32287d70fe2 0x113447d84cf1782 0x3d41e984091316) (w 0x11142a78082828f 0x1e7c44d87b5028e 0x92c3b38160828f 0x2fe06e80be8ecf)) (q (w 0x23bc40586310b55 0x52c0a3489b8746 0x51e0398a5b08ea 0xe8414884670859) (w 0x8bc3a084230842 0x43453c837f12d2 0x14020a5c7430896 0x10b646c87930d2a)))) (q (q (q (w 0x108c21082fb091d 0x52c1bf842c88eb 0x52e0a38073173e 0x7da0a9c1530841) (w 0x1a54272442d8496 0x51e0a3814b0f56 0x2fa0a5c55915fd 0x1ec436380bf8746)) (q (w 0x2fc3a444e58f2a 0x1392280c6bd0e82 0xdfc3f5844d088a 0x23ee0238a5e889b) (w 0x2adc272890b8256 0x225426e837f089a 0x2e140fb896903e6 0x1e82226c7eb06c2))) (q (q (w 0x7cc44a84dd1216 0x1bb41b081f712d2 0x296e2f286709217 0x23ea226c44d1215) (w 0x1d9c0f8812b09ce 0x1d14280876784aa 0x23ee37d837f06c2 0x211647c884510cd)) (q (w 0x7c40e880470ca5 0x51c08584e504aa 0x15ae2b5841489cb 0x113437d837f09c9) (w 0x1d9a272c073028e 0x2d723b3c10701da 0x19143eb830d171a 0x100c03e8847082a))))) (q (q (q (q (w 0xa641b08a5f0cb6 0x124c2184867808e 0x133c20187f10a76 0x219c477856b0c0e) (w 0x41c07a824d02fa 0x1bec3cd82990216 0x99c1b087670d86 0x196a433c37f088a)) (q (w 0x219c0f881d1008e 0x23ba433c37f0216 0x226c36448f9901a 0x28ac3338b8a9217) (w 0x28ba53cc6450c8e 0x100c51584350bda 0x29e420b841508da 0xa641cf839504ce))) (q (q (w 0x1e62517c33307a6 0x29e6477880d901a 0x9340be890b145e 0x10d2517c10701ea) (w 0x5840be84a31616 0x7c427381cf004a 0x41c0768867145e 0xd843b384450df6)) (q (w 0x3b439c88fb09ca 0x1cc0a3844d020e 0x226c3ca417d973e 0x1cc27686c706fe) (w 0x5f40a3882504aa 0x1ec41d1879882fb 0x1e52272c6c70f2a 0x1e82433c6c71436)))) (q (q (q (w 0x229a3b3c3610ece 0x1e9c401c7991006 0x2c0c2d1835a9137 0x18c44c8809b1016) (w 0x1e6413380dd1476 0x226c15882b307a6 0x226e37d87a70746 0x1e4c44d87670d89)) (q (w 0x13b43d0476786fe 0x11340be87430ece 0x51c0398b9f0e72 0x25a4291842082fb) (w 0x22b4155444d83ee 0x11c1478a9c8a47 0x112c0868695009a 0x51c039835102fa))) (q (q (w 0x1844269868880e7 0x5f62e58202828f 0x14140e48a3313bd 0x1d9e0bf81608d13) (w 0x3740c5809d1475 0x226e1e983a30116 0x58247dc2690fa1 0x7c40fb81cf020e)) (q (w 0x28aa4efc24b020f 0x11bc58a4a2f9662 0x2a761bf872a9467 0x2e7c39088d90e6a) (w 0xefc00c4aa980e6 0x2aa439b4af3876a 0x296c13f4aa980e6 0x15145de872e94b7)))))))) (q (q (q (q (q (q (q (w 0x2c4603987351552 0x13c4f680df0d49 0x1cac1e9833311ee 0x2bba352c0731622) (w 0x1cca58ac30d0bda 0x1cbc27686fb0d4a 0x1a9603987351552 0x24b420f810f139d)) (q (w 0x1fdc1888a4f09b2 0x112c204850f0e66 0x295c24989b6821f 0x1e64397839f072a) (w 0x18643eb866b0c5e 0x2c5419984090e6a 0xc7418f88b48df7 0x295c09584a50fef))) (q (q (w 0x229c157872f10d2 0xd4439a810f0952 0x294424989a6936f 0x19ac148872f14ae) (w 0x1ce44db86190df6 0x1cd408783330a1e 0x2aa45cf86a506a2 0x1ce0398b110e56)) (q (w 0x19fa087cab106a9 0xa6436c46a5815a 0x23bc3fe8b8c8db3 0xd540a384148df7) (w 0x1ff621987b2828f 0x269e5c682b311e5 0x1d024dbc2ab1125 0x38c27c49cf86fe)))) (q (q (q (w 0x23ba554c44b021a 0xefc5e94ab1909e 0x11c57a876a9623 0x2eac4a981bd03aa) (w 0x2ed20dec12d0e02 0xf6440588c3171a 0x80c37b85cb0ba2 0x1f9a57ac1c304ce)) (q (w 0x4b44a98bb70632 0xc08188428633 0xeac5b682d10ab2 0x221406c4b5d8736) (w 0x2d74442c3d90562 0x2d7614c809b013a 0x19e44d8c2691361 0x171c0f58b530206))) (q (q (w 0x1d842ee86970c22 0x69c5d94b8b86b2 0x20ac15a8364973f 0x7145cf867913f6) (w 0x124c21942b583ca 0x2ece0968bc88cf3 0xd6442381dd0c0d 0x12b6256893683bb)) (q (w 0x2ede380885f0941 0x1b2c1ffc3ff07f6 0x1cc27e87ed1783 0x2ab43b54bc98f8e) (w 0x526023804d0292 0xf641eb86250c05 0x2bd437b85cb0526 0x99c27e81c30406))))) (q (q (q (q (w 0x17942e381648c4b 0x21ac1cd8b0295eb 0x2bd43088691176a 0x189404e809b110a) (w 0x2ed60e1823d04ce 0x23222e0c5c10cd1 0xdfc5e448c9972e 0x2f3e09687b29793)) (q (w 0xd9a5e9cbc90a99 0x1d0a460c86b1182 0xe8411e88d9179a 0xe841e988c0979b) (w 0xd845d987949183 0x2f6611e88c117af 0xd43458b1b0ab5 0xe8411e857310d6))) (q (q (w 0x7e45ec8bd70ab7 0x103428a4bd980e6 0x20ec3ee860303c6 0x2d765ae845e97bf) (w 0x99c5ef85cb0406 0x1d043c981c309fa 0x1ca5f0c60f047a 0x2f645f08bcd979a)) (q (w 0x2f665e98bc900e6 0x23025f1c299125d 0x286a2adc23d0ab6 0x2ecc3da4be58126) (w 0x2f4c5ec8be786c2 0xac406f888c97d3 0x13c21b8ad70d6e 0x2fae3b680730006)))) (q (q (q (w 0x1f5c2b18b67114d 0x213c30381030d3a 0xe7c5f583591086 0x26c13383d30eda) (w 0xa64039827d013a 0x61c19589cc97db 0x14fc3b78aef07de 0x2464318887311da)) (q (w 0x202c2d785c70fe2 0x23bc30886070c1a 0x70c3b6829917da 0x1e7c13383d300e6) (w 0x2fa43a687ab1792 0x20fc53e4bd997b2 0x2faa41fc1c311a2 0x1db403980950296))) (q (q (w 0x2f5c5e9414b873e 0x7e42ad4be99792 0x2ed25f4c07317d2 0x1d0403984090272) (w 0x2fa439c8bd91792 0xcc57a869e97d7 0x23fc13e82670222 0x8f42b4808d0386)) (q (w 0x4e42ad8af58742 0x2fac03984090e72 0x2f9c5f4cbd917d2 0x269c0a54be797a6) (w 0x52e039808d06a6 0x294434b82910ec1 0xf4c13384bd0a7e 0x2fae52b84930f8a)))))) (q (q (q (q (q (w 0x2fb614888b70d2d 0x2fac528853f0296 0x12a425e83d304ce 0x2f6452b84930a9e) (w 0x1e7c5f3874d17a6 0x2fa43da8be91792 0x2f2624a882a8297 0x2f4e1d5839b1055)) (q (w 0x294a3d7c7af08ed 0x254c3d94a538522 0x134023876b03aa 0x80c5ef85ca97b3) (w 0x70c27e823d0c4a 0x2d745da462584ce 0x1d2c31284fd047a 0x1f1c3b4813917b2))) (q (q (w 0xcec33f462580e6 0x1c040bc8401015a 0x1fcc08849a99352 0xdfc31247f390d6) (w 0x2f7e225898c96bb 0x1b625f3c55b0f29 0x2f9c0394be98742 0x18940a58bbd03f2)) (q (w 0x2f840394be796ba 0x10245e64be18812 0x2ed43a04bcd97c2 0x13e25dac7390272) (w 0x1ce457a4be18896 0x2ed42ad80730272 0x2f9c5ae8073179a 0x18945de87b48ab7)))) (q (q (q (w 0x5320a5c55b0296 0x297a2adc0ed01de 0x13cc0a4462589da 0x1e742a38409089e) (w 0x24c5e041498296 0x1f9c45c8686889f 0x2eac4a9815709ce 0x1a1e3808bcf0f66)) (q (w 0x1a1a33cc2af0cf1 0x52c3ce85470292 0x1ecc22185508293 0xacc428468787ce) (w 0x1a1c0a4490f921e 0x1ecc0de85508d0f 0x5260a4868707ce 0x1644343cb9b04fd))) (q (q (w 0x2b042a981a7092e 0x19ac4668993171a 0x8ec2f285af0fae 0x40c30886070c1a) (w 0xa64421835914e6 0x1ca52fc2670386 0x1f0c52f879d089e 0x1cc09c879d0a8e)) (q (w 0x1d5257ac7690296 0x2cc57a491b9236 0xd841a881490e96 0x52656987b28167) (w 0x2c1c569819b0415 0x1eca569c7b3025a 0x6f65698449037a 0xb444c98b8d0ac5))))) (q (q (q (q (w 0xa6c14987db0fae 0x8ec53e8a730b7a 0xf641eb83ff0d96 0x113c13381c30ed2) (w 0x1fc42ce816887ff 0x16f42ab87db15a7 0x70c42181e70536 0x2c2504af584ce)) (q (w 0x3d421188ad0556 0x1bdc04e809b15ea 0x1ecc203843f07fe 0x1da409c8351089e) (w 0x1cc0a582670f52 0x1ea40de874b0702 0x2e1a883610166 0x2ce06f81b704fd))) (q (q (w 0xb420dbc57104f1 0x1a1a0dec003065a 0x179433581a7092e 0x223c34f869b1582) (w 0x15642ca8267103a 0x172c34b816887ff 0xb9c29884b0889f 0xd5411c860316d6)) (q (w 0x59457d865905a2 0x2e341b4800316ae 0x1f6c33588c30bb6 0x4e410185cf0ba2) (w 0x99c0e1814b0a1e 0x202c41d83d707b2 0x12c20b2c073011a 0xb9c29882c30be2)))) (q (q (q (w 0xb441aa860305de 0xd8c0018b030bfe 0xf640e18165013a 0x1cc046880b07ae) (w 0xd5c14985b282cb 0x202c0b284a186b2 0xf5c1ec814b0a1e 0xb0c0de897882cb)) (q (w 0x264c5c683631606 0x172c2f786150406 0x70c1ec83d702ca 0x26ba0b2c26700e6) (w 0x5a4560869b0cd6 0x155c2ce8267119a 0x173c48c82ca837b 0xb441aa82e7037a))) (q (q (w 0xc40581c3000a 0x21f40de42e7812a 0x4e417383270562 0x99c37b809b013a) (w 0x140c2278073012a 0x2542ab83ff0b3a 0x27403981c30272 0xb9e13386f70136)) (q (w 0x29f41ac8bdd06ad 0x2e721ffc83b1016 0xbac1b4444f853e 0x230c53e835906ae) (w 0x172c2e8883b1016 0x5a2175c1c30406 0x2be413c453195d2 0x6042f2864708f2))))))) (q (q (q (q (q (q (w 0x2b0434f8697029e 0x2334298839f02d2 0x99c0a5850f0272 0x155c2ce80030cb2) (w 0x23404a827d013a 0xe7c5b3416980e6 0x230c34f8355114e 0x172c2e885af1016)) (q (w 0x1dbc34989948a63 0xc133853102d2 0x5a6039827d013a 0x2ca2b8ca8906cd) (w 0x174619c80df102a 0x40c2d7855715a5 0xd6442186110c0e 0x9f404d809d04ce))) (q (q (w 0x16e45708b2a8be3 0x2e2a301c23904ea 0x113c26984d103ba 0x11ac5cf41c7838e) (w 0x158c2ac82d10b6a 0x8e411885c702d6 0x113c1ac8a730c22 0xabc56487b283bb)) (q (w 0x157c598444f86d2 0xffc33381dc8d0f 0xf2c5db41c7838e 0x77604986cb0782) (w 0x1a4e3ce814b00e6 0xf5c13383ff02f9 0x2f643a581c307b2 0x52c28780730d26)))) (q (q (q (w 0xef433f417d8ed2 0xa644bc43ff8766 0x1e740ee836310fb 0x1b2c1e08a7a83bb) (w 0x29cc306823b1232 0x5f2447c79d06b2 0x5f60a5807303ba 0x77613082651599)) (q (w 0x10e20bec3d302f9 0x2f643a549af9252 0x18742d78aa114f7 0x2a260be807306ce) (w 0xb9e039809305cd 0x19fc24184c50f65 0x1f0c5d889a907ba 0x1da45ec874b05ce))) (q (q (w 0xf040be800b0e02 0x1e7404986cb0296 0x139c51c44c580e6 0x1ecc12f84f312a6) (w 0xd945e782af0416 0xd6430387d70fe2 0x133c5d149a98532 0x14bc2ce8467125e)) (q (w 0x8bc2d787f10aae 0x29cc30886070206 0x99c0e183591086 0x1e743b483c10532) (w 0x158c5b383649087 0xa7c15087d70fe2 0x8ec53e8a730b7a 0x27404d88430d96))))) (q (q (q (q (w 0x26a43a581c304ce 0x1da40a580730272 0x1314544817d0016 0xd841a8838082fb) (w 0x131600184368543 0x6f20b4c29902d1 0x20c424a8add0b9a 0x1cc09c8395086e)) (q (w 0x17c22e6c56304ce 0x9845bc45f18532 0x5f605e817c84c3 0xbae1eb826705d5) (w 0xa441c98b710291 0x202c4be835906ae 0x1d2c1e5844f0c2a 0x52c0be87a90016))) (q (q (w 0x143c039869305d6 0x27e2227c14b0ed2 0x210e5d888df067e 0x24be3d484010292) (w 0x130c5cb831f01ad 0x112423e833b10c6 0xecc1de867f0292 0x1ea4380897d125e)) (q (w 0x2eea0a4c74b0796 0x4142e2884f14ba 0x223c14d855f0b36 0x70c04e809b0d26) (w 0xf2c22783630292 0x2c3b480730272 0x5263ce814b02fa 0x113e0e182670ae1)))) (q (q (q (w 0x237c26685091725 0x1c04224847d1086 0x29ec3b482e68ae3 0x8bc06546938292) (w 0xa440168a731087 0x3d445684230556 0x1ecc57a8407087e 0x1ea43b4813906a2)) (q (w 0x218e03981c30296 0x8ec211829114e5 0x1b2c203843f01ea 0x1a4c43187b315ea) (w 0x1da409c85710f86 0x113c04d809d0386 0x1ea40a48a7b0f3a 0x52c005807302fa))) (q (q (w 0x24c2b68a7c8017 0x5261c983c10d96 0x1cc53d81c30016 0x2e05e879d0296) (w 0x139c0e98bd102c1 0x2f62798b97042a 0x2c0a5854517ad 0xcdc1c981fa82fb)) (q (w 0x13c32d86ad10be 0x11c0b28299009a 0x1d5c37480930d86 0x1d041e585430f36) (w 0x52c2a2807302fa 0x2d40b2456d8016 0x150c3cd809d038e 0xf5c1ec82eb0136)))))) (q (q (q (q (q (w 0x1d5c0be87410ada 0x52c287800b0a8a 0x2c0c539416580e6 0x26c0b286c30476) (w 0x1d5c2b682eb013a 0x1cc0e183d707b2 0x1514287817d0e82 0xb9a0b2c00b0296)) (q (w 0x101c29141c78eae 0x2a0c07a8793154e 0x1343ca8af514be 0x1e6c3ab813906a2) (w 0x1bdc04d809d0a86 0x1d040e3854504ce 0x1cc3cd816502fa 0x52c00585430a8a))) (q (q (w 0x1ec20bec3d302cb 0x71e1b087491766 0xb9e0278bb30d61 0x71a175c00b06c2) (w 0x148e0a5800b0a86 0x1f5c31787cf05d5 0x5940be83670a46 0x15b602786a685d7)) (q (w 0x1f5c31787cf05d6 0x5940be83670a46 0xb9c31787ce85d7 0x2c6c01a83650fae) (w 0x18bc3e7856d06c2 0x2c6c01a83650fae 0x2c2a181c705cf 0x1cc0be81650296)))) (q (q (q (w 0x2d5c446452385d6 0x37c03e89ed15c2 0x13c02386b10ca6 0xd845d9817d02ca) (w 0x594199800b009a 0xd4581456d8c1e 0x27b4446807d15c2 0x1a9c32180df0c0a)) (q (w 0x1340be804f008e 0x71c2b681650666 0x183c0a5800b0a86 0x113a0e3c2eb0a46) (w 0xbae03981c702fa 0x27b4446899116ad 0x13c35980df066a 0x99c04d860f02fa))) (q (q (w 0x150c1758165038e 0x14c2227c14b0016 0x18140de85cb000a 0x26c00181c30666) (w 0x5f4175809d0c1e 0x4e40e3826702ca 0x148e2278073012a 0x148c227891b02c9)) (q (w 0x17342aa85ca8adb 0x15b40dec29b037a 0x5f40b281390666 0xbac04d809d0c1e) (w 0x148c2278073038e 0x2ef41bf879482cb 0x2c1e9816502fb 0xd5419685b2838f))))) (q (q (q (q (w 0x5940be800a85d7 0x2b3c4c6874482fb 0xaac20f444f977a 0x11f402684d9078e) (w 0x1ec43638be10622 0x113c0b487a11506 0x52c0058351177a 0x1cc307809302ca)) (q (w 0x243a0b4c17d038e 0x185430c880b1232 0xb9c1b345238532 0x1e8414c8b150a46) (w 0x1cc307874517be 0x2c0b28bbd038e 0xb9e0b4817d0666 0x99c2e8804f0d61))) (q (q (w 0x5a40be81c705ce 0x5a60058165177a 0x71e39c88750ec9 0xa64173c5630bfd) (w 0x15b65398a8d0536 0x113e0058165089d 0x24b22b8c3d30be1 0x2ef43d08be109b2)) (q (w 0x16cc5de87b08b67 0x26c2b88af501ea 0x4e4227827d013a 0x71c0b4816500e6) (w 0x5f41e9814b0016 0x16ec0b18a2e8297 0x1e641cf83951192 0x2c54303880b0c62)))) (q (q (q (w 0x2f7c3d0829906b2 0x183c5de86f10e8a 0xf4c0b481650016 0x6f20b2c14b02fa) (w 0x9f448d809d0136 0x4e40be83d30666 0x1ce4039814b02d2 0x24820a5c16503f2)) (q (w 0x3ec2cc416581ea 0x5f6462836682d3 0x21020dec37f0e25 0x1e4a0e3c0fd0532) (w 0x229a227c79514b2 0x16f428187d716ae 0x15b60f28a730ada 0x181c2d7821902d1))) (q (q (w 0x1a5c3b741698c22 0x10dc1aa80051606 0x3ec17381688433 0x18442e381e503ce) (w 0x84c0a240fb8386 0x14bc233867482d3 0x1822109c39306a6 0x24a2173c1210566)) (q (w 0x128c3fb403f807e 0x67443c88688ae3 0x166625281970336 0x13e404184ef0e89) (w 0x173647c83ee8b67 0x202c21b86310f31 0x229c15988510006 0xa641998b150a46)))))))))) (q (q (w 0x17c619a82ca8a47 0x1e822ffc80d06ad 0x2112302c441088e 0x181439786098532) (w 0x15c42cc46438882 0x1a4e5128a188b33 0x122448f89d7083d 0xc7406988f50152)) (q (w 0x101c21e84a3063e 0x24a40cb8868863b 0x295218ec31d094a 0xc7618e81331786) (w 0x71c18fc4d3108d 0xabc08e8868838f 0x1f5c2b383650282 0x353c5bd0b86))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089819494550180372486),(2,8458027273703626737075312581033990),(3,6287759922768338584462920419164164),(5,1116985623434682453),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,810728206269186100),(17,15975186632399684468741),(18,9187550532977523703905),(30,113260906021007),(31,117661570228367),(57,761166616981053492),(65,140754200363239),(75,19949194611137382822494212),(83,1270064574820999191),(89,1441214009675595793),(91,37783433291900095187034167),(92,11806195456741503901717),(94,72846340961463739788607650),(95,508962289740324893),(100,923346238124040346),(108,210015110283319),(113,16577372324),(114,1540284404713791567),(115,61147003104703471915626179280941482012),(116,9224227824150620070045),(117,3726512549107098583081),(125,56660493503357983322069972143925510150),(130,762659319474213650280250245124),(131,846776247426293922),(135,7221379695507296363305155833798724),(136,1720443783642538039),(140,810742502202318980),(141,1026915284316102788),(146,1324083581899038726),(147,17614096576439003012277370320161398790),(154,819750800968704134),(155,1035923583082487942),(157,792375319181330021054232731685),(163,7220787910596360421648615935868950),(164,76473708689117273135685682),(165,92915846799445),(168,1657386792662081584),(169,70126147164364328347664516),(170,1769972931565568044),(176,102266259734690),(178,102767254987942246268313620),(180,194067023863844),(181,11363649242107861958661),(188,999920074428227738),(189,130306893258909),(190,3468379729264902455318),(193,11437229051170506792998),(197,17614319707706769028872414080620707846),(198,124825649438156246720233486),(204,93702007797182400056147986),(207,8781474434586324025489),(219,4169450593402741030960),(222,136900472733736),(227,30528513198035831756193812),(236,837769598330101906),(238,262463237929061735117369688068),(244,116561924366501),(246,2287643989510319243286),(253,50583239786564),(258,11437229051169969717255),(260,136903425441876),(261,12752183462),(262,1040435979809603750),(265,59155838735741774290433435736448770069),(267,55531511914576),(268,555397317154968035344075855998478977220614),(269,126035017979635242799349786),(271,1135011022027194523),(274,1108009767241474203),(275,16710811732),(276,3579082714453471658001),(277,12950091770787864870978),(292,1153060607592603709),(293,851279847053607069),(295,1139514621251829917),(297,9445872508950931742893),(301,125355601207437),(304,1819512527802261548),(318,53332152868886),(323,26374602851),(324,887298196832829572),(325,896305396087570564),(326,950348591616016516),(327,124804368744580),(336,136354474942549),(340,1860055372157902903),(341,116561924366468),(342,125358017388676),(346,2256089379072458247671270724044488087185123899027335839748),(347,1468220762757849094),(349,9076798001593970188423),(351,1013422079700615325),(358,12839492374438441771036),(359,243207025671061508),(360,15053020595190753755202),(362,923326993851793540),(364,71335183677961894102401192),(365,932334193106534532),(367,1540282755446136851),(368,986377388634980484),(369,122059146903687),(370,119860593524899),(371,3209981194295509696519),(373,3791295482581694333130565232032389671166689308),(379,633901471333153050184327233708),(384,56494339991511816412573418473323143174),(387,67798091991571342324599619614803509296),(388,14094897806459651350560),(390,227056735150159),(392,1139547611097506012),(396,8892375605649509638313),(398,42041886280972734444650171220211548317),(399,3726625146244474109972),(423,981902380739747986),(451,15495814512753783824410),(466,37783433354953239219011661),(472,7221399462647764378350742264905756),(484,3579082725449863135264),(511,1139547060267884750),(514,27112800355),(525,626473226339342519792901177501),(532,8560320698774472663204),(533,209463139803204),(534,815247201072857245),(537,1071984270166769830),(539,123314344747336099095494722),(550,9482765992151152500900),(551,1153058408837709920),(559,4612235513113439019068),(560,4612235516962333753429),(561,11363649245956354228265),(562,37783433377473434231472176),(570,76171182117838041390612644),(571,13429734148748914294828),(572,13429788193594314162220),(573,13429788191944442740780),(582,626472017192121420791814570141),(583,1135039063399170220),(584,1135037413527748780),(589,1648379043718479918),(592,56494705102122083274512521021310074900),(594,131957436039342),(595,596758434119235748101247860910),(598,114852565098909483380678705),(599,37480722203630075017445425),(602,15680241429891399680048),(610,2150175606465360032561456377667590),(613,29319845709414272392757277),(618,1535760461839237140),(626,106394327599193818026139733),(640,72543814137963673228582966),(646,138555311210682),(649,186923755413524),(652,37783433323425291303231529),(655,2548009),(657,2292174759029923264003905579032597),(664,67796935876890053435602026464333545534),(681,1751936540138848260),(682,229254349103124),(683,1769950938648330244),(684,1787965337157812228),(685,127555161366691),(686,1751958533056086060),(687,1823994134176776196),(688,3318039),(689,1842008532686258180),(690,115460868882579),(691,3481897),(692,4612100396326377136148),(693,3726683706236051423268),(694,144295842228706905887293505390315246338054),(695,14352044320389790793794),(696,131407143362742),(697,563003285574426694),(700,3481873),(701,3547409),(703,633901773896640259143288258580),(705,3252503),(706,122406174453919455710953476),(707,1153060608666992819),(708,3350807),(710,75264524646616316440600673),(711,3350811),(715,3350817),(716,616566683931880379306450010294),(719,3252519),(721,6896281735733863683899087871188998),(724,3547433),(725,1585320400987529245),(727,3547447),(728,14499618272979467206722),(729,140754200363062),(730,1783483730447679532),(731,1819512527466643500),(732,1842030525603495980),(733,14942340130748496445506),(735,34155880916661281571020838),(736,3023157),(739,3547445),(740,11474383776134128279590),(742,3726679203736405581904),(744,508960090515554321),(745,940942028867029695485570678852),(746,15237560095721850101786),(747,1720443784515035223),(748,80273342496875),(754,3547457),(755,3187055),(756,3252551),(760,180326417072145),(761,180876173041734),(762,3514697),(764,1153060607526084765),(765,26643038307),(766,14610298737421724516418),(767,4169401060405587648532),(768,138554573168781),(769,263407994123709837732882790018842788530753029989056532),(770,136905372803172),(772,9445872479811255705685),(773,68725181423645),(775,67),(777,1441184868859117585),(779,1135012121605980316),(781,3137893),(783,237502699683890),(784,3219821),(785,756685010740740136),(786,75264155684703894810968198),(787,1711436586065633325),(789,141304157438065),(790,1026900988382969956),(795,107605761626495690752827428),(796,954843394345042004),(798,1134987379439861884),(799,1080944183911415920),(800,963850593599782998),(801,633901773859769370366926561332),(803,3416421),(804,3449189),(805,3481957),(809,126453636186244),(813,1008886589873487968),(815,6936861416568941764677251146858500),(816,127006345191596),(821,3481969),(822,107605761626495690282967060),(825,32039855025580842439712786),(826,13134568224770857803817),(827,15385039458423552778281),(828,1044962118283944007),(829,51177427936563469212387987541813526534),(830,125356473729192),(831,136354073264332),(832,563012082606710825),(833,8560329705973257527462),(835,32038969473756369778688004),(836,495449839241748535),(841,4990064567963310287404147288637574),(842,125906229469331),(848,4612235510914549547037),(850,1117005970977038491),(851,765122208434063158605150232612),(871,9224493560170953719986),(873,9076883578782177681577),(875,1878069770868924493),(876,563012082607030357),(877,228706606628919),(878,1657393389933207569),(879,307042076661112988414421516332),(881,563017030140674077),(883,14094443002827449352254),(885,9445872502353392214173),(887,9445872501803636400285),(889,1531292599292960788),(890,8855504633851362640029),(891,423386197889835030),(892,77380587588826833874288797),(893,3726656681889508024327),(895,1153060606586691772),(897,121510263562405),(902,120960574963781),(914,210013029621815),(924,1491011),(925,8412706192894945697949),(936,8412706192895818137757),(938,180327491051588),(940,436899746759082016),(942,238047488974884),(943,162730472669201),(944,229253879201812),(945,1333157302144147492),(947,102266125434927),(949,136349240836228),(951,210013231210558),(957,1062975421309026341),(965,1387177408666705956),(972,1585329197751697495),(978,1531292599561445461),(983,277331515939669825596911108140),(988,162734499274793),(990,1396207697866973206),(992,115461003124883),(996,1139547059999383580),(997,99517413433477),(998,135252682399925),(999,1585329197751713809),(1000,210015110283326),(1001,486444291267928100),(1002,4612194980716792684580),(1003,3383639),(1004,2810185),(1005,3383607),(1006,3416445),(1007,1589839396126556220),(1008,56494056017969719496631726209790828565),(1009,4612172460519766794272),(1010,37783433323428041827393568),(1011,1071984270166614182),(1012,1589822349669490710),(1013,139100368961693),(1014,563017029335293981),(1015,105015374364819),(1016,3383679),(1017,4612122918174616682551),(1018,3121521),(1020,1724940787072729168),(1021,4612194985664729186352),(1022,1117023565042466982),(1023,3121473),(1024,4612194985665198800944),(1025,508960090381541446),(1026,3137889),(1027,4058720597062372016160),(1028,2548021),(1029,3416405),(1031,436899747228860448),(1032,3514721),(1033,2892097),(1034,1445708813008764960),(1035,29319919473862673959354400),(1036,169878707732528),(1037,3449173),(1038,210014908956727),(1039,3137857),(1040,243207025469734916),(1041,2629943),(1042,16577429685),(1043,3137905),(1044,9445872508951536042172),(1045,262470492037476332793191841836),(1046,12617949331),(1047,1153060609606778941),(1048,123314603042287727034376258),(1049,76473745654669071571763412),(1050,12617965749),(1051,194067963445280),(1052,3579091732649252093984),(1053,3416373),(1054,9445872508949925167261),(1055,436895896790540317),(1056,3136252766445698842644),(1057,120956816293949),(1059,3726683702386619613204),(1060,436895898468261917),(1061,139100503318685),(1062,210560637861920),(1063,3514709),(1064,56494340006370119198547019447044317190),(1065,5132043909859618731993148339495057),(1066,14161469606),(1067,1153060609606516829),(1068,12544812889799286751252),(1069,4169459608299785142320),(1070,136905372786913),(1072,9224371956933029240979),(1074,270246217567748128),(1075,8486511165990670868500),(1076,1121523316177813670),(1077,208915598639164),(1078,51180065060858213260039120084116324393),(1079,4612235516961863745596),(1080,4612100382582146220070),(1081,170427993702438),(1082,1139547611097129129),(1083,279249567927812128),(1084,1008923977631383694),(1085,277332120402534598015944507438),(1086,55531042029588),(1087,1026940575633997924),(1088,3449175),(1089,1062977070777794597),(1090,68725315854391),(1091,549490837424750647),(1092,3449161),(1093,2892105),(1094,436900846270726176),(1096,202317723689008),(1097,76171182117838041390874820),(1098,1139514621721690274),(1099,3449129),(1100,138555176222806),(1101,2150185511194673953719777109450773),(1102,210564866080828),(1103,37783433305410893599178784),(1104,1387141674270367780),(1105,1603349094557589540),(1106,12282405028),(1107,188022998622278),(1108,12617949221),(1109,139102919516317),(1111,1396149973036736550),(1112,13134536697924198768681),(1113,4501442454832206561312),(1114,122058005921934),(1115,229254349103172),(1116,131957435981998),(1117,135252212621474),(1118,9224412492627606724791),(1119,126039224602988905170174037),(1120,4612122915425703395350),(1121,3514711),(1123,10920927384338698674214),(1125,136901480038463),(1126,170427993727014),(1127,117659086274576),(1128,1531277205324603421),(1129,194067963543584),(1130,3579091739246321958944),(1131,1387177408264028180),(1132,563003285574426679),(1133,2287666510258040504352),(1134,2287666510258040471572),(1136,37783433305411993916112928),(1137,508960088904769574),(1138,990895283725705373),(1139,1711436586065731629),(1140,14020088513050473570349),(1141,2695465),(1142,1387164214124494893),(1143,186923755470933),(1144,117110270566547),(1145,23018913860),(1146,8191178623127905386653),(1147,1026919676791791668),(1148,194070581051477),(1149,210015110283311),(1150,1878069772278210637),(1151,563003283426680870),(1152,71939646596761015184359593),(1153,180327491051590),(1154,118209446625427),(1155,14020088513050473963612),(1156,118209647976595),(1157,72541305065487437975445589),(1158,1589832798251384880),(1160,138001327235236),(1161,10920981453922841731110),(1162,196265577332772),(1163,12148162733),(1164,3481929),(1165,508960089911623700),(1166,9224227824150620029085),(1167,9335097462319832473764),(1169,210013029646387),(1170,1531277205324800068),(1171,1855545176266244144),(1172,117661570228358),(1173,115456917283212510005674028),(1176,122056327979150),(1177,1855538577518755910),(1178,563000534983172128),(1179,1711436586065690677),(1180,1333121018595975206),(1181,120958896808083),(1182,117661570228391),(1183,7674638263315883761806),(1184,1711436584052031539),(1185,29319919505397767626555414),(1186,8892267487367984693388),(1187,963862685744357416),(1188,9224480046622218576019),(1189,1481739806299201574),(1190,9076838520244908998831),(1191,115460667580563),(1192,1445708812874547232),(1193,127005875388585),(1194,13134536697925339521029),(1195,9076870067985173766183),(1196,9076838540034976899143),(1197,9076838540031285583911),(1198,9335043388884110295197),(1199,9445872513900143747260),(1200,1108013067185963143),(1201,228713384566854),(1202,37783433377477284535599152),(1203,9335119980315284979874),(1204,15235195044),(1205,4612194984565083340848),(1206,122058542801041),(1207,1135011021691650204),(1208,125906229543045),(1209,136349105922089),(1210,495447640218402848),(1211,127006345191605),(1212,46733942358036),(1213,1950092727538810912),(1214,14899667119),(1215,215421516141055859897210675204),(1216,990895283188768901),(1217,9076870068535266418886),(1218,9076838540037124833391),(1219,210015110414398),(1220,1130533264211607716),(1221,1135032458745126981),(1222,140754200363191),(1223,136901949841586),(1224,436899197338763296),(1225,1396163717401862163),(1226,1531277205727518788),(1227,1585320401255530525),(1228,1585320401255964704),(1229,1153060607593251003),(1230,9335178530961348853917),(1231,122057670385806),(1232,136354408882380),(1233,1720545485649223727),(1234,4259921469269469317458582917785848017274126380),(1235,47833319661575),(1237,208924121587772),(1238,8412706206641659805853),(1239,609138438938087858917432672390),(1240,1720550987703746607),(1241,210013029539887),(1242,307042983687519092713074475052),(1243,623994323909329235074583462020),(1244,13134568224769045602309),(1245,193520556802065),(1246,195720251220004),(1247,127005875388591),(1248,270246217769156630),(1249,13134536697922051022853),(1250,119687567288490562035482690),(1251,180325745983495),(1252,9445872497403912167588),(1253,25636462686),(1254,7748142940296344128765738736795692),(1255,136901412257846),(1256,1153060609606778989),(1257,238052656504864),(1258,114861087508179586625601596),(1259,108312969494662),(1260,1333088032240345093),(1261,210014103625815),(1262,210019539697758),(1263,815247201408401565),(1264,2271899778577775274351287710793772),(1265,1837530228068040750),(1266,1819512527466668073),(1267,74357830281905344559374511),(1268,981902380337037398),(1269,436900847076114500),(1270,436900846270709792),(1271,176479804309566),(1272,549490835746947104),(1273,194071185047614),(1274,1139540462862303419),(1275,180326685523973),(1277,262472003526792244406432153644),(1278,16845856949),(1279,9445872508951535780027),(1280,209461126332464),(1281,4612122919274463854624),(1282,1026940575633998021),(1283,14942340134597927993410),(1284,14610298741271156064322),(1285,3579091739246187642912),(1286,1585335794821480477),(1287,12617949347),(1288,1878069770600489028),(1289,633901773527669415401592061980),(1290,1585320401457225760),(1291,209460992016416),(1292,609136625549358428175966994566),(1293,436896998315237396),(1294,3579091739247865233428),(1295,4612181467719021535264),(1296,210015110414430),(1297,990904630581108881),(1299,815249400767201437),(1300,194072191680574),(1301,68623687457153195983484295811760111660),(1302,130307430326404),(1304,1585320401456857105),(1305,2535581007852476998544656895000622),(1306,9445872513900143747292),(1307,1914091971422060592),(1309,3579091739247999451158),(1310,1603411766250586180),(1311,4612122919272450531357),(1312,34156213124709237045723168),(1313,1026920232789540996),(1314,262470492037476332793527459884),(1315,8892375604550803300525),(1316,140754200436967),(1317,136901480038575),(1318,1062977070912282788),(1319,1139547611433148645),(1320,1121526065091354820),(1321,1121523316177084485),(1323,1121527164602982497),(1324,140754200355045),(1325,202864056467488),(1328,1744982),(1329,1387141674270367764),(1330,8117526774614171492486),(1331,1441205211233746973),(1332,227055661408326),(1333,1121523316177100897),(1334,162738928484393),(1335,563000536661000252),(1336,68725181546525),(1337,3136252770294190981140),(1338,9335137992517187502225),(1339,122059683774639),(1340,4169419077553211760725),(1342,1387155418031472669),(1343,436899745953480721),(1344,70126147164355531113824388),(1346,123708951216303),(1347,9335178530960543547549),(1349,1950091627557437460),(1350,4501446939737518915604),(1351,77380144848956864352092305),(1352,12148162621),(1353,2287666511357552099350),(1354,1441205211233591313),(1355,28521840708),(1356,210014909087799),(1357,9335137996365948010660),(1358,136901278040116),(1359,170427993702422),(1360,170427993726998),(1361,1878068121399910453),(1362,136905775038518),(1364,1153058409173917865),(1365,1135039063399170237),(1366,135252212498579),(1367,2695489),(1368,235852022906965),(1369,1657386792661942313),(1370,1711436585126035509),(1371,1139547611433148648),(1372,1387207095547764756),(1373,981901280825409620),(1374,1013422626637562001),(1375,136905304703060),(1376,19948973304261589440970756),(1377,103366240133157),(1378,584377824689863841435209760933),(1379,71335183677961894706446504),(1380,1040457421293019305),(1381,76473265944715673285705885),(1382,262463237744553761983627837444),(1384,9076870068535266042022),(1386,1603336999258464292),(1387,1134986279256858705),(1388,2150158272886700134584118252052486),(1389,1819512527668027438),(1391,4169459609949992108080),(1392,3579078225700204052500),(1393,1720435537305329726),(1394,1008926177124515936),(1395,262470492037476332790507159556),(1397,14905446627756126642217),(1398,122113314174699270299787296),(1399,1477234009930588228),(1400,11363649242107862130708),(1401,1013431426018943123),(1403,1153060608667254963),(1406,19949194611138482535448580),(1407,119687567288493311217205314),(1408,1648379043718479921),(1409,262470492295739758674184388614),(1410,9076870067985174806567),(1411,1071983720276615337),(1412,1720443783642538046),(1413,14362984647),(1414,1333121018596032553),(1415,9076870068535266394247),(1416,1117016417478754461),(1417,2150158273491163044391432973639684),(1418,508960090045931588),(1419,1842030525804879918),(1420,1711436585126027349),(1421,3136189716049103593478),(1422,71335072983978957992132740),(1423,11806154924345126027285),(1424,2292182188181463838263381710028846),(1425,25636487227),(1426,17613609726801645310645872814238875652),(1427,1657386792527724585),(1428,1441214007326769193),(1430,12986944723789992796192),(1431,32038674249289998237229062),(1432,222108462866476),(1433,1585320401323032605),(1434,119989097627488584571437060),(1435,229254953140309),(1436,119989023840511190087385094),(1437,122105418945716624359235621),(1438,17614319690372888063741565640026431525),(1439,123615875086332472095555588),(1440,1720563082533199951),(1441,10921796579616067190790),(1442,12618906059738542538759),(1443,115461750888668854173417566),(1444,1711436585125773371),(1445,13577884562641187070032),(1446,11806186453391546572823),(1447,2150158273491163044394182490865668),(1448,208915598762037),(1449,1387164214124453908),(1450,14905446623357811671084),(1451,262470492369558261266127536146),(1452,2150175606465360032561454028734468),(1453,1720513058647195742),(1455,1333091880732368901),(1456,27716837426),(1457,1387137825308483604),(1458,15053097165180512075842),(1459,1010274528383776625181474701374),(1460,562164084189114598562163914559529102254086),(1461,13429788191944442880044),(1462,119688268305299409180672066),(1463,2096693379371758614168947812032345172057605238488412946453),(1465,262471398990104467994314973190),(1466,1085497268072390852),(1467,76473302878739515617616004),(1469,1085494516071653521),(1470,125356607971496),(1471,17614319630945720442027993338986151940),(1472,126458468614348),(1473,1085493419445690537),(1474,1482915),(1475,981897982156013608),(1476,114859316620739711664037924),(1478,188022327271431),(1479,13134644792563807584292),(1480,1040457421158785193),(1482,9335043388883439165585),(1483,105015642783906),(1484,202326179454993),(1488,1044962120432017577),(1490,32039855016569794759639046),(1491,1720442135448633391),(1492,122060555919507),(1494,210013365452862),(1495,1000371018179327175831755505717),(1496,1139543211977179343),(1497,1121523315171057833),(1500,11363478105321082462228),(1502,140754200354985),(1503,609139043437913678974176051366),(1506,16510279861),(1507,16711606453),(1508,2292187139941215088357867306467372),(1509,945861454095721041457677320244),(1513,2535563671855448907461402672087084),(1514,1116978477884285013),(1517,1117016417613070540),(1519,1153058409173934249),(1521,486444291670581268),(1522,436896998315434013),(1524,563012082607071317),(1526,210569697919061)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695783,get4 s2695783 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695783 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x71e07e8299038d 0x9260f582490cd9 0x1e8a12dc25b1221 0x1f641b2466d97c6) (w 0x2ec435247f7858e 0x274090817c8d4b 0x20361d186ca82fb 0x108a422c4971055)) (q (w 0xfba42fc41f16ee 0xb940b048638c62 0x1424012849f093a 0x120c24284df0a0e) (w 0x22b62428160911f 0x137c28489e70a5e 0x223c29548c58a56 0x2f2464c3930a5e))) (q (q (w 0x29a205ec24f025e 0x13cc56848df855e 0x2b402f867e921f 0x79a488c0c70196) (w 0x3a40b049219246 0x9ec40f892281d3 0x257a432c26710ca 0x11f426b84d9158e)) (q (w 0x1082496c4470a86 0x14b20b6c2d902da 0x14e2497c5070772 0x26a624986070fe2) (w 0x1f4a4fcc1c70c09 0xe4c30287d381fa 0x28962338543131a 0x138c3788b97131d)))) (q (q (q (w 0x11042428a250a56 0x2772512c543131a 0x23bc303820f0fe2 0x13ec1e984ef0f42) (w 0x14bc294839309c6 0x150c4c68441144a 0x28be08e8938944b 0x9c433b820b0b4e)) (q (w 0x1bc43638299049e 0x2f94512822f0f42 0x1cbc2a1898d0882 0x28962a1898d0882) (w 0x119c44788570fa5 0x70c3a348578a86 0x2bbc4e381e310a2 0x19342f785c7109e))) (q (q (w 0xa6420b86770c9e 0x78a327c73901fa 0x10dc2e3856b09a6 0x271c42885630c22) (w 0x19dc22b85ef15de 0x1ce407e82990c9e 0x92327c08d012a 0x137c27d88ef1352)) (q (w 0x215c29785290726 0x2bbc49548578a86 0x1fc45b085f509f6 0xe4c322864d0a56) (w 0x3f41e987d3082e 0x1fc440e49a98532 0x13ec47787450c0e 0x119c29785290726))))) (q (q (q (q (w 0x8e442b89a99352 0x12a40e3864f03be 0xd5a42bc3d30a86 0x47c32f4a3981f6) (w 0x1f5c3f888730a7e 0x86430886070b5e 0xc0c51c80950006 0x14ac1c983b910fe)) (q (w 0x99c3d184a9111e 0x20f41e981c302fa 0x26c2a18be50d8a 0x163443f421984fa) (w 0x864294892f09be 0x1d0c362883d0f42 0x2f9439c854310ae 0x77c11c89a88433))) (q (q (w 0x27e430283d30c9e 0x150c25482190882 0x163632781c68433 0x10dc15888f3114d) (w 0x26c2b6800306a6 0xf4c0e1817d04fa 0x1e8430280828adb 0x150c10c822f0b1a)) (q (w 0x124c08e84328433 0x248c29f82af10e6 0x16bc3eb87f1114e 0x99c1e986110c0e) (w 0x163446488ee8b1b 0x1cb42a1872f0882 0x47448a810e8c9f 0x9421984df0806)))) (q (q (q (w 0x93c3fb849f055e 0x62c4bf86bb01fe 0x163404e809b10b2 0x1cbc22083d304fa) (w 0x1cb447b87210c9e 0x1ce410c86d50e62 0x2f2087c543144a 0x150c04140bd84ae)) (q (w 0x62e3ca80838882 0x7a2087c10f06fe 0x137c20f84210dfe 0x111c23e854312be) (w 0x8664968a4e83d3 0x110438b410f821e 0x2e1a327c543131a 0xe4c181852b0a0e))) (q (q (w 0x163404e88ef10a2 0x1c642a1883d04fa 0x20fc35c82990e16 0x21ca42bc64f0e12) (w 0x2740018ac10a62 0x2344a3826704fa 0x93c539817f012a 0x1c641b08857045e)) (q (w 0x70c14c870b0da2 0x193c384883f0d72 0x1c1c0de87170882 0x14c410c87148a63) (w 0x271c428410f821e 0xa642fa884f15de 0x197c3ec8aee8433 0xf4c29c892b0932)))))) (q (q (q (q (q (w 0x22c426984cf11da 0x86434e85c50c9a 0xa643b487bb0952 0x14c60e3808d012a) (w 0x1c0446287010179 0x2f627983c10a8e 0x58418b812f0871 0x141c28484010cfe)) (q (w 0x121426084bb09be 0x1c0441e852f0a56 0x12ee27983c10a8e 0x271c2af85a11685) (w 0x8bc33b85a70bde 0x25414c80fd0ed2 0x12ec0fc81c7011a 0x1b2c298879d017a))) (q (q (w 0x150205ec1c70126 0xec4166849b04ce 0x23bc3148663099e 0x192c42780031162) (w 0x1a5c2e185c5138e 0x19dc0f1817f0bde 0x1da4287822f049e 0x1b2c14c80fd0e02)) (q (w 0xb360e181c70126 0xb3441e86a5018d 0x151c25480bd0e96 0x1b2c298879d0782) (w 0x2f63d981c70126 0x23415982b116b1 0xd641aa88a7012a 0x1a5c34c880b1102)))) (q (q (q (w 0xf1c2638493168e 0xa4401782ab05e6 0x107c210816d04ae 0xd4421d840705b2) (w 0x1b2c3d983d308fa 0x1da43dd879d17ca 0x1cd438e80bd0f52 0x10ec3d942cd821e)) (q (w 0x7ac07a84210763 0x8ec1ab86110b8e 0xe4c1e086cb0126 0x11f44af882909be) (w 0x12ee2a380bd0f52 0x28d426f83b105b1 0x1ea423e83c104ae 0xb3425d8547017a))) (q (q (w 0xec608787350e3a 0x1ecc260c43b1499 0x14842bf80f50a63 0x151c05e87a908fa) (w 0x5cc29845218976 0x148451a850904b2 0x151c05e87a908fa 0x1cd436580930976)) (q (w 0x43c38e82cd0762 0x16a43eb8b44817b 0x99c58d410f8006 0xec65cb8660859b) (w 0x12ee4e5861b1379 0x1a7c08e85a91225 0x14862718b5b0422 0x47c489851f115d))))) (q (q (q (q (w 0x2d341b3451f84ca 0x16f441d87d70bba 0x157c56d81e30b7e 0x70c07e81b302fa) (w 0x28dc30c45318a3e 0x10dc4188367092a 0xf4c30780031636 0x18545a2457f872a)) (q (w 0x22045a245a18b4e 0x16fe34f86990b52 0x16fc29c84971791 0x105411c8231099e) (w 0x15fc2d086470cee 0x6cc1a9839f072a 0xf4c07e84bb0a62 0x12ee04a808d0c1e))) (q (q (w 0x19dc2bfc5dd04f1 0x157c1688adb053e 0x183c04680950006 0x4842e48aa08b7f) (w 0x99c28f85bf013a 0x5fc41545bf8366 0x259a30dc3030b93 0x2e5c07446298a12)) (q (w 0x149a074c52d0912 0x19ea327c487078e 0x2dac25a465f84d2 0x287432888310c6a) (w 0x15742dc860315c2 0xf4c287826904ea 0x12d611882390c1e 0x28722aec59914ad)))) (q (q (q (w 0x9d42dc8495086e 0x183c1e98239096a 0x1b7a25ac26904c6 0x2acc25982e985d2) (w 0x124c52b87448b33 0x173c2b3813c8c07 0x157c56d811f119a 0x24349413d8366)) (q (w 0x14ac314852e8cf7 0x171c55c4629849e 0x97c3388743131e 0x8bc0db8b270ada) (w 0xccc293852b08ce 0x6cc3d1860f0726 0x2c9a352c1c70bfe 0x1a6c297866b08ce))) (q (q (w 0x138c4df8b5b049e 0x26c24a8b028fb3 0x9f448d817d10b6 0x1f643a181c304ce) (w 0x6cc1c983950d4a 0x1bb43d385ff0666 0x183c1e981c70f46 0x2f940e38a590d8a)) (q (w 0x1f6627d882e8d4b 0x171c1868b631055 0x19c433282631053 0x119c1178b27036e) (w 0x20be0d985270a56 0x2b6c04d829b0abd 0x15b413e891b02fa 0x138c52587450386))))))) (q (q (q (q (q (q (w 0x1bc4314817f105e 0xe4c1cf83950f5a 0x183c3d885ff0666 0x1b1c0e383d30f42) (w 0x1662352cbe50d4a 0x18342e3866b16c6 0x113a2ccc1b30c22 0x1a961bf81c70d4a)) (q (w 0x10c421781331251 0x16642504831894a 0x9e241fc3d907ae 0x18442cc85e50a6e) (w 0x5cc21248518366 0x24ac1818a1290af 0x133c0f188ed045e 0x1714326841509a6))) (q (q (w 0x3f414c82190d3a 0x1e6c1e98a590f4e 0x223e30780930f6e 0x2c6a25dc4bb14f1) (w 0xd541b38b690386 0x18bc159880b0fae 0x183c3cc88030c62 0x17cc4e3479987a6)) (q (w 0x2c5416880030566 0x1e641a9839f072a 0x183c25d87a30be7 0x2941eb83869007) (w 0x156411882d10b16 0x171c2d081e30006 0x11ac26984cf0606 0x2b94308880b1036)))) (q (q (q (w 0xee447787d30ad6 0x2540498393078e 0x3f43cb860f011a 0x29640187930532) (w 0x1f5c2d08b1b06cd 0x3f4303880b070f 0x23430780950a62 0xc9c18689328b17)) (q (w 0x8bc10947d38562 0x512109c6470cee 0x162c47782130b4e 0xa6407e87970366) (w 0xec2109c8030f26 0x16fc37c874104ae 0x2943e9821307ae 0x200c37487970f26))) (q (q (w 0x12ec3624213911e 0x296410986c30d92 0x17ca109c6a50126 0x1ec43ca87ad0c1e) (w 0x84e1bf86a50426 0x246a2c5c4fb0a4d 0x296438a45f38532 0x1c6c38985f30d4b)) (q (w 0x84c38b821306fe 0x1c4c29186a49007 0xdfc38d870b0e32 0x84e10988030e2e) (w 0xe544e38aef15b1 0x240a352c353073e 0xd541f783cd16ae 0x202c44488110d4a))))) (q (q (q (q (w 0xccc33386690cde 0xc742ae43cd811a 0x295c37e880386c2 0x222c184488f8f36) (w 0x14f4495827515de 0x134c26788ed03c6 0x1a742e2864d082a 0x1e9c07e82990432)) (q (w 0x2f9436487b1111e 0x1edc3b2879b07a6 0x20a210cc2130a8a 0x19c4332826304d2) (w 0xf4c0d9815110b6 0x2cc40db43098666 0xec40b181b78dbe 0x16ec56d856d0e86))) (q (q (w 0x1bb41848497092a 0xccc0d9850f0f46 0x183c2ff839f072a 0x1fc44e54765838e) (w 0x6cc0a883090cca 0x295c3b2430987a6 0xe7c1ca83090926 0x6da3b2c60f0bfe)) (q (w 0x159c3b141b78b76 0x2d8c5cb85c30416 0x1d140db816301ee 0x2b6c2b687650de2) (w 0x116424b84950b76 0x17fc1cf83950612 0x6cc287860f0666 0x276c25041b7838e)))) (q (q (q (w 0x199440587f1061a 0x1d7430843098cce 0xa4407a83590ebb 0x12cc2338a510842) (w 0x6cc28780b50612 0x101c21e87970eae 0xa4c4ed882a8ecb 0x1d843f8830d16c6)) (q (w 0x199413182690b8e 0x12dc42d86710cce 0x1a9c0f547a38366 0x10f4148842301ea) (w 0x1a5c4ed46a7880e 0x1a9c1ac87610b32 0x71c28787a3064e 0x12cc2e081ea8d4f))) (q (q (w 0x2944211846701ea 0xf5c2cc83590522 0x1b0c11d86a707b2 0x1d5c0d9850f0eca) (w 0x1e4c203843d0f2e 0x4fa2ccc1c7036e 0x18542d4880b02ca 0x45448f41658c3a)) (q (w 0x64c16d88b511ea 0x1ba406988790152 0xc5e18d83170082 0xa6c5b186df0569) (w 0xd6441d866b075a 0x21442ee85e106ae 0xc5c361823b04f2 0x5941b283d70a6e)))))) (q (q (q (q (q (w 0xabc0208929023a 0x124c24a842f0862 0x13b421e84070b32 0x1d5c0d9850f06c2) (w 0x15140db87930f2e 0x74c4c74165838e 0x1e5215acb9702c2 0x5962a281b702ca)) (q (w 0x17dc2f680f7021d 0x1a9424a86df05a2 0x2acc25c839f072a 0x6cc28783cd0f32) (w 0x43e25d83330c1e 0x43c4e588271121 0x14b2087c1b307a6 0x9e20dbc22f0a42))) (q (q (w 0x19dc2ee85a10d0e 0x6cc233846d036e 0xe1a0dbc0fd0f2e 0x6dc33a86450c8e) (w 0x14c43ca874109da 0x1e5c307808d012a 0x1024052829901fa 0x6de049810f0d86)) (q (w 0x16402e896100a1 0x5ec29680cb09be 0x25f41d884f7049e 0x16fc3a084ef0f2a) (w 0x2940db83cb07ae 0x1e5c37484090fa6 0x1514049810f0d86 0xc3424a8926814b)))) (q (q (q (w 0x58c16c41b7864e 0x12cc19684670dbe 0xb32186c1b31566 0xd941b3853f0566) (w 0xc3433287d70fe2 0x6cc0db860f0a1e 0xc9e2d48142859b 0xabc08e83650c3a)) (q (w 0xb34249842f0862 0x21a2166c4070366 0x22041b282af14da 0x276c34f86990b52) (w 0xc5c49443878366 0x124c21784310082 0x101c1668387062f 0xd843ca84ed087a))) (q (q (w 0x43c3c980930d86 0x183c0498b6e859b 0x1f5c33885a90bca 0xc743a043cd8cca) (w 0xabc1b1842f1542 0x10f427686e906c2 0xcb416144bb880e 0x22241e682930976)) (q (w 0xc3433886690b5e 0x183c287843d080e 0x1e4c04986c30f2e 0xb341eb81b3036e) (w 0x8640b2810f014a 0x101c18b82130a8a 0x1e4c3ca84ed087a 0x24c08786c3014a))))) (q (q (q (q (w 0x15141b0821902ca 0x1b4440140a58426 0x5963898a570d72 0x1c5a10cc1a715b5) (w 0x17cc0b2c71502ca 0x84c2a2871317ca 0x592166c0a50e36 0x1c4c5f282cd0a46)) (q (w 0x29438c870b0e36 0x2162052c2130a8a 0x2cc44d241658812 0x544593849708da) (w 0x16ec3f8866b0c62 0xe54303860d1016 0x1cc453c8165073e 0xf4c0d981b70e46))) (q (q (w 0xc7435d41658666 0x99c40887210b56 0x124c0a88adf0cde 0xd840b2872d14ae) (w 0x1cbc1e981b30daa 0xec439041658e66 0x28ac2f642138daa 0x84c0b18b310eaa)) (q (w 0x84e1e987230e62 0x2d7c166c8eb0ea9 0x84c13e897f061b 0xe8c1cf83950b76) (w 0x1c8c398829914f2 0xb3a109c1b3036e 0x2d7c45383670566 0x199413385a90fae)))) (q (q (q (w 0x124c0a88adf0ce2 0x594109872d14ae 0x1ccc39783d30366 0x84e1e0862882cb) (w 0x29438381651539 0x2bf42d48b5e814b 0x85c1658b730bee 0x2f405241658532)) (q (w 0xc5e40a8280814b 0x2b2a07bc0f703c5 0xc762798b97129a 0x20fa1e6c81903d5) (w 0x211456f44bb8a1e 0x17fc25a839f072a 0x8c411c81b707a6 0x124c18484b2896b))) (q (q (w 0x9c409782bf0872 0x26740748467090e 0x13cc20383c10a1e 0x5d402e8b1c8613) (w 0x1474065805f80be 0x26fc109817582c2 0xd4418484e30a12 0x1e741e0822f0e02)) (q (w 0x2f43e181b3096a 0x8ec36587bb0ed2 0x1c740e387a9080e 0xd3a290c0a50e6a) (w 0xb2a042c085071e 0x27ec48c8293065a 0x12ec25084970c1a 0x8ec0db850f07ae)))))))) (q (q (q (q (q (q (q (w 0x71c25a82310472 0x140c36d438f8366 0x3ec1ac84a1000a 0x99c0be86f70136) (w 0x143c290874b0386 0x71c25a823b036e 0x2f43e1838f0366 0x1eec3b487350e3a)) (q (w 0x3ee05287b3014a 0x125c41784e3137d 0xe7c1ca874b0c52 0x15443d186cb0726) (w 0x2f9419985ff0ada 0x1da43dd83e707a6 0x1f0c0e387a90e02 0xabc4c289da871f))) (q (q (w 0x1fc442783650942 0x7942de85c50fae 0x93c09789bf0382 0x101c0db850f0612) (w 0x248c0f2430989e6 0x176c2ee87f11076 0x93c0ba44b584f2 0x138c28489bf0426)) (q (w 0x1da43dd83510612 0x101c3e181b30e02 0x1b2c1e081c70f52 0x1c7407d838f0f3a) (w 0x5d605280bd0e6a 0x5d41eb88510941 0x71c3b487bb0a1e 0xe3c3e181b3036e)))) (q (q (q (w 0x29439a871d01f6 0x21406a4175817a 0x70433f84eb07be 0xd440a483b3077a) (w 0x214116414986c2 0x2c9a116c1d3117a 0x1f5c33583650582 0x29f453985bd0b86)) (q (w 0x8b40b089bf0382 0xd4429684670912 0x149a116c40706c2 0xf7433f848707f6) (w 0x13ac04280d507be 0xc26279840706a2 0x964148848910ad 0xc240e081d314e6))) (q (q (w 0x1c041b08149045a 0x13cc0e387a9080e 0x5d425a825f016a 0xe3c3ce87c30366) (w 0x2f439a871d01f6 0xc9c3084149814a 0x16ea12cc357045b 0x2cc412c839d075a)) (q (w 0x8540b0811d02c6 0x5242718509137e 0x1da43dd84b504be 0x5d427981b70e02) (w 0x2f43e180fb0366 0x52605287350e3a 0x2e5c1e684890ef5 0x14d42bf425984be))))) (q (q (q (q (w 0xc2653e8a8d1076 0x27ec2d284970319 0x4740b181431662 0x7144df821502c2) (w 0x21418482250382 0x96406b80d500c6 0xa4414985bb080a 0xf2c1eb885106b2)) (q (w 0xd4427981750292 0x1da43dd850f06c2 0x1f0c0d981b70e02 0x3ec0e387a9080e) (w 0x29405e87350e3a 0x99c40c81e480c7 0x18c3d941498386 0x1cd407d81490e96))) (q (q (w 0x2943e1871d0366 0xaf421a4063817a 0x20c402e876b0266 0x137c27189bf063a) (w 0x13cc1e08701133a 0x3ee22a86f50152 0x8bc06380cb06c2 0x1f0c087879d0782)) (q (w 0x4ce04986cb0e3a 0xfec1388a770cfd 0x14b429580e9090e 0x17a074c3c10e02) (w 0x26fc10981610a3a 0x1daa0bac40709c6 0x5d4074418d8086 0x31c0658701015a)))) (q (q (q (w 0x101c11280e98782 0x31c04284f30266 0x43c3ce83c1045e 0x24c365871d0f86) (w 0xb9a099c35106c2 0x4f609e8175813a 0x4f43a581330f65 0x1da43dd81df03c2)) (q (w 0x25405e87c30e3a 0x29439a8063011a 0x31c07d80ca8267 0x2ac07440fb8782) (w 0xf041a880c701f6 0x19dc4b180d681d3 0x10c414c82af033a 0x1c7422a87a9086a))) (q (q (w 0x19fc1fd864e81f7 0x43c3ce83dd07be 0x26fc27180930d96 0x1b40ce89ae827b) (w 0x4f406b41df80e2 0x4bc24680fb03be 0x3a412b824f172e 0xf04380836109e6)) (q (w 0x24c365810f0f3a 0x2d9a074c71d0f86 0xb1c16580e7065a 0x202c444866b06aa) (w 0x178400180050fe2 0x2742ed85dd0bbe 0x70c13389c104f2 0x1eec28780e90e96)))))) (q (q (q (q (q (w 0x6dc099808d0ed2 0x2f43e1810f0366 0x1cd403180930e3a 0x7344b840e7814a) (w 0x3ee27989e681d3 0x2bf204bc60f012d 0x2e144ef410f8c1e 0x41e50781068267)) (q (w 0x2c8209ec4571465 0x111c419425988ae 0x6560ca81de85cf 0x1a2205bc4fd016d) (w 0x110c18c41df84d6 0x49e15981268613 0x24aa18cc28516cd 0xa0c183431d9396))) (q (q (w 0xc9e26c848c860f 0x20b2002c2830009 0x24516428384aa 0x13a41af841d14ca) (w 0xf140f884e30a5a 0x1bba1c7c25503ee 0xa14093439d8dd6 0xc664e58318824f)) (q (w 0xc9a183c891060d 0x954412432781e6 0x293c26c82e6875b 0x3741d18a1c85cf) (w 0x212c43343cd8d7a 0x101604187450106 0x1b2220ec90b0f35 0x29e2246c79b1436)))) (q (q (q (w 0x15743a187510726 0x1d043a2836104aa 0xf4c1e684bb8e92 0xdfc2028bc70e82) (w 0xeb43218ab6879b 0x10162a181db04aa 0x163228ec08310ce 0x1e9c289860909ee)) (q (w 0x14a2290c2550f36 0x9c27b811b02ee 0xf4c56f8493004a 0x1d7428944f784ce) (w 0x14840d984f70f26 0x7c407a84e309ce 0xf3428e82550fd6 0x107620e87a689ef))) (q (q (w 0x1b1406e88370b55 0x6cc13385f30a43 0x140c12c8be28a47 0x14fc29e8497099e) (w 0x14c628986070fe2 0xd8c0a38ac30405 0x8cc05d853110fa 0x192c13c827f045e)) (q (w 0x184430685e50b5e 0x1e4c36182990a26 0x10740d981b70a46 0x1474133860f09ee) (w 0x29ac56f4147879a 0x258432d44f787a6 0x45c44781b309ee 0x10f427687eb0506))))) (q (q (q (q (w 0x16a43b14523880e 0x2074249869f0862 0x108c281838701ea 0x10f42768291174a) (w 0x2740d981b7080e 0xe1e13386f70136 0x202c13c80bb06b5 0x25d434f86970bca)) (q (w 0xabc3fb45358a7e 0x14d4249842f0a6f 0x10f42768267070e 0x2e921c3c1b3080e) (w 0x1f6c3eb8993171a 0x108c07a81450b4a 0x12da29ac1b30522 0x183433584b305d2))) (q (q (w 0x9fc11f80bb06b6 0x1d842ee42e984f2 0x64c43c42e985d2 0x10449481350636) (w 0xba4249842f0862 0x1b0c1c383d70a6a 0x6cc0db84f70f2e 0x10f42038523091a)) (q (w 0x143c27681470812 0x99c0fc860f06c2 0x1e820a3c3cd0a3a 0xba63d887950be6) (w 0xa0c08b80430ca5 0x37441b435b8fd6 0x1ac41ad86c709ca 0x6cc13383d30ba2)))) (q (q (q (w 0xba43ca835b8f62 0x51e1e6851d028e 0x2554423811f16fd 0x1344267850510e6) (w 0x51e1bf814685d3 0x14c407a87eb0839 0xac42678505108e 0x1f5c3f883650a7a)) (q (w 0x6f21c3c5130c0e 0xa641c341bd87ce 0xf4c041855d0e2a 0x51c38583610e26) (w 0x6f41e6826703f2 0x2940a38717028e 0x14bc28488ac828f 0x19b20dec24f0a56))) (q (q (w 0xe1e0a5845708b6 0x2ecc3d643cd8896 0x12361b0814b0e8e 0x2a8c1e986971395) (w 0x117422d87310f2e 0xdfc0a3848d0296 0x4342268aa888b7 0x51c22d83cd070e)) (q (w 0xe1e1ee8bda828f 0x51c3dd800b00c5 0xf362798bc480c7 0x25b447a445b8f66) (w 0x26fc3d9445d972e 0x18c22d874a891b 0xd841c044b3828e 0x192c174881c8703))))))) (q (q (q (q (q (q (w 0x181c30685af0fe2 0x12de14c85130c22 0x2252272c1470541 0xcfc37f84c3093e) (w 0x130420f81170556 0x11f42a3843b080e 0x147619182ca867f 0x16d40bf889503e9)) (q (w 0x255407a80f90ab2 0x70426981c9082a 0x192c38087690f76 0x14c614c85130c1a) (w 0x1ee420b82f108f1 0x18842ab80ff0046 0x14c410040238b52 0x1504158849b030e))) (q (q (w 0xba43f8806306ca 0x2e34011865d0f76 0x16bc4c986070fae 0x183432584b304ce) (w 0x1da414c85130c22 0x80a011c50f028e 0x8c43e83630a62 0x18442d7899300c6)) (q (w 0x181c3eb8b8d04ce 0x8e0a385130966 0x8c178c00b0e39 0x1eca011c1470f76) (w 0x8c3d4833f867e 0x1394031870106a2 0x10ca011c1470f86 0x124c15783630f7a)))) (q (q (q (w 0xba43d9853b10fa 0x192c4c98b8d096e 0x11542d787d70fe2 0x1844303860d0e3a) (w 0x102414c851300e6 0x99c0ed87690f76 0x7f40a142e98952 0x1a7c34b85a9000a)) (q (w 0x26c5d28503103a 0x1613386f7013a 0x28ac0fdc32d03f5 0x106c36580bb047e) (w 0x47421c843309ba 0x13ec28182010926 0x2074491853f055e 0x1fc413f827906ca))) (q (q (w 0x181c2f285af0fae 0x1eec00283590c22 0x6cc0db82670ed2 0xba43d487b3080e) (w 0x18c25984e50046 0x2e944bc4005828e 0x7f604d809d06c6 0x128413f80bb04f1)) (q (w 0x1f6c40585db06ae 0x7ec4fd432d8b96 0x106c36580bb047e 0xabc24984330dce) (w 0x9fc13c83690a76 0x181c2f287d70fe2 0x47c5d283590c22 0x13440e4811d0242))))) (q (q (q (q (w 0x264c10182070382 0x141eb81fd065a 0x1da43dd850f0f66 0xf9c17487a904ce) (w 0x6dc03184b309ca 0xbc40a380230366 0x352002c1470f76 0x20ec4904023815a)) (q (w 0x3f42d385a50fe2 0x13bc5e280a480c7 0x51e33b85a68177 0x147c489858515b5) (w 0x1b1c44d87a083fb 0x183c3a284050f5a 0xb9e1a882e70106 0xba63a184bb0a01))) (q (q (w 0xcd431f80430d65 0x14b41c989eb0666 0xa6c271811b02ee 0x20b408781f1003a) (w 0x76c05a82550fd6 0x183c0b24177813a 0x116429081b30666 0xccc0d9885b036e)) (q (w 0x2740ed8177083a 0xba41e982670dee 0x954429416585ce 0x17441c986b90d46) (w 0x1c541338a79017e 0xf4c0b2871b0e12 0x16ac35e416585ce 0x54433784bb1022)))) (q (q (q (w 0x5de3a486030366 0xd840bb855d06b5 0x5dc2ae871682ef 0x5961b082e702ca) (w 0x169c4c98b5f012d 0xe4c37d88b70b96 0x76c05a82550ea2 0x2e413f41778532)) (q (w 0x2e345b988ee8173 0x176c2ee87d71016 0x1e4c0bb86c30172 0x5de38987970c1e) (w 0xa6e13385230f29 0x674173c19b10f1 0x47443484311172 0x113c22680f5027e))) (q (q (w 0xd842768407087a 0x177c44b87950812 0x5dc14d86c30172 0x62c3cd81b3036e) (w 0x594389874104ce 0xa8400280a50176 0x2ee1668144814b 0x37c19c89510165)) (q (w 0x95439d89c882cb 0x2cec2b541778782 0x17720c5c4d30392 0x67605c8b73166e) (w 0xb1a14dc37f0149 0xcf420042a1974a 0x1ce418086f6859b 0x39c3d942e983f2)))))) (q (q (q (q (q (w 0x2eb420a40e78536 0x169c2d286470fe2 0x32c12d899c85e3 0x151c12a83c10dea) (w 0x5de07380a502ee 0xa6c07386090f51 0x1c44cf84c884b7 0xffc1fb83fd0a4a)) (q (w 0x96c44a849f014a 0x1c614d870101ce 0x1ad42fb80db12f5 0xc062008a750a3a) (w 0x137c0c785370871 0x120c29384c909ae 0xa6c052838707f2 0x25cc180432d893e))) (q (q (w 0x1b2c038832d14ea 0x99c3d482990e3a 0x5dc0528b7d0e96 0x39c12d8895045e) (w 0xb1a038c29b0e02 0x16bc48c820306c6 0x168c0c586110c1a 0x1c41ec83d716e6)) (q (w 0x1eec12d889502fe 0x269c2af82670e02 0xa640738b7d0e96 0x22c04887a90e3a) (w 0x1da400281770d96 0x1c614d87b30536 0xa6413389a70339 0x62e5be874a8123)))) (q (q (q (w 0x1da43dd87d30122 0x5dc36580e70f52 0xa6c38e81b3000a 0xa6c03880918f86) (w 0x1c42a3809080e3 0x1002038c29b014a 0xcfc05e4091870e 0x294038870106a2)) (q (w 0xcf433f40bd8536 0x45c24380610122 0x55c4e4852f0196 0xf0410982550bf2) (w 0x140c2d140618e02 0xf5c1b182a08123 0x2e3417480910a7a 0x1f5c3f8880b1112))) (q (q (w 0x2e42ed85dd0bbe 0x24622d874b04ce 0x6dc03086cb0116 0x2f43e181b301ce) (w 0x1da43dd80a5000a 0x186038829b0e3a 0x14f4165850305d5 0x16b440587f10bea)) (q (w 0x845af85a70b4a 0x2e60db86f712fe 0x173a02fc48900bd 0x80c59380bd8cd6) (w 0x10940e0833708ce 0xb44bf81f50d6a 0x1da400e811700ae 0x10e20bbc0b503b6))))) (q (q (q (q (w 0x35c0cd803b075a 0x5dc3b5806d0262 0xd44203805f02c2 0x2a406580710e02) (w 0xf0412a80c70156 0x1d2c13380b90796 0x39c0ed80b51096 0x1c742a387c30366)) (q (w 0x141f387bb0ed2 0xa6c05280610a1e 0x24202fc29b0f66 0x6cc3b487bb036e) (w 0x1842a387c30e3a 0x1b2c04580e7014a 0x16002829b00be 0x52a02fc0a90185))) (q (q (w 0x14030cbbd0f5a 0xccc3fc89ca80db 0x11643cb87b707a6 0x150c002814b08ae) (w 0x1514030406d80da 0x16e2030c00500da 0x12036c1af034e 0x1603087bb0016)) (q (w 0x83a005c2f30555 0x1302030c4d909ce 0x582038c407158a 0x2402045c8951336) (w 0x2460af849f1616 0x2961e28b7b0379 0x3f441d86470491 0x39e1a3894e8173)))) (q (q (q (w 0x169c031883b1771 0x6cc07e83d3028a 0x5de48683f280c7 0x1ea20cec5071291) (w 0x8c44f240b98172 0x3c4077821083eb 0x9ec10c827e81e3 0x3c41d842139662)) (q (w 0x1ac06b40f189e6 0xf0c33f421987be 0x6440b04249876e 0x2ac02e87668323) (w 0x157c06380cb15b6 0x6bc598401d803a 0x8cc11f85b684b7 0x9ec12d82808537))) (q (q (w 0x96c0a78ada84b7 0x1f5c1b342138426 0xa861998b2684b7 0xba611c81af0291) (w 0x10ca175c4a30871 0x138c10643019616 0xcb627d87f113ba 0xa2219cc0fd0c6d)) (q (w 0xa8c17280150032 0xa341af42a7854e 0x540078a050032 0x4bc0de42e585ca) (w 0xa545a7433d81de 0xd9219fc2cb0592 0x15ec31d4285850a 0x2c7c0a2407780ee))))))))) (q (q (q (q (q (q (q (q (w 0xd9a1adc5e50b52 0x15f404c436987ae 0x271204cc60f0aa6 0xeb650a83f3132e) (w 0xacc1b5803311c5 0xec6167836686d7 0xec2186c0210619 0xc341e987d706d6)) (q (w 0x19e445343f78366 0x1fc4439853f023a 0x99c1e987db0fae 0x9b408f88ae87f3) (w 0xccc0d9831687fb 0x2d8c32f84b4862f 0x14fc4ac836487ff 0x81604e8204880b))) (q (q (w 0x19da20dc37b0f39 0x16e44f1441d8e1a 0x116e1be841a889b 0x118a241c59701c1) (w 0x1f2429544a19032 0x1c2259c22f0476 0x12de23e80718876 0x107a25dc4ef1549)) (q (w 0x141c51a44c986ba 0x294424e835d054e 0x10521aec47d14ae 0x10e220ac0ff053a) (w 0x13662518131057a 0xaaa271c2530115 0x78a272c85f05a6 0x5fc14d450195b6)))) (q (q (q (w 0x16ec129808b15da 0x285419283930732 0x22e06e83f307e2 0xfd2129c29b15d9) (w 0x9fa28ec32b074e 0x94c13285218346 0xb2c257814484a7 0x271c2af80ff082e)) (q (w 0x1482132c5bb052a 0x119c150441784d2 0x14860c98430895f 0x107419c84e113a1) (w 0xa743aa43398c8e 0xa1416f8b3e883b 0x1f5c07283f2850b 0x148e27988ba81cb))) (q (q (w 0xa02292c32507e5 0x14c611f852b8352 0x14d629c81890935 0x1094213840708a5) (w 0x514148846701ea 0x6d60da82cb0972 0x40426989c3059d 0xc7401a88ed16a6)) (q (w 0x406281836706ca 0x2d2a213c09b1669 0x10c2229c45708b2 0x26229bc42f127a) (w 0x37446d409980fe 0xdf43d945418476 0x192c451881c8aa7 0x155e2de85c30fe2))))) (q (q (q (q (w 0x20aa2aec3251399 0x5a41f9456b84c6 0xb9426c876a82d3 0x6f441e893b003a) (w 0x137c28386cb078a 0x8bc259823b09ae 0x7638087bb0ed2 0x1b2c40e83c50b15)) (q (w 0x155c06e87f108ce 0x740f188db0b7a 0x99c13e809d0136 0x761e987a90386) (w 0x18c4172c5c70671 0x51c5a143398c76 0x136607e82b30582 0xb9630e82e50c29))) (q (q (w 0x167c17284d9114d 0xf4c19c83f3075a 0x4044e644d98476 0x19dc3eb87f1052a) (w 0x18c431785c70c8e 0xc0c0d181a90c76 0xe4c1248a0b07e2 0x1eec3b4823b09b2)) (q (w 0xcb4259410187a6 0x67a196c62f0672 0xfcc19a86b50376 0xcf40de849f065a) (w 0x1c0408086cb078a 0x743a583d30952 0x4063d4873501fa 0x37c36580a50d69)))) (q (q (q (w 0x743a5810101ba 0x1cd407e85530e02 0x207200ec71d0f52 0x17943f8827b0fb2) (w 0x296133863b0c5e 0x1fc444b87b91399 0x28542ed85df064a 0x294045899707e6)) (q (w 0xf4c06e84e302fe 0x94c3b782648117 0x191c3f888890136 0x18cc3f485e50b52) (w 0xc0c31d86310c5e 0x22c1c9824907e2 0x1eec3b4850f04ce 0xe7436580dd0e02))) (q (q (w 0x1c0445d408b87a6 0x1ea4045874b09e6 0x762a9801d0e3a 0x96405183990ba9) (w 0x107459385590a66 0x19ac2da827f06d6 0x8cc2f287d71112 0x18cc31a8497047e)) (q (w 0x5dc18b863b0c5e 0xf4c19980dd07e6 0x2e2045c1b3036e 0x18c431780a507ee) (w 0xf141e9833307e6 0x22c365839d0e6a 0x28e3b487bb0f52 0xfe2031c3f700c5)))))) (q (q (q (q (q (w 0xec2031c0630386 0x9e41ff841d04ce 0x18c2ed85bd0bda 0x1be411782e506d6) (w 0xf141ce87350146 0x1da41e9808b0d96 0x1f0c0d987a90f76 0x1e742a9801d08aa)) (q (w 0xacc410401d8e3a 0x762a8801c80c7 0x5a2051cb7b1729 0x29606f81b1066a) (w 0xc7205cc5a91619 0xa5415881270a06 0x6a44f6888d1272 0x17941e984170172))) (q (q (w 0x18bc3f8863b0b52 0x1b2c1e280a28203 0xfca0b4c70101ba 0x2732080c3d30202) (w 0x6a40cfc31d0a06 0x179405c87f1082e 0x28a0ddc63b0c5e 0x6ec1f883930e02)) (q (w 0x7e408083250656 0x5a43b487bb0952 0xf4c07e80a50d6a 0x71446d41bd8f52) (w 0x9260d489e51662 0x187433b82c1114d 0x92414080b90bba 0x1b2c11d89970b76)))) (q (q (q (w 0xc9419581bb037a 0x1da40fc81690202 0x29435a84a90f76 0x4063d483d301fa) (w 0xd7c062805b0559 0x10c3b583470152 0x150436583c50092 0x4043a582670386)) (q (w 0x154c07e80a50d6a 0x4061e9871d0f52 0x17943f88417033d 0x18bc14a82b102d3) (w 0xfcc4f6888d0c76 0x5a4317419f87a6 0xa6c13d41698c76 0xa140c541bb882e))) (q (q (w 0x6ec2ed87d704b6 0x265c2dd82d11662 0x67c192832b02d2 0x3741e980ff01f2) (w 0x1da43dd87a90e3a 0x265c0d1855c8317 0x5143dc851d07e6 0x178c3f888971022)) (q (w 0x6f606e85db0bbe 0x265c2dd8b310375 0x67c192832b02d2 0x6f429880dd07a6) (w 0x1ea43dd87690316 0x5a606e83d30e3a 0x1c0413385230e95 0xe3c0b486ca8317))))) (q (q (q (q (w 0x7425481010e6a 0xc5a00ec37d0f3a 0x832080c0dd0476 0x256c0a8416984be) (w 0x17bc33388c70586 0x720cfc3330b4e 0xdec00e41bb86f2 0x55411881e2803b)) (q (w 0x494560859d0206 0x264c101809d11da 0x70c2d785c7115e 0x49614c8a108207) (w 0x6f63db833308a5 0x260a106c3770f75 0x150c1ae4249893a 0x836106878884cb))) (q (q (w 0xa161d4824711c1 0x14ea14dc11f1649 0x171c3f88691095a 0x70c0f281490b7a) (w 0xbb423b42c189fa 0xbb627e893685cb 0x10c421780410269 0x9ce0cd82728083)) (q (w 0xcb639380050e51 0xce64f480051575 0xcf61ea84950a7d 0xd76120823513f5) (w 0x3da1b5c5510a5d 0x13f42324379848a 0x1439e43b184ce 0xcdc0da43f78e7e)))) (q (q (q (w 0x16e432c847a836b 0xffe52b877487f3 0x18e220ec43d0845 0x95c02c805f80be) (w 0x1aa407880430092 0xf4c04580a50d7e 0x3f43bc874f044e 0x1a043c0837f0ee6)) (q (w 0x1114387843d0eea 0x11043be8bc70e4e 0x13bc2a784f88117 0xf9c254808b08a7) (w 0x66c48744558a1e 0x11960ab812f0cc2 0x4065e381010e4d 0x164021804900bd))) (q (q (w 0x17e06f86a901e2 0x18ec24980b907fd 0x93c02f83f302ee 0x6cc19981010d7e) (w 0x2ecc38784550f02 0x1c9c370836107a6 0x8240458465178e 0x4041bf87728203)) (q (w 0x5cc26087748203 0xbb402f84671272 0x17942d487dd04f6 0x1f4435f869f0d2e) (w 0x84412f811d0dc6 0x89c1e984fd041e 0x3c41bb83090e1e 0x1dcc0418781047a))))))) (q (q (q (q (q (q (w 0x1c9c080877d10ba 0x21b202fc4ef178e 0x12f42eb869f0b8e 0x70427380250926) (w 0x13bc11e84f900be 0x1c9c04187810116 0x89c42e8773178e 0x4043be83090e1e)) (q (w 0x9e202fc77706ee 0xbcc253408b847a 0x1244263410185a6 0x8262238a8082ef) (w 0x1a04376843d08e9 0x3cc07681590a1e 0x127449441598dfa 0x13b422084350862))) (q (q (w 0xddc07980ef0de2 0x1892176c0130e02 0xbce07980ef0026 0x6ec21e8bbf10d1) (w 0x56438280050c72 0x1bc427682f30c46 0x1b945c2801b05da 0x3cc077870106ee)) (q (w 0x4c006801702ba 0x4e23e84c0801b 0x1a00bc22b07b5 0x1e0e1808d012a) (w 0x542077c08d1671 0x49443140f394b6 0xd52092c3330742 0xddc3b541598526)))) (q (q (q (w 0x14bc4df824e82bb 0xe6c28b41bb95ee 0x5661d581588457 0x10d421781970949) (w 0xbb61d083ee832f 0x18e2179c39306bd 0x1764039830986fa 0xb6c0ae89e903b6)) (q (w 0x1ce00682e105aa 0x119c2348a5110fd 0x13ac4fe850c87b7 0xa3414784ef039a) (w 0xb840ae837d0672 0xffe00682db05aa 0x111e1d0837f15c9 0x286421e862d08c2))) (q (q (w 0xffc145828f09da 0xce431e83db00e6 0x5741be86390512 0x3417082d505b6) (w 0x213c223835488ab 0x115426784110c9a 0x286421e862d0532 0xa2414784ed07b6)) (q (w 0xce431e80730516 0xb6c16a82e102ba 0xffc1be8639001a 0x52c31140738ca6) (w 0x10940b988e48517 0x1a04145417382f6 0x27a4002863d0bb2 0xb8416a82db02ba))))) (q (q (q (q (w 0x6e039801b001a 0x6c43f843d1125 0xa2414784a90ca6 0xb6c0ae89e9000a) (w 0xc2400682e105aa 0x10c320401b8ed6 0x134320415d8092 0x1f745c44289808e)) (q (w 0x1f744a084628517 0x37c309428f9076 0xa2e41d828a85ab 0x92216dc4bd14a1) (w 0x6cc0a842e18572 0x22e0d9808a8613 0xce61e883251285 0x32a1edc4070d05))) (q (q (w 0x107210fc0c5043e 0xf4c50143ff880e 0x111e44e80d8883b 0x11560aa859301c1) (w 0x2f4a23ac9291431 0xec424a82350482 0x11ee13381b31002 0x1cdc1b0837d0659)) (q (w 0x119445c890e865b 0xcb41bb87288923 0x129e4058512865b 0x1cb431787f11795) (w 0x13f41d0812507de 0x2872092c333065a 0x1f7c1f744ad8742 0x89226cc3a10967)))) (q (q (q (w 0x72414d4085810a 0x4960928726844b 0x21a0d5c1ab0971 0x13c417044e383ae) (w 0x13ae23f8b7485c3 0xb82291c2931249 0x14d429e42e18876 0xf5419283ee8a67)) (q (w 0x150627a8aac8a6b 0xa122a9c2671529 0x202c468428589fa 0x1f744ea45578c62) (w 0x66c25245598c8e 0xb417e82aa8abb 0x3961e980e4805b 0x64610e816f0321))) (q (q (w 0x2ac10a803d01a1 0x374350421583a6 0xb4c1898176843b 0x2460dc86d30122) (w 0x2a840cc807f03cd 0x99c0e185cf0b86 0xc4e00d863e82ef 0xa9608b82a50849)) (q (w 0x109638780050e21 0x1f1438f83090f3d 0x15b6153841e8613 0x15ee3bf80050f1d) (w 0x15f616982d707c9 0x11f45ba87030025 0x9e40b385148b0b 0x13541ac41678482)))))) (q (q (q (q (q (w 0x162e3ff886a89ab 0x1636133824304f2 0xfe2124c43b0491 0x116422643f988ae) (w 0x40617d8100889b 0x8a219cc2b10671 0x183c003422981be 0x6d609c81b4800f)) (q (w 0x220a2cbcba70b6d 0xd4c55a828b08ce 0x166611e87dd0522 0x1676300817b043d) (w 0x131c218818f0081 0x167e19d8320831f 0x54a007c00f0625 0x54e2038b91021a))) (q (q (w 0x198c16883d70a65 0x2e4401481528b47 0x168e5b285a28053 0x1dd22d6c15712dd) (w 0x2cb22dbc785000a 0x13f448345bf8656 0x60e0c1813e8b83 0x45c086800b031d)) (q (w 0x2dd4260840709e2 0x2e0c0b0400b8876 0x210a0c7c4e703a6 0x1efc0a541d38726) (w 0x10c42498a988bab 0x17ce3238ad48bb3 0x2e92286c50d0d9d 0x21022fcc3d707b2)))) (q (q (q (w 0xed41c8431f863e 0x179409d4391815a 0x7544c7413b8b5e 0x18061bf87c68bff) (w 0x322301c9bf0495 0x16ac366824b0156 0x1a7401788110556 0x14fc0b08a510982)) (q (w 0x124c24f8a47097a 0x1c1452b84071492 0x1e7c13383d306a2 0xb9a064c7c70c02) (w 0x26da0cac8b9032a 0x65c50c82d30012 0x295c2038195080e 0x7e41a88361087a))) (q (q (w 0x18043cf87c709da 0x173458a843685cf 0x262c19988410006 0x1e7c1e9876d0f7e) (w 0x1eac07e87ab0c02 0x5f43da84a905ce 0x1c7c300879f07a6 0x11d2173c7370386)) (q (w 0x16ae17d82ab0012 0x131647784c50a25 0x18263df823904c1 0x170c2b38aeb027d) (w 0x2542af86091142 0xb7a2e1c76d0f7e 0x79c2de87d707a6 0x70c300879f011a))))) (q (q (q (q (w 0x18041e9879e8c13 0xe5433983648c27 0x17143eb884f06ae 0x1efc42081e70b7a) (w 0x184c0e186010f3e 0x124c57146218c12 0x1fc41b282af0866 0x1104300879f0fae)) (q (w 0x14021b2c6130f8e 0x1efc0ff83650b7a 0x14020ffc11d0386 0x7fc1b3861d0b8e) (w 0x47c31080950abe 0x70c3b687bf0242 0x1cdc3da86090c26 0x78c0fa813e83ff))) (q (q (w 0x172c2e7883b0ace 0x2542e1855f0402 0x18840e1876d0f7e 0x70c0be860903fe) (w 0x1cdc17387c50c26 0x12742d5413f8e3e 0x295c20384c107fe 0x4fc07a80fd0f56)) (q (w 0x1f143da84ed0882 0xd441b0873705ce 0x1c7c3e386010f3e 0xa6c439413f83f2) (w 0x187426885050b5e 0x9f404d88a7110e 0xcac3f8831882fb 0x10dc47785cd0c0e)))) (q (q (q (w 0x3e42b1817d0562 0x26c04e826701fe 0xcac2d140f984fa 0x10dc59b85cd0d2e) (w 0x100c24981de82fb 0x47c21a84330b72 0x5f40a087b9023a 0x5f607c82af0562)) (q (w 0x221c30a84cf0be5 0x3e4178817d114e 0x32413387ab1316 0x18043cf876d0f7e) (w 0x12a4276813f0e3e 0x1ed430987c70882 0x3e417881448193 0x99c27b87ab1316))) (q (q (w 0x1db43df81b307a6 0x1f1c38f86010f3e 0x32606487c50f6a 0x3e63e384410f69) (w 0x3243a68bc70659 0x8e4295413f8f8e 0xce420b8999139a 0x1f5c317861d0bca)) (q (w 0x202c29188c30d3a 0x5161e983670c2a 0x232c59881c101ed 0x1eaa07bc7bf04f2) (w 0x1ed424988c714ae 0x9d456d8ae3030e 0x1d343e387bf01ee 0x1e7c38f813f0192)))))))) (q (q (q (q (q (w 0x6a44e640f78c02 0x1efc2dd80f71366 0x1e7c1e9871f0eda 0x18410440f78c02) (w 0x1dbc148898b04be 0x101c3da4061932a 0x2bbc148898b0412 0x1adc024806101ee)) (q (w 0x1a74291814501be 0x16a42e3880b1232 0x185430c88c30bca 0x1efc1e983670c3a) (w 0x76c300879f0eda 0x3243a6871f027e 0xe409b40618f8e 0x139c20382111496))) (q (q (w 0x258408040f789de 0x10844be8ba913ae 0xbec17c857d02da 0x13bc07b82090556) (w 0x252c4e340f78092 0x3f418f8b1b0066 0x1adc07b87ab1316 0xd8406e80df0d9a)) (q (w 0x1f1c300879f06a2 0x4fc0ed80c90e9a 0x28ba030c0610e3e 0x754465821105e2) (w 0x1adc02480430c7a 0x1eac4c580fd014a 0xffc3da410189de 0x2944f680f50522)))) (q (q (q (w 0x18043cf86b715ae 0x3da052c71f0f8e 0x2940ed835106c2 0x3243a6813f0202) (w 0xf4c03087c70e3e 0x1b32030c6010f3e 0x18043cf806117ca 0x17da030c0f9027e)) (q (w 0x2b52052c9c70172 0x202c325819f0806 0x2e614c80fd0c1a 0x231c56d81870611) (w 0x17d42d486770cde 0x131457785f70bde 0x234052855f0172 0xa64228831f012a))) (q (q (w 0x1d34277876d0f7e 0x18043cf87c70192 0x3f403087c50366 0x1ed2052c71f0f56) (w 0x1f1c09f80a5087a 0x1d3422987c6814b 0x29403086010192 0x42410f40a58baa)) (q (w 0x16745288421005a 0xdf43e340b9880e 0x3e62f28a948193 0x2943c883770f8d) (w 0x1d62064c0c90f02 0x37c3c283350532 0x4fe1e988fa8203 0x8d41318a011691))))) (q (q (q (q (w 0x11cc1d58460828b 0x100c582814082db 0x163207fc41501fe 0x17942a9417d875e) (w 0x3e431d419f8d3e 0x20ac4e9869e81f3 0x285c31341f5939a 0x4fa0ffc2410352)) (q (w 0x39209fc417103e 0x3962ed85e31022 0x37412183a90791 0x9d61d083548413) (w 0x299a0cfc19f0221 0x8408742e784ce 0x22041ab835506ce 0xc7434b86991016))) (q (q (w 0xac439780f102c6 0x87409287210566 0x13f41e988d90ae6 0xdfc395832d0742) (w 0xddc394837d0e4e 0x49631885be821f 0x7d419282b11119 0x49636b812483eb)) (q (w 0x196416884771631 0xbc602c89448563 0x3fe4fb82af01fd 0x6aa184c0df1461) (w 0x5fc02041ab88e2 0x43c39a4319889a 0x16bc2d48182821f 0xef44f44183823e)))) (q (q (q (w 0x19ac150432d8766 0x2b6c2b080fd02ee 0x99c0d981c30942 0x2bc2150c51f0f12) (w 0x16bc2e3820300fe 0x125412c876f0d3e 0x128411881fd02a2 0x6cc28f82670386)) (q (w 0x664404816a80ff 0x19ac03f800116be 0x3f43a981770ace 0x70c2508adb0ac2) (w 0x147c3c482670366 0x574355407f8542 0x86c119805500ea 0x19403e80010102))) (q (q (w 0x141459184ab0332 0x80c090811f04b2 0x1f6c2ee846d10e6 0x16042bb85e10af2) (w 0x1dbc2b785750b62 0x1fc419e87890ea6 0x99c0d9827f0bb6 0x7242cb405588d6)) (w 0xcf42dd805509a2 0x11ac3a987890ede 0x9fc2ed87f108da 0x2ac2670366)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15089819494550180372486),(2,16979255381),(3,767548819398283230912360652806),(5,4888650045273899197649841059971253),(6,163),(7,8855419053362740609158),(9,1139543212379906212),(10,119860593524871),(11,262472306053458114634320543810),(12,119860593524883),(13,80273342496881),(14,1139536064345866327),(17,122060489080989),(18,9187550532977523703905),(20,8560329707623464476841),(22,14228693133),(30,113260906021007),(31,117661570228367),(32,609138438975003871658447847592),(42,4340715462577291230364819863707680),(47,136903426236500),(48,9298244473027109249109),(49,3210053254087362887684),(54,1842034377115516977),(56,72846488535441619373424808),(57,9187293780513253261425),(59,13023761630399559770124),(63,529872492695226070266886397993),(65,139104932995303),(66,9076816015442857910427),(69,11806479219254102499369),(72,343045504505826401399146769889385996714153),(75,1918587496001439842308),(76,3099179117818564100100),(81,626470506182420855094754123921),(82,138546787311701),(83,1270064574820999191),(89,1441214009675595793),(91,4612109407375734775863),(92,343046002946027555556170735919939234111645),(93,4169401047208830509092),(94,3023159),(95,508962289740324893),(100,2064508),(108,210015110283319),(113,16577372324),(114,1445708812538994720),(115,117109935022227),(116,125906363785349),(117,3726512549107098583081),(119,14647097636781151133702),(120,15503646892),(121,4169459609947844509728),(123,2776770847971031470023595118247264668360089745),(124,1589823998936817681),(125,8892375605650314944687),(127,7221349997035353401936090996482053),(128,68916667361397157808218129),(129,71946615457366743205456400407167615016),(130,762659319474213650280250245124),(131,103366241140905),(135,1474612),(136,1720443783642538039),(140,810742502202318980),(141,1026915284316102788),(146,4612140935321771155488),(147,262470492369517728868474404903),(153,99517480640669),(154,819750800968704134),(155,1035923583082487942),(157,130868507639794965915443237),(158,309519165997544756919495245870),(159,4612122915423153102880),(162,68726724976688),(163,10957820880733260390441),(164,270246217769156628),(165,92915846799445),(168,1657386792662081584),(169,70126220964851420994281604),(170,1769972931565568044),(172,186925366026317),(174,117657543254102),(176,102266259734690),(178,508960090381336593),(179,14020966716627682312237),(180,1040432131183263807),(182,563017030409297997),(185,8449626720234194182301),(186,391843407506776071),(188,999920074428227738),(189,130306893258909),(190,562996686356873245),(193,15975128093302922223652),(197,136354945474623),(198,136349240926340),(199,72846230064824316528500898),(200,105016045478050),(202,609139043696168096007787823303),(203,74357793388417197140459718),(204,93702007797182400056147986),(206,76473634906643487004221587),(207,4612122915423689973777),(213,13577366650331427348521),(218,7464738912279247243005853398540305),(219,62128246087728),(221,633901773380108981307044020381),(222,202326246514785),(227,454910295165706260),(233,86321058783293),(236,837769598330101906),(238,262463237929061735117369688068),(239,60479716679735),(244,9335174030110769184956),(246,2287643989510319243286),(250,170158797699039873352641978881837774503968),(253,508957341132628036),(255,4612235513110284541984),(258,11437373169107428777991),(260,563003285104361501),(261,12752183462),(262,876630),(265,14906410425567597207584),(266,74356538820644808399495312),(267,55531511914576),(268,123708951216273),(269,126035017979635242799349786),(270,563017030140936221),(271,9298149904035226034316),(274,2150098842696874520912291057254404),(275,16710811732),(276,436899745416683537),(277,14020088513048997437500),(278,187469954097190),(292,9076883578784258318534),(293,851279847053607069),(295,1139514621251829917),(297,122113314174696520581120029),(300,279807395833728110513388732462),(301,227055460081686),(304,1819512527802261548),(306,76473745654668521815842913),(313,131404458836150),(314,1531292599292960836),(318,53332152868886),(321,139100368904339),(322,4612122919271846379549),(323,26374602851),(324,117659086766166),(325,15385147558008749203492),(326,950348591616016516),(327,126035128835757662777286697),(333,2150098843603716459575852614696964),(338,8707894651364148945029),(339,1031444175731146949),(340,1860055372157902903),(341,116561924366468),(342,125358017388676),(344,555403963680349886941672969790262272868396),(346,1121496924207546530),(347,1468220762757849094),(349,9076798001593970188423),(351,1013422079700615325),(352,37783101106373986005458964),(358,9445746397716005118097),(359,243207025671061508),(360,15053020595190753755202),(362,1441205211099373585),(364,71335183677961894102401192),(365,77682671474287549171409092),(367,1540282755446136851),(368,1085494519158989007),(369,122059146903687),(370,13429734148748914237484),(371,1441205211099488285),(372,508936998019768340),(373,74357461319989076585472166),(374,12987070831177568526416),(376,8892267487368790024334),(377,117112082825309),(379,633901471333153050184327233708),(384,8781695141207252517030),(387,1010270297401675909507230244912),(388,193520556818449),(390,4169401036213244305413),(392,1139547611097506012),(393,131951194325124),(395,4169401061503286976544),(396,2743315646784873053811024410635182906408386604),(398,14093861973047596662828),(399,3726625146244608327700),(403,9335074939371007557789),(406,9335065932723589333078),(414,1720437186572705854),(415,54500498012690629842802972247218864132),(423,981902380739747986),(429,15975119085003753127957),(430,309517049860838085356178350126),(436,188022595969046),(437,76473708756679523212951740),(444,11363757328498919055401),(448,136354475966551),(451,136354543165644),(455,139102516584605),(456,9224385468831423414429),(462,1153060607123431581),(466,37783433354953239219011661),(470,980554900497293909559236362269),(472,4612194980714644955184),(486,15503646901),(493,8560329707622524969126),(507,1139528367697477686),(508,37480722248663321169739820),(510,1396146124611772457),(511,1121523316177797284),(514,7748727293939270622022410609287230),(522,1603336999258103813),(523,175925014896672),(525,16644743264),(526,4612122918174616682528),(530,1139528367697362984),(531,14647106643980540108804),(532,8560320698774472663204),(533,209463139803204),(534,815247201072857245),(537,1071984270166769830),(539,123314344747336099095494722),(547,563001636642324535),(550,4132570614954423861292),(551,1153058408837709920),(554,262472304688200871703444946960),(557,1744992),(558,8191178622027722629265),(559,4612235513113439019068),(561,11363649245956354228265),(562,127558852468911),(570,4990047236500344315688310736748678),(571,13429734148748914294828),(572,13429788193594314162220),(573,20771479608898340289803018987429543977),(577,1842025026367488016),(582,136351724224687),(583,1135039063399170220),(584,8855482117501083902118),(589,1648379043718479918),(592,30527664611779644701933609),(594,131957436039342),(595,229254953082900),(598,4612122919273993863188),(599,1657454962584330281),(601,37783433305411993916276796),(602,3468267142023198670868),(603,76473450461726243993059496),(605,16712130614),(612,8707908163813708112085),(613,29319845709414272392757277),(618,3136252770294190866452),(620,37783433305411993446514748),(625,115461271535763),(626,5132024103121443089841977275252868),(629,1085494519158907076),(646,623997043955529875444626571442),(649,186923755413524),(652,37783433323425291303231529),(654,1585320400316006429),(656,74357719601440902302130351),(658,1585320401457242144),(664,1441176622521909277),(665,14094960856855441293390),(666,193520556802127),(667,74357719601440902302318798),(672,118209782268051),(681,1441205210763829265),(682,229254349103124),(683,1589824000480419869),(684,15385147566807593812028),(685,127555161366691),(686,131957436039359),(687,1823994134176776196),(690,115460868882579),(691,3481897),(692,4612100396326377136148),(693,262470492037476332793527386156),(694,71335183677961896652873934),(695,14352044320389790793794),(696,131407143362742),(697,563003285574426694),(701,139104865665236),(703,228702579818544),(705,3252503),(706,9335137995816192155860),(707,1153060608666992819),(708,3350807),(709,176480005619772),(711,3350811),(716,1032512118910716580204273639445),(719,72846562295392469364818062),(720,1873545276493692935),(721,1010274528605191603309301563458),(724,3547433),(726,138551150108828),(727,3547447),(728,14499618272979467206722),(729,140754200363062),(730,1783483730447679532),(731,1139536064413335652),(732,1842030525603495980),(733,14942340130748496445506),(736,1711436585461653596),(739,3547445),(740,433311053604868139712348897324),(744,508960090515554321),(745,940942028867029695485570678852),(747,1720443784515035223),(748,945860547512266535688284880951),(754,3547457),(755,3187055),(756,3252551),(760,180326417072145),(764,32040039493021579400593414),(765,26643038307),(766,14610298737421724516418),(767,136901949841555),(769,69822439776262946607612061),(770,136905372803172),(773,68725181423645),(775,67),(779,1135012121605980316),(781,512560070679870683213390626860),(783,237502699683890),(788,77380587539282836839481501),(789,141304157438065),(790,1026900988382969956),(803,3416421),(804,3449189),(805,3481957),(809,126453636186244),(821,3481969),(826,13134568224770857803817),(827,15385039458423552778281),(829,4990064567963310287404147288637573),(830,125356473729192),(831,136354073264332),(832,563012082606710825),(841,4990064567963310287404147288637574),(842,125906229469331),(871,9224493560170953719986),(876,563012082607030357),(878,1657393389933207569),(879,307042076661112988414421516332),(881,563017030140674077),(889,1531292599292960788),(891,423386197889835030),(892,77380587588826833874288797),(914,210013029621815),(924,1491011),(936,8412706192895818137757),(938,180327491051588),(940,436899746759082016),(943,162730472669201),(944,229253879201812),(949,136349240836228),(951,210013231210558),(965,1387177408666705956),(978,1531292599561445461),(983,277331515939669825596911108140),(992,115461003124883),(997,99517413433477),(998,135252682399925),(999,1585329197751713809),(1000,210015110283326),(1002,4612194980716792684580),(1003,3383639),(1005,3383607),(1006,3416445),(1008,56494056017969719496631726209790828565),(1009,4612172460519766794272),(1010,37783433323428041827393568),(1011,1071984270166614182),(1013,139100368961693),(1014,563017029335293981),(1015,105015374364819),(1016,3383679),(1017,4612122918174616682551),(1018,3121521),(1021,4612194985664729186352),(1022,1117023565042466982),(1024,4612194985665198800944),(1026,3137889),(1027,4058720597062372016160),(1029,3416405),(1030,1116978476005171285),(1031,436899747228860448),(1032,3514721),(1033,2892097),(1034,1445708813008764960),(1035,29319919473862673959354400),(1037,3449173),(1038,210014908956727),(1039,3137857),(1041,2629943),(1043,3137905),(1045,262470492037476332793191841836),(1046,12617949331),(1050,12617965749),(1052,3579091732649252093984),(1053,3416373),(1060,436895898468261917),(1062,210560637861920),(1063,3514709),(1066,14161469606),(1069,4169459608299785142320),(1070,136905372786913),(1072,9224371956933029240979),(1074,423371354012958752),(1077,208915598639164),(1079,4612235516961863745596),(1080,4612100382582146220070),(1081,170427993702438),(1082,1139547611097129129),(1083,279249567927812128),(1084,1008923977631383694),(1085,277332120402534598015944507438),(1087,1026940575633997924),(1088,3449175),(1090,68725315854391),(1092,3449161),(1094,436900846270726176),(1097,76171182117838041390874820),(1098,1139514621721690274),(1100,138555176222806),(1103,37783433305410893599178784),(1104,1387141674270367780),(1106,12282405028),(1107,188022998622278),(1108,12617949221),(1109,139102919516317),(1111,1396149973036736550),(1112,13134536697924198768681),(1113,4501442454832206561312),(1114,122058005921934),(1115,229254349103172),(1116,131957435981998),(1119,126039224602988905170174037),(1120,4612122915425703395350),(1126,170427993727014),(1127,117659086274576),(1129,194067963543584),(1130,3579091739246321958944),(1131,1387177408264028180),(1132,563003285574426679),(1134,2287666510258040471572),(1135,227062506594391),(1136,37783433305411993916112928),(1139,1711436586065731629),(1140,14020088513050473570349),(1143,186923755470933),(1144,117110270566547),(1146,8191178623127905386653),(1148,194070581051477),(1150,1878069772278210637),(1151,563003283426680870),(1154,118209446625427),(1155,14020088513050473963612),(1156,118209647976595),(1159,1071984270166646950),(1160,9150575965740274655389),(1163,12148162733),(1164,3481929),(1166,9224227824150620029085),(1167,9335097462319832473764),(1172,117661570228358),(1176,122056327979150),(1178,563000534983172128),(1179,1711436586065690677),(1180,1333121018595975206),(1181,120958896808083),(1183,7674638263315883761806),(1191,115460667580563),(1193,127005875388585),(1195,9076870067985173766183),(1198,9335043388884110295197),(1200,1108013067185963143),(1202,37783433377477284535599152),(1204,15235195044),(1205,4612194984565083340848),(1208,125906229543045),(1210,495447640218402848),(1211,127006345191605),(1215,215421516141055859897210675204),(1216,990895283188768901),(1219,210015110414398),(1220,1130533264211607716),(1223,136901949841586),(1224,436899197338763296),(1225,1396163717401862163),(1226,1531277205727518788),(1227,1585320401255530525),(1232,136354408882380),(1233,1720545485649223727),(1237,208924121587772),(1238,8412706206641659805853),(1240,1720550987703746607),(1241,210013029539887),(1242,307042983687519092713074475052),(1243,623994323909329235074583462020),(1244,13134568224769045602309),(1245,193520556802065),(1246,195720251220004),(1251,180325745983495),(1255,136901412257846),(1259,108312969494662),(1260,1333088032240345093),(1264,2271899778577775274351287710793772),(1266,1819512527466668073),(1271,176479804309566),(1272,549490835746947104),(1273,194071185047614),(1274,1139540462862303419),(1277,262472003526792244406432153644),(1279,9445872508951535780027),(1283,14942340134597927993410),(1284,14610298741271156064322),(1286,1585335794821480477),(1288,1878069770600489028),(1295,4612181467719021535264),(1296,210015110414430),(1297,990904630581108881),(1299,815249400767201437),(1300,194072191680574),(1309,3579091739247999451158),(1310,1603411766250586180),(1311,4612122919272450531357),(1312,34156213124709237045723168),(1313,1026920232789540996),(1314,262470492037476332793527459884),(1315,8892375604550803300525),(1316,140754200436967),(1320,1121526065091354820),(1321,1121523316177084485),(1323,1121527164602982497),(1324,140754200355045),(1328,1744982),(1329,1387141674270367764),(1331,1441205211233746973),(1335,563000536661000252),(1336,68725181546525),(1343,436899745953480721),(1346,123708951216303),(1347,9335178530960543547549),(1349,1950091627557437460),(1351,77380144848956864352092305),(1352,12148162621),(1353,2287666511357552099350),(1355,28521840708),(1356,210014909087799),(1357,9335137996365948010660),(1359,170427993702422),(1360,170427993726998),(1361,1878068121399910453),(1365,1135039063399170237),(1367,2695489),(1368,235852022906965),(1370,1711436585126035509),(1374,1013422626637562001),(1375,136905304703060),(1380,1040457421293019305),(1381,76473265944715673285705885),(1382,262463237744553761983627837444),(1389,1819512527668027438),(1391,4169459609949992108080),(1393,1720435537305329726),(1395,262470492037476332790507159556),(1401,1013431426018943123),(1403,1153060608667254963),(1407,119687567288493311217205314),(1408,1648379043718479921),(1411,1071983720276615337),(1412,1720443783642538046),(1414,1333121018596032553),(1415,9076870068535266394247),(1416,1117016417478754461),(1417,2150158273491163044391432973639684),(1419,1842030525804879918),(1420,1711436585126027349),(1421,3136189716049103593478),(1425,25636487227),(1427,1657386792527724585),(1428,1441214007326769193),(1431,32038674249289998237229062),(1433,1585320401323032605),(1435,229254953140309),(1438,17614319690372888063741565640026431525),(1440,1720563082533199951),(1448,208915598762037),(1450,14905446623357811671084),(1457,1387137825308483604),(1462,119688268305299409180672066),(1466,1085497268072390852),(1472,126458468614348),(1476,114859316620739711664037924),(1478,188022327271431),(1479,13134644792563807584292),(1482,9335043388883439165585),(1483,105015642783906),(1484,202326179454993),(1488,1044962120432017577),(1490,32039855016569794759639046),(1491,1720442135448633391),(1492,122060555919507),(1495,1000371018179327175831755505717),(1497,1121523315171057833),(1502,140754200354985),(1506,16510279861),(1513,2535563671855448907461402672087084),(1514,1116978477884285013),(1519,1153058409173934249),(1522,436896998315434013),(1524,563012082607071317),(1526,210569697919061)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695783 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x72420a829b10ed 0x1d4c3c484d30396 0x9fc2ee864708da 0xb0a032c2670366) (w 0x12ac15b861f0816 0x179429e853b061e 0x177c44485db0fe2 0x11b43c485b50bd2)) (q (w 0x964181832c80eb 0x1d427d85030a4e 0x1e3c2a284670ea6 0x5a03ac4690f22) (w 0x5e23587530f12 0x8cc29783c10d81 0x5c1c2821b045e 0x14145918725092a))) (q (q (w 0x48408f854500ea 0x119c1f3806510e6 0x1f6c2ee84690f22 0x9fc3c785db0fe2) (w 0x1e0a00bc2670366 0x57200bc01700aa 0x1b0423487910506 0x43c06f86ab01ba)) (q (w 0x5e3c1801700fe 0x156203843b148d 0x14140e4826b0435 0x1d626d8bc480cb) (w 0x1d0a040c0df04f5 0x4863768b970222 0x5761ee83df10fd 0x5ae1f183e110fd)))) (q (q (q (w 0xee01d80790641 0x18b203cc37d0f51 0x1ea42ff820b0072 0x15c02c86ed172e) (w 0x2a4021862c82ef 0x138a0fec05701a2 0x21fc0b0862d0716 0x1ac0348067019e)) (q (w 0x15c02d80590dda 0xd9c11e897e8437 0x1d6c0bb87430a2e 0x1f7427e83cb016a) (w 0xd5401086991102 0x48434b880b06ae 0xe8402c821b03fa 0x5743c980050f56))) (q (q (w 0x5ac3c280790eea 0x30448e402180b6 0x18b4285886103ae 0x1a4033887f02c2) (w 0x16c02c86ed00d6 0x8406b802100ae 0x2e5c139803a80f3 0x57c45a403b8dda)) (q (w 0xee3768b970076 0xec43f80ad01a5 0x16403c802100b6 0xec498862c8077) (w 0x21a010c02100ae 0x584316834d0446 0x1a403380cd10fe 0x15c03c802100d6))))) (q (q (q (q (w 0x86376805900b6 0xc3c4158ba713c1 0x1e1201dc7d10a76 0x1a1448287f11612) (w 0x15e12f886b0fde 0x1662e3813b1141 0x2bcc3d580570f25 0x314117824f0726)) (q (w 0x1bb403580690186 0x21fa02bc0a90042 0xe2403d82f5062a 0x1bb406180c50322) (w 0x2a4010805701a6 0x19e1e5844680af 0x19c3a185ff0f51 0x1eac06a822f0726))) (q (q (w 0x2a40688069049e 0x2a401080c50dda 0x8405480c300ae 0x15e0e582248043) (w 0x19e3c880a50f01 0x12b203cc4fd10dd 0xd4566407b87a6 0x22cc12282370312)) (q (w 0x287c51d808d012a 0x1ec40784fd083a 0xe4203dc3a107a6 0xe410540c187ba) (w 0x3361be83f68187 0x1d02069c5d70e7d 0x101c2a484bd004a 0x161418840d5887a)))) (q (q (q (w 0xdf41bb83f68243 0x108408b82d88277 0xb4c449848f0556 0x10bc0ab81311252) (w 0x10620380410862 0x28441bb869701a5 0x1d3425e841f0522 0x273c01284930276)) (q (w 0x34e52c843d080e 0x54c15582f90171 0xbfc05c415d887a 0x1af40ae8a511126) (w 0x54c199810f1092 0x101c09d804d139e 0x1cf40698749087a 0x34e21e81528173))) (q (q (w 0x1cfa05cc37d0171 0x2fb420f415386ee 0x9424980d50bae 0x1d3421e8407139e) (w 0x199a06aca590276 0x25940a88467117e 0x3543a481b30666 0x101c4e780250926)) (q (w 0x1d3405c8709087a 0xddc39f873d0276 0x4ec3a684fd06fa 0x3561be873c8173) (w 0x4ec3a680b90742 0x99409040b9939e 0xdf41bb80668243 0x156c0c789528277)))))) (q (q (q (q (q (w 0x10f407d8bdf097e 0xdf402f415d880e 0x284434b85d682bf 0x296425e841f0522) (w 0x101c21e80250926 0x8a407b86aa82d7 0x5ac1bb86c10e22 0x57c1a883a10c16)) (q (w 0x10f401283e702ba 0x43c09d823d080e 0x153c52c40f7879a 0x3de07b83e702d7) (w 0x10f409684911591 0x129408a84e482ef 0x5dc0788465123e 0x10f42038025079a))) (q (q (w 0x4841be80b901ee 0x7a2078c0b901ee 0x3de1e68875096e 0x5aa08ac37f0f3d) (w 0x143c1412186fe 0x4841bf837d00be 0x48605c80f106ee 0x11f418884c901ed)) (q (w 0xad207bc43d080e 0x29441ff848101da 0x3b6203843d01f6 0x1c20b5c23d14dd) (w 0x3ec15a80cb0902 0xe4c30586c30dd2 0xa443b9802d02d6 0x43c07b811510ba)))) (q (q (q (w 0xdf4203843d079a 0x3c405c812101da 0x2c1c0ae817680e3 0x82a038c0b900e2) (w 0x22e45d040b9825a 0x243c05c84450336 0x1cfa05cc445025a 0xdf41bb873d0296)) (q (w 0x2e605c80ed8e8e 0x37c2f8835b0bed 0x3de340810e81e3 0x1d0c0028be90149) (w 0x54c3a489cf00e2 0x9042dc40d581aa 0x1afc00286c08243 0x5ae2768bc482bb))) (q (q (w 0x5de002801d0ef9 0x1f441d0828f0d2d 0xdf412f83d30efa 0x1f1411e879b131e) (w 0x5ac087871b0f4e 0x2e40bb80d506fe 0x2ac42e2418980e2 0xe8411e8463031f)) (q (w 0x6240e0837d0efa 0x1e6c3d381770f8a 0xdfc0b5810f0e36 0x62603880b901aa) (w 0x171442783a111dd 0x6241bb878c8337 0x72e0af80d48313 0x10c02480210035))))) (q (q (q (q (w 0x8f41d082290d5e 0x1442487ab0d8a 0x2ea00dc3330f0a 0x3f414c80bb8366) (w 0x6241bb81cb0036 0x74212401b80e2 0x2fa438741cb8e22 0x72c38f81d786fa)) (q (w 0x2e4038801b0e2a 0x43a00dc3770312 0xccc10441cb82d6 0x35400d81ca83d3) (w 0x1e4c0b580f68037 0xddc3c140f78e26 0x3dc3cf800502d7 0x72e1be877281ef))) (q (q (w 0x2e406a818901ee 0x6e00d837f00e2 0x13f45a0816d0b45 0x185434b89c70006) (w 0x8f426a86770bde 0x12a400280610532 0x4e407e87970eae 0x6c1bb87830396)) (q (w 0x2eca030c0710f26 0x1d04030871306ee 0x20c30b897680c3 0x1ba441a8603039a) (w 0x1d04030810f039a 0x217400d40618036 0xc2d1406180c2 0x185434b85a11682)))) (q (q (q (w 0xa6418f867702da 0x22c205cc4fd01fa 0x85a06ac68b0c92 0xf4c18e40f78742) (w 0x181c19287f102a6 0x13f428c835501ee 0x1841d0801b0952 0x1c43a1873d0532)) (q (w 0x1f940fa40f786fa 0x4fe0ff83d3027e 0x3b607b80ed0e11 0x3b43a683610199) (w 0x23bc3c240cd82a6 0x1a2c3f8881b0bae 0x8f41d0886b0d0a 0x3de524801a81db))) (q (q (w 0x3b206ac0d50a2d 0x734012810f0926 0x6c220807109ce 0x43a0a9c061019a) (w 0x124c0768189978a 0x3341bb806100e2 0x8f406a40ed89da 0x942018bc5021e)) (q (w 0xe8422084ed01da 0x1c4414c80610036 0x8441bb80cd025a 0x54c06684fd09da) (w 0x1c41bb878506ee 0x2262038c0cd02be 0x1c400d80f70a86 0x3dc2a1813a80e3))))))) (q (q (q (q (q (q (w 0xb3c12d401b8036 0x15a41598685012a 0x17c1d085730a2e 0x1c41e980cd06fa) (w 0x6c11e806109fa 0x43c5e280cc8037 0x235a00dc4ed0036 0x60c2da40618386)) (q (w 0x66c3c5861106f2 0x1c60e180fd11de 0x11a432387dd0ba5 0x34e02680d2819b) (w 0x3561cb84ff0965 0x3b613c81810205 0x1a1408e87f10bb1 0x3de27e886b10e2))) (q (q (w 0x13c2f280810d51 0x15243b981110d3e 0x153a040c267047a 0x6c113808106fe) (w 0x2065de837d0a1e 0xdfc27c850f0c55 0x242081c44509da 0x1afc0998157093e)) (q (w 0x2afc27e83d3043a 0x89c1b0850f0206 0x204087837f0ee6 0x43c069844509da) (w 0xcfa040c37d0102 0x1c9412c8411053a 0x1dd420182df0ede 0x191c3eb87f11112)))) (q (q (q (w 0x18bc3198a57004a 0x124c24b84950c62 0x7e439c880707e6 0x6c13383330ef2) (w 0x13c354409187a6 0x1dcc113809101be 0x1e04041837f157e 0x206222808106fa)) (q (w 0xdfc3c187970295 0x236400d40918102 0x24d2069c0910102 0x233c11e801b01be) (w 0x41a081c3a1021e 0x90411a83d50b92 0x4944c888b3045e 0x1aac06f8335113e))) (q (q (w 0x1e1427e8267009e 0x34c3c481030052 0x6c0fc87390742 0x2440408351088a) (w 0x34e34a82888053 0x1d6414183a302b9 0x37c00283510512 0x34c3c282990666)) (q (w 0x143c688cf000a 0x1e019800681a7 0x171c55088cd03ce 0x40e0e182670b5e) (w 0x99c3c68165119d 0x24400280830036 0x2041a8802900ce 0x2342898104820f))))) (q (q (q (q (w 0x166c2c181990002 0x28243ed883b1016 0x17442ed85dd140e 0x4e402786ab0166) (w 0x43c0e1878d0f12 0x99c0fc873901a6 0x19c00280830036 0x41c1cf83510052)) (q (w 0x1bca000c0910102 0x8f4405827d0fc2 0x1ce408887f30d2e 0x2a82014c3a103f2) (w 0x21ac34885af000e 0x20611e826711fe 0x70c10180070401 0x61bb8000800f))) (q (q (w 0x1f7445b8a530a35 0x21ec0a789e08123 0x2d0454c85150736 0x1fc43ee809111fa) (w 0x1ce42ed85dd0fae 0x13f400d840903f2 0x14444dc80968167 0x264c4778513171a)) (q (w 0x16bc40586471102 0x34e34f86970d32 0x1ce41018057040d 0x99c00d405783f2) (w 0x11a414c8558820b 0x34c5d3847a820f 0x1e0c3b980f50faa 0xddc1be81f7089e)))) (q (q (q (w 0x8bc11e8243021e 0x1e5c08281f90e72 0x13f400d80010e26 0x49628784a90a9e) (w 0xddc29d84930081 0x176c21e87f106fa 0x4941d88b290f26 0x7e427684a90366)) (q (w 0x6c0008713020a 0x2c02020c4fd0a1e 0x179c23a81df0606 0x1644021828702aa) (w 0x1e5c0fc80e10b26 0x4963568793080e 0x1a5c1ec844d0a75 0x3dc04880b70392))) (q (q (w 0x6a40d18125075e 0x2cc13c827b0362 0x4142768793080e 0x13f400087130f2e) (w 0x6c020879b0882 0xdf43b983770f06 0x2e3407f80968123 0x220444489930a26)) (q (w 0x16bc2d4880b0c8e 0x2a6434f86970d32 0x5fc24f888510f6 0x43c36187510496) (w 0x5b41c983af0736 0x244204845f0172 0xddc1be87830ee6 0x340fc873909da)))))) (q (q (q (q (q (w 0x43898797020a 0x1043cd84fd0036 0x68c25084768123 0x16ec43d8657029e) (w 0x14ec1c182ef061e 0xc62059c51501b2 0x47c2dc40b78926 0x1f7447e82b110e6)) (q (w 0x1a7c34b80d30b5e 0x70427380b71532 0x1e0c0f88773110a 0x8d4087837706fa) (w 0x8bc11e82430482 0x1043cd84410122 0x7e439c84ed09fa 0x43898797020a))) (q (q (w 0x140e540418036 0x7c4087409182d6 0x1040488114816f 0x21ac4d580b28083) (w 0x13f402c86910d3e 0x8f40e181f90e72 0x1061bf80408123 0x71c0ba80ef00e1)) (q (w 0xe840e181f90e72 0x2ce3498a5680e3 0x6c0fc84ed080e 0x2e622080410002) (w 0x6c05c88d90ee9 0xc4a05cc0430082 0x8602180490042 0x6cc01081e90d89)))) (q (q (q (w 0x2ca010c7150f4e 0x7e42768407087a 0x8402080010036 0x10c02080010172) (w 0x2ce13380908043 0x1a4a010c37d0041 0x101c21e8a5712c2 0x2e600d81f909da)) (q (w 0xdf415582db136d 0x10f4203850f14b2 0x7c2069c04114ae 0x5840e786cf0442) (w 0xdf41a7854f093e 0xf9c000811914b2 0xb5c0208a57001a 0x15b41a7850c81ef))) (q (q (w 0x56c245811303b2 0x101c00d81f901ee 0xb5c1698011087a 0x4421483fe8023) (w 0x7e4276869301a6 0x101c28780010036 0x19ec0208a57087a 0x13b4203843d14ae)) (q (w 0x104000801b03f2 0x1c540cf86ae8023 0x400d80210022 0x8140ee40118082) (w 0x7e439c85af00b2 0x2e43c240218386 0x4600080110082 0x4388850f0121))))) (q (q (q (q (w 0x9205cc01b0952 0x6c0fc84ed0d26 0x19f2012c0410002 0x96021802509ce) (w 0x89c1d081010d56 0x110408280b9021e 0x400884090082 0x1e345f482268173)) (q (w 0x2e600880410172 0x34e3598335042d 0x2c9c33287f10221 0x6c05c80410666) (w 0xc4a07bc01108d2 0x10c0248a4303a2 0x1c41d0810f01a6 0xdf407b87b70efa))) (q (q (w 0x4420480410002 0x1c6a038c01b0172 0x104000807103ae 0x34e25480718022) (w 0xe5c3878779027d 0x13f41e988b30742 0x40fc873906fa 0x6c05c80110082)) (q (w 0x179407640f7820a 0x23fc048869f0e32 0x143c0fc87390222 0x104000801b047a) (w 0x41406980b90022 0x401286a88123 0x2441be8029021e 0x102405c801b0882)))) (q (q (q (w 0x3dc06f80dd0022 0x461bb80710082 0x15c2012c50f0165 0x16da038c01b03f2) (w 0x2463d5837706fa 0x104008807114ae 0x246008809080e3 0x179402185530d51)) (q (w 0x1dc42128ae30d3e 0x124c133801100ce 0x10f423a804114ae 0x7e40388001080e) (w 0xddc1be84ed0036 0xb8c0cb40b38122 0x11d403380830aba 0xf9c0fc84ed07ca))) (q (q (w 0x1c400d80110002 0x24452b843d080e 0xddc05983510082 0x11f40ca819680e3) (w 0xdf403382ab14a2 0x7e427684750012 0x6c008800107ce 0x101c03882d705ba)) (q (w 0x1040488a57087a 0x1dbc415400986ee 0x11ac133833d07fa 0x1fc433889bd164e) (w 0x8e411886470fb6 0x3ac2d385a50b52 0x1ce40d980fd161a 0x104199801b03f2)))))))) (q (q (q (q (q (q (q (w 0xcc459e40718012 0x96426784b90826 0x19ac3b7881d0e4a 0x125c24a87f10c8e) (w 0x176c2ee85e108b2 0x7e439c827f12ea 0x2cda048c2670366 0x95433387510726)) (q (w 0x2fc0878b2702ba 0xf9c03f80170666 0x1e3200bc4250812 0x2411380170106) (w 0x441bb837d00ce 0x5e020801b0002 0x19c0028083157d 0x1c4008837706fa))) (q (q (w 0xdf40338001084a 0x1ca038c01106ee 0x57414180430092 0x174404886a901ba) (w 0x1c4087808302ee 0x99c00b800507a6 0x24204801b0082 0xddc1be8067084a)) (q (w 0x3a000c0010022 0x2bcc1da8009802a 0x64004400f877e 0x4614989fa8013) (w 0x241a00ac495100d 0x5e1d5829f0856 0x41c5c7822f1151 0x4f200dc2990c8e)))) (q (q (q (w 0x27cc1f84041892a 0xee41e3800880e3 0x1fe11888dc80e7 0x20e0e1826711b9) (w 0x22ba048c0010e2d 0xf441f740b38b5e 0xf4429240b98652 0x34e11e8568817f)) (q (w 0xb42075c1d1021d 0x94408740ed8906 0x3fe0f7810e81ef 0x43a080c1f3021d) (w 0x1f3408741058f96 0x44e0fb810e820f 0x43a085c10b021d 0x9340874115839a))) (q (q (w 0x436086810e824b 0x46208bc117021d 0x954087411983b6 0x4ee125810e8267) (w 0x43a09ec8a5021d 0x2254087413f922e 0x53e4b8810e8297 0x43a0a9c969021d)) (q (w 0x289c08741559212 0x5762b2810e82b7 0x43a0afc39d021d 0x20b408740e981d2) (w 0x5de216810e82d7 0x43a071c0e3021d 0xe3c08741838fd6 0x62e0c5810e832b))))) (q (q (q (q (w 0x87a0cbca91021d 0xa94087419983b6 0x7061e6810e8337 0x43a005c00b021d) (w 0x154087407580ea 0x6e00d810e80ab 0x1dfc087c0010eed 0x50c4ab82c88397)) (q (w 0x72c0028786839b 0x20ac14f80cc839f 0x11a43ee8b1917a6 0x48611a8120819b) (w 0x1e3a052c0050149 0x34a0e8c7870002 0x2842040c3a10102 0x75e1d080d30b32))) (q (q (w 0x299c20b85310ad5 0x3ac07341d981ba 0x47608e87fc81cf 0x1c720edc6df0971) (w 0xccc40340918122 0x77e19982ec83bb 0x2920f3c1930871 0x8ec04141e98c16)) (q (w 0x13d41a5836c83df 0x9b409188ae83e3 0xa601480a483e7 0x2ad4508840f0515) (w 0x7d63ee83a1047a 0x13ec2678a3d0a59 0x7f61ef82cc83ef 0x7fe33f80011701)))) (q (q (q (w 0x15ea100c37b0af5 0x73a104c37b06fe 0x1243b541cf8002 0x86e06880a9042f) (w 0x29200ec04f0039 0x1143b5421f91b2 0x8aa022c0910096 0xe840e5404b89fe)) (q (w 0x72a110c0010f8e 0x17ea111c001101a 0x24dc02585fd081a 0x1f7447e8aa31142) (w 0x89611e84fd1076 0x2e94070832f0589 0xf5c1b185950bfa 0x2a845c6881d084e))) (q (q (w 0x17bc30a869704f6 0x23411285dd0b96 0x13f43f6823d012a 0xb92070c88511b2) (w 0x144c1ac893702ce 0x213c2ee86910ca2 0x171441d85c70ade 0x298c160839b0756)) (q (w 0x13f444280e101a6 0xdc16340e1847a 0x4360868090844b 0x292075c0eb0201) (w 0x11c048422784ea 0x1240aa818c808f 0x98c0d485b8831b 0x105c58b827b0502)))))) (q (q (q (q (q (w 0x7760ee87c28457 0x1ad200fc01f0131 0x84427786cb01b6 0x26608a80430072) (w 0x2c40b5813f04b9 0xdec3b5857b02ba 0x1ad4024837f06ea 0x1d41bf86cb01b6)) (q (w 0x2e5a04cc1150132 0x2c608a80c3027e 0x9c5cb80e3020d 0x1f04058876b020a) (w 0x264006837f00ea 0x36e27781888133 0x1b2a04cc0990f3a 0x41604c80db01ba))) (q (q (w 0x2c413880690435 0x3408a815b0d6a 0x41404c80db01be 0x2c64c4852c8133) (w 0x1eba06dc5730149 0x40c5410588ae 0x57611e8196820f 0x2920c5c45910f5)) (q (w 0x125c0204197910a 0x85613782148083 0x26c203dc07b0149 0x6c4078421b89fa) (w 0x8de225809081e3 0x242122c4490121 0x110c048424b887e 0x6e60dc8090849b)))) (q (q (q (w 0x242027c04f0121 0x42c048404d809a 0x4a609480908217 0x242095c12b0121) (w 0x424048412d825a 0x2460a680908213 0x4da09ac1390269 0x4e408d41378272)) (q (w 0x46609c81188237 0x6d2028c13900a1 0x115c01d41398952 0x53608684228077) (w 0x5320dac115016d 0x4329414d848a 0x43d642518ed6 0xf5421b42558f76))) (q (q (w 0x19da12dc3f507e6 0x74e14c8b3703a6 0xc1400185eb056d 0x50416582c7006e) (w 0x3f414c85a70bde 0x6402d81d2806f 0x26d40638303015e 0xe4c1cf822f0472)) (q (w 0x19dc0fa89950cea 0xdc4058647166e 0x12402180bb04a2 0x7441ba879d0c1e) (w 0x24c36580fd0532 0x66530877f038e 0xde38080a30f85 0xdc057c0fd0175))))) (q (q (q (q (w 0x24c36582990726 0x1f1c07e875f0d6a 0x1ecc14d874b047a 0x8c411c85a71272) (w 0x71c04a87bb011a 0x192c23c8674806f 0xd54165860d0666 0x8f42f78299006e)) (q (w 0x71c07786550472 0xdc19582ca806f 0x24e411285ef0532 0xde2f785a70532) (w 0x17bc2d382250281 0x10dc0c781e28177 0xb1c4f28305038a 0x3f414c8b0d0596))) (q (q (w 0x23404a855f0006 0xa6407e80bb038e 0x1eec2d385ef006e 0x3c435a40378c1e) (w 0x1dfc14c81c70032 0x7441ba879d14c2 0x1f0c257836a8033 0x1a3c5c440bb8f3a)) (q (w 0x506308884f0b8e 0x1012015c02b0231 0x82c108825f09ce 0x1fc43eb84f3025a) (w 0x74e0238250831f 0x14ea0fac10b0225 0x3840524225909a 0x1e74000879481c3)))) (q (q (q (w 0x90c11a845484bb 0x11f40e0800a84cb 0xe601c809084d7 0x24624481090841) (w 0x11c084c04d04a1 0xb420eac1d504db 0xd4c3aa406d80da 0x9ce1a982ca84df)) (q (w 0x5dc0dc80390211 0xe608680eb048a 0x12c2fe846f0a35 0x2aac089410996da) (w 0x434210842305f6 0x3fa0bbc4070496 0x26413f42759302 0xeac082408b8116))) (q (q (w 0xde2082c5170a2a 0x8f42bf42818386 0x8f402c428383ae 0xa261db81fe80b3) (w 0xa2e096854104d9 0xa3e27a81d5041d 0x1172048c0911595 0x1224455800907c6)) (q (w 0x14a2004c00d090e 0x6ea14dc4e104ae 0x8ac21b41bb801a 0xb4214ec3d507d6) (w 0xf3c19583ed0456 0x5cc01580b0853f 0x14b406584df005a 0xc4024828c8057))))))) (q (q (q (q (q (q (w 0xdb40f88355174a 0xf3c14f82c9055e 0xb600684f50796 0xc624b81a502a1) (w 0x5203fc1c500fd 0x103c1fc401587aa 0x69c258876103d6 0x171c3358277035e)) (q (w 0x1a7c34b869b15be 0x2c6199833d092a 0x2b7c25a8497162d 0xe54058843700da) (w 0x1be2058c3eb073e 0xa3c138824f0c52 0xf9c1c983770aa2 0xddc3e14151801a))) (q (q (w 0x177c444826e82e7 0x20ac24b80f2834b 0x69403f82e900da 0xe5400a85bb0426) (w 0x1a7a079c333073e 0x2c439282311516 0x9ba058c3eb0386 0x2c400385cf1232)) (q (w 0xddc3a540b181e6 0xd8439c80b101e7 0x2c413380f28163 0x5442878361041a) (w 0x208c00340b182e6 0x2ca079c26704f6 0x14fc4ba869f0302 0x2ce13383d50932)))) (q (q (q (w 0xc94403830b1119 0x1fc56d882b140e 0x1fe041823904ce 0x1f6050807d04d9) (w 0x93423e84070121 0x2a5c2e74091801a 0x1f401ac1f3006a 0x172a03ec29906c2)) (q (w 0x70c03e8203094e 0x2443d4407d84ce 0x10dc2c487b300fa 0x1eec03f817f0166) (w 0xe7c05883770ed2 0x96a03ec393072a 0x20ac08183250c76 0x1fe1188239162e))) (q (q (w 0x1a7c13983e91365 0x173c2d781ed1232 0xc0f98123006a 0x78403f80b3086e) (w 0xd8403e835301e6 0xe7c1bb87690f76 0x1ad2001c267072a 0x1f606f8035809e)) (q (w 0xddc3a583770006 0xc14587b28007 0xcd401a400386ee 0x20e079808280ff) (w 0x72a048c1850899 0x1dfa001c3710006 0x1b2c1d180a186e2 0x436340b18006))))) (q (q (q (q (w 0xc05881cb0746 0x282001c0b106de 0xddc00187c70742 0x2841b781ca8007) (w 0x12412840b18742 0x31405480b38086 0x128c0f340c580b6 0x268433f80d70572)) (q (w 0x22ac5ca8069018a 0x316006840709e2 0x3c435a80af0f52 0x2c43e3839306a6) (w 0xc05083a30d96 0x19ac05d40af8f86 0xc5c1f9822f0c6a 0x2ee3e1833307ce))) (q (q (w 0x20ec3358b6303b5 0xf540d985dd0bc2 0xe543b487bb053a 0x1ad2078c7c3073e) (w 0x3c405d80df018a 0xccc05781c70f52 0x2c43e380030726 0x1f0c05083a30d96)) (q (w 0xd8400c40af8f66 0xbc12b811881e3 0x4c23e8b750056 0xd443e380f10f52) (w 0x2c400183930057 0x2bc05083a30d96 0x1cf2001c3770f66 0xdd43ce405f80be)))) (q (q (q (w 0x1dda001c00306ee 0x732057c7b50742 0x582058c5671232 0x3409d40f1801a) (w 0x40e006814a81e7 0x2b2a091c00d02b5 0x340bc413b801a 0x5460068b968297)) (q (w 0x25720adc00d11e9 0x3422e4161801a 0x5e60068b9482e7 0x642051c00d0145) (w 0x3401c4181801a 0xff405e8030801b 0x2f6530877e8073 0x374041c3610106))) (q (q (w 0x6163ce86cb0476 0xfc429a85dd053d 0x3742ab85550996 0xa2c3a540938126) (w 0x2820c2c7b3030a 0x1eec3b480030126 0xdd40c2879d0d96 0x2684011867e8127)) (q (w 0x28602182168047 0x21cc4d18033165d 0x16bc3f8827f1542 0xfd431d862f0bca) (w 0x20c11c823100fe 0x1eec001826700fa 0x1ecc145874b0386 0x28a40ef40338f3a)))))) (q (q (q (q (q (w 0x1cc2b880b080fb 0xd8400380c50b9e 0x1f0c3ce833309e2 0x7e404987b3080e) (w 0x1dbc18382ca800f 0x18c433386970a6a 0x5242aa8b170bde 0xe40b286b5000e)) (q (w 0xccc3dd800304ce 0x1ea43e181b30f3a 0xd8400c83710efe 0xdb414d8172800f) (w 0x6ec03982b907c6 0x2c2004c4f10012 0x26ec52086350926 0xe60d9833301be))) (q (q (w 0x1c3a585510011 0x101c01c86b50126 0x1f0c1b080190f52 0xc3d984f10f3a) (w 0x261b08080800f 0x179440d88890059 0x1364348868b07aa 0x243a584fd10d6)) (q (w 0x1f1c11e80d3011a 0xccc3dd8769000e 0xe435a83710efe 0xd8400c87a9080e) (w 0x1ecc278879d0f86 0xaa003c0330006 0xcc3d987a90b0a 0xdc43bf850f000e)))) (q (q (q (w 0x2cdc01b40098126 0x663ce80330006 0x261b8877f0012 0xb22012c4a90049) (w 0xdb426682af0646 0x19fc0b983490902 0x2a3a015c1a11342 0xae0d0802b08fe)) (q (w 0x124c0b983cb0a71 0xd0c26684c3037e 0xa0c12f802308fe 0x13c427e854d0056) (w 0x75c34b85ef05c2 0x8a435a80250e96 0x1dfc001879d047a 0x10ec3e3809306e2))) (q (q (w 0x1dfc00c87a90f66 0x1c019800906e2 0x1d12001c37706ea 0x8ec17340078002) (w 0x6600087b08013 0x2a12011c16f127d 0xc6c01f402584e2 0x1fd40d5402b90f2)) (q (w 0x2e4084402d91d2 0x284442786310d1e 0x22019c3a1044e 0x148201bc0dd102a) (w 0x13742738af70832 0x21c00e835f01a2 0x28424983470152 0x1a402781b310b6))))) (q (q (q (q (w 0xdc36583c502f2 0xccc2e887b30d6a 0x1f1c2bd826707a6 0x15443e180030f1e) (w 0x140c573403987ce 0x27c4072832b011e 0x8ec004803703de 0x26c13383d301ba)) (q (w 0xc22004c27d013a 0xf4c01a80df11a6 0xde001878f04ce 0xdc117893b04d9) (w 0x1b2c3e3857b078a 0x1e3c3b487bb0012 0x46400940378006 0x5e4024801d02ae))) (q (q (w 0x3e4184407f878a 0xdc3d9807f0d6a 0x1eec3b480090d96 0x15ec133878f07a6) (w 0x2601c80030f8e 0x1840f1809d003d 0x1a7c01485c704fa 0x2411e8111147e)) (q (w 0x1e3c1e981c304ce 0xc5c0c740098006 0x37411d83f30c5e 0xd200fc33307a6) (w 0xf4c0c7862f0f9e 0xf9201bc78f0f66 0xc9c068838d05d6 0xac097806902e6)))) (q (q (q (w 0x37c0a881610d6a 0xf140dd80bb02f6 0x1ecc279855107a6 0x22a01cc3e70f1e) (w 0x1a627e81b313de 0x98c41580410749 0x1fec06a849700d2 0xccc11e84fd005a)) (q (w 0xe42bd402d8366 0x6cc0db802d0f8e 0x1ecc00f86cb006e 0xf4c3dd87690f86) (w 0xc3c780090e96 0x4b40ea8210803f 0xb63a587b309e6 0x2fc16840378012))) (q (q (w 0x18bc115851d132e 0xb5201cc0dd0bb6 0x27a020c3091026 0x134415981e50112) (w 0x14cc41d88a706ce 0x160c0ec865d0bba 0xeb44cb80bf0b62 0x8ec06e83d30a3a)) (q (w 0xe601c87f10fae 0x924153819d04a1 0x10c23e8b75080e 0x97c015801d0092) (w 0xe431d85e514ce 0x1ecc27980410d6a 0x2f94142877f0f8e 0x1eec3b480dd0476))))))))) (q (q (q (q (q (q (q (w 0x1e3c004874b07a6 0x7c25483e70006 0x23c4050402b806e 0xacc58d80d28073) (w 0x29446080db0442 0x1e3c004877f0af6 0x1ad436580390006 0x1e3c1e980370082)) (q (w 0x243a5802b0006 0x6c403b40398f66 0x14c19a80df0612 0xf4c05180cb0d6a) (w 0xdc00f80090e96 0x15ec1e2878f045e 0xc01c823d0f8e 0x263d9802b0d96))) (q (q (w 0x98416f830d0abd 0x1f5c102828100c2 0x19942d785c700b2 0x7e0e181b30ce2) (w 0xae47780fd0281 0x1dfc01bc0090835 0x1eec3b480e10073 0x1d2c13380030f1e)) (q (w 0x14e056814a8083 0xc3c781e90071 0x215409687b280b3 0x1b2c020826d0f82) (w 0x14c33f406180b2 0x12c2dd4053870e 0x183434d8baf02b2 0x1a611e85e10d1a)))) (q (q (q (w 0x13cc2038b990161 0x19ac0d983370f66 0x33c011819880ef 0x2af402d8a230802) (w 0x1ad40fe80530682 0x6dc3d4806900ee 0x1da42a581b30d02 0x1b2c00280410f76)) (q (w 0x1843e180a503d2 0x1e74001878f0072 0x97c10c40238012 0x1dc2f286b51652) (w 0x8f443580690d22 0x3c36c83030f52 0x1eec3b480230726 0x1f0c05281e90d96))) (q (q (w 0x1e3c004879d00c2 0x3e02080390006 0x282011c0590d95 0xbc40b940399752) (w 0xefc588838700d6 0x5c40c080ca80a7 0x92424084c7057e 0x10427980230876)) (q (w 0x243ce833b05a6 0x1663d9800f093a 0x1a65868299028d 0x101c07d805902b5) (w 0x8c3d9800f0876 0x207c4c340598082 0xf41ed406b84f2 0x1ac12f80d7007e))))) (q (q (q (q (w 0x101c02c85370926 0x1dfc03487a90876 0x1ecc279823d006e 0x8043e386b50362) (w 0x1e74030800f0006 0x41201ec0410012 0x9a413186970fba 0x124c0b1806b1442)) (q (w 0x101c07d853701e2 0x1dfc03487a90876 0xf2c1ef8215006e 0x13cc27e823d0952) (w 0x1f1c35a81b10f66 0x3c01180030402 0x104004879d00c2 0xd541318010806f))) (q (q (w 0x58c10d8279063a 0x56c2f287f11036 0x9434886850d16 0x2c44435877f0606) (w 0xdc01e83930776 0x1eec3b486b50362 0x1e3c11e84a900c2 0xc10087c709fa)) (q (w 0x243ce800f0046 0x33c17840118082 0xe1c02d8abd0332 0xc01182010072) (w 0x243ce8011068a 0x441a28053001e 0x243ce800f0046 0xea444f40098082)))) (q (q (q (w 0xa14363400f848e 0x3a008c0090002 0x13f43c686c10666 0x443da400f8f22) (w 0x3c004800107a6 0xdf43bb400f8006 0x14008c0090002 0x374007800303a2)) (q (w 0x24000825d0d8e 0x8e1bf8008801f 0xdf4004400f801e 0x2940e78780804b) (w 0x94004800303a2 0x2d443fa81bc806f 0x1e545f487768073 0xa42a785b2807b))) (q (q (w 0x1ddc01e87a1046e 0x3c05a80090002 0x97401b80250a1e 0x82014c00303a2) (w 0x77c00f863b0356 0x3bc019829315fe 0xccc11e81c302ea 0x215200fc095011a)) (q (w 0x17fc3e08271026e 0x1d14024804304a2 0x34c11486b1003e 0x143c00780af0eee) (w 0x744307823d004a 0x2400080390006 0x3e12e8029006e 0xdfc00780190011)))))) (q (q (q (q (q (w 0x204c4dd400f8012 0xc10f81d08033 0x13c358401f8022 0x44307807b01be) (w 0x43d6800303a2 0x18c1b340218012 0x75c30a83d301b6 0x2400086050f42)) (q (w 0x8f4015801f001e 0xe840698095011a 0x8400181d1014a 0x8c12e40038022) (w 0x14942dd40038006 0x37428e8997140e 0x3e1e182888013 0x2a6a008c2bb04a1))) (q (q (w 0xc086824502a6 0xc0998a86803f 0x92c09587e68043 0x99c40387b30926) (w 0x40c06e833307a6 0xc08681830d96 0xdf43e1874b0836 0x7c09e81010226)) (q (w 0x275a00fc003021a 0x24ec26b849f161e 0x841e281330276 0x179420b40238006) (w 0x8fc119863b089a 0x235403883f10606 0x3e06e8393001e 0x127c2ed88df0239)))) (q (q (q (w 0x8bc08182e710ca 0x9600180dd07a6 0xe6411f82330c35 0x27c433f80f1074e) (w 0x13ec28385091166 0x37400780250a5a 0x2dd415180230d96 0x10ec20380550026)) (q (w 0x12a41e9860f0f66 0x7c12a826708fa 0x7043d940138006 0x1d2c012c0030047) (w 0x20e2009c37d0026 0x1ecc365810701ba 0x15440d9833302be 0xf4c1f3801f0f86))) (q (q (w 0x7441be80030026 0x4e064837108b6 0x7e001812513fd 0x27c406f80450d69) (w 0x8bc1e984fd04ce 0x434009811301d6 0xa622d8a610006 0x1b2c050800301cd)) (q (w 0x1a7435a8811141a 0xae1e98111033e 0xa4530845b0026 0x80c08f8b548027) (w 0x1ce42dd8a45040e 0xda402b829703f2 0xc27a81888053 0x4c011874a8067))))) (q (q (q (q (w 0x9b2009c37d0006 0x8e001810d01d6 0x2606e800904a5 0x2201bc9f501e1) (w 0xda01cc5e51022 0x154a01bc49f0206 0x55405086b50032 0x99c27e86e30d96)) (q (w 0x1d2c06483a10006 0x6600980230efe 0x16141358055006d 0x4c00c847d0f66) (w 0x4200cc78f0006 0x135c27083e3022e 0x161c294807301fe 0xc099815506d6))) (q (q (w 0xec41380308023 0x11c427e82350242 0x162c594403188de 0xf3c23782d10062) (w 0xe8403e896b07aa 0x1b2a018c3330366 0x9fc35a80dd031a 0x99c3e181b30aa6)) (q (w 0x2cca01bc0030e96 0x119c00886cb0446 0x19ac4088b270f66 0x32401b85e10bc6) (w 0x102413385510062 0x1d2c3dd83e70e72 0x1f0c19980130efe 0x4601180190f1e)))) (q (q (q (w 0x4c3bf821f0e95 0x2940e840118022 0xc600981ca8033 0x441bb81d1043e) (w 0x4600880010e8a 0x4c3b9837f0efd 0xc07b40378022 0xf600180b68077)) (q (w 0x45201fc00301fd 0xc09940418006 0x11600181888087 0x4f2024c00301e5) (w 0xc09f40538006 0x166001810280af 0x48a02dc00302a9 0xc04b40618006))) (q (q (w 0x1a600180e880c7 0x38a038c00302d5 0xc0c140738006 0x1ee001810680ef) (w 0x66a03ec0030329 0xc0e0407f8006 0x2e001800a8103 0x15203ac00300e9)) (q (w 0xc00d40558006 0x20e001810a8037 0x32043c0030131 0xc0da400d8006) (w 0x22e00181f48113 0x53a046c0030299 0xc0bb408f8006 0xe00182748127))))))) (q (q (q (q (q (q (w 0x3c204ac01104b9 0x4c02a800b093e 0x74400f83730f66 0x324052847d0a8e) (w 0x7e07a803e8017 0x234365829114e1 0x361bf8407001a 0x137426d894f04a1)) (q (w 0x1bc15e859e811b 0xc02037c3df093a 0x234024849f0262 0x13ac17e807f0196) (w 0x101c58881ff08fe 0x3041bf87b30876 0x23203fc4d709b6 0x137403f806f011e))) (q (q (w 0x31a03fc37f0f66 0x127c0788049010a 0x101c0098b110a6e 0x35a02ac43b00aa) (w 0x10c418d81350326 0x12741ef824900de 0x10ec203807f00aa 0xdd41bf87b3001a)) (q (w 0x197414382a880ab 0x261c1ec849b0122 0x6a434287f10fa2 0x90c0be886b0346) (w 0x3402a86cb075e 0xdd40e8840904ce 0xdfc3d980370016 0x43e1400b812a)))) (q (q (q (w 0x2e005800d8f62 0x2c3a0837f0e95 0x29c54f400b8022 0x72411a80650b1e) (w 0x21ca01bc82b05a2 0x99c08f8ba709a2 0x25202ac7f10fb6 0x24c3d9406586ea)) (q (w 0x2c25480130af6 0x1fe04a837f00ca 0xd52042c0650f1d 0x15440e8bd30bf2) (w 0x2740cb84fd0fe2 0x23e12082350136 0x4e4132811f0285 0x16942f6866504fe))) (q (q (w 0x2c0d980110bb6 0x17e454b40918482 0x23c40e860d06c6 0x1eec39c80910fe2) (w 0x1fc005826709fa 0x1dfc032857b00ce 0x21404d809d0026 0x239c0258036811f)) (q (w 0x125c3ed87dd11fa 0x2ca403585db0bba 0x6cc0be826709fa 0x56409c80ec8097) (w 0x17b4303866504fe 0x4439c85db0b4a 0xd72008c00b0366 0x1540148bd303f6))))) (q (q (q (q (w 0xf5c00887db0fae 0x8d4120808f0dee 0x6cc0cb817d0096 0x1dfc3dd806704ce) (w 0x1ce400980850af6 0x2e005807f00ca 0x2e005837f0129 0x2c003c0070e95)) (q (w 0xf2008c0330017 0x440e84013845e 0x4e00988e08023 0x4dc2d6808d0089) (w 0x15c0a880c30416 0x8c0408041007a 0xc40058069000a 0x20c0e940058022))) (q (q (w 0x26b2005c07700b6 0x460028043078a 0x32435a83a114fd 0xa6402d800b0166) (w 0xd2005c0050f52 0x1b2c1d188f91376 0x2e00287a90016 0x8e35a805b0165)) (q (w 0x2c06e80df0d96 0x154c55785f08017 0x1d2c3d482990046 0xe8c59b4023800a) (w 0x177431880088053 0x8c36580290013 0x1ea43a587bb0e72 0x1e7405e80050016)))) (q (q (q (w 0xfcc40287248017 0x1e3c019800a8047 0x1c404582508017 0x10427e80128053) (w 0xc6121845e8027 0x2e0e883770015 0x24a2019c0050f51 0x6b4219844d0606)) (q (w 0x205c0bf812b093e 0x8bc02c8023100e 0x11c35a8029066a 0x374133824d003a) (w 0xd8403e86cb0f66 0x1dfc002800b07a6 0x1f0c00580a50192 0x13c18486b4803b))) (q (q (w 0xf4c06c869d1022 0x76016801d0016 0x640e5802986fa 0x72a016c00b06c2) (w 0xa4025c00b043e 0x1d140438012809f 0x17c1d0800107a6 0x13c014800b0027)) (q (w 0x46a00ec01d005a 0x8401f8003090a 0xf1400884e109d2 0x7a001c0050086) (w 0x119c1af841309d2 0x133c0fb852d0522 0x394589401189f6 0x235413d8a93074e)))))) (q (q (q (q (q (w 0x140c0088415045e 0x99c1e984d1099e 0x26004864701ba 0x207434f80390d39) (w 0xc365800f0012 0x1ea43dd83d304ce 0xe002800b0f86 0x26044848d00b1)) (q (w 0x324001874b0082 0x1dfa001c01d0c1e 0xe0058003014a 0x1074017807505e5) (w 0x14c02b815d0236 0xac3a58041010e 0xc00e80050016 0xc1c0800a8007))) (q (q (w 0x1d12007c37d0007 0x43c10f84bb008a 0x3c00180010016 0x104414a806c8007) (w 0x1dbc26782590972 0x191c3f8866b103a 0x125c318862f0c6a 0x77400a83f30046)) (q (w 0x1eec36580dd0666 0xf4c064803300fa 0x7e439c80030952 0x2943bf800b04ce) (w 0x24064400f8016 0x26007874b0082 0x1ad41af8a230559 0x1f3c04584e90726)))) (q (q (q (w 0x2044117815d0b82 0x1a7403c86cb0fba 0x364133821d0d2e 0x13f41e9803308d2) (w 0x24001800b000a 0x1e40b487b2801f 0x184094803d045e 0x1d2c10e80410d96)) (q (w 0xf4c007803308d2 0x2427e80030016 0x24015800a801f 0x57403c400f801e) (w 0x1d2c3d9804100f6 0x3c1e9803308d2 0x3e00480030016 0x1f8a008c21f0efd))) (q (q (w 0x11a43bf874b010e 0x2400780110066 0xe001800b07a6 0x640e5400986fa) (w 0x3e004800b06c2 0x3c00980090095 0x97400580030012 0x1400087a88007)) (q (w 0xa000c0050f42 0xdd4001400986f6 0x74a007c1d10017 0x942008c08b00e2) (w 0x13402383fb1752 0x6e4126849f05ee 0x117c1c987b3000a 0x4411780490076))))) (q (q (q (q (w 0xd842bd80010006 0x243bf80a509fa 0x1dfc0528bd5001e 0x46000800f0012) (w 0x1b2c009c3af0061 0xd841008002802b 0x244403782508033 0x32c05580f100ba)) (q (w 0x760248ba9018e 0x741c9822d11dd 0x62c0bf81a3023e 0x14f454c83cb07ae) (w 0x65c36582670006 0x1ecc00084fd02da 0x3243a580090efe 0x1da400780110032))) (q (q (w 0x18c08f89d8803b 0x144c3d28b8d006e 0x1f7444081671326 0x17942d785a91016) (w 0x7434f86970d32 0x1da43dd819702da 0x64064800109fa 0x1d2c004877f04ce)) (q (w 0x1dfc009800f0022 0x32400084fd0012 0xb1a009c00f0032 0x177c1eb8889024e) (w 0x9fc112853d030e 0x9c039401d90ee 0x104061820f00a2 0x9fc40f801c803f)))) (q (q (q (w 0x1ad40d8801f04be 0x5200ec08703f2 0x5b400e80a10f82 0x243bf80750532) (w 0x6406484fd0026 0x1eec008800f0002 0x4e1bf80028023 0x822006c00d0022)) (q (w 0xe06480030016 0x6c33386dd0069 0xc00687a90efe 0xe00980050012) (w 0x1a5c06c801713f5 0x90424b8495019a 0x99c1d8880104aa 0x13f42348145000e))) (q (w 0x6cc00081cb014a 0x3c00680090006 0x980250e72 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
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
  intro h12 h28 h32 h36 h41 h44 h51 h52 h58 h59 h63 h64 h74 h75 h76 h79 h80 h92 h100 h122 h127 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R (R (R u76 (R (R Z612 u74 74) u75 75) 76) u80 80) u92 92)
  have u108 := (R (R (R u76 (R (R Z614 u74 74) u75 75) 76) u80 80) u92 92)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u4 := (R u68 Z141 68)
  have good : Claims4 f s2695783 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z1363 u28 28) u59 59),(R Z2485 u80 80),Z3668⟩,⟨(R u1 Z417 1),(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2792,Z3866⟩,⟨Z901,(R u101 Z1941 101),(R u57 Z3112 57),(R Z4012 u60 60)⟩,⟨(R u21 Z1130 21),(R u108 (R Z2270 u100 100) 108),Z3424,Z4122⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1482 85),(R Z2589 u122 122),Z3737⟩,⟨(R (R Z534 u12 12) u15 15),Z1732,Z2842,Z3898⟩,⟨Z944,Z2009,Z3194,Z4034⟩,⟨Z1182,Z2341,Z3505,(R Z4141 u51 51)⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1515 32),Z2678,Z3773⟩,⟨Z717,(R u36 Z1819 36),Z2897,Z3951⟩,⟨(R (R (R Z1013 u4 4) u28 28) u52 52),Z2052,(R u63 (R Z3237 u59 59) 63),Z4056⟩,⟨Z1235,Z2371,Z3566,Z4159⟩⟩,⟨⟨(R Z296 u69 69),(R u32 Z1554 32),(R u101 (R u85 Z2742 85) 101),Z3823⟩,⟨(R (R Z799 u12 12) u15 15),(R u101 Z1898 101),(R u121 Z2940 121),Z3996⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2170,Z3326,(R Z4090 u51 51)⟩,⟨Z1305,(R u79 Z2421 79),Z3617,Z1305⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1378,Z2541,Z3708⟩,⟨Z465,(R u101 (R u65 Z1692 65) 101),Z2797,Z3875⟩,⟨Z922,(R u37 Z1961 37),(R u121 Z3138 121),Z4018⟩,⟨(R u21 Z1144 21),(R u101 Z2304 101),Z3430,Z4127⟩⟩,⟨⟨(R u68 (R u65 Z65 65) 68),(R u85 Z1490 85),Z2630,Z3749⟩,⟨(R u79 Z645 79),(R Z1759 u100 100),Z2859,Z3907⟩,⟨Z967,Z2019,(R Z3206 u122 122),Z4040⟩,⟨(R u32 Z1193 32),Z2345,Z3510,(R Z4145 u60 60)⟩⟩,⟨⟨(R u76 (R u68 Z178 68) 76),Z1525,Z2686,Z3778⟩,⟨(R Z721 u80 80),(R (R (R u36 (R Z1843 u4 4) 36) u44 44) u52 52),Z2909,Z3957⟩,⟨(R u68 Z1025 68),(R u121 Z2102 121),Z3307,Z4061⟩,⟨(R u57 Z1248 57),Z2376,Z3572,(R u57 Z1248 57)⟩⟩,⟨⟨(R u79 Z334 79),(R u63 (R u32 Z1562 32) 63),Z2764,Z3828⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1908 37),(R u121 Z2944 121),Z4000⟩,⟨(R u21 Z1081 21),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3333,(R Z4097 u60 60)⟩,⟨(R Z1313 u58 58),Z2437,Z3645,(R Z1313 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1391 u75 75) u92 92),(R (R Z2562 u52 52) u58 58),Z3715⟩,⟨Z477,Z1712,Z2804,Z3879⟩,⟨Z926,Z1983,Z3178,Z4024⟩,⟨(R u85 Z1157 85),Z2325,Z3469,Z4131⟩⟩,⟨⟨Z88,(R u32 Z1501 32),Z2642,Z3759⟩,⟨(R u79 Z656 79),(R u36 Z1770 36),(R (R Z2880 u52 52) u64 64),(R Z3911 u51 51)⟩,⟨Z981,Z2025,(R u63 Z3225 63),Z4044⟩,⟨(R u32 Z1199 32),Z2353,Z3517,(R Z4150 u51 51)⟩⟩,⟨⟨(R (R u68 Z190 68) u100 100),Z1543,(R Z2696 u100 100),Z3810⟩,⟨(R (R u79 (R Z771 u75 75) 79) u80 80),(R u37 (R Z1888 u5 5) 37),(R u57 Z2925 57),Z3982⟩,⟨(R u21 Z1045 21),Z2117,(R (R Z3315 u96 96) u127 127),Z4082⟩,⟨(R u121 Z1271 121),Z2387,Z3578,(R u121 Z1271 121)⟩⟩,⟨⟨(R u79 Z346 79),(R u79 Z1596 79),Z2768,Z3832⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1915 37),(R u121 Z3039 121),(R Z4004 u51 51)⟩,⟨(R u85 Z1105 85),(R u108 (R u76 Z2253 76) 108),Z3339,Z4114⟩,⟨(R (R (R Z1337 u74 74) u92 92) u122 122),(R (R Z2458 u44 44) u64 64),Z3654,(R (R (R Z1337 u74 74) u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1456 21),Z2579,Z3721⟩,⟨(R Z481 u12 12),(R u36 Z1726 36),(R u63 Z2826 63),Z3883⟩,⟨Z930,(R u101 Z1996 101),(R Z3183 u58 58),Z4028⟩,⟨(R u85 Z1169 85),Z2333,Z3488,Z4136⟩⟩,⟨⟨(R u68 (R u65 Z117 65) 68),(R u32 Z1511 32),Z2646,Z3763⟩,⟨Z683,Z1808,(R (R Z2885 u52 52) u64 64),Z3943⟩,⟨Z989,Z2031,(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4051⟩,⟨Z1215,Z2365,Z3525,Z4155⟩⟩,⟨⟨Z287,(R Z1547 u96 96),(R u37 (R u21 Z2716 21) 37),Z3817⟩,⟨(R u79 (R Z776 u75 75) 79),(R u101 Z1892 101),(R u121 Z2936 121),Z3986⟩,⟨(R u85 Z1061 85),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3321,Z4086⟩,⟨Z1282,(R u63 Z2399 63),Z3613,Z1282⟩⟩,⟨⟨(R u68 Z392 68),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2777,Z3840⟩,⟨Z896,(R u101 Z1936 101),(R (R Z3100 u92 92) u122 122),Z4008⟩,⟨(R u85 Z1110 85),(R u108 Z2261 108),Z3395,Z4118⟩,⟨Z1341,(R u108 Z2466 108),Z3661,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z1364 u28 28) u59 59),Z2488,Z3670⟩,⟨(R u65 Z449 65),(R u37 (R u1 Z1666 1) 37),Z2793,Z3868⟩,⟨Z903,Z1958,(R u63 (R u57 Z3117 57) 63),Z4013⟩,⟨(R u21 Z1131 21),(R u37 Z2278 37),Z3425,Z4124⟩⟩,⟨⟨(R Z61 u4 4),(R u85 Z1484 85),(R Z2591 u122 122),Z3739⟩,⟨Z625,Z1755,Z2851,Z3900⟩,⟨Z953,Z2011,Z3199,Z4036⟩,⟨(R u32 Z1187 32),Z2342,Z3506,Z4142⟩⟩,⟨⟨(R u76 (R u68 Z172 68) 76),(R u32 Z1516 32),Z2680,Z3774⟩,⟨(R (R Z718 u74 74) u80 80),(R (R (R u36 Z1839 36) u44 44) u52 52),Z2906,Z3952⟩,⟨(R (R (R Z1014 u4 4) u28 28) u52 52),Z2053,Z3301,Z4057⟩,⟨(R u57 Z1239 57),Z2372,Z3568,(R Z4162 u60 60)⟩⟩,⟨⟨Z300,(R u63 (R u32 Z1557 32) 63),(R u101 (R u85 Z2745 85) 101),Z3825⟩,⟨Z830,(R u101 Z1901 101),(R u121 Z2941 121),Z3997⟩,⟨Z1076,Z2188,Z3327,Z4093⟩,⟨(R (R Z1310 u28 28) u58 58),(R u79 Z2426 79),Z3618,(R (R Z1310 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R Z1388 u75 75) u92 92),Z2547,Z3710⟩,⟨Z466,(R u101 (R u65 Z1698 65) 101),Z2798,Z3876⟩,⟨Z923,(R u37 Z1970 37),(R u121 Z3150 121),Z4020⟩,⟨(R u21 Z1145 21),(R u101 Z2313 101),Z3445,Z4128⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1493 85),Z2636,Z3752⟩,⟨(R u79 Z647 79),(R Z1760 u100 100),Z2862,Z3908⟩,⟨Z969,(R u36 Z2022 36),(R Z3207 u122 122),Z4041⟩,⟨Z1195,Z2346,Z3512,Z4146⟩⟩,⟨⟨(R u68 Z179 68),Z1532,Z2688,Z3780⟩,⟨(R (R Z723 u74 74) u80 80),(R (R (R u36 (R Z1844 u4 4) 36) u44 44) u52 52),Z2910,(R Z3958 u60 60)⟩,⟨(R u68 Z1031 68),(R u121 Z2106 121),(R (R Z3312 u96 96) u127 127),(R Z4062 u60 60)⟩,⟨(R u57 Z1251 57),Z2382,Z3574,(R u57 Z1251 57)⟩⟩,⟨⟨(R u79 Z335 79),(R u63 Z1566 63),Z2765,Z3829⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1910 37),(R (R u121 Z2945 121) u122 122),Z4001⟩,⟨(R u21 Z1085 21),(R (R Z2195 u44 44) u59 59),Z3335,(R Z4098 u60 60)⟩,⟨(R (R Z1314 u28 28) u58 58),Z2439,Z3651,(R (R Z1314 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1392 u75 75) u92 92),(R (R Z2563 u52 52) u58 58),Z3716⟩,⟨Z478,(R u36 Z1723 36),Z2806,Z3880⟩,⟨Z927,(R u101 Z1985 101),(R (R Z3179 u58 58) u64 64),Z4025⟩,⟨(R u85 Z1166 85),Z2329,Z3470,Z4133⟩⟩,⟨⟨(R u1 Z102 1),(R u32 Z1503 32),Z2643,Z3760⟩,⟨(R u79 Z657 79),(R u36 Z1774 36),(R (R Z2881 u52 52) u64 64),Z3914⟩,⟨Z982,(R u36 Z2028 36),(R u63 Z3226 63),Z4046⟩,⟨(R u32 Z1200 32),Z2358,Z3519,(R (R Z4151 u51 51) u60 60)⟩⟩,⟨⟨Z247,Z1544,(R Z2698 u100 100),Z3811⟩,⟨(R (R u79 (R Z772 u75 75) 79) u80 80),(R u101 Z1889 101),(R u57 Z2927 57),Z3983⟩,⟨(R u21 Z1053 21),Z2135,Z3317,Z4083⟩,⟨(R u121 Z1274 121),(R u63 Z2388 63),Z3579,(R u121 Z1274 121)⟩⟩,⟨⟨(R Z349 u69 69),(R (R Z1601 u96 96) u127 127),Z2770,Z3833⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1932 101),(R u121 Z3040 121),Z4005⟩,⟨(R u85 Z1107 85),(R u108 Z2255 108),Z3341,Z4115⟩,⟨(R (R (R Z1338 u74 74) u92 92) u122 122),(R (R Z2460 u44 44) u64 64),Z3656,(R (R (R Z1338 u74 74) u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1470,Z2580,Z3722⟩,⟨Z528,(R u36 Z1727 36),(R Z2829 u51 51),Z3884⟩,⟨Z932,(R u101 Z1997 101),(R (R Z3184 u58 58) u64 64),Z4030⟩,⟨(R u85 Z1170 85),Z2335,Z3495,Z4137⟩⟩,⟨⟨(R u68 (R u65 Z118 65) 68),(R u32 Z1512 32),Z2674,Z3764⟩,⟨Z687,Z1809,Z2886,Z3944⟩,⟨Z990,Z2045,(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4052⟩,⟨Z1218,Z2368,Z3536,(R Z4156 u60 60)⟩⟩,⟨⟨Z288,(R Z1548 u96 96),(R u37 (R u21 Z2719 21) 37),Z3818⟩,⟨(R u32 Z791 32),(R u101 Z1894 101),(R u121 Z2937 121),Z3989⟩,⟨(R u85 Z1062 85),(R (R Z2143 u44 44) u58 58),Z3322,Z4087⟩,⟨Z1288,(R Z2404 u15 15),Z3614,Z1288⟩⟩,⟨⟨(R Z403 u80 80),(R (R u32 (R Z1629 u28 28) 32) u64 64),Z2778,Z3841⟩,⟨Z897,(R u101 Z1937 101),Z3105,Z4009⟩,⟨(R u85 Z1111 85),(R u108 (R u76 Z2262 76) 108),Z3399,Z4119⟩,⟨Z1353,(R u108 Z2467 108),Z3663,Z1353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z1365 u28 28) u59 59),(R Z2511 u51 51),Z3680⟩,⟨(R u65 Z450 65),(R u37 (R u1 Z1672 1) 37),Z2794,Z3873⟩,⟨Z906,(R u37 Z1959 37),(R u63 (R u57 Z3118 57) 63),Z4014⟩,⟨(R u21 Z1133 21),(R u37 Z2291 37),Z3427,Z4125⟩⟩,⟨⟨(R u68 (R u65 Z62 65) 68),(R u85 Z1487 85),(R Z2592 u122 122),Z3742⟩,⟨(R (R Z639 u5 5) u15 15),Z1757,(R Z2856 u127 127),Z3901⟩,⟨(R Z959 u51 51),(R u36 Z2016 36),Z3204,Z4037⟩,⟨Z1189,Z2343,Z3508,Z4143⟩⟩,⟨⟨(R u68 Z173 68),Z1518,Z2682,Z3775⟩,⟨(R (R Z719 u74 74) u80 80),(R (R u36 (R Z1840 u4 4) 36) u44 44),Z2907,Z3953⟩,⟨(R (R (R Z1015 u4 4) u28 28) u52 52),Z2057,Z3302,(R Z4058 u51 51)⟩,⟨(R u57 Z1242 57),Z2374,Z3569,Z4163⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u32 Z1558 32),(R u101 (R u85 Z2746 85) 101),Z3826⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R Z1904 u69 69) 101),(R u121 Z2942 121),Z3998⟩,⟨(R u21 Z1077 21),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3328,Z4095⟩,⟨(R (R Z1311 u28 28) u58 58),(R Z2429 u127 127),Z3619,(R (R Z1311 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1389 u92 92),Z2548,Z3712⟩,⟨Z469,(R u101 (R u65 Z1703 65) 101),Z2802,Z3877⟩,⟨Z924,(R u37 Z1971 37),(R Z3155 u127 127),Z4021⟩,⟨Z1154,(R u101 Z2317 101),Z3447,Z4129⟩⟩,⟨⟨(R u65 Z68 65),Z1496,Z2639,Z3756⟩,⟨(R u79 Z648 79),(R Z1761 u100 100),Z2863,Z3909⟩,⟨Z971,(R u36 Z2023 36),(R Z3209 u122 122),Z4042⟩,⟨(R u32 Z1196 32),Z2347,Z3514,(R Z4148 u51 51)⟩⟩,⟨⟨(R u76 (R u68 Z181 68) 76),Z1533,Z2691,Z3782⟩,⟨(R u79 Z764 79),(R u37 Z1873 37),Z2911,Z3959⟩,⟨(R Z1037 u92 92),(R u121 Z2109 121),(R (R Z3313 u96 96) u127 127),Z4063⟩,⟨(R u121 Z1265 121),Z2383,Z3575,(R u121 Z1265 121)⟩⟩,⟨⟨(R u79 Z343 79),(R u63 Z1571 63),Z2766,Z3830⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1911 37),(R u121 Z3027 121),Z4002⟩,⟨(R u85 Z1103 85),(R Z2222 u75 75),Z3337,Z4099⟩,⟨Z1319,Z2444,Z3652,Z1319⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1393 u75 75),(R (R Z2565 u52 52) u58 58),Z3718⟩,⟨Z479,(R u36 Z1724 36),(R u63 Z2814 63),Z3881⟩,⟨Z928,(R u101 Z1986 101),(R (R Z3180 u58 58) u64 64),Z4026⟩,⟨(R u85 Z1167 85),Z2330,Z3471,(R Z4134 u51 51)⟩⟩,⟨⟨(R u1 Z103 1),(R u32 Z1504 32),Z2644,Z3761⟩,⟨Z671,Z1783,(R Z2883 u64 64),(R Z3915 u60 60)⟩,⟨Z983,(R u36 Z2029 36),(R u63 Z3227 63),(R Z4047 u60 60)⟩,⟨Z1201,Z2359,Z3521,(R Z4152 u51 51)⟩⟩,⟨⟨(R Z272 u5 5),Z1545,(R Z2699 u100 100),Z3813⟩,⟨(R (R u79 (R Z773 u75 75) 79) u80 80),(R u101 Z1890 101),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z3984⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3318,Z4084⟩,⟨(R u121 Z1277 121),(R u63 Z2390 63),Z3591,(R u121 Z1277 121)⟩⟩,⟨⟨Z377,(R u32 Z1609 32),Z2771,Z3835⟩,⟨Z883,(R u101 Z1933 101),(R u121 Z3041 121),Z4006⟩,⟨(R u85 Z1108 85),(R u108 (R u76 Z2256 76) 108),Z3372,Z4116⟩,⟨(R (R Z1339 u74 74) u122 122),(R (R Z2461 u44 44) u64 64),Z3658,(R (R Z1339 u74 74) u122 122)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1475 85),Z2586,Z3724⟩,⟨Z532,(R u36 Z1728 36),Z2838,Z3885⟩,⟨Z936,(R u101 Z1998 101),Z3186,(R Z4031 u60 60)⟩,⟨(R u85 Z1171 85),Z2336,Z3500,(R Z4138 u60 60)⟩⟩,⟨⟨(R u65 Z126 65),(R u32 Z1513 32),Z2675,Z3767⟩,⟨Z690,Z1810,Z2887,Z3945⟩,⟨(R (R Z1010 u4 4) u28 28),Z2046,(R (R u63 (R Z3234 u59 59) 63) u64 64),Z4054⟩,⟨Z1221,Z2369,Z3563,(R Z4157 u60 60)⟩⟩,⟨⟨Z290,(R Z1550 u96 96),(R u37 (R u21 Z2720 21) 37),Z3820⟩,⟨(R u32 Z793 32),(R u101 Z1895 101),(R u121 Z2938 121),Z3992⟩,⟨(R u85 Z1065 85),(R u108 Z2154 108),Z3323,Z4088⟩,⟨Z1293,(R u79 Z2412 79),Z3615,Z1293⟩⟩,⟨⟨Z406,(R (R u32 Z1630 32) u64 64),Z2790,Z3854⟩,⟨Z898,(R u101 Z1938 101),(R u63 (R u57 Z3106 57) 63),Z4010⟩,⟨(R u85 Z1112 85),(R u108 (R u76 Z2265 76) 108),Z3412,Z4120⟩,⟨Z1355,(R u108 Z2472 108),Z3665,Z1355⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1366 u28 28) u59 59),(R u121 Z2516 121),Z3707⟩,⟨(R (R Z455 u74 74) u75 75),(R u37 (R u1 Z1678 1) 37),Z2796,Z3874⟩,⟨Z920,(R u37 Z1960 37),(R u121 Z3137 121),Z4017⟩,⟨(R u21 Z1142 21),(R Z2299 u41 41),Z3428,(R Z4126 u51 51)⟩⟩,⟨⟨(R u68 (R u65 Z64 65) 68),(R u85 Z1488 85),(R Z2593 u122 122),Z3746⟩,⟨(R (R Z640 u5 5) u15 15),Z1758,(R Z2858 u127 127),Z3902⟩,⟨(R Z962 u51 51),(R u36 Z2017 36),(R Z3205 u122 122),Z4039⟩,⟨(R u32 Z1191 32),Z2344,Z3509,Z4144⟩⟩,⟨⟨(R u76 (R u68 Z175 68) 76),Z1519,Z2684,Z3776⟩,⟨(R (R Z720 u74 74) u80 80),(R (R (R u36 (R Z1842 u4 4) 36) u44 44) u52 52),Z2908,(R Z3954 u51 51)⟩,⟨(R u68 Z1018 68),(R u121 Z2100 121),Z3304,Z4059⟩,⟨(R u57 Z1245 57),Z2375,Z3570,(R Z4165 u60 60)⟩⟩,⟨⟨(R u79 Z331 79),(R u63 (R u32 Z1560 32) 63),Z2753,Z3827⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1907 37),(R u121 Z2943 121),Z3999⟩,⟨(R u21 Z1080 21),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3331,Z4096⟩,⟨(R (R Z1312 u28 28) u58 58),Z2435,Z3620,(R (R Z1312 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1390 u75 75) u92 92),Z2560,Z3713⟩,⟨Z476,(R u101 (R u65 Z1704 65) 101),Z2803,Z3878⟩,⟨Z925,(R u37 Z1972 37),Z3158,Z4023⟩,⟨(R u85 Z1156 85),(R u101 Z2320 101),Z3449,(R Z4130 u60 60)⟩⟩,⟨⟨(R u65 Z71 65),Z1500,Z2641,Z3758⟩,⟨Z651,Z1765,Z2875,Z3910⟩,⟨Z980,(R u36 Z2024 36),(R Z3210 u122 122),(R Z4043 u51 51)⟩,⟨(R u32 Z1197 32),Z2348,Z3515,(R Z4149 u51 51)⟩⟩,⟨⟨(R u76 (R u68 Z184 68) 76),Z1536,(R Z2694 u100 100),Z3783⟩,⟨(R u79 Z765 79),(R u37 Z1879 37),(R u57 Z2923 57),Z3981⟩,⟨(R u21 Z1044 21),Z2112,(R (R Z3314 u96 96) u127 127),Z4081⟩,⟨(R u121 Z1268 121),(R u63 Z2385 63),Z3577,(R u121 Z1268 121)⟩⟩,⟨⟨(R u79 Z344 79),(R u79 Z1591 79),Z2767,Z3831⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1913 37),(R u121 Z3029 121),(R Z4003 u51 51)⟩,⟨(R u85 Z1104 85),(R u108 Z2252 108),Z3338,Z4100⟩,⟨(R (R Z1336 u92 92) u122 122),(R (R Z2456 u44 44) u64 64),Z3653,(R (R Z1336 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1449 21),(R (R Z2567 u52 52) u58 58),Z3719⟩,⟨(R Z480 u12 12),(R u36 Z1725 36),(R u63 Z2815 63),Z3882⟩,⟨Z929,(R u101 Z1995 101),(R (R Z3181 u58 58) u64 64),(R Z4027 u51 51)⟩,⟨(R u85 Z1168 85),Z2332,Z3475,Z4135⟩⟩,⟨⟨(R u1 Z104 1),Z1507,Z2645,Z3762⟩,⟨Z677,(R Z1791 u51 51),(R (R Z2884 u52 52) u64 64),Z3916⟩,⟨Z985,(R u36 Z2030 36),(R u63 Z3231 63),Z4048⟩,⟨(R u32 Z1202 32),Z2361,Z3524,Z4154⟩⟩,⟨⟨Z284,Z1546,(R u37 (R u21 Z2710 21) 37),Z3816⟩,⟨(R (R u79 (R Z775 u75 75) 79) u80 80),(R u101 Z1891 101),(R u121 Z2935 121),Z3985⟩,⟨(R u85 Z1060 85),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3319,Z4085⟩,⟨(R u121 Z1280 121),(R u63 Z2394 63),Z3603,(R u121 Z1280 121)⟩⟩,⟨⟨(R Z379 u4 4),(R u32 Z1620 32),Z2776,Z3837⟩,⟨Z894,(R u101 Z1934 101),(R u108 Z3095 108),Z4007⟩,⟨(R u85 Z1109 85),(R u108 (R u76 Z2259 76) 108),Z3384,(R Z4117 u51 51)⟩,⟨(R (R (R Z1340 u74 74) u92 92) u122 122),(R u108 Z2462 108),Z3660,(R (R (R Z1340 u74 74) u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1481 85),(R Z2588 u122 122),Z3733⟩,⟨(R (R Z533 u12 12) u15 15),Z1729,Z2839,Z3886⟩,⟨Z941,(R u101 Z2000 101),Z3187,Z4032⟩,⟨Z1180,Z2340,Z3501,Z4139⟩⟩,⟨⟨(R u65 Z127 65),(R u32 Z1514 32),Z2677,Z3769⟩,⟨Z691,(R Z1813 u100 100),Z2894,Z3950⟩,⟨(R (R Z1011 u28 28) u52 52),Z2051,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4055⟩,⟨Z1224,Z2370,Z3564,Z4158⟩⟩,⟨⟨Z293,Z1553,(R u101 (R u85 Z2736 85) 101),Z3821⟩,⟨(R u32 Z797 32),(R u101 Z1896 101),(R u121 Z2939 121),Z3995⟩,⟨(R u85 Z1066 85),(R (R Z2168 u74 74) u122 122),Z3325,(R Z4089 u51 51)⟩,⟨Z1294,(R u79 Z2417 79),Z3616,Z1294⟩⟩,⟨⟨(R u1 Z408 1),(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2791,Z3861⟩,⟨Z899,(R u101 Z1939 101),(R u57 Z3111 57),(R Z4011 u60 60)⟩,⟨Z1129,(R u108 (R u76 Z2268 76) 108),Z3415,(R Z4121 u60 60)⟩,⟨Z1358,(R u108 Z2473 108),Z3666,Z1358⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
