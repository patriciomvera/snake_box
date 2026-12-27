import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2749052 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17047249022) (lf 57349) (lf 57349)) (lf 8560118009301034107016) (lf 13893165199) (lf 141303419363565)) (node (lf 112709673787525) (lf 132503030833297) (lf 6376104027) (lf 68726725247036)) (node (lf 1269907) (lf 12685107355) (lf 53332622934096) (lf 3326247)) (node (lf 88253503491431971867082756) (lf 56630687883271) (lf 1941739) (lf 15771762704))) (node (node (node (lf 4630585349) (lf 131956697071716) (lf 4630585349) (lf 4630585349)) (lf 4094042157) (lf 101553901350691461298487312) (lf 67076786634802)) (node (lf 44533509529617) (lf 12148170899) (lf 8389369947) (lf 8523825246)) (node (lf 14832607373) (lf 11658900734477227950124) (lf 9445746397716005191840) (lf 3293511)) (node (lf 1368103) (lf 4698177544) (lf 13429788191944442740780) (lf 15302156388))) (node (node (lf 4764803079) (lf 7449485359) (lf 5839151123) (lf 9224480056518695862450)) (node (lf 12013707411) (lf 9002857885867424759956) (lf 69825498701915) (lf 141304358904033)) (node (lf 855771900466610318) (lf 1144019321196298414) (lf 130307497681061) (lf 3211615)) (node (lf 127004935774343) (lf 1053962173398220994) (lf 62129856897103) (lf 125355600674856))) (node (node (lf 2751537159) (lf 3288719401) (lf 119311441748167) (lf 8255135803)) (node (lf 47832446984199) (lf 135802505322663) (lf 140202833862863) (lf 3178765)) (node (lf 303139) (lf 565253) (lf 128108608413863) (lf 3285391)) (node (lf 101716705222823) (lf 15906480269) (lf 140203773452463) (lf 13087719478)))) (node (node (node (node (lf 1106053) (lf 15772336214) (lf 1106053) (lf 1106053)) (lf 1433773) (lf 1712209) (lf 9445818464107210014928)) (node (lf 13758472325) (lf 1080961229026328720) (lf 8255168603) (lf 141304224719037)) (node (lf 14698111123) (lf 16845889723) (lf 123710025179345) (lf 3309867)) (node (lf 99517413531813) (lf 127007486173319) (lf 1941613) (lf 11274616867))) (node (node (node (lf 11074084997) (lf 131956831289446) (lf 11074084997) (lf 11074084997)) (lf 7315365933) (lf 132506252353741) (lf 2007251)) (node (lf 6493974569610265067656) (lf 1482805) (lf 8389369933) (lf 141304358887615)) (node (lf 990895282853200012) (lf 12685058221) (lf 1859683) (lf 3244363)) (node (lf 56628540153895) (lf 745549) (lf 139104396091597) (lf 1925283))) (node (node (lf 10134560903) (lf 11879702695) (lf 981902380672499858) (lf 17114783975)) (node (lf 14161240211) (lf 1499191) (lf 69825364451415) (lf 141304291786976)) (node (lf 999903581619536014) (lf 4026925088) (lf 8707908163813707907236) (lf 3342687)) (node (lf 127005875298439) (lf 7315529805) (lf 62129856700463) (lf 138549740404776))) (node (node (lf 2751537157) (lf 62125695672361) (lf 122609976631495) (lf 16980598971)) (node (lf 118209782145171) (lf 9076653869361651925142) (lf 14967070935) (lf 3293463)) (node (lf 1351843) (lf 6778560517) (lf 8781695141208057757862) (lf 3187075)) (node (lf 97318121808009) (lf 6376005711) (lf 8855513644349823500462) (lf 126456051843126)))) (node (node (node (node (lf 1204359) (lf 125359358771296) (lf 1204359) (lf 1204359)) (lf 1433763) (lf 6510223437) (lf 9445818464106941382832)) (node (lf 113809185431687) (lf 3691421747) (lf 16846151899) (lf 9445872513900345000124)) (node (lf 12684894363) (lf 1548349) (lf 141302345474265) (lf 3309873)) (node (lf 125906229469349) (lf 1035941177349128326) (lf 68727060930637) (lf 12214255651))) (node (node (node (lf 13221601413) (lf 16913358972) (lf 13221601413) (lf 13221601413)) (lf 12684992677) (lf 1080987069898670284) (lf 2023635)) (node (lf 7674638256168252850312) (lf 3557179428) (lf 16980353243) (lf 9445881521099734106334)) (node (lf 12819112087) (lf 1135011022429913260) (lf 8634112179769926238370) (lf 3178833)) (node (lf 88858040197222780681601030) (lf 1679555) (lf 139104127590573) (lf 16912769148))) (node (node (lf 13355835527) (lf 12819226791) (lf 671812) (lf 16577781943)) (node (lf 98966046916740) (lf 30239925518358) (lf 12913288357932669026382) (lf 3195139)) (node (lf 6509830161) (lf 1630403) (lf 1892455) (lf 3178861)) (node (lf 1384489) (lf 14027432133) (lf 13503521126143398363182) (lf 117659824472116))) (node (node (lf 92918464454791) (lf 62125695639569) (lf 8191327264458147414166) (lf 9372081034554964132026)) (node (lf 118209782145159) (lf 101717107974313) (lf 17114587351) (lf 3195173)) (node (lf 1351717) (lf 125357547602052) (lf 132506789404901) (lf 92368640737296)) (node (lf 101716705222793) (lf 7449862223) (lf 62129856946257) (lf 139650191573046)))) (node (node (node (node (lf 1597587) (lf 138553498501216) (lf 1597587) (lf 1597587)) (lf 1925307) (lf 7584096337) (lf 1007667)) (node (lf 13892706439) (lf 3691405331) (lf 9224371956933029675162) (lf 2089087)) (node (lf 12684845197) (lf 4094074925) (lf 141302345441441) (lf 3350935)) (node (lf 125905692565637) (lf 5436399625) (lf 68726792429613) (lf 14362001443))) (node (node (node (lf 7231862348606289805445) (lf 139654889193596) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15906218125) (lf 712787) (lf 2056371)) (node (lf 3422740499) (lf 101716973625493) (lf 16980353229) (lf 9445881518900173848766)) (node (lf 14966841499) (lf 12819292335) (lf 59380406698052) (lf 3244381)) (node (lf 100617059377319) (lf 1794255) (lf 9298240007368015970476) (lf 100066832859176))) (node (node (lf 7305658333200028598407) (lf 16040583343) (lf 51682885648454) (lf 8389615707)) (node (lf 3691175943) (lf 135802505339063) (lf 15101321435) (lf 3293443)) (node (lf 1843361) (lf 630853) (lf 56631426072614) (lf 3309933)) (node (lf 22542538801160) (lf 14832738501) (lf 140203907735759) (lf 15772057652))) (node (node (lf 92368641532036) (lf 132503030849705) (lf 9076798001593970114710) (lf 68726792364093)) (node (lf 2147663880) (lf 4094124083) (lf 53332690051153) (lf 3162407)) (node (lf 55528894308389) (lf 6912925767) (lf 131957033582820) (lf 117657408552976)) (node (lf 8560118009301034123428) (lf 16040730831) (lf 62129789829200) (lf 15436636262))))) (node (node (node (node (node (lf 155653) (lf 123159664394326) (lf 155653) (lf 155653)) (lf 483373) (lf 16040845519) (lf 132507192107217)) (node (lf 11611021453) (lf 132503030800529) (lf 6241869907) (lf 141304224768237)) (node (lf 1532059) (lf 16845873339) (lf 53332622934048) (lf 3162411)) (node (lf 88255274414894044227608610) (lf 12027736550504854511622) (lf 1958123) (lf 131951059927056))) (node (node (node (lf 4630814725) (lf 138553766936676) (lf 4630814725) (lf 4630814725)) (lf 7315267629) (lf 132506252353743) (lf 2023669)) (node (lf 114908697059465) (lf 12550856883) (lf 6510321741) (lf 8523726942)) (node (lf 846764701211852940) (lf 12685107381) (lf 9445746397716005126304) (lf 3342663)) (node (lf 30239724216359) (lf 5369282568) (lf 139104396091621) (lf 15435874339))) (node (node (lf 2617434119) (lf 3154436111) (lf 14698602707) (lf 16980549861)) (node (lf 14161191059) (lf 9002839869819446395028) (lf 53332690001999) (lf 141304224686305)) (node (lf 999887088542466190) (lf 4094042145) (lf 130307766132901) (lf 3277151)) (node (lf 100617059360903) (lf 1679437) (lf 62129856897071) (lf 126455112319016))) (node (node (lf 1140924421) (lf 62125695688745) (lf 122610110881991) (lf 13946306041455445753914)) (node (lf 10256777044238822162438) (lf 135801968320663) (lf 15101321423) (lf 3293453)) (node (lf 319523) (lf 6778560517) (lf 131407143297191) (lf 3309935)) (node (lf 128104984289447) (lf 8707854109071898083468) (lf 131407143362735) (lf 117659958689846)))) (node (node (node (node (lf 1204357) (lf 131955757547606) (lf 1204357) (lf 1204357)) (lf 1417379) (lf 6510223439) (lf 9445818464107210014896)) (node (lf 13758734477) (lf 1080961229026295952) (lf 14967087323) (lf 141304224653501)) (node (lf 14698373275) (lf 12550824091) (lf 141302345490649) (lf 3326251)) (node (lf 95119098552453) (lf 127008023044231) (lf 68727060930661) (lf 11275624488))) (node (node (node (lf 13221568645) (lf 138553901154406) (lf 13221568645) (lf 13221568645)) (lf 11879686309) (lf 123709085556881) (lf 2007219)) (node (lf 7674566190327676371080) (lf 33538661834789) (lf 12839492374438441861196) (lf 141304358756543)) (node (lf 990895282450497676) (lf 139100905971885) (lf 6913040483) (lf 3260747)) (node (lf 56627600613383) (lf 745551) (lf 139104396091565) (lf 16107044899))) (node (node (lf 11208302727) (lf 12819243183) (lf 6241804357) (lf 17114783959)) (node (lf 7748434236364146507923) (lf 30239992635415) (lf 69825364418639) (lf 141304157569248)) (node (lf 999903581216882830) (lf 393248) (lf 9003056068993060733092) (lf 3162467)) (node (lf 6715398561535624495238) (lf 6241755205) (lf 69826438291535) (lf 139649252048936))) (node (node (lf 139273) (lf 7583703085) (lf 118211661586583) (lf 17114816731)) (node (lf 12282159239) (lf 9076626847213796245654) (lf 17114587355) (lf 3162395)) (node (lf 1368227) (lf 125907840311429) (lf 9076843046387410583718) (lf 3219847)) (node (lf 128104984289445) (lf 7449747535) (lf 9372026984762365821102) (lf 15772074038)))) (node (node (node (node (lf 1335431) (lf 126458870415456) (lf 1335431) (lf 1335431)) (lf 1532079) (lf 7583965261) (lf 9445818463007429755056)) (node (lf 11745239183) (lf 3959857203) (lf 14967070875) (lf 9445872513899808129212)) (node (lf 10403094669) (lf 4094124085) (lf 141302345474257) (lf 3326257)) (node (lf 125905424130181) (lf 1035945575395639430) (lf 68727060930605) (lf 12215148598))) (node (node (node (lf 11074183301) (lf 17047576702) (lf 11074183301) (lf 11074183301)) (lf 11611185293) (lf 1008921229322190992) (lf 2023603)) (node (lf 7674638256168252833928) (lf 4026966052) (lf 139103322218701) (lf 9445881521099734106302)) (node (lf 10403111055) (lf 12819325111) (lf 1876069) (lf 3211601)) (node (lf 88859811084653856798556166) (lf 1794253) (lf 130307497500845) (lf 17046683683))) (node (node (lf 11208417415) (lf 11745419407) (lf 753732) (lf 16577650871)) (node (lf 1237015) (lf 3691298838) (lf 12913288357382577635406) (lf 3227907)) (node (lf 794657) (lf 1728707) (lf 61029808136231) (lf 3195245)) (node (lf 26940786663461) (lf 14832771277) (lf 140203907735783) (lf 123157382692916))) (node (node (lf 92918464454789) (lf 7583703057) (lf 9076798002144061571222) (lf 2072701)) (node (lf 2214780937) (lf 12416630964) (lf 17114587343) (lf 3227941)) (node (lf 29140078370853) (lf 1630279) (lf 128108608659625) (lf 98965710602256)) (node (lf 128105521225897) (lf 6375989263) (lf 62129856946225) (lf 14362894422)))) (node (node (node (node (lf 873787397950718084) (lf 139653010145376) (lf 873787397950718084) (lf 873787397950718084)) (lf 1053944579064430754) (lf 6510223377) (lf 811091)) (node (lf 13892968591) (lf 92484965266054652776169490) (lf 1810525) (lf 69827243663455)) (node (lf 14832328845) (lf 8389107765) (lf 141302345375905) (lf 3211591)) (node (lf 125906229436549) (lf 5436383241) (lf 13429788193594314358860) (lf 14362632278))) (node (node (lf 1105927) (lf 8707709976289488437388) (lf 745555) (lf 1859795)) (node (lf 5570224147) (lf 103915996881045) (lf 1135030266232520908) (lf 9408965512754617893054)) (node (lf 12819030159) (lf 140200551833775) (lf 59380406698020) (lf 3277149)) (node (lf 127005338443943) (lf 1925327) (lf 9298226494919463764140) (lf 13087604776))) (node (node (lf 1122313) (lf 16040452239) (lf 51682885648406) (lf 8389615675)) (node (lf 5838659591) (lf 101717107859607) (lf 123710025162959) (lf 3318163)) (node (lf 15100813457) (lf 6778626117) (lf 60480052314150) (lf 3342701)) (node (lf 26391030841352) (lf 15906480325) (lf 140203907735727) (lf 131953475846196))) (node (node (lf 1207006484530069517) (lf 132503030849681) (lf 1777878) (lf 68727664902236)) (node (lf 262152) (lf 8254890043) (lf 53332690051105) (lf 3211559)) (node (lf 55528088969221) (lf 5839052807) (lf 128108541542568) (lf 123154966773776)) (node (lf 8560081976655523119240) (lf 14027448463) (lf 62129789829168) (lf 1925315))))) (node (node (node (node (node (lf 155655) (lf 125358687682646) (lf 155655) (lf 155655)) (lf 483375) (lf 16040714383) (lf 141303419347177)) (node (lf 13758505101) (lf 797232803100295312) (lf 8255152219) (lf 139105067180221)) (node (lf 1794203) (lf 12819325107) (lf 53332622835744) (lf 3195179)) (node (lf 88255274378863047984037892) (lf 127008023109831) (lf 1925347) (lf 138548129792016))) (node (node (node (lf 306264566675865605) (lf 139653278580836) (lf 306264566675865605) (lf 306264566675865605)) (lf 4094009381) (lf 123709085573265) (lf 2056437)) (node (lf 114908697043081) (lf 12282388627) (lf 8389402717) (lf 141304358985967)) (node (lf 990879889287708812) (lf 139100906021045) (lf 9445746397715736690848) (lf 3162443)) (node (lf 56628003282983) (lf 5369266184) (lf 132507057823949) (lf 15436374118))) (node (node (lf 4764917767) (lf 7449468967) (lf 14430134419) (lf 16980549813)) (node (lf 10403111059) (lf 9002857884217955877012) (lf 69825498701911) (lf 141304291885296)) (node (lf 999903581619568790) (lf 491568) (lf 9003074085041039229124) (lf 3293535)) (node (lf 127005875364007) (lf 5436448837) (lf 69826572574799) (lf 15771959336))) (node (node (lf 2751537157) (lf 7583703087) (lf 135804250415303) (lf 17114833147)) (node (lf 12282159251) (lf 7010591510958326464662) (lf 17114603743) (lf 3211543)) (node (lf 417827) (lf 6778626117) (lf 9076870068535266394310) (lf 3342703)) (node (lf 101716168335497) (lf 1695823) (lf 140203773255855) (lf 123157516910646)))) (node (node (node (node (lf 1335429) (lf 138552827412566) (lf 1335429) (lf 1335429)) (lf 1532077) (lf 7583965263) (lf 8892402629997261095088)) (node (lf 9731956871) (lf 1080961228892078224) (lf 14832853203) (lf 9445872513900345131228)) (node (lf 14698111123) (lf 16845856923) (lf 141302345490641) (lf 3178801)) (node (lf 125905692598437) (lf 1035945575865442498) (lf 62129722662989) (lf 12080021539))) (node (node (node (lf 10000375941) (lf 139653412798566) (lf 10000375941) (lf 10000375941)) (lf 12685025453) (lf 132505178579089) (lf 2056439)) (node (lf 7674638247921714299016) (lf 32988906012708) (lf 139103322218715) (lf 140204578824383)) (node (lf 990895282853150860) (lf 16980091061) (lf 1594330349893869602) (lf 3293515)) (node (lf 56628540203047) (lf 181425459019852) (lf 132507057627309) (lf 16107462768))) (node (node (lf 13355786375) (lf 11879702671) (lf 6174687300) (lf 17114783927)) (node (lf 12147925139) (lf 3691397158) (lf 105785658228184424664186958) (lf 3162371)) (node (lf 1318945) (lf 4026925088) (lf 9003074083391570215076) (lf 3309923)) (node (lf 8486285992611741450374) (lf 7315497029) (lf 69826438291503) (lf 100067638165556))) (node (node (lf 2751602697) (lf 3288670225) (lf 122609976533143) (lf 17114816699)) (node (lf 14429642887) (lf 9076653869361651826838) (lf 140202699579599) (lf 3277083)) (node (lf 1466531) (lf 125358017388738) (lf 9076870068535266164902) (lf 3342715)) (node (lf 101716168319113) (lf 6375989319) (lf 9372022478413690945710) (lf 131953610063926)))) (node (node (node (node (lf 1597575) (lf 15772418144) (lf 1597575) (lf 1597575)) (lf 1925295) (lf 62128917192781) (lf 1007715)) (node (lf 13892722831) (lf 3557187603) (lf 14698569883) (lf 9335178535360133824700)) (node (lf 12684845205) (lf 8389107771) (lf 123709890896033) (lf 3309875)) (node (lf 99517413499013) (lf 5436399685) (lf 62129722466349) (lf 1597475))) (node (node (node (lf 13221666949) (lf 138554572243056) (lf 13221666949) (lf 13221666949)) (lf 15906218149) (lf 1080978823360118928) (lf 2056419)) (node (lf 1204243) (lf 103916265447589) (lf 15101305037) (lf 9445881521099733975230)) (node (lf 12819062935) (lf 140200551866551) (lf 55531981545509) (lf 3293521)) (node (lf 88859811120682653817520134) (lf 1925325) (lf 139104127393965) (lf 17046986878))) (node (node (lf 13355901063) (lf 16040452263) (lf 1761367) (lf 2056315)) (node (lf 3691175955) (lf 105015777091751) (lf 123710025195735) (lf 3252619)) (node (lf 6509830161) (lf 1859779) (lf 60480052543558) (lf 3244397)) (node (lf 26940786647049) (lf 15906513101) (lf 132507192058063) (lf 125356405981236))) (node (node (lf 92368171745412) (lf 91882494582086001678942224) (lf 9076770979996205891734) (lf 68727732019261)) (node (lf 262166) (lf 12416630952) (lf 9371954918371161194702) (lf 3309861)) (node (lf 55528357437477) (lf 5839118407) (lf 132506789404841) (lf 100065222246416)) (node (lf 128105521160329) (lf 14027448519) (lf 62129856716849) (lf 15033983072)))) (node (node (node (node (lf 1089541) (lf 126459138850916) (lf 1089541) (lf 1089541)) (lf 1417261) (lf 7583965201) (lf 811059)) (node (lf 927837190414786694) (lf 12282405043) (lf 6510321755) (lf 69827176546398)) (node (lf 14832607387) (lf 8389107757) (lf 9445746397716005191888) (lf 3227975)) (node (lf 6641602578041397330052) (lf 5369282628) (lf 13429734148748914294828) (lf 15033720928))) (node (node (lf 1543577607) (lf 1433647) (lf 679955) (lf 1859763)) (node (lf 10134659219) (lf 6936804533563976614036) (lf 1826911) (lf 141304359002353)) (node (lf 14966841495) (lf 17114325175) (lf 55531914428452) (lf 3293533)) (node (lf 100616656707719) (lf 1794243) (lf 1957999) (lf 117659019165736))) (node (node (lf 2751537159) (lf 8781505959783715618958) (lf 47834259308566) (lf 8523833435)) (node (lf 5838921751) (lf 135802102669463) (lf 140202833862871) (lf 3326211)) (node (lf 15100813457) (lf 5167947781) (lf 131407277777095) (lf 3211631)) (node (lf 26391030824968) (lf 13758931085) (lf 132507191861423) (lf 138550545711156))) (node (node (lf 9731940485) (lf 97318390276241) (lf 1835225) (lf 68727664902204)) (node (lf 1269787) (lf 549472143847866394) (lf 53332689952801) (lf 3227943)) (node (lf 55528894341157) (lf 6912794631) (lf 131957033582760) (lf 125353990062096)) (node (lf 8560118005452542083208) (lf 14966972615) (lf 62129789599792) (lf 16107724912))))) (node (node (node (node (node (lf 1161947396767268868) (lf 126458199326806) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 1342104577880981538) (lf 8781650092566125265038) (lf 141303419314353)) (node (lf 11610988677) (lf 1080961229026328744) (lf 6376087635) (lf 141304224719085)) (node (lf 12550627475) (lf 12819325083) (lf 53332488618016) (lf 3244331)) (node (lf 88255274414894044026257412) (lf 118211393151111) (lf 2056427) (lf 139647641436176))) (node (node (node (lf 10000343173) (lf 15772467302) (lf 10000343173) (lf 10000343173)) (lf 7315234853) (lf 132505178595473) (lf 2007267)) (node (lf 114910844559501) (lf 12550824083) (lf 68725987057741) (lf 141304358985919)) (node (lf 990895282853200020) (lf 16980091067) (lf 9445746396616225063072) (lf 3195211)) (node (lf 30239321546759) (lf 647245) (lf 132507057823917) (lf 1925155))) (node (node (lf 4765048839) (lf 495422350444249102) (lf 14698569875) (lf 16443547829)) (node (lf 14161207443) (lf 9002857885867424645268) (lf 69825498701903) (lf 141304291885280)) (node (lf 999903581619568782) (lf 491552) (lf 9003074085041039229092) (lf 3318163)) (node (lf 127005338427527) (lf 6241787981) (lf 69826572574767) (lf 131952670539816))) (node (node (lf 73733) (lf 3288703017) (lf 119311441649815) (lf 16980599003)) (node (lf 14429642899) (lf 9076653869361651925158) (lf 140202699612375) (lf 3277079)) (node (lf 811043) (lf 5167947781) (lf 9076870068535266394278) (lf 3252619)) (node (lf 128105521160359) (lf 5436465223) (lf 9372026984762366017710) (lf 125356540198966)))) (node (node (node (node (lf 1597573) (lf 139652339056726) (lf 1597573) (lf 1597573)) (lf 1925293) (lf 62128917192783) (lf 9445818464107209818288)) (node (lf 96216999387271) (lf 1466419) (lf 14967070931) (lf 9445872513900345131196)) (node (lf 10805797013) (lf 9224227824150620029082) (lf 123709890961617) (lf 3211569)) (node (lf 99517145063557) (lf 963883583311200390) (lf 62129722662957) (lf 12080930868))) (node (node (node (lf 11074117765) (lf 16108052592) (lf 11074117765) (lf 11074117765)) (lf 15906250925) (lf 132506252353681) (lf 2023651)) (node (lf 7674638256168252850316) (lf 4026966066) (lf 15101305051) (lf 140203773386943)) (node (lf 14966595739) (lf 16980091053) (lf 15504023779) (lf 3342667)) (node (lf 56628540137479) (lf 1695949) (lf 139104127590605) (lf 16912449571))) (node (node (lf 11208351879) (lf 16040468655) (lf 753746) (lf 16577781975)) (node (lf 12147925125) (lf 3691397142) (lf 12913153249393756520526) (lf 3187075)) (node (lf 270353) (lf 1614019) (lf 9003074085041038983332) (lf 3342691)) (node (lf 8486322024707295297670) (lf 7315628109) (lf 61029808201775) (lf 13087703092))) (node (node (lf 335881) (lf 7583703081) (lf 9076798002144061571270) (lf 16846119099)) (node (lf 14429905047) (lf 9076653868811560468630) (lf 14967038159) (lf 3178789)) (node (lf 1859747) (lf 112163408068740) (lf 9076870067985174806694) (lf 10939924496)) (node (lf 128105521160357) (lf 7449731143) (lf 1974385) (lf 138550679928886)))) (node (node (node (node (lf 1335443) (lf 131956428636256) (lf 1335443) (lf 1335443)) (lf 1532067) (lf 53331750395921) (lf 1007699)) (node (lf 11745222791) (lf 3959873587) (lf 16846119067) (lf 9445872510601273245884)) (node (lf 14832328853) (lf 68723570860085) (lf 141302345441489) (lf 3178813)) (node (lf 125906229502117) (lf 4765294601) (lf 68726792429645) (lf 1597603))) (node (node (node (lf 13221798021) (lf 139654083887216) (lf 13221798021) (lf 13221798021)) (lf 15906349229) (lf 1728595) (lf 2056403)) (node (lf 1812127763) (lf 134702859493557) (lf 16980386013) (lf 9445881521099197104318)) (node (lf 12819062927) (lf 17114325179) (lf 59930162274341) (lf 3178845)) (node (lf 88859811120685952352403462) (lf 1695939) (lf 8855504637150434525356) (lf 98967321215016))) (node (node (lf 13356032135) (lf 12819226767) (lf 52232641372183) (lf 8523849851)) (node (lf 5838659603) (lf 105015777091735) (lf 140202833862875) (lf 3260675)) (node (lf 1319057) (lf 1613893) (lf 60480052543526) (lf 3260781)) (node (lf 26391030841380) (lf 14027432077) (lf 132507192058031) (lf 126455917625396))) (node (node (lf 92368641532038) (lf 97318524493969) (lf 9076798002144061472918) (lf 68727731888189)) (node (lf 180232) (lf 12416614568) (lf 1843297) (lf 3326245)) (node (lf 29139809902597) (lf 6912860231) (lf 132506789388457) (lf 13087408144)) (node (lf 6789194545579406164104) (lf 14966989007) (lf 62129722499121) (lf 15302418532)))) (node (node (node (node (lf 2483101701) (lf 15772450916) (lf 2483101701) (lf 2483101701)) (lf 3288703013) (lf 62128917192721) (lf 679987)) (node (lf 1187857) (lf 12550840499) (lf 68725987057755) (lf 8523825262)) (node (lf 14832279693) (lf 68723570810925) (lf 8302034753247350751392) (lf 3260743)) (node (lf 8412490009117514285188) (lf 43985163288584) (lf 13429788193594314162220) (lf 15301640227))) (node (node (lf 2617319431) (lf 3288719399) (lf 6107619411) (lf 1728691)) (node (lf 10403094675) (lf 9002857885867424759972) (lf 53332690034775) (lf 141304359002337)) (node (lf 14966841487) (lf 17114325167) (lf 59380406452260) (lf 3342685)) (node (lf 127005875314855) (lf 1925339) (lf 69826572574823) (lf 123156577386536))) (node (node (lf 73735) (lf 1450033) (lf 51682885550102) (lf 8523833403)) (node (lf 47832446984211) (lf 105015642742935) (lf 15101321431) (lf 3350935)) (node (lf 1335331) (lf 827461) (lf 131407277777063) (lf 3244399)) (node (lf 97318121824421) (lf 15906611405) (lf 140203773452495) (lf 139650057355316))) (node (node (lf 95117487743109) (lf 132503030833321) (lf 1794139) (lf 68727664771132)) (node (lf 155037179535378) (lf 12819341499) (lf 53332555735073) (lf 3309863)) (node (lf 55528894275589) (lf 56630687948871) (lf 131957033566376) (lf 126453501706256)) (node (lf 8560118009301034123400) (lf 16040714439) (lf 62129655382064) (lf 16913031292))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xbb241dc37908b1 0xb1a172c2e50c66 0xca415ec2bd0c56 0xba2163c0cf032a) (w 0x63c15e42ed853a 0x195c350483d819e 0x210621c845a907f 0x210e11882330245)) (q (w 0x19ec422c6170899 0x212630b86a0908f 0x138c0a48055080d 0x1a4a425c24b049e) (w 0xaba349c6970c4a 0x13b423746978522 0x189c2a7484d8c96 0x68c16645498a92))) (q (q (w 0x1bbc3838185040e 0x1b3436986cf0daa 0x18f42b3454f800e 0x37407a484f8c66) (w 0x214e2df869e90a3 0x215631886370d61 0x1a8442bc619059d 0x138c26c83c090b3)) (q (w 0x217630f845a90b7 0x113a42fc291059d 0x192c23948618872 0x219632b867e90c7) (w 0x219e08080cd0245 0x11c6238863108ed 0x1f6c3ee85a30fa9 0x21a6295855488ef)))) (q (q (q (w 0x1d5a435c76b0e4d 0x1a423abc73b0ec2 0xcfc10d486d8cca 0x21c619e82e490df) (w 0xba2439c61b0a79 0x1a7243ac64d067a 0xa4415848778cae 0x21ee30b869c90f3)) (q (w 0x1a3a43ec6570d3d 0x207c10d487f8cca 0x22060b481890322 0x21b2441c1c100b1) (w 0x18cc16048858d7e 0x222600f8878910f 0x1a4a121c2430599 0x1b6c374488b8b46))) (q (q (w 0x1c243a3872c8db7 0xbaa374c207075a 0xa84160488d837a 0x81c36f870a911f) (w 0x224632682e88e17 0x14f2449c43908a1 0x191434848958c3a 0x8ac10d4897865a)) (q (w 0x226e31486909133 0x12e444ec5a90d25 0x6fc328856c913f 0x228e19682c09143) (w 0x14f2452c3350435 0x162434948a78a56 0x22ae32e86a09153 0xbaa456c5a30c11))))) (q (q (q (q (w 0x1262457c6310c7e 0xa3c17548b18cce 0x22d630f84509167 0x1a8a384c709040d) (w 0x12dc44b48b78b7e 0x17b61ff85ec9173 0x126245dc62b0d19 0xbaa084c4470212)) (q (w 0x5b43c988bd8ca6 0x191445148bf82d6 0x9cc1a648a3853a 0xff424984f49183) (w 0x1902249c1490282 0x21ac3ae48c38cde 0x23162e8875d875a 0xb34463c6190d41))) (q (q (w 0x1ac2465c4c51193 0x1d9c36948cd8cca 0x23460038707119f 0x15142a582350b71) (w 0xc94195821a91a7 0x1c467872891ab 0x18e435d48cf875a 0x236630a853a91af)) (q (w 0x116246dc3110cf9 0x12c424c48dd898a 0xc441a448df820a 0x23862d785468693) (w 0x86a471c2910599 0xd02193c327065e 0x23960a48143060e 0x32a36ec6df0db9)))) (q (q (q (w 0x186c29c46df8542 0x1902474c44d11cf 0x110c33788eb8546 0x23be1ab854491db) (w 0x228a447c0cd111d 0xa8c10d48f1819a 0x23d606788a291e7 0x190247bc6570cf5)) (q (w 0x5e429e48f98cce 0x23f618d82ae91f7 0xf0247fc4190a0d 0x184430583f50b5a) (w 0x8bc304490186a2 0x18242dd89038c22 0x241e336821a920b 0x19f2484c31b0699))) (q (q (w 0x17cc33e490b8b26 0x243e06980f8921b 0x141a488c35f0899 0x162433d49138812) (w 0x1b543698006922b 0xac430f844e8da7 0x245e08181448dab 0xe82461c4431185)) (q (w 0xd7c3ea491980de 0x247618d867e9237 0x3d248fc5890c19 0xd7c3f3492181a6) (w 0x24961e6867a9247 0xba2493c25f0695 0x23ce0b581c511e6 0xafa494c03706e1)))))) (q (q (q (q (q (w 0x6ec10d492b853a 0x1bc20c83a2925b 0x23464688206925f 0xaba498c1971255) (w 0x247418d89338c32 0xe7249ac7b7123b 0x1c1c10349378832 0x24e630e82cc8e0f)) (q (w 0x24ee22786170cf5 0x3ea49ec6150a71 0x1ca41d6493f829a 0xca4191821a8e53) (w 0x250e30b867e9283 0xd7c1ce4945889a 0x25260828498928f 0x251a4a5c66b09d6))) (q (q (w 0x22d4158494d8832 0x25460148074929f 0x8ea4a9c2310581 0x1ac3b849558106) (w 0x16c42a3495780de 0x256e1ab845092b3 0x1a4aec4a30899 0x241a366c6cf0d9a)) (q (w 0x59415846cf8b0e 0x36407c490782c2 0x258608283c092bf 0xb424b1c6650d65) (w 0x17d428249658522 0x25a62c5867a92cf 0x7624b5c33d0d75 0x20c057496d82f2)))) (q (q (q (w 0x1bae3b486ea92df 0x25b24b8c281015d 0x13143e5496d80de 0xcdc35d49738f7a) (w 0x2c4042843092eb 0x2fc0a149778152 0xc34185864092f3 0x164c18f867c8617)) (q (w 0xeb44358740861b 0xcc2269c4d310d7 0xcd435d43018602 0x5ac109866d0396) (w 0xcd633689748663 0xd324bac2530139 0x10044b0497b84da 0xd4442d8149028a))) (q (q (w 0x258630b845090b7 0x25f62a583db0a8d 0x25fe158861d0a75 0x260630883d50c15) (w 0x15524c1c06f03b5 0x51a4c2c45d0c36 0x16fc34e49878136 0x262e041812c9313)) (q (w 0x11ba4c6c5e10435 0x1354237498f89b6 0x111423a49918886 0x11424c9c65301d2) (w 0x1ad24cac35f10e6 0xd5c2a6499789ca 0x266e29585569333 0x267602a805705d5))))) (q (q (q (q (w 0x4b24cfc3ff0bd5 0x173437449a18466 0x186c2ac49a38b96 0x269e2978566934b) (w 0x22bc17482510399 0x16fc2ab49a98c7e 0x26b630a85549357 0x14924d7c3950899)) (q (w 0x19f24d8c42309b6 0xdcc2b749b38b16 0x11d42b082ea936b 0x26e620e83a4936f) (w 0xde42ac49bb80da 0x26964d2845c937b 0x1a424dfc49b10c9 0x40c18749c1896e))) (q (q (w 0x9c01482bc9387 0xb7c02981ca938b 0x168c34749c784a2 0x272e34788309393) (w 0x22624e6c37908b9 0x1342b548998496 0x274604b8148939f 0xafa4e9c56f0af9)) (q (w 0xb0a4eac6270c7a 0x15ba4ebc6270c7a 0x1b7400349d98c9e 0x276e32485668dbb) (w 0x15aa4eec4dd08e1 0x277e29785710c9e 0xe924f0c22f0a99 0x10742ff49e380da)))) (q (q (q (w 0x279e0e482ea93cb 0x22924f4c0930291 0x66c16148a58676 0x95417349eb8c8e) (w 0x199419d86b313db 0x94417549ef8c9a 0x86c4f8c29d05da 0xbb24f9c62d0cd2)) (q (w 0x254c16149f58ca2 0x27de26e886292a7 0x1aea4fcc5bf0bf5 0x9b43c149fb8b7a) (w 0xc0c32049fd84de 0xb94129814893ff 0x10bc0594a018672 0x2816017812c9407))) (q (q (w 0x1a52503c52b0ab1 0x27bc46a4a098caa 0x13c05449ef853a 0x14bc2b24a0b8096) (w 0x1ad42ed86ce941b 0x1fe41e04a0f8d72 0x161c31a866b0ade 0x21bc5074a118d62)) (q (w 0x21be32485d3066a 0x1a34509c6350a99 0x86c19b86b4942b 0x18b435c4a178d9e) (w 0xd7c41146b78d6e 0xbc119819e8d73 0x25d602789748467 0x8ca4e3c16b138d))))))) (q (q (q (q (q (q (w 0x161c338423382d2 0x17a62c185e88ce3 0xe322f3c5830bcd 0xd441c8438d86a2) (w 0x14c61aa85308723 0xdb21c7c351071d 0xd4c224436d869e 0xdbe1a7836e8893)) (q (w 0x72a1b8c34f06e1 0x5ac0e741cb82d6 0x7360b581cc839f 0x17aa1c9c3510725) (w 0x16042db45eb8b06 0x16e62c085b88b6f 0x67a2ddc5810b75 0x5a40ce419f82d2))) (q (q (w 0x17b62c185ec833b 0x2262494c34f1251 0x160c4cf489982d2 0x6d60b181b4933f) (w 0x6da0d8c1630361 0x58c0d941b782c6 0xa6e0b2829a8367 0x6120c0c1610301)) (q (w 0x5840c3418582c2 0x60e0b08182830f 0x2562470c64311c1 0x190c50a49598c86) (w 0x23ce32888f2942b 0x216a480c20f1201 0x18c44d4485b82b2 0x212e126884a9353)))) (q (q (q (w 0x1a2a7c1610a9d 0x1b4400346d98db2 0x1e36b80068da3 0x81a36bc703040d) (w 0x1c5414d42078e0a 0x1c0e39283ac8537 0xeb2382c7270759 0x1cb41d647158e56)) (q (w 0xeb639783ac8e4b 0x14b2393c74f0a59 0x1d2c296472b8e9a 0x198e3b686628a5b) (w 0x1b5a37cc7690df1 0x1da438146d78ed2 0x14b63b4852c8e07 0x1d4a378c76b0de1))) (q (q (w 0x1dac368472d8ed6 0x81e3b582068da3 0x1bca382c76b0e09 0x1d9c37e46f38ece) (w 0x1c763b3871c8dfb 0x1a38fc7610e3d 0x1d8438a40078ec2 0x1b8e3a386e28e2b)) (q (w 0x1cd2390c7470e41 0x1d1c39e472f8e8e 0x1cf63a387448e6b 0x1c9236cc7470db1) (w 0x1c6437b47258e8e 0x1c0638c87008def 0x6a389c7190e25 0xedc00d47198ff6))))) (q (q (q (q (w 0xd4e1a9801a876f 0x6a1a7c34f0035 0xd4400d47458f2a 0xd561aa801a86a3) (w 0x6a1d8c3b10035 0x1eec00d43bd877a 0x1d2e3fb801a8e8f 0x6a3a6c7ff0035)) (q (w 0x1ff400d474f9002 0x1d863f9801a8ea7 0x6a3b3c7e10035 0x1fd400d47698ff2) (w 0x1db63e7801a8ed7 0xf0200dc7770035 0x1e5c1e040198032 0x3e00783c08eef))) (q (q (w 0x1dda00ac0150781 0x1ea438c43c18f52 0x14c60b785308e33 0xd523a2c15f0e89) (w 0x59c393435582de 0x1cae0b3872a8e4f 0x1d1a296c1670a59 0x1e843a547478f16)) (q (w 0x1d363d8874c8e97 0x1d4a3a7c7b50e9d 0x1e6c3b047538f5a 0x1d9e3c987668ec3) (w 0x1daa3b4c7a50ed1 0x1e3c3b6476b8f3a 0x6e3b7801a8edb 0xac23b7c8f305c9)))) (q (q (q (w 0x5e44bf47778c3a 0x5e444a82ac8f2b 0xa5414988d08f2f 0xacc15781770f77) (w 0x254c014819e8f9f 0x19442b5419f8586 0x18223f9c1bf0fc3 0x22423fac5a50852)) (q (w 0xde43eb47f7914a 0x11041bd86d28ff3 0x1f5a3fdc45b08be 0x20923fec7db0b7e) (w 0x9cc1a547ff86be 0x22bc0de83529003 0x25fe0df856691e7 0x5e41564a198ba6))) (q (q (w 0x3c450582ea9437 0x16f434f4a0b8ca6 0x287631a86550ade 0x2ca50fc15311fd) (w 0xcc15f4a218812 0x2896119812c9447 0x233e21e843b119d 0x141a513c4190749)) (q (w 0x22d41574a29882a 0x24ce499867e916b 0x23460d281ab11a1 0x75a515c6650d69) (w 0x1c5c1904a2d8342 0x35436943218dae 0x28be03780fa8e2f 0x22aa518c4b90251)))))) (q (q (q (q (q (w 0x10541d64a338982 0x2dc07f440f881e 0x28d62c685f8816f 0x38a51bc1a91335) (w 0x270a373c0070dce 0x9bc1a64a39853e 0x28f639586209477 0x199c274844311bd)) (q (w 0x111407380ca91bf 0x28fe06681010542 0x290639287590b41 0x3d2521c43b089d) (w 0xa641674a4581aa 0x1132524c0d5148f 0x13042814a4b893a 0x192c5154a4d893a))) (q (q (w 0x29461ef85b6949f 0x28a2529c6690d21 0x12f43504a298946 0x295e0d4855894ab) (w 0x5c452cc06f03b9 0x29761ef869094b7 0xb3252fc07d0165 0x34c2394a618c32)) (q (w 0x29961af83a494c7 0x543a74a6780de 0x113a534c833001e 0x16242fc4a6b8936) (w 0x23404180a894db 0x20604080b294df 0x17e2538c47d08e1 0x36438b4a7387e2)))) (q (q (q (w 0x29d603780f88e2f 0x141a53bc58b0a71 0x195c4d94a79894a 0x29f620c85fc94f7) (w 0x9bc53fc1530695 0x2a0e14b86209503 0x1aea542c65b0cfd 0x68c0ed4a878c96)) (q (w 0x170c0d285569513 0x2a36120869e9517 0x2a3e34f85bd0c1d 0xaf4162829d05e9) (w 0x2a4e1af88e89523 0x2a5632980ef08e9 0x2a5e38187510b3d 0x29845464a998446))) (q (q (w 0x1c0c3984a9b847e 0x2a7e111859e953b 0x28aa550c6bd1199 0x1af45274aa3867a) (w 0x2a9e30e8558954b 0x2aa607880e90e99 0xb32555c2f90c41 0x762556c16302ca)) (q (w 0x1a02557c16302c2 0xd944744ab18442 0x1bc5574ab38b2e 0x2a1618a8a84955f) (w 0x165c1e2893d0cf5 0x2ade0a98502956b 0x266a55cc0450ab1 0x3ea55dc241047e))))) (q (q (q (q (w 0x14ac29d4abd80ca 0x114c1b288ce957f 0xfc42aa4ac1889e 0x1bc0ec4ac387da) (w 0x2ae60218ab8958b 0xcf432584f10d69 0x13c441c4ac78cca 0x2b2e2e986109593)) (q (w 0x14fa566c52b0a71 0xbba567c3cb079e 0x2b4e3298ad181de 0x2b5616286390d21) (w 0x1d6a54cc3cf1531 0xd1a54fca9f0e16 0x197c3504ad78622 0x2b6e30e853895b3))) (q (q (w 0xeb256ec3cf0a71 0x2b5256fc49d0946 0x14ac55c4ad58c8a 0x2b8e0a98a2e95c3) (w 0x1a72572c06f0745 0x2b9e263850507d6 0x2ba62cc82210cf9 0x1fc2575c93d0cf9)) (q (w 0xdc1a74aed89e2 0x2bc633c853e95df 0x2ba2579c41b0749 0x257a46cc59911b2) (w 0x543a54ae980ba 0x19ea57ac00f0032 0x88c5584af78b3a 0x1aec2e986ca9563)))) (q (q (q (w 0x1940ee4af98d6a 0x2894548406582f6 0x2bbe0b48aee944b 0x23a257dc4bd08e1) (w 0x2bea57ec3c50792 0x195435d4afb86e6 0x2c0626386a095ff 0x2332581c65f0d3d)) (q (w 0x16ac43f4b058bb2 0x2ba583c6450656 0x101a584c095084e 0x109c2ea8b0b870a) (w 0x21b2586c4ef012a 0x2c3e322886d8d7a 0x2c461e283c9108d 0x2c4e39287590b39))) (q (q (w 0x8ea58ac7650ba1 0x1ca258bc0830b56 0x11e258cc3830e3a 0x2c7635d8b1b938e) (w 0x140a58fc5890c25 0x196433f4b21894a 0x2c9618a83469647 0x2c9e13082670e11)) (q (w 0x2ca62eb81c50acd 0x1d82595c6bd160d 0x202400c800f002a 0x2cbe31a86ba965b) (w 0x1af458388a50d69 0x10ec2264b318cca 0x2cd633486949667 0x156259bc3630741)))))))) (q (q (q (q (q (q (q (w 0x6a42958a3707de 0x2ce621b844c946f 0x2ba59dc37308e1 0x19a43474b3d80fa) (w 0x2d061f48502967f 0x293c4668259142d 0x16ac3474b07960e 0xe825a1c21b11aa)) (q (w 0x18d42b24b4586ae 0xcfc5074b478d62 0x2d2e19489411693 0x2d3626384c10e49) (w 0x2d3e26384c10e51 0x29a2525c43b1495 0x21d2534c8330032 0x105c2834b5181de))) (q (q (w 0x2d4e20d8504882f 0x2d562c386b11065 0x2d5e0b68169057d 0xb0a5aac58316a9) (w 0x1c6c1c14b598c72 0x34c1b9847896b7 0x11e431d856a96bb 0x2d8625287ee96bf)) (q (w 0x48a5b1c58b11d1 0x2ba119c2c50466 0x543a94b6584f6 0xf025b3c82f0032) (w 0xd541a8816d11f2 0x159412a81ca96d3 0x16142984b6b8ad6 0x11ac45f89a88a63)))) (q (q (q (w 0x288c1604b6d8592 0x2dbe12c85e89447 0xb4a5b8ca4f119a 0xb125b9c47101a6) (w 0x11141a94b75819e 0x2de614e8b5096ef 0x2ba5bdc5d91209 0x1aca5bec27b0126)) (q (w 0x2a25bfc5db067e 0xfe42f54b81811a 0x2bce0358af29707 0x102c1ce83ed0a09) (w 0x2aee55d834a970b 0x2e1e1ad85970a71 0xe941ce805f0705 0x2e2e56185049713))) (q (q (w 0x3ea5a0cb410a0d 0x6b41664b8d80c6 0x2e460d782d0971f 0x1c2438386d90e2e) (w 0xfac1f385549727 0xe725c5cb8b172b 0x174c3064b9786e6 0x3343b34b998aea)) (q (w 0x2e76273846e9737 0x28625cfc2270301 0xda42294a198aea 0x2e8e18d867c9743) (w 0xe3a5d2c3ff0721 0xff602a83fd08da 0x2d4a236c0c70891 0x95c04e415182a2))))) (q (q (q (q (w 0xee426c81450286 0x2d4e2c585fa84af 0x1a325d3c64d12c5 0x9cc4f24ba98d86) (w 0x2eb62d1868c9757 0x279a5d7c35f08a5 0x162c57549e78ca2 0xe825d8c35f15d7)) (q (w 0x16242a44bb386be 0x273e02589ce976b 0x1d1a5dbc5a50a91 0xc6c5754bb9801e) (w 0x2eee2c4853895d7 0x15525dec4190a09 0x1f2a5dfc5c106ee 0x16c434a4bc190ca))) (q (q (w 0x169c0cb85469787 0x2f1e2528864978b 0x27b25e4c52f0a8d 0x3343a349ed84b2) (w 0x2f3602981cc9797 0x2a5a5e7c5c50d39 0x36c36e4bd1844e 0x1ca41d687fb01ae)) (q (w 0x2f4e37987288ff7 0x1ec0124bd58302 0x2f661af853c97af 0x24c25edc06b1371) (w 0x33c4f549318652 0x2f7e473845097bb 0xd325e5c0cf1795 0x113a558c31d1562)))) (q (q (q (w 0x11725f0c481090e 0x16f443e4be381ba 0x2f9e32b862097cb 0x1a7a5f4c15301e9) (w 0xa44310490d921a 0x2fb62ed86b697d7 0x2fbe35b825b0291 0x148a5f8c15b0a3d)) (q (w 0x2fd63618bf3885e 0x5225fbc19b0589 0x174c3584bf98136 0xbec5414bfb8c92) (w 0x2ff60ef85669507 0x2ffe2ec84e10d6d 0x2fe2600c64f08e9 0x139435b4bf989c6))) (q (q (w 0x176427986b69807 0x126c2d4868c980b 0x2dfe3328b7e980f 0x11ca604c26d0695) (w 0x11c2605c46f00aa 0x1a5a606c0ed070e 0x3b423c4c0f8636 0x304e2d185469823)) (q (w 0x148260ac36f0a95 0x1ac07c4c1782b2 0x1ac45b786b49833 0x306e1c3847896df) (w 0x2eb244dc6371135 0x212c0584bad8c86 0x18b431b8c0a9097 0x307e2df887c983b)))))) (q (q (q (q (q (w 0x183a59fc5a3167d 0x8e42dc4c218496 0x3096297854a9847 0x22c2613c4e30a3d) (w 0x190c4e44c2989aa 0x135c33584989393 0x242e18e890a9857 0x30b625a81590a3d)) (q (w 0x30be139841d0bf9 0x302a618c2370b71 0x9bc2fe4c338886 0x10b404280b2986b) (w 0x30e6196888a986f 0x30ee332832d1391 0x2dfe32586bd16fd 0x15ea583c6bd160d))) (q (q (w 0x17643084c3d83a2 0x31060e58566987f 0x11ca621c44308e5 0x17fa622c44309d2) (w 0xbba623c6950b12 0x10242914c49867a 0x3136361888a9897 0x1a32627c65305dd)) (q (w 0x190c33285a30d7a 0x314e326896a98a3 0xd1262ac1bf05d5 0x126c34a4c5784be) (w 0x316e26e86b098b3 0x6da582c4e11609 0x5640a44c5d8dfa 0x1cbc37f4c5f80a2)))) (q (q (q (w 0x31263268c4898c3 0x108c5bd48d791ae 0x28e25bdc6c1075e 0xe2c5bb4a39866e) (w 0x2dde327847108e6 0x220e1c5808d1105 0x318e25a80850249 0x1172632c65105cd)) (q (w 0x19242b24c678872 0x15a4327838e98d3 0x19444754c6b8ace 0x174c324856c91d7) (w 0x67601b819c98db 0x15542ac82450361 0x1fce29787f298df 0x2cd610d83271669))) (q (q (w 0x1682638c4a51289 0x25e2639c1790636 0x110c6144979817a 0x2f0c10d4c29895a) (w 0x31d619c833311aa 0xb3a5d3c8a5174d 0x86a42ec0dd10ba 0x1a44346823705fe)) (q (w 0x20bc0078b6698ef 0x1eee3dd82ae96cf 0x2e7632584431739 0x1cc0c5827d03f5) (w 0x31ee2d9854c98f3 0x1b3c5b3819906d6 0x2d9e3d686250cd6 0x17a23f9c5730fe5))))) (q (q (q (q (w 0x117263ec25b080a 0x31fe07082d1008e 0x26f2640c0cf0e89 0x1e8a4dec16702c6) (w 0x15cc2bb87ab1356 0x59c0b18aaf0f12 0x58c5ec879e82c7 0x22320b1c16702c2)) (q (w 0x2abc3c447ab81e2 0x2f62446c2f10f13 0x1e620b0c16702c2 0x15cc3d189bd16a2) (w 0x1ecc14e81610f3e 0x5863c4888d02c6 0xaf20b1c0ef05d5 0x18a4065479f9282))) (q (q (w 0x6f40668c808f47 0x2236178829d05d6 0x26ae0c7802703f9 0x26ac4dec0eb0e89) (w 0xbc40b082df1357 0x14c6404aaf817a 0x223405e8aaf05ce 0x26aa446c2f1053a)) (q (w 0xbc40b080bd05c6 0x57c4a042e3911a 0x188c15f89ab8f4e 0x2abe178829d111a) (w 0x6e4172824b03f1 0xb8c1788161155e 0x6e419c82e4955f 0x6f405f87449903)))) (q (q (q (w 0x86c19982e5061e 0xcc15d81891902 0x223431682e3155e 0xbc414e87a702be) (w 0x1ebc21c8be6817f 0x5960b381650c8a 0xce417280e51379 0xb0c0c789ab0372)) (q (w 0xbc414e81650582 0x63c3cf4165817e 0x3ac0dc874502cf 0x21d419e82e701ca) (w 0x57c0b287b30c9a 0x2fc178829d0f4e 0x1d140c781f882cb 0x27c417380e90496))) (q (q (w 0xbc43d581610372 0x1e620b0c29d0ca6 0x59a15dc16501de 0x58405f87a702be) (w 0x59e0b2879905e2 0xc1c10d81890f3d 0x59c3a284450196 0x1eac0b082bb05da)) (q (w 0x57c0b287990ca6 0x2fc178829d0f4e 0x57e0e289a6817f 0x1e220b0c87b08b5) (w 0x65c4ac40bf817e 0x174c324896282cb 0x1624188869482cf 0x141c2ff834d0936))))))) (q (q (q (q (q (q (w 0xaee139841f02aa 0xe72171c0711105 0x5341a5441f879a 0x1d161ed836e88b7) (w 0x1e2635d863708f1 0x19f23ccc63708e5 0x2ab43c8479f8b3a 0xffc1c740bf817e)) (q (w 0x2fc483878c8f23 0x1e3618888a8817f 0x1e9e1f082390b6d 0x57a3d7c3f70a4d) (w 0xf1c2ff415f8ca2 0xa8c4e147b3879e 0x220e0a9834c90f7 0x184a446c03706dd))) (q (q (w 0x1902454c5a90852 0x2ef2483c1050ce2 0xf8461149a7897a 0x59e35e81669357) (w 0x24c24dec6491431 0x190c59f49318c8e 0x1eae32987aa9433 0xb8a556c6bd1875)) (q (w 0x57463142e381da 0x2ace2548ab2955f 0x2cc259fc3bb16f5 0x192c5b84b318c9a) (w 0x2d9e31a8b6696e3 0x31ca5bdc14f1811 0x18b450e4be7844a 0x26de32889b6943b)))) (q (q (q (w 0x23625a1c6451685 0x192c58e48d9843e 0x2be63248af8963b 0x1de03b800900f1) (w 0x1e614582090519 0xa2e2b4862f0ad9 0x2ad2146c3c715f9 0x12a45884569878e)) (q (w 0x2ad63258b068adb 0x23ea57ec17910f1 0x12dc61c4b078a56 0x1e9e3d3812c9623) (w 0x6a44714c098d26 0x30e60bf82b09847 0x2fca61dc6bf1199 0x12c444b4bf38d82))) (q (q (w 0x14c43204c638cce 0x31ce1ed86928a63 0x1172640c3d91119 0x11061bc844101ae) (w 0x2a8a641c47b0a41 0xbe41664aa38c9a 0x24e649c855685f3 0xde42aa4c858482)) (q (w 0x3da644c52b190f 0x207c57a4c8b81ba 0x1994326864095eb 0x16ac1958692991b) (w 0x324630d844e991f 0x324e382874109a1 0x32561ad858d0a71 0x110c23c4c978c36))))) (q (q (q (q (w 0x113264dc64b1933 0x61a64ec4a9124a 0xe3402c4c9f843e 0x32862f086ba871b) (w 0x19242b785831319 0x14e4113859e931b 0x1482651c61b0a7a 0xd8446747af8f5e)) (q (w 0x19e42c8844f08a6 0x12dc34a4ca5817e 0x192c26e8478994f 0x10a425a85229953) (w 0x8fc12285fc9957 0x2f3e30b8bce995b 0x17e42fe82231481 0x32c618e867e995f))) (q (q (w 0x11c24c3c33f130d 0x11c2659c05300ae 0x1ba265ac049009a 0x14f429d83cd0b1e) (w 0x56c0a14cb7817e 0x32ee42b869e9973 0x147a1b3c36708a1 0x132c3744cbd94d6)) (q (w 0xaba65fc0bf0992 0x10940074cc18526 0x1afc5514cc38856 0x14141e38502998b) (w 0x268e05f89a2998f 0x23423e7c0bf0f9d 0x2fc36648d1817e 0x1e05f80068d9b)))) (q (q (q (w 0x233a368c0bf0da1 0x2fc36e48cf817e 0x1b4e05f86d28dbb 0x1c2236cc0bf0db1) (w 0x2fc3854709817e 0x1c1e05f87068e17 0x81a36bc0bf0dad 0x2fc5604207817e)) (q (w 0x1b9e05f86e69583 0x2c9a374c0bf0dd1 0x2fc1904b27817e 0x2a7e05f8a9e8643) (w 0x2e4a38bc0bf0e2d 0x2fc3fd4b93817e 0x2fe05f87ba8ff7 0x20a23ddc35b0a71))) (q (q (w 0x6ca664c5c50b96 0x1c22665c6d90dfe 0xdf42ac4ccd8db2 0x334642782ea999f) (w 0x14bc0df85730acd 0x61436c86f499a7 0x1c1c37e81b099ab 0x3c00a876a8363)) (q (w 0xeb266bc8150032 0x3a42394cd98dba 0x4b266dc4450ca6 0x31ca095c12b025e) (w 0x5e4158412f87b2 0x22ee31c88ba98e7 0x337611c82370259 0x1522496c16b1259)))))) (q (q (q (q (q (w 0xfa42fc4cdf8332 0x1142670c5c50d3a 0xdd422c4ce386be 0x87c05f4ce58996) (w 0x3ec15980db003e 0xbc44954ce781ea 0x7041c5856a99d3 0x9042e84ceb8c9e)) (q (w 0x33b645286ba8ba3 0x3152677c35919b1 0x233c2284c558ca2 0x26d60d089b499e3) (w 0xa44679c0dd059d 0x33de25b869299eb 0x1b5267cc1bf0add 0x190c3474cfb82f2))) (q (q (w 0x151a67ec5810b0e 0x16041da8545111a 0x6842b74cff8b0a 0x2b944da89829a03) (w 0x334a681c5850b06 0x1a4c4184d058ca2 0x341e2c0849b094a 0x2e5a684c549103d)) (q (w 0x19444bf4d0b86ae 0x34362b8856692ff 0x1faa687c17903b9 0xafc495828f19e6) (w 0x160c0f58bfc99e7 0x15c2b24bfd8b0a 0x16142c18d118ace 0x7244ce856e9a27)))) (q (q (q (w 0x1c6268ac5850b06 0x288c16086410186 0x304268bc5850b0e 0xe3c2b74c118716) (w 0x161c322868e9a33 0x6a40ed4d1b8b02 0x126c67d8af49a3b 0xeec1da869319fa)) (q (w 0x266267dc581077e 0x16040ee83a502e2 0x3ac38c4cfd8b0a 0x2cee59d855a9a3f) (w 0x1f62690c5930dd1 0xba267dcd1b19f6 0x1aca5e6c2e7179a 0x232c4044d238c92))) (q (q (w 0xa2c2b281a10c9e 0x1f12692c5850b06 0x6840df8d279306 0x16142c186510ace) (w 0x33f60378cfc9a53 0x1534695c03506dd 0x16041da8647057a 0x2d4c4174d2d8b0a)) (q (w 0x187c5f14b539062 0x6742a24d2f85a2 0x97c694419d8a8e 0x159c10a8d130396) (w 0x34a62c185851a27 0x2024698c0dd18cd 0x194432787eb1a67 0x2392694c3731a52))))) (q (q (q (q (w 0x13c1a584bd029a 0x19440e5883f00a6 0x97c2c285650516 0x1b0441986c31062) (w 0x160c2c0842f0c12 0x8541078285050e 0x15402888e49a6b 0x34a66948d349a6f)) (q (w 0x16041ab835f1a11 0x25aa69ac1711a13 0x34e62c18587097a 0x14c02781570291) (w 0x193c1a081cb09ea 0x15941458c690ca2 0xefc1dd82190b06 0x83c1428d290b0a))) (q (q (w 0x55c69b4d3b842a 0x37442c4d3d842a 0x34f46354d3f898a 0x115446584f50342) (w 0x16141df83bb0b06 0x83c1428d29102a 0x8543f588331a76 0x193c1c58c40877f)) (q (w 0x8542c183bf1012 0x344a1dfcd3b0b0a 0x160c2c283bf0ca2 0x13d60d08982877f) (w 0x160c1df86490ace 0xefe3e2825f0b0a 0xdcc465c35f1231 0x15c440f87c51883)))) (q (q (q (w 0x8541078287077e 0x344c27a856e9a27 0x1f1412f85850b06 0x1bc3e244f58ca2) (w 0xf9c1468cf09a27 0xe841d281a702f6 0x97c68981db03ba 0xd7c3e284f50fd6)) (q (w 0xa1c1df8571103e 0x20521dfc215041e 0x54c49344f582a6 0x34a61b989469a27) (w 0x151a69dcd131029 0x86410a881f1102 0x25fa69ec5850b02 0x1c624bfc5850b06))) (q (q (w 0xc4415e80cf019a 0x7840e0825f068a 0xd426a0c3bf03be 0x34dc6354d43819e) (w 0xa2c324834b029a 0x8542c18d410ace 0xb2412f85850776 0x159c3118ca698d7)) (q (w 0xc4418d81a11062 0x160c2c3834511c6 0x1f6412f85850b02 0xe82635cd3b18d6) (w 0xa44167835f01e6 0xd441c58d329a6f 0xdcc3d4883d019a 0xdcc69b87d9057a))))))))) (q (q (q (q (q (q (q (q (w 0x16142c18bfd0ade 0x207c1a581f303c6 0x31ac1a283110ae6 0x20c25fec25f077e) (w 0x1f64699c31b194e 0x188c31982bf1a6f 0xd141888bfd03d6 0x16042c38c6b03e6)) (q (w 0x2ff669d83bf04be 0x1faa635c8af08e5 0x34ca6a0cbfd01de 0xd7c45a8d338622) (w 0x3154315829d0fb2 0x34ec2c085871a82 0x1944669881f03e6 0x2ff43f5897f0b06))) (q (q (w 0x34cc1a24d41877e 0x3454315829d0fb2 0x15bc0f98d41071e 0x1fac32881bf12fe) (w 0x160c2c38d3b17fa 0x97c2c285810776 0x10e422c4bfd877e 0x20245fe8373097a)) (q (w 0x8941034d158716 0x19740d98cb70df6 0x10c2e285c70c2a 0xd1456c86a30d42) (w 0x154412f88c910b2 0x207c5fe84bd03a2 0xefc2ba882f0ae6 0x32dc2788832996f)))) (q (q (q (w 0x13c45fe4d3397fa 0x351646488329a83 0x6845fe84bd1a82 0x193c2c185850ace) (w 0x329c27a4d339a66 0xd14188831b1062 0x18ac14e87d90696 0x1fac4bf81f3136e)) (q (w 0xe3c23184691a66 0xeec2c383fd1a2a 0x2ff41df825f0b02 0x160c3288cf888d3) (w 0x32dc41944f58b0a 0x160c107828b131a 0x1fac2c282190f52 0x35124dbc3bf09ea))) (q (q (w 0x26dc0d081e318d2 0x16142c184f50fd6 0x11a45fe84bd077e 0x1b2460f89ca877f) (w 0x5543c08283105e 0x209c2c08587102a 0x1ba2234c699077e 0xf241148b95171e)) (q (w 0x2c0c30c86150cba 0x16fc42989f90bfa 0x26de1df882704be 0xa0c5fec14f0f01) (w 0xd2c4dbc9b7105e 0x33e612f8cb7868a 0x16fc4298615190d 0x209c3c08283105e))))) (q (q (q (q (w 0x53c1a54c87877e 0x20246438d1584be 0x34ce67c87eb0ca6 0x154c653828316a5) (w 0x53c16988150f02 0xc4469880dd02a6 0x161c69e834b068a 0xefc413825f0b02)) (q (w 0x19343f5864b1012 0x2d4e3118d331066 0x20c434a849b10c1 0x161c62b83110636) (w 0x20245a987d90b02 0x188c69988330c96 0x34ce1ab88b496a7 0x20c46a0c64319fd))) (q (q (w 0x1c0a6a2cc570636 0x12ac4178737177e 0x351e41884f70d86 0x1ba454b85c314f9) (w 0x35261df882704be 0x352e1bb8b950739 0x14ac6a388151a92 0x1a4c1e783bf104e)) (q (w 0x1144229843b0936 0x209c29585810a72 0xc4c18c8311077e 0x207c1af831b1062) (w 0x137435d4d459a8a 0xd126a3c5830b0e 0x1aea6a2c25f1a8a 0x27c6434d4989ca)))) (q (q (q (w 0x1b0c41982891a9b 0x20c425b86930d7e 0x83c1a283110636 0x353e12f8581042a) (w 0xb9a6a8c18f0e31 0x191c69e4d53853a 0x39468f4d3d903e 0x347e17882eb107a)) (q (w 0x1a8443e85cd197d 0x35561df88270cae 0x281c6abc45705a5 0x129425084d09ab3) (w 0xb2c22e844f06fe 0xb2e1df88270c42 0xdfe29d83690301 0xb2c33a867711d2))) (q (q (w 0x1c1c10386f30e82 0x209c2958d59035a 0x20ec18a831d077e 0x1fac1df882703a2) (w 0xc545598d551a3e 0x191421c8831063a 0xb2e18887d90c56 0x19d621c80d31399)) (q (w 0x209c178829d05d6 0x34c241dc809077e 0x347e41389cd86f2 0x202441d87eb077e) (w 0x20ee5a98d450fb2 0x355611282290a75 0x108453b858b06fd 0xc842b48153029e)))))) (q (q (q (q (q (w 0x1ccc38386f303a2 0x170c2e08d55040e 0xc542c585fb0bfe 0x30ec3608831105e) (w 0x13c45aa8153102a 0x209c295825f0b06 0xd2c1bfc833077e 0x97c1a589b704be)) (q (w 0x1eac6a881fc936f 0xd120fec2f1053a 0x7f24dbc25f136e 0xbc414e82eb01d2) (w 0x34f45a989b70fd6 0x7f641d8d450fb2 0x33438c807117f9 0xd2c18889c5057a))) (q (q (w 0x7f40f881e9068a 0x7a612f8d450fb2 0x160c2c3864b18b5 0xa4c14a88d083e3) (w 0xe842a9887c83fb 0x76c0ee81711a12 0xefc413825f00de 0x20ee07784708e33)) (q (w 0x182436187191061 0x20542c18581085e 0x8541078285050e 0xb3238cc1e90f8a) (w 0x1ba24dbc1a9154e 0xd7c5834aa7863a 0x1f145718718960f 0x1b04304471983d2)))) (q (q (q (w 0x2d4e2c08583085e 0x34ea5aac1a91305 0xa1c38c883316a6 0x85410781e9050a) (w 0xe0407089a483d3 0xa16379870681c3 0xe0632c84a10cf5 0x34b438cc3110689)) (q (w 0xc6c1a249a584be 0x15e44d287d916a7 0xa1c41881eb03e6 0x85410786070d7e) (w 0x20540f483bf04be 0x97c5a94bfd9a26 0x316c4d287d898b7 0x190c25b868c934b))) (q (q (w 0x20c262dc5810b0e 0x7ac0f98c5b134a 0x344c40a8bfd03d2 0x193419e8996934b) (w 0x1bc68e87eb18b7 0xefc413825f0b0e 0x2ff44d287c51a13 0x15ea4d2cd13102a)) (q (w 0x188c1654d3b877e 0xc4418d87d919e6 0x7cc0f5825f068a 0x7c440481e91a76) (w 0x207c689881517fa 0x353c3ec42cb934a 0x97c1a283111a36 0x7c440481e91a76))))) (q (q (q (q (w 0x2694689881517fa 0x11e2165c2cb1062 0x20ca4d2c0ef115e 0x26da5fec2cb19f2) (w 0x1f141df882706e6 0x188c31982be99e7 0xa3c31482be99f3 0x1f640b88cf908f2)) (q (w 0xb3461181d70622 0x6a412f8cf3068a 0xefc4138bfd0f8a 0x34ee25e88c899e7) (w 0x2ff43e281a919e6 0xb2c41983bf104e 0x33ce0d482d297fb 0x34c6798cb70f89))) (q (q (w 0xefc413825f17fa 0xbd25fec2cb1066 0x7a41648bfd03e6 0x32745f089a297fb) (w 0x20c432b831510fa 0x161c31484370d1e 0x20cc1df88270b02 0x296411283110596)) (q (w 0x1f6414e86470c82 0x2724418883f0636 0xefc2c285870af6 0x1f145fe87eb0ca6) (w 0x85410782870c0e 0x97c1a2831103d2 0x272a65bc2cb1066 0x16042c383110636)))) (q (q (q (w 0xa7469b84689397 0x20cc2c085870c56 0xd140b183110596 0x97c65b81f30696) (w 0x2ff43f5865303d2 0x24ac52d87c482c7 0xd140a78311190e 0x97c17586230696)) (q (w 0x58c40482cb1066 0x20241df88270cea 0x32744d1446982c6 0xc7418a887d0992) (w 0x346c4188657107e 0x97c21c83450622 0xa1c30383bf104e 0x11a410a820f03e6))) (q (q (w 0x20cc0f481631012 0x272c1a244698596 0x20c467d87c48ceb 0x53c188831b190e) (w 0x202412f834b068a 0x20cc23487d902c6 0x11a60f486070596 0x11a41448d4d050d)) (q (w 0xb2c4198215041e 0x2022234c1631012 0x27c1438163190e 0x20cc10782150512) (w 0x347c40442898596 0x11a43f583bf02c6 0x26dc6ab88c888d3 0x19d43ec49cb8352))))))) (q (q (q (q (q (q (w 0x181c4e587eb053a 0x85410787c5050e 0xefc41381e904be 0x58c40482cb1066) (w 0xd3233ac4690c56 0xa0c3c0825f029e 0x32fc41f49cb8cea 0x1a3c4188315170e)) (q (w 0x17344e583111aaa 0x15dc40f852b1912 0x209c2c085870c0e 0x18ac0b18809077e) (w 0x20cc0f4867508d2 0x73a0b1c2890596 0x151a0f4ccb305be 0x16142c081e303be))) (q (q (w 0x1934358428982c6 0xb7e38587648597 0x1522234c0570721 0x11c20efc1e303be) (w 0x181e0a7806b121e 0xd5c418831b1169 0xa240ef87d90c86 0x78c2c0881f1a7a)) (q (w 0xde440441df82c6 0xa0c68a87808513 0x77c4cd85bf105e 0xefc41381630342) (w 0x58c0d08d2683bf 0x34f20efc1df04be 0xd1418d87d906fe 0x20c4143834b03c6)))) (q (q (q (w 0x192c0f886bf0d82 0x58c12f820f08f6 0x20540ef8833042a 0x351c0f489dc86ff) (w 0xde4404864b09ba 0xeec10a8a0708d2 0xefc41381630342 0xdfc40a81df1066)) (q (w 0xacc69a88b483d3 0x190c3ec88310636 0x7a440f8cff0c8e 0xa1c3608d0883d3) (w 0x20cc0f481e30f8a 0x854107881503be 0x170c374416382c6 0x58e689816283bf))) (q (q (w 0x19f20f4c4a51239 0x13145de437f8cae 0x34f413787c4877f 0x2e4a33ac9b3068a) (w 0x5c4159490f971e 0x163c2c686e89337 0x2ff603286d29397 0xe8a643c0510721)) (q (w 0x10cc03581f10512 0x10241dd83b50f02 0x322603387168513 0x1c1a659c4711011) (w 0x8943834cb78e2e 0x19c38b8879055e 0x12945d74cf38522 0x3dc05d862099ff))))) (q (q (q (q (w 0xe941b186d3052a 0x14f45cf85389a13 0xd84467844e973f 0xa5c1664d1586b2) (w 0x131c2e5869c9a37 0x349e2048a789a3f 0x58c2c085830c1a 0x14f269ac153105e)) (q (w 0x292c5d08ab117aa 0x2e1c0a984a506be 0x15dc40f852b1716 0x34de0a9882f03a2) (w 0x1c2c32c875b15ed 0x2a141a582610dd2 0x104420584a51562 0x1f142bd853314f2))) (q (q (w 0x154469a81e91a6e 0x349c5cc4af782a6 0x2e660a981630b02 0x1f12693c31b068d) (w 0x2bdc4138b9915c6 0x19cc41784f70d8e 0xdcc1bc8cb295ef 0x2744724b998746)) (q (w 0x1fac06e880919d6 0x34c5cc882712fe 0x1e04035814f01f2 0x143428d8517085e) (w 0x8542c1860d0812 0x58c2c285810776 0x2b84684450d8d82 0x1c3c13a806b01f2)))) (q (q (q (w 0xd345468707040e 0x19f42cc852b164a 0x22d228dc6570636 0x32ce18d8b9986be) (w 0x29242e688d91999 0x3426592887d0696 0x14f41bb859917a9 0x114c250839d0a72)) (q (w 0x744532806706be 0x31ba5eac52b170e 0xe64684842118c2 0x2e1c033806b00be) (w 0x207c07d852b172a 0x31862508b328733 0x1ccc3828d0986be 0x2e541cc814f0842))) (q (q (w 0x14ac5c38cb317aa 0x15d42bb8827103e 0x1b0441981d10a1a 0x1e021ccc82f102a) (w 0x1d42286c42f16f6 0x28bc3e24b958dae 0x34de14a86e69a6b 0xd8434b80f7055e)) (q (w 0x2b941d2837d06f2 0x23442ac4d4580de 0xd840b9861d052a 0x330415982af072a) (w 0x1f1418d8d45116a 0x5c42a981d89a8b 0xe941ab854d10fa 0x1bc2c2858115ca)))))) (q (q (q (q (q (w 0x1ccc63087049a9b 0x353e1ca83770842 0x19f42e584a11625 0x99c1a1887d10ca) (w 0xd5c2a6817103ba 0x16042b68d4f0742 0x353429986570b0a 0x53c6a287d90c8e)) (q (w 0x1bc2a8857b1a6a 0x20cc3e2850d0c1a 0x160c4178163102a 0x2c9c4c14d358b02) (w 0xe0c2b787210342 0x16142c184550c9e 0x7726a2c373104e 0x20226a6c17504ce))) (q (q (w 0xf9c6a286a108ae 0x3e453388cb008a 0x15c440f8657164a 0x58c286860d104e) (w 0x1bc2c08583105e 0x353e533881e9a8b 0x58c30688270ae2 0x20bc28685810b06)) (q (w 0x2a742104d51902a 0x342448c83e7153b 0x53c6a8856906be 0x209c2b8881f1a8a) (w 0x1f14286860d1a6a 0x205436088330732 0x58c2c0858315ee 0xda429e4399905e)))) (q (q (q (w 0x10bc3c0450d82f6 0x2bde0a9814f102a 0x16042c1860f145e 0x146c5ea4d3582c6) (w 0x102421782891066 0x207c2ba882715ee 0x183c69a87c50aee 0x16042c181630c16)) (q (w 0x29e440a4289905e 0x183c2048af70512 0x58c2c085830732 0x2b8c40a4289905e) (w 0xa24418882f0d86 0xd2467d43998f8a 0x20c4217878104da 0x183c57b87c50512))) (q (q (w 0x58c2c085830732 0x2eb46a74349905e 0xd2440a85070936 0xe64307840915ee) (w 0x16042c185870f8a 0xa24418882f02c6 0xe664678ce28693 0x146e07d806700be)) (q (w 0x10441ad8add0a0d 0x14ac5c5851b06b7 0x15dc6a0451b82a6 0x1b443874af7903e) (w 0x2f5613a806700be 0xdcc54d82210746 0x27c1a583471492 0x1fac20484331a4a))))) (q (q (q (q (w 0x209c2ba897f0c1a 0xed42c18af70a36 0x7440b185810776 0x20540a986bd1066) (w 0x27e41788310d86 0x10bc3c0806b14c9 0x146c40a44338812 0x15dc413881f0866)) (q (w 0x27c305860f0aea 0x160c41782890692 0x329a04fc1630b02 0x16042c38645065a) (w 0x190c38c8ca68513 0xa243ec8179103e 0x16042c3806f03ba 0x27c3e2826f102a))) (q (q (w 0x20243278d028693 0x171c1a28315197e 0x9bc2ff85fd0b22 0x10ce04f86571216) (w 0x19ec28dc5f110f9 0x10cc20485230936 0x53432b883f097a 0x307c4134433813e)) (q (w 0x27c3e28433105f 0xd2441886c50696 0x205434c85ef04de 0x1ba21a4c09f0f8a) (w 0x1bc07b443397c2 0x29960d48ac492ff 0x2bde1f485c50bf9 0x1f6265fc06f0749)))) (q (q (q (w 0x69c3694d038512 0x2a041a44d258e0e 0x17fa1a4c09f0f8a 0x9bc1a24d3584de) (w 0x33ec6a2c3111a83 0x20cc3e2809f0d7e 0x21743f54cfb8692 0x353e325864d1012)) (q (w 0x1fac6a4c33d1a91 0x160c2c3884101ba 0x296c6964d519a9e 0xc6c3ec833d05ea) (w 0x20246a383450622 0xd244198d4f1aa2 0x9bc67d88310f8a 0x2182696c09f0f8a))) (q (q (w 0x33ec41883450cf2 0x260c0d184329aab 0x191c3f58cfd07d2 0xc5418d87d9067a) (w 0x20243258d47068a 0x164c1a488331aaa 0x207c69687c50b22 0x27c67d88310b16)) (q (w 0x33f604f87c504de 0x1ba26a3c64b1a8d 0x76c3f58d090346 0x207c35d806f067a) (w 0x161c696856d1a9e 0x17fc2fd83eb0b06 0x33ec41884e519fa 0xd2441987c5013e)))))))) (q (q (q (q (q (q (q (w 0x20c41a28315063a 0x1f14137881519f6 0x120433d4d2d813e 0x15b43824d4f8cb2) (w 0x353c1a484d10e82 0x33f42fd83f10bfe 0x34b404f8cfb1062 0x1f1404f826f102a)) (q (w 0x33ee0a98b208693 0x33f606b80db0db9 0x19f21a4ca7f0691 0x1ba218bc65b062e) (w 0x9bc1a44d2d894e 0x13d21a4c09f0f8a 0x1f1622c882706e6 0x16343288cd3103d))) (q (q (w 0x16fc2e286e9104e 0x160c2ff85fd0452 0x340a6aac349013e 0x16fc3e24d038632) (w 0x217435188490fd6 0x20ca6abc349013e 0x20546ab8d519aa2 0x168469484f49aaf)) (q (w 0x35542df83a9104e 0xd2404f85ff0bfa 0x338a694c70b0eb6 0x331440f88331092) (w 0xc4465384df0c86 0x35562c08587068a 0x1a8c38b85c70e0d 0x207c41982cf1872)))) (q (q (q (w 0x190c61d83130522 0x329c26f87d90c46 0xd141888d030512 0x27c2c085830b0e) (w 0x355c4048d550fd6 0x155a6aac831102a 0x58430a80db0362 0x21243e285bf1312)) (q (w 0x1fac0e8809f15b2 0x9946a8834910ba 0xbb20b0c09f04d6 0x1eec40f47c585e2) (w 0x17cc41386e919a6 0x185432e85bf0b8a 0x160c35086a315b2 0x27c132826b0692))) (q (q (w 0x354635f81f08f77 0x232442b80430365 0x1bec32787bb0fd6 0x2b642df8207104e) (w 0xd240e886a10d46 0x20cc04f826504d6 0x35540b088091aa2 0x35220b0c831102a)) (q (w 0x1eee32685830b0e 0x20ca6a4c055071d 0x58440a883f0f76 0x207c2b986749aab) (w 0xd2434b89b30fb2 0x186c2284675813e 0x356e1af8a771ab3 0x15cc69e4d5d813e))))) (q (q (q (q (w 0xc6c3ec8d5d103e 0x29da33ac3490cea 0x15cc40f8d3d86be 0x185416681a10ace) (w 0x16142c186750c32 0x2a233ac349013e 0xd40158125026e 0x191c2a6836f0062)) (q (w 0x126c40f88810f02 0x26cc3ec814d029e 0x85434b83470cfe 0x16142c083b50432) (w 0x58e04f834902c6 0xe44288813513b9 0xd4004812d0246 0xeec1da836f0062))) (q (q (w 0x7c60ac8d4703e2 0x15321dac52b1a79 0x207c44083bb8c8e 0x1f640f883b50f03) (w 0x16040b183110636 0x19d441383490b0a 0x85410c8d47013e 0xd120b1c7eb0c96)) (q (w 0x220618e81f184d6 0x207c3ec81910775 0xd5c011836910f2 0x196c5c78b9308a2) (w 0x16142c086190c2e 0x22040b1c1630692 0x20cc3258675104e 0x58440a8a49107e)))) (q (q (q (w 0x1fac6ab8809013e 0x54c5de41619aaa 0x58604f81611a7b 0xc6434a86450fb1) (w 0x161c135834d0622 0x253440f4d478b02 0x160c27a8cd306e6 0x12aa27ac09f0692)) (q (w 0x132c38ac7150e76 0x1afc165473b82c2 0x1cea165c5830b0e 0x132444988610796) (w 0x20c440a82cb1066 0x1c52165c161097a 0x21841f6873b8796 0x5846338be11126))) (q (q (w 0xb2e16587eb01ba 0xf2c2ff83431169 0x1c224a6c3c7079e 0x2bdc581826b04ca) (w 0x1cdc39a87030b8a 0x2f8404f894d0956 0x20c414487d902c2 0xf14374494d902a)) (q (w 0xc4c2e385c51a52 0xabc34f8d030686 0x113c229861f0c2e 0x27c14487d9129a) (w 0x3544419816117c2 0x345a57bc8151062 0x1914178829d0f56 0x104c39247ab8ca6)))))) (q (q (q (q (q (w 0x207c1b9894707d2 0x329c314864308f2 0x1eac3ec83130e12 0xd2c1888d0304ca) (w 0x27c2c08587068e 0x5845f084bd0692 0x20c407a80d30ca6 0x2054165880915ee)) (q (w 0x1714560854e95ef 0x10c0118d030626 0xb3c15882af0d3e 0x187c30b87d9059a) (w 0x253422784530512 0x3544419809f1492 0x205441882cb1012 0x33ca2a7caf70fd6))) (q (q (w 0x2a6c14487d90626 0x3d407d83470696 0x2bdc2a787eb1066 0x20c416588091aa2) (w 0x193469c4289902a 0x1eaa165c4c51066 0xb2c4048349065a 0x3304384454f82c2)) (q (w 0x17f45a6831104ca 0x13e42518d071a8e 0x1b240a981610936 0x13dc04f85ef0d32) (w 0x105401188ce8f57 0x141c22784530daa 0x209c26385bf0f56 0xb2c404865309ea)))) (q (q (q (w 0x3d407d803d02c2 0x27c0a9854f0fb2 0x153e251850689eb 0x2024419865312d5) (w 0x160c2c382cb09ea 0x287a27ac161097a 0x191434a87ab8936 0xd1c18885810b0e)) (q (w 0x3ea4a6c153013e 0x1f6407a831319e6 0xd1c1a58265129a 0x27c0a984f50fd6) (w 0x17e41f884d289eb 0xa2427a8830929b 0x10401f8d2e8513 0x126c64144f581ba))) (q (q (w 0x17bc3dd86c510c2 0xa243398161097a 0x20c60a68809013e 0x2ccc2c583570f01) (w 0x86410a84811a9e 0x5841a485850b02 0x1b7210ac09f0512 0x13d401083ad1492)) (q (w 0x224c4308c8b0952 0x20c43f58be307da 0x85421c881502c2 0x20ca27ac8090512) (w 0x1b4c39487bb0996 0x1fac06b80db0042 0x214407a80fb0952 0x85427a889310c2))))) (q (q (q (q (w 0xa24404881502c2 0x81c37d42158fb2 0x1606418881489eb 0x20242c08cf50fd5) (w 0xf1c2fc4581842a 0x339a3c0c5910cf6 0x202418d834d04ca 0x160410a809f0512)) (q (w 0x31544178832842b 0xbc414e80ef0f76 0x16061448349013e 0x19d6144864f0ce9) (w 0x209c60f81631065 0x1fac4408a490cea 0x205404f82890b02 0xfb41ce4163842a))) (q (q (w 0x2b0c5e9458187d2 0x334c30e8185104e 0x1fac15782b30ca6 0x164434b88b506c2) (w 0x26cc33e8481103e 0x160c18d890b10ca 0x8540b0834903a2 0xa2432b81630fb2)) (q (w 0x13d40d94215813e 0x13d63c086e88693 0xc6c3dd86970fd5 0x58c3ec82151066) (w 0x34b20b1c289102a 0x54c4858a1f164a 0x13041448657013e 0x171c0b18161098e)))) (q (q (q (w 0x27c14486570d3e 0x6b448584f4842b 0x6844c688270aa6 0xb3c1698373052e) (w 0x1fac06e8d3110ae 0x83c26184bf0596 0x5842c282190f52 0x20cc04f828902c6)) (q (w 0x1b2c358420f842a 0x20cc10788090c96 0x17bc2c18587042a 0x13dc3398161097a) (w 0x27e04f828902c6 0x5862df89ad10a5 0xeb20b1c65f10a5 0x18542ab420f87de))) (q (q (w 0x8662df8989042b 0xa2625384110a0d 0x382165c4a7082d 0x74c15640e1835e) (w 0x105e148834511c6 0x5e41af877711f5 0x13d61b08452897f 0x21ca2c1c2290bfd)) (q (w 0xe2c2b7458586be 0x19d60b888788b0f 0x1e0602e80db01ed 0x1ea61f883e90bf9) (w 0x1eee06780cd0e95 0x33123ecc14f1001 0x8c0ee47eb89ca 0x20561f6845c9013))))))) (q (q (q (q (q (q (w 0x2cca40fc6bf1455 0x94c0e648278902 0x312419e8149009e 0xcb44e0482f82b2) (w 0x121431048318d86 0x20be272882e9067 0x12aa428c3ef10ed 0x116467e8be10e7e)) (q (w 0x113c22883cb08ba 0xeac25548738872 0x23ee21c8ce28757 0x1ada4b5c4e517e5) (w 0x1a7a4c4c33d0d82 0x128459149ad8c2a 0x2bde14685069383 0x191419684b71449))) (q (q (w 0x16662cc867c944b 0x7640ee823f036d 0x1cdc1f68702836f 0xf2c5f084ab10e6) (w 0x21ce21c844f08a2 0x130c07a8cfd15bd 0x130e21c844f09f6 0x33f436e805d01ed)) (q (w 0x322e39b84aa80bb 0x18840c382030535 0x1bec37a8485036e 0x1c9c03783750ff6) (w 0x37467e86d10db2 0xf2c22c80db01ae 0x1a5432a869c8407 0x2c463618b1099cf)))) (q (q (q (w 0x3124412881b106e 0x2ab43f84cf3853a 0x2ab667987e70fda 0x8fc37e82670e0d) (w 0x8c0ec81b703ba 0x37456c82030042 0xd841014cf381b6 0x196c3cf4d0386f2)) (q (w 0x128438186e90ea2 0x20e414e8c488f3f 0x196c33e4d078fde 0x113c68184509a2f) (w 0x210421c84590552 0xde41014d0391f6 0xfa41d6420388b2 0x34a622b8cfd15ca))) (q (q (w 0x9bc55684cb0e05 0x13ec33984ab0e6e 0x1c0c3cf8c8a9a5b 0x1b5c05b82fc8f3f) (w 0x19f42ce87510dd6 0x1554683861d0c2a 0x99c3cf83f10996 0x34c696834304de)) (q (w 0x8fc0d084fb08ae 0x8c0ee81d901ba 0xf2c6948abd0042 0x113c47d845117c2) (w 0x341a3cfcd030872 0x16741038d17155a 0x132c1a1826f04ce 0x6dc37d872d0e0a))))) (q (q (q (q (w 0x13ec06e80d30f3e 0x76411f81a1157a 0x34a4010802303ba 0x2f843c0844f0796) (w 0x10e422888fb1a06 0x327c0ed472d92fe 0x1c9c419478183b2 0x1cfc14d83790956)) (q (w 0x3741e58cfd0db2 0x10e41b080db01ae 0x23ec56c883f0552 0x10e422c844f08a2) (w 0x2fdc3a3429b9082 0x7140808bcb1282 0x139441781450392 0xa6c3e5833d1892))) (q (q (w 0x1f04323878b02b2 0x1ee414e80d311f6 0x1cb43df884101ba 0xe5c07d8153013e) (w 0xa6e21c845108b2 0x10ac08281011771 0x20bc3b881450392 0x32f4035833d1892)) (q (w 0x132c23d83a30f96 0x33f41d683e507d2 0x113c22883cb08aa 0x5645f084bd0872) (w 0xa7414d845701a6 0x27c39680dd0f72 0x115e21c845106c2 0x1e7e22e839701ed)))) (q (q (q (w 0x130c27d802101f5 0x130e21c8451089e 0x1e7c26184570f7d 0x1cb421c84510536) (w 0x10e43cf84508537 0x13ee132834a88af 0xd12396c6790565 0x188414982ab164e)) (q (w 0x17439f84ab090a 0xde40db86d90e56 0x35c1cb86d10df6 0x3741e5845901b6) (w 0x2104228844f0406 0x12843fd405d8872 0x116447d837500ba 0x10e422784510796))) (q (q (w 0x1f4c3f587de80bb 0x1a8a101c7cd0fba 0xacc1018cf30aa6 0x210406e84590686) (w 0xaae21c8451089e 0x1f4c3b9896b0fb5 0xd0c41f82b30fbe 0x534155814f04de)) (q (w 0x8c55e81d903ba 0x126c02e83690042 0xa6c21c844f08a2 0xaae1b0845080bb) (w 0xf2c5f08d2908ad 0x17421c844f08a2 0x1cae0ac8c8280bb 0x17602e84390555)))))) (q (q (q (q (q (w 0xe5c39fc15301f5 0x10e422c84510f3f 0x2ab60a980f891f7 0x23ea5dcc1530a0d) (w 0xaca02ec05d0986 0x83a5fbc31902fa 0x83e35086a3090a 0x21d43e4828f11f9)) (q (w 0x33f41074c8b8fd6 0x231c158420f8796 0x1f2c1078023197b 0x113c22882f71916) (w 0x34c21c84590f6e 0xa6c42080dd0f72 0x83e02e87bf00ba 0x8c159831b0955))) (q (q (w 0xeb43818cfd0e6e 0x1ee464587cb0996 0xbdc22b80d301ba 0x10e422784510796) (w 0x1edc1078be10f7e 0x1162107c29b00ba 0x114410784c30f3e 0xc742cc420f8872)) (q (w 0x178419f89628537 0x1b0464145998c92 0x114439d844e8f3f 0x322e18a8d1692c7) (w 0xdd61b0837519b1 0x1c1a66cc5a10bf1 0x844044c5d98ba 0x27ce04f89f29013)))) (q (q (q (w 0x1a82679c1c90ad5 0x1afc45c4cfd8caa 0x34a633287e51a07 0x25aa696ca9d0749) (w 0x1bec0db496b82ba 0x5cc18c82b29a5f 0x19741f787149a73 0x1a8a6a3c6a10d46)) (q (w 0x23402c4d518b8e 0x174c2978c689aab 0x19341774d578ae2 0x9a413187069abb) (w 0x9a61e785a084c7 0xeaa6afc4b71021 0xbec33143ab874e 0x5dc43c4663890a))) (q (q (w 0x358e30c867a9ac3 0x16c432688a51455 0x2eb434687ad0fda 0x359604f86430cca) (w 0x359e35f86bd102d 0x13c0e64d659aca 0xc444cd8a149ad3 0x168c62686c3142b)) (q (w 0x266e188899a9ad7 0x28562d18a151115 0xdee1ac837b06e9 0x35b60a484050d75) (w 0x1c526b7c73b08a1 0x1ece3d484810f66 0x35c60b6816b05cd 0x3432691c5d31a45))))) (q (q (q (q (w 0x3436324852f0ba6 0x28f26b9c1a90ab5 0x151234dc69b0b7e 0x1b0c3f64a3d8c6a) (w 0x178461d4d758fca 0x15c42a24d778c92 0x37e06f8a469af3 0x1f7c3eb8d0d0fb5)) (q (w 0x14bc6bc4a478faa 0x11dc3ed86431af3 0x86a6bdc7d50fae 0x27c3b7421b813e) (w 0xc9e04f83268edf 0x234a4a0c09f1281 0x27c42d48d3813e 0x241604f890490b7))) (q (q (w 0x2262437c09f10dd 0x27c4524899813e 0x235604f88d4914b 0x27ba50bc09f142d) (w 0x27c3fb49ef813e 0x3e04f800e8fef 0x6200ac09f0029 0x27c5984019813e)) (q (w 0x2ad604f8ab49663 0x2d2a5a1c09f1685 0x27c63a4b4b813e 0x31de04f8c7698eb) (w 0x2cd25d3c09f174d 0x27c6614b35813e 0x33b604f8cec9987 0xe7204fc09f1259)))) (q (q (q (w 0x89c0c3492d878e 0x1eb468687a49afb 0x35fe0b587a10f6a 0x1726c0c00f0ed9) (w 0x1204649405d83a2 0x3c00c87669b07 0x361e00c874c9b0b 0x3c00c80150ed1)) (q (w 0x362e19e8c649b13 0x31fa6c6c57518d9 0xfa45394c7f8522 0x162c6a78c931b1f) (w 0x360600a8d809b23 0x169c2a34d938032 0x15226cac577031a 0x15dc0c68d978b4e))) (q (q (w 0x3c00c87469b33 0x2fb619f8bec9b37 0x30226cec33f0435 0x188c3218c3b0c06) (w 0x148c33286910d26 0x221e31188869813 0x83a6cfc07d0071 0x15cc6124da185e2)) (q (w 0x3c00a8d86984b 0xc4c18c87089b0f 0x1d344a0883c9b47 0xb9c07580e50372) (w 0x193419e88751ae2 0x5a41614da5853a 0xcfc5f74da782da 0x36a60ac852297df)))))))))) (q (q (q (w 0x3286324833f1941 0x227c34984b119ad 0x22942ec83270b56 0xcec6b3879d102e) (w 0xec40de82e69acf 0x6240c885b7114a 0x2c3c674869516ae 0xa7419688f111ea)) (q (w 0x369432286650c9a 0x1d9c0448d848b6f 0x86c19f89d091e3 0x23c400980150116) (w 0x4b40818101020a 0x9cc3d448f1824e 0x1b0404987ed0eea 0x12f419f8bef0292))) (q (q (w 0x79c046838c93a3 0x15344ea857303ea 0x191c0c885490eea 0x1ea43f3858904e6) (w 0x1e7c3f68d910bf2 0x23c406680cf0ece 0x5644e887931282 0xfa41f284bd0fca)) (q (w 0x11441ab8be307e2 0x324c1f68c6701a6 0x120424d843908aa 0x79e43084a9041e) (w 0x1c6c3cb08a1 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(46,712745),(50,55528558764037),(59,11275468937),(60,131953274978448),(64,62871706577752443080212613),(79,1040433780048076967),(91,155037179535383),(95,2213848004917117108228),(111,5838921747),(112,56630687752199),(132,1126021967399051411),(149,1004423675800354956),(151,1153060606586691772),(168,6510329873),(175,8781695141208258961583),(176,69826572509254),(177,69826572509243),(178,9335097462319832539309),(179,1148557009375518910),(192,10773132750418941878276),(193,10773348927599370633253),(194,10773348923201055662084),(195,10773348927599370608644),(206,604186074354943536044875022504),(207,604183654732200676539210301577),(216,17531416839961858464342022),(217,10847144907794660253702),(218,10847144912192706764806),(219,88859811120683203371794438),(229,819750800968704134),(230,1035923583082487942),(231,1035927981531652230),(239,279808000370424894123485380652),(243,631404432838625282787828818007),(244,8389402677),(248,7583793197),(254,31131795439656287464644612),(257,6641395388264651079732),(259,216057927548972),(263,1376343),(266,67627347927078),(268,572019281996005414),(269,102266259734690),(281,4949472500775113761823840770670740),(289,30239925592079),(299,68010157747887788702957702),(305,1783487578738401321),(308,13429788191944442880044),(322,161082346160172),(324,68725986926624),(325,1071984270166769830),(326,6778658893),(333,68727664844845),(341,671749),(349,9335178535351878426641),(350,846777897163456660),(355,101167217877125),(357,563003284902903825),(367,201764276387884),(369,1040449722765156487),(370,855785096552431766),(374,9076653869361651949718),(380,33539064520742),(384,1135011022027194523),(389,9076897086833086128283),(390,563017031214342189),(395,68726724976693),(400,4575067281746565644332),(403,139100905914530),(408,631423777755100320911433457798),(410,1148553160883421371),(420,30829748429675369062522886),(423,887298196832829572),(424,896305396087570564),(425,950348591616016516),(426,124804368744580),(429,454917444944371744),(435,5503557637),(438,15302492357),(439,13691822212),(440,15302434948),(442,27204041017110590866472966),(445,405371799984447506),(447,69827377856572),(448,8389492827),(454,6241796173),(455,117661570228358),(456,126457663250566),(457,126458200121478),(460,454906448418226180),(469,1567320846489067599),(470,224306412503116),(472,923326993851793540),(474,68727060881509),(475,932334193106534532),(477,8707894651363544965284),(478,986377388634980484),(479,572019281593294880),(480,119860593524899),(510,14966907031),(519,1837530776884428881),(523,32989040255017),(527,59928753053766),(537,3505232696561084252204),(544,6912925715),(548,119861130453138),(555,712726),(557,1318960),(564,126457663250599),(566,119861130453143),(568,999917878962077846),(571,8744567407048492089396),(585,628941247698974383220416757902),(607,6778429481),(609,6510338135),(617,4649007398023202455628),(634,753669),(637,7583686688),(646,55531914207237),(653,572025879736983633),(662,213861857525859),(664,75566940623003356736667826),(676,1062977070777794724),(679,53331683287072),(692,68726255394893),(694,8389271629),(704,6375989316),(705,508950742452011053),(706,6778675236),(707,74357719596934553157288071),(716,1153061709319823535),(731,77077138396587990988431484),(732,1135039063399170220),(733,1135037413527748780),(744,13503521126143398363185),(755,1144046262788341934),(756,1080995317645164718),(757,1144046262788145326),(758,1144045712428294318),(771,999917878962077713),(817,15053110685878018875453),(824,1144052860663316666),(826,11073413173),(841,1153060608667254972),(843,4026982453),(845,1000293939306824141793743487026),(859,1153061708313116862),(860,138553766936645),(870,213856219611140),(871,1148555905367113890),(872,216055242866692),(873,218254266122244),(874,6174449700),(875,213858904293420),(876,222652312633348),(877,3318039),(878,224851335888900),(879,7748447747163028619411),(881,3318029),(883,3173083187703512612868),(884,3320765255823988736044),(885,3186971),(888,3219749),(889,3252517),(891,3350821),(892,3186983),(894,3252519),(896,3350823),(897,213861052039244),(898,216060075294796),(899,217707194990636),(900,222105241501740),(901,224854020571180),(905,3350833),(906,4575224926977527496780),(907,218256749289476),(908,1548336),(910,3252551),(911,3285319),(912,3318087),(914,222657145061452),(915,224307217989731),(916,217709342736460),(917,1153045214564942038),(918,563009883046584356),(919,3318097),(922,3318109),(925,4575224926977527496773),(926,3318111),(927,794632),(930,15906414724),(931,756685010740740136),(933,1026900988382969956),(934,1134987379439861884),(935,1143994578694602878),(937,1080944183911415920),(939,2990429),(942,201766424133708),(944,963850593599782998),(947,819735405523927094),(948,1035908187637710950),(949,1008886589873487968),(950,810728206269186100),(951,8523251547150365327510),(955,6644211748),(960,88255274414892394825711620),(964,631423777755100336306609701014),(966,1153060607592603709),(968,131406002446470),(970,59380406329385),(971,454900949786730537),(972,9261373532570816012438),(975,77077913344508114606145696),(977,9039706321523815121043),(979,72544293960510362747142292),(980,62128782958640),(981,14831984737),(983,9445746396616225054880),(985,4575301489820795904048),(989,1026920230843105380),(994,9076653868811761819798),(999,2213848004917117394950),(1004,925713),(1008,8560329705973257527462),(1013,140204712927415),(1017,1040457421293019305),(1018,77380144857964065217847501),(1019,77075810226508334890238102),(1020,1035926876180766772),(1021,3468393257657849970692),(1022,8855473082259450224692),(1023,139653278580805),(1024,7583563793),(1028,37936372719621),(1034,427889798859579414),(1039,9408979023552627589310),(1043,6376087620),(1047,77077507516117049700319382),(1048,9335178535360469409973),(1049,441403896880578610),(1053,999917878962077879),(1054,846777897163497605),(1055,8523849822),(1056,6308945942),(1057,779213455983067284),(1058,8255144004),(1059,68726725247044),(1060,8523595859),(1061,4564057206446336809721012212007047),(1062,9408812373322977894598),(1063,1071984270166614182),(1064,572025878461669447),(1065,69827176570983),(1066,1153061708313116883),(1067,8254840854),(1068,69825297047574),(1069,1013422079700615318),(1070,6308945975),(1071,3691421718),(1072,753751),(1073,9408839395470833500310),(1074,69827377725500),(1075,846776246486589580),(1076,60480052568134),(1077,192970331111500),(1078,9408979022454189686972),(1079,77380661380308377741394082),(1080,1148519072331514006),(1081,558499136728129540),(1082,1148519072331612310),(1083,69827377872990),(1084,3691421732),(1085,1126004373065261239),(1086,8523849838),(1087,9445881522748867313852),(1088,8389533741),(1089,6510051376),(1090,9408979022453115945148),(1091,1112492474403037332),(1092,30240126607365),(1093,9445872508951536042172),(1094,13691822245),(1095,1098981675520925843),(1096,9408695262688423854230),(1097,712772),(1098,55529901023268),(1099,1153060609606779061),(1100,105015844151461),(1101,1153060607593439420),(1102,9445872508950931939516),(1103,1153060609002676412),(1104,8781695141206178586793),(1105,1139511873076895892),(1106,1148522920622260386),(1107,56631627382820),(1108,77380587593332632860598448),(1109,8523595867),(1110,77380587593335931865440464),(1111,950360688727212182),(1112,9335052421375286984858),(1113,9076626847212990808115),(1114,4563894325),(1115,69826572509278),(1116,1153060609606820021),(1117,1153060608667254963),(1118,7932928714643804045462),(1119,968375085894385718),(1120,62126433763345),(1121,74357940935341591244529842),(1122,33854018585810625662386222),(1123,8523595827),(1124,69825297047590),(1125,6778568745),(1126,9445881522749001547998),(1127,373841655125557252),(1128,31131979875570177766735876),(1129,623995533130310267332200071364),(1130,1139514621721690274),(1131,631423777755100322561707524246),(1132,68726255132717),(1133,103912238432364),(1134,572010484829143110),(1135,16980336855),(1136,9335097462319832735908),(1137,3691421734),(1138,76774980719648480066453646),(1139,59380406575172),(1140,59380406648900),(1141,75566866777478066511241399),(1142,74357940935341591244529847),(1143,9003074085041039228997),(1145,522466313918402277334697787524),(1146,1139511873076895877),(1147,69827377856604),(1148,76473634987712128990462130),(1149,6510329943),(1150,8389042226),(1151,62128917282848),(1152,633898146676441616215547707565),(1153,9445818464106941382829),(1154,633901471333153050184327495884),(1155,5152356035465265054677792481231003),(1156,68723033899040),(1157,68727664943149),(1158,4686036011753440510001),(1159,31131979925114721805680644),(1160,6778749010),(1161,114905475416096),(1162,130300517498972),(1163,999903583431557270),(1164,4698177577),(1165,125356405727284),(1166,8389361717),(1167,8892402627796626964589),(1168,1237024),(1169,125356539945014),(1170,563017029805252677),(1171,1450016),(1172,15302434981),(1173,9002857885867559002276),(1174,51132458647620),(1175,62128917102633),(1176,1031425482020004013),(1177,68725651243061),(1178,810740300292784168),(1179,62128917102660),(1180,60480052191270),(1181,8389492828),(1182,67627213692996),(1183,1318920),(1184,103915996954786),(1185,68725651431484),(1186,68725651308604),(1187,6778650694),(1188,1126021967399051474),(1189,140202498285778),(1190,311995046039244553918423367756),(1191,4563836964),(1192,92370050818182),(1193,9002839869819446468756),(1194,8707709976289488437393),(1195,11275468809),(1196,9335097462319832473764),(1197,1613906),(1198,53331817504836),(1199,30238717313031),(1200,1007684),(1201,558499136392544334),(1202,30240126844950),(1203,4169464113549619372064),(1204,563017031214735452),(1205,1148550411231920273),(1206,55528894308390),(1207,7674638263316085088398),(1208,72845455256526777146785932),(1209,9371909852130196578344),(1210,113260906021007),(1211,594278926303732231058777817224),(1212,999887088206897294),(1213,32988100558865),(1214,9003056068993060806820),(1215,335894),(1216,9445818464106941358256),(1217,3221561382),(1218,495452589698629654),(1219,9408839390520346411162),(1220,9408924975959052632247),(1221,8117414164280642797713),(1222,631419243840446821342454792354),(1223,74357239914028594649227462),(1224,9076811514592278274246),(1225,972895730301067411),(1226,827428),(1227,9445881521099733999806),(1228,9003074083391569952837),(1229,12684927029),(1230,9076694401758298259591),(1231,1144046262788087982),(1232,8117414164280978440340),(1233,38387490413869084560539692),(1234,74357129229051205170684070),(1235,122603130593312),(1236,569516195697485668369336287366),(1237,138554573168781),(1238,8523726947),(1239,50583038468167),(1240,77380144799408473029337248),(1241,563017031214735420),(1242,9076870067985173766183),(1243,56629546901545),(1244,62126970511368),(1245,62126970707985),(1246,9408924972110828724393),(1247,121504558719036),(1248,8389353532),(1249,1126004373065261234),(1250,846777897163235461),(1251,105014636109975),(1252,9445872513900143747260),(1253,34156176249234388490338350),(1254,6912925751),(1255,9076843046387410083975),(1257,609139043659283615057878253734),(1258,1022420481855627428),(1259,1022418282630906004),(1260,8781690634858913120422),(1261,9408911461862038323366),(1262,9408852906269715513494),(1263,8892371100950437871782),(1264,73752924623199418436657316),(1265,43985028849681),(1266,62129655119889),(1267,8523224525002509566087),(1268,8191210148874247389329),(1269,8449437547608159715461),(1270,9076874545743393079471),(1271,633902378470018916152197423266),(1272,9076626847213997645974),(1273,626473526762809314453939830934),(1274,8523251547150365401238),(1275,9408852906269715611798),(1276,572019282331623472),(1277,9408965512753543889007),(1278,131951059410985),(1279,74357940935336641697374386),(1280,8191183131675536392342),(1281,72846082459336082153635976),(1282,8117414159882596286597),(1283,56631627399206),(1284,9335151509363249086587),(1285,4361173682034490242070852326752391),(1286,9076870068535266418886),(1287,633902378211998707192077582498),(1288,42540468488704677714836320578067284070),(1289,9261364533069014925476),(1290,77380587593330983257538613),(1291,77380661402821424854696098),(1292,9445872508951535780027),(1293,454896551270432809),(1294,1130530513351917695),(1295,7584096348),(1296,6493974569610130817105),(1297,9002857885867424759941),(1298,76472970819332340091977876),(1299,62128917086216),(1300,62128917159968),(1301,9445881522749001416894),(1302,91812442480676),(1303,335904),(1304,9334975842585475760268),(1305,8523620443),(1306,508967237811044429),(1307,463926292258414633),(1308,1148555356550946997),(1309,62126433837088),(1310,9261364533069216522436),(1311,14429888659),(1312,37480722248671019093557292),(1313,753755),(1314,3691249683),(1315,54407786769205916978675764),(1316,450579),(1317,6510305348),(1318,69825498669088),(1319,9445881522747390746814),(1320,1080994217999442092),(1321,9445872510600199241915),(1322,14966317178),(1323,463924642386993193),(1324,3221561380),(1325,11073355817),(1326,77380587633871627382005948),(1327,7674638256168252801157),(1328,8254840870),(1329,9076798002144061571095),(1330,56628540153892),(1331,6778650665),(1332,1144034165945630846),(1333,1810514),(1334,130299712094288),(1335,6494033124651959386247),(1336,1008928376751702166),(1337,508966137896763471),(1338,2751725590),(1339,563012082607079492),(1340,68725986951200),(1341,572025879736918076),(1342,62129789739056),(1343,794672),(1344,7584096297),(1345,441397847553171511),(1346,8389361723),(1347,9408965508355497582782),(1348,247724370938896392),(1349,508963389318750249),(1350,69827176046639),(1351,77380144848943668266000506),(1352,9002857884217284788372),(1353,7248584796),(1354,972895731106496695),(1355,37480832969667857997201452),(1356,37480832969669508069965873),(1357,69822679752751),(1358,33853465129440271045066768),(1359,307042983687456031321362907180),(1360,9408979023553701462238),(1361,1153061709319749815),(1362,9408979020803647135934),(1363,37782252628212985899728942),(1364,9298127387684947132540),(1365,549493036112388155),(1366,6509740040),(1367,1013422626436186257),(1368,68725651120160),(1369,8389435469),(1370,77078356138423477337497762),(1371,6510329948),(1372,56631425687559),(1373,56631627210784),(1374,2751725573),(1375,59380540940324),(1376,454914145133838340),(1377,56631426277455),(1378,2751774756),(1379,1153061709319692471),(1380,1135029716073300092),(1381,77380661380308928101482672),(1382,59380540940356),(1383,55531578957860),(1384,9076766462650871070886),(1385,968378385771675814),(1386,77380587498732848476881044),(1387,1548320),(1388,8523595835),(1389,59380406452275),(1390,454917444675936324),(1391,224306882388046),(1392,56631627014151),(1393,794665),(1394,5369282601),(1395,572024229395554336),(1396,30239321489415),(1397,563012082606833717),(1398,1004420926618452022),(1399,108312969494662),(1400,4612140933121606918180),(1401,6510116881),(1402,1026940575633997924),(1403,454916894853013536),(1404,77078319285472674971369662),(1405,972895727079120967),(1406,55529028624425),(1407,9408947493956987895931),(1408,69827176439887),(1409,8523726907),(1410,77380661434359820882550991),(1411,56631627259945),(1412,8892262985418631422092),(1413,71939609662749818444439694),(1414,1085494518219399313),(1416,1139543212245655733),(1417,33853944789827131569438764),(1418,15053047628335000698926),(1419,76473450268042321884119185),(1420,30830929201458765682499590),(1421,609133602644441523650890629287),(1422,5172633490890096238072543470485671),(1423,9445818460806795624557),(1424,68725987065888),(1425,68725651497020),(1426,8389091360),(1427,222105241526313),(1428,74357830281905344559374511),(1429,1148557009375109293),(1430,981902380337037398),(1431,9408947493957323702462),(1432,77078356138423475190014114),(1433,6174761028),(1434,76473561164703735578198178),(1435,55530034888709),(1436,14160724036),(1437,67103352950408152362049574),(1438,7674638256168252850309),(1439,77078319244940828349309135),(1440,53332488609824),(1441,633901773896662832675353378978),(1442,13221019656),(1443,633902378211985201893505482950),(1444,633902378211998707191070949538),(1445,633902378211998707192010547362),(1446,1824027674583752780),(1447,1783495277937418316),(1448,1148536114828992690),(1449,8389042224),(1450,56628540211241),(1451,1098981675520925859),(1452,9261364504478491115668),(1453,14462706768234515324934),(1454,9076798001593969074199),(1455,609136625549340423124380074134),(1456,1135007168165814326),(1457,563012082607030340),(1458,72845455265533976401526924),(1459,631425288986193351135894478960),(1460,42041825443638678169279933591151755396),(1461,609136625549358428175966994566),(1462,569517405619501529370367164550),(1463,633902378359595187678180262094),(1464,633902378470248625024578281678),(1465,8191327264457340936230),(1466,9002857884217955876997),(1467,69823657410009289765077124),(1468,1148536114828992693),(1469,335889),(1470,8892267488468502978700),(1471,1148557009375387823),(1472,6493974569610130817159),(1473,1144046262788169902),(1474,53331616104480),(1475,68726255534157),(1476,12027736550504988786756),(1477,463924644199129120),(1478,2147622917),(1479,56628540227631),(1480,463901001544548359),(1481,255033179546539802133392408580),(1482,200664764760108),(1483,13355319364),(1484,6778486837),(1485,6715430076285440786486),(1486,1148538315999994054),(1487,88255311515560969450618884),(1488,6778748933),(1489,68727664902197),(1490,131407076188294),(1491,77380661434355418943291554),(1492,76473782561672966145056988),(1493,7584186385),(1494,9445872513900143747292),(1495,827484),(1496,68727060865084),(1497,6778568712),(1498,1044961020786016365),(1499,8892375604549394137252),(1500,6510313552),(1501,130298906689604),(1502,62128917299232),(1503,62129319985231),(1504,9371702662907501707304),(1505,76473782561666368001245357),(1506,73753367372096930460377261),(1507,69827377766460),(1508,9003074085041173471396),(1509,815243901531111464),(1510,609136019573626447386241253544),(1511,572019281391935567),(1512,37480832969667857997201445),(1513,161084493905996),(1514,277313379838514095941117673481),(1515,663558833156491877500636430341),(1516,6778798116),(1517,7583858705),(1518,1031425481885761669),(1519,7248584772),(1520,778331),(1521,47834259308599),(1522,16040059005),(1523,110016271317446433922424869),(1524,794646),(1525,549493036112338997),(1526,1153061708514443439),(1527,9445881505701805949078),(1528,8302034753247350751377),(1529,77077913344508114605703313),(1530,76473450434700800018350225),(1531,6778429485),(1532,8301967182757513920662),(1533,9445881521099398504670),(1534,14647169684478779080710),(1535,9445881516150522241214),(1536,8523368657784919343254),(1537,1153061708313141438),(1538,1153061708514320574),(1539,77380587633871627650441309),(1540,5192928284427723297849235654049940),(1541,9076798002144061571207),(1542,999917878962151559),(1543,8389058613),(1544,9076838537839242788999),(1545,76473561187228334476247204),(1546,73753035317191154062360708),(1547,1153045214564942040),(1548,2147663889),(1549,74357129229057803783684231),(1550,1130525566757953671),(1551,69827377897575),(1552,77380144857966262831538351),(1553,56628540252201),(1554,9003051565391419875492),(1555,8302025743848535875744),(1556,1139534415481462938),(1557,9408852908469007302810),(1558,1013431976446263501),(1559,7584202769),(1560,1135039063399170237),(1561,9076798003793396162695),(1562,62129789599785),(1563,8892253978219376681096),(1564,55528894382085),(1565,9408979023553500029150),(1566,128108541542441),(1567,77380661380308926557970608),(1568,13355491369),(1569,9076798003793396162710),(1570,1108005919353659542),(1571,626473226745130336672335659056),(1572,1148518522240155798),(1573,9445746397716004733009),(1574,9335137994716412084412),(1575,7932955736241568268438),(1576,1148557009375502556),(1577,1148555359906676919),(1578,8523224525002509721750),(1579,1450044),(1580,9335178535360133562461),(1581,1153061709118447799),(1582,30829748465705265861550086),(1583,8302034741700733354119),(1584,8389353540),(1585,140754468692149),(1586,8523251547150365376678),(1587,5839044630),(1588,9408911461862038323398),(1589,609133602681357522099328303254),(1590,9408924972660920205478),(1591,88859848212345678522023942),(1592,68725986852924),(1593,55528894382121),(1594,5132068673496439903571176433557666),(1595,633901773896676362166604251298),(1596,8560068465856640852101),(1597,73752924623204367514050724),(1598,131957436235919),(1599,391858251249393671),(1600,14832672933),(1601,9445746397716005175456),(1602,463901001477644326),(1603,126457663250575),(1604,218256749289481),(1605,8389492795),(1606,77078356151936474907336882),(1607,9445872508950931742893),(1608,811100),(1609,4649011904371877331020),(1610,62129185767501),(1611,62129185644621),(1612,9076798003793328914582),(1613,9408839397120100843670),(1614,68727664689229),(1615,10773348927599706152964),(1616,1148555359436914863),(1617,110016824881920224040419396),(1618,4612194985113899474950),(1619,9335178535360133865660),(1620,9408852905719624155286),(1621,9445818456959444689056),(1622,62127776063527),(1623,307043285955912527111399260236),(1624,68727664771117),(1625,8389435445),(1626,999917878961578119),(1627,2140070035821533782020),(1628,8302034716959037333646),(1629,69826370789398),(1630,69825297031204),(1631,5369266217),(1632,4027015221),(1633,1013429776952729733),(1634,1148557008301703351),(1635,53332622811168),(1636,1080990362929848399),(1637,30829305680793252013326340),(1638,2140029502323630850052),(1639,56631425810439),(1640,609138438975003848568770707606),(1641,9076870067985376010409),(1642,30224768984008543076139012),(1643,1008926177124515936),(1644,901257829469624505229298466860),(1645,999917878961954963),(1646,1067474069577007252),(1647,8707908163811694452869),(1648,572024230469533775),(1649,827474),(1650,69824827506767),(1651,626471413061253009550160543838),(1652,9002857885317668872356),(1653,8560329705974398263431),(1654,631424986976139917556459077794),(1655,3320765251973013356548),(1656,351322556940206084),(1657,74357498236005667501957255),(1658,5838921781),(1659,1153060608667295932),(1660,1112492474403037348),(1661,8389402718),(1662,16845365342),(1663,8389435489),(1664,9076870067985174806567),(1665,1148557009979449525),(1666,1071983720276615337),(1667,76169005104756330836492342),(1668,8389435483),(1669,13356277840),(1670,1148550411634647206),(1671,454892702644117512),(1672,9076870068535266394247),(1673,1450081),(1674,50582769934342),(1675,68726724984891),(1676,609138438938087858917432672390),(1677,3959873574),(1678,463901001410486280),(1679,572024229798355023),(1680,309519165997544756920166334510),(1681,9445881521099398504638),(1682,143617668984422448746939432964),(1683,8389042208),(1684,9408978988365301678134),(1685,13691822229),(1686,277327586340361188502256353288),(1687,118478493701241618152095750),(1688,5839044663),(1689,13220937781),(1690,62129655382057),(1691,25993897608793307228454916),(1692,3557138473),(1693,122604069773350),(1694,7584096350),(1695,69825498636343),(1696,7583793193),(1697,7342619381939397869702),(1698,12684501033),(1699,38387969997692003781541959),(1700,117661570228375),(1701,56631426146372),(1702,55528357437448),(1703,68726725271643),(1704,69826572435503),(1705,9076653869361651949734),(1706,7305658333200229924999),(1707,1148550411634647238),(1708,811076),(1709,8389533797),(1710,9408695262138332397718),(1711,1139536064882180192),(1712,30240126869509),(1713,68726725247027),(1714,631425893043243271323900444726),(1715,631425893412187144059192475744),(1716,1035923583082487951),(1717,76473450452716847795568693),(1718,631424986976067851716553605270),(1719,4575224926977527529550),(1720,1107989974287311011),(1721,495452588557656105),(1722,9482765964655509372982),(1723,9408979015306290380975),(1724,9003096605238333579460),(1725,626456903884949910397247062068),(1726,10773389486384832880644),(1727,734156016010969188),(1728,8043708269822869651508),(1729,4649011904372078657612),(1730,8043708269823003770934),(1731,1135026966690889852),(1732,1035947774888738918),(1733,9408879910273146044582),(1734,9408924972108949561510),(1735,62129655504975),(1737,981897982156111924),(1738,9003096601389706879145),(1739,8892375604548789969060),(1740,1085493417432424617),(1741,8043708269822064246824),(1742,1148522920823586978),(1743,7231862348606625349765),(1744,101717107974231),(1745,222105442885678),(1747,1098979476296196244),(1748,1153045214564942032)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749052,get4 s2749052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e4e69883ed1add 0x120421c81e70fde 0x23c669481e790c2 0x218424084390f25) (w 0x79c47886730986 0x64461241e78986 0xfb463347938c8e 0x120443a80d31926)) (q (w 0xa746d088610952 0x16da478c1e70986 0x126c478820f1b42 0x324a0f3c1e710c2) (w 0x16de24084a50952 0x23c669883ed10c2 0x320c26181590fa5 0x1f7426187d30d7e))) (q (q (w 0x126c25e845511e2 0x2a24e8c1e710c2 0xc9c6044b0f8126 0x360c4304d918d7e) (w 0x1cc6618a5e9b07 0x404082808d0eda 0xcf43b981450292 0x117412f827301a6)) (q (w 0x1f6c6c183ed0f52 0x10e422a81590f3e 0x1743db849b097a 0x130c3e989d10f9a) (w 0x80c0f388610952 0x79e0f389d10986 0x31242aa81bf1025 0xc6c157828f0c3a)))) (q (q (q (w 0xfb41f8845d01a6 0x10e447887e50b6e 0x129402e87bf03ce 0x9fc10d45b790c2) (w 0x37c369479f84f2 0xa4415884510046 0x115a06fc43918fe 0xd0c3d949d181ba)) (q (w 0x204407d82b31aca 0x21cc1b480210046 0x114440c849b097a 0x218426189d10872) (w 0x86a2dbc5b703ce 0x4b409380830206 0xe346494c7f864e 0x37c39c4d658902))) (q (q (w 0x37e21c8d650756 0x14dc11386ef0309 0x1864011867d0d9a 0x35c45a82af0566) (w 0x319c6b2c05d01b6 0x120464983ed0636 0x12a42db84f703ce 0x6d41234c6790c2)) (q (w 0xd0c18c86f90dae 0xfc439b82930aaa 0x1ddc15983ed07e6 0x1c5425580fb0562) (w 0xf2c01080230002 0x10e4633845110e6 0x79c430848100ba 0x37a0dac5b709ee))))) (q (q (q (q (w 0x16dc27b886118ce 0x33a206fc1e7036a 0x86a0dac6470322 0x24c40f3c3390666) (w 0x21a40d0882505ca 0x34c62a882d0ab6 0x1ed41f683f108ba 0x14ac63743f3853a)) (q (w 0x36841f98c9288bb 0x1f2c24084390fbe 0x218425284a900ba 0x20b22dbc0df0fe2) (w 0x359440a46f98fe6 0x12a425284391b06 0x23c42db831b10c2 0x10e41f98d6e8b6f))) (q (q (w 0x1743e588610902 0x1fc46d080df0b6e 0x20da1f9c0df0986 0xacc6b583430f66) (w 0x84011882501f6 0x20e424d887306d2 0x2184261881b0b6e 0x10e4228835701be)) (q (w 0x274406f83f30fbe 0x1ac21b4c8fb01bf 0xdec22843f387fe 0x16de14e88748987) (w 0x116442080d70985 0x1fba261c4a10872 0x130c2db87379a52 0x37c430884101a6)))) (q (q (q (w 0x6fc3fc44c386d2 0x2104069845910e2 0x37c21c84c30f9a 0xdd422844c3841e) (w 0xdd643084a90942 0x35c21c8459008a 0x368439b85b79082 0x35c1ba82028e6f)) (q (w 0x210422c80450e6e 0xda406f84390986 0x1db21bac0df10ba 0x1b0441a44c3854a) (w 0xc6c6b247378d7e 0x204c3f988108ff3 0xdcc1bc835f102b 0x21743f2845108b2))) (q (q (w 0x1743df80df0872 0xcbc34a436986d2 0x1caa439c6430b62 0x1fbc27286bf08aa) (w 0x10e4227849b0ff2 0x1fcc415472b9082 0x11441b983790d72 0x1fe410787eb0872)) (q (w 0x1cac420843908b2 0x217406f837506d2 0x10ac6c3436981be 0x546cd4375884a) (w 0x1fe600a8d848e57 0x23c6011831919a9 0xdcc1bc86f90ffd 0x21743f8845908a2)))))) (q (q (q (q (q (w 0x1743e580df0872 0xa7462a405d86d2 0xda61b083a081bf 0x182a37cc30f0435) (w 0x1f6c3ea84770aee 0x23ee1b08cee88ef 0xd3262ac3c70e29 0x33561128c67843e)) (q (w 0x10e4677c8fb08a1 0x35c02e84cb0992 0xb1206dc45701b6 0x1b1429144579282) (w 0x132e2e3869e8993 0x19443f9899f19a5 0x1a7c2e8834499a7 0x35ae21185229acb))) (q (q (w 0x245c10d4d6f8d86 0x2a341a24d8383ce 0x366e2e385fa9b0b 0x28f22dbc0db0b6d) (w 0x2eb42bb85a30c86 0xf2c6a3805c947b 0x13dc06d843908b2 0x1a8a2dbc8930b6e)) (q (w 0x12743fd4d479346 0x33941b98379102a 0xd841af843908b2 0x36c44985b70796) (w 0x12741bd405d80ba 0x35c22c85b70fca 0x10e4449805d1082 0x176107886101b6)))) (q (q (q (w 0xabc06bc2250309 0x274402e40db8562 0x83e4cf856680bb 0x51a1bdc4bd13f5) (w 0x21c091445998fa 0x1fee0c689588b6f 0x28e240ac5d70acd 0xb02430c21b0d9e)) (q (w 0xa8406681010f46 0x1b0c21785268f47 0x28e62718d6e93a3 0x29ba262c4c51081) (w 0x1b0c5d6484180e2 0x168c2bb854694df 0x36862d8821a99cb 0xdba6d2c24b0291))) (q (q (w 0x1d142a34dab87b2 0x2b6c1674dad8a96 0x151c01a874495b7 0x9f442047458a96) (w 0x170c0d685569083 0x34862c88d209b5f 0x36c625784b50031 0x36ce2ff83eb0bf5)) (q (w 0x1aea6dac3290589 0xdbc4694db78bca 0x36ee12c83269b73 0x305a60cc14f1831) (w 0x2d2450b4dbd896e 0x36fe2048b969693 0x37062ef86491875 0x36062578db11b01))))) (q (q (q (q (w 0x1ac3b94dc3896a 0x5340ae80f91b8b 0x12b42598d929b8f 0x366e1328d9a9b93) (w 0x3da6e5c05f01ed 0x16f41454dcd80b6 0x37461ab8bb49b9f 0x1aea6e9c5df071d)) (q (w 0x16e26eac14918fa 0x152c2a383db19ba 0x8c45a4dd78e8a 0x188c317854a9bb3) (w 0x37764ce83509bb7 0x377e25484a10dd1 0x167229ac53508a1 0xcdc48b4b95972a))) (q (q (w 0x23060a788c0922f 0x334c6f0c33905dd 0x139460b4de3837e 0x373e1b98dce9bcb) (w 0x86a6f3c6350ff5 0x9dc10d4de98126 0x23c41584deb84fa 0x19446f148f1855e)) (q (w 0x37b6188812c9bc7 0x86a6f7c5b110fd 0xbbc31e82a3102a 0xe8a6f8c65103ce) (w 0x104c38a4df38836 0x12b425987f89beb 0x37e606e8be89bef 0xcfc46a8def142d)))) (q (q (q (w 0x16244774def9456 0x37f6029856a9bf7 0x159a609c6431825 0x83c2b54dff8bc2) (w 0x21e406b86969c03 0x86c04f8dfe9c07 0x16ac10d4dff8c92 0x33463288cd09c0b)) (q (w 0x1894703c10b0931 0x21ec10d4e098c52 0xcbc2ed8ba690f7 0x6846e74ba7864e) (w 0x367619b8d9c9b9f 0x86a705c4b71109 0x2ca631a86691652 0x2f22706c1e70291))) (q (q (w 0x9341434bc98ae2 0x1dba126c0b30156 0x1b646d1476f83ce 0x36863348da09c1f) (w 0x1a542d881e710f5 0x16bc25c868c90f7 0x1a446d086929c23 0x7146f04da1864e)) (q (w 0x384e1328da29bc3 0x57a70ac4b71b41 0xcbc0ce4e178bc2 0x17040ef468b8d16) (w 0xab60b982ac83bf 0x3782613cc270bd5 0x12542244de18ca2 0x23ac18784958192))))))) (q (q (q (q (q (q (w 0x1840ed430f8546 0x25c12d8d1880c3 0x139c64d4d198136 0x198e33b86629937) (w 0x2c1206fc2f101bd 0x13cc4c34b058d7e 0x22a636188a8930f 0x3392418c6451061)) (q (w 0x190c7084ce58c86 0x2ad62788ab49c23 0x33b254fc223153d 0x193c5af4ced8c9a) (w 0x269632989a496bf 0x35ea635c65318d5 0x25044304d7b8ce6 0x2e9e35e8ba690c3))) (q (q (w 0x38526d0c6431b41 0x94c68c4e158c86 0x31d63218c749a33 0x3642642c1ad1909) (w 0x12dc6044d91896e 0x21ee321887a9813 0x3866322832d111d 0x3022420c1571081)) (q (w 0xc9c43d4c098d7e 0x28ac6bb8c7690f7 0x2d0e19b8b429457 0x21ea6f7c4e51bdd) (w 0x19a47024e1b8412 0x387619386910d26 0x37de5828df718a1 0x53c70fc06b01f5)))) (q (q (q (w 0x18b431c82ee9c43 0x389611485fa9c47 0x27a60f389e91b05 0x19942cc8b4302cd) (w 0x297443f4b438d7a 0x2976082814490ff 0xc82713c1770561 0xd1c130826715b2)) (q (w 0x36da714c15314fe 0x1c1a6dbc4f3067e 0x10942914e2b852e 0x36966d288e49c5b) (w 0x38be13582650e15 0x1482718c3d106dd 0x672719c4ad09b2 0x38d62978bc90462))) (q (q (w 0x38de3cf89011bfd 0xd3412f89130c25 0x3ec1cb88dc9227 0x10e621c81531126) (w 0x191446a8a530435 0x1ed42e989da9127 0xd5246ec16b02de 0x276e00a8019001e)) (q (w 0x294e31e82a31bfd 0xaba71cc25919a5 0x34c42f4e3b8626 0x38fe14a82b09c7b) (w 0x2fdc159817f017d 0x390e212851e9c83 0x39160b6816b05d5 0x86a723cbbd0f8d))))) (q (q (q (q (w 0x9841a54e49838a 0xd1c709834a9c97 0x1944722876e9c27 0x4cc66180aa8edf) (w 0x39360928133820a 0x138c727c0950291 0x394e23d85269ca3 0x3956113821f0bfd)) (q (w 0xefa72bc24b0435 0x2a7c29d43bf82a6 0x18d40b78c768a77 0x38e671c8d04953f) (w 0x83e31a820f1439 0x4ce03e81590265 0x5fc61c83631129 0x1afc2728a2a86c7))) (q (q (w 0x384a44ac6650c92 0x1c46aa4a1d8db2 0x229415182ee9457 0xc441a18c469873) (w 0xc6463382b2988f 0x2fd60ad8bf498cf 0x34ba72cc153068d 0x16646d04d2f8da2)) (q (w 0x396e08480188b33 0x31fa5d3cba7113d 0x68c4714c7f82ae 0x15bc20280589cbb) (w 0x2340554e5f8712 0x2c563858b149cc3 0x2f224ccc5891331 0xa4450d4e638c86)))) (q (q (q (w 0x168c2b88e349ccb 0x399e26b8bfa9c6b 0x39a61b9809b080d 0x1dc2666c2971999) (w 0x27f452c4e6b815a 0x39be1e083529cdb 0x224a6e0c4e11b81 0x9143744893991e)) (q (w 0x39c613d821a991f 0x862739c6370d1d 0x2d5c3c742198352 0x39d600f818696af) (w 0x17ea723c1531c8d 0x14bc2be49fb93f6 0x16240b8854d0a92 0x278c2ff81dd06ae))) (q (q (w 0xb4a4f1c27100da 0xc444894e778342 0x1af4489c9c90936 0x15dc2d1866518a2) (w 0x29b653685449cf3 0x19942d1891318a1 0xf541e885449227 0x39f60ad85229cf7)) (q (w 0x374669a8dd1197d 0x2cda73fc0eb05dd 0x53c3c14e8180ce 0x38ee1498e3a9d07) (w 0x1b441ae80670741 0xfc42688c930e82 0x2f8c4c2845f087e 0x11041bc80dd01c2)))))) (q (q (q (q (q (w 0x159c02b838e81c3 0x72473f435d8aca 0xbc43288d5286f3 0x1b5c386443f837e) (w 0xffc2f4444184ea 0x388c23c82550ac6 0x193435a86b70c6e 0x31ac25e86a288bf)) (q (w 0x17a62ea8a0c89a3 0x11e2386c62908dd 0x68c6924985886e 0x324e2c48ba297c7) (w 0x1672692c4e31c85 0xa0410d4d53879a 0x159402b81ca9c87 0x1afc5b84e7f8ace))) (q (q (w 0x305e2568c1696e3 0xe8a742cc0b0721 0x34da743c0f916ba 0xabc01e80670522) (w 0x1f5269bc0f501f6 0xbda744c91b17be 0xce417782e90372 0x3a3612c83409d17)) (q (w 0x3a3e0b6816f0c81 0x1f42748c05705dd 0x1743cd4e9380ba 0x3a5e1af8acc9d2b) (w 0x1a7a74cc0ef117d 0x16f44e94e9b842a 0x162447349d386e6 0x22d4188869308a2)))) (q (q (q (w 0x15bc0b58e4891cf 0x1745964e498a5e 0x3a7e31d856e9d3b 0xe42750c64b1875) (w 0x1c32751c3f5002a 0x1714351470d8c46 0x119c1c94ea5898e 0x177c1c28c688727)) (q (w 0x2ac454287069d4f 0x313c0f082e89d53 0x3aae32981e701de 0x207e32584dd103d) (w 0x3d407d803d1581 0x19943644ac19742 0x7ea756c6930d2a 0x3abe0c9854b0056))) (q (q (w 0xf345c98067144d 0x10642fc8caf0b2a 0x15c68645958982 0xc7c1564eb19aae) (w 0x195452a8472855b 0x1a0252ac62d0c6e 0x8446746818b12 0x3ec229844f007a)) (q (w 0x2a145534eb381ea 0x3a40654aa7928a 0x11ba75ac445054a 0x11ba75bc6330c7e) (w 0x1f8a75cc35106a6 0x10744f14ebb80ba 0x1c2c3ad85a093c7 0x105620a8a348b43))))) (q (q (q (q (w 0x28d632d86591a41 0x15224bdc14f12f5 0xabc0b886191926 0x1eda649c31b0566) (w 0x15aa75ec91b197e 0xf0275fc16b02de 0x88c0eb4ec1895e 0x2762761c175157e)) (q (w 0x398a4ecc16f02d6 0x12d47604e638b46 0x24b61e5892c9d83 0x3a82435c86b099d) (w 0x16bc2a64ea189ba 0x3b1e22183c09d8b 0x272633286bd1391 0x5a432185a30a99))) (q (q (w 0xc6c5e34ec982de 0x1a542d787a6978f 0x1e223d3c4b910da 0x5243258401080a) (w 0x6bc1be855a90db 0x3b3621e844e9d97 0xe42767c4bd08dd 0x250c2274ed187ea)) (q (w 0x5bc0b4897c9287 0x3b4e2a385b912fb 0x19e42a686430f61 0x3b560b781690b12) (w 0x129c33c8a730dd1 0x12040a98347164a 0x29ce53f826504d6 0x2e6c07a8c8901f5)))) (q (q (q (w 0x1e3c32282c519d2 0x5b439287291b46 0xc440b48013001a 0x3b544a3874a9737) (w 0xfb42c085f906ae 0x4c006801707e2 0x128c5cd4c898832 0x1e2c53987b11912)) (q (w 0x120453f826f04ca 0x10641a38bbd143e 0x3b1c5b44a7382a6 0x3400b856f070a) (w 0x2da60b7816b0026 0x5bc0b4820b1da5 0x1a6e34d8cae9737 0x16461ac8591108d))) (q (q (w 0x322630c8677055d 0xdbc1ee83d10165 0x26ac1ea80b29d8f 0x574763854d0b72) (w 0x3b1e17a81f503e6 0x5b4769c0ef1891 0x2ec43a54ed582d6 0x4c00b800d0c8e)) (q (w 0xb3c1328cb69daf 0x1d9c1b083451102 0x4c00b800d1daa 0x185c32b84510f6a) (w 0x3b6668b867d0c32 0x19c02f840d119d 0x32a41b983a1073a 0x3b6e21b8a730f3a)))))))) (q (q (q (q (q (q (q (w 0x3b6c76ec0d3059d 0x114430f8ed50ece 0x4c00b800d06ae 0x56471885229db7) (w 0x153476d86c509be 0x126c2548ed90b12 0x5bc0b485ef1286 0x343398a730f3a)) (q (w 0x3b5e76b8bb10f42 0x3b1e7638e210035 0x1ea43858749099d 0x195c41f84cb17c2) (w 0x11545398ed50f6a 0x1d1c137831d062a 0x2e6c5ab8ec719d2 0x5a410585ef0c8e))) (q (q (w 0xaa4539879d02de 0x4c00b800d0ce6 0x1d2a105ced70622 0x4c00680171ab6) (w 0x199c747420b8416 0x121439d4b9b8886 0xf043b483e510a6 0x1e843a285af0ae6)) (q (w 0x10dc228844f19c6 0x5bc0b486951d1e 0x4c00687b114e6 0x10ac0594485802e) (w 0x2da40fa81f3010a 0x1a7c3d285bd041e 0x8440b5865510a6 0x1e740ae87b50bde)))) (q (q (q (w 0x12dc5cd848514e6 0x1e743d88e0b0f6a 0xfa44b1420f94e6 0x22dc2fc86170912) (w 0x1da42c485bf10a6 0x83c316864f0d2a 0x12dc17a87d90036 0x1e743d88e0b0f6a)) (q (w 0x4c006801714e6 0x1e94230856e841f 0x17ec4fc851f0b7a 0x3a3c62385890812) (w 0x1e740b7816b0d2a 0x1c12230c14d14e6 0x133c57287410826 0x1a841b985c517c2))) (q (q (w 0x18dc32a84790d3e 0xd2c26f80ef08c2 0x194c3a3826f068a 0x382c3da820f19d2) (w 0xcb425b8b57058a 0x5b410587b10c8a 0xaa4539879d02d2 0x4c00b800d08aa)) (q (w 0x83e5c184c88417 0x118632b890d0689 0x2baa105c20b1d29 0x3b543b3448586be) (w 0x4c00680170d2e 0xd2c139801a8993 0x1ec4604814d02ba 0x34426483110636))))) (q (q (q (q (w 0x1d8426e820b0eda 0x4c00b800d00ba 0x22d2264ca730f3a 0xd5c1b783dd1bda) (w 0x1ed418d84608e77 0x34105876d0992 0x258a486c013002e 0x185c2448aeb9586)) (q (w 0x1da442988b70c2a 0xbbc17b8e3916af 0xb2432980ef117e 0x17bc3da816b02da) (w 0x29cc486820b0992 0x5c006805d0ec2 0x3b141e048bf8026 0x5640688e510e76))) (q (q (w 0x34c00d84b711be 0x1d9c1a0885f0fb2 0x5bc0b48643117e 0x29cc3ce82170422) (w 0x1db4264805d0ec2 0x3448687b10416 0x1c52105c013002e 0x10ec64b88490b02)) (q (w 0x1d2c1af8ce308a6 0x13243da8a730416 0x4c00b800d121a 0x84607789e88417) (w 0x16fc0d0856f0ed1 0x1d9c65d82d30b7a 0xd5423c80d301de 0x85e105835306a2)))) (q (q (q (w 0x137c10b864f16ad 0x342264c67309ee 0x19946bb8d911172 0x1d3c26e8b710d7e) (w 0x82c1db85ef0992 0x15cc3a344c9829a 0x3dc671806f15ea 0xd441de83550ad6)) (q (w 0x68410583b1076e 0x19c012473b8c3e 0x1b6403d818306c2 0x1b5c38486e10dde) (w 0xed40d781ad0352 0xa5c64e873b0ed2 0xb4c167861f0522 0x3bc3b388571492))) (q (q (w 0xd443258ca901a6 0x1da2012c20b06a6 0x1d3c10b8c1f0c9e 0x1d340a78881004a) (w 0x335a012c4df0992 0xedc1de802502a6 0xc9a012c20b0762 0x1ee45d86931bc2)) (q (w 0x28d437484a10cfd 0x248465442178b26 0x94105835306a2 0x2ef423e8ece8993) (w 0x94325835306a2 0xec41db84c919ae 0x11e2264c20b077a 0x82c1a98351134e)))))) (q (q (q (q (q (w 0x1cee1358e248dc3 0x22ee14e86451919 0x137c351896719ad 0xd6c2ca48bf897a) (w 0x1cf41f684cf0dd2 0x185424487090aaa 0x307c4298b030c32 0x193c3b485bf116e)) (q (w 0x3d406988bf08f2 0xd2c524826b04ca 0xec41db8351077a 0x9422a820b06a6) (w 0x16421adc4c90e9e 0x1b8466b44c98952 0xef4077847909be 0xd4c1d883b706a2))) (q (q (w 0x1d9c32980250416 0x1034435402586b6 0x12f443b435b8826 0x165632b89688b23) (w 0x1b8624084a910d5 0x268245fc0830245 0x8c666e854d0462 0x382486c22b13c1)) (q (w 0x9474e40e189ee 0xef41d883b712cf 0x135460549a18416 0x19b471b8c6889ab) (w 0x174c2ba86350cd6 0x624d3c6c117f6 0x14bc1c28641092e 0x28d635f8c1693c3)))) (q (q (q (w 0x29ce3d485c510ed 0x29a25abcd510e11 0x20e2534c4250856 0x16142264b69894a) (w 0x2e6e55d86e88b0b 0x2a22f4c3850bd1 0x75a1fdc0b307f6 0x9bc5a94c0984de)) (q (w 0x39c076874e982f 0xffc201847098d3 0x17c02180f88807 0x2dae6fe8b6a9aef) (w 0x263e3278385131d 0x364611482230699 0x1f824afc05f12bd 0x3140914ded8a5e))) (q (q (w 0xc0409640c5817a 0x10346fa4301824a 0x88410f82b29bfb 0xcc06083509c4b) (w 0x2b2e3608aca8183 0x122c1fb83d31b25 0x10ac2128d929c6f 0xd5c51e891a9c73)) (q (w 0x3b40738eb8947b 0x10a46c94b7796ee 0x3a43b64ec78846 0x36042904ecf81e2) (w 0x312a4d8c9b11956 0x10046434c4b8936 0x3b561be83a0990f 0x2afa76bcbbb0c15))))) (q (q (q (q (w 0x3b662c789f9043e 0x3b6e25a83d10a45 0x17e276fc29717c5 0x4146c94ee18832) (w 0x3b962168d929dc7 0x241a4b4c9690fa9 0x40c09149078616 0x17a632785e89dcf)) (q (w 0xe42774c5a51af1 0x11e25cecb9d1866 0x1b4a619c0ef0ca6 0x2ee2775c06700be) (w 0x1f4a776c49b0812 0x310a777ceed096e 0x12bc7634ef188fa 0x126c50f87d29de7))) (q (q (w 0x263c6c04ef58fb6 0xfd43038772931f 0x263c2218d931c72 0xf4c71b8ef50a1e) (w 0x1f4a303cef31d26 0x102424d898f9772 0x1ff443e46078c0e 0x116622c86ba9b03)) (q (w 0x144c28785151361 0x145671b8eed0fa6 0x30ba426c8551099 0x1dcc42687df0ffa) (w 0x364c71c8ea307f2 0xf4c71b8513095e 0x144e30385150fb6 0x144c21883b90975)))) (q (q (q (w 0x12ee777851507a6 0x102425d850f131d 0x29da25dce930936 0x2ae45c845138a56) (w 0x141425e89488a2b 0x1a5430086908c0f 0x2526073876c909b 0x20ea4c7c6170d3d)) (q (w 0xdcc2aa483b897a 0x26c621b861b08de 0x2dc253bc4431295 0x192c5504b7189ba) (w 0x1a4c7048e049543 0x227c6c984b11c3a 0x9645c8c78f064e 0x1af47498aa51542))) (q (q (w 0x17642768aa09c0b 0xaae15581869543 0x25726a3cad91a8d 0x15c42f4495d86b2) (w 0xe741f786a28bd3 0x17bc54b84c70816 0xfbc1ce4e098ce6 0x3876263840b0d3a)) (q (w 0x89c704828d1771 0x3e25dcc8e90b0a 0x3a2227fc04509fe 0x128c48d8a4b1c12) (w 0x8a411188829c6f 0x292c5dc8e371d12 0x1f5448d8e050fbe 0x8460ab82109107))))))) (q (q (q (q (q (q (w 0x131c5dcc40b0a01 0x364466a853e9c0b 0x1cc52f4cd582a6 0x14bc2b98cea94bf) (w 0x364670e88ce99d7 0x36bc20a8b030dd1 0x10562df852b1db2 0xbaa600c38b1801)) (q (w 0x36be32982a501d2 0x252271bc5770c19 0x89429f494981da 0xb4c14b8c8e8a7f) (w 0x20fc260887d059e 0x3a8e0268e60991f 0x390a776c0831611 0x390e03e8b3d16fa))) (q (q (w 0x3964777c2210695 0x51404a8ee29de7 0x10546574ee38292 0x1ff420c8c1f1d4a) (w 0x105651987d70fb6 0x2dba77ac08d015d 0x23645cd4ef78cd6 0x31dc12c88cc91b3)) (q (w 0x1eda5cdc6650d6a 0x3b460d4c779bd6 0x3be677587289837 0x1aea77dc3071cad) (w 0x3a6a231c46308ca 0x9642f54efd8b7e 0x14bc2b987fa9dff 0xc41ee836e8ff7)))) (q (q (q (w 0x1f542c58e888063 0x1aec31c82e687bb 0x8b472b4f018c9a 0x1864156422d85fe) (w 0x222407d42ad9216 0xa2c1fe82ee9113 0x19442ba81bf109e 0x15bc297857e9caf)) (q (w 0xdcc0ed81a10516 0x74465f83a10bea 0x16f46804f0380de 0x3c161378c3503b6) (w 0x1b7a783c05d1019 0x3c2614e82c105b6 0x57c785c25905dd 0x1f82786c651038a))) (q (q (w 0x1114008852f0f22 0xbfc16a82c08f23 0xad46d64f0f853a 0x191c297830f13ea) (w 0x31c22286370016 0x3c3c3c88566818f 0x14bc32880c3018e 0x3a41c740c78c8e)) (q (w 0x1f842b382ef07fe 0x31c32083090022 0x191c328852f053a 0x1e4615c8744861f) (w 0xc3c78480bd13ea 0x190418583030612 0xa742978651018e 0x33416240c78c8e))))) (q (q (q (q (w 0x86c0cb8547046e 0x191c14e852f038a 0x3bfa187c0c7002e 0xae435685470b4e) (w 0xbbc17586410436 0xa7405e80c31e1a 0xffc06380170c8e 0x14bc18785670fc2)) (q (w 0x8dc162430f8ca2 0x27d632381970a8e 0x27d410d80e51e19 0x14bc00b80c7061e) (w 0x11244ff40c7853a 0x169c1dc82c50436 0x66c2a3838f0e8a 0x1512187c6470012))) (q (q (w 0x168c594884d1b56 0xe2478685eb11aa 0x7243f0856700aa 0x594323829d0ca2) (w 0x1743b043898a5e 0xe260638389109b 0x5a41058e630f59 0x2ca602e880e93ff)) (q (w 0x27fc3d84dab90fa 0x178c1c787e093ff 0xb1446a81c502be 0xe24004819b0e8a) (w 0xe26323829d0a5e 0x20e440684391031 0x10e66d589ff0712 0xb142dc83250435)))) (q (q (q (w 0x151c3a2836b13ea 0xd440cd830f0a96 0x15940af816b0392 0xa7429786510ace) (w 0x1be2187c0c70c8e 0x1784452849511aa 0x5941c48c8d0cca 0xc3c323829d0a5e)) (q (w 0x151c0cd836e82cb 0x11241d985b911a6 0x14bc32886cf0c82 0x5940638647053a) (w 0x27d21c4c30f0ba6 0xa7429781970e8a 0x180c28e44958c8e 0xecc1b785450c02))) (q (q (w 0x1904224848f091a 0xbbc23d84390612 0x7243f08055133e 0x191c14e852f0ca2) (w 0x213418785bd018e 0x12541c4821b018e 0x123c246851c8df3 0x18043018641001e)) (q (w 0x11ec2dc83030baa 0x1d141b582c50872 0x1be40cd854b0a8e 0x14bc328821b0712) (w 0xc3c2de8647053a 0x1f820b2c49502ca 0x7142f18f0d1a92 0xc3c14e852f02ca)))))) (q (q (q (q (q (w 0x35fc43e89fe82cb 0xc3c2de81650416 0x2f120b2c5510a66 0x2b143a3430f8c8e) (w 0x1d4a1c4c1710336 0xe2c67944399342 0x17542dc448d8ca2 0xb142a3800f064a)) (q (w 0xd3c01a8aef06d6 0x152a247c6470a5e 0x86c461848f0712 0x3afc0d081c5092a) (w 0x19442b587f30aca 0x12340638647053a 0x16e21c4c52f02ca 0x19040e288150d0a))) (q (q (w 0x3c46184430436 0x151c3a2836b058a 0x12541a8819b0a96 0x31c323829d0ca2) (w 0xe241c2852f091a 0x25f460a40c782ca 0x14bc063800d02d2 0x82c3d640c78c8e)) (q (w 0x27840668eb482cb 0x5941c58351088a 0x194414e80c70ae2 0x229433843898c8e) (w 0xecc18485b30b5e 0x15340cb81e6891f 0x199c00c848f092b 0x3ad228ec64702ca)))) (q (q (q (w 0xecc1c446038572 0x1b3c0cb854c8713 0x64338848f0676 0x24641ab851d0712) (w 0x111462786410612 0x14bc328835101d2 0xdcc0b28647053a 0x1f1c1c2838b0ac2)) (q (w 0xe2606385710ae6 0x16cc3208443001d 0x2b4419d88a516ce 0x194448c83570a9a) (w 0x594323829d0a5e 0x66c1c2856106e6 0x31c2b985710f8e 0xdfc1888b748677))) (q (q (w 0x24641ab854d0b12 0x14bc41a833b106e 0x66c1b98647053a 0x31c2b985710f8e) (w 0x123e22188f88677 0x1476007836b1d89 0xe240cd833b091e 0x191c14e852f0ca2)) (q (w 0x66c28e433b870a 0x209c39443898c8e 0x24643e58eeb0d42 0xd5c1d0839d081a) (w 0x16bc32a8495016a 0x313c3208c8d0786 0x9407484450032 0x14bc328848f0712))))) (q (q (q (q (w 0x5942b98647053a 0x31c2b083730ae2 0x125619d83850716 0x36d228ec0cf0071) (w 0x41c33888a5032e 0x33436f8c4f0c82 0x14bc32880e9088a 0x15c40b28647053a)) (q (w 0x79c5684107818e 0x66c06782c50652 0xa74328810706a2 0x15842b881650c8e) (w 0x12541d9838b018e 0x66c1b5854c820f 0x30c42a646858c8e 0x27ac51180350dbf))) (q (q (w 0x19446d78ddd0336 0x594323829d0a5e 0x1be606385610ae2 0x5943a9c32903cd) (w 0x153401a82c515a2 0xa7429786510336 0x31c2b085710c8e 0x2784301854c8fc3)) (q (w 0x1f84012836f088a 0x191c14e852f0ca2 0x41c37c833b0716 0x24fc2914025892a) (w 0xcee57284090736 0x30c416280cd1a85 0xa7408380250a86 0x31c2b881650c8e)))) (q (q (q (w 0x19c2012c4950716 0xa744a988a51146 0x350a083c30902ca 0x11b43208107017a) (w 0x2674175838f0772 0x191c14e852f18ca 0x31c2b881650ac2 0x2aa083c0250ca2)) (q (w 0x1b2c018802b02b6 0x97435b854d00f2 0xcb44a086711862 0x66c06782c50606) (w 0xff40b2864706a2 0xfd420083b9075e 0x1b7a1fec055071e 0x100632382b5065a))) (q (q (w 0x125602e8a590f79 0x15cc02e87bd04de 0x100620082c48c07 0x2f41b7860302e2) (w 0x11b432083fd0016 0x1541c783af0772 0x191c14e852f05ae 0x15c42b0855d0ae6)) (q (w 0x41c0128651018e 0x191c066840087fb 0x441c783af06de 0x136465c44018016) (w 0x8e4056446d820a 0x2b940f38409045e 0x1743de8e210ef2 0x1341fe82ef06e6))))))))) (q (q (q (q (q (q (q (q (w 0x1004067835100a2 0x19442b08025020e 0x594297829d0ae6 0x1ef2083c0c70ae2) (w 0x15341ab805d1232 0x941b98647020e 0x41e29780c70ae6 0x191c08387530589)) (q (w 0xff4177857102ca 0xa7432880c70ac2 0x41c0b88602820f 0x202a083c025018e) (w 0x9408383fd80ba 0xb12012c0c70ae2 0x41e32381970656 0x86c72481c51e15))) (q (q (w 0x15c40b2829d0ca2 0x2632200c025018e 0x19441bc46038cda 0x191c0cb8c7a86f3) (w 0x1be64528efe8dbf 0x279c3a9c0cf0871 0x31c2b8829d01de 0x1fce07889e68fc3)) (q (w 0xa743f089eb0872 0x20da3f0c0c70ae2 0x15bc2de887d1892 0x9414e852f0ca2) (w 0x115a47cc0c70ae2 0x6840e281d902e2 0x115e0378165053a 0x115c56882d711f1)))) (q (q (q (w 0x202c323829d0ca2 0x15c42b987c700ba 0x126c1074457818e 0x724227856f1892) (w 0x33c6198439086e 0x54c40b84df1bc2 0x115c07780fb029a 0x14bc32887e100de)) (q (w 0x202c41a8025053a 0x15c42b987c700ba 0x137423e420f818e 0x33475a830b0ce2) (w 0x264c32084790922 0x202c10780e9088a 0xa74297865100ba 0x9406385710c8e))) (q (q (w 0x125c6548670841f 0x3ad4320847d0616 0x2502185c4451326 0xb142b782ef04b2) (w 0x12544c181710342 0x9bc14e86510616 0x15cc323852f01ca 0x94063857102ca)) (q (w 0x3c424a4457841e 0xb0c4f581710872 0x932248c647053a 0x53407787790652) (w 0xc44018802b1476 0x10e40cd82c50a9a 0x17ec204858906f2 0xb5c2b785bd186a))))) (q (q (q (q (w 0x14bc328849105b6 0x9bc02e8025053a 0x83c2b8864713c6 0x124622b80c70ae6) (w 0x397c2b786f905dd 0x75c21c805b0342 0x5c40cd819703ba 0x59414e852f0ca2)) (q (w 0x125601280c70ae2 0x1be619183290801 0x115c2488495058a 0x83c1378647053a) (w 0x1944074830a88af 0x94323829d0a5e 0x1acc26e86ca8617 0x313c2af81c90662))) (q (q (w 0x194420088a50cda 0x15c40b28573053a 0x2f942b74331818e 0x10e419881c90f96) (w 0x1be4162819b032e 0x191c14e852f0ca2 0xc2c3e480250ae2 0x31c02e85730f7a)) (q (w 0x17422b87bd01de 0x1a8a185c0c70ae6 0x32946838a4117c2 0x16f42fd8345044e) (w 0x68420684130ade 0x260c52c8f050086 0x1944164806f01ee 0x10dc4ad445784de)))) (q (q (q (w 0x1ab439586410dbe 0x1f2c64d83310bbe 0x15bc17785bd10fa 0x1743de8bcb0392) (w 0x194429984570f92 0x94323829d0a5e 0xc2c0638573041e 0x17407787bc841f)) (q (w 0x83c185c0d312fe 0x1d4a107c0c70ae6 0x1743de4331819a 0x31c2b9830a88af) (w 0x12dc613856e8617 0x10240d08de11892 0x54c4c18f051006 0x28bc137806f029a))) (q (q (w 0x194423d805d1016 0x1b7a248c457053a 0x100400c832b025e 0x11f4334850b09b6) (w 0x11144c9864108f2 0x941858491091e 0x83c06385710ae6 0x1944297829d0c8e)) (q (w 0x15bc77f82ee825f 0x123c1c484390392 0x15cc012830b0922 0x191c10780c70ae2) (w 0x4bc328852f053a 0x1a3c28886948803 0x12542d881e6892b 0x157c2f182ef11aa)))))) (q (q (q (q (q (w 0x11e431b8165053a 0x100426d84710ca2 0x15c4107830b0922 0x15cc012852f0c8e) (w 0x27f40ed455f818e 0x109405645e380de 0x38843b846f9812a 0x9c37c85e30ea7)) (q (w 0x16c41628287005a 0x235421c84950336 0x15bc0d081c50392 0x11e423886370abe) (w 0xc2c248816509b6 0x31c2b88573004a 0x14bc14e8647041e 0xb6200812f0ca2))) (q (q (w 0x10e40cd83310589 0x15bc0e281c911aa 0x1004016847d0806 0x94185849102ca) (w 0x83c06385710ae6 0x1944297829d0c8e 0x1abc177402d825e 0xe2421c81c90ade)) (q (w 0xc2c248848f09da 0x31c2b88573004a 0x14bc14e8647041e 0x4be016812f0ca2) (w 0x4bc2388d0308f9 0xc2c248802d0cca 0x15c42b98025041e 0xbba012c52f018e)))) (q (q (q (w 0x354a016c6410d5a 0x30e410d40c78eb6 0x15cc6128e17031a 0x9417b412f8ca2) (w 0x10e402a81c910e2 0x151c0c68dfe841f 0x4bc01683db0546 0x34142b9852f0ca2)) (q (w 0xb43158c48805b 0xe2c02a820f0892 0x10e400a81c902ca 0x366c6a786e8805b) (w 0x1204462412f907e 0x1a7c12085f307e2 0x2e8c1e783450d42 0x72618d88650cae))) (q (q (w 0x168c6bc8c811cc5 0x35941e7875c841f 0x120432b88650cfa 0x20fc1f886570cfe) (w 0xa844d0430b90fa 0xaf4323819b0582 0xd7c48c878a8543 0x27646bf857506e6)) (q (w 0x113a200c8dd0ba6 0x123c21b83c1180e 0x1eb40b7816d1d1e 0x4c02e87610416) (w 0x239a0b6c017001a 0xf061af84530936 0x1914321878f0f42 0x1d843258aa102da))))) (q (q (q (q (w 0x5c332805d0d7a 0x82c3d68013001a 0x1a6420087a482db 0xe92200c20b0f5a) (w 0x10f42528eeb0842 0x1ccc7108ce308a6 0x14ac6a587290e0a 0x11261af8ab31a12)) (q (w 0x6c24d842f1cf9 0x1e7426e8e2108a6 0x3400b8453094a 0x124610587ad0026) (w 0x24ec3c785890775 0x5be0b78169123a 0x13741ddc15d17e5 0x5bc24d84a50f3a))) (q (q (w 0x5c1ab8e210036 0x1e843d68013001a 0x5be10584010892 0x113455382411361) (w 0x12945c28a4b0512 0x1e7423e8a7f02a6 0x5bc24886c10d56 0x1ec410587ad0802)) (q (w 0x5be74a864b02da 0x2b2c5fd824b0d9d 0x1b3421e8ce28803 0x112602f80670dde) (w 0x1f542248d59173d 0x19c3db8d051236 0x1afc5cd449180de 0x3c122afc4b70c86)))) (q (q (q (w 0xdcc2a987d70a5e 0x7441d18c351d7a 0x1aae137898300de 0x16f478185530fad) (w 0x26943e646ad8bde 0x128422746af9a3a 0x190c38187dd0876 0x16246be854d0dde)) (q (w 0xd1237cc7d502e2 0x1b5c21d86611556 0x61c377852d0e06 0x198411283448cc3) (w 0x14bc37c85fb048a 0x9bc52c89830fae 0xd641ab8bb30faa 0xe8c20683a106c2))) (q (q (w 0xcf4780466180de 0x17ec3ef85bd09ba 0x1f342a4858913f2 0x19842a88d1d0afa) (w 0x24bc3ea83570fa6 0x3a4c2f78bb30742 0x260c0d0806f03a2 0x19861378a5902e2)) (q (w 0xe543eb864f0d59 0x1ab62fd85ff0aa6 0x154c355864f0fad 0x1aae13789830be2) (w 0x1c6c382843b08a1 0xe0c26f86ae8df3 0x104c20683950df2 0x1aac53e85fd0fa6))))))) (q (q (q (q (q (q (w 0x19841b980470d5a 0x9bc17b89830342 0x1bc0e88e9300ba 0x1ea4209886a8cc3) (w 0x1ab62d085f88d57 0xb7e2e88a9b05bd 0xc741a282230cf9 0x23dc1e4841e8d5f)) (q (w 0x40c0a3441f925a 0x82e1058d7e8df3 0x592399c8dd02c9 0x1541c9475d9d92) (w 0x1eb626b8a348727 0x2a7a060c1690181 0x56c72847e18c4e 0x23e625b8bf491bb))) (q (q (w 0x38d226ac44309a9 0x13cc436493f8c86 0x254e3278b7690db 0x27a2301c6350c05) (w 0x1a24345495b82ae 0x1a2e33287a68d13 0x37ba2c2c35f0b09 0x7444f147a78c8a)) (q (w 0x26ac66e83009363 0x159c1248e7e93b3 0x19ac73349e18c1a 0x16241bf49e38d82) (w 0x19344528a0e93cf 0x5be0b788a493d3 0x159a4d3c4e5134d 0x192431a86cf0492)))) (q (q (q (w 0x27fe211840693eb 0x283e3248e770acd 0x40451ac00f0871 0x120433f4a9f820a) (w 0x17440246598cb2 0x2d3c77580fa9557 0x153e208854e95a3 0x3ec033871717d1)) (q (w 0x128c24e81530e52 0x17c52286dc96cf 0xf8a5bac0fb00ce 0x4b2045c08b0b5a) (w 0x2a4a5bbc4b7065a 0x20ac40e88290b16 0x307c1da8824978b 0x1f1c465882097cb))) (q (q (w 0x208c46587c897e7 0x24145e28bf317ca 0xffc1c286b10af6 0x18a4323847906e6) (w 0x194c14e82c50c4a 0x64471889e09197 0x2f24297864f0336 0x241632385711af2)) (q (w 0x92c1408a190435 0x1b0c217860f045a 0x2f1662585fe9433 0x36225b2c42f16c9) (w 0x194c3f44be58856 0x2f962128be497e7 0xd5c603c5af07c5 0x1c54488844d103a))))) (q (q (q (q (w 0x1a8c424865d1992 0x30561e186730d42 0x309e02e84df100d 0x1ab260ac0851829) (w 0xd7c132826b1606 0x160420687a91992 0x312e5f0886a9873 0x2dc44168c151872)) (q (w 0x12dc33984f71052 0x17440383c3075e 0x30e626f88f8982b 0x305602e8807182a) (w 0x31ee07d8eeb0e0d 0x52420382590bcd 0x2dda2f3c0ed070e 0x28fc21c833100fa))) (q (q (w 0x8b40a44c8182ba 0x9c07b812d01a6 0x1f459e80ab00b6 0x39c0808cb8991b) (w 0x2542f38c8d0ed2 0x136c47c85230d7e 0x1e945f28c151b12 0x174403815d096e)) (q (w 0x1e9602e880711be 0x36f25f2c05d100d 0x1f643bf4c15984e 0x305436188290f4a) (w 0x20a418888c0982b 0x12dc1ea84290d26 0x305428b87a50efe 0x35bc4008828982b)))) (q (q (q (w 0x12dc0a78c151b12 0x2f9446f87a50efe 0x1b0c3ec88289003 0x12dc4008522982b) (w 0x137c3d2877f182a 0x21423d2cbe502b2 0xfa443b480187da 0x8b40a3485187d6)) (q (w 0x25e64bc81010246 0x8361068213050d 0x361a143c37107c5 0xf4c2924c15896a) (w 0x3bac76a4c278a42 0x10f46a58729119e 0x3a143864c8d8876 0x340e0d48efc99e7))) (q (q (w 0x12624cec99d16d9 0x39625b6c105095e 0xa126a1ca7f0442 0x356606d8d498632) (w 0x9641c780550925 0xe3e4cf83ff1a32 0x1166335810508b1 0x124e33584eb0d69)) (q (w 0x13a423c8c3316d5 0x2dca5b5c4430c9e 0x2d625b9c9b706e6 0x34542294b598c4a) (w 0x22f614e88bc9a2b 0x174268cc8891c1d 0x1c5c665875f04de 0x3a7c23c475f81b2)))))) (q (q (q (q (q (w 0x1d7c00e874d0716 0x2c040d084bd0b7a 0xbec17c8ad91606 0x8845248321147e) (w 0x1f74069882b0c9e 0x20345f480d91a32 0xd2c54d8a491cb2 0x141a3afcd3f02a6)) (q (w 0xe0c2e8840f125a 0x1c0438287210eca 0x2c040d986fb0dfe 0xc8417d82f91606) (w 0x34641108a331a7e 0xd2c54d8be901b2 0x15440a98e591492 0x3484253867a881f))) (q (q (w 0xc5458082df0dd2 0x103c16fc65710fa 0x8845198a9b0aa2 0x103e72c81530696) (w 0x8845198a9b05bd 0xe1c515877e85bf 0xf0c2e88d8904e6 0x1c043b487050eca)) (q (w 0x332c0d9801d0df6 0xbe45818b010342 0x1d7c19088df05f6 0x1f5c3e18a3f05be) (w 0x8845198d3f100e 0x2fa406c8d1901a6 0x3964524834b1536 0x233a16fc40f02a6)))) (q (q (q (w 0xd7c2298ce3079e 0xf1c21d8714881f 0x12842548a9c894f 0xf9c5bd8a9c8dff) (w 0x24645598d0914ce 0x2b8c6ad875f86be 0x299c21d8dfc8ecb 0x27444058ce308a6)) (q (w 0x2dec0a68779096e 0x1bc1af847b01f6 0x1d944068ae31006 0x8e41f085ba8ecb) (w 0x14041bd85fc8473 0x3b1c481840086f7 0x1e3c2e989e30d6e 0xe444c843e18d82))) (q (q (w 0x264627886b08803 0x7624e8c15314f1 0x14340bd85291a02 0x27b64f68bcc82f7) (w 0x3bb2515c2811ce1 0x18943584d018502 0x33ce3148cf29a33 0xe02063c70b018d)) (q (w 0x35963ad83ad0b3a 0x1db24b8c08312e1 0x93c31582a51d5e 0x334c2b98ceb1bc6) (w 0x3bc0df852f1a0a 0x35fe0ad80b099a7 0x1f4c23e883b1a79 0x16f44c78ce29b13))))) (q (q (q (q (w 0x18ec6194dab8fbe 0x2eca6d6c6510ade 0x137c6d683730922 0x2e5a248c7d5037e) (w 0x12443e98d890832 0x334c3ea891b1b56 0x124602e87d10fb6 0xe74204891f0a71)) (q (w 0x3bc6f8827f123f 0x6fc2b385290f1e 0x228448d83730ca2 0x11d25cbc5330aea) (w 0x18ec669c4df08fa 0x2ecc1b9856b16be 0x26b448d8b9e9b13 0x3bc6c480670892))) (q (q (w 0x19442998b970b7a 0x2e5e2ba81bf03a2 0x21f432086430fb9 0x3a415282ef0612) (w 0x6343b6821b088a 0x1f72177c78f0326 0xbbc7318d8990fa 0x341467588150b7a)) (q (w 0x15d45cb87d50a5e 0x1f4432881bf0922 0x3622177c7df00ba 0x1bc1d083571af6) (w 0x1edc2a88ded06e6 0x12463ea85710bde 0x1db40ce81991791 0x364c31484450b4a)))) (q (q (q (w 0x12342f48b6b1866 0x21dc25e852f0ae2 0x313423e89928333 0x398c49f820f15de) (w 0x17bc2a886431af6 0x1f542978571091a 0x6740cc87dc833b 0x16f43ea84910ac6)) (q (w 0x67633087da8333 0x1f7c02e87d10332 0x1eda0ccc2ef0f6e 0x264e1778491833a) (w 0x1f7437b88511ac9 0xd641b08e63030e 0x2b941d08171043e 0x6841b981d903b6))) (q (q (w 0x17bc2b885670aca 0x14bc0cc806f1326 0x1edc3ef86510faa 0x284210418785de) (w 0x11c07c81db09fa 0x1cc43508383008a 0xf9c39487030e3a 0x1bc5338d091232)) (q (w 0x1544559865706be 0x13fc48840a18cc2 0x1d6438e8ca30706 0xf9c52587250e52) (w 0x12043504199851a 0x1cc638a84ff8cba 0x1cc45498b33152d 0xf9c14681991a9a)))))))) (q (q (q (q (q (q (w 0x246c75e806f1232 0x61c29986610142 0x154402e82ef0f6e 0x190c5e140a18fbe) (w 0x6660158cde830f 0x2b4a177cc190ee5 0x2843c788a514a6 0x1f643b94759837e)) (q (w 0x1d660df875918f2 0x235e19e84f111ad 0x235c31f855d08f1 0x6fc32884f11892) (w 0x3bc3ed87590142 0x112430d8b9e8eb3 0x235e07d8ce300ce 0x3b3c17184c31891))) (q (q (w 0x1f6c3ec87730eb2 0x247a261c1bf0142 0x1f540b7827f1236 0x395c35d47598a52) (w 0x15d431a83730eb2 0x130c4de85d31b1a 0x130e0df80a10ca2 0x3b3c3b682a51ab9)) (q (w 0x7ec5298eaa8eb3 0x1d640c98c7900e6 0x1dcc67585730f1e 0x291c68285bd185e) (w 0x28434c84c30a66 0x28419e8551037e 0x1a459b44c39d26 0x1a41b9817a8eb3)))) (q (q (q (w 0x1b3c475417b8eb2 0x130c24846cf8436 0x130e077845e8923 0x158e23c85630d75) (w 0x218a3acc6650d95 0x1adc360863708fa 0x19442e986bb1d26 0x3a4c07780a10922)) (q (w 0xcf474980a109e2 0x246c56640a18142 0x23da248c7d50b12 0x347c1448ab11626) (w 0x195c0a984a5149a 0xa241f48eb291d7 0x2c8448fc9d1094a 0xcf455287dd02a6))) (q (q (w 0x264e74987df09e2 0x18dc711846908f1 0x1f4c3608997180a 0x1f7c19e84f11326) (w 0x3a4c07786530142 0x56c0408d929327 0x1db4710877311ba 0xbdc0de81e103ca)) (q (w 0x110c62782e91d8e 0x3bc329863f088a 0xebc42d40819d26 0x79462f839083cb) (w 0x284040847903cb 0x3a4c26f80ef0ca6 0x246c6cc87b68103 0xd2c1d0826d06ae))))) (q (q (q (q (w 0x38da42dc14f00d6 0x11245cf49bd8b4e 0x246c2958e811766 0x26f60e889bd0faa) (w 0x1bfc6b28a850e15 0x1f7443e88510b9a 0xf1448d85a71432 0x1bc57289191766)) (q (w 0x10bc14089bd0f6e 0xdcc2f6885b0ee6 0x17bc3eb878f08f2 0x8743e986991d26) (w 0x194c17b899c8dff 0x1e7c4de485b8c7e 0x1e3c1b985ed10b6 0x110c76380a10fae))) (q (q (w 0x338c3ea499d9d26 0x1dca529cd951433 0x260c12f826d1afe 0x2694025804f0342) (w 0x294c3db82f71352 0x18ec2218ec7133a 0x79c37f8629086e 0x137c04083330672)) (q (w 0x194c050878f0fa6 0x264c34c8e9301de 0x11cc25e8d468103 0x293427b847d0a9e) (w 0x347c46c433382a6 0x195c4758ab3164a 0x216a37fc153149a 0x12ec1b985ed137a)))) (q (q (q (w 0x18a46a386951076 0x11f4199854f14aa 0xc4437f87dd0b56 0x29fc72c821d04be) (w 0x17bc3c7833903ce 0x1a6474980ef0ca6 0x2040a98a4d09ee 0x17b64c980a10fae)) (q (w 0xffc0dc89bd0435 0xbdc4e183731da2 0xba441d805708d2 0x295431f8d47189e) (w 0x88423e83330a9e 0x29fc72c825f0622 0x3a4c07786530f1e 0x2040a98a4d09ee))) (q (q (w 0x17b44c980a10fae 0xcce31586948103 0x1dcc3ea8e1b12b5 0x18a41b982bb128e) (w 0x12f423984710c6e 0x287c23e8bbd0936 0x1e3c27b81530832 0x3a4c07786530fb6)) (q (w 0xdcc0b044698102 0x9f452f80d08bdb 0x3a2c71c895b18fe 0x30cc31f84450886) (w 0x30bc3b9815b0bda 0x80c26f84b70ffa 0x19843db84690fa6 0x1f5c164878f0fba)))))) (q (q (q (q (q (w 0x3a4c07786530fb6 0x3602101c0a10102 0x11a610180a10102 0x1ad46ea81590d95) (w 0x11a43ef833d09e2 0x3a4c07786530c6e 0x28404082030ce6 0x11e40f286ca88d3)) (q (w 0x194c19e84f108be 0x307c3ef41e581de 0x80c339846903ca 0x1f5c04087db1d26) (w 0x9042ad40818142 0x3592050c34b047e 0xd6465f41e58e16 0x117e5a283e28407))) (q (q (w 0x1f343948717191d 0x11a655b84c10102 0x11a22f6c4110405 0x131c2608b131742) (w 0x114a234c4a5156e 0x8a423484a5079a 0x129432b867f0cf6 0x11a605086d6879b)) (q (w 0x186c1688b5d0ab1 0x2742168c61f086e 0x32c406346ff872a 0x187430a8b8f0cf6) (w 0x244422686ff0ab2 0x129454281a905a2 0x35e2063c0810f9a 0x1aec3128655122a)))) (q (q (q (w 0x15c42978e7f04a2 0x11343ea8a4706ae 0x174c04085ef1222 0xb3237fc7df0fae) (w 0x216e1b0883b97c6 0x14bc6ab8dbf13c1 0x20ea46cc5d30ae2 0x216c46c87d502f6)) (q (w 0x10f433d8cb10b12 0x174c37f861f0c2e 0x192c27880c70fae 0x2a1474985ef0fbe) (w 0x2043db87cd094a 0x2b42063c5ef079a 0x54c71485ed1492 0x5ee3db80810f9a))) (q (q (w 0x2a845bf84f11721 0x1f740bd87df0d7a 0x6743e98e93018e 0x342c2a240c78f6e) (w 0x1ff4327852f0aca 0x185c4ae417b8b7a 0x190c0bd8caf0d3e 0x10643ee8a330a66)) (q (w 0x8a41a2417b8fb6 0xb3c0218d14879b 0x3814227861f059a 0x17b604087cd0fa6) (w 0x1bfe166828f091d 0x52c34a81110291 0x32ec25e865501a6 0x3a3412d86a30d3e))))) (q (q (q (q (w 0x2043e686990b7a 0x109c77241118426 0x5442638b6684b7 0x183446f825b0ee6) (w 0x2043e682790222 0x1f4c25287dd0c86 0x44606385ed0936 0xc9c59a8de70d29)) (q (w 0x31c3c786430222 0x17b425287dd0936 0x2e145b341118fa6 0x17b4088891b02a6) (w 0x44604087cd0fa6 0x1f742c485a31d11 0x3354704425b894a 0x1f5c3ea891b1d2e))) (q (q (w 0x96c08885750aee 0x12943ee849d0946 0x4463e980c70bda 0x289c0208ea51631) (w 0x15e448d89470aa2 0x127425184550faa 0x4443ed84190bda 0x15cc20a425b8fa6)) (q (w 0x31c2f684a304b6 0x1f4c08880810f9a 0x1f342a8841484b7 0x53409345798102) (w 0x181c0858c250182 0x19a41ab8443091e 0x27c1ce8d93064e 0x159c1b983850376)))) (q (q (q (w 0x32bc2d785bd0aca 0x14bc3fd8ea502f6 0x15e43eb864f19d6 0x128c3c785330c86) (w 0x126c25287dd093a 0x1f6c20c80c70bda 0x27e12d87d30222 0x105475285511631)) (q (w 0x1043ed80810f9a 0x1f5448d8947144e 0x4443ed8419013e 0x11542f684a3093a) (w 0x2d9a04fce930fa6 0x1f3428185050816 0x3063e981530102 0x42e3e98153123e))) (q (q (w 0x31c5508e791105 0x1743e8809f0fbe 0x27e3e980c1097a 0xfc41af826b19b1) (w 0x10645b385810f52 0x1d6c04f87db11fe 0x42c3ee8b750a9e 0x3043e987cd02a6)) (w 0x9f8102 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(18,127008962437301),(22,42374010715946587046437488984683856004),(24,1613965),(46,87),(48,26391030841351),(50,55528558764037),(59,11275468937),(60,131953274978448),(61,633901773380108981307044020374),(64,12282396724),(69,8892321549808993599661),(79,15033860148),(80,56629546836000),(91,155037179535383),(95,2213848004917117108228),(98,846764701010518156),(107,10773348932546904498180),(109,10773348928149529100292),(111,1040432131384615062),(112,1013379192303837239),(131,9335083925129450070164),(132,1126021967399051411),(149,1004423675800354956),(151,314474553079800139290256031788),(153,8301732974134400450693),(168,6510329873),(175,8781695141208258961583),(176,69826572509254),(177,69826572509243),(178,1966243),(179,1148557009375518910),(182,17114833059),(183,140200551833772),(192,10773132750418941878276),(193,10773348927599370633253),(194,10773348923201055662084),(195,9335178527112722612397),(204,8707908163810150654085),(206,131953475354665),(207,604183654732200676539210301577),(216,17531416839961858464342022),(217,10847144907794660253702),(218,1031427681043259561),(219,88859811120683203371794438),(228,69827377807413),(229,819750800968704134),(230,1035923583082487942),(231,1035927981531652230),(239,34156250045217882449068076),(242,309518863433994415639852597292),(243,105015642783906),(244,8389402677),(248,7583793197),(254,31131795439656287464644612),(257,5369339945),(259,216057927548972),(261,89618654216292),(262,131953946140840),(263,9335151512112766689501),(264,8191322743263783567505),(266,67627347927078),(267,309519165997490712624052518958),(268,4685981958111276490793),(269,102266259734690),(278,105016045478050),(280,604183958513357732669514055828),(281,4949472500775113761823840770670740),(284,138554371768461),(289,30239925592079),(294,594274089346039146732810502280),(299,68010157747887788702957702),(305,1783487578738401321),(308,13429788191944442880044),(322,161082346160172),(323,71335036063467013852463236),(324,68725986926624),(325,1071984270166769830),(326,6778658893),(333,68727664844845),(336,69217939977471082215030897),(341,10773348944092581953573),(342,563012079385419817),(349,9335178535351878426641),(350,846777897163456660),(355,101167217877125),(357,563003284902903825),(360,74357129228998971589320742),(367,572013234279079976),(369,1040449722765156487),(370,855785096552431766),(374,9076653869361651949718),(375,98965710602262),(380,33539064520742),(384,76170444013856571874508940),(389,572025879669817404),(390,563017031214342189),(391,8892375604550803300525),(395,68726724976693),(400,4575067281746565644332),(403,139100905914530),(408,131953543258246),(409,9335178530961013309619),(410,1148553160883421371),(413,77379554490089504732913705),(420,30829748429675369062522886),(423,887298196832829572),(424,896305396087570564),(425,950348591616016516),(426,124804368744580),(429,4169396558455429054545),(430,74357719601440902302318798),(433,6778429445),(435,5503557637),(436,4697686021),(438,15302492357),(439,13691822212),(440,15302434948),(442,9298172442926566744188),(444,1040435979809603719),(445,5172633493306766826251792895574064),(447,69827377856572),(448,8389492827),(452,76473007717344430653874309),(454,6241796173),(455,42207978933217037973738369961749438624),(456,126457663250566),(457,126458401448087),(460,454906448418226180),(469,1567320846489067599),(470,224306412503116),(472,923326993851793540),(474,68727060881509),(475,932334193106534532),(477,9408924968812025708689),(478,986377388634980484),(479,69826572460119),(480,140754467725365),(486,7315259437),(494,1026919679476506676),(496,631422266376505427031441702964),(505,77380661420849020725223623),(509,7637744768020833730696),(510,16107880560),(512,609136020865056176677292982406),(513,1076479072627450006),(519,490947889955127300),(523,32989040255017),(527,69827377602630),(537,3505232696561084252204),(540,131951194325124),(543,1040435979809628329),(544,33852062992223840661471248),(548,19663724553),(555,14362673192),(556,631423777828923345248166854816),(557,1318960),(558,88859848225856477404135430),(559,71334740861516985341100040),(560,69827377897532),(561,77078245444445487419154622),(564,14352030798594449965088),(566,1013430322749120654),(568,999917878962077846),(571,5192886172401683367290121199845428),(578,68727060865077),(582,8560329705974398378119),(583,76473634987712128990503090),(584,1067478468092813364),(585,1153061708849963198),(586,76473782561670216627724476),(595,4575224926977057759310),(605,121510062096436),(607,6778429481),(609,77380661375799829842084023),(610,69825498636310),(612,8389533773),(613,69827176570927),(616,534855083523314634201018392686),(617,4649007398023202455628),(618,9076811514592278274183),(634,753669),(637,7583686688),(639,8523587675),(646,55531914207237),(649,563012082741321796),(650,463924641380319239),(653,572025879736983633),(654,7231938918596048126085),(662,213861857525859),(664,75566940623003356736667826),(666,55531981652005),(669,2515296119950599907164331102814244),(671,486444289657118765),(676,1062977070777794724),(679,6510190624),(687,77078356160945324436471970),(689,42374213577181429352227435052864430230),(692,68726255394893),(694,8389271629),(704,6375989316),(705,508950742452011053),(706,6778748964),(707,74357719596934553157288071),(712,122604070346862),(714,572025879736918108),(716,77380661434351573739995298),(720,37480722248663321169739820),(731,6936754982421592703109),(732,1135039063399170220),(733,1135037413527748780),(744,13503521126143398363185),(753,131951059345446),(755,42207857213995476752897974104795234439),(756,1085494519158989007),(757,1144046262788145326),(769,77078282306397989200248994),(812,68725852823612),(816,98963630227497),(817,1837537925454864445),(824,1144052860663316666),(826,11073413173),(832,130300517253180),(834,8707894651364148945029),(836,636377653311096785366848798888),(837,77078356151924928558661780),(841,1153060608667254972),(843,4026982453),(845,4504923414150907805897786320217634681788137522),(853,34155696606866874814832688),(854,2515298598550835377058386100469804),(855,8389607469),(859,1153061708313116862),(860,138553766936645),(870,213856219611140),(871,5172618633494152180603390147264674),(872,216055242866692),(873,218254266122244),(874,6174449700),(875,213858904293420),(876,222652312633348),(877,3318039),(878,224851335888900),(879,8449626711987857039533),(880,4612118416224659619918),(881,3318029),(883,3173083187703512612868),(884,3320765255823988736044),(885,3186971),(888,3219749),(889,3252517),(891,3350821),(892,999903583431557262),(894,3252519),(895,626472017819337760690200305702),(896,3350823),(897,213861052039244),(898,216060075294796),(899,217707194990636),(900,222105241501740),(901,224854020571180),(902,1103503968993730758),(905,3350833),(906,4575224926977527496780),(907,218256749289476),(908,1548336),(910,3252551),(911,3285319),(912,3318087),(914,222657145061452),(915,224307217989731),(916,217709342736460),(917,981897982156013608),(918,563009883046584356),(919,3318097),(920,4686031493858819948620),(921,127558852305022),(922,3318109),(923,1157565307067269232),(925,62129789444141),(926,3318111),(927,794632),(930,9003056068993060470933),(931,756685010740740136),(933,1026900988382969956),(934,1134987379439861884),(935,1143994578694602878),(937,11275468840),(939,2990429),(940,1157565308813050080),(942,139103590449315),(943,563011532851249193),(944,963850593599782998),(946,117654522871849),(947,819735405523927094),(948,1035908187637710950),(949,1008886589873487968),(950,810728206269186100),(951,1040432681274671254),(955,6644211748),(960,88255274414892394825711620),(964,631423777755100336306609701014),(966,1153060607592603709),(968,73753035317191152787431573),(969,1040457421158785193),(970,59380406329385),(971,454900949786730537),(972,9261373532570816012438),(975,1085469776657326242),(977,846777897163341971),(978,139103657795686),(979,633902378470275646072787738786),(980,62128782958640),(981,14831984737),(982,1148557008301678808),(983,9445746396616225054880),(985,4575301489820795904048),(989,1026920230843105380),(994,9076653868811761819798),(999,2213848004917117394950),(1004,925713),(1008,9445872501254350430382),(1013,140204712927415),(1017,8523364137141049639047),(1018,77380144857964065217847501),(1019,77075810226508334890238102),(1020,981897982156128310),(1022,8855473082259450224692),(1023,139653278580805),(1024,69827377619015),(1028,37936372719621),(1034,74357830281905344559308966),(1039,1148557008301646014),(1043,6376087620),(1047,77077507516117049700319382),(1048,1139548160853287093),(1049,441403896880578610),(1054,846777897163497605),(1055,8523849822),(1056,95119098388615),(1057,779213455983067284),(1058,8255144004),(1059,68726725247044),(1060,8523595859),(1061,4564057206446336809721012212007047),(1062,117657543164036),(1063,1071984270166614182),(1064,69827377635407),(1065,69827176570983),(1066,1153061708313116883),(1067,8254840854),(1068,69825297047574),(1070,6308945975),(1071,3691421718),(1072,1148517422460141730),(1073,9408839395470833500310),(1074,69827377725500),(1075,846776246486589580),(1076,60480052568134),(1077,3542202753600629358668),(1078,9408807865323961450646),(1079,77380661380308377741394082),(1080,1148519072331514006),(1081,1139548160047939757),(1082,1148519072331612310),(1083,69827377872990),(1084,3691421732),(1085,76473782494107423305220258),(1086,8523849838),(1087,77380661434362020106969276),(1088,8389533741),(1090,9408979022453115945148),(1091,1112492474403037332),(1092,30240126795781),(1093,9445872508951536042172),(1094,13691822245),(1095,1098981675520925843),(1096,9408695262688423854230),(1097,77380587593326032837787810),(1098,77078356151939224693342370),(1099,1153060609606779061),(1100,105015844151461),(1101,1153060607593439420),(1102,9445872508950931939516),(1103,1153060609002676412),(1104,8781695141206178586793),(1105,1139511873076895892),(1106,1148522920622260386),(1107,56631627382820),(1108,9335137996365679403184),(1109,8523595867),(1110,77380587593335931865440464),(1111,950360688727212182),(1112,9335052421375286984858),(1113,9076626847212990808115),(1114,4563894325),(1115,69826572509278),(1116,1153060609606820021),(1117,9408979012556504359093),(1118,7932928714644005372054),(1119,6936754982421592703121),(1120,7583793169),(1121,74357940935341591244529842),(1122,33854018585810625662386222),(1123,8523595827),(1124,69825297047590),(1125,1569464022914658004601512890786431347864507823136649150556),(1126,9445881522749001547998),(1127,373841655125557252),(1128,31131979875570177766735876),(1129,623995533130310267332200071364),(1130,1139514621721690274),(1131,454900949249753120),(1133,103912238432364),(1134,1013423728363749521),(1135,16980336855),(1136,9335097462319832735908),(1137,3691421734),(1138,76774980719648480066453646),(1139,9445872497398072770613),(1140,59380406648900),(1142,74357940935341591244529847),(1143,9003074085041039228997),(1144,30225691379766172011610118),(1145,522466313918402277334697787524),(1146,1139511873076895877),(1147,69827377856604),(1148,1139543211977195665),(1149,405366852047486982),(1150,8389042226),(1151,62128917282848),(1152,633898146676441616215547707565),(1153,9445818464106941382829),(1154,596759038729724023150615118005),(1155,628949711360505988119847649435),(1156,68723033899040),(1157,68727664943149),(1158,9003042556542897758381),(1159,31131979925114721805680644),(1160,6778749010),(1161,633902378470253129724186075168),(1162,130300517498972),(1163,1148539963320828054),(1164,4698177577),(1165,125356405727284),(1166,8389361717),(1168,1237024),(1169,125356539945014),(1170,563017029805252677),(1171,1450016),(1172,15302434981),(1173,9002857885867559002276),(1174,6241755206),(1175,62128917102633),(1176,1031425482020004013),(1177,68725651243061),(1178,810740300292784168),(1179,62128917102660),(1180,60480052191270),(1181,8389492828),(1182,67627213692996),(1183,76473450461726243993059496),(1184,103915996954786),(1185,8389361724),(1186,68725651308604),(1187,6778650694),(1188,968372886065676340),(1189,140202498285778),(1190,311995046039244553918423367756),(1191,4563836964),(1192,92370050818182),(1193,8523395679932774629508),(1194,8707709976289488437393),(1195,11275468809),(1196,9335097462319832473764),(1197,8191178622027722571921),(1199,3691249671),(1200,1007684),(1201,558499136392544334),(1202,30240126844950),(1203,65894058146370255682830449),(1204,68915413108917429611495476),(1205,1148550411231920273),(1206,55528894308390),(1207,7674638263316085088398),(1208,8892267487368991350926),(1209,9371909852130196578344),(1210,113260906021007),(1211,594278926303732231058777817224),(1212,67101913865685122807873676),(1213,4026867729),(1214,1099005867796832419),(1215,335894),(1216,9445818464106941358256),(1217,3221561382),(1218,9076798001593164415059),(1219,1148531716178313370),(1220,9408924975959052632247),(1221,8117414164280642797713),(1222,631419243840446821342454792354),(1223,8523726931),(1224,9445881521099734106327),(1226,827428),(1227,9445881521099733999806),(1228,9003042556540749717573),(1229,12684927029),(1231,1144046262788087982),(1232,80273342496881),(1233,38387490413869084560539692),(1234,8191322751510926254246),(1235,9408924972110761500834),(1237,138554573168781),(1238,8523726947),(1239,50583038468167),(1240,9003092097782495125521),(1241,563017031214735420),(1242,9076870067985173766183),(1243,56629546901545),(1244,62126970511368),(1245,62126970707985),(1247,121504558719036),(1248,8389353532),(1249,1126004373065261234),(1250,846777897163235461),(1251,105014636109975),(1252,1148557009375502524),(1253,34156176249234388490338350),(1254,6912925751),(1255,9076843046387410083975),(1256,8389402704),(1257,609139043474784617235405987911),(1258,1022420481855627428),(1259,1022418282630906004),(1260,76171182140351088638034068),(1261,124809201172684),(1262,9408852906269715513494),(1263,8892371100950437871782),(1264,40878649520431437027892218338399928488),(1265,1148550411634614491),(1266,62129655119889),(1267,130300651741244),(1268,77380661380303427321823394),(1269,8449437547608159715461),(1270,609138741132487128346504085672),(1271,633902378470018916152197423266),(1272,9076626847213997645974),(1273,626473526762809314453939830934),(1274,631425288912419899384035377314),(1275,9408852906269715611798),(1276,572019282331623472),(1277,631424986976067842365536960560),(1278,131951059410985),(1279,72846562295392469364818062),(1280,8191183131675536392342),(1281,72846082459336082153635976),(1282,8117414159882596286597),(1283,56631627399206),(1284,9335151509363249086587),(1285,4361173682034490242070852326752391),(1286,9076870068535266418886),(1287,77077802695573817944104982),(1288,42540468488704677714836320578067284070),(1289,9261364533069014925476),(1290,77380587593330983257538613),(1291,77380661402821424854696098),(1292,125356405833780),(1293,454896551270432809),(1294,4169202869032003354628),(1295,7584096348),(1296,6493974569610130817105),(1297,9002857885867424759941),(1298,76472970819332340091977876),(1299,62128917086216),(1300,62128917159968),(1301,1085469776657268881),(1302,91812442480676),(1303,335904),(1304,9334975842585475760268),(1305,8523620443),(1306,8855419053362740609158),(1307,463926292258414633),(1308,9335137992517053178016),(1309,62126433837088),(1310,633901773564526860457065619508),(1311,14429888659),(1312,37480722248671019093557292),(1313,753755),(1314,3691249683),(1316,450579),(1317,6510305348),(1318,69825498669088),(1319,9445881522747390746814),(1320,1080994217999442092),(1323,463924642386993193),(1324,3221561380),(1325,11073355817),(1326,999919526551486614),(1327,7674638261117061832837),(1328,8254840870),(1329,9076798002144061571095),(1330,56628540153892),(1331,6778650665),(1332,9371959419221404950654),(1333,1810514),(1334,604184865318429929677389676624),(1335,9335178533710396661980),(1336,1008928376751702166),(1337,572025879736737840),(1338,2751725590),(1339,140202498285783),(1340,68725986951200),(1341,572025879736918076),(1342,62129789739056),(1343,794672),(1344,7584096297),(1345,441397847553171511),(1346,8389361723),(1347,9408965508355497582782),(1348,247724370938896392),(1349,508963389318750249),(1350,69827176046639),(1351,77380144848943668266000506),(1352,9002857884217284788372),(1353,7248584796),(1354,972895731106496695),(1355,37480832969667857997201452),(1356,37480832969669508069965873),(1357,69822679752751),(1358,33853465129440271045066768),(1359,1080977173958058118),(1360,1148557009375387855),(1361,1153061709319749815),(1362,9408979020803647135934),(1363,37782326469233576784724014),(1364,9298127387684947132540),(1365,15302574180),(1366,6509740040),(1367,1013422626436186257),(1368,68725651120160),(1369,8389435469),(1370,9408979020803177095330),(1372,56631425687559),(1373,56631627210784),(1374,2751725573),(1375,59380540940324),(1376,55531511857184),(1377,56631426277455),(1378,2751774756),(1379,1153061709319692471),(1380,1135029716073300092),(1381,77077913376038260135559344),(1382,59380540940356),(1383,55531578957860),(1385,968378385771675814),(1386,77380587498732848476881044),(1387,1548320),(1388,8523595835),(1389,486444289657069590),(1390,454917444675936324),(1391,224306882388046),(1392,56631627014151),(1393,794665),(1394,5369282601),(1395,572024229395554336),(1396,30239321489415),(1397,37480500878738235000045650),(1398,1004420926618452022),(1399,108312969494662),(1400,4612140933121606918180),(1401,6510116881),(1402,1026940575633997924),(1403,454916894853013536),(1404,77078319285472674971369662),(1405,972895727079120967),(1406,55529028624425),(1407,9408947493956987895931),(1408,69827176439887),(1409,8523726907),(1410,9408979023553701355727),(1411,56631627259945),(1412,8892262985418631422092),(1413,71939609662749818444439694),(1414,1085494518219399313),(1415,6494042131851214160008),(1416,1139543212245655733),(1417,33853944789827131569438764),(1418,33854018585804027250196524),(1419,76473450268042321884119185),(1421,609133602644441523650890629287),(1422,5172633490890096238072543470485671),(1423,9445818460806795624557),(1424,68725987065888),(1425,68725651497020),(1426,8389091360),(1427,222105241526313),(1428,17047404670),(1429,1148557009375109293),(1430,981902380337037398),(1431,9408947493957323702462),(1432,77078356138423475190014114),(1433,6174761028),(1434,76473561164703735578198178),(1436,14160724036),(1437,67103352950408152362049574),(1438,7674638256168252850309),(1439,77078319244940828349309135),(1440,53332488609824),(1441,9408979020804250837154),(1443,633902378211985201893505482950),(1444,77380661402831873436385442),(1445,633902378211998707192010547362),(1446,1824027674583752780),(1447,1783495277937418316),(1448,1148536114828992690),(1449,8389042224),(1450,56628540211241),(1451,14905541230838709436460),(1452,1130504673687797908),(1453,14462706768234515324934),(1455,70126220933327874010955926),(1456,1135007168165814326),(1457,563012082607030340),(1458,72846082454832482526281868),(1459,53332555710519),(1460,1144052852273717341),(1462,1126023616800710866),(1463,633902378359595187678180262094),(1464,77078356133924276428005582),(1465,67103352950382310147301414),(1466,27447975968),(1467,9335065910729732423820),(1468,1148536114828992693),(1469,335889),(1470,8892267488468502978700),(1472,6493974569610130817159),(1473,1144046262788169902),(1474,53331616104480),(1475,68726255534157),(1476,12027736550504988786756),(1477,463924644199129120),(1478,2147622917),(1479,56628540227631),(1481,255033179546539802133392408580),(1482,33853944789819433645621292),(1484,6778486837),(1485,633902378470275654318923940002),(1486,631423777459952433327488295118),(1487,88255311515560969450618884),(1488,6778748933),(1489,68727664902197),(1490,131407076188294),(1491,77380661434357069687218338),(1492,76473782561672966145056988),(1493,7584186385),(1494,9445872513900143747292),(1495,827484),(1496,68727060865084),(1497,6778568712),(1498,1044961020786016365),(1499,8892375604549394137252),(1500,53332622934095),(1501,130298906689604),(1502,62128917299232),(1503,62129319985231),(1504,9371702662907501707304),(1506,633893310382543030436504510512),(1507,69827377766453),(1508,9003096605238333579428),(1509,815243901531111464),(1510,609136019573626447386241253544),(1511,572019281391935567),(1512,37480832969667857997201445),(1513,161084493905996),(1514,277313379838514095941117673481),(1515,663558833156491877500636430341),(1516,6778798116),(1517,7583858705),(1518,1031425481885761669),(1519,7248584772),(1520,778331),(1521,17531453724441157293981700),(1522,15436791910),(1523,110016271317446433922424869),(1524,794646),(1525,549493036112338997),(1526,1153061708514443439),(1527,9445881505701805949078),(1528,8302034753247350751377),(1529,1112515566226948150),(1530,9335137992517187502225),(1531,6778429485),(1532,8301967182757513920662),(1533,9445881521099398504670),(1534,14647169684478779080710),(1535,9445881516150522241214),(1536,8523368657784918950023),(1537,1153061708313141438),(1538,1153061708514320574),(1539,76473007690317335264526476),(1540,62125158744100),(1541,9076798002144061571207),(1542,999917878962151559),(1543,8389058613),(1544,9076838537839242788999),(1545,9335137996365948010660),(1546,9298172444576438665340),(1547,68727060471849),(1548,180241),(1549,9076798001593970188423),(1550,1130525566757953671),(1551,69827377897575),(1552,77380144857966262831538351),(1553,56628540252201),(1555,9445746397715736666272),(1556,1139534415481462938),(1557,9408852908469007302810),(1558,1013431976446263501),(1559,7584202769),(1560,1135039063399170237),(1561,999917328870719671),(1562,62129789599785),(1563,8892253978219376681096),(1564,1139543211977138321),(1565,9408979023553500029150),(1566,128108541542441),(1567,77380661380308926557970608),(1568,13355491369),(1569,9076798003793396162710),(1570,1108005919353659542),(1571,626473226745130295438434869281),(1572,1148518522240155798),(1573,432397796801888332),(1574,9335137994716412084412),(1575,7932955736241568268438),(1576,1148557009375502556),(1577,1148555359906676919),(1578,4575224926977527521358),(1579,1450044),(1580,9335178535360133562461),(1581,1153061709118447799),(1582,30829748465705265861550086),(1584,8389353540),(1585,140754468692149),(1586,8523251547150365376678),(1587,3557138464),(1588,1144032512986611838),(1589,67103352950426848959185046),(1590,9408924972660920205478),(1591,88859848212345678522023942),(1592,68725986852924),(1593,55528894382121),(1594,626473226191728016115015000226),(1595,56221692237172996280057896),(1597,261234070107979794),(1598,131957436235919),(1599,9335043388883439091857),(1600,76473413541208801691181190),(1601,9445746397716005175456),(1602,56628540219439),(1603,15436669071),(1604,68727731888181),(1605,8389492795),(1606,3800470677582483324932),(1608,811100),(1609,1044961020785696821),(1610,62129185767501),(1611,62129185644621),(1612,9076798003793328914582),(1613,1148538315932745878),(1614,68727664689229),(1615,10773348927599706152964),(1616,1148555359436914863),(1618,4612194985113899474950),(1619,9335178535360133865660),(1620,9408852905719624155286),(1621,9445818456959444689056),(1622,62127776063527),(1623,307043285955912527111399260236),(1624,68727664771117),(1625,8389435445),(1626,999917878961578119),(1627,2140070035821533782020),(1628,8302034716959037333646),(1629,69826370789398),(1630,69825297031204),(1631,5369266217),(1632,4027015221),(1633,1013429776952729733),(1634,1148557008301703351),(1635,53332622811168),(1636,1080990362929848399),(1637,30829305680793252013326340),(1638,16624611794786442849337348),(1639,56631425810439),(1640,71939646596753318401589398),(1641,9076802505193597485206),(1643,1008926177124515936),(1645,999917878961954963),(1646,1067474069577007252),(1648,572024230469533775),(1649,827474),(1650,9335137994716478775460),(1651,626471413061253009550160543838),(1652,9002857885317668872356),(1654,77078245444448234050519202),(1655,405369051674722310),(1656,351322556940206084),(1657,74357977846845786507894990),(1658,5838921781),(1659,1153060608667295932),(1660,1112492474403037348),(1661,8389402718),(1662,16845365342),(1663,8389435489),(1664,1085481321260908689),(1665,572019281995685929),(1667,76169005104756330836492342),(1668,8389435483),(1670,1148550411634647206),(1671,454892702644117512),(1672,9076870068535266394247),(1673,1450081),(1674,6174654470),(1675,68726724984891),(1676,9445881518900643741918),(1677,3959873574),(1678,463901001410486280),(1680,37783101318059662709833774),(1681,9445881521099398504638),(1682,8302025743848468381841),(1683,8389042208),(1684,9408978988365301678134),(1685,13691822229),(1686,277327586340361188502256353288),(1687,252556090025577527100190015492),(1688,5839044663),(1689,13220937781),(1690,62129655382057),(1691,47283026960416),(1692,3557138473),(1693,122604069773350),(1694,7584096350),(1695,69825498636343),(1696,7583793193),(1697,794669),(1698,12684501033),(1700,1319588229816950830),(1701,56631426146372),(1703,68726725271643),(1704,69826572435503),(1705,13429734148748914237484),(1706,7305658333200229924999),(1707,1148550411634647238),(1708,247606446115886208896175767556),(1709,8389533797),(1710,9408695262138332397718),(1711,1139536064882180192),(1712,30240126869509),(1713,68726725247027),(1714,123315045791168742289932332),(1715,631425893412187144059192475744),(1716,1035923583082487951),(1717,77380144799411771899764896),(1718,631424986976067851716553605270),(1719,76473450434700800018735264),(1720,1107989974287311011),(1721,495452588557656105),(1722,9482765964655509372982),(1723,2617507847),(1724,9003096605238333579460),(1726,10773389486384832880644),(1728,8855473082259450339380),(1729,67102135280663800927486102),(1730,69827176136751),(1731,1135026966690889852),(1733,9408879910273146044582),(1735,62129655504975),(1736,314473645795027026868936163332),(1737,981897982156111924),(1739,8892375604548789969060),(1741,69826572550191),(1742,140200551743650),(1743,7231862348606625349765),(1744,9445872502353861918882),(1745,222105442885678),(1746,76774980719650129333895310),(1747,1098979476296196244),(1748,1153045214564942032),(1751,968375087236694163),(1752,123709890871443),(1753,62129655373872),(1755,1148555360443424943),(1756,623995533130310267332200071300),(1757,1139542110183596194),(1758,1153060607929073880),(1760,1148557008704381135),(1761,1013431426019131444),(1762,98965710602249),(1763,1013408883009814550),(1764,9335065932723052249140),(1765,180231),(1766,1122326),(1767,1044962114592628775),(1768,8560320664683437228073),(1769,9408915964910768808070),(1770,5172633493308612027649046307143830),(1771,5111771407403501709985384058093728),(1772,32988905906181),(1773,1112516666678870180),(1774,609126650177158998776142250116),(1775,4612104896077579534380),(1776,1040432131183337622),(1778,1153061707440685272),(1780,837764099563724943),(1781,837766848812695697),(1782,8560329707622524969126),(1784,596757225156310956348273868950),(1785,53331011706888),(1786,37480869804610860333277262),(1787,631425893670518143178331570230),(1788,6510272567),(1789,9003056068993060020293),(1790,4575301489820661661777),(1792,628947897750361596845895303334),(1793,10773348929249242054660),(1794,69825498677327),(1795,9224371956933029675195),(1797,1148557009576796348),(1798,67102135271651103980306574),(1799,2250741493062791380996),(1800,1153060609606852813),(1801,222108932546592),(1802,9445872502354197463202),(1803,9408884439714383716527),(1804,139100570427539),(1806,572024229395554372),(1807,262161),(1808,17),(1809,1130507972356915350),(1810,3557171245),(1811,29140413915141),(1813,1783455692431409196),(1814,77379554490089513927573649),(1815,224857711657009),(1816,14027366532),(1817,9445872500154771898528),(1820,8302016732799110881332),(1821,483381),(1822,10133889077),(1823,3557064723),(1824,454896551270400006),(1825,596749969941091719748711989381),(1826,1107986675685154966),(1827,1080956276055982120),(1829,3154452512),(1830,4564086902801515780616983267049605),(1831,8191286718314249896081),(1833,9445746396616090845344),(1834,62127776047141),(1837,9224371956932157210771),(1838,30240126918697),(1840,7674566190327542120583),(1841,1139543212379906212),(1842,454896551404675113),(1844,8781650092566125076551),(1845,515036255277526834930159779856),(1846,131951059345444),(1847,65894242622850078675615876),(1849,9445872510601273172156),(1850,10773348927599370608649),(1853,9003056068993060839629),(1855,609138438975003871658447847592),(1856,6778568709),(1857,131951059927073),(1859,74357129229057795259891720),(1860,125356406046772),(1862,1144045709810942134),(1864,74356280566225577106915463),(1865,14362771508),(1866,1753251),(1867,7248601189),(1868,968375087236669494),(1869,69826371182630),(1870,119861130412236),(1872,1148557009174143191),(1873,7674741838959682355335),(1875,9408884439714182652111),(1876,1783494178089844768),(1878,76473561182726933536538812),(1880,1148550411634647175),(1881,50582769991712),(1883,999917878962077875),(1884,609133602681357510002217107588),(1885,14362787894),(1886,1026919682361917492),(1888,123709890871459),(1889,463926289976598566),(1891,8892344073304956895284),(1893,60480052191239),(1894,753683),(1896,126457864577158),(1897,1148536114761842854),(1899,633898146676441593119226216516),(1900,572019281996062765),(1901,9445746397714998403232),(1902,10133889074),(1903,16624611785777595736539140),(1904,62129789829217),(1905,549707039670082672056675213364),(1907,846779545021481100),(1908,9003096602489420095684),(1909,26642366473),(1911,4094009376),(1912,9076807012642119671958),(1913,6509928480),(1914,7674638256168252833927),(1915,633902378211994207992644591822),(1916,405366852517249033),(1917,860284847150874779),(1918,69826572509222),(1923,16913186940)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749052 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x251c67183731309 0x2c5411e8e7e8183 0xfc418a85710a5e 0x20fc18587d50b7a) (w 0x195c3af887d0d5e 0x193c04085ef09ee 0x1edc02e87d10fae 0x24fc44540c7813e)) (q (w 0xfac39884528217 0x1cc4422869e8223 0x2ecc146811107ce 0x42c3ea891b1d7a) (w 0x31c3ee86c3096e 0x1bc04f84f70fae 0x143415540c78f6e 0x1b5c38386ef0e2e))) (q (q (w 0x98430e861f052e 0x347416682d3043e 0x1bc06381a914ca 0x31e04087b70f9a) (w 0x1f42088c1a916e5 0x1f3425e84dd10ba 0x1f520bdc09f0102 0x5ec1f085710ebe)) (q (w 0x1edc2f7809f09ee 0x3a4a0bdc0c70fbe 0x1f7212dc09f1d42 0x1f7c2e9825b02f6) (w 0xdcc654417b818e 0x34c06e8a570fa2 0x215416682d30c3a 0x2043e681a909ca)))) (q (q (q (w 0x16f449c43e1813e 0x2043e681a907c2 0x1f7c360817b0fae 0x31e04f87b7018e) (w 0x388424d83bb0ee5 0x1374299891b08a6 0x1e3c50b417b813e 0x192c04f84dd0d82)) (q (w 0x80402581ce87c3 0x9fc2bb818d03f2 0x73c0bd87d4839f 0x31c04082f307c2) (w 0x38404f417b8bb6 0x2043e887cd0fae 0x5ee34c817b01c3 0x1242070c69901c1))) (q (q (w 0x3b1c308860f0aee 0x1ac4336866b0f3e 0x5ec07084dd0c96 0x31c04f878f0d82) (w 0x37141d240e18fae 0x183c0bdc409085e 0x1f5448d8e970b12 0x322c6ef41cf813e)) (q (w 0x1abc2e685cb11ee 0x182c32b887d0b12 0x73c299857708ee 0x1f7c3eb80c70bde) (w 0x53c3b941cf81c2 0x31c12f82830696 0xfae6848d6487c3 0x10563a484cf0752))))) (q (q (q (q (w 0x1c2c13a83150689 0x172c71084150e26 0x21f441f86af0b9a 0x73c36187dd0cae) (w 0x7442f7809f09ee 0xf8422a87d7018e 0x1a7a0e7c0e10fbe 0x12dc51e841592c2)) (q (w 0x16f443e87dd0d86 0x3843ef8e93039e 0x1842070c0c7013e 0xf8420a85bd02f6) (w 0x27c36184b7147a 0x5ee06380e10aea 0x187c06c8be119dd 0x2c5412282cd05a6))) (q (q (w 0x23120e7c3f11492 0x81454284a90942 0x1abc41f83f1039e 0x5ec3ee865710fa) (w 0x154404085ef0f9a 0x269c3ef417b81c2 0x1e3c06380e102f6 0x19c1d240c7813e)) (q (w 0x5ee06c8dca81c3 0x6720e7cdc7013d 0x11240c0419d818e 0x1dcc53b8e38840b) (w 0x1f7c74984bb1832 0xee477b43e1813e 0x3dc02f8d148893 0x126c25a8d9307ca)))) (q (q (q (w 0x11241f081cf0a46 0x27c74984dd0c96 0x2c6a23bc0c70fbe 0x15bc35b88550ae6) (w 0x192c2ef8385141e 0x126c4b48dc30a5e 0x1f3442b81cf0a46 0x3a4c04f84dd0102)) (q (w 0xf8406387db0fbe 0x10dc53541cf88ee 0x2cf419a8c7688ef 0x364c04a83ff0cc2) (w 0x1f6c3c784b5095e 0x3a4c32584dd018e 0x252404f815b0fbe 0x137423b89f708de))) (q (q (w 0x1f7c1f08e930c96 0x73e04f81cf0a22 0xf742fd85731769 0xd401985bd18fa) (w 0x9f46f58301066a 0x1cc52f80ab04be 0x192c26e878f00fa 0x19843db87df0ce6)) (q (w 0x56c74980c70fb6 0x37340594033813e 0x1e3c049821b0106 0x367201ac09f02b6) (w 0x37ac01a814912de 0x1edc0198949122e 0x1e3c0ad81cf0cc2 0x27c3ef8e9309ba)))))) (q (q (q (q (q (w 0xbbc1f080c70fb6 0x16241af8ada806b 0x385419386930faa 0x1afc12d8259096e) (w 0x1e3c01a87dd103e 0x1f7c04f80810f9a 0x162474440359d26 0x12dc12c83270d26)) (q (w 0x27c3ef878f04b6 0x73c1ee87dc839f 0x31ea0e7c0c70fb6 0xbbe592825b89f6) (w 0x1b8c0c1836117ad 0x1c1c38486f30da6 0x16245e2893a8307 0xc061a283110476))) (q (q (w 0x68465c80a303ed 0x126c16680fd0a46 0x250c14b865b05fa 0xc0413283430306) (w 0x20c0c682ef01e6 0x19843b987b704fa 0x3674179821d0fb2 0x132452480d902b2)) (q (w 0x73c299855f0fba 0x137406387db0f1e 0x34c04087cd0c96 0x27c3ef8e93006a) (w 0x38e4028809c8147 0x5645f785230292 0x11e41ff8d93096a 0x1ad435b86370cd6)))) (q (q (q (w 0x192c04f84dd0146 0xd406987df1d26 0x404019876c8147 0x51425a842b011a) (w 0x3a4c26e8ee30292 0x1afc3ee803501a6 0x3f604f81590fbe 0x11e42d9837308bd)) (q (w 0x1db404a84451cb6 0x192c26e8033015e 0x1f74749803501a6 0x1a9c04f81590d7e) (w 0x1f7c07e8d9d0106 0x145c62140338f1e 0x192c04f84dd1c72 0xd406987df1d26))) (q (q (w 0x1db404a8db08307 0x60c52f80af0066 0x3f46ce80831082 0x56448b80f31bd6) (w 0x1dcc1ee82ef0f6e 0x1e3c52487d90cc2 0x31c3ed888109ba 0x1f3405186bf0fba)) (q (w 0x3a4c01a80d30102 0x27a019c09f0fbe 0x32ec019403582b2 0x2862051c0810f9a) (w 0x187c0d0856f0a5e 0x1ff432782cf05a6 0xcc74980a30b7a 0x28e06380810f9a))))) (q (q (q (q (w 0x15bc3b681e314bd 0x11e431d84450aca 0x16f43fe864f05c6 0x38e433087b7006a) (w 0x137c3ec877311be 0x1f6c04f80a301a6 0x31c3ee80331d26 0x10542b9891a806b)) (q (w 0x137c33087b716be 0x68404f80a301a6 0x3a4c01a869f14c2 0x2043e680330fb6) (w 0x2bac3eb40a3818e 0x1a8c30a865d0146 0x13dc01a898f0d3e 0xf7201ac033013e))) (q (q (w 0x28e06387db0ae6 0x356c0518a0d0fa9 0x31c3ed819d0f6e 0x28e32785bd006a) (w 0xcc01a80c71b01 0x21f40518e9281fb 0xd6019803501fa 0x171404f84f71895)) (q (w 0x115441f80c70fb6 0xd41b98033083e 0x21f401940a39d26 0x301c48d40a38146) (w 0x21ac2408b3306ae 0x364c71c83c3010a 0x32ec42c85c511be 0xe146e4845509ee)))) (q (q (q (w 0x1f643b9809f006a 0xcc05187dd1d26 0x2043e680c70fb6 0x364c0868c2881fb) (w 0x15140c985af0eda 0x190c29785730a96 0xe1404f83571236 0x19843db80350716)) (q (w 0x1f6c05187dd1d26 0x19c678409f818e 0xe741d085c50826 0x3f406c809f082a) (w 0x1f6c019803506e6 0x20604087cd018e 0x1f5c3fe89ad0aa9 0xcc01a83730102))) (q (q (w 0x1b0c4564033818e 0x2062708d6a806b 0x27e25684b31659 0x2cb2051c3cb1249) (w 0x2e4a063c4d709c2 0x15c418740fd81aa 0x4645be410d8a5e 0x60e0498157028e)) (q (w 0x2bd20c9c5d31311 0x2bd20cec4d909c6 0x101a0e7c4ef09d2 0x109442540a5814a) (w 0x974053840683c7 0x292053c8250bca 0x73c55540a5809a 0x270a0fbc085039f))))))) (q (q (q (q (q (q (w 0x19bc08482a70242 0x23457a821b0e96 0x20c3d080950126 0x4260fb807d010a) (w 0x78c40884c5014d 0x12402a8053100a 0x34c57a874b01da 0x52408281010436)) (q (w 0x1e8408481470df2 0x1f4042808302ae 0x34fc402405383ee 0x109402c881101da) (w 0x92c05280b107ea 0x1f9c10d8e8d04a2 0x1e846ce882503ce 0x2960768aaa80b3))) (q (q (w 0x79c02c821311ca 0x50a02cc7a11b3a 0x16457a8105014a 0x14c0fb808502ae) (w 0x39c55540598106 0x1643a581010286 0x1660fb807d02ae 0xc14065811f0931)) (q (w 0x86c3a584470612 0x24c046813715ea 0x14c02c813b012a 0x20c042807d03ee) (w 0x7a441140538f42 0x2db425880599022 0x86c17f83090252 0x24c02981570f42)))) (q (q (q (w 0x36c402c40a5827e 0x29e06680330962 0xfc437484cb1625 0x33045d1883f0d3e) (w 0x1954188891d0952 0x396c09488251046 0x874053894b1162 0x55c57a847f014a)) (q (w 0x4fc04a810100a6 0x29606680330186 0xbfc10d8237050d 0x29e6d8842b0252) (w 0x28c2061c1e90065 0x20440618823064e 0x1e8406680a5014e 0x254080805302ae))) (q (q (w 0x16401940a58126 0x25041938db1014f 0x24c0528123024a 0x14c0ab87a1012a) (w 0xfdc57a40a58202 0x8b424580af07a6 0x30e3d08123024a 0x32e0ab81cf0285)) (q (w 0x32c25a84b9014d 0x2044215819c814f 0x2a4057805b0e7e 0x3340538129045a) (w 0x1e8405281430186 0x296080805302ae 0x2042053c4251b61 0x2bc02d80a7155a))))) (q (q (q (q (w 0x2f44bc81250152 0x294069813b027a 0x40402981570f42 0x29e0a98ad6814b) (w 0x36c404a84e3028d 0x4944028df91022 0x39405e80e70fce 0x294080805302ae)) (q (w 0x204426f8aaa8187 0xc9c019882303d2 0x5140a080931282 0x4040ab87a10186) (w 0x12e402c40c3814a 0xcc04a8af51b62 0x219c0a281410916 0x29406180c50252))) (q (q (w 0x16602981570202 0x29621685a907c5 0x32d428888cb05e9 0x2aac15e80490936) (w 0x40c44c891d0066 0x5240a1822d022e 0x19cc3d0804900e2 0x2bc055819d0936)) (q (w 0x12d457a8095084a 0x2712061c159095e 0x237408e80ef05ea 0x25e43a58073028e) (w 0x2ac3d0819d015e 0x2bd404a8159084a 0x31602984af096a 0xbd4465833d0d89)))) (q (q (q (w 0x271408181351456 0xcc062822d0246 0x1cc02e8805123a 0x126c3a580270052) (w 0x25e405584b71046 0x2540298425015e 0x12d40ce84af15ea 0x14c06187a102b2)) (q (w 0x1df4061c4b71046 0x1f405640c5829e 0x32e14c8ede815b 0x2db2084c4e70891) (w 0x3214123411f89b2 0x48612185cd035a 0x4ee32584e71885 0x10e209ecb411581))) (q (q (w 0x113a09fc0f101d2 0x13744f4419d9bbe 0x78e1ef85ba839f 0xaca0fbc3170dd1) (w 0xc7c1bf8213844e 0x91e02e88028487 0x2e0c2f5840512dd 0x368c1a342878412)) (q (w 0x7a441a42a79c96 0xbbe1fc843085c7 0x3a180c4eb14b9 0x18645d1430586d6) (w 0xc5e5a68e128613 0x149a1b5c3d705dd 0x3b460043d78856 0xc7438543dd8ece)))))) (q (q (q (q (q (w 0xc2618482ae87c3 0xfd61c284ef08f1 0x25ba1fbc4bf1045 0x12bc0074405812a) (w 0x35dc6974415896a 0x17541c2828a888f 0x117e0ac81468893 0x254a23bc56d0dd1)) (q (w 0xc340fb449189e2 0xb3c06582d283ef 0xe7e1c1839e8197 0x3c00a801912cd) (w 0xc6c20b44998966 0x131602c84388977 0x51a270c1c71319 0x22fa293c093067e))) (q (q (w 0x149c2bcc8611282 0x15e22ddc0cd0202 0x15e633581051942 0x149c091808310c1) (w 0x10546d883508bab 0x17b60078e6e8bd7 0x2504194832309c1 0x5451a44e18026)) (q (w 0x198664b87148c0f 0x12d46d884af0c0d 0x1b8e3b288048d4f 0xf5a303c0190c0d) (w 0x10ac5f843d782ba 0x1c4e2528a1e8df3 0x2a7c092807d0869 0x197443544358012)))) (q (q (q (w 0x15ac1c785668e63 0x1db600a85ec871f 0x1dce5c28b67143d 0x181a3c7c5c51a41) (w 0xb3a3cfc4b10972 0x325c46747a18e2e 0x35406c8a1c8f6f 0x1ecc22947cd81ea)) (q (w 0x1c1c2e386a306be 0x5f43e683130686 0x5f614882b102fe 0x6841a4823d1c01) (w 0x68463647cd8aa2 0x1f4e21585228fa3 0x14843d784d70c0d 0xfcc67947d587ae))) (q (q (w 0x20121f9c6250e1a 0xf1c0ef470d89be 0x324a0efc5fb0bfe 0x23043ba47d786ae) (w 0x6a460447db8fda 0x1a9c1f1872a8fbb 0x9340598095045e 0x37ca3efc1570156)) (q (w 0x381a3fdc77112ae 0x19c23fec44309d2 0x130465746718606 0x20ee20c8e050a02) (w 0x1ac430786551229 0x212e5118032908b 0x393a42dc4f31ad9 0x39c3a344f389e6))))) (q (q (q (q (w 0x217646f872a81cf 0x187430d85350561 0x12f4060869a8563 0x131c20c8507094a) (w 0x2ec0698b4d0982 0x1ee43298eeb0172 0x2d3c07d80670e2e 0x2e634c897301ea)) (q (w 0x2cc2168ef10e55 0x2e43e382811612 0x1ee432982110106 0x255c069871702ae) (w 0x3ec07a805b00ce 0x25cc25e84f70f16 0x3b4205ccb4f0d32 0x20c4b780a9009a))) (q (q (w 0x10441cc4535990e 0x2ecc1ce805f0816 0x1a8234dc35f1d02 0xe243a344f989f2) (w 0x3ab2441c8df147e 0x14bc774854d1336 0x33c2456c5af0c86 0x17c4568357170a)) (q (w 0x220c01980fb00ce 0x1f2446f852f0e56 0xe2c34d84a50f82 0x126c0a984f7070a) (w 0x220e22b8373125a 0x141c208840b1d65 0x134a441c1531106 0x22b60a9854f0172)))) (q (q (q (w 0x14a41ab890d0a69 0x52456185811b3a 0x2e406988ad0f96 0x321c3c580f517c2) (w 0x153c3fd815700ba 0x190c44187c302a6 0xdcc25e869b0f82 0x344c058469b8f92)) (q (w 0x321c02d88ad82ae 0x10241b987fb1106 0x3ec0a9869b0a0a 0x97c29a469b82a6) (w 0x5243e58d9d0696 0x1e2c49681570172 0xdcc3fd8883190e 0x54c07a80d3097a))) (q (q (w 0x1d6c22e859c8173 0x1c2c37e87171a9e 0x3aa420584110dd2 0x287c2838a851562) (w 0x54c05080f50172 0x1a6c39f805f00ce 0x2861b988830f86 0x28428284091159)) (q (w 0xdcc3fd873f00b6 0x2864418c8702a6 0x2e62ed8c210d65 0x52234dc4f11691) (w 0x2e72087c14b021e 0x1caa0a5c3b909ce 0x140a39fc48b09de 0x137c22b449f893e)))))))) (q (q (q (q (q (q (q (w 0x56c7308049021e 0xbd415f47fb811a 0x32a419e86290c7e 0x191431b86949107) (w 0x220c1a086c51866 0x148c11780d108f6 0x3bec12588990a3e 0x40c51587fb0272)) (q (w 0x1340048011022e 0x56c7308049015e 0x1caa068c78b011a 0x4a465c84b509c6) (w 0x3984024846d01a2 0x284a068c15b011a 0xcf424941398c4a 0x171c54685fc8497))) (q (q (w 0x1fee11389f88683 0x11ea441c01f01f5 0xe92456c52309be 0xca458c0a30826) (w 0x65401943298652 0x6260c48032832b 0xca15fc2bf0065 0xb1c01942c38586)) (q (w 0xbb61768032858f 0xca160c2c10065 0xaf401942c5858a 0x219e4338032857b) (w 0xca41ec83d0065 0x33401940cf819e 0xae615c8032819b 0xca322c6450065)))) (q (q (q (w 0xadc01946478c8e 0x63e0c78032856f 0xca178c2f10065 0xa7c019429d853a) (w 0xc8e1918032853f 0xca192c3250065 0x65c01941918322 0x66e0cd8032832f)) (q (w 0xbca17bc2a905ed 0xad401942f38552 0xcb61968032856b 0xca195c32b0065) (w 0x225c01948a39146 0x22fe4958032912f 0xca465c2a91269 0x250401948d991ea))) (q (q (w 0x23d64e2803291d7 0xca46ac8d50065 0x27c4019490d93de 0x247e4f580329237) (w 0xca492c9d50065 0x28fc019492b93ae 0x67e0cf8032926b 0xca49dcb310065)) (q (w 0x2ad401949419656 0x25265488032928f 0xca4a5cb4b0065 0x22e4019495d95aa) (w 0x8ce11980329173 0xca4b0cb790065 0x24c401949679796 0x25a65ee80329263))))) (q (q (q (q (w 0xca4b9cc750065 0x318c01949799622 0x26266748032930b 0xca4c6ccf90065) (w 0x27cc01947c58f8a 0x20c64188032931f 0xca4c9cd070065 0x1eec019499b9a52)) (q (w 0x37e06f80328f77 0xca3c9c7930065 0x1e8c019486190c2 0x6d60da80328f47) (w 0xca443c8870065 0x223c019499d9b4e 0x269e5128032911f 0xca3d3c7a70065))) (q (q (w 0x2d0c01949a99c32 0x24fe154893e937b 0x1a2221fc43f0065 0x224c01946898552) (w 0x22ee45d80329127 0xca28ec51d0065 0x1b7c01946858d0a 0xe261c480328dbf)) (q (w 0xca187c30f0065 0xcc40194107820e 0xa8615080328663 0x2762012c0250065) (w 0xaa408549c38552 0xaa648280328217 0xca482cb770065 0x2d6401948bd917a)))) (q (q (q (w 0x27566408032938b 0xca086c10d0065 0x15e401945bb8b76 0x17562ea80328af3) (w 0xca270c4e10065 0x7c4a740338f22 0x9c40ee40218042 0x275e1f8886a8f23)) (q (w 0x276632b869f107e 0x214642888010745 0xaca4f5c35f1009 0x274c2a449ef9bb2) (w 0x17f41d186270342 0x76c1ab81710b12 0x1e444f2841d1362 0x17bc138806d1372))) (q (q (w 0x26d41d1406d83a2 0x33840fb479183b6 0xaca0fbc6570702 0x3943b049b582e6) (w 0xf442a449b981d6 0x1ada4e9c5a50c26 0x1d6632486bb0eb2 0x18d431d8b1d0515)) (q (w 0x13b475385df1142 0xa7c320428b870a 0xd945b144ed8cda 0x162c1c08ddf0dd2) (w 0x23ac4c588609143 0xa7c19182c49317 0x24ae495854a8647 0x23aa1f0c31507c1)))))) (q (q (q (q (q (w 0x1b62293c5d50a4e 0x35f22eacbe300c2 0x27962c58593050a 0x135e26b84af0775) (w 0x20b440e85951051 0x3a042ce45959056 0x1c246a787510db2 0xa5c20f89a30dae)) (q (w 0xb4c1678553035e 0x20fc524887d0b9a 0x27ce0ac8caa93e3 0x1ac24fbc1010871) (w 0x2836325866b09ce 0x2c540378a9b1511 0xc2c1f8831d062a 0x47a507c83f10fa))) (q (q (w 0x103477c4a138886 0xe841ce84a1087a 0xb0a50cc45308a2 0x1332511c6230c66) (w 0x11e2266c7050e82 0x1612285c4750a16 0xd22512c35f15e2 0x28c671d82af0632)) (q (w 0x19fc5d183cf0b39 0x33dc4064a358636 0x2f6251ec3110636 0x9144714a3f82e2) (w 0x187454580be948f 0xacc157817302ee 0x295643c87ee94a7 0x152202ac0551d21)))) (q (q (q (w 0x2cba52bc5a7032e 0x1a042a44a5d8c5e 0x1ace45286b28d03 0x15062a08c311291) (w 0x2ffa52fc62319e5 0x65c4304a6b8d82 0xb1253bc8eb058a 0x2a2e1948a89832a)) (q (w 0x2c4a24fc4c1093d 0x28ce33c8e051466 0x17ea548c0470361 0x1f221e6c26b079a) (w 0xabc1964a9f907e 0x1a7467386190622 0x2ab477989a2955b 0x190c0a98a4d198e))) (q (q (w 0x1f1c54f8ad90b46 0x33f45d44aad916e 0x190c2d18aad0f7e 0x2a7e45b87c7153e) (w 0x1f2c6288cfb0f91 0x2e6a556ce47153e 0x190c35f864b09ba 0x3a1a55ac78b08ae)) (q (w 0x5743b88957083a 0x15f473d8523029a 0x1f1c5b786350c6e 0x2ade1d784dd0c96) (w 0x137455b84291b51 0x110c7434ab78aa2 0x2040a784090e56 0x5643b889570a46))))) (q (q (q (q (w 0x255e26e864b0776 0x13746d484250ea5 0x255c084872b1583 0x255e3258551156e) (w 0x2c8a37cc6f90ea5 0xd1255bc6e91bbe 0xd12568cd170bee 0x2ada56ac7c704ca)) (q (w 0x27ea568c3c315a2 0x164c1358d9d0caa 0x2b422c9c21d1216 0x192c3e3859315aa) (w 0x34419849fb8f16 0x2b46188831b025a 0x21426e840d13f6 0x1f1c3e48e210ee2))) (q (q (w 0x2ab43df8ab50d82 0x345a4fdca9f0f96 0xddc1f18ab70b12 0xf0c1d283a306ae) (w 0x24c4b3898a95b7 0x17c0558e61017e 0x2b5456d805b00ce 0x2144fd8ad10b26)) (q (w 0x146428b8e210ee2 0x1374325878b0df2 0x255c36087c70f92 0x1f2c55687bf156a) (w 0x315c05946f9953e 0x15244e1854093f7 0x254401580270a96 0x18ec285454180ea)))) (q (q (q (w 0x24024804d1b72 0x226423140498a82 0x155405885bd041a 0x1362a88373190e) (w 0x13428580ed01cd 0x152431a863b0a52 0xc403e89ab11a6 0x147c2be804913f6)) (q (w 0x1dc40ae84dd0c96 0x255c36087c71182 0x1caa073c551156a 0x83628b84250296) (w 0x192c460877101ce 0x255c2a886c10f8e 0x836325820c81cf 0x3b417a888f0e8d))) (q (q (w 0x14a4026850b027e 0x234c2a486350c76 0x192c018807d1356 0x15442be820d02ba) (w 0x34ac2a4404d8d82 0x934096822b045e 0x15f4024804d0166 0x192c0ae820d0a3e)) (q (w 0x15444ab86c109ba 0x1f24073831b0622 0x1f2c37c8753156a 0x12655687bf153e) (w 0x13618d87d71169 0x38843b883bb0afa 0x154426e80490c8e 0x2ab43df8ab50f92))))))) (q (q (q (q (q (q (w 0x12622b8a9f0f96 0x115c073c66b1425 0x38842158770827f 0x2b0439581590a46) (w 0x4fe22b84dd027e 0x3dc11e8c8b196d 0xf8c02d88610b12 0xd5c1b087df0dbe)) (q (w 0x2ad43e4852f0f16 0x83621580850766 0x162407686850e8d 0x10dc1b9867d0a16) (w 0x8342288a190c2e 0x164c09f84c90a5e 0x24d43c5864f09ba 0x2142158ad108ae))) (q (q (w 0x5643e38e210ee2 0x8363dc8ab50f92 0x26c2f284251615 0x1e2c2bc898b0e56) (w 0x342126c15909ba 0x32e427085170226 0x3b41c5808d12a6 0x8341268331019e)) (q (w 0x115c26e852f0f16 0x303c7108771027e 0x34655a87c90f72 0x4fe157828f16a1) (w 0x344012831b05ee 0x34622b8ab50f92 0x1e3a106ccc1156d 0x83456c86791486)))) (q (q (q (w 0x90c2e385c503ee 0x113a106c8770992 0x22ac37484ab179e 0x2b6418c8b570e6a) (w 0xd642098b888487 0x2d5c3908243074e 0x354456c805d0632 0x90c46382ae8487)) (q (w 0x13dc3e18025041a 0x10c2e28cee841b 0x1a8c4248a490cba 0x1f2c35088c910b2) (w 0x85c1bf42438f72 0x1f2c1068242842f 0x1243e187c701a2 0x1f4067812c841b))) (q (q (w 0x83469e87be849b 0xc9c504420d8f8e 0x140c2828b7d09f2 0x1efc0a881530ee2) (w 0x224a1d3c7cb0f16 0x22a401a810b049e 0x14bc2b88e7b0d86 0x55c1d340358c86)) (q (w 0xd43df81510ee2 0xc401b836f1cf6 0x31442d18e631af2 0x15c4297878b0c86) (w 0xd602487c3041a 0x278c36087f50e55 0x1ef42f485710ba6 0x20fc3e5410b80ba))))) (q (q (q (q (w 0x1f2467d87bf0216 0x1243e1820d006a 0x2dd41f48d64806b 0x2744024c54f1562) (w 0x42e252871302a6 0x31c2106c87d0f95 0x17e41a1858911de 0x1f1c20c8a7d0a0e)) (q (w 0x7a4323820d0ba6 0x16f43e484a50a5e 0x1f240f48024849f 0x19ec57f87ca874f) (w 0x24dc3e343b391ee 0x16242a282a906ae 0x9440f486470766 0x159c1b983a71cfe))) (q (q (w 0xd425e824f0aca 0x1f24252864f0a5e 0x88c53e859a849f 0xf0c3818a410ea2) (w 0x15142a3803706de 0x254a1d3c5330b12 0xdc27b83b388fa 0x1f1c2d185451cc6)) (q (w 0x19cc26083a71dc2 0x131c12786430a5e 0x16f43c58035097a 0x3ab434488d4874f) (w 0x1f1c20c85f90b12 0x1f2c2e985e11736 0x12f43c585bd074e 0x13dc327852f006a)))) (q (q (q (w 0xeca1d3c24f0c86 0x1e2c2a28547006e 0xd42978643097a 0x1ee21d9c4f7049e) (w 0xa3c10d815f059a 0x1cac24786670ffa 0x6841d985b10b5e 0xe9c2b28567070a)) (q (w 0x14bc3c5824f0c86 0x1bfc395424f8c9e 0xe9e327852f0b5e 0x107c43e838113ad) (w 0x115401a83a70f92 0x3443e543a78b12 0x6843dc87bf074e 0x21f42e381f6874f))) (q (q (w 0x23b439541f7883e 0x1e2c2d885af0436 0x17e21d9c64f0a5e 0x363c266441f881a) (w 0x1f241c084c903ee 0xe9c012815f0766 0x93c22a80350f8e 0x15941c283730ace)) (q (w 0x7de2c4864f0a5e 0x14bc0af88ed0435 0x18e408f415f8c9e 0x190424b845e874f) (w 0x72c1288253074e 0x1694395844302be 0x12f43c581f70b4e 0x344412787bf006a)))))) (q (q (q (q (q (w 0x14bc2b38565070a 0x16c735415f8c9e 0x1f1c1ce83a1083a 0x72c4f0824904a6) (w 0x15941b985671a22 0x7dc4a7802483ef 0xc40b880371c62 0x57c2a2854706ae)) (q (w 0x1b5201bc64f0a5e 0x1343e4415f8e5a 0xde01b86470c86 0xdc2de86990419) (w 0x92632181f78f92 0xe9e3e585d301a1 0xdc12787bf0492 0x117e49f8c4c8493))) (q (q (w 0x151c1ab8171129d 0xd6c2fc44638a8a 0x1f1c5f084630b12 0xd402687c908be) (w 0x93c3df852f08aa 0x92612480370b7a 0x29bc3e683cd0f8d 0x186432a80d9059a)) (q (w 0x2c0c297869f1976 0x193c3dc8ab50f96 0xdc2de824f0f7e 0xe9c0fb8249004a) (w 0xde12787bf006e 0x7de01b857101a1 0x11f40a9892108e1 0x12f42ae81f70f7e)))) (q (q (q (w 0x7de3e58037006a 0x28423889c70add 0x3443df875908fa 0x193c2978035097a) (w 0x7dc3e580370ae2 0x7de650887a81a3 0x926238856118d5 0x125436b823d0765)) (q (w 0xc4418c83130dde 0x72415780db0f92 0xa3c31c862b003a 0x15846d782eb0e8e) (w 0x1544299838b070a 0x1f22127c0250c9e 0x22bc0e281c910f6 0x92412784790c6e))) (q (q (w 0x12f42a880d10c9e 0xdc01a80250f16 0x92601282f701de 0x256c71182bb0ee1) (w 0x3bc1048339038a 0x2f1c3e486431b42 0x1e2c12487bf0d92 0x15c43e38035097a)) (q (w 0x940688699006e 0xfc2f883a28493 0x13244858349025e 0x123c1c48952825f) (w 0xe14233812f0f92 0xa5c0d0856f06e6 0x16f41f88647051e 0x215c16782d30996))))) (q (q (q (q (w 0x1e2c0698cbb10be 0x14bc2a88035097a 0xdc2b887c70c9e 0x4be12487b901a2) (w 0xe243a382f51351 0x123c2b7838b070a 0xb4c2de828f0342 0x14bc65d885f059e)) (q (w 0x34412487b90c9e 0x9442b7424f8c86 0x2340a488e504b2 0x1dc40ad89d50716) (w 0x12f416f87d90f7e 0x193c2978551006a 0x1ee401b85710f8e 0x34434c8249025e))) (q (q (w 0x195465386c8825f 0x366c2658da10b12 0xabc5188311047a 0xa4402186430d32) (w 0x1f24127812f11c6 0x15c43e385510f16 0x34412487b9006e 0xfc418a8432825f)) (q (w 0x834230890b0996 0xd409784c90cae 0x1a6401b85710f8e 0x1c6c5c4403781a2) (w 0x4be1ac845281a3 0x3b846908caf0946 0x16fc20c84c1098e 0x88c103420d8f86)))) (q (q (q (w 0x104c3a085fd0bf2 0x16fc22a886b099e 0x93e244869e8493 0xdc3e185bf006a) (w 0x16fc127824884b3 0x1f0c2998035041a 0x26b4561420d806e 0x1f0c2df8035041a)) (q (w 0x58c3e1420d806e 0xd04656821482c7 0x1f0c2df84190493 0x9262df8248849f) (w 0xfa4209825910d5 0x93c3e184550492 0xd401b8163041a 0x1a5411f871882c7))) (q (q (w 0x195410a86430b46 0x1f1c43e869f0f92 0xdc3e185cd02c6 0x93e7778346841b) (w 0x13dc23e80a108dd 0x96625e86370c5a 0xd412c80a70d29 0x58c3e385a30c86)) (q (w 0x1efc47c8752814f 0x1f1c01a84bd014e 0x354c22940a782c6 0x268c34f425991ee) (w 0x96425484810577 0xc5418e83e10eb6 0x195c35742598cae 0x2e541f88b028683))))))))) (q (q (q (q (q (q (q (q (w 0x12a41a0835b9626 0x9641bf865910ca 0x58c10680a70f92 0xdc3e180350a66) (w 0x2a3411f8214814f 0x127425184d282c7 0x8565f084d2841b 0x1f2410a841113a1)) (q (w 0x8560538455006a 0x8546288a1f0f8d 0xd410680a70f96 0x37ea106c0a708aa) (w 0x2efc2c085f90a52 0x190c62887c70afa 0x29c3e580370f86 0x834205803507e2))) (q (q (w 0x8544e887c8842b 0x29b2106c20d0816 0x255c36087c70afa 0x8343df80a70f96) (w 0xfc42aa852907d2 0xd42c0835707da 0x191a10ac0370f86 0x155430e821511fa)) (q (w 0x2ad43e480370f86 0x29c3e5820d0f7e 0x85601a83ed07e2 0x22d432c83590999) (w 0xd44ab86470636 0x1efc55a87c908aa 0x85405387cb041a 0x133201bc0370f86)))) (q (q (q (w 0x1b043e384c917c2 0xd422a8215006e 0x8343df8ab50f92 0xd622b80a70f96) (w 0x126c01bc03b1a29 0x36dc5e040a787ca 0xa7c4a4821b0622 0x66c16386330c72)) (q (w 0x259c106c747123e 0x1e2c17a8935014e 0x191c25a84af0e56 0x126c25b87c91196) (w 0x29e02e87bd006a 0x1f2c32a85e50d61 0xc4447588650cfe 0xdc4b342158f16))) (q (q (w 0x9662e6887c847f 0x194c22280e908f1 0xd0401b87468683 0x194c10a89490336) (w 0x1ef426d8647014e 0xf94465823f00ba 0x1f2425a84af0e56 0xd4288849b096e)) (q (w 0x66c49a8746806f 0x11941c382151292 0x136c3238511006e 0x232c11f805d0f7a) (w 0x12d4257872b07ca 0xd424d84b70f92 0x19542f28cec806f 0xca4432867f0f96))))) (q (q (q (q (w 0x66c4a4831111d6 0x191c3c58cdb0e8e 0x29e01a849b1196 0x29c17a89350419) (w 0x126c46586470f16 0x8fc01b8c0d006a 0xf9402e87bd09b6 0x232c25a84af0e56)) (q (w 0xd424d84b70f92 0x10ec1ac8bd2806f 0x113c2298023030a 0x10c42f40a78daa) (w 0xa24519420d91c6 0x23dc1148153143e 0xd424d853310ca 0x29da10ac0370f7e))) (q (q (w 0x1c2c3dc823d053a 0x2a145908d650216 0x102c2088ab1047e 0x54c50f86470a0e) (w 0x1e2c10a87cb1196 0x1efc01a849b0a66 0x1eac3e3410b806e 0x12c425c872b1542)) (q (w 0x1f2401b87bf006a 0x856085805d0f7a 0x17e453e8223014d 0x126c29987c30b7e) (w 0x8543e58419006a 0x39ca053c0370f7e 0x30cc36483270b62 0x1ee407781c51b06)))) (q (q (q (w 0x16f42b781a111c6 0xe14327812f1076 0x12f40a680a70a5e 0x17bc20c85010a0e) (w 0x1efc24d85330f16 0x190c02e87bd006e 0x1cac1f282150f96 0x1f2401a84b10972)) (q (w 0x29c43de40a78216 0x126c28084bd00ba 0x28401b87bf006a 0x1ee407780370f7e) (w 0x1cac1f28d15041a 0x1ef43e484b10972 0xd424d810b00ba 0xf9427e8eb2825f))) (q (q (w 0x28420341c58822 0x106c3b884ef012a 0x1ef42de812f0812 0x12c425c872b00ba) (w 0x1efc08587c9006a 0x26bc2aa412f806e 0x71434e86150c2e 0xf941be8d14838b)) (q (w 0x126c25884b90e56 0x156c01f8d148447 0x4bc0e282230746 0xf9401b87bf0936) (w 0x29c3e385e90f86 0xd425884b90e56 0x42c02e87bd0f92 0x3ada053c2150f96)))))) (q (q (q (q (q (w 0x1d1c0cd82c50142 0x11f449a873f181a 0xcb4321805d0f7a 0x1efc70280a7047e) (w 0x126c10a87cb006e 0xd425884b90e56 0x3aca01ac10b0f92 0x129a01bc453078a)) (q (w 0x114c22880c10756 0x84410e8b570e6a 0x2b6412184df01de 0x2f6c3b886990f16) (w 0xd43e084f706be 0x2863e1864f0ce6 0x114c5f0866108a1 0x366c67088a0814f))) (q (q (w 0x162c32b890b1916 0x1efc45b80a08217 0xd7c5998a4b0902 0xd43e0810b0f92) (w 0x354453f886a8143 0x2f7c2c689cb04ca 0x34638280d0825f 0x214c5ef858d0be2)) (q (w 0x1154097865f1606 0x37f2097c0350f82 0x2a4c2ff81c58832 0x1a8a10ac58f04d6) (w 0x28409785c50b02 0x28601a87c106be 0x329c34a87ab0f7d 0x17f2097c32d0c8a)))) (q (q (q (w 0x22d41f78b850686 0x88e20c839d081e 0x3a8440f8dbb0d25 0x88a11fc4b70d7e) (w 0xd8c20c839d0082 0x4bc11f87bf144e 0x16242c587c90cca 0xd43e0835f0f16)) (q (w 0xd7c5ef80a10f96 0x1a6a050c0350f82 0x1af4325878b065e 0x2172097c0a10f8e) (w 0x1af4550812f113e 0x2ee2097c0a10f8e 0x129422942238b02 0x4bc1c4c7c90487))) (q (q (w 0x4be01a87c106be 0xd43e0835f0711 0x18545dd86948713 0x8a429f43a78caa) (w 0x387454b85388453 0x128c22886170c36 0x292c339822908a6 0x185427c8b888453)) (q (w 0x1c1474b85390e36 0x38721d9c4a3152e 0x114c24d83b3074e 0xece3228a4b0ce6) (w 0x34670e84f901a1 0x14e454986150946 0xeca208ca4b1d2e 0x185406843b3844e))))) (q (q (q (q (w 0x14f44538585159e 0x22d419684110766 0xd7c22a8a4b0452 0xe2405080350f82) (w 0x114a068c12f0f96 0xd43e0835f079e 0xd43e0835f17be 0x3cc21d8d2c825f)) (q (w 0x14ac6a588d708a2 0x3dc00f8c8c8453 0x8a6710822908a2 0x14ac09780d10142) (w 0xd43e0835f114e 0xd8c64684508713 0x14ac097835f0712 0x2eca1c4c0350f82))) (q (q (w 0x2e7c000801f0706 0xeb438286f70e36 0xe0e30d8bd90876 0xece1d283e71765) (w 0xe0c1d9801f0409 0x186c5ec8539044e 0xd43e0835f08aa 0x1f046718389025e)) (q (w 0xcb4349412f806a 0x32cc3e043898d86 0x239a20dc12f006a 0x1f24361845f896e) (w 0x1f041af812f0836 0x1efc05087c7006a 0x19e4229403581a2 0xd601a84568143)))) (q (q (q (w 0x181a068c4ad0931 0x12cc2568d1507ca 0x12cc44e412f8936 0x115e2718e2c8837) (w 0x5fc2298add0731 0x1c220bfc35f0562 0x12f46de44658baa 0x382c1d38b290d42)) (q (w 0x11ec322835f096e 0x171405344679556 0x12dc1d3869f0d42 0x202c322867309ee) (w 0x2ca402e8aab06be 0xcb423386bf0d86 0x21e46a5817e814f 0xa44295851506be))) (q (q (w 0x119e106834882ff 0x1e84405817d1651 0xd8c47386c30d7e 0xa4433984f706be) (w 0x29c5558b99096e 0x294434840a780ba 0x1b64153417d8d1e 0x313a247cabd054f)) (q (w 0x70e07881c30672 0x33020dac1b50069 0x126c4224495862a 0x294c4688cce892f) (w 0x1874149829502ee 0x357224cc2af0566 0x364366446b88d6 0x380c37782cf01aa))))))) (q (q (q (q (q (q (w 0x159c6e9856a894f 0x3c1828bb68983 0x136e14884a6899b 0x43a270c05d0ef1) (w 0xf5c303410f809e 0x91c3bc87af1c66 0x5340a9814f08f6 0xd7c47344f98bde)) (q (w 0x202c2d1880509fb 0xd7c20844f989f2 0x1af44018805101e 0x162440586c30b46) (w 0x36cc20c8df48823 0x11441a18c470876 0x162433988b508a6 0x13e420886830d0e))) (q (q (w 0x19745f086a08a03 0xc4c18c8db30dd2 0x231a285cd9b0686 0x33841a2826b0866) (w 0x142c15786190526 0x10ce1ac880f1b36 0x10cc35f81531005 0x14042c484f90822)) (q (w 0x2cb42148e528823 0x1b0c5d686671472 0xd2a219c159096e 0xeb41a383e1151a) (w 0x195c0aa82cb093e 0x806100803482ab 0xd20f2cc9d03c9 0x18fc15f42cb8322)))) (q (q (q (w 0x134c281449f8c52 0x18e416044f98a9e 0x399440845018c4a 0x169c307450b8fca) (w 0xb4c1b987d08a2b 0x260206ec0dd1a62 0x13c4123451f924e 0x14f62e9863518a6)) (q (w 0x14fe27784e919ad 0x1506332864b1321 0x1a7c2aec3f11629 0x200a2bcc619118e) (w 0x2cb22c6c15318b6 0x23aa1efc48b07be 0xa746b882e70372 0x12a44ec448b85e2))) (q (q (w 0x7322c9c4a10b1f 0x8440a48209011a 0x35a22cdc33d09e2 0xeec19845d58126) (w 0xa744174661825a 0x1a1417888748d0b 0x166c1234685853a 0x1dec19e8c490f8a)) (q (w 0x53414e86850f3a 0x166e0a9814f0c9a 0x1a1643088eb1511 0x2622343c0ef048d) (w 0x1b040c489970c4a 0x20f40dc843910c2 0xbc42458d7105ce 0x122e19e864d053a))))) (q (q (q (q (w 0x29ac4f98493001d 0x309a344c4e50d82 0x1a12348c00f08f6 0x300c31286910bca) (w 0x33c00684e5132e 0x97409980788d0b 0x66c43082330136 0x3416281950052)) (q (w 0xe4c2034233819e 0x1e408e8cc31a4a 0x23ac04d825d130e 0x139431286a50466) (w 0x1743b24079801a 0x25243238035018a 0x23ac0438195025a 0x3403c8db710c2))) (q (q (w 0x1a2422c8685019e 0x30b203cc14d09ca 0x1dc01c409b88f6 0x33c04d842b07a2) (w 0x22409682b50112 0xb6c03c800f082a 0x1164067848b053a 0x3ac072884d0d12)) (q (w 0x1a1c272864d01de 0xcf40a681530b36 0x67c09984e08073 0x314c1298625028e) (w 0xb9c4f68bcd12d2 0x122c42680cf0072 0xcf407780eb01ca 0x1a1c326829d09ca)))) (q (q (q (w 0x5340a781530b36 0x1de02e86e28073 0x3bc21f8079806a 0x26e01c8025067a) (w 0x216a0cfc153048d 0x4b416284150c4a 0x40421c8087032a 0x5146c188eb0662)) (q (w 0x3124272816b0326 0xa7419e83791bc2 0x26c0a681458c9a 0x13c43b241938072) (w 0xb14312805d15f2 0x33c12681950972 0x20c66b88670ed6 0x54c3bd881109e6))) (q (q (w 0x5ac43088eb029e 0xde46f08c490602 0x53414e8193067a 0x26c06f8035004a) (w 0x393427040398072 0x1d840a78029005e 0x53407580e500ba 0x37e25e883e8137)) (q (w 0x26a072c14d1402 0xc4447580e5137e 0x221c511899d1e0e 0xe459486231146) (w 0x1744dc409b8ca6 0x44c2158e6081cb 0x12c46e8141002a 0x18c4316811f05c2)))))) (q (q (q (q (q (w 0x24c403c4193811a 0x64c17281e71082 0x2134009814f09c2 0x26c06780cd01ca) (w 0x48a03cc14d0ca6 0x26e03e88f50266 0x23ac4d98b7d1015 0x195c176809b0622)) (q (w 0x1f44028f0703ce 0x33c48f88d9058e 0x398204dc79b053a 0x20c3d187610096) (w 0xbac48d81e711d6 0x1e6c04d89b905da 0x11b2025c29d00ba 0x1743b089b9011a))) (q (q (w 0x148436289a911b2 0x181c353847b09b2 0x12c212842b085e 0x1e40a68b2909c2) (w 0x2b12025c039029e 0x23cc45f803502e2 0xb1c6ee8c330c52 0x246c0d081e711d6)) (q (w 0x24d472288bd05da 0x1e402580ef09be 0x54c3bd404b853a 0xa0477e881680f3) (w 0x1dac3f98a0b1026 0xb1c04181531036 0x22f417681a103ce 0x194c07789351c8a)))) (q (q (q (w 0x1e401c814d053a 0x12c0cf804b029e 0x10ac35384348097 0x1f459e8b65084a) (w 0x133a04dc093019e 0x28c56641238752 0x17540a441938b2e 0xca0cfc0ef189e)) (q (w 0x2fd44b986350afa 0x41c26f864505e2 0xe22019c29d03ce 0x101a083c4b70b56) (w 0x10242de8099070e 0x34d42fd86070662 0x9bc2c485b519ba 0x942bf423391be))) (q (q (w 0xbc442987a50ace 0x195431a82d505b2 0x27540418ea2856b 0x237c083878714d2) (w 0x18dc619899f056a 0x137c104814f029a 0xad60258039020e 0x53415a8233194d)) (q (w 0xcb432282f1006a 0x137c0258107096e 0x195442988068467 0x174371887b004a) (w 0xbc401a82331652 0xe410484b70096 0xce01280328467 0x10ec1d9828d1539))))) (q (q (q (q (w 0x2084671835f14ce 0x202c3c1806f0066 0xbc401a823300ba 0x12dc0a9814f0096) (w 0x137c0cf4033820e 0x67e02e880b0f06 0x3ac26f810f189d 0xa744d3833100ee)) (q (w 0x2562087c107006a 0x940cb86350afa 0x41c019810f10f6 0x12c178814d0412) (w 0x16bc6734033896e 0x12f426c805d165a 0x2ca446e895b0b7e 0x19140f384b709c2))) (q (q (w 0xde43d280eb065a 0x67c03b829d03ce 0x79c01a829d06f2 0x49c01789f680ef) (w 0x191419889051292 0x360a017c4b7065a 0x3ac03b84df0386 0x30ca017c29d005e)) (q (w 0x541a8807789be 0x16a40078e9d0032 0xe2451c86370cce 0x534019802f1062) (w 0x53c02582f10072 0x30e43cd402f896e 0x4c0b2805d0036 0x53c0178017001a)))) (q (q (q (w 0x23dc1c0858e805f 0x41e1e482028067 0xcc0838be113b1 0x1ed43d886570d42) (w 0xd44619403388aa 0x43e2f6800f020f 0x4b44ec83110cb1 0x12d41d880cf0112)) (q (w 0x4920cbc83f0786 0x95c06782110106 0x3bc2578105077a 0x2fe2092c4df126a) (w 0x67e19488eb03ce 0x80e0f38bf91b05 0x14442c4857b0c11 0x30cc23988f7070a))) (q (q (w 0x4b431486470936 0x80c0ca80871292 0xedc21180cf033e 0x137c0cb8125021e) (w 0x194c077893508aa 0x27fa087c87d0b7a 0x65626f8099070e 0x10a4045835718c1)) (q (w 0x1db40cbc9d9096a 0x30cc21b8443193a 0x67e32b845509be 0x41400a83c3032d) (w 0x6540cf80510286 0x16f408781c31b06 0x24d4077829d10fa 0x932028c45509be)))))))) (q (q (q (q (q (q (w 0x2c240468075082a 0xa0419489710166 0x137c1088083085e 0x43c0288784821f) (w 0xe40a9802f0066 0xbc401a814d029e 0xcc08787870096 0xbc401a8039029a)) (q (w 0xbc0a9814f0096 0x40406681268067 0x394046814080a3 0x43e028824d109a) (w 0x65642681131de9 0x3ae07588dd0029 0x6540968085109a 0x43c08281031456))) (q (q (w 0x43e028824d085e 0xa0409681950251 0x14408781e70106 0x1902028c42f049a) (w 0x50400c835305ba 0x21400a89db0ce2 0x26c27184d90232 0x9ec0c1809316ca)) (q (w 0xadc19488eb03ce 0x50a04dc42f053a 0xd42087c14705ae 0x40408180eb1c86) (w 0x27fc4b8810f03ce 0x16f425e8e9d012a 0x3c1c594887d107e 0x26c02884af096a)))) (q (q (q (w 0x534025802f085e 0x53c27080390066 0xce0198e950066 0x20dc41285131059) (w 0x23409240519072 0x41426c8c83021e 0xf5c21588ac8137 0x594353809b0c0e)) (q (w 0x23dc29b80c48137 0xd448c86b90936 0x3ac3ff805081d7 0xdcc1c2803503ba) (w 0x252431486471866 0x84412f822b00b6 0x45c23d80af0156 0x43c292811d0236))) (q (q (w 0x138c04a8457084a 0x594178814d0136 0xbc01980390d8a 0x943be40518096) (w 0x154c29b809b8efe 0x2b9465f8c351a6a 0x102406f852281d7 0x1a9c2f18e6d01d6)) (q (w 0xbc3c286c5029a 0xcc3c182f1006a 0x53c02880390f0e 0x146c47b40eb8096) (w 0x53420485230936 0x16fc2c5809a8203 0x138c0808c351a6a 0x1e0c3c3878501d6))))) (q (q (q (q (w 0xbc01986c500a2 0x12c17880350072 0x299c408402f829e 0x16fc2f88813004a) (w 0xce1788817006a 0xcb434786550d3d 0x21f440c40518c8a 0x1b242c4803300a2)) (q (w 0x54c01780391036 0x85437440338096 0xa346258ad91156 0x94408810b00ba) (w 0x366c2ff89f91026 0x205c13780331b66 0xe440d82f1006a 0xce0a9804b005e))) (q (q (w 0x21412683710149 0x842028c32d0972 0x14429f8cd71a02 0x258a028c79d11be) (w 0x14401288130b96 0x1a84424865d1032 0x53441f82470d46 0xe440d814f00f2)) (q (w 0x1460198153005e 0xae466b84b918fd 0x20c140823b1612 0x237c10882090b56) (w 0x26e3ce832d048e 0x210c216810519ad 0x162411d8a8f0572 0x2c24194865711ee)))) (q (q (q (w 0x3ae0a682810106 0x23400a842d12e1 0x934094876b020a 0xa0458480eb0936) (w 0x24d410883290106 0x26c40c86c70f3a 0x1e40198051097a 0xe440d814d029e)) (q (w 0x91c0a9804b005e 0x106a017c153005e 0x199443f40338d86 0x12e77583a28073) (w 0x54c5de85891299 0x17bc322832d1d5a 0x14602e841909ee 0xfc4132835f0d59))) (q (q (w 0x134c18987a9170a 0x14146338d37062e 0x26e02e841902a6 0x185c02f80671b21) (w 0x26a075c451144e 0x40e24e84a3094a 0x24bc0db80470f01 0x1e4c64f803500de)) (q (w 0xd5c491835f06c2 0x1bdc380871d1712 0x16fc56f87290fd2 0x106477085ff0b8a) (w 0x11e24e84a300ba 0x6440cd83dd0af9 0xd5c49181390a8a 0x191434a86370c6a)))))) (w 0x217 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,220453289377796),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(16,3556843525),(18,127008962437172),(22,42374010715946587046437488984683856004),(23,12281348129),(24,1613965),(25,1139543211977056444),(26,1376296),(27,50582971334688),(28,9445881522748867059900),(35,450648561864101787290248331316),(36,2535578529251983314783560406589472),(37,218258427396114),(38,127558717775925),(40,626464155447569690368619937844),(41,125354057506916),(42,9076694405056833142919),(44,1026901538876981348),(46,87),(48,26391030841351),(50,55528558764037),(54,1108011409998159889),(59,1013428127752831159),(60,123154966257680),(61,633901773380108981307044020374),(64,77380661380305079072579744),(69,8892321549808993599661),(77,4575301490370216034357),(79,9335065932723589333078),(80,68726792159293),(81,68727664648261),(82,76473450412173454421926028),(83,1139536065151549495),(86,7674638247921714266245),(91,155037179535383),(92,633902378359595188228338614447),(95,2213848004917117108228),(96,9076798001589942788176),(97,1026944424930844772),(98,1026944424930476065),(99,9408852910117939150934),(101,247722171512832004),(102,10000425012),(103,10000310324),(104,1139534415615606897),(107,10773348932546904498180),(109,10773348928149529100292),(110,9408924972660919296055),(111,14966317181),(112,5369266181),(114,117660026331268),(115,140202833830103),(117,572019281593204804),(126,255033179546539802133392449540),(128,633893310382394418246206496801),(129,62128917291061),(131,549710364953969887133412933764),(132,77380661402831324217827543),(133,2821370977903056468952098490152801092057350196),(134,1085494519158644788),(136,8191327264450965594153),(143,137454054760658),(144,572013781216280623),(145,12913153249393488019533),(149,1004423675800354956),(151,1139542662221373446),(153,8301732974134400450693),(156,1130533264211607716),(157,1148538315999994006),(158,55531847516192),(159,9408807852679107149877),(162,77077544409605195911315508),(165,9408947489558740271319),(168,6510329873),(170,572025878662987793),(175,68726792036388),(176,69826572509254),(177,572017632728195119),(178,1966243),(179,1148557009375518910),(182,17114833059),(183,140200551833772),(189,450567),(190,633901773896676373164203671724),(191,56631627276341),(192,10773132750418941878276),(194,10773348923201055662084),(195,9335178527112722612397),(196,95119098552372),(199,92919806599220),(201,563017030543646797),(204,8707908163810150654085),(205,125905155432500),(206,4612055356481678458924),(216,17531416839961858464342022),(217,10847144907794660253702),(218,1031427681042202664),(226,558508482442772561),(228,69827377807413),(229,819750800968704134),(230,1035923583082487942),(231,633902378027459205012183679138),(239,279807093676073700546348187692),(241,1135037413527888044),(242,2535603291679657103142894889713708),(243,105015642783906),(244,8389402677),(248,7583793197),(251,5172640922157441513648400490750114),(254,31131795439656287464644612),(256,8560118009300698333224),(258,30527295604833428774658052),(259,216057927548972),(261,89618654216292),(262,3691421703),(263,9335151512112766689501),(264,8191322743263783567505),(265,59927410679853),(267,314474553079665030200849547310),(268,4685981958111276490793),(269,102266259734690),(273,53332488609860),(276,18611281279271508503051512466010079269),(278,105016045478050),(280,604183958513357732669514055828),(284,138554371768461),(287,9408979018055069393058),(289,8389402692),(291,15034138720),(292,572019281995890735),(293,1153061708849963191),(294,8117414157132810461236),(295,368672),(300,69827377815599),(301,508938646683123730),(305,1783487578738401321),(308,13429788191944442880044),(322,161082346160172),(323,76775645059141412754555025),(324,68725986926624),(325,9408884439713444389047),(326,6778658893),(333,68727664844845),(334,12282388532),(335,12550823988),(336,69217939977452939333476404),(339,1955539536991328714756),(340,596759038729724023150615117876),(341,10773348944092581953573),(342,563012079385419817),(344,6778806325),(349,38387896242238706170675244),(350,846777896022474804),(351,9002857885867223318580),(352,9002857885867223187508),(353,9002839868169239298100),(354,9002857882567748780084),(355,101166680678452),(357,125905154768936),(360,74357129228998971589320742),(367,572013234279079976),(369,1135039055009685557),(370,855785096552431766),(375,1080995317242536140),(376,101717107875892),(377,12416630837),(379,12416516149),(380,33539064520742),(384,1148538314254712982),(386,1031444175261311109),(388,68726724984885),(389,572025879669817404),(390,563017031214342189),(391,8892375604550803234868),(395,38387564173826530413551648),(400,4575067281746565644332),(401,1098981124422664244),(402,139100906020916),(403,139100905914530),(404,12684992564),(405,139100905906228),(406,16980090932),(408,131951395651636),(409,9335178530961013309619),(410,1148553160883421371),(413,77379554490089504732913705),(416,999917328065290387),(420,30829748429675369062522886),(423,887298196832829572),(424,896305396087570564),(425,950348591616016516),(426,124804368744580),(429,2576143351179480430227712962314284),(430,74357719601440902302318798),(433,6778429445),(435,5503557637),(436,4697686021),(437,1080995317242536077),(438,15302492357),(439,13691822212),(440,15302434948),(442,9298172442926566744188),(445,5172633493306766826251792895574064),(447,69827377856572),(448,8389492827),(449,2069055869455373662611469236600872),(454,6241796173),(455,42207978933214922353554044360693432480),(456,126457663250566),(460,454906448418226180),(463,807167736395668423811933470726),(467,76473561092628545931092036),(469,1567320846489067599),(470,224306412503116),(472,923326993851793540),(473,55530639360008),(474,68727060881509),(475,932334193106534532),(477,9408924968812025708689),(478,986377388634980484),(479,69826572460119),(480,140754467725365),(486,7584202797),(495,8744761115165628940374),(496,224858516987950),(501,123315045791163794487607340),(505,633902378212016725990781419735),(506,9076838533990616522902),(507,1135032458744864809),(509,7637744768020833730696),(510,16107880560),(512,609136020865056176677292982406),(513,1076479072627450006),(514,7674777876554673553553),(519,490947889955127300),(520,76473302838225805165109281),(522,123709890871429),(523,32989040255017),(527,62129789829199),(537,9335137994716412035158),(540,131951194325124),(544,33852062992223840661471248),(547,2068939489489641863547187101761540),(548,8892375605649576943782),(556,631423777828923345248166854816),(557,1318960),(558,88859848225856477404135430),(559,9445872500146851840053),(560,69827377897532),(561,9003074085041039228981),(562,143617669058218433890434039812),(563,252557299467982552382476451879),(564,14352030798594449965088),(565,631414407583770546413858341030),(568,999917878962077846),(571,37782252641724884092043308),(578,68727060865077),(582,8560329705974398378119),(583,238713322386636806),(584,9408879927867479441540),(585,1153061708849963198),(586,8389091381),(587,42540468488705584999568908849211900029),(588,4169428064408883789865),(591,950362887817560116),(595,3689596541861829607428),(605,68723168157737),(607,6778429481),(608,631423777533779945867128914054),(609,77380661375799829842084023),(610,8855464055819211931748),(612,8389533773),(613,69827176570927),(614,72846340952475784269037701),(616,534855083523314634201018392686),(617,4649007398023202455628),(618,9076811514592278274183),(619,1148550411231912081),(621,450390202863910916),(624,14362476560),(630,77078097897519442973646900),(634,753669),(636,38084742400591768169594912),(637,7583686688),(638,1153060607592538165),(639,8523587675),(640,1130506872912248884),(645,68917036679086797603905577),(646,55531914207237),(650,77380144857962414540718253),(654,7231862344207974834228),(655,9445818464106941358112),(659,631416521395998292612352188468),(662,213861857525859),(664,75566940623003356736667826),(666,8486398587000874860689),(669,2515296119950599907164331102814244),(670,77077913371532461417619552),(671,1008928926507565152),(672,1153061709319880919),(676,1062977070777794724),(679,6510190624),(686,33854018585813373099032620),(687,77078356160945324436471970),(689,42374213577181429352227435052864430230),(692,68726255394893),(694,8389271629),(700,38387527302836038488408108),(704,6375989316),(705,508950742452011053),(706,6778748964),(707,74357719596934553157288071),(710,77380661420831425920942113),(712,122604070346862),(713,572025878596001878),(714,76776087785532471915626588),(716,77380661434351573739995298),(720,37480722248663321169739820),(731,6936754982421592703109),(732,1135039063399170220),(733,77077212084472447358869556),(744,13503521126143398363185),(755,42207857213995476752897974104795234439),(756,1085494519158989007),(757,8302030241950000758918),(769,77078282306397989200248994),(771,131956026753228),(802,16980549684),(803,16443547700),(816,42373706457516890374138312216955371572),(817,1837537925454864445),(826,11073413173),(832,70126147029229946415054908),(837,77078356151924928558661780),(841,1153060608667254972),(843,4026982453),(845,77380661402831872966623394),(851,131956496638158),(853,34155696606866874814832688),(855,8389607469),(857,633902378359595186575514108066),(859,1153061708313116862),(860,138553766936645),(870,213856219611140),(871,5172618633494152180603390147264674),(872,216055242866692),(873,218254266122244),(875,213858904293420),(876,222652312633348),(877,3318039),(878,224851335888900),(880,4612118416224659619918),(881,125358687567913),(883,3173083187703512612868),(884,3320765255823988736044),(885,3186971),(888,3219749),(889,3252517),(891,3350821),(894,3252519),(897,213861052039244),(899,217707194990636),(900,222105241501740),(901,224854020571180),(902,1026944425064693846),(905,8389533793),(906,4575224926977527496780),(907,218256749289476),(908,1548336),(911,3285319),(912,3318087),(914,222657145061452),(915,224307217989731),(916,217709342736460),(919,3318097),(920,38387933104204405648506956),(921,127558852305022),(922,3318109),(923,1157565307067269232),(925,62129789444141),(926,3318111),(930,9003056068993060470933),(933,1026900988382969956),(934,1134987379439861884),(935,1143994578694602878),(939,2990429),(940,77077876509571710413684926),(942,139103590449315),(943,563011532851249193),(944,963850593599782998),(946,117654522871849),(947,819735405523927094),(948,1035908187637710950),(949,1008886589873487968),(951,1040432681274671254),(953,508960088770666528),(955,6644211748),(964,631423777755100336306609701014),(966,1153060607592603709),(967,314474553079813667132507897902),(968,609138438938087785239549386760),(970,59380406329385),(971,454900949786730537),(972,9261373532570816012438),(975,139104328851662),(978,139103657795686),(979,633902378470275646072787583028),(980,62128782958640),(982,1148557008301678808),(985,4575301489820795904048),(987,4169419069855690178564),(989,1026902637650149428),(998,345767763420896643920313983711795510304774),(999,2213848004917117394950),(1001,77379554490089513793355921),(1002,633902377990565719615758139537),(1004,925713),(1005,1080963975791214646),(1006,508963386433019940),(1008,9445872501254350430382),(1013,140204712927415),(1018,77380144857964065217847501),(1019,77075810226508334890238102),(1020,981897982156128310),(1021,4685981958108189401125),(1022,1126020867820282043),(1023,139653278580805),(1024,69827377619015),(1028,37936372719621),(1034,74357830281905344559308966),(1039,1148557008301646014),(1043,6376087620),(1048,1139548160853286964),(1049,441403896880578610),(1055,8523849822),(1058,42540468488705584999568901700238418012),(1059,68726725247044),(1060,8523595859),(1061,9002857885867223064628),(1062,117657543164036),(1063,1071984270166614182),(1064,69827377618952),(1065,69827176570983),(1066,1153061708313116883),(1071,3691421718),(1072,1148513574035144756),(1073,9408839395470833500310),(1076,60480052568134),(1077,3542202753600629358668),(1078,9408807865323961450646),(1079,77380661380308377741394082),(1080,1148519072331514006),(1081,1139548160047939757),(1082,1148519072331612310),(1083,69827377872990),(1084,3691421732),(1086,8523849838),(1088,8389533741),(1089,2483290117),(1090,9408979022453115945148),(1092,30240126795781),(1093,9445872508951536042172),(1094,13691822245),(1096,9408695262688423854230),(1098,77078356151939224693342370),(1099,1153060609606778932),(1100,105015844151461),(1101,1153060607593439420),(1103,1153060609002676412),(1104,37783101282024267278827564),(1106,1148522920622260386),(1107,56631627382820),(1108,9335137996365679403184),(1112,563017031214538760),(1113,9076626847212990808115),(1114,4563894325),(1115,69826572509278),(1116,1153060609606819892),(1117,9408979012556504358964),(1118,7932928714642998607924),(1119,9002857885867558862900),(1120,7583793169),(1121,74357940935341591244529842),(1122,33854018585810625662386222),(1124,69825297047590),(1126,9445881522749001547998),(1127,373841655125557252),(1130,1139514621251829812),(1132,1139511873076502580),(1133,103912238432364),(1135,16980336855),(1136,9335097462319832735908),(1137,3691421734),(1139,9445872497398072770613),(1140,59380406648900),(1141,103915527094324),(1144,30225691379766172011610118),(1147,69827377856604),(1148,1139543211977195665),(1149,405366852047486982),(1151,62128917282848),(1152,633898146676441616215547707565),(1153,9445818464106941382829),(1154,9335065899184054960180),(1155,628949711360505988119847649435),(1156,68723033899040),(1158,633902378470018916152197267508),(1159,31131979925114721805680644),(1160,6778749010),(1161,633902378470253129724186075168),(1162,130300517498972),(1163,1148539963320828054),(1164,4698177577),(1166,8389361717),(1168,1237024),(1169,125356539945014),(1170,1022420481855488052),(1172,15302434981),(1173,604184865318294815094921658420),(1174,6241755206),(1177,68725651243061),(1178,14429610036),(1180,60480052191270),(1181,77078356138423475189858356),(1182,67627213692996),(1184,1148557009375043636),(1185,8389361724),(1186,68725651308604),(1187,9408979020803176939572),(1189,633902378211998707192010391604),(1191,4563836964),(1194,8707709976289488437393),(1197,8191178622027722571921),(1198,77380587498732847335899188),(1199,3691249671),(1200,1148536114828992564),(1202,30240126844950),(1204,1031425481684066356),(1205,1148550411231920273),(1206,55528894308390),(1207,7674638263316085088398),(1208,8892267487368991350926),(1210,113260906021007),(1211,594278926303732231058777817224),(1212,1139543212245655604),(1213,4026867729),(1214,1099005867796832419),(1215,335894),(1216,9445818464106941358256),(1217,3221561382),(1218,140754468692020),(1221,631415917375819353564583698484),(1222,1112492474402897972),(1223,626473526762809309505466318900),(1225,76168451630363331237691444),(1226,827428),(1227,9445881521099733999806),(1228,9003042556540749717573),(1229,9408978988359597080628),(1232,80273342496881),(1234,8191322751510926254246),(1236,139100570148916),(1240,9003092097782495125521),(1242,32988905971753),(1243,56629546901545),(1244,963870935705747542),(1245,62126970707985),(1246,9408979020804250681396),(1248,8389353532),(1250,1130504672546816052),(1252,1148557009375502524),(1254,6912925751),(1255,9076843046387410083975),(1256,8389402704),(1257,77380144830940816575168676),(1260,4686035997458246058060),(1262,9408852906269715513494),(1263,8892371100950437871782),(1265,1148550411634614491),(1266,309519165997400627436425879556),(1267,130300651741244),(1268,77380661380303427321823394),(1269,125358687567941),(1271,4026966021),(1272,38388006963242690490499094),(1273,1153054010859307213),(1274,631425288912419899384035377314),(1276,572019282331623472),(1278,131951059410985),(1281,72846082459336082153635976),(1282,8117414159882596286597),(1283,56631627399206),(1284,9335151509363249086587),(1286,1153061708313092311),(1287,4686036006255144132649),(1288,42540468488704677714836320578067284070),(1290,77380587593330983257538613),(1291,77380661402821424854696098),(1293,454896551270432809),(1294,4169202869032003354628),(1295,7584096348),(1296,6493974569610130817105),(1298,68726255231012),(1300,62128917159968),(1302,91812442480676),(1303,335904),(1306,110016861820450416187842604),(1307,463926292258414633),(1308,9335137992517053178016),(1309,62126433837088),(1310,77379960331966627763953717),(1311,11073790050),(1312,37480722248671019093557292),(1314,3691249683),(1315,61026586763311),(1316,450579),(1317,6510305348),(1318,69825498669088),(1319,9445881522747390746814),(1322,1135007169977425956),(1323,8892375604548789968948),(1324,3221561380),(1325,11073355817),(1326,1148548762098712766),(1327,9039940546092263465166),(1328,8254840870),(1329,9076798002144061571095),(1330,56628540153892),(1331,6778650665),(1332,9371959419221404950654),(1333,1148550411231813822),(1336,1008928376751702166),(1337,572025879736737840),(1338,2751725590),(1340,68725986951200),(1341,572025879736918076),(1342,62129789739056),(1343,794672),(1344,7584096297),(1345,441397847553171511),(1346,8389361723),(1347,9408965508355497582782),(1349,9002812843821622140980),(1350,69827176046639),(1351,77380144848943668266000506),(1352,21460573363691889757585447),(1354,972895731106496695),(1356,37480832969669508069965873),(1357,69822679752751),(1358,33853465129440271045066768),(1360,1148557009375387855),(1361,1153061709319749815),(1362,9408979020803647135934),(1363,37782326469233576784724014),(1364,9298127387684947132540),(1365,15302574180),(1367,1013422626436186257),(1368,68725651120160),(1369,8389435469),(1371,37781809897339221321302060),(1372,56631425687559),(1373,56631627210784),(1374,2751725573),(1375,59380540940324),(1377,56631426277455),(1379,1153061709319692471),(1380,1135029716073300092),(1381,77077913376038260135559344),(1382,59380540940356),(1383,55531578957860),(1385,968378385771675814),(1387,1548320),(1388,8523595835),(1391,224306882388046),(1392,56631627014151),(1393,794665),(1394,5369282601),(1395,572024229395554336),(1396,30239321489415),(1397,37480500878738235000045650),(1398,1004420926618452022),(1399,108312969494662),(1401,6510116881),(1403,454916894853013536),(1404,77078319285472674971369662),(1405,972895727079120967),(1406,55529028624425),(1408,69827176439887),(1409,8523726907),(1410,9408979023553701355727),(1411,56631627259945),(1412,8892262985418631422092),(1414,1085494518219399313),(1415,6494042131851214160008),(1417,33853944789827131569438764),(1418,33854018585804027250196524),(1419,76473450268042321884119185),(1423,9445818460806795624557),(1424,68725987065888),(1426,8389091360),(1427,222105241526313),(1428,17047404670),(1433,6174761028),(1434,76473561164703735578198178),(1436,14160724036),(1437,67103352950408152362049574),(1438,7674638256168252850309),(1439,77078319244940828349309135),(1443,633902378211985201893505482950),(1446,1824027674583752780),(1447,1783495277937418316),(1448,1148536114828992690),(1449,8389042224),(1450,56628540211241),(1453,14462706768234515324934),(1455,70126220933327874010955926),(1456,1135007168165814326),(1460,1144052852273717341),(1463,633902378359595187678180262094),(1464,77078356133924276428005582),(1466,27447975968),(1469,335889),(1472,6493974569610130817159),(1474,53331616104480),(1475,68726255534157),(1476,12027736550504988786756),(1477,463924644199129120),(1478,2147622917),(1479,56628540227631),(1481,255033179546539802133392408580),(1482,33853944789819433645621292),(1484,6778486837),(1485,633902378470275654318923940002),(1487,88255311515560969450618884),(1488,6778748933),(1490,131407076188294),(1491,77380661434357069687218338),(1493,7584186385),(1494,9445872513900143747292),(1495,827484),(1496,68727060865084),(1497,6778568712),(1502,62128917299232),(1503,62129319985231),(1508,9003096605238333579428),(1512,37480832969667857997201445),(1514,277313379838514095941117673481),(1516,6778798116),(1517,7583858705),(1520,778331),(1521,17531453724441157293981700),(1522,15436791910),(1523,110016271317446433922424869),(1524,794646),(1525,549493036112338997),(1526,1153061708514443439),(1529,1112515566226948150),(1531,6778429485),(1533,9445881521099398504670),(1534,14647169684478779080710),(1538,1153061708514320574),(1541,9076798002144061571207),(1543,8389058613),(1544,9076838537839242788999),(1545,9335137996365948010660),(1546,9298172444576438665340),(1547,68727060471849),(1548,180241),(1549,9076798001593970188423),(1550,1130525566757953671),(1551,69827377897575),(1553,56628540252201),(1556,1139534415481462938),(1557,9408852908469007302810),(1559,7584202769),(1561,999917328870719671),(1562,62129789599785),(1563,8892253978219376681096),(1564,1139543211977138321),(1565,9408979023553500029150),(1566,128108541542441),(1567,77380661380308926557970608),(1568,13355491369),(1569,9076798003793396162710),(1570,1108005919353659542),(1571,626473226745130295438434869281),(1573,432397796801888332),(1575,7932955736241568268438),(1576,1148557009375502556),(1577,1148555359906676919),(1578,4575224926977527521358),(1580,9335178535360133562461),(1582,30829748465705265861550086),(1584,8389353540),(1586,8523251547150365376678),(1587,3557138464),(1588,1144032512986611838),(1591,88859848212345678522023942),(1593,55528894382121),(1597,261234070107979794),(1598,131957436235919),(1601,9445746397716005175456),(1602,56628540219439),(1603,15436669071),(1604,68727731888181),(1605,8389492795),(1608,811100),(1610,62129185767501),(1612,9076798003793328914582),(1613,1148538315932745878),(1614,68727664689229),(1616,1148555359436914863),(1618,4612194985113899474950),(1619,9335178535360133865660),(1620,9408852905719624155286),(1621,9445818456959444689056),(1622,62127776063527),(1624,68727664771117),(1625,8389435445),(1627,2140070035821533782020),(1629,69826370789398),(1630,69825297031204),(1631,5369266217),(1633,1013429776952729733),(1634,1148557008301703351),(1636,1080990362929848399),(1637,30829305680793252013326340),(1638,16624611794786442849337348),(1640,71939646596753318401589398),(1641,9076802505193597485206),(1643,1008926177124515936),(1646,1067474069577007252),(1649,827474),(1650,9335137994716478775460),(1655,405369051674722310),(1656,351322556940206084),(1658,5838921781),(1662,16845365342),(1663,8389435489),(1665,572019281995685929),(1668,8389435483),(1670,1148550411634647206),(1671,454892702644117512),(1672,9076870068535266394247),(1673,1450081),(1674,6174654470),(1676,9445881518900643741918),(1677,3959873574),(1678,463901001410486280),(1681,9445881521099398504638),(1683,8389042208),(1685,13691822229),(1686,277327586340361188502256353288),(1687,252556090025577527100190015492),(1689,13220937781),(1690,62129655382057),(1691,47283026960416),(1692,3557138473),(1693,122604069773350),(1696,7583793193),(1697,794669),(1698,12684501033),(1700,1319588229816950830),(1701,56631426146372),(1703,68726725271643),(1704,69826572435503),(1706,7305658333200229924999),(1707,1148550411634647238),(1708,247606446115886208896175767556),(1709,8389533797),(1710,9408695262138332397718),(1711,1139536064882180192),(1712,30240126869509),(1713,68726725247027),(1714,123315045791168742289932332),(1715,631425893412187144059192475744),(1719,76473450434700800018735264),(1721,495452588557656105),(1722,9482765964655509372982),(1723,2617507847),(1724,9003096605238333579460),(1730,69827176136751),(1731,1135026966690889852),(1733,9408879910273146044582),(1739,8892375604548789969060),(1741,69826572550191),(1742,140200551743650),(1743,7231862348606625349765),(1744,9445872502353861918882),(1745,222105442885678),(1746,76774980719650129333895310),(1751,968375087236694163),(1753,62129655373872),(1755,1148555360443424943),(1760,1148557008704381135),(1767,1044962114592628775),(1768,8560320664683437228073),(1770,5172633493308612027649046307143830),(1771,5111771407403501709985384058093728),(1773,1112516666678870180),(1775,4612104896077579534380),(1778,1153061707440685272),(1780,837764099563724943),(1782,8560329707622524969126),(1784,596757225156310956348273868950),(1787,631425893670518143178331570230),(1792,628947897750361596845895303334),(1793,10773348929249242054660),(1798,67102135271651103980306574),(1799,2250741493062791380996),(1800,1153060609606852813),(1801,222108932546592),(1803,9408884439714383716527),(1807,262161),(1808,17),(1809,1130507972356915350),(1810,3557171245),(1811,29140413915141),(1813,1783455692431409196),(1815,224857711657009),(1821,483381),(1822,10133889077),(1823,3557064723),(1824,454896551270400006),(1829,3154452512),(1834,62127776047141),(1837,9224371956932157210771),(1838,30240126918697),(1841,1139543212379906212),(1844,8781650092566125076551),(1850,10773348927599370608649),(1857,131951059927073),(1859,74357129229057795259891720),(1867,7248601189),(1868,968375087236669494),(1869,69826371182630),(1870,119861130412236),(1872,1148557009174143191),(1875,9408884439714182652111),(1878,76473561182726933536538812),(1880,1148550411634647175),(1881,50582769991712),(1884,609133602681357510002217107588),(1885,14362787894),(1888,123709890871459),(1889,463926289976598566),(1893,60480052191239),(1894,753683),(1897,1148536114761842854),(1899,633898146676441593119226216516),(1900,572019281996062765),(1901,9445746397714998403232),(1902,10133889074),(1904,62129789829217),(1907,846779545021481100),(1909,26642366473),(1914,7674638256168252833927),(1918,69826572509222),(1923,16913186940)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749052 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17bc0858589008d 0x3ac24d805d0fc6 0x40c1968051126a 0x126c251849d16c2) (w 0x1f8c27b847d143e 0x4e434a404780ba 0x12e425887f880a3 0x25f4026864681d7)) (q (w 0x304c3a6834f06de 0x40e57783550872 0x3884228843b1539 0xf0c65f83a107ce) (w 0x15dc01a806f06de 0xd5c4d084390206 0xd2081c37109ee 0x10e43d88ce515c6))) (q (q (w 0x40c3b58aef06aa 0xd5c121834f06e2 0x6a081c1030ed6 0x1dac21c8b7b1872) (w 0xd402e876115c6 0x1624547410b8e9a 0x6c29c842f0506 0x338c71086170c36)) (q (w 0x1d3c21c86c306be 0x40c3ae874b02da 0x4662078e96821f 0x15d43b4852b1716) (w 0x16c033828303f6 0x3d407d801b007a 0x5ac0b484391c42 0x42c087876b02a6)))) (q (q (q (w 0x1d34081875d0e96 0x168c33a854c8217 0x43e08183550872 0x141208dc9470e9d) (w 0x13c475c411d8736 0x34c5f441258c96 0x43c0bf874a8283 0x194c32787670ed2)) (q (w 0xd440a084750c46 0x1d341de8e9d06a6 0x11f408583b70762 0x13f43a5410f89ee) (w 0x1b0c08184b7142a 0x1d34087876b0872 0x42e00b810a821f 0x1ff2063c4dd018d))) (q (q (w 0x3bc4dc41418cde 0x5ae326824a828f 0x1e20b6c4df0a7d 0x192c0844079829e) (w 0x20636080808213 0x52a005c00b00b1 0x3b042f540598c96 0x60e321820e8297)) (q (w 0x73a0c8c32f162d 0x192c34d41958d82 0x67e32686b2832f 0x1e9a0dbc6471255) (w 0x5743ea41c38d7e 0x80e31183f2839f 0x58a107c0170b75 0x171c3c741638482))))) (q (q (q (q (w 0x8ae18d8308842b 0x1162119c6490981 0x19242b1424189d6 0x92e32b8d848487) (w 0x262a12bc1570a4d 0x2642f3427b82ae 0x9f613e80348133 0xd213fc27f0069)) (q (w 0x62401a418b8316 0xad62bb80348313 0xd215bc5730069 0xa0c01a42b98aea) (w 0x9e613c80348507 0xd213bc2770069 0x78401a41f383e6 0x7ae0f5803483c3))) (q (q (w 0xd2039c0730069 0x63c01a407180e2 0xb561788034831f 0xd20fac1f50069) (w 0x6e401a41ef83de 0x6ee0dd80348373 0xd20e0c1c10069 0x63401a41bf837e)) (q (w 0x7b60f68034831b 0xd20dec1bd0069 0x7fc01a41f983f2 0xd60fd803483ff) (w 0x7320e5c1d10395 0x74417a41cd83a2 0xb5e0e8857e83f7 0x1d216cc1d10af9)))) (q (q (q (w 0x74417b407583a2 0xb6e2f789b083a3 0xb765668a9908a5 0xb7422583651d65) (w 0x193c3b4852b1506 0x2b6458084bd08f2 0x3d419080d30cbe 0xd1c5268d431536)) (q (w 0xd444d081530696 0xedc1de8e9d06a6 0x43c3a5810b0762 0x3a7408784390236) (w 0x42c1d883b7077a 0x18b4418411b8e9a 0xd4c1a880d308f2 0x1dac087843909be))) (q (q (w 0xedc1de8e9d0236 0xb763a6810b0762 0x3d40a788f90035 0x46c3b584df05ba) (w 0xedc1de8e9d0872 0x46e3a6810b0762 0xedc1de81071d39 0x1d9c08583530762)) (q (w 0x12f467e41078236 0x3a743298641020e 0xa741d883b7077a 0x1d9c45d874f0c8a) (w 0x42c1a983550236 0x2992083c74d021e 0x1da415a854d02e2 0x10e42d185451af2)))))) (q (q (q (q (q (w 0x1d3432283550206 0x30ca083c107021e 0x1d9c329814719a6 0xd4c1a88107021f) (w 0xedc1de8e9d00ba 0x442083c10b0762 0x41c092874f01be 0x2a543b3411b8ed2)) (q (w 0x46e1a983510236 0x65c24d88f70e9d 0x162430285a70a46 0x6c2a6842f02b6) (w 0x299426f826d02e2 0xd54323847d1306 0x6a4083811b0206 0x10e415a85710ed2))) (q (q (w 0x46e3b38107181e 0x30cc27880df0e9d 0x41c1a983510236 0x152c607864681bf) (w 0x40c1aa8a6502e2 0xd4c1a8810f020e 0x30ca087c0df08aa 0x16f412a81cb0b22)) (q (w 0x193c2b585650e9e 0x41c21c83551aae 0x46e06f835306a2 0x43e08d810f0ed1) (w 0x46e32382cb0a95 0x41c1aa810303d2 0x303c3b3412581be 0x46c092816d1866)))) (q (q (q (w 0x41c0818355021e 0x37c1d8835306a2 0x43e2958a3e81bf 0x72a092c31b020d) (w 0xad408d416d84a2 0x5e40af8abe84a3 0x74474c4255820e 0x49415782910ece)) (q (w 0x49612a874b01be 0x5a410589e70a91 0x41c29980df0ae2 0x37e3b481030872) (w 0x41c0bc815f0f29 0x1d2c18d80de82d3 0x37e083812502d2 0x37c092c2b50099))) (q (q (w 0x159206fc1070872 0x10e42e9873306a2 0x2e620b4c74f06aa 0x82e1af8e970142) (w 0x57c29b80a11169 0x1d2c65981068143 0xae40b440df81be 0x5a6324815f8872)) (q (w 0x1d2a06fc0df1099 0x159c1b985711766 0xd5421c864f0ade 0xb76546844084ab) (w 0x2c9414d82e18696 0xddc39242ed8cae 0x21a43848b871a12 0x2ac4542852b1576))))) (q (q (q (q (w 0x183c24d87690b7a 0x192c360896b02be 0x2cc11c874b0d32 0xa0c217805b02b6) (w 0x41c339806b0036 0x37c07d806f04a2 0xbc621c810306aa 0x268417882ed0e9d)) (q (w 0x9443a5806b020e 0xd5406f80fb00de 0x3452176c4390206 0x364178cc4b0952) (w 0xa5c122857885eb 0xbd44f882cf05a6 0x20fc43e86af07e2 0x52c50842f58cae))) (q (q (w 0x174c0af8b0d0396 0x6c4b5864b0ed2 0x1b044f98bed029e 0xbc3b382f50e9e) (w 0x41c22a84f701be 0xbb426f84391342 0xaac642828482bf 0x34745d782d1043e)) (q (w 0xaae03781a914ca 0x16f46a58ecb119d 0x2acc29589111742 0xa0c3a5884506be) (w 0x2a140af82ab04a2 0x192c360896b0936 0x10bc26f82f50e9e 0xbc0a787670036)))) (q (q (q (w 0xd5408184391342 0x13dc22a810701be 0x33fc3a5401b85da 0xd54081843904a2) (w 0x6c3b5810701be 0x40e00d876b15c6 0x2132083c1690e9d 0x2c3be415f8206)) (q (w 0x5a60ae8a028017 0xd2155c07d0506 0x40a176c1bf0572 0x7b601481ed1b5e) (w 0xfe570803f01ed 0xfc0d883131c81 0x2fdc5038869048a 0x6c61bb8118807f))) (q (q (w 0x1c5409683c31a55 0x1144188843b02ba 0x20641ab8031116a 0xbd624d8e210f0a) (w 0xbde710815d0f09 0x170c1358343017d 0xe5c2fc85ff01f6 0x114441a8361072a)) (q (w 0xf8c21d85890b4a 0xf0c21580850e2a 0x126c71087851032 0x9ae1bb837d1a2a) (w 0x1cc3a684df0681 0x32646c3430980e2 0x1bba1a7c4250a12 0xabc06d822508d2))))))) (q (q (q (q (q (q (w 0x36a1a9c61d0eee 0xd5637886d1052a 0xd5437d835318dd 0x19c02f8e3b007e) (w 0xd3a01fc2c901f6 0x11c418480b30856 0x84413e80830a6a 0x54c40c80ef09be)) (q (w 0x1fbc329803f029a 0x1e142a88f070f62 0x841b4403f9c42 0x2e3c14280da8613) (w 0x1a5c148817f0632 0xfe1848e3b007e 0x2ca142c3310579 0x1fe03f827d00e6))) (q (q (w 0xe2c1a88149013a 0x14641ff81d10a2e 0x1aec36784731866 0xa946508af9132e) (w 0x388c315863d0c7e 0x1ec44388d5d1326 0xcf434c86510592 0x74401286b8813b)) (q (w 0xdcc31c82e91232 0xcf43288c330486 0x260a152c09d037e 0x2be44cb873704de) (w 0xcf432882a50c6e 0x27604e81bf0342 0x18e431280cf1515 0xcfc2f08758854b)))) (q (q (q (w 0x4d419485b68613 0x4c606781311b3a 0xb1c4e28db710c1 0x3b3436c4135819e) (w 0x9fc13c821a86a3 0xde635e8ba686a7 0x107a1c3c08d0399 0x9c03a43898b82)) (q (w 0x7c618c81f0804f 0x16bc470818d1669 0x10c69743938c86 0xd8c07b829503fa) (w 0x25b4037817918e6 0x10402280f6872b 0xe5e51d8816808b 0x8021d8c25f0069))) (q (q (w 0x68459d42018506 0x16fc45b84d1097a 0x22dc57d8160876f 0x6a469d8110877b) (w 0xb940dc821a8223 0xa8e3fb88a50546 0x7fa1e8c4610615 0x21e20ffc1bf0572)) (q (w 0x6fc2b340238046 0x174c0df8cd087af 0x346c59343dd8572 0xc5418e8be287c7) (w 0x6a4686881287cf 0xadc6f643f38342 0x1c45c04407837e 0xb9c11681f8881f))))) (q (q (q (q (w 0x8060398200845b 0x251a15dc6570575 0x106e40c82470f3a 0x1a3446a83d30171) (w 0x191433285a90072 0x308c6b387e48073 0x28345278bfb1026 0x199412385ef09ce)) (q (w 0x3844188850a8173 0x2e466b889f06f2 0x2a84332879d0836 0x293a05cc819048e) (w 0x335c2738a0d1ace 0x2a842f7879d06f2 0x227c188869687a7 0x1f9446f8cd70837))) (q (q (w 0x20641238aa107a6 0x34009810a87a7 0xe461c88a708217 0x3a5c4538d4b17a1) (w 0xe2c301441f8a56 0x3a5c41141c7838e 0xae40dd8814886b 0x11060d48938887f)) (q (w 0x3c00a80190035 0x239a225c4b3095a 0x23c222bc7e71246 0x21a430d84511492) (w 0x34c23c83730aaa 0x115c148885f041a 0x304c454888c88b3 0xc0c31a83530a8a)))) (q (q (q (w 0x19cc085888b175a 0xc0e15a86430b46 0x10fc13c85291dad 0x2ae213cc2b90bae) (w 0xc4469944618c36 0x11a622b888b142a 0x3dc22784611a29 0x94154446180de)) (q (w 0x9fc309446d8b46 0x3a1a23ac2b50b4e 0x1e14221806b029e 0x1024214842f1b0e) (w 0x8141d2448b8846 0x89c20f828d197e 0x16144748ba11666 0x1522102c8230d72))) (q (q (w 0x65a256c2b50596 0x188c68c44b38216 0x17a43fa8d868983 0x240c4fa44d18ae2) (w 0x208a26cc5d31596 0x138e41587ef02fe 0x37a275c4bf1041 0x19ac0078019002a)) (q (w 0x192c26e8a6b0d6a 0x184428a8c3c89e7 0x32a2284c4230bb2 0x16f4069850b90aa) (w 0x26dc22082d306e6 0x57a289c4dd0352 0x3e00c8015001e 0x6621485ad0c1d)))))) (q (q (q (q (q (w 0x5c006801301bd 0x100626a840081bf 0x2a21c3c093070d 0x17f412f80b106d6) (w 0x8ea054c5bd18fa 0xdae0c6808304fa 0x190c2d8818d0a8d 0x14560c488be89ab)) (q (w 0x11e3f280470fd9 0x1934278833d1ba9 0x26e5f0809a8a33 0x18fc1ff80550721) (w 0xcf42398c5308e2 0x19941ffc64d09e2 0x11c36580ef08fa 0x2ef4514809a8a37))) (q (q (w 0x14860a9880b0137 0x91c293c67300ba 0x22f228dc6cb0a36 0x3c616a81bd01e2) (w 0x191416a832b0a29 0xb0405e815e8657 0x6e446a81bd1096 0xcac151816f05ce)) (q (w 0x146c16a829d0c8a 0x59436580470c9a 0xa8e30e80da817b 0x243419581b502f9) (w 0x129447f880a82fb 0xcf426142e780ba 0x11c05e84c389e2 0x146e0f48f068a2b)))) (q (q (q (w 0x149e28a82470a4e 0x594332864502f9 0x38bc1d6417d85aa 0x14fe16a89608a6f) (w 0x3c1c01782e7048d 0x11c293817d0a2a 0x8842c140bd817a 0x10ec0e283a485cf)) (q (w 0x21e42298451003e 0x2b5c75645158046 0x134c1f885f90b12 0x2ef428384810936) (w 0x149e20c805d0a9e 0x1b4a2a2c27d1b39 0x2e3c633870701aa 0x38ec4af888901ea))) (q (q (w 0xa4404d88290a9b 0x287204dcc0f02a6 0x26c05e45639492 0x5fc28a8d588137) (w 0x2e3c34b8c0f1c76 0xa4404d8813102e 0x4e4358409b817a 0x1b2c16581570152)) (q (w 0x208c3c2805b0b12 0x9cc1d185f90a4e 0xfc452f835706be 0xf945c287a907da) (w 0x11f434c864b09a6 0x12f42a7805d0136 0x10642838bbd0902 0x3c1c32285268153))))) (q (q (q (q (w 0x2a604d86990152 0x11c46ea85351b39 0x4e6278864b02ca 0x57c147818f0589) (w 0x34c07682cf0662 0x151409c4273926a 0x2a22b5c2731baa 0x38843c140a982a6)) (q (w 0x1f417780aa8ae7 0xcc40af805b0d16 0x31f406980ed01f2 0x191433286bb1baa) (w 0x13c449a832d0c96 0x14d423842ef82ae 0xbbc6ce827304fa 0xcb4278857302ae))) (q (q (w 0x20d4405864502a6 0x26c23e81650152 0x9ca054c05d017a 0x2dbc2f2840311d6) (w 0xbbe32581650d62 0xfa4229835f1ac9 0x2c844e8854f1562 0x1294389815316ea)) (q (w 0x4e2054c0bd0152 0x9cc3bd825f02ae 0x191419687d90696 0x11ba09cc8170cca) (w 0x1adc31b8c1d174a 0x40a237c64b0d6a 0x367417782a5183a 0x40e365820308de)))) (q (q (q (w 0x59427889350272 0x15aa09cc05d1006 0x5943328645065a 0x40c278814d0c96) (w 0x4e403c84f1126a 0x26c054805d1006 0x26e0b280bd08fa 0x248c054ca4b083d)) (q (w 0x1fa40758c510fce 0x1fba05ec6730bde 0x1d52075cb61123a 0x244a081c1850de6) (w 0x2a209cc6bd056a 0x3014007420386be 0x21b4180800e85df 0x16241ab84ac8603))) (q (q (w 0x1af456380bc88df 0x16400783c31542 0x5ac17740bd9542 0x2f475d8379067a) (w 0x2f6339810b0d7a 0x16400786bd0835 0x4e4402416b9542 0x5ac403815302fe)) (q (w 0x17423e809b017a 0x5ae01c800e817b 0x1af43258aa100b2 0x2aaa177c6730216) (w 0x54c09c854f0406 0x19cc05e82ef100e 0x17423e809b0bde 0x13c43cc83fe817b)))))))) (q (q (q (q (q (q (q (w 0x3f209cc64b01de 0xde65c7820398ce 0xa44693854d1055 0x4e428d441b82a6) (w 0x2f423e841b01d6 0x146e29f87ee8837 0x31841c0846f0fcd 0xa2402e84d31a12)) (q (w 0x1294283850307d2 0x146c0a986990a7e 0xd5c294811a88df 0x3aca2a6cb851716) (w 0x2dd415a854d15be 0x1ae4054454d8a9e 0x54c2a7854d1046 0x13e2054c5ef1056))) (q (q (w 0x1742f78b7507d6 0x140c1f48ab10512 0x2a1a1f5c4a50a0e 0x18d40cb8d9d0c02) (w 0x13c408d84ad14ae 0x54c1f544ad856a 0x2a634c846f0152 0xc440da8d091009)) (q (w 0xfa41a38ebb09f2 0x2c844e884a507d6 0x106c0548f0702a6 0x26c34c805d017a) (w 0x2f624188328153 0x13342168ef502bd 0x12b40188b09001e 0xfae14182b50596)))) (q (q (q (w 0x106e40c86bd07a5 0x106c10581251021 0x17429f8802824b 0x14a42d2854688df) (w 0x120e1f28d4b19ae 0x2dd41d684a908a5 0xfaa266c35718c2 0x13340a68079041e)) (q (w 0x191c25683570906 0x13c43ce82b50596 0x174401846f0fca 0x14ac1148bd887d7) (w 0xfac408835f1566 0x16409282ef1032 0x204c02e880308fa 0x16604d85ef0152))) (q (q (w 0x1afc2af8e11018d 0x1fac783409b8cca 0x1e9441540a99d76 0x12dc04d8456824b) (w 0x192c02e87ef0d7e 0x3bc19e83008453 0xddc68a82f504d6 0x26c01f82f706fa)) (q (w 0x8a402e864b09ee 0x12dc1fc852284d7 0x137435f8b711d42 0xddc1b1811885df) (w 0xfe01f882306fa 0x3a5c3be87d91041 0x8fc177858902ba 0x1640b2826b007e))))) (q (q (q (q (w 0x8fe3f5882a8233 0x1640b282290232 0x1a5c6a48e028233 0x26c41a85151c76) (w 0xbd602e81650a66 0x16f422c86291735 0x138c35f8ea1096e 0x192c26e816505ea)) (q (w 0x4941488b8f0592 0x73a08cc0590232 0x388427086bf096e 0x16408c847b1e0e) (w 0x1d6c5df8a348233 0x61437786f70e06 0xacc25482270c3a 0x24741158c89055e))) (q (q (w 0x82c18d89c113de 0x9942e485fc839f 0x1bbc38186d7081a 0x8ac1598227030a) (w 0x20a45d884c91c76 0x27bc0e7831b1382 0x324208cc1190636 0x73e5df83890cf2)) (q (w 0x13dc35f817d1335 0x22e2105c51b02fb 0x6a17ac6bf0cca 0x9dc0a48b3d01da) (w 0x6a17bc15b0126 0x20c13e807f1dea 0x9041ba82f710c2 0x192c26e8165126a)))) (q (q (q (w 0x1014303424182b6 0x9cc2388c9b069e 0x3a5c41186470b66 0x20c29a823b0b12) (w 0x9046ce81890652 0x1e140ad834504be 0x594460820b05ea 0x20d2105c64b09ba)) (q (w 0x82e105834f85ea 0x14ac5ec81710509 0x3c416a81b51046 0x357a0bec17d0fde) (w 0x1a3c2c48e970386 0x1afc3328645110a 0x70e325816509ee 0x32a4198863f0589))) (q (q (w 0x20c13e8535081e 0x59412082731b3a 0x162421a428582ba 0x9f4142823b0c8e) (w 0x9046ce81890106 0xc440b287d90f0a 0x82c188817d0386 0x5f40e1883482fb)) (q (w 0x5f6092820b0622 0x5f40e1c2f51e0d 0x50a0bec11900b2 0xcc408a809701da) (w 0x181a04bc16511d6 0x3bd405880850122 0x10ac21286068123 0x321c65441158122)))))) (q (q (q (q (q (w 0x13746ea81490c6e 0x23c10d420b8c96 0x145c77a80b10106 0x4541dc81090802) (w 0x23e325816500e2 0x42612b80730265 0x24d426e80ed0036 0x82c2a2808e8267)) (q (w 0x1f6c0ae80ed122e 0x13740b2833101e2 0x9ec28789dc8483 0x4dc13e853512de) (w 0x4cc1058d9d067e 0x5943ed815d04ae 0x90629f824109ba 0x564142c0ed0415))) (q (q (w 0x110c61542f58662 0x1c40478115060e 0xe941b0800686c7 0xb3c07f80f30dda) (w 0x322c14b82fd0bee 0x1e52489c10cb6 0x321438383770095 0x14dc206877f0097)) (q (w 0x53412f8363000e 0x22041a383451492 0x250c0bd849b05ea 0x132412089c10662) (w 0x103402540ff9182 0xd8e099820a8097 0xb4c16781af1999 0x82c00d80d3003a)))) (q (q (q (w 0x24d43bf8159050a 0x4b401882308713 0xb1431e89430936 0x191c1c48d9d0652) (w 0x5640b2877d0596 0x17cc76542319492 0x2ada003cc8b000e 0x220426480070096)) (q (w 0xd141328a49068e 0x6c661896e800f 0x82c0478d9d026e 0x95c0998323020a) (w 0x20741658647126a 0x97c1328231000e 0x3fc0ac8881068a 0x13740b288c11762))) (q (q (w 0x4cc3c1404b8482 0xa1406983311832 0x3fe0ac81650416 0x6c2578cc300fd) (w 0x1e0c041808f0cc2 0xd14194814f04be 0x3fc6ce8337068e 0x5940258159126a)) (q (w 0xed43be404b89ba 0x3fe3ba877f036a 0x5640b282f506c5 0x1a9c212807e8267) (w 0x20c26e86610036 0x82c13e808e8417 0x24d40998d9d066e 0x3fc047c16502b2))))) (q (q (q (q (w 0xaf207fc3110fb2 0x6d41988821021e 0x20a43f680f105aa 0x77a07fc31101fe) (w 0x73c6528d150702 0x23c3bf410f82f6 0x96c1a1810e8267 0x43e18e83151492)) (q (w 0x3fc18887d90266 0xd2c6428c7a8267 0x23c3c141659492 0x4cc4148165029e) (w 0xc4418e831501fe 0x5f408c80590096 0x22444b480e48097 0x23e16a829d067a))) (q (q (w 0x201404780071d75 0x1e02e880b076a 0xc4408781b51d75 0x2f941da8805000e) (w 0x1740be804b1016 0xe6c22840078232 0x23e06f82288097 0x1b3402f8ab901ed)) (q (w 0x187414a81850dde 0x27bc5cc82af0566 0x8fc06f8195043a 0x2e6c582844a81cb) (w 0x39434b808e81ff 0x2aaa072c059000e 0x39478384331732 0x39602c805d000e)))) (q (q (q (w 0x2a842d5844b0d25 0x9ac01f410f8d82 0x23c0ca810f1056 0xc4406f8059000e) (w 0xc1c614403f81ca 0x43c2ed800f0436 0x207c7508aa10066 0x46625a800e821f)) (q (w 0x6343c2827f12a9 0x138c71084b30b4e 0x43c360803f0592 0x1c06f80e50622) (w 0x27a475d403f80b2 0xcc2d580a7018e 0xfc7838a3d0866 0x1c36080e50622))) (q (q (w 0xfe06f805900ba 0x322406fc1031469 0x27bc5cc891d0566 0x84c11540e58636) (w 0xfc072c31b01ca 0x1fba01fc0070bde 0x3a081c10b128e 0x4ce3608a6b0926)) (q (w 0x126c4b58e210f09 0x17bc2458475040a 0x42c0cb864b09ba 0x42c4a3882b0d82) (w 0xfe01f800700b2 0x30fa085c095001d 0xb2c4e9800f0846 0x21120b2c6c1056a))))))) (q (q (q (q (q (q (w 0x125c040417d8bb2 0x39c00784230bb2 0x1374360815913e6 0x65c13f818d8c96) (w 0xfc02c80070d82 0x34009801a807f 0x6e02c803f002e 0x3a7201fc433014d)) (q (w 0x379429284af0846 0x1394360815913e6 0x1c02c801b08f6 0x6e2258b9a800f) (w 0x192c26e86c101fd 0x1b2c26180ea80b3 0x3fe550844a81d7 0x8aa0e7c6cb0985))) (q (q (w 0xdaa102c495172a 0x103c262420b8b62 0x55c029818f03d6 0x128433c81de83d7) (w 0x36cc23b85fe83bf 0xd5c22942138702 0x8fe2c482318a92 0x5c006801302bd)) (q (w 0x25141ab8680801b 0x5e273800e8027 0xfec11d83d50861 0x712120c0830166) (w 0x71667184530876 0x10dc5f540c18182 0x36436e866310c6 0x2fa4522813d01a6)))) (q (q (q (w 0x124209ec69902a6 0x298c42f4257803a 0x192467184f1086e 0x3423e825709b6) (w 0x200a12dc047000e 0x3aec6078cf50a42 0x5c41d8425b84b6 0x16c0718e3f14fa)) (q (w 0x1e7c1c9426b807a 0xd54372826b05c6 0xf409d80210c0e 0x3407d80f501a6) (w 0x385c29984550592 0xadc2b385bd0516 0x1c324852f037e 0x18fc235413b82a6))) (q (q (w 0x190c26a816f0d9e 0xadc6f68e170a5e 0x13440c416f837e 0x3415b816f0276) (w 0x90209dc47d000e 0x256c0ab816f84fa 0x388467184bd0efa 0x3ec02d800d177a)) (q (w 0xc440a980f501a6 0x38fc21e8171055e 0xb2422a86e7052a 0x3ec07a803d0042) (w 0xe62135c13b02a6 0x20842a7835f170a 0x3d4010803d04d6 0xf609d815301f6))))) (q (q (q (q (w 0x1c5439c8eeb0765 0x114c21e843b0956 0x12141af8ce3192a 0xf440b88110562) (w 0x160201ec25b0276 0x12f426981f713d6 0x2ef424d849d0946 0x3c1c4058665143e)) (q (w 0x1a640a981e900ba 0xf4123813b801a 0x8a201ec00704b6 0x303c28a41f7809a) (w 0xadc29981f709b6 0x20d4097859883ef 0x136c02680010e6e 0x14cc15b81f70fda))) (q (q (w 0x1f9c242822883ef 0x34c1af80c08453 0x303c28a885f09b6 0x7dc26e86490452) (w 0x1cdc22f88348183 0x1fb44108c0f06be 0x1c00681f70182 0x13478340c1807a)) (q (w 0x3415b809b03ef 0xf402e80070c92 0x1214783409b8182 0x202c04d8805014e) (w 0xf402e80c11d76 0x276077809c8137 0xc6c157828f1da5 0x6fc26e87eb013a)))) (q (q (q (w 0x30601e809b000e 0xb423d87ad03ed 0x8cc2ef80110012 0x14bc15b8ded0ace) (w 0x2600381bf0c92 0x1afc6e080d111cd 0x2014242835f1e0e 0x26c060880b0012)) (q (w 0x26003803d00ba 0x295426d81531105 0x3142008c7ef1032 0x1af42a0402d8306) (w 0x248c5b08944807b 0x1f9204dc6730fca 0x4418d81e90d2e 0x14cc686802d037e))) (q (q (w 0x2bb44664011800e 0x30634c87ef0d7a 0x3040df884f1da5 0x30615c85d30c92) (w 0xf440c8ac90279 0x1a5c12b84db0562 0xf62e986990182 0x1a5c04d853d07ad)) (q (w 0x4401e831b03d2 0x174c324800d08fa 0x4600380090572 0x109c1ef87e106b9) (w 0x1de414186110c16 0x20141af827902a2 0x59c466802d097a 0x17478388030d7a)))))) (q (q (q (q (q (w 0x1c15c85d30c92 0x44004824703d2 0x3a9c214800e8023 0x13745fd863509b2) (w 0x62016c9e30d82 0x1ac40cf80c704fe 0x19240df85670c6a 0x6636082b90ba6)) (q (w 0x17401f8c0f1e0d 0x643f1800d005a 0xae4008802d00ba 0x2600680070012) (w 0x319408382c71149 0xb540df8daf01e2 0x1a640238011853a 0x660048007001a))) (q (q (w 0x152c2c48357108d 0x14bc16586470a8e 0xe4506800e807b 0x1e1204dcaa10d7a) (w 0x2aa4579818f0402 0xb5401283dd0d72 0x30615c88190fde 0x1d1410d829f0585)) (q (w 0x4341658647087e 0x31e15c800d0a5e 0x2d8401e8cff0fcd 0x8b445f40d18fca) (w 0x159c0838627031e 0xb540df8daf01e2 0x26c06080d1053a 0x1a6400c85d30572)))) (q (q (q (w 0x240038649001a 0x3060a985268033 0x5bc43040d19042 0x1244184818f00e6) (w 0xeb209ec32d02ae 0x292c5c28b750a9e 0x1a64068835f02a6 0x54632282b701a3)) (q (w 0x2f6c3bd84f10279 0x4f640b881106be 0x1dca0a8c2b702a2 0x206441a86b902a6) (w 0x86a0a8c2b702a2 0x139c22184ed0612 0x135475388e10c0e 0x1924006852f0596))) (q (q (w 0x191406841678c8a 0x11f40a88167027a 0x3400380090032 0x1ae4297811a81a3) (w 0x128c269858106ae 0x54c50f8bbd093a 0x5440688819106a 0x1c006869908fa)) (q (w 0x6600c84550012 0x2ca068c8df0c0d 0x4f60ab808304fa 0xe0a01ec2b70079) (w 0x2acc488835f0446 0x129422a87131042 0x240038551007a 0x9ea0a8c019094a))))) (q (q (q (q (w 0x2eac2dc877b0412 0x46c2c483db0936 0x191c2a38745007a 0x3429782b70596) (w 0x643398009000e 0x20420b3c151102e 0x205c00c81671ab6 0x19245a3401982a2)) (q (w 0x10fc31a8ca082a3 0x344c30641678c92 0xfa426983810b12 0x274428182890812) (w 0xae42e9869902a6 0xe14007416f894a 0x16b409884711886 0x21c152823b15f2))) (q (q (w 0x1244475818904fe 0x11f4278816710c2 0x2400c85d30136 0x6600680070c92) (w 0x3c1c32280c11015 0x64004869900ba 0x17450f880a810f 0x6fc6c5409b894a)) (q (w 0x21a060c29d05aa 0x6412380190136 0x344de8f06810f 0x1c04380190012) (w 0x21c02e816e8137 0x1f9204dc09b000e 0x26c40180c101ba 0x1c00c80870572)))) (q (q (q (w 0x1afc00d40198012 0x684166408789ba 0x16e411780350137 0x190414780870fde) (w 0x181c015866b0886 0x152c75383db06de 0xadc16586470a8e 0x24324852f004a)) (q (w 0x30600680070032 0x1afc3228dc10035 0x355200dc4dd0c92 0xe2c0e0807101da) (w 0x4c6650886081bb 0x245c055807f1bd1 0x41c084807d00e6 0x83c1ba80dd0662))) (q (q (w 0x2f6c3c2815d01ce 0x1a6406088350d72 0x2400c801b09ba 0xc12055c00d000e) (w 0x3a9c1ed836f01ce 0xb2c32385470a96 0x2400c852f056e 0x356c3f340c1800e)) (q (w 0x30434c80110fda 0x2ac00680070012 0xd4147809a8023 0x8dc1b7802b058a) (w 0x1d141ed85b9045e 0xb2c32385470a96 0x306003852f056e 0x1eec71080dd0ef9))))))))) (q (q (q (q (q (q (q (q (w 0x14040c481308213 0x7ac2b34167857a 0x32843be8a5d138a 0x23046ce85e10376) (w 0x59c188832911d6 0x5be3248d5b0212 0xcc471080dd0f05 0x71c0c781068313)) (q (w 0xca44758ca1138a 0x5bc49a818902ce 0x7bc16241678d32 0x29742b386250c72) (w 0x36742f081bb1942 0x1df20b7c64910c2 0x3aca0cfce2104f6 0x126c35380c507ca))) (q (q (w 0x3162648209033e 0x41c3be8cc305ed 0x328418881c71182 0x3144308d9d02de) (w 0x1a6407389350212 0x15ca062cd5b09ba 0xe0a083c20904f6 0x126c353891107ca)) (q (w 0x5ba084c35f00ba 0x24c3c14107820e 0x7cc5d9825d00d6 0x29742b7856706e6) (w 0x23ac6ce85e10376 0x62408481070652 0x154406288211566 0x13740b384dd0c92)))) (q (q (q (w 0x6c05580110182 0x640048007001a 0x370404f88948023 0x24003800d0c8a) (w 0x337204fc01900ba 0xf424d81590e8a 0x151c2a583db0b72 0x14bc15b82cb0c8e)) (q (w 0x27c7838009000e 0x356c40240ab8032 0x27c783880b0156 0x5aa008c05d0022) (w 0x31a04fc6c1160a 0x1924686816503c2 0x53409440ab93c6 0xc1c17f86c10a3e))) (q (q (w 0xd4c0f18d230472 0x260448184d90c12 0x2ac59f800f0852 0xae44f186c1013e) (w 0x192400680110ba6 0x1e00c8009000e 0x21bc0a883531201 0x174c32484e5066a)) (q (w 0x2636089e30572 0x17ec2fc825f1441 0x660d580608023 0x11a030cd391481) (w 0x18204fc47d0272 0xdec2e0849d0946 0x10645838a7d0bfe 0x3aec326833d04de))))) (q (q (q (q (w 0x1c3398665100e 0x27c401805d1016 0x305c1fe406180ba 0x18400380eb1e0e) (w 0x1f942618246813f 0x18603086cb013e 0x1c5c69c84fb0e0d 0x38ec0a980f5157a)) (q (w 0x2ae0038061013f 0x1c0558c231051 0x308c40940ab80c2 0x18600380610156) (w 0x524711838712e9 0x2ae077851910da 0x15435d84030721 0x218c23886370c7e))) (q (q (w 0xcf405540558c96 0x30626e8cc48157 0x31626e81590155 0x305c030808f000e) (w 0x23e0038c23000e 0x137441a87371545 0x8142e78556818f 0x284589861d03fa)) (q (w 0x27bc4e082af0952 0x31c18d891d0456 0x308c3f640a19a72 0x184003808f0142) (w 0x2860608060811f 0x20a40508c171055 0x492050c08f000e 0x2843f480c1981e)))) (q (q (q (w 0x28f2047c061011e 0x16f42fd8d410b12 0x28635f826f1876 0x3c1a063c2530399) (w 0x202c75d87eb182e 0x1c047806100ba 0x1c0478be51846 0x23e33981ce80c3)) (q (w 0x396c64d838b02bd 0x41e303866b0c0e 0x11c2de84f118a5 0x1994003826f14fa) (w 0x18fc12140eb81d6 0x3bc19e8b5110e2 0x18433281d109e2 0x73c07587e5000e))) (q (q (w 0x2f8a075c0eb0fca 0x4264c1897f01aa 0x5cc6b0826f1c76 0x1c075812990f2) (w 0x4e6571800681d7 0x17ea075c0eb102e 0x16f41378d410f1a 0x1afc6e08ea10896)) (q (w 0x54600380eb00c2 0x1840a8809d0fdd 0x1a04ec0eb09ba 0x1c094809d182e) (w 0x4a638b8262813b 0x3704043864309d5 0x74409f40878c92 0x303c3f6413f8636)))))) (q (q (q (q (q (w 0x2740438835027e 0x184003800d01d6 0x27c09d8eba810f 0x174043880300c2) (w 0x2d4c783409d800e 0x27413784e50142 0x184324800700ba 0x18604383fd010e)) (q (w 0xffa043ca81000d 0x1bc68e87e501de 0x9bc409800708fa 0x21e0438665000e) (w 0x9bc0438a7f1031 0x9bc1a54087800e 0x124204fc007013b 0x2184050c2c708fa))) (q (q (w 0x27c01781fb0612 0x21c0308007001a 0x2794109408789e2 0x1f7468e85c3003e) (w 0x27e440826f0882 0xe02075c713010d 0x27a09dcc611332 0x1f9204fcd41062a)) (q (w 0x2814162413f811e 0x11f46054151819e 0x9bc5aa41658872 0x21c0038813027e) (w 0x23c04340eb81d6 0xc240508a16811f 0x1c00686cb03f6 0x23c339864b00c2)))) (q (q (q (w 0x21e278808701d6 0x23e4dd806d1245 0x13742ef83850a15 0x3ae05587ee8143) (w 0x9ec09fc9250e89 0x59e323800d11d6 0x57c0db81350609 0x77c11841358662)) (q (w 0x22046a0822f062a 0xa140468d9d12de 0x5c46e88409026a 0x39c49a87750fce) (w 0x7ec04783b514b2 0x192c030800d0fd2 0xb6426e82ef01d6 0x2ac003826f010e))) (q (q (w 0x23e003808709ba 0x24c04688eb0cc1 0x13741808149010a 0xb1c2c382548157) (w 0x192c0558d9d0d52 0x34c07b40ab926a 0x1a9c1c2847081d7 0x5ae26e80ab0a22)) (q (w 0x28435387d3001d 0xb6c3ba80eb02d6 0x1f9c0d0852f0c8e 0x7ec1378d5b1306) (w 0x23c00d87ef09ba 0x21c073800d00c2 0x512075c00700de 0x21c04780eb01de))))) (q (q (q (q (w 0xbc51d408f80c2 0x5165aa882a81d7 0x23ac0b381170579 0x3b4046833f0286) (w 0x39c49a8135050a 0x34740b8877f103a 0x340378d5b14b2 0xb6426e864b00c2)) (q (w 0x51404e814f03f6 0xb2404382ef04de 0xa8208bc007011e 0x1f4c08341358662) (w 0x28626e80a10d4e 0x23ac04b89c51941 0x14041638130812f 0x32a2083c3310872))) (q (q (w 0x3dc1c580d3093e 0x3514098c2bd0662 0x9bc0378a5902e2 0x7ec08b808700c2) (w 0x23e003808f0592 0x373a08bc29f1185 0x260c57285fd05ae 0x1b6138841d00da)) (q (w 0x21e0438159011d 0x1c0438ae3102d 0x20d43af8820811f 0x34062801b004a) (w 0x184047800709ee 0x377c230401b810e 0x26dc16683ef052e 0x260c13082670882)))) (q (q (q (w 0x20a41a780c58352 0x137404b8130828b 0x1444055409782b2 0x3b465480a10c76) (w 0x24d40ac815f0716 0x330c01480b28143 0x284248402980fa 0x76412f81a10052)) (q (w 0x1e0c04b817114b2 0x7ec0378a2f029e 0x514006815901ce 0x23c00d87ed00c2) (w 0x200a00dc087000e 0x6c003805d1502 0x1f8c017809c8053 0x6c030800700ba))) (q (q (w 0x76c73a81d6810f 0x84c39481a30de6 0x30d2047c3811b66 0x1bc20683a307de) (w 0x2866a08006812f 0x15b43948bfd011d 0x9bc1c08d351b66 0x260c27a83e6811f)) (q (w 0xec04786790157 0x27c5248807020e 0x284188831d062a 0x5340a784e1041e) (w 0x7ec27281c3013a 0xa413780870592 0x184003800d00ba 0x6e00d83fd0036))))))) (q (q (q (q (q (q (w 0x31a014c47d00a9 0xc74075404f809e 0xbc1a54055855a 0x2a8401c801680c3) (w 0xf4c32586bd154a 0x17440c88030d7a 0x2e5200bc01b001a 0xe633f867d0952)) (q (w 0x22a043c9f30265 0x106c017408b9252 0xd2c00d8a7f0fca 0xbc0a987e4811f) (w 0xd14047809f8636 0x29fc00b408f8696 0xdcc0698788802f 0x11044db82d30b7a))) (q (q (w 0x2042050c64b0352 0x2ce0eb8a2507e6 0x31e0b881fb057d 0x2be431286390166) (w 0x6c53f80a11026 0xc6c33983110592 0x23c0038345002e 0x2a8c3f3401789e2)) (q (w 0x1af44e484bf011f 0x1c1a283110036 0x2ce19e87ee8143 0x367405980a11281) (w 0x5c278801b001a 0xd2c04f83448143 0x3ac40b6409f8142 0x1af440c40a19a1a)))) (q (q (q (w 0x3cc16940b98172 0x76a075cd1d0352 0x1945f180cb01e6 0x204c05088111492) (w 0xd2c164801701d6 0xd1400d80b9062a 0x5e53f809f000e 0x17400b8a7f1005)) (q (w 0xc7453f80b8802f 0x5c00d8007068a 0x13cc22d8caa802f 0x27e26e801b0d82) (w 0xd14188810f0165 0x5c00d800d013e 0x27c0308102813f 0x16341a5409f8036))) (q (q (w 0x27c7838ebb0cca 0x5c00d86c100ba 0x1ad4335800e813f 0x137432586c114d6) (w 0x7ec44c82be8167 0x126c31c866d108a 0x176404086b10982 0x2cc073800f0846)) (q (w 0x53401783111956 0x6c360834b068a 0x2d4c26e864b000e 0x3aea059c017013e) (w 0x27c5a980b300c2 0x2bf40638a5880c3 0x2fec26088230c72 0x20ac2e989e309a2))))) (q (q (q (q (w 0x1b0428984dd0592 0x1841a28311021e 0x5c00d800d000e 0x20424d80aa813f) (w 0x32ac073800f1492 0x6c04f86c109ba 0x1841a2834b029a 0x2f92040c007002e)) (q (w 0x6c2de85d30882 0x284371409f800e 0x1b0435b80eb17ca 0x1741a582c90036) (w 0x1840038081013e 0x5e00b84e5002e 0x1866b18c9d1729 0xa2040c4a90409))) (q (q (w 0x1f9a014c0ef09e2 0x14ea04fc7e9160e 0x1e5c30e829306ca 0x2e2055c1791436) (w 0x2ce00d800715c6 0x2b8c3f2833d0051 0x2b8c4014029800e 0xa6003805d0052)) (q (w 0x2e636c80d517d1 0x1c6118afd1039 0x187c14b8060818f 0xfbc14b8ddf0c32) (w 0x6a422089b7059a 0x1c92030c267190a 0x1845598a371a12 0x4e440981a907c6)))) (q (q (q (w 0x5c00d85ef0166 0x24ca014c0070052 0x14cc012831b0102 0x962f7826704c2) (w 0x5c012875f1021 0x6c2f780070166 0xeca012c1390052 0x16146848aa703aa)) (q (w 0x186559826106be 0x1f9400384bb0165 0x2be2040c139004a 0x1694007866b09ce) (w 0x174c2f480a10552 0xf8c1d987248143 0x26541af81d303aa 0x1f9400b84a11566))) (q (q (w 0x9404080a11022 0x2cc339805d1006 0x4e4003801b0052 0x204050881100c2) (w 0x19cc09c8803004a 0x5c003805d0166 0x1f9a012c01b0052 0x1e12014c7ef1bee)) (q (w 0x18626e8c510776 0x142403084af0231 0x1c13686c104be 0x9400d8195002e) (w 0x23c4114061801a 0xa426e86c100c2 0xa600d80250c96 0xb475085711045)))))) (q (q (q (q (q (w 0x6c00680290ba6 0x10cc7834029804a 0x17400d8029100a 0x27c0814029804a) (w 0x2c1c41540618a66 0x17bc0558311021e 0x30f458f408184c2 0x1e1421785331d2e)) (q (w 0x184040893b1056 0x6c360825f001a 0xa400b800704da 0x28ba030c02509ba) (w 0x3a843f784bf005e 0x6c01280610ba6 0x940548029000e 0x314406386448053))) (q (q (w 0x6c00680ff00b2 0x20aa02cc029004a 0x6c36080590a26 0x16600380250052) (w 0x65c4a58235057d 0x12fc21781fb0c1e 0x15c431c87851046 0xb45fd8ea10982)) (q (w 0x97c00680590ba6 0x192c01482c90d82 0x5c003826d09ba 0x3c1a016c01b004a) (w 0x174016803f807e 0xa601480250036 0x6c00b825f0319 0x3a016c0250052)))) (q (q (q (w 0x320c655849b02fa 0x10bc01486c104be 0xb427084d702ba 0x6c00b800704da) (w 0x193401284e5004a 0x1640628eba80b3 0x1c016802917ca 0x1ba402d83b280b3)) (q (w 0x322c0b48ab306be 0x162411c88050702 0x174c565860f0ae2 0x19cc360825f00b2) (w 0x17413382610052 0x9b401684e1085e 0x6c0128017000e 0x1b0419e8086800f))) (q (q (w 0x80c5f440178c9a 0x960a98291171e 0x10e2014c06b17a9 0x92016c07100e6) (w 0x54c44486970626 0xb2c15a8034804b 0x16638b8964806b 0x29d457480d5054d)) (q (w 0x1861488e2702a6 0x20e2040c5351865 0xf3c18b408791be 0xf94068408f9dc2) (w 0x29e424e84d31072 0x106447f8bbd1452 0x27e0038455106e 0x1bcc77580d71c7d))))) (q (q (q (q (w 0x842638b4f0732 0xe6c67840a180be 0x2ae282840b0153 0x34dc010805f0142) (w 0x27c2a7802181f6 0x14bc26a409f88aa 0x24c6438b35056e 0x55c4bb86430b5e)) (q (w 0x2e143c3825f0ffe 0x16c03584710f52 0x3ec06984d31072 0x1c22a80f514f2) (w 0x11f404f83c3075e 0x126c25e841909ee 0x345de88ff0902 0x27c1e18bbd062e))) (q (q (w 0x24c01088368127 0x27c1e1800708aa 0x2c940aa82dc8043 0x27e08580b08127) (w 0x102c0078a79010d 0x134c08e408787ca 0x3acc467849d08a2 0xa0c0ab8c37010e)) (q (w 0x153c00384550f0e 0x17c035806700b6 0x11540508d36810f 0x21c05580fb0a9e) (w 0x153c07d806700be 0x55c61b809e810f 0x860438020813f 0x30dc04f8427001d)))) (q (q (q (w 0x291c35140878506 0x860a980208143 0x82055c4ef0421 0x2ac30340b195c6) (w 0x342d785b111be 0x18dc197868e8157 0x1ee006807a8167 0x2544b884ef1c19)) (q (w 0x340ab80ef084e 0x73402b8c32818f 0xba417584bd0672 0x194c31b863919fa) (w 0x11e447d8b3880af 0x383a065c37306fa 0x34672e8417041a 0xcca043c157010d))) (q (q (w 0x168c23140d78c72 0x123a073c52f0ae2 0x2f425540eb9aee 0x3fe71e83bc817b) (w 0x3a081c32f0415 0x20410841078b5e 0x340ab844309d2 0x37e1b080de8103)) (q (w 0x42e212842b001d 0x5644f98d6f001d 0xb2087c6c309be 0x9f409e85350682) (w 0x1d208cc00d0422 0x1c40af40758332 0x4c613b8b0e823b 0x3e2099c31f1369)))))))) (q (q (q (q (q (q (w 0x304209cceeb0e2e 0x321c23c41458c9e 0x47c082862d0286 0xd8407041678886) (w 0x5ae1bb84ce81c3 0x3a0b6c385020d 0x5be32980c7188a 0x30cc31f804f189d)) (q (w 0x3410d404f990e 0x626006832682fb 0x263a0c6c00d11d5 0x340f34195801a) (w 0x6660068df0832f 0x256a0cfc00d1b41 0x3410841b7801a 0x70600683528377))) (q (q (w 0x6ea004c00d0011 0x1b0c181400d89be 0x13c0a441c3896e 0x624773817c809f) (w 0x62c12041498262 0x4c40a4818904fa 0x2cc0db414980fa 0x1e7c1c284ef08f2)) (q (w 0x1ee32780ab00f6 0x76a027c0ef009d 0x6da059c1a502c6 0x20627480810502) (w 0x159a0c5c4bf1049 0x6de29781bf056e 0x37a0e3c07302bd 0x22d45cc82b3044e)))) (q (q (q (w 0x66206fc31b0456 0x1fc0be4199837e 0x6f60de82e480ff 0x5a0e6c24b0071) (w 0x1cc08e401789ca 0x1ac0438784823b 0xd2402c41cf80b6 0x2a6c23340598e0e)) (q (w 0x74e0a988e30696 0x20dc4af84fb00b1 0xd1c18c831303a6 0x1aaa0e9c1531112) (w 0x2a6c0508cad0912 0xabc18983490996 0x33d4471820d03e2 0xa440e988171036))) (q (q (w 0x200c23e80fe8143 0x9440b881b139a 0x1141d140a18142 0xf2c5c4404580be) (w 0x384c18b84c70e42 0x106450f83bf177a 0x8440540ff82a6 0x3fe07f81d380ba)) (q (w 0x75602e8021101d 0x23c5de40ff81fe 0x74c0a985bf143e 0x67a047c0ff03aa) (w 0x1f424d88110262 0x2ec0af835119c6 0x1b9c06e8157016a 0x3d43bd805b00ce))))) (q (q (q (q (w 0x91c710804501f6 0x3ec21d804a816b 0x2d420684130e4a 0x6ea025c05d102e) (w 0x6dc1c784bd050e 0x55c43b82b70a5e 0x97c3bd85f31022 0x2424460837f14f6)) (q (w 0x384c02588190636 0x6fc32886c91036 0x23c05087e5102e 0x3bc321807a8097) (w 0x1ec1e0881080f7 0x72440c40b5848e 0x1b240258079016a 0x206c05087e51026))) (q (q (w 0x11f41de404b811e 0x12c40b824701de 0x28404787e51036 0x23e0778a708097) (w 0x342050cae30095 0x1f9405ac85f01aa 0x343c0bb881100f6 0x1dec13786c914b2)) (q (w 0x1bc409864f00da 0x206412388170096 0x7441db407b8142 0x1f9423e897f01a6) (w 0x12c123807b1846 0x1ee050881b102e 0x125404b831b042d 0x1bc32b84cb1162)))) (q (q (q (w 0x28440d807b102e 0x2fca025c01b0096 0x3954159407b8c9e 0x104c05440a185ce) (w 0x22242b140a9881a 0x1cd405e40bb92be 0x61437786f50a5a 0x3b342288ce30796)) (q (w 0x1b9c14a8e3f087a 0x2a2022c0e1008a 0x319c022805f00ce 0x2a605d80f501f6) (w 0xe6205dc04b09ee 0xac464a8cad081a 0xc6402c84a711c6 0xa4434b851502f6))) (q (q (w 0x311c15940599c76 0x118c2a5868302e2 0x248c321852f056e 0x1ecc42440bd86ae) (w 0x22d422884530686 0x312c0b88cbc81a3 0x14bc15b840d0a96 0xd6449180bd0c86)) (q (w 0x42c29180d106ae 0x1dd425b88df09be 0x53427b87f10fd2 0x118a05ec059029e) (w 0x14bc15b840702da 0x42c09e40ff8c86 0x237c07f877d0376 0x1e941af816d89be)))))) (q (q (q (q (w 0x10dc1b98076830b 0x16c0c28451073a 0x13dc050804501ee 0x11605e8059029e) (w 0x3fc3be800b0059 0x1e940a788df02da 0x1dc1af81c480ef 0x3802022c0bd008a)) (q (w 0xadc0df81bb0412 0x137c35c87ef0a5e 0x1e14068864f00b2 0x13dc02288391056) (w 0x11602580bb029e 0x190c29782b708c5 0x344208835f1556 0x201c40684b70152))) (q (q (w 0x12c27b8045101e 0xd5c3218050808b 0x11440c585890622 0x10f46a885fb1a82) (w 0x317437387b3048a 0x10c084812f1a2a 0x25c27b897f1c76 0x5dc0b981711306)) (q (w 0x61a021c26f14b2 0x1dbc175832f0c72 0x10c02240518ca2 0x52c19d40438096) (w 0x3441b9838b070a 0x2d426f87ef134a 0x260c51781770342 0x9bc0e886c514b2)))) (w 0x10c41c882b101a 0x10e02584f7008a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(3,255),(4,1148550411634614312),(5,125354191388688),(6,1013428125940678801),(7,14631420108),(8,48362382970945264964976748),(9,8560320664684242632764),(10,119860593524871),(11,140203907621047),(12,56628070391815),(13,2089200),(16,118204009979944),(17,37936842579973),(18,56631358840885),(19,81922811281449),(20,33851730937318615227187209),(22,1080944184649654312),(23,12281348129),(24,1613965),(25,1139543211977056444),(26,72846230033291969760231464),(27,50582971334688),(28,309521886191364380377527730220),(30,8523427155094131867688),(31,8892344071100228616247),(33,76775644541192816225337397),(35,131956429209654),(36,2535578529251983314783560406589472),(37,16107962421),(38,127558717775925),(39,69521425950588290358050857),(40,626467483794084842778144325782),(41,125354057506916),(42,824227458869207081),(43,621515420888817453818830643241),(46,87),(48,53330005368873),(50,55528558764037),(54,9076879075176844959761),(56,79723788034088),(57,79723788017704),(58,71335183677932754158272553),(60,15033565217),(61,135804115271734),(63,62871005592470442862485544),(64,72846267120461842346066065),(67,1085487366695616552),(69,72846193337985300321116325),(71,1008928376751702199),(72,594277112988789785409853915271),(73,21104030036377219028752585192215216160),(75,7583948841),(76,5152326320067807220812740979589255),(77,11207630898),(78,7583637536),(79,8892312542607792283784),(81,68727664648261),(82,76473450412173454421926028),(83,1139536065151549495),(85,76473413595259696083034257),(86,7674638247921714266245),(88,14429200437),(89,572013780679335944),(90,30240126869508),(91,155037179535383),(92,1824011179090034692),(95,2213848004917117108228),(96,1035951616198893621),(97,1026944424930844772),(98,68726389399593),(99,1085485721589309585),(101,40878264097677729174018910027225030674),(102,10000425012),(103,10000310324),(107,1139540462862303411),(109,10773348928149529100292),(110,1040449721154461736),(111,563017031147233320),(112,655365),(114,68726993362984),(115,9335151512112766689333),(117,238713322856513554),(120,968374534258720808),(126,255033179546539802133392449540),(128,633893310382394418246206496801),(129,1139536611417137192),(131,1139541013222342862),(133,123709689569425),(134,1085494519158644788),(135,9335137992517053268183),(136,7969961783588311982121),(138,594279228977908992485100683399),(139,74357940935341591244529716),(140,4868347824397788202086746754785320),(141,8560320698773867495464),(142,80274080735272),(143,137454054760658),(144,572013781216280623),(145,12913153249393488019533),(146,126458937704550),(148,34154294474150744785346564),(149,1004423675800354956),(152,6457081081462711713832),(153,68723033874473),(154,72543998632441403465932852),(156,1787959290783481860),(157,9003042556540749848667),(158,936843839980765224),(159,604184865318258786297902702644),(160,120960977658043),(162,1040453574143393927),(163,100615448461398),(164,5132043908648479122925895566794792),(165,1013431426019287174),(168,73752592410659409078820916),(170,572025878662987793),(175,9798992004),(176,69826572509254),(177,69825900978223),(178,609139043142725235351600906372),(179,69521536662593875073040534),(180,8892344050210917417096),(181,105784809677957034024812615),(183,72845750593607332655186065),(189,450567),(190,12483674284),(191,56631627276341),(192,10773132750418941878276),(193,1139543212379906269),(195,9335178527112722612397),(196,16980091054),(197,1144039658133823529),(198,12685000756),(199,90718635196456),(200,9335137965575863828625),(201,563017030543646797),(202,76473819184913245789143092),(203,12819292332),(204,72846340961463739788476456),(205,125905155432500),(206,4612055356481678458924),(216,463926291721142276),(217,10847144907794660253702),(218,1031427681042202664),(220,100617059360808),(221,999917327058567313),(222,7010591510956447162408),(223,127005875298344),(224,132503634845736),(225,1139543212245655592),(227,657605269384118312),(228,69827377807413),(229,819750800901324841),(230,314474553411859559109091606572),(231,9298244500514899558409),(232,12415574057),(242,2535603291679657103142894889713708),(244,8389402677),(246,64986515060305552884154408),(249,128105521225768),(250,128105520898088),(252,8560118009300832780328),(253,12416630825),(255,72846303856306410151280680),(259,216057927548972),(265,37783101313538468883054636),(266,38388006967750691788636218),(268,4685981958111276490793),(277,8389492789),(280,1062977070777532508),(287,1044961018638082140),(291,15034138720),(292,572019281995890735),(294,8117414157132810461236),(295,368672),(296,8892362092100639424552),(300,69827377815599),(308,13429788191944442880044),(313,604187282653389163343127150632),(319,132503030833192),(321,132503030603816),(326,6778658893),(333,68727664844845),(334,12282388532),(335,12550823988),(337,10773348953438497865732),(340,596759038729724023150615117876),(341,8892344033167883149352),(344,6778806325),(346,132506789388328),(347,128108608659496),(348,132506789404712),(349,38388006922703148427984940),(350,846777896022474804),(351,9002857885867223318580),(352,9002857885867223187508),(353,9002839868169239298100),(354,9002857882567748780084),(355,101166680678452),(357,125905154768936),(360,74357129228998971589320742),(362,101717106917416),(364,131957033582633),(367,572013234279079976),(368,314473646348316741495473569808),(374,72846303851798961427906600),(376,4612118416224189792262),(377,12416630837),(380,33539064520742),(386,1031444175261311109),(389,572025879669817404),(390,563017031214342189),(391,8892375604550803234868),(400,4575067281746565644332),(401,1098981124422664244),(402,139100906020916),(405,1139511322648936488),(406,16980090932),(408,131951395651636),(429,2576143351179480430227712962314284),(435,5503557637),(436,4697686021),(438,15302492357),(439,13691822212),(440,15302434948),(444,255033179546553315130492510212),(447,69827377856572),(448,8389492827),(454,6241796173),(458,454893252735500329),(459,8855446014477700767776),(463,807167736395668423811933470726),(467,76473561092628545931092036),(469,1567320846489067599),(470,224306412503116),(473,55530639360008),(474,68727060881509),(478,7969961796234306789479),(486,7584202797),(488,69827377807420),(496,224858516987950),(497,1819484489316114470),(506,9076838533990616522902),(507,1135032458744864809),(510,16107880560),(522,123709890871429),(525,9408924968255692210229),(527,37480832942652308352237636),(537,9335137994716412035158),(543,9076883578784056729640),(547,2068939489489641863547187101761540),(548,8892375605649576943782),(549,1139534415615680718),(558,88859848225856477404135430),(561,9003074085041039228981),(562,143617669058218433890434039812),(564,77380587593326032903913525),(566,76473450493252543580921908),(578,68727060865077),(582,8560329705974398378119),(586,8389091381),(588,4169428064408883789865),(605,68723168157737),(607,6778429481),(610,8855464055819211931748),(612,8389533773),(613,69827176570927),(621,450390202863910916),(638,1153060607592538165),(639,8523587675),(646,55531914207237),(650,558508479892332549),(654,7231862344207974834228),(664,75566940623003356736667826),(679,6510190624),(686,33854018585813373099032620),(692,68726255394893),(697,16107307120),(713,572025878596001878),(714,76776087785532471915626588),(720,37480722248663321169739820),(744,13503521126143398363185),(756,1085494519158989007),(771,131956026753228),(802,16980549684),(803,16443547700),(843,4026982453),(851,131956496638158),(855,8389607469),(860,138553766936645),(872,216055242866692),(873,218254266122244),(875,213858904293420),(876,222652312633348),(877,3318039),(880,4612118416224659619918),(881,125358687567913),(883,3173083187703512612868),(884,3320765255823988736044),(885,3186971),(889,3252517),(894,3252519),(899,217707194990636),(900,222105241501740),(901,224854020571180),(902,1026944425064693846),(906,4575224926977527496780),(907,218256749289476),(908,1548336),(911,3285319),(915,224307217989731),(916,217709342736460),(919,3318097),(920,38387933104204405648506956),(922,3318109),(925,62129789444141),(926,3318111),(930,9003056068993060470933),(939,2990429),(946,117654522871849),(951,1040432681274671254),(968,609138438938087785239549386760),(980,62128782958640),(985,4575301489820795904048),(987,4169419069855690178564),(998,345767763420896643920313983711795510304774),(999,2213848004917117394950),(1004,925713),(1013,140204712927415),(1021,4685981958108189401125),(1023,139653278580805),(1024,69827377619015),(1028,37936372719621),(1034,74357830281905344559308966),(1043,6376087620),(1055,8523849822),(1060,8523595859),(1061,9002857885867223064628),(1064,69827377618952),(1065,69827176570983),(1077,3542202753600629358668),(1081,1139548160047939757),(1082,1148519072331612310),(1083,69827377872990),(1084,3691421732),(1086,8523849838),(1088,8389533741),(1099,1153060609606778932),(1101,1153060607593439420),(1103,1153060609002676412),(1104,37783101282024267278827564),(1112,563017031214538760),(1113,9076626847212990808115),(1114,4563894325),(1115,69826572509278),(1122,33854018585810625662386222),(1124,69825297047590),(1132,1139511873076502580),(1133,103912238432364),(1135,16980336855),(1137,3691421734),(1147,69827377856604),(1148,1139543211977195665),(1154,9335065899184054960180),(1155,628949711360505988119847649435),(1159,31131979925114721805680644),(1162,130300517498972),(1164,4698177577),(1168,1237024),(1169,125356539945014),(1174,6241755206),(1177,68725651243061),(1178,14429610036),(1182,67627213692996),(1191,4563836964),(1198,77380587498732847335899188),(1206,55528894308390),(1207,7674638263316085088398),(1212,1139543212245655604),(1213,4026867729),(1215,335894),(1217,3221561382),(1218,140754468692020),(1222,1112492474402897972),(1236,139100570148916),(1243,56629546901545),(1248,8389353532),(1255,9076843046387410083975),(1256,8389402704),(1260,4686035997458246058060),(1263,8892371100950437871782),(1266,309519165997400627436425879556),(1276,572019282331623472),(1278,131951059410985),(1284,9335151509363249086587),(1287,4686036006255144132649),(1293,454896551270432809),(1295,7584096348),(1302,91812442480676),(1303,335904),(1308,9335137992517053178016),(1316,450579),(1317,6510305348),(1318,69825498669088),(1324,3221561380),(1325,11073355817),(1328,8254840870),(1330,56628540153892),(1331,6778650665),(1332,9371959419221404950654),(1337,572025879736737840),(1343,794672),(1344,7584096297),(1346,8389361723),(1352,21460573363691889757585447),(1357,69822679752751),(1358,33853465129440271045066768),(1365,15302574180),(1367,1013422626436186257),(1369,8389435469),(1372,56631425687559),(1373,56631627210784),(1374,2751725573),(1377,56631426277455),(1383,55531578957860),(1385,968378385771675814),(1387,1548320),(1388,8523595835),(1392,56631627014151),(1393,794665),(1394,5369282601),(1395,572024229395554336),(1396,30239321489415),(1397,37480500878738235000045650),(1401,6510116881),(1403,454916894853013536),(1406,55529028624425),(1408,69827176439887),(1409,8523726907),(1417,33853944789827131569438764),(1418,33854018585804027250196524),(1424,68725987065888),(1426,8389091360),(1427,222105241526313),(1428,17047404670),(1433,6174761028),(1446,1824027674583752780),(1447,1783495277937418316),(1453,14462706768234515324934),(1455,70126220933327874010955926),(1456,1135007168165814326),(1460,1144052852273717341),(1466,27447975968),(1469,335889),(1474,53331616104480),(1475,68726255534157),(1476,12027736550504988786756),(1478,2147622917),(1479,56628540227631),(1481,255033179546539802133392408580),(1482,33853944789819433645621292),(1484,6778486837),(1487,88255311515560969450618884),(1493,7584186385),(1497,6778568712),(1508,9003096605238333579428),(1517,7583858705),(1520,778331),(1522,15436791910),(1523,110016271317446433922424869),(1531,6778429485),(1543,8389058613),(1545,9335137996365948010660),(1546,9298172444576438665340),(1547,68727060471849),(1549,9076798001593970188423),(1551,69827377897575),(1553,56628540252201),(1559,7584202769),(1562,62129789599785),(1564,1139543211977138321),(1568,13355491369),(1573,432397796801888332),(1578,4575224926977527521358),(1580,9335178535360133562461),(1587,3557138464),(1588,1144032512986611838),(1605,8389492795),(1614,68727664689229),(1619,9335178535360133865660),(1624,68727664771117),(1627,2140070035821533782020),(1629,69826370789398),(1631,5369266217),(1636,1080990362929848399),(1637,30829305680793252013326340),(1649,827474),(1655,405369051674722310),(1663,8389435489),(1665,572019281995685929),(1668,8389435483),(1671,454892702644117512),(1672,9076870068535266394247),(1674,6174654470),(1678,463901001410486280),(1686,277327586340361188502256353288),(1690,62129655382057),(1691,47283026960416),(1692,3557138473),(1696,7583793193),(1701,56631426146372),(1703,68726725271643),(1709,8389533797),(1711,1139536064882180192),(1714,123315045791168742289932332),(1721,495452588557656105),(1722,9482765964655509372982),(1724,9003096605238333579460),(1731,1135026966690889852),(1739,8892375604548789969060),(1741,69826572550191),(1743,7231862348606625349765),(1745,222105442885678),(1746,76774980719650129333895310),(1751,968375087236694163),(1771,5111771407403501709985384058093728),(1773,1112516666678870180),(1775,4612104896077579534380),(1807,262161),(1808,17),(1810,3557171245),(1811,29140413915141),(1813,1783455692431409196),(1821,483381),(1823,3557064723),(1829,3154452512),(1841,1139543212379906212),(1844,8781650092566125076551),(1857,131951059927073),(1869,69826371182630),(1878,76473561182726933536538812),(1885,14362787894),(1889,463926289976598566),(1894,753683),(1900,572019281996062765),(1901,9445746397714998403232),(1902,10133889074),(1909,26642366473),(1914,7674638256168252833927),(1918,69826572509222),(1923,16913186940)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749052 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x2094022c2b70099 0x10a02cc82d090a 0x16602180590392 0x10e02c8c170085) (w 0x10342098731116d 0x2fa02cc2490996 0x1de07d805f00ce 0x28671287fb0565)) (q (w 0x1a7c0b0865d02d5 0x2a442ab40a98b7e 0x1cf405440bb8aaa 0x16fc58186a30e12) (w 0x2f627b80590153 0x2f4050c73b0141 0x2f6021804b0b7e 0x4643f8829106f1))) (q (q (w 0x56c18988df14d2 0x3d469b878700ce 0x137c2a88e1f01f6 0x5fc26d40bf901e) (w 0x29a408c87f10a2a 0x5342a884df11be 0x2fc41c814f0f0e 0x12c05e880f1072)) (q (w 0xc6c69b40bd8086 0xc3412c80a8817f 0x59c08540a98cae 0x1e1c3f8811901de) (w 0x154426f814f181e 0x2a440780bf029a 0x10c02584f7017a 0xdf40d5855a8153)))) (q (q (q (w 0x2862df80a0817b 0x30d44fc841317cd 0x1d6c0718e3f04de 0x2c0c384870b0db6) (w 0x1bc07b80a10f9e 0x1642df80bd1846 0x2ac06b405989ee 0x12dc188865305d6)) (q (w 0x12643f881a1104a 0x34744c18d0f0f0e 0x34c137814f1a72 0x20e451780f703a2) (w 0x10c0258059101e 0x126202cc0a900de 0x2a402c81330636 0x10e02e801b0086))) (q (q (w 0x5ec18c83130f99 0x14bc14882cd0d2e 0x343f64059856e 0x1e0c327810300b2) (w 0x167a02cc0071c42 0x14e41e784ab0eae 0xd7c158843b08a6 0x1644108bf719c6)) (q (w 0x12c41a882909ee 0x11441040598086 0x20a402c831b1732 0x5dc4a740458086) (w 0x158423c405986c2 0x61c02884630c6e 0x12dc0558643065e 0x3429784df0c9e))))) (q (q (q (q (w 0x195c18d81cc80a3 0x2d43f68051106a 0x12fc71d80591042 0x3dc69c878301a6) (w 0x1c41b806f1c42 0x20a4025804503a2 0x11602183fd0086 0xddc1e38c4b1091)) (q (w 0xe841d2845108a6 0x1c1c5c98eeb0046 0x1a5c18c83131492 0x20dc27b8291171e) (w 0x10c022804b000e 0x46446f810a80a3 0x1443f6815d09be 0x202c2a88e210f06))) (q (q (w 0x16602180450096 0x20d4050c65701bd 0x10c003883700b2 0x15c439405980ba) (w 0x34c25b800d1042 0x34e407b8783072a 0x1fb400388371c42 0x174028880b03a2)) (q (w 0x1142a880430096 0x20da025c05900de 0x34c147825910ea 0x24cc15783cf172a) (w 0x125411580f7072a 0x1fb418d806f1a72 0x12c41a81d10976 0x10e021804500b2)))) (q (q (q (w 0x7e2022c2df0ef5 0x388402282830136 0xae4148887902e2 0x204c0108806808b) (w 0x1dec01087788097 0x12c179804480a3 0x843f140458086 0x702022c0450fca)) (q (w 0x7e4225800f0282 0xcc16681a10892 0x1a5c18882b90522 0x7e2019c87902e2) (w 0xb343c281a10506 0x21e40b880331c42 0x43a019c2b90522 0x16625b805791be))) (q (q (w 0xfc06082f30065 0x114a019c0450086 0x11a424d81831246 0xcc3f787e91aea) (w 0x10c2f7804509ee 0x116003882c8067 0x1c40d80b1101d 0x2a600387f08137)) (q (w 0x3884055cc390f0d 0x2f601f80071072 0x10c019809b0152 0xbb413f81988067) (w 0x34c3738e3f02e2 0x3d402d805f00ce 0x17e15c82c901f6 0x64425c842d0115)))))) (q (q (q (q (q (w 0x3bc0cc816f0206 0x388402882830572 0x11f402580211032 0x17a010c0330086) (w 0x844018be502a6 0x1df2010c0330086 0x1b0c27e870d11f2 0x112422580568097)) (q (w 0x14602182b9037e 0xe8441183571b2d 0x16c0f683731766 0x6ec06e813d16be) (w 0x6fc15c84df01de 0x1447108785085e 0xcc01081250086 0x201425b84fc8067))) (q (q (w 0xcc40684330d86 0x39a010c0430042 0x1c41c40338c86 0x8602e802080a3) (w 0x5e471f815301d5 0x2c4403405f92da 0x22e092881280cf 0xdcc4ef406780ce)) (q (w 0xd5c0ec89190342 0x168c7318d7902e2 0x1f9a05fc06f0c86 0x1f9202fc06100be) (w 0x8402f881115fa 0x1bc55e844680bf 0x54c0bc8e3f12da 0x3bc4598a1a8183)))) (q (q (q (w 0x343c0d081d10686 0x2c4517881112da 0x10c32780bf00be 0x17e033802100de) (w 0xcc40280610181 0x84021805f048e 0x3884025403380ce 0x2fc25f84f71abe)) (q (w 0x12c21986e28097 0x8402180670066 0x203405888188067 0x389c05a404b8066) (w 0x5a202fc7ef0522 0xa042d3808300ea 0x38840e887850ede 0x15c4246897f01a6))) (q (q (w 0x10c406805f0a5e 0xcc415804b07ee 0x724010c05d0042 0x12e003881a8067) (w 0x1ffc45a405f83d2 0xc6c02f8009009a 0x132004c0450572 0x114003818b0ae2)) (q (w 0x1c40740098012 0x840048042809b 0x48c35140098066 0xe841bb85530842) (w 0x1cf47758023074a 0x943838b930e5e 0x292411283131b46 0x48443c869711c6))))) (q (q (q (q (w 0x29fa010ce210522 0x8e103870f04ea 0x8a012c16314fd 0x319c71080770626) (w 0x2ae2011c02502a6 0x38c0008ae10546 0x963798eeb01ee 0xa5406d81b108b9)) (q (w 0x1bf40128003000a 0x1c2438386db0de6 0x197457540038012 0x1a8c34f86150c2e) (w 0x10c2f780230b9a 0x17bc01080030012 0xe0048e3b0086 0xc18c8e250689))) (q (q (w 0x1651c800e8007 0x10c2f780a10005 0x8627b809a8007 0x8e1488b8f01f9) (w 0x203a012c41b1035 0x2f405487eb0156 0x1447108021004a 0x200a001c0030086)) (q (w 0xa00bc80f002e 0x17402185ef01ca 0x1a7c32e84ce8007 0x1cf44c185530d46) (w 0xddc3e78da30686 0x2cc69c8a2f06fa 0x2ae2010cae300de 0x963e782af0c3a)))) (q (q (q (w 0x1b4c21083ab1d99 0x1cbc39a80191012 0x38ec6d183430e0e 0x2b9448c83c51c42) (w 0x945718a2f0042 0x1bc07b8d390166 0x3dc05980250636 0x8a00ccd3900de)) (q (w 0x2aba010c2911c4e 0x13c77a8137004e 0x20c4b7809f001e 0x31c04084df0502) (w 0x1e1c40d842f001a 0x840548017000e 0x647108e3b02a6 0x3dc0a680d31a72))) (q (q (w 0x154402185ef145e 0x174001806f0012 0x2600388248007 0x2b4a006c007106d) (w 0x1c5944017832e 0x17340d28e9a8033 0x34541f280148043 0xec24d84b90962)) (q (w 0x8e1f88c4a802b 0xef2012c003022d 0x9e2df8cbb01a6 0xce209847f10d5) (w 0x29fa021c64f07e9 0x54c3578b010126 0xa5c01c404f8cae 0x9841a182cd0c32))))))) (q (q (q (q (q (q (w 0x6a45328d1d043e 0x28c65f403980de 0x23dc6588b130792 0x3164118405f8cae) (w 0x18d419680030c8e 0x23da030c5a31826 0x16c07d4067847e 0xc8417c81a1006a)) (q (w 0x97c54d8221009e 0x17bc0a9834b068e 0xb2c030404f8006 0x2c82030c003056a) (w 0x20e45b489d10092 0x1c299804f00c2 0x2d82024c5ef02a6 0x1843f7404f80c2))) (q (q (w 0x124054804f00ce 0x12600182b50596 0x2c0c0d48ae70ba1 0xd1c59383e305f6) (w 0x13e3b181530696 0xda024cae30091 0xde2818507098e 0x33c00784ef02c9)) (q (w 0x226c4ae862d0b5e 0x237c19688971d5a 0x1d60018647126a 0x6cc03185bf04e9) (w 0x1bf4369871101f6 0x2c0c17c8b4f169a 0x1294251832115b2 0x36401b80030442)))) (q (q (q (w 0x3d41a38a491536 0x2da201bc1530696 0x13dc364849b00ea 0xdc4078837143e) (w 0x18e00180070596 0x54c1a5826f009d 0x13c5408836809f 0x18c5748abd0172)) (q (w 0x1240238153000e 0x57a024c4f700ba 0x2dd41d6404f8292 0x1de48a823080c7) (w 0xc323813f0579 0x20e00182be8103 0xb1a049c0030585 0xc160409b8006))) (q (q (w 0x28600182c4813f 0x602051c0030579 0xc32240ab8006 0x2d600186468163) (w 0xa7a05cc0030539 0xc19240bd8006 0x306001819a817f 0x2362068c0030659)) (q (w 0xc0c640d78006 0x37e001893481b7 0x212a071c0030641 0xc4bc40e58006) (w 0x3ae001898481cf 0x65207ac0031319 0xc4d440fd8006 0x40e001851c81ff))))) (q (q (q (q (w 0xc3a084c003173d 0xc154410f8006 0x4660018904822f 0x332086c0030219) (w 0xc19840cd8006 0x33e00180ce8243 0xc8a092c0030499 0xc4f2412f8006)) (q (w 0x46e001811a8267 0x63a09bc0030595 0xc017413d8006 0x4fe00182d4805f) (w 0x6d20a0c00308d9 0xc13941498006 0x596001832a82c7 0x3c20b4c00304a1))) (q (q (w 0xc01e40f18006 0x4d60018134807b 0xd20a8c00302a1 0xa5c0f240038006) (w 0x96440086af0c3e 0x195c0d489b7059a 0xdfc4e0835a806b 0x28220b5cd6507c2)) (q (w 0x16f42eb869f0312 0x2d42d181410306 0x9411e817c8283 0x45c2eb817c82db) (w 0xc742ae416f821a 0xc2c41f887d062a 0x5cc11e81ca82e7 0x21f42de85671a22)))) (q (q (q (w 0x57c064890682ef 0x36c05e8151024e 0x277c40a838b02fa 0x15c4086852f016a) (w 0x5b437440bd8c9e 0xe04645800f0952 0x16242d283f111ee 0x16f408b86af107e)) (q (w 0x43429780b510fa 0x32632785e90cae 0x312c08bc38d089d 0xb3446483ed0c3e) (w 0x1840d48127936e 0x18602480071036 0xad41f886e100cd 0xd441f869f026e))) (q (q (w 0x18440c86570a66 0x1c40d881708aa 0xa5c0ce40618092 0x91a0b6c2cd0c3e) (w 0x3a030c04900c2 0x19a4012869507b2 0x193c6bc816f017e 0x206440185a30bd2)) (q (w 0x14bc02480b500ba 0x124003881b0192 0x12440b80611026 0x39a2030c049048e) (w 0xe840be84230bba 0x169409781cf001e 0x151c3a2811f06ae 0x18bc3188ddb021e)))))) (q (q (q (q (q (w 0xad409b80b50c5a 0x24b438a40bf81ce 0x2baa064c5cb0aa6 0x1a7c35186150c2e) (w 0x3452064c4ff0192 0x1552087c1af0b96 0x185432e8ac30196 0x32ec34f86a301a6)) (q (w 0x292402480c9021e 0x32e03084df017e 0xe94226882718a9 0x11e431d816906ae) (w 0x156456181cf06e6 0xb44069861d02ce 0x32c16988c9059a 0x39c26f8159017e))) (q (q (w 0x14403085510092 0x361a05fc0610386 0x2f240be85a5004a 0x4342f4864f087e) (w 0x2d405f882b0a5e 0x2fe03081c3026e 0x32e024859300cd 0x1d142c488db0141)) (q (w 0x2d431786330a8e 0x2dc3758750821f 0x1cf409140b78b3a 0x1abc33d8709172a) (w 0x4dc22a80ca823f 0xa091c0bf056a 0x53c12f8787023a 0xb341a383450342)))) (q (q (q (w 0xe00386190cee 0xddc36c8eeb06d1 0x5a66ef87090e0e 0x322c16780b705f9) (w 0x5a205bc297062a 0x33ba0b7c1ad035e 0x18740b485570b9e 0xb4c16682d101b2)) (q (w 0x1abc08780b702de 0x14cc25484a10006 0xe52482b5026e 0x114c30c8361121d) (w 0x4c542831d00ee 0xad409b8a490006 0x18409184df01be 0x4bc0be4003817e))) (q (q (w 0x434327843f0e8a 0xc06580450a5e 0x2d409b82b5017e 0x124093400388aa) (w 0x57a009c1a908aa 0x2f41c58045819e 0x1d1404940b793be 0xb340ec828f02e2)) (q (w 0x56405b81a10127 0x14bc2b8806f01be 0x1a6405a80e70116 0x2f42578c14817b) (w 0x12404585e90282 0x142009c1fb0026 0x283a009c01301ce 0xc0098533006a))))) (q (q (q (q (w 0xe407d403580c2 0x24a01cc53300de 0x52a049c06f016a 0x6844ef80b70716) (w 0x17a406f81590126 0xe4416852f0ae2 0x4c33981fb000e 0xe01a80610006)) (q (w 0x5b2009c05d0865 0x195c35781a904b2 0xd643e883f07e2 0xb3430f8c9d1895) (w 0x4dc15a80ca8073 0x15c40d18092816f 0xd45f281730a5e 0x3c1c02e80b703f6))) (q (q (w 0x1840038b290026 0x128403b40038006 0xd60d382f08027 0x76454d821f02d9) (w 0x214441f803503b6 0x1d14050403580de 0x1de05a862f0c66 0x284018863d0235)) (q (w 0x34409b80b50232 0x329c60d81068127 0x4843a286350c76 0x34446f80770126) (w 0x115405a80cb106a 0xc0ac84df026e 0x4542b9407780c2 0x2de0fa81f30242)))) (q (q (q (w 0x195435080230d3d 0x2d41e185af194e 0x3452011c0d10092 0xa3c16681af0192) (w 0x28405b8082817b 0x8c30383e5017a 0x2d441a80d111be 0x56409b84550092)) (q (w 0x8e001807700c2 0x2de2548a85023d 0x9643578cc902d6 0x8c32b887d107e) (w 0x154422a80490a66 0x5c404040238006 0xb6441a80d114ca 0xc2a880c503f6))) (q (q (w 0xadc03b40238046 0x1de00180231052 0x97c4fe89cf0229 0x5c40608a5902be) (w 0x512040c52f0102 0x28c04181210c7e 0x329c31b81448107 0x20c060854302be)) (q (w 0x34406f81590102 0x7ec01a883511be 0x20a432784df00ee 0x18402480b50046) (w 0x21da011c4550006 0x12a4250886b118a 0xc011800c806b 0xaaa001c00307fa)))))))) (q (q (q (q (q (q (q (w 0x11544ec402380e6 0x19c25486570026 0x70c3f782b5026e 0xc02487e50fda) (w 0x1f9407387ec80c3 0x17a033c0490006 0x20fa02fc3a90952 0x1ce32b86af02d6)) (q (w 0x964037885100be 0x18403387ef0a66 0x15c40bb405f8006 0x17c3f4807b0a5e) (w 0x1fb403080670fde 0x2a40018ebb0006 0x89407140038006 0x17e0ed81dd0346))) (q (q (w 0x3740168745009d 0x37c0ab852f056e 0x1f64013877b1026 0x1242f780b508fa) (w 0x4d2027c003026e 0x5c403a80d1002a 0x1bc36481fb03ba 0x1a6400185ef04de)) (q (w 0x560248819009e 0xfb430d811710d5 0x8646b9855717c2 0x204a027c1a90b7e) (w 0x11540658027056e 0xc00a8049026e 0x5c409d402788fa 0x2d413789d903ba)))) (q (q (q (w 0x115402788130a5e 0x12401384c900de 0x12412380150006 0x17e4134844c802b) (w 0x1b5c20983590ea2 0x19741bb81ad0dd2 0x214c0b08efd0c2e 0x307c2df8b03079a)) (q (w 0x1b42013c0030a66 0x21ac267874106ce 0x185c32e855507da 0x292445b80d90c2a) (w 0x13e2df8cbb0d3e 0x132441f85c51895 0x1154024808b10fa 0x3692030c0270006))) (q (q (w 0x57c08a8067811a 0x37c0928163005a 0x137c25b80d111be 0xcc464407582b6) (w 0xe140d0839d001e 0x17142b2856706e6 0xce32784550b7a 0xf3465d8b03196d)) (q (w 0x16240248d9b0066 0xf6c1b7801d06ae 0xc05a81370a8e 0x18429782b70236) (w 0x2bc089809e8067 0x3b431f81431b4a 0x4d40858145011a 0xc2f780b511be))))) (q (q (q (q (w 0x171461a406189be 0x29842654077881a 0x1ecc68a40818346 0x25c02f81a715b2) (w 0x1246a0806f1306 0x27e019800304de 0xe7a057c0d501ed 0x119400080691012)) (q (w 0x85424386210532 0x40439187271a6a 0x22041a5831507c2 0x29cc2e384bd1a82) (w 0x14cc43e86c5107e 0x5422a86990bde 0xcc429826f0ce6 0x6001809f0cae))) (q (q (w 0x353c2f885f30f21 0x21f441f89d90b7a 0x3c1a019c6571162 0x5643a280cb0126) (w 0x9c5f2852f056e 0x4dc0008015016a 0x1ecc56c401580ba 0x3d40198d1500be)) (q (w 0x14bc6a080970622 0x76c5f28171034e 0x9bc68181fb03ba 0x1bc00180010092) (w 0x1e1a000c05d002a 0x17bc00ace2100ea 0x57c6d280ac804f 0x148c3538099012a)))) (q (q (q (w 0x37c26f816714d2 0x4c406d405f82b2 0x31a40b1807d00d3 0x1f643c3802d00be) (w 0x17e0ac80df0bde 0x126c15b80b51bad 0x1b1402f852f007a 0x2d40ac802700a2)) (q (w 0x1c40781370bde 0x4024804b0006 0x6c40d402780ba 0x20b438c80828037) (w 0x7ec0ee8d1d02e2 0xf603785ef04de 0x1242f7801b09be 0x405a8003004e))) (q (q (w 0x60008019000e 0x24200dcc1f0005 0x4940af80ed00ce 0x237c06884b70216) (w 0x56c26f80df005a 0x1dd400d87ef004f 0xc2f785bf185e 0x1243f280a9000e)) (q (w 0x9403f401b8002 0xe141ce83050812 0x442de856506e6 0x1dd4015815b0262) (w 0xd5c0188bab06de 0x151c08d858907b6 0x1fa403d852f056e 0xc09b80b50036)))))) (q (q (q (q (q (w 0x4600080490fca 0x1ba42d0865d0025 0x27e42098171044e 0x2c0c03b8c3503ba) (w 0xb642df853304de 0xc05985ef0aa2 0x4054801100de 0x7ec06880608027)) (q (w 0x1c036877502b6 0x4c3f4801100f6 0x43f280030bde 0xcc3f7401b8092) (w 0x2a4037852f0036 0x1fa4008807b08aa 0x402480030026 0x522000c0011d76))) (q (q (w 0xe000802f15ae 0x4008c02f145d 0x41404340018006 0x3b404680710286) (w 0x554170400382ae 0x195c592829b15ce 0x1e408e80868027 0x342455989d88037)) (q (w 0xa3438f8b88804b 0xfc426787150e86 0x13fc1d386a10d3e 0xae058835f0936) (w 0x21a018c4a315ed 0x1fa446f80dd038e 0x4c3ba841f0fde 0x37c4918af30a9e)))) (q (q (q (w 0xdc52687e70fda 0x4e0008ae302a6 0x93c54d802901f5 0x6c014ca490696) (w 0xae01584528037 0x237c068801b0222 0xd7c012881901be 0x20443f2881708fa)) (q (w 0x11a009c0010026 0x6e2f78ae3006e 0x2064019c0d10055 0x1f94027835f004a) (w 0x4009801b1022 0x57c04d81968027 0x2e407780df05d2 0x6e078813f0ca6))) (q (q (w 0x57a023c01315c6 0x5a024c0ff01ae 0x8741338175145a 0x5441b8405f8172) (w 0x3c25c8085014a 0xe5c3bd80c702ae 0x34446f80e312f6 0xbc05c88190162)) (q (w 0x2b6402f883f0002 0x40178e4b1022 0x2044620808e80bf 0x6c02f84bd0002) (w 0x3c1a009c013008e 0x2b8c01b404799fe 0x6f201bc0131006 0x35c0248197028e))))) (q (q (q (q (w 0x2b8c023813f02ca 0x201440180370fc6 0x112009c0010026 0x4a43d44037819a) (w 0x171458186a31976 0x1a7c30a850c808b 0x4a022c5c5008a 0x4555401380ba)) (q (w 0x13dc6af8056808f 0x208440280130002 0x12600088230002 0x11e0248455008d) (w 0x9641f880b700e5 0x195c27b883f0d3e 0xe2024c0470026 0xfc400984f7048a))) (q (q (w 0xe632b869f107e 0xe401a8a851629 0xfc4357804909ee 0x195c009869f107e) (w 0x6c3f34035808e 0xe60008035100a 0xbc01c8e4b02e5 0x11c02480350fce)) (q (w 0x57a01ac05d0002 0x1e14001c0230006 0x137c01480df029e 0x8e00980590026) (w 0xb4c76187171c55 0x6a4010850d059a 0x13fc59940218a56 0xd7c1d9828d153a)))) (q (q (q (w 0x8c5bd806f14ce 0x8e01a801309ee 0x4c27b8ab31895 0xd443e883f07e2) (w 0x14c2011c0230073 0x3a46d780fd037e 0x594072815f088a 0x2e4329813f01e2)) (q (w 0x1fba023c0010162 0x6e40c440498036 0x2e40b28047002e 0x4c02c8048802f) (w 0x443f740478046 0x8c009804700b2 0x56400240238072 0x8c01f8012800b))) (q (q (w 0x227c00240398072 0x1b0c25b80d101d6 0x8c4068013000b 0x16c12f81fe807f) (w 0x34c01780f90696 0x4fc32881bf05d6 0x342415d40478172 0x2c9402388070326)) (q (w 0x1d9432b829b005e 0xe43f18035007e 0x3a0c01440238046 0x4c34c87ed004e) (w 0x5c01188351016 0xa601188351016 0x1fb41af80210065 0x20d401a801309ee))))))) (q (q (q (q (q (q (w 0xa400880290046 0xd400984f7004a 0x37c26f80028043 0x1b440d48b5a8007) (w 0x82011c06503b6 0x96681802180ba 0x2072014c001014d 0xce00087e7004a)) (q (w 0x208c3ec80270ef9 0x842f780130d32 0x3b6c1b640358002 0xdc0af813d1b3e) (w 0x37c415802d01ba 0x1e140ae804f09be 0x4c27b86990d8a 0x401087d90bde))) (q (q (w 0x13dc027808a8073 0xaa01fc0210026 0xd7c00984f70622 0x3cc66582d28057) (w 0x3841ce83a50082 0x1a7a020c35f1492 0x1042fa85f7127a 0xac1a3834504ca)) (q (w 0xe401f855106be 0x1dd201ac021006a 0x1fbc4918bdb004e 0x17bc0098699006a) (w 0x8a013c0010042 0x1bc4c18919034e 0x208c52480450d72 0x4010802704de)))) (q (q (q (w 0xc4452d80828047 0x4c0198d410e1a 0x2c4010826f0bde 0xac6a040338002) (w 0x8401280230066 0x1eda011c02703f6 0x28c01b8ce30076 0x1f9c0fd8d410622)) (q (w 0x1dc52c81710002 0x9bc01187e700ca 0x8e0008021004e 0xd5c262813d0205) (w 0x2e2406e8053005a 0x17c42ca877d0016 0x133c6a784ff0b16 0xf441f087230e92))) (q (q (w 0x21f43ec85c70b8a 0x13dc34c8c1f107e 0x19cc01085ef0026 0x148a005c0010046) (w 0x11fc3be810b0186 0x1d2469a84cf0b16 0xd2c1f0814d0202 0x29cc25e85c71a82)) (q (w 0x9bc41f887d0fb2 0x1b1400984f70016 0x842f780230ce6 0x2ea005c0010d32) (w 0x14ac55d8ed91606 0x122011c0210b7e 0x8404e82c9002e 0x2a00bc00b005e))))) (q (q (q (q (w 0x4cc52c40258036 0x392c0108213157a 0x9bc1a68055062a 0x2c0178021004a) (w 0xa4406400b802e 0x3ea00bc00b0026 0x17fc055801f0686 0x1b5c2b48acf0dde)) (q (w 0x171418a831d0dd2 0x23dc1bf84810b8e 0x5c2c5883f10fa 0x400588050042) (w 0x4e0148012802f 0x29cc44083151141 0x2046a08013101a 0x843f1801704de))) (q (q (w 0x4e000800b100a 0x19440df892105d5 0x2c4028023100e 0x4fc01780b90592) (w 0x2c37180010026 0x22005c05d0002 0x18a004c00b0002 0x4e0a980311496)) (q (w 0x4c02580590029 0x20e405887ff1a96 0x14ac00c80070fe2 0x56000800b0012) (w 0x1e1a00bc00919fe 0xeb40018b75029e 0xd7c684800d1a96 0x2e1c003804d076a)))) (q (q (q (w 0x14ac05480170096 0x17400580150012 0x17400d880e8007 0x2c00180070013) (w 0x37471087868007 0xc41680df02be 0x11f2006c00b101e 0x4ac096847302b2)) (q (w 0x10c00784b90112 0x33c46f80d10c9e 0x284147863f1dba 0x3409e80d1019e) (w 0x203c001882d0162 0x2e1400940038016 0x1a4092400f82a6 0x16c035878700fa))) (q (q (w 0x20941f283b3082a 0x4e000800b02b2 0x1c5c084861d059d 0x12c00987290de6) (w 0x743ff8d09001e 0xc41c8ab3001a 0x1fc4000800b104a 0x24003805d0016)) (q (w 0x12a001c0070016 0x26005800315c6 0x361af83b31a59 0x1ca40a78b8d0271) (w 0x1441c8d09001a 0x299c14684f70bde 0xd7c03783b3015e 0x4001800b104a)))))) (q (q (w 0xf40588050800b 0x137c00288371ab6 0x2402e804d0152 0x4001800b104a) (w 0x380030022 0x0 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h12 h14 h15 h28 h31 h32 h33 h36 h42 h44 h52 h53 h58 h59 h60 h64 h76 h78 h79 h96 h100 h106 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749052 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4102,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1041,(R u101 Z1997 101),Z2887⟩,⟨Z286,Z1224,(R u37 Z2278 37),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u85 Z1481 85),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3506⟩,⟨Z904,Z1785,(R u101 (R u85 Z2736 85) 101),Z3913⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4144,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1078 21),Z2035,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z373,(R u121 Z1271 121),(R u42 Z2335 42),(R (R (R (R Z3234 u31 31) u59 59) u64 64) u191 191)⟩,⟨(R u78 Z717 78),(R Z1525 u14 14),Z2484,Z3649⟩,⟨Z936,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R Z2778 u53 53),Z4002⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1133 21),(R u57 Z2080 57),(R u121 Z2945 121)⟩,⟨(R u65 Z440 65),Z1337,Z2385,Z3298⟩,⟨(R u79 Z771 79),(R Z1601 u96 96),Z2574,Z3752⟩,⟨Z972,(R u101 (R Z1904 u69 69) 101),Z2812,Z4026⟩⟩,⟨⟨(R u36 Z151 36),(R u32 Z1187 32),Z2198,(R u57 Z3124 57)⟩,⟨Z532,Z1385,Z2416,Z3372⟩,⟨(R u21 (R u1 Z836 1) 21),(R u42 (R u36 Z1727 36) 42),Z2630,Z3823⟩,⟨Z1020,(R u101 Z1941 101),Z2850,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4128,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1060 85),Z2011,Z2906⟩,⟨(R u78 Z291 78),(R Z1232 u96 96),(R u37 Z2290 37),Z3197⟩,⟨(R u78 Z651 78),(R u85 Z1488 85),Z2466,Z3524⟩,⟨Z920,Z1810,Z2753,Z3981⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4150,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1085 21),Z2051,(R u121 Z2933 121)⟩,⟨Z400,Z1288,(R u42 Z2346 42),Z3246⟩,⟨(R u78 Z721 78),(R u78 Z1543 78),Z2488,Z3665⟩,⟨Z945,(R u37 Z1875 37),Z2793,Z4008⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1156 85),(R Z2112 u106 106),(R u121 Z3036 121)⟩,⟨(R u65 Z450 65),Z1341,Z2394,(R (R Z3315 u96 96) u124 124)⟩,⟨(R u79 Z775 79),(R (R (R u32 (R Z1630 u31 31) 32) u64 64) u160 160),Z2590,Z3757⟩,⟨Z982,(R u37 Z1908 37),Z2816,Z4032⟩⟩,⟨⟨(R u36 Z157 36),Z1195,Z2207,(R u121 Z3138 121)⟩,⟨Z554,Z1390,(R u79 Z2421 79),Z3428⟩,⟨(R u85 (R u65 Z862 65) 85),(R u42 Z1732 42),Z2643,Z3866⟩,⟨Z1027,(R u37 Z1960 37),Z2855,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4133,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1065 85),(R u36 Z2022 36),Z2910⟩,⟨Z333,(R u57 Z1239 57),(R u101 Z2316 101),Z3207⟩,⟨(R u78 Z700 78),Z1500,Z2473,Z3550⟩,⟨Z924,(R Z1814 u100 100),Z2767,Z3985⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4159,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1107 85),(R Z2058 u100 100),(R u121 Z2937 121)⟩,⟨Z404,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R u78 Z2365 78),Z3258⟩,⟨(R u79 Z756 79),(R Z1548 u96 96),Z2537,Z3689⟩,⟨Z957,(R u101 Z1890 101),Z2797,Z4014⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1166 85),(R (R (R (R u42 (R Z2141 u10 10) 42) u44 44) u58 58) u170 170),(R u121 Z3040 121)⟩,⟨(R (R Z509 u76 76) u106 106),(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2406 u15 15),Z3319⟩,⟨(R u12 Z795 12),(R u101 (R u65 Z1698 65) 101),Z2594,Z3810⟩,⟨Z989,(R u101 Z1932 101),(R Z2829 u53 53),Z4040⟩⟩,⟨⟨Z173,Z1201,Z2218,Z3155⟩,⟨Z558,Z1422,(R u79 Z2427 79),Z3489⟩,⟨Z883,(R (R Z1762 u100 100) u106 106),Z2674,Z3900⟩,⟨Z1032,(R u37 Z1972 37),Z2862,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4139,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1073 85),(R u36 Z2028 36),(R u57 Z2925 57)⟩,⟨(R u79 Z344 79),(R u57 Z1251 57),Z2325,Z3211⟩,⟨(R u78 Z705 78),(R u32 Z1511 32),Z2480,Z3613⟩,⟨Z928,(R u36 Z1825 36),Z2771,Z3997⟩⟩,⟨⟨⟨Z87,Z4167,Z87,Z87⟩,(R u85 Z1112 85),(R u57 (R u42 Z2067 42) 57),(R u121 Z2941 121)⟩,⟨(R u1 Z420 1),Z1328,(R u78 Z2375 78),Z3262⟩,⟨(R u79 Z766 79),(R u79 Z1596 79),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3745⟩,⟨Z967,(R u101 Z1895 101),Z2803,Z4018⟩⟩,⟨⟨Z139,(R u85 Z1170 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z3111 57)⟩,⟨(R u12 Z520 12),Z1374,(R u79 Z2412 79),Z3325⟩,⟨(R u79 (R u78 Z807 78) 79),(R u42 (R u36 Z1723 36) 42),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3816⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1936 101),Z2840,Z4045⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z1215,Z2222,Z3178⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u21 Z1452 21),Z2437,Z3498⟩,⟨Z898,(R u36 Z1773 36),(R (R Z2694 u100 100) u124 124),Z3908⟩,⟨Z1037,(R u101 Z1987 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4124,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1046 21),(R u101 Z1998 101),Z2888⟩,⟨(R u78 Z287 78),Z1227,(R u37 Z2281 37),Z3186⟩,⟨(R u79 (R u78 Z647 78) 79),(R u85 Z1482 85),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3517⟩,⟨Z905,(R Z1791 u33 33),(R u101 (R u85 Z2742 85) 101),Z3914⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4146,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1080 21),Z2045,(R u121 Z2930 121)⟩,⟨Z386,(R u121 Z1274 121),(R u42 Z2340 42),(R (R (R (R Z3236 u31 31) u59 59) u64 64) u191 191)⟩,⟨(R u78 Z718 78),(R u78 Z1532 78),Z2485,Z3651⟩,⟨Z941,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2790,Z4003⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1141 21),(R u121 Z2102 121),(R u121 Z2977 121)⟩,⟨(R u65 Z441 65),Z1338,Z2387,Z3304⟩,⟨(R u79 Z772 79),(R u32 Z1620 32),Z2580,Z3754⟩,⟨Z979,Z1905,Z2813,Z4027⟩⟩,⟨⟨(R u12 Z152 12),Z1189,Z2201,(R Z3129 u53 53)⟩,⟨(R Z538 u15 15),Z1387,(R u79 Z2417 79),Z3378⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1728 36),Z2639,Z3824⟩,⟨Z1022,Z1957,Z2851,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4129,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1061 85),(R u36 Z2016 36),Z2907⟩,⟨(R u78 Z293 78),(R Z1233 u96 96),(R u101 Z2304 101),Z3199⟩,⟨(R u78 Z654 78),(R u85 Z1490 85),Z2467,Z3525⟩,⟨Z921,Z1811,Z2764,Z3982⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4152,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1103 85),Z2052,(R u121 Z2934 121)⟩,⟨Z401,Z1293,(R Z2353 u14 14),Z3247⟩,⟨(R u78 Z722 78),Z1544,(R u57 Z2490 57),Z3666⟩,⟨Z946,(R u37 Z1879 37),Z2794,Z4009⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1157 85),(R u42 Z2122 42),(R u121 Z3037 121)⟩,⟨Z455,Z1355,Z2399,(R (R Z3316 u96 96) u124 124)⟩,⟨(R u79 Z776 79),(R (R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64) u160 160),Z2591,Z3765⟩,⟨Z983,(R u37 Z1910 37),Z2823,Z4033⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R u32 Z1197 32),Z2211,(R u121 Z3143 121)⟩,⟨(R u79 Z555 79),Z1391,(R u79 Z2424 79),Z3441⟩,⟨(R u85 (R u65 Z868 65) 85),Z1757,Z2644,Z3868⟩,⟨Z1028,(R u37 Z1961 37),Z2856,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4134,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1066 85),(R u36 Z2023 36),Z2911⟩,⟨(R u79 Z334 79),(R u57 Z1242 57),(R u101 Z2317 101),Z3208⟩,⟨(R u78 Z702 78),(R u32 Z1501 32),Z2475,Z3551⟩,⟨Z925,(R Z1815 u100 100),Z2768,Z3986⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4161,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1108 85),(R Z2059 u100 100),(R u121 Z2938 121)⟩,⟨Z405,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),Z2369,Z3259⟩,⟨(R u79 Z761 79),(R u79 Z1591 79),Z2541,Z3690⟩,⟨Z959,(R u101 Z1891 101),Z2798,Z4015⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1167 85),(R (R (R (R u42 (R Z2143 u10 10) 42) u44 44) u58 58) u170 170),(R u121 Z3041 121)⟩,⟨Z512,(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155),(R Z2408 u15 15),Z3321⟩,⟨(R u32 (R u12 Z796 12) 32),(R u101 (R u65 Z1703 65) 101),Z2613,Z3811⟩,⟨Z990,(R u101 Z1933 101),Z2837,Z4041⟩⟩,⟨⟨Z179,(R u32 Z1202 32),Z2219,Z3158⟩,⟨(R u12 Z570 12),(R (R (R Z1443 u76 76) u96 96) u124 124),(R u79 Z2428 79),Z3491⟩,⟨Z894,Z1765,Z2677,Z3901⟩,⟨Z1033,(R u37 Z1973 37),Z2863,Z4084⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4140,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 (R Z1075 u69 69) 85),(R u36 Z2029 36),(R u57 Z2926 57)⟩,⟨(R u79 Z346 79),Z1256,Z2329,Z3225⟩,⟨(R u78 Z706 78),(R u32 Z1513 32),Z2481,Z3644⟩,⟨Z929,(R u36 Z1831 36),(R Z2774 u53 53),Z3998⟩⟩,⟨⟨Z88,Z1128,(R u57 (R u42 Z2070 42) 57),(R u121 Z2942 121)⟩,⟨(R u1 Z421 1),Z1331,(R Z2376 u106 106),Z3263⟩,⟨(R u79 Z767 79),Z1597,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3746⟩,⟨Z969,(R u101 Z1896 101),Z2804,Z4021⟩⟩,⟨⟨Z141,(R u85 Z1171 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z3112 57)⟩,⟨(R u12 Z521 12),Z1375,Z2413,Z3326⟩,⟨(R u79 Z812 79),(R u36 Z1724 36),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3817⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1937 101),Z2841,Z4046⟩⟩,⟨⟨(R (R Z271 u5 5) u14 14),Z1218,(R (R (R (R Z2273 u76 76) u100 100) u106 106) u124 124),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R (R (R u12 (R Z591 u10 10) 12) u28 28) u44 44) u140 140),(R u21 Z1456 21),Z2439,Z3500⟩,⟨Z899,(R u36 Z1774 36),(R (R Z2697 u100 100) u124 124),Z3909⟩,⟨Z1038,(R u101 Z1988 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4094⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4125,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1050 21),(R u101 Z2000 101),Z2896⟩,⟨(R u78 Z288 78),(R Z1229 u96 96),(R u37 Z2284 37),Z3193⟩,⟨(R u79 (R u78 Z648 78) 79),(R u85 Z1484 85),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3519⟩,⟨Z906,Z1808,(R u101 (R u85 Z2745 85) 101),Z3916⟩⟩,⟨⟨⟨(R (R Z61 u10 10) u130 130),Z4147,(R (R Z61 u10 10) u130 130),(R (R Z61 u10 10) u130 130)⟩,(R u21 Z1081 21),Z2046,(R u121 Z2931 121)⟩,⟨Z392,(R u121 Z1277 121),(R u42 Z2341 42),Z3239⟩,⟨(R u78 Z719 78),Z1533,Z2486,Z3661⟩,⟨Z943,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2791,Z4004⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1142 21),(R u121 Z2106 121),(R u121 Z2979 121)⟩,⟨(R u65 Z443 65),Z1339,Z2388,(R (R Z3312 u96 96) u124 124)⟩,⟨(R u79 Z773 79),(R (R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64) u160 160),Z2588,Z3755⟩,⟨Z980,(R u37 Z1906 37),Z2814,Z4029⟩⟩,⟨⟨(R u12 Z155 12),(R u32 Z1191 32),Z2204,(R u121 Z3132 121)⟩,⟨(R u79 Z550 79),Z1388,(R u79 Z2418 79),Z3424⟩,⟨(R u21 (R u1 Z847 1) 21),(R u42 Z1729 42),Z2641,Z3825⟩,⟨Z1023,Z1958,Z2852,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4131,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1062 85),(R u36 Z2017 36),Z2908⟩,⟨(R u79 Z331 79),(R Z1234 u96 96),(R u101 Z2307 101),Z3205⟩,⟨(R u79 Z657 79),(R u85 Z1493 85),Z2469,Z3545⟩,⟨Z922,(R Z1812 u100 100),Z2765,Z3983⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4153,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1104 85),Z2053,(R u121 Z2935 121)⟩,⟨Z402,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2358,Z3252⟩,⟨(R u78 Z723 78),(R u78 Z1545 78),(R (R Z2511 u33 33) u53 53),Z3668⟩,⟨Z954,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2795,Z4010⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1158 85),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R u121 Z3038 121)⟩,⟨(R u78 Z491 78),(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155),Z2403,Z3317⟩,⟨Z777,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2592,Z3773⟩,⟨Z985,(R u37 Z1911 37),Z2824,Z4034⟩⟩,⟨⟨(R u36 Z160 36),(R u32 Z1199 32),Z2214,(R u121 Z3144 121)⟩,⟨(R u79 Z556 79),Z1392,Z2425,Z3446⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R Z1759 u100 100) u106 106),Z2645,Z3872⟩,⟨Z1029,(R u37 Z1969 37),Z2858,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4136,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1068 85),Z2025,(R u57 Z2923 57)⟩,⟨(R u79 Z335 79),(R u57 Z1245 57),(R u101 Z2320 101),Z3209⟩,⟨(R u78 Z703 78),(R u32 Z1504 32),Z2476,Z3560⟩,⟨Z926,(R u36 Z1819 36),Z2769,Z3990⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4163,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1109 85),(R Z2060 u100 100),(R u121 Z2939 121)⟩,⟨Z406,Z1325,(R u78 Z2370 78),Z3260⟩,⟨(R u79 Z762 79),Z1592,Z2551,Z3694⟩,⟨Z960,(R u101 Z1892 101),Z2799,Z4016⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1168 85),Z2170,Z3105⟩,⟨(R u12 Z515 12),Z1372,Z2409,Z3322⟩,⟨(R u32 Z797 32),(R u101 (R u65 Z1704 65) 101),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3813⟩,⟨Z1001,(R u101 Z1934 101),Z2838,Z4042⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1205,Z2220,Z3167⟩,⟨(R (R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44) u140 140),(R (R (R Z1445 u76 76) u96 96) u124 124),Z2429,Z3495⟩,⟨Z896,(R u36 Z1770 36),Z2680,Z3902⟩,⟨Z1035,(R u101 Z1985 101),Z2869,Z4086⟩⟩⟩,⟨⟨⟨⟨Z35,Z4141,Z35,Z35⟩,Z1076,(R u36 Z2030 36),(R u57 Z2927 57)⟩,⟨(R Z349 u69 69),(R u121 Z1265 121),(R u42 Z2330 42),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z707 78),(R u32 Z1515 32),Z2482,Z3645⟩,⟨Z930,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R Z2776 u53 53),Z4000⟩⟩,⟨⟨(R u1 Z90 1),Z1129,(R u57 (R u42 Z2074 42) 57),(R u121 Z2943 121)⟩,⟨(R u65 Z434 65),Z1335,Z2382,Z3292⟩,⟨(R u79 Z769 79),(R u79 Z1598 79),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3747⟩,⟨Z970,(R u101 Z1898 101),Z2806,Z4024⟩⟩,⟨⟨(R u12 Z149 12),Z1180,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3117 57)⟩,⟨(R u12 Z522 12),Z1377,Z2414,Z3327⟩,⟨(R u78 Z818 78),(R u36 Z1725 36),Z2626,Z3820⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1938 101),Z2842,Z4048⟩⟩,⟨⟨(R u78 Z284 78),Z1220,(R (R (R (R Z2275 u76 76) u100 100) u106 106) u124 124),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z618,(R (R Z1470 u31 31) u157 157),Z2444,Z3501⟩,⟨Z901,(R u36 Z1775 36),(R (R Z2698 u100 100) u124 124),Z3910⟩,⟨Z1039,(R u101 Z1995 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4096⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4126,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R (R u21 (R Z1059 u5 5) 21) u53 53),Z2009,Z2903⟩,⟨(R u78 Z290 78),(R Z1230 u96 96),(R u37 Z2287 37),Z3195⟩,⟨(R u78 Z650 78),(R u85 Z1487 85),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3521⟩,⟨Z908,Z1809,(R u101 (R u85 Z2746 85) 101),Z3917⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4149,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1083 21),Z2047,(R u121 Z2932 121)⟩,⟨Z395,(R u121 Z1280 121),Z2343,Z3241⟩,⟨(R u78 Z720 78),(R u78 Z1536 78),Z2487,Z3663⟩,⟨Z944,(R u37 Z1873 37),Z2792,Z4006⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1154 u31 31) u151 151),(R u121 Z2109 121),(R u121 Z2981 121)⟩,⟨(R u65 Z447 65),Z1340,Z2390,(R (R Z3313 u96 96) u124 124)⟩,⟨(R u79 Z774 79),(R (R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64) u160 160),Z2589,Z3756⟩,⟨Z981,(R u37 Z1907 37),Z2815,Z4030⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u32 Z1193 32),Z2205,(R u121 Z3137 121)⟩,⟨(R u79 Z551 79),Z1389,Z2420,Z3427⟩,⟨(R u21 (R u1 Z849 1) 21),(R u42 Z1730 42),Z2642,Z3854⟩,⟨Z1024,(R u37 Z1959 37),Z2854,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4132,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1064 85),Z2019,Z2909⟩,⟨Z332,Z1235,(R u101 Z2313 101),Z3206⟩,⟨(R u78 Z698 78),Z1496,Z2472,Z3546⟩,⟨Z923,(R Z1813 u100 100),Z2766,Z3984⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4155,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1106 85),Z2057,(R u121 Z2936 121)⟩,⟨Z403,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R u78 Z2359 78),Z3257⟩,⟨(R u79 Z754 79),(R u78 Z1546 78),(R u121 Z2516 121),Z3670⟩,⟨Z956,(R u101 Z1889 101),Z2796,Z4013⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1159 85),(R (R (R (R u42 (R Z2140 u10 10) 42) u44 44) u58 58) u170 170),(R u121 Z3039 121)⟩,⟨(R u78 Z502 78),(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155),(R Z2404 u15 15),Z3318⟩,⟨(R u32 (R u12 Z794 12) 32),(R u101 (R u65 Z1692 65) 101),Z2593,Z3774⟩,⟨Z988,(R u37 Z1913 37),Z2825,Z4037⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u32 Z1200 32),Z2217,(R u121 Z3150 121)⟩,⟨(R u79 Z557 79),Z1393,(R u79 Z2426 79),Z3488⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R Z1760 u100 100) u106 106),Z2646,Z3899⟩,⟨Z1030,(R u37 Z1970 37),Z2859,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4137,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1069 85),Z2026,(R u57 Z2924 57)⟩,⟨(R u79 Z343 79),(R u57 Z1248 57),(R u101 Z2322 101),Z3210⟩,⟨(R u78 Z704 78),Z1507,Z2478,Z3598⟩,⟨Z927,(R u36 Z1822 36),Z2770,Z3992⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4164,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1111 85),Z2064,(R u121 Z2940 121)⟩,⟨(R u1 Z417 1),Z1327,(R u78 Z2371 78),Z3261⟩,⟨(R u79 Z764 79),(R u79 Z1595 79),Z2560,Z3742⟩,⟨Z962,(R u101 Z1894 101),Z2802,Z4017⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1169 85),Z2188,(R u57 Z3106 57)⟩,⟨(R u12 Z516 12),Z1373,Z2411,Z3323⟩,⟨(R u79 (R u78 Z805 78) 79),Z1712,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3814⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1935 101),Z2839,Z4043⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z1214,Z2221,Z3168⟩,⟨(R (R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44) u140 140),(R (R (R Z1446 u76 76) u96 96) u124 124),Z2435,Z3496⟩,⟨Z897,(R u36 Z1771 36),Z2686,Z3905⟩,⟨Z1036,(R u101 Z1986 101),Z2875,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4143,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1077 21),Z2031,(R u57 Z2928 57)⟩,⟨Z353,(R u121 Z1268 121),Z2332,(R (R (R (R Z3233 u31 31) u59 59) u64 64) u191 191)⟩,⟨(R u78 Z715 78),Z1518,Z2483,Z3647⟩,⟨Z932,(R (R (R u36 Z1841 36) u52 52) u164 164),(R Z2777 u53 53),Z4001⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1130 21),(R u57 Z2076 57),(R u121 Z2944 121)⟩,⟨(R u65 Z437 65),Z1336,Z2383,Z3293⟩,⟨(R u79 Z770 79),(R u79 Z1599 79),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3749⟩,⟨Z971,(R u101 Z1901 101),Z2811,Z4025⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),Z1182,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z3118 57)⟩,⟨Z528,Z1384,(R u79 Z2415 79),Z3328⟩,⟨Z830,(R u42 (R u36 Z1726 36) 42),Z2627,Z3821⟩,⟨Z1016,(R u101 Z1939 101),Z2849,Z4049⟩⟩,⟨⟨Z285,Z1221,Z2276,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u85 Z1475 85),Z2450,Z3505⟩,⟨Z903,Z1782,(R (R Z2699 u100 100) u124 124),Z3911⟩,⟨Z1040,(R u101 Z1996 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4100⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
