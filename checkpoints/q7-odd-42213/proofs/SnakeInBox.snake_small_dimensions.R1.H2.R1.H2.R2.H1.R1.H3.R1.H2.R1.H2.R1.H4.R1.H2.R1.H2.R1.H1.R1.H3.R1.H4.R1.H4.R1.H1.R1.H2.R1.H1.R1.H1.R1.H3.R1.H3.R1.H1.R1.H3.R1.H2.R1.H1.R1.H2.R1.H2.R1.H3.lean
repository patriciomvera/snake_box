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
private def s2749052 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123157516910646) (lf 57349) (lf 57349)) (lf 101716168335497) (lf 16040730831) (lf 9372026984762365821102)) (node (lf 92368641532036) (lf 7583703081) (lf 9076798002144061472918) (lf 17114816699)) (node (lf 5838921751) (lf 499771) (lf 17114587343) (lf 3309861)) (node (lf 1368227) (lf 56630687948871) (lf 8781695141208057757862) (lf 3219847))) (node (node (node (lf 2483101701) (lf 125358687682646) (lf 2483101701) (lf 2483101701)) (lf 1342104577880981538) (lf 7584096337) (lf 8892402629997261095088)) (node (lf 13892706439) (lf 3691421747) (lf 14967070875) (lf 141304224719037)) (node (lf 2147663892) (lf 8389107765) (lf 123709890961569) (lf 3326259)) (node (lf 95119098552453) (lf 4698177544) (lf 1941613) (lf 139647641436176))) (node (node (node (lf 1105927) (lf 139653278580836) (lf 1105927) (lf 1105927)) (lf 11879686309) (lf 712787) (lf 2056439)) (node (lf 7674638256168252833928) (lf 29140413874196) (lf 139103322218701) (lf 1153061709118619870)) (node (lf 14832328845) (lf 1040431) (lf 15504023779) (lf 3342667)) (node (lf 56628540153895) (lf 1053962173398220994) (lf 139104396091565) (lf 15436374118))) (node (node (lf 7305658333200028598407) (lf 11879702695) (lf 1761367) (lf 17114783927)) (node (lf 1220629) (lf 3691307031) (lf 12913288357382577635406) (lf 3252619)) (node (lf 122056126677134) (lf 5167947781) (lf 9003074083391570215076) (lf 3228003)) (node (lf 6715398561535624495238) (lf 15906611405) (lf 69826438291535) (lf 15771959336)))) (node (node (node (node (lf 1106053) (lf 131953610063926) (lf 1106053) (lf 1106053)) (lf 101716168319113) (lf 13893165199) (lf 62129856716849)) (node (lf 95117487743109) (lf 97318524493969) (lf 1794139) (lf 68727732019261)) (node (lf 12282159251) (lf 1007675) (lf 53332690051105) (lf 3227943)) (node (lf 29140078370853) (lf 118211393151111) (lf 132506789404901) (lf 10939924496))) (node (node (node (lf 4630683653) (lf 138552827412566) (lf 4630683653) (lf 4630683653)) (lf 1433763) (lf 101553901350691461298487312) (lf 1007715)) (node (lf 44532435656713) (lf 3691405331) (lf 1810525) (lf 9445872513900345000124)) (node (lf 155035032051730) (lf 12685107381) (lf 123709622460577) (lf 3211583)) (node (lf 125905424130181) (lf 745549) (lf 68727060930637) (lf 12080930868))) (node (node (node (lf 2617434119) (lf 139653412798566) (lf 2617434119) (lf 2617434119)) (lf 15906218149) (lf 5839151123) (lf 2056419)) (node (lf 5570207763) (lf 103916265447589) (lf 1135030266232520908) (lf 141304359002353)) (node (lf 990879889287708812) (lf 499761) (lf 59930162520101) (lf 3342673)) (node (lf 88858040197222780681601030) (lf 7315529805) (lf 130307497500845) (lf 16107462768))) (node (node (lf 2751537159) (lf 16040452263) (lf 47834259308566) (lf 1144050110474928310)) (node (lf 3556941829) (lf 135801968320663) (lf 123710025162959) (lf 3326211)) (node (lf 794657) (lf 6778626117) (lf 61029808136231) (lf 3244397)) (node (lf 26940786663461) (lf 1695823) (lf 13503584177088541343790) (lf 100067638165556)))) (node (node (node (node (lf 1204359) (lf 15033983072) (lf 1204359) (lf 1204359)) (lf 128105521160329) (lf 1712209) (lf 62129655382064)) (node (lf 11610988677) (lf 132503030833321) (lf 6241869851) (lf 68727664902204)) (node (lf 14429642887) (lf 12550824091) (lf 53332622934048) (lf 3195179)) (node (lf 55528088969221) (lf 963883583311200390) (lf 131957033582820) (lf 13087408144))) (node (node (node (lf 13221568645) (lf 15772418144) (lf 13221568645) (lf 13221568645)) (lf 1417261) (lf 132506252353741) (lf 811059)) (node (lf 2951695242168969035784) (lf 12148170899) (lf 6510321741) (lf 2089087)) (node (lf 1794203) (lf 139100905971885) (lf 8302034753247350751392) (lf 3227975)) (node (lf 125906229436549) (lf 1679555) (lf 13429788193594314358860) (lf 1597603))) (node (node (node (lf 11208302727) (lf 138554572243056) (lf 11208302727) (lf 11208302727)) (lf 1433647) (lf 981902380672499858) (lf 1859763)) (node (lf 10134659219) (lf 6936804533563976614036) (lf 53332690001999) (lf 141304291885296)) (node (lf 990895282853150860) (lf 4026925088) (lf 59380406698020) (lf 3293533)) (node (lf 127005338443943) (lf 7315496973) (lf 9298226494919463764140) (lf 17046986878))) (node (node (lf 2751602697) (lf 3288719401) (lf 135804250415303) (lf 8389615675)) (node (lf 12147925139) (lf 9076626847213796245654) (lf 15101321423) (lf 3277079)) (node (lf 15100813457) (lf 112163408068740) (lf 60480052314150) (lf 3162479)) (node (lf 26391030841380) (lf 6375989319) (lf 132507192058031) (lf 125356405981236)))) (node (node (node (node (lf 1597587) (lf 16107724912) (lf 1597587) (lf 1597587)) (lf 8560118009301034107016) (lf 62128917192783) (lf 141303419314353)) (node (lf 9731956871) (lf 1080961229026328744) (lf 14967087323) (lf 141304224768237)) (node (lf 2214780949) (lf 4094124085) (lf 141302345490649) (lf 3326251)) (node (lf 88253503491431971867082756) (lf 4765294601) (lf 1941739) (lf 126453501706256))) (node (node (node (lf 11074183301) (lf 126459138850916) (lf 11074183301) (lf 11074183301)) (lf 4094009381) (lf 1080987069898670284) (lf 2056437)) (node (lf 7674566190327676371080) (lf 1482805) (lf 12839492374438441861196) (lf 69827176546398)) (node (lf 10403094669) (lf 483383) (lf 9445746396616225063072) (lf 3195211)) (node (lf 30239724216359) (lf 1794255) (lf 139104396091621) (lf 15033720928))) (node (node (lf 13355835527) (lf 385063) (lf 6174687300) (lf 16980549813)) (node (lf 12013723795) (lf 9002857884217955877012) (lf 69825364418639) (lf 3162371)) (node (lf 999887088542466190) (lf 1859779) (lf 9003074085041039229124) (lf 3293535)) (node (lf 100617059360903) (lf 14027432077) (lf 62129856897071) (lf 117659019165736))) (node (node (lf 92918464454791) (lf 62125695672361) (lf 9076798002144061571270) (lf 17114833147)) (node (lf 3691175955) (lf 12416630964) (lf 17114587355) (lf 3326235)) (node (lf 319523) (lf 6912860231) (lf 131407143526599) (lf 3309935)) (node (lf 97318121824421) (lf 7449731087) (lf 140203773452463) (lf 138550545711156))))) (node (node (node (node (node (lf 155653) (lf 125356540198966) (lf 155653) (lf 155653)) (lf 128105521160359) (lf 14027448463) (lf 1974385)) (node (lf 1155085) (lf 62125695639569) (lf 9076798001593970114710) (lf 16846119099)) (node (lf 47832446984211) (lf 8254890043) (lf 9371954918371161194702) (lf 3326245)) (node (lf 1466531) (lf 56630687883271) (lf 9076843046387410583718) (lf 3277179))) (node (node (node (lf 4630585349) (lf 126458199326806) (lf 4630585349) (lf 4630585349)) (lf 1433773) (lf 6510223377) (lf 9445818464107209818288)) (node (lf 13892968591) (lf 3959857203) (lf 14698569883) (lf 141304224653501)) (node (lf 1476558856) (lf 8389107757) (lf 141302345474257) (lf 3178813)) (node (lf 125905692598437) (lf 5369282568) (lf 68727060930661) (lf 11274616867))) (node (node (node (lf 1543577607) (lf 15772467302) (lf 1543577607) (lf 1543577607)) (lf 15906250925) (lf 745555) (lf 2023651)) (node (lf 1204243) (lf 32988905898004) (lf 15101305037) (lf 1153061709118554334)) (node (lf 14832607387) (lf 8523309111) (lf 8634112179769926238370) (lf 3178833)) (node (lf 56627600613383) (lf 1679437) (lf 132507057627309) (lf 1925155))) (node (node (lf 1122313) (lf 11879702671) (lf 52232641372183) (lf 16577781975)) (node (lf 3556941843) (lf 30239925518358) (lf 123710025195735) (lf 3260675)) (node (lf 1318945) (lf 827461) (lf 9003074085041038983332) (lf 3309923)) (node (lf 8486285992611741450374) (lf 14832738445) (lf 69826438291503) (lf 131952670539816)))) (node (node (node (node (lf 1204357) (lf 138550679928886) (lf 1204357) (lf 1204357)) (lf 128105521160357) (lf 16040845519) (lf 62129789829200)) (node (lf 112709673787525) (lf 132503030849705) (lf 6376104027) (lf 68727731888189)) (node (lf 14429642899) (lf 3959840795) (lf 53332689952801) (lf 3309863)) (node (lf 55528357437477) (lf 127007486173319) (lf 128108608659625) (lf 92368640737296))) (node (node (node (lf 4630814725) (lf 139652339056726) (lf 4630814725) (lf 4630814725)) (lf 1925295) (lf 132506252353743) (lf 1007699)) (node (lf 44533509398537) (lf 92484965266054652776169490) (lf 6510321755) (lf 9445872513899808129212)) (node (lf 155037179789339) (lf 139100906021045) (lf 141302345441441) (lf 3277119)) (node (lf 99517413499013) (lf 745551) (lf 68727060930605) (lf 12214255651))) (node (node (node (lf 4764917767) (lf 16108052592) (lf 4764917767) (lf 4764917767)) (lf 15906349229) (lf 14698602707) (lf 2056403)) (node (lf 3422740499) (lf 134702859493557) (lf 1826911) (lf 141304359002337)) (node (lf 990895282853200020) (lf 499745) (lf 55531981545509) (lf 3178845)) (node (lf 88859811084653856798556166) (lf 6241755205) (lf 139104127393965) (lf 16912449571))) (node (node (lf 1140924421) (lf 16040452239) (lf 51682885550102) (lf 2056315)) (node (lf 172037) (lf 828762948696850582) (lf 140202833862871) (lf 3350935)) (node (lf 6509830161) (lf 5167947781) (lf 60480052543558) (lf 3260781)) (node (lf 22542605918217) (lf 5436465223) (lf 13503584176538181550126) (lf 13087703092)))) (node (node (node (node (lf 1335431) (lf 15302418532) (lf 1335431) (lf 1335431)) (lf 8560118009301034123428) (lf 6510223439) (lf 141303419363565)) (node (lf 13758472325) (lf 132503030833297) (lf 6376087635) (lf 68727664771132)) (node (lf 14429905047) (lf 16845856923) (lf 53332622835744) (lf 3244331)) (node (lf 29140078338053) (lf 1035941177349128326) (lf 128108541542568) (lf 117657408552976))) (node (node (node (lf 10000375941) (lf 131956428636256) (lf 10000375941) (lf 10000375941)) (lf 3288703013) (lf 123709085556881) (lf 679987)) (node (lf 97316511015053) (lf 12550856883) (lf 8389402717) (lf 69827243663455)) (node (lf 14698111123) (lf 16980091061) (lf 9445746397716005191840) (lf 3293511)) (node (lf 6641602578041397330052) (lf 1794253) (lf 13429734148748914294828) (lf 14362001443))) (node (node (node (lf 13355786375) (lf 139654083887216) (lf 13355786375) (lf 13355786375)) (lf 3288719399) (lf 6241804309) (lf 1728691)) (node (lf 10403094675) (lf 9002857885867424759972) (lf 69825498701911) (lf 141304291885280)) (node (lf 14966595739) (lf 1614019) (lf 55531914428452) (lf 3342685)) (node (lf 100616656707719) (lf 14027432133) (lf 1957999) (lf 98967321215016))) (node (node (lf 139273) (lf 62125695688745) (lf 119311441649815) (lf 8523833435)) (node (lf 12147925125) (lf 1107986675685179542) (lf 17114603743) (lf 3293463)) (node (lf 15100813457) (lf 125357547602052) (lf 131407277777095) (lf 3211631)) (node (lf 22542538801160) (lf 7449731143) (lf 140203907735759) (lf 126455917625396)))) (node (node (node (node (lf 873787397950718084) (lf 16913031292) (lf 873787397950718084) (lf 873787397950718084)) (lf 385069) (lf 6510223437) (lf 132506789224625)) (node (lf 11745239183) (lf 1080961229026295952) (lf 14832853203) (lf 141304224768189)) (node (lf 1543675913) (lf 8389107771) (lf 141302345490641) (lf 3211569)) (node (lf 88255274378863047984037892) (lf 5436399625) (lf 1958123) (lf 15771762704))) (node (node (node (lf 13221666949) (lf 15772450916) (lf 13221666949) (lf 13221666949)) (lf 7315234853) (lf 1008921229322190992) (lf 2007267)) (node (lf 7674638247921714299016) (lf 33538661720085) (lf 139103322218715) (lf 141304358985967)) (node (lf 12684845205) (lf 1040443) (lf 1859683) (lf 3244363)) (node (lf 25841275035655) (lf 1925327) (lf 132507057823949) (lf 15301640227))) (node (node (lf 11208417415) (lf 7449468967) (lf 6174687252) (lf 16443547829)) (node (lf 14161207443) (lf 9002857885867424645268) (lf 105785658228184424664186958) (lf 3187075)) (node (lf 122056529363094) (lf 1613893) (lf 9003074085041039229092) (lf 3318163)) (node (lf 127005875364007) (lf 14832738501) (lf 69826572574799) (lf 123156577386536))) (node (node (lf 92918464454789) (lf 3288702993) (lf 8191327264458147414166) (lf 16980599003)) (node (lf 5838659603) (lf 12416630952) (lf 140202699579599) (lf 3178789)) (node (lf 417827) (lf 6912925767) (lf 131407143297191) (lf 3342703)) (node (lf 101716168335525) (lf 4058707078566841466894) (lf 131407143362735) (lf 139650057355316))))) (node (node (node (node (node (lf 155655) (lf 126456051843126) (lf 155655) (lf 155655)) (lf 101716705222821) (lf 14966972615) (lf 62129856946257)) (node (lf 1207006484530044932) (lf 7583703057) (lf 1777878) (lf 9372081034554964132026)) (node (lf 47832446984199) (lf 483379) (lf 1843297) (lf 3162407)) (node (lf 1859747) (lf 12027736550504854511622) (lf 9076870068535266164902) (lf 3342715))) (node (node (node (lf 1409392645) (lf 15772336214) (lf 1409392645) (lf 1409392645)) (lf 1417379) (lf 7583965201) (lf 9445818464106941382832)) (node (lf 927837190414786694) (lf 3557187603) (lf 16846119067) (lf 9445872513900345131228)) (node (lf 2147663880) (lf 68723570810925) (lf 123709890896033) (lf 3244349)) (node (lf 99517145063557) (lf 5369266184) (lf 62129722662989) (lf 11275624488))) (node (node (node (lf 2617319431) (lf 131956831289446) (lf 2617319431) (lf 2617319431)) (lf 12684992677) (lf 679955) (lf 2023635)) (node (lf 1543675923) (lf 101716973740181) (lf 16980386013) (lf 1153061708850118878)) (node (lf 14832607373) (lf 8523276335) (lf 1876069) (lf 3211601)) (node (lf 56628540203047) (lf 5436448837) (lf 139104127590605) (lf 1925283))) (node (node (lf 2751537159) (lf 16040468655) (lf 51682885648454) (lf 16577781943)) (node (lf 172051) (lf 101717107859607) (lf 140202833862875) (lf 3293443)) (node (lf 270353) (lf 565253) (lf 1892455) (lf 3342691)) (node (lf 8486322024707295297670) (lf 15906480269) (lf 61029808201775) (lf 138549740404776)))) (node (node (node (node (lf 1335429) (lf 139650191573046) (lf 1335429) (lf 1335429)) (lf 101716705222793) (lf 16040714383) (lf 62129789829168)) (node (lf 11611021453) (lf 132503030849681) (lf 6241869907) (lf 68726792364093)) (node (lf 118209782145171) (lf 12685107355) (lf 53332555735073) (lf 3326247)) (node (lf 29139809902597) (lf 127008023044231) (lf 132506789404841) (lf 98965710602256))) (node (node (node (lf 10000343173) (lf 125359358771296) (lf 10000343173) (lf 10000343173)) (lf 1925307) (lf 123709085573265) (lf 1007667)) (node (lf 44533509529617) (lf 12282405043) (lf 68725987057755) (lf 9335178535360133824700)) (node (lf 1269907) (lf 16980091067) (lf 141302345375905) (lf 3350935)) (node (lf 125906229502117) (lf 181425459019852) (lf 68726792429645) (lf 12215148598))) (node (node (node (lf 4765048839) (lf 16913358972) (lf 4765048839) (lf 4765048839)) (lf 15906218125) (lf 14430134419) (lf 2056371)) (node (lf 5570224147) (lf 101716973625493) (lf 53332690034775) (lf 141304358904033)) (node (lf 990895282853200012) (lf 401441) (lf 59930162274341) (lf 3244381)) (node (lf 88859811120685952352403462) (lf 7315497029) (lf 8855504637150434525356) (lf 16912769148))) (node (node (lf 2751537157) (lf 1071953480082833550) (lf 119311441748119) (lf 8523849851)) (node (lf 434197) (lf 1107986675685277862) (lf 15101321431) (lf 3178765)) (node (lf 1319057) (lf 6778560517) (lf 60480052543526) (lf 3309933)) (node (lf 26940786663433) (lf 6376005711) (lf 140203907735783) (lf 117659824472116)))) (node (node (node (node (lf 1597575) (lf 15436636262) (lf 1597575) (lf 1597575)) (lf 8560081976655523119240) (lf 7583965263) (lf 132507192107217)) (node (lf 13758734477) (lf 132503030800529) (lf 8255168603) (lf 563017030879117372)) (node (lf 118209782145159) (lf 1126003273486450842) (lf 53332488618016) (lf 3260715)) (node (lf 55528894341157) (lf 1035945575395639430) (lf 131957033582760) (lf 123154966773776))) (node (node (node (lf 11074117765) (lf 138553498501216) (lf 11074117765) (lf 11074117765)) (lf 4094042157) (lf 132505178579089) (lf 67076786634802)) (node (lf 114910844559501) (lf 12282388627) (lf 68725987057741) (lf 8523833455)) (node (lf 14698373275) (lf 16980091053) (lf 9445746397716005126304) (lf 3342663)) (node (lf 8412490009117514285188) (lf 1925325) (lf 13429788193594314162220) (lf 14362632278))) (node (node (node (lf 10134610055) (lf 139654889193596) (lf 10134610055) (lf 10134610055)) (lf 401455) (lf 5570600981) (lf 9224480056518695862450)) (node (lf 14161191059) (lf 9002857885867424759956) (lf 69825498701903) (lf 141304291786976)) (node (lf 10403111055) (lf 1630403) (lf 59380406452260) (lf 3211615)) (node (lf 127005875314855) (lf 14832771277) (lf 69826572574823) (lf 100066832859176))) (node (node (lf 2751602697) (lf 7583703087) (lf 118211661586583) (lf 8523833403)) (node (lf 98966046916740) (lf 1107986125593821334) (lf 140202699612375) (lf 3244315)) (node (lf 1335331) (lf 1630279) (lf 131407277777063) (lf 3260783)) (node (lf 26391030841352) (lf 5302181903) (lf 140203907735727) (lf 15772057652)))) (node (node (node (node (lf 1089541) (lf 17047249022) (lf 1089541) (lf 1089541)) (lf 483373) (lf 7583965261) (lf 9445818464107210014928)) (node (lf 13892722831) (lf 1080961228892078224) (lf 14967070931) (lf 139105067180221)) (node (lf 2214780937) (lf 68723570860085) (lf 123709890961617) (lf 3227955)) (node (lf 88255274414894044026257412) (lf 5436383241) (lf 1925347) (lf 131951059927056))) (node (node (node (lf 13221798021) (lf 131956697071716) (lf 13221798021) (lf 13221798021)) (lf 4094009357) (lf 1080978823360118928) (lf 2007251)) (node (lf 7674638256168252850316) (lf 32988906012708) (lf 15101305051) (lf 9445881521099734106334)) (node (lf 14832328853) (lf 450607) (lf 6913040483) (lf 3260747)) (node (lf 56628003282983) (lf 1794243) (lf 132507057823917) (lf 15302156388))) (node (node (lf 13355901063) (lf 385039) (lf 5503483924) (lf 17114783975)) (node (lf 14161240211) (lf 1499191) (lf 12913153249393756520526) (lf 3195139)) (node (lf 122056529363086) (lf 630853) (lf 8707908163813707907236) (lf 3342687)) (node (lf 127005338427527) (lf 15906480325) (lf 69826572574767) (lf 125355600674856))) (node (node (lf 92368171745412) (lf 7583703085) (lf 9076798002144061571222) (lf 16980598971)) (node (lf 3691175943) (lf 12416614568) (lf 14967038159) (lf 3195173)) (node (lf 811043) (lf 5839052807) (lf 9076870068535266394310) (lf 3252619)) (node (lf 101716705222823) (lf 14027448519) (lf 140203773255855) (lf 13087719478))))) (node (node (node (node (node (lf 1161947396767268868) (lf 15772074038) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 128104984289445) (lf 16040714439) (lf 62129856946225)) (node (lf 9731940485) (lf 91882494582086001678942224) (lf 1835225) (lf 2072701)) (node (lf 10256777044238822162438) (lf 483355) (lf 53332690051153) (lf 3211559)) (node (lf 1351717) (lf 127008023109831) (lf 9076870067985174806694) (lf 9663963152))) (node (node (node (lf 2483200005) (lf 131955757547606) (lf 2483200005) (lf 2483200005)) (lf 1925293) (lf 62128917192721) (lf 9445818463007429755056)) (node (lf 1187857) (lf 3959873587) (lf 9224371956933029675162) (lf 9445872513900345131196)) (node (lf 2147647496) (lf 11658900734477227950124) (lf 141302345441489) (lf 3326269)) (node (lf 125906229469349) (lf 647245) (lf 62129722662957) (lf 12080021539))) (node (node (node (lf 4764803079) (lf 138553901154406) (lf 4764803079) (lf 4764803079)) (lf 11611185293) (lf 6107619411) (lf 2023603)) (node (lf 3422724115) (lf 99517816152213) (lf 16980353229) (lf 1148555360443678942)) (node (lf 846764701211852940) (lf 1432213954629124142) (lf 59930162520133) (lf 3293521)) (node (lf 56628540137479) (lf 6241787981) (lf 139104127590573) (lf 16107044899))) (node (node (lf 73735) (lf 11745419407) (lf 51682885648406) (lf 16577650871)) (node (lf 3556941843) (lf 135802102669463) (lf 15101321435) (lf 3318163)) (node (lf 6509830161) (lf 6778560517) (lf 61029808365639) (lf 3178861)) (node (lf 1384489) (lf 8707854109071898083468) (lf 13503521126143398363182) (lf 139649252048936)))) (node (node (node (node (lf 1597573) (lf 14362894422) (lf 1597573) (lf 1597573)) (lf 128105521225897) (lf 8781650092566125265038) (lf 62129789599792)) (node (lf 13758505101) (lf 97318390276241) (lf 8255152219) (lf 68727664902236)) (node (lf 12282159239) (lf 16845873339) (lf 53332622934096) (lf 3162411)) (node (lf 55528894308389) (lf 1035945575865442498) (lf 132506789388457) (lf 100065222246416))) (node (node (node (lf 11074084997) (lf 126458870415456) (lf 11074084997) (lf 11074084997)) (lf 1053944579064430754) (lf 132505178595473) (lf 811091)) (node (lf 1771031555610981269512) (lf 12550840499) (lf 8389369947) (lf 9445872510601273245884)) (node (lf 1532059) (lf 12685058221) (lf 9445746397716005191888) (lf 3211591)) (node (lf 125905692565637) (lf 1695949) (lf 68726792429613) (lf 1597475))) (node (node (node (lf 10134560903) (lf 17047576702) (lf 10134560903) (lf 10134560903)) (lf 8707709976289488437388) (lf 14698569875) (lf 1859795)) (node (lf 3025491222364862709779) (lf 103915996881045) (lf 69825498701915) (lf 141304224686305)) (node (lf 990895282450497676) (lf 4094042145) (lf 59380406698052) (lf 3277149)) (node (lf 100617059377319) (lf 7315628109) (lf 9298240007368015970476) (lf 17046683683))) (node (node (lf 73733) (lf 1450033) (lf 122610110881991) (lf 8389615707)) (node (lf 3556941829) (lf 1107986675685277846) (lf 140202833862863) (lf 3211543)) (node (lf 1843361) (lf 125907840311429) (lf 56631426072614) (lf 3342701)) (node (lf 26940786647049) (lf 7449747535) (lf 132507192058063) (lf 123157382692916)))) (node (node (node (node (lf 1335443) (lf 1925315) (lf 1335443) (lf 1335443)) (lf 8560118005452542083208) (lf 5436465169) (lf 141303419347177)) (node (lf 918828891648401540) (lf 797232803100295312) (lf 4501428942933745877018) (lf 68726725247036)) (node (lf 963870385950048390) (lf 1548349) (lf 123710025179345) (lf 3309867)) (node (lf 55528894275589) (lf 5436399685) (lf 131957033566376) (lf 125353990062096))) (node (node (node (lf 13221601413) (lf 139653010145376) (lf 13221601413) (lf 13221601413)) (lf 7315267629) (lf 132506252353681) (lf 2023669)) (node (lf 6493974569610265067656) (lf 12550824083) (lf 8389369933) (lf 8523735135)) (node (lf 10805797013) (lf 1135011022429913260) (lf 9445746397715736690848) (lf 3162443)) (node (lf 1368103) (lf 1695939) (lf 13429788191944442740780) (lf 15033172003))) (node (node (lf 11208351879) (lf 7449485359) (lf 6241689621) (lf 16980549861)) (node (lf 10403111059) (lf 9002839869819446395028) (lf 69825364451415) (lf 141304157569248)) (node (lf 87971266216078) (lf 1728707) (lf 130307497681061) (lf 3277151)) (node (lf 127004935774343) (lf 15906513101) (lf 62129856897103) (lf 13087604776))) (node (node (lf 335881) (lf 3288703017) (lf 122609976533143) (lf 13946306041455445753914)) (node (lf 1237015) (lf 101717107974313) (lf 14967070935) (lf 3277083)) (node (lf 303139) (lf 5839118407) (lf 128108608413863) (lf 3285391)) (node (lf 26391030824968) (lf 7449862223) (lf 140203773452495) (lf 131953475846196)))) (node (node (node (node (lf 1409359877) (lf 123159664394326) (lf 1409359877) (lf 1409359877)) (lf 483375) (lf 62128917192781) (lf 9445818464107210014896)) (node (lf 11745222791) (lf 1466419) (lf 16846151899) (lf 141304224719085)) (node (lf 2214764553) (lf 4094074925) (lf 141302345474265) (lf 3309875)) (node (lf 99517413531813) (lf 5369282628) (lf 2056427) (lf 138548129792016))) (node (node (node (lf 7231862348606289805445) (lf 138553766936676) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7315365933) (lf 1728595) (lf 2007219)) (node (lf 7674638256168252850312) (lf 32988906012692) (lf 16980353243) (lf 1153061709118619886)) (node (lf 12684845197) (lf 1040439) (lf 1594330349893869602) (lf 3293515)) (node (lf 30239321546759) (lf 1925339) (lf 139104396091597) (lf 15435874339))) (node (node (lf 13356032135) (lf 909359) (lf 6174572564) (lf 17114783959)) (node (lf 7748434236364146507923) (lf 3691405335) (lf 12913288357932669026382) (lf 3227907)) (node (lf 122056529330318) (lf 6778626117) (lf 9003056068993060733092) (lf 3162467)) (node (lf 127005875298439) (lf 13758931085) (lf 62129856700463) (lf 126455112319016))) (node (node (lf 92368641532038) (lf 3288670225) (lf 9076770979996205891734) (lf 17114816731)) (node (lf 5838659591) (lf 1531963) (lf 17114587351) (lf 3227941)) (node (lf 1351843) (lf 6912794631) (lf 9076870068535266394278) (lf 3187075)) (node (lf 128104984289447) (lf 14966989007) (lf 8855513644349823500462) (lf 117659958689846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbca42bc37b08c9 0x482175c2eb0c8e 0x18fc16d42f381da 0x6ac19782d185a2) (w 0xab417742db81e6 0x3cc0d282d090b3 0x2176220846690b7 0x217e347862b08b1)) (q (w 0x13c40af805d081d 0x18e4355486184ca 0x3b415f46ab8d5e 0x11e2431c2a10d5f) (w 0xb8a432c65f09f6 0x11aa433c56f0c62 0x1b4003486986f6 0x18ec2b1486b80ca))) (q (q (w 0xd14110455d8aba 0x1c36f86e10e26 0x21b613580a48ac7 0x21be32386510afd) (w 0x1af2438c1010241 0xf02439c6450c96 0x119a43ac4f109ce 0x110422d48778c66)) (q (w 0x21ee32f847c90f3 0x51a43ec66d0d25 0x120243fc12d01e2 0x1fc223dc47b0c8a) (w 0x12063fb87f90b72 0x15aa440c6410d49 0x17d413648838a7a 0x221e3c08738910b)))) (q (q (q (w 0x1dae3a787770ed5 0x154a444c6790d51 0x1984177488b8c5e 0x223e33686b8911b) (w 0x1ae2448c2a10581 0x225623288938c56 0x8ba44bc6790d4d 0x5fc0cf81a71076)) (q (w 0x226e0eb80609133 0xb5244ec6cb1111 0x7c448489f8c8e 0xf9435648a18042) (w 0x12a42d086ac9147 0x229e2dc86aa914b 0x1cfa373c6e70de5 0x8841d687170eb6))) (q (q (w 0x22a60e982f08de7 0x2252455c2b105a9 0x1c621fac3f507f2 0x11721fcc2210dd6) (w 0x18c42a947198882 0xccc32c86a8912b 0x22be31e86a8915b 0x131c458c5bf0d55)) (q (w 0x22d619982d49167 0x154a45bc1cf05d5 0x168435548b98a7a 0x22f62dc861c9177) (w 0x22fe322865305e1 0xbc2460c66105e1 0x18cc22e48c3853e 0x1c5e38b8220918b))))) (q (q (q (q (w 0x1a92463c4c51159 0x4cc25348c98c7e 0x199c1784133889e 0x6040c187ad089f) (w 0xab432c88b49197 0x23361428350916b 0x55c20284a10a05 0x1a0c32a44a182be)) (q (w 0xeb44438772919f 0x1af2469c5e711a3 0x1df436f48d58cf2 0x2366003871311af) (w 0x15642af82490b9d 0xcac198822e91b7 0x1c46b873a91bb 0x193436348d7875a))) (q (q (w 0x238615082bc91bf 0x1192471c6290aa1 0x12fc25348e589a6 0xabc11748e78262) (w 0x23ae2e2855a91d3 0xcb61968335045d 0x37a374c6eb0dd1 0x18bc2a746eb8562)) (q (w 0x1952477c45911db 0x112c34188f18566 0x23d61ad855891e7 0x22d2455c0f11155) (w 0x63c0f848f781e2 0x23ee159822e91f3 0x1a3a47ec0f31169 0x3cc0a848ff8cda)))) (q (q (q (w 0x240e33d86549203 0x2022482c18f0aa5 0xafa483c8030b46 0x108428a49098642) (w 0xff42e183c09217 0x24361aa86250c3e 0x243e31282430c39 0x8ba488c61d0ba2)) (q (w 0xc841a849138d02 0x245e080846a922b 0x7d248cc5ab0d21 0x3dc092491b8502) (w 0x247e1b18458923b 0x1a3a490c4110a29 0x24962ad89238b42 0x249e37086df000d))) (q (q (w 0x24a6160863308b5 0x233a495c12f02b5 0x1dc1d048cf8896 0x24be1b187f0925b) (w 0x1dea498c3210d25 0x3dc090493387f2 0x24de1b18802926b 0xbba49cc3cd0d1d)) (q (w 0x23ee0c081db11f6 0x117a49dc03d06e5 0xab4169493d81c2 0x25060e8822e927f) (w 0x250e03b84210745 0x8824a2c0ed1121 0x108c28a48d991b2 0x252631682be928f)))))) (q (q (q (q (q (w 0x252e498832101da 0xc844a4494d8fa6 0x10841cf49319262 0x1c4e3898220929f) (w 0x254622d862b0d1d 0xeb24a9c6290a9d 0xca4117473b8e76 0x18ac3494955865e)) (q (w 0xe7a4acc45912af 0x4c4253495b86c6 0x256a4aec67f09f2 0x2314160495f8842) (w 0x258e017807c92c3 0xb024b2c24505a9 0x234127496781da 0x1dc039878a92d3))) (q (q (w 0x1b8436f886a92d7 0x1b862e3855a8dbf 0x1a435c4b108b1 0x11aa36cc6db0db2) (w 0x167c48946db81ee 0x5dc0bd89669227 0x19fc27c86c692db 0x25c607e812492df)) (q (w 0x4824b9c1310781 0x1afa4bac0f701c2 0xcec49949778cf2 0x24ce35c825f0bce) (w 0x1bea4bcc2a105c5 0x168c347497b8efe 0x25fe074812692fb 0x2f24c0c18f03e5)))) (q (q (q (w 0x18b43494983811a 0x261e0718120930b 0x1b1a4c4c0771301 0x23c21c498b9226) (w 0x116a4c6c0b7017e 0xc4432a498f81c2 0xc9434843118626 0x221c3aa43138b56)) (q (w 0x13862708887875a 0x1b1a186c30d066d 0x99c05243378d02 0x264e13f83509323) (w 0x25ca4cac5dd0d71 0x21d40af815b0812 0xf742ad487586aa 0x18c42a849738abe))) (q (q (w 0x1dc0fa49978582 0x11a4317856a9333 0x267632885609337 0x2fa4cfc0a302b9) (w 0x175435c49a18136 0x269604681509347 0x11e24d3c5f9045d 0x25ec38749a989d2)) (q (w 0x11fa4bdc221033a 0x26ae333810d089a 0x26b61b1888b08b9 0x15824d7c4f30d81) (w 0x14f42b649b186b6 0x26d60c382d09367 0x5424dbc4070c01 0x178c37949b9848e))))) (q (q (q (q (w 0x18bc2b745e38bc2 0x26f62a0857e9377 0x15aa4dfc5d50ad9 0xe5c22c49c18c52) (w 0x10ac27485369387 0x271e2d18690938b 0x15524e4c3750b0d 0x10941d249cb8b46)) (q (w 0x1aa432682d4939b 0x116422e84a901c2 0x27461bd856e939f 0x11a24e9c5d30ad5) (w 0x12a443e49bb9376 0x275e1ba856e93ab 0xc524ecc4c50d51 0xbc16849db825e))) (q (q (w 0x3844da49dd805a 0x27862dc86a693bf 0x11a24f1c6a71099 0x27c0af49e586f6) (w 0x27a62ea888e93cf 0xb4a4f5c5870b29 0xb5a4f6c63b0ca2 0x1a4f7c63b0ca2)) (q (w 0x19742bf46e98dd2 0x1624331858293e3 0x90c2b049f38a82 0x27de03a83a493eb) (w 0x57a4fcc4250c21 0x26405f49fb8136 0x196c0d882d693fb 0x280613482ec93ff)))) (q (q (q (w 0x280e33086790d7e 0xb5a502c66510b1 0x13ac43d496592ca 0x28260db82ea940f) (w 0x26d2505c5d50c19 0x174c36349b5862e 0xa0413f879c941b 0x28461878654941f)) (q (w 0x284e175826702bd 0x54250ac4370181 0x14f42b74a17806a 0x286e33586ac9433) (w 0x237250ec2410531 0xfa501c2ad1406 0x15042be4a1f86b6 0x1b042fa89129443))) (q (q (w 0x20541e04a238d8a 0x167c324867f0b0e 0x19ac3604a258d7a 0x28a632e8a22944f) (w 0x1a94515c6490ac1 0x28be48986c0945b 0x1b0e36186410d89 0x6d2362c363107d)) (q (w 0x21b2123c035048e 0x15c4c8486d881a 0x91e0bf82469323 0x17fa342c59f0d09) (w 0xd541c745ff8b36 0xe4e1aa8392871f 0xe422a1c3590a85 0xd5c228439186aa))))))) (q (q (q (q (q (q (w 0xdc61a9837088a3 0x7821b9c35306e5 0x6040f241e18302 0x78e0c081e283cb) (w 0x18021cac3550729 0x16642e646018b36 0x173e2cc85ce8b9b 0x6d22e8c5990ba1)) (q (w 0x5fc0d941b582fe 0x24ee1a9893a8367 0x7224dbc59b136d 0x5e40e641c982f2) (w 0x72e0bc81ca839b 0x662155c17b0555 0x5dc0cd419982ee 0x6760bb819c8337))) (q (q (w 0x1b82475c65711d5 0x195c51646e18cae 0x23ee33288fa945b 0x21d2486c2271219) (w 0x13641fa487582de 0x2186131886087eb 0x158a4e7c659139d 0x1b94003456382ee)) (q (w 0x1b7636e80068dcb 0x882003c6e3000d 0x1c4411046e38e1e 0x88638a82208e1f) (w 0xaaa388c71d0555 0x1c8415547158e3e 0x1c7639b83ac8557 0xeb238fc7390759)))) (q (q (q (w 0x1cfc1d647218e7a 0xeb63a083ac8e6f 0x14fa39cc7610a7d 0x1d8c29f473d8eca) (w 0x14fe3af853e8e7f 0x19da3a0c7830ced 0x1dfc38246778f0a 0x1d7e3bf87708e0b)) (q (w 0x1c72371c77f0dc5 0x1dfc29f471d8efe 0x1bf63c086fc8a7f 0x1c3a36ec7810db9) (w 0x1e0438f470f8f02 0x1bfe3be86fe8e3f 0x1cc2384c77d0e11 0x1df438847318efa))) (q (q (w 0x1ce63be87388e23 0x1a3b0c7770ee9 0x1ddc11040078eee 0x1c863bb87208443) (w 0x1d1a399c75b0e65 0x1d6c3a847478eb6 0x1d663ad87588ea3 0x1cda372c75b0dc9)) (q (w 0x1cb438147378eb6 0x1be639686f88e07 0x1c9a386c72d0e19 0x1cb415547278e5a) (w 0x1cb640b801a8557 0x6a1dbc3b70035 0xd4c00d435786ae 0x1d6e3d7801a86a7))))) (q (q (q (q (w 0x6a1aac3550035 0xec400d435986b2 0xef61de801a8763 0x6a3b1c7d70035) (w 0x206c00d47659026 0x1dd640e801a8ee3 0x6a3bbc8190035 0x1ff400d477d901e)) (q (w 0x1e0640a801a8eff 0x6a3c1c8110035 0x1e4400d47858fd6 0x6600c83c08037) (w 0xf023c8c7b10781 0x541e0400f801e 0xf063e28790802b 0x150a396c7c50e59))) (q (q (w 0x5d43ad4543830a 0xd660c283588eb7 0x1cfa39ec17d0e79 0x5f429f473f82fa) (w 0x1ce60be87388a7f 0x1d923b1c7a50ec5 0x1f343b847658f7a 0x1dd63e887748ee3)) (q (w 0x1df23bbc7c90eed 0x1eb43bf477d8f6a 0x1e063e087808eff 0x1e123c1c7b90f05) (w 0x1e2400d47858f52 0x1e4647d82ea8037 0x265a3d7c6310581 0x16842b047b1831e)))) (q (q (q (w 0x63c2aa47d78d2e 0x63c44a82bc8fd7 0xa9415188d88ffb 0xb0c15f818d101f) (w 0x259401781b49023 0x19942c1481385ae 0x187240bc1d5102b 0xafa40cc5bb0862)) (q (w 0xf34379481b8542 0x20762a88553046e 0x249a47dc37b0fe5 0x119c235844906fa) (w 0x1fdc2ea87f292cb 0x28c61b18840932f 0x196415681a505ad 0x17b42c6886e9467))) (q (q (w 0x28de0ea857e946b 0x63c15e4a398bda 0x28f64e3862d1477 0x30251fc1691215) (w 0xe41694a418822 0x291612381509487 0x291e2a886290d1d 0x2926222844311ad)) (q (w 0x1452525c4210749 0x61c2a94a4d883e 0x1164070862f05a2 0x231415f4a4f88be) (w 0x29464a48692918b 0x294e0de81c311b1 0x183252ac6790d81 0x9240da4a578ba6)))))) (q (q (q (q (q (w 0x193416982d50072 0x7c20dac6ab0d52 0x1c8c1934249836e 0x3e449347238dc6) (w 0x296e03b812694b3 0xeb252ec1c10ad9 0x18d252fc419083e 0xaa406746b58d6a)) (q (w 0x298e0e089b294c3 0x299600386f1020d 0x229628a88a50c21 0x7d2533c2af13b5) (w 0x15fa534c12505c2 0xa041a84a6b8b2e 0x29be39f863494db 0x29c60bc817703e1))) (q (q (w 0x19ec27b844b11cd 0x113408580de91cf 0x29ce078812d0562 0x1bc253ac0870eca) (w 0x1245324007800e 0x4940fa80eb01ca 0x16da378ca71024e 0x116a53bc7370eda)) (q (w 0x292422c4a798886 0x7d40c8854d037e 0x3f43744a7b83ee 0x49c09280eb01ca) (w 0x3e4072812094fb 0x1b403286e894ff 0x116253eca7f14fa 0x1dc5344a818956)))) (q (q (q (w 0x12ac26785109507 0x197c27f8a54950b 0x2a2632f8a54950f 0x184445dc4a91175) (w 0x152c31a4a8b8a2a 0x2a2e2108a8a951b 0x1b1a547c3e10b99 0x61c16c4a9189fe)) (q (w 0x144254ac0e11527 0x10844524a978956 0x229632c867902d2 0x229436a81691515) (w 0x1aa2452c6030a0a 0x2640af4a8b8cfa 0x29362588a4c9533 0xcf453486df0e25))) (q (q (w 0x2a6e03b81f68dbf 0x184254ec3e10d51 0x10841d281f70a9a 0xccc4524a9f80ee) (w 0x2a8604380c0914b 0x1dc551c3630749 0x2a9e243847c954b 0x213c00780150ee9)) (q (w 0x2aae254845a9553 0x2a62556c5a10c15 0xa044524aaf8222 0x22e04580c0914b) (w 0x1eea558c48708f5 0x2ace0bb817d0aa2 0x296255ac3f70c15 0x1dc0924a5981fa))))) (q (q (q (q (w 0x2ae62d1854e956f 0x271a55dc4b30a29 0xfe452f4abd8cda 0x1a3c28a866f0606) (w 0x12cc5234abf8d2e 0xf841274ac18b46 0x3c07981510356 0x4bc3b28a75045e)) (q (w 0x26404e809b0262 0x20ec3de815f02b6 0x10843074a7594e6 0x6e415387169587) (w 0x15342a381f10c6a 0x1b403284590dca 0x297c53d8443092a 0x29c428885150832))) (q (q (w 0x144a53dc5a7149a 0x297c1d6860f07ee 0x21c0d5803e958b 0x1dc411780e106b6) (w 0x26c097845b08b2 0x57c0ad8a490132 0x5b4031806d00ca 0x1e7c3788a730226)) (q (w 0x145426584270832 0x21343e68a710a22 0x14f40e64ac79016 0x62c0f88ac98aa2) (w 0xc9c032821b0b4e 0x2b1438687270de2 0x293415c8ac70956 0x1b0c53d8a568e4f)))) (q (q (q (w 0x215456284ff0956 0x1c9c19f8a7f14fa 0x5a41a88a4d0602 0x2afa393ca71107e) (w 0x168c0c5860d04be 0x287a52bc4b31582 0x116450e876501c2 0x2cc131809908b6)) (q (w 0x19453a815f1492 0x44c0b6806300da 0x79c40186f114e6 0x1e5c28884cb0c06) (w 0x107c5388419084e 0x1bc61a883170a2a 0xc8c3788a7f0dbd 0x5a452b83510636))) (q (q (w 0x1b5c53887270966 0x229430185050502 0x1a4c33784e08dbf 0x19c434946f190fa) (w 0x67437287008e4f 0x287632f86c6914b 0x1b7c4108281153d 0x17640de856c8dbf)) (q (w 0xb6415682fa943f 0x1240f94a5785a2 0x29ee032812514eb 0x11fa53ec36311dd) (w 0x16d254fc6670226 0xf2455fc71d0ece 0x110c48f4ac1846e 0x14441f68ac1158b)))))))) (q (q (q (q (q (q (q (w 0x1b7c0b48a7d0a2a 0x2b1e11b8abe9583 0x1d0a565c0290aa9 0x8dc2da4acd8e3a) (w 0x2b4636488d4959f 0x2a22569c029024d 0xd9c0034ad58d92 0x31453d8555020e)) (q (w 0x1e03b8125024e 0x1c4618287110e25 0x2b5e08a810d0ee1 0x2b660bc817703e5) (w 0x1a5a56dc34910f9 0x2b142704add846a 0x2b7e28a83ed158b 0x2b862d6836911dd))) (q (q (w 0x1dc56c4ae395be 0x1c9e18d872695b3 0x16b41e289530d1d 0x5a456d8ae295cb) (w 0x61c52b4ac19582 0x2b8e0b4851095b7 0x12c2b74ac19582 0x95c12989b295cf)) (q (w 0x2bae075812695d3 0x14f42a84aed80da 0x117c1b48a4895df 0xfdc2b54af188b6) (w 0x1dc0f94af387e2 0x2b4e0368ad295eb 0x2152573c04915cd 0x17b43124af789fe)))) (q (q (q (w 0x2bee29e854e95f3 0x1552565c1911595 0x249a57ec3cb079e 0xbd257fc73b01ca) (w 0x2c0e3338b018226 0x2c1616c864d0d51 0xe8a563c3cf158d 0x49c0628a650096)) (q (w 0x5a40f78191024a 0xcec3794b078a0e 0x2c1a585cafd1613 0x2b1c5598b0b067e) (w 0x2b0436f848b09aa 0x1dba563c27704e2 0x1bca583cacf07f2 0x5dc19d84ab0826))) (q (q (w 0x144c1e3827704e2 0xcec5834b0b82d2 0x2bbc3148932961b 0x1542586cb0d0aa2) (w 0x1ae419d8629160e 0x2b641e38b0d07de 0x1b7c56385131616 0x9dc13881691582)) (q (w 0x2c2e1e7854e958f 0x2c3625584b10759 0x49407c80fd0dd2 0x2c1632c8b04961f) (w 0x2b9a588c33305b1 0xccc5824b138a7a 0x12c22b892c962b 0x49c0c880c514ca))))) (q (q (q (q (w 0x2b040b481ef024a 0x1c1c5678ac8962f 0x31437486dd0ede 0x29ec03b81f3024e) (w 0x5a41388ab715fa 0x1d9c38281cc9593 0x15542a98acf0a7a 0x2b240368ad303e6)) (q (w 0x1b7c58b8a7b15fa 0x2b2613881691582 0x2b4e49383390e25 0x64409280f901fa) (w 0x2c5e13b827103de 0x2b4a58cc457024d 0x2bb4569c27704e2 0x2c5c53d8ab701f2))) (q (q (w 0x1a92564c1691592 0x196436486790b42 0x1f2c3e787c71566 0x12a436f8ac71592) (w 0x1dc1d146df9582 0x144c1f786b89567 0x8d43484ac789aa 0x254c3484ac98b5e)) (q (w 0x2c5e27f880c92a7 0x155258dc03d06a5 0x12cc36f4b1d8d1a 0x108c1d246df9582) (w 0x16bc4718ac89583 0x29ec54a812691c7 0x39452d4a9580ca 0x2adc57687bb14ca)))) (q (q (q (w 0x20fc1998659152a 0x25c2564c803055a 0x29fc5698b1f80ca 0x5a43dd8ac915da) (w 0x7ca564c6df0966 0x33422d4ad3804e 0x67453d4b2181ca 0x1c5c38986e50dfe)) (q (w 0x29941998a9494f7 0x29ec393883f0cb2 0x2bb43dd82b91642 0x2adc40182ad02d2) (w 0x2a560b4827704e2 0x2a5453f833914f5 0x5a4138827715da 0x1d9253dc7bb0572))) (q (q (w 0x29fe0078019002a 0x29ea54ac23715b9 0xd1a36fc6df1592 0x1bcc3878729158e) (w 0x29ee1a8830114e2 0x1b0436385ed0dad 0x2b2612c8998958f 0x1a2c1a8832314f6)) (q (w 0x29ee1a884b5095a 0xd441808a710e45 0x62c11f800695bb 0x1e538835115ba) (w 0x6460c8806d03ed 0x1a56ec0e114b5 0x2a0c15c8a7b1592 0x38456d40078dbe)))))) (q (q (q (q (q (w 0x1a53dc12703ee 0x291452b400782d2 0x2a0e0bf8b1a948b 0x29ea56dc0f708f5) (w 0x61c2aa4a7b83ce 0xf141e488ee9637 0x11640248a489643 0x2c84209812503ea)) (q (w 0x5dc09380eb074a 0x1b7c03b836303ee 0x19ac3634007800e 0x2c962f988d49647) (w 0x2f2003c169000d 0x103a593c09d085e 0x10bc2f78b29870e 0x2222595c4fd013a))) (q (q (w 0x2cb632c88898d92 0x3dc597c1b705e9 0x4940fa88030c7e 0x1dc534ca6914f6) (w 0x5a41a883170cbe 0x25ea53dc0070dbe 0x1b40db81f10472 0xab40898a6905ea)) (q (w 0xcfc1a088030cce 0xc5c1808a7b1082 0x1b7c15c816906a2 0x217a003c0070f76) (w 0x16ca36fc3c50792 0x8fc4bdc7370eda 0x29ee3bd85e694d3 0x2cc604685c1049d)))) (q (q (q (w 0x2362599c5a10c4d 0x12cc2884b358646 0x2ce63378692966f 0x29945248b0f08b1) (w 0x104c20d83a10096 0x3145768aa506c6 0x1ecc03b8125024e 0x1c5a003c0071042)) (q (w 0x15fa587c27104ee 0x1df259dc5f103b6 0x209400c800f002a 0x1e0b48006967b) (w 0x1b1a395c72b068d 0x1b243604b3f8c92 0x110c22c4b418cf2 0x2d1633e86ac9687))) (q (q (w 0x15ba5a3c3670741 0x70429e8a6307e6 0x2d2e1ba847a9693 0x14425a6c0870179) (w 0x19242be4b4f87da 0x275c2414b518d7a 0x1354267873693af 0x1354267873a96a7)) (q (w 0x2a062218a8096ab 0x2aa642780191551 0x144a5abc1131119 0x5fc1694b598846) (w 0x193416b4b5b8306 0x3dc1ba848296bb 0x120c327858296bf 0x2d8e259880a96c3))))) (q (q (q (q (w 0x293e527831712b1 0x12cc5b2c5a311dd 0xb64123814696cf 0x2da614680bc848f) (w 0x7825b5c32306a1 0x2db62c1857d04d2 0xb522a1c59d0a85 0x11341ab4a439486)) (q (w 0x2dc61568b5696df 0x542488c5f31221 0x26c05e4b73811e 0x17d435f4b75851a) (w 0x2de604c80b696ef 0xe125bdc4010c01 0x1cc5604b7d8e6a 0xe7c1f885129583))) (q (q (w 0x1f7417b880296ff 0x104c20d8ac49703 0x662562c5150a22 0xeb41b38b838e06) (w 0x18a433782390a9e 0x2e163478a470d2e 0x2b125bfc41316fd 0x1b4c562c6b10966)) (q (w 0x2e060038b810a0a 0x30404c80870f01 0x2e1e0b68a73017e 0x2e260bc817b05c5) (w 0x2e2e1af85ad0a9d 0x14542888ae515bd 0x1bfc0cc4adf8d62 0x1b4a5c7c027171b)))) (q (q (q (w 0x262a56fc50515be 0xa4414a828b0f12 0xa2c11747898c42 0x262e31083370522) (w 0x16cc3b3833d0dc5 0x19bc3478693047e 0x144420d841309c2 0x2b7c3dd87270a2a)) (q (w 0x1b4c35886d70c06 0xe1256fcb810a0a 0x2e061d2839f00ce 0x262a5c8caf30a25) (w 0x12cc56f498b8bda 0x2d3e5a7851495bf 0x852035c06b15d5 0x71c1714aeb80c6))) (q (q (w 0x1c4c3728a591727 0xfac2b54b958e2e 0x2e465c88b9787de 0xe7a4c5c58d1315) (w 0x5a456f4b9986ea 0x1b4c56287dc95bf 0x2e12562c0070a0a 0x104421187890b42)) (q (w 0x132c2c685ed15ca 0x2e1614f86348f13 0x29cc5c380790f01 0x49a5c3c799052a) (w 0x3840c38553073a 0x18d414f82d505a6 0xc5c42d8b870a7a 0x1384378866f0926))))))) (q (q (q (q (q (q (w 0x14542118ae50822 0x1dcc2f446f18a22 0xae43c486f0970f 0x144428a865f0d62) (w 0x27f2378c007169e 0x216c3b2878980f2 0xa540b68693062e 0x138453987970cde)) (q (w 0x1444208841b0846 0x1ac43788b4f0a2a 0x9ec1a846f18966 0x2e6e0e782ec93fb) (w 0x11e25cec97510b1 0x1bc45624b9f89ea 0x141436986d715be 0x2b1611d81988de3))) (q (q (w 0x28e2378c1690de1 0x3ac22f4a398b1a 0x174c2b64adf86da 0x2e8e19086909743) (w 0xe425d2c4070725 0x11de02e840508ee 0x2d625d3c0db08a1 0x3dc175416782ce)) (q (w 0x2ea6273815a96b3 0x25da5d5c5a30c19 0x1b3c3524bad8cc2 0x2ec614289f8975f) (w 0x293a5d9c5b90d49 0x168c4a94bb586c6 0xe825dcc363176f 0x16842ae4bbb86c6)))) (q (q (q (w 0x2efe2dd855c977b 0x2eda5e0c00f0ec5 0x16842a74bb78642 0x9a42bd81e29787) (w 0x10842894bc580be 0x175c1bc856a978f 0x6400a8bc09793 0x2f3643e87e69797)) (q (w 0x1ab25e7c08d0181 0x6b42ad4bd18b8e 0x15042ad4bd38b7a 0x2f5e078876297ab) (w 0x18425ecc05b03c5 0x3b422d4bdb8842 0x2f7e2ed86b897bb 0x1ba25f0c23b157d))) (q (q (w 0xeb44b280fb01fe 0xfd41fd49658e76 0x1cea1fac5db06ee 0x2f8e0cc83fb8dfe) (w 0x1b0c3608a011225 0x2f9e1b1855297cb 0x78a5f4c0731399 0x3cc4ff4beb84c2)) (q (w 0x2fbe476845c97db 0x2f5a5f8c36308bd 0x2a541a84bd781e6 0xdac22f4bf38646) (w 0xdae38f86dd096e 0x2fd6245849308b5 0x28f25fbc10108d1 0x19b431a4a3d8642))))) (q (q (q (q (w 0x2fee0b4812097f3 0x1b0a5fec2a10c69 0x9ac0af4bff8bea 0x267416c4c018d86) (w 0x300e0b88530933b 0x1b3c602c4370a69 0x30260d882d8980f 0x302e32e85ed0d79)) (q (w 0x1b0a4c5c65d1315 0x11fa606c5f309de 0x13cc3614c0f8cc6 0x17cc28086c29823) (w 0x12a42df86a49827 0x305e33c8b76982b 0x306623e840508fd 0x306e23c805d08f9))) (q (q (w 0x3076088838908f5 0x120a60fc32110c5 0x16e42ad4c218222 0x30961b8855e9847) (w 0x492613c16f0a65 0xe242414c2980e6 0x22be32588ae9857 0x2fa5d9c6571765)) (q (w 0x192c60d486190c2 0x9342e74c2d8c82 0x30c62a0855e985f 0x2782619c4f10a61) (w 0xc8c48c49e18cae 0x130c0b785309233 0xa14212860e986b 0x30e612585ce986f)))) (q (q (q (w 0x183a61dc44b1835 0x23c0604c3d8502 0xccc4534c3f886a 0x19e419989e09883) (w 0x197c3648c169887 0x31160f38592982f 0x11f2623c5f30c49 0x13dc23e4c498896)) (q (w 0x16843084c4b8896 0x1b3c4534c4d8d5a 0x314633382f4989f 0x19e42dc86c90d49) (w 0x19843634c538cae 0x315e0ea82f098ab 0xb5a62cc4a90d59 0x31761568c5b8cb6))) (q (q (w 0x2c9262fc4eb0d79 0x1c240e64b2589de 0x1640b7815e98c3 0x31963a3870a98c7) (w 0xb52633c66105e9 0x69c62e4c6985ee 0x237c6334c6b85ee 0xebc215891091bf)) (q (w 0x21dc17149118d9a 0x244c4aa8a6690ef 0x31b6149828d045e 0x11ec23e838d16dd) (w 0x26444d4b6f8cc6 0x31446c489b871a 0x31be19e82e30672 0xbb2638c2650c01)))))) (q (q (q (q (q (w 0x11042344c738cca 0x31de32e857c98eb 0x31e61e7848b0759 0x6ca478c66511e1) (w 0x96c0e441b3807a 0x205a63dc56b0ade 0xcb45a248178a82 0x3bc3744b45845e)) (q (w 0x12cc4ac4c7d81ce 0x63c19085b698ff 0x9c3748c789903 0xaf434982bf0d22) (w 0x203e40782be9907 0x2e7e32f844b173d 0x852642c3250d25 0x68603d81a1051e))) (q (q (w 0x205a643c5c90ac1 0x8ec34b48178b16 0x9ac20685fe9913 0xc9464482bc9917) (w 0xb8c02684689913 0xf440424c8d820a 0x323e079875a87a3 0x27460be817913a1)) (q (w 0x1efa648c66f0c69 0x162c2c787c7137e 0x5f40bc8ad90f46 0x26fc5f387ba937f) (w 0x22a24dfc17d02ee 0x2b643d148a9822a 0x29c2649c2f715b3 0x5dc5f34a718502)))) (q (q (q (w 0x2d5c3d9417782fa 0x1eec2c587bf13a2 0x26fc3e782ad02ee 0xbc24dfcad91926) (w 0x255416849d18226 0x74c0788c8e9927 0x325617b82ad05e2 0x325e0d2802d042d)) (q (w 0x325c64cc10f0eb5 0xbb402d8c8e9937 0xbdc1568c9501a2 0x3441748c9a992b) (w 0xba664a82f7137e 0x26fe3e1817512a9 0xab464a863705a6 0xba417b88b705ee))) (q (q (w 0x74c069875a9937 0x22dc11782eb062a 0x326c01c82cf033e 0x5d464a864105d2) (w 0xb3e17b82ad0f86 0x19643e5844117f1 0x3262174c17d02f6 0x26fc0e782eb0212)) (q (w 0xba416a82d7034a 0xba616782f7055a 0x73c3ad81a51925 0x22341768109021e) (w 0x5d417487cf0cc2 0xb3c17b82ad0f86 0xb3c08987b2859f 0xb3c3d9866710b2))))) (q (q (q (q (w 0x76c4de42cf85ee 0x26f649a82f485d3 0x26fe2208c5908b1 0x2b62449c89308cd) (w 0xcfc3e742cf859e 0x197c2758a5497f3 0x2fe2649c33f0f9e 0x2fe616787ab0d96)) (q (w 0x324c17181010f65 0x1eac5fc817b02f2 0x3c1b84bf9859e 0x32560d686e09927) (w 0x1eaa64cc1011711 0x25da64dc2cf067e 0x1eca64ec5ed0cba 0xb8c3e78101150e))) (q (q (w 0x1eac0bd8179067e 0xc5c3564a87859e 0x18441a884a90b42 0xa14213816b0a2a) (w 0xb540cf88e8884f 0x23a63e1817505a2 0x1d6c11780d30629 0x5d40d2819f058e)) (q (w 0x15ec64b42c78f86 0xac4241875b0ae6 0x23a416382d30ca6 0x226e03c889a858f) (w 0x17e444d88dd058d 0x1b1c2e9856d0f7e 0x4043d9865f09fe 0x5f43e1817502f2)))) (q (q (q (w 0x29c43d18b8901ee 0xb3c3d584270f0e 0x2a1c33c86c90f8e 0xb1e32c8bf90f6e) (w 0x23a632a85790905 0xb14474844d191d 0x11343ad42c58cb2 0x23a616c88e9034a)) (q (w 0x8bc2b9857b0341 0xac415784830eb6 0x237416288e90ca6 0x15b43df85f91136) (w 0x197c27f86c70ba6 0x1e1c16381010f66 0x3dc53887a3084e 0x1b2433c87c71712))) (q (q (w 0x5f43e1817502f2 0x1edc32c82cf0f56 0x1f3a162ca8717f2 0xe7a162c2c51936) (w 0xf741b842c7879a 0x1e1e32584828eb7 0x2a1e1ba88e98d8e 0x268a5c4c64b08f9)) (q (w 0x32643d54bf98996 0x15b43df4c8f859e 0x1b3436185d30bda 0x5f40bc8a710f8e) (w 0x15bc2e98a868f8f 0x197c0be81790ada 0xf746494a7189fe 0x162c0d3855f0ab6))))))))) (q (q (q (q (q (q (q (q (w 0xe1c543c1770f76 0x1924325867f0906 0x324e32f87c30c72 0xf7411781a106e1) (w 0x69c2af83110ab6 0x21b40bb87bb0cb6 0x15cc2bd815f02b6 0x120c2958579071a)) (q (w 0x5de3e1817508fa 0x18f4327844b150d 0x1b022bcc5f70f86 0x1b1c2fc857902ee) (w 0x1efc27f865f1926 0x13fc3e387a314e2 0x244a0bbcc8f0f66 0x69c0e8855b0b7a))) (q (q (w 0x2b642c486490c72 0x192437885890afe 0x17b436386c30c72 0x197c16287cb02ea) (w 0x1edc64787b309fe 0x5e417180f702ee 0x1eac19f87cf02f6 0x192c5534175859e)) (q (w 0xb140ba86d70d82 0x323c3d984ff0cbe 0x5e417180f702ee 0x1eac19f87cf02f6) (w 0x5e45d04175859e 0x192c4eb417782fa 0x197c0be81770d8e 0x3dc64787b309fe)))) (q (q (q (w 0x1f3c0bd817905c6 0x5de16787ab067e 0x5d60bb81750f7d 0x1e9a0bbc8d10bd1) (w 0x17320bac17512da 0x26820bcc3e5049a 0xffc29c417b8512 0xb16339863482fb)) (q (w 0xba2167c4d315c5 0xf1c30842e98cca 0x276a378c3cf0af3 0x5a41a847a38566) (w 0x1eae18b88ba8f4f 0x189a3d9c03d06e1 0x19523dbc5bf0862 0x2f1a3ddc1310d0a))) (q (q (w 0xf9461747bf8996 0x1f1e3648c9c8f87 0x28e23e5c2f71465 0x199c45447cf8cba) (w 0x22a63648c4290db 0x2b8244dc1111135 0xeec48848bb896e 0x25b63308b409223)) (q (w 0x32020dac6590369 0x8cc47149d78472 0xfd626c83f491c7 0x2b1a519c66117c9) (w 0x240404a398cba 0x88c14e407f80fe 0x190c2c240818536 0xf1c590429b8b02))))) (q (q (q (q (w 0x16061e38ae4853b 0xfd22c2c4b70dbd 0x63c44843f5882a 0x29c629e89048dbf) (w 0x1faa543c4c51881 0x1eae3fe891f0f56 0x23620bcc17902a1 0x95418080c515ce)) (q (w 0xb8c0f882c1057a 0x1fae0ba81c10542 0x1fac0f882350579 0xb023f5c1c10542) (w 0x7cc15087eb003e 0x1fae0c7853d0382 0x7ca46cc1970581 0x2352563c1c300ca))) (q (q (w 0x1b346024ad98d96 0x2b960e082e295c3 0x2c8633d84bf1159 0x1aaa2a1c5430ca9) (w 0xf6c3d94b4187ba 0x112407d846897cb 0x12142994c0586f6 0x31063308a54985f)) (q (w 0x6543168995101d 0x26560ba82c3057e 0x48a621c37b0ad5 0x20ec53f4c818202) (w 0x19e4330865494ff 0x170419886aa991f 0x325e02281c89927 0x119407d838111ad)))) (q (q (q (w 0x137a46bc17510ba 0x153a64cc71f0eaa 0x18bc64dc35f0b4a 0x327e2258482993b) (w 0xaa41714ca18cbe 0x24e422c41038206 0xa459a4ca3896e 0x5d422d84590d26)) (q (w 0x329612d85ea966b 0x672653c3ed0745 0x1bec0ce4ca98466 0x3b407288a49957) (w 0x7cc091823301d6 0x22960ba807703ea 0x1e721c7c38f00c1 0x32b628a84210846))) (q (q (w 0x269a657c5f90d8d 0x269e32e85870b36 0x154c2a7823b0b69 0x5f42994cb18c5e) (w 0x117c1b28a4882fb 0x5d434685a908b6 0x32d626286ac9967 0x32de32f84eb0905)) (q (w 0x32e621884c30a69 0x32ee129825b0c1d 0x29da5efc62b17bd 0x32f6305860f046e) (w 0x1bfc49380650335 0xab46344cbf82ea 0x3306191869298d3 0x1ae24fec16513f9)))))) (q (q (q (q (q (w 0x562661c67309ae 0x2aac2984cc582e2 0x135c26c86f29557 0xa8c3574cc782ea) (w 0x10cc216800e9993 0x33363658c409997 0x333e28983c70a21 0x178a499c1751265)) (q (w 0x5d440845e382ea 0x294e0ba8a529023 0x1b6240ec1751039 0x5d436e46d982ea) (w 0x29260ba8a488dbb 0x249a374c1750dd1 0x5d4372492782ea 0x1c5e0ba87168dcb))) (q (q (w 0x1c4a1fcc17507f1 0x5d4371471382ea 0x1c3e0ba870e8dc7 0x2bc2110c1750441) (w 0x5d45324af182ea 0x2c260ba8b0894cb 0x1c42379c1750de5 0x5d4587471182ea)) (q (w 0x1c8e0ba8722961f 0x2c1a57fc17515fd 0x5d452c4b0782ea 0x2e560ba8b9494b3) (w 0x25921b5c17506d5 0x5d4637496582ea 0x203e0ba880e98df 0x31f2641c1751905)))) (q (q (q (w 0x104c379417582ea 0x3346372871698fb 0xbc2669c37f0add 0x162c2bf4cd590de) (w 0x1e7a66bc54103aa 0x1b943804cd98846 0x1c240e44cdb8336 0x543c14cdd8e26)) (q (w 0x337e4188019001e 0x2c3a670c6e90759 0x33961a88ce38672 0x339e17186310ad9) (w 0x1134333810d08f9 0x53c0a9815099d3 0x54e1ed8b40829f 0x1bca5a0c18f0581))) (q (q (w 0x1a5c338866f0b5a 0x19344644ceb8d26 0x33b631b86a49193 0x33be126824b02a1) (w 0x336a4a0c1811281 0x336e15e82bf004e 0x182a678c1af0ab9 0x33ce2ed86b907da)) (q (w 0x33d626c837708c9 0x3fc0108233101d 0x33de09081270586 0xaf2395c2210e55) (w 0xbdc49f4cf9832a 0x75c1c6858299f7 0x133439d4cfd8cc6 0xd746704cff89a2))))) (q (q (q (q (w 0x315e3328c569a03 0x2722681ca4908b9 0x131435549c9836e 0x341e0ea85869a0b) (w 0xed42ac87b30ab5 0x161a684c59d0b32 0x27244cc4d0b836e 0x27262ce859b1566)) (q (w 0x2132686c66519ad 0x166425484b30d56 0x34462ae883a9a1f 0x15fa51bc665146d) (w 0x63c0fb4d138b12 0x15fc02f857c9a2b 0x34662ce859b1a2f 0xb5432a80d50e59))) (q (q (w 0x3562ce859f1486 0x161a610c38d1841 0x7040fa4d1b8722 0x347e0c389b09a3b) (w 0x16742cc81f7074a 0x348e07681229a43 0x15c2692c2ed100d 0x166c6084b4b9696)) (q (w 0x1fd415d8cb29a4f 0x266432d81f70386 0x1a4c2ca8d0900ee 0x132c1f685350952) (w 0x282c30786b90822 0x349c42785d50cda 0x1f84425883b0aca 0x34a62d586f29967)))) (q (q (q (w 0x2f661768bd905dd 0x1f82695c65d0d7d 0x6dc0ea8d2d9332 0x16742cd86650afe) (w 0xbd41ba86da9a5f 0xe8236dc6650b0e 0x165c03b81f71a3e 0x347e3f0859d0b32)) (q (w 0x2fda698c03b06e1 0x1562699c2e30c66 0x89c0d9c55b0366 0x18d269ac59d0b32) (w 0x9bc6974d378e72 0x15fc1158d1903c2 0x34e60808c749a33 0x344269dc33f100d))) (q (q (w 0x34462cc835b06c6 0x344269eca4908b1 0x132c3634d3f830e 0x350e2cd859f1a83) (w 0x213a6a2c16d02bd 0x35264038d47867e 0x16746a486651a31 0x6dc4cc4d198b36)) (q (w 0x346432e857f1a97 0x1f84137859d0b36 0x35361b1892c9a33 0x35326a7c3331099) (w 0x162441d87e106ea 0x8ac11382991a32 0x35446a585869aa3 0x1f84137859d0b36))))))) (q (q (q (q (q (q (w 0x1dc3f04d518cca 0x35564d38d469aa7 0x1f146a981f5036e 0x201c137859d045a) (w 0x354611387e11aa2 0xd8c6a883751259 0xa6468c85891076 0x34663f0822b044e)) (q (w 0x34ea6a8c65d0d8d 0x2094331857f03aa 0x16742cd8d1909a6 0x355e6a8884e9aa7) (w 0x354e2cd859f1aa6 0x161c6acc37512b5 0x166c26988250cc6 0x269a6adc4210b3a))) (q (q (w 0x10846ad884f1732 0x7fc41d884b06c6 0x89c6a9858b0b1a 0x34642ce822d0f8a) (w 0x35644d34d539062 0x167411687c5044e 0x10842c5883b03fe 0x20c468c858d1096)) (q (w 0x169c1fc8b0c9ab7 0x2b0c30885db0bba 0x356c427833b0a1e 0x163441d884b0842) (w 0x20c468c826f0b16 0x22642ad4d539aa6 0x1664116822b1076 0x166c51b4d5b8b3a)))) (q (q (q (w 0x34646a48a378b3a 0x166c2cf8d511aa6 0x167c19f8d569a93 0x32d44264d518b36) (w 0x44c4034d538642 0xc5c6a94d579aa2 0x1fd40768363118a 0x355c62b863f055a)) (q (w 0x83c6a485990b3e 0x166c3328cd71076 0x34646a88807146e 0xe4402e82ea9a93) (w 0x28dc2c3820f1a92 0x3544403866503aa 0x34642ce83bb0b36 0x132c22084649a93))) (q (q (w 0xe344128d4906ea 0xcfc27f884e9aa7 0x83c1754d579a92 0x355c40381d5146e) (w 0xeec23b8d530722 0x341a6a4cd491a32 0x341e2ce859b0cca 0x8b43e282271aa9)) (q (w 0x346468388070b3a 0x7fc63b8d468f8b 0x166c68388070f8a 0x1f166a48d190b3a) (w 0x337467cc31f19f1 0x2b9c19d883b04b2 0x8143fa855b0ade 0x18bc07b82eb05ee))))) (q (q (q (q (w 0x1664232846b0c66 0xb7426581e70b3a 0x19a43e2884306f6 0x1ac431b87c5104a) (w 0x19a43338d3a8cd3 0x17541bd899a8cd3 0x203a68cc7c51086 0x1cb4161801d0476)) (q (w 0xbdc04c812d0fea 0x464175815f02b6 0x282c68c80f701fe 0x5943cd82951096) (w 0x1f14421826f02c6 0x352613783510682 0x1ab441884a9059d 0x167c190884d196a))) (q (q (w 0xbaa6a9c3170b32 0x1fd417b82d512ea 0x352418b834b1aa6 0xcfc4038667104a) (w 0x19a633486470c6e 0x38416a820505b1 0xc5c1a581010242 0xb8c2b48bf692eb)) (q (w 0x271c306862d0c56 0x212c365884d0b46 0x1e6c27982950d86 0x4040b481651062) (w 0x1f14421826f0b36 0x9bc6ad897506a2 0x20943238661100e 0x18dc334884f0cbe)))) (q (q (q (w 0x137c2848cea92eb 0x18d41c084950e82 0x249c224846908ce 0x1c4c29e82e3038e) (w 0x1d0638787550442 0x1d0408282e118dd 0xafc19c8195032e 0xcf41378351057a)) (q (w 0x1d063e288430542 0x116401480e7124d 0x11042548c8d10f2 0xc64389884d0d5a) (w 0x1d0418b831f0642 0xa8419e85990b3e 0xc844df884c8e83 0x61c1ad82bd062e))) (q (q (w 0x1d0441d855b0ab2 0x201c4ba87f50542 0x213c32f8661104a 0x16642cf86370cd2) (w 0xa8469246698b3a 0x61c10282bd053e 0x1d0607688c4840b 0x8142ae897586b6)) (q (w 0x195c68442058b32 0x814190884d137f 0xaec22f42058cd2 0x1d2c5e4871c99d7) (w 0x141436784b91096 0x17645614d25909a 0x210c13786f3157e 0x2e5c1cf4d498f8a)))))) (q (q (q (q (q (w 0x20c46a48d5586f2 0x1f14421853d1a4a 0x110c25486ab079e 0x153c15d845d08be) (w 0x210c29e85990aa6 0xc6418f83170f8a 0xd8c692c321109a 0x213a6a4c2051076)) (q (w 0x1b1a548c33f1522 0x355e2cd859f09d6 0x120c6aec0990725 0x57c0b286530f36) (w 0x201c08984ed05ea 0x20c46ab884f067e 0x35241a8816302d2 0x1f14334826f0776))) (q (q (w 0x18fc07689bc9abf 0xcfc403834b1aa6 0x26cc2d38cdc9aa7 0x34642ea8a0b01fe) (w 0x5943cd82951096 0xcfc1a08d5306a2 0x210c0f3826f0676 0x13cc3634d538f8a)) (q (w 0x167c6a9884f1ac3 0x35243d34d538b36 0x357c4128d531062 0x19a413782051076) (w 0x35260d2872c840b 0x9bc27987a71061 0x19a42cd859f0d8e 0x357e15682ec9aa7)))) (q (q (q (w 0x213c19f880705ee 0x8143fa86691aa6 0x20ec32d8d5a9aa7 0x358e07b89e49ab7) (w 0xab41788d658882 0x20943e2884305ee 0x35a601381989acf 0xd2c3898b8f0241)) (q (w 0x79c11c81010672 0x13cc2898830971f 0xd2c42786c70996 0x35ae2cd859f067e) (w 0x18143878b97170d 0xce419f8d6b047e 0xcf46218b8f0aa2 0x20946a98d67100e))) (q (q (w 0x1fd46ad853d0cd2 0x2e1e3e28843040a 0x2a462cd859f1521 0x2e3e11c823f0aa1) (w 0xab44368d49042d 0xab4178810d05ee 0x19a4548880705ee 0x85e5c382050fea)) (q (w 0x201a4e8c2ad13a1 0x85c10689d11522 0x19a410287f5170e 0xcfc32f884e840b) (w 0x197c62f420d9522 0xbaa10bc59b0b3e 0xa9452946698226 0x249c5aa49d18546))))) (q (q (q (q (w 0x1c7c2578cc09523 0x10a43a2833b0e1e 0xe841d283790b0a 0x7dc0de81871a22) (w 0x19b4137807703ea 0x11ea5c3c7c51086 0x2e1c4264c438226 0x166421b861d0d9e)) (q (w 0xa6430188310b36 0x8ac1138297014e 0x1cd2053c2050fc2 0xc8c3794b878dd2) (w 0x3140138a6498bf 0x7dc09281270386 0x5a403b8d1d03ea 0x29c61b18a709a93))) (q (q (w 0xab43fa8d351076 0x1f843e288430c7e 0x9bc2308d489aa7 0x210c10287e1014e) (w 0x9c4b24d498f8a 0x1dc667812703ee 0x111c35c85e102d2 0x209426988570c56)) (q (w 0x210c13780a71a92 0x29e10287e10f8a 0x354c6a4c0f705e9 0x19840b48077024a) (w 0x8143f080a7109e 0x10dc366861c9aa7 0x266230ec5990b36 0x354c4038d678382)))) (q (q (q (w 0x1f1442187e104de 0x29c427861d1062 0x89c10282970532 0x4144dd40a78456) (w 0xdec48b41058706 0x19842658825100e 0x167c35f86c30cbe 0x8163e288430b36)) (q (w 0xab407b82f30fe9 0x5a433082ed05d6 0x89c1158299041e 0x81605382050c32) (w 0x2094080837b18e9 0x210c1028807041a 0x1bfc38942058f8a 0x1a3a48bc1990c3b))) (q (q (w 0x35824ddc66f095e 0x167c01d82d70c8e 0x166432d85610b36 0x196c2b083710b3a) (w 0x354e2ce8599076a 0xdec40d811f0741 0x1584412880706b6 0x1b1c31b865f0cc2)) (q (w 0x16642cd859f09e6 0xd443e288430b3a 0x16446a987f50642 0xa644268207041e) (w 0x8ac11386190d96 0x20c405387c504de 0x198435f4591840a 0x201c33089ae9aa7)))))))) (q (q (q (q (q (q (q (w 0x9bc2cf80771a3a 0x349a6b5c7c51086 0x81610288310b22 0x164619f8669100d) (w 0x19a608988bf0905 0x22fe31b864705a5 0x278a6b6c2051a8d 0x16642cf83170642)) (q (w 0x35be15682fc93c7 0x213c2c8811305ea 0x35b44038667040a 0x35b410785909adb) (w 0x35b6102884f014e 0x210c6b2cd6505d5 0x35c66b688250f8a 0x210c2208d6305e9))) (q (q (w 0x358e6b688250f8a 0x186c30c84850a6d 0x35b40b880a70532 0x186e1158227052e) (w 0x210c30d84cb10ad 0x11046b688250f8a 0x1cb230dcd6d104a 0x26405983171202)) (q (w 0x57c1a884a9025a 0x140c0b482cf02b6 0xb9c30d816d1062 0x35c410782971ac6) (w 0xefc1dd822b044e 0x81442780a704de 0x3592059cd6d104a 0x5943cd829505fa)))) (q (q (q (w 0x9bc31b89e306a2 0x20943e288430fea 0xa5e05386191ada 0xa5c176820f05f9) (w 0x3462059c0a70166 0x212c14c820f16b2 0x29c11582270166 0x35b44128205109e)) (q (w 0x2ce102884f1a76 0x249c35b80c510d1 0xe840f580690ae2 0x1c4c2b0835b06f6) (w 0x62419d83411076 0xafc0c3818d031e 0xab43fa89e3057a 0xa6430c833f100e))) (q (q (w 0x166411582270fc2 0x1f1442180a70b3a 0x35b44128205109e 0xa5e059863f053e) (w 0x1e6c137816506a1 0x34ea167c297052a 0xb3c4f187f5055a 0x29c059863f0c32)) (q (w 0x201a059c205109e 0x212c19f8d1916b2 0x2094102884f0166 0x29c14b820f1ada) (w 0x7fc0fc855a814f 0x2ce053859d0b32 0x1dea102c6610d79 0x17c1c9429787f2))))) (q (q (q (q (w 0x7fc0fc855c859f 0x1cc48e847a877f 0xc843a0450382ca 0x1fd432b835b109a) (w 0x20ec6ad80b3077e 0x2ce05381ff0b32 0x213426286cf0d55 0x16641a883170642)) (q (w 0xdec41243bf84de 0x201c45f8b9c8c33 0xc5c19f87f505a2 0x7f41378351077e) (w 0xa543cd816503f2 0x2cc4d985d51096 0x1f1442180a7036e 0x29c0db8d2c8167))) (q (q (w 0x355a059c0b304de 0x186e41283bf8cbe 0x29c0db8a1906f6 0x2cc42787c51086) (w 0x34fc46248699062 0x213407683210586 0x342432d86570fea 0x35aa434c8691076)) (q (w 0x7fc3f082990d9a 0x20c4059884f10d2 0x2ce053822b044e 0x6dc13781ff1a59) (w 0x61c15e4869814e 0x31fc3168d11117f 0x213425983210d26 0x342432d86570fea)))) (q (q (q (w 0x20ea434c0b310d2 0x1bca480c8691a4a 0x24043d3491d8bb2 0x20ec059826f06c6) (w 0x7e4688490190d2 0x1ab20ffc0a703fe 0x12a4259884d0cb2 0x167c16880e117e2)) (q (w 0x2cc434883b0b32 0x7e40fe89010fea 0x31fc6a741f9814e 0x2cc0fc831703fe) (w 0x14420fcc9010fea 0x1dec58685e90d6e 0xd4412f830107f2 0x7c4301818b02d2))) (q (q (w 0x89c0fc87e10532 0x26cc1f9826f0456 0x21a441d80b31432 0x29c0db87c51086) (w 0x2ce15d8350814f 0x1a420fcc4b31295 0x96437941ff8cda 0x1f162698bc6844f)) (q (w 0x1bca434c1870585 0xe4a480c5a70b4a 0xd8c22e405980b2 0x2d6603983a293c7) (w 0x1cc10b86190745 0xeec1da879b0876 0x1bc52c43b58822 0x18660718b948877)))))) (q (q (q (q (q (w 0x1c4a5cec47b1049 0x3e40904d0994b2 0x34662598bb49a23 0xa9409180cd0c69) (w 0xe941b3892701c6 0x154c562854e9a4b 0xd94524845a958b 0xa8c15e4d2d86ba)) (q (w 0x13542f086b89a7f 0x18842088aba9a9f 0x212c05385990b36 0x2f8c2a94d5b82d2) (w 0xd8c5408adf17e6 0x2e445c581690966 0x79c2c7883b0a7a 0x14426b1c1691096))) (q (q (w 0x167c32f84b31a82 0x110442b4d418b36 0x40440386611a86 0x1dc0928d41104a) (w 0x356c0fc8d630fc2 0x1a1c28286d302d2 0x19746a18b3690af 0x5a436988571086)) (q (w 0x2e72369c6870a0a 0x215e1d1837506f6 0x209467e80a502bd 0x210c51b88070202) (w 0x59409280f710ae 0x149c21b879b00e6 0x1884208851b0a5a 0x16641dd822b0b36)))) (q (q (q (w 0x34921ddc0a70b3a 0xa1c03981251626 0x954389870f0e36 0x16bc29e833b06a2) (w 0xa1e33683210d22 0x146e07683631189 0x16bc5f1452d8642 0xe7c2a7855306f2)) (q (w 0xbdc1b18a4f095e 0x2a8c037833f100e 0x1fd429e8b8b03ce 0x215e38081988e37) (w 0x153c2a986e50b5e 0x314589836301d6 0x20ec29e8125024e 0x10a46328c7a949f))) (q (q (w 0x1cc033839b067e 0x293c29e8b971716 0x12bc5a14a4f9076 0x1c7c5f1c363173b) (w 0x293c0b284290e8a 0x2e2c296871b172e 0x163c421883b0a7a 0x213c0f383bb0b1a)) (q (w 0xeee42588310d9a 0xd0401380c519a1 0x4940938323009a 0xd444cc81f70676) (w 0x2acc3cd827f02ca 0x293e03b8411086e 0x9545cbc6e30ecd 0xd441e782370b66))))) (q (q (q (q (w 0xcec336887d0d22 0x61c1a481f698cb 0xc843fa865b14ae 0x49c0708c65062e) (w 0x31962a287e100ee 0xafc692c2a514c9 0x3b41b288630246 0x2acc1d2837f06f6)) (q (w 0x294c2b74d4180ee 0xd940c48631054a 0x332416182bf072e 0xc846a080ed0e82) (w 0xd346904d418fc2 0x2e7438f4d2180ee 0xe5c1bc84290e8a 0x358e1a681f69ab7))) (q (q (w 0xe841ad8561030e 0x16742cc85851ab6 0x35043fa865b1a42 0x15942c98c6502ca) (w 0x1f84527862100ee 0x212c0538831109e 0x2c3a632c5990b36 0x2c3c4cc4d218dca)) (q (w 0xe142c38733036e 0x16742cd84610cc6 0x7da6a0c3751086 0x20926adc18b04ee) (w 0xfac6a0893308c6 0x4945528d4d0096 0x20ec6ad866d0676 0x293c31088430b12)))) (q (q (q (w 0x16642cd884b014e 0x2a9441d4d4180ee 0x188442185891a9b 0x293c2cc859b014e) (w 0x10a26b2c8311096 0x24b41f58acd959a 0x35942c0836317c6 0x162441d8d4102ca)) (q (w 0x293c3108c651086 0x1b3442783bb0fc2 0x16642cd86d31062 0x31ea1ddc84b014e) (w 0x14f458984630202 0x319607281228da7 0x35060e183831431 0x59441884370f35))) (q (q (w 0x349c4274d6582d2 0x166c3118a4f1ad7 0x1cea527c0a70b32 0x144c25684b507e2) (w 0x249c52788310a2a 0x49c02580c50052 0x2acc03b83a5024a 0x166c3118d650822)) (q (w 0x1c6a527c0a70b32 0x10dc1da884f050e 0x16344218d650822 0x293c3f0858f1076) (w 0x166c053861f0c46 0x20c2143c84b0b32 0x10446b282871576 0x16642cd83bb0c46))))))) (q (q (q (q (q (q (w 0x2a42143c84b014e 0x14542888ac70836 0x1ab452b84a9030e 0x2bb407687f50666) (w 0x1b2442785990b3e 0x49409380c501c2 0x20c40b487e100ee 0x212c143884d0d9e)) (q (w 0xe941e58514876b 0x195c1da43bb8836 0xa1c42685650b26 0x249c0248980876b) (w 0x2afc0038acb0fea 0x133c26a84d316aa 0x164e41d80c500ee 0x19cc38dc3411611))) (q (q (w 0x164c28984131266 0x210c2c4883b1ab6 0x494364884f076a 0x1f8403b83bb024e) (w 0x2134367883102d2 0x2a421dac84b050e 0xe94289804b0052 0xed431084111566)) (q (w 0x49409380c50776 0x213c418816900ee 0x16642cd86c90d9e 0xa1c426884b014e) (w 0xaec39143b58fc2 0x7dc18082390682 0x35ac13f8351024e 0xa1c21b879b00ee)))) (q (q (q (w 0xed43118d650fc2 0x212c05385990b36 0x12a45d98d4c8b27 0x35942c988310a2a) (w 0x1f841da86230822 0x29c2cc859b0b3e 0xed6143884d1096 0x249c1b380270aa5)) (q (w 0x4940938b13018a 0x39422e45938a7a 0x19c4938a4906c6 0x293e5aa859300de) (w 0x106c1af8b0b0a29 0x31ec52c812086bf 0x1bc033839b15fe 0x1cdc39d870b0b26))) (q (q (w 0xd7c5278513150a 0xd7e0b4853d1722 0xe6e41d858f137d 0x210c2c68a371a75) (w 0x213c0f3839b06be 0x213436788310d92 0x1cc551439b9096 0x164e20884370f36)) (q (w 0x12a42658ced11a9 0xd7c28a8513109e 0x210c41d85931062 0x16342c784111aca) (w 0x79c1cd861f0c46 0x212c143884d076a 0x29c2cc859b0b3e 0xfac5ef8464850f))))) (q (q (q (q (w 0xe6e1998cb486bf 0x16642cf86571a6a 0x167c32c839a876b 0x1994403439b8b32) (w 0x16541ba833f0b0e 0x20ec32b83b51a3e 0x7dc1cd87f5031e 0x166c4cc8077036e)) (q (w 0xa0441886030b3a 0x271a1dac2870fc2 0x27222c9c66d0696 0xd2c33286910c0a) (w 0x19b419f86b9100e 0x183a30fc2870502 0x212e14382810d6e 0x12a44dfc34b10f9))) (q (q (w 0x212c4e4c4110a6a 0x187e0b1861f0996 0x164c30f8cb31085 0x1f84140860302c6) (w 0x165c6974593850e 0x15142d18a0b1086 0x48230fc2870c06 0x1c4638880cb018e)) (q (w 0x199431a843f0ca9 0x16742cf88430e7a 0x20ec32d87111966 0xfe40b782ad0c3e) (w 0xcfc1a087f5100e 0x164c1a8833b0642 0x2134368866d1232 0x1ac43018281076a)))) (q (q (q (w 0xed614387e11062 0x2bd22c9c0770245 0x1dc1d2461f8382 0x1fd2425c3c70e23) (w 0xfe452f4a4f8736 0x343c19d83410a2a 0x1b545428317047e 0x1ac4301816906a2)) (q (w 0x7d2548c2870a0a 0x6fc4934aa384b2 0xa045484acb8e26 0x2a4614387e1076a) (w 0xed4548828117b5 0x18421dac2870fc2 0x1b2c6934a918502 0x21725edc84f1613))) (q (q (w 0x20944038cb38202 0x3582676c65f0cc2 0x213c676859b0b3e 0xdec5fb4ced876a) (w 0x198432e88071086 0x166c2cf86c70882 0x33b426583b5109e 0x186e1da884f0c36)) (q (w 0x33b6337848b0d1d 0x89a30dc61b1061 0x1fd418f88f90956 0x1ab432b86591076) (w 0x12a420c83170602 0x14442898351199e 0x1f842cc859f02d2 0x2cda113c2870c36)))))) (q (q (q (q (q (w 0x213430d841982d2 0x46443c4227844e 0x3fc3744d1f90ba 0x8ec38b4d2781f6) (w 0x297c2b6861104be 0x1b943748631054e 0x1940f8810305c6 0x40468e81c100da)) (q (w 0x20944038843099a 0x1b1c32f86610cba 0xed4427859b0b3e 0x132c143861b0fc2) (w 0xc743484103844e 0xa0408142278ce2 0xaf2081c2870fc2 0x20ec14f839f0a9a))) (q (q (w 0x341c2c586db06ea 0x17544218a3703aa 0x16742cd86110c1e 0x341a1dac103050e) (w 0x268c232884306ea 0x40c1438673088e 0x3a40c982c28c37 0xd7c20e86f312ca)) (q (w 0xd2c1cd87f5076a 0xcec1a08831050e 0x64e19f88070c36 0x16943328cd71075) (w 0x17542ed86f31086 0x166c308860f047e 0x293a1cdc103050e 0x107437943b5863e)))) (q (q (q (w 0xd441cd835f076a 0x20c4143861b0326 0xcfc403833b0682 0x64e426883117b6) (w 0x335c1ba895b1075 0x183c2ea88431a0e 0x1ec04380c10822 0x1e6c09680990e5a)) (q (w 0x58c0b2815b02be 0x40c14380a70b36 0x355c42784ed0226 0x356468340a78cce) (w 0x17541d488430b6e 0xa1c308860f0736 0xd7e1fc876f0206 0x167c17a863f1969))) (q (q (w 0x201c33381130b32 0x16da1cdc317041a 0x175450589b30792 0xe6c0db81d51086) (w 0xed41fc876f06be 0x40c14380a706a2 0x213c19d8341109a 0x83440386671aae)) (q (w 0x20c40c98825014f 0x3fc66e856c8327 0x17544d188930c52 0xfd464e86f286bf) (w 0x335c1ba883b08ca 0xd7c42186651a0e 0xa1c2cd833b0c36 0xd7e16e810303ce))))) (q (q (q (q (w 0x2c24427833f100e 0x2134143827d04ea 0xed617b88588737 0x10c1528995197d) (w 0x49c15f82c30046 0xa1c07687410242 0x1c4c08983b50fea 0x201c42786670676)) (q (w 0xd341a4820d1612 0xa1c13a827d0206 0x85e365821687eb 0x20922d2c2350de5) (w 0x20c40c9839b07ea 0x24641af4193909a 0xcfc3368341100e 0x19846b0435f850e))) (q (q (w 0x213c1cdc59b0b3e 0x20c40c9835f07eb 0x18342d486f28c37 0x246442185690702) (w 0x13cc31584471aa2 0x21dc19e846b08ce 0x186c40381010672 0xd7c42782871062)) (q (w 0x7c493435f8326 0x1c4c02684490703 0x11ac23381250242 0x201c080833910ee) (w 0x9f413a834d0c36 0xe421afc28706be 0xbdc3fa444980ba 0x20ec4e385910642)))) (q (q (w 0x268c42181d519ae 0x19b414381030b36 0x20c43338d57109e 0x64e0c9835f104a) (w 0xd7c233c20d1049 0x2ae20c9c193100e 0x15821afc53d06c6 0x164641d88990cb6)) (q (w 0x64c30dc169178d 0x8dc3054193850e 0x1ab432c87f48db7 0x9f41a88317063e) (w 0x396c5990b3e 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1026920227353051177),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,657604719426961424),(44,126457663250575),(53,2147622917),(63,11275468937),(64,131953274978448),(69,62871706577752443080212613),(83,1058469621919612976),(89,238717171012993045),(106,609140252474220080170679025798),(129,1925288),(130,463918594066268167),(153,1126021967399051411),(167,1004423675800354956),(169,1153060606586691772),(179,6510329873),(186,224853684822022),(187,38085295888482371839295534),(188,72544293960510362747142292),(189,7674633757517434462344),(190,9445746396616225054880),(200,55528558764037),(201,1925214),(204,10773132750418941878276),(205,10773348923201055662084),(206,10773348927599370608644),(208,8560068465856640852101),(217,604186074354943536044875022504),(218,633901773084911518939671339176),(228,10846928735012546469894),(229,10847144907794660253702),(230,10847144912193109417990),(240,819750800968704134),(241,1035923583082487942),(242,1035927981531652230),(252,8389402677),(255,69827377856572),(258,9445881521099197104311),(262,15772344375),(267,1148557008972816599),(272,220455974060076),(275,68726724976693),(291,4949472500775113761823840770670740),(292,91812442480676),(323,1925232),(331,201764276387884),(333,1071984270166769830),(334,6778658893),(341,15089697890763104739346),(354,572011034853392434),(355,59928753053766),(359,126457663250599),(360,846777897163456660),(365,101167217877125),(372,8781695141208258961583),(373,101167352037526),(377,3557031958),(390,1135011022027194523),(392,9076897086833086128283),(393,563017031214342189),(406,1139539361270186146),(411,1148553160883421371),(425,887298196832829572),(426,896305396087570564),(427,950348591616016516),(428,124804368744580),(431,68727060881509),(437,118781573868522592561938438),(440,13691822212),(441,15302434948),(448,1787940598146211846),(455,569517103203430547493825347719),(456,117661570228358),(457,126457663250566),(458,126458200121478),(461,140203504967863),(470,224306412503116),(472,923326993851793540),(474,1107986125795172502),(475,932334193106534532),(477,53331481591816),(478,986377388634980484),(479,140203504967895),(480,119860593524899),(488,1207024626471903236),(506,129207717257342),(508,224854020571180),(509,161084493905996),(524,8389402718),(531,9335178535351878426641),(541,218256749289481),(548,117661570228375),(551,7932928714643804045462),(552,119861130453138),(563,15771287607),(571,14966907031),(573,999917878962077846),(576,8744567407048492089396),(592,76775054650753706875863182),(624,4649007398023202455628),(641,999917878962077713),(653,6778486837),(662,8389435445),(671,213861857525859),(673,75566940623003356736667826),(686,1062977070777794724),(689,314454301432211028781238894596),(700,508966137762521136),(704,68726255394893),(706,8389271629),(712,4787230566591799118453244578570340),(713,2751643668),(722,27203708975711765798461486),(742,1080994217999302828),(743,1135039063399170220),(744,1135037413527748780),(753,38387490413869084560539692),(767,1080995317645164718),(768,1144046262788145326),(780,2089231806845364757556692634476548),(781,7584096350),(782,161082346160172),(783,56628540153892),(820,74357129229051205170684070),(827,15053110685878018850874),(834,1144052860663316666),(853,1153060608667254972),(855,4026966066),(858,572018182148735026),(865,140754603065566),(866,138553766936645),(873,88859848225870223514075159),(876,213856219611140),(877,508967236401504301),(878,216055242866692),(879,454893802491289620),(880,9335097462319832473764),(881,213858904293420),(882,222652312633348),(883,3318039),(884,224851335888900),(885,7748447747163028619411),(888,62128648724528),(889,3320765255823988736044),(892,3350811),(894,3219749),(895,3252517),(897,3350821),(898,3186983),(900,3252519),(902,3350823),(903,216057927548972),(904,5369266217),(905,217707194990636),(906,14905230450026009223186),(907,222105241501740),(908,5839028244),(909,572006635934416940),(910,213861052039244),(911,216060075294796),(912,220458121805900),(913,4575067281746565644332),(915,8389361723),(917,567485442510143532),(918,9335110968163327909920),(920,3252551),(921,3318087),(923,222657145061452),(924,218259904036963),(925,217709342736460),(926,224307217989731),(927,222108194734179),(928,4563894325),(931,3318097),(936,3318109),(940,3318111),(941,15906414724),(943,3187055),(944,3285359),(945,756685010740740136),(946,1026900988382969956),(949,2990429),(952,1134987379439861884),(954,1143994578694602878),(955,1080944183911415920),(958,963850593599782998),(959,819735405523927094),(960,1035908187637710950),(961,1008886589873487968),(962,810728206269186100),(963,9261373532570748764310),(964,7674638261117061832839),(968,8634116659177344827542),(977,137451571470519),(979,6510051376),(981,77380586962746211119308841),(983,54429382639636),(984,486444288650321940),(985,13691822245),(987,77380587593332632860598448),(989,5152356035465265054677792481231003),(991,122603130593312),(993,138554573168781),(994,572019281593294880),(995,140204713058535),(997,9334876759545986842757),(999,9408924972110828724393),(1003,604183958513249628683049336892),(1013,463926290647785513),(1022,454900949786730537),(1031,18135842856281024290144260),(1032,18135842856281025699545094),(1033,604183654732200676539210301577),(1034,8560329705973257527462),(1035,1040457421293019305),(1036,77380144857964065217847501),(1037,32989040254996),(1038,250093509938992619872183500836),(1061,51132458631209),(1067,14905203422929881440260),(1068,1107986675685302422),(1069,846777897163497605),(1070,6308945942),(1071,68726725247044),(1072,4564057206446336809721012212007047),(1073,4026982453),(1074,9408812373322977894598),(1075,463909248217432086),(1076,90713736257556),(1077,53331817504836),(1078,7932928714643804070023),(1079,1071984270166614182),(1080,47832447057940),(1081,1153061708313116883),(1082,1053966021554659478),(1084,6174728212),(1085,9408839395470833500310),(1086,69827377725500),(1087,846776246486589580),(1088,9445872512251077689564),(1089,60480052568134),(1090,9408924941870836269198),(1091,192970331111500),(1092,9408979022454189686972),(1093,55530907795492),(1094,1148519072331612310),(1095,69827377872990),(1096,30240126828564),(1098,55529901023268),(1099,9445881522748867313852),(1100,6863004042621361627236),(1101,1040449722765156487),(1102,9408979022453115945148),(1103,9113790554088039424148),(1104,30240126607365),(1105,76473782561661419192287373),(1106,450382505275736070),(1107,9445872508951536042172),(1108,1148557009375502517),(1109,1098981675520925843),(1110,1153060609606779061),(1111,1153060607593439420),(1112,9445872508950931939516),(1113,1153060609002676412),(1114,1139511873076895892),(1115,828762948495548566),(1116,56631627382820),(1117,8389435469),(1118,77380587593335931865440464),(1119,90713736257586),(1120,9408668240540568174742),(1121,9076626847212990808115),(1122,37387422310420),(1123,1153060609606820021),(1124,1153060608667254963),(1125,968375085894385718),(1126,62126433763345),(1127,74357940935341591244529842),(1128,201766424133708),(1129,33854018585810625662386222),(1130,9445881522749001547998),(1131,255044061170355071935202770948),(1132,454892702778163205),(1133,5111771407403575510474127448834244),(1134,9335106447525834768546),(1135,77078097870495644374057110),(1136,32989040255012),(1137,68726255132717),(1138,572010484829143110),(1139,16980336855),(1140,77078097870495646521802902),(1141,9335097462319832735908),(1142,59380406575172),(1143,59380406648900),(1144,75566866777478066511241399),(1145,74357940935341591244529847),(1146,9003074085041039228997),(1147,1139511873076895891),(1148,454892702644117542),(1149,1035926876180766772),(1150,1139511873076895877),(1151,69827377856604),(1152,34156176249234388490338350),(1153,76473634987712128990462130),(1154,454917442998018089),(1155,8855464076159572877366),(1156,68723033915412),(1157,62128917282848),(1158,633898146676441616215547707565),(1159,9445818464106941382829),(1160,77078319244940828349309135),(1161,1148555905367113890),(1162,68723033899040),(1163,17531343052985563626119172),(1164,68727664943149),(1165,62125158744072),(1166,279808000370424894123485380652),(1167,6778749010),(1168,114905475416096),(1169,130300517498972),(1170,604184865318429912086009036892),(1171,218254266122244),(1172,50581091942420),(1173,122058341351574),(1174,4698177577),(1175,125356405727284),(1176,68725651185684),(1177,38387896282777701094899756),(1178,10133700628),(1179,125356539945014),(1180,563017029805252677),(1181,15302434981),(1182,9999974468),(1183,9002857885867559002276),(1184,8634116660276118233255),(1185,62128917102633),(1186,3691421732),(1187,53332488224785),(1188,67623992074260),(1189,8389361717),(1190,810740300292784168),(1191,62128917102660),(1192,68726725246996),(1193,563009333827764284),(1194,1053946228801650850),(1195,68725651431484),(1196,68725651308604),(1197,6778650694),(1198,140202498285778),(1199,62129185759302),(1200,37386952409108),(1201,92370050818182),(1202,3468393257657849970692),(1203,3557179428),(1204,8707709976289488437393),(1205,11275468809),(1206,1148557009375445175),(1207,140204243271899),(1208,30238717313031),(1209,9003056068993060806820),(1210,13220937781),(1211,1153061709319946478),(1212,30240126844950),(1213,33853944789827131569438764),(1214,563017031214735452),(1215,29139205685253),(1216,454892702174330888),(1217,7674638263316085088398),(1218,68725651243059),(1219,29139205799955),(1220,55528894308390),(1221,5172611207365368985342241506926754),(1222,594278926303732231058777817224),(1223,9999974482),(1224,113260906021007),(1225,32988100558865),(1227,8855473082259450224692),(1228,3221561382),(1229,495452589698629654),(1230,604186074244114431924260602004),(1231,999912928475087002),(1232,7674638264415596716168),(1233,572024230469492830),(1234,8117414164280642797713),(1235,631419243840446821342454792354),(1236,74357239914028594649227462),(1237,972895730301067411),(1238,6778290196),(1239,1153061709118619873),(1240,9003074083391569952837),(1241,60480052568102),(1242,828761847171096613),(1243,1144046262788087982),(1244,8117414164280978440340),(1245,8389492827),(1246,9076622340864583401492),(1247,69827377725473),(1248,67627347927110),(1249,50583038468167),(1250,77380144799408473029337248),(1251,563017031214735420),(1252,633893310382543038134226657313),(1253,563012082606833700),(1254,62126970511368),(1255,77380587354615461377097796),(1256,31131795439656287464644612),(1257,131398552535110),(1258,121504558719036),(1259,110016271317446433922424869),(1260,9445872513900345041084),(1261,137451571470514),(1262,846777897163235461),(1263,846777897162416149),(1264,9445872513900143747260),(1265,6778667028),(1266,56630687973398),(1267,999895335282327687),(1268,572025879736934494),(1269,609139043659283615057878253734),(1270,1022420481855627428),(1271,1022418282630906004),(1272,9408911461862038323366),(1273,8892371100950437871782),(1274,73752924623199418436657316),(1275,43985028849681),(1276,62129655119889),(1277,999895335282327697),(1278,4026900497),(1279,8449437547608159715461),(1280,9076874545743393079471),(1281,5192928284428055190603983178080418),(1282,1040432681274744982),(1283,9408852906269715611798),(1284,101167351906343),(1285,572019282331623472),(1286,1148555360443547759),(1287,131951059410985),(1288,74357940935336641697374386),(1289,8191183131675536392342),(1290,72846082459336082153635976),(1291,8117414159882596286597),(1292,56631627399206),(1293,9335151509363249086587),(1294,1148555359906676951),(1295,508963389318750249),(1296,9076870068535266418886),(1297,77380661402831873436385442),(1298,42540468488704677714836320578067284070),(1299,1153061708849987707),(1300,77380661380308377741394082),(1301,9261364533069014925476),(1302,77380587570812985120686244),(1303,77380661402821424854696098),(1304,139653278580805),(1305,633902377326298265033976938658),(1306,9408924972107674493094),(1308,9408974522152426143966),(1309,454896551270432809),(1310,563012082606710825),(1311,7584096348),(1312,6493974569610130817105),(1313,9002857885867424759941),(1314,604183656060397776692957151380),(1315,563009333827960868),(1316,373841655125557252),(1317,62128917086216),(1318,62128917159968),(1319,139103993339956),(1320,563000534983155732),(1321,31131979875570177766735876),(1322,1153061709319946462),(1323,9002857884217284788372),(1324,218256749289476),(1325,2751725588),(1326,495452590436704297),(1328,3025513740362999562259),(1329,495452590638030889),(1330,3173083187703512612868),(1331,137451571470517),(1332,33853944789827131569438781),(1333,609139043659274608960014188710),(1334,62126433837088),(1335,14905518706793661481010),(1336,56631627259945),(1337,14429888659),(1338,184667377475059719),(1339,37480722248671019093557292),(1340,6174760980),(1341,15053047628335000698926),(1342,7248584796),(1343,1026940575633997924),(1344,6510305348),(1345,108312969494662),(1346,69825498669088),(1347,9445872508951536083125),(1348,1153061709319749847),(1349,9445872510600199241915),(1350,4501460462632102674469),(1351,1080994217999442092),(1352,62129655382057),(1353,9002857884217955745829),(1354,68725651152941),(1355,53332622925856),(1356,999887088273989767),(1357,3221561380),(1358,77380587633871627382005948),(1359,972895731106496695),(1360,7674638256168252801157),(1361,26391433519112),(1362,6778650665),(1363,9076807012641851195542),(1364,1144034165945630846),(1365,68010268680583497577545748),(1366,130299712094288),(1367,999917325514842247),(1368,1008928376751702166),(1369,5369282601),(1370,508966137896763471),(1371,2751725590),(1372,563012082607079492),(1373,68725986951200),(1374,572025879736918076),(1375,37480832969667857997201452),(1376,6510116881),(1377,62129789739056),(1378,88255311515560969450618884),(1379,56627600588807),(1380,3221610537),(1381,143617668984422448746939432964),(1382,33853465129440271045066768),(1383,13429788193594314162225),(1384,9408979023553701462238),(1385,184668476852469765),(1386,1148557009375445207),(1387,9298127387684947132540),(1388,9408979023553500029150),(1389,999917878962077719),(1390,9999556640),(1391,6778748933),(1392,77077913344508114605703313),(1393,6510329948),(1394,463901001544704022),(1395,56631425687559),(1396,56631627227183),(1397,8560081976655523119113),(1398,2751725573),(1399,59380540940324),(1400,3726656676937343221764),(1401,56631426277455),(1402,2751774756),(1403,1135029716073300092),(1404,77380661380308928101482672),(1405,59380540940356),(1406,55531578957860),(1407,3320765255821505380356),(1408,1108003718115508390),(1409,118209782366374),(1410,77380587498732848476881044),(1411,307042983687456031321362907180),(1413,454917444675936324),(1414,224306882388046),(1415,222105241526313),(1416,9335151479123860553876),(1417,56631627014151),(1418,9445872497403442266260),(1419,1004420926618452022),(1420,51131921465352),(1421,90716957876292),(1422,4612140933121606918180),(1423,30239321489415),(1424,140754468692149),(1425,1148553160883421307),(1426,77380661434359820882550991),(1427,8892262985418631422092),(1428,71939609662749818444439694),(1429,1085494518219399313),(1430,9408979020803512697013),(1431,1107986125593690151),(1432,76473450268042321884119185),(1433,9445818460806795624557),(1434,309521885453413551535535833094),(1435,68725987065888),(1436,68725651497020),(1437,74357830281905344559374511),(1438,981902380337037398),(1439,1148553160883462366),(1440,454892702778335252),(1441,6174761028),(1442,626471413061316077540284399778),(1443,55530034888709),(1444,463926292258414633),(1445,67103352950408152362049574),(1446,7674638256168252850309),(1447,53332488609824),(1448,633902378211985201893505482950),(1449,1824027674583752780),(1450,1783495277937418316),(1451,1148536114828992690),(1452,5369282577),(1453,1098981675520925859),(1454,9261364504478491115668),(1455,9076798001593969074199),(1456,609136625549340423124380074134),(1457,1135007168165814326),(1458,563012082607030340),(1459,563012082607071300),(1460,72845455265533976401526924),(1461,68722698330144),(1462,609136625549358428175966994566),(1463,69823657410009289765077124),(1464,1148536114828992693),(1465,8117490733720645304465),(1466,8892267488468502978700),(1467,9445881521099734130863),(1468,6493974569610130817159),(1469,1144046262788169902),(1470,15053002578593220976646),(1471,53331616104480),(1472,12027736550504988786756),(1473,15089670863666976956420),(1474,98414478770258),(1475,179771359150084),(1476,9261373532570816012438),(1477,68726255534157),(1478,14646949005897947717636),(1479,55531914371117),(1480,463924644199129120),(1481,463901001544548359),(1482,255033179546539802133392408580),(1483,200664764760108),(1484,13355319364),(1485,9076626847213796319401),(1486,8389353540),(1487,1148538315999994054),(1488,131398552535078),(1489,68727664902197),(1490,131407076188294),(1491,119861130453143),(1492,1013430323420283030),(1493,563012083211083824),(1494,1153061709319880887),(1495,76473782561672966145056988),(1496,7584186385),(1497,9445872513900143747292),(1498,828761845627920476),(1499,563012082606833717),(1500,68727060865084),(1501,6778568712),(1502,1044961020786016365),(1503,8892375604549394137252),(1504,579421832443704351003906195496),(1505,130298906689604),(1506,131404995559591),(1507,62128917299232),(1508,62129319985231),(1509,8634058124478226169896),(1510,9371702662907501707304),(1511,7674638263316085088392),(1512,76473782561666368001245357),(1513,73753367372096930460377261),(1514,9003074085041173471396),(1515,815243901531111464),(1516,74357424237336549335089320),(1518,6174687285),(1519,572019281391935567),(1520,37480832969667857997201445),(1521,8389435483),(1522,14832672933),(1523,6778798116),(1524,7583858705),(1525,1035925232349929606),(1526,1031425481885761669),(1527,59380406452244),(1528,6778748948),(1529,68725651120160),(1530,6376087572),(1531,47834259308599),(1532,1004372544080191591),(1533,6509740052),(1534,549493036112338997),(1535,1153061708514443439),(1536,9445881505701805949078),(1537,8302034753247350751377),(1538,6912925715),(1539,76473450434700800018350225),(1540,73752924452054386326274181),(1541,9445881521099398504670),(1542,1153061708514468047),(1543,8523368657784919343254),(1544,140754603065569),(1545,140754603090127),(1546,77380587633871627650441309),(1547,1148557009375387823),(1548,9076770979996205965462),(1549,9076798002144061571207),(1550,999917878962151559),(1551,8389058613),(1552,9076838537839242788999),(1553,76473561187228334476247204),(1554,73753035317191154062360708),(1555,1153045214564942040),(1556,2147663889),(1557,74357129229057803783684231),(1558,1130525566757953671),(1559,9445746397716005175456),(1560,9003056070092773687460),(1561,8302025743848535875744),(1562,1013431976446263501),(1563,7584202769),(1564,1135039063399170237),(1565,9076798003793396162695),(1566,62129789599785),(1567,8892253978219376681096),(1568,1153061709319749815),(1569,999917878962077879),(1570,128108541542441),(1571,77380661380308926557970608),(1572,9076798003793396162710),(1573,1108005919353659542),(1574,626473226745130336672335659056),(1575,9335137994716412084412),(1576,968374537145335958),(1577,1148557009375502556),(1578,1148555359906676919),(1579,8523224525002509721750),(1580,9335178535360133562461),(1581,8449437547608159846548),(1582,8449437548707872800916),(1583,37782252628212985899728942),(1584,14647174191377277050886),(1585,1013431975304937607),(1586,1476550664),(1587,1148518522240155798),(1588,9002857885317668872340),(1589,1031424932129874068),(1590,77077913385017968378003601),(1591,16624574892287797841936388),(1592,1144046262788145329),(1593,1040432681274720422),(1594,5839044630),(1595,9408911461862038323398),(1596,1837528577726980174),(1597,88859848212345678522023942),(1598,29319771904421380357472300),(1599,68725986852924),(1600,47832446959624),(1601,2535603286540910613948541442342918),(1602,563017029805056045),(1603,73752924623204367514050724),(1604,563000534513369133),(1605,131957436235919),(1606,391858251249369095),(1607,77078356151936474907336882),(1608,563003835598651442),(1609,9445872508950931742893),(1610,9335097462319832539309),(1611,10846928735012546469897),(1612,4649011904371877331020),(1613,62129185767501),(1615,9076798003793328914582),(1616,9408839397120100843670),(1617,68727664689229),(1618,13503584176538181550119),(1619,52232104493064),(1620,10773348927599706152964),(1621,14315123789751604518916),(1622,1080943081916432416),(1623,9408965512754148130991),(1624,110016824881920224040419396),(1625,6308945975),(1626,9335178535360133865660),(1627,9408852905719624155286),(1628,9445818456959444689056),(1629,62127776063527),(1630,307043285955912527111399260236),(1632,68727664771117),(1633,69826371084375),(1634,8302034716959037333646),(1635,38386900045993434027507756),(1636,4027015221),(1637,8634089656273022886021),(1638,1148557008301703351),(1639,53332622811168),(1640,2140029502323630850052),(1641,56631425810439),(1642,609138438975003848568770707606),(1643,9076870067985376010409),(1644,1134986279256858705),(1645,247606143699950350403966746630),(1646,17531416839961858464342022),(1647,1008926177124515936),(1648,3320765255821304053764),(1649,222105040199721),(1650,1819487238497837088),(1651,495452587550883862),(1652,999917878961954963),(1653,414368553207504933),(1654,68726725271643),(1655,1067474069577007252),(1656,8707908163811694452869),(1657,572024230469533775),(1658,69824827506767),(1659,26296350424624751068839956),(1660,55528894382125),(1661,9002857885317668872356),(1662,8560329705974398263431),(1663,1783478785128718412),(1664,3320765251973013356548),(1665,2878034386455107780612),(1666,1153060608667295932),(1667,1058472919314129065),(1668,2140070035821533782020),(1669,9076870067985174806567),(1670,1071983720276615337),(1671,1153050709840371805),(1672,30238717411347),(1673,74357830308926942525276326),(1674,454892702644117512),(1675,9076870068535266394247),(1676,828761845627920481),(1677,609138438938087858917432672390),(1678,463901001410486280),(1679,51683221233697),(1680,2140043011473245519876),(1681,3556950024),(1682,25993897608793307228454916),(1683,224855966539780),(1684,309519165997544756920166334510),(1685,1153061709118554343),(1686,414374051302244358),(1688,13691822229),(1689,391851654179504150),(1691,14647264289761727758386),(1692,5839044663),(1694,3394552232119497703428),(1695,32989308690468),(1696,463926292795170823),(1697,140204243247199),(1698,122055858200718),(1699,17047576631),(1700,1107986125593821207),(1701,11207573545),(1703,572024229798355023),(1704,129208120229943),(1705,1153061709118554295),(1706,56631426146372),(1709,55528357437448),(1710,1035941177348726927),(1711,1107986675685302438),(1713,22542404558856),(1715,56628540211241),(1716,10773132750418941878293),(1719,101717107957928)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749052,get4 s2749052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x335c1ba895f1075 0xa1c081859b1a0e 0x1f860768a4e8f37 0x1d3e390874f0971) (w 0x81243bc19309b2 0x8162cd859f0d96 0x1c6443c83cb10ed 0x81442784d70fc2)) (q (w 0x64c265884d1062 0x21de1e5874e840b 0x2fd438c887907e2 0x21340c987e118ea) (w 0x81440381011062 0x20c41a680a6840b 0xb0c015880e9127 0xd2413e87f5118a))) (q (q (w 0xa1c0538341076a 0x1f8410b884f0206 0x352053c667109a 0x196417b82ad10da) (w 0x3dc05340d58cce 0x1f8409081270086 0x8144128893109a 0x85c6a340a79062)) (q (w 0x20c44268205104a 0x350a053c0a7100e 0x816269884f0cc2 0x2094081833301a9) (w 0x1c5a06ac193040a 0x2d4c18b82751992 0x12c4687872d0c1e 0x5a40c984a90a0e)))) (q (q (q (w 0xa1c30186b10daa 0xac52442178a0a 0x116c22f8929083e 0x13542ea82170a2a) (w 0x2094333879b1086 0x49c0218193040a 0x3543fa80ed0242 0x145206ac28702d2)) (q (w 0x199c36342178962 0x81406a8825109e 0x64c265859b0b3e 0x3ac023892681ab) (w 0x21c45fb812501ca 0x64c2208cff0202 0x107e2548a3e840b 0x354403820508cd))) (q (q (w 0x3561438169149a 0x81630583f709c1 0x29e05380d51099 0x40402380451a65) (w 0xe0c683884281ab 0x3ac63a86e906ea 0x167e081811901ca 0x167c43c84a9185d)) (q (w 0x136426b8ca3075a 0xe6c42786d10cda 0x1a1c0c984cb0c06 0x20942208287014e) (w 0xd6c2c8459f82c6 0x122c6768b430b46 0x16742cc822d0456 0xa1c05381930206))))) (q (q (q (q (w 0x1b743168c8c8457 0x137c64c87551946 0x2fdc1f880a7067e 0x3ac07281930882) (w 0xc1c095422d8456 0x1be437482a9019e 0x12dc06a8023075a 0x8b438c88791902)) (q (w 0x201c0808bf707e2 0x110441881930b3e 0x8b641280a70456 0x115c38181990aa9) (w 0x136448c868f075a 0x64c08181e70cda 0xa1c05385a301d6 0x20ec45d822b07ea))) (q (q (w 0x1fd408180e118d6 0x2a5438b42a9814e 0x182c308867104be 0x16142d48ca3096e) (w 0x35437289270e76 0x4045fb812507e2 0x39407582a9100e 0x1fd411584410326)) (q (w 0x213a154c287014e 0x249c39d839b09b2 0x201c07d80ff0046 0x21c40908127096e) (w 0x8b4154871910f2 0x209441881930456 0x1c1a115c7f5014e 0xd34307422d8e1e)))) (q (q (q (w 0x1a5a154c3ed07ee 0x16a41a5834d0af2 0xfc41fb899a860f 0x132c6a88c991086) (w 0xfd62cf88308737 0xe6c0e3866f1905 0x354418380e31086 0xcfc154881b05c6)) (q (w 0xfd440382a10202 0x20940c984cb0642 0xaa61158287014e 0x16a434783c70c15) (w 0x9d40768cf6860f 0x29c412832106a2 0x8ae154822b050e 0x40c33381130769))) (q (q (w 0xaa410688068553 0xfc41cf420d8456 0xfd61ad839b87da 0xfea2bcc5a30c15) (w 0x18c40cd884315e6 0xafc161866719ae 0x3b43a08365100e 0x122c41d85a910c6)) (q (w 0x246443e89c70d22 0x40c0f3859b0642 0x8343fa822b0326 0x40e14380a70cda) (w 0x213a106c22d0395 0x20c41158103077e 0x64c26984668207 0x134c41282a9100e)))))) (q (q (q (q (q (w 0x1b0a115c1030326 0x132c301859b0dae 0xa1c05385050d0e 0x64c081822b109e) (w 0x8ae19d87168327 0xa1e5a9822d8682 0x40c0c981f90fe9 0x110465140a7814e)) (q (w 0x64e314856c8207 0x31f2154c5d51346 0x106c28a43bf895a 0x71c0824467896a) (w 0x96412f856c820b 0x16660e18cd28b23 0x63c1b187af1209 0x167611f86108b37))) (q (q (w 0x11622cfc3631115 0x3bc49346f98732 0x1e6e02681f48e5b 0x1f861fb83ed0c1d) (w 0x1fd607980f10ec9 0x6409686830629 0x2743b18955045e 0x1e9415680990136)) (q (w 0x13cc6664807814e 0x20c601581f6904b 0x295241dc3f108d1 0x8e438b48438d96) (w 0x7dc37282590602 0x46c07f835103ea 0xe0c234484d8232 0x1842427cd270dd2)))) (q (q (q (w 0x31d2436c5850b52 0x70c1c181f50086 0x15c13381e28707 0x21c60b78c6702be) (w 0x153a445c3050e29 0x1cec1b4845918f2 0x217423483f1092a 0x3940758441109a)) (q (w 0x1b94493888b0c6a 0x3940758441109e 0x27621c1c53d0706 0x125a449c6cf0666) (w 0x2c2c22c430b8616 0xfcc2f4490586d2 0x2bbc0f489b31432 0x2ba43b7877b159e))) (q (q (w 0x9dc42786e50456 0x26ca115cd4104e2 0x1cec46b81e907ee 0x1c9c22b84af0aa6) (w 0x9c413b84410e2e 0x3ac49386e50a7a 0x131458a41e981ca 0xc1431a495f8d9e)) (q (w 0x110437287170ce2 0x18d2182c0e501d6 0x13cc4384995891e 0x27661f9888e90e3) (w 0x30bc45984f11795 0x5bc36783331642 0x1d4c25c4a37814e 0x11a42328d2717ea))))) (q (q (q (q (w 0x110422d845d0796 0x297e1d584b8949f 0x2b82567c44113c5 0xc141154ae989e6) (w 0xe0c140827704e2 0x110429e8d41120a 0x2b3c07280eb0572 0x11a4032879a8457)) (q (w 0x7321c1cd270dd2 0x1e6e08d81f504b2 0xeb4383848b10ba 0x24b41be83770dba) (w 0x2a941b1891f053a 0x39407584410706 0x2c2636686c2920b 0x18a42a4831b0d21))) (q (q (w 0x734182871303e6 0x3fc49386dd0e0e 0x9dc07280eb0236 0x12bc393454984e2) (w 0x2ce258ac73b0e26 0x1d242144bcb895e 0x24b41be83770dd2 0x3ac5528363053a)) (q (w 0x241413f860301ca 0x33342a488508e93 0x20cc404885309e6 0x213458782810676) (w 0x3ac42e80ff0dca 0x3334429490581ca 0x8b4419880910a2 0x1b94383879b0502)))) (q (q (q (w 0x46c07f8d5b0dba 0x122c57f479b8996 0x2a9448f837d053a 0x2f6e1f880eb0882) (w 0x11043cd8c7d88d2 0x1d2448280e501d6 0x21323cdcacf0456 0x152607280eb0a92)) (q (w 0xe0c640cbe30759 0x22ec07280eb0882 0x1941a681249907 0x9dc1388b15124e) (w 0x152423483f11906 0x3ac220879b1176 0x8ac3a4890501ca 0x12ac39d422b959e))) (q (q (w 0x1194667851107d6 0x14523a4c4410a26 0x33fc586879b853a 0x349c493874909a2) (w 0x2adc482c16901fe 0x394075822b02d2 0x2c543f2422b959e 0x291210fc21d043e)) (q (w 0x291632c8333098a 0x21c00784c302a1 0x27409681310ec6 0x13cc3c5815f02b6) (w 0x77c12e87e7015e 0xbd438b8085045a 0xd4418b83010646 0x216053816f0cca))))))) (q (q (q (q (q (q (w 0x110423283771901 0x118c6538c80815f 0x29143f288bb015e 0x151408d8d2702de) (w 0x8ac56780eb01c2 0x9760b78a44815f 0x1a4258ac6e91901 0xdf458a4c818b5e)) (q (w 0xfc412e87e51176 0x1f6c057885d08d2 0x3ac07085450882 0x2be1158acf01ca) (w 0x2c341d6836908b1 0x11c26884cd0dd2 0x2414092885d08d2 0x3ac07280af02d2))) (q (q (w 0x2b3a057c441159e 0x21742208bf717b6 0x9743f2422b8202 0x2c341d687db1176) (w 0x1514374891f0916 0x21742208bf707e2 0x39407580e10202 0xdf4057822b159e)) (q (w 0x2be22080af17ee 0xc2e316830b0e29 0x7cc0fb82530399 0x1d2c1f8871c920b) (w 0xf2c5fa84b9149e 0x293e220845b08ba 0x13440908d271619 0x2c56220845b0a12)))) (q (q (q (w 0x349c37480650245 0x11a402681f297b7 0x2aca641c0ff00ca 0x1c5264ec3f107da) (w 0x241431a819d043a 0x25943838701091e 0x1b9439e807706ee 0x3ec0808d270dba)) (q (w 0x329e1e5846501fe 0x32fe356866b0d71 0x214c543c6cf150d 0x329a67bc841106e) (w 0x319a683c37b06ca 0x343e4058855055a 0x1172697c6710d21 0x119415c845b1a0e))) (q (q (w 0x732683c85d0882 0x32a40ce81f50436 0x2c3c42641cd920a 0x3fc3728d358676) (w 0x86c1a34d3b81f6 0x73210ec19d043a 0x1c1c380834786f6 0x3ac08d86dd0dca)) (q (w 0x40405782b91a0e 0x119442e80ff01f6 0xdec6534d078882 0xfb41d64ca788ca) (w 0x35062318d271566 0x2bb4011802b1ac5 0x2fd41e58d411a87 0x341c220845b08ba))))) (q (q (q (q (w 0x115c1d04d478b26 0x2c3a6a6c4630236 0x35346834d518676 0xa042144d4d9a8e) (w 0x2acc10e81f704fe 0x350467f83ab09ae 0x1d14394892708c6 0x3fc36e86e50e02)) (q (w 0x137a10ec2b90202 0x1b7437287551a6a 0xea41e2851501fe 0x353422c821d074e) (w 0x3ac68380af0882 0x351c08d811901ca 0x11641e28514843b 0x32a46414729961a))) (q (q (w 0x34d638183830dd2 0x39469a884b0759 0xfc415c80af01d6 0x122c220821d08d2) (w 0x35366a384571a0e 0x1b9438387010399 0x1dc1bd837d0dba 0xd741d641cd88d2)) (q (w 0x3ac07281cc9aaf 0x135c6ab41cd8882 0x355e220846907e2 0x1a5432c865b0d89) (w 0x61c11d823905ae 0xa9c38b8b0f03ee 0x229431a81b9053e 0xdec1be873d0dca)))) (q (q (q (w 0x355c26f849500ee 0x3840e682dd05f6 0x1d74683846907e2 0x3ac072821d1a6a) (w 0x116415c80af1a8e 0x2ada34ac4411a9a 0x87610e869502d2 0x1a560f98ca903e9)) (q (w 0xdec25c873d1329 0x349c37287530e2a 0x3fc07d81010796 0x23c403815e9a0f) (w 0x201e16c8151035a 0xae422083651a0d 0x18d42b385e69a0f 0x1bcc3b982ab1232))) (q (q (w 0xfcc12f836b075a 0x341c33684af111e 0xf2c05782b90676 0x1104232845b08ba) (w 0x217407f80fb0202 0x255460487628557 0x77c0ed812d17ae 0x319c279887102b6)) (q (w 0x1e940b782ab0fce 0x3dc05787dd0cb6 0x217408087d5055a 0x5a4053821d0fb6) (w 0x11742328399024e 0x4b45e042ab8882 0x56c0ef84330262 0x1cc63388710f16)))))) (q (q (q (q (q (w 0x12141d187e71556 0xeb41f483ed09b2 0x11741e584611a4e 0x2fd4265844108b6) (w 0xaac23180f702de 0x87408087d5055a 0x196c403436b814e 0xd941b54567855a)) (q (w 0x48a1b5c44108ba 0x49a403c4690732 0x2c542848aab8046 0x2c56220845d08b6) (w 0x201c58a836b0fb5 0x874220845d0556 0xdae403845c8557 0x20943f348078882))) (q (q (w 0x18d433786730fca 0xddc39e83ad0616 0xae422b837b06ba 0x110423286e50faa) (w 0x123c44586348617 0xe9439e83c7075a 0xc2c22c837b06ee 0x1b9415c844108ca)) (q (w 0x159c04b430b8fb6 0xb640a881b1035a 0x23fc3f284c50666 0xea41e183cd09be) (w 0x5bc156865b074e 0x2122b3c4cb0fb6 0x33b443885b304ea 0x1f9c3938b351982)))) (q (q (q (w 0x131424a84d70fca 0x10441f68531075a 0x115c2b383a3090a 0x3843ee844108c2) (w 0xab43b7875d0dca 0x1f6c0b786d90dda 0xc2c23183a10996 0x33fa042c7d501ee)) (q (w 0x2143a484d10e52 0x46408d8d27124e 0x2bc220810101fe 0x87415580e501d6) (w 0x1c54412821e810b 0x125426b86350fce 0x1ba4493873f075a 0x1f541bd837d0dca))) (q (q (w 0x2cd210fc3f10882 0xccc4aa87e504a2 0x18d414f82a705aa 0x1ba439f83ad092a) (w 0xbec1bd837d0dca 0xae4220821f05ba 0xfc43ee865b0f4a 0x11a442e835d014e)) (q (w 0x2bc22b87db0882 0xaac07280eb01c2 0x1ba210fc21d010a 0x11a41f883ad06fa) (w 0x10b4207430b8916 0x8bc2e9809f002a 0x4bc04b860b0ec6 0x5443f18131025a))))) (q (q (q (q (w 0x6b40b78a370296 0x1f941998a570362 0xf0c25b83c7079e 0x87c22c84a90616) (w 0x196c3d284610fb6 0x3ac07080af0fba 0x217426582ab01ca 0x1104042846906ea)) (q (w 0xeb2057c0a7043a 0x49402386e90e52 0x3ac0578169099a 0x11a41f882ab01ca) (w 0x216042885d0882 0xb0a057c88d0ff5 0x2c3c564421d8d1a 0x123c31a82a30e2e))) (q (q (w 0x1cfc5ed87530972 0xdec48281890dca 0x3ec1cc86dd0e0e 0x4041e5846501fe) (w 0x217422e845b194e 0x12bc4b2421f8882 0x11945678377043e 0x110422d845d0796)) (q (w 0x1fbc41287fa843f 0x87a155c7e90ff2 0x87e220845d1a86 0x213436682810fed) (w 0x1fec323864d135e 0x1fa43f78d3b015e 0xbf410f80ed01d6 0x217407d810101ee)))) (q (q (q (w 0xd9422e40af810a 0x3504403421f81d6 0x116c22e83cb17ea 0x8b2185c0af0882) (w 0x46c37282ab1ab6 0x8ac07680e501fe 0x21322b3c44118fa 0x39407f854903d2)) (q (w 0x1c520f4c8bb0456 0x18d464185498dca 0x116439385470a9a 0x1104245849519da) (w 0x9dc11684de8e2b 0x1c8439b83830eae 0x11a41f88715075a 0x8ac2b388bb03d2))) (q (q (w 0x7a607680e50882 0xa043c68c070fed 0x13140b7884d04fe 0x1162115c7ef0ff2) (w 0x7a40e643839096 0x3b407284cb0456 0x355c1c183ac8457 0x2fdc1f8810109ae)) (q (w 0x5bc61743838882 0x1b2c3f784cb0acf 0x131411583830ff6 0x34d43f784610ff2) (w 0x110407280ed03d2 0x19b408183ac8457 0x21321c1c4d709b2 0x33042d981cd0502)))))))) (q (q (q (q (q (q (q (w 0xea4245849519da 0x3940768d350ede 0x327426f41cd8882 0x8ac1c1875d039a) (w 0x110407281e91a6a 0xc2c0768085015e 0x2cd40dc88a4839b 0x122c24a872706fa)) (q (w 0x4045fb83f109be 0x1d741158383039a 0x3b405781e91a6a 0x110418580e5010a) (w 0x2bc220821e815f 0x21741b18ca6815f 0x736220845b08ba 0x7360e6816915d9))) (q (q (w 0x349c1d683eb0a25 0x11940e680eb0232 0x21aa0f4c85d0882 0x2a5c0f4821f86d2) (w 0x110442e81cd0232 0x1b943838701068e 0x734075811b0dba 0x217407f80fb0202)) (q (w 0x49a0e6c44108ca 0x11740f4c39902d2 0x110423281cd01da 0x1940b48124839b) (w 0x33fc1d689271a4e 0x39407584cd09a2 0x110410f81cd162a 0x8ae0b48514843f)))) (q (q (q (w 0x2c3422c830b878a 0x39410f8d35075a 0x13442208b1501d6 0x87e05781cd099a) (w 0x87c1a3c0ed1629 0xb0a057c0af039a 0x24220cac31f032a 0x209444687e5053e)) (q (w 0x87e372822c839b 0xdec11887910fbd 0x3ec07b86e5045a 0x29c08087d501fe) (w 0x1c861a582c28e2b 0xe6409387150056 0x117417e81cd0fce 0x110423287d301da))) (q (q (w 0x217408087d501ee 0x2bc3ed80af010a 0xb0c19084b88e2b 0x1c74693874b0056) (w 0x7343f384d9075a 0x201c07b81010faa 0x116c22e83cb05fa 0x1c545fa87db0882)) (q (w 0x21405787d301da 0x2c540f48464839b 0x1f4c076845d039a 0x2162208085015e) (w 0x25da0e6c3231901 0x30ba0f4c65d0bf2 0x21dc22d47158d9a 0x1c0c39e472988ba))))) (q (q (q (q (w 0x212e0ce81f08e93 0x3382426c31b1a5d 0x182a445c36506ee 0x318438948a58b6e) (w 0x20c60118830946f 0x160a54bca090551 0x19041774ac983be 0x2c142d08b1a959f)) (q (w 0x7c5694b1b8d56 0x2b4e36588c6803f 0xe925e0c6791002 0x1b3c58d4bdb959a) (w 0x20dc4298cf70666 0x2ba60b98ae89813 0x182a630c7071209 0xb0a63ec3eb07e6))) (q (q (w 0x7da640c189063e 0x15144974c83846e 0x1eae1b187aa993b 0x1822b1c1890ac5) (w 0x150463b40618132 0x1c72653c5890bda 0xf2c25c874b06ee 0x9e4139871286ef)) (q (w 0x12dc257873a84f3 0x3386262882c8e97 0x297a67bc31d1a7d 0xc0c33b4a5f874e) (w 0x634448448f891e 0xc2431a467781de 0x341e316868e99ff 0x19e45d98c411011)))) (q (q (q (w 0x1b2c36488329a6b 0x78a69acd351a77 0x21a45164d3f80ae 0x313c3678a2d862e) (w 0xc5c4344d418b72 0x16e451688a690d3 0xd741be888a945b 0x57c20686c69a87)) (q (w 0x21de43b845c9a8f 0x1f8424586f10e9d 0x60c0c082ec8de3 0x34ae2f68d2a9a9b) (w 0x355e57e848b0971 0x19742a085ed1a25 0x35660e085709a27 0x35863f786cf0fed))) (q (q (w 0x1ace35985d514dd 0x29be40086cf1011 0x1b0a6b1c5890ab1 0x358a6b2cd590ba6) (w 0x1fdc32b8d638a82 0x12063f887f30902 0x1e42117c0a7045d 0x29c1964791814e)) (q (w 0x25560538954865b 0x21d246dc0a711b5 0x29c46e4875814e 0x280e0538a0291bb) (w 0x52007c0a7001d 0x29c00c4015814e 0x262e053898a8033 0x2d12636c0a718d9)))))) (q (q (q (q (q (w 0x29c6654b45814e 0x29e05389409997 0x6724a0c3c7073d 0x344c3e04d6b8476) (w 0x6043de87d10f92 0x35c611f85b29adb 0x1c5a6b9c00f0f09 0x79c0574d75867a)) (q (w 0x291c4da8696815f 0x152431a49b58b46 0x35de220891e948f 0x17326bcc48b1931) (w 0x2cb435683e519de 0x643bf4d7b82a2 0x257c4044d7d801e 0x360600c87709aff))) (q (q (w 0xccc33c86591af5 0x6400a87809af7 0x2f743fd4d83801e 0x2ad61f68ab49b0b) (w 0x361e2d18ced1932 0x646b9c0151ae5 0x68c2de855a9b13 0x316c3de4d8b8b1e)) (q (w 0x157262dc18302fe 0x163c0d18d8d8b7a 0x1f5e18b87d69b1f 0x69c32d82d113de) (w 0xe9c1d484de9b23 0x3c00c87629b27 0x227e31b889e9b2b 0x11043f980e5109d)))) (q (q (q (w 0x1c9c5f987169b2f 0x18b445f855c9b33 0x22fe34b86930b42 0x66a6cdc33d1b31) (w 0x9541a84d9d8a9a 0xc8434b4d9f9b32 0x368e3f4880b1b43 0x11a26d2c34b0d2d)) (q (w 0x349c09286e9008e 0x369e220816901ca 0xa426684d1075a 0x200a266c44108b2) (w 0x36926c8c80b1b22 0x36962208459079a 0x13326d4c62d0579 0x21e422084590616))) (q (q (w 0x133617b80848617 0x1be622086f908d1 0x366a6d5c3f117ed 0xe9c26f8da50eb2) (w 0x46c1d14d9b8752 0x32641f883ed08d2 0x369643c830b0882 0x200c0d3865b1339)) (q (w 0x2f2c2d083171aee 0x21e40708da519da 0x214220845906b6 0x36ae2208daa933b) (w 0x1be46d6c34b0249 0x36ac64c8bcb0202 0xd74185899d0df3 0x30c24cec44108b2))))) (q (q (q (q (w 0xdec4238c318b16 0x35dc41f81a70cb6 0x1f945fb845906b6 0x11044ce880b015e) (w 0x3c00a8d80933b 0x15ac2c588049b03 0x200c1f883f70aba 0xaf40c3854d1932)) (q (w 0x1a4c5e5862d0c52 0x1fa46d183210b42 0xd6c18580af0faa 0x1be4220899d08b2) (w 0x366c6d146f98616 0x116418586f9079a 0x1c5a37cc441133a 0x1fe26cdc319063e))) (q (q (w 0x267422d86f901da 0x182c41e46f98882 0x28cc36386cd0ba6 0x198418b82d1033e) (w 0x210441686970cd6 0xf141e6810318b6 0x2146358da506d2 0x21e4070830b0996)) (q (w 0x1334156844108b2 0x11c6d6499d8df2 0x18d42a480ff08d2 0x116401487270a8e) (w 0x39434982b90882 0x4243b2454790f2 0x151c420888d021e 0xb4416e8085034a)))) (q (q (q (w 0x1a4c18b82d50cb6 0xab443c80e1099a 0x1be44ce849519da 0x267607687ee8a8f) (w 0x1fcc0ea8a3505e9 0x15e444180f70fee 0xfc41f683f708d2 0xc2c1b480ed1932)) (q (w 0x1984042887908b2 0x1be422085471b0a 0x28d63ae8d929467 0x364e1ba88171b2e) (w 0x364c2348d271469 0x36941e68da10fe2 0xa437c830b1466 0x151c43c844108b2))) (q (q (w 0x327422c4a33810a 0x151c43c80ed0882 0x205c4f287f2946b 0x1fc4220837508c6) (w 0x1cfc12c8570993b 0x16cc1d186350c0a 0x1dbc3728549166a 0x11a4693811b01fe)) (q (w 0x3940768a35193a 0xea424a8ced1982 0x1be416e80851466 0x110422c80290e4e) (w 0x1a4a2a3c54710f2 0x255442d4a339b52 0x43c08481cf0ee2 0x19844468d4d05da))))))) (q (q (q (q (q (q (w 0x2bc3f28a35855a 0x1be4266854710aa 0x1be45ee87f88df3 0x11622a3c4410a8e) (w 0x2e1237cc4411a86 0xdec16c86e50e7e 0x20b40d3833306fa 0x19e424a8ad30cb2)) (q (w 0x2fdc37c844117ee 0x38418585471782 0x116422d80e50052 0x27940e546f98882) (w 0xb8c372833d0e16 0xccc16c829f191a 0x20344208101034e 0xa407286f90cb2))) (q (q (w 0x35dc22d845901c2 0x2142a380af0882 0x116c07088b48df3 0x151c22086f9099a) (w 0x60c0bf82d68df3 0x279607687f68e17 0x159a569c16f0a69 0x132c23084c50d96)) (q (w 0x116c6c2830b133a 0xc2e2a384410df2 0x1ab4046808f0b99 0x1974657454782a2) (w 0x182c13a85ea8df3 0x49406a8afe966b 0x3ac6d340d581d6 0xc2c2688b0d170b)))) (q (q (q (w 0x74c1764c8d962a 0x67c0d385cd0762 0x2cb467d86ad16b6 0xab419988f711fa) (w 0x28d432c86790cc2 0x23c00a877e8b9b 0x326247bc78f010e 0x115c25b848b0736)) (q (w 0x24c6be4b2d8616 0x279c1174c9d8efe 0x32740098015012a 0x544097812d0262) (w 0xa143f049e78296 0x1b3404d88090f1e 0x32be2658c0102be 0x8441018099071d))) (q (q (w 0x1e3c2b089ed0b16 0xa1432d81a70aba 0x182c3f088030b42 0x1dfc38a88091b0e) (w 0x25544f380f101e6 0x20040b78caf0f5a 0xfdc1f683e90996 0x2cb422e835b17ee)) (q (w 0x32641f88c7501ee 0x122c254844108c2 0xe3e18584b7010a 0x213c4288b350de1) (w 0x1d5c3ae87150ec2 0x132c23084df02de 0xf1c1e788350952 0x3ac072848b0e9e))))) (q (q (q (q (w 0xfc43a783cb08ba 0x11041c7880b1a72 0x2f041c7c30b0916 0x39442785ea93cf) (w 0x11743b0825701d6 0x1d5c3ae860b0de2 0x1d3c26f83c70796 0x34ec69c85a107e2)) (q (w 0x110419988ad0d5a 0x3234185848b0952 0x279c32c86790d0e 0x30c212bcc8d071e) (w 0x31d21c7c65b034e 0x223407b8c9907e2 0x133418584b70916 0x1d5e12b8c8d055a))) (q (q (w 0x1d5c04284cd0b99 0x95e12b830b0952 0x122c25984b71931 0x34e41f8830b0b9b) (w 0x12c406a8b148eaf 0xfc4080848b0a12 0x5bc3f740d59a72 0x1bc2284c30b01aa)) (q (w 0x30ba3aec0d5050a 0x3543f786cb0a12 0x132c23087570ff2 0x142612b830b0952) (w 0x2c523b0c09b016d 0x13462688b0d170a 0x2a82427cd790615 0x2643c2807b1996)))) (q (q (q (w 0x56c0af812d0262 0x9bc14280f70f1a 0x213c1f887e108d2 0x11840b787150fee) (w 0x1f4c25484cb0882 0x12dc64687ef015e 0x23ea4f3c2570616 0xaaa4f6c375102e)) (q (w 0x95c2848c8d13ce 0x15ac0ea882e84af 0xafc14f863118ce 0xfdc23480f70642) (w 0x1d5c40085cd07e2 0x95c15c8441133a 0xc2c25980af0fb6 0xa2c148822e8a13))) (q (q (w 0xd1e1a382568b9b 0x1bc24f3c101100d 0x49c1618d35069e 0xdb4011802b105a) (w 0x20d425484cb149e 0x26744f3844108ba 0x95c15c830b068e 0x4bc11743478a12)) (q (w 0xcb40a8814b011a 0x8ec37d819a8a13 0xac34886d90a9a 0x1d0415f82c30c5a) (w 0x2bc07680ff01f6 0xfc41908c75162b 0x141412b848b1932 0x2cb618584b7068e)))))) (q (q (q (q (q (w 0x8c0158721024d 0x2cb4076845d149e 0xd1c28282570882 0x196c0d38cfa84af) (w 0x21245048570868f 0xfdc23480f718ae 0x31ea596c2ad07e2 0x2cb464c4b358a7a)) (q (w 0x122c22087fb099a 0x12cc25b80af0fce 0x323612b880d0616 0x20ea657c8171091) (w 0x12cc220884f162a 0x3234190830b096e 0x38443b47578eae 0x122c22088b5165a))) (q (q (w 0x215405787e70616 0x203426682570eae 0x20ee185825709a2 0x35041a786f110a5) (w 0xac42081270586 0x12a4527836d0046 0x134441b875710aa 0x11741ad82570616)) (q (w 0x20ec3fd844101da 0x69c2a344d184ae 0xccc16a82d10c9a 0x10436e483b8cb2) (w 0x137c09687550eea 0x5cc0a8814b010e 0xccc604875d0f42 0x3ac07280ed0ff6)))) (q (q (q (w 0xfc44f380e108ae 0x12a406a8d39106e 0x1d5c42a830b0916 0x202a06ac4d104ae) (w 0x347c2884257946a 0x349c555845c8617 0x2c32268c441170a 0x5a4268851307d6)) (q (w 0x1104185885d08ca 0x350c22e430b81aa 0x1fbc635882c8eaf 0x213e156888c8ebb) (w 0x2f024f3c0f71002 0x279c0428257104a 0x23043d6425790ba 0x20223d6c1830302))) (q (q (w 0x213c3438d91136a 0x21e407080850d9a 0x279c220845906b6 0x28ba460c85d01ee) (w 0x13cc44f82d1033e 0x36646cf8251062e 0x1b9407080851a3e 0x116401484650096)) (q (w 0x1eb443c80c50882 0x279c460885d01ee 0x95c06a885d0616 0x217212bc30b01aa) (w 0x9d418247ad93ce 0x182c307873f0b56 0xeb41f583f30af2 0x3ac69386e511ae))))) (q (q (q (q (w 0x3ec22084650096 0x3ec3ab830590ba 0x1104232885d1012 0x15e642e80f7109e) (w 0x1b3423084f30acd 0x12dc25785790e7f 0x2f0440545798952 0x3dc2bc884f0eaf)) (q (w 0x35412b87ad10ba 0x75447d42578616 0x217407b846505d6 0x35422082570fd2) (w 0x19bc24b4257810a 0x9d44368304892f 0x125c68f8bf30e26 0x3ac49386f50252))) (q (q (w 0x116c39384650096 0x15e6220885d01f6 0x1bd409484971a85 0x116439380eb124e) (w 0x1104232804b08b6 0x1172094c85d01f6 0x2024182c3051116 0x12a425b84af0e7e)) (q (w 0x1104232804b0252 0x20043ab885d01f6 0x14f43f94129899a 0x19ac2f687f10c6a) (w 0x288c4d786c31b1e 0xd6c2a487f70d9a 0x1164393857901d6 0x1104232804b08b6)))) (q (q (q (w 0x217427980fb0f52 0x1c5418287f6892f 0x12a425b84af02de 0x198415584f3092e) (w 0x4a417c87ef01f6 0x95c42e84650096 0xc2c06a844108c2 0x4a606a8cb3010a)) (q (w 0x214212bc2b50f09 0x2c52182c6cb0d9a 0x205c41644978642 0xdec1b18579905e) (w 0x200422e846506ea 0x354220899d1966 0x2bc3ed81290572 0xcd4356430b8616))) (q (q (w 0x4a237ac6570b8e 0x11842b3471581da 0x125c40584f30d96 0x2174220845b0952) (w 0x1b1440b88468acf 0x110422e837506f6 0x119424b8085104a 0x1c542b3885d0882)) (q (w 0x32cc06a81290616 0x1d2c22c412981aa 0x10b42198d808617 0x159e00a8d94892f) (w 0x212238ac0151af9 0x1344586473f86f6 0x1cfa268c1690a22 0x1fec26682ad18ae))))))))) (q (q (q (q (q (q (q (q (w 0x203405787e701ee 0x217422084651966 0x183a39fc12901aa 0x32bc51847578bb2) (w 0x3b422e837506f6 0x32cc40684650e7e 0x2bc3f380d50882 0xab462b40d58252)) (q (w 0x72e12c81ca8253 0xeb239fc3650741 0x2a146678d2707d6 0x134c08c80eb0a26) (w 0x25c32688a28233 0x54416a883b033e 0x25e42d865905a2 0x8ba3d6cd270705))) (q (q (w 0x22dc46e483b862a 0x21b619f80d4909f 0x2e6a445c3651a01 0x216c16b89550c6e) (w 0x1e0a451c2ad034a 0x20ba460c109021e 0x228c460812906f6 0x134c04284cd0f72)) (q (w 0x230442748a381aa 0x1ee432c87cb18d2 0x3dc094882e8f97 0x228c38684690da6) (w 0x1d743e588350706 0x2140578441099a 0x2002369c0d509a6 0x134c369875d867e)))) (q (q (q (w 0x3ac37446d381aa 0xdf41b587cb81ca 0x35422084690706 0x25c36789ce86d7) (w 0x327204bc333098a 0x1cc3c7842d002a 0xf1c098812d074a 0x14c40a581510786)) (q (w 0x131419983ad08b2 0x3943e58d4302de 0x136426b84cb0882 0x1184242837d01aa) (w 0x1104234880b100e 0x228e45a8846909f 0x22d441f48c18252 0x26d6119835091af))) (q (q (w 0xe940cc811f0472 0xeb437d83c715fa 0x235c3e586d908b2 0x394075837d1a86) (w 0x136426b80af0882 0x21406a84cd18d6 0x11a41b5884f100e 0x11721b5c6d30882)) (q (w 0x11041c187cb1116 0x3ec06a84d909ae 0x8cc378484f81fe 0x355c58d819914de) (w 0xa7c35949cf9016 0x69c6bf82d90c16 0xf3c1e389cf1006 0x222c405865908b2))))) (q (q (q (q (w 0x1b943a983ad0df6 0x1f2c26283330db2 0x21e2359c80b01d6 0x3fc42786b310ee) (w 0x214057844101f6 0x35426c84d709a6 0x1eb207fc36b0da6 0x1ace1b580d501d6)) (q (w 0x52c168812f1131 0x316c0b78a1312aa 0x117425487ad06da 0x132c22086b310f2) (w 0xdac07b86d301aa 0xdb604280ff099a 0x235c45186b71105 0x4a41b684cd08c6))) (q (q (w 0x3dc07f84cd18d6 0x3fe06a808506d6 0x3fa1b5c95505b1 0x1b4429a40ff90da) (w 0x384427880686db 0x21e41e584d30e9e 0x38422e84d909ae 0x3fe07f80d50882)) (q (w 0xdf423480430741 0xeb40758d2686fb 0x11643368103095e 0x35442e844108ba) (w 0x202c0b780968207 0x117407088c11002 0x13c44e688f6812f 0x4b429c853114de)))) (q (q (q (w 0x52c0a884110262 0x46c0b78333074a 0x25c26688011016 0x384230848501ee) (w 0x110422c84a908ba 0x21741bd84d10206 0x3542208cf508ca 0x152439e82c4812f)) (q (w 0xd941b18d431a4e 0x2141bd809701f6 0x1104232804b0676 0x25e06a80ff10ba) (w 0x119444783f30205 0x25a081c0d50882 0x355a04bc0ff1966 0x205c13e87f10332))) (q (q (w 0x35841ba88fb0de2 0x104437d87f9073e 0x14cc36c87530706 0x39407587cb0a62) (w 0x11841be816f090a 0x132c3f480af0fa6 0x117404b84d30fde 0x110406a84590952)) (q (w 0x205c4db8cd681ff 0x349c23442c58cca 0xd7449783ad13da 0x136407f844106ca) (w 0x2bc3e987e909ae 0x161a07fc09701aa 0x330c31a85d30a76 0x19940ea89650ce6)))))) (q (q (q (q (q (w 0xdd41d288fb078e 0x15243a98a5f08ca 0x464075811b0f96 0x117422c8103018a) (w 0x25c3f480af0fa6 0x1104232804b0676 0x40e06a80ff10ba 0x119408189ed125d)) (q (w 0x1f4c22087e901fe 0x25e43680af012e 0x25c22080ed08b9 0x40e11d82bc81ff) (w 0xdf633683130459 0x1b3c1c1c42b0a69 0x1a4411d819a88c7 0x8ba234c3210586))) (q (q (w 0x19b423444cd9256 0x115c04b80d5015e 0x134c3a7836306ca 0x135c1e583ad0e06) (w 0x11a607f80d509b2 0xb0c11d802b1b39 0x1832268c3210d22 0x11a45ee44d78bba)) (q (w 0x1d2a234c441012e 0x116407380ef124e 0x1bfc26844d988ba 0x136433684570e96) (w 0x1194025888f07e6 0x3bc66844d18882 0x116c642830101ce 0x12c12f84d110fa)))) (q (q (q (w 0x19b442e8465111e 0x25c06a80af0882 0x29ec66140af88d2 0xd941bb83411a4e) (w 0x8ec308437786f6 0x87c1a5834d0586 0xe641bb80fb024e 0x3541b2839719ea)) (q (w 0x1104232804b08ae 0x141404b846910ba 0x2592057c0ff015e 0xdd41bd85790956) (w 0xd8c220846519ea 0x3fc05783cb06ca 0x350a06ac0d508d2 0x119405788010956))) (q (q (w 0x3fc06a885d01f6 0x2f72057c4690882 0x21404b80af0882 0x25e11c819a810b) (w 0x212057c2c1057e 0x26dc2bf408590da 0x217408c846481ab 0x132c50640fb8882)) (q (w 0x46629d8ba081ff 0x15fa10fcc8b02b9 0x244c53343778be2 0x5ac4a34465845e) (w 0x1b3c21b853888d3 0x1366278846289a3 0x27022a4c4d310b9 0x163c2ad45798baa))))) (q (q (q (q (w 0x171c11746b38b72 0xf6e1ed83708da7 0x1cf62af875b0ab5 0x157c2ad803b0eb5) (w 0x1d6e2d48d288ea7 0x1eb625e84c30031 0x201e30883ef0c19 0x236a427c5fd0d8d)) (q (w 0x594614485d86e2 0x21de2628c2690db 0x2b6243cc4111731 0x35ca445c5f70cba) (w 0x130c44cc4bd0f5a 0x494039878c9147 0x3622460c16302e6 0x135a46bc4bb0982))) (q (q (w 0x19c09144d784ea 0x23ee031812291ef 0xe424a3c5d30535 0x322c36349658bee) (w 0x33bc2e749c182be 0x1d4c2af855b07ba 0x279e01588c4939f 0x27b625b84af0de5)) (q (w 0x16ca2a5c54b08b9 0x5944664a13972e 0x28d60ea82f4919b 0x251a527c4f3184d) (w 0x26c117494786ea 0xa3c144822e94cf 0x28d63328a3494f7 0x35d2555c3490c1d)))) (q (q (q (w 0xddc1174b158672 0x199417a86510566 0x2cb621183a29637 0x18425c2c41d0e9d) (w 0x130438a4b97869e 0x3b45fd4b9b8976 0x6342b14ba18202 0x1afc2058a548ac7)) (q (w 0x168447a46bf8cf2 0x302602d858297bb 0x15fa611c6571845 0x3542c14c298bf2) (w 0x251404b886281ab 0x8bc0538c2898af 0x170411740a78cba 0x268614689a09853))) (q (q (w 0x129a634c66519a9 0x4d631e8639026a 0x2eb23d1c7a3045d 0x7c25d6c32d0bea) (w 0x6dc4a34a099412 0x2276262889c928f 0x192433e8b3b045d 0x2f562c48bd49677)) (q (w 0x30405c82630531 0x1c40b2812684c7 0x1b4e33e86d280e3 0x1e8e35685c70f45) (w 0x1a962e284c70d49 0xcb435486d30d55 0x32160ed82f48da7 0xba2646c39708b9))))))) (q (q (q (q (q (q (w 0xcd40d94c9d8bf2 0x175c48e4caf8d46 0xaf60c482bc923b 0x3212619cc330c01) (w 0x128c2284cc38cca 0x23c418a84a381ba 0x1a40fa43158566 0x335e32b889c99ab)) (q (w 0x346a67ac1890e2d 0x3406051809f04d6 0x123a650c4f51941 0xbdc094448f8d16) (w 0x2c963658b248253 0x1eda4cfc501133d 0x196444947b78d9e 0x1ace32b86b29127))) (q (q (w 0x2b52352c6570d49 0x8dc5834d1b89fe 0x2d863318b60960f 0x1202334c6670cd1) (w 0x255423244818d0e 0x2eb63648bac88cb 0x3402369c6570da5 0x19345674d0184ce)) (q (w 0x1e8e32b87a2959f 0x347e32c83331155 0x29523d1c32d0f45 0x88c3d14d2789e6) (w 0x1aac33e8c289a53 0x314a69ac32d0d52 0x49a5cdcb251736 0x34ee0b28d3980e6)))) (q (q (q (w 0x350e320864d05e9 0x13326abc23f0c19 0x26c0ae49fb93f6 0x2a7654e88969ac3) (w 0x56a14bc2970bd5 0x14044274d738262 0x35d62168534909f 0x35de13e827507f1)) (q (w 0xdc24a4c34b1291 0x139c2994d7987a6 0x19441774d7d8976 0x9140d94d7f8c86) (w 0x29a6c2c54117aa 0x189a6c3c5cd121a 0x24861a8826f1242 0x1c64093839911c9))) (q (q (w 0x8ba220c44102d2 0x1c6632c88dd1516 0x6143e885ed13e1 0x3c1ac48e58302) (w 0x1aa24f8c0150032 0x29a545c6490c76 0xb026c7c6510566 0x65c40742c1854a)) (q (w 0x14c26c8c1950586 0x3dc2c94d93885a 0x60c0c082f09b2b 0x36665e387e29b2f) (w 0x2e26cec06f0dc9 0x55609881551996 0x2740af4d9f8292 0x14e26d2c4f11b47))))) (q (q (q (q (w 0x8cc3084da7890a 0x9f41164da98476 0x1f160b487c49b57 0x5526d6cb070aa1) (w 0xd420aac08702de 0xd9c44a4dab9b56 0x349a1b3c19711b2 0x366a44ac65d0d96)) (q (w 0x23661168dab0436 0x3132693c2b305e9 0xafa626c317069e 0xd2c40d4dab8546) (w 0xc7c4da82c29b5f 0x301e0b88c06936b 0x7da630c6dd18c1 0x35441a840b38166))) (q (q (w 0x7a60f486d29aa3 0x22ca6d8c1330031 0x5b42844db3975a 0xa04142878a8a13) (w 0x36de04c80b89b6b 0x2f524d8c5a11361 0xa8451d4db98cae 0x221604d88849b77)) (q (w 0x3612572c2a115c9 0x302a6c2c5b90b12 0x2ec3c54dbd89ca 0x37065078a9a9b7f) (w 0x222a6e1c0e10245 0x324c38c488b89de 0x298c5a485e88e33 0xa341174c938ee6)))) (q (q (q (w 0x2d6e5ad87a89b8b 0x371e1a8827d1629 0x25fa6ccc1691b31 0x28343064dc980da) (w 0x1ae412f85e6941b 0x15742a085949b97 0xd6c2d081870ac2 0x1d44fb861103ee)) (q (w 0xc5c49049f78506 0x1b24490c9e10952 0x163c2dc867918a6 0x20e04181509b9b) (w 0x1562055c0ab06a1 0xdd42b84aad955a 0x16e44908c529b9f 0xf4c2ac49218cf2))) (q (q (w 0x7ec17a4dd187ae 0x35fe32886431afe 0x16426e9c1710a69 0x43c17a4dd58c62) (w 0x2d1e0378b469baf 0xd861b0806f0741 0x9f418f81031415 0x1d541b086dc8207)) (q (w 0x111c1fb84df1932 0x4145fb899b08d6 0x416602837b0202 0x375a1b0cb8f0e45) (w 0x19946af437b83be 0x11ae0ea82f7088f 0x1f9c26fc33f0fa9 0x15ec20385fe9337)))))) (q (q (q (q (q (w 0x192c6a1848304d2 0x2fde33086c10d86 0x296a5b3c36316cd 0x12cc3494c0582d2) (w 0x357e0b589929933 0x120a510c5ef1441 0x44c1774dd78726 0x376e21f84829bb3)) (q (w 0x2e8a0dcc1b91595 0x13c46c94acb8b42 0xf361e685b29b27 0x3a40dc8a5905c5) (w 0x7826eec2a101c6 0x377e2bf857d00be 0xe8a613c4bb184d 0x34926f0c12516be))) (q (q (w 0xafc021806f0542 0x1fc2692c121024e 0xbf25f7c92f17de 0x378e17a82ef039e) (w 0x37960c181850ca9 0x49a6f3c05f05e9 0x2143f64de992d6 0x37b604287b49bd7)) (q (w 0x1dc4c0825303ed 0xd8c57d4253831e 0x232e08988ca9303 0x27ae1ba85d313d5) (w 0x1aac22e85a111d9 0x2cf2476c741062e 0x197c56c4def810a 0xff400a839295b3)))) (q (q (q (w 0x220631b88809be3 0x31da1cac4730729 0x1c4a239c5f7070e 0x210a6f9cbf30e4e) (w 0x37de32f8df589d6 0x484093804315e1 0x19e436a4af195be 0x8526fcc6ab0d5a)) (q (w 0x37ee0d4855f0062 0x37f6653805f1a25 0x1a5a15ec3250579 0x8e40f84dff8b42) (w 0x10c0118a489c03 0x484093845f08b6 0x114023856e9c07 0x317a702cb13024a))) (q (q (w 0x37a703c9590e4e 0x37e22682b5021a 0x3826323865308f1 0x382e1aa835708f1) (w 0x383619f8df70ee9 0x27da707c0850ffd 0x1dbc2db49f7884a 0x19bc3ad45b787f2)) (q (w 0x5944c94e118ce2 0x18b4565855c9327 0xc8416182bf030e 0x24bc38887d29597) (w 0x6040c285829c27 0x385e25e83c09c2b 0x62c577823703e1 0x36e62dc8db89c33))))) (q (q (q (q (w 0x385a70dc4331869 0x2bac3d24e178986 0x2b0c61e83a304de 0x2bae0c0817f0842) (w 0x13724a0c3cb1281 0x13ac56c4887910e 0x38762c587bc95b3 0x158270fc2811755)) (q (w 0x1b244f04e218b8a 0x16e42b049e18cf2 0x388e0c2817f0cae 0x222435685c502f1) (w 0xfc43794179898e 0x102420688e89c4b 0x1cb2474c15f0cbe 0xdfc2b8472d81ce))) (q (q (w 0x111422d4e27838e 0x38ae26584789c53 0x1b0c32585f31bad 0xe4a6ebc65f0d82) (w 0xc5c4ab4e2d87fa 0x38be0708b5b08b6 0xb5a718c95708b5 0x1ea40bf81831c5e)) (q (w 0x15ac3148d4e9c5f 0x25ca719c5e106f2 0x173c4b9c18502fe 0x28743be4e358ab6) (w 0x1b0c36b80850cf2 0x342e986b70fa2 0x38de2658013002e 0x17fc575895b1c39)))) (q (q (q (w 0x1b1c27083e907e2 0x180c3e886790cbe 0x2f1c24584cb0452 0xf3c61e87a502d2) (w 0x1df451f84210c16 0x4c00b800d010a 0x2bac25987cc95d7 0x182c13e83cf050e)) (q (w 0x14143018e371586 0x28fc0b48bc70842 0x48421d812695d7 0xcfc580877e8877) (w 0x4c0068183002e 0x89471a4e1d8302 0x166a71ac18502fe 0x16a442f4e3781da))) (q (q (w 0x2c443d44e3986ba 0x5fc0c180e101da 0x2c4432c87a89623 0x1a2c15f4b1181da) (w 0x12cc4a8468b8c5a 0xf7c1e980c092a3 0xf5c0604e3b86e2 0x38ec2b085cf0f86)) (q (w 0x8441078e3b82e6 0x11b4633821185f6 0x13b432f85311bca 0x10cc335866d0fa2) (w 0x2d6c2d085cf0d22 0x5cc32d85610abe 0x23344f1801b0f7a 0x5fc0c182250c06)))))))) (q (q (q (q (q (q (w 0x2bac3dc81850302 0x11741ad86870572 0x12a40098017001a 0x44c6334e3d9c62) (w 0x39060c081831c7f 0x13b429a86d10422 0x23341e9801b02e6 0x158471a8b5b06e2)) (q (w 0x271c2d087bd0cb6 0x12a471e862b0d22 0x5fc11286031c62 0xae457587b9030a) (w 0x4c00b800d0d0e 0x254c22b86969c7b 0xb6432d87650b46 0x5fc0c18e3d01c2))) (q (q (w 0x38f60098017001a 0x3432d8bb90ec9 0x56a721c013002e 0x6c10882d70276) (w 0x390461a846d119a 0x5c006818302de 0x1ee42758e350026 0x8942e783d715d6)) (q (w 0xd6c2b086030d0e 0x197c6f2818502fe 0x18ac336845d0fa2 0x1ef471e86910cd6) (w 0x2922236ce431772 0xe7c0378067082a 0x1ee465b83750742 0x2c5271ec43f15d6)))) (q (q (q (w 0x48c17180451b3a 0x39043bf8e3d01ee 0xd6c22e84450c66 0x36760098017001a) (w 0x13b40b78d790a69 0x16ac2b08d9d0da2 0x12a425b846d0b42 0x6140bf86031c62)) (q (w 0x343438aeb0f72 0x11b67218bb90f7a 0x31ac14c807d1c75 0x316c466801b0422) (w 0x1ef471a846d01c2 0x8943018e431772 0x1ee4114818502fe 0x5c006868715d6))) (q (q (w 0x34ec00d42298026 0xd2c4de42118422 0xb6407082110cce 0x180c32d8e3516b6) (w 0x6040bf8183044a 0xae457587b9030a 0x4c00b800d0d0e 0x2ae2108c229062e)) (q (w 0x8961b189e30c5e 0x18c468384571571 0x31f45dd446d8b46 0x1bec36c871d00ce) (w 0x23bc4e584af0332 0xae417d81e706c6 0x39407588bb0b46 0x6140c08a6a937b))))) (q (q (q (q (w 0x11546484a6b8c6e 0x2bec29e891d08da 0x2eac2e98a6b0f02 0x26f417b87630502) (w 0x180c11280e105b2 0x168c18b817f0306 0xc8c18d87651176 0x1156009800d002e)) (q (w 0x115416880e10449 0x343b2831702fe 0x8a41088013002e 0x1f34706877e8423) (w 0x3400b8aeb0f72 0x199c70e42298026 0xccc44e87d10452 0x1ee410887cd0cb2))) (q (q (w 0x2dec1b6421195d6 0x8461088dec8453 0x1dfa1b6c363176d 0x3400b881b1c82) (w 0x37dc3e644558026 0x1e1407684550642 0x34042877d0422 0x2bac3dc8013002e)) (q (w 0xcfc581877e8423 0x2143be81810306 0x5c00682110fa2 0x199c3bf42118026) (w 0x3400b8e0d1c3a 0x44c4fd44558026 0x1f460b48cde88db 0x1dfc4dec33f0ee9)))) (q (q (q (w 0xcb2535c6670cbe 0x2bae46486ab1986 0x44c24184ed0fa1 0xef43ba833f0efe) (w 0xd5c1d883b706aa 0x1d8a3e8ca6b0422 0x1bcc0d383f31566 0x16a430284af0ac2)) (q (w 0x246434886930b42 0xd642e986c70cd6 0x2d6e32d821106a6 0x384437984af0d25) (w 0x161420a8c5b8b56 0x1e145ad860f0c1a 0xce45dc8a7f10c6 0x1dc4089877f067a))) (q (q (w 0x337c2758cb71bee 0xd3453587d102d2 0xedc1aa83bd0696 0x1f4610883570762) (w 0x29ae6e383231629 0x11ac3b2835f0f01 0x1dc4535877f18d6 0x3b43c280e11bee)) (q (w 0x19c37280770ec6 0x48407280eb024a 0x1f441ab8cb701ee 0x38aa535c21106aa) (w 0xd5c1aa8bc7090e 0x29ac66f87d10cbe 0x8441de83b1076e 0xd543df848294d7)))))) (q (q (q (q (q (w 0x355a3dfc21106ae 0x29ac4de4b5b84fa 0x31ae25b8e3894d7 0x120c27687bf19bd) (w 0xedc1aa83bd0226 0x1f4410883570762 0x1efe535877f0cce 0x1f4620e8415110d)) (q (w 0x29ae07280eb0dc9 0x25f263ec4cb111d 0x1dc691497d8cda 0x341e04681469923) (w 0x33bc2b082451371 0x26e612089f4848b 0x165a082c5050209 0x27d62c3857d03aa))) (q (q (w 0xedc3dfc7bf1bdd 0x355e10883bd0762 0x19fc3408d8718ed 0x302c2f6858d0c92) (w 0x1b2c6134c778d9a 0x1f842ed888e984f 0x3676315891e9b0f 0x245a6e3c53d0b21)) (q (w 0xc2440e81ef0466 0x14f40018dc706a2 0x2a442f489b28613 0x1bec2c0819903d6) (w 0x1bcc344866d0ef6 0xc39183f90dc6 0x1a242a841eb8606 0x2e3c6e3872303d6)))) (q (q (q (w 0x18d424a83090606 0x49409080e3018e 0x261451d40c78a7a 0x10b42198aa883d7) (w 0xc2625988548607 0x1964326869b05a9 0x16062cf84588aa3 0x28822cfcdc70de5)) (q (w 0x100c05b45e9870e 0xa040f844038182 0x42c08887748d13 0x101c205847a8d37) (w 0x19c02481248817 0x245e6048b6c903b 0x261633183871351 0x26a611f823706a1))) (q (q (w 0x20524b8c06712e1 0x35c0a34a218a82 0xc740dc40d781a2 0x2db612c872a9553) (w 0x5425c7c04f12c5 0x2e12186c149061a 0x8cc1614c09882a 0x1b3457c4e11846a)) (q (w 0xffc1ea8d8895f3 0x10b46c443ff8932 0x10d45ba4e1d8866 0x1f2c69d4e2b811e) (w 0x4440858e0a9c63 0x10c46c44b6f96de 0x4343c24e358856 0x22642994e3b822a))))) (q (q (q (q (w 0x223a4e2c9c51972 0x102402c4e3d8ba6 0x39061bf83a080b3 0x169c505823315dd) (w 0x36766ce868e9c87 0x572722c4210c15 0x4c46c44e478262 0x1eee18887ba9c93)) (q (w 0x17a2725c12f028d 0x16ec6b145e98cc6 0x2e7c61d83929c9b 0x44c3338482973f) (w 0x1bc03389269877 0x12a4208822a9c9f 0x394426287ee9ca3 0x395625e8e349ca7))) (q (q (w 0x1fdc2548a3f0fdd 0x22664c288989caf 0x38741fe85030f19 0x147444c844b1b12) (w 0x37ac1ea83ff1cae 0x8ac3f745039caa 0x140c20884a91133 0x87e10f86c68a07)) (q (w 0x148c28e85251389 0x14961ff8e510fde 0x30da432c87310c9 0x1e3443287fb132e) (w 0x362470e8df10802 0xf541ff8523097a 0xffe28185250fee 0x1322281c33f0fd1)))) (q (q (q (w 0xf541ff84390772 0x22621ffce530a4a 0x12a420883ff0a3a 0xff443243ff9bd6) (w 0x14f455c44c98802 0x148e5738b928a3b 0x149635686130d51 0x219627b84fd1b11)) (q (w 0x1fa244cc10b0f09 0x261621f833f1876 0x15aa4e2c4cb1885 0x10fc317847906ea) (w 0x2576225895c9573 0x30a2568c65f15a1 0x12fc69a86ab026a 0x1ea419688b31b12))) (q (q (w 0x2e4e56a8dea826b 0x2b42614ccb108b9 0x1172568c5f309f6 0x310e0ce8365004e) (w 0x17a2435c35d10d5 0xd041fc45e98b12 0xe7c1f986b90cea 0x16d426a84130ede)) (w 0x19d63438603157e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1026920227353051177),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(15,22542538678277),(44,15436669071),(48,7305658333200229924999),(53,2147622917),(56,2751627281),(63,11275468937),(64,131953274978448),(65,990895282853150733),(66,87),(69,62871706577752443080212613),(75,10773348932546904498180),(83,631419546256495266526410383522),(85,364824557313466377),(87,88255274419400942389723140),(89,1955571067137462280200),(99,255046176974984318073241255955),(106,628947897750361596845895303334),(107,846764701010518156),(111,968374535534575763),(125,572010485298946069),(127,1148555360442638431),(129,4685981958108524986413),(130,1013379192303837239),(140,131406874075174),(148,1040432131384615062),(153,1126021967399051411),(154,633901773564535881950710579252),(167,1004423675800354956),(169,1153060606586691772),(170,8301732974134400450693),(179,6510329873),(186,224853684822022),(187,38085295888482371839295534),(188,631425893818105593370267353236),(189,7674633757517434462344),(190,9445746396616225054880),(200,55528558764037),(201,67627347927078),(202,55528894341140),(204,10773132750418941878276),(205,10773348923201055662084),(206,10773348927599370608644),(208,8560068465856640852101),(217,604186074354943536044875022504),(218,633901773084911518939671339176),(220,17531453724441157293981700),(228,10846928735012546469894),(229,1324114368224616454),(230,68727664844845),(240,819750800968704134),(241,1035923583082487942),(242,1035927981531652230),(244,77380661434351573739995298),(245,4612140932571314167849),(252,8389402677),(255,69827377856572),(258,311995046039244553918423367756),(262,30829748429675369062522886),(264,1335409),(267,53331683287072),(270,4612176961917619044372),(271,631424986976148929156377477274),(272,220455974060076),(274,68727060865044),(275,68726724976693),(276,5152356033651691853318111347720352),(277,6510313552),(278,27113021484),(279,102266259734690),(290,604183958513357732669514055828),(291,4949472500775113761823840770670740),(292,91812442480676),(297,55528894357545),(299,6752319077325906935860),(302,9335079445719279796372),(305,594274089346039146732810502280),(316,1783487578738401321),(323,572010485365964844),(331,38085258954455229361668140),(333,1071984270166769830),(334,6778658893),(340,572019281996005414),(341,6641395388264651079732),(350,562979093835259945),(352,29139474219027),(354,76775645023141753464930473),(355,59928753053766),(359,126457663250599),(360,846777897163456660),(365,101167217877125),(372,8781695141208258961583),(373,101167352037526),(377,3557031958),(385,9371959419221404950654),(386,1157565307067269232),(387,563017031214809165),(388,1144052852273717341),(389,1783494177419018308),(390,76170444013856571874508940),(392,9076897086833086128283),(393,563017031214342189),(394,619043772641100323059179937975),(406,139100905914530),(411,1148553160883421371),(419,1031427681043259561),(425,887298196832829572),(426,896305396087570564),(427,950348591616016516),(428,124804368744580),(431,68727060881509),(432,37480427091742696225013806),(435,55528894136325),(437,73751153519583464705507476),(438,68727060865077),(440,13691822212),(441,15302434948),(443,74357830281905344559308966),(445,1108012514208530567),(446,1819524076835577909),(448,1787940598146211846),(449,77380144799411771899764896),(455,1040457421158785193),(456,117661570228358),(457,126457663250566),(458,1035947224662728838),(461,6375989316),(470,224306412503116),(472,923326993851793540),(474,1107986125795172502),(475,932334193106534532),(477,53331481591816),(478,986377388634980484),(479,309514329703929954547395837996),(480,119860593524899),(486,13429734148748914237484),(488,1207024626471903236),(493,14832672900),(506,13221224527),(508,224854020571180),(509,161084493905996),(511,121510062096436),(513,7637744768020833730696),(517,1076479072627450006),(524,8389402718),(527,14831984737),(531,9335178535351878426641),(541,218256749363220),(544,69825498636308),(547,1040432681274744998),(548,117661570228375),(551,7932928714643804045462),(552,119861130453138),(554,1139534415212601471),(561,76473450434700800018735264),(562,1148517422460141730),(563,68725986926624),(564,6510313489),(565,127005875413161),(566,67103315912816914985123985),(569,9408884439714182652111),(571,14966907031),(573,999917878962077846),(576,76471790025011701868167220),(583,1837537925454864445),(587,9298172442926566744188),(592,76775054650753706875863182),(593,14363025563),(612,77380661294731738014687439),(614,8191138089631076319382),(616,76473450434699700238286993),(619,69826572550191),(620,9335137992517053178016),(623,100066833457192),(624,4649007398023202455628),(641,100067638763572),(644,9335043388883439091857),(653,6778486837),(654,563012082741321796),(657,463924641380319239),(658,76473782561672966346342588),(662,8389435445),(671,213861857525859),(673,75566940623003356736667826),(675,42041906573286160531337529889851080849),(676,69825498636310),(677,454917993693224980),(680,9482766002593493065876),(686,1062977070777794724),(689,314454301432251563378183651334),(691,981897982156013608),(700,572024780225306694),(704,55531511775268),(706,8389271629),(712,6913015855),(713,2751643668),(716,56631425835015),(717,55528894308372),(718,508950742452011053),(719,31133566502746443095687212),(722,27203708975711765798461486),(731,37480722248663321169739820),(742,1085469776657326242),(743,1135039063399170220),(744,1135037413527748780),(753,38387490413869084560539692),(756,1085494519158989007),(767,1080995317645164718),(768,1144046262788145326),(780,2089231806845364757556692634476548),(781,7584096350),(782,161082346160172),(783,56628540153892),(820,8191322751510926254246),(826,5132046355210224770422347911430188),(827,30240126869509),(834,1144052860663316666),(836,62125158744100),(837,563017579627978772),(842,88255274414892394825711620),(845,1144032512986611838),(850,1153060609606852813),(853,1153060608667254972),(855,4026966066),(857,9335137994716478775460),(858,572018182148735026),(863,1153061709319946447),(865,140754603065566),(866,138553766936645),(873,9445872502353861918882),(876,213856219611140),(877,508967236401504301),(878,216055242866692),(879,454893802491289620),(880,9335097462319832473764),(881,213858904293420),(882,222652312633348),(883,3318039),(884,224851335888900),(885,7748447747163028619411),(888,4575301489820795904048),(889,3320765255823988736044),(890,1139548160047939757),(892,1148555359436914863),(894,3219749),(895,3252517),(897,3350821),(898,3186983),(900,3252519),(901,1098979476296196244),(902,3350823),(903,216057927548972),(904,5369266217),(905,217707194990636),(906,981897982156128310),(907,222105241501740),(908,77380587593326032837787810),(909,572006635934416940),(910,213861052039244),(911,216060075294796),(912,29139474325524),(913,4575067281746565644332),(915,8389361723),(916,4575224925327723184148),(917,567485442510143532),(918,218256615055366),(920,3252551),(921,3318087),(923,222657145061452),(924,218259904036963),(925,217709342736460),(926,9003056068993060470916),(927,4697686021),(928,4563894325),(931,3318097),(932,161085299392611),(933,217711691669582),(935,4575224926977527496780),(936,3318109),(937,9003056068993060470933),(939,508963388110798895),(940,3318111),(941,37783101318059662709833774),(942,123157517164640),(943,3187055),(944,6494042131851214160008),(945,756685010740740136),(946,1026900988382969956),(949,2990429),(952,1134987379439861884),(954,1143994578694602878),(955,1080944183911415920),(958,963850593599782998),(959,819735405523927094),(960,1035908187637710950),(961,1008886589873487968),(962,810728206269186100),(963,9261373532570748764310),(964,7674638261117061832839),(968,1040432681274671254),(973,454916894853013536),(977,76473782494107423305220258),(979,6510051376),(981,9445872431975855726633),(982,123709890871443),(983,54429382639636),(984,486444288650321940),(985,13691822245),(987,9335137996365679403184),(989,628949711360505988119847649435),(991,65894058146370255682830449),(993,138554573168781),(994,69826572460119),(995,140204713058535),(997,27447697414),(999,9408924972110828724393),(1000,4169396558455429054545),(1003,604183958513249642429562200156),(1008,62128782958640),(1013,463926290647785513),(1018,1026920230843105380),(1022,454900949786730537),(1027,62129655373872),(1031,18135842856281024290144260),(1032,18135842856281025699545094),(1033,604183654732200676539210301577),(1034,8560329705973257527462),(1035,1040457421293019305),(1036,77380144857964065217847501),(1037,32989040254996),(1038,2617507847),(1042,140204712927415),(1048,37936372719621),(1053,75564800503422440938160282),(1057,1148557009711014110),(1061,722987208006830026910370938884),(1062,8389492795),(1063,1148555360443424943),(1067,14905203422929881440260),(1068,1107986675685302422),(1069,846777897163497605),(1070,623995533130310267332200071300),(1071,68726725247044),(1072,4564057206446336809721012212007047),(1073,4026982453),(1074,1004420928095289396),(1075,463909248217432086),(1076,103914922221588),(1077,6510231629),(1078,180241),(1079,1071984270166614182),(1080,77077507516117049700319382),(1081,1153061708313116883),(1082,123708749963414),(1083,1153060607929073880),(1084,14027382852),(1085,9408839395470833500310),(1086,69827377725500),(1087,846776246486589580),(1088,1153060609405583580),(1089,60480052568134),(1090,9408924941870836269201),(1091,3542202753600629358668),(1092,9408979022454189686972),(1093,1148557008704381135),(1094,1148519072331612310),(1095,69827377872990),(1096,30240126828564),(1097,1139548160853287093),(1098,140204712976609),(1099,9445881522748867313852),(1100,7932910682650155450420),(1101,1040449722765156487),(1102,1148557009576796348),(1103,1112492474403037332),(1104,30240126607365),(1105,1013431426019131444),(1106,901257829469624505229298466860),(1107,9445872508951536042172),(1108,1148557009375502517),(1109,1098981675520925843),(1110,1153060609606779061),(1111,1153060607593439420),(1112,9445872508950931939516),(1113,1153060609002676412),(1114,1139511873076895892),(1115,828762948495548566),(1116,56631627382820),(1117,8389435469),(1118,77380587593335931865440464),(1119,70126147029208503723458613),(1120,1013408883009814550),(1121,9076626847212990808115),(1122,37387422310420),(1123,1153060609606820021),(1124,1153060608667254963),(1125,968375087236669494),(1126,7583793169),(1127,74357940935341591244529842),(1128,201766424133708),(1129,33854018585810625662386222),(1130,9445881522749001547998),(1131,9335065932723052249140),(1132,1819524076029780000),(1133,623995533130310267332200071364),(1134,1139514621721690274),(1135,77078097870495644374057110),(1136,32989040255012),(1137,68726255132717),(1138,1085495069048594558),(1139,16980336855),(1140,9408839394920540405910),(1141,9335097462319832735908),(1142,77380587498685012136861716),(1143,59380406648900),(1144,75566866777478066511241399),(1145,74357940935341591244529847),(1146,9003074085041039228997),(1147,1476558855),(1148,454892702644117542),(1149,9194094612),(1150,1139511873076895877),(1151,69827377856604),(1152,34156176249234388490338350),(1153,76473634987712128990462130),(1154,88859811120683203371794438),(1155,8855464076159572877366),(1156,68723033915412),(1157,62128917282848),(1158,633898146676441616215547707565),(1159,9445818464106941382829),(1160,77078319244940828349309135),(1161,1148555905367113890),(1162,68723033899040),(1163,609136625549358428175966994583),(1164,68727664943149),(1165,62125158744072),(1166,34156250045217882449068076),(1167,6778749010),(1168,633902378470253129724186075168),(1169,130300517498972),(1170,604184865318429912086009036892),(1171,218254266122244),(1172,50581091942420),(1173,122058341351574),(1174,4698177577),(1175,125356405727284),(1176,68725651185684),(1177,38387896282777701094899756),(1178,10133700628),(1179,125356539945014),(1180,563017029805252677),(1181,15302434981),(1182,9999974468),(1183,9002857885867559002276),(1184,6241755206),(1185,62128917102633),(1186,3691421732),(1187,1044962114592628775),(1188,67623522148372),(1189,8389361717),(1190,810740300292784168),(1191,62128917102660),(1192,68726725287956),(1193,563009333827764284),(1194,103915996954786),(1195,68725651431484),(1196,68725651308604),(1197,6778650694),(1198,140202498285783),(1199,9335137992514435580052),(1200,37386952409108),(1201,92370050818182),(1202,9408915964910768808070),(1203,3557179428),(1204,8707709976289488437393),(1205,11275468809),(1206,1148557009375445175),(1207,140204243271899),(1208,3691249671),(1209,1099005867796832419),(1210,13220937781),(1211,1153061709319946478),(1212,30240126844950),(1213,33853944789827131569438764),(1214,572025879736918108),(1215,29139205685253),(1216,7248601189),(1217,7674638263316085088398),(1218,67103315980375305092751412),(1219,29139205799955),(1220,55528894308390),(1221,631422266524079377970911060130),(1222,594278926303732231058777817224),(1223,9999974482),(1224,113260906021007),(1225,4026867729),(1226,441403896880578610),(1227,8855473082259450224692),(1228,3221561382),(1229,139650191917096),(1230,123157382692885),(1231,1148531716178313370),(1232,8892267488468502978696),(1233,572024230469492830),(1234,8117414164280642797713),(1235,631419243840446821342454792354),(1236,7315234848),(1237,972895730301067411),(1238,6778290196),(1239,1153061709118619873),(1240,9003042556540749717573),(1241,60480052568102),(1242,29140078297108),(1243,1144046262788087982),(1244,9003042556542897758381),(1245,8389492827),(1246,1143994578694602807),(1247,69827377725473),(1248,631424986976148929156377477270),(1249,50583038468167),(1250,972895730301067359),(1251,563017031214735420),(1252,633893310382543038134226657313),(1253,563012082606833700),(1254,62126970511368),(1255,5111771407403501709985384058093728),(1256,31131795439656287464644612),(1257,131398552535110),(1258,121504558719036),(1259,110016271317446433922424869),(1260,572025878461669447),(1261,137451571470514),(1262,846777897163235461),(1263,846777897162416149),(1264,1148557009375502524),(1265,6778667028),(1266,131953475846165),(1267,270245117183557637),(1268,572025879736934494),(1269,609139043474784617235405987911),(1270,4612104896077579534380),(1271,1022418282630906004),(1272,124809201172684),(1273,8892371100950437871782),(1274,609139043659274608960014434487),(1275,73753330465064441470066705),(1276,62129655119889),(1277,8191129076934129139857),(1278,4026900497),(1279,8449437547608159715461),(1280,9076874545743393079471),(1281,633902378470018916152197423266),(1282,1040432681274744982),(1283,9408852906269715611798),(1284,6789226060323517440036),(1285,572019282331623472),(1286,77078245480477026371338288),(1287,131951059410985),(1288,74357940935336641697374386),(1289,33853944789819433645621292),(1290,72846082459336082153635976),(1291,8117414159882596286597),(1292,56631627399206),(1293,9335151509363249086587),(1294,1148555359906676951),(1295,508963389318750249),(1296,8560329707622524969126),(1297,77380661402831873436385442),(1298,42540468488704677714836320578067284070),(1299,1153061708849987707),(1300,77380661380308377741394082),(1301,9261364533069014925476),(1302,633901773564567414845756317716),(1303,77380661402821424854696098),(1304,139653278580805),(1305,563000534983155748),(1306,1040432131183288470),(1307,30829748465705265861550086),(1308,9408974522152426143966),(1309,454896551270432809),(1310,563012082606710825),(1311,7584096348),(1312,6493974569610130817105),(1313,9002857885867424759941),(1314,76472970819332340091977876),(1315,2474696632678323093890861663043588),(1316,373841655125557252),(1317,62128917086216),(1318,62128917159968),(1319,1153061707440685272),(1320,563000534983155732),(1321,31131979875570177766735876),(1322,1153061709319946462),(1323,9002857884217284788372),(1324,218256749289476),(1325,2751725588),(1326,495452590436704297),(1327,1567320846489067599),(1328,3025513740362999562259),(1329,495452590638030889),(1330,3173083187703512612868),(1331,837764099563724943),(1332,33853944789827131569438781),(1333,27179261958),(1334,62126433837088),(1335,9482765964655509372982),(1336,56631627259945),(1337,14429888659),(1338,184667377475059719),(1339,37480722248671019093557292),(1340,6174760980),(1341,837766848812695697),(1342,7248584796),(1343,1026940575633997924),(1344,6510305348),(1345,108312969494662),(1346,69825498669088),(1347,1139543212245655733),(1348,1153061709319749847),(1349,1153060608063275196),(1350,4501460462632102674469),(1351,1080994217999442092),(1352,62129655382057),(1353,9002857884217955745829),(1354,68725651152941),(1355,55617339886213690410459230),(1356,999887088273989767),(1357,3221561380),(1358,77380661434362020106969276),(1359,972895731106496695),(1360,7674638256168252801157),(1361,26391433519112),(1362,6778650665),(1363,9076807012641851195542),(1364,2535452245765937192140834678652932),(1365,62129789599805),(1366,604184865318429929677389676624),(1367,999917325514842247),(1368,1008928376751702166),(1369,5369282601),(1370,62129655504975),(1371,2751725590),(1372,74357129233564145680179283),(1373,68725986951200),(1374,572025879736918076),(1375,37480832969667857997201452),(1376,6510116881),(1377,62129789739056),(1378,88255311515560969450618884),(1379,56627600588807),(1380,74357498236005667501957255),(1381,8560320682276428357652),(1382,33853465129440271045066768),(1383,138001058816150),(1384,1148557009375387855),(1385,1153045214564942032),(1386,1148557009375445207),(1387,9298127387684947132540),(1388,1148557009174143191),(1389,999917878962077719),(1390,9999556640),(1391,6778748933),(1392,77077913344508114605703313),(1393,6510329948),(1394,463901001746030614),(1395,56631425687559),(1396,1148550411231920273),(1397,633901773380108981307044020374),(1398,2751725573),(1399,59380540940324),(1400,454914145134051348),(1401,56631426277455),(1402,2751774756),(1403,1135029716073300092),(1404,77077913376038260135559344),(1405,59380540940356),(1406,55531578957860),(1407,3320765255821505380356),(1408,1108003718115508390),(1409,118209782366374),(1410,77380587498732848476881044),(1411,37480832969660160073408558),(1412,1148550412104376542),(1413,454917444675936324),(1414,224306882388046),(1415,222105241526313),(1416,16979877909),(1417,56631627014151),(1418,27112431660),(1419,1004420926618452022),(1420,51131921465352),(1421,596757225156310956348273868950),(1422,4612140933121606918180),(1423,30239321489415),(1424,140754468692149),(1425,1148553160883421307),(1426,9408979023553701355727),(1427,8892262985418631422092),(1428,71939609662749818444439694),(1429,1085494518219399313),(1430,53331011706888),(1431,1107986125593690151),(1432,76473450268042321884119185),(1433,9445818460806795624557),(1434,88859848225856477404135430),(1435,68725987065888),(1436,68725651497020),(1437,5132071149981424160061995609325730),(1438,981902380337037398),(1439,1148553160883462366),(1440,454892702778335252),(1441,6174761028),(1442,76473561164703735578198178),(1443,6778568709),(1444,463926292258414633),(1445,67103352950408152362049574),(1446,7674638256168252850309),(1447,53332488609824),(1448,633902378211985201893505482950),(1449,1824027674583752780),(1450,1783495277937418316),(1451,1148536114828992690),(1452,5369282577),(1453,62129789444141),(1454,9261364504478491115668),(1455,9076798001593969074199),(1456,70126220933327874010955926),(1457,1135007168165814326),(1458,563012082607030340),(1459,68727060865121),(1460,72845455265533976401526924),(1461,68722698330144),(1462,567485442510127143),(1463,74357461301979627019059332),(1464,1148536114828992693),(1465,8117490733720645304465),(1466,8892267488468502978700),(1467,9445881521099734130863),(1468,6493974569610130817159),(1469,1144046262788169902),(1470,15053002578593220976646),(1471,53331616104480),(1472,12027736550504988786756),(1473,15089670863666976956420),(1474,37480869804610860333277262),(1475,179771359150084),(1476,9261373532570816012438),(1477,68726255534157),(1478,14646949005897947717636),(1479,92370050932873),(1480,463924644199129120),(1481,9408979020803646849076),(1482,255033179546539802133392408580),(1483,508966136889974817),(1484,13355319364),(1485,631425893670518143178331570230),(1486,8389353540),(1487,631423777459952433327488295118),(1488,53332152868917),(1489,68727664902197),(1490,131407076188294),(1491,119861130453143),(1492,1013430323420283030),(1493,563012083211083824),(1494,9408979020801432281250),(1495,76473782561672966145056988),(1496,7584186385),(1497,9445872513900143747292),(1498,828761845627920476),(1499,563012082606833717),(1500,68727060865084),(1501,6778568712),(1502,1044961020786016365),(1503,8892375604549394137252),(1504,9408978988365301678134),(1505,130298906689604),(1506,131404995559591),(1507,62128917299232),(1508,62129319985231),(1509,8389353532),(1510,9371702662907501707304),(1511,7674638263316085088392),(1512,76473782561666368001245357),(1513,73753367372096930460377261),(1514,9003096605238333579428),(1515,815243901531111464),(1516,74357424237336549335089320),(1517,277327586340361188502256353288),(1518,9003056068993060020293),(1519,572019281391935567),(1520,37480832969667857997201445),(1521,8389435483),(1522,14832672933),(1523,6778798116),(1524,7583858705),(1525,1035925232349929606),(1526,1031425481885761669),(1527,1026919678335156244),(1528,6778748948),(1529,68725651120160),(1530,6376087572),(1531,77380661375799829842026646),(1532,1004372544080191591),(1533,6509740052),(1534,549493036112338997),(1535,1153061708514443439),(1536,9445881505701805949078),(1537,8302034753247350751377),(1538,6509895700),(1539,9335137992517187502225),(1540,4575301489820661661777),(1541,9445881521099398504670),(1542,1153061708514468047),(1543,8523368657784919343254),(1544,140754603065569),(1545,140754603090127),(1546,77380587633871627650441309),(1547,1148557009375387823),(1548,9076770979996205965462),(1549,9076798002144061571207),(1550,999917878962151559),(1551,8389058613),(1552,9076838537839242788999),(1553,9335137996365948010660),(1554,73753035317191154062360708),(1555,9408979012007554146520),(1556,110016824881920223570591764),(1557,74357129229057803783684231),(1558,1130525566757953671),(1559,9445746397716005175456),(1560,9003051565391419875492),(1561,5152326322788001017932495130575008),(1562,1013431976446263501),(1563,7584202769),(1564,1135039063399170237),(1565,999917328870719671),(1566,62129789599785),(1567,8892253978219376681096),(1568,1153061709319749815),(1569,10773348944092581953573),(1570,128108541542441),(1571,77380661380308926557970608),(1572,9076798003793396162710),(1573,1108005919353659542),(1574,626473226745130295438434869281),(1575,9335137994716412084412),(1576,968374537145335958),(1577,1148557009375502556),(1578,1148555359906676919),(1579,10773348929249242054660),(1580,9335178535360133562461),(1581,309519165997490712624052518958),(1582,8449437548707872800916),(1583,37782252628212985899728942),(1584,252556090025577527100190015492),(1585,1013431975304937607),(1586,1476550664),(1587,1148518522240155798),(1588,71939646596753318401589398),(1589,8389533773),(1590,9408924944619749523601),(1591,16624574892287797841936388),(1592,1144046262788145329),(1593,1040432681274720422),(1594,5839044630),(1595,77077913371531361771659426),(1596,1837528577726980174),(1597,88859848212345678522023942),(1598,122604070346862),(1599,68725986852924),(1600,29140078370836),(1601,490917101146767368),(1602,9076838516396282732694),(1603,73752924623204367514050724),(1604,563000534513369133),(1605,131957436235919),(1606,45085413138452),(1607,77078356151936474907336882),(1608,3557105686),(1609,970583076095590595141503926313),(1610,9335097462319832539309),(1611,10846928735012546469897),(1612,68727664812092),(1613,62129185767501),(1614,9408884439714383716527),(1615,9076798003793328914582),(1616,1148538315932745878),(1617,68727664689229),(1618,13503584176538181550119),(1619,1148550411634647238),(1620,10773348927599706152964),(1621,14315123789751604518916),(1622,1080943081916432416),(1623,5213205739551393018564695593222312),(1624,110016824881920224040419396),(1625,6308945975),(1626,9335178535360133865660),(1627,9408852905719624155286),(1628,9445818456959444689056),(1629,62127776063527),(1630,307043285955912527111399260236),(1631,626471413061253009550160543838),(1632,68727664771117),(1633,1040432131183337622),(1634,8302034716959037333646),(1635,38386900045993434027507756),(1636,4027015221),(1637,1013429776952729733),(1638,1148557008301703351),(1639,53332622811168),(1640,2140029502323630850052),(1641,56631425810439),(1642,26391030841351),(1643,1148557008570163388),(1644,1134986279256858705),(1645,247606143699950350403966746630),(1646,17531416839961858464342022),(1647,1008926177124515936),(1648,1139536064882180192),(1649,222105040199721),(1650,1819487238497837088),(1651,495452587550883862),(1652,999917878961954963),(1653,414368553207504933),(1654,68726725271643),(1655,1067474069577007252),(1656,8707908163811694452869),(1657,572024230469533775),(1658,14905230449475850674213),(1659,68723436593188),(1660,55528894382125),(1661,9002857885317668872356),(1662,8560329705974398263431),(1663,53881573171250),(1664,9076838540038198648975),(1665,2878034386455107780612),(1666,1153060608667295932),(1667,6936754982421592703121),(1668,2140070035821533782020),(1669,9076870067985174806567),(1670,1071983720276615337),(1671,76169005104756330836492342),(1672,30238717411347),(1673,1148550411634647206),(1674,454892702644117512),(1675,9076870068535266394247),(1676,828761845627920481),(1677,140204713058519),(1678,463901001410486280),(1679,139100570427539),(1680,2140043011473245519876),(1681,3556950024),(1682,387342556859727892),(1683,1107988324952621206),(1684,76473782494107423305212066),(1685,1153061709118578919),(1686,414374051302244358),(1687,68726724984891),(1688,13691822229),(1689,391851654179504150),(1691,14647264289761727758386),(1692,2147647505),(1693,163857),(1694,3394552232119497703428),(1695,1035923583082487951),(1696,626470506108656417141298733076),(1697,138000991568022),(1698,122055858200718),(1699,77078245480477032679997590),(1700,1107986125593821207),(1701,11207573545),(1702,135252279746723),(1703,572024229798355023),(1704,1819524072472911904),(1705,1153061709118554295),(1706,56631426146372),(1707,80273342496881),(1708,495452588557656105),(1709,55528357437448),(1710,1035941177348726927),(1711,53330340814865),(1712,999895335282360465),(1713,9003096605238333579460),(1714,77380661294669605875671081),(1715,56628540211241),(1716,10773132750418941878293),(1717,10773389486384832880644),(1718,734156016010969188),(1719,101717107957928),(1720,13429734148748914294845),(1721,122060488835222),(1722,77379554490089513927573649),(1723,224857711657009),(1724,14027366532),(1725,77078356079875580388180116),(1726,9445872500154771898528),(1727,1022417732069793942),(1728,1135026966690889852),(1729,1035947774888738918),(1730,626471413245770012427306827944),(1731,572025879736737840),(1732,981897982156111924),(1733,9003096601389706879145),(1734,8892375604548789969060),(1735,631419546256301607894142754978),(1736,3726512548007116963846),(1737,8302025743848468381841),(1738,10133774356),(1739,1107986675685154966),(1740,1080956276055982120),(1741,222105442885678),(1742,68726725320796),(1743,4564086902801515780616983267049605),(1744,68726725247029),(1745,999912927468372113),(1746,1013423726350483601),(1747,9445746396616090845344),(1748,62127776047141),(1749,32989308690452),(1750,2515296119950599907164331102814244),(1751,30240126803988),(1752,9224371956932157210771),(1753,77380661434357069687218338),(1754,92368641335345),(1755,7674566190327542120583),(1756,1139543212379906212),(1757,454896551404675113),(1758,77380661420846272550281435),(1759,515036255277526834930159779856),(1760,131951059345444),(1761,9999400968),(1762,8892168410377017901201),(1763,6913040431),(1764,29139809861637),(1765,110621398517234025747955790),(1766,77078356138427322540498976),(1767,109408789782566),(1768,9003056068993060839629),(1769,9445746397716005126289),(1770,6912630831),(1771,633902378027481726860758532230),(1772,1108003718182658226),(1773,9076798001593164415059),(1774,119988027666791615414214677),(1775,609138438975003871658447847592),(1776,74357129229057795259891720),(1777,9076622341964901507222),(1778,1126035163149123747),(1779,9076694401208206672007),(1780,92368640671764),(1781,14362771508),(1782,1753251),(1783,119861130412236),(1785,1783494178089844768),(1786,1148557009711014103),(1787,140204712927447),(1788,76473561182726933536538812),(1789,604184865318429918686031954053),(1790,1148550411634647175),(1791,130300517253180),(1792,274745968568901670),(1793,414374051772104724),(1794,463926293533294599),(1795,37782326469233576784724014),(1796,999917878962077875),(1797,609133602681357510002217107588),(1798,76472860093812657825546295),(1799,14362787894),(1800,29140346839060),(1801,1026919682361917492),(1802,1108013067185733795),(1803,123709890871459),(1804,463926289976598566),(1805,1013431976446238865),(1806,8302016732799110881332),(1807,563012083211083817),(1808,76473561133181838802059428),(1809,1139543212245418147),(1810,28715308972093318854197292),(1811,60480052191239),(1812,6174179347),(1813,1085480221883498641),(1814,126457864577158),(1815,9002839859920284385332),(1816,27447664646),(1817,69825901371471),(1818,8892344073304956895284),(1819,6778429481),(1820,68727060791373),(1821,7932924209393097015348),(1822,131400163369054),(1823,1148536114761842854),(1824,56629412298759),(1825,572019281996062765),(1826,62129789829217),(1827,122060488835214),(1828,927853685505220660),(1829,846779545021481100),(1830,9003096602489420095684),(1831,26642366473)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749052 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x104c35c83f3073d 0xa741154d3589aa 0x23bc2c0823b0cea 0x12c28681249be3) (w 0x19c1d083a50a1b 0x3ac3148d3515fe 0x2a0433a8bef0a9e 0x19d6258892f0fe2)) (q (w 0x179c1d285070d71 0x1c7c57f877300ce 0x153c07586291a6a 0x1fc45408bef1302) (w 0x1e9a2f3c4b1125e 0x86c2f3823f046e 0x1fec5408df10cea 0x180c3f8892f1726))) (q (q (w 0x11b60b6846c8437 0x13542f3c4130a1d 0x4b406c81568ceb 0x26845a680790f0a) (w 0x1ec55040d98136 0x2a843c487849543 0x1ea406c822f056e 0x15042c58cfc81b3)) (q (w 0x2e4e69a8a488f13 0x303a67ec0eb1a79 0x4341784c0f871a 0x226269ec667056a) (w 0x8e42aa48998222 0x97c1808c5e9be3 0x2747244c5f911e 0x2f2724c15f02b6)))) (q (q (q (w 0xdd45ac4e518132 0x394e33f86c096b3 0x31422cfc8e30b3d 0x1f4a471c88d03f6) (w 0x4446154e5594f6 0x395e727873a9857 0x39666e389271be5 0xf661ec83e30a61)) (q (w 0xf8e23784710d8d 0xde01b83df06e1 0xf7e3f885a317dd 0x1984363864d05d9) (w 0x246431682bc88df 0x2286450897e9cb7 0x21bc14d847705e9 0x25fe332858d03aa))) (q (q (w 0xa6c2c385410b2d 0x18241ba81f5036e 0x1dc0f387110742 0x7d42e98d0a8c13) (w 0x20a2685c281187a 0xb943754e5d810a 0x1cf2375c2ad05aa 0x150418a8a050592)) (q (w 0x1134325800b0cb6 0x4341c840db81b6 0x20542bf82f5080e 0x19942a082ad0022) (w 0x28141668752862b 0xc3c18a86eb01a2 0x199406d86550622 0x36e32d82ad0a82))))) (q (q (q (q (w 0x156c12580f105b1 0x15040ed822f035a 0x36c00b865b055a 0xab406882f4859b) (w 0xb62166c665059a 0x196c0d6855b0496 0x8bc0848cc2862b 0x5c06d82cd062a)) (q (w 0x284206dc2ad0a82 0xee416c822f08a2 0x156c1c887530b7a 0xb3632d80090362) (w 0x2cec29283db0ab1 0x330c30088dd0b72 0x20542bf805d0716 0x196c156866503be))) (q (q (w 0x1df21c5c541192a 0x36c1c583db810a 0x8446dc87c88717 0x119c379452582fe) (w 0x1a4c26784d50646 0x12cc59b833b0682 0x19b4042881f02d2 0x1cf6042882a8dd7)) (q (w 0x14943e646eb8dd6 0x17ec1c888148a4b 0xb6446e81db05d2 0xe2c00481b10ea6) (w 0xe2e32d82ad0a82 0x20d426980fb0881 0x14941c588551052 0xcac11740fb8dd6)))) (q (q (q (w 0xdbc18a82d90b9e 0xb342af855b0ea6 0x6040ef83550362 0x19942bf857d05d2) (w 0x36c32d82ad0a82 0x128c46e883a859b 0xe2c64786790bf2 0x196c1568541192a)) (q (w 0x6c41b8438b859a 0xecc2e788db0ab6 0x1994489865508a2 0x36c32d82ad0a82) (w 0x110616685ed0716 0x15040d687530629 0xbd2228c65b055a 0x19940ef881500ba))) (q (q (w 0x36c1ed82ad0a82 0x127424d852e8947 0x184c30a8655001e 0x12142e7830f0bde) (w 0x1d4c1b782d901f6 0x128c0d8855f0ab6 0x1504332822f0882 0xe2c166865b055a)) (q (w 0x112440a40fb88a2 0x3ec0ed85fb1986 0x3ee16682ad0a82 0x38541ba8d4918e9) (w 0x199407d81810f6a 0x196c5e940fb855a 0x6c457a8762859b 0x355c3bb438b830e)))))) (q (q (q (q (q (w 0x19941c68ac88883 0xcac2f785ce8893 0xdbc16c855b001e 0x15041a9803b1506) (w 0xe2c2af432b8cb6 0x114411788cf0656 0x15f470a81b703b6 0xab43328583102e)) (q (w 0x3ec22480db0cb6 0x1a742e7432b8a82 0x8bc32a81db06ee 0xb6400788cf0896) (w 0x157c2ad875306de 0x199422883550362 0x112406d865b055a 0x3ec19583870a82))) (q (q (w 0x5fc4b98c2481b7 0x196c2a080db001a 0x3ee10887c881b7 0x15dc15686651601) (w 0x112c481432b81b6 0x3c1b78e208717 0x1582228c65b0362 0x126e32d81b106de)) (q (w 0x111a24ecc390ac1 0x2e2223c0db0aee 0x1b5c01b803102e2 0x9b436185610102) (w 0xccc4aa86851872 0x6c407982d9061e 0x11dc07d865b06aa 0xff420483b9075e)))) (q (q (q (w 0x1272204c05d0722 0x11de32d82c90666 0x12760428a9b0fb1 0x162c04287d90502) (w 0x61c23b82d88947 0x2c06883710946 0xee45d386550812 0x150402e8391075e)) (q (w 0x15cc2c5865b055a 0x199406d85890aee 0x3312204c4470656 0xbd2223c13109ce) (w 0x199406d85770812 0x2144134409855a 0x1624195840908ef 0x3214117432b81b6))) (q (q (w 0x162407d82ad0cca 0x1a044d3440981b6 0xdee332837a8947 0x134e3ec891b104d) (w 0x149632d81ad190d 0xdaa297c0f30881 0x6dc0ed81f3030e 0x2c0403b80fb055a)) (q (w 0x209c32d82ad0cca 0x16242c587e3010a 0x12a4114436b81b6 0x77c22d858718ce) (w 0x3cc61d8441087e 0x5a441984ed1986 0x384089812702c6 0x1504332807706d6))))) (q (q (q (q (w 0x214413832b055a 0x36c2c4858b0fc6 0x1a1427584868453 0x127c07880df0622) (w 0x11344d586550906 0x2144138229021a 0x196c15685410cca 0x8a619580db0b12)) (q (w 0xc442528cb70d09 0x26ac06f8655090e 0x2cbc4cc40df889a 0xc4614082ad0cca) (w 0x12721b5c2290212 0x27fc0c38441022a 0x127632d82ad05ae 0x44c3c9832f04c5))) (q (q (w 0xdc0188a6d02c6 0x6c416c8561062e 0x10442d0837b0882 0x161c2e98c3d0c1a) (w 0x1504332849d05ca 0xa04042832b055a 0x8a42c4865b13ee 0xdae1b580db0b16)) (q (w 0x19940c38b2f03e1 0xcbc204449d855a 0x127416c849f8652 0xa0432d82ad06d6) (w 0x43406f436b8452 0x196c15685410cca 0x77c17a40df8656 0x6c42fdc441093b)))) (q (q (q (w 0xab4332849f05b2 0x1f6406f85890cb6 0x44c06d80850b16 0x162c042836b0fb2) (w 0x12745eb40df81b6 0x8a415686650622 0x8a606f80db0b16 0x164c04281130fb1)) (q (w 0x37c070822901ee 0x14ba06fc0db0b16 0xccc549422981e2 0x21441382811536) (w 0xab46ca831181c2 0x2143ec436b8cb6 0x1624089836b093b 0xdae06f80db0b16))) (q (q (w 0x319c2628c330b0d 0x207c20881b71986 0x58c0b489991a16 0x209c52d828100ee) (w 0x199424280850622 0x1492188c49d055a 0x102400c833102a6 0x121c33e851909d2)) (q (w 0x11344d586550906 0xcac1b583110716 0x37c06d85890b16 0x19942a082ad0cb6) (w 0xe2c22885fa82a7 0x162c195836b0622 0x196c06f80db0b12 0x54c3328541055a))))))) (q (q (q (q (q (q (w 0x1a9c28f86ac8813 0xab42ba82f4893f 0x14be06d836b0cca 0x164e03b8a0f03e9) (w 0x2ee04e842d0175 0x2ec2c98d3b0f15 0xa640708033005a 0x127c0d885c705b2)) (q (w 0x76c0ef88dd0882 0x192c2978587036e 0x3ec274848308f6 0x162c195836b0622) (w 0x196c06f80db0b12 0x54c3328541055a 0x8a416c40338812 0x77c46e84410362))) (q (q (w 0x121c205858703b6 0xc4407d84090066 0x16242c5832b06d6 0xab432d80df01b6) (w 0xce0a986650a82 0x8ba05dc76f0799 0x30c464e81a31a4e 0xbf206dc6650b16)) (q (w 0x1740ef82eb0066 0x68c05340df8882 0xbd41ee82b30ab6 0x162c2a0866501b6) (w 0x29c31f8c66814f 0x77c07d805d01be 0xbaa053c441002a 0x1bca06dc2f51ade)))) (q (q (q (w 0xd4434b82550792 0x36e206fcbf30e4e 0x54e2dc8d6317ca 0x6c416a82b11aad) (w 0x116a0edc2d10cb6 0xe2c21f83c1182a 0x1f240c281831bca 0x4c042877d0422)) (q (w 0x23b20efc017001a 0x1ef41b1845f0952 0x77c32c86570f52 0x1df432f8ad11622) (w 0x5c33c80850d92 0x8443e48013001a 0xa6621b8dd283bf 0x1ea432d87d705b1))) (q (q (w 0x60c07080ed08ae 0x6161ad818502fe 0x13ac158c17315c1 0x14441df85128623) (w 0x72c171432b999e 0x29ac22289e28397 0x1bc37d87010db2 0x25041d6436b80ce)) (q (w 0xe6c24587cb06ea 0x1ae422c845d13ea 0x2b14314862f0a76 0x343449787f106d6) (w 0x1dc03780670fa6 0x342a1c5cdeb0cce 0xdd42b487f30a82 0x79c1d18c3d1c26))))) (q (q (q (q (w 0xefe140899900ee 0x174c30485690fe5 0x19a43f443c18c06 0x6ec53544099a3a) (w 0x12bc393845b0e26 0x195c38e87f90886 0x158437d87010dfe 0x61c2d0823b1ad6)) (q (w 0xcec2f541bb8fe2 0x67437d875f0dc6 0x48c3e5877a8817 0xcfc0df82e1194a) (w 0x8c4276846d0fd2 0x6ec306825b0816 0x37ac3d487f30a82 0x1fc41408a9b1332))) (q (q (w 0xd941ae835b1776 0x250c3f784150742 0x1dc1d184250f1a 0x174c275846e8377) (w 0x1684505860d0ff6 0x34742ca87e90aba 0xd6c3f781bb0aca 0x2eec1d089430fe2)) (q (w 0x1dc0f38deb0c06 0x2a6c0c38999036e 0x198c1e041bb8502 0x18442b483970fe6) (w 0x198c3f943c18c1a 0x26643028569077e 0x110c22e43bf8502 0x1cbc39a871f0f96)))) (q (q (q (w 0xe1427684088817 0x107420a83970816 0xefc561860f0fde 0x6ec1ba804d0782) (w 0xa0417e8999036e 0x1dc0f38deb010a 0xefe67e845e8377 0x15c418082590e25)) (q (w 0xf064dd85ab0c0a 0x37cc204c2750ead 0xf04205c3a3023e 0x394493866f0d26) (w 0x105420543c181d6 0x1f2c71c83c1075a 0xf0607580e5124e 0x19ac31489d30d8d))) (q (q (w 0x11be2db860a8817 0x250447f83c9058d 0x127e12f888e858f 0x35b2297c12f02b9) (w 0x239407d42118422 0x182671180fa8bf7 0x309a1cac05d0729 0x5c46d2461589ca)) (q (w 0x19f62628c068cd3 0x3612264c4fb0991 0x1404474469d8cae 0x1d5e3318b6e8dd7) (w 0x27ea251c6490945 0x1a84657475f82da 0x5e633c81788d43 0xb022c0c3630b01)))))) (q (q (q (q (q (w 0x3b447642c181c6 0x1dee0f389f68eef 0xc841ad8457117d 0x1f0c677830c8f93) (w 0x15fc1308dde8f87 0x19fc6de47d78c42 0x16840ff48158d9a 0x20ee19189fc902f)) (q (w 0x31da45fc6611445 0x9842bf48e589e6 0x23a632e86491226 0x4b4476c00f0881) (w 0x122c34949038262 0x214410491b8cde 0x49407e87ca934f 0x106c10b49d3824e))) (q (q (w 0x296457f8bfa842f 0xeb44e9806f00ce 0x12c425581690e76 0x1ba43e58d1093eb) (w 0x27de4e9806f00ce 0x170e04a85c307cd 0x27ee262833302a1 0x6c40d38d790fad)) (q (w 0x358c5ea85410cc6 0x48a4fec65b0b12 0x2da2036c06d01d6 0x10cc6c14a05886e) (w 0x28463338804941f 0x208a507c42d141d 0x1e02549c08509da 0xf9c06980990076)))) (q (q (q (w 0x172c0ad815f0a12 0x201423681130446 0x21441187c1067e 0x27ec3f940d3811e) (w 0x34a2e5c0e101da 0x13146fb88491526 0x34e042882302e6 0x57a3e0c4ed0cf9)) (q (w 0x21c4fd4ac98222 0x5cc53984410452 0x2bd607b815e95c3 0x21c05c80631a46) (w 0x42c0968cc49603 0x2b843f98b010f02 0x13a433e809d1592 0x5cc50780d31b06))) (q (q (w 0x208c47380851046 0x21441140d3810a 0x21de5498876941f 0x11ec089833f1009) (w 0x239c2988d8307fa 0x212450784c502de 0x360a1fec8770d96 0x283c1fe84e909c6)) (q (w 0x1cc2e5812687fb 0x2a4c0b783d902ca 0xf66069879907fa 0x1aac42283171199) (w 0x1e6426283d70862 0xf661ec852701a6 0xd4409380ed0e45 0x27e44d4833b0682))))) (q (q (q (q (w 0x2b64142884907fb 0x360c2318401108a 0x1314343816507b2 0x34c3cc8a0f00e6) (w 0xff21ecca0f11ce 0x2114424828502ca 0x1cc34386cf0d96 0x138e0768d3a87fb)) (q (w 0xff426283d90a69 0x22ca069c0d30f32 0x13b406943d9862e 0x2762069ca0f02de) (w 0xfb444743fd87e2 0x362c11745cb87de 0x57243bc6510566 0x97c2b849a9825a))) (q (q (w 0xf5429b49d984b2 0x393c72043d58a66 0x11146aa873b1492 0x3b44f14a938886) (w 0xa9c0648cfe9593 0x2b1437d86e30db2 0x22e457d80270476 0x12f425340c98a7a)) (q (w 0xc7c30e42a78262 0x1282570c0af094f 0x101c680839100ba 0x4c410f4391936e) (w 0x13e4360421f8cfe 0x30ec48b44a18cfe 0x112c33184f70906 0x2c0631c8b5c922f)))) (q (q (q (w 0x113a597cd2d08bd 0x344c423444f855a 0x292259dc1b70382 0xd8c22f89e3079e) (w 0xf1c221874e96bb 0x12bc25b8acc878f 0x49402587ca96d3 0xeb4566816500e2)) (q (w 0x22ec5f18aa507d6 0x2dbe03b8363125a 0x38dc3f680071772 0x2eac5b74bd38a8a) (w 0x2c3c389899904b6 0x29ac4938bd30636 0x151471b87ed000e 0x3ac07280771ab6))) (q (q (w 0x180c02684d2961f 0xd8c0f38b6f125a 0x38dc3f6800700ee 0x2dba587cb0f0a8a) (w 0x1fb40038b0f044a 0x3022587c5451c6e 0x278c22f8aa50886 0x1e4c26284d1104e)) (q (w 0x1214093807102c6 0x1c40f807706c6 0x20a42a28e370fda 0x38412e4071961e) (w 0x79c587882900e2 0x38dc3f68007103e 0x1f2c5be40718a8a 0x134613b8b6a84bb)))))))) (q (q (q (q (q (q (q (w 0x93612683e50ba1 0x3fe28780ff0c1d 0x2aea1f2c4ff0d79 0x28045ec45d182d2) (w 0x2c3e1498dc49403 0x24925b5ca6b0e2d 0x2ea492c6290a76 0x16cc4dd40bb87f2)) (q (w 0x7fa5b7c76f075a 0x8e45c64b7d8c0a 0x272c0758cf30e96 0x8942d1897d138e) (w 0x1e125c6c3630cda 0x99431f82b51bf6 0xb142c58789146a 0x44c0ea85411a1a))) (q (q (w 0x1fbc0b880be858b 0x9ac208842100c6 0x26dc4ad8bbb18e2 0x9ae3fb8375070e) (w 0x1fbc24389c50c35 0x26de07085088f13 0x11644f18cc30952 0x13b461d89850ca6)) (q (w 0x44c3d4826b0f12 0x2143f68be90f1a 0x30ea135c7fb0fee 0x261633285870c9e) (w 0x5ec30289b717dd 0x235c20880630716 0xdd41c3895b1776 0x1ea42768171130a)))) (q (q (q (w 0x1fc45c687f903aa 0x24bc5f4878d03ce 0x10845cc417b8fee 0x9ac0bd87ef0f12) (w 0x1fc44978b8d0ff2 0x2143f687f7058a 0x11fa0bdc1e70ff6 0x193c135c4ed090e)) (q (w 0x2eec1ba858316c2 0x278c535822c858b 0x24bc562438b8c5e 0x1bc033836b0716) (w 0x44c58d8231058a 0x79c33287a90a8a 0x21da162c58d03aa 0x15041bb8b030c7e))) (q (q (w 0x5ec2c682c50fe2 0x1fb433287a903aa 0x36a0bdc7fb010a 0x2f52162c6650226) (w 0x16ec3c281b3035e 0x30ec6c4863d089a 0x162422485e9122e 0x6ce44784cb0a82)) (q (w 0x2a0c62784871355 0x12046dc869d02a6 0x112430185650cae 0xe2e3f885410b12) (w 0x15ec1c581b30ff1 0x6ce2e987f1058a 0x6cc162c1bb0fed 0x1f4c3fd80850fda))))) (q (q (q (q (w 0xb143e941b382f6 0x2dba240c17b0717 0x6743fc87030b96 0x8cc1ae83651b72) (w 0x7d455983a1030e 0x15f40db837503e6 0x120430185890afe 0x1fc42a081b300ee)) (q (w 0x5ec3e987fb0cca 0x142c05684288367 0x12c026812503ea 0x1cc43a18dcb070a) (w 0x1cdc39d871d0ef2 0x2a945f1892d07d6 0x22ec336836300ee 0x247a056c1bb0aca))) (q (q (w 0x1cc465883850a1a 0x2a0439b873b0eda 0x24ca240c29d07d6 0x14363a786730916) (w 0x143453e8b43157d 0xfac14e84811ab6 0x24bc7098077125a 0x6cc2a281bb015a)) (q (w 0x1594042817b0fa6 0x195c5e840ad8ff6 0x6ce0188cf082f7 0x2c0a240c86d0f19) (w 0x75405687a91b1e 0x97c180872a8a1b 0x6843c68c37119a 0x2b4358850d0462)))) (q (q (q (w 0x1caa0d0c2dd03aa 0x2c412f8301047a 0xa140b28c37119a 0x237a11ec42500e6) (w 0x15cc241450d89fe 0x13fc633850d0ca6 0x68405681d50cca 0x2b120d0c1130fee)) (q (w 0x278c037836b0c5e 0x95c633450d824e 0x1e340d08e3b1136 0x2b435887f7047a) (w 0x1b1a0d0c2dd03aa 0x1f3c2f6864912fe 0x37ac05686650342 0x8bc48988f08343))) (q (q (w 0x182c20a871c847b 0x6841c542579376 0xe2e0898bf68343 0x15ee241857b0d8d) (w 0x21ea302c6790dad 0x1b0c366864b090e 0x19942f686c71bd6 0x37ac08980ad0342)) (q (w 0x2b66f580ad09fe 0x1fc42d0892f15f5 0x1d0e61b878c8343 0x1fc23c4c64b1875) (w 0x25ec47f47cf9b16 0x2a146a7846717e6 0x21de33681690966 0x35fc471863f0ab1)))))) (q (q (q (q (q (w 0x291a44dc58f0aba 0x1fcc16e853d1c0a 0x67456348d7815a 0x226c38187cb0fa6) (w 0xd6c46b87f116de 0x110c4dd8a810b42 0x138407580e50cde 0x2fcc1f687271c06)) (q (w 0x2cdc2e884b308ce 0x180c05687f302d2 0x2b543fc8113010a 0x1f2e6f587fb09fe) (w 0x192c6a182cf0905 0x1fbc36689af1826 0x2b43fd84ff0f96 0x1f2e6f581130cce))) (q (q (w 0x5bc58987cf0999 0x21b469d80c514ca 0x2b43f982dd0f52 0x37ac2768113010a) (w 0x5c40458d888f9f 0x743e7878d0cd2 0x74c0fe82010f0a 0x378c1778e3505fa)) (q (w 0x193c226844b18a2 0x44c333863d0ca6 0xebc43a408b9bd6 0x1f3c63183928f9f) (w 0x2b404584830f9f 0x37ac27681130cce 0x226e1b58ac48117 0x167a045c08b0fdd)))) (q (q (q (w 0x21dc45d833b1a9e 0x167e0b48a850cda 0xbbc17e81fb0d65 0x199c329864f18a2) (w 0x5b46c580d890ef 0xbd43c684110ca2 0xb3c0b3851301b6 0x11f423f8c190996)) (q (w 0x26043f8865710ee 0x167c3fc8b07090e 0x180c05687f304de 0x14146f581130cce) (w 0xd0419d808b02d2 0x18fc35640d98f96 0xbd46a184a90b3f 0x219416785110b7e))) (q (q (w 0x11f423f8c190996 0xb3e0898667015a 0x1fc41b0c53d06c1 0x1fe424382cf10ee) (w 0x37ac08980ad0fe6 0xcec04581690a0a 0xb3e18b87cb0682 0xb3c59b8323050d)) (q (w 0x5a43e580d906a2 0x22c0b482170116 0x1fc4694875e8117 0xdd4213895b0f1a) (w 0x11f423d864b0c7a 0x121c5e384a90996 0x14140b48421147e 0x44c33387f70f52))))) (q (q (q (q (w 0x357206cc08b1bd6 0xa1e0b8815f0cd2 0x14241478aa101e9 0x112c6f18e1d0ebe) (w 0xa1c61d8653089a 0x265c61b878d02e2 0x1fbc15584ed098a 0x1fe40dd87d301b2)) (q (w 0x199c3fb82dd0f52 0x2b40458deb0226 0x1fc44f6892481b3 0x15c44d9856d07fa) (w 0x6dc17e820303f6 0x24641a08c5105de 0x1fcc4cb866d0676 0x37ac08986670fee))) (q (q (w 0x18f406c80ad0116 0x5bc36b40f58ca6 0x1fec27f86c11382 0x44c333864b01ea) (w 0x22c06c86871bd6 0x1f3c36b40f5815a 0x199c27f8bf70906 0xa1c3a141fb8226)) (q (w 0x8b42418b530fde 0x19b42658919060e 0x7ec3fd899713d2 0x44c06c868701ea) (w 0x22c3fb8deb0cce 0x1452045c0ad0fe6 0xf2434740ad81be 0x140a06cc4b50a1e)))) (q (q (q (w 0x276437140df8116 0xb8c5af856e81eb 0x7ee319843f0c5e 0x2ea101c3970ba1) (w 0x18a419e868f1982 0x247c22c82030ade 0x12cc39381c103f6 0x358a101c08b0fd2)) (q (w 0x1b1c31c866b1246 0x247c22c87f106b6 0xa1e3fd87f30bda 0x1d9c155c33d0dc5) (w 0x1f5a167c363079a 0x16242a08ca710f2 0x2dfc37944278bda 0x1fc445d833d0696))) (q (q (w 0x33042d082cf084e 0x18ac22189570d1e 0x13fc10187f3050e 0x37ac30187fb0cbe) (w 0x1f4c3f484b30e4e 0x4d2101c0df0116 0x1b245688c1709fe 0x80c3fc80df0ff6)) (q (w 0x1f4c16287ef1bd6 0xa1e08f8a4a8407 0x27d2162c5bb0c41 0x1fa428885130826) (w 0xb3e3f781690116 0x249c5b786311c09 0x1c9c6f983f9172a 0x380c07280eb17e6))))))) (q (q (q (q (q (q (w 0x1fdc4c587f3067a 0x13844dd85a1147e 0x119c2e8841107da 0x1fec10187a90966) (w 0xb3c265808501be 0x22c3f787e902d2 0x80c6e6821a884f 0xb3c26580df0ff6)) (q (w 0x9f445242038fde 0xe6c3f083f706c6 0x1fdc485842113ea 0x27dc10b876f0406) (w 0x1fa40b484270ff2 0x80e04582cf0fde 0x256c4f183751bb5 0xb3e34e88a68437))) (q (q (w 0x17b4213cc110405 0x80c06f87fb0d9a 0x32dc32589ae896b 0x4041ba87ed0cbe) (w 0x174c673857101ee 0x1fa40e08203084e 0x1b3425a87f30116 0x80c3e980df0ff6)) (q (w 0x1b3409a87f8884f 0x80c27585f30bea 0x12a4158878c826b 0x24bc06483bf1a76) (w 0x2e2c44181c506f2 0x79c2a2853d1366 0x389c10184eb084e 0x3263f9808b0fd2)))) (q (q (q (w 0x13ac36687a9145d 0x79225ac65f0406 0x68c109821900a2 0x1fc20f2c2910b1e) (w 0xbe425a81e50192 0x17d42e984270116 0x41410140c9826a 0x22c3f687e90fe6)) (q (w 0x32635880c9020b 0x682082c6b10209 0x38d431286230b1e 0x1af4340867f0b9a) (w 0x32408284eb0cbe 0x109c10187a90d9a 0x2f8c5b740c98fe6 0x32419f87fa820b))) (q (q (w 0x1fea064c08b0fd2 0x109c06480df11ca 0xe92064c2030f52 0x3f447b40df80de) (w 0x6864608202826b 0x10742d48b970d21 0x1a4411a860c83cb 0xbe61b581988427)) (q (w 0x21b43c6895d1c39 0x80c3fd8deb07fe 0xefc1cc83c087ff 0x3243fb8067165e) (w 0x29ac2048716884f 0x3243fb837f072e 0x219c0e383c08813 0x3243fb808b0fd2))))) (q (q (q (q (w 0xdfc20483be8783 0xfa421381230782 0xc042d584c31b12 0x14d425486930d1e) (w 0x1fcc1ff81a118d6 0x197c72987f7144e 0x1fec1018deb09d6 0x17dc36144098192)) (q (w 0x13ac0d085351146 0xffc3fd8deb0406 0x6a401f41a18812 0x11ec44c808700f6) (w 0x162c3f983c106ea 0x37ac27581bb0fa6 0x38422c835b0a3e 0x3243fb84a908b6))) (q (q (w 0x236c10187fb0342 0x11641ad84c3125e 0x1a1c31e843f0c9e 0x6a610184a90192) (w 0x6ec5a683371ca9 0x12f46c4809d080e 0x3243fb87a90986 0x1fec6f5865f09d6)) (q (w 0x11e444c820302e2 0x197c27581a9140e 0x147c3fd83ff1bd6 0x2ef20d0c2030342) (w 0x322c1ef860d0b16 0x38401d80390ba6 0xa3c53d830d066e 0x1ec55080b904de)))) (q (q (q (w 0x197c27587a9010e 0x6ec3e987fb0d0e 0x5c46f580c90fee 0x38447d40398406) (w 0x4b404681490182 0x26404d8785045e 0x57c10181710f52 0xe444c892b14f6)) (q (w 0x5c40d081bb0fa6 0x1fec6f584eb0f52 0xffc06487f70406 0x37dc3fc403b8902) (w 0x37ac3fd82030076 0x4b401c87848077 0x56c26184330132 0x37ac2758e4902be))) (q (q (w 0x1b2c3fc803b01ee 0xe6101816f0ff6 0x1b1c3258b590905 0x1e342128c370ba6) (w 0x3dc32f84eb0072 0x1fec1018deb0076 0x29201cc0c90fee 0x57c1c685351c3a)) (q (w 0x5bc60087f30986 0xdd420385711b12 0x192c33f85d30906 0xb8401c86c10d86) (w 0x197c275808b0fd2 0x1fec6f5803b01ee 0x22c3f4833f0406 0xee36788bc8073)))))) (q (q (q (q (q (w 0x208a045c4ef0705 0xf2c49c40c98f8e 0x13942778b3c8343 0x6ee08d81f28353) (w 0xb32101c0f91729 0x2dd2166c5410b12 0x26c0b6815d027e 0xe0e2f68b08861b)) (q (w 0x233405883170105 0x594039812701c2 0x13c453f4083850a 0x13dc53f428589ce) (w 0x10b443043c189fa 0x9b405a840e87bf 0x269a05ac8410bfa 0x276a1e0c08f0782))) (q (q (w 0x1a0c09982b7028a 0x26453f822f0eca 0x2343de809d0136 0x4ce1e08087011e) (w 0xf7c41685490169 0x13c02e805b1042 0x3dc53f87650222 0x57c098812d045e)) (q (w 0x1ef4099815d0a5e 0x21c047808d02da 0x7e441f405b8782 0x35844aa40b5905a) (w 0x2e8457180390996 0x4ce254816d0f7a 0x1eb404e84f102b9 0x5244108133105a)))) (q (q (q (w 0x424068810b1006 0x4ce096805b02da 0x7e441684ed134d 0x25541968039107e) (w 0x4cc0ad81570136 0x4ce096816d0f7a 0x29fc3d684c70169 0x55c24c8039013a)) (q (w 0x35c0a6887f02b6 0x16c0b6812d0266 0x10d42df83e6816b 0xa14027815e81af) (w 0x29fc04e842d0172 0x4ce0b784bd0986 0x50c08982fb13b9 0x1d9403d815d0cd2))) (q (q (w 0x10b405c82851352 0x130c53f809d02de 0x252c01c805b097a 0x20fc25480851042) (w 0x1e5c02d8133098a 0x941e8413382ca 0x15e44d14025847e 0x53627a8e52828b)) (q (w 0x3f42b181bb1121 0x704572834301f2 0xa1627382a68377 0x3122153c8a114b1) (w 0x2bc215bc65f09ea 0x4342204343969e 0x13ac45f43c1822a 0xf7e076892887a3))))) (q (q (q (q (w 0xb0a113c2270de5 0xc940ff83ff8476 0x109e042881e8813 0x2dec300840d1305) (w 0xc64664440d8446 0xd046cd8d508903 0xafc0718cda896b 0x140e0fc885089df)) (q (w 0x35ca200c4010871 0xdbc007454989f2 0x15e63168ba28ac7 0x14e22e6cb5311b1) (w 0x44460745398866 0xc8c1fc46018efe 0x15e62bc82be8d07 0x120a3a1c95505a9))) (q (q (w 0x20fa3c2c38709fa 0x1c01c478d9c6e 0x1ea651e8828800f 0x20823a1c0e10e85) (w 0x12f400747bd9c6e 0x207463047cb8986 0x17bc1c3829a8f9f 0x17be0fc80068537)) (q (w 0x1bca3e9c16f02b9 0x13fc3ab47e98b0a 0x89e18982268fdb 0xa5e19f833d052d) (w 0x3c00a80190f7d 0xc9455447bf8982 0x1fc605a84408fdf 0x1fce23289551a0d)))) (q (q (q (w 0x1fde078812d1ac2 0x19fc09886f90fe5 0x51c04684648fe7 0x1eb41aa47f99ac2) (w 0x5447647fb8f96 0x130c3d684bd10c3 0x219603888208f5b 0x14e2430c01910c1)) (q (w 0x10cc601453982e6 0x21e62598a3e90ef 0x240c0a480870879 0xc5c4ef41498012) (w 0xd8c5dc82251396 0x160c1c8857e887b 0x2dfc4fa8a3e8723 0x228e2ed875a9133))) (q (q (w 0x229625f84c710c1 0x14d245ec3211035 0x139443048c18866 0x139629c853302fa) (w 0xaf440d8ddd0e25 0x13b441048d78542 0x238e1ad8aca91bf 0x239640488cd0f1d)) (q (w 0xaaa344c1c10d11 0xf9c2b342ab8672 0x30404e82430f5a 0x23b60b680b904c6) (w 0x23c63c5896b1659 0x32f2342c30f0d09 0x108433a850f099e 0x188c335892291ef))))))))) (q (q (q (q (q (q (q (q (w 0x290c01c48fb8d7a 0x24962808d46922f 0x2daa280c5011b45 0x1d8a0e2c1c5038e) (w 0x239c2b3410b8216 0x18bc2a58966838f 0x1f22a5c0ed0c62 0x38b2494c0bf169a)) (q (w 0x2344c180b700a6 0x38b449440b780b2 0x29a447f492f80b2 0x19b425982c71932) (w 0x278a499c4d5099e 0x104c20d8a4915fe 0x2eec540839f00ce 0x372a49cc363168e))) (q (q (w 0x104c283871f0ee6 0x29cc22887628ee7 0x21a46fc445191ce 0x195c2a08e4d0ac2) (w 0x2dfc68148698b8a 0x1bc033886906b6 0x114401c80ed024e 0x1f9447385410ace)) (q (w 0xe3449c84b30fba 0x12a40b48505070e 0x114624e83751282 0x3cc5ba895514ad) (w 0x1d5c32d80870362 0x24e424387d90fba 0x14143d28039010a 0x14542088a3f0fc6)))) (q (q (q (w 0x5a422885110996 0x21a61ba88f102da 0x21a44a0c0ed1c05 0x114428a841b0826) (w 0x2bd4090445182d2 0x5a4478816d00b2 0x21a61ba84cb08a2 0x5e43b183890acd)) (q (w 0x2d5452b87e70362 0xe44938a730666 0x38407580ed01ca 0x239c478816d10d2) (w 0x5a410b80850fb2 0xdd449c87dd0cae 0x14ec4dc48698fca 0xe842b7846d06b6))) (q (q (w 0x19c40e892f0faa 0x195c434804112e2 0x1e940b689390fba 0x23c422887df02d2) (w 0x2143ec87e506ea 0x101429748698996 0x2e4587808f0ace 0x18c0b688e7017e)) (q (w 0x23c422880590f4a 0x2143ec87e506ea 0x144c2088bc70fc6 0xe82202c16910d2) (w 0x21a428884051632 0xf32202c16906ea 0x249c676876f1626 0x2fcc6f986f307f2))))) (q (q (q (q (w 0x31459b85070e4e 0xeec21084130052 0xe841d18127024a 0x16ca1ddc16913b2) (w 0x124c676876f018e 0x106c37983f91c9e 0x1c9c5f98df30826 0x46c0b48a3f0a2a)) (q (w 0x10141dd89d90966 0x31e1ba84510fbe 0x23c422880591a89 0x48407b84cb06ea) (w 0x1caa063c169018e 0xbfc1918c5f162a 0x2fc1378b0f06a2 0x1044209873702da))) (q (q (w 0x144c66787e3095a 0x18c0638bc70a22 0x23c420289d90776 0x1f7c0b483750f4a) (w 0x662063c45100b2 0x288a17fc555176e 0x4dc0af43bb89fe 0x16a434b413782c2)) (q (w 0xee427a8b9e82c3 0x101627e85668773 0x26448144518932 0x19a40ad815f1c36) (w 0x4dc276849c8927 0x2640b88db7009e 0x141e31c8a2a895b 0x14be2ee82550c1d)))) (q (q (q (w 0xc741518abd09dd 0x282a277c66d0626 0x8409345a98476 0x14d4276848490d3) (w 0x68420e83a491e3 0xcbe19780389207 0xe20d5c1ab0071 0xb4c01c419f833e)) (q (w 0xb5e16b803885a7 0xe216dc2db0071 0xb5401c485990b2 0xb6616c803885ab) (w 0xe2168c2d10071 0x216c01c487f90fe 0x3ce079803890b7 0xe2078c0f10071))) (q (q (w 0x196c01c46598cb2 0xb2e16580388cb7 0xe20d2c1a50071 0xab401c42f785ee) (w 0xabe1578038855b 0xe2194c3290071 0x6b401c41a7834e 0x6c60d88038835b)) (q (w 0xe217ec2b905f9 0xccc01c42c98592 0xcc619880388667 0xe245ac8b50071) (w 0x24fc01c48ad915a 0x24e615c894c925f 0xe247ec8fd0071 0x277401c493f92aa)))))) (q (q (q (q (q (w 0x237646e8038929b 0xe24aaca030071 0x27bc01c495b93fe 0x259e539803892bb) (w 0xe2409c8130071 0x2c1401c497f94ae 0x231e46380389307 0xe20dac1b50071)) (q (w 0x2dc401c4247848e 0x262e5eb8038930b 0xe24cbcbed0071 0x317401c48a99152) (w 0x26ae63680389353 0xe24dbca870071 0x2ed401c49b99642 0x272e67d8038938b))) (q (q (w 0xe24edcd190071 0x224c01c43b5876a 0x257e4af80389127 0xe24eecd0f0071) (w 0x1fd401c49df9782 0x267615c899c8feb 0xe2094c1290071 0x119401c438f871e)) (q (w 0x279615c89e488cb 0xe21a3c3470071 0x227c01c49ef9af6 0x1c2e3858038913f) (w 0xe2455c8ab0071 0x347c01c49f5948a 0x1a7615c869c93ff 0x1a82235c46b0071)))) (q (q (q (w 0x1c6401c46a18572 0x15462a880388e33 0xe224dc49b0071 0xc5401c45258a4a) (w 0x8a61148038862b 0xe20edc1db0071 0xae43e140338066 0xae615c82ce8f87)) (q (w 0xe2167c9fd0071 0x113c01c49fb93f6 0x27f65808038889f 0xe23a1c7430071) (w 0x1fdc01c42cd859a 0x1fce3f980388fef 0xe23fcc7f90071 0x844b04039887a))) (q (q (w 0xa0c0fb40238046 0x172c1fe8ab2887b 0x172c1fe83a29407 0x289e1b18820940f) (w 0x279e07789e70585 0x183a515cd8709b9 0x27ac2ae4a35882a 0x183c1d1863b036e)) (q (w 0x7d41ad81870b42 0x10f44fc84250ef6 0x180c1418075139a 0x33cc113407583ce) (w 0xb0a113c66d1376 0x4243be443d8312 0xf4c2ae463b821e 0x16924e6c5bb0c4e))))) (q (q (q (q (w 0x1834676830104aa 0xc1c44781ff19e6 0x181436145a58cda 0x2872302c65d0d8e) (w 0x13ec23985f70c92 0x1a04157865489f7 0x1bcc1b48b648d03 0x27ae2d189bb13da)) (q (w 0x269649f89a508c9 0xca6157832905b1 0x1a0a4aec95d0abd 0x358449f46838636) (w 0x335437247f98ff2 0x18746b54a3d8372 0x32e2521c5a30b56 0x4b42204a4582de))) (q (q (w 0x19fc27a86bc948f 0xcc0034a578cbe 0x29ce225828494d3 0x12bc22284151cad) (w 0x117c22e83a1073e 0x18dc32382d694f7 0x1c7c3aa84da94ff 0x11fc28c848289b7)) (q (w 0x14660c48c8288ff 0x2a1e1b18b1d0b01 0x1a4c5d183cf0b65 0x2d4c1954aa18642) (w 0x2aa603281f68657 0xc5c1908d051051 0x2bc60c38be695c7 0x24c419087c918fd)))) (q (q (q (w 0x29245644af58966 0x18c450f880e9593 0xb0c15f8189031a 0x2c06448880a943f) (w 0x157202ec05d1bcd 0x2cfa582c5bd035a 0x37fc2ae4b078c86 0x155c61c897e9613)) (q (w 0x20ec3af878a8aaf 0x364a58cc7a50462 0x1b346064b1d82e6 0xb640d684649643) (w 0x6ac16c4b2d927e 0x127a5a3c32f167f 0x1d9c3b686e316a6 0x13dc202449f8b66))) (q (q (w 0x337408182ac880b 0x266c19f804d1606 0x5140db82590c5a 0x1ac4154833b1346) (w 0x13466e41038fb2 0xaa60428102828b 0xcb43af8e2b0809 0x1f643f287a5066a)) (q (w 0x12c1634405810a 0x8b41fc8a6b16de 0x1e2c41d886d1a76 0xcec1a087e30532) (w 0x10fc23f429989da 0x2dbc1e18ca310ea 0x2c643f2866d07f2 0xd043f284ed0532))))))) (q (q (q (q (q (q (w 0x266c08986670676 0x10643ed42998d62 0x1f9444785e10532 0xa66154849d0a8a) (w 0x59c3c5816d1251 0x2d14130826703b2 0x195c3d285e30462 0x333c542833b0b72)) (q (w 0x36c0b485130822 0x1ac44cd86670226 0xaa43f18299093a 0xc5c357833281b7) (w 0x36c35c8cbf0c5a 0x1f8c14c85b90cae 0x2fac31140db8552 0x3144241805f1c5a))) (q (q (w 0x266c2e984ed0226 0x2204325866b0d72 0x1f6c3678baf1192 0xa6432b85b901b6) (w 0x1f8c3588565093a 0x8fc24f405f8552 0x12cc47f80d90602 0x1f9206cc66d1932)) (q (w 0x17c3f38c530832 0x37dc24e40db9b32 0x25ac2128de08533 0x14d40b181730f16) (w 0x192432585951ba2 0x13ac32f87e30d82 0xaa42188ad28553 0x3782154c56509d6)))) (q (q (q (w 0x59420885670896 0x1e2c4b585350116 0x13ac32f82b102de 0x14a4041878a8bc3) (w 0x2b4c20884c9085a 0x5342b384c989d6 0x197c15485e10fc6 0x14c42088082829b)) (q (w 0x2c2154c8770f16 0x25ac21289f9004a 0xaa2012c78b1bd2 0x109404140b182de) (w 0x1bcc4f68b388107 0x1d8c0898a988553 0xf9c58a836f0faa 0x12bc2d089670e6e))) (q (q (w 0xf0c3938d2f1992 0x1e243ea4529811e 0x276419e86c706ea 0x197c2b282510bfe) (w 0xf0c29482a88bc3 0x9f43358a0c8a53 0x14a22ffc9190b56 0x1f8c2ff83af0bc2)) (q (w 0x12b411445298cbe 0x1abe18b832102a2 0x23c27584150a52 0x1f8c3f280830f16) (w 0x36c3ed82990d9a 0x3782294c05f0fce 0x322c03186c70c96 0xd4413780bd0182))))) (q (q (q (q (w 0x1684697476d8cbe 0xd6c1bc83e70552 0x1e261e183a50746 0x203c04d898b1349) (w 0x19c08f80b91b6e 0x17843c4806300de 0x14a4357876d0bfe 0x149c041878b011e)) (q (w 0x1e941d780b10a56 0x1f8c3f284eb0cbe 0x1f6c14c814d0d9a 0x159402f87e701b6) (w 0x90c583855a8163 0x3041318c8b0482 0x1f0c2ab45298172 0xc4016855f0aba))) (q (q (w 0x11fa016c07d12c6 0x13c029885d0c9e 0xf8a016c02d0012 0x14e1ba856b0ba6) (w 0x14c23f81110215 0x236c324864f0a76 0xb42948037010e 0x13ac32f85310b2a)) (q (w 0x1f8c466878b02e6 0x159414c814d0d9a 0x10b41dc85668217 0x1e2c08583e38a4e) (w 0x1b343f1865f119a 0xf8a085c14d0aca 0x22ac3b143e38cbe 0x11fc1e0811105f6)))) (q (q (q (w 0x1924327853b00a6 0x197c01b808711b6 0x14e36685650b2a 0x9041218d310ab9) (w 0x14c060826302a2 0xf8c2988595005a 0x1b34275865f02e6 0xc8418b8565029a)) (q (w 0xb614c87e50216 0x30dc37685d90dc5 0x1e2c0b28db5004a 0xc8c18d802d004b) (w 0x1b343f187e50216 0x2c4016c299029a 0x36c3ed805f0fce 0x3b4471874080a7))) (q (q (w 0xac42ca80b18642 0x14c32d84e30f16 0xa643f2856509d6 0x17c3f380db0fb6) (w 0x19fc5394053893a 0x1e2a06dc49d00bf 0x5bc29a80830866 0x13ac06d84c90ace)) (q (w 0x213468440db893a 0x11942d0812304a2 0x23b429283e700c6 0x15043d2835b06ca) (w 0x23c1d982990fca 0x126c3b1410b8866 0x1a4423f85a10222 0x29ec315843f06ea)))))) (q (q (q (q (q (w 0x31ac2a0810b08ba 0x198c27585ff01b6 0x10cc357849d12ce 0x1f8c041878b011e) (w 0x42e14c87e502de 0x98c4fe8b8f02bd 0x269411186f90136 0x23c219810b01c2)) (q (w 0xbec24e84eb0f4a 0x1f540b780830f16 0x10b4594410b8fc6 0x26942b380a30bfa) (w 0x5bc27587a50fe6 0x149c09c84ac84c7 0x44404c8757198a 0x42c131822901e6))) (q (q (w 0x36c24e84eb0f4a 0x1f8c0b780830f16 0xa643f287d5183e 0xafc14f8b5681b7) (w 0xc8417e80ed0217 0xa643f280db0066 0x332415440db893a 0x1a3453c88a284c7)) (q (w 0x176c11382630602 0x223c63584090bba 0x393c093426381da 0x18d4152834b0767) (w 0xf8e07684430ce6 0x1bcc25c8bdf08b5 0x3b4389873907c6 0xcec18f822d0ea2)))) (q (q (q (w 0xd7420e8b8087c7 0x8b439983e3074e 0xf8e1a08085063e 0xf8c15f829f1bb1) (w 0xcc076826305fa 0x1f7c24e86630a8a 0x316c0ff42638a0a 0x1f9c131899a87c7)) (q (w 0x14c3ef87e301b6 0x21c079815084c7 0x98c30d87da88ff 0xcb450d42638fc6) (w 0x14442898b750ee6 0x59c0b48a810f16 0x1f9c30187a50fb6 0xae413287188937))) (q (q (w 0x374436787b70076 0xee32b85410b12 0x59c3c5816d0935 0xf0c6e8803b0fb6) (w 0xd6c01b803d06e2 0x314c2dc8db91ac6 0x16242a087a50cae 0xee02987df04c6)) (q (w 0x59e05880331335 0x205436688190acd 0x1f642f485890bda 0x10643ed8167010a) (w 0x98c2c4803b0fca 0x2dba01dc0530fbe 0x2fcc4fb805387da 0x5a42e88167842e))))) (q (q (q (q (w 0x31fa131c4b310f2 0x182c1a785a111ea 0x1f8c2108ac30a2a 0x2bd432d899b0bda) (w 0x174c3f284b30a82 0xae657a803284cb 0x1f92132c7e504ca 0x2c8c3f342b98572)) (q (w 0x1f8a20cc8ff0d1e 0x1564167835b129e 0x2bd432d84190b42 0x9942be83750572) (w 0x198c2a0803b0996 0x16c2132c7e50966 0x29dc3b382371586 0xf41b883c30e3a))) (q (q (w 0x15142d085590ab6 0x106624387568573 0x15646dc803d0a0a 0xae472287e30b72) (w 0x195c2a08687099e 0xec26584d504ca 0x237215cc5d30f4a 0x182c2d08df90d42)) (q (w 0x17e452a87e30842 0x174c15c87e70bda 0x150401d84cb0f4a 0x99432b85050cc6) (w 0x1f9c62986048573 0x106224dc03b0996 0x1e942ac855b007a 0xec2a086570996)))) (q (q (q (w 0x391220cc50504ca 0x16842dc87e30d6e 0x99415c849b0832 0x1f9a132c03b0a0a) (w 0x1f543ed833f01b6 0x16942ee82268573 0x23cc2b34227858e 0x1e942e385c5045e)) (q (w 0x182a20cc6630a82 0x2ad426d449b882a 0x1f944dd8c6b044e 0xae401982e90832) (w 0x994230803b0fc6 0x15042be838706ea 0x8ba113c5a10cc6 0x198c2a082e911e6))) (q (q (w 0xba632682848573 0xba432a84a50fa5 0x112c15c81e104ce 0x89c2de85bb0ace) (w 0x1f6c01d84cb0f4a 0x15f41c38d1704ca 0x89e33185410afe 0xe8421280631b7d)) (q (w 0x98413387e3073e 0x15fc68b81e10fae 0x2582130c57d06ea 0x35e4130803301da) (w 0xd6c01b8187007a 0x150411385590ab6 0x8741ef403d8cc6 0x2c43f2421d81da)))))))) (q (q (q (q (q (q (w 0xf601e865b0cae 0x137c61d8bc51605 0x18f401e803b0996 0x17b406d42278c7e) (w 0x1f6c11382618fce 0x313a113c03d04ca 0x61c4b042b98d3a 0x3b42ac855b06b6)) (q (w 0x16843e8860a85d3 0x1f8c0768bf505d2 0xec05887e50572 0x9943ed854108c2) (w 0x89e113803d0ba6 0x984113803309bd 0xf613287db007a 0x89e01e858901b5))) (q (q (w 0x11ec70487431269 0x1e9424382fb02d2 0x15cc2fc82270fb6 0x1f9c01e803b0996) (w 0x132c06d860484c3 0x1f9c01e85890076 0x2b6c5fd40db84c2 0x1f6c24380ed018e)) (q (w 0xec26580db044e 0x307c3f240db8fce 0x1f5406d865b0cae 0x1f8c43c87da81b7) (w 0x99637c87a284c3 0x1e9413087e50cf2 0x1624113803b0996 0x36e06d87e7007a)))) (q (q (q (w 0xbaa113c4e30f15 0x194c17742618aee 0x132c33182610906 0xbf4089803d0076) (w 0x137c06d403d8066 0x1cbc5c0403d807a 0x85c143845e81b7 0x1d6c65e84b106ba)) (q (w 0x108426784d51c8a 0x1c3a130c7df0baa 0x1d54307860b046e 0x118444384dd083a) (w 0x11b44cd42878baa 0x14ec076865b048a 0xe5c3c5856b02e2 0x1ac426587a5084a))) (q (q (w 0x2d0c1ad8bf501c2 0x1f7c2ea803b0916 0xd241544245807a 0x183c30582370b6e) (w 0x175414383a9048a 0x151401d82610fb6 0x33a130c03d0fbe 0xb8432d812b0e5a)) (q (w 0x337449385590dee 0x1142d082210e26 0x18bc29d860b046e 0xe8c1ad83650c62) (w 0x2bcc20a87e10ae2 0x9841d583f10736 0x1754301803b0b2a 0x14ba067c03d0fbe))))) (q (q (q (q (w 0x914443412b8842 0x118429783ed083a 0xcec067812b0fb6 0x11b43c540cf8076) (w 0x85c379823104f6 0x1e2a095c7a5069a 0xd440b1816b080a 0x4ae08983170256)) (q (w 0x350c61d81b71b9d 0x44c09586ad0c96 0x1f7c358833b1336 0x106c1cf412b8d0e) (w 0x1adc095416b86ba 0xec26a84cf0996 0x16e432b803d0682 0x89a095c0cf0fc6))) (q (q (w 0x1f6c62783330cfa 0x1f8c01d84cb0256 0x47c1d2412b819e 0x25ec1ae841b042e) (w 0x23fc1bf823f165e 0x13542598c991266 0xe02110c66d099e 0xb1c22283a506fe)) (q (w 0x16cc22f84590b0a 0xe8a113c8ff079a 0xfb419f8571192e 0x122c4f685e307e2) (w 0x1dbc3838227096e 0xc8c341870f0e26 0x6dc58142278636 0x1adc4cd8571055a)))) (q (q (q (w 0x284a122c6b10812 0x115c12242618676 0x98444383f10736 0x7fc48d887d096e) (w 0x4ac3f28221044e 0xec2a280cf0682 0x33e01e87df08c2 0x4ae1f686db0fc1)) (q (w 0x88625584b109c1 0x8ec435860312f5 0x255c519891b0b2a 0x15141908af51b42) (w 0x2692113c7e50966 0x3840b68a1304a2 0x12545fa89bb1982 0x1c9c3f387a509c2))) (q (q (w 0x1742122c7e50966 0x28fc12242618836 0x11a43c5822704c2 0xec2a287e50966) (w 0x89e067803d08c2 0x89c6298a3f0fc5 0xec11080cf0fce 0x2f72110c0cf08c2)) (q (w 0x2f241cd860b0a76 0x195c62987e30b2a 0x33c3f3803d0fbe 0x884209803b07ee) (w 0x89c2e887e4844f 0x1652110c2210826 0x196c2ac814d0d9a 0x1a4c34783210b42)))))) (q (q (q (q (w 0x8843ed82990fca 0xf43ef80cf0fce 0x1f8c2ca8aac844f 0x33c3f3814d0d9a) (w 0x14ec1f682210fb6 0xd6c1f883f70ad6 0xf43ef803b0736 0x914484865a848b)) (q (w 0x14ec1ad822708ae 0x15ac1cd86310c52 0xa643f2803d0fbe 0x33c3f382210fb6) (w 0x89e01d83f107ee 0x1d0448d835d09b5 0xec0a6865b0642 0x1f6c14c87e508c2))) (q (q (w 0x89c06787e70442 0x2dca0a6c03d0fbe 0x1c9c012802d02e6 0xc5c07084951982) (w 0x2fd43e4865b1236 0x136c2458b430b2a 0x53436687e318d6 0x1f9401d8461044e)) (q (w 0x1f9c11087db0532 0x127401e87df019e 0x444050815e804b 0x2f32016c52109d2) (w 0x25fc1178317109e 0xb6c323864d055e 0xee3b1895b0362 0xbec4b3802d1316)))) (q (w 0x130c25e85670f4a 0x13143f289390cb6 0x2143ec80250952 0x19ac2fe86bc805b) (w 0x24fc43e86930fce 0x1ec7a5062e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,1026874047126208553),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(15,22542538678277),(17,29138400387077),(18,125908846706728),(22,8449622214984359804968),(25,127008962437172),(27,1613965),(28,828731058497036340),(29,22290453686405876721241951073267969797119837372456),(30,42540285887587752571345949393049518120),(41,1010196855121254346185310306348),(44,15436669071),(45,125354057506916),(46,1107994922022486151),(47,140202833830103),(48,7305658333200229924999),(53,2147622917),(54,2751643653),(56,117654522871849),(58,1108011409998159889),(63,11275468937),(64,131953274978448),(65,120957017399313),(66,87),(69,77380661380305079072579744),(75,10773348932546904498180),(83,42374010715946587046437488984683856004),(85,364824557313466377),(86,37782510945688110338900000),(87,88255274419400942389723140),(88,127558717775925),(89,1955571067137462280200),(90,125354191757412),(91,8486398587000874860689),(93,33853944789815585354924076),(99,109412682047528),(100,9408979020803109339222),(105,139103657795686),(106,628947897750361596845895303334),(107,76473450412173454421926028),(108,4686036006255010259038),(109,14462706768234649600068),(111,5369266181),(120,10000425012),(121,10000310324),(122,1751956884594049068),(125,1966243),(127,631424986975576898877453369392),(129,50779570405772536614404136),(130,123315045791163794487607340),(133,77076953929147245771792404),(140,131406874075174),(148,1040432130579152948),(149,508967237408383021),(153,1026944424930476065),(154,3691151367),(155,122055858233486),(162,21460573363691889757585447),(164,594277717488728213050944028805),(167,1004423675800354956),(169,9335151512112766689501),(170,8301732974134400450693),(176,563012082002927676),(179,2535578529251983314783560406589472),(181,6510190662),(186,224853684822022),(187,38085295888482371839295534),(188,77078356151924928558661780),(189,9335178527112722612397),(190,9445746396616225054880),(194,1031413933254680597),(200,55528558764037),(201,67627347927078),(202,55528894341140),(204,10773132750418941878276),(205,10773348923201055662084),(206,10773348927599370608644),(207,95119098552372),(208,68727664648261),(210,92919806599220),(211,125905424130100),(212,9408852910117939150934),(213,95118829854772),(214,125905692565556),(216,125905155432500),(217,8707908163810150654085),(218,633901773084911518939671232564),(220,17531453724441157293981700),(221,572013781216305193),(226,3800290518202077995029),(227,9335020888480307019816),(228,10846928735012546469894),(229,88859811125191751070040070),(230,68727664844845),(237,69217939977452939333476404),(239,17114833059),(240,819750800968704134),(241,1035923583082487942),(242,563017031214538785),(244,77380661434351573739995298),(245,4612140932571314167849),(252,8389402677),(253,74357129228998971589320742),(255,69827377856572),(257,255033179546539802133392449540),(258,311995046039244553918423367756),(262,30829748429675369062522886),(264,89618654216292),(265,4612235519711716933677),(267,6510190624),(269,74357129229024811320737812),(270,68726792036388),(271,77078097879507244292989088),(274,68727060865044),(276,131951395651636),(277,6510313552),(278,27113021484),(279,102266259734690),(286,5172618633494152180603390147264674),(291,4949472500775003036319003790442548),(292,91812442480676),(294,138554371768461),(297,55528894357545),(299,14352129901429242298444),(302,3763523143490420776966),(305,563004935513038903),(306,5172640922157441513648400490750114),(309,9076802505193597485206),(316,1783487578738401321),(322,137454054760658),(331,4095636594410358497324),(333,8892375605649576943782),(334,6778658893),(339,1787959292192882711),(340,37781809897339221321302060),(341,26105798700),(342,12282388532),(343,12550823988),(344,9408924968812025708689),(347,1148538315999994006),(350,562979093835259945),(352,3557064723),(354,72846562326921515114274992),(356,103916265316404),(357,134702859493428),(358,1085494519158644788),(359,596759038729724023150615117876),(360,846777896022474804),(361,9002857885867223318580),(362,9002857885867223187508),(363,9002839868169239298100),(364,9002857882567748780084),(365,101166680678452),(372,9003074085041039228981),(373,101167352037526),(377,3557031958),(379,101717107875892),(380,30527295604833428774658052),(382,12416516149),(383,5922773123432248464595466318053380),(385,9371959419221404950654),(386,1157565307067269232),(387,563017031214809165),(388,1144052852273717341),(389,1783494177419018308),(390,8892330557007174426769),(392,9408924968811891450001),(393,563017031214342189),(394,70126147164345635039248436),(404,1098981124422664244),(405,8214690364031415881901383115702304),(406,139100905914530),(407,12684992564),(408,139100905906228),(409,16980090932),(411,1148553160883421371),(417,454916894852644884),(419,1031427681043161140),(425,887298196832829572),(426,896305396087570564),(427,950348591616016516),(428,124804368744580),(431,68727060881509),(432,37480500892229789945331758),(435,55528894136325),(437,19663724553),(438,68727060865077),(440,13691822212),(441,15302434948),(443,74357830281905344559308966),(445,127005875388551),(446,1819524076835577909),(449,1148550411634614494),(453,9445881515600565166263),(455,1040457421158686772),(456,42207978933214922353554044360693432480),(457,126457663250566),(458,126458401448087),(461,6375989316),(470,224306412503116),(472,923326993851793540),(473,218255205761042),(474,1107986124989710388),(475,932334193106534532),(476,9408947489558740271319),(477,77380661402831872966623394),(478,986377388634980484),(479,414374051772399622),(480,1080982120351064196),(483,4575224926977057759310),(486,13429734148748914237484),(488,633902378027459205012183679138),(490,9445746397715736666272),(492,1153060609002676285),(493,117657543164036),(495,6174449700),(497,314474553079665030200849547310),(498,9445881521099734106327),(506,13221224527),(508,224854020571180),(509,161084493905996),(510,69827377619015),(511,490925348289355796),(512,1080995317242536140),(513,7637744768020833730696),(517,9408947485154250383430),(518,76775645059141412754555025),(527,14831984737),(531,15034138720),(541,218256749363220),(542,270245117720600596),(544,131951194325124),(547,1013430322749120654),(548,8560329705974398378119),(551,7932928714642998607924),(552,8228243270603300470824),(554,1139534415212601471),(561,76473450434700800018735264),(562,1148513574035144756),(563,68725986926624),(565,127005875314740),(566,8191322743263783567505),(567,2515298598550835377058386100469804),(569,9408884439714182652111),(571,16107880560),(573,999917878962077846),(575,8117414157132810461236),(576,483381),(583,1837537925454864445),(585,72543851211628795051294865),(587,9298172442926566744188),(589,62129789829199),(590,14362673192),(591,2576175538527528278741005420150828),(592,140754603131099),(593,77078282306397989200248994),(595,1319588229816950830),(602,1819524072003149856),(614,8191138089631076319382),(616,68722496970784),(617,8855401018065590468616),(619,69826572550191),(620,9335137992517053178016),(624,4649007398023202455628),(625,434193),(626,633902377990565719615758139537),(631,38388006967722100727808006),(637,1148545463832207567),(640,1148531715171598481),(641,1135039055009685557),(643,1130533264211607716),(644,9335043388883439091857),(646,3726548576253977559060),(652,490921499461754888),(653,6778486837),(654,563012082741321796),(657,463924641380319239),(662,8389435445),(668,9445746396616225038481),(671,213861857525859),(673,75566940623003356736667826),(675,42041906573286160531337529889851080849),(676,140202430693526),(677,6778806325),(680,9482766002593492795444),(686,1062977070777794724),(689,1031444175261311109),(691,981897982156013608),(700,563009331076177940),(701,5172633493308279950223075567788182),(704,6778748964),(706,8389271629),(712,6913015855),(713,131951059345446),(716,56631425835015),(717,55528894308372),(718,508950742452011053),(719,9335178530961013309619),(722,572025879736991852),(724,4685981958108189401125),(731,37480722248663321169739820),(737,8892321549808993599661),(741,69827377635407),(742,38387564173826530413551648),(743,1135039063399170220),(744,8389402704),(753,38387490413869084560539692),(755,53332622934095),(756,1085494519158989007),(759,1026889441027473449),(765,127558852305022),(768,571993588077150684661041627190),(770,9408920472359827931358),(772,139103590449315),(778,1148557008301678808),(780,2089231806845364757556692634476548),(782,161082346160172),(783,56628540153892),(797,963870935705747542),(812,16980549684),(813,16443547700),(820,123708950888593),(826,69825498677327),(827,30240126869509),(830,1139543211977195665),(832,77078097897519442973646900),(834,1144052860663316669),(836,508963386433019940),(837,563017579627978772),(842,88255274414892394825711620),(845,1144032512986611838),(850,1153060609606852813),(853,1153060608667254972),(857,9335137994716478775460),(858,572018182148735026),(863,1153061709319946447),(865,140754603065566),(866,138553766936645),(873,9445872502353861918882),(876,213856219611140),(878,216055242866692),(879,454893802491289620),(880,9335097462319832473764),(881,213858904293420),(882,222652312633348),(883,3318039),(884,224851335888900),(885,1148536116372308118),(888,4575301489820795904048),(889,3320765255823988736044),(890,1139548160047939757),(892,1148555359436914863),(894,3219749),(895,3252517),(897,3350821),(898,3186983),(900,3252519),(901,1098979475088113716),(902,3350823),(903,216057927548972),(904,5369266217),(905,217707194990636),(906,981897982156128310),(907,222105241501740),(908,77380587593326032367927348),(909,572006635934416940),(910,213861052039244),(911,216060075294796),(912,29139474325524),(913,4575067281746565644332),(915,8389361723),(916,4575224925327723184148),(917,567485442510143532),(918,218256615055366),(920,3252551),(921,3318087),(923,222657145061452),(925,217709342736460),(926,17047404670),(927,4697686021),(928,4563894325),(931,3318097),(932,161085299392611),(933,217711691669582),(935,4575224926977527496780),(936,3318109),(937,9003056068993060470933),(940,3318111),(941,37783101318059662709833774),(942,123157517164640),(943,999893686149103761),(944,6494042131851214160008),(945,756685010740740136),(946,1026900988382969956),(949,2990429),(952,1134987379439861884),(953,2576168110887034298529327126028364),(954,1143994578694602878),(955,9445872497398072770613),(957,9003092097782495125521),(958,963850593599782998),(959,819735405523927094),(960,1035908187637710950),(961,1008886589873487968),(962,9076838533990616522902),(963,9261373532570748764310),(966,1135032458744864809),(968,1040432681274671254),(973,454916894853013536),(977,76473782494107423305220258),(979,6510051376),(980,76170222351147474696445993),(981,9445872431975855726633),(982,131956496638158),(983,54429382639636),(984,486444288650321940),(985,13691822245),(987,9335137996365679403184),(989,628949711360505988119847649435),(990,1026938368556441641),(991,9335065932723857768561),(992,1139543211977138321),(994,69826572460119),(995,140204713058535),(996,8560320643240007475221),(997,123709890871429),(999,2068939489489641863547187101761540),(1008,62128782958640),(1012,37782252641724884092043308),(1013,463926290647785513),(1014,9408879927867479441540),(1015,309503447969474753250602401796),(1016,8855464055819211931748),(1018,1026902637650149428),(1019,77077212084472447358869556),(1020,631416521395998292612352188468),(1021,8302030241950000758918),(1022,454900949786730537),(1027,62129655373872),(1031,18135842856281024290144260),(1032,18135842856281025699545094),(1033,604183654732187160241427783732),(1034,1148550411634614491),(1035,130300651741244),(1037,32989040254996),(1038,2617507847),(1042,140204712927415),(1048,37936372719621),(1053,8388976657),(1057,1148557009711014110),(1061,722987208006830026910370938884),(1062,8389492795),(1063,1148555360443424943),(1067,14905203422929881440260),(1068,1107986675685048372),(1069,846777896357896244),(1071,68726725247044),(1072,131956026753228),(1073,4026982453),(1074,125358687567913),(1075,463909248217432086),(1076,20343112761349),(1077,6510231629),(1078,180241),(1079,1071984270166614182),(1080,77077507516117049700319382),(1081,1153061708313116883),(1084,8389533793),(1085,9408839395470833500310),(1086,69827377725500),(1087,846764700742025268),(1089,60480052568134),(1090,9408924941870836269201),(1091,3542202753600629358668),(1092,9408979022454189686972),(1093,1148557008704381135),(1094,1148519072331612310),(1095,69827377872990),(1096,30240126828564),(1097,1139548160853286964),(1098,140204712976609),(1099,9445881522748867313852),(1100,508960088770666528),(1101,30528992813381198381391876),(1102,1148557009576796348),(1103,1112492474402766900),(1104,30240126795781),(1106,139104328851662),(1107,9445872508951536042172),(1108,1148557009375502388),(1110,1153060609606778932),(1111,1153060607593439420),(1112,9445872508950931939516),(1113,1153060609002676412),(1114,1139511873076625460),(1115,828762948495548566),(1116,56631627382820),(1117,8389435469),(1118,68723168157716),(1119,77380661380303427321823394),(1120,77379554490089513793355921),(1121,9076626847212990808115),(1122,37387422310420),(1123,1153060609606819892),(1125,968375087236669494),(1126,7583793169),(1127,74357940935341591244529842),(1128,201766424133708),(1129,33854018585810625662386222),(1130,9445881522749001547998),(1131,37781145733485025370161193),(1132,1819524076029780000),(1134,1139514621251829812),(1135,1026944425064693846),(1136,32989040255012),(1138,1080963975791214646),(1139,16980336855),(1140,631425288912419899384035377314),(1141,9335097462319832735908),(1143,59380406648900),(1144,9445746396616292171936),(1147,314474250848354254928254566476),(1148,454892702644117542),(1149,42540468488705584999568901700238418012),(1150,1139511873076502580),(1151,69827377856604),(1152,34156176249234388490338350),(1153,563017031214538760),(1154,88859811120683203371794438),(1155,8855464076159572877366),(1157,62128917282848),(1158,633898146676441616215547707565),(1159,9445818464106941382829),(1160,77078319244940828349309135),(1161,1148555905367113890),(1162,68723033899040),(1163,9002857885867223064628),(1164,68727664943149),(1165,68725852823612),(1166,34156250045217882449068076),(1167,6778749010),(1168,633902378470253129724186075168),(1169,130300517498972),(1170,9408965512752537010326),(1171,218254266122244),(1173,122058341351574),(1174,4698177577),(1175,9002857885867558862900),(1176,68725651185684),(1179,125356539945014),(1180,756673463049429032),(1181,15302434981),(1182,9999974468),(1183,103915527094324),(1184,414374051772276768),(1185,62128917102633),(1186,3691421732),(1187,1044962114592628775),(1188,67623522148372),(1189,8389361717),(1190,846777894210412596),(1192,68726725287956),(1193,563009333827764284),(1194,633902378470018916152197267508),(1195,68725651431484),(1196,68725651308604),(1197,8449437545956878884916),(1198,604184865318294815094921658420),(1199,9335137992513294598196),(1202,9408915964910768808070),(1203,14429610036),(1204,8707709976289488437393),(1206,1148557009375445175),(1207,140204243271899),(1208,3691249671),(1209,1099005867796832419),(1210,13220937781),(1211,1153061709319946478),(1212,30240126844950),(1213,33853944789827131569438764),(1214,572025879736918108),(1215,9002857877070190641204),(1216,7248601189),(1217,77380587498732847335899188),(1218,1148536114828992564),(1219,29139205799955),(1220,55528894308390),(1221,756686660007526440),(1222,594278926303732231058777817224),(1223,9999974482),(1224,113260906021007),(1225,4026867729),(1226,441403896880578610),(1227,1031425481684066356),(1228,3221561382),(1229,139650191917096),(1230,123151745196053),(1231,1148531716178313370),(1232,8892267488468502978696),(1234,631415917375819353564583698484),(1235,15302574180),(1236,8449437548706731819060),(1237,9408924942419719495732),(1238,6778290196),(1239,1153061709118619873),(1240,9003042556540749717573),(1241,60480052568102),(1242,29140078297108),(1243,1139543212245655604),(1244,140754468692020),(1245,8389492827),(1246,1143994578694602807),(1247,69827377725473),(1248,631424986976148929156377477270),(1249,50583038468167),(1250,828731057691656244),(1251,563017031214735420),(1252,633893310382543038134226657313),(1253,9002857885316863524916),(1254,77380144830940816575168676),(1255,5111771407403501709985384058093728),(1256,31131795439656287464644612),(1257,224853819129864),(1258,121504558719036),(1259,110016271317446433922424869),(1260,6912786479),(1261,828731057691697204),(1262,76168451630363331237691444),(1263,9408978988359597080628),(1264,1148557009375502524),(1265,6778667028),(1266,131948911960085),(1267,4026966021),(1268,572025879736934494),(1269,37783101282024267278827564),(1270,4612104896077579534380),(1271,77078356079875578978795572),(1272,124809201172684),(1273,8892371100950437871782),(1274,76472970819325192729428020),(1275,27447975968),(1276,62129655119889),(1277,9335065899184054960180),(1278,1130504672546816052),(1279,139100570148916),(1280,74357756485896009057452200),(1281,69827377618985),(1282,72846082454832482526281868),(1283,69827377618952),(1284,6789226060323517440036),(1285,572019282331623472),(1287,15436791910),(1288,1112515566226948150),(1289,33853944789819433645621292),(1290,72846082459336082153635976),(1291,8117414159882596286597),(1292,56631627399206),(1294,1148555359906676951),(1295,34155954703637575805075462),(1296,8560329707622524969126),(1297,77380661402831873436385442),(1298,42540468488704677714836320578067284070),(1299,125358687567941),(1300,77380661380308377741394082),(1301,7099157835831164394486979466281008),(1302,633901773564567414845756317716),(1303,77380661402821424854696098),(1304,139653278580805),(1305,563000534983155748),(1306,62129789591600),(1307,30829748465705265861550086),(1308,9408974522152426143966),(1309,454896551270432809),(1310,1002748963274900479873495744516),(1311,7584096348),(1312,6493974569610130817105),(1313,309519165997400627436425879556),(1314,1153054010859307213),(1315,131951798304900),(1316,373841655125557252),(1317,62128917086216),(1318,62128917159968),(1319,1153061707440685272),(1320,563000534983155732),(1321,31131979875570177766735876),(1323,1153061708313092311),(1324,218256749289476),(1325,2751725588),(1326,495452590436704297),(1327,1567320846489067599),(1328,3025513740362999562259),(1329,495452590638030889),(1330,3173083187703512612868),(1331,837764099563724943),(1332,8523219974117707382825),(1333,27179261958),(1334,62126433837088),(1335,9482765964655509372982),(1336,56631627259945),(1338,184667377475059719),(1339,37480722248671019093557292),(1342,7248584796),(1343,1112490274037334068),(1344,6510305348),(1345,108312969494662),(1346,69825498669088),(1347,68726255231012),(1348,1153061709319749847),(1349,1153060608063275196),(1350,4501460462632102674469),(1351,1080994217999442092),(1352,62129655382057),(1353,3800470677582483324932),(1354,68725651152941),(1355,55617339886213690410459230),(1357,3221561380),(1358,77380661434362020106969276),(1359,972895731106496695),(1360,110016861820450416187842604),(1361,26391433519112),(1362,6778650665),(1363,9076807012641851195542),(1364,26391030824967),(1365,62129789599805),(1367,999917325514842247),(1368,1008928376751702166),(1369,5369282601),(1371,2751725590),(1372,74357129233564145680179283),(1373,68725986951200),(1374,572025879736918076),(1375,37480832969667857997201452),(1376,6510116881),(1377,62129789739056),(1378,88255311515560969450618884),(1379,56627600588807),(1380,3726593625445262999556),(1381,8560320682276428357652),(1382,33853465129440271045066768),(1383,138001058816150),(1384,1148557009375387855),(1386,1148557009375445207),(1387,9298127387684947132540),(1388,1148557009174143191),(1390,9999556640),(1391,6778748933),(1392,2028392006581339823277471887949828),(1393,77379960331966627763953717),(1394,463901001746030614),(1395,56631425687559),(1396,1148550411231920273),(1397,633901773380108981307044020374),(1398,2751725573),(1399,59380540940324),(1400,11073790050),(1402,1044961016020738101),(1403,1135029716073300092),(1404,77077913376038260135559344),(1405,59380540940356),(1406,55531578957860),(1407,3320765255821505380356),(1408,9297978736455073431572),(1409,118209782366374),(1410,8892375604548789968948),(1411,140203706310878),(1412,70126147029229946415054908),(1413,454917444675936324),(1414,224306882388046),(1415,1085469776657268881),(1416,16979877909),(1417,56631627014151),(1418,27112431660),(1419,1004420926618452022),(1421,596757225156310956348273868950),(1422,1013430876934627473),(1423,30239321489415),(1424,140203907621071),(1426,9408979023553701355727),(1427,8892262985418631422092),(1429,1085494518219399313),(1430,631423172959950954739241484340),(1431,50582769532934),(1432,76473450268042321884119185),(1433,9445818460806795624557),(1434,88859848225856477404135430),(1435,68725987065888),(1437,631425591254541697852643811367),(1438,981902380337037398),(1439,73751411773999945809436724),(1440,454892702778335252),(1441,6174761028),(1442,76473561164703735578198178),(1443,9002812843821622140980),(1444,463926292258414633),(1445,67103352950408152362049574),(1446,7674638256168252850309),(1448,633902378211985201893505482950),(1450,1783495277937418316),(1451,1148536114828992690),(1453,62129789444141),(1454,4021845114513342382084),(1456,70126220933327874010955926),(1457,1135007168165814326),(1459,68727060865121),(1460,37783064366026369603846160),(1462,567485442510127143),(1463,123315045791168742289932332),(1466,8892267488468502978700),(1467,9445881521099734130863),(1468,6493974569610130817159),(1470,4686036006805504139324),(1471,53331616104480),(1472,12027736550504988786756),(1473,15089670863666976956420),(1474,37480869804610860333277262),(1475,179771359150084),(1476,9261373532570816012438),(1477,68726255534157),(1480,463924644199129120),(1481,314473645795027026868936163332),(1485,631425893670518143178331570230),(1486,8389353540),(1489,68727664902197),(1490,131407076188294),(1491,119861130453143),(1492,1013430323420283030),(1494,9408979020801432281250),(1496,7584186385),(1497,9445872513900143747292),(1500,68727060865084),(1501,6778568712),(1503,8892375604549394137252),(1505,130298906689604),(1507,62128917299232),(1508,62129319985231),(1509,8389353532),(1511,7674638263316085088392),(1516,74357424237336549335089320),(1517,277327586340361188502256353288),(1520,37480832969667857997201445),(1521,8389435483),(1523,6778798116),(1524,7583858705),(1528,6778748948),(1529,68725651120160),(1530,6376087572),(1531,77380661375799829842026646),(1532,1004372544080191591),(1533,6509740052),(1534,549493036112338997),(1535,1153061708514443439),(1538,6509895700),(1540,4575301489820661661777),(1541,9445881521099398504670),(1544,140754603065569),(1545,140754603090127),(1549,9076798002144061571207),(1550,999917878962151559),(1551,8389058613),(1552,9076838537839242788999),(1553,9335137996365948010660),(1556,110016824881920223570591764),(1557,9076798001593970188423),(1558,1130525566757953671),(1559,9445746397716005175456),(1562,1013431976446263501),(1563,7584202769),(1565,999917328870719671),(1566,62129789599785),(1567,8892253978219376681096),(1568,1153061709319749815),(1569,10773348944092581953573),(1570,128108541542441),(1571,77380661380308926557970608),(1573,1108005919353659542),(1574,626473226745130295438434869281),(1576,968374537145335958),(1577,1148557009375502556),(1578,1148555359906676919),(1579,10773348929249242054660),(1580,9335178535360133562461),(1584,252556090025577527100190015492),(1586,1476550664),(1587,1148518522240155798),(1588,71939646596753318401589398),(1589,8389533773),(1591,16624574892287797841936388),(1593,1040432681274720422),(1596,1837528577726980174),(1597,88859848212345678522023942),(1598,122604070346862),(1599,68725986852924),(1600,29140078370836),(1604,563000534513369133),(1605,131957436235919),(1606,45085413138452),(1608,3557105686),(1609,970583076095590595141503926313),(1612,68727664812092),(1613,62129185767501),(1614,9408884439714383716527),(1615,9076798003793328914582),(1616,1148538315932745878),(1619,1148550411634647238),(1620,10773348927599706152964),(1621,14315123789751604518916),(1622,1080943081916432416),(1625,6308945975),(1626,9335178535360133865660),(1627,9408852905719624155286),(1629,62127776063527),(1631,626471413061253009550160543838),(1632,68727664771117),(1633,1040432131183337622),(1635,38386900045993434027507756),(1636,4027015221),(1637,1013429776952729733),(1638,1148557008301703351),(1640,2140029502323630850052),(1641,56631425810439),(1642,26391030841351),(1643,1148557008570163388),(1644,1134986279256858705),(1646,17531416839961858464342022),(1647,1008926177124515936),(1648,1139536064882180192),(1649,222105040199721),(1650,1819487238497837088),(1652,999917878961954963),(1653,414368553207504933),(1655,1067474069577007252),(1657,572024230469533775),(1658,14905230449475850674213),(1659,68723436593188),(1660,55528894382125),(1665,2878034386455107780612),(1668,2140070035821533782020),(1670,1071983720276615337),(1673,1148550411634647206),(1674,454892702644117512),(1677,140204713058519),(1678,463901001410486280),(1680,2140043011473245519876),(1681,3556950024),(1682,387342556859727892),(1685,1153061709118578919),(1688,13691822229),(1689,391851654179504150),(1690,572024229395554372),(1691,14647264289761727758386),(1692,2147647505),(1693,163857),(1694,968375087236694163),(1695,1035923583082487951),(1696,626470506108656417141298733076),(1697,138000991568022),(1701,11207573545),(1702,135252279746723),(1705,1153061709118554295),(1706,56631426146372),(1707,80273342496881),(1708,495452588557656105),(1711,53330340814865),(1713,9003096605238333579460),(1714,77380661294669605875671081),(1715,56628540211241),(1716,10773132750418941878293),(1720,13429734148748914294845),(1722,77379554490089513927573649),(1723,224857711657009),(1726,9445872500154771898528),(1728,1135026966690889852),(1731,572025879736737840),(1734,8892375604548789969060),(1736,3726512548007116963846),(1737,8302025743848468381841),(1739,1107986675685154966),(1741,222105442885678),(1742,68726725320796),(1743,4564086902801515780616983267049605),(1744,68726725247029),(1745,999912927468372113),(1747,9445746396616090845344),(1748,62127776047141),(1749,32989308690452),(1750,2515296119950599907164331102814244),(1751,30240126803988),(1752,9224371956932157210771),(1753,77380661434357069687218338),(1755,7674566190327542120583),(1756,1139543212379906212),(1757,454896551404675113),(1760,131951059345444),(1761,9999400968),(1763,6913040431),(1764,29139809861637),(1768,9003056068993060839629),(1770,6912630831),(1771,633902378027481726860758532230),(1772,1108003718182658226),(1776,74357129229057795259891720),(1782,1753251),(1783,119861130412236),(1784,486444289657118765),(1786,1148557009711014103),(1787,140204712927447),(1788,76473561182726933536538812),(1790,1148550411634647175),(1792,274745968568901670),(1793,414374051772104724),(1794,463926293533294599),(1795,37782326469233576784724014),(1796,999917878962077875),(1797,609133602681357510002217107588),(1798,76472860093812657825546295),(1799,14362787894),(1800,29140346839060),(1803,123709890871459),(1804,463926289976598566),(1805,1013431976446238865),(1807,563012083211083817),(1810,28715308972093318854197292),(1811,60480052191239),(1812,6174179347),(1815,9002839859920284385332),(1816,27447664646),(1817,69825901371471),(1819,6778429481),(1822,131400163369054),(1823,1148536114761842854),(1825,572019281996062765),(1826,62129789829217),(1827,122060488835214),(1829,846779545021481100),(1831,26642366473),(1832,7674638256168252833927),(1836,309516143387856797074471305220),(1837,563012079385419817),(1838,16913186940)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749052 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6b41e883c117ed 0x10459740a18362 0x120a067c0e11316 0x536333844d021a) (w 0x1d8c0208a6b165d 0x19b4660822d029a 0x25fc0d880a10fce 0x1e940168667007a)) (q (w 0x2143ec84e90cb6 0x159c1f48939019e 0x13143f284c3097a 0xb6012851f0952) (w 0x25fc0d889670ec5 0xb42388389007a 0x1f64274865b0a3e 0xfa449c80cf010a))) (q (q (w 0x1f9426184bd0ace 0xb601284a9098a 0x1f9c33585fd18a9 0xc5c49f887d0d26) (w 0x33a43b181b112fe 0x12a449c865b0f4a 0x259c01d403d804a 0x196c3d2803d05f6)) (q (w 0x307401284a91272 0x1f6427480cf005a 0x12f42b383e9010a 0x13143f289390986) (w 0xfea016c0250952 0xac0cd844306ba 0x3b41ef845b08be 0x143c13a87e08077)))) (q (q (q (w 0x1c743b784130b66 0x66c37d87030dc6 0x19c4519886b1b42 0x151464c862b0cde) (w 0xf649880ef0642 0x326401e862d1911 0x119c24f403d8642 0x8fc0b48a3f0636)) (q (w 0x12a42a2887d11fe 0x28601687db004a 0x1f5412882ad1659 0x2cdc5b7826307f2) (w 0x106c5f980cf0e4e 0x28fc32d85150826 0x2843f3893902d2 0x9425485450f4a))) (q (q (w 0x1f8a050c02d0fb6 0x131c2b38ad1083e 0xb43ed8025097e 0x28404287d90fca) (w 0x2b0c11b803a8443 0x15143ef85d50c16 0x1f9c21080250952 0xee01687db0442)) (q (w 0x111402380ef170d 0x5ac22f8a4b1702 0x89e210835d10d6 0x159411386b711ed) (w 0x1514210850f0076 0x21401687db0952 0x159c1f482210fce 0x1f9401284bf098e))))) (q (q (q (q (w 0x1cb4597403b8142 0x12a435b850e844f 0x8843f3802d0fb6 0x142c4a04237804a) (w 0x103a122c41b07d2 0x1e2c27e809d018e 0x174c11b84110846 0x131c2b380850fb2)) (q (w 0x2843f28025097e 0x15aa11bc02d0fb6 0x1ae4314862b1386 0x3b45974245848a) (w 0x131c2b383e906fe 0x89a128c4a9097e 0xe8c2b88b55008a 0x914287825102d6))) (q (q (w 0xb43ed84a9046e 0x1f8c2f487df07d2 0x12fc26385670076 0x2143ec87e5004a) (w 0xee11087e70142 0x6c416c80c71c11 0x259c2288c1d0ec6 0x195c04287d9090e)) (q (w 0x19d401d80cf0666 0x8843f3802d0fb6 0x12fc26385670952 0x9605087e5004a) (w 0xb622f83c51c05 0x2ae201dc93d05b1 0x2862ea862b17f2 0x368463f854d1465)))) (q (q (q (w 0x1f92063c4b30642 0x1f7425484c512fa 0x297c1e34221804a 0x1d4422f845d0436) (w 0x8c4284822d01c2 0x13b4089846d0446 0x1e2c35887a51336 0x884282836317d2)) (q (w 0x198c34380250fba 0x3b44fa421b8fbe 0x27aa110c02501c2 0x246442684d719e6) (w 0x8de2d1866d044f 0x152c0cc802713c5 0x9162a785550c5e 0x122c3ed81030435))) (q (q (w 0xd8c2308b431502 0x943ee82370fca 0x9861a0890084a3 0x98426b861d0489) (w 0x15f41ba8bba84c3 0x153c122853b06d6 0x36e38f80da848b 0x943ee833b04c1)) (q (w 0x98e2108c0884c3 0x169c13e8a7d0c22 0xd345bf87da84f7 0xe6c30781030436) (w 0x9ec13085db082a 0x1f941b1846104a2 0x40e01287dd046e 0x32d4356841f0fb5)))))) (q (q (q (q (q (w 0x183a10dc3330cb2 0x23141f98b7f069e 0x3b4210839f16ba 0x8de210839f008e) (w 0x8dc128c0ef06cd 0x86c6fb87db1496 0x16842d187e50cf2 0x1f9c01287dd06c6)) (q (w 0x152c2a7421b8206 0x943ee83630436 0x1bec2e98256846f 0x31ac48c82ff048a) (w 0x1e2c0b989ef0fca 0x197c301859717d2 0x26043ef81030fce 0x38453e84a90c52))) (q (q (w 0x153c31789e3004e 0x1f741b1821b0aaa 0x25fa081c237004a 0x2d9c3f283330cb2) (w 0x38411b81030fb6 0x1554317818713c6 0x1f741b1821b0a9e 0xcd41dd4103804a)) (q (w 0x1f8c364865f0f4a 0x22cc0e3421b8206 0x1f8c3648ad10436 0xe6c2f341c78206) (w 0x66437d871d0437 0x117c2c08323004e 0x12cc0638c7f1176 0xd8c54081c70fca)))) (q (q (q (w 0x2e0a0e3c0250fba 0x117c1d680270576 0x16b42d785811502 0x12cc47f887d0cea) (w 0x943ee83630fca 0xe9402386d8846f 0x66414e816b0df6 0x5ae0138445157e)) (q (w 0x19d42c0891f047e 0x1552122ca8111de 0x2c3455f87031ad2 0x2f0c35642578962) (w 0x37c2130c66b0c52 0x1d9c614427b847e 0x98469a871d04ae 0x2a0434384a90962))) (q (q (w 0x95e32c827b062e 0x1a1c12b824508bd 0x95e6758580848b 0x154c55f86291a69) (w 0x2afc2a742878aaa 0x1174315862f1a6a 0x95c25882870576 0x2a04343827b048a)) (q (w 0x18a43b98b80848b 0x1c7c4c0854f0e5e 0x247a143c4b1157e 0x23bc33a845f02d6) (w 0x98469a416b9502 0x1a1c0b584a9050e 0x36a0b5c6591502 0x12c4130cd350ee6))))) (q (q (q (q (w 0x26042a78a7d0c52 0x8ec0b542879502 0x2bf4314826082d7 0x5ac2a988b90b02) (w 0x9143a08333050e 0x1f741b184611502 0x1f9c11b8103004a 0x95c3a0416b838e)) (q (w 0x943ee8363079e 0x1cd40ba89e2838f 0x153c0238b810c5e 0xa741cf83a51302) (w 0x1f741b18461038e 0xbea0bac3a7004a 0x13a42c3848305ca 0x1c6432585670be2))) (q (q (w 0xdd454589b9036a 0x1b3c26288c70666 0x22ec14e87e5073e 0x1f741b187a50cc6) (w 0x1f6c08187e3004a 0x257a0dac3c302d6 0x1f940678581030e 0xd8c57d85ad079e)) (q (w 0x40c3f180250fba 0x1f7c1d3816b0fb6 0x215a067c175036a 0x2c4c0bac0eb14d6) (w 0x2f6a0dac86d1a76 0x143422e811d0886 0x355445c8b1302ea 0x84549411d8a7a)))) (q (q (q (w 0xc2a0bac45d0246 0x66454987e50dfe 0x4740ba80eb0442 0x40c0da878b02e6) (w 0x3554067816b0fb6 0x2bec45c823b0a7a 0x71e01287dd06c6 0x3b41288a9308b9)) (q (w 0x14f40678363038e 0x2eea0e3c0250fba 0x2b140008021070a 0xeb438f87030e5e) (w 0x8863178be70886 0x8de1d283eb1775 0x88411b802105f1 0x18bc5f3854f0476))) (q (q (w 0x943ee836308c2 0x226a122c1c7019e 0x1f744f1802706c6 0x73417c4261804a) (w 0x1f9401382610c52 0x5ac3ed818712be 0x1f7412289e301c2 0x98608187e3004a)) (q (w 0x2b140cc86290399 0x98411b83ad0e06 0x9c4af87e5173a 0x40c3f18363030e) (w 0x384067816b0fb6 0x943ee824513c6 0xe14025886c84c3 0xa663a58b690e62))))))) (q (q (q (q (q (q (w 0xae636783330d55 0x2eea054c0a90155 0x2e0421480a90532 0x1d2c38f87310e8a) (w 0x17b436140a9973a 0x1f9c27583828157 0xc443f3429987fa 0xe7c20b85cb0f16)) (q (w 0x1f9454380a90532 0x9842aa85a10572 0x118412284590952 0x1f8c01287dd06c6) (w 0x33c0b587db0206 0x1f72067c1c70fbe 0x71e06780250a5a 0x1b3c122c4c50eed))) (q (q (w 0xd8c06781c70fca 0x40c3f180250fba 0x117a012c16b0fb6 0x9424e40cf8d1a) (w 0x40e25d87be804b 0x12ec59783e910c1 0x22c20b5c4a90982 0x13c46ba41c78982)) (q (w 0x95c5858ac884c3 0x65e1b1854b032e 0x1c5a14cc0e113c5 0xcfc39e42bb947a) (w 0xbfe32c889d058f 0xbfa185c6cb058d 0x35540cb42ff8666 0x148c1b1851b128a)))) (q (q (q (w 0x2eea0cbc2a10a7a 0x1dda188c045009a 0x269c26283630616 0xce415d42ff85fe) (w 0x2a3c35442bb867a 0x1b9425a430b8d4e 0xd0466343819b92 0x17544f483070676)) (q (w 0x31421c2c66d1232 0x920ecc11503b2 0x115c6d54347868e 0x23ea1c4c31b0e4e) (w 0x294c66943ab8952 0xa8c152818d143e 0xf0615f82c30c62 0x34221e3c47518cd))) (q (q (w 0xc5414f82e3067a 0x3f436c43158462 0x1140e543df81f2 0x1c141ef89791a46) (w 0x160a0e5cc570df6 0x2efa1f8c57f12ca 0x72a1fdc00f0ac6 0x2143c941cb8542)) (q (w 0x10260258a64880b 0x218209bc057026d 0x1e4c0be8d7d0a72 0x5a40b28485084e) (w 0x1dda0bec60302c6 0x16e4410841786c6 0xa1a0bec17d104e 0x207c410882b06c6))))) (q (q (q (q (w 0x209c36785b90d92 0xa642a342878b42 0x20841b1854f0c5e 0x201c2108b848533) (w 0x11741a78c4d0886 0x1a1c07688c508be 0xa1c34c869f0b42 0x12245d3441982fa)) (q (w 0x32040db86f305ea 0x343432a802509a6 0xe7450785410cca 0x18343088a0b0ba6) (w 0xa8c14f84d70c06 0xd3440d87ff057e 0xd2c15f862d19e6 0x207a17ac35d1056))) (q (q (w 0xa6417a86cb02d2 0xa1c3018bb10f26 0x5f434f86a30d32 0x3b420c81630b42) (w 0x2cf42188da682fb 0x1b3c5d9867b09b2 0x92143c16f098a 0x69c01242198432)) (q (w 0x18f432982d28533 0x85c270851085eb 0x26ac5e784648833 0x193416a441b9342) (w 0x16f4311441f8c72 0xdd40db8d328847 0x2c1c080857d0afe 0x109a080c65d0bda)))) (q (q (q (w 0x17b43248c5509fe 0x114c12b87fc88a3 0x95e3d583630b36 0x114e27e84f719bd) (w 0xf9633c865f07c9 0x16da234c2871041 0xf8459e44718792 0x73c49f43e18932)) (q (w 0xbdc1568d4d05da 0x88c04c81e288eb 0x122627f846d02be 0x8a224ac09b1a7d) (w 0x21c224cc1510562 0xbdc446449d855a 0x109a24ec2ad093a 0x1e5463383b50912))) (q (q (w 0x58c156849d0f72 0xed60b481650cc2 0x1226232893f167d 0x272a24ec113084d) (w 0x1b340cf89af0c72 0x216c0e7844108ca 0xbdc23a8d4d05da 0x3a23ac661055a)) (q (w 0x1b345908a450942 0x12141ea449f89e6 0x17f424443d5801e 0x26bc608863907aa) (w 0xf56079800d09e6 0x28c13681550101 0xbc0d88465048e 0x3cc00682d90356)))))) (q (q (q (q (q (w 0x364c1ca840e848f 0x267c04081431996 0x91c49f80a304da 0x3427986390d76) (w 0x4cc04280708103 0x5444bf865b004a 0x119449f80910356 0x3cc0068081109e)) (q (w 0x13cc24f821f07aa 0x121461a408182c6 0xf4c03f803e8147 0x24c07980a30866) (w 0x1f2c04981510592 0xab41728081001e 0x127c10f80f308ea 0x44c087810907b6))) (q (q (w 0xed424e84f30cc2 0x101201fc16302d2 0x18e40ae881302aa 0x2f644cb8c5504ce) (w 0x3cc01f82ed1402 0x43c084847507b6 0x198415684f30226 0x5940b483b5093a)) (q (w 0x214432403f82c6 0x44c235802500ff 0x109a040c03f0066 0x18e449240a382d2) (w 0x6ac0a882d90f96 0x8a409684410122 0xe0c0ad84cd127e 0x330c63384f30302)))) (q (q (q (w 0x24633082ad06f6 0x91e01f808102c6 0x21451c84ff00e1 0x6ac26382d90c72) (w 0x21fc3c180f308fe 0x20b4280808d19be 0x24fc0b281690f2a 0x319c2a4818108ca)) (q (w 0xab4123837b1986 0x4a4012803302c6 0x1012040c03f0102 0x59401780351b3e) (w 0x43c08480850efa 0xd340f8410982c6 0x22dc1758025036e 0x4a44ea81088253))) (q (q (w 0x397418b893f030e 0x22d444f8a7f0e16 0x199c040873d0c6e 0x4a6042863a8213) (w 0x5409c84331b6d 0xa14028866902ae 0xbac04c86450c82 0x4a41ed8165080a)) (q (w 0x199c08480f301e2 0x5540a3405182c6 0x209a084c087129a 0xc5c49f89c716ea) (w 0x397433688590212 0x256c47e80871042 0x4263da82ad01e6 0x214084863b10b1))))) (q (q (q (q (w 0x18ec04c84468213 0x27fc47e80850efa 0x121427385330da2 0x10cc21b88610f5a) (w 0x1cf42028109085a 0x2040b2805102c6 0x6ae08988588213 0x1e52028c0510212)) (q (w 0x199c0d5410982d2 0x14602880a30357 0x10b421987ad0291 0x3cc0438b4d140a) (w 0x68457d40a38136 0x12540af41498b5a 0xae2123c11318a2 0x91a164c4c50b82))) (q (q (w 0x214413879d09da 0x13b409b8c50848f 0x27d4114807f021e 0x4de1648025055a) (w 0x6b432485950dc1 0xb2409b87a30066 0x14417b81630446 0x171465f4137898a)) (q (w 0x132c2738085167a 0x1cf4334875f0baa 0xccc32c84c5080a 0xab41bd80d3021e) (w 0xab41bd824700fe 0xd4523407f804a 0x8a44fd897f0296 0xd626283330cb2)))) (q (q (q (w 0x1fc27681d90999 0xd61568035021e 0xd5403fc4ed1875 0x3c6f78019002a) (w 0x1364325867b0b7e 0x4dc01a88930572 0x14417b808102c6 0x1ed201ac4c502ca)) (q (w 0x3ec042801b0f82 0xd400b800d0026 0x4c45d4403582ca 0x352c58141378226) (w 0x94156834d03b3 0x52a123c05105ee 0x55a078c12d01e2 0x11fc1ed81290132))) (q (q (w 0x4e472842b981e2 0x19a400a413987b6 0x54404783db021e 0x4c40978b0f0272) (w 0x3c423f84370572 0xd5c173865481e3 0x27c434281570032 0x139c09f808f002a)) (q (w 0x26c50280a309e2 0xb2c49f828d061a 0x1cf2051c437055a 0x3c42548e5d137e) (w 0x58c02880350146 0x5942028081048e 0x28e1238ded048e 0x214c420851d1091)))))))) (q (q (q (q (q (q (q (w 0x4dc61740f190aa 0x10cc478410f89ce 0x1eb408788610a72 0x23fc2a68132821f) (w 0x9449686c50952 0x4bc51880f0825f 0xdd41c3802503ee 0x25fc31e865b1876)) (q (w 0x11b4137824100c6 0x4f424280bd0172 0x57429b81430282 0x13c404e8261085a) (w 0x3ec17b8163021e 0xd405180810da2 0xcc3cb40bd80a2 0x15a42a680f18f32))) (q (q (w 0x2acc3888c3d1522 0x223c1a58b7c821f 0x43c20885350996 0x58c3d685931b82) (w 0x9401a879f0da2 0x1e84051879d05ee 0x1440b280bd0102 0x4be0b189c8821f)) (q (w 0x2a442ea85a301e1 0x43c278812f187a 0x2f43ce87a10f3e 0x20401a80a30da2) (w 0x59402882f7004a 0x2140ec881e806b 0xd417b8025055a 0xd61a6816900a2)))) (q (q (q (w 0x25b444b86bf07c1 0x196433088890d92 0x20636781c680a3 0xe8a051c6791539) (w 0x168410240bd9c9e 0xccc6fc8169178e 0x108428286030cb2 0xd8c23740f1810a)) (q (w 0x1f845bf83f704ea 0x34942e684e10632 0x10840b48513136a 0x2e4a087c0ed010a) (w 0x292c315806700de 0x12cc087412f88ba 0x1a5209bc4ab0962 0x1dc4a18905009a))) (q (q (w 0xd941c78ca9004a 0x2e041ad893706c6 0x2014381870d0e62 0x176c2ea8b0d0e76) (w 0x2142108e450c22 0x1652026c4ab0962 0x15640d381b10c02 0x19241ad89370a0e)) (q (w 0x4e632c86ad0c96 0x180c09c85a10099 0x13625480850ffe 0x1bc08f8b7f15fd) (w 0x134525812f00ce 0x4dc19980f112ce 0x12a425884ab16c6 0x1ffc2828487147e))))) (q (q (q (q (w 0x12fc38a404d810a 0x2c432d40f1898e 0x1dc41a9837112e6 0x2a0c1ac84411846) (w 0x2da471883ac823f 0x2b32097c3bf173a 0x2c4469d845d0886 0xfac1bf812f0f9a)) (q (w 0xdc41e187110742 0x1624012878100ee 0x355c220811f0b1e 0xdcc282835306b6) (w 0x4de18b803a823f 0x4dc63f413992b2 0x3b422f41378966 0x4de0c184b3026e))) (q (q (w 0x1acc0128b111809 0x2a0c1ac84410f9a 0xd4c1b9811f0f06 0x196c1908c7e827b) (w 0x2a0c1ad813d026e 0xd4c1b9811f0f06 0x77c22a8774823f 0x38dc0038783027b)) (q (w 0x1df408f86090eca 0x4fe3b88025010a 0x2e440a1cb5d1301 0x8542c687810a7a) (w 0x10c031806f052a 0x34ec09081270036 0x5a40c0817f0882 0x1d9409f813d0f06)))) (q (q (q (w 0x2c443b8811f0c12 0x1dd209ecded0ee2 0xe74289413f9a36 0x197c27f8e0a82af) (w 0x4f600b813c8307 0x18ea0d3c4eb0351 0x198425041a98226 0x7662768452838f)) (q (w 0x22a084c1650211 0x197c1dc408b8d9a 0x81670b87fa83bf 0x2cc20a9c65702a5) (w 0x1b341e84241866a 0x98632f83ba848f 0x1392146c65b12b9 0x5c3fb42b982e6))) (q (q (w 0xb2e19085788593 0x87a172c65d07e1 0x19742bd421f89f2 0xc362598b6885cf) (w 0x26921a9c16d0ff1 0x1b244bb437b82da 0x8e07580228707 0x921c7c53d1c09)) (q (w 0xa44012428f851e 0x67e0cf80248523 0x921cac58f0049 0x163401243b58b16) (w 0xa5614a80248773 0x92145c28b0049 0x83c01242898512 0x7f60fe8024841f)))))) (q (q (q (q (q (w 0x92103c2070049 0x1e4012407b80f6 0x6960d2802480f3 0x9217bc2f70049) (w 0x73c012420b8416 0x7460e88024839f 0x920ebc1d70049 0x68c01241d583aa)) (q (w 0x80610080248347 0x92104c2090049 0x85401241d383a6 0x7860f381e0804b) (w 0xbea0f1c1e703c5 0x79c2cb421583ce 0xeee0f3859485f7 0xbf203ec1e700f9))) (q (q (w 0x3e44c341e783ce 0xf46301877a85fb 0x37bc220833f027d 0x4f41d883b7077a) (w 0x9ac61d413f8ee2 0x9ae3bf86670352 0x2141ab8355027e 0xec41db83bd1bde)) (q (w 0x3640ec413f827a 0x60c4de40d98996 0x60c54f877e8307 0x1dd20c1c35706aa) (w 0x14d413084a911fe 0x5c42d086170b7a 0x61c00d8561086e 0x266430f84ed04fe)))) (q (q (q (w 0x47c1ac865b090e 0x1e040e0813f0306 0x307c22083950b12 0x1dd20c1c77f027e) (w 0x60c61d84ff01b2 0xec41ab83551aae 0x7fa06cc13f0a8a 0x196a0c1c3250a32)) (q (w 0x187c0c3855f183e 0x9ac09f811f06b2 0x364230835706aa 0x78463e8c3a84d7) (w 0x15f43ba85d304d2 0xd6465386630b06 0xd5c1aa813f0882 0x9ac3c0426981b2))) (q (q (w 0xa642af426984d2 0x47c57a826b8cb6 0xede06c813f06b2 0x76461d8c1f0efd) (w 0xd64134826b076e 0xd5c1aa813f023e 0x66206cc0d90762 0x2fc438180ed000e)) (q (w 0xeb4543827b15be 0x2e7445d8c7f0966 0x14f457841d98a8a 0x9ee190813e84d3) (w 0x2bba1d8c39504d5 0xede09f818f043a 0xa843bf81e71195 0x1d9406c827b057e))))) (q (q (q (q (w 0x157213dc0ed076e 0x16240bf8211102e 0x110409f854501b2 0x1ec2108c781023e) (w 0x3b409f818f043a 0x1d941908210876f 0x84609f827b076e 0x84413dc3950161)) (q (w 0x15f2108c13f0882 0x11042f685fb06aa 0x146a1dbc77506b2 0x3b41b18981019e) (w 0x15340678740877b 0x4fa067c0ed043a 0x84610887650a5a 0x87622083b9076d))) (q (q (w 0x8441ed43b78cba 0x1b0c2f68dd687a7 0x13b419f87750d9a 0xf56220812501ee) (w 0x120c1ab818118a1 0x1dfc156866709da 0x24b20c0c3d307aa 0x365c3b282f7030a)) (q (w 0x6041ba83551776 0x199c093812501ee 0xf4c09f83d50efe 0xf4c17b81aa8303) (w 0x1cda0d5c18100ee 0x1c5c5c58be306f2 0x1c9c29e8dc71106 0x12a43c085d317e6)))) (q (q (q (w 0x1b34574821d0c46 0x9343b286b10cbe 0x10dc03181710182 0x1a1c039801b052a) (w 0x60403b83b1027e 0x110408f835907a6 0x6060d5877f137a 0x2cac0f082051449)) (q (w 0x197c3c085ed043a 0x2ffc0b2801b15d2 0xcfc3ba86cd148a 0x11041e980350efe) (w 0x18720d5c18109da 0x7ec1198c4304aa 0x70430f8d1d138a 0x29220f0c077042a))) (q (q (w 0x2b7c2e98d551c4e 0xd8c45d853d123e 0xec414a876511f6 0x12a439381ab03c2) (w 0x1dd432f86cd15d2 0x6c21b84ed067e 0x110401a81650efe 0x4fc1e98359023e)) (q (w 0x246c056401b8302 0x1d92056c51507da 0x47c22083b113b6 0x1e0c09f83d306b2) (w 0x38bc06c41818036 0x11840c080070cb6 0x4fc1e984b30303 0x25420d5c01b0f06))))))) (q (q (q (q (q (q (w 0x4dc2b085a1030a 0x1c32d80d902fe 0xd6408f81ab05ee 0x1e0c09f846107a6) (w 0x4de10a80d98036 0x8720bfc38f1cb1 0x5fc3c0833f0cc6 0x2b7c0b4834301ca)) (q (w 0x110409b83b10eca 0xf4c2598359023e 0x6c3c180d90efe 0x3940bf40d9827e) (w 0x12cc06c8180823f 0x4fc1e9801b0f06 0x4de1db877481b3 0x1e5a09fc0d907b5))) (q (q (w 0x5cc50a40b5816a 0x606043829502ff 0x6160ea83b90049 0xbc1048d3d01b1) (w 0x2c4c0228d2281b3 0x337418c8d90808b 0x2864441825b008a 0xde40a14045832a)) (q (w 0x5441e18d308357 0xc5c22181730e9e 0xd6c01b874108ba 0x138c3cf883501da) (w 0x5cc3cf41e18952 0xd3c407420989c6 0x184409385d904fa 0xd941cb83990c16)))) (q (q (q (w 0x16842dd845d10a2 0x23c3a783e70886 0x1e7c41a83c30866 0xdfc59784a909c6) (w 0x53210ec37901da 0x1e403d877109da 0x145c64f8d8084b7 0x3d437d4357885a)) (q (w 0x1ebc15f80af0472 0xa9405740f58c62 0x31ea1acc6fd0dba 0x1141ac870701ea) (w 0x49c03780670902 0xd5a022c2dd01da 0x11ec12d80c10866 0x11b4147808d016e))) (q (q (w 0x5a441a811309da 0x202c333804502c6 0x1e7c2b28e5d0f9a 0x8c39f404589c6) (w 0xcf430e80ae81eb 0x218c1508197063e 0x3d40768481008a 0x3d611482d0808b)) (q (w 0x224147807b0181 0xd540af80a50113 0x101c0f38527071a 0x8f423e8c3b0a56) (w 0x1be451c89af0d8e 0x18fc3288653056a 0xbac63389dd1a86 0x1ac433282dd0f9a))))) (q (q (q (q (w 0x79c01986c4814b 0xdd432682ef125a 0x7543328c3b05ce 0xa044cc425b814a) (w 0x192c51c89af060a 0x7540db866504b6 0x3cc5a340a5814a 0x181212dc64d0c72)) (q (w 0x213c23242b58bf2 0xd5607982db13fa 0xd5e5358e290dc9 0x2c321c7c3950c41) (w 0xec628a851309aa 0xede148828b045d 0x36ca1eac4b31b41 0x2640f143db8d92))) (q (q (w 0xf9e2eb849a87c3 0x171447581a31689 0x12463043eb8cae 0xd9c09182a513a2) (w 0x262403b818f1682 0x11c025812286cf 0x103e536883287e3 0x3564223c5d31439)) (q (w 0x1156137802488a7 0x2d2a10cc2950431 0x2a5c17584cb036e 0x73c117446b8baa) (w 0xace44682b305d6 0x11be0c482771411 0x224223ac2991351 0x36aa014c02b0052)))) (q (q (q (w 0x7542bf402b863a 0x17b40ea8c688913 0xc8c0dc44958772 0x344c417449b8636) (w 0x288224ec1b70382 0x2de224fc1d5076a 0x1ec10c44a580f2 0x223c2c88e248433)) (q (w 0x12b629e85e31106 0x12d641a8d1b084d 0x19e40518b7711b9 0x13d454440a38cb2) (w 0x2b443dc83db19be 0x1da42da8980897f 0x22cc18b881b0e5a 0x33e44738cdf0786))) (q (q (w 0x12fc40082a10a46 0x20bc29e8ad10c06 0x20b441a84270f8e 0xe0c2fa832c897f) (w 0x197c3dc84bf13c2 0x4f21c1c835084e 0x2ac209ec00d0026 0x35545f043938726)) (q (w 0x12fe29e89811172 0x7760ee838d0945 0x128e1dc81d106ed 0x3c00a80190035) (w 0x1dda25dc4c10976 0x1eca260c803126e 0xedc2ac8c230f6e 0x229c5d9830f0c92)))))) (q (q (q (q (q (w 0x195c2dc8687027a 0xc5c4ba430f872a 0x130407688a7145a 0x16f414886268993) (w 0x5946f044cd872a 0x36043cf844b00e6 0x10ac2088431086e 0x1c4417c83a4899f)) (q (w 0x2d0c11d84bf053a 0x1b142c088ef15be 0xa642ae42f9907e 0x4f413044d3872a) (w 0x2be448788e889af 0x65c41f44db8bda 0x141a26ec8471016 0x6be2e481af06de))) (q (q (w 0x17cc31284231889 0x21cc65b436f8856 0x54007813e8847 0x4c1e9400f8032) (w 0xf8200ac017001a 0xa3c12740198136 0x156a1e9c1a3011a 0xf8632b85c70346)) (q (w 0x202226fc19f125d 0x2702026c801009a 0x43a272c66109fe 0x1741c9410f97ea) (w 0x315423d8653080e 0x17633084ff08fa 0x1b5c08984870cf2 0x3b40874393809a)))) (q (q (q (w 0x209c087cbc7149a 0x101e343808502d2 0xe4e36b8393084e 0xbdc0e98115089d) (w 0xbdc19884de822b 0x34409f43318cb2 0x23740e9891705aa 0xcc415982ed039e)) (q (w 0xe4c17b82ad0cb2 0x3ec36b804d0cc2 0xace31880ae81a3 0x12cc063803d1041) (w 0xd1c1854393810a 0x209a185c9550662 0xcc604284b31216 0x3441c5c4ff0715))) (q (q (w 0xe4c72e444f809a 0x113c21384070727 0x19e432c830a880f 0xeb2185c2f701f6) (w 0xbdc4c244df9aee 0xd4198842689cf 0x101c185844f1cba 0x1672068c0d1009a)) (q (w 0x98c1d24331846a 0x117c22e80210886 0xa607780291122 0xd8c30583390b6d) (w 0x13845bf83f70256 0x2f1c19e85150916 0x4ae2108085042e 0xfde2e98c370f29))))) (q (q (q (q (w 0x26d438980f9124d 0x25c445082f3067a 0x43c4f284078902 0x43e0688c1f02d2) (w 0x12040cb802915c1 0x267419e8863183e 0xa84087882f1066 0x1ac4095410f81a2)) (q (w 0x34ea227c16901a2 0x32b43ce8ac108ae 0x100405c44e982d2 0x4fc0318179010e) (w 0x3dc08881250452 0x19e436389c11916 0x259c199865f0cb2 0x13a40bcc16d09fe))) (q (q (w 0x113c428882702d2 0x2dba200c085021e 0x2fcc1f683bf06c6 0x25c459b85d1042e) (w 0x12cc43c816913ee 0xfda068c0d10802 0x197c41986c702f2 0x11e20bcc67909fe)) (q (w 0x1b0c3258c2d174a 0xfde36b865f0d82 0x21440f84ff02f2 0x21c03d80b882f3) (w 0x444307813f0822 0x1b1c4e085d31916 0x13fc0b1865f069a 0x13fc1fb89670cf2)))) (q (q (q (w 0x21440f81790212 0x121c08780d11066 0x43e54084be81a3 0x202c01e80c71005) (w 0x1bfc3b4403d96c6 0xe5449041798336 0xd8c08743f78d92 0x113e609800e8803)) (q (w 0x11e63758549001d 0x13a62d0835b09a5 0x383c1ed81c7089d 0x1a1c09e86c91a36) (w 0x1b241ec8862838f 0xf6656881df001e 0x5a40cb83f71041 0x3440e383d91046))) (q (q (w 0x3a0cbc085090e 0x2b440ef81c78146 0x1a1c09e86c90cbe 0x85c20089a687b3) (w 0xf64411816907ee 0x3443018687032e 0x1720cbc085090e 0x44c27f83db9712)) (q (w 0x26d410143f78cbe 0x101a227c33d0803 0xe4a203c16901da 0x121c203803d07ee) (w 0x139c405403d832e 0x26ec27488028727 0x2142708be3173a 0x145428883ed08ce))))))))) (q (q (q (q (q (q (q (q (w 0x5a435884e70966 0x14ec13543938726 0x101e5bf8b9106b6 0x17d404d820104d9) (w 0x5b4582822f0836 0xd6c1468329052a 0xefc070841119b2 0x101c5868e030a2a)) (q (w 0x4f41ca82990cb6 0xefe10b897113ee 0xefc41f86c5021d 0x180c4238169042e) (w 0x27dc0828418821f 0x2fcc23380850c06 0x12cc28a851107da 0x9843098a1c820b))) (q (q (w 0x9ac2698b050c92 0x4121dfc39509fe 0x1ac41c9810f02d2 0xd1c5f18820821f) (w 0x2b47078419062e 0x1744259810507da 0x43c72e8169166e 0x1ac40428197007a)) (q (w 0x12344ca403d81a2 0x10d4728813e815b 0xdc593800f07f6 0xa541ca8299077e) (w 0x20d43648382820b 0xef413d882c821f 0x139c40f4197821e 0x16ec2ad427b810a)))) (q (q (q (w 0xfa46aa8cdf0a76 0x71414f8c6e8707 0x2fcc09c845f003a 0xf0c25b83710e4e) (w 0x2e744b889f7075a 0xb24082413986b6 0xe0c09c81630212 0xa6432d83bf06b6)) (q (w 0x200427f87b9072a 0x416042881f04f6 0x4743818d6902e9 0x35542d781b5075a) (w 0x2f8c29e898117ce 0x41441683631176 0x77c0cb83d9106a 0x20bc042881f090e))) (q (q (w 0xf60688603007a 0x1b2c42186a5034d 0x209472e40d18cf2 0x34c42341059c1e) (w 0x131406884c0823b 0x197c042880b0d96 0x87408984788273 0xdfc1bc8b2f03c2)) (q (w 0x34402280ed0412 0x4e4042865f0a0a 0xde4128814282eb 0x114076883f06fe) (w 0x11601e81751bee 0x1140a1c825108d 0x315a022c03d0272 0xa42408863094e))))) (q (q (q (q (w 0x2142a280d110a2 0x5d46fb84dc82eb 0x11419e82dd0cbe 0x131415c4175807a) (w 0x397427184050d96 0x5d601e8175090a 0x1c743b78bc91541 0x18c40cd86fb0e06)) (q (w 0xafc16184b70476 0x3b44a582cb0d16 0xef41908bcb13ce 0x9d42ef860e832f) (w 0x1bec38e86e3082a 0xb2c161823b0336 0x2ee463580ed0902 0x65c1908bcb108a))) (q (q (w 0x5d60ba832113ce 0x1414365830b13bd 0x1b2c33c88c6832f 0x249c52c8a6083bf) (w 0x110c248845d06ca 0x16dc1f38737165e 0x111472741e18e26 0xd7420e8729074a)) (q (w 0x4d40f083a70752 0xdfc43341358e26 0x3ac53581c514b2 0xce458a8713026a) (w 0x44400d4135867a 0x26c144815f169a 0x394400d41e182e2 0x1194046828f0112)))) (q (q (q (w 0x259c10f849703c2 0x5c432f84eb01f6 0x23340ef879f0413 0x8740ef8850843b) (w 0x2f9c0c380f4843b 0xbdc1a3883f0a7a 0x3d60cb880b022a 0x8fc10489f90f3d)) (q (w 0xd842828349026a 0x3d46fb8339067a 0x214207ac21d062e 0x3d608e80f51bee) (w 0x3d409ac1df1cb9 0x56207ac175007a 0x8a409d809f0222 0x32da04fc0fb127e))) (q (q (w 0x27040af864b00b2 0x55209dc65f09d6 0x6c0cbc35300f6 0x77e4b384eb0222) (w 0x5cc104c1110275 0x876114811511ca 0x5cc10fc1df0275 0x139c10e80fb11ca)) (q (w 0x8a40b78208843b 0x1c4c1bc80bc847f 0x28d415440bd84aa 0x9466358bcb123a) (w 0x18ac2058c8d0c21 0xd3412889190b56 0x9d619e83390242 0x102c306856905c5)))))) (q (q (q (q (q (w 0x94448c85ab0c5a 0x2f2128c33d0672 0x94413e84df082a 0x4ec07b827501ca) (w 0x2f2c32f84eb0f32 0x87c19c88cd18d6 0x8740b7823f01f6 0x21b40ef879c817b)) (q (w 0x4ec10480f70452 0x2f605e816f01f6 0xbdc1a380391071 0x1a3422c40fb900a) (w 0x183c306862f072e 0x1cac2ec859113b2 0x3ec18d83230692 0xb4207dc3170d62))) (q (q (w 0xd1c114883d04d2 0x2114404811505ee 0x10ea07dc31701f6 0x25c458a871314d6) (w 0xeca0efc33d0696 0x25c438b871314d6 0xc6c0ef421d867a 0xc8c0ef421f8646)) (q (w 0x2f410f80fa847f 0x2f607a8175007a 0xab444689970251 0x5046db40fb85ee) (w 0x5744308b1d085a 0x45c02a804f1c8e 0xb2470d80fb0926 0x2334202816f09e6)))) (q (q (q (w 0x214413835f1042 0x87c1a38e0e809f 0x2084242804f062e 0x2f44138a0f06be) (w 0x5d401e808501ea 0x1561ce845c809f 0x1b640338ae71a45 0x18c4152819b0df6)) (q (w 0x3b428d82bf0586 0x54123823113ce 0x218c09c40bd8286 0x2f601e804f017a) (w 0x3974143851b134d 0xf4042804f017a 0x3d6261800e817b 0x68c3cf829112d1))) (q (q (w 0x137469d84d70b7a 0x3b4366804505ba 0x13c05e83171bee 0x22fc7074045807a) (w 0x2042e082ff034e 0x11472e8ae3050e 0x13c36680bd062e 0x5600a803d010a)) (q (w 0x1a2c022c1791541 0x3b428d894b0586 0xb2a040c32113ce 0x3b4040c08107fe) (w 0x13c30180150642 0x2f668d880a802b 0x1b3459084a1001d 0x2ba40da879e81f7))))) (q (q (q (q (w 0x20fc36284a91172 0x180c26784cd05f2 0x984118865f09d6 0x346c42386cd027a) (w 0x5600a804f007a 0x311a08bc09d001d 0xa644e6800f0856 0x22a094c6cd072a)) (q (w 0x3c21585f30756 0x1b340b78a4500be 0x984148865f09d6 0x5401e804f0d9a) (w 0x34009801a802b 0x5601e8015002e 0x37ba00dc28705fd 0x293c29b84bd0856))) (q (q (w 0x13cc366816f148a 0x13c01e8015090a 0x31c57a8802802b 0xe2c0fc880a807b) (w 0xa9c090404f8dae 0x4f636b838a8117 0x206c19c827d0c31 0x228419e82a10f4e)) (q (w 0x284c165414182d2 0x335c72e41438056 0x5d62e383d282bb 0xac15f8dd50e55) (w 0x81c25287f082f3 0x16e0b6805b034a 0x26ec40387e90c21 0xd6c328803a8347)))) (q (q (q (w 0xee32d855d0ab6 0x58439d41a78b42 0x4fa0b0c74b1796 0x3600b800d0026) (w 0x4e4ac835b1611 0x69a00bc4f5001d 0xf5c21c41a7862e 0x2340608403049e)) (q (w 0x81e19c8296836b 0x278c22f844304c5 0x21ec21f8bfc843f 0x3dc07e86e9091e) (w 0x5a45fd82fd0686 0x1fb207ec0ed0d62 0x12040ef424f803a 0x3b444888630472))) (q (q (w 0x1152128c04d03bf 0x41c1608ac3030e 0xfaa130c04300c6 0x1bbc1308503114a) (w 0xadc011886106b2 0x49c09080f70086 0x3b423082dd001a 0x174c27d8c9d0a8a)) (q (w 0x15040ea83b50afe 0x9860b480150cba 0xf8411e8653078d 0x288464e85410cae) (w 0x20d211ec1d5076a 0xed411e82610162 0x8f62438015001a 0x5b40dac28f0369))))))) (q (q (q (q (q (q (w 0x278c26587970ebe 0x18c0068bc71a76 0x5a409080f7024e 0x61c07682bf062e) (w 0x299415282c1088a 0x10c01182dd08c2 0x3b40b481270242 0x2dfc5644261847a)) (q (w 0x98441e821706c6 0x49c09080230086 0x98611e80ed02d2 0x1d3c3a68e4f046d) (w 0x117c22284430972 0xdb41b189e31936 0x984419882d0a96 0x8f612880ed047a))) (q (q (w 0x13841328a270735 0x12a425584b10996 0x209c33c8a3f178e 0x5a40fc80851cba) (w 0x109c130c00d0d62 0x8f600a8251047a 0xa2128c0b10271 0x151412881cb183e)) (q (w 0x7a2014c3b50aca 0x4182885102d6 0xa440481cb0162 0x3b42b28545076a) (w 0x200c1b681388053 0x21420b5c02903be 0x307c1b18305048a 0xa40b58809107a)))) (q (q (q (w 0xa611e8015001a 0x3440b5c0b11cb9 0x21400a865d076a 0x3972068c029047a) (w 0x34441082ff06da 0x2140148e0f104e 0x44c0524029847a 0xafc14f8e3e814b)) (q (w 0x3b441280a50642 0xa400a81d509d6 0x18540b540d1847a 0x4400480a7090a) (w 0x28842bf82e50bee 0x75432e8541076a 0x40c3bb4009802a 0xd8c72e86cb1116))) (q (q (w 0x209c004882106da 0x8f4042802901a2 0x5a44344009802a 0x202c41a8b010396) (w 0x22c389401181da 0x29e0a98c528053 0x2562068c6c907c9 0x1a1c400893716c6)) (q (w 0x7e443188008207 0x29c0ea80110642 0x542b285451a26 0x1b2458b88d48023) (w 0x38fa0b5c6b11016 0x19740b581d510de 0x3f20b5c3b90bda 0x152c068883515ee))))) (q (q (q (q (w 0x5ac431824f0396 0x3462f685650d62 0x218c08184510911 0x44068832103f2) (w 0x17b432e800d090e 0x4600a80090772 0x54068c7c71cb9 0x44004842703f2)) (q (w 0x11cc218800e8023 0x13ac605864909b6 0x354a07ec8150d9a 0x19740ea857f0c92) (w 0x40e36683b90bda 0x21400d8c1f1cb9 0x40c3ff800d01fa 0xee400880fd010a))) (q (q (w 0x2600680150012 0xbdc008c1d518e5 0x540268103855a 0xd6c42f416b8012) (w 0x196c2ad855f0b42 0x77e2a082990397 0x1b240518a57001d 0x8643cf41e995a2)) (q (w 0x1b1456b8ac1034a 0x202c17b8033092a 0xb5a10cc3b9106a 0x128c3a9822f055e) (w 0x150416682990cb6 0x76211ec3b9001a 0x24dc401822b0826 0x7664008b6303be)))) (q (q (q (w 0xab417b81d505d9 0xee40f4821903b2 0x1974006816b0bda 0x5ae2308009002a) (w 0x20f4095c1690255 0x86646885ea83b3 0x69403d81b508c9 0xccc0b687ed056a)) (q (w 0x27dc10b83ac836b 0xd8c0b48a8116fe 0xed40ecc6b103b2 0x1e5427f81b48457) (w 0x20cc416836317d2 0x8ae1da822b036b 0x214436281691131 0x8ae1da822b106a))) (q (q (w 0x112c34082b5045d 0x11cc475886109ea 0x342a0829907c2 0x6d2122c6590cba) (w 0x121c115824503b2 0x3400a800902d6 0x1b142a0826a836b 0x12c4270839b06b6)) (q (w 0x5a451f8bc70956 0x8ac0da883510a2 0x5400686b1090e 0x6d60b584610012) (w 0x3020ecc8e710c1 0x8ae0b6808d051e 0x8820efc3b503bd 0x22ec48f83630436)))))) (q (q (q (q (q (w 0x12cc2308879107a 0x2400a856503be 0xdea10dc1b50966 0x2ec42e787950446) (w 0x9ac2d083dd0952 0x196c2ad875303be 0x342a083b50532 0x6d43438009002a)) (q (w 0x8fa122c21b1066 0x8fe2d18bb9109a 0x20cc0da8245105a 0x2d420b5c16b0436) (w 0x192437c41b58cba 0x28e210dc65d0946 0x1884148828b1226 0xfb427089bb0b42))) (q (q (w 0x144423384110996 0x17b435881690ba2 0x28e2122c4b30772 0x86c23287ed04b6) (w 0x17b40f4848709fe 0x5432e800902d6 0x4ac413416b801a 0x1ac40818e0f010a)) (q (w 0x4ae0b58009002a 0x12cc0428a3f104d 0x5ac213816b0256 0x4ac0b580d08257) (w 0x21412241e9802a 0x54095800d0d0e 0x132c08041e983d2 0x207c08188011966)))) (q (q (q (w 0x5ac09583b903d2 0xc52080c009002a 0x90c01281b70672 0xc46fa880b0b9e) (w 0x1d4c1ee8371003a 0xa6432d855b0abe 0x19742a08033076a 0x4ae00a81010012)) (q (w 0x5ae275865d1085 0x75c03c811100c1 0x1be42324061871a 0x7a616d89fd03af) (w 0x24ac05c808914cd 0x4dc0cb808700f6 0xb2424b80610452 0x2fa43cf817300be))) (q (q (w 0x1ac409588510d8a 0x24080816b09d6 0x158a05cc00d002a 0x11cc1ee837100be) (w 0xa6432d855b0abe 0x240808541076a 0x8dc38e412b802a 0x9c0cc86fb06d6)) (q (w 0x254c1918a87044a 0x200c4dd8d9d096e 0x40c4048937120e 0x2e400a80090256) (w 0xb8c07b82e6804f 0xa7c3268653036e 0xdc401882d9004a 0xf742e782430496))))) (q (q (q (q (w 0x196c2ad855f0ea6 0x542a083b50532 0x34ec03087968257 0x75a0cbc0e10fea) (w 0x666168841f033e 0x2c1c4fe805b0afd 0x17e40e886f90f2e 0x66418b893f119a)) (q (w 0x16e32e8039032e 0x8a469d80610f39 0x69409b419f81c2 0x24fc37c89fd03ba) (w 0x259c0cf8199065e 0xb6202dc6b100b6 0x15fc31c864d0416 0x17e40e886f9160e))) (q (q (w 0x1e5a0ccc65d08ca 0x380a0ebc08306f6 0x1c9c1f4821d01ca 0x75c25487ad0266) (w 0x5bc63582230462 0x1e5c66581e08267 0xc5c0ee88cd026e 0x4cc23281990df2)) (q (w 0x1ac402f8967032e 0xeb2099c23f09d6 0x1cc0b283e913a6 0xdec04a879d10c2) (w 0x88204ac22302a2 0x12a43d6891f07d2 0x66209bc363010a 0x26c3ce4095812a)))) (q (q (q (w 0x83c5dd826d00e6 0x2c1c2c3857f06ea 0x25449f85f903a2 0x5bc02f819f026e) (w 0x4cc41e88bb17c6 0x16c275865d0aca 0x2e4013812b09d6 0x5400684eb02d6)) (q (w 0x52013c1010012 0x5202dc101112a 0x33ba04ac0090206 0x77c254816f0ea6) (w 0x156c2af83dd0b9e 0x15041da82990cb6 0x16c72e8009002a 0x8fc70740b98202))) (q (q (w 0x209c05c8821012a 0x214013805b1cba 0x1b3459281c6804f 0x4a40fe823c80b7) (w 0x25640a865d1a26 0x3c21884db1a55 0x1b3402d80951222 0x3401383b9102a)) (q (w 0x40400480150cba 0x6d41db890c8013 0x197427983371452 0x1b3440a83b90bda) (w 0x182c1378a40802b 0x70c66a40278c1a 0x1cec3968c8080b7 0xfdc026409594ee)))))))) (q (q (q (q (q (w 0x12c404a40b9890e 0x184407f85d70956 0x10845388ac300b6 0x208c70786610502) (w 0x209c00486870cf2 0x21405c881f010a 0xe2c01e880a812b 0x1caa01ec6d70776)) (q (w 0x19c404288230b22 0x28cc34981890c52 0xf472e84b30642 0xf604a80090d62) (w 0xf4400838b084d 0x1c4a01ec0950dae 0x2bb452c8c81067a 0x3b4240816905e6))) (q (q (w 0x3fe004803d012b 0xce40c4818d1a11 0x20cc19e8ae50d12 0x2401e80ff105e) (w 0xdd43c386c0807b 0x197c5728d6501ee 0x350c00c899081ff 0x44c27286eb02be)) (q (w 0x192c1ba84528033 0x40632f847d08f6 0xf6a081c0e71c51 0x13ac66641298cbe) (w 0x13ac0b780188257 0xf409c80090267 0x396c0768178826f 0x2409b86b10642)))) (q (q (q (w 0x404295813a826f 0x4dc57280ff01ee 0x4de004803d09d6 0x3102080c0f70201) (w 0x4e62758851060a 0x27440a185e50ad9 0x12dc067897b0c62 0xb2c4f38bcb057e)) (q (w 0x320409c83211296 0xc8418240cf93ca 0x33c40480ff10c6 0xf42758009026e) (w 0x3fe095803c819f 0xc8453681630031 0x211427580ff108e 0x3fe0678009007a))) (q (q (w 0x3fc4028c1f0239 0x78a067c03d019e 0xc840bc40ff84ce 0x3b464088251cba) (w 0xf450786b11c1e 0x572095c009019e 0x31bc40788bd062e 0x208402180210312)) (q (w 0x1fac19e8d1d0d12 0x4ac15081c115ca 0x33c50788270502 0xf6004803d010a) (w 0x203a021c6870279 0xe3409f40cf8e5a 0x19fc4308db11942 0x19c464c412b90c2))))) (q (q (q (q (w 0x13fc62a4137863a 0xa04561804d0ba6 0x13e02786790012 0x2d5c175865305cd) (w 0x19e40f384ff0226 0x13c4008009007a 0x13e0278801027a 0x266464880f90371)) (q (w 0x19dc14084810273 0x1fba09dc9450312 0x4f6648899901f2 0x13e004813b009d) (w 0x20cc00489e51809 0x5766fb804f809e 0xf40ae80a51015 0x2662052c04f09d6))) (q (q (w 0x396c3588cc916da 0x29400482810642 0x9e2052c0090276 0x4ee648813d14b2) (w 0x279419081e70215 0x42c60f88088217 0x13c052816b10a2 0x383a027c03d0012)) (q (w 0x207c01e809504c2 0x2960048085009e 0x141c639857518a9 0xd6c14f81871596) (w 0xafc16185a11c1e 0xb2c45e8821118a 0x210c72e87a90642 0x2940f380ed09e6)))) (q (q (q (w 0xf432e8009010a 0xf60278477009e 0x19e414084471585 0x44c02e404f8012) (w 0x121c03b8d1d1002 0x24140882f0012 0x13e27f804f0cf2 0x2b0c2e98af70d85)) (q (w 0xa0402788350dae 0x1ab2027c0090d62 0x17dc30685a1114a 0x29b418b86050ba6) (w 0x19640048281009e 0x1fb202ec679007a 0x1194052c2db090e 0x17401a8215056a))) (q (q (w 0x13c01e8009001a 0x8c4489405d89fe 0x2bdc15a87231472 0xa043d3833d0602) (w 0x29a4405800d0d62 0x20d401e8461009e 0x21e4027c00900ba 0x2e744d889ba80bb)) (w 0x4f602188008217 0x5760798a1705b1 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(3,1026874047126208553),(4,2089000),(6,163),(7,14631420108),(8,1040432681274720296),(9,8560320664684242632764),(10,9408924972110761443368),(11,1148540514956067020),(12,631421964071223009182487937065),(13,9335137992516649533495),(15,22542538678277),(17,3556843525),(18,8560081975006121230376),(19,48362382970945264964976748),(20,17531453764976303055044628),(21,68723436593172),(22,414375701173764116),(25,127008962437172),(26,12281348129),(27,1613965),(28,828731058497036340),(29,71335183677941002307076148),(30,17114726453),(31,1148544361098018849),(33,9408920464662172459133),(34,2535603291679656972519812790263812),(38,131956429209654),(39,9408920464662171975793),(40,631425893485929082708489322548),(41,1010196855121254346185310306348),(42,45085412720649),(44,15436669071),(45,56628070391815),(46,9408920464662171885665),(47,140202833830103),(48,1040449721154461736),(53,2147622917),(54,2751643653),(56,117654522871849),(58,1108011409998159889),(60,79723788034088),(61,79723788017704),(62,75325540171817),(63,1013428127752831159),(64,4612190454574559330324),(65,120957017399313),(66,87),(68,7674624745369370665000),(69,1787959292192882708),(72,77077544409605195911315508),(74,53330005368873),(75,10773348932546904498180),(79,72543740499624311995408436),(80,74356907868083283227893843),(81,633902378470275652668515172404),(82,631419243766736405141837332532),(83,1148557009375518949),(84,170159794721466093031965139574141462544444),(85,1153061708514517214),(86,53882311630898),(87,88255274419400942389723140),(88,127558717775925),(89,1955571067137462280200),(90,125354191388688),(91,8486398587000874860689),(92,9408920467961311584310),(93,33853944789815585354924076),(94,9408924963311782428726),(99,68726255525941),(100,9408979020803109339222),(103,119988101444756862706696196),(104,1148550411634524284),(105,139103657795686),(106,628947897750361596845895303334),(107,76473450412173454421926028),(108,64986515060305552884154408),(109,30830929201459865328386116),(111,5369266181),(120,1139532215585521718),(121,10000310324),(122,123709890969806),(125,1148553161084772556),(126,77077913376038260135616674),(127,1035919733113798697),(128,631416523388494322508700655639),(129,6174449683),(130,1148541614399914038),(132,15033565217),(133,9003042556540749848667),(135,9408924968255692210229),(138,968374534258720808),(139,119860458823823),(140,131406874075174),(142,126458937704550),(143,37782732347150487924154372),(148,631418941535313044276940038294),(149,42374010715944471500080675924812677252),(151,309518863286433974949778063366),(153,77077876473539614255538217),(154,1148541614399914036),(155,68725986779189),(156,17531453764977402566746116),(157,309519164226513198010046160900),(158,77077876446512512892665910),(159,9798992004),(160,4169428084750318755893),(161,309518863433985395795408814100),(162,21460573363691889757585447),(164,563017030543646797),(166,999917328065290387),(167,1004423675800354956),(169,1139543212379906269),(170,8301732974134400450693),(171,436900845532217353),(174,73752592410659409078820916),(176,1783494179499393084),(179,2535578529251983314783560406589472),(181,1148557008704381143),(186,9335083928977404993576),(187,38085295888482371839295534),(188,311998672632078311288469815316),(189,9335178527112722612397),(190,76473302838225805165109281),(191,8892344050210917417096),(192,8892344033167883149352),(193,4686035973815725793288),(194,72846303851798961427906600),(200,55528558764037),(201,67627347927078),(202,55528894341140),(205,10773348923201055662084),(206,10773348927599370608644),(208,68727664648261),(209,37783101313538468883054636),(210,90718635196456),(211,70126146885084519554588724),(212,100615448461398),(213,3800484181780537065476),(214,125905692565556),(215,1130529414310109317),(216,125905155432500),(217,8707908163810150654085),(220,17531453724441157293981700),(221,572013781216305193),(226,3800290518202077995029),(228,10846928735012546469894),(229,70126147164337935236169780),(230,68727664844845),(231,100617059360808),(233,100616522227752),(234,127005875298344),(236,1139542661550162124),(237,69217939977452939333476404),(239,8523427155094131867688),(242,563017031214538785),(243,12415574057),(244,5172586444331497932904006048325684),(245,4612140932571314167849),(252,8389402677),(253,74357129228998971589320742),(255,69827377856572),(256,101716033871912),(257,255033179546539802133392449540),(258,1013431426019287174),(259,499955638966083628),(260,77077876473539614255349895),(262,30829748429675369062522886),(264,968354193227153461),(265,4612235519711716933677),(266,12416630825),(267,6510190624),(268,38085258954461827773857838),(271,4575301492568635244564),(275,4686036011753440903269),(276,131951395651636),(277,936843839980765224),(278,27113021484),(279,102266259734690),(283,55530639360008),(288,9335137965575863828625),(291,77077913344504263832076450),(292,91812442480676),(294,138554371768461),(297,55528894357545),(299,1153060599606190121),(302,3763523143490420776966),(309,8560320698773867495464),(322,137454054760658),(323,9335137994716412035158),(324,97318524297256),(326,70126147029240944149037108),(327,97318390079528),(328,132503030833192),(330,132503030603816),(332,125905154768936),(333,8892375605649576943782),(334,6778658893),(340,37781809897339221321302060),(341,26105798700),(342,12282388532),(343,12550823988),(344,9408924968812025708689),(345,88255274626568174516207620),(346,9408920468511067455663),(349,2029358045082171883524),(350,562979093835259945),(352,3557064723),(354,72846562326921515114274992),(355,17047404599),(357,68726724927508),(358,1085494519158644788),(359,596759038729724023150615117876),(360,846777896022474804),(361,9002857885867223318580),(362,9002857885867223187508),(364,9002857882567748780084),(365,101166680678452),(372,9003074085041039228981),(373,101167352037526),(377,3557031958),(378,950362887817560116),(379,101717106917416),(381,131957033566249),(385,9371959419221404950654),(387,563017031214809165),(388,1144052852273717341),(390,4612190472718380548112),(391,77380587593330983593279528),(392,6778314759),(393,563017031214342189),(404,1098981124422664244),(405,8214690364031415881901383115702304),(406,139100905914530),(408,62127776178221),(409,16980090932),(417,454916894852644884),(419,1031427681042202664),(426,631423776611231038910814527540),(427,222657278689284),(431,68727060881509),(435,3726485526409218695188),(438,68727060865077),(439,5192928280801130319949736476778537),(440,13691822212),(441,15302434948),(443,74357830281905344559308966),(446,1819524076835577909),(448,4685711708044612747270),(450,572025879736934487),(452,68724107730997),(455,72846562344935913623519272),(456,42207978933214922353554044360693432480),(458,132506789388328),(470,224306412503116),(472,1837538473465741344),(474,128108608659496),(476,132506789404712),(477,131957033582633),(480,34155954703637576006574100),(486,13429734148748914237484),(488,1099004210743418897),(490,68726725287989),(495,213858702778372),(496,9335097462319832473640),(497,314474553079665030200849547310),(504,4764893191),(506,13221224527),(508,224854020571180),(510,69827377619015),(512,17114986961677228093904419464696463364),(514,14362476560),(516,3173159765939943784452),(518,76775645059141412754555025),(519,8855446014477700767776),(523,1153060607592538165),(529,633902377916778744420364763286),(531,15034138720),(542,270245117720600596),(544,131951194325124),(548,8560329705974398378119),(551,2089231806845364757548994643787780),(561,76473450434700800018735264),(562,1148513574035144756),(563,68725986926624),(564,9335137992516649648214),(565,534855083523314625403381751911),(566,8191322743263783567505),(567,6789226060323853017129),(568,37480722248666069948809260),(570,8449437548705657290792),(571,16107880560),(572,1148536116170981526),(573,999917878962077846),(575,8117414157132810461236),(576,483381),(588,42373706457516890374138312216955371572),(589,37781182613454676386004996),(590,631422266265793366462084489255),(591,1040457421293019176),(593,9076883578784056729640),(598,314474552710833739215743172652),(602,1148550411164024928),(605,1139534415615680718),(607,37480832942652308352237636),(612,77380587593326032903913525),(616,68722496970784),(620,9335137992517053178016),(624,4649007398023202455628),(625,434193),(631,38388006967722100727808006),(653,6778486837),(671,213861857525859),(673,75566940623003356736667826),(677,6778806325),(680,9482766002593492795444),(689,1031444175261311109),(704,6778748964),(706,8389271629),(716,56631425835015),(719,9335178530961013309619),(722,572025879736991852),(724,4685981958108189401125),(731,37480722248663321169739820),(737,8892321549808993599661),(741,69827377635407),(742,38387564173826530413551648),(744,8389402704),(756,1085494519158989007),(759,1026889441027473449),(812,16980549684),(813,16443547700),(827,30240126869509),(830,1139543211977195665),(836,508963386433019940),(837,563017579627978772),(842,88255274414892394825711620),(845,1144032512986611838),(858,572018182148735026),(866,138553766936645),(873,9445872502353861918882),(876,213856219611140),(879,454893802491289620),(881,213858904293420),(882,222652312633348),(883,3318039),(884,224851335888900),(888,4575301489820795904048),(889,3320765255823988736044),(890,1139548160047939757),(892,1148555359436914863),(895,3252517),(897,3350821),(900,3252519),(903,216057927548972),(904,5369266217),(905,217707194990636),(907,222105241501740),(909,572006635934416940),(912,29139474325524),(913,4575067281746565644332),(915,8389361723),(917,567485442510143532),(921,3318087),(923,222657145061452),(925,217709342736460),(926,17047404670),(927,4697686021),(928,4563894325),(931,3318097),(932,161085299392611),(933,217711691669582),(936,3318109),(937,9003056068993060470933),(940,3318111),(941,37783101318059662709833774),(942,123157517164640),(943,999893686149103761),(944,6494042131851214160008),(949,2990429),(962,9076838533990616522902),(966,1135032458744864809),(968,1040432681274671254),(973,454916894853013536),(979,6510051376),(982,131956496638158),(989,628949711360505988119847649435),(990,1026938368556441641),(992,1139543211977138321),(994,69826572460119),(995,140204713058535),(996,8560320643240007475221),(997,123709890871429),(999,2068939489489641863547187101761540),(1008,62128782958640),(1014,9408879927867479441540),(1022,454900949786730537),(1027,62129655373872),(1031,18135842856281024290144260),(1032,18135842856281025699545094),(1037,32989040254996),(1038,2617507847),(1042,140204712927415),(1048,37936372719621),(1053,8388976657),(1061,722987208006830026910370938884),(1062,8389492795),(1072,131956026753228),(1073,4026982453),(1074,125358687567913),(1075,463909248217432086),(1078,180241),(1086,69827377725500),(1090,9408924941870836269201),(1091,3542202753600629358668),(1094,1148519072331612310),(1095,69827377872990),(1103,1112492474402766900),(1104,30240126795781),(1106,139104328851662),(1107,9445872508951536042172),(1108,1148557009375502388),(1110,1153060609606778932),(1111,1153060607593439420),(1113,1153060609002676412),(1117,8389435469),(1118,68723168157716),(1120,77379554490089513793355921),(1121,9076626847212990808115),(1122,37387422310420),(1126,7583793169),(1127,74357940935341591244529842),(1129,33854018585810625662386222),(1131,37781145733485025370161193),(1132,1819524076029780000),(1135,1026944425064693846),(1136,32989040255012),(1139,16980336855),(1148,454892702644117542),(1150,1139511873076502580),(1151,69827377856604),(1153,563017031214538760),(1155,8855464076159572877366),(1157,62128917282848),(1161,1148555905367113890),(1162,68723033899040),(1163,9002857885867223064628),(1164,68727664943149),(1165,68725852823612),(1169,130300517498972),(1171,218254266122244),(1174,4698177577),(1179,125356539945014),(1181,15302434981),(1183,103915527094324),(1187,1044962114592628775),(1188,67623522148372),(1195,68725651431484),(1203,14429610036),(1206,1148557009375445175),(1207,140204243271899),(1208,3691249671),(1212,30240126844950),(1213,33853944789827131569438764),(1216,7248601189),(1217,77380587498732847335899188),(1220,55528894308390),(1222,594278926303732231058777817224),(1223,9999974482),(1225,4026867729),(1228,3221561382),(1230,123151745196053),(1235,15302574180),(1237,9408924942419719495732),(1238,6778290196),(1241,60480052568102),(1242,29140078297108),(1243,1139543212245655604),(1244,140754468692020),(1245,8389492827),(1255,5111771407403501709985384058093728),(1259,110016271317446433922424869),(1260,6912786479),(1261,828731057691697204),(1264,1148557009375502524),(1265,6778667028),(1266,131948911960085),(1267,4026966021),(1268,572025879736934494),(1270,4612104896077579534380),(1273,8892371100950437871782),(1275,27447975968),(1278,1130504672546816052),(1279,139100570148916),(1281,69827377618985),(1283,69827377618952),(1285,572019282331623472),(1287,15436791910),(1288,1112515566226948150),(1289,33853944789819433645621292),(1294,1148555359906676951),(1297,77380661402831873436385442),(1300,77380661380308377741394082),(1301,7099157835831164394486979466281008),(1303,77380661402821424854696098),(1304,139653278580805),(1305,563000534983155748),(1307,30829748465705265861550086),(1308,9408974522152426143966),(1309,454896551270432809),(1311,7584096348),(1313,309519165997400627436425879556),(1314,1153054010859307213),(1316,373841655125557252),(1318,62128917159968),(1320,563000534983155732),(1323,1153061708313092311),(1324,218256749289476),(1325,2751725588),(1326,495452590436704297),(1327,1567320846489067599),(1329,495452590638030889),(1330,3173083187703512612868),(1332,8523219974117707382825),(1333,27179261958),(1334,62126433837088),(1335,9482765964655509372982),(1336,56631627259945),(1338,184667377475059719),(1344,6510305348),(1346,69825498669088),(1347,68726255231012),(1350,4501460462632102674469),(1352,62129655382057),(1354,68725651152941),(1357,3221561380),(1360,110016861820450416187842604),(1361,26391433519112),(1362,6778650665),(1363,9076807012641851195542),(1364,26391030824967),(1365,62129789599805),(1367,999917325514842247),(1369,5369282601),(1371,2751725590),(1373,68725986951200),(1374,572025879736918076),(1376,6510116881),(1378,88255311515560969450618884),(1379,56627600588807),(1380,3726593625445262999556),(1382,33853465129440271045066768),(1383,138001058816150),(1384,1148557009375387855),(1386,1148557009375445207),(1388,1148557009174143191),(1390,9999556640),(1391,6778748933),(1394,463901001746030614),(1395,56631425687559),(1397,633901773380108981307044020374),(1398,2751725573),(1403,1135029716073300092),(1404,77077913376038260135559344),(1409,118209782366374),(1417,56631627014151),(1418,27112431660),(1421,596757225156310956348273868950),(1423,30239321489415),(1424,140203907621071),(1431,50582769532934),(1433,9445818460806795624557),(1434,88859848225856477404135430),(1435,68725987065888),(1437,631425591254541697852643811367),(1442,76473561164703735578198178),(1444,463926292258414633),(1450,1783495277937418316),(1453,62129789444141),(1456,70126220933327874010955926),(1457,1135007168165814326),(1463,123315045791168742289932332),(1471,53331616104480),(1472,12027736550504988786756),(1477,68726255534157),(1485,631425893670518143178331570230),(1486,8389353540),(1489,68727664902197),(1494,9408979020801432281250),(1496,7584186385),(1501,6778568712),(1507,62128917299232),(1509,8389353532),(1517,277327586340361188502256353288),(1521,8389435483),(1524,7583858705),(1528,6778748948),(1533,6509740052),(1535,1153061708514443439),(1538,6509895700),(1544,140754603065569),(1549,9076798002144061571207),(1552,9076838537839242788999),(1553,9335137996365948010660),(1557,9076798001593970188423),(1563,7584202769),(1565,999917328870719671),(1566,62129789599785),(1567,8892253978219376681096),(1568,1153061709319749815),(1570,128108541542441),(1573,1108005919353659542),(1576,968374537145335958),(1577,1148557009375502556),(1580,9335178535360133562461),(1586,1476550664),(1589,8389533773),(1591,16624574892287797841936388),(1596,1837528577726980174),(1599,68725986852924),(1600,29140078370836),(1608,3557105686),(1609,970583076095590595141503926313),(1614,9408884439714383716527),(1619,1148550411634647238),(1621,14315123789751604518916),(1627,9408852905719624155286),(1629,62127776063527),(1632,68727664771117),(1637,1013429776952729733),(1640,2140029502323630850052),(1642,26391030841351),(1646,17531416839961858464342022),(1648,1139536064882180192),(1649,222105040199721),(1650,1819487238497837088),(1658,14905230449475850674213),(1659,68723436593188),(1665,2878034386455107780612),(1674,454892702644117512),(1677,140204713058519),(1678,463901001410486280),(1680,2140043011473245519876),(1681,3556950024),(1682,387342556859727892),(1691,14647264289761727758386),(1692,2147647505),(1693,163857),(1694,968375087236694163),(1696,626470506108656417141298733076),(1697,138000991568022),(1701,11207573545),(1706,56631426146372),(1711,53330340814865),(1713,9003096605238333579460),(1714,77380661294669605875671081),(1715,56628540211241),(1720,13429734148748914294845),(1731,572025879736737840),(1734,8892375604548789969060),(1741,222105442885678),(1745,999912927468372113),(1748,62127776047141),(1749,32989308690452),(1750,2515296119950599907164331102814244),(1751,30240126803988),(1756,1139543212379906212),(1757,454896551404675113),(1761,9999400968),(1763,6913040431),(1764,29139809861637),(1768,9003056068993060839629),(1772,1108003718182658226),(1787,140204712927447),(1788,76473561182726933536538812),(1790,1148550411634647175),(1792,274745968568901670),(1793,414374051772104724),(1795,37782326469233576784724014),(1798,76472860093812657825546295),(1799,14362787894),(1800,29140346839060),(1804,463926289976598566),(1807,563012083211083817),(1817,69825901371471),(1819,6778429481),(1822,131400163369054),(1823,1148536114761842854),(1825,572019281996062765),(1826,62129789829217),(1829,846779545021481100),(1831,26642366473),(1837,563012079385419817),(1838,16913186940)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749052 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x65e22084871835 0x4f40ccc2811acd 0x1740278009105e 0x10e021804e80bb) (w 0x2c540d1868d06ad 0xcf453683230636 0x4f65768b1f0502 0x85415a80a5145d)) (q (w 0xf4004800d0dae 0x17402186870cbe 0x108a021c4ff009e 0x13e27585f7070e) (w 0x158a02ec0191015 0x8a409f828d06aa 0x200c0c380a58412 0xd7c54d805f12ce))) (q (q (w 0xf40068805042a 0x13ac6fb805d0cbe 0x2414080430776 0x2402184eb0032) (w 0x26449f84988033 0x11e40af808f0136 0x7a409f405d89d6 0x259c07b81111b86)) (q (w 0x1eb41c3847a833f 0x6d6275805d0a3e 0x13c3d688c1001d 0xf443c7819f036a) (w 0x2a6c40181870cb6 0x13ac10a82810072 0xf400c816b1016 0x1dc021805f001a)))) (q (q (q (w 0x44c048419f8012 0xf40218019033e 0x24601a8a6c8033 0x2920cfcd67108d) (w 0x61c41c805f12ce 0x1dc01c8a9b1a3a 0xeec32f803d001a 0x37dc140819f042a)) (q (w 0x2400c82dd0086 0x30f402a81f6814b 0xb542e9818701c2 0x194c21f8a1d05a6) (w 0x76a0cfc2810c96 0x230409541b58452 0x13e275804f0f5a 0x24fc04f89fd0df1))) (q (q (w 0x32dc31e819e813f 0x8a46e1838d01ee 0x61c03b84eb05a2 0x27f2095c2811536) (w 0x17e41708a1d1b86 0x2a6c0c3812b127e 0xf400680771332 0x294021801909d6)) (q (w 0x32da052c0090502 0x370c1c680f705ea 0x292095c2d10452 0x2400c82dd042a) (w 0x29615788ce8033 0x2acc30782fb128d 0xa0c21280751332 0x10c0b7801880eb))))) (q (q (q (q (w 0x202453480b88033 0x644198461007a 0x40455b40438012 0x13fc4198169090e) (w 0x2e600c80090086 0xb6c1698653032d 0xad4232893f035a 0x13fc4b380b9108a)) (q (w 0xb7410a80070cb6 0xf4004800d0086 0x64419865f08c2 0x8dc025812e8087) (w 0xd8c55281251776 0x20f4025c8bb00ee 0x4cc0b5803310a2 0x10c0048505006a))) (q (q (w 0x296a05cc019007a 0x4be58f810194d6 0x2664099cce3069a 0x6b6422819f8382) (w 0x339424d8ce31331 0x296c576812f01ca 0x13ac04f812a825f 0x147c02e409f82de)) (q (w 0x5bc09f8111009e 0xbc060404f92ce 0x1fb2017c0871996 0x2a6c137802f009e) (w 0x5943ce809f030e 0x17c10a8077025e 0x340b5885102de 0x2e4404803d035a)))) (q (q (q (w 0x6600c80090086 0x28fc60284570e21 0x24042881f0842 0xd5c380402f8032) (w 0x7c43468065033a 0x96470f860d03ea 0xa04191872b04be 0x29b457681350602)) (q (w 0x2143ff80350d62 0x64017803d0012 0x18342c282188087 0x13e1408a91100e) (w 0x10541d183f31879 0x13c3ad805d80ee 0x2f2c19c833d0332 0xf402181350d62))) (q (q (w 0xd2c00c802f0012 0xbc0218135027a 0x11dc00c803d0012 0x121c09440198032) (w 0x46c37d8694805f 0x3fa00fc01f07be 0xc8c048403d80ae 0x32472e40439cb6)) (q (w 0x15e0768c04809f 0x17e0048019021e 0x67437f8725064d 0x38fc0db81f10472) (w 0x278472e880b055a 0x151457683170602 0x6400381690f4e 0x20d2048c009010a)))))) (q (q (q (q (q (w 0x17c048881f1a36 0x1b62048c0850032 0x1cac3b3825919aa 0xe241ea8189079a) (w 0x255c22c8a33018e 0x12cc52880ef01ce 0x3744162409f8642 0x180c358809e8173)) (q (w 0x27e04880090032 0x327448981af0421 0x30651c8dfd0b12 0x350c41681b711f1) (w 0x5e2060ca390182 0x20bc0f3899d08de 0x56c23c812d0182 0x34358835102c6))) (q (q (w 0x2419086870032 0x200408984ff0122 0x27e04f8427013e 0x2dbc12c87031095) (w 0xc8c23383ed0e56 0x2bb455d8b370a8a 0x1c9c2f787a702d2 0x180c35880850966)) (q (w 0x27c04880090032 0x207c6a58e3e8123 0x24440082ad010a 0xa2048c009013e) (w 0x2407681691902 0xa6048833d0672 0x2b5456880a3002d 0x1c8a00bc65f0d92)))) (q (q (q (w 0x1c3d38b3b1c02 0x640068029002e 0x24419e83390012 0xaf405d402988c2) (w 0xa8406383d518fe 0xaac655409f8642 0x31fc1e686968147 0x14c28a40c18966)) (q (w 0xd2c029c4670a22 0xaac1fc87670182 0x326259833d0672 0x1c3d385450646) (w 0xcf4014809f08c2 0x6430180910672 0x62410140298012 0xcf419c82a115ca))) (q (q (w 0x34740e081f10042 0x1c3c64980a281df 0x208207fc33d0672 0x3bc07f8e191152) (w 0x34740e081f10042 0x1ac4042804f1cba 0x24400480190c06 0x151400340ef8052)) (q (w 0xcf404f80c901ff 0x2212064c0850672 0x26ac0f88465036e 0x357c34b87930476) (w 0x21406482310646 0x27c2598029001a 0x24419c833d01de 0xa600480190c06))))) (q (q (q (q (w 0x20ba064c4b50031 0x1b1c51c85d314ba 0x284a077c66b0c52 0x4ae3498691096e) (w 0x7d40f880210145 0x180c4168aa1093a 0xaac3b380090032 0x1114535845c825b)) (q (w 0x2c5415d8363000a 0x1a1c27f80ef025a 0x2401480c90cbe 0x644014881f0122) (w 0x1a1c00480ef025a 0x207c27f865f0192 0x4b604280290122 0x20b411d849d03e1))) (q (q (w 0x13fc07781cd0d22 0x64042881f0cbe 0x32419186870012 0xa60488029025a) (w 0x1b0433f8a45001d 0x2c84366865f09d6 0x32600c80290123 0x1b342798a4501f5)) (q (w 0x198401480fb8032 0x21406487ff025b 0x4be49d85c28193 0x3972048c0910031) (w 0x31bc14380a3117a 0x11c31888210042 0x35942b68a6303e2 0x17b45078d1d0382)))) (q (q (q (w 0x2442798c110ba6 0x32400480190d9a 0x288a010c029010a 0x11e366865f09d6) (w 0x7040f8818908c9 0x13cc5ff8a29141e 0x8c4023812d1c1e 0x3401486cd0042)) (q (w 0x200a010c0190012 0x2ec63f40299882 0x11e190813707aa 0x24051c0ed14b5) (w 0x7bc1bc83a08177 0xe2467b83cf12f6 0x2f2c13b884d0e4e 0x18a42cc40c98642))) (q (q (w 0x324389812b019e 0xc844f3827704e2 0x33e25b81428193 0x180c02380c9105d) (w 0x17c13b82710a8a 0x11e00480210032 0x121c57b80f70251 0xfc00486b1156e)) (q (w 0x11c00680171016 0xd3c02940178032 0x1b8c1fc87670182 0xba01fc4b30e4e) (w 0xbe400811309fe 0x9c413b8017007e 0x8400c86030012 0xda46d640178a8a))))))) (q (q (q (q (q (q (w 0x28ec3fe86310546 0x15c0044047831e 0x6400484b5000e 0x17ba029c017010a) (w 0x115c161405f810a 0x14c02f802e8183 0x14200bc0170012 0x2eb44f089a714e2)) (q (w 0x21400c800d1cba 0x31c003402f8012 0x9dc017803f0a8a 0x383c411881f04e2) (w 0x180c0048085002e 0x2fea00bc0210032 0xbe3728a6b01f2 0x5a458f8aed19c6))) (q (q (w 0x1b7a028c0090042 0x14425a405381da 0x27a028c0170032 0xfa04fc13704aa) (w 0x2a54042827101fe 0x180c010809f0966 0x3ba04fc0090032 0xce41a4812b09fe)) (q (w 0x31e13b865f0d0e 0x2f8c39b40c984aa 0x338c06488bb1692 0x14404f882f103e) (w 0x8400c8603010a 0xca00bc009002e 0x64053880b00ae 0x1e5a028c009002e)))) (q (q (q (w 0x16fc311843504ae 0x1b245688a57001e 0x17b4010826f0012 0xd3c05d409f8032) (w 0x9fc04f883f008e 0x643018051002e 0x1c010800904e2 0x34402880850012)) (q (w 0x6425a8019002e 0x3c31c80b8808f 0x1f1c57b896f1472 0x1ac42c485410bd2) (w 0x17b432e802104de 0x1a028c019002e 0x1443e3883f00a6 0x11c04280170032))) (q (q (w 0x159400c804f0012 0x6425a8085002e 0xfc2a2805e808f 0x180c004827104ee) (w 0xfe02380210032 0x7bc0348cf71a41 0x13e07387c90742 0x279c02780cf14a1)) (q (w 0x329c01983750642 0x9dc13885450b12 0x3043fe404f8c06 0x146190818f03d6) (w 0x20b402880350095 0x240238021009e 0xfc00b80190c06 0x381c0f782368097))))) (q (q (q (q (w 0x9c41b1858117c6 0x14c063404f9176 0x180c0108271008e 0x24042881f0032) (w 0x14601f804b1002 0x3c33f84f51471 0x17b42f482cf0b76 0x338c11b873680a7)) (q (w 0xb8a02fc36303de 0x2a411b81ed0236 0x2a1c2a989ad0c62 0x1594301836300be) (w 0x8425788bb010a 0x144029882d1002 0x1a1c042881f0096 0x2400c8017008e))) (q (q (w 0x14c416804f007e 0xfc40f804b00a2 0x2404280470d0e 0x5e00c80170042) (w 0xfe4058b9b1005 0x13ac62982b10f3d 0x11c25e80f4808f 0x9fc366826f06de)) (q (w 0x6412380210012 0x20fa023c00d002e 0x13ac36680470052 0x6400b865f007e) (w 0x2b642c4883e8053 0x3401485ed01fa 0x3972014c0170032 0x640148821050e)))) (q (q (q (w 0x2cca014c017010a 0x10dc2a28981188a 0x2f44b688470f3e 0x9fc00c86cd04de) (w 0x13ac01480210012 0x1b3427580ab002e 0x5c0828019002e 0xa409980208053)) (q (w 0x6c72e40298012 0xfe04880168037 0x11e33080fb002d 0x283c023819f1c1d) (w 0x8da023c009007e 0x22ec1b186f300c6 0x20844dd884d02fe 0x188c2c485a1049a))) (q (q (w 0x9bc02385ed15f2 0x9c401486870d9a 0x101421b808504ee 0x84004827f007e) (w 0x235a004c019002e 0x5e19e83390642 0xa8419e840117f5 0x1ec220402182d2)) (q (w 0xc64010402980f2 0x860b488a11036 0x9614c83950049 0x296a01fca5912f1) (w 0x2152023c0770166 0xf3c2e6404b91ce 0xfa40ec404f9c8a 0x2aec25584e110aa)))))) (q (q (q (q (q (w 0x10844858bc7149a 0x146004846110a6 0x393c564819b0581 0x1c0c01180670662) (w 0xec40938d2516aa 0x135421080ed149a 0x14e0288461178e 0x1bfc72780970581)) (q (w 0x8c26a8b551592 0xe74681405f80ce 0x246289841300d3 0x3494011806700be) (w 0x279410b8023824e 0x146230805100a6 0x2d141da854107c1 0x195c2e2809b00b2))) (q (q (w 0x9bc518816d131a 0x11ec3f08b7f0f42 0x138442a806300e6 0xbcc55d812701ee) (w 0xebc004846101da 0x141424380510786 0x122c25484cb0842 0x17340068bc71216)) (q (w 0x14e02883c3178e 0x14c42989e50045 0x1441e1800908c2 0x249c06280ae8047) (w 0x14e08b80be80a3 0x104c0078abb0095 0x13840ab404b87d2 0x380c52484ab08ba)))) (q (q (q (w 0xa540b68c3f0096 0x3b400484610f42 0x1cc0378063042e 0x17c692404b80ce) (w 0x3b4093821708c2 0x1bc033804b0122 0x12e0768217024e 0x14e0b68c3f00a5)) (q (w 0x3a011c04b0045 0xa5461f8053085e 0x8e0b480228097 0x11b2029c9490d71) (w 0x15c011405f89fa 0x239c02f886080af 0x17e00685c50b8e 0x24632583350d4d))) (q (q (w 0x57a04bc00d15d5 0x5b4089809d09fa 0x12e0b6804a8137 0xba204ec64d0b3d) (w 0x27e2a085890b72 0x12e2053c81d0701 0xcd40ba40a9815a 0x2b62e2800e8157)) (q (w 0x3a022c3650089 0x3a059c42d0866 0x13b40b78a4508c6 0x53401440b98d9e) (w 0x11b4147822b016e 0x6cc03e40b7801a 0x2ee03c813e80fb 0x10f205ec2890ec1))))) (q (q (q (q (w 0x296409240bf864a 0x198c61040c19c9e 0x56402c8482818f 0x112c14281310c82) (w 0x33e1b280de8193 0x3a056c3870159 0x346333809b1896 0x30ec329803d18a1)) (q (w 0x34117403d80b2 0x37e006832c80b3 0x2c6a073c00d127d 0x3436940ef801a) (w 0x3ee006875e81eb 0x5207ec00d08d9 0x13b407e400d801a 0x1314367830e802b))) (q (q (w 0xf601e815e81ff 0x2f406f8e4b00b1 0x120c04880fa820b 0x25c452838709fa) (w 0xf2048c66300be 0x9540fa403d8226 0x26745f84097837a 0x45e71b880281f7)) (q (w 0x15fa08dce371081 0x4a62a081d5076a 0x112096c07b027d 0x231428d82c30476) (w 0x3ba022c3210596 0x22402c40ef83aa 0x4ce0e982ea8113 0x2ea09ac3410255)))) (q (q (q (w 0x83401f40bb80f6 0xce44b8803f8e26 0xd44470823304aa 0xcf401f41379142) (w 0x4dc18f831912e2 0x4f60b481379142 0x4f40a1c33f106d 0x53619f8852827b)) (q (w 0x25c43728d9b0282 0xcf40b480e901c6 0x8609e81430042 0x4f603383f10745) (w 0x135439983cb1701 0x1f145e388d90b9a 0x5060b48421147e 0x55e0428023104d))) (q (q (w 0x8c41541418282 0x5060a0815b810a 0x175451f804f178d 0x5040ad815702d2) (w 0x20b405e80f4809f 0xd5c4f180870952 0x5b406180cd027e 0x18c0378a6500c2)) (q (w 0x4f409381210f2a 0x30e21380ed1a76 0x3b4093844300a9 0x30c20a841d0e6e) (w 0x3f202ac0851066 0x4a41c884cb081a 0x5b444783b50a82 0x9bc3ca8607105a)))))))) (q (q (q (q (q (q (q (w 0x245446681ff157a 0x236402a88350642 0x75433286d5106e 0x13c01088011066) (w 0x44c32b809080ab 0x3ec25484168123 0x30e2138091105a 0x361c0948c791c79)) (q (w 0xcec1a6882d07f2 0x7fc55e83410626 0x20d4190887d0cda 0x1b5402a81090186) (w 0x84400882f0cca 0x1560278833106e 0x1174692839d1555 0x121c05080ed024e))) (q (q (w 0x175404284270cce 0x1bc402940c39066 0x284076845b069a 0x17542138667090e) (w 0x1d6451540539066 0x27a41be891b069a 0x30c0298321070a 0x20cc400883700aa)) (q (w 0x209a010c021009e 0x11c140808500ae 0x1d72023c02102d2 0x1b5468a882d0122) (w 0x198c03a87950502 0x20cc0108077105e 0x11c41a8427106e 0x3dc0f3846a809f)))) (q (q (q (w 0x6ec40084871922 0x20cc0108427009e 0x2a8a027c047106e 0xc841f1405384e6) (w 0x240c076802b00ba 0x15603b866d00a6 0x11c41b804f1066 0x2842010c0190042)) (q (w 0x36a416140478cc6 0x1074034404f8662 0x1d440544069882a 0x66c37d87010a7e) (w 0x40c22e89e30796 0x299415282c1088a 0x24607680cf027a 0x244033806f00d1))) (q (q (w 0x3b40908127136a 0x842828069826e 0x2a61a588628143 0x1c82061c34b0e81) (w 0x15041da855f030e 0x30c1ad89370cae 0x3d605480ed100a 0xed424f80ad05d1)) (q (w 0x8aa056c6570a82 0x2b43cb80fd0166 0xd8c07dc4ed11ce 0xdd403f410981a6) (w 0x42422e839f087e 0x13c0488d2300c6 0x2a407681650a0a 0x2d4014404f81ea))))) (q (q (q (q (w 0x239c07d80ad0f2e 0x87a03fc0d302ca 0x3d4027807f06c6 0x88c06a404f81da) (w 0x15041da81d501fa 0x2a427686c51016 0x211c3cf80c30cc6 0x840508165009e)) (q (w 0x15041da82e8809f 0x5f41b189a70cae 0x20a426280690186 0x84282804f1046) (w 0x4e412c8a36809f 0x266464884810092 0xa0454d818d0312 0xcd4326817a80d3))) (q (q (w 0x1fe332879105e2 0xfa027c069009d 0x25c4450834509de 0x18d201fc66d0626) (w 0xb04222819b0e92 0x19c0378a65054a 0x3b41b68121024e 0x13c01f866d0626)) (q (w 0x1a61da80b0807f 0x246424836d1082 0xaa201fc04f007e 0xd041a6833b1b0e) (w 0x19b4189832103ca 0x13c048803f009e 0x19dc09d8862807f 0x34da048c0ed0056)))) (q (q (q (w 0x1d2c524868b054a 0x12420a8b2f14ca 0x2a6c4cc818d1976 0xdb4635872b04e6) (w 0x244076802b017e 0x1dc02780551a46 0x26cc028403f807e 0x22c72781c9054a)) (q (w 0xc0438986ff0e12 0x484692806700de 0x34945ad85d5024e 0x1262ea834101da) (w 0x49c033806f101d 0x38442d482c2809f 0x126024803e80a3 0x1562b581450ad9))) (q (q (w 0x154318834b057d 0xd042ea833b067e 0x3b4028408b81da 0xfc2ea808b16b6) (w 0x2d6c02840498092 0x2034150844e80a3 0xc644738303016e 0x34943d0806f02e2)) (q (w 0x159469c81270242 0x246076882b09da 0xc0c05b8daf1019 0x3b42b284ed11ce) (w 0x21540b287a102c6 0x12441588550122 0x3492024c03f0042 0x22a048c0ed0642)))))) (q (q (q (q (q (w 0x22e048866d0626 0x2dc08980c90165 0x59445e87a1101a 0x58c2b280ed09da) (w 0x124045882b0122 0x15c2024c03f0042 0x142045c37f0386 0x10744eb40518baa)) (q (w 0xb041408c3d1416 0xfe4373876f020e 0x14440883010e2e 0x22c0dd80770246) (w 0x2a6a028c3410baa 0x1b94140833b19ea 0xd0402880e901c6 0x272028c5d50116))) (q (q (w 0xc5c33382f100be 0x20340db8841098a 0x266468a87a10782 0xa040b28c811a3a) (w 0x296c09181e701ee 0x144415885501da 0x12403b803f0042 0x2fc19083c080a3)) (q (w 0xfc024805101da 0x202201fc0850032 0x1e74055833f002a 0x12600488531a76) (w 0xf3c25c876b0b69 0x152c221845f0a9e 0x20f40ca89e306c6 0x8442885050092)))) (q (q (q (w 0x20f2024c0ed007e 0x124190851b00d2 0x120a024c03f108a 0x1fc174864b0aee) (w 0x17c32b833502f6 0x15042768663098a 0xc8409a4051802a 0x202402888510cda)) (q (w 0x38dc240883d067e 0x48c640879d01ee 0x2442980771a76 0x8402481e701da) (w 0xfc23b803f108a 0x146004814c8093 0x239c059405f807e 0x20240b984ed016e))) (q (q (w 0x3b469d879d00be 0x12401088270aca 0x3b40224049807e 0x2144034c66d008b) (w 0xfc00488530092 0x2b3c37a4049810a 0x3dc2628015107a 0x3204091879d06ce)) (q (w 0x79c40480ed1a76 0x84042805f104e 0x860248077007e 0xa7c1a0888d10a5) (w 0xafc1e78a1301ee 0xb2c091836714a2 0xc8403b8c810056 0x79c07680171012))))) (q (q (q (q (w 0xfc024802110a2 0x20bc01188228043 0x1e5401187928057 0x200401187fe807f) (w 0x239c05c4049867e 0x117a03fc4c500bf 0x13242548153126e 0x202c4028a6f01da)) (q (w 0x180c0248505067e 0x2442440498042 0x20dc02b882a8117 0x2440640918012) (w 0x2a63e087a08143 0x2442a80ed1a76 0x244050801b8036 0x3ba024c0210092))) (q (q (w 0xb040c381850522 0x19c03780f714ca 0xb74093812100c6 0x10241d040ad8772) (w 0x10d409740b3824a 0x3440558241098e 0xa541dc811301de 0x3b441a8d3b007e)) (q (w 0x84243802b0046 0x5a405640238092 0x8c40f8a0f01da 0x1e5a011c0490042) (w 0x1b3c20b88df0cfa 0xa6c25d805e8057 0xfe01083b903aa 0xe8441f835b1b19)))) (q (q (q (w 0x18c06c83751776 0x3f4030822b16c2 0x7541dc84ed0226 0xfc271879f086e) (w 0x124011811d0042 0x20842628416807f 0xfc41482870d9e 0x27a011c0210046)) (q (w 0x2442a403f8cae 0x8e04280228093 0x63c1608169014d 0x15c411409f9312) (w 0x29c08e882e814f 0x6dc1ba89f2814f 0x61c1ad81f3125a 0x195c2dc8db91ac6))) (q (q (w 0x27c40140ab80ee 0x8d4668409f812a 0x6fc16080e90602 0x1b7c1298dbb1a2a) (w 0x20b44008989031e 0x27e0118077013e 0x262403b8dc90f9d 0x5a4056c18f0582)) (q (w 0x44c4618a3a816b 0x34540db81e7069e 0x15c051882d1312 0x8433180ab013e) (w 0x27e053802300ee 0xfc41080950169 0x8c010809f084e 0x138c015403f814e))))))) (q (q (q (q (q (q (w 0x2ac71b850519c2 0x2541438864812b 0x8c01080a7007e 0x20a402b8834807f) (w 0xcfc4054057807e 0x23403e817e812b 0x1e7c3c882930b7a 0x324407b84e303ce)) (q (w 0x2542a085890892 0x15c3c680211052 0xfe011803f108e 0x2ac08d40578122) (w 0xa1c3de407d8012 0x22c024805700fa 0x2140118021007e 0xfe12a8aa28047))) (q (q (w 0x19b401086030089 0x151408b40458046 0x21f41e7833b1426 0x180c00b83211746) (w 0xfc0c1866d0042 0x5e011804500ee 0x284c68a834d0159 0x2e8c43e83cf0676)) (q (w 0xfc00b82dd0642 0x180c02280770306 0x5e011866d0042 0x7e401fc009106d) (w 0x2c451888c4808b 0xc84022800d01da 0x2c2006c08b0772 0x22c004811b0b12)))) (q (q (q (w 0x24415400d801a 0x8c0068020808b 0x1ad44d9400d802e 0x337437f80af0a7a) (w 0xc6415280cd0e26 0x48419f804f14ca 0x49c0378067136a 0x2b9a00bc34102d2)) (q (w 0x41c0008b130566 0x637f8e4f0246 0xa9405781ab1669 0x1c240008003000a) (w 0x1c5c38986e70dfe 0xc646d54001801a 0xcfc1a080008007 0x80402540018006))) (q (q (w 0x44c58188e705de 0x20d43ca88010cce 0x8e6a0802a800b 0x8c3cf80151015) (w 0x1d0422d835b0952 0xa7c69d8021000a 0x207a002c2bf0c66 0x654002882908d2)) (q (w 0xcfc0008231063e 0x6010800d002e 0x2002c4d9001d 0x84301806901da) (w 0x5628280908003 0x20aa00bc10f106d 0x6c05088250152 0x12469d8015002e))))) (q (q (q (q (w 0x202000c0010042 0x8430180010642 0x2042000c08501da 0x320452d837f0696) (w 0x2b9a00ac077012e 0x5e40882bf0c62 0x249c2148a5f0205 0x1d1c3a8805b1062)) (q (w 0xc6cd834f0e26 0x2acc49683c51a76 0x5c6028a5b002a 0x1dc0918c81012e) (w 0x48c04b80170642 0xf2001cc8100ee 0x180c001401589da 0x3b4000800d0042))) (q (q (w 0xe00488408003 0x1cf2006c00910a5 0xa1c41340178012 0xff42e5839e8037) (w 0x8e00080a48043 0x3472015c6630f09 0x1c4201ec077069a 0x33044bd83c90342)) (q (w 0xea027c66d11fe 0xccc000865b18b2 0x15e2dc8c230c92 0x400981a711fd) (w 0xe5414c805680b7 0x59c59b40578002 0x15c42a83090ba2 0x5a40048545067e)))) (q (q (q (w 0x15c5b140678c06 0x16c02b880a80d3 0xa6403380a100d2 0x154202bc001072a) (w 0x229c2dc86ad15ba 0x196c254830900cf 0x1a600081690012 0x6c4329869b154d)) (q (w 0x384168889f05aa 0x145426583ed005a 0x339418b80690a22 0x2bb4017833f1056) (w 0x24282865b163e 0x21402b821502d2 0xccc03340698002 0x432d84a916c6))) (q (q (w 0x2a14027880a80cf 0x1be0b4851109aa 0x27409f8c2b01e1 0x227c16a81b10ca6) (w 0x1bc2dc833305a2 0x135401680e112ce 0x19c28885150996 0x85403480a10ffe)) (q (w 0x196c2a2860300ae 0x15e000808502d2 0x3cc00784fd032d 0x22bc4c186410b8a) (w 0x239c19988ad1bf2 0xc24000865b12ce 0x28fc28286d50952 0xa6419f882b10a6)))))) (q (q (q (q (q (w 0x17aa033c0010012 0xcc411c83ef0d12 0x214c19e8b1516b6 0xbc3bc8ce5067e) (w 0x240338b1f15da 0x21402b804d02d2 0x27dc1d6402f8a0a 0x4491803a80af)) (q (w 0x1a3c6b886928077 0x1a600081ca80cf 0xb62037c00105a5 0x4168407d8002) (w 0x23600086588103 0xab2048c0010cb5 0x415740958002 0x27e000819c813b))) (q (q (w 0x23f2051c0010665 0x407340a58002 0x2a60008966814f 0x1a055c0010e45) (w 0x448b40078002 0x2be00089b6815b 0x276a058c0011371 0x434a40b58002)) (q (w 0x2e600089fe816f 0xca05fc0011589 0x416640338002 0x33600082288187) (w 0x3ca01cc0010071 0x423f40d18002 0x356000832881a7 0x9aa06cc0011485)))) (q (q (q (w 0x414c40e38002 0x3a600081a481cf 0xbda01ac0010069 0x41a340ed8002) (w 0x3c6000847481df 0x77a079c0010229 0x40da40f58002 0x3f6000815c81f7)) (q (w 0x9200fc001003d 0x3743dd40018002 0x27407e814b027e 0xddc1c68059014e) (w 0x30c2a0809113e6 0x50a012c6630b12 0x12204ec02f0012 0x37604e80ff067e))) (q (q (w 0x1cfa000c0bb0001 0x1c4c1bc86e51c9e 0x2081c9ed0e2e 0xb8443687a1052a) (w 0xfcc0bb4001836e 0x41e31481930ade 0x219c4b880f90205 0x27b409583790696)) (q (w 0xe3a081c339067a 0x10dc14a855b0232 0x20ec34887a10b42 0x12bc08381030646) (w 0x39c0488545096e 0x40e19e8009072a 0x194403e81fb131d 0x4c03483170c86))))) (q (q (q (q (w 0x24405480010206 0x24276839501ce 0x606e809d067e 0x128c3a980d500b1) (w 0x22c2a080c30cc6 0x39c1ca8001067e 0x34409f40018122 0x4e4f98025071a)) (q (w 0x9619f80af0091 0xf4093801f0249 0xf62a281c100ee 0x7c0dc831b19c9) (w 0x25c457680e514d6 0x1dc2688127024a 0x1661a68998803f 0x27cc009838d0409))) (q (q (w 0x5bc00f8059036e 0xf442485e90152 0x9434385450012 0x619f809d0002) (w 0x60008009058d 0x12bc5e583170075 0x33432980c68027 0x223a00fc08100de)) (q (w 0x12dc257888711a6 0x60008050804b 0x1cc41d8a070de5 0xf603d81808077) (w 0xec3c78aaf027e 0x13b40b780a90676 0x12dc33680130682 0x202c1ca80e700b6)))) (q (q (q (w 0xbc400880901fe 0x2bc40440518002 0x16601780011002 0x13e1d484b7009d) (w 0xc344cc85691565 0x221c01d8277111e 0x1dc50384af13da 0x1a3c6608a128077)) (q (w 0x13c19d803b00b7 0x15141a08077140e 0x164405866d08c2 0xee000802f00a2) (w 0xcec1a0802500b5 0xec03b8a07009e 0x14402c880b0cda 0x401784610a8a))) (q (q (w 0x1ba40e180b6804b 0x12bc033403b8e06 0xea028c76f075a 0x383a01dc0eb01ca) (w 0x40508001004a 0x27b43ad82128003 0x180c55780fa804b 0x30f202cc4ed0002)) (q (w 0x319202dc4150bb6 0x1054012406781f2 0x3ac067845f173a 0x2abc706402586ca) (w 0x131404187a101a6 0x5bc05484ed0146 0x14d46d187ac80d3 0x5bc27680c90606))))))))) (q (q (q (q (q (q (q (w 0x1ee05e80a680df 0x33c0e282df18dd 0x34ec436883b12e2 0x20619c8165084a) (w 0x55405e80a7028d 0x1bc066813f010e 0x2043d08029155e 0x2a427686031092)) (q (w 0x2444e7402982de 0x150407a84a9076a 0x1a402486d10052 0x20ac073860302de) (w 0xbc01f80010012 0x20da014c085067e 0x1b449340198032 0x28c02482e102c2))) (q (q (w 0x61c424801f062e 0x26640fb8d1d037e 0x180c140805d042a 0x13b400fc07700ce) (w 0xa401786030032 0x2419f80910002 0x1cda00cc33f002e 0x14ec085856107ea)) (q (w 0x24642d0822d00aa 0xd044f483070b4a 0xcec07380910cda 0xa600c80010baa) (w 0x13140698aaf027d 0x5c427680a90146 0x1e3c014880b00bb 0x28400085d5186e)))) (q (q (q (w 0xa600c802f1002 0x158c20880230111 0x15f41ba8387073e 0x5c405e80270ba6) (w 0x2ec41b8878f0062 0x16841ee835b006e 0x15041da855b01c6 0x2440148805008e)) (q (w 0xbc400800101ce 0x19cc00940238032 0x61c11d86f30b6e 0x30f40fb8a0b083a) (w 0x1514140833b00b6 0x180c2b283bb0baa 0x8c03b8001012e 0x282c01280d88027))) (q (q (w 0x1dc0fb80530676 0x9633682810baa 0x4e00c80130141 0x5c410a80a300b1) (w 0x8c02380750f1e 0x43018013100a 0xa601780191002 0x85407d831707c5)) (q (w 0x14c6358a070676 0x1dc014880b155e 0x1e3c0b884ed0142 0x2014011804700ea) (w 0x200400086030026 0x647078019005e 0xbac0e780a68003 0x384077812101ee))))) (q (q (q (q (w 0x401a80ed01e2 0x282c5ad84708027 0x29b41a0833b0c1e 0x414080350a8a) (w 0xeb200cc5d50026 0x296c71982170076 0x20d4542802380ee 0x4c00080350a8a)) (q (w 0xbe0c38ac68053 0x2a1400985450045 0x2994017807c8047 0x49407080e50146) (w 0xa4017c07714b6 0x118404a82dd0122 0x401a801315da 0xc619d80aa8053))) (q (q (w 0x1f4532818714e9 0x2adc07080e50146 0xa4423807714b6 0x25416e809115da) (w 0x401a80130066 0x2bb4017402988c2 0x25404880490116 0xb7401a80130066)) (q (w 0xa623080290002 0xcc00ac16f0029 0xa601480130002 0x6dc0f882390061) (w 0x6f44cc402f9606 0x40400940318e56 0xdc1a48aa8806f 0x1c4c37f809f0e2e)))) (q (q (q (w 0x19b42a2812b15da 0xd41a0833b09a2 0xda023c0130002 0x27c02382811552) (w 0x2bb438987170dfe 0x1514268833b0682 0x11e0098001006a 0x1cac01d839913b1)) (q (w 0xb42708b6f1502 0x174459b872707da 0xb742a284b308ce 0x11c26884610116) (w 0x401a80130066 0xb400a803e805b 0x11c00980010066 0xc6c01840158052))) (q (q (w 0x134400a828114da 0x4c01980470116 0xa400082dd006a 0x6c0118426802b) (w 0xcc41180351cba 0x6e00a80450002 0x1bfc04f8ac7006d 0x134419d87130e2e)) (q (w 0x1141a08aed0036 0xcc41180350a8a 0x2140098001002a 0x11401280188037) (w 0x5400080331046 0x604280130036 0x1e40ac81310095 0x4e0b681110132)))))) (q (q (q (q (q (w 0x7341a0832b0459 0x5633684670676 0x12a00cc4b10f35 0x20144738061025a) (w 0x543c784bf1016 0x2a449b8ac1042e 0xcfc54288031012 0x1d74000800702d2)) (q (w 0x180c19f804c802b 0x2546ec4015802a 0x1c00dc0ed0cce 0x4fa011c001002a) (w 0x2c0a012c0b9014a 0x25413b818b0492 0x35c07e83728053 0x5b400784c7011e))) (q (q (w 0x264c20787950136 0x23405188e70156 0x401a8095106a 0x32c546845c805b) (w 0x29ac4938121088a 0xc60fa81f100ca 0xc41a48a030551 0x22ec6288031836e)) (q (w 0x1c5c389802d0cda 0x25419d81130052 0xd41a08aed105a 0x54011801b0002) (w 0x8e05a8e5c802b 0x29401281a90265 0x1c076802301da 0x208440f833f0ffe)))) (q (q (q (w 0x560428001002a 0x17a011c001134d 0x54000850519c2 0x20fc000883d1042) (w 0x118401140258002 0x6c4014023804a 0x96000833f1042 0xfe4503804f00a1)) (q (w 0xd0401284d100ee 0x200c33680350676 0x2140008023067e 0xf4009813e8047) (w 0x2b3c0ea85428027 0x4fc226810d1a7a 0x199c07680f3015a 0x96000808d012a))) (q (q (w 0x37a014c01b1015 0x2540128b03039e 0x5403f8028804b 0x394059402d867e) (w 0x1b14576807714b6 0x1fc000880b006a 0xb619f8015005a 0x24dc5f180210e35)) (q (w 0x445d866d039a 0xd0401086f28067 0x8c00d80328043 0x2c0a01bc33f005a) (w 0x2bb438b87130062 0x25401a833b0682 0x73401b88bb0066 0xb4336833f0046))))) (q (q (q (q (w 0x22cc0b78004805b 0x1b3c26280a30162 0xb44148015000b 0x25407680108063) (w 0x5245f184ac8067 0x73419d80331046 0x8c01880710cda 0xb6016833f0ffe)) (q (w 0xc6016833f1011 0xb44288827004a 0xd8c57680b2805b 0xd452d8125018a) (w 0xb403b803105ba 0x22ec010402d8046 0x73419d8be306c6 0x86011802d0cda))) (q (q (w 0x4e05484ed0025 0x1e3a010c0850041 0x202c49b8be900ba 0x40108015067e) (w 0x200c4838226802b 0x433680210c06 0x15200ac015067e 0x14f46e38e430676)) (q (w 0xa2011c0210baa 0x29b2012c2dd004a 0x941408341005e 0x5401a80950042) (w 0xa600d8014804b 0x68c57680d91535 0x10c18d83410042 0x84014828106a2)))) (q (q (q (w 0x560128015006a 0x8600a833f0ffd 0x208401180111045 0x3b404a82dd002a) (w 0x5443280010042 0xa008c0850002 0x15a001c0110002 0x560b480191502)) (q (w 0xfc03f806910a5 0x21545188d55002a 0x14f400b8009101a 0x5e00080110006) (w 0x12cc1a18adf023d 0x66001801702d2 0x4c4fb81650f41 0x2f8c0068d55075a))) (q (q (w 0x24022835f06c6 0x28400c803f1716 0x4400b80030a7a 0x6c4154003810a) (w 0xc004800d810a 0x9745dd40038022 0x1e840398d3b046e 0x2a409f804100c2)) (q (w 0x20ac00188491462 0x4e00080111082 0x54423e816f090d 0x3c2638093029e) (w 0x239c05186630056 0x8c4082400f81a2 0x5b404380bb041a 0x1e8419e83390622))))))) (q (q (q (q (w 0x3c07b886d05c6 0x34403e829f0ca6 0x4c00580e90146 0x20ac0018849011a) (w 0x3e00080111082 0x560b48b7f0029 0x1e84043807b01a5 0x8dc3e5806300e6)) (q (w 0x440b7884107d2 0x81c01340178002 0x73404380bb0b46 0x21b431487a1159a) (w 0x36c37f8a59017e 0xfc0b780170e76 0x745188be3002a 0x215445d80130016))) (q (q (w 0x444208003001e 0x214008880d0002 0x24008800d0012 0x4003803e8007) (w 0x1e04280110006 0x2e1b1823717b5 0x1cec0b2806b0181 0x1442a8be30016)) (q (w 0x2a9414e85050c06 0xd8c03b823700ce 0x400180111082 0x7c0468048800b) (w 0x13b400288530072 0x21402280a1042a 0xc0088841000e 0x39420440058002)))) (q (w 0x1dc52d8bbb024a 0x1416e803515da 0x440018841010a 0x90002) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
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
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  intro h12 h14 h15 h28 h31 h32 h33 h36 h42 h44 h52 h53 h58 h59 h60 h64 h76 h78 h79 h96 h100 h106 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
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
  have u95 := (R u31 Z1553 31)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749052 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4056,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1023,(R u101 Z1987 101),Z2856⟩,⟨(R (R Z193 u76 76) u100 100),(R u32 Z1200 32),Z2221,(R u121 Z3144 121)⟩,⟨(R u12 Z522 12),(R u31 (R u21 Z1449 21) 31),(R u79 Z2428 79),Z3495⟩,⟨(R u85 (R u65 Z868 65) 85),Z1782,Z2643,Z3868⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4125,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R u21 (R Z1059 u5 5) 21) u53 53),(R u36 Z2028 36),Z2908⟩,⟨(R u79 Z344 79),(R u57 Z1239 57),(R u101 Z2317 101),Z3197⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u32 Z1513 32),Z2474,Z3561⟩,⟨Z921,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2753,Z3917⟩⟩,⟨⟨⟨Z88,Z4147,Z88,Z88⟩,(R u85 Z1103 85),(R u57 (R u42 Z2067 42) 57),(R u121 Z2935 121)⟩,⟨Z405,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2369,(R Z3260 u95 95)⟩,⟨(R u78 Z706 78),(R u32 (R u31 Z1562 31) 32),(R u121 Z2516 121),Z3670⟩,⟨Z945,(R u101 (R Z1904 u69 69) 101),Z2794,Z4004⟩⟩,⟨⟨Z139,(R u85 Z1156 85),Z2170,(R u121 Z3038 121)⟩,⟨Z459,(R u31 Z1358 31),(R Z2408 u15 15),Z3322⟩,⟨(R (R u79 Z776 79) u95 95),(R u36 Z1725 36),Z2592,Z3769⟩,⟨Z983,(R u101 Z1939 101),Z2823,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4061,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1029,(R u101 Z1997 101),Z2869⟩,⟨Z285,Z1214,Z2276,Z3167⟩,⟨(R u79 Z550 79),(R u31 (R u21 Z1462 21) 31),Z2439,Z3501⟩,⟨Z894,Z1809,Z2674,Z3899⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4131,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1065 85),Z2035,(R u57 Z2923 57)⟩,⟨Z371,(R u57 Z1251 57),Z2329,Z3207⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u78 Z1532 78),Z2479,Z3608⟩,⟨Z925,(R u37 Z1875 37),Z2767,Z3984⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4153,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1109 85),(R u57 Z2080 57),(R u121 Z2939 121)⟩,⟨(R u1 Z415 1),Z1325,(R Z2376 u106 106),Z3292⟩,⟨(R u78 Z719 78),(R u32 (R u31 Z1608 31) 32),Z2548,Z3696⟩,⟨Z957,(R u37 Z1908 37),Z2798,Z4010⟩⟩,⟨⟨(R u36 Z151 36),(R u85 Z1168 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3050 u124 124)⟩,⟨(R u12 Z473 12),Z1387,Z2413,Z3327⟩,⟨(R u32 (R u12 Z796 12) 32),(R u42 Z1729 42),Z2613,Z3813⟩,⟨Z990,Z1958,(R Z2830 u53 53),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4086,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1035,Z2011,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u78 Z290 78),Z1221,(R u37 Z2285 37),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z556 79),(R u85 Z1490 85),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3519⟩,⟨Z899,(R Z1813 u100 100),(R (R Z2694 u100 100) u124 124),Z3905⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4136,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1076,Z2051,(R u57 Z2927 57)⟩,⟨(R Z379 u136 136),(R u121 Z1271 121),(R u42 Z2340 42),Z3211⟩,⟨(R u79 (R u78 Z648 78) 79),Z1544,Z2483,Z3645⟩,⟨Z929,(R u101 Z1890 101),(R Z2774 u53 53),Z3992⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4163,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1129,(R Z2112 u106 106),(R u121 Z2943 121)⟩,⟨(R u65 Z434 65),Z1335,Z2387,(R (R Z3312 u96 96) u124 124)⟩,⟨(R u78 Z723 78),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3747⟩,⟨Z969,(R u37 Z1915 37),Z2804,Z4016⟩⟩,⟨⟨(R u12 Z158 12),(R u32 Z1187 32),Z2204,(R u57 Z3112 57)⟩,⟨(R u78 Z491 78),Z1391,(R u79 Z2417 79),Z3427⟩,⟨(R u79 Z812 79),(R (R Z1760 u100 100) u106 106),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3818⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1969 37),Z2839,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4096,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1041,Z2019,Z2903⟩,⟨(R u79 Z331 79),(R Z1230 u96 96),(R u101 Z2304 101),Z3186⟩,⟨(R u12 Z566 12),(R u32 Z1501 32),Z2467,Z3525⟩,⟨Z904,(R u36 Z1822 36),(R u101 (R u85 Z2736 85) 101),Z3911⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4141,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1081 21),(R Z2058 u100 100),(R u121 Z2931 121)⟩,⟨Z401,Z1288,(R Z2353 u14 14),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z702 78),(R u32 (R u31 Z1554 31) 32),Z2487,Z3663⟩,⟨Z941,(R u101 Z1895 101),Z2790,Z4000⟩⟩,⟨⟨(R u65 Z127 65),(R u31 (R u21 Z1140 21) 31),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R u121 Z2979 121)⟩,⟨(R u65 Z446 65),Z1339,Z2399,Z3317⟩,⟨(R u79 Z772 79),(R u101 (R u65 Z1704 65) 101),Z2588,Z3755⟩,⟨Z979,(R u101 Z1935 101),Z2813,Z4024⟩⟩,⟨⟨Z173,Z1195,Z2217,(R u121 Z3132 121)⟩,⟨(R u12 Z515 12),(R (R (R Z1443 u76 76) u96 96) u124 124),(R u79 Z2424 79),Z3449⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1771 36),Z2632,Z3824⟩,⟨Z1016,(R u37 Z1974 37),Z2850,Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4057,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1024,(R u101 Z1988 101),Z2859⟩,⟨Z247,Z1201,Z2222,(R u121 Z3150 121)⟩,⟨Z528,(R u21 Z1456 21),Z2429,Z3496⟩,⟨(R u85 (R u65 Z873 65) 85),Z1785,Z2644,Z3870⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4126,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1060 85),(R u36 Z2029 36),Z2909⟩,⟨(R u79 Z346 79),(R u57 Z1242 57),(R u101 Z2320 101),Z3199⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u32 Z1515 32),Z2475,Z3598⟩,⟨Z922,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2764,Z3981⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4149,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1106 85),(R u57 (R u42 Z2070 42) 57),(R u121 Z2936 121)⟩,⟨Z406,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u78 Z2370 78),(R Z3261 u95 95)⟩,⟨(R u78 Z707 78),(R u31 Z1566 31),Z2537,Z3689⟩,⟨Z946,Z1905,Z2795,Z4006⟩⟩,⟨⟨Z141,(R u85 Z1158 85),Z2188,(R u121 Z3039 121)⟩,⟨(R u12 Z462 12),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2409,Z3323⟩,⟨Z777,(R u42 (R u36 Z1726 36) 42),Z2593,Z3773⟩,⟨Z985,(R u101 Z1940 101),Z2824,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4063,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1030,(R u101 Z1998 101),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z286,Z1215,(R u37 Z2278 37),Z3168⟩,⟨(R u79 Z551 79),(R u21 Z1464 21),Z2444,Z3505⟩,⟨Z896,Z1810,Z2677,Z3900⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4132,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1068 85),Z2045,(R u57 Z2924 57)⟩,⟨Z372,Z1256,(R u42 Z2330 42),Z3208⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1533,Z2480,Z3610⟩,⟨Z926,(R u37 Z1879 37),Z2768,Z3985⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4155,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1111 85),(R u121 Z2102 121),(R u121 Z2940 121)⟩,⟨(R u1 Z420 1),Z1327,Z2382,Z3293⟩,⟨(R u78 Z720 78),(R u32 (R u31 Z1609 31) 32),Z2551,Z3742⟩,⟨Z959,(R u37 Z1910 37),Z2799,Z4013⟩⟩,⟨⟨(R u12 Z152 12),(R u85 Z1171 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3105⟩,⟨(R u42 (R u12 Z474 12) 42),(R Z1388 u95 95),Z2414,Z3328⟩,⟨(R u32 Z797 32),(R u42 Z1730 42),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3814⟩,⟨Z992,(R u37 Z1959 37),(R Z2832 u53 53),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4088,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1037,(R u36 Z2016 36),Z2887⟩,⟨(R u78 Z291 78),Z1224,(R u37 Z2287 37),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z557 79),(R u85 Z1493 85),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3521⟩,⟨Z900,(R Z1814 u100 100),(R (R Z2697 u100 100) u124 124),Z3908⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4137,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1077 21),Z2052,(R u57 Z2928 57)⟩,⟨Z382,(R u121 Z1274 121),(R u42 Z2341 42),Z3225⟩,⟨(R u78 Z651 78),(R u78 Z1545 78),Z2484,Z3649⟩,⟨Z930,(R u101 Z1891 101),(R Z2776 u53 53),Z3997⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4164,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1130 21),(R u42 Z2124 42),(R u121 Z2944 121)⟩,⟨(R u65 Z437 65),Z1336,Z2388,(R (R Z3313 u96 96) u124 124)⟩,⟨(R u79 Z754 79),(R u101 (R u65 Z1692 65) 101),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3749⟩,⟨Z970,(R u101 Z1932 101),Z2806,Z4017⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1189,Z2205,(R u57 Z3117 57)⟩,⟨(R u78 Z502 78),(R Z1392 u95 95),(R u79 Z2418 79),Z3428⟩,⟨(R u78 Z818 78),(R (R Z1762 u100 100) u106 106),Z2626,Z3820⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1970 37),Z2840,Z4043⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4100,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1044 21),(R u36 Z2022 36),Z2904⟩,⟨(R u79 Z334 79),(R Z1233 u96 96),(R u101 Z2307 101),Z3188⟩,⟨(R u12 Z567 12),(R u32 Z1504 32),Z2469,Z3546⟩,⟨Z906,(R u36 Z1825 36),(R u101 (R u85 Z2742 85) 101),Z3913⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4143,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1083 21),(R Z2059 u100 100),(R u121 Z2932 121)⟩,⟨Z402,Z1305,Z2358,Z3239⟩,⟨(R u78 Z703 78),(R u32 (R u31 Z1557 31) 32),Z2488,Z3665⟩,⟨Z942,(R u101 Z1896 101),Z2791,Z4001⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1142 21),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),(R u121 Z2981 121)⟩,⟨(R u65 Z447 65),Z1340,Z2403,Z3318⟩,⟨(R (R u79 Z773 79) u95 95),Z1712,Z2589,Z3756⟩,⟨Z980,(R u101 Z1936 101),Z2814,Z4025⟩⟩,⟨⟨Z179,(R u32 Z1196 32),Z2218,(R u121 Z3137 121)⟩,⟨(R u12 Z516 12),(R (R (R Z1445 u76 76) u96 96) u124 124),Z2425,Z3488⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1773 36),Z2639,Z3825⟩,⟨Z1017,(R Z1983 u167 167),Z2851,Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4058,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1026,(R u101 Z1995 101),Z2862⟩,⟨(R (R Z272 u5 5) u14 14),(R u32 Z1202 32),(R (R (R (R Z2273 u76 76) u100 100) u106 106) u124 124),Z3155⟩,⟨Z532,(R u31 (R u21 Z1458 21) 31),Z2435,Z3498⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1791 u33 33),Z2645,Z3872⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4128,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1061 85),(R u36 Z2030 36),Z2910⟩,⟨(R Z349 u69 69),(R u57 Z1245 57),(R u101 Z2322 101),Z3205⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1518,Z2476,Z3601⟩,⟨Z923,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2765,Z3982⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4150,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1107 85),(R u57 (R u42 Z2074 42) 57),(R u121 Z2937 121)⟩,⟨(R u1 Z408 1),Z1317,(R u78 Z2371 78),(R Z3262 u95 95)⟩,⟨(R u78 Z717 78),(R u31 Z1571 31),Z2541,Z3690⟩,⟨Z954,(R u37 Z1906 37),Z2796,Z4008⟩⟩,⟨⟨(R u12 Z149 12),(R u85 Z1159 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3040 121)⟩,⟨(R u42 (R u12 Z463 12) 42),Z1375,Z2411,Z3325⟩,⟨(R u32 (R u12 Z794 12) 32),(R u42 (R u36 Z1727 36) 42),Z2594,Z3774⟩,⟨Z988,(R u101 Z1941 101),Z2825,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4064,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1032,(R u101 Z2000 101),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R u78 Z287 78),Z1218,(R u37 Z2281 37),Z3178⟩,⟨Z554,(R u85 Z1481 85),Z2450,Z3506⟩,⟨Z897,Z1811,Z2680,Z3901⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4133,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1073 85),Z2046,(R u57 Z2925 57)⟩,⟨Z373,(R u121 Z1265 121),Z2332,Z3209⟩,⟨(R u79 (R u78 Z645 78) 79),(R u78 Z1536 78),Z2481,Z3613⟩,⟨Z927,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2770,Z3986⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4159,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1112 85),(R u121 Z2106 121),(R u121 Z2941 121)⟩,⟨(R u1 Z421 1),Z1328,Z2383,Z3298⟩,⟨(R u78 Z721 78),(R u32 (R u31 Z1614 31) 32),Z2560,Z3745⟩,⟨Z962,(R u37 Z1911 37),Z2802,Z4014⟩⟩,⟨⟨(R u12 Z155 12),(R Z1180 u95 95),Z2200,(R u57 Z3106 57)⟩,⟨(R u42 (R u12 Z475 12) 42),(R Z1389 u95 95),(R u79 Z2415 79),Z3372⟩,⟨(R u79 (R u78 Z805 78) 79),(R u42 Z1732 42),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3816⟩,⟨Z995,(R u37 Z1960 37),Z2837,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4090,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1038,(R u36 Z2017 36),Z2888⟩,⟨(R u78 Z293 78),Z1227,(R u37 Z2290 37),(R (R Z3183 u58 58) u190 190)⟩,⟨Z558,(R Z1496 u95 95),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3522⟩,⟨Z901,(R Z1815 u100 100),(R (R Z2698 u100 100) u124 124),Z3909⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4139,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1078 21),Z2053,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z395,(R u121 Z1277 121),Z2343,(R u31 Z3226 31)⟩,⟨(R u78 Z654 78),(R u78 Z1546 78),Z2485,Z3651⟩,⟨Z932,(R u101 Z1892 101),(R Z2777 u53 53),Z3998⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4167,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u31 (R u21 Z1131 21) 31),(R u42 Z2126 42),(R u121 Z2945 121)⟩,⟨(R u65 Z441 65),Z1337,Z2390,(R (R Z3315 u96 96) u124 124)⟩,⟨(R u79 Z761 79),(R u101 (R u65 Z1698 65) 101),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3752⟩,⟨Z971,(R u101 Z1933 101),Z2811,Z4018⟩⟩,⟨⟨(R u36 Z160 36),(R u32 Z1191 32),Z2211,(R u57 Z3118 57)⟩,⟨(R (R Z509 u76 76) u106 106),(R Z1393 u95 95),Z2420,Z3445⟩,⟨Z830,Z1765,Z2627,Z3822⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1971 37),Z2841,Z4045⟩⟩⟩,⟨⟨⟨⟨Z35,Z4102,Z35,Z35⟩,(R u21 Z1046 21),(R u36 Z2023 36),Z2906⟩,⟨(R u79 Z335 79),(R Z1234 u96 96),(R u101 Z2313 101),Z3193⟩,⟨(R u12 Z570 12),Z1507,Z2472,Z3557⟩,⟨Z908,(R u36 Z1831 36),(R u101 (R u85 Z2745 85) 101),Z3914⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4144,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1084 21),(R Z2060 u100 100),(R u121 Z2933 121)⟩,⟨Z403,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u78 Z2359 78),Z3258⟩,⟨(R u78 Z704 78),(R u32 (R u31 Z1558 31) 32),(R u57 Z2490 57),Z3666⟩,⟨Z943,(R u101 Z1898 101),Z2792,Z4002⟩⟩,⟨⟨(R u65 Z129 65),(R u31 (R u21 Z1143 21) 31),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R u121 Z3036 121)⟩,⟨(R u65 Z450 65),Z1341,(R Z2404 u15 15),Z3319⟩,⟨(R (R u79 Z774 79) u95 95),(R u42 (R u36 Z1723 36) 42),Z2590,Z3757⟩,⟨Z981,(R u101 Z1937 101),Z2815,Z4026⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u32 Z1197 32),Z2219,(R u121 Z3138 121)⟩,⟨(R u12 Z520 12),(R (R (R Z1446 u76 76) u96 96) u124 124),(R u79 Z2426 79),Z3489⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1774 36),Z2641,Z3854⟩,⟨Z1020,(R u101 Z1985 101),Z2852,Z4052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4060,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z1028,(R u101 Z1996 101),Z2863⟩,⟨(R u78 Z284 78),Z1205,(R (R (R (R Z2275 u76 76) u100 100) u106 106) u124 124),Z3158⟩,⟨(R Z538 u15 15),(R u31 (R u21 Z1461 21) 31),Z2437,Z3500⟩,⟨Z883,Z1808,Z2646,Z3898⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4129,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1064 85),Z2031,Z2911⟩,⟨Z353,(R u57 Z1248 57),Z2325,Z3206⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R Z1525 u14 14),Z2478,Z3604⟩,⟨Z924,(R u37 Z1873 37),Z2766,Z3983⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4152,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1108 85),(R u57 Z2076 57),(R u121 Z2938 121)⟩,⟨(R u1 Z414 1),Z1322,(R u78 Z2375 78),(R Z3263 u95 95)⟩,⟨(R u78 Z718 78),(R u31 (R Z1579 u15 15) 31),Z2547,Z3694⟩,⟨Z956,(R u37 Z1907 37),Z2797,Z4009⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u85 Z1167 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3041 121)⟩,⟨(R u42 Z469 42),Z1377,(R u79 Z2412 79),Z3326⟩,⟨(R u12 Z795 12),(R u36 Z1728 36),Z2606,Z3810⟩,⟨Z989,Z1957,(R Z2829 u53 53),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4084,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1033,Z2009,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R u78 Z288 78),Z1220,(R u37 Z2284 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z555 79),(R u85 Z1482 85),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3517⟩,⟨Z898,(R Z1812 u100 100),Z2686,Z3902⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4134,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2047,(R u57 Z2926 57)⟩,⟨(R Z374 u136 136),(R u121 Z1268 121),(R u42 Z2335 42),Z3210⟩,⟨(R u79 (R u78 Z647 78) 79),(R u78 Z1543 78),Z2482,Z3644⟩,⟨Z928,(R u101 Z1889 101),Z2771,Z3990⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4161,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1128,(R u121 Z2109 121),(R u121 Z2942 121)⟩,⟨(R Z429 u137 137),Z1331,Z2385,Z3304⟩,⟨(R u78 Z722 78),(R u32 Z1620 32),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3746⟩,⟨Z967,(R u37 Z1913 37),Z2803,Z4015⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1182,Z2201,(R u57 Z3111 57)⟩,⟨(R u42 Z479 42),(R Z1390 u95 95),Z2416,Z3424⟩,⟨(R u79 (R u78 Z807 78) 79),Z1757,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3817⟩,⟨Z1001,(R u37 Z1961 37),Z2838,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4094,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1039,(R u36 Z2018 36),Z2896⟩,⟨(R Z296 u69 69),(R Z1229 u96 96),(R Z2299 u173 173),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R Z562 u76 76),Z1500,Z2466,Z3524⟩,⟨Z903,(R u36 Z1819 36),(R (R Z2699 u100 100) u124 124),Z3910⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4140,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1080 21),Z2057,(R u121 Z2930 121)⟩,⟨Z400,(R u121 Z1280 121),(R u42 Z2346 42),(R u31 Z3231 31)⟩,⟨(R u78 Z698 78),(R Z1548 u96 96),Z2486,Z3661⟩,⟨Z936,(R u101 Z1894 101),(R Z2778 u53 53),Z3999⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1133 21),(R u42 Z2135 42),(R u121 Z2977 121)⟩,⟨(R u65 Z443 65),Z1338,Z2394,(R (R Z3316 u96 96) u124 124)⟩,⟨(R (R u79 Z771 79) u95 95),(R u101 (R u65 Z1703 65) 101),Z2574,Z3754⟩,⟨Z972,(R u101 Z1934 101),Z2812,Z4021⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u32 Z1193 32),Z2214,(R Z3129 u53 53)⟩,⟨Z512,Z1422,(R u79 Z2421 79),Z3446⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1770 36),Z2630,Z3823⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1972 37),Z2849,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4124,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1050 21),Z2025,Z2907⟩,⟨(R u79 Z343 79),Z1235,(R u101 Z2316 101),Z3195⟩,⟨(R u12 Z576 12),(R u32 Z1511 32),Z2473,Z3560⟩,⟨Z920,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R u101 (R u85 Z2746 85) 101),Z3916⟩⟩,⟨⟨⟨Z87,Z4146,Z87,Z87⟩,(R u21 Z1085 21),Z2064,(R u121 Z2934 121)⟩,⟨Z404,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u78 Z2365 78),(R Z3259 u95 95)⟩,⟨(R u78 Z705 78),(R u32 (R u31 Z1560 31) 32),(R (R Z2511 u33 33) u53 53),Z3668⟩,⟨Z944,(R u101 Z1901 101),Z2793,Z4003⟩⟩,⟨⟨(R u65 Z130 65),(R u31 (R u21 Z1144 21) 31),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),(R u121 Z3037 121)⟩,⟨Z455,(R u31 Z1353 31),(R Z2406 u15 15),Z3321⟩,⟨(R (R u79 Z775 79) u95 95),(R u36 Z1724 36),Z2591,Z3765⟩,⟨Z982,(R u101 Z1938 101),Z2816,Z4027⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R u32 Z1199 32),Z2220,(R u121 Z3143 121)⟩,⟨(R u12 Z521 12),Z1447,(R u79 Z2427 79),Z3491⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1775 36),Z2642,Z3866⟩,⟨Z1022,(R u101 Z1986 101),Z2855,Z4055⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
