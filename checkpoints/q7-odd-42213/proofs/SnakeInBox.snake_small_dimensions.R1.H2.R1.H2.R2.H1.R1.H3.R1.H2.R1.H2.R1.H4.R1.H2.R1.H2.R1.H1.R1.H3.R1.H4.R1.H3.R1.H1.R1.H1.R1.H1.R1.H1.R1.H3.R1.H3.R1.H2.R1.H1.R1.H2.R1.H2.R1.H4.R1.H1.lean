import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2732981 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15435915366) (lf 57349) (lf 57349)) (lf 15906218149) (lf 120960776290500) (lf 16846119099)) (node (lf 112710479126669) (lf 105015777091751) (lf 123709890863261) (lf 3227927)) (node (lf 121508719763613) (lf 17114325179) (lf 130307766132901) (lf 3162479)) (node (lf 100617059377319) (lf 5436448837) (lf 16040911023) (lf 17046986878))) (node (node (lf 303109) (lf 12819226791) (lf 122610110881943) (lf 1153060609606910172)) (node (lf 360314359609655304) (lf 136351858475176) (lf 12913288357382577635406) (lf 3195179)) (node (lf 999903581619568790) (lf 6778626117) (lf 128108608413863) (lf 117657408552976)) (node (lf 22542605918217) (lf 5436465223) (lf 17248919785) (lf 123157382692916))) (node (node (lf 4765048839) (lf 11879702673) (lf 8255152219) (lf 1153061709118554334)) (node (lf 237573) (lf 1548349) (lf 17114587343) (lf 3178821)) (node (lf 1859747) (lf 12027736550504854511622) (lf 136904835899561) (lf 123155772080156)) (node (lf 6789194545579406164104) (lf 16040845519) (lf 1007667) (lf 16912924796))) (node (node (lf 73733) (lf 6863008549520194945170) (lf 68725987057693) (lf 3162371)) (node (lf 188425) (lf 103916399665309) (lf 1859683) (lf 3293521)) (node (lf 125906229469349) (lf 5369266184) (lf 13429788191944845393964) (lf 14362001443)) (node (lf 1925307) (lf 14027432081) (lf 136904835801273) (lf 136353804124246)))) (node (node (node (node (lf 1204357) (lf 139653412798566) (lf 1204357) (lf 1204357)) (lf 8707709976289488437388) (lf 14765719748) (lf 68727732019261)) (node (lf 918828891648401540) (lf 105015642742935) (lf 16980353181) (lf 3244315)) (node (lf 990895282853224588) (lf 17114325167) (lf 1062977070778040484) (lf 3309935)) (node (lf 127005875314855) (lf 7315497029) (lf 140203773452495) (lf 117659019165736))) (node (node (lf 11074084997) (lf 16040452239) (lf 999917878962176150) (lf 1153060608667254972)) (node (lf 7674638256168252850316) (lf 8254890043) (lf 123710025162959) (lf 3326251)) (node (lf 10805813393) (lf 15369609413) (lf 1071984270166999206) (lf 9664552976)) (node (lf 26391030841352) (lf 6375989319) (lf 15906513073) (lf 15772057652))) (node (node (lf 11208351879) (lf 11879653521) (lf 14967087323) (lf 1148555359906676926)) (node (lf 1237015) (lf 68723570860085) (lf 53332622934096) (lf 3211591)) (node (lf 55528357437477) (lf 127008023044231) (lf 893035) (lf 15771861020)) (node (lf 8560118009301034123400) (lf 6510223439) (lf 67076786634802) (lf 15302418532))) (node (node (lf 2751602697) (lf 32988906012708) (lf 12839492372788972978204) (lf 3252619)) (node (lf 12550643867) (lf 139100905971885) (lf 8634112179769926238370) (lf 3277149)) (node (lf 125905692565637) (lf 876635) (lf 16980484301) (lf 15301640227)) (node (lf 4094042157) (lf 6107619411) (lf 136904768684216) (lf 126458870415456)))) (node (node (node (node (lf 1335431) (lf 16913358972) (lf 1335431) (lf 1335431)) (lf 7449485359) (lf 47834326425623) (lf 68727664902204)) (node (lf 96216999387271) (lf 855785096552431766) (lf 53332690034775) (lf 3309861)) (node (lf 10805764239) (lf 4161241136) (lf 1892455) (lf 3219847)) (node (lf 127005338427527) (lf 14832771277) (lf 9372022478413690945710) (lf 11275165736))) (node (node (lf 13221798021) (lf 3288719377) (lf 15101272279) (lf 69827176546398)) (node (lf 188435) (lf 12685107379) (lf 15101321423) (lf 3195187)) (node (lf 1335331) (lf 1630279) (lf 15638257893) (lf 139647641436176)) (node (lf 101716705222823) (lf 7449731087) (lf 1153052362330144976) (lf 1597622))) (node (node (lf 13356032135) (lf 3557187603) (lf 16846119067) (lf 17249067257)) (node (lf 12282159251) (lf 8389107765) (lf 141302345490641) (lf 3162443)) (node (lf 55528894341157) (lf 5436399685) (lf 1941739) (lf 11274616867)) (node (lf 483375) (lf 53331750395921) (lf 1859795) (lf 16644595832))) (node (node (lf 92368171745412) (lf 103916265447589) (lf 123709890977949) (lf 3326211)) (node (lf 14698373275) (lf 1135011022429913260) (lf 55531981545509) (lf 3318163)) (node (lf 8412490009117514285188) (lf 1794253) (lf 9298226494919463764140) (lf 876579)) (node (lf 7315234853) (lf 1794259) (lf 8389615675) (lf 138553498501216)))) (node (node (node (node (lf 873787397950718084) (lf 139654620758136) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449600047) (lf 47834259308566) (lf 141304224768221)) (node (lf 13892706439) (lf 136901614297257) (lf 69825498701903) (lf 3227943)) (node (lf 14966513807) (lf 1630403) (lf 56631426072614) (lf 92368640737296)) (node (lf 8486285992611741450374) (lf 13758931085) (lf 16040960177) (lf 139649252048936))) (node (node (lf 2617319431) (lf 3288670225) (lf 136354476007638) (lf 141304358985967)) (node (lf 14161240211) (lf 16845889723) (lf 17114587355) (lf 3211583)) (node (lf 811043) (lf 5839052807) (lf 15638257833) (lf 98966515908636)) (node (lf 101716168319113) (lf 16040730831) (lf 1153052362061512880) (lf 15436529766))) (node (node (lf 2751537159) (lf 12148170899) (lf 53332555816989) (lf 141304224751841)) (node (lf 14429642887) (lf 68723570810925) (lf 9445746397716005191840) (lf 3293515)) (node (lf 99517413531813) (lf 5369282628) (lf 1941613) (lf 1490979)) (node (lf 1925293) (lf 123709085573265) (lf 2039929) (lf 125358687682646))) (node (node (lf 86321394720901) (lf 103366241173668) (lf 15101305037) (lf 3277077)) (node (lf 6241624093) (lf 8523341871) (lf 55531914428452) (lf 3178861)) (node (lf 56628003282983) (lf 1925327) (lf 13503516619794991923246) (lf 16644333688)) (node (lf 11879686285) (lf 14698569875) (lf 16980599003) (lf 15772450916))))) (node (node (node (node (node (lf 155653) (lf 15772467302) (lf 155653) (lf 155653)) (lf 12684992653) (lf 14765719762) (lf 9372081034554964132026)) (node (lf 95118293049477) (lf 105015777091735) (lf 139103322218653) (lf 3277079)) (node (lf 990879889489084556) (lf 12819292335) (lf 128108474179749) (lf 3211631)) (node (lf 96218610196615) (lf 6241787981) (lf 17114718415) (lf 98967321215016))) (node (node (lf 565253) (lf 11745419407) (lf 119311441649815) (lf 1153060609606910140)) (node (lf 6493974569610265067656) (lf 136351858458792) (lf 123710025195735) (lf 3244331)) (node (lf 999903581619568782) (lf 5167947781) (lf 127008828350631) (lf 123154966773776)) (node (lf 26940786647049) (lf 6376005711) (lf 15906709713) (lf 125356405981236))) (node (node (lf 10134560903) (lf 97318390276241) (lf 6376087635) (lf 1153061709118554302)) (node (lf 434205) (lf 4094124085) (lf 9371954918371161194702) (lf 3227973)) (node (lf 1351717) (lf 127008023109831) (lf 16712016041) (lf 125354795368476)) (node (lf 8560118009301034123428) (lf 14966972559) (lf 811091) (lf 17047142526))) (node (node (lf 2751537157) (lf 1482805) (lf 68725718491165) (lf 3187075)) (node (lf 180232) (lf 139100906021045) (lf 6913040483) (lf 3227987)) (node (lf 125905424130181) (lf 647245) (lf 16980484325) (lf 14362632278)) (node (lf 1053944579064430754) (lf 15101206673) (lf 140754200363224) (lf 138552827412566)))) (node (node (node (node (lf 1335429) (lf 16643981419) (lf 1335429) (lf 1335429)) (lf 1433647) (lf 1761367) (lf 68727731888189)) (node (lf 918828892453707908) (lf 855785096552530086) (lf 139103053652125) (lf 3178789)) (node (lf 10805797015) (lf 4228358193) (lf 1044961022799544484) (lf 3342703)) (node (lf 127004935774343) (lf 7315628109) (lf 140203773452463) (lf 123156577386536))) (node (node (lf 13221568645) (lf 8781505959783715618958) (lf 972895731106496662) (lf 2089087)) (node (lf 7674638256168252850312) (lf 4228341811) (lf 140202833862871) (lf 3178801)) (node (lf 15100813469) (lf 13758931077) (lf 1044962122311188646) (lf 15771762704)) (node (lf 26391030824968) (lf 7449731143) (lf 17248886993) (lf 136351522422836))) (node (node (lf 13355835527) (lf 797232803100295312) (lf 16846135515) (lf 141304359002361)) (node (lf 5838659603) (lf 68723570860061) (lf 6510329948) (lf 3227975)) (node (lf 29139809902597) (lf 1035945575865442498) (lf 909419) (lf 136349911810076)) (node (lf 8560118009301034107016) (lf 5436465169) (lf 2056419) (lf 15436636262))) (node (node (lf 335881) (lf 103916265447603) (lf 12839492374438441746460) (lf 3260675)) (node (lf 14698127515) (lf 139100905971869) (lf 1876069) (lf 3293533)) (node (lf 125906229436549) (lf 1486246157188972620) (lf 16980484269) (lf 15302156388)) (node (lf 3288702989) (lf 5839151123) (lf 2056315) (lf 15033262176)))) (node (node (node (node (lf 1597575) (lf 17046683755) (lf 1597575) (lf 1597575)) (lf 4228243495) (lf 52232641372183) (lf 68727664771132)) (node (lf 11745239183) (lf 855784546461073558) (lf 69825498701915) (lf 3326245)) (node (lf 12819112087) (lf 507952) (lf 61029808136231) (lf 85771570872336)) (node (lf 127005875298439) (lf 15906513101) (lf 16040960233) (lf 15771959336))) (node (node (lf 882795696314450053) (lf 3288703017) (lf 16711885015) (lf 69827176546366)) (node (lf 417811) (lf 12685107355) (lf 17114603743) (lf 3227955)) (node (lf 303139) (lf 5839118407) (lf 136904835916005) (lf 10469269532)) (node (lf 128104984289447) (lf 4058707078566841466894) (lf 1153052362330144944) (lf 14362787926))) (node (node (lf 7305658333200028598407) (lf 11289668610479358230546) (lf 9224371956933029675162) (lf 141304358969569)) (node (lf 14429642899) (lf 4094009373) (lf 141302345441489) (lf 3195211)) (node (lf 88253503491431971867082756) (lf 4765294601) (lf 1958123) (lf 11275624488)) (node (lf 10994736881380318609442) (lf 6510223377) (lf 1859763) (lf 16913031292))) (node (node (lf 92368641532038) (lf 846777897163571364) (lf 16980353243) (lf 3350935)) (node (lf 981886983818403986) (lf 1135011022429847708) (lf 59930162274341) (lf 3342687)) (node (lf 8412526037914533249156) (lf 1925325) (lf 1957999) (lf 1925155)) (node (lf 7315365933) (lf 1728659) (lf 8523833435) (lf 139653010145376)))) (node (node (node (node (lf 1089541) (lf 139654889193596) (lf 1089541) (lf 1089541)) (lf 11879702695) (lf 51682885550102) (lf 141304224768189)) (node (lf 13892968591) (lf 136901614280873) (lf 69825364451415) (lf 3309863)) (node (lf 14966841495) (lf 1728707) (lf 60480052314150) (lf 98965710602256)) (node (lf 8486322024707295297670) (lf 15906611405) (lf 17248936169) (lf 12215287860))) (node (node (lf 4764803079) (lf 11215841098488869093392) (lf 1794139) (lf 141304358985919)) (node (lf 945853788618670227) (lf 12550824091) (lf 140202699579599) (lf 3277119)) (node (lf 1351843) (lf 6912794631) (lf 136904835915945) (lf 12215091228)) (node (lf 128105521160357) (lf 14966972615) (lf 1153051262549885104) (lf 1491051))) (node (node (lf 73735) (lf 12550856883) (lf 68725718605853) (lf 17249050849)) (node (lf 14429905047) (lf 68723570810909) (lf 9445746397716005126304) (lf 3342667)) (node (lf 95119098552453) (lf 43985163288584) (lf 68726792429645) (lf 1491107)) (node (lf 1532079) (lf 14027448465) (lf 141303956185305) (lf 126458199326806))) (node (node (lf 95117487743109) (lf 103366442524836) (lf 16980386013) (lf 3293461)) (node (lf 103914386186381) (lf 1432213954964701230) (lf 486444291670442020) (lf 3195245)) (node (lf 56627600613383) (lf 1794243) (lf 13503584176538449985582) (lf 16912449571)) (node (lf 15906250925) (lf 14832836819) (lf 16980598971) (lf 136354743648356))))) (node (node (node (node (node (lf 1161947396767268868) (lf 136354877866086) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 15906349229) (lf 14497235140) (lf 2072701)) (node (lf 112710479093893) (lf 101717107859607) (lf 16980353229) (lf 3293463)) (node (lf 990895282853224602) (lf 140200551833775) (lf 130307497435301) (lf 3244399)) (node (lf 127005338443943) (lf 7315529805) (lf 17114718383) (lf 12215189544))) (node (node (lf 4630814725) (lf 16040452263) (lf 122609976533143) (lf 1153060609606779068)) (node (lf 7674566190327676371080) (lf 1531963) (lf 140202833862875) (lf 3260715)) (node (lf 999903581619536014) (lf 6778560517) (lf 131407143297191) (lf 125353990062096)) (node (lf 26391030841380) (lf 7449747535) (lf 15906709681) (lf 126455917625396))) (node (node (lf 11208302727) (lf 11879686313) (lf 8255168603) (lf 1153061709118423230)) (node (lf 434181) (lf 4094124061) (lf 1843297) (lf 3293509)) (node (lf 29140078370853) (lf 118211393151111) (lf 1117020816129425576) (lf 126454307012636)) (node (lf 8560081976655523119240) (lf 8781650092566125265038) (lf 811059) (lf 14362894422))) (node (node (lf 2751602697) (lf 3557187621) (lf 12839366271999406604316) (lf 3195139)) (node (lf 1270046982634954770) (lf 139100906021021) (lf 13060772241828668530722) (lf 3178845)) (node (lf 99517413499013) (lf 745549) (lf 15906676941) (lf 15033172003)) (node (lf 1417261) (lf 1008921229322190992) (lf 140754200363192) (lf 139652339056726)))) (node (node (node (node (lf 1597573) (lf 16644923512) (lf 1597573) (lf 1597573)) (lf 3288719399) (lf 52232641470535) (lf 68726792364093)) (node (lf 1216014783430647814) (lf 855785096552530070) (lf 9298167940976811278492) (lf 3195173)) (node (lf 12819112091) (lf 4161241136) (lf 1062975421309026468) (lf 3252619)) (node (lf 100617059360903) (lf 3984911095072614285324) (lf 131407143362735) (lf 125355600674856))) (node (node (lf 11074117765) (lf 1450033) (lf 999917878962077846) (lf 69827243663423)) (node (lf 7674638256168252833928) (lf 8254906427) (lf 15101321431) (lf 3211569)) (node (lf 15100813457) (lf 15369543813) (lf 1071984270166769830) (lf 136349106503696)) (node (lf 97318121824421) (lf 5302181903) (lf 17248886961) (lf 138550545711156))) (node (node (lf 11208417415) (lf 1466419) (lf 16846151899) (lf 17249067261)) (node (lf 5838659591) (lf 4094074925) (lf 6510329936) (lf 3293511)) (node (lf 55528894308389) (lf 963883583311200390) (lf 876643) (lf 138548935098396)) (node (lf 385069) (lf 53331750412305) (lf 2056403) (lf 1597547))) (node (node (lf 92918464454791) (lf 101716973740197) (lf 15101305051) (lf 3293443)) (node (lf 12550627475) (lf 139100905906333) (lf 59930162520133) (lf 3342685)) (node (lf 6641602578041397330052) (lf 1695949) (lf 15906480301) (lf 15435874339)) (node (lf 7315267629) (lf 1522266157846519826) (lf 8523849851) (lf 15772418144)))) (node (node (node (node (lf 1335443) (lf 17047576702) (lf 1335443) (lf 1335443)) (lf 7449468967) (lf 51682885648454) (lf 563017030879117372)) (node (lf 13892722831) (lf 101717107974313) (lf 53332690001999) (lf 3162407)) (node (lf 14966595735) (lf 491568) (lf 60480052543558) (lf 9663963152)) (node (lf 6715398561535624495238) (lf 14832738501) (lf 17248936173) (lf 136350717116456))) (node (node (lf 1105927) (lf 26941055115281) (lf 136904298930391) (lf 69827176415294)) (node (lf 12013723795) (lf 16845873339) (lf 140202699612375) (lf 3309875)) (node (lf 319523) (lf 6912860231) (lf 128108608659625) (lf 10940022812)) (node (lf 128104447402121) (lf 14027448519) (lf 1071986469257216176) (lf 15033876576))) (node (node (lf 1122313) (lf 12282405043) (lf 1810525) (lf 17249067233)) (node (lf 118209782145171) (lf 8389107757) (lf 9445746397716005191888) (lf 3244363)) (node (lf 88255274378863047984037892) (lf 5436399625) (lf 1925347) (lf 12080021539)) (node (lf 1433773) (lf 12396644407632502292496) (lf 1728691) (lf 17047249022))) (node (node (lf 92368641532036) (lf 103366442524850) (lf 14832853149) (lf 3293455)) (node (lf 1286173) (lf 1564735) (lf 59380406698052) (lf 3195235)) (node (lf 8412526040113556504708) (lf 1695939) (lf 69826438291535) (lf 1335403)) (node (lf 11879686309) (lf 14698602707) (lf 8523833403) (lf 126459138850916)))) (node (node (node (lf 73733) (lf 12819243183) (lf 119311441748119) (lf 139105067049149)) (node (lf 1187857) (lf 101717040857256) (lf 69825364418639) (lf 3326247)) (node (lf 855771900466610318) (lf 1859779) (lf 128108608643271) (lf 12214992912)) (node (lf 1384489) (lf 8707854109071898083468) (lf 16040927441) (lf 13087703092))) (node (node (lf 2617434119) (lf 97318524493969) (lf 6376104027) (lf 141304358756543)) (node (lf 237587) (lf 16845856923) (lf 14967038159) (lf 3326271)) (node (lf 1368227) (lf 56630687948871) (lf 16712016101) (lf 13087506460)) (node (lf 101716705222793) (lf 16040714439) (lf 1007715) (lf 1925302))) (node (node (lf 2751537159) (lf 12282388627) (lf 68725987057741) (lf 17249018081)) (node (lf 118209782145159) (lf 68723570745373) (lf 9445746397715736690848) (lf 3178833)) (node (lf 125905692598437) (lf 4698177544) (lf 68726792429613) (lf 1597475)) (node (lf 1925295) (lf 15101206733) (lf 141303956185273) (lf 14362173526))) (node (node (lf 112709673787525) (lf 105015777091763) (lf 15101304989) (lf 3326229)) (node (lf 121506572230797) (lf 12819325111) (lf 59380406452260) (lf 3309933)) (node (lf 10846892702916925472774) (lf 1053962173398220994) (lf 17114718439) (lf 16912769148)) (node (lf 12684992677) (lf 14564352197) (lf 17114816731) (lf 138553766936676))))) (node (node (node (node (node (lf 1106053) (lf 138553901154406) (lf 1106053) (lf 1106053)) (lf 15906218125) (lf 14765670596) (lf 68727732019293)) (node (lf 112711552966797) (lf 105015642841255) (lf 14832738461) (lf 3326231)) (node (lf 990895282651873420) (lf 17114325175) (lf 1062977070778040516) (lf 3285391)) (node (lf 100616656707719) (lf 6241755205) (lf 16040714415) (lf 13087604776))) (node (node (lf 9463472261) (lf 16040583343) (lf 999917878962176198) (lf 1139548160517701820)) (node (lf 7674638247921714299016) (lf 4228358203) (lf 15101321435) (lf 3309867)) (node (lf 999903581216882830) (lf 1459221259950268420) (lf 1071984270166999238) (lf 126453501706256)) (node (lf 22542538801160) (lf 5436465167) (lf 17248919729) (lf 12080472116))) (node (node (lf 13355786375) (lf 11879686289) (lf 4501428942933745877018) (lf 1153061708313116862)) (node (lf 1243022086335774724) (lf 8389107771) (lf 53332690051153) (lf 3342661)) (node (lf 24741763391493) (lf 127007486173319) (lf 1925227) (lf 10469859356)) (node (lf 8560118005452542083208) (lf 1712209) (lf 679987) (lf 15033983072))) (node (node (lf 139273) (lf 4094074917) (lf 12839492374438441861148) (lf 3227907)) (node (lf 10537361555) (lf 103915996946589) (lf 15504023779) (lf 3195229)) (node (lf 125906229502117) (lf 745551) (lf 15906676909) (lf 15033720928)) (node (lf 3288703013) (lf 1728595) (lf 140754200232120) (lf 125359358771296)))) (node (node (node (node (lf 1204359) (lf 16912449643) (lf 1204359) (lf 1204359)) (lf 4228259887) (lf 52232641470487) (lf 68727664902236)) (node (lf 9731956871) (lf 828762948696850582) (lf 1826911) (lf 3227941)) (node (lf 14966595739) (lf 507964) (lf 1062977070777794724) (lf 3187075)) (node (lf 127005875364007) (lf 14027432133) (lf 140203773255855) (lf 126455112319016))) (node (node (lf 13221601413) (lf 3288719401) (lf 999917328870719638) (lf 69826438225983)) (node (lf 1204243) (lf 12819341499) (lf 140202833862863) (lf 3326257)) (node (lf 123156108116112) (lf 1026932878448541828) (lf 1071983720075411622) (lf 138548129792016)) (node (lf 101716168335525) (lf 7449862223) (lf 15638077617) (lf 139650057355316))) (node (node (lf 13355901063) (lf 3959857203) (lf 14698569883) (lf 141304359002337)) (node (lf 1252047976952643590) (lf 4094074909) (lf 6510313552) (lf 3342663)) (node (lf 55528088969221) (lf 1035941177349128326) (lf 1007723) (lf 139648446742556)) (node (lf 483373) (lf 6510223437) (lf 2056371) (lf 1925315))) (node (node (lf 92918464454789) (lf 103915996995749) (lf 139103322218715) (lf 3318163)) (node (lf 14698111123) (lf 851282596235411612) (lf 59930162520101) (lf 3211615)) (node (lf 8412526040113757855906) (lf 1679555) (lf 139104127590573) (lf 15436374118)) (node (lf 4094009381) (lf 1761491) (lf 8389615707) (lf 136354475212896)))) (node (node (node (node (lf 1597587) (lf 138555109113976) (lf 1597587) (lf 1597587)) (lf 4228243471) (lf 51682885648406) (lf 68726725247036)) (node (lf 11745222791) (lf 136901614297269) (lf 69825498701911) (lf 3211559)) (node (lf 14966546583) (lf 1614019) (lf 60480052543526) (lf 10939924496)) (node (lf 8486322024707362447522) (lf 15906480325) (lf 16040960209) (lf 138549740404776))) (node (node (lf 1543577607) (lf 3288702993) (lf 16711950553) (lf 69826371108926)) (node (lf 12013756563) (lf 12819325107) (lf 14967070935) (lf 3277117)) (node (lf 417827) (lf 6912925767) (lf 16712016103) (lf 92369446043676)) (node (lf 101716705222821) (lf 14966989007) (lf 1153052362329948336) (lf 15302312036))) (node (node (lf 1140924423) (lf 12550840499) (lf 68725987057755) (lf 17249050873)) (node (lf 12282159239) (lf 8389107741) (lf 8302034753247350751392) (lf 3260747)) (node (lf 88255274414894044026257412) (lf 5436383241) (lf 2056427) (lf 12080930868)) (node (lf 1532077) (lf 15101206735) (lf 137454121795762) (lf 123159664394326))) (node (node (lf 1155085) (lf 101167217918116) (lf 139103053766813) (lf 3227925)) (node (lf 4093878285) (lf 8523341883) (lf 59380406698020) (lf 3309923)) (node (lf 1368103) (lf 1794255) (lf 69826438291503) (lf 1925283)) (node (lf 12685025453) (lf 14430134419) (lf 17114833147) (lf 15301697636)))) (node (node (node (lf 4630585349) (lf 11879702671) (lf 122610110881991) (lf 141304224522429)) (node (lf 216182128902242312) (lf 136351858475188) (lf 12913288357932669026382) (lf 3162411)) (node (lf 999887088542466190) (lf 1613893) (lf 131407277777095) (lf 13087408144)) (node (lf 26940786663461) (lf 1695823) (lf 17248936113) (lf 117659824472116))) (node (node (lf 4764917767) (lf 11879702697) (lf 6241869907) (lf 140204578693311)) (node (lf 434195) (lf 9224227824150620029082) (lf 17114587351) (lf 3350935)) (node (lf 1466531) (lf 56630687883271) (lf 15638241449) (lf 117658213859356)) (node (lf 128105521225897) (lf 13893165199) (lf 1007699) (lf 16644489336))) (node (node (lf 2751537157) (lf 12550824083) (lf 53332555702301) (lf 1157564759124410592)) (node (lf 963870385950048390) (lf 95509714816837451367415836) (lf 9445746396616225063072) (lf 3211601)) (node (lf 99517145063557) (lf 5369282568) (lf 13429720636300764741676) (lf 1597603)) (node (lf 1532067) (lf 123709085556881) (lf 141303956054201) (lf 15772336214))) (node (node (lf 95118293082253) (lf 101717107957927) (lf 139103322218701) (lf 3162391)) (node (lf 121508719730843) (lf 140200551866551) (lf 125909316706469) (lf 3342701)) (node (lf 10847144907794593103878) (lf 1679437) (lf 16040911055) (lf 17046683683)) (node (lf 11611185293) (lf 14832836805) (lf 17114816699) (lf 139653278580836))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x105240ec3370829 0x9ea40fc33d092a 0xa32410c16505ce 0x57c13d482384aa) (w 0x209e2f68634904b 0x222414c5bf0c69 0x12ec21340898732 0x20b619b841a9057)) (q (w 0x14a2417c45d0995 0x173432048318ba6 0x20d61f884029067 0xdf241bc06701c5) (w 0x105a41cc4b1094e 0x1734201483b8b8e 0x188241fc621107b 0x96c07948418bee))) (q (q (w 0x158c3d1484384ba 0x138c28a48458f5a 0x1e342b18840908f 0x1b4a424c7990f2e) (w 0x17dc312484b8e22 0x213e18481e2909b 0xa32428c3070521 0x12b42144853860e)) (q (w 0x215e2df863090ab 0x17dc3114859882a 0x5843fc81e290b7 0x213242ec13b02b2) (w 0x5640f1485f8c9e 0x93c31882fa90c3 0x158c31448638b82 0x19be337868490cb)))) (q (q (q (w 0xdac35386f10db1 0x16140f1468583a6 0x61c14748678aa6 0x21ae12c827490d3) (w 0xeb61d683b110b1 0xec60e986730d51 0x13e2354c3ef0805 0xbac31248598b8a)) (q (w 0x21be17a831290db 0x100a340c70d0d01 0x121c1be48718912 0x19cc343487388ea) (w 0x1de43e880188d0f 0x21d62b486288fa3 0x624296448b8916 0x21e60c0829090ef))) (q (q (w 0x101a43dc2ff03c5 0x18d243ec2790baa 0x1754147487f8be6 0x220e23f84d49103) (w 0x217a353c6a703a5 0xef42c8488588f6 0x22261cb85b0910f 0x222e224839506f9)) (q (w 0x1d6a446c829082d 0x223e09e813f051e 0x16d2439c8730805 0x8b418a48918ae2) (w 0x101444584029127 0x22562f686129117 0x225e2eb86190805 0x9a244cc6010bad))))) (q (q (q (q (w 0xa0409342db85b6 0xdac42587029137 0x69244fc579113b 0xfbc43948a18286) (w 0x228e0288319069a 0x199a452c5f70c81 0x229e00286a30e1a 0x101a454c2e903c5)) (q (w 0xb8c45448ab88aa 0x49c09488429153 0x180a421c28d024a 0x218413b48ad857a) (w 0x22be2de84f690c3 0x1052458c25504ed 0x11dc22948b3892e 0x95c0f148b581d6))) (q (q (w 0x22e61608310916f 0x9d245dc62f0c4e 0xbb40f148bd8582 0x53427c42e585ca) (w 0x19c63398670917f 0x78a339c2590175 0x9dc13a82fd03fa 0x175a460c2551046)) (q (w 0x21ac00c48c384b6 0x96c0f148c5904a 0x23262f6860e918f 0x16cc1da856d06f9) (w 0x6c4465c3190b72 0x16e40fd85b0919b 0x233e21985e283f7 0x23462d881fb0ae1)))) (q (q (q (w 0x17f40f188cd0bc9 0x14409e81950aae 0x234e1dd834c919b 0x88418088cd0c82) (w 0x233620580510632 0x233446ac8d30c8d 0x233620580510632 0x179246ac31911a9)) (q (w 0x102c46688d50502 0x2336292852100a2 0x86c46ac5ff03c5 0xeec2dc81fb0c82) (w 0x233c3ef834d076a 0x14409e8319119a 0xc52466c5250a42 0xa5c3cf88d785a2))) (q (q (w 0x16e411681b1032a 0x86c2dc48d9827a 0xd341da88d911b7 0x148429280510632) (w 0x23761da85b891b3 0x86c46fc319069a 0x2386028813d032a 0x175a471c8930b71)) (q (w 0x10541f388ad915a 0xddc1bc83bb024e 0x18141988319069a 0xa1413f834d077e) (w 0xc6424b88e10502 0x149446c852300a2 0x30c3d748d98a42 0x65407482970e9e)))))) (q (q (q (q (q (w 0x16e40fd821b03c6 0x226a470c815027a 0x238410d8195050a 0xefc1da83bb0b72) (w 0x4f418c88d9069a 0x226e290852500a2 0x14444d81b111bd 0x148446785210a4a)) (q (w 0x236625b84289137 0xd7a44dc8cd1135 0x32407148e180d6 0x148444d85e491cb) (w 0x239e1e384ce9137 0x19a633486670009 0xd72228c4510175 0xf1c2dc48e980d6))) (q (q (w 0x23b6074812091d7 0x184a477c4f3034d 0xfd444c48f18582 0x23d61d8870a91e7) (w 0xc4a47bc3890c1d 0xc4a47cc6330422 0xf1c2da48fb845a 0x23fe12a827491fb)) (q (w 0x4f40c788c70519 0x240e12a82729203 0x78a482c06b0351 0xbd43194907830a) (w 0x229e45381d29213 0x22c2485c1671205 0xf4c267490d852e 0x244632887ae921f)))) (q (q (q (w 0x13d2351c6a303a5 0x1b541b549138b7a 0xb9c17081e2922b 0x246614d88c5122f) (w 0x155c2e782b510c1 0x246e1e9873090c3 0x247632886571035 0x78c0ca85fb1185)) (q (w 0x16e40fd821b0362 0x3ac229491f827a 0x248e2fe84b91243 0x1c2492c5630a11) (w 0x7f413a49278052 0x24ae22a84ce9253 0x82205bc0b704c1 0xa5c481492d80fe))) (q (q (w 0x24c607482be925f 0x24ce03580670e31 0x142249ac2971045 0x195c2f249378ade) (w 0x24ee32b85e29273 0x1249ec5c10c69 0x69a330c6630cc2 0x245c13a466380d6)) (q (w 0x2506064841a927f 0x123c4a1c3070c91 0x23562ab88d4928b 0x17f44a3c4b90c91) (w 0x252e24784ca9293 0x6524a6c2d7061d 0x247248cc13d1232 0x3ac1be494f8c0a))))) (q (q (q (q (w 0x254e2fb864292a3 0x233c4aac3190699 0x14446ec8dd12af 0x256610d85210a4a) (w 0xb94159820505dd 0x175c1fd86250c42 0x15e417b88f492b7 0x23d631886350432)) (q (w 0x49a4aec40b11bd 0x247e48f85cd12b6 0x654140827f050a 0xefc1da83bb027a) (w 0x102c18c834d06f2 0xa5c2f1852300a2 0x14409e8959032a 0x256e29285210bca))) (q (q (w 0x1444ad81b112b9 0x256e29085e50a4a 0x149402881b111b9 0x247a46ec5210bca) (w 0x1f7c1df83b50776 0xa0413f843312aa 0x23740ca8297050a 0x14409e895912b6)) (q (w 0x17942f185230a4a 0x5340d348dd8a42 0x256622a8402923f 0x23724adc1290211) (w 0xac00c48dd8cae 0x72c2ea8259080e 0x23140ac81f704ee 0x57c1f9801892bb)))) (q (q (q (w 0x257445b82770bae 0xddc1bc8919091a 0x2184219834d06da 0x61414d88c50bd2) (w 0x14429185210312 0x1e62430c319027a 0x175c32483e71166 0x7f40f182b5055e)) (q (w 0x65412a890d04ea 0x1494028813d0662 0x106a45bc7930a46 0x63c3c248c5892e) (w 0x1e241a683bb116e 0x14429085e90866 0x237426288610632 0x40407f8122916f))) (q (q (w 0xa5c3c241018806 0x237443088b71233 0x177c08048b7898a 0x14942e686030c8e) (w 0xd341dd837711ba 0x142a080c0510632 0x64448895d865a 0x4042eb83f312bf)) (q (w 0x1484135827105e6 0x237409e85230a4a 0x88411181db03aa 0xd341da836d0436) (w 0x40602881dd0632 0x9dc135c25912bd 0xc641a683b506da 0x22460b5889092bf))))))) (q (q (q (q (q (q (w 0x175c1f989618032 0xc641a683b506da 0x86c080895f04de 0x148c46e81d503ba) (w 0x4f402885210a4a 0x258e03580e292bf 0x17944af86510c05 0x76c46e85210202)) (q (w 0x77418c834d06ee 0x21cc179410180a2 0x4041a1843307de 0x76c0ea88dd0632) (w 0x1ac472410183ba 0xfbc445842912bf 0x22dc18c83430866 0x177c46f48b783ba))) (q (q (w 0x237e02885250a42 0x9d413d825912c1 0x9ae136826a92c3 0xfcc20285050b69) (w 0x9e4448801902e2 0x14844b088df04d6 0x218409e85230a4a 0x86c0ea84c511ba)) (q (w 0xd341da836d0202 0x1440ee8319116e 0x15c444985b48203 0x175c1f9801902d6) (w 0xde41da81e3056a 0x10cc160834d06da 0x24342f4827503fa 0x4040ca829704aa)))) (q (q (q (w 0x4f4262831910c2 0x148c292852100a2 0x125c265410191ba 0x2186168861084d7) (w 0xb44448c5590c21 0x237e061873a916f 0xc641f787bd10e6 0x412439c3430866)) (q (w 0x1444aa496181ce 0x180c05b85d692cb 0xefc1dd812701d2 0x30c39d896506ee) (w 0x209c1f380c905ea 0x1ecc24b88b30836 0x18ac43987c10f7a 0x2374291813d0662))) (q (q (w 0x1fc05440b78202 0x259e2e0861290e7 0x228e4b284331145 0x2de05b86510f85) (w 0x2a24b4c24d0519 0xf4c266496b848e 0x210e421872f12db 0x175c4b7c3e71165)) (q (w 0x210c14382fd0c06 0x1f8c24b88110662 0x210e1968408850f 0x49c456833112dd) (w 0x324143828104fe 0x1ac328891d01c6 0x148c1bb83bf0776 0x2dc0c487971022))))) (q (q (q (q (w 0xc641a688dd0fc6 0x30c3a6428780a2 0xa1c1a188a3115b 0x222a143c8dd1022) (w 0x9fc21485d70aae 0x10cc1f785e9050a 0x148c29083190686 0x131c1ac4523816e)) (q (w 0x49409487309117 0xc3c18a82f50472 0x2ac013801892df 0x25bc09480d10152) (w 0xc5411c8731045a 0x25c6061874e92df 0xb4409e879912de 0x8b444885b492df))) (q (q (w 0x25bc2f682d1062a 0xeec1da83bf016e 0xc6402885210a4a 0x1ac48f4287850e) (w 0xa1e32882869123 0x25be3c484970f31 0x25ce1f9825d0bad 0x2ea4bac3e91165)) (q (w 0xfcc12e897781ce 0x1400d801912f3 0xdac36a870d0cce 0x9ac230845d0e72) (w 0x32406580cd12ea 0x19443d7879b01c6 0x1d543d3878300d6 0x4f4143879f0f5a)))) (q (q (q (w 0x237402883190662 0xa1e1a1839f0202 0x78c333c3010c91 0x2dc3cd46d591aa) (w 0x2de08082870312 0x92c09281291159 0xa0414285b903f6 0x1eb43e08299031e)) (q (w 0xefc05b889b0bca 0x149429083bb076a 0x244205bc10111ba 0x1eb423082d7112a) (w 0x148c3d488a30e72 0x40446e8319069a 0x14429080b712ae 0x40632b85b8816f))) (q (q (w 0x10a2143c0eb0209 0xaec2eb434d87de 0x109446942bb857a 0x8e418a42bd8632) (w 0xdac42586ee884b 0xacc17845238942 0x65417f86489097 0xbfe09e81db0bfe)) (q (w 0xbca333c5ff0ccd 0x170c459489b83fa 0x234e25986409147 0x1fcc46ec4370bc5) (w 0x148629080b7119a 0x2542466c2970bc9 0x20e40928121077e 0x19743f949118632)))))) (q (q (q (q (q (w 0x10224a8c521016e 0x19444a8497b863e 0xfbc20245218a42 0x25f616b831492a3) (w 0x16ca4bfc5c509ed 0x17a24c0c5b90726 0x170c28a49838866 0x10dc2f349858832)) (q (w 0x262604980aa930f 0x262e29984e70a55 0x26361fa84a3084d 0xa3a4c7c0d50fa1) (w 0x4224c8c04f00a2 0x15dc342499383fe 0x170c28c49958aea 0x26662738528932f))) (q (q (w 0x220414682210331 0x15cc28d499b8baa 0x1e743d48838933b 0x267e1eb84dc9073) (w 0x26861eb84a909b9 0x268e2b983310a5d 0x26960bb80c9051d 0x226a4d3c5330bd1)) (q (w 0x226e13b8275055e 0x9d24d4c0930455 0xa2a4d5c6250b9e 0x10c41a649ad831e) (w 0x26be18f84f8869b 0x10624d8c5630c45 0x11c29549b3866e 0x26de2e58642936b)))) (q (q (q (w 0x124dcc5d304ed 0x14c429546718ce2 0x1a41b049bb89ce 0x26fe0498124937b) (w 0x21ea4e0c08f0155 0x76c179487b860a 0x27160b582769387 0xc1432182250515)) (q (w 0x88414749c78bee 0x145a4e4c2551046 0x24a413b49cb89c6 0x273625584289253) (w 0x273e0bb82f50521 0xc0c14882230249 0x274e43d882293a3 0x14624eac02d0211))) (q (q (w 0x276619b89d789c6 0xf12460c9c91181 0x271c45449db812a 0x13414549dd84aa) (w 0x278623d840293bf 0x18ca4f1c4e70a4d 0xb5c39d49e58bda 0x161446a49e78f82)) (q (w 0x1d124f4c6470c8a 0x27a24f5c80705ae 0x213e2be8667109e 0x23540f183010c89) (w 0xb40ff817093db 0x226017808893df 0x65a4f7c13b13dd 0x4fc1304197827a))))) (q (q (q (q (w 0x180e2ab860284c3 0xd2a2c8c5530b21 0xc641a7434b8632 0x13a618e84e8869f) (w 0x652197c317065d 0x4f40cd4195827a 0x66609e81988337 0x5c22b8c5510ae1)) (q (w 0x4ec0b641718276 0x5ce09d817282db 0x5ba0bac13b02e9 0x154c443416f8276) (w 0x15862a48560910f 0x5f22afc5490abd 0x4d40bf417d826a 0x94e09b825282ff))) (q (q (w 0x15ea0a9c13302a5 0x152c2bc457b8a96 0x13962a684e48af3 0x55a0aac13302a9) (w 0xa5c47f41578266 0x27c632c898691ff 0x2442465c1d91195 0x12741d649118256)) (q (w 0x26562a58994875b 0x12336c66d0009 0x19ac00246658cca 0x19ae34f81d2800b) (w 0x74a34fc6a103a5 0x1acc12941d38d4a 0x1a9635882528d43 0xdaa129c6b504a5)))) (q (q (q (w 0x1b4c1b546b18da2 0x1ad636b836a8d67 0xdaa368c6d906d5 0x1b8c1f6436b8db6) (w 0x1b4e37a84e487db 0x19fa272c6f709c9 0x1c3c34a467f8e1e 0x1b5e38787008d2b)) (q (w 0x1ac2335c70f0cd5 0x1c4434646b18e1e 0x1b6638886e68d1b 0x199236dc7110df5) (w 0x1c4434f46658e22 0x1a9638886a48d3f 0x1b4a359c7110d65 0x1c3433b46d38e22))) (q (q (w 0x1a3e386868e8cef 0x1b0a34cc70d0d31 0x1c3436546c38e1a 0x1a8638686a08d97) (w 0x121f6c70d07d9 0x1c1c0e940058e0e 0x1ad638386b483a7 0x19ea33ac6f10ce9)) (q (w 0x1bc4362467b8de2 0x1b3637886cc8d8b 0x1baa370c6f10dc1 0x1bc433646e38de2) (w 0x1b4637886d08cdb 0x1a4a35ec6bf0d79 0x1afc34e46938d7e 0x19f635f867c8d3b)))))))) (q (q (q (q (q (q (q (w 0x62357c6bf0d5d 0xdd400c46bf8f9e 0xc6e18d801886eb 0x6218bc3170031) (w 0x1f3400c46e78eba 0xc6618c80188dd7 0x6218ec31d0031 0xdec00c436f86de)) (q (w 0x1bc63c3801886f7 0x6237ac7c90031 0x1f5400c46f78fa6 0x1c063e280188df7) (w 0x62383c7b10031 0x1f1c00c470d8f96 0x1c463ce80188e1f 0x6238fc71f0031))) (q (q (w 0x5c1be40198e7a 0x1cf63af837c802f 0xdf2006c00d06f9 0x1ddc39e40138026) (w 0x1afe3bb86be86fb 0x1b9a274c14109d1 0x1dd437546e78262 0xc760a0831c8dd7)) (q (w 0x1b4a272c13909c9 0x1d4c37846d38272 0x1bd63b586f48de3 0x1bea37bc77d0ded) (w 0x1d8c38046fb8f02 0x1c1e3ad87068e03 0x1c3a386c76f0e19 0x1d5c388470f8ece)))) (q (q (q (w 0x1c7e38b871e8e23 0xa4200cc7350031 0x3418d473d9202 0xfcc41985830026) (w 0x185c2ac850c8ebb 0x102420284550ba2 0x1dde0a684fc8ebf 0x1e1e0a6885904d1)) (q (w 0x3400980170fa1 0x25fc134479d901a 0x1f160c4852a8f63 0x16ec2fd824505dd) (w 0x14fc2b186290c42 0x15941ee85b08f8f 0x1f2e10286248f93 0x17fc49482f304e9))) (q (q (w 0xe2434247cd8b9e 0x13dc27c854903da 0x1f4e19b87a48f9f 0x106c1f583390cd1) (w 0x57c13b47d5882e 0x1ce2480c25510b3 0x13524bfc2d105ae 0x27d625789f387ae)) (q (w 0x15f44fbc1890a51 0x27ee22a84ca93f3 0x4224fec31f080d 0x16f430749ff93de) (w 0x10cc2f34a0189ee 0x5e40bd88a69407 0x28162fb8644914f 0x21fa503c25704e9))))) (q (q (q (q (w 0x173c313487f8926 0x282e34180ce9413 0x95c4984a0d800a 0x284631784cc941f) (w 0x284e09a81330349 0x17e425b83f51169 0xfdc06980ba916b 0x285e0738259142b)) (q (w 0x2832341c0050d05 0x13b42e44a19807a 0x286e24984ca89db 0x1e7250ec4f10b91) (w 0x12fc3244a1f896a 0x288e0a182789443 0x1ada512c5fb0c49 0x9e216fc2df03a6))) (q (q (w 0x1ade244810913de 0x286a002c0050cf1 0xe640454a1b88b2 0x2f40608a18944f) (w 0xcba50cc0e30352 0x1e72514c3970062 0x19b2515c4bd096e 0x1e40564a2d817a)) (q (w 0x3400986fa945f 0x1fc0514a31902a 0x13dc3b44a33811e 0x1bea51ac1330272) (w 0x18444074a3781ba 0xcba51cc5490a9e 0x4242038399005e 0x28f62a7860e9477)))) (q (q (q (w 0x225430985ef0a45 0x29062f88612947f 0x3643e842cb8596 0x3744c74a4381a6) (w 0x83c1088632931f 0x83c1088636948b 0x9e412a82a0948f 0xf40d34a4984f6)) (q (w 0x2812525c05901c6 0x293e3268a4d860e 0x294635886f90ac1 0x294e2a481ed070a) (w 0x7b4528c54914a1 0x295e01184fc94ab 0x158236ec6b10db9 0xc0c4d44a5983da))) (q (q (w 0x296e2c0818f1353 0xdaa52ec64d1149 0x13dc067854d0d0e 0xbdc1d846879496) (w 0x1eec117830f06d6 0x20040c788a894bf 0x272c09e86850a8e 0xbd431782f70526)) (q (w 0x297c12a822f061e 0x79c0cf8a490582 0x32451a86870286 0xf3c0718a530162) (w 0x124c1d1819d00d6 0x297e2a684f68d0f 0x292c01f84f311d1 0x158437c867f019e)))))) (q (q (q (q (q (w 0x1ac07180b103da 0x29863268a048cff 0x204c531ca4f0f75 0x1a0a532c48f0a46) (w 0x292c27e80cf064a 0x1a0e03580e30162 0x299e15586a10d45 0x283401f8a1d11d1)) (q (w 0x2924160830f14ce 0x11143418143029e 0x8cc53283690886 0x2c433f8a35045e) (w 0x98c03583cf01c6 0x132c34383a3033a 0x15e43194369899e 0x1c0c17b85f50d0f))) (q (q (w 0x1acc342819f0a32 0x23a41e7868309e2 0x1f0406d842f0662 0x294c1f7877b101e) (w 0x123c2498233045e 0x35437b4a1d8746 0x299c2e44a6581ba 0x13c452482c1061e)) (q (w 0x110c22286830286 0x10bc19888e90a46 0x38c33f80b10192 0x674131806b079e) (w 0xfbc3bd880f0746 0x28742478233045e 0xda626784cb06d2 0x69a278c6af06d5)))) (q (q (q (w 0x152451e467f829e 0x18cc2b985b68d07 0x1814116830b0cbe 0x69a50ec5ed0c56) (w 0x287251ec1350266 0x17b444a860f0ab2 0x287626783c7098a 0x1574534c1e90c2d)) (q (w 0x29b61638a4094d7 0x33a51ec06b1479 0x244c3074a6f8002 0x31a538c55b0702) (w 0x184c16b8a6f94de 0x38c34280b10bde 0x1a9c33d866f00d6 0x133c53883a30d06))) (q (q (w 0x8bc51e8a7394da 0x31a535ca6b04c6 0x29ac1b44005800a 0x29ae0a18a4886d3) (w 0x14621b4c3690995 0x8344e54a75807e 0x138c27b4a778422 0xea41d7851494f3)) (q (w 0x29d601e8a7494f7 0x13d253ec57d0b71 0x53c52b4a7f89c6 0x2a061e4891494af) (w 0x2a0e1c3838b09f9 0x19a437480bd08d1 0x1892542c9150d6a 0x2952543c2790b9e))))) (q (q (q (q (w 0xfc1af4a898716 0x53c07180b1141a 0x1a1a545c4c70346 0x1a1435982f70e06) (w 0x13dc53c85bd0a9a 0x2a2451a8a8b1506 0x8bc1b4843d0932 0xec437f46878466)) (q (w 0x18c2545c54914b2 0x31a546c54f0a96 0xf243424a8f88b2 0xbdc0e98679151e) (w 0x2c452482c1061e 0x4cc0d1814f01c6 0x8bc0ce82630286 0x2a3426683830466))) (q (q (w 0x2a2417b887e8cf3 0x16f447a4a899516 0x2a3454484f714f2 0x16f454584f69513) (w 0xe9431b863105ee 0x19e451e83831512 0x8bc1b48687099a 0x17d431a46798466)) (q (w 0xe2c27a468785ee 0x2a3e2718a749513 0xc7c548c3ef080d 0x2a5601f88e91527) (w 0x53c0588455141a 0x2a5e1b481a301c6 0x1a5c52c8a7902fd 0x2c433886650dfe)))) (q (q (q (w 0xb041874a99834e 0x292c0358a989537 0x2a6611789631506 0x138c37c869502fd) (w 0x69c27e84f914b2 0x2a0c54c805f0046 0x8bc1b48a971496 0x17dc2ac86208d2b)) (q (w 0x1dec3bf8a350c9a 0xda422a86790d2a 0x13341d286308cf3 0x152452f46958932) (w 0x15740f4861094bf 0x2a6617b830e952f 0x4cc09c8a9309f1 0x2a7e2798360953b))) (q (q (w 0x181e30384ef0b91 0xd7a489c9130c21 0x2a540024aa18792 0x68c0a780e30162) (w 0x11542308a9d04c6 0x2a8e0588004952b 0x33a552c031062d 0x5fc34d8aa78cde)) (q (w 0x8c0d384f909c6 0x98c551800300be 0x292c22a8461153a 0x19e454a822f12c6) (w 0xf4c1b0436986d2 0x15744578a968cf3 0xfc0588a0a915f 0xd741e480e30d6a))))))) (q (q (q (q (q (q (w 0x2a4418f806b06c2 0xda43fb845d08ae 0x4a435b4a0b88aa 0x283235bc19d05d6) (w 0x2a563b480b10182 0xd7c34583c90d61 0x16401f8a4b02ae 0x117c4b18a950002)) (q (w 0x1c9435b874308b2 0x1fdc13182390466 0x28ea35bc7b704aa 0x1adc3fe4a958252) (w 0xc9a35bc3691416 0x1ac1e7835d0046 0x282e1f7842f0662 0x2c40ab8a4b0ce1))) (q (q (w 0xd7434980e30046 0x282c19886c700d6 0x1da4131895f085e 0x840d34a0b87de) (w 0x123c1198a0a9497 0x1bd2505c4cb099e 0x2a7600680170026 0x29a2554c55f0c1d)) (q (w 0x1adc5054a6983da 0x15f4324436986d2 0x53c02f81aa8d6f 0x282e2be852c80bf) (w 0x2922555ca6b0355 0xbd431a49ff93fe 0x2a9609d8aa4955b 0x10b2557c0db0525)))) (q (q (q (w 0x284c50c4ab1891e 0x6745554a1380d6 0xdac2ae83b09433 0x2ac61988ab09557) (w 0x15e2559c5eb0c91 0x153427a4ab58e0a 0x17d43194ab78a92 0x10141ca848c9573)) (q (w 0x2af62c188a49577 0x2afe174856b10b5 0x91c1208a0703c5 0x47c07e80a8940f) (w 0x23c00984bd07b6 0xf6c05440fd81b2 0x15cc4844ac1812a 0x15fc1a183c49587))) (q (q (w 0x2b1625e809507b6 0x2862426c64d1099 0xda418a82c100d6 0x1b4437e855e86d3) (w 0x2b1e38585789433 0x1992564c3850d09 0x14bc36481770cfe 0xcc4288857d0682)) (q (w 0x11642f786129597 0x1bfc1b5831514b2 0x292455186710582 0x13d427c8143029e) (w 0xf3c56587db09c6 0xd741b0803f0742 0x1024201831f0ba2 0x1f743b0819d04c6))))) (q (q (q (q (w 0x286c1b54acb8162 0x2b360588aa30ce2 0x131c50e849314a5 0x8cc2de84e311ea) (w 0x53c02f8a5709f2 0xfc1d083cf159a 0xc7c3f2835d06c2 0x1ac07184091596)) (q (w 0x1d8413184c50872 0x2b2e1b487d90fba 0x132c117823314e5 0x84c4508a48959b) (w 0xc4c16082d514e6 0x2a62450cacd062a 0x8cc3534a73858e 0xbe43424acd845e))) (q (q (w 0x2922567c31305aa 0xbe41894ad185d6 0x29c450e8ace95a7 0x1f743b0889514da) (w 0x132c24984cf0746 0x14a250ec3690fb2 0x2282567c581031e 0x132c3b0819d04c6)) (q (w 0xcc42c189da9143 0xc7c197835d001a 0x131421c806b080a 0x1c841e3848f0fbe) (w 0x11cc326875d07a6 0x1f7c45087e3090a 0x132c24784cf0ec6 0xda43ec8acb08aa)))) (q (q (q (w 0x22863268abe8ebb 0xbdc55c8a8f0af1 0x2c406086690e12 0x38c48a86d10d0a) (w 0x8cc117806b079e 0x133c1d187dd0ec2 0x1cfc22a84cb0926 0x1cfc50987e30912)) (q (w 0x1f9450e87e30912 0x1f6456584550eba 0x4c380436986d2 0x1d763ef8017001a) (w 0xbea4edc0b1018d 0xf3c26746bb8d76 0x287603583609427 0x3f44f789270159))) (q (q (w 0x4a44ff8a49090e 0x1922503ca0701fb 0x21ec3224acb8b96 0x2b562fb864d157e) (w 0xc3a56bc3ef085d 0x1a1c3424ad9858a 0x2b762fd862695b7 0x13e256fc32506b9)) (q (w 0x15cc3184ae189c6 0x149c11281e295c7 0x15ac2e585fb0a56 0xcba572c6290c4a) (w 0x2b9e2018405072a 0x4a40524ae98012 0xddc04a83db091a 0x2bb62fd862295d7)))))) (q (q (q (q (q (w 0x27b2577c3a30995 0x2afc50288a5044e 0x2bc654d8274957f 0x188a579c5810a59) (w 0x2bd60f188a90ad6 0xbd412a829715e1 0xc7c1ae4af1926a 0x2be60098aa495ef)) (q (w 0x100a57dc00d065d 0x2bf62028afb072a 0x15f432085cb0a51 0x149a57fc5370ca2) (w 0x2dc580c6410b96 0x194429b8aff0afa 0x2c0e18489e895ff 0x184a582c2e7122e))) (q (q (w 0x1b42583c46105ae 0x2452584c4990926 0x2452585c4990926 0xf242664b0d90fe) (w 0x24ae1e9892a961f 0x28c2588c22f0351 0x1012518c815002e 0x2c561f78b138866)) (q (w 0x2c5e1f784330805 0x10aa58cc651119d 0xc7c474833111ca 0xda41f78433162a) (w 0x36c4294b1b80d6 0x2c7e325885a963b 0x133a590c3bd0c91 0x118426543d187a2)))) (q (q (q (w 0x155c32088149647 0x4fc09d8272964b 0x2c962a98b2484e7 0x324593c331085d) (w 0x2cae12080a89653 0xdf2596c5ef0c1d 0x2cbe00c831908ea 0x14ac29382250329)) (q (w 0x13a62aa84e89663 0x18c2599c3f70635 0x160c4684b358bda 0x2ce60408108966f) (w 0x2cee2b484851081 0x2a259ec6510bc5 0x190a59fc2410126 0x23fa5a0c5850612))) (q (q (w 0x26b247fc29713ba 0x239446049ad8606 0x1d8c3ef8369052e 0x2c6c3d98b1b00d6) (w 0x2c6e04780a286d3 0x9e247fc64b11fd 0x16d25a1c9ef0baa 0x7d41c785d70c72)) (q (w 0x5c419784e10ab2 0x50c01884f909fa 0x13c411d4b45863e 0xd6426680670752) (w 0x15742da83c706c2 0x82c2c2822d0ab2 0xb0448b83151226 0x2a4418f8b451492))))) (q (q (q (q (w 0x1d4c3c887930e6e 0x118422a8255052a 0x13c61f7845708ba 0x2a5233cc0670cf1) (w 0x118439d8a9587de 0xea42664b4788aa 0xf1c3598b4986b2 0x157411d85b50d5a)) (q (w 0x244c10585850ab2 0x2d1c1608917062a 0xc7c33c871d0492 0x1ef43dd873b1522) (w 0x115427887850eb6 0x13c622b845d08c2 0x2d1e3c682950f6d 0x161455944f189e2))) (q (q (w 0xb9c48b861310f6 0xbfc0f14ab38582 0x167c12081f500a2 0xc1c07e842f0526) (w 0x2d14548847501b6 0x1d4c12a8ab31492 0xbfe1f7848f0f26 0x1e445a2c2d7147d)) (q (w 0xbfc39b4b4b8996 0xf241e787191696 0x133c26583c707a6 0x78a17fc369052a) (w 0x175c12b826d125a 0x15f431c891709d2 0x54a136c5b50b0a 0x13d41b583250d26)))) (q (q (q (w 0x185c2de85ef03de 0x28fa496c60f1402 0x2d2e26587bb13ce 0x9b427c85d51445) (w 0x14545a5891706a2 0x16142be87b909c6 0x24b42ac85b50ae6 0xf241e7871d0492)) (q (w 0x1eec26783c707a6 0xbfc3c2875b0f7a 0x131432f826309e2 0x2d22136c369168e) (w 0x83c11d42ff8792 0x15743068315061e 0x50c1608a4889e3 0x1abc27884fd1226))) (q (q (w 0xc7c33c82ff06d6 0x115422e84571522 0x276c071460d8f22 0x3f24edc32506ae) (w 0x1c643c98a9508ea 0x38a07ec36907a6 0x2acc07e4a2380b6 0x133c24787930ea6)) (q (w 0x3f61b4860d0996 0xf3c07e8b450e6d 0x183426784cb0792 0x3f61b482950f22) (w 0x18242e484430a45 0x173c32482f5061e 0x123c271862b049a 0x9e42f588f0952b))))))))) (q (q (q (q (q (q (q (q (w 0x24b41f78a950bae 0x133c26583c9079e 0x13c2478c7bb04c6 0xbfc27a836b0d5e) (w 0x115c548831f0cf2 0x138c478845508ba 0x14e40dd84e90f72 0x166c07e87850f76)) (q (w 0x197c13685ab0b5a 0x3f61b48b47098a 0xc52136c3a30a45 0x1e4386459b85aa) (w 0x285c05580ad011e 0x29dc18945ab8252 0x2a562ad84f491e3 0x2aac4964ab38642))) (q (q (w 0x1c5c36a4aab8d06 0x914124823f0e56 0xcc421346d58b6a 0x13c44ed84f48e2f) (w 0x1acc48a86ad0cee 0xf4c22b845d08c2 0x2ade5498ab6968b 0xd7416a806102a5)) (q (w 0x276c198891309fa 0x19dc347852709e2 0x1acc48a84e10d5a 0x115c22e8461168a) (w 0xcba5a4c57d07a6 0x2a4c17f4397872e 0xd6402d83409697 0x2d3e53d84cc969b)))) (q (q (q (w 0x148a5a8c33506b1 0x2d341b04b538c56 0x2d5636286fc969b 0x1452577caef099d) (w 0x2d3c5abc3a50742 0x2d661988358969f 0x10ec51f82c1140d 0xf3c1e985230e32)) (q (w 0x2bbc26784cb078e 0x1e443a9862b0c1a 0x197c07e878d0f26 0x2aaa306c369098a) (w 0x83c2f7855b0792 0xb2c3098617099e 0x118416b897d061e 0x17bc2ad826c940f))) (q (q (w 0x132c3098617099e 0x183439b82d708c2 0x18ac1b487910f1a 0x24b2136c4c50cbe) (w 0xf1c1e986d50ab2 0x14e42be8a710d06 0x15ec4e5460d891e 0x16ac036870c8dab)) (q (w 0x16ae3938249142e 0x138c2e4824d04e9 0x110c16088250b56 0x1a0c2918a3f0bde) (w 0x133c1e98a71078e 0x1c0c2bd45ab8996 0x98c30685aa925b 0x2bbc26584cf0c56))))) (q (q (q (q (w 0x1b44e045ab86d2 0x184c16088250dea 0x1c942f782490252 0xf3c1e98523142e) (w 0x2bbc26784cb078e 0x16ae31585ab0fee 0x244a412c5391691 0x276c2788255117a)) (q (w 0x138c33e86af0f72 0x3d41318b4506d6 0x20941e9845708ba 0x2d4a278c2630792) (w 0x13c42668b4b156e 0x117422a8369156e 0x2a2278c5ab08ae 0xc24049812301f6))) (q (q (w 0x4a41e38a3b122e 0x92429184cd097e 0x18ac33c82ff0e4a 0xfbc3fb87f90ed6) (w 0x115c2788a91063e 0x13c62d5845508ba 0x16ae05580270151 0xa2a11bc2370629)) (q (w 0xfbc2eb48bd8302 0x183427487cd1383 0xda413184cb0746 0x281c39d460d84aa) (w 0xda4131860d0eb2 0x17bc564460d899e 0x185c2678a69041e 0xc541878a6d0c26)))) (q (q (q (w 0x1da43a182d715de 0x1d12306c60d0fee 0xf245a2882509c6 0xbfa412c4610e8e) (w 0x2094266852313fa 0x115c3a3874307de 0x183422a846108ba 0x13c4315836904c6)) (q (w 0x131432f80fd04da 0x9b625a842681fb 0x27e2278c1f102a5 0x1484294460d8a72) (w 0xd3a290c62b0a4e 0xaf228fc51f077a 0xae430142bd809e 0x9c045463b8c76))) (q (q (w 0x179a013c0a90156 0x196c31048258ca6 0x27e6247841493b7 0x1882503c47b0811) (w 0xed44aa4a3f8ac6 0x18562ad86149557 0x13d24dac0451369 0x14940cc4ac98ab2)) (q (w 0x179a5a2c051044a 0x22042154b498cae 0x10a41dd834e9697 0x140c0b84b538856) (w 0x24a40b84b5b8062 0x1fc0564b5d84ee 0x2d861f8840696bf 0x14224cbc9971039)))))) (q (q (q (q (q (w 0x17925b1c56702ce 0x2dc2944b658a6e 0x139c2844b678a4e 0x2dae29e85e496d3) (w 0x139c2834b6d8ca2 0x35c3784b6f8a66 0xfbc2154b7181a2 0x2dd60c9898a96e7)) (q (w 0x24d612a89df1269 0x6624efc65716d5 0x139c5b34b6b809a 0x14cc2f24b778a66) (w 0x32c066867096f3 0x2dee48a836b0faa 0x10021d6c3ad0765 0x10c435443b3863e))) (q (q (w 0x2df610d81988d53 0x242a5bfc47b0c51 0x3745b9490b85ce 0x45408b810296e7) (w 0x115c24884ca822b 0xb545348314822f 0x2e0627385d694d3 0x9ec13a82591549)) (q (w 0x3ac1774b83880e 0x2e1e2c28646970b 0x136a5c4c12d09ad 0x2e3632d8b8b87c6) (w 0x19025c7c09b0249 0x12bc3234b918afa 0x101a5cac5831727 0xcb42034b978a0a)))) (q (q (q (w 0x2e3e2588b8e9733 0x191a5cdc4b30c8d 0x189a5cec5830982 0x17dc5a04b9f8912) (w 0x10a41dd842a9743 0x2e9621984289747 0x27825d3c64b1409 0xe542024ba9886e)) (q (w 0x2aec2014bab8806 0x20ae1a1882a9577 0xc3a5d6c4bb1749 0x15cc28a4baf85a2) (w 0x2ece11c83129763 0x22525dac5370bc5 0x14cc2f14bb785ae 0x2eee23c84089773))) (q (q (w 0x13725dec6530bc5 0x13c2144bbf825a 0xd142164bc1884e 0x10cc5e04bc381b2) (w 0x9240e24bc587de 0x3642174bc780aa 0x10d432e85e29793 0x2f3609584d89797)) (q (w 0x13525e7c2710a11 0xd142174bd18962 0x26604c812497a7 0x100a5eac4ab09a9) (w 0x158c5764bd787e6 0x12942fe845295db 0xedc1dc864697b3 0x10042e6862097b7))))) (q (q (q (q (w 0x2f021c9c38f0726 0xb4430b4bdd87ea 0x2f86168826897bf 0x2f8e1f080810159) (w 0x2afa5d0c64d1741 0x161c2d94abf8c9a 0x2f9e0ce854497cb 0x109a5f4c5830b71)) (q (w 0x2f6c2db4beb869e 0x23661fa88d897b7 0x10a25f6c2f50525 0x6240e34bef87ea) (w 0x2fce183829297e3 0x21bc1494bf58baa 0x2fde32d886490df 0x17dc2b1864d0c41))) (q (q (w 0x2fee10a857a97f3 0xd3a5fec6510bc9 0x8e40d54bff80a2 0x300e23d84009803) (w 0x301623d864f1081 0x24e2603c189051d 0x15cc4a94c098a6e 0x303625586409817)) (q (w 0x5fa55ec4af1579 0x7fc0b64c0f8d32 0x304e370869a9823 0x22c260ac29504e9) (w 0x2cda60bc29502c2 0x2cde32a836d07ae 0x245c507c301141d 0x91c12081e311aa)))) (q (q (q (w 0x10a41a48b329833 0x8fc2d94b33885a 0x306e31482e50b02 0x30760c2823f0391) (w 0x307e1c5843d06d5 0x7f4610c03102d9 0x172c2848c238a0e 0x195c2b188650c42)) (q (w 0x146410a817c984b 0x139c3e24c278a2a 0x78c1728adc9853 0x30ae1f9867295bb) (w 0x78a616c87b12a5 0x18943108205055e 0x9b61fa826c985f 0x712618c2d90c25))) (q (q (w 0x30ce037815b0486 0x2f82614c5351851 0x1d5461ac133026e 0x30e606b86e6986f) (w 0xc3a61dca3d0ea1 0xcdc28c4c3d85ea 0x1d4261fc139026a 0x21a2620ca3d0a7e)) (q (w 0x1b5c2bd486981ba 0x310e06d828e8daf 0x604622c3030521 0x26be4d78406988f) (w 0x22542e4845507ce 0x4dc454877b0bda 0x4e409987730262 0x34461c41318582))))))) (q (q (q (q (q (q (w 0x4c40c083030522 0x95413a827702be 0x4c660b8769052a 0x34406b89010dcd) (w 0x954098877f10a6 0x63c4cc4131852a 0x30e62ac84f69333 0x30ea42bc857082d)) (q (w 0x175413b41318262 0x4c00b86e69877 0x59c49b4c49801a 0x31360ce82a09897) (w 0xd62627c57d12a5 0x123c3234c518712 0x315621a882498a7 0x315e2f684970c61))) (q (q (w 0x1d6262cc55f0c21 0x61457941318262 0x316e064842e95e7 0x317629483bd12a9) (w 0x1f1261bc131186d 0x15f42904c5f98ba 0x318614c85e88a43 0x1cca631c65911b9)) (q (w 0xb0416786250912 0x319e1ff8b6e98cb 0x1d52634c5cd080d 0x2622632c13118ca) (w 0x17cc2e44c6b847a 0x31b609c813707d2 0x278a637c38308d1 0x310406b876d1222)))) (q (q (q (w 0xe6419786e7187e 0x101c17a8573005e 0x16fc1f388290c62 0x30dc3bd84890ee6) (w 0x196c63249118eb2 0x24442e48c418bd6 0x41407381090272 0x30dc3bd84890256)) (q (w 0x4dc09982690582 0x4c43aa80c30e66 0x1d5462082689223 0x310609b81330262) (w 0x1db43a883471851 0x1b9c61f806b0026 0x38c0178399065e 0x17241f3840f080e))) (q (q (w 0x1d6409c87731882 0x41407580e70212 0x30dc3bd84890256 0x4dc09982690582) (w 0x4c43aa80c30e66 0x9ac373c7651222 0xe842df88b29223 0x1b943588c3f8d2a)) (q (w 0x31b42668c6f0706 0x30dc3b884970186 0x1b9c48881310eaa 0x1dc612d89308dcf) (w 0x123c488c3c70999 0x122432686249883 0x9a406182c10e66 0x4dc373877f0bee))))) (q (q (q (q (w 0x1d5461b877b0266 0x268c42b46e78262 0xa2c06485d30836 0x2d923bfc4970522) (w 0x14dc2904b658ca2 0x319661b877a8a43 0x31b616788710e65 0x4dc61a82690ef6)) (q (w 0xfbc09887550266 0x30d637387610866 0x16423b9c7731891 0xee62d985bb0772) (w 0x31262b483dd0b75 0x31c61f7843113c1 0x18a443285591469 0x30c16087330912))) (q (q (w 0x1d54099813704d2 0x28d661b877b0262 0x1dee61b864d0ef5 0x1d643b983431851) (w 0x189c54885f90652 0x1b9c3b084890ac6 0x28d4218865e8eb3 0x30d661a86e70ec2)) (q (w 0x15cc3b983db0b69 0x1db45cf85170bf2 0x1d642b183290492 0x19e43b487150a7e) (w 0x1224548831f09f2 0xb0409c8135186a 0x4dc061873304d2 0x1d4421887650266)))) (q (q (q (w 0x1d840988755147a 0x4d651a877b0dce 0x4cc09b8c6d04d1 0xfbc0988755026a) (w 0x4c663286e70ec2 0x2e92099c2971269 0x1934627413587de 0x4e614a8900826f)) (q (w 0x2eb2373c65513e9 0xe441c9471587de 0x1cce29c8c1c8727 0x2bca3a8c549183d) (w 0x11cc41a47558a72 0x1d862fb87cc8eb3 0x22ba3b2c379166d 0xdb4575476983ce))) (q (q (w 0x1dce29c8c1a8edb 0x1ce039800700e9 0x309203ac3f315d1 0xe0c538477b8a7a) (w 0x22be27188be8f9b 0x240609880c11459 0x18a454385cd172d 0x24d617584890c4a)) (q (w 0x101a4fac01715f1 0x2a1c31485cd1452 0x28a624482eb10da 0x28b60bd8059034d) (w 0x2e2a51ac64f1149 0xa642f24a3d8caa 0x17e423b886c94e3 0x2a1e14b85e690db)))))) (q (q (q (q (q (w 0x1062475c57311d5 0xcdc574c3eb0196 0x2bce2a18a7095d7 0xcba57cc5410385) (w 0x145259bc0310a06 0x2e5e2718b8b866e 0xd645d2c3e713f9 0x1fe454e4bad882a)) (q (w 0x306e2fb85d6953b 0x30762b582e90c51 0x307e237847f1539 0x16141028c2f13d1) (w 0x15a454e84a5114a 0x2af460f885f0c42 0x307e2fb876b0ff2 0x105a612c03902f9))) (q (q (w 0x1bbc24f4c358196 0xc7c1ac46ef8d66 0x55a627c409186f 0xcbc2034c6583ce) (w 0x161c1a5805298db 0x18e42eb4c738452 0x31d62c586488c73 0x10ba63bc64b1149)) (q (w 0x120426d4c798956 0x10c4601448187ba 0x305612a8c149807 0x10b263dc2d50c25) (w 0x18c263ec043008e 0x1a1263fc5f30936 0x3206098849b093a 0x101a641c64f1499)))) (q (q (q (w 0xe0c2654c858ba2 0x4c447a4c87899a 0x2656098899491eb 0x1f3a453c131114d) (w 0x4c433047cf8262 0x199609886648cc3 0x19a2338c1310ce1 0x4c433646698262)) (q (w 0x1a9e09886a68cdb 0x1a8a1d8c1310761 0x4c433546a38262 0x1a7e098869e8cd7) (w 0x1f520e9c13103a5 0x4c450647d58262 0x2b6e0988ada941b 0x299a342c1310d09))) (q (q (w 0x4c45664a678262 0xb7e09882de959b 0x12542c1311509 0x4c455140058262) (w 0x2a2e0988a8a9547 0x16ea098c13116f5 0x1a125bdc22d078e 0x15046304c898792)) (q (w 0x323632b8af29917 0x31bc35ac6b50dd1 0x323e33686a68dd3 0x29d4336869b02f9) (w 0x19a43824c918162 0x22cc1d583390af2 0x14d42944c93903a 0x23f264ac4e70312))))) (q (q (q (q (w 0x5343c448fd845a 0xf4c3974c978fb2 0x55433686909933 0x1a8c34c817c9937) (w 0x34009870e993b 0xdaa64fc7ed002e 0x43c0844ca18ce2 0x156c342410f820e)) (q (w 0x184c30b85f10bde 0x72401481c29947 0x329e2e78620994b 0x81e10382050211) (w 0x14b4483c13d120d 0x2e422780f29953 0x1ac437284648173 0x2ccc1a7842c889f))) (q (q (w 0x9a40108c9a8dcb 0x127419984149937 0x74e0e986ba9957 0x245235dc2951205) (w 0x15e2656c4950922 0x6044634caf8422 0x231e14c8291051a 0x188a658c87b0c91)) (q (w 0x14ba659c5510aae 0x11c4aa4cb582ee 0x32e62988528996f 0x149a65dc14d0355) (w 0x154c65ec52900a2 0xd245e44cbf8aaa 0x330e65988109983 0x33165e283ef17d5)))) (q (q (q (w 0x2dae1458b6b0519 0x27062aa85571381 0x24143c94cc784aa 0x14a40bb81891993) (w 0x2502665c5550aa6 0x14bc666c2930662 0x33465cf8748999f 0x155c3104cd39022)) (q (w 0x30842834cd58aa2 0xf9c2eb4cd78a12 0x332a66cc5550aae 0x77465f8195045a) (w 0x32fe2a985550a52 0x25162a985571289 0x8b41b48cbb0f51 0x12b45df4ccb8ff2))) (q (q (w 0x1e4c0358ccb0fda 0x14c42d785ad0496 0x102c0ee81d9197e 0x1fb40358cca8b5f) (w 0x14c43c985af0862 0x32822d7c40b197e 0xc8440a849b0196 0x2fcc20a84190746)) (q (w 0x23844748035009e 0xcc44aa825519b2 0x5dc0a6852f0f52 0x1ac02f81a90356) (w 0x15542a383790aa6 0x16bc3ef8793045a 0x16be65f85310ff2 0x2efe16082d11985)))))))) (q (q (q (q (q (q (q (w 0x14e42d7c5af0f79 0x1fe442e8508997f 0x15542a881e103ba 0x15542a989f683c3) (w 0x16bc65f885d8f7a 0x27de1f78c028b5f 0xb0416782d119a5 0xc54601c5510aae)) (q (w 0x57c35f4cbf845a 0x330e12a828a8d7f 0x3364665c0c91365 0x200c14a8255051e) (w 0x1ea43de87df0b5e 0x7cc27b4cd3997e 0x1afc0e34cdb83de 0x35414a825510d2))) (q (q (w 0x1ef414a8255051e 0x1afe6698cbf0f52 0x6f43de82551885 0x32fc3d48cd30d7e) (w 0x154c2ab8c0c837b 0x155c32988d28d7f 0x36c14848698aa6 0x3036414881c91a7)) (q (w 0x229a621c65d0fd9 0x2c2a65fc24f04a2 0x125c2664cd38cd2 0x337e16a868499bb) (w 0x5ec05880211419 0x1ac0d481ab01c6 0x95460187a899c3 0x52e0a581aa99c7)))) (q (q (q (w 0xbd4672c0c90525 0xc5418980e319c6 0x6f43c9822d00d6 0x265e19b8996837b) (w 0x23ea0dec1bd0f79 0x154c2ab864305ea 0x1a8a47dc1bd0b5a 0x2e6a671c1530d1e)) (q (w 0x33a62a98ce785ea 0xa5c3d4806b1975 0x1fe43c98ceb845a 0x1ef4676c1bd0a7a) (w 0x33be0de85ad130e 0xbd424b88291165 0x205419b87bd0522 0x257c2d7880311f6))) (q (q (w 0x33b43c98cef0fda 0x33ac50148fb8f7a 0x14f43fc85ad0f26 0x1ef447d87df037a) (w 0x1ef247dc1bd0a86 0x10ba469c2f511a6 0x1ea2675c0db1102 0x188c40882d104f2)) (q (w 0xb042a885570baa 0x1ac0d54ced8286 0x9542eb8ced19df 0x26c440882d10f52) (w 0x16bc2aa85570a8a 0x6f42d687930f7a 0x23ec116830d0582 0x33c612a82a299db))))) (q (q (q (q (w 0xbd446980db0526 0x23ee3de88fb19da 0x23ec0df88d30625 0x33ba0dfc1bd045a) (w 0x332c43748d38286 0x16bc401822d19b2 0x6fe3de81bf0fbe 0x1ea4437c2550f79)) (q (w 0x6fc2d68893177e 0x1445b941bd837a 0x175a0dfc199032e 0xc5460187a910de) (w 0x8b42aa855707de 0x23ee4a287bc90df 0x6b60d981ad0a11 0x6f40bb88fb132d))) (q (q (w 0x6b247dc5af1006 0x6b60de85550aa2 0x21be43788fb0fbd 0x50c14089030f51) (w 0x12409282c11806 0x65c096830d034a 0x1fb43c9824b0332 0x6b4064848f0c5e)) (q (w 0x170c4d984151166 0x276428c851b0ff2 0x8b40ee81d9066e 0x21bc40a81bd02ee) (w 0x109a0cbc5af1006 0xde40c3834f095a 0x6f421881bf07de 0x1f7c3de81dd0b5e)))) (q (q (q (w 0x115445d4197832e 0x16c426784cd0cbe 0x92439583e507a6 0x6cc0d687f91396) (w 0xde41b985530aae 0x6f40bb822d0aa2 0x200c0cb87ed0bb2 0x332443788150b5e)) (q (w 0x65e0de8177045a 0x1f7a0dfc3b10e15 0x5dc66441d9866e 0x260a0eec22d037a) (w 0x20340de81b30362 0x27644014197832e 0x1fe40de81770b5e 0x7740cb87df035a))) (q (q (w 0x15442a985b3032f 0x6c62f68610835b 0x6b20d9c6570359 0x19b434d41bd8ca2) (w 0x2442125cc2703bb 0x1fb43ef85b5092e 0x15442a984371306 0x6f42f48815032e)) (q (w 0x16bc14b87bc8b5f 0x21be66e8814901b 0x65c0de85b5078e 0x225245dc5510aa6) (w 0x115c4ca48fb92b2 0x33260a682689223 0x22ec3ef83ef11f5 0x177c40687a905a2)))))) (q (q (q (q (q (w 0x6cc40a88110b5e 0x6b462181ad037a 0x6b42a18792835b 0x190c18387bc8367) (w 0xf1c43785530aae 0x65c2a885530b6e 0x261c3f641bd8fbe 0x13e20deca03037a)) (q (w 0x19a42d7c14f064a 0x132c22b880d922a 0x38c41780cd0196 0x315c2ba854700d6) (w 0x200c27181b3092e 0x205432e87ed0a6e 0x6f432b88110ca2 0x21be0d6853d0ff2))) (q (q (w 0x22ee2eb824d04d1 0x1ea4168814d07de 0x6cc2aa855706d2 0x195c408865d0fda) (w 0x6b429e87f9037a 0x1fb20d9c86f0fbe 0x123c26641bd90d2 0x16dc1e38b2510d3)) (q (w 0x6cc2ee81970aa2 0x20540de81ad0aa6 0x1f7c4348cc4837b 0xf1c2f0837919ba) (w 0x6cc2ee85530b6e 0x6b429b81970aa2 0x2efc18a41bd837a 0x8e43de82970f52)))) (q (q (q (w 0x6f43f683e30e56 0x154c2a185b70f26 0x6cc2ee81970aa2 0x12c1a741ad835a) (w 0x1afc0ec835e8367 0xdcc39583e500ce 0x1f7a0dec3c706f2 0x2fc33441d9885a)) (q (w 0x13d21b9c361064a 0x32821bcc4f909e2 0x93c13444f1817e 0x12642ba86308bc3) (w 0xc3c17a86488d7f 0x21a62a9855705a2 0x18140d680fd0fbd 0xcdc21c8c4e81fb))) (q (q (w 0x78427580fd0816 0x123c22a88690f52 0x1314302865f099a 0x2a8a07ec1ad099e) (w 0xd8419d886f8046 0x1e4c03588e101c6 0x123c230886901fa 0x16d41e384cd099e)) (q (w 0x197c0cb85510aa6 0x3f60d68605098a 0x123c356896d0475 0x328c22b88690d66) (w 0x138c3b48ab3169e 0x151c0ce853f0ff2 0xb4418a830f041e 0x1334247886891f7))))) (q (q (q (q (w 0x154c2ab8a2090d3 0x1b1c1934a2185ea 0x3341ae8bbf8ce2 0xf3c51087df066e) (w 0x31407180b110d2 0x1e4c2a2806b09d6 0x1444168830f11f6 0x331c3de4869835a)) (q (w 0x2072510c7a911f7 0x1ef412a894519b2 0x21a43d48a210fbe 0x1814262865f01fa) (w 0x14e442e40fd835a 0xf1c19888e090d3 0x15442a985b50a4e 0x74a621c1970aaa))) (q (q (w 0x8341348233049e 0x247c0a68315061e 0x313e035854705a2 0x2c8c0bb867f0009) (w 0x9541838945199e 0x1ea41b480cd0f7a 0x310c29887f9189e 0x1e4c03580e30162)) (q (w 0x18ac07e880310d2 0x15542a984c50cbe 0x76207ec1ad0c0a 0x7661af8331066e) (w 0x3240ec885d1005 0xf8c395806701c6 0x16d41e384d109a6 0x7660cb85510aa6)))) (q (q (q (w 0x19c0718a8f06e5 0x1a8c34f86ad0476 0x151c5398315148a 0x17b416886110aba) (w 0x12b421884d686e7 0x314547866c89a3 0xf54128806701c6 0x1a9c21f86e10b92)) (q (w 0x29cc18a8a450d0a 0x18442ae84e30a8e 0xdcc5ab85ed05a2 0x138c55982d1112a) (w 0x135e3b48c8e89a7 0xd7c030805b0495 0x1f7c33fc33715d6 0x1da6271819d1442))) (q (q (w 0x309a268c47d09a1 0x16c1aa83d51826 0x138c5ab8ab300ce 0x15dc1928c908f7b) (w 0xcdc4ec8b9706ba 0x1ef40718a210fbe 0x10523dec7f909c6 0x217619b83e90936)) (q (w 0x1fe426987bd0ed1 0x76429c853f1006 0x1fb432a8815033a 0x840588c8e83b3) (w 0x38c16a804105f2 0x241418981ab14e6 0x23843958239062a 0x1ac2a383c707c6))))))) (q (q (q (q (q (q (w 0x1ef633586f889a7 0xe2c0f6855f148a 0x151c44a8611062a 0xd724a2ca730bda) (w 0xc2c01189e50a26 0x50c0d381ab114e 0xb4416a87a91492 0x38c05889450582)) (q (w 0x1ac0d6854714e6 0x14442a284eb0f26 0x1e4c26985b5035a 0x154c0cb87ed102a) (w 0x19b456641ad8aa2 0x247c0628315007a 0x38c058854705a2 0x2b3418a494580d6))) (q (q (w 0x2886002866d05ae 0x23841b0803f064a 0x304e058806b0a8e 0x1b340bb8acd1209) (w 0x154c20583410a5e 0xcc440185550a8e 0x52411981aa8d9b 0x23d420987de9887)) (q (w 0x151c01f83a10d9a 0x313e21889508d9b 0x313c3ef80cd1441 0x1b34474831f064a) (w 0x38c05889451826 0x310c2f6854714e6 0x16d440185310ff2 0x15442a9819709a6)))) (q (q (q (w 0x1b741ea46cd80d6 0x1e4c0d686cc8dbb 0x1fb432a881503b2 0x3444bb40fd81fa) (w 0x275a0d6c3f304ba 0xc4a0ecc17b067e 0x1cac40a823919d2 0x154c2db83e309a6)) (q (w 0x2452269c1970aa2 0x133422b845d0752 0x19a426987ed099e 0x38c01f80b10046) (w 0x151c470806b06c2 0x15442a985b7078e 0xdcc3b444d3832e 0xf1c1f181bd102a))) (q (q (w 0x14fc3fc85391006 0x16cc2db84d30f26 0x6f62a88553032e 0x125c3d488fb0fbd) (w 0x123c59284cd06e6 0x1fe40de87ed099a 0x1e4c29c853f1006 0x16cc2db83c709a6)) (q (w 0x65c2a8855301fa 0xd7422a8ba481fb 0x125c19b826b103a 0xb041628cd0837b) (w 0x15442ab82f7061e 0xd841c384ce86e7 0x2b3467044d3879e 0x2a9a366c5471612))))) (q (q (q (q (w 0xc541ae8acd0676 0x189c20382c1063e 0xdcc36684cb08aa 0x155c0de87df07de) (w 0x193440a85510a8e 0x1ac26980e30162 0x204432d87ed0f26 0xf448f41bd81fa)) (q (w 0xda452b87a90cd2 0x126424b8b0b14a2 0x2c403585470926 0x2b3456943738ff2) (w 0x23d42f986d115b6 0xdcc34384cd0792 0x200c29887f91886 0x193440a8547037a))) (q (q (w 0x1e4c03584d301c6 0x3f4408865b0fda 0xfc0118cd2837b 0xf1c4708361099a) (w 0x2c426981bd0b6a 0x20543f6806b01c6 0x151c2a9864d0cb6 0x3f440881970aa2)) (q (w 0x3dc16f41bd8f26 0xa9c0f782f904ce 0xc5418981ab0142 0x32ca07bc2390a8e) (w 0x3dc40a8ce91172 0xf8c395806b0472 0xf1c3c980fd1022 0x15442a981bd0b6e)))) (q (q (q (w 0x115466a40f7832e 0xf1c07b87ed099e 0x15442a981bd0b6e 0x3de07e8811032e) (w 0x19a4192802109f1 0x138c0718a8f0162 0x1d241758b9e837b 0x19a405f80bd0f52)) (q (w 0x2c2c0de806100b6 0xdce2a885470aae 0xf3c1908a89099d 0x9344e087de8d9b) (w 0x10fc2e4881d0e93 0x2a123b4c4cb0882 0x6f43c9c06100b6 0xdcc2658769122a))) (q (q (w 0x151c2718b4f0d9a 0x1d2413441bd9022 0x50c2668c03092e 0x78428483c70f52) (w 0x154c3fc853f0b6a 0x7860cb85550aa2 0x18402d86650d59 0x21a440143738476)) (q (w 0x193440a81e1037a 0x6f6408865b0fda 0xc7c19b89f70fbd 0x1cac033836106be) (w 0x18820f0c3c707c6 0x7843f684cf08aa 0x16dc29c83c71006 0x204407b81bd0b66)))))) (q (q (q (q (q (w 0x15442a9855701fa 0xbdc55c40f7832e 0x17bc21e860e81fb 0x32c0668670832f) (w 0x17c41648610837b 0x151e14a882283c3 0x21c22a8c32106b1 0x36c1a645538872)) (q (w 0xbe417b86a68aab 0x1b360bb851a8aaf 0x145a395c1e704d1 0x115c64447498b7a) (w 0x1ea622e8a128ed3 0x314a1e8c45d07a1 0x86428b47df85ea 0x67c13447ed8426))) (q (q (w 0xc5416985568ff3 0x20462598c829007 0x6f4338833f0831 0xdac24d8686902b) (w 0x22e6155830e90d3 0x2cd247dc4410b91 0x12cc51e49458756 0xc1c32a86469383)) (q (w 0x28862be84b31427 0x38a51ec307026d 0x15743084a5780b2 0xaae15582529513) (w 0x69c0d5820d02fd 0x106402081a6954f 0x3162020c0cd00b2 0x184255cc6f90be2)))) (q (q (q (w 0x31940d44b258be2 0xce43384ba5834e 0x214c3d74c0386d6 0x153c4304c138f36) (w 0x200c1894c538a92 0x20443d74803959a 0x20463cd87ad0f42 0x295a62cc66d04a5)) (q (w 0x32b41b58669037a 0x2a22641c491092a 0xc244a94a8985aa 0x67c4e54c898b16) (w 0x328e1638b24833f 0xa4a607cc0f0d45 0x64c2954cb38ba6 0x17ac556828c998f))) (q (q (w 0x292e00e8a4a99a3 0x334e00e80210355 0x33562a7854d0b91 0x203a66cc697154d) (w 0xdaa670c5491192 0x7b40d54ce98be6 0x17d4153863499db 0x14c42be89e28beb)) (q (w 0x139636884e499e7 0x33d651c82d1101d 0x5fa2f0c2c90bc1 0xccc19b836b0d3a) (w 0x33e65fc87ac99ef 0x304267dc03706bd 0x4f41454c11805a 0x15f465c4cfd827e))))) (q (q (q (q (w 0x1741ae4cb989ce 0x196c3d04cff8672 0x340e0f881aa9a03 0x1ed2682c5cb0a0d) (w 0x14c42834d078cb6 0x204c65c88009a13 0x3e41874d0b8fee 0x34360bb8cb881f3)) (q (w 0x78a684c4e71a11 0x3dc39e41e381ee 0x230607b88c08e7b 0x245a172c0f705c9) (w 0x3dc468491781ee 0x213e07b884e91a3 0x22a243dc0f710f5 0x3dc4f648a981ee))) (q (q (w 0x277607b89dc93db 0x324e9c0f713a5 0x3dc009400d81ee 0x5e07b80168027) (w 0x2afa56ac0f715a9 0x3dc5724abf81ee 0x2bd607b8af495cb 0x2c1257ec0f715f9)) (q (w 0x3dc57d4b0581ee 0x24fe07b893e95f7 0x30ba47fc0f711fd 0x3dc6164c2f81ee) (w 0x1dce07b8772985b 0x2b7260cc0f71831 0x3dc4fa4add81ee 0x231e07b88c693eb)))) (q (q (q (w 0x32a2658c0f71961 0x3dc4834ca981ee 0x241e341880e81ef 0x1dac3c08cb90edd) (w 0x343884d0f827a 0x344e06b82909a23 0x345610a821313c9 0x345e00680170e0d)) (q (w 0x63c12085811351 0x346e00b86f69a33 0x3400b80130e19 0x5c0098d109a3b) (w 0x5742b385089a23 0x4ec13b4d1f8a7e 0x159c2874d21827e 0x127a691c53f02ba))) (q (q (w 0x1bc21b1c36306ca 0x27b224fc00d002e 0xc245c34d259682 0x78a694c8a91a4f) (w 0x219c3244d2b8612 0x309a696c5cf04ae 0x1e40194d2f94ea 0x34ce2e082689a63)) (q (w 0x234269ac38106d5 0x4c68d4d378afa 0xb343534d1b801a 0xb5c39b4d398586) (w 0x34f606886f49a77 0x136a69fcd330c25 0xc2463a4d418256 0x54005870698eb)))))))))) (w 0x78c04187069a87 0x42408280e901ce 0x839a86 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,234202574994063364),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(19,515044718053547161499015979150),(32,391858250309730311),(47,55528558764037),(57,11275468937),(58,15302590611),(65,66497856874327119831998598),(68,108313439240333),(76,8191286718314249896071),(91,1121523314164293729),(92,116010960257179),(123,1040433780048076967),(124,6241632285),(126,8523726907),(128,9335174028461703037104),(135,1004423675800428684),(138,1004423673720004748),(139,68725987041367),(152,32040002613045330979684356),(153,1121500773102297223),(154,136904097587350),(155,140204712976574),(156,100617462030469),(165,238717171281231877),(169,10773132750418941878276),(170,10773348923201055662084),(171,10773348927599370608644),(182,810742502202318980),(183,1026919682631073957),(184,1026915284316102788),(185,1026919682362613892),(186,1026919682631049348),(190,1324083581899038726),(191,1324114368627269638),(202,819750800968704134),(203,68726725271643),(204,1035923583082487942),(205,1035927981531652230),(207,4058747622506346389541),(214,12282208403),(216,69827377856572),(217,126457663250575),(222,224855966539780),(223,1652879341253935148),(233,4649056922773817245740),(236,463926292795170823),(238,162179173105668),(240,68726724976693),(241,102266259734690),(253,1153052362061512877),(259,1067474069577007261),(283,4026900497),(293,31133455732189113677299716),(297,1819486138784964626),(304,837769598330101906),(309,69825498677335),(310,1148538315999994054),(313,103366442524835),(323,990912327162527901),(341,1819488887564034066),(349,124258908332187),(350,14966907031),(357,68725651234845),(365,562979093835186205),(367,307041168527758110209454997532),(370,1139514621251829917),(383,6510207044),(395,887298196832829572),(396,896305396087570564),(397,950348591616016516),(398,124804368744580),(407,125358017388676),(421,126458200178887),(422,123709958054038),(423,126457663250566),(433,1576329145255452749),(436,1026920227353051177),(437,1837526928123871308),(439,923326993851793540),(441,14811038588914363713847305),(442,932334193106534532),(444,88255311515560969450618884),(445,986377388634980484),(446,119860593524899),(457,1153060607324987597),(459,130307430326404),(470,38387453479846891496267846),(472,1842030525603495980),(473,120960776290373),(476,77380624464302782478155950),(488,68725986926609),(502,1787978535861379090),(530,4026867729),(551,32040076413534073967443996),(552,9261251928781256573075),(576,9445746397714998100125),(581,1153060606586618013),(591,8043708269822064246824),(616,1013428127618302109),(617,6510190600),(619,2535563674272304291895293711007748),(626,32040297805993104481304652),(628,15436906723),(630,4501496501875354673202),(632,32039854985043496782577668),(655,131407277514886),(656,140204444541154),(657,38085074455495893823635532),(675,855784546662424726),(680,55530706542662),(681,9335169517164286328989),(682,123709958054071),(683,1819524075560099884),(687,1639370194458083372),(688,1639378441399271468),(696,1135037413527748780),(700,1648378493358686254),(701,1648386740299874350),(712,1144045712428351662),(717,8389001261),(725,7674638256168252850309),(727,55531914207237),(752,68723436593188),(762,69825297096763),(769,1144052860663316666),(771,37782953708079925550268453),(774,1148544913740587177),(778,4612235513113438953532),(796,9482775003198496850098),(797,1157563659545428159),(816,213856219611140),(817,2751774756),(818,216055242866692),(819,140203706269883),(820,218254266122244),(821,1751958533056086060),(822,222652312633348),(823,3318039),(824,224851335888900),(825,945855437886111891),(826,3318031),(827,3252501),(828,6510116881),(829,3318037),(830,3350805),(831,463924643528048680),(832,3252503),(833,8389484636),(834,32039854985043497118449708),(835,8523595835),(838,3219749),(839,3252517),(841,3350821),(842,69827176439887),(844,3252519),(846,3350823),(847,1769972931565568044),(848,1787960941393371154),(849,1783483730447679532),(850,1769946542883889170),(851,1819512527466643500),(852,15101296855),(855,3350833),(856,1751958535203831884),(857,1769972933713313868),(858,1571814550109012044),(859,1148555359436914878),(861,846777347407683748),(862,3350847),(863,572024229798355023),(865,3252549),(866,3318085),(869,3252551),(870,91816603738182),(872,1824016129241759820),(873,216060880781411),(874,110621361538171436483854374),(875,1751969531729395758),(876,3219805),(877,3219821),(878,32040076400018327283007504),(880,3318097),(881,3318109),(882,549710667369995814319500083332),(883,1148541614803321039),(884,307041169708493862060008505372),(885,80273342496875),(887,38085074460002242498510924),(888,756685010740740136),(890,1026900988382969956),(891,1134987379439861884),(893,1143994578694602878),(896,963850593599782998),(899,100065357119620),(902,1035908187637710950),(903,1008886589873487968),(904,810728206269186100),(906,1148554808607236246),(907,999917878962176071),(911,657604719426961424),(917,270245118056210477),(921,1040432680737775752),(926,8523251547150365327510),(932,67627347927078),(936,1837528577726980174),(938,127006881996969),(940,16980336856),(942,981902380337037398),(943,8449581671041633067068),(944,1148555906038276252),(946,9408974512256620175567),(948,2535563673064669888497507639869484),(950,76170591772475986719899784),(952,9224227824150620070045),(953,633901773380108981306104496285),(955,486444289657053225),(957,9335174023513095176360),(959,571985728915503451014106456151),(963,454900949786730537),(969,37480611536681379444654089),(974,1117012568181407864),(980,8389402701),(984,486444289120182308),(990,1643872141999194156),(994,8560329705973257527465),(995,633901773121805018081938186396),(996,9445804950009323200717),(997,9445872513899875238061),(998,68726255394893),(999,250093509938992619872183500836),(1000,1116972980930379896),(1001,1035926876180766772),(1002,1787980734951243780),(1007,1153061708312076351),(1014,56631426015279),(1020,2213848007116476194855),(1025,14905541226988002680861),(1030,2150185511497016057568175887368198),(1032,810717210481524788),(1034,15089900570890291265540),(1038,56631157776466),(1039,463924093772251215),(1040,828761848849604741),(1041,855785096552554646),(1042,1148554809278398648),(1043,69827377741886),(1044,69825297276990),(1045,9408879927867479834831),(1046,56631157776406),(1047,68725987065933),(1048,1071984270166614182),(1049,1153061708313116883),(1050,14765744344),(1051,180241),(1052,1013432525396541492),(1053,51682885394454),(1054,16846127320),(1055,1153060608667255000),(1056,1153061709319864540),(1057,125908847100037),(1058,1067452076055625780),(1059,60480052568134),(1060,77379369779402714337017896),(1061,1135011022027194523),(1062,140204712886460),(1063,9445881510652762488994),(1064,1148519072331514006),(1065,1148519072331612310),(1066,1013428677844287638),(1067,572017632124526614),(1068,828761849185247365),(1069,1153061709319864508),(1070,69825901322327),(1071,1148557008301686972),(1072,68727664902197),(1073,96113661366432238636785710),(1074,1153060608197492924),(1075,1148549309102653602),(1076,123315119551116292538335291),(1077,103366442524819),(1078,1153060607526084765),(1079,310776963470123014),(1080,139102718148765),(1081,62870636653085369849487502),(1082,1153060607593390268),(1083,8781695141206178586793),(1084,7010591510958125162646),(1085,1148522920622260386),(1086,990899682778980516),(1087,69825498669118),(1088,950360688727212182),(1089,77380587521269540660576461),(1090,140204712927420),(1091,1144045712428294318),(1092,9445804950007913750725),(1093,436901396898955332),(1094,572008835561537558),(1095,12349366422),(1096,55528894308390),(1097,1450044),(1098,69827377725500),(1099,9482765988851745439922),(1100,1017933926403367090),(1101,9298019301845659697308),(1102,1652879343401680972),(1103,33551602663466231273193518),(1104,140204712566957),(1105,572011585011900486),(1106,1153061709319880926),(1107,262474420308376188456381071364),(1108,1139514621721690274),(1109,14094467165),(1110,138548935098421),(1111,463926291520200745),(1112,101167352160420),(1113,572010484829143110),(1114,139102919516317),(1115,130300517498933),(1116,4027015219),(1117,9224389965823309422628),(1118,7010591510958326538409),(1119,454917442998018089),(1120,828762948898144406),(1121,1126024165750956215),(1122,572010484829044758),(1123,75262642858011976906588310),(1124,69827377856604),(1125,77380034150470326601253037),(1126,1153058409375260853),(1127,140754200363223),(1128,77380550686333686760734924),(1129,11073355817),(1130,1148555905367113890),(1131,8389042224),(1132,120411020517526),(1133,9445804950007913504935),(1134,140754200363233),(1135,12215091253),(1136,5369282601),(1137,1153052362061512764),(1138,1237000),(1139,14026547292),(1140,4698177577),(1141,1153049059767738449),(1142,8191210155471317213334),(1143,4021845109566949605384),(1144,56631627333679),(1145,1017933926738911410),(1146,38387896255756103330676780),(1147,563017029805252677),(1148,69827176153135),(1149,441403896880578610),(1150,1071986469256175665),(1151,9408979025199076122786),(1152,27179327494),(1153,846777897297813668),(1154,3221561382),(1155,16912310364),(1156,105011884277870),(1157,8449437548707872874653),(1158,136901480063140),(1159,6510313489),(1160,2576175538225075449395465706487852),(1161,563009333827764284),(1162,1783483732595425356),(1163,851279847053607069),(1164,1121498024188903464),(1165,1143993478645817425),(1166,141303955308668),(1167,454892702174330888),(1168,9224371956933029675165),(1169,1148538865957093533),(1170,1139538264443338916),(1171,92370050818182),(1172,101167217918125),(1173,14831853585),(1174,1765480330611507246),(1175,1121499673590669476),(1176,9224227824150620029085),(1177,11275468809),(1178,1153060608197173405),(1179,9335097462319832473764),(1180,139104932921528),(1181,139104932921560),(1182,69825297104947),(1183,6789217068525882196125),(1184,83019436843078),(1185,1148555359906676919),(1186,572025878461669447),(1187,1148555359906652350),(1188,140203706245310),(1189,14966071388),(1190,8389115933),(1191,141304224751742),(1192,14497276100),(1193,1153061709319880894),(1194,117661570228358),(1195,9445854489603680559238),(1196,14497235037),(1197,990895282651799692),(1198,1044961022799282309),(1199,1237033),(1200,990895282853224595),(1201,335894),(1202,117661570228391),(1203,68725651243059),(1204,855785096552300595),(1205,7674624745369370738828),(1206,6510329873),(1207,9371909852130196578344),(1208,139648446742581),(1209,137454121574547),(1210,572010485097619526),(1211,945853788819996819),(1212,100615851262099),(1213,14765719621),(1214,8389001245),(1215,98966516506685),(1216,1153052362061488304),(1217,136904768676024),(1218,495452589698629654),(1219,140754200305848),(1220,7674638264415596716168),(1221,1121523316177813670),(1222,1013430327178879174),(1223,9150553435095270719608),(1224,896317493198864519),(1225,8117414164280978440349),(1226,38387490413869084560539692),(1227,56631157776422),(1228,8781695141208258961583),(1229,569516195697485668369336287366),(1230,131398552305702),(1231,9445746397715736682656),(1232,9445746394417134690464),(1233,1040455769877504071),(1234,828762948695810071),(1235,1121523316177961144),(1236,8781474434586324025489),(1237,9445872497403912192181),(1238,1040432681274720431),(1239,990907373521223716),(1240,1153060609606852796),(1241,56630687973398),(1242,1044962122310688903),(1243,1153061708313157822),(1244,124806919266468),(1245,127008962560166),(1246,43985028849681),(1247,8191210148874247389329),(1248,1148541614802862225),(1249,1135011021691650204),(1250,1031425481885761669),(1251,77380661434325732129390767),(1252,828762948898250902),(1253,60480052568102),(1254,9408852906269715611798),(1255,828762946816958503),(1256,8191183131675536392342),(1257,77075810226509984157679766),(1258,8117414159882596360325),(1259,56631627399206),(1260,56631627538470),(1261,1139548160517742812),(1262,633902378470018916152197423266),(1263,139104932896952),(1264,139103322177746),(1265,1071984270167023814),(1266,69827377872958),(1267,138550680191037),(1268,9445881505702812680354),(1269,1135033560404377661),(1270,9445881505701738938530),(1271,125355601207437),(1272,139104932864184),(1273,9445746397716005191887),(1274,981897982156251301),(1275,139103322169540),(1276,122601385640006),(1277,14831853662),(1278,14765670469),(1279,614087176374680818892150145181),(1280,563009333827960868),(1281,140754200223928),(1282,1153061709319749822),(1283,139103322177732),(1284,1139540462862303411),(1285,1148545463832068262),(1286,387322213545590788),(1287,9408965480865357799581),(1288,572018182081609791),(1289,1148548761964495031),(1290,118209446625427),(1291,118209647976595),(1292,32947139744651717431099436),(1293,69825498669085),(1294,5369266217),(1295,77078171589914098054824056),(1296,140203236532407),(1297,180231),(1298,1153060607593251003),(1299,887303695062114436),(1300,1153060608130064541),(1301,1117015317564457080),(1302,56627600588807),(1303,62870636594536924620849285),(1304,1144034165945630846),(1305,53199119357155448965890183),(1306,1148557009174143198),(1307,76774722469722402436710526),(1308,16912310332),(1309,8412706204990915739805),(1310,140204712976567),(1311,1153060609606852828),(1312,68725651243067),(1313,1117010915222388856),(1314,69827176046639),(1315,69825296998447),(1316,1116996073828974756),(1317,2751774725),(1318,1153061709319749815),(1319,140204712902839),(1320,4575283472122610548780),(1321,4575283472122811891761),(1322,4575283472122610548785),(1323,2751643655),(1324,1639378441399271473),(1325,1040432131049119889),(1326,140204713033950),(1327,7181475876),(1328,140204712902846),(1329,140204712902763),(1330,9298127387684947132540),(1331,32038858743756181790359570),(1332,8389361709),(1333,1116996073828974629),(1334,8389361723),(1335,84030527453283572449992722),(1336,1153058409375260841),(1337,8523849787),(1338,56631425687559),(1339,56631627227183),(1340,59380540940324),(1341,56631426277455),(1342,9445881511203122577584),(1343,59380540940356),(1344,14610298741270820560972),(1345,55531578957860),(1346,307041169708493860410606272516),(1347,1153058408301519029),(1348,68727664844845),(1349,37480722140567033904218156),(1350,8523702366),(1351,56631627014151),(1352,14765711556),(1353,14765711429),(1354,563005485335814212),(1355,563017030409003053),(1356,8523317307),(1357,1548350),(1358,1026940575633997924),(1359,490947890089598984),(1360,53331616120840),(1361,234202575329607684),(1362,108312969494662),(1363,10847144905045612494854),(1364,110016861820443818581393452),(1365,117661771554950),(1366,105011884277854),(1367,968378385771675814),(1368,972895727079120967),(1369,68726255534157),(1370,1783486482179801134),(1371,120960708337765),(1372,117270416639039205540323372),(1373,9298167939327409668252),(1374,1153061709319774415),(1375,1148557008100040866),(1376,932341890627543180),(1377,131404458352762),(1378,127008023109777),(1379,1837529677708247086),(1380,130298906689604),(1381,1148548762098712766),(1382,1819512527466668073),(1383,1044962122311065775),(1384,9335169493521698947229),(1385,8523218991),(1386,9408979010355669147810),(1387,122060220711062),(1388,4161232925),(1389,314468809981099630207420448812),(1390,76473265944715673285705885),(1391,55530034888709),(1392,56631627382820),(1393,131400163344478),(1394,633901773232535028718374453410),(1395,125358822801540),(1396,5839044627),(1397,6912925715),(1398,1153060608197230779),(1399,6510313551),(1400,136901480063126),(1401,140754199961769),(1402,77380587633839737786450082),(1403,13221019656),(1404,75264081708555524902273188),(1405,1026940575633998021),(1406,1026940576305135822),(1407,1148554809681100897),(1408,77380661366798129219485894),(1409,9445881505701806047394),(1410,77380661294716892325626013),(1411,68727664812061),(1412,14942434715138039472204),(1413,14610393321811267543116),(1414,119688342092277902572355646),(1415,6510329935),(1416,25841275027464),(1417,136903627784388),(1418,16711868612),(1419,16711909591),(1420,140204444549335),(1421,6493974569610130817159),(1422,1148536114828992690),(1423,1148557009912430780),(1424,9408965499558397796542),(1425,68725987065885),(1426,68726724984891),(1427,999917328870326343),(1428,999917328869679127),(1429,7674633752568625479820),(1430,68726725247067),(1431,547231764571016113580596559900),(1432,70126220951332925597876358),(1433,69823657410009289765077124),(1434,69827377872990),(1435,128106796458149),(1436,8117490733720645378193),(1437,140754603188429),(1438,140204444549336),(1439,936844940499099788),(1440,140754603163823),(1441,8412665660499171803277),(1442,131404995559591),(1443,1026922432013565992),(1444,139104932790456),(1445,65289927250955564112724118),(1446,12027736550504988786756),(1447,56631426293839),(1448,56630218186820),(1449,8486475169637499846790),(1450,2990405),(1451,56631426162767),(1452,13355319364),(1453,1049447026616762533),(1454,8412544059460740776068),(1455,62870636653085369849487496),(1456,14765744324),(1457,1044961022799421613),(1458,140204444541112),(1459,9187550532977523703905),(1460,1062977070912282788),(1461,69520245219352135872135336),(1462,140204444524728),(1463,1121526065091354820),(1464,824251100920053800),(1465,972895730301067399),(1466,9187519006128649724039),(1467,1121527164602982497),(1468,1153058409308528824),(1469,1153051262548844593),(1470,1035925232349929606),(1471,1153060608667295932),(1472,1126026915805282482),(1473,8117513251720393040006),(1474,8080525186881019019419),(1475,1153061707239112879),(1476,8302034753247350751377),(1477,60480052543575),(1478,9335065933273747423377),(1479,8301967182757513920662),(1480,1153061709118496990),(1481,9445881514501254799550),(1482,1153061707440578750),(1483,60480052568151),(1484,125908847050885),(1485,1153061708313141438),(1486,140754602811582),(1487,1139548160517439645),(1488,17114833071),(1489,972895731106570390),(1490,88255274414892394825711620),(1491,1148557009912316094),(1492,139104932864210),(1493,14497235149),(1494,990843600907141190),(1495,8389115957),(1496,131398552535110),(1497,4161085457),(1498,140754200355032),(1499,69827377725469),(1500,1153058409308528856),(1501,123709555318980),(1502,1148554809748234456),(1503,3689691126247949647876),(1504,999917878962176135),(1505,999917878962151559),(1506,136904097587335),(1507,8560050449808729710601),(1508,999917328870719623),(1509,136904768757975),(1510,9445746397716005191837),(1511,71335183677961894706487477),(1512,9445746396616225063119),(1513,8191322758109539254407),(1514,77380661308244735987212496),(1515,14765719699),(1516,9408852908469007302810),(1517,77380661366800326631866544),(1518,999919528296767623),(1519,68726725247029),(1520,68723033915428),(1521,7563957791726800871560),(1522,9445795942808591663279),(1523,1117020816129425449),(1524,9445881511201579065520),(1525,69521425955105635693084806),(1526,824256599484973119),(1527,999919528296767638),(1528,70126220762173494038659208),(1529,1148518522240155798),(1530,1148533915738488982),(1531,1139536614907412668),(1532,140204712960220),(1533,1648386740299874343),(1534,140204444549304),(1535,126457663250599),(1536,22542404427784),(1537,262470492369526738817648836612),(1538,140204713017569),(1539,8523224525002509721750),(1540,139104932913336),(1541,1153061709319487599),(1542,572013783833829438),(1543,32040297616812779986280454),(1544,98967322140813),(1545,6789212564924643917876),(1546,103366375415977),(1547,125906363785385),(1548,9408654726442077364369),(1549,1148557008368713906),(1550,1153060607593193645),(1551,9445881522747793481828),(1552,887308094182588581),(1553,584377824689863841435209760933),(1554,1324083581899038729),(1555,10847149439983603220486),(1556,1040457421293019305),(1557,99516138307731),(1558,77380661434355418943291554),(1559,77380587633858430155210914),(1560,563017029805056045),(1561,8560068465856640852101),(1562,51682885648403),(1563,13221101638),(1564,130298906689572),(1565,116010826244260),(1566,1564732),(1567,572010484829134927),(1568,14966988897),(1569,55528357437448),(1570,828762948495523990),(1571,828762948495548566),(1572,9445872504003465158832),(1573,9335097462319832539309),(1574,136351858475049),(1575,15101255876),(1576,59928753053766),(1577,8389484597),(1578,1148554809278390456),(1579,572025879535558743),(1580,2140056527769685770244),(1581,999917328870719511),(1582,70126220951341722831732870),(1583,574474002033391384641664237702),(1584,1121523865061089449),(1585,139104932921569),(1586,10773348927599706152964),(1587,9187541525228378890457),(1588,16846127300),(1589,7674633757517434462344),(1590,1026941675414061188),(1591,12839492372788973019164),(1592,16980386007),(1593,591804859909034297331337461895),(1594,1148555359436914863),(1595,1148557009912447198),(1596,9408852905719624155286),(1597,68727664771117),(1598,999917878961578119),(1599,69826371084375),(1600,314468810017979606455237853228),(1601,262472608284899501992690466820),(1602,15235514564),(1603,6510329933),(1604,1153061709319823535),(1605,1121522215793647785),(1606,139104932520105),(1607,32038674249289996760563716),(1608,31133455624102724029833220),(1609,2576140871672403003661194046357508),(1610,1071983720276615337),(1611,8412679160296561352741),(1612,1134986279256858705),(1613,247606143699950350403966746630),(1614,32038674249289998237229062),(1615,1008926177124515936),(1616,32039854985043494433767428),(1617,8389492795),(1618,8560118009301034123397),(1619,1153060608667254963),(1620,71939646596761015184359593),(1621,69824827506767),(1622,14610298741271156154444),(1623,1648378493358686257),(1624,77078245444448234050519202),(1625,1022421581300023446),(1626,1071983720075411495),(1627,117661570228361),(1628,140203236565158),(1629,454892702644117512),(1630,1071984270166999175),(1631,262474420123940274566078980100),(1632,1040453574143393927),(1633,855785096552554662),(1634,9187514498681939878094),(1635,8560329705973257527431),(1636,454896551270432809),(1637,83020040822866),(1638,60151070112832410555760727),(1639,4827785482278566801817606686490711),(1640,75866884406893704238850142),(1641,3221561349),(1642,7181320242),(1643,71335183677961894102401192),(1644,14462706743492684611590),(1645,55531914371117),(1646,69825498636368),(1647,309517049676330112222100930606),(1648,138546988802140),(1649,262460819671553603842240454660),(1650,855784546461073431),(1651,1153061708313141311),(1652,15053115188926749458508),(1653,8191322751510926254246),(1654,490917101146767368),(1655,3221561380),(1656,1116994424695840936),(1657,140203236565190),(1658,16912310325),(1659,262470492369517728867937476614),(1660,9408870922864898834484),(1661,43985162919943),(1662,104465954168995),(1663,47833319546887),(1664,1157564204535513140),(1665,490918750682685448),(1666,1130533264413204676),(1667,141304224202848),(1668,129757876101316),(1669,747666814557536356),(1670,140203236565031),(1671,89618654216292),(1672,981897982156111924),(1673,855785096552431751),(1674,69827377356839),(1675,981897982156128390),(1676,127005875363985),(1677,1135026966690889852),(1678,1035947774888738918),(1679,125909249401001),(1680,12349513891),(1681,125907236135081),(1682,9445881521098122952866),(1683,140754602934447),(1684,77380661434346623252996258),(1685,1148522920823586978),(1686,77077212210584783945040034),(1687,10847149439983603220503),(1688,7231862353554427674757),(1689,67623992074276),(1690,15053020595190955098181),(1691,633902378433319108630298624204),(1692,1819512527668027438),(1693,756690507694317608),(1694,8412539539365485903972),(1695,563000534983155748),(1696,9445746397716005126301)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2732981,get4 s2732981 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2732981 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34a63268d291099 0x28a45ec87b1179 0x10f43774d438126 0x15e02b80e29a8b) (w 0x351e11f824503c5 0x20e3ad82e50105 0x41403f80e903c5 0x1aea6a4c2e50212)) (q (w 0xbf40f14d4b82c2 0x138c6134d4d8606 0x16da6a8c6971a9f 0xb8c4548d470b0a) (w 0x15a431086230722 0x4c00c4d538bee 0x13046aac00d002e 0x19346a98d290972))) (q (q (w 0x29dc1884d538e6a 0xb340a882688623 0x127e009849e9aaf 0x301a68bc0131a2d) (w 0x61c6894d5984aa 0x34406b870e9ab7 0x7bc0f383149abb 0x35861c183589abf)) (q (w 0xce420c803706b9 0x1aec0ac8d4c806f 0xe0c1b04d639152 0x6140c580828707) (w 0x62e2cb852c8107 0x32be3198caf0619 0x196c6b2c3d709b5 0x353447681e29acf)))) (q (q (q (w 0x35a6522830c91db 0x35ae09f8c070edd 0x14fc682c5631a09 0x1a6448a4d6d947e) (w 0x62428b88009adf 0x35c62a6854b02ee 0x35ce06b80d10fa1 0x14ec62ecc5d0a55)) (q (w 0x1e943e988469aeb 0x35e62a085e89aef 0x7226bdc6510c89 0xef40f18245196e) (w 0x14ec41887c5044e 0xa3c12d85d30522 0x35fe29d85e49afb 0x1cb249bc15d126d))) (q (q (w 0x16042944d8180ce 0x78c46a8a0e9b07 0x3616258879c941f 0x1e726c3c4b11acd) (w 0x1b45194d898972 0x362e32d8a3e9467 0x36362b1853f0a11 0x283a6c7c48f1039)) (q (w 0x19a46564a0f922e 0x18cc2b985289b23 0x365617c88269b27 0x9ec12b815903c5) (w 0x366648b8d9784ea 0x5d2519c2431465 0x11544264d9b800e 0x163e2c786489b3b))))) (q (q (q (q (w 0x35de2b9857d1aed 0x27b25e6c4831799 0xf1c5ac4b039606 0x367e2738d8c96b3) (w 0xd7a6c4c4c11b11 0x3dc6c14da180ce 0xbe46b44da383c6 0x36962b9852c9ad3)) (q (w 0xdaa6d3c1891af9 0x6246ba4da9837a 0x36ae6a688c69aeb 0x1bda6d6c9910631) (w 0x157a6d7c0d101ae 0xc0c14947bd8f7a 0x36ce1ee84de9b63 0x29c26bac0d71ae9))) (q (q (w 0x3ac0814a718a82 0x35fe14c8d7e9b6b 0x1f0a6dbc15b1a99 0x70a5b2c7b916ca) (w 0x36926dcc13b027a 0x8f40f14da58662 0x19b42ab423d8486 0x36f64aa852e9b77)) (q (w 0x36fe6c585cb1b19 0x78a6e0c2c10211 0xa4c2e9825b1b06 0xf744fa4dc39a9a) (w 0x1f1c6b685f907ae 0x20623e3cd8b1b7e 0x36fe2478497149a 0x369a6e2c3d306bd)))) (q (q (q (w 0xb945724da78532 0x130468b4ae58eaa 0xb943124dc78972 0x372e09480a29b93) (w 0x2d9a6e6c13b1b19 0xed426d4dcf95c6 0xf4c4de4dd18776 0x190c1e08a04937b)) (q (w 0x8941484dd38bee 0x24c649881e29bab 0x42e084810b020d 0x14aa6ebc09703c5) (w 0x5846cf4dd9809a 0xa4c0c789309b3f 0x15f42bf8a309263 0x24c66a689309bb7))) (q (q (w 0x18a46eec56b03c5 0x18942e585fb159e 0x378618081e29bbf 0x378e2b581f70b65) (w 0x25524c4c2411311 0x361c2968dc301ae 0x3796172812b031e 0x16046c1821b0b65)) (q (w 0x37a63b881e29bcf 0x236a6f5c5691461 0x78c6a68293044a 0x37b62c28c2c91b7) (w 0x29326f7c2e505da 0x164c6164df19b12 0x14240fa85ba8b27 0x7d42844df399ae)))))) (q (q (q (q (q (w 0x11dc3134df599ae 0x15ac2c944778bf2 0x18c417b89948b27 0xc046954df78c6a) (w 0x37e656485b29a57 0x172c2fd8acf03c5 0xbb42c08de49bf7 0x35340924de585ca)) (q (w 0x2da62988b689bfb 0x373e2e585eb1b9d 0x9a26ffc58b1859 0x4ac26f4e018582) (w 0x1cf66a6873c89bf 0x37a21e6c3cd0999 0x37a6313856f1a9a 0x3472701c4b9093d))) (q (q (w 0x5ec0d44e058972 0xabc177405d80ba 0x36c60c78db09c0f 0x9a22c5c58b1331) (w 0xbc5134e09828a 0x356614a8d58944f 0x312255ec64f1579 0x4b44e04c498cb6)) (q (w 0x134609584d09383 0x2afa6e6c1411b99 0x7b45454abf897e 0x33162198cc49517) (w 0x365a6cccd211b31 0x19346f7427384e6 0x164e2d085929b2f 0x307a2d0cd211181)))) (q (q (q (w 0x16046394c1f8c9a 0x33462e78cd098e7 0x20a67bc33919ed 0x2a3447a40838312) (w 0x2b9629c8ae491eb 0x14145c18007072d 0x173c31385d5080e 0xbac13d848904ea)) (q (w 0x24d649a8a289707 0x34b2514c1291465 0x8946394a33827e 0x34b61728de898e7) (w 0x14826f4c99116e9 0xc1c5b54def89ce 0x95414b864b138e 0x2dae6e38d24938f))) (q (q (w 0x22a2692c30115e9 0x35341454e0b827a 0x18a42fd8ddc9c1b 0x78a6eec2e50c4a) (w 0x34b42e585fb126e 0x384660487a49c1f 0x3612709c5cf0525 0x349c6ee4d85894e)) (q (w 0x35344df88ec9c2b 0x26fe2598d2891db 0x17dc6448d25026d 0x26cc4044e178c9a) (w 0x8cc2fa82de9c33 0x386e189830f045e 0x160c2c2837d13d9 0x163a70ec64b114a))))) (q (q (q (q (w 0x136a2c7c4c10612 0x361426d43d987b2 0x195c5da4e1f8256 0x9ce45482729c43) (w 0x21ec2b58de30c45 0x17dc32681370afa 0x38962e9828c9c47 0x308e2738c2316d1)) (q (w 0x15cc14982f50c6d 0x324295852d0ba6 0x125c45984170662 0x158c24187729c4f) (w 0x1bea714c65b1b9a 0x1d6c70b4e2b81ae 0x22a451281e29c5b 0x1e042be8528944b))) (q (q (w 0x32a2717c13d0282 0x76c2c08733196e 0x5c006831c8e67 0x172c3124ca98026) (w 0x73c1618c9a9c63 0x188c2b589309c67 0x38d662188f49263 0x377271bcde51bbd)) (q (w 0x1c8c3a084891a32 0x25de1f989769c73 0xc3a71dc0cd082d 0x318c3f34e3d8aae) (w 0x319c3bd4e3f8ff6 0x2fda633ce210ac6 0x390629885631846 0x390e2398485093d)))) (q (q (q (w 0x16e2722c3f310e1 0x155c1894e478b02 0x125c6684e49959a 0x17dc3e588409c97) (w 0x189410286208f97 0x25d40984e4b9c96 0x393603083c906aa 0x189a727c4890e69)) (q (w 0x394639e82e50ad6 0x394e09f813d051d 0x21ec24789fb0f95 0x39562fb81371722) (w 0x196c72bc64d0fe5 0x1cf6729873c9cb3 0x492729c0790211 0x39762588e5b812a))) (q (q (w 0x144414c8d6b1af9 0x8040ba4d6b8312 0x1e726bec1c3194a 0x78a72fc473090a) (w 0x62462f421d843a 0x11cc2428d5498bf 0x1d3a731c4891cc3 0x1154244874104d6)) (q (w 0x38e63b38e389ccb 0x17ac7098ac30a51 0x370c2b586270b96 0x14b44188ccc9587) (w 0x20a431882f50ae6 0x333624b8e270b7e 0x389e18e83190f89 0x399e16282d30d4d))))))) (q (q (q (q (q (q (w 0xa2a734ce290f8d 0x15cc17a852f0ba6 0x106c42b88290662 0x369442b4e6b882e) (w 0x37262448dc89b4b 0x6240c28ddd0e75 0x17ac6c94e6d827a 0x32dc2964d938b96)) (q (w 0x359c2d48597038a 0x31222cbc53909b6 0x255457d80111a8e 0x14a429584070afe) (w 0x172c2e685fb0bf2 0x20da2d4c53908f6 0x4b46e187130192 0x39be095873b0e6a))) (q (q (w 0x359c2cb8d9b12a9 0x62e29c84db0316 0x189431082051cde 0x102c29c8e6d0b52) (w 0x13ac23d848f0186 0x1dac71b87428b2f 0x14e47348d9b8f6e 0x165c23d80c30816)) (q (w 0x16e406b8aaa8b2f 0xbb411f85811b86 0x14e46ef8ae51bba 0x1d04555c4890312) (w 0x165c71bc7b50ece 0x333a2cbc0c30816 0x172c2e785eb15c6 0x106a556c5eb155a)))) (q (q (q (w 0x15ac6e180c91b4a 0x1cec39a8aad0c42 0xdf45558d1695c7 0x4ac6c3818b094e) (w 0x18842b4862505da 0x38a4205847b0b52 0x11ec29c8e6d15c6 0x30c2058e370186)) (q (w 0x4b45c6418b8b2e 0x6ac11c87130b2f 0x1cdc3a1814d00d6 0x17e457d840695c7) (w 0x37943c24b8d8b9a 0x5343d84ccf8ea6 0x168c6cd8ccf0f63 0x189431082c10ab2))) (q (q (w 0x12046c384db171a 0x11ec720847b0256 0x123c7208ae3199f 0x345e23d80c30816) (w 0x1cf40c780c91cd5 0xbb43a9878505ca 0x4c00b83169b37 0x3696196832906fa)) (q (w 0x5dc2b48aad0c41 0x12c4253891f1aaa 0x1d0c39b8ae300d6 0x37960c9829095c7) (w 0x11ec7208ae30e75 0x127c6cd848a95c7 0x101c1cc81149b37 0x2e362e68b8d19a2))))) (q (q (q (q (w 0x2bec00b831b080d 0x38a61be8013001a 0x101c3db831f0f0d 0x188416085cd171a) (w 0x366c71485690916 0x333c23d84b1094e 0x11ec72080c30816 0x333e0c78ddc971b)) (q (w 0x361c2e980d71b79 0x75409589ad0e7a 0x2b8a6cdc581031e 0x30c1518d17171a) (w 0x194472873c95c7 0x12246ee8e3903aa 0x1ed43c587670e82 0x30c0c582a315c6))) (q (q (w 0x62e0c48ccc80cb 0x39b42b1823f1af9 0xa7c24487731bba 0x62c29c875b0e76) (w 0x2b8e03280c30a72 0x15642b187770e85 0x10e4204883f063e 0x18ac20587371cca)) (q (w 0x4f46674b8d898a 0x189417a8a9a999f 0x125c6678aad0efe 0x158c3bb87b69537) (w 0x102441f831f0ab2 0x122454d87850872 0x2a6e262840b171a 0x2a6a556c4390805)))) (q (q (q (w 0x1940618ae30546 0x2a6e29c818a80cb 0xd841af83211805 0x1f541d58ab495c7) (w 0xa4255ac41b10ae 0x35c5614b8d809e 0x17446c18c5f05ca 0x14e4244843910e2)) (q (w 0xbb46e14c038312 0x2b0e0c485391586 0x300e3b3840b1805 0x1f9c68bc14d154d) (w 0x26b43328d2d0d2e 0x17342ea83e7006e 0x1ac2048871063e 0x1d9c288840b0872))) (q (q (w 0x300c151878b0912 0x30c32d8d070e82 0xde03280bf018a 0x14a417285950c4d) (w 0x1962e685d11b06 0x4a404145538aa6 0x21c44b680650e3a 0x1d6c29c84c50872)) (q (w 0xbe464940658912 0x4c41f48c7f10fe 0x133464380838792 0x2fc0628497151a) (w 0x20e24b80829807 0x336201bcc03006d 0x3244e74c038cca 0x321401881c4939f)))))) (q (q (q (q (q (w 0x38c62f871100aa 0x8b406480d701a2 0xb0410283151b86 0x14e42d48ddf13b6) (w 0x11ec3ab81890f8e 0x1f1e1c0835c8b53 0x38c0de841306d6 0x126c24e806b15c6)) (q (w 0x15ac4ed4cd98f4e 0x258c064873d19a2 0x1e0c72087a319b2 0x2f406085a90546) (w 0x11ec3cd840b0e72 0xa8c6cd45a9806e 0x16a4668cddd1556 0x1e6c3ab840b08f6))) (q (q (w 0x392c39e45a9806e 0x258c13580c908aa 0x1e6c54d82a30f06 0x16a601b85a90f42) (w 0x288a52bc0cd14ad 0x7942ab4cd9819a 0x33407c873d1202 0x1e0c4b1826b0192)) (q (w 0x1e6c3d38a9b0546 0x3e601b85a91a02 0x292c07180cb0105 0xbd43bf817700d6) (w 0x1e0c70d84cd190e 0x125c07c8a9b0546 0x1e9c30285a91a02 0x20a201bc0370f36)))) (q (q (q (w 0x2ad442b84170432 0x17e41f8892081f3 0x62c3a045a98912 0x255a0c5c4890e76) (w 0x32141da832f000e 0x360c2b485630202 0x2b942c08101847e 0x1d6c39d8ddd0ee6)) (q (w 0x62c32b8af31cda 0xdc29d80c318c6 0x1dfe18f8ac88317 0x37ec2708c850c42) (w 0x38fc0ea8acf10af 0x1d9c63384891bba 0x14dc21b829d0e82 0x17647108c090cae))) (q (q (w 0x255e0c580c3006e 0x2a3426980830999 0x31405f8ab5892e 0x1cdc680c06b1593) (w 0x373c09e818f1b92 0xa7424b80c3199a 0x255c60486570a6e 0x24c20c5c18b006e)) (q (w 0x63c13f828505ca 0x195c6048ccd1b9e 0x24c624b80370a6e 0x1dcc57281850201) (w 0x12246ee85810a6e 0x1dce14e81018cae 0x23a24abc4371c41 0x24c414e4ae5863e))))) (q (q (q (q (w 0x255c3d087570202 0x62c01b85111c22 0x24c617b8acc8203 0x1ac55a4d07861e) (w 0x341e6838314956b 0x1e6c5798ab50f05 0x1ce406080bd0cae 0xdc4ab87a10202)) (q (w 0x27f41ae40378316 0x17dc6448dc88203 0x1f2c6ff8dc88317 0x355255ac5f70912) (w 0x2e4455e8569094a 0x1d3c3a085f7180a 0x12246684d2d9cb2 0x39643c0840b0f86))) (q (q (w 0x334601b80c31a5a 0x2fe42b484a51c51 0x17dc6028b91157a 0x34b42448e5919a2) (w 0x1fca602c0370186 0x34b460287670316 0x301601b8e590186 0x14e40c485531555)) (q (w 0x154e2448a3d0f02 0x17342ea89ad1ca1 0x10e407188710192 0x1e04151848900d6) (w 0x30c3a785530f32 0x28f42058c05098a 0xdc3e14553806e 0x62c39d4aab8aa6)))) (q (q (q (w 0x2e4408d829f111e 0x2aac2fb864d026e 0x2fc208dc5530186 0x1bec64280310056) (w 0x35ac0688d7501ae 0x1ffa14fc53b0532 0x319c0ea8d8310ae 0x247429b8ddd199e)) (q (w 0x1224302840b053e 0x46c3c080c30e9e 0x1dcc604429f806e 0xdc3c0874f053e) (w 0x31da14fc11b0186 0x1dce2c485538982 0x38bc617818b1cc1 0x32243b98537026e))) (q (q (w 0xa7c32585f70186 0x344208dc11b006e 0x12e4260818b890a 0x4dc5c88b41185e) (w 0xa7e2fb87570c9a 0xde08d80370f5e 0x29208dc4730315 0x62e197802f0056)) (q (w 0x35223b9c3e9082d 0x286c54048578252 0x1052447cc87099a 0x268e41486371346) (w 0x1ec2540c08f0149 0x28fc31087e70ab2 0x27f64fe87868f63 0x2b1a4bdc97b0f0d)))))))) (q (q (q (q (q (q (q (w 0xfc42004aab8762 0xeec4aa4ac788e6 0x4409e81410a5e 0x30162988c2297e3) (w 0xf6c2db4c098ac6 0xf4c3934c238e62 0xf9c2e189ae98cf 0xc061808b9c9913)) (q (w 0x34a46938e5f03c6 0x1de459d88a11b12 0xdf41f885d699a3 0x175a696c13f0282) (w 0x7dc2db4d558562 0xb3c39d4d7d8ad6 0x35f61db8d7c9b37 0x4c0f1831b1aa9))) (q (q (w 0x13a41be8017001a 0x2e9c09b8b9d0972 0x38726aacba10bee 0x30bc69683770982) (w 0x2fe43e586251aaa 0x35565d08b3b0bee 0x39822a9c5830aa5 0x35542a984890186)) (q (w 0x17dc1848c2e9b7b 0xa2c0bb89d88613 0x93470086249b9f 0xc0c6ffc2931c26) (w 0x3243a784891bba 0x1e040a680e30186 0x380603589d902ee 0x3692708c3ff0a0d)))) (q (q (q (w 0x35b651f8d6d0bf2 0xffc6d285f9147d 0x158c5bb8b6f0afe 0x14843b74e1b9c42) (w 0x1d6c5b54e1d8282 0x22842fb8511138e 0x23fc71687b8938f 0x271e59d89c71c3a)) (q (w 0x1ec64fe85cd0f61 0x1564203831f0eed 0x189431487778b9a 0x276a3d8c7b10582) (w 0x33242e685c51872 0x27f60a6847b13fa 0xb045bf87770c49 0x23823bbc47b13fa))) (q (q (w 0x1e943e98b9711d6 0x23ae3d187830a8a 0x16da4fec7770ed5 0x35f44524b6b8782) (w 0xbba6bec583185a 0x12945ec82b30b52 0x38de1f8847b0f32 0x38dc3bb8c1f0ffd)) (q (w 0x38de2528b90983f 0x127a60fc56b183d 0x1e6271cca9d0eee 0x2af471fc7ff0eee) (w 0x307e2b48c1f1c72 0x307c23d88411c7d 0x38e671f87ae983f 0x38fe19b8ae5080d))))) (q (q (q (q (w 0x39045fc87991012 0x390623d8a3f0b9a 0x392e2c28c2d0f69 0x1c8a728c4c11a4d) (w 0x8b411c85b707b6 0x37b66f68a249cbf 0x37b2730c47b137d 0x11ec60e8abd1a5a)) (q (w 0x26fa6f6cb3b0bee 0x37b623d8ded0eb6 0xcdc0648db11011 0xc7c03588e901c6) (w 0x49a734c47b080e 0x35346f5809b0962 0x2e44ed89630192 0x1e0423d85cd07e2))) (q (q (w 0x289412a8e6903b6 0x37b43cc87810f86 0x2e623d8c1d126a 0x20246f5c33706b9) (w 0xf5c2c385b10a62 0x1734203831f1b4a 0x21243c08a2500d6 0x2fe42758c1d0c0a)) (q (w 0x11ec51f85f90ac6 0x106c4d289d89bdb 0x2e846ee49a5866e 0x1e843b380c30e82) (w 0x39a47258a249cd3 0x1e82725c7670f96 0xedc5c84e698186 0x6dc53c85b90fd2)))) (q (q (q (w 0x156413c81430376 0x9cc57a885b04ae 0x1d9c2fb8e511152 0x121464f41b78b06) (w 0x2f940f141bb88e6 0x172c2fd89371a8e 0x38a249bc53f0ac6 0x2f963ac883f0ad2)) (q (w 0x2f641598d2703c5 0x1f2c42f83f1094a 0x11ec59d8e2908f6 0x114c1598b849cdb) (w 0x276c312856b094e 0x2e1623d85f907e2 0x14e42b98b971011 0x351c737cc490b6e))) (q (q (w 0x15a41ee89db0bf6 0x39b43ff8b851462 0x4e46364b8588f6 0x11ec1b883f10f86) (w 0x15a41ee8e6e98db 0x39843ff8c6d1462 0x11ec60e8a25047e 0x359c095897098db)) (q (w 0x11ec55e87af0962 0x205422187d49acf 0x1c2c38286b3037a 0xc94190857b0e06) (w 0xcdc27a8aeb108e 0x1ffc409880909c6 0x16e42ac8539137e 0x82c11f85870b6e)))))) (q (q (q (q (q (w 0x30741eb839f144a 0x26fc55e8780937f 0xbba4dfc47b1ace 0x276c31282b30ad6) (w 0x11ec2fc83f108a6 0x24de49b8d6c85df 0x16340c883470a5d 0x16361f48ca08323)) (q (w 0x175a55ec29513b9 0x2f3a6b3c2750c3a 0x277c432877b0b96 0x2f3e29e8563147e) (w 0x281a6b6c5cd13c1 0x138c23d883f0efe 0x1ddc3c7477f886e 0x1dfe21b8e210efe))) (q (q (w 0xf9c1eb8d8f09a9 0x10dc23d8ba917ca 0x2f941eb8bd0940f 0x14f46314ba988f6) (w 0x2f961be831a97a3 0x29e41908cdb14a1 0x138c0a688af1992 0x398660e8a249b1f)) (q (w 0x37865ce8e511bc1 0x1c0c0bc8a7b0af5 0x19944ec8b97103a 0x33242e380b30046) (w 0x29e42ac885b0582 0x18ac0a681d9115e 0x302c5cb4e6d89c6 0x39b43c28c0b860e)))) (q (q (q (w 0x39be25c8a9c9cdb 0x39b43db8a4d0982 0x12243a24e6d9676 0x332416082cf0c4a) (w 0x35f442d4e718f1e 0x13dc1f885591a3a 0x53412685c51836 0x1e3c3b78e710f72)) (q (w 0x306e59d85f709d2 0x15ac2448c2d1b35 0x17dc160885b0c4a 0x2b34020866c9afb) (w 0x171c12782510046 0x53452f8cc90f0e 0x366c51e87849b37 0x2fc417a8d7d061a))) (q (q (w 0x306c5c881370afa 0x28f673685f70816 0x1dac3fa8e550f6d 0x28f67368a3d0fce) (w 0x306e3238d271a49 0x34726bec4c11c09 0x349c2398af50602 0x1dbc3d28d7d1a52)) (q (w 0xa7a180cb3b0bee 0x2e442be8bf11c2e 0x302c3cd429f8602 0x30b46e38c1a8603) (w 0x2e5a57ac8a10bee 0x34b257acaf50ae6 0x2bd43ad8a4d0982 0x28f459d85f70602))))) (q (q (q (q (w 0x28f42fb840b053e 0x1d646e98a9c853f 0x1e8c450843910f6 0x28f414f876b0f6e) (w 0xa7e2ec840b1676 0x171c1f485751b1d 0x2382180c81d172e 0x15cc2ac85b1078e)) (q (w 0x53419b8b9714f2 0x355c64e4a3d8f32 0x306e54785c71817 0x2e5c416881d0aee) (w 0x30b63438a8d13b2 0x151451e84970602 0x28f62ec86050a22 0x28f413180371011))) (q (q (w 0x98c01b878e9afb 0xa7c51e8d7d1a02 0x18bc6cd830c947b 0x1d041808b97059e) (w 0x1fcc01b84890fd2 0x181451e878b0f62 0xa42180c263053e 0x32441482f50546)) (q (w 0x20b440e87b702ee 0x125c13185d9132e 0x1ec401b87f48f63 0x98c18087e70ffe) (w 0x9040134301853e 0x117c26747b183aa 0x8bc189445f879e 0x286c36888029053)))) (q (q (q (w 0x28f640e88f49007 0x2b6c680c3e90be6 0x24c05580551886 0x4a46ee820b0482) (w 0x115438d88030e72 0x321c1e383c907a6 0x1e9c3ab84cd0996 0x1e0c3d784970d0e)) (q (w 0x13dc1a888a29afb 0xc5454581e709fa 0x289410586851cce 0xf2422a86d1183a) (w 0x286c22f84cd0996 0x1e644b787370d0e 0x102c30287530f22 0x2e5c52d88089147))) (q (q (w 0x289410582410af6 0x1acc3988c1d0e06 0xf241e9845508b2 0x1e0440984cd0996) (w 0x3040de4a2588be 0x12441b5806b01c6 0x1f0c22f8a25092a 0x24d445188130e9e)) (q (w 0x20fc00d8396944b 0x33406580050812 0x200c21c806b01c6 0x133426583c908aa) (w 0x125c2ec840b190e 0x289424b8a8d0d0e 0xc046be89351146 0x18c6214803853e))))))) (q (q (q (q (q (q (w 0x1a60348c0080c7 0x33462189011c91 0x1e2c3f5806b01c6 0x289617b8ad89147) (w 0x24d43a088a39146 0xa7c40187a10fe6 0x399c18a48038602 0x3984566820b14b7)) (q (w 0x286c1e484550da2 0x1a1c64384cd0996 0x1ffc49a84970e86 0x1fdc3b5878d0f46) (w 0xa7c18088030fce 0x2e747288d24853f 0x138c5a743018bee 0x2a2c1328a789007))) (q (q (w 0x39bc6944265862a 0x296a180c76b0602 0x295c4804a5b959a 0x296e3438a5b1803) (w 0xbdc317819f0f9d 0x67e2718315061e 0x67c692c9011ccd 0x296c24d849d03b2)) (q (w 0x20a617c8828833f 0x9e0548203004d 0x324694c1771c25 0x20b44cb82f50f0a) (w 0x21244b7878f0c6a 0x23a26bec5eb0816 0x38164048d8f866e 0xc541e3822d0b6d)))) (q (q (q (w 0x18c42b98e17899a 0x35f47028e49892e 0x98c6048407063e 0x158c5fc84eb0c0a) (w 0xb0451f85eb0b9a 0x8e46114d7d90ca 0x36942c38315045a 0x1ebc3c08e61080e)) (q (w 0x158c27586051092 0x28fc2fc85cd17f2 0x35f472488650582 0x28fc43285eb0582) (w 0x191451848498ac6 0x308c2c189709847 0xbd424783c70b6e 0xc3c26584cf045a))) (q (q (w 0x158c30e82c1062a 0x115424284730912 0x216c4b8461d9092 0x212424485630c3a) (w 0x1876424845504d6 0xc3c11682f517b5 0x1ebc6888583062a 0x385a5edc2c10ac6)) (q (w 0x22a42c2830f0fbe 0xb042b18a3106fa 0x160c3c088a88fbf 0x239c2db4c238b0e) (w 0x308c6bec315045a 0x11542b18bdb0fbe 0x1874160848508e6 0xf3c34247df9092))))) (q (q (q (q (w 0xb1426584cf0922 0x161c4098d7d05a6 0xe7c0b381e30416 0x1d3c51887af04f2) (w 0x2bb442d85cf0f02 0x11542b187df1362 0x212424284730912 0x212422a826b0c3a)) (q (w 0x9040f1461d853e 0x212618f8d8e8fbf 0x98c6048e3f0fd1 0x28fc2e6861d0f16) (w 0x397c18a485b853e 0x101c6d28bdb8b0e 0x17e442d87a11152 0xa7c2b18a3f0b9a))) (q (q (w 0xb0430e878b0ece 0x1e84061874090b7 0x30245ed88a89813 0xb0442d84890376) (w 0x1e2c3b3829f0ac6 0x17143fc485b8c3a 0x1fa419b8b8b0a36 0xc5472f85730afe)) (q (w 0x1fe63a08563059e 0xbd43da8d5d0525 0x6940bb831317b7 0x59c0f185871cbe) (w 0x1e8413c814302d6 0x173c24481bb0ff2 0x216c4d88aed10ca 0x158c30e87670f16)))) (q (q (q (w 0x3404368429f853e 0x13346438557187e 0x125c18a8233061e 0x286c61f86d08c3b) (w 0x8cc2ab84cd190e 0x1fe624b8315061e 0x30fc42dc0c10261 0x302650d8c87099a)) (q (w 0x102c326879912de 0x131414f8c238f22 0x17cc1668a3c9a03 0xd4427e4a3d87d2) (w 0xb7c0f781f31afb 0x30fc3438791147a 0x22cc43f82f9099a 0x324a0f7c78d07d2))) (q (q (w 0x35f2649c0cb018a 0x1e0c1758a490286 0x7bc18a8a8b1926 0x31fc34387370bb2) (w 0x105c459887f05f2 0x133461f86e907d2 0x9ac6808791190e 0x19344b786050f32)) (q (w 0x1e3420584c5053e 0x28ec5a1810883df 0x11a635a84689517 0x16454246b59506) (w 0x13f202cc1bd01c6 0xc940a7805f14aa 0x1332541c13114ab 0xd5471a4b43987e)))))) (q (q (q (q (q (w 0x2a344094c3f903a 0xf2402c836a9927 0x133464984590182 0x258a02ccc870996) (w 0x1ec2680c36b037a 0x117c68047b18126 0x12446bec8130182 0x193402c8497092a)) (q (w 0x7bc262829f0c0a 0x7bc3028a8280b3 0x131414f864d1926 0xdc12a8db09507) (w 0x1d3c3e181291a92 0x30fc39888090f02 0x32420a896d103a 0x110420b84cb08aa))) (q (q (w 0x13341f480590996 0x131414f864d1506 0x27fa541cb0f03de 0x2a0a4ffc48905d6) (w 0x29546804a83990e 0x53456887ae94ab 0xe0427e4c3f8286 0x30fc35a84cf070a)) (q (w 0x1244409874f14aa 0x19345418497092a 0x131414f85d90c0a 0x2b6a02cc05903de) (w 0x2d0c16988291436 0x2d0a35ac4970ff2 0x8cc47a47f9892e 0x1fe4041881d19a6)))) (q (q (q (w 0x125c20b80cb099a 0x1fe451e861c8107 0x1a4392461d892e 0x27fc52481290286) (w 0x11a430e87a305d6 0x125c2ec86050996 0x1ffc35a87430ff2 0x1fdc262829f0c9a)) (q (w 0xc520f7c05903de 0xcba169c2d30466 0x321c0f7461d80f2 0xa7c32687ff092e) (w 0x133a02cc059098a 0x8642bc41ef8716 0x198436045798c62 0xf9c1d9835c8d6b))) (q (q (w 0x106a1d9c81d066e 0x207419b85c31a5e 0x124422c84ca947b 0x324c1e4885a94ab) (w 0x321c2668a550c9a 0x38a42dc4c5053e 0x35f46114a83837a 0x125424b8a550c9a)) (q (w 0x216e262829f10b6 0x1e3c29881930a59 0x10e4421881d0de2 0xcc44bc84c50816) (w 0x105c20a85730192 0x1ba43c283e918fe 0x1cdc32687990ff2 0xa7c2ec86050f22))))) (q (q (q (q (w 0x2d0e22a8059098a 0x133430283c908d1 0xc5a611cc93190e 0x39144218da50322) (w 0x1d3c204885709ce 0x20c39888091a1e 0x133427583d3103a 0x324c2658455190e)) (q (w 0x13142ec840b0872 0x308c1f484410876 0xa7c5a1864d0996 0x321c42d8059098a) (w 0x25ba02cc4cd0996 0x131414f840b0c9a 0x2bdc204408380b2 0x10e403580e30826))) (q (q (w 0x122426285d90816 0x20c24b864d0e9e 0x131414f885b00b2 0x20e009831a80b3) (w 0xfa434b86d918dd 0x20b20c8c81d147a 0x1afc48a44418192 0x28f42df83e90d32)) (q (w 0x399a36cca8d103a 0x4dc400485b948e 0x218c39541379026 0x2e5c400472b8476) (w 0x85449648638a96 0x218c5cb89d90d66 0x291e11685ba925b 0xb042678b7b0629)))) (q (q (q (w 0x2fe432689b108aa 0xc9a5a1c5630bee 0x2dee1af8359003e 0x3724496845f0e75) (w 0x349c3db875b0f72 0x17dc3268b91149a 0x2d0e29f8b42949b 0xe1c5bd86c31959)) (q (w 0x24b2611c4cf06b2 0xc3a2a8c3370aa2 0x2fc3384c3f859e 0xd5420d4c6f818a) (w 0x19a422f8cad099a 0x3852680c01d017a 0x22f44544d0f8c9a 0x22f612a829505d2))) (q (q (w 0x35262e1840d0a29 0x20a6bec2951705 0xac425c85d7001a 0x374c2c28d2d03c6) (w 0x25cc17a8a050c86 0x1f2c16084e9061e 0x193459d884d17f2 0x642041c5f7006e)) (q (w 0x1640ce86050186 0x120c8c4cb099a 0x7401d8d0107d6 0xac607184170836) (w 0x11540c880830f35 0x3143364a058996 0x372664386d89a03 0x28140c887af033a))))))))) (q (q (q (q (q (q (q (q (w 0x1154041419180b2 0xdc0c887b90996 0x13347268ac88107 0x1e940418809190e) (w 0x20e01b81911002 0x64606280bf1029 0x125c2478bf91499 0x11540418491092a)) (q (w 0x35245fd8518940b 0x6442e1840d149b 0x646359836b0e06 0x125c50284cf079e) (w 0x298c0418491092a 0x308a502c083091e 0x125424b83370aa2 0x125c40980370922))) (q (q (w 0x204c0c883cf0106 0x124424a8497140a 0x293c3d741918106 0x125c24781910f36) (w 0x293c40441918106 0x123c24b81910f72 0x36a2041c0370106 0x29e427a8b4f004a)) (q (w 0x193452a830109c6 0x24d442085591aa6 0x20c3268b3b1686 0x321c13182b100b2) (w 0x64604184cb08aa 0x1dd43dd88bd1099 0x16426584550322 0x1b643e141918106)))) (q (q (q (w 0x1640ce8191190e 0x21e470582908603 0xa54160830f05ea 0x3241808551982a) (w 0x1640c88c930562 0x1eda0c8c08304c6 0x193459d8b4315ea 0xc063ad80590106)) (q (w 0x13d40a1831f10f9 0x138c313855914f2 0xc3c17a8cfc8db3 0x210614a82c1117a) (w 0x20c180887d982a 0x344715430180b2 0x1f0c09c8551117b 0x1640c884970602))) (q (q (w 0x38b404141918106 0x24d2180c1910f72 0x102c604873b00ca 0x1eec04180590bb2) (w 0xc043e181910f72 0x20c71687c280cb 0x19424b81910f72 0xc06420884c80cb)) (q (w 0x35643a28c091011 0xc0464982b10192 0x644265845504c6 0x16404180651afa) (w 0x202445e8d588563 0x4e4158849710fa 0x644041805900ca 0x1962398d1080b3))))) (q (q (q (q (w 0x20e730823f1c8d 0x353443c8d5b1a79 0x64614a8c1d1cc2 0x174c71281af0525) (w 0x1e143bb87b68563 0x1643da865b0f36 0x154602c87b48603 0x1ee439d819f0f6d)) (q (w 0x24d405c87850f76 0x82c18085510cb6 0x154423d865b1cc2 0x36920cfc75b0602) (w 0x38fc3dc43019b0e 0x158c4ed85cd0f0a 0x67e2a8847b033e 0xf5419382390295))) (q (q (w 0x1acc48a86df0d86 0x52e1ae835f0702 0x32822a8c49d0936 0x26cc24d80cd0182) (w 0xf9c7328cab103a 0xe0418f84050812 0x1ac57588e106ba 0x176420583370872)) (q (w 0x3964326878b0fd6 0x24c236fc059053e 0x210618783151202 0x26ba43ec12913fd) (w 0x292436c81430b9a 0x1fa236cc4e30bb2 0xc3a36fc0590dbe 0xb0460f8c2d0c5e)))) (q (q (q (w 0x1e345cb87830cb6 0x15ac2e78e0c9263 0x5dc4988b7f0c4a 0x1d4c3c7878d13b2) (w 0x1764151865b08f6 0x52a498c6df033e 0x20742e183e916ae 0xcdc03588e10aa2)) (q (w 0x1643bb8c1f0fee 0xbdc453414b8cb6 0x8b4192830d1022 0x2bac4eb8c4311d2) (w 0x1f4c3d188eb00d6 0x1764302814b0f4e 0x1b7c498865b00b2 0x1ddc3fa414b8582))) (q (q (w 0x11024d7c65b0f4a 0x1ac1eb88db0aa2 0x27f43fb8a9d066e 0x110632d80590eee) (w 0x23ac0f1821b1c19 0x17e471c84410eae 0x15a42b585cf0bf6 0x52c5bf885f0c4a)) (q (w 0x11ec2a28931135e 0x67c2ec82a30cb6 0x4b438c414b8dbe 0x36941ae8d8700ce) (w 0x1e3c19b8407063e 0x11ec6c585f90b9a 0x210409587448883 0x21244008cff1b0e)))))) (q (q (q (q (q (w 0x1104203831f1b4a 0x390416085cd0bf2 0x11ec0a58bf71b16 0x1c620a5c6df0cb6) (w 0x16e44d483c71b42 0xc5416086d88883 0x15cc0bb8441045a 0x398419b8b9713b2)) (q (w 0x11ec3a9878f0f1a 0x1b7c0cf814b0cb6 0x21a2220c5d90a8a 0xc945ab88a70ce2) (w 0x7644ec88631886 0x1ad22a8c38109c6 0x3040718327019a 0x23841c085510e86))) (q (q (w 0xcdc0358aeb1b1e 0x2b8c69a88e88aa3 0x127424d8413037a 0x82c52d80e30162) (w 0x1d14730806b0182 0x1544400876f0fea 0x24d423d84410172 0x110636f814b0cb6)) (q (w 0x384c2c3821b0b6d 0x1d4c5b88e611a9a 0x33fc4204551983a 0x154442488010e8a) (w 0xc7c1968da507ae 0xb042e685f9080e 0x158c5fb8d8b1bda 0x67c0a589350882)))) (q (q (q (w 0x52e36f865b08f6 0x38c19381bd0d8d 0xfc4491419f8182 0x154606b82928883) (w 0x1ad65cb862f1059 0x29fc1ac838514a1 0x196c4df8c6c8db3 0x17dc59d8d2c8dbf)) (q (w 0x34bc35a48498f02 0xbba431c4e3066e 0x39a2177c65b0b52 0x12240dd8741036e) (w 0x1f9c72c87f31c96 0x18433241b780b2 0x18bc54786970766 0x2bac5cb86b510c6))) (q (q (w 0xece2ec840b0872 0x18c419f85c11815 0xbe417b89cb108e 0x106c60d841490d3) (w 0x21e413948eb8a26 0x1d9c14a81391aba 0xece0ce83b29247 0x1e841d980c31cc9)) (q (w 0x1ed431582f51246 0x77469743b380b2 0x100c1f389b3151e 0x24c619b84e30036) (w 0xa4c36c81e51a99 0x100c20485d5063e 0x126c0bb89311aba 0x2e5c60689d90aea))))) (q (q (q (q (w 0x102c21c833715d6 0x1b663da87670bb2 0x355c54780cb191d 0x1a1c49e888d0aee) (w 0x1b6231bc0c50c6e 0xecc02c819d0c0a 0x248c1818d628db3 0x399436c488d8ece)) (q (w 0xecc44687a1187e 0x1f9c0db862b0f6a 0x98c5c241b780b2 0x1b7c408865b137e) (w 0x26fc02c86051092 0xece0a581b70cb6 0x20ec1f58d571b75 0xe2413246d9882e))) (q (q (w 0x34e40a884f914f2 0x104433685c90aae 0x146419f86d90196 0x2a34434862d11d6) (w 0x54617c82f709c6 0x542132c62f172d 0x18da0a8c265018a 0x32440714265951a)) (q (w 0x99c3e7462d80ce 0xc4c1878a770586 0x99424e849b09c6 0x7720a8c60502a2) (w 0x2bac35a8863151e 0x9960308ade83bb 0x7760ce833703ba 0x18b431bc02306b9)))) (q (q (q (w 0x165c38d862d80ce 0x30344ec8577091e 0x1ad627187d3172e 0xb1435d81430f9d) (w 0x1c74189830f0582 0x126c2cb862d0e26 0x27642bb8575091e 0x24d419b8b97181a)) (q (w 0x138c23d865b0d6a 0xecc0ce815103ba 0x19920a8c14b036e 0x28f40668697018a) (w 0x8da0eecaeb105a 0x1c940668c9d059a 0x18bc2cb89850a36 0x1fdc19b81dd091e))) (q (q (w 0x6420eec2f905ee 0x2a7209cc76b0272 0x4ac24082ef1b0e 0x30fc6068743091e) (w 0x1edc09c87a303ba 0x11ec32d83b302a2 0x4e60a5819d036e 0x546066833f0835)) (q (w 0x92a0c8c3eb1869 0x26120dbc33715d6 0x362a0eec0cd067e 0x92e6e6847b126e) (w 0xb162c18de31c0d 0x3632125c65b0495 0x31cc5c581b909c2 0x25c43c822b0ae6))))))) (q (q (q (q (q (q (w 0x14fc707823f0606 0x1c3c6ae81870816 0x102c21c8e451086 0x1ed424487670bb2) (w 0x164061874100b2 0xece44687b4867f 0xcfe02c833f0f42 0x1a6a2cbc24f1c65)) (q (w 0x92c19f462d9202 0x343a09cc14b0272 0x1dbc06187450966 0x16409c87e908f6) (w 0x1ee219fc1391012 0x217c19f87a5157a 0x1dbc0a588090c9e 0x4e402c87e908f6))) (q (q (w 0xbbc2408e28867f 0x98c06280f9091e 0x11ec0958d870cb6 0x347425382ee8d6b) (w 0x32470989db0ad2 0x361c0c083030d6a 0x11ec3b7865b1bba 0x30c3a2812b04c6)) (q (w 0x1643f4833f0f72 0x31aa177c1390296 0x1c9c02a83e3025a 0x196c730883701c6) (w 0x9ca19fc47b0ede 0x3243dc8295188e 0xbbc3d2833f0ede 0x16409c87e90296)))) (q (q (q (w 0x4e43f4814b0496 0x2594294414b80b2 0xa7a139cc850a4e 0x1f9c45180591cae) (w 0x1a439142ef80b2 0x27fc56881290286 0x1e2c01b82ef0e82 0xbbe02c814b0bb2)) (q (w 0xbba19fc0370295 0xbbe19f80590766 0x2e6177865b0171 0xb0442080cd01c5) (w 0x1cec4d583b380d6 0x176415087850f76 0x25541eb88e28d6b 0x32141608397000e))) (q (q (w 0x2b3c6ef852d13b6 0x196c23d840b1bf6 0x1c621cbc18f0b02 0x36c44d480c9106e) (w 0x46411546bb831e 0x4660c78db10606 0xbd414981110455 0x46426d4111861e)) (q (w 0x168c2d282c10222 0x160432d89db0c4a 0x224c35d4111831e 0x2d6c52482c111d2) (w 0x14bc2038331063e 0xe5c08885cb0b9a 0x17647308581031e 0x1ad412a814b183a))))) (q (q (q (q (w 0x11ec32d89350172 0x2922088c33f05de 0x1dd43a987350766 0x176405c81110276) (w 0xcfc177865b126a 0x4460c985508173 0x4660ef81db1cc1 0x1ccc65b82710389)) (q (w 0x351c2c083d70a5a 0x3dc29c8e610106 0x20e32d8c1d0232 0x440a08c5f0eb5) (w 0x1604718852883bf 0x3dc0ef8e610106 0x14e432d8c1d0232 0xbbc23d814b0816))) (q (q (w 0x330a041c0b9067e 0x29aa05cc189052a 0x18b46d88aa71152 0x176407180c9019a) (w 0x3de12a806b0a22 0x2b445cf85050811 0x3dc3a0848905d6 0x1ed412a88970b9a)) (q (w 0x139c2ec840b0872 0xa7c3b3814b0106 0x16602c878b067e 0x20c02c8d9f067d) (w 0x158c6f340598296 0x22a432d84e70a62 0x16419f80830296 0x20c02c847b17ee)))) (q (q (q (w 0x1a44632831481ef 0x18b448082c1154e 0x30407180cd04f2 0x1d4c568806b0e6a) (w 0x176407b813f0276 0xcfc13184eb0a22 0x164125814b0106 0x2cec6f840598106)) (q (w 0x1643df80590107 0x19ac35540f79b7a 0x37243cc414b8476 0x77e205878f12de) (w 0xf241e789751229 0x3140bd84cd0cd2 0x1f0c4ec8497017e 0xa7e19b87b70f76))) (q (q (w 0x3804546858d1165 0xcdc26683c9079e 0x27640bd80c5017e 0xcfe1e7835e85df) (w 0x12444098669122a 0x5ec1778497092a 0xcdc4ec80bf018a 0x384c31242ef80d6)) (q (w 0x47403880fb031a 0x9044c485ab167e 0x4a46ee83030126 0x30c3a183978912) (w 0xf1c1e980c90e4a 0x1ffc24b84cd01c6 0x1ac14f82ef0ed6 0x19b434d8d16853f)))))) (q (q (q (q (q (w 0x2fc06280f9019a 0x1fd4404849700d6 0x37fa0efc1df053e 0x1d9c6ee830311ca) (w 0x12244ec8177029a 0x1ed403580c30e82 0x77c3f487e70f16 0x220443840f781ee)) (q (w 0x38c3a581770192 0xa8c03580c313b2 0x1fec3ca84390f7e 0x3dc02c840b0cae) (w 0x77c32b880483bf 0x19207bc0f700b2 0x195c59d8d550aa6 0x77e1f4841480cb))) (q (q (w 0xa7e06081bd06d6 0x32438d83970e72 0xf1c1e483cf07a6 0x1ebc24b84cd01c6) (w 0x1643d5865700ca 0x1e0c03587570f4e 0x3dc3d087d30f36 0x1e543bf878c80cb)) (q (w 0x281a07bc65b00b2 0x1ddc3fd42ef8cb6 0x16432d80f705de 0x19643bf40f780ca) (w 0x16407b88050fea 0xbbc3d240f780ca 0x16403280f70f56 0x3de02c8cd080cb)))) (q (q (q (w 0xbbe1e7829f01c5 0x1efc6df84cd0792 0x202c3ca874b00d6 0x24d419b80590fde) (w 0x271c3cc439780ca 0xa5c12a89a48767 0x1e341d984970f0a 0x23944e443b38f16)) (q (w 0xfec6b3452f9cc2 0xa5c54382550a5e 0x271c3e1878107f7 0xa7c39d452f80d6) (w 0xf3c1e480e30f76 0x1ac19b8497099a 0x14bc07180c915e2 0x1ac032893509d2))) (q (q (w 0x1d9c1fd87b48a5f 0xecc03584e90a5e 0x1d2a1cbc065072e 0xf4c396887d053e) (w 0x38c26683c9079e 0x1e5440c849700d6 0x195c32687ef1016 0x1641cb833700ca)) (q (w 0x230406480f8872f 0x23fc40484970182 0x1fa43b787b9052e 0x16440289350e8a) (w 0x201432b839700ca 0x236a1cbc059072e 0x38c06488e1078e 0x9543bc8c1d0232))))) (q (q (q (q (w 0x1efc02c833700d6 0x1942a2839708f6 0x19602c88050f2a 0xe5c03284371751) (w 0xdc032c3970cb6 0x36c44fd8e608233 0x95403580e30192 0x3dc40c84970f7e)) (q (w 0x46402c87950ef2 0x3de02c87ef00ca 0xda08ccd1910ad 0xece032839784c6) (w 0x4a41fdc96d0e59 0x16424482eb1516 0x399c187452f892e 0x286c36885571052))) (q (q (w 0xb4c66e83c9079e 0x202c297874b0a8b 0x1eac02c88190f2a 0x1fbc07b864d0766) (w 0x151439d40f780b2 0x14dc01b88cd0f76 0x233449a87850cae 0x195c0328537006e)) (q (w 0x14dc01b88cd0f6a 0xece07b865700ca 0x23341d989c70f85 0x3dc32b8537006e) (w 0x255c03240f780ca 0x23946d843b381ee 0x1e543df806b04aa 0x16423d87791cc2)))) (q (q (q (w 0x3dc1d98065006e 0x69a032c0f70cb6 0x50c03583691a1a 0x1e9c05c87911492) (w 0x203c51c88610582 0x204c2a78549026e 0x242a09bc5d91002 0x2adc3fb8d0b0502)) (q (w 0xb5c3d384550e8e 0x28e443d88610d06 0x195451a8647101e 0x153c3ba85490afa) (w 0xa0640984ab1002 0x4da297c2950385 0x204c14087eb060e 0xda209bc7bb0fba))) (q (q (w 0x3543c886eb138a 0x21ec4e981330172 0x1fac12a87751252 0xa063ee829718aa) (w 0x340098017165d 0x100c5d584b50856 0x4d438a83ef0866 0x20ac57d458d8186)) (q (w 0x100c5d5832d08ea 0x1d1c1f78433080a 0x35406e86eb0186 0x1f7414087a70b1a) (w 0x2cf2140c8130f76 0x4dc405458d8a6e 0x297a09bc8010502 0x10744404281829a)))))))) (q (q (q (q (q (q (w 0xcc40bb8cea883b 0x15342a585150a2e 0x1eea2d1c4ab0f76 0x1ad63ee85a581b6) (w 0x240c58382e9101d 0x274c48581670e8e 0x188a35dc54f0eea 0x1d1c31e856f05ca)) (q (w 0x30c217887b060a 0xcc40bb841d0522 0x33d42fb85150a2e 0x152c3ba86bb0f4e) (w 0x214220ec8130a9a 0x29e40a687911ae2 0x272a31ec7bb0a92 0x95414786bb82ee))) (q (q (w 0x10743fb863d0f4e 0x1fac3dd854b0d6a 0x1f7440981370b46 0xcc40bb8b4a883b) (w 0x15342a585150a2e 0x1f743dd841d01b6 0x164c58f441d826e 0x1baa2c9c8cd13ba)) (q (w 0x168e009800d002e 0x38a140c2810fed 0x59c035887b19ca 0x95414a82790f22) (w 0x145c0bb8cf50f4e 0x11541608ab70fee 0x152440789070c22 0x15342a5854f0eea)))) (q (q (q (w 0x1eec3ee8813083a 0xb046ce441d826e 0x29fc4d887f68c7b 0x18f426783510c9a) (w 0x152c28a85f70a92 0x204c20e82c10a9a 0x29fc3fb463d826e 0x133422a8351147e)) (q (w 0x1934530848f0996 0x145431e830f05ea 0x17dc2a6854b0a92 0x107609b8813083a) (w 0xcc40bb8bf518f1 0x15342a585150a2e 0x145231ec7eb0f76 0x109a35ac54d0a96))) (q (q (w 0x18f236cc3ef0862 0x204c3ee841d0b4a 0x152c28b4137826e 0x10c4438441d8a9a) (w 0x1696061874707de 0x200231ec57f13c5 0x1b6419883430a2a 0x1b7e3ee854d0a96)) (q (w 0x5dc035830b0351 0x9542a382930f22 0x1e9c06d830b85ea 0x15244f2861118a6) (w 0x1eec3ee854b0a9e 0x10ba2a3c80f026e 0x11fc2d14713869e 0x196c730446f88de))))) (q (q (q (q (w 0x18cc17a8293031e 0x9542a5854f0eea 0x5dc48482928b47 0x153c2d18801083a) (w 0x11bc06d82550a96 0x10742d287a6883b 0x151c3dd87dd026e 0x10763ee84ad0dbe)) (q (w 0x11be06a80dd0dd5 0x14c46258dfb0bad 0x1dd428a880109ce 0x151e12a854d0a96) (w 0xcc4217848f1925 0x36c31583ef0a8e 0x95442c846e8a8f 0x1aec400446f852a))) (q (q (w 0xa542378c07051e 0x151c3fb83690f22 0x1f743f582550a96 0x27941858a3888df) (w 0x152c237880f01b6 0x2b0c400430b8fba 0x203c3a384890d6a 0x10bc43080c30662)) (q (w 0x15246b882930baa 0x153c31982f50eea 0x324c06d848f0a96 0x1224548446f8c56) (w 0x338406187470a8f 0x23841ae84c7063e 0x1536035862b1926 0x1e442a6833115ad)))) (q (q (q (w 0x324c24780db08de 0xc2c3d387eb0c56 0x1eec09b87dd083a 0xc2e32b8e1a826f) (w 0x19a220ec54b108d 0x19743f8446f818a 0x153e1c4855e8a9b 0x2d5c1d185c30829)) (q (w 0x108c4c889548b47 0x14a4295828f0afe 0x38c594835e8b4b 0x4fc0a085d68d77) (w 0x1c5602882928dbf 0x6aa392c0590ec5 0x534035891f041a 0x147628e84e88357))) (q (q (w 0x16da39ac7490c65 0x7fc66b476b877a 0x11d4220476f8a12 0x16241a185268883) (w 0x37406a83168eeb 0x1dfe00e80e28eef 0x32022cdc2330b35 0x1a8a408c2d5058e)) (q (w 0x32e2415ca6914da 0x100241dccf300a2 0xb64704484988f2 0x5ac4dc895c90b3) (w 0x218e07682f290bf 0xdaa179c2b305e5 0x9ac643886988ae 0xbec2f68695092e)))))) (q (q (q (q (q (w 0x21e61d8869f0d72 0x38c01c803b0a31 0xc6c2134039951e 0x19745da487d8632) (w 0x223622a8a909103 0xc941ab8aa301c5 0x225e271803909f2 0x142a451c65f0b75)) (q (w 0x150c63048db8a66 0x38c06485a091c7 0x23fe1228d4c91d7 0x15c42da4909994a) (w 0x4f40a0852a8ae3 0x12ec25a8d109217 0x24c602c879e9247 0x52453c81ed0349))) (q (q (w 0x6962b18b688293 0x317236fc3ef0dbd 0x24de0a0813d0022 0x113a49ec3871ac1) (w 0x17dc36f49578716 0x25d62558a3492cb 0x185a4c8c5fd1a59 0x14224d2c40908aa)) (q (w 0x26924d5c1410276 0x2d424d2c31f09e6 0x12f41be49af96ae 0x17dc32689b09373) (w 0x4ec2b1850c937f 0xea434241418282 0x26e625b89b8938f 0x1c5a4e9c34f0db1)))) (q (q (q (w 0x160c3894717891e 0x1c4e32286470b9a 0x1c1a4edc3b5069d 0x2c09f8015155e) (w 0x277617a813d0022 0x26424f1c2790ead 0x2cb24c8c37706e2 0x12ac1a649fb88ae)) (q (w 0x27fe690875693fb 0x4fc16082d113c5 0x11b426c49e38276 0x274a503c4a3140b) (w 0x2fca4e9c3770946 0x11f43544a3581b6 0xfa424d8e3a949f 0x30c05f84650cda))) (q (q (w 0x2552371c6e3018a 0x36c4764a5b9ba2 0x29ae218840094c7 0x264a412c4371049) (w 0x264e103850d03fa 0x62207c40f0999 0x101a54ec47d0186 0x128c5e04ab788fa)) (q (w 0x10662df8418957b 0x1842437c86f01c5 0x8d616e82351a06 0x1992561cbcf0765) (w 0x1fb41884ac9817e 0x79c671431189c6 0xc3c15687cf0346 0x138c0018311062a))))) (q (q (q (q (w 0x54c0d086d48347 0x19ac2f6870b0d16 0xaa400182df0762 0x138c3f688f08007) (w 0xc30484f68343 0xaa466d81a105be 0x172466a84450346 0x138c07180bf0166)) (q (w 0x2eac59b84048007 0xaa64b38cc88347 0xc54187820f05f5 0xa3a156c5f10c16) (w 0x16c0db42df917a 0x22f46d542fb80c2 0x57c0ac87c30f02 0x1e62188c8190f5e))) (q (q (w 0x2304304c0c912c6 0x9c63e182710f02 0x182e21b865d0bcd 0x1f0a36ac5eb160d) (w 0x9543e148f1852e 0xd0c31e496784ea 0x2b4604780a68c7b 0x2b7e398895b0e9d)) (q (w 0x7540fa82010771 0x259c47887ae83eb 0x20643d7831104e2 0xc4632e88dc84e3) (w 0x19741dcc53d11b9 0xc4281817291e3 0x102423e897092cf 0x98c32e88dd12ce)))) (q (q (w 0xb4469f4ae3886e 0x30c3a784891036 0x2bee22a814315eb 0x102257ac45515e9) (w 0x10943984b078062 0xb443a781090252 0x1dec40d87990186 0x5cc0b681fd03fe)) (w 0x20641318afb160e 0x15f7 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,255046176974984318072972820499),(2,234202574994063364),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(19,515044718533180521813973803150),(27,139103724535895),(28,56631627628551),(32,391858250309730311),(43,1476534279),(44,16979533911),(46,56628070391815),(47,55528558764037),(49,55528357437445),(50,139103523110999),(52,2751758353),(57,11275468937),(58,15302590611),(65,9445881522749135315064),(68,108313439240333),(76,8191286718314249896071),(91,1121523314164293729),(92,1040435979809628329),(123,1139536065084063831),(124,4685932413567103057924),(126,8523726907),(128,120960372490248),(133,990895282651848844),(135,1004423675800428684),(136,1040435979809603719),(138,1004423673720004748),(139,68725987041367),(140,76473081477279883321385105),(141,1139532215585505332),(152,32040002613045330979684356),(153,1121500773102297223),(154,136904097587350),(155,876630),(156,1139537157682946135),(160,139103590449315),(164,463926289976598566),(165,32038674262801896899411984),(168,56631157776391),(169,10773132750418941878276),(170,10773348923201055662084),(171,10773348927599370608644),(182,810742502202318980),(183,1026919682631073957),(184,1026915284316102788),(185,1026919682362613892),(186,1026919682631049348),(190,1324083581899038726),(191,1324114368627269638),(197,68916446482411162749247630),(200,6308945939),(202,819750800968704134),(203,68726725271643),(204,1035923583082487942),(205,1035927981531652230),(207,3689740669695564161032),(208,6913040431),(209,128107601871013),(210,139103724937380),(213,55528894357545),(214,12282208403),(216,69827377856572),(217,126457663250575),(219,3800470679779090153476),(221,1139533865859792992),(222,224855966539780),(223,1652879341253935148),(233,4649056922773817245740),(236,463926292795170823),(238,60480052453383),(239,51683154124870),(240,68726724976693),(241,102266259734690),(247,59929893929037),(250,9445877007603427811493),(253,1153052362061512877),(259,1067474069577007261),(270,860289795288826018),(282,37783433071195672006500360),(283,4026900497),(286,837766848812695697),(293,139103590686889),(297,1819486138784964626),(304,837769598330101906),(306,6778568709),(309,69825498677335),(310,1148538315999994054),(312,1144005023518097460),(313,71939646596773111691591876),(320,125351506649129),(323,990912327162527901),(335,262471701295346353446756524055),(340,4612140932571314167849),(341,1819488887564034066),(342,1432213959125983325),(344,8375677594009993519254),(349,124258908332187),(350,14966907031),(354,5192928284427981484696330325885084),(357,68725651234845),(361,3020234781),(365,562979093835186205),(367,76773578771604677193662590),(370,1139514621251829917),(375,2150175606767665287958805602344968),(377,1135011021490192539),(381,463924643527720969),(383,6510207044),(384,76473007712841931343569056),(388,9445881522747256332450),(389,1139547610426417249),(392,16712007905),(395,887298196832829572),(396,896305396087570564),(397,950348591616016516),(398,124804368744580),(407,125358017388676),(415,53331481903112),(421,126458200178887),(422,123709958054038),(423,126457663250566),(433,1576329145255452749),(436,1026920227353051177),(437,1837526928123871308),(439,923326993851793540),(441,14811038588914363713847305),(442,932334193106534532),(444,88255311515560969450618884),(445,986377388634980484),(446,119860593524899),(449,51132458631176),(457,1153060607324987597),(459,139103723774005),(470,38387453479846891496267846),(472,1842030525603495980),(473,1139547610224590935),(476,140754200338657),(486,53332622827537),(488,68725986926609),(492,77379554490089513927573649),(502,1787978535861379090),(509,1116971880478941278),(519,436896998181437463),(524,67625804152854),(526,58830785126470),(530,4026867729),(544,17114554525),(551,32040076413534073967443996),(552,9261251928781256573075),(559,6510190621),(564,37480611536681379444654108),(567,218256615030790),(571,1139540462795194525),(576,9445746397714998100125),(581,1153060606586618013),(591,981897982156013608),(616,123709488234653),(617,6510190600),(619,2535563674272304291895293711007748),(623,9445746396616225063069),(626,32040297805993104481304652),(628,15436906723),(630,4501496501875354673202),(632,32039854985043496782577668),(654,128108407316679),(655,131407277514886),(656,140204444541154),(657,38085074455495893823635532),(663,70124449861227770748911780),(674,4685950429614880137245),(675,139102650925213),(678,1157563659410440288),(679,1639370194458026028),(680,855784546461073543),(681,140204713124047),(682,123709958054071),(683,1819524075560099884),(687,1639370194458083372),(688,1639378441399271468),(696,623993719446414914264226988204),(700,110621398517228527652814911),(701,1648386740299874350),(709,9408884439714383716527),(710,140204444541144),(711,140204511453359),(712,1144045712428351662),(713,633902378470289132129839653026),(715,3689614556259667820550),(717,8388976681),(720,101167352160406),(721,463918595811434566),(722,574474002033404895991241785510),(724,139103120875677),(725,7674638256168252850309),(727,55531914207237),(752,68723436593188),(762,69825297096763),(769,1144052860663316666),(771,37782953708079925550268453),(772,139649252253822),(773,16711950520),(774,1148544913740587177),(778,4612235513113438953532),(782,8412634140247971733645),(790,19797352454),(795,4697686021),(796,9482775003198496850098),(797,1157563659545428159),(798,1044962122512654543),(816,213856219611140),(817,2751774756),(818,216055242866692),(819,140203706269883),(820,218254266122244),(821,1751958533056086060),(822,222652312633348),(823,3318039),(824,224851335888900),(825,945855437886111891),(826,3318031),(827,3252501),(828,6510116881),(829,3318037),(830,3350805),(831,463924643528048680),(832,3252503),(833,8389484636),(834,32039854985043497118449708),(835,8523595835),(838,3219749),(839,3252517),(841,3350821),(842,69827176439887),(844,3252519),(846,3350823),(847,1769972931565568044),(848,1787960941393371154),(849,1783483730447679532),(850,1769946542883889170),(851,1819512527466643500),(852,15101296855),(855,3350833),(856,1751958535203831884),(857,1769972933713313868),(858,7181492294),(859,1148555359436914878),(861,999917328869752840),(862,3350847),(863,572024229798355023),(865,3252549),(866,3318085),(869,3252551),(870,91816603738182),(872,1824016129241759820),(873,216060880781411),(874,137997098688541),(875,1751969531729395758),(876,123709958054086),(877,3219821),(878,32040076400018327283007504),(879,16778977443),(880,3318097),(881,122408425141372623522463797),(882,549710667369995814319500083332),(883,1148541614803321039),(884,307041169708493862060008505372),(885,80273342496875),(887,38085074460002242498510924),(888,756685010740740136),(890,1026900988382969956),(891,1134987379439861884),(893,1143994578694602878),(896,963850593599782998),(899,100065357119620),(902,1035908187637710950),(903,1008886589873487968),(904,810728206269186100),(905,633902377621617324592161013894),(906,7342659925882862485639),(907,972895731105652807),(911,657604719426961424),(914,139102583545977),(917,432889683618571360500447750384354515550224),(921,574474001590633498625774551209),(922,572017632728301606),(926,1040432681274671254),(932,67627347927078),(936,1837528577726980174),(938,127006881996969),(940,16980336856),(942,981902380337037398),(943,8449581671041633067068),(944,1148555906038276252),(946,9408974512256620175567),(948,2535563673064669888497507639869484),(949,9445795929614452318384),(950,76170591772475986719899784),(951,71335183677961894102368397),(952,9224227824150620070045),(953,51683154124822),(954,9408884439714182652111),(955,7932987261437885997188),(957,9335174023513095176360),(959,180229),(963,454900949786730537),(969,37480611536681379444654089),(974,1117012568181407864),(980,8389402701),(984,7674764365205163180177),(990,32947139744644019507281964),(994,8560329705973257527465),(995,44535388880904),(996,9445804950009323200717),(997,1153061709319733421),(998,68726255394893),(999,250093509938992619872183500836),(1000,1116972980930379896),(1001,1035926876180766772),(1002,1787980734951243780),(1007,837766849014022289),(1014,56631426015279),(1020,69825498636367),(1025,56631627620431),(1030,2150185511497016057568175887368198),(1032,314474552821487180410968842286),(1034,15089900570890291265540),(1038,56631157776466),(1039,463924093772251215),(1040,828761848849604741),(1041,855785096552554646),(1042,140204444491960),(1043,69827377741886),(1044,8523210793),(1045,1783494179029745710),(1046,56631157776406),(1047,68725987065933),(1048,1071984270166614182),(1049,1153061708313116883),(1050,14765744344),(1051,180241),(1052,1013432525396541492),(1053,140203236565127),(1054,16846127320),(1055,1153060608667255000),(1056,4685950409270827917318),(1057,125908847100037),(1058,1067452076055625780),(1059,60480052568134),(1060,1013428677508702404),(1061,1135011022027194523),(1062,140204712886460),(1063,9445881510652762488994),(1064,1148519072331514006),(1065,1148519072331612310),(1066,1013428677844287638),(1067,9335043388883439165585),(1068,562979093835259945),(1069,122106193731505510513254429),(1070,69825901322327),(1071,1044961019980849285),(1072,68727664902197),(1073,9298010288047657279635),(1074,1153060608197492924),(1075,1148549309102653602),(1076,123315045764145496264917068),(1077,103366442524819),(1078,1153060607526084765),(1079,310776963470000134),(1080,139102718148765),(1081,62870636653085369849487502),(1082,1153060607593390268),(1083,8781695141206178586793),(1084,309517049934625054503653982252),(1085,1148522920622260386),(1086,67103352950414751847989380),(1087,69825498669118),(1088,136904701649112),(1089,77380587521269540660576461),(1090,140204712927420),(1091,1144045712428294318),(1092,9445804950007913750725),(1093,436901396898955332),(1094,14430011485),(1095,14610393321811267534877),(1096,55528894308390),(1097,1450044),(1098,69827377725500),(1099,3800484187280242933788),(1100,1017933926403367090),(1101,9298019301845659697308),(1102,1652879343401680972),(1103,33551602663466231273193518),(1104,140204712566957),(1105,628949711434256938917141545136),(1106,1153061709319880926),(1107,262474420308376188456381071364),(1108,1139514621721690274),(1109,14094467165),(1110,138548935098421),(1111,463926291520200745),(1112,101167352160420),(1113,572010484829143110),(1114,139102919516317),(1115,130300517498933),(1116,4027015219),(1117,9224389965823309422628),(1118,1144014920800567422),(1119,454917442998018089),(1120,828762948898144406),(1121,1126024165750956215),(1122,572010484829044758),(1123,75262642858011976906588310),(1124,69827377856604),(1125,77380034150470326601253037),(1126,1153058409375260853),(1127,140754200363223),(1128,77380550686333686760734924),(1129,11073355817),(1130,1148555905367113890),(1131,8389042224),(1132,120411020517526),(1133,9187519006130528878756),(1134,140754200363233),(1135,12215091253),(1136,5369282601),(1137,136903694672041),(1138,1237000),(1139,14026547292),(1140,4698177577),(1141,101167352160264),(1142,549700692145365843807141281937),(1143,4021845109566949605384),(1144,16711983329),(1145,1017933926738911410),(1146,4686022489958167199788),(1147,563017029805252677),(1148,69827176153135),(1149,441403896880578610),(1150,1071986469256175665),(1151,860288146021359778),(1152,27179327494),(1153,846777897297813668),(1154,3221561382),(1155,16912310364),(1156,574461911225529116873083601029),(1157,127558852591779),(1158,136901480063140),(1159,6510313489),(1160,2576175538225075449395465706487852),(1161,563009333827764284),(1162,1783483732595425356),(1163,851279847053607069),(1164,1121498024188903464),(1165,1143993478645817425),(1166,141303955308668),(1167,454892702174330888),(1168,9224371956933029675165),(1169,9408843898519966613556),(1170,1139538264443338916),(1171,92370050818182),(1172,101167217918125),(1173,14831853585),(1174,569490503035076979502994800716),(1175,1121499673590669476),(1176,1139528365549494324),(1177,11275468809),(1178,140754468380829),(1179,127558852722851),(1180,139104932921528),(1181,139104932921560),(1182,6241755206),(1183,6789217068525882196125),(1184,83019436843078),(1185,1148555359906676919),(1186,572025878461669447),(1187,1148555359906652350),(1188,140203706245310),(1189,14966071388),(1190,8389115933),(1191,141304224751742),(1192,14497276100),(1193,1153061709319880894),(1194,117661570228358),(1195,32947139726638968994381852),(1196,14497235037),(1197,990895282651799692),(1198,1044961022799282309),(1199,1237033),(1200,990895282853224595),(1201,335894),(1202,140204712845475),(1203,1049447027153633445),(1204,855785096552300595),(1205,7674624745369370738828),(1206,6510329873),(1207,9371909852130196578344),(1208,139648446742581),(1209,137454121574547),(1210,1148557009174143191),(1211,97867072192659),(1212,100615851262099),(1213,8117540225481078906921),(1214,8389001245),(1215,98966516506685),(1216,1153052362061488304),(1217,136904768676024),(1218,495452589698629654),(1219,140754200305848),(1220,936844940499099784),(1221,1121523316177813670),(1222,1013430327178879174),(1223,9150553435095270719608),(1224,17114554531),(1225,69219342092158518741434525),(1226,38387490413869084560539692),(1227,56631157776422),(1228,8781695141208258961583),(1229,569516195697485668369336287366),(1230,131398552305702),(1231,9445746397715736682656),(1232,9445746394417134690464),(1233,69823804758733514997424190),(1234,7969556445325915815973),(1235,1121523316177961144),(1236,8781474434586324025489),(1237,129757943210147),(1238,1040432681274720431),(1239,56631426146372),(1240,1153060609606852796),(1241,56630687973398),(1242,1044962122310688903),(1243,1153061708313157822),(1244,122609976574115),(1245,127008962560166),(1246,53330877685777),(1247,140204712960188),(1248,140202833838225),(1249,1135011021691650204),(1250,1031425481885761669),(1251,262472003637472711597468532780),(1252,828762948898250902),(1253,60480052568102),(1254,9408852906269715611798),(1255,828762940978290711),(1256,8191183131675536392342),(1257,1035951624051941510),(1258,8117414159882596360325),(1259,56631627399206),(1260,56631627538470),(1261,126457864577158),(1262,14429741119),(1263,139104932896952),(1264,139103322177746),(1265,10939768893),(1266,69827377872958),(1267,138550680191037),(1268,9445881505702812680354),(1269,1135033560404377661),(1270,9445881505701738938530),(1271,125355601207437),(1272,139104932864184),(1273,9445746397716005191887),(1274,981897982156251301),(1275,139103322169540),(1276,122601385640006),(1277,68726725288027),(1278,140202833797270),(1279,12349366324),(1280,563009333827960868),(1281,140754200223928),(1282,9445746397715938082976),(1283,9445746396066469306528),(1284,1139540462862303411),(1285,1148545463832068262),(1286,387322213545590788),(1287,9408654724793481052317),(1288,572018182081609791),(1289,1148548761964495031),(1290,118209446625427),(1291,118209647976595),(1292,32947139744651717431099436),(1293,69825498669085),(1294,5369266217),(1295,77078171589914098054824056),(1296,140203236532407),(1297,180231),(1298,8523309085),(1299,108313439338637),(1300,779215654804922503),(1301,1117015317564457080),(1302,56627600588807),(1303,62870636594536924620849285),(1304,1144034165945630846),(1305,9408839381174900383916),(1306,1148536114761842854),(1307,76774722469722402436710526),(1308,16912310332),(1309,8412706204990915739805),(1310,1324114921604702248),(1311,1153060609606852828),(1312,68725651243067),(1313,1117010915222388856),(1314,69827176046639),(1315,1153051262549884977),(1316,1116996073828974756),(1317,2751774725),(1318,7423673906959867135798915797467206),(1319,15101255837),(1320,4575283472122610548780),(1321,4575283472122811891761),(1322,53332421566493),(1323,5838807047),(1324,1639378441399271473),(1325,77379554481079015601078406),(1326,140204713033950),(1327,7181475876),(1328,140204712902846),(1329,549710363957796167558135783569),(1330,9298127387684947132540),(1331,32038858743756181790359570),(1332,8389361709),(1333,1013430876867543236),(1334,8389361723),(1335,84030527453283572449992722),(1336,1153058409173934249),(1337,8523849787),(1338,56631425687559),(1339,56631627227183),(1340,59380540940324),(1341,56631426277455),(1342,9445881511203122577584),(1343,59380540940356),(1344,7674566190327542120583),(1345,224855966416900),(1346,307041169708493860410606272516),(1347,1153058408301519029),(1348,68727664844845),(1349,68916889132202542184530077),(1350,8523702366),(1351,56631627014151),(1352,14765711556),(1353,14765711429),(1354,563005485335814212),(1355,563017030409003053),(1356,8523317307),(1357,8523220013702877814871),(1358,8302030208960289603637),(1359,490947890089598984),(1360,53331616120840),(1361,234202575329607684),(1362,108312969494662),(1363,10847144905045612494854),(1364,110016861820443818581393452),(1365,33551602663459632861003820),(1366,1117015867655897298),(1367,968378385771675814),(1368,972895727079120967),(1369,68726255534157),(1370,77380661434351570652512413),(1371,123709152592029),(1372,117270416639039205540323372),(1373,9298167939327409668252),(1374,8302021240249378291847),(1375,1148557007630278818),(1376,932341890627543180),(1377,9445872513348978147415),(1378,127008023109777),(1379,139102919524548),(1380,216057591676932),(1381,1148548762098712766),(1382,1819512527466668073),(1383,1044962122311065775),(1384,7674638247921580048519),(1385,8523218991),(1386,9408979010355669147810),(1387,122060220711062),(1388,4161232925),(1389,314468809981099630207420448812),(1390,76473265944715673285705885),(1391,76774906959675089012097040),(1392,56631627382820),(1393,76775977037479946159636533),(1394,13221019689),(1395,125358822801540),(1396,5839044627),(1397,6912925715),(1398,1153060608197230779),(1399,6510313551),(1400,136901480063126),(1401,140754199961769),(1402,1144035809843126308),(1403,13221019656),(1404,75264081708555524902273188),(1405,76774759295664250684375093),(1406,1026940576305135822),(1407,1148554809681100897),(1408,77380661366798129219485894),(1409,1153061707238965410),(1410,77380661294716892325626013),(1411,120960775921797),(1412,14942434715138039472204),(1413,14610393321811267543116),(1414,119688342092277902572355646),(1415,6510329935),(1416,25841275027464),(1417,136903627784388),(1418,16711868612),(1419,16711909591),(1420,140204444549335),(1421,6493974569610130817159),(1422,1148536114828992690),(1424,9408965499558397796542),(1425,68725987065885),(1426,68726724984891),(1427,999917328870326343),(1428,999917328869679127),(1429,7674633752568625479820),(1432,70126220951332925597876358),(1433,69823657410009289765077124),(1434,69827377872990),(1436,8117490733720645378193),(1437,140754603188429),(1438,140204444549336),(1439,936844940499099788),(1440,140754603163823),(1442,131404995559591),(1443,1026922432013565992),(1444,139104932790456),(1446,12027736550504988786756),(1447,56631426293839),(1449,8486475169637499846790),(1450,2990405),(1451,56631426162767),(1452,14027382852),(1454,8412544059460740776068),(1455,62870636653085369849487496),(1456,14765744324),(1457,1044961022799421613),(1458,1121497474499854438),(1459,9187550532977523703905),(1460,129757876101284),(1461,9445795937860856701104),(1462,140204444524728),(1463,1121526065091354820),(1464,824251100920053800),(1465,972895730301067399),(1466,9187519006128649724039),(1467,1121527164602982497),(1468,1153058409308528824),(1469,1459221260218761286),(1470,1035925232349929606),(1472,1126026915805282482),(1473,139100570427549),(1475,1153061707239112879),(1476,8302034753247350751377),(1477,60480052543575),(1478,7342659926432953974919),(1479,8301967182757513920662),(1480,1153061709118496990),(1481,9445881514501254799550),(1482,1153061707440578750),(1483,60480052568151),(1484,125908847050885),(1485,1153061708313141438),(1486,140754602811582),(1487,1139548160517439645),(1488,17114833071),(1489,972895731106570390),(1490,88255274414892394825711620),(1491,1148557009912316094),(1493,14497235149),(1494,990843600907141190),(1495,8389115957),(1496,131398552535110),(1497,4161085457),(1498,140754200355032),(1499,69827377725469),(1500,1153058409308528856),(1501,123709555318980),(1502,1148554809748234456),(1503,3689691126247949647876),(1504,999917878962176135),(1505,999917878962151559),(1506,136904097587335),(1507,8560050449808729710601),(1508,999917328870719623),(1509,136904768757975),(1510,9445872500154973225117),(1511,9445872513349582553256),(1512,139104932896993),(1513,8191322758109539254407),(1514,77380661308244735987212496),(1515,14765719699),(1516,9408852908469007302810),(1517,8264943077023875334207),(1518,999919528296767623),(1519,68726725247029),(1520,68723033915428),(1521,7563957791726800871560),(1522,65894242622850078675615876),(1523,1117020816129425449),(1524,9445881511201579065520),(1525,69521425955105635693084806),(1526,824256599484973119),(1527,999919528296767638),(1528,1071983719874216099),(1529,1148518522240155798),(1531,1139536614907412668),(1532,140204712960220),(1533,1648386740299874343),(1534,140204444549304),(1535,126457663250599),(1536,222656943431709),(1537,30829121195326570865147908),(1538,8707903660211597377704),(1542,572013783833829438),(1543,32040297616812779986280454),(1544,98967322140813),(1545,6789212564924643917876),(1546,103366375415977),(1547,125906363785385),(1548,9408654726442077364369),(1552,887308094182588581),(1554,1324083581899038729),(1555,10847149439983603220486),(1556,1040457421293019305),(1557,99516138307731),(1559,77380587633858430155210914),(1560,563017029805056045),(1561,8560068465856640852101),(1563,13221101638),(1564,130298906689572),(1565,116010826244260),(1566,1564732),(1568,14966988897),(1569,55528357437448),(1570,828762948495523990),(1571,828762948495548566),(1572,1139538264174731440),(1574,136351858475049),(1575,15101255876),(1576,59928753053766),(1577,8389484597),(1579,572025879535558743),(1580,2140056527769685770244),(1581,999917328870719511),(1583,70126220951341721758015622),(1584,1121523865061089449),(1585,139104932921569),(1586,10773348927599706152964),(1587,1035907085978312785),(1588,16846127300),(1591,27447959558),(1592,16980386007),(1593,8818507533770757832839),(1594,1148555359436914863),(1595,1148557009912447198),(1597,68727664771117),(1598,999917878961578119),(1599,69826371084375),(1600,314468810017979606455237853228),(1601,262472608284899501992690466820),(1602,15235514564),(1603,6510329933),(1604,120953057730596),(1605,1121522215793647785),(1606,139104932520105),(1607,32038674249289996760563716),(1610,1071983720276615337),(1611,8412679160296561352741),(1612,1134986279256858705),(1613,247606143699950350403966746630),(1614,32038674249289998237229062),(1615,1008926177124515936),(1616,32039854985043494433767428),(1617,8389492795),(1619,1153060608667254963),(1620,124809201172684),(1622,14610298741271156154444),(1623,110621398517228526578942012),(1624,77078245444448234050519202),(1625,1022421581300023446),(1626,1071983720075411495),(1628,140203236565158),(1629,454892702644117512),(1630,1071984270166999175),(1631,262474420123940274566078980100),(1632,1040453574143393927),(1634,1121522765952377038),(1635,8560329705973257527431),(1636,454896551270432809),(1637,83020040822866),(1638,70126220757660545743331415),(1639,77380587548290036698243229),(1641,3221561349),(1642,7181320242),(1643,71335183677961894102401192),(1644,712711),(1645,55531914371117),(1647,309517049676330112222100930606),(1650,855784546461073431),(1651,1153061708313141311),(1652,15053115188926749458508),(1654,490917101146767368),(1655,3221561380),(1656,1116994424695840936),(1657,140203236565190),(1658,16912310325),(1659,32039855025575894637199399),(1660,9408870922864898834484),(1661,43985162919943),(1663,47833319546887),(1664,222654661541894),(1666,1139548710005153988),(1667,1819524075560075305),(1668,129757876101316),(1671,9408979010358152020125),(1672,981897982156111924),(1673,855785096552431751),(1674,69827377356839),(1677,1135026966690889852),(1678,1035947774888738918),(1679,125909249401001),(1681,125907236135081),(1682,477415098693165062),(1683,140754602934447),(1684,1130507972356784167),(1685,140200551743650),(1687,10847149439983603220503),(1688,7231862353554427674757),(1689,67623992074276),(1691,633902378433319108630298624204),(1692,1819512527668027438),(1693,756690507694317608),(1695,563000534983155748),(1696,9445746397716005126301),(1697,6494042131851214160008),(1698,38085074460002242699837516),(1701,1031427681043259561),(1702,105015642783906),(1703,10847149441632870662150),(1704,14462711280079942778886),(1708,1040432131384615062),(1709,855785096552456327),(1710,1008906931979452512),(1711,368677),(1714,9445746397716005118112),(1716,69827176136751),(1717,9187518997881305768086),(1718,139105067081944),(1719,1328620170231005260),(1721,1116993323036344440),(1722,75264155684703895750516887),(1723,9408915936865638080564),(1724,1121522215793655977),(1725,1148555360644874430),(1727,1153058409308151977),(1728,136349106503689),(1729,1044962122311000230),(1730,1117016417612955768),(1731,1139534415548506272),(1732,1148554259388268664),(1733,1139548160047980764),(1734,1139536614974103716),(1735,56630687858729),(1736,262472608284899501991146864644),(1737,9261310487120478986302),(1738,69827377741871),(1739,9408978992213727133853),(1740,828761848916811933),(1741,3726634149045816664105),(1745,70126220951326327857029282),(1746,125908712800453),(1747,75264155630643656852258966),(1749,9187302802008508219542),(1750,60150848751903525773131908),(1751,1135007721545826428),(1752,1040432131183337622),(1753,9445746396616225038496),(1754,990912325283455116),(1755,7047480487808664354949),(1756,1044936280432255139),(1760,990879889488969789),(1761,70126220757663846895992982),(1762,53331011706888),(1763,140202699489462),(1765,6493961058811382956168),(1767,57430765657770606170251351),(1769,1153061709319626942),(1770,8818399452329718177942),(1771,837764099563708551),(1772,8560329705973257265287),(1773,1076487319165960318),(1774,9445872497402972487837),(1776,1153061706232332450),(1778,8523251547150365147271),(1780,75264155698198201958285447),(1781,56630687858696),(1783,140204444541157),(1785,633896635297792662644333117608),(1786,71335183677961894102442152),(1787,38387896242240906133602348),(1788,77380034150447230279761988),(1789,76473819401112416920371362),(1790,67102135271651103980306574),(1793,9408843893572164190248),(1800,8707908163813708112089),(1801,1130507972356915350),(1804,9371981886633819127830),(1806,140204443983974),(1807,633900261816956547207403905144),(1808,139104932913368),(1809,9408979015856448528546),(1810,1022421581367271574),(1811,574474000446768720772995268740),(1812,1026941675950948556),(1815,127558852305022),(1819,9445881521098727366875),(1822,1819524075560075308),(1825,1139532215585407016),(1826,139102717714579),(1831,139103053307932),(1832,140754602811567),(1833,8117414157133615865989),(1837,8191286718314249896081),(1838,8301967182756507205777),(1840,9445872497403442348194),(1841,139103053660188),(1843,1819512527667970077),(1845,571983915489803958286568579094)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2732981 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x321258fc53d03e9 0x2c7c2ed850715ea 0x176e100814316de 0x20245b380eb1bb5) (w 0x30c3a787f31b1e 0x259c27f8329020e 0x7fc2ed831f07fe 0x2b8c131816d03fa)) (q (w 0x30c3a784330fca 0xf6c05245db8f32 0x10943988129012a 0xfc42838565001a) (w 0x14f41968407190a 0x30c3a782d115ea 0x206c244877a92cf 0x176c014802d12ce))) (q (q (w 0x50c061874f04c6 0x1db400645db8f32 0x1cc44ad8475090e 0x7f401482d1084a) (w 0x3dc0b781731036 0x30c3a785db13de 0x10cc3f28ae304c6 0x159428340f78f32)) (q (w 0x2bea2edc53d02df 0xa2a07bc81901ee 0xb7e3c082df1b6e 0x106a4adcaf30f85) (w 0x36437d4967892a 0xc45894ae381a6 0x2eac5184afb87de 0x2b8c09a84bd096e)))) (q (q (q (w 0x2c4e21983ef15f6 0x9a40c3824d05bd 0x206c4bc82d10df6 0xa64061894f0e9e) (w 0xb7e3e188bd0286 0x206c3a784890215 0x42e16082d1059e 0x171c14581891c31)) (q (w 0x3240858269049a 0x1f0c14c8d4d118e 0x1f9416f802d02b6 0x256c0a187811626) (w 0x3de40c827101ee 0x28c2085c4bd1b49 0x12a42518da51092 0xeec6d2427187de))) (q (q (w 0xfbc599842b0892 0x149c1e08426859f 0x10140188ae285bf 0x9243cc484987de) (w 0xef41ae85b500d6 0xf1c247842d0662 0x11cc6d284cf0996 0xc7c33c873108aa)) (q (w 0x256e32f85b0929f 0x2c4e1de83c10859 0x2c7e39883db12b5 0x2ac61ac8ab10991) (w 0x1b940458c7d014d 0x11240ea82410452 0x2c4c4fa859108ea 0x253c55883c712b6))))) (q (q (q (q (w 0x176426286790e62 0x1154282831f1756 0x212416780f70346 0xfbc20284030062) (w 0x9c41a641a38f02 0x68e42481a30fe6 0x16c03080af0cd1 0x10ec0578ca08453)) (q (w 0x16c03083c9079e 0xd741ac89f50df6 0x10bc19883430692 0x9c6018831f1026) (w 0xc7c372cb2706b9 0x10ec6b7484987de 0x146c4fa820b02fa 0x16d42b983bd110e))) (q (q (w 0xf1c1e483cf0492 0x204c217833106b2 0x16c3cc8809063e 0x1cc4282884900d6) (w 0xca4138831f0cf2 0xfbc0d184310fe6 0x9bc13487ae84e3 0x16ec30d85d7049a)) (q (w 0xc54266822d078e 0x42a30dc1430582 0xfbc30d86270bf2 0x141427f84310fe6) (w 0x42e0d1848f07fe 0x2c7a27fccef0f31 0x12dc4fa461b8782 0x19e428285d90c36)))) (q (q (q (w 0x9c408587f3063e 0x68c194843101ee 0xf3c25084c88217 0x7a41d886850de6) (w 0x1ac0d38cef041a 0x5845ef87ae84e3 0x28c41cf82710f32 0x17c416b874f08ea)) (q (w 0x206c30786170bde 0x50c40985590ac6 0x42c54884550816 0x9c60d184310fe6) (w 0x128602d803d01c5 0x1c1425080bf08dd 0x146428a82150af6 0x123c53d842f0662))) (q (q (w 0xfbc0b087af0996 0x59c151446f88aa 0x1f0c149828f1a9a 0x1e6403581a702ee) (w 0x174c270880908de 0x1e0413885071a12 0x42c54885d90286 0x3dc0d184310fe6)) (q (w 0x123c593851484e3 0x20244ad84cb0ae6 0xe442838d0909c2 0x176413884850736) (w 0x42c548845507de 0x3dc0d184310fe6 0x8c0588bbe8217 0x1ac516835d01c6)))))) (q (q (q (q (q (w 0x14fc21787990662 0x133c26583cf091e 0x1fcc27583ef0286 0x2a4422a81a30862) (w 0x1aea0d1c10b0a06 0x68c404427180d6 0x1f0a085c10b0a62 0x35451b41a381b6)) (q (w 0x42e0d1810a8723 0x320d1cdd91661 0xda21cdc48708ea 0xda40b9446f8816) (w 0x1416570880882e7 0x42c3cc840b02e5 0x1ebc57a8a9082e7 0x50c0b9803108de))) (q (q (w 0x21520b9c10b0f32 0x1fcc237c43107de 0x2b9a0b9c60902e6 0x186e018860987de) (w 0x7f4061867915bd 0x14146ac87af02ea 0xc418f87ff0286 0x1fcc1cc8ae30f86)) (q (w 0x186c21883ff065e 0x14143ff461b8062 0x42c30d81728a0b 0x36ca424c9510c37) (w 0x1224203485588f2 0x30c168874f1036 0x1a743a8488784d2 0xd4c26784cd184e)))) (q (q (q (w 0x28324a7cb4f06ae 0xc944a780e30162 0x14142718a790072 0x101a282c7ff1012) (w 0x3246ac87af15ea 0x22ac267494f81c6 0x674282894f06ae 0x10c43f981430816)) (q (w 0x42c0b9861b1092 0xe446ac494f87de 0x253c27c439182be 0xe443d788870b8a) (w 0xfbc20581430a0a 0x212421887f3033a 0x42c0b9861b0ffe 0x5ce0f683148217))) (q (q (w 0x42c3e1439183e6 0x14161f984048217 0x230230dc3b10ea1 0x1ebc14a8781117a) (w 0x8ea424c7af02be 0x19b435680cd00ae 0xc3c10786a70d3e 0x93c0628887862a)) (q (w 0x1e6442482d104a2 0x1f9402c881b1026 0xb446cd8cee9093 0x253e533830e9183) (w 0x253c4adc0cb01c5 0x204c677822f00d6 0x1f9402c881b1182 0x253e0a180f70216))))) (q (q (q (q (w 0x253c16b806b10dd 0x212427c80411182 0x16440d81430aba 0x1f0c07b810b0fca) (w 0x22e227cc5c70b8a 0x157c37c866b058e 0x1f9402c881b1026 0x212627c80f70216)) (q (w 0x21241c483851439 0x33ba424c8d3045e 0x50c42488b98466 0xc3c10781d29093) (w 0xb441278391062a 0x21243cc81610f5e 0x206c40984f90ffe 0x3dc08587e500b2))) (q (q (w 0x1a8c05986a089f3 0x30543cc88d3045e 0xb0416a82c70f5e 0x170427c861110c2) (w 0x1f9402c881b1026 0x13e63e180f70216 0x1f0c1608c1509fd 0x206c0a18be10f5e)) (q (w 0x42c3f284f900b2 0x22f462344ff81ee 0x212614a815f127e 0x363a27fc4ff0629) (w 0x69c250817f10de 0x8bc34f869700d6 0xb041638c150f32 0x1ebc07a87c31026)))) (q (q (q (w 0x206c0a184f917c2 0x3dc08587e500b2 0x19fa460c4ff03da 0x1ffc40484e3112e) (w 0x1f0c3cc81610172 0x50c27c8be10f5e 0x42c3f280591036 0x5dc67240b981ee)) (q (w 0x2e403581a701c6 0x13e45f087af04aa 0x1f9402c881b0286 0x2e63e180f70216) (w 0x230407a830f05ea 0x9543c088488cff 0x2e607a80b89093 0x1ffc08484551401))) (q (q (w 0x225e0a1816703fe 0x1e0444b8d4d0171 0x13e45f087af0f86 0x1f9402c881b0286) (w 0x4a433f80f70216 0x13fc3cc82390e62 0x1a7c35c82ac8173 0xb0459286110c2e)) (q (w 0x16440d88130172 0x19fc07b810b0fca 0x13fc3cc8233045e 0x13e45f087af1092) (w 0x1f9402c881b0286 0x2e63e180f70216 0x19942af8c890081 0x15455342ad8db6))))))) (q (q (q (q (q (q (w 0x27bc2e480ad09c6 0x1bf42af84eb1912 0x50c15686971202 0x4b41f18a57017a) (w 0x11541c584610fe6 0x74c53685f1164a 0x8e411980c10e62 0x83c11688130f32)) (q (w 0x16440d82d7061e 0x30541798c2a855b 0x57c6ad88bd0df6 0xbd4156829502b2) (w 0x2e43a782d7061e 0x13e45f087af09fe 0x16440d81430f86 0x2e607b810b0fca))) (q (q (w 0x1a1207bc461121d 0x29545918a6d0746 0x42e23084cf08be 0xab6081884b0211) (w 0x2fba179c381064d 0x197426a44f98946 0x139c46d44ff87ae 0x1ae625b8da48cff)) (q (w 0x24ea36dc4750805 0xcb469848498a7a 0x225e32a8a7c9097 0xfd423684310805) (w 0x20a458486a69183 0xdb41bb848c91a7 0x253e23084ce91b7 0x1e924f7c3291775)))) (q (q (q (w 0x14f44674a01806e 0x982518c7ad0c96 0x344415b8ba301a6 0x13a424284730bae) (w 0x17dc14e853b0806 0x1eb43258a03119e 0x98651883ef0866 0xa0c2eb851d0855)) (q (w 0x233c2fb826104fa 0x10cc3d6864b1406 0x100a130ca3107de 0x374c25a8d11090a) (w 0x10cc1f78261174e 0x1e6a130c7ad0c96 0x1f4c20d80c9118e 0x46c3e583b3006e))) (q (q (w 0x1d5c5d38dd3091e 0x9843cf87ad0c96 0x9f63ab830884c3 0x192c13e85530235) (w 0x1e6a130c2610f5a 0x33e4130427d860e 0x14f416289b0856f 0xadc244811b1ba6)) (q (w 0x9843d6864b0bee 0xade2a1829c84c3 0xeca162c9df0f59 0x1e6c3d682c5191a) (w 0x1ac17784cc858b 0x122408d8739073e 0x1e9c19b8657179e 0x1e0c13087af092e))))) (q (q (q (q (w 0x1eb450087ad00ca 0x98414c879a84c3 0x150c49d4261858a 0x1eb4130879f0866) (w 0xbbe5608590858b 0x10cc184cba315f9 0x21243ac895f07de 0x9843cf87ad0866)) (q (w 0xd82130c2c50f06 0x36c14e42c5878e 0x14762448b168767 0x154e1eb83dd1a21) (w 0x6740328c710f3d 0x13ac3d682610f42 0x7a60f4830e8f97 0x1f2c3c1854318c5))) (q (q (w 0x1f2e13087a10f5a 0x9843d08bd10f59 0x178a130c7cb0f46 0x115458b47cb8a7a) (w 0x26de4db8b66918f 0x175a4efc0eb1a21 0x101422582cf016a 0x2d627383ef0806)) (q (w 0xb3e6d285651a11 0x9b61368bdd069d 0xd7419888e50859 0x10ba225c06b063e) (w 0x28c63cd8a0181b6 0x9241ed85b5077a 0x92c3d086790e36 0x14fc25e831f07de)))) (q (q (q (w 0x18402d8668946f 0x239e22a88e694fb 0x2ac6679883b12a9 0x47a56fc97f1129) (w 0x11b43d0411f811e 0x239e47387a10aa6 0x109e21983ef084d 0x2e42571c47515bd)) (q (w 0x16543124af59246 0x12f46884b138c4e 0x11544a54b1f896e 0x2cb625f87ae964f) (w 0x2cbe2c184bb14b9 0x18d231ec5310c79 0xeac1ac45798af2 0xeae24c83c90c62))) (q (q (w 0x298a318c55309a9 0xf242644a638252 0x357c27e4b318932 0x1bc5174b338722) (w 0x137447384d8945f 0x10ae1a4842a89b3 0xa3a26ec845146d 0xeca422c25d01aa)) (q (w 0x280c46781350a86 0x100c2248afc8767 0x1e0c4b180c91746 0x233c1f785430a7a) (w 0x2eac58f43b38766 0x243c38d4a3787de 0x2b9c015802f0eda 0x1e8413086051a22)))))) (q (q (q (q (q (w 0x10145d583b30cba 0xece1f7840308aa 0x28dc1d983771989 0x4d406983188767) (w 0x2c7c3ab8427178a 0xfbc5d58405065a 0x2b8c68843b38766 0x115413084270686)) (q (w 0xecc5d58403163e 0x11e468843b387de 0x2cde0768a1495c7 0x13ac3d684dd0235) (w 0x92429f88a289bb 0x23242ac86050c56 0x19e43c1871b09ba 0x115418f83b30896))) (q (q (w 0x25fa1d9c7a111ce 0x234c265444b8252 0x9240f18783054a 0x62c056821f048e) (w 0x1c6c015802f0896 0x1d5c3d38679065e 0x7cc2ad8895063e 0x62e3d188951192)) (q (w 0x1e9453f8b3314a1 0x133c50d83cf158a 0x1eb4244811b0e72 0x19e4598871b0316) (w 0x115447383b30f46 0x100c18f8a370f42 0x62e1f7840507de 0xfbc4f08adf0f59)))) (q (q (q (w 0x100c0c5845508fa 0x62e1f78bab07de 0x2cd410c85f519bd 0x24820f9c5ed0c6a) (w 0x6240e2421f88ea 0x56c01943b38a72 0x28a403f87110067 0x1d5c53180db12f2)) (q (w 0x137623a8db48897 0x1c441a7802d0765 0x2b4055808f012a 0x30cc6e148a38492) (w 0xd3c469c1890a72 0x1d5c04780950e22 0xfbc2118a3091cf 0x2544ef49218316))) (q (q (w 0xc3a4bcc1250242 0x298c1ff807f1b82 0x25e417a879b0896 0x1544b187830eae) (w 0x20dc38d80e30e72 0x1ce4094818b1242 0x223a225c8370e36 0x117c33489df9616)) (q (w 0x38c02d844b017a 0x10c43d087a70efe 0x3bc50a444b8316 0x46c54840ef84ba) (w 0x69c27988c90f5a 0x3bc38888d30f06 0x275c3d283431a22 0x2804263831f05e6))))) (q (q (q (q (w 0xfc3cd835f06ba 0x1b0c33480350942 0xfbc3ab87a71616 0x38426980b11242) (w 0x62c21887a10896 0x46e57b8a9081df 0x223c22a8669007e 0x10c43d087a70996)) (q (w 0xfc6e248d38316 0x2c2c07786690e36 0x2c43d380c111a6 0x1e8422580e109a6) (w 0x21ba077c18b0862 0xf4c33c835f007e 0xf2417a8b0c942b 0xd7c33b812912f2))) (q (q (w 0x1e9c000803f018e 0x25e639c80b101c2 0x25e4372c86f0dc9 0x134c0778a150e36) (w 0xfbc490844b01c2 0x3be0c584310f42 0x38406483ef0dc9 0xc7c103839c8897)) (q (w 0xd740948a63078e 0x112c01f879b06be 0x204243875701c2 0x288c225c0ef0e72) (w 0x1c4401981e28dcb 0x28c1c7808f0126 0x40c074823d015a 0x2bc04087570252)))) (q (q (q (w 0x7403580050f06 0x112c37280e300aa 0xce0778739090e 0xb2c464825309d9) (w 0x1214548423d8bda 0xc7c193823d0f5a 0x2c241af835d098e 0x16c07188d3007e)) (q (w 0x277c36183ed0cd2 0xcc05e80c11436 0x10c43d0840b0f4e 0xce077837f0316) (w 0x19e2077c32b1521 0x133c22a823d9526 0x1e84019871b07a6 0x216a019c18b0862))) (q (q (w 0x209c18786e90da2 0x1ba2129c87f0626 0xb2e36882d51cce 0x369428782b10a0d) (w 0x2a4c59942b18a7e 0x1eb42b482b10f46 0x7b456687830362 0x1b4456d82cb062a)) (q (w 0x1e6c22a84bd096e 0x94c17c82f50d0e 0x108458f837f0792 0x10c43d08033091e) (w 0x215a129c7a70316 0x4a404082b1967e 0x286c22b87390f5a 0x1c6c12984550eae)))))))) (q (q (q (q (q (q (q (w 0xcc58f848f12da 0x62c21887a1078e 0x62c21887a10996 0x123c2668033091e) (w 0x62c21887a10066 0x62e1968a908067 0x2cea129c0331659 0x89c45242cb8c9a)) (q (w 0xfb62fb8645185e 0x1eb401982cb0f5d 0x10c432a86308843 0x94c22a80330f5e) (w 0x29c12487828897 0xcc4023804b11d2 0x19e438d83ef1792 0x2ca41ae44ed84a6))) (q (q (w 0x2bc318ca7d01c6 0xbfc48a84ed0e22 0xc7c1958399071e 0x112c3d084571522) (w 0xdc41bf83ef0f4e 0x1086210845504a6 0x13b61a284411a21 0xf1c1248129145d)) (q (w 0xcc447483590f06 0x4a45608d108dcb 0x258c3c182490882 0x1c6c372842f0192) (w 0xc7c197802f0cf2 0xcc3d783ef1522 0x13ac22a82530842 0x19341f646e58f42)))) (q (q (q (w 0xbfc31889148dd3 0x2a44388831f015e 0x94c1f787a70316 0x219c658463188aa) (w 0x364276842e90b7 0x115c37287a30c62 0x10841f787a108ba 0x115412986e90f5a)) (q (w 0x13b63ab80330f5e 0x2f042fe8af513a5 0x13b4218844b0caa 0x108401987af07de) (w 0x3645e9444b84a6 0x118437487ac89db 0x94c01987af0f42 0x112c39c875708aa))) (q (q (w 0x2452372c8c10c63 0x118c22d80bd14fa 0xef44ba87ad01c6 0x1e9c3728d11073e) (w 0x1b6422587390842 0x1ebc4e680c904a6 0x18c421883ef0066 0x10862368ae284a7)) (q (w 0x17743238283056d 0x2cf43d742838a3e 0x112e2198033056f 0x112c14186510bcd) (w 0x10cc2138bc5026a 0xa0e01987af0f56 0x323a20fc41f0c91 0x112e2718a770072))))) (q (q (q (q (w 0x168a28fc0c51591 0x7dc10e45a38742 0x57c48641f7855e 0x19940a38cee843b) (w 0x15e447a87030466 0x1ac1ae8cff0666 0x14b415e8292828f 0xabe29c81891062)) (q (w 0xbca15ec0c30e7d 0x7c4279854f16aa 0x14444964025804a 0x17d410c81be8bbb) (w 0x126c63f88270af2 0xed42b841bf8bda 0x8fc3aa873306da 0x260c5b385d3127e))) (q (q (w 0x34ba2b8c29b0a86 0x179e20d84150b86 0x17d64aa83bb1641 0x1f6195807d0739) (w 0xd96235836508cd 0x19ca1fcc3f91131 0xa1612a8275050a 0x63c4cc82270525)) (q (w 0xef406a8954844f 0x3c29585290526 0x9541f985d70572 0xaec15a828509ce) (w 0x95427383f30bae 0x14241028278850b 0x344113446782ce 0x54142846703c6)))) (q (q (q (w 0x692113c25509ce 0x4a142c77d0276 0x175c1f88da502de 0x255402782930572) (w 0x2d8c0f182550a4a 0x15fc49b84e7159e 0x5ac33186f082df 0xae60c981770286)) (q (w 0x119e285895d062d 0x64c2338c290571 0x139c113816f0a56 0x5ac233416f926e) (w 0x14a429381930632 0x5bc49b822709ce 0x26ec0bb866282df 0x5840b586f10632))) (q (q (w 0x139c11384670286 0x23a429786f08573 0x14a42cc8331063e 0x4f44d5890b0a16) (w 0x89c15c800b0276 0xd24663422789ce 0x139c0b782270573 0x59c174827882df)) (q (w 0x5be298816e844f 0x1a12233cda50a0d 0x33c4148446b832e 0x10f444f452f8526) (w 0x18d43198211075e 0xe2c3028a39061a 0xb4444a85ed10c2 0x11b423c849e8c63)))))) (q (q (q (q (q (w 0x198e11c897c8c6b 0x185c10783850d09 0x29a45368315061e 0xdb41b884c28ce7) (w 0x1cce52b86688dcb 0xe2c44e47558182 0x17b444a8611195e 0xebc2f68613087a)) (q (w 0xc3a433c9e5104e 0x2594380489993c6 0x44005801500b2 0x275c5fd8846913b) (w 0x1df417a8898914b 0x1da426648c1913a 0xfb23b4cc870996 0x5f428d464f8c9e))) (q (q (w 0x16f45d8864891a7 0x7b4308490b8bd6 0xd62186c2d5061a 0x1b441d2855f064a) (w 0xe1462849218a96 0x19a2496c93d1192 0x1a1449083a519f6 0x106c20a83e907d6)) (q (w 0x1a8c64086ff166a 0x1e72490c6a70762 0x48a4bac46d08f2 0x11ec0dd497981d2) (w 0x4e628881388377 0x2cda2aac4ad0aa9 0x4b472e425f84be 0x277e1fa8abc93a7)))) (q (q (q (w 0x164a10fc3f1043d 0xd0c16f45938c96 0x28562a58aaa85bf 0x259a476c12911d9) (w 0x1ac17d49678666 0x20ae341882a85f7 0x19ca0f9ca8d03e5 0x7f408446738d06)) (q (w 0xab20fecc11055a 0xcc467940898112 0x19542fe8e368d07 0x11c42538d409447) (w 0x26544088ab89453 0x28be2bb854b0d62 0x27a2518c5590361 0xb5411b49e990f6))) (q (q (w 0x29de460887a946f 0x6f462c8cd506d5 0x2342549c0cd0196 0x86c29448899112) (w 0x1722468c5cb11aa 0x15e2272ccd509ca 0x33a4385836b0936 0x6c416e844e9557)) (q (w 0x7544e142dd9192 0x17bc21e86129387 0x2af60f384f69573 0x2f2a564c4ab1781) (w 0xf8c5954adf8a7a 0x2bd653e86a295c7 0xe4c3ac83d71a39 0x16440284370cb2))))) (q (q (q (q (w 0x120c32c84df0fb6 0x1f6c02c8805086e 0x196c5e684ad0727 0x137c218839289bf) (w 0xea61d489448727 0x1c241f483230da1 0xc8e2bc841701f2 0x137e1d283a31669)) (q (w 0x174c12d8d1f03c5 0x4e609c874c8cb3 0x146a384c0590f2d 0xd72109c2130432) (w 0x250a10cc35f05e6 0xbce2b985191a52 0x1f024a2c4a71409 0x153446e4a058aaa))) (q (q (w 0x2bde3cb8543098a 0x346a586c4371101 0x22fa58fc46d08f2 0x1d3423e8409063e) (w 0x201c3d684e30186 0x13142a68881150e 0x1ff421b87c115ee 0x22fc2a687ca917f)) (q (w 0x114a3e5c4c5086e 0x1692238c0eb08e2 0x26b448b45a58312 0x15f44db48bf84ea) (w 0x12e432249b78ca2 0x273c20d4af78bfa 0xcdc24b8c0d132e 0x2c8612a828e939f)))) (q (q (q (w 0x11aa20fcb45083d 0x943d68617058e 0x69c119822f14ba 0x23a4035890509a6) (w 0xe8c2178331168a 0x1ebc26784cb091e 0x5dc1f7803304a6 0xa8c428819d0f4e)) (q (w 0xcc3d780c9033a 0x2eac491446b8f36 0x1ebc23581350866 0x11ae06483ef0066) (w 0x15762ae8cdb0361 0x2932491c4971b29 0x17ac4a14a4d8b86 0xd641c4860f0f36))) (q (q (w 0x1c0c359845d079e 0x124424a848f0f4e 0x1e8a1c4c4970f5e 0x5dc1518d1f13ae) (w 0x2354709865110a6 0x250c32385cb0b9e 0x123c3ab879b060e 0x82c19b84970f5e)) (q (w 0x1e0a52ec9b30192 0x5e43d182930cb2 0x15cc28d8b9702ee 0xcdc3ab820b14ba) (w 0x214432c82a294bb 0x2e5c0bb87a30526 0x1d5c2b985850a36 0xc1c4d980c90bb2))))))) (q (q (q (q (q (q (w 0x125c3d783370f36 0x15ec3668e129653 0x297459483891286 0x26cc3cd80c9060e) (w 0xcdc20589310f5a 0x125c3d78495091e 0x1acc53e833e8713 0xe2452687030e0a)) (q (w 0x1e9c24b84950922 0x4c219fcaeb066e 0x168c1e782fb0c6e 0x20742e183e9099a) (w 0xcfe19b87a7067e 0x1b7422782351431 0xd7c13288950362 0x29f433481f30bce))) (q (q (w 0x20b448a80cd0d32 0x1eb43d3892d0aea 0xfa42df840b1262 0x170c19b851507d6) (w 0x29f43e3835e846b 0x15ec38187050d66 0x199434b8c248713 0xd7c470801f00b6)) (q (w 0x8d41c483a5135e 0x8541f583e90f4e 0x170c19b85190a2a 0x17c45498416803f) (w 0x1c6a11ac5bf0bde 0x4ac09687390cc6 0x105e42a8838874b 0x10c43d788e51399)))) (q (q (q (w 0x191a2dfc03307de 0x35dc32a84b304fa 0x1a6603585bf0f3e 0x157445346cd8f5e) (w 0x138c57589d904ca 0x15763d387a50fa6 0x24b43e3ca831555 0x1f341b048398f4e)) (q (w 0x1e9c3e387cd8642 0x291454b83b08f8f 0x144455587c700be 0x1e9c36685ed0aba) (w 0x1ac2df879f0f9a 0x1c6c4e087ae8abb 0x10841af83cb09be 0x1e7c2ae839f0666))) (q (q (w 0x2a822aec06b0b7e 0x13bc55347c78666 0x8d434d85c913f6 0x1e9c3368c590262) (w 0x1e843e387cd067e 0x69a11ac06b0aba 0x16bc0a784e1196a 0x104c2088234939b)) (q (w 0xce44e689630196 0x1e942be806b0662 0x8d62ae87a1067e 0x1c6c3d784211381) (w 0xf241e584df0f42 0x10541f48915073e 0x102c49887ad0f4e 0x1e8424d86cc8797))))) (q (q (q (q (w 0xf2c1d18cad122a 0xc84035835f0f4e 0x2ba4132873311d2 0x108619584088797) (w 0x1e6a2aec97f061d 0x1f7a366c65d15e6 0xe9420b4733848e 0x1b343c1865d04c2)) (q (w 0xe941304417886e 0x105c26c86cd0f06 0x13521d2c65d086e 0x176414144178b3a) (w 0xe943d082531296 0x1e7c45982b68507 0xade1d287a10506 0xe943d08351099d))) (q (q (w 0xadc1f3840486a3 0x32b215bc31f06a2 0x2a8c14f80cb0eaa 0x1e843d38a5712c6) (w 0x14f43d18325074a 0xd4426783cf0792 0x1e84141879f056e 0x1154204429f874a)) (q (w 0x1e6a14fc31f053e 0xa7c3c182b791c6 0x1b442ab8826853f 0x1e9c13584570d2a) (w 0x17b45448497105e 0xd4613083a50f42 0x23a226cc2830f3e 0x13643d7858d0fa6)))) (q (q (q (w 0xadc3c1879f053e 0x166c342429f8506 0xfa424b84cd079e 0x20a43d384d99166) (w 0x1e9435f882705ee 0x125c59a857316ee 0x2cf43d785ed0f3e 0x1e0c14f87a30a7a)) (q (w 0x1e841308283056e 0x15cc5bb87d3074a 0x2cf43d78497166a 0x98414f87a30a7a) (w 0xa0c3cf83a50f42 0xade1e381fa853f 0x16365b3857318ad 0x1e7c29087af0a6e))) (q (q (w 0xa0c1d287a104c2 0x1b365878ada8b3b 0x123c43d82b70999 0x194457f857d136e) (w 0x1e843ab83510f5e 0x1e7c29b87a3074a 0x167427382830f36 0xd46219879e856f)) (q (w 0x138c6c7826506f1 0x77e24881de86f3 0x2a541b5869306f1 0x77c27187a715de) (w 0xde61d287a104c2 0x38a2cec4950995 0x6f457587df94fa 0x16744a5c36b122a)))))) (q (q (q (q (q (w 0x77c1bc8321064a 0xde61d287a10f4e 0x19c22cec4c706bd 0x11744a549fb99b2) (w 0x1e841bc84570f4e 0xde61328261074a 0xde44a5c495161d 0x1e84141879f0fa6)) (q (w 0xadc3d287a3074a 0xde60648c128507 0x2e2a526c6970bcd 0x172c27086430ae6) (w 0x2bdc6d28d110bb6 0x2976328827d173a 0xf2460682f709b1 0x1e9c3c18829099a))) (q (q (w 0xe943d0849704c2 0x1c440d6873889b3 0xcb4265818708c2 0x36ac32c8d23051e) (w 0xe943d08757188e 0x125c4a0829904c2 0x1e6c26c83a50f42 0x1e943e98a5d0f5e)) (q (w 0xa7c1a88283056e 0xa0e1c881b084c3 0x321c43c845703e6 0x248c34a88270996) (w 0x1e9c24b85ed14e6 0x1ebc01b87ad053f 0xd464708782856f 0x14e40c488310525)))) (q (q (q (w 0x15cc20d80c906a2 0x2cd41d484df05ea 0x127401b87ad104e 0x6c410f897e86a3) (w 0x1b441bf855b1a22 0x7943d1848f0aae 0x196459a8c7f0c66 0x360c2b9857f03c6)) (q (w 0x173c2e9825b1062 0xd442f687a70eae 0xdc3d681890a72 0xbd40888c5e874b) (w 0x102c29485730c66 0x13ea26cc1890a72 0x6c3078153070e 0x344388868f0ab6))) (q (q (w 0xa4c08886a31902 0x1e9c17a82f705f2 0x20e227dc5ed1512 0x6c0ad83b300aa) (w 0xdc3d683510a22 0x99465043b3848a 0x1eb43d38035125a 0x1a3e19887a3006e)) (q (w 0xecc044802b1145 0x6b42a98711080e 0x1a3c2ae812b08e2 0x15cc43b833115d2) (w 0x174427084fb0c66 0x14e40ce84d90b96 0x126c24783a50312 0xd443d18a8911ea))))) (q (q (q (q (w 0xdc3d685ed0a22 0x22427384d88113 0xe9401b87ad0bda 0xc8c064873c8113) (w 0x64447a814703ca 0x295c42041478a22 0x1e9c39c897f0647 0x2a8c01188e8874b)) (q (w 0x1ac52b80e30826 0x11c603f896a8767 0x51c1d280f50765 0x1eb43c185ed0f4e) (w 0xd4404482a3006e 0x1ce2044c2610f42 0x22422a847d176e 0xadc3d080370f5a))) (q (q (w 0xcc3cf40898f5e 0x1da2044c7af0112 0x51e24b86871246 0x172c18382af0c91) (w 0xabe044860d0afa 0x1e84085895b0009 0xce44e681d10d32 0xf2c6218331046a)) (q (w 0x1eb42be87a700d6 0x1e7c13087ab1262 0x42e15787830112 0x17341f389f90c91) (w 0x78c46a88c2846b 0x159c5728d08856f 0x26641988235056e 0x1d5c2be853119e6)))) (q (q (q (w 0x1e7c27387830112 0x42e08587a3055e 0x16fc3d0846b12c5 0xade3c1823580d6) (w 0xce621785250c91 0xc1c15782b70215 0x2cc2e440898112 0x42e0ab8a2c8167)) (q (w 0x31ec0f6897d089d 0x1f4c4968c8105ba 0x31fc319849d05f2 0x1e7c3d380fd166a) (w 0xcc49887ad0bda 0x22426282610f56 0xc3424d8a2e81fb 0x55e2ba85ed104e))) (q (q (w 0x9843d5801f1039 0x113c07a855c803f 0x126c3178811112a 0x1e9c3e9892d003e) (w 0x1eac49887ad098a 0x15dc019879f04c2 0x7e04487a50aea 0xa7c3cf40fd81fa)) (q (w 0x1eac01989310f5a 0x3f43d0403384c2 0x19cc26740fd8066 0xabe23082d7053f) (w 0x132c129833f0f3d 0x49215bc2610f56 0x1e0c0d6812911ce 0x1eb4309823512fe))))))))) (q (q (q (q (q (q (q (q (w 0x28042918a61088a 0x1ebc3d3830701b6 0x1c6c15b848f01fa 0x133c1e483cf121e) (w 0x2243d2879f04a6 0x1eac3d0833f0f42 0x8d604487a504c2 0xd7c03389c10e35)) (q (w 0x1ebc3d38d450b46 0x115411a84c501fa 0x94c3cf8337127a 0x193a129c0890f4a) (w 0x1b643cf42b788f6 0x146a16ec3310fa6 0x2292186c20d0422 0x1bba19fc4e314f6))) (q (q (w 0x157c5bd81970746 0xec4385833f0dfe 0x20ac3618a6d14d2 0x1e9c1d886f306c6) (w 0xcfe5348a6d098a 0x84e109830d0625 0x1d5c15b87ad067e 0x123c16e82530f4a)) (q (w 0x22407e87af046a 0xade2aa823484a7 0x32413e82f31715 0xcdc40e882d0b86) (w 0x145213ec0890f4a 0x9f43d742dd85e6 0xadc3cf825301fa 0x8d407e87af0966)))) (q (q (q (w 0x1e7c1f38cca81fb 0x3f41f780890f4a 0x94e151899a846b 0x1c6c308884b12fd) (w 0xcb428680670ab2 0x16f43d1821902c6 0x17440ce81b71a9e 0x1b0433286970fa6)) (q (w 0x334575801b0cc2 0x2243d283e71366 0x9843d589310f5a 0x94c07e83ef0f3e) (w 0x2241308757000e 0x27920dbc23501fa 0xde41c082f502ae 0x23841e58d8f051a))) (q (q (w 0x8d42ea87830546 0x1e7c1f389b30fa6 0x24c43d680890f4a 0x9843d580fd07de) (w 0x1ebc00f89e482af 0x17541498bf305ea 0x1eac49887ad046a 0x7e07e83ef04c2)) (q (w 0x58c19681b50a15 0x276438887a3036e 0x55c00f8177030e 0xfcc2e880890f4a) (w 0x7e07e83ef0f3e 0x2fcc4a181771339 0xcc40e87af091e 0x1e9419b89b30192))))) (q (q (q (q (w 0xf9c2ea85cd0112 0x1e8407e83ef0f3e 0xe14307401f803e 0x107a019c45d0992) (w 0x7c3cd40898b9e 0x3f622b889e803f 0x78a0abc491055d 0x1140cd41b596be)) (q (w 0x180468f8da28337 0xefc0d941b789ce 0x8d62578d648367 0x1d72129c38711ed) (w 0x12130c4a5095e 0x17cc2bc427d9496 0x139c2988b62856f 0xcfe2188a0685e7))) (q (q (w 0x4a409180fb167d 0x15f450940fb8126 0xd4632d88828247 0x287a143c475050d) (w 0x1d8400f43638976 0xe962cc8df486f3 0xece0cc8b7d1a85 0xf2e1b58cad0799)) (q (w 0x4721e6c4bd1401 0xa421e1c1210786 0x8aa20fc0450086 0x11a2048c18d0122) (w 0x1643ed4445990e 0x129602c87d688d7 0x244225dc0590fb1 0xfc445d44c988ba)))) (q (q (q (w 0x14242338143036e 0xb445b385950afe 0x195c32e87c10f6a 0x14cc273829b003e) (w 0x6de4d38bb90eb6 0x115420183f108cd 0x2d9c2ca857f0996 0x19743e187b5092e)) (q (w 0x14cc27387b30ca2 0x68c21544d99772 0x369428241a38692 0xb7c3ad8707016a) (w 0x14cc0db83ef0346 0x2bec4ae40b589ce 0x136429984e7016a 0x68e21b87b4816b))) (q (q (w 0x2d20dbc0b50616 0x31427841a38346 0x10ae09481fc85bf 0x1f0c29984e70b19) (w 0x68c0db87c11bde 0x6de21987b28347 0x341a05ac0b50346 0x19b40d1c8291a72)) (q (w 0x336406280bf09b3 0x203c21987e309e3 0x35fc5dc879709f7 0x148440d816f003e) (w 0xfc436d450589ce 0x30c3a684670a4b 0x148440d857f09f6 0x139c5b385050b2a)))))) (q (q (q (q (q (w 0x1e5c0b7801f0a66 0x154e32c85a48a0b 0xa1428282991916 0x14162738533159e) (w 0x29c42cf8db90aa5 0x139c2998acf0532 0x64c5c68b748aa7 0x7c1268be08abb)) (q (w 0x2eba2c6c14302de 0x344146859985ea 0xc42c68de9062e 0x16542ef85070a12) (w 0x7c29984e716ce 0x11444b9458d82de 0xe3c06889f507fa 0x15fc28485bb154a))) (q (q (w 0x2d9c0b78553074a 0x5a228c53309ce 0xcb418b43f987f2 0x159c2b281e307f2) (w 0x2d9c2bf8acf08a2 0xa4a1fcc53309ce 0x64c5ba804f187a 0x5bc00f82d107f2)) (q (w 0x17b443043f98b1a 0x2dbc33f85590172 0x7c273852107f2 0x4a439f43f982de) (w 0x12c62b82db0146 0xe3c1f282b9136a 0x1dbc55281430172 0x159c28385090b76)))) (q (q (q (w 0x96c13f81e31316 0x2de41fc824d04ba 0x14842b984c50b1a 0x154c1d2857f159e) (w 0x7c29984e716ce 0x10cc49b404b82de 0x12e28285330096 0xfc406186db0e7d)) (q (w 0x1134301427f88ce 0x9741fb8b810852 0x9fc15c8777154a 0xc40eb80b918ae) (w 0x141c2848cd70276 0x12c6458bb90b2a 0x7c290857f0a0a 0x139c5b3857302de))) (q (q (w 0x2fc64d404b8a66 0xae66ba8d6a84ff 0x12e05a830b0095 0x1fc216dc5531915) (w 0x38445e7430b8f96 0x139c32b85631c42 0x10ac3a043a58a66 0x37cc2bf83e50186)) (q (w 0x139c6fa85b30a12 0x2ec18b43e5803e 0x370c12d82bb0326 0x15721fccacf03c6) (w 0x7f4083870f021a 0x177c0618741035a 0x1424602876f07ca 0xcb46ae83f90ace))))) (q (q (q (q (w 0x1d9c19483ff07fa 0x7c29983a509ce 0x2dba0fec43702de 0x1fcc2f681fd116e) (w 0x14840b7801f086e 0x7f61d2830b09ce 0x7c27388b719ad 0x20d400943e582de)) (q (w 0x2f5c3878b75068e 0x141c28480310652 0x1fcc2f683e50ace 0xe9418584e70a42) (w 0xd1e0fe88810a66 0xd1c1f2c4551129 0x7f444087f305a2 0x139c29083a50616))) (q (q (w 0x12c05a816f003e 0x12c16d8c948097 0x108c15c404b816a 0xa2c14885d30f8a) (w 0x14ec63081890532 0x31405f89fa816b 0xae6131829c83fb 0xaa216dc2d50761)) (q (w 0x1b32154c97b08aa 0x9ac414882f08ae 0x7f41b54347892e 0x321c22b83c903fb) (w 0x74a1d2c4cb099a 0x259c48a43f98bc2 0xff605f80e114fa 0xffe1a184bd085d)))) (q (q (q (w 0x1ac266871706bd 0xda61b4801e8857 0x1534226c2d10551 0x1f9c219893b119e) (w 0x1a2228c5370096 0x21ca282c7e7029a 0xab464f8247012a 0x1486094807900fa)) (q (w 0x2a046e181f90155 0x35740c9808f136a 0x156409485210e1e 0x101c43083f307e2) (w 0x115418f85c1190a 0x1d9c69f87871992 0x1414391814d04c6 0x19418582d10a6e))) (q (q (w 0x11443eb87b50fce 0x327a0fcc19d0096 0xf8422a831f16c2 0x7e469f878707b6) (w 0xc2c16880c30e82 0x1f5c282872300ca 0x1f9c0a6819d08a2 0x14dc4c141f98096)) (q (w 0x3572282c29908a3 0x14146d380b51212 0xa640c487670a6e 0x7e63da81f90f16) (w 0x87610e8d5d1ab1 0x7c10e895f0f15 0x7c57887b503f2 0x4220fcc7b503f2))))))) (q (q (q (q (q (q (w 0x2c340fc421d922e 0x144414e8b6483f3 0xd1a282c263033a 0x7e43dd83478b36) (w 0xa744c145058a0a 0x14dc13185050f66 0x1a5456d429d833a 0x20a4544882f08ae)) (q (w 0x14162f6849704d6 0xf1c5a081fb141d 0x14862be875b099a 0x18fc2908b230e75) (w 0x1f0c57f89b7091e 0xda43db87bb0a0a 0x14dc14e801f0096 0x1eec282452183f2))) (q (q (w 0xda429086510f86 0x12c3db81f9053a 0x19b42ab8bae853b 0x2a2466c80c5017e) (w 0x1eec4c187b30a0b 0x16042b845218bda 0x2c8c39d8d9903aa 0x7c22887b3092e)) (q (w 0x14dc2888b650a42 0x12c3db86050eb6 0x11460fc829d0f0a 0x14863e18599136d) (w 0x1edc3dd85370a0a 0xa6c00f81f90096 0x14ce14e878508a2 0x14dc29985ed0a41)))) (q (q (q (w 0x114414d801f03f2 0x712228c29d0f0a 0x1c7405b824900de 0x133c24783d3084e) (w 0x100c57d84550996 0x1ecc21983ef0c12 0x14dc14e878508a2 0xda05bc04b03f2)) (q (w 0x24e402580650536 0x6dc05b87c10a6e 0x2de05b87c11c42 0x10cc5da41b79afe) (w 0x138461c8620853b 0x37740ea8acf1bf6 0x325c061873f0912 0x7c02580370fb2))) (q (q (w 0x2dc0db8537119a 0x109e27d801e806f 0x233401b81b70f2e 0xa745da8537126e) (w 0xc1c4db4451816e 0xdc228881b09f7 0x14dc0fc829d126e 0x12846014037816e)) (q (w 0x2fc062806b123e 0x1e243ec8c97053b 0x7c0db804b0a22 0x114629b80b7119a) (w 0x114214ec14d0539 0x13ea228cbb50866 0x13ee05b81f90a6e 0x148647a83331241))))) (q (q (q (q (w 0x2a242f086951429 0x17b4414814d18ae 0x1b440d14533803e 0x153668081a28a77) (w 0x33643fb80e30162 0x14ce035801f0a66 0x14163c885050f19 0x11442f681b70096)) (q (w 0x2dc466801f006e 0x12c28885330a6e 0x2dc29b88cd03f2 0x1ffa01bc451006e) (w 0x14443cc8451853a 0x233400f81b70096 0x13ec05b80370a6e 0x6de1cd8402806f))) (q (q (w 0x13ee2bf83430a59 0xc22296c255117d 0x10cc1f780db11b2 0xda2184c0b70096) (w 0xc243ec8789053a 0xc260fc804b0a22 0x35c05a89091c4d 0x14dc3b18da701a2)) (q (w 0x260c05b81890532 0xc2405b85370532 0x6de0db8ae68613 0x7e405b8a9b0611) (w 0x32400d80f88aa7 0x144412a85a116ba 0x154c0fc84970096 0x17a421380b70612)))) (q (q (q (w 0x195c29b85530f2e 0x31460140f9806e 0xa5c00f814d017e 0x1e5c0358cd901f2) (w 0x12c28887fd0aa6 0xc2401b8657016e 0x154c2f6850481f3 0x3e402585110a66)) (q (w 0x109e0fc830904c6 0x2dc14b89370a59 0x259c47a45058a6e 0x1d0c54485a10192) (w 0x2c8c2f684970a22 0x109c00f82970a0a 0xc24205849701f2 0x3e605b81f90096))) (q (q (w 0x1e6414b844d003d 0x2dc29b8c610bd2 0x3e402587ff123a 0x1e1a0fcc0370ca2) (w 0x168400f430985a2 0x2e448680b6884f 0x141601b865101f2 0x1444282829d003d)) (q (w 0x194407c804b0ffe 0x23fc05a404b806e 0x14dc71780b90386 0x1e640c481f90bbe) (w 0xdc32880f90096 0x2ae41574037816e 0x2d624887728097 0x2de006839b0841)))))) (q (q (q (q (q (w 0x21c084810d020d 0x16245c94087890e 0x41e525866c81f3 0xfc45c0826f0c4d) (w 0x2f92086c5f908e6 0x34ec3cb41f9801a 0x100c5838c3a84df 0x141616b873e8843)) (q (w 0x14b63cb826f1129 0x327a0fcc01303f1 0x117430a4533896e 0xa6e14d801e8a6f) (w 0x10a22a9c4ad0fb1 0x1e621fbc3f701a6 0xa2a2aec78b177a 0x353449380790766))) (q (q (w 0x168449480d716e2 0x95401b8753121a 0x1ccc2d543b38252 0x1c644998dc48ae3) (w 0x162655f801e8aff 0x16ea2c6c93301c5 0x12d424f459f871e 0x132c58b896e8b43)) (q (w 0xad615a86028b4b 0x380a2dfcda50801 0x9d400f45df8982 0x17a62608e5a84eb) (w 0x15c2306c5cd0809 0x4a453186f103ae 0x399a0ebc753035a 0xc361878313061a)))) (q (q (q (w 0x76c10c822901e5 0x5dc0cc80c113ae 0xc3417a852f024e 0x1ac436889150d82) (w 0x17643c8845f1436 0x1cdc3c7839f06ee 0xefc2bf81d70c2b 0xcc41a18345076a)) (q (w 0xfbc25e80db1402 0x2ac2d5807083af 0x28c02389da8c43 0x28e0d9807f10e6) (w 0x18fe72989610de1 0x227c35e86af0e55 0x1e5c00f845706d6 0x188404982e5122e))) (q (q (w 0x1e4426683c70792 0xb04094809d0ea6 0x155a327c20f045a 0x11a436882838506) (w 0x127a21ec43d0a46 0x12643cc844117c6 0x131c1af8055087a 0xc54187822d0c9e)) (q (w 0x3d4094863f0582 0x11542bf85110f22 0xd0c2058331127a 0xbfc3c9443d8692) (w 0x1e44548831f06ba 0x1164198893d08aa 0x10f621e873708c2 0x13c0558c410249))))) (q (q (q (q (w 0x188231fc08f008e 0x18fc4aa83b5077e 0x2ebc46b82f5045a 0xc7c4458414877f) (w 0x10e4201840907ce 0x131422a843d0f12 0x31a21ec331006e 0x19dc53e835d0046)) (q (w 0x38a2310cae9195a 0x18fe0c5832b09ba 0x1bc41cd8079080e 0xd0c1a48a1707de) (w 0x132c3c886210f12 0x3d421e84cf079e 0x7c198857f0252 0x1e431f8a908c43))) (q (q (w 0x6d231fc1290736 0x1c412f89890e66 0x18fc09487530de2 0x6d61e383430692) (w 0x6d43c483bf0e11 0xcc42bf81290c42 0xdc3ca843d099e 0x79c27e878c836b)) (q (w 0x155c0b7831f14a6 0x1e1454884931612 0x1e5c55f8e430f32 0x1e4418a830f0096) (w 0x8a41ae425f8ea6 0x2a44585831f154a 0x292455f8e430f32 0x1d4c3c882c104de)))) (q (q (q (w 0xd0c1e784cb0662 0x10f426781b50692 0x30c00f825f006e 0x1cdc1e784cb0686) (w 0x10f426783c9036a 0x1e240ab87088453 0x132c0da87370452 0x1e5421e84cf0792)) (q (w 0xb2c2d04157806e 0x6d63a98b2f0dd2 0x1b44291862f0619 0x754476422988be) (w 0x2e0c21188570542 0x97e1f7848910e2 0x215c21189d10f09 0xfbc244812910e2))) (q (q (w 0x17643a9825f0546 0x1e243cb83310afe 0x133a12fc48f0e12 0x1c243c48357111a) (w 0x18543c2430d863e 0x2afc7218799068a 0xc3407180c91522 0x6cc1988753063e)) (q (w 0x7c247878902ae 0x1e5c38487370186 0x84c469430d84be 0x124c58482290d36) (w 0xbfc02d8abf0f32 0x30c00f830d06ba 0x1e4412f873708be 0xcc40ab878f0ea6)))))))) (q (q (q (q (q (q (w 0x8a638487890f2e 0x321c3c884591509 0x8a426683c90996 0x25e2030c05b00c2) (w 0xc4c24f82f50776 0x29411687330102 0x1cdc09488b50156 0x6cc3a9805500c2)) (q (w 0x1e5c198857f02ae 0x13341e387090f12 0x132c22a811b0452 0xcc438487890452) (w 0x1b04547832680c3 0x115c1b586b10ce2 0x2a3c2a740a58996 0xec433481970dfe))) (q (q (w 0x29b4534882b0d0a 0x8c05880a5098e 0xd7c07184d30792 0x157a052c21306ba) (w 0x110c0cb86ff0006 0x1a141d88a7d1202 0x20ac1e483cf0d4e 0x16c2678a6d14d2)) (q (w 0x2a4421c400381c2 0x131c1ac831f0812 0x1764262800308aa 0x1e3c03080a50426) (w 0xe3c8833102ae 0xa9416a81f303a5 0x8b439983150626 0xf2439b81290156)))) (q (q (q (w 0x321c5918457078e 0x15400184cb099a 0x15fc0308213014a 0x1e3c19887530f22) (w 0x105a001c1570366 0xc1c5ce86470c6a 0xf741a840618966 0x158c6d28d08814b)) (q (w 0x55e25f8b028237 0x65e21983ef1755 0x1c643c282970765 0x7c591873712da) (w 0x324578878483e7 0xc3c17a8d7a8453 0xa96137876104bf 0x2a2c07181291265))) (q (q (w 0x121c3288b6d160a 0x25bc1148753054a 0x7c3cb81f3091e 0x7ce00f8919032e) (w 0x24543098a7d0b39 0x1e444b3841b0832 0xa96575833706fe 0x1e441b580c50379)) (q (w 0xf24207430d86fe 0xb44152830d103e 0xcdc0ef80370f1e 0x1e5c0f980370f1e) (w 0x9b20cbc1970f12 0x127a0f9c377096a 0xa96224826d897a 0xac017876d0b19))))) (q (q (q (q (w 0x331406480d30de2 0xdc1528135178a 0x2c5c58a8197098a 0xa96135879881a7) (w 0x106a12cc259003d 0xdc3c783370452 0x38a186c48f003e 0x2c3c1b5434587fa)) (q (w 0x32c66c80c50ce2 0xd26265845d068a 0x1e441a8c33703be 0xd5e24780370f1e) (w 0xc321d9c4570995 0x34c3c4879706ae 0x117422b81fc861b 0x110424f839f0f22))) (q (q (w 0xd420fec4610e6e 0x1e3c3c881fd12de 0x29f20fec789006e 0xd7c01b878f15d6) (w 0x131c01b878f066e 0x8a44b38915105a 0x1e3c3c881fd003e 0x34c3c48197006e)) (q (w 0x7f63cb845d08ae 0x127c22084750b49 0xd463288b9c8453 0x9ac3cc8785060e) (w 0x1e240fe81970452 0x1b54320422981a6 0x132c4b785830ca2 0xa942fe825e86af)))) (q (q (q (w 0x1cdc3c48357093e 0xc340fe822904de 0x34e3cb819701a6 0x203a0cbc30715ed) (w 0x79c69941fd80b2 0xb341c8831510c2 0x97e173801e8453 0x7a0b2c165003d)) (q (w 0x9dc00f415982b2 0xa96410801e84ef 0x7a173c823003d 0x9e400f4297852e) (w 0x9ee13d801e84f3 0x7a0afc15f003d 0x95400f4295852a 0x95e12b801e84ab))) (q (q (w 0x7a170c2e1003d 0x58400f42e385c6 0x59e0b3801e82c3 0xa8a0b5c16b003d) (w 0x98c0b642a384c6 0x5d6131817482db 0x7a178c26305e1 0xba400f42eb85d6)) (q (w 0xc36481801e85d3 0x7a1abc92f003d 0x243400f43bf922e 0x103e466801e87fb) (w 0x7a20bc929003d 0x22a400f44199136 0x110e4e4801e887b 0x7a224c9c5003d)))))) (q (q (q (q (w 0x2b5400f4459942e 0x13f6450801e898f 0x7a2a7ca49003d 0x4cc00f457f927e) (w 0x16765a3801e8267 0x7a2d0c2630ef5 0x305c00f45a59856 0x1886458801e8c2b)) (q (w 0x7a327cc19003d 0x24d400f465990da 0x19ce1318c208ccb 0x7a33fca33003d) (w 0x21ac00f468f941e 0x1abe6a5801e8d33 0x7a35ecb83003d 0x398400f46cd9516))) (q (q (w 0x1b6e475801e8dab 0x7a377c85f003d 0x2a1c00f45938b26 0x98e13182ac8de7) (w 0x7a156cb63003d 0x5bc00f4227844e 0x1c46590801e82df 0x7a179c2f3003d)) (q (w 0x108400f410d821a 0x7e10e801e8843 0x87626f83a906bd 0x34606b80d10e01) (w 0x1c5e29e8d051361 0x15942dd838f0a1d 0x17fc12b85d68e37 0x95c17082788bff)))) (q (w 0x10c41f785be8e57 0xb6e16382da8b7f 0x1d5239ccc010aad 0x2ae44ab4757817a) (w 0x12023b0c8950362 0x7b455e44818256 0xedf 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,896308692944429096),(2,234202574994063364),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(15,66497340275413366634283060),(18,59928820097061),(19,515044718533180521813973803150),(25,563017030140936269),(27,2040039),(28,56631627628551),(32,391858250309730311),(37,4612122919823280144413),(43,1476534279),(44,16979533911),(46,56628070391815),(47,55528558764037),(48,633902377732311300382586634280),(49,55528357437445),(50,139103523110999),(52,2751758353),(57,11275468937),(58,15302590611),(62,8707854109071897665669),(65,9445881522749135315064),(67,923342939589288093),(68,631415012194254306317853589671),(72,71938096854073946101915783),(76,8191286718314249896071),(81,69520577224711166858862737),(82,1139534415682797773),(89,67076786634771),(90,53332421566486),(91,981903479848280197),(92,17047003262),(104,963870935705747542),(105,1135044006570106920),(119,120960709140613),(123,68725986533393),(124,9445881510652964102334),(125,67103057689934427164221585),(126,2535576055185477949893440275316782),(128,120960372490248),(131,1823980391623704582),(133,722988116472100183356878151684),(134,76473265994285508910686260),(135,1004423675800428684),(136,1040435979809603719),(138,1004423673720004748),(139,68725987041367),(140,76473081477279883321385105),(141,1139537714687459534),(143,8191075029339883053191),(145,1148544913673797815),(152,32040002613045330979684356),(153,1121500773101920308),(154,136904097587350),(155,876630),(156,5755942663878540451868),(160,139103590449315),(163,4686036002956273967148),(164,463926289976598566),(165,32038674262801896899411984),(168,56631157776391),(169,10773132750418941878276),(170,10773348923201055662084),(171,1153061706769203362),(172,95119098552372),(175,92919806599220),(176,125905424130100),(178,95118829854772),(179,125905692565556),(181,125905155432500),(182,774711505958502453),(183,127008962437172),(184,1026915284316102788),(185,7315357741),(186,1026915284114505781),(190,1324083581899038726),(191,1324114368627269638),(197,125908847091845),(200,6308945939),(202,819750800968704134),(203,140754602909879),(204,1035923583082487942),(205,1035927981531652233),(207,3689740669695564161032),(208,6913040431),(209,1819524075560017961),(210,139103724937380),(213,55528894357545),(214,12282208403),(216,69827377856572),(217,15436669071),(218,9408979009258304897064),(219,1026939476390822045),(221,139103053660256),(222,224855966539780),(223,2576175536713881254364135654137900),(233,4649056922773817245740),(235,532376785556143580808617926696),(236,463926292795170823),(238,60480052453383),(239,53332421566534),(240,68726724976693),(241,102266259734690),(244,4161151021),(247,59929893929037),(249,1148544363515281623),(250,9445877007603427811493),(251,105016045478050),(252,981900731069595794),(253,1153052362061512877),(254,68177841971287),(259,1067474069577007261),(265,6912786479),(268,1459221259547115524),(270,69827377618952),(271,137453853434013),(275,1139536611752910900),(276,8389042221),(282,9445881507354093674656),(283,4026900497),(286,120960708255761),(293,139103590686889),(297,68727664648261),(298,12282388532),(299,12550823988),(300,12013690932),(303,103915459944500),(304,9408852910117939150934),(305,76170443977821177584386101),(306,6778568709),(309,69825498677335),(310,8228229759804418359336),(311,1134999475543580712),(312,999917328869752873),(313,71939646596773111691591876),(314,103366442500148),(315,101167016476724),(316,103366039732276),(317,103366442385460),(318,1918646052143115681798),(319,30225359338372845508296710),(320,125351506649129),(321,14905541237436584550460),(322,127008962273404),(323,120409141018781),(330,101717107875892),(331,136901614297140),(333,136901614182452),(334,56081871446057),(335,4612122918174818156604),(337,136351858360373),(338,828757449729155124),(340,7969556445325311778857),(341,1819488887564034066),(342,1044961022799355956),(343,563003285775695901),(344,626464158473056429477840691340),(346,1144052860663316669),(347,13503588675189469831246),(348,101717040758837),(349,124258908332187),(350,117658213859381),(354,14026309640),(357,17114833101),(359,1040457422635385037),(361,3020234781),(365,1842040974185308206),(366,631416522429119541329473060934),(367,3911115110478942478342),(368,103916399468596),(369,139100906020916),(370,1139514621251829917),(371,855785096552300596),(372,139100905906228),(373,139100905775156),(375,628945781760990156851004973196),(376,1135011022429847605),(377,127008962355252),(381,56631426211849),(383,6510207044),(384,76473007712841931343569056),(388,563005483322351657),(389,138555176222816),(390,846777897297674292),(392,16712007905),(395,887298196832829572),(396,896305396087570564),(397,950348591616016516),(398,124804368744580),(401,4685950424115510059037),(407,125358017388676),(412,5172633488774476053746941877870742),(415,1153045214363574432),(418,32040113293509773102587926),(419,4686036002956273967145),(420,37782843009601635076464693),(421,126458200178887),(422,123709958054038),(423,126457663250566),(424,140204444344510),(427,1121499673590530100),(433,9408956492909435781240),(434,1567320846489067548),(436,1026874047126208553),(437,1837526928123871308),(439,923326993851793540),(441,14811038588914363713847305),(442,932334193106534532),(444,1148555906038071348),(445,986377388634980484),(446,119860593524899),(449,51132458631176),(452,311994441502525245712717168658),(456,892973),(457,1139537164662710374),(459,139103723774005),(461,121509860581509),(466,4612163453320512069685),(468,69827377619015),(469,572024229395554372),(470,38387453479846891496267846),(472,1842030525603495980),(473,68725987065947),(476,140754200338657),(479,851275997957562420),(481,932349587209011350),(485,1010278759624158794880123502609),(486,968389382498730167),(488,68725986926609),(492,77379554490089513927573649),(498,121504558719036),(502,9445881522747390787746),(507,122060287959187),(508,311998672742772285979383660580),(509,1116971880478941278),(510,136901479923764),(511,1040449725517127830),(519,1153058409375260724),(523,101167016550452),(524,9298019301845458190388),(526,58830785126470),(527,855785096552194183),(528,990910677626429492),(530,4026867729),(531,101167351906356),(533,7969961829217642086441),(542,1139514621251829812),(544,17114554525),(545,828762948495392820),(546,307041169856085835646069489692),(548,1031425481684066356),(549,262474421894859233588567752708),(550,972846245767192617),(551,32040076413534073967443996),(552,9371972879435570782249),(556,118208037281844),(559,6510190621),(563,8707908163813708087502),(564,37480611536681379444654108),(565,1139537163924217958),(567,15101255830),(568,7674624745370176069774),(571,1139540462795194525),(576,1153045214564819101),(581,1153060606586618013),(591,981897982156013608),(592,319495),(594,1139533865389334624),(605,1139536064412590180),(611,9408979010355668992052),(612,314474553005990655443782287404),(616,123709488234653),(617,6510190600),(619,2535563674272304291895293711007748),(620,38387305721221424168878084),(622,120407261945996),(623,69827377635407),(626,302088200883787143912926838834),(628,15436906723),(630,999917328870793351),(632,572015432631230505),(636,1013430327178879126),(637,1044962121573064870),(638,140204712501300),(639,9187491980684071469263),(642,963856090553565245),(654,139104932782237),(655,26374217734),(656,1416267481563093019560134296756686892281741356),(657,38085074455495893823635532),(658,14698610845),(662,9297915703657442803752),(663,9150440845105727586454),(665,8265145765950108827744),(667,4612235513113774497852),(669,38387305887874955239399465),(674,4685950429614880137245),(675,139102650925213),(678,4685950405422537129990),(679,1116996072956526644),(680,855784546461073543),(681,1026944425064693846),(682,15101255863),(683,1819524075560099884),(686,75264192533130754302672936),(687,1639370194458083372),(688,1639378441399271468),(696,62871005538427247334113413),(700,13503588686185123004494),(701,1648386740299874350),(703,6789203555527171481652),(708,1148557007630123060),(709,9408884439714383716527),(710,11275468822),(711,140204511453359),(712,1144045712428351662),(713,77078356174431381487894580),(715,3689614556259667820550),(716,12818817077),(717,8388976681),(718,1026922426577354792),(719,9445795942808457617584),(720,9335174023513095077941),(721,56630687965263),(722,84672462872628),(724,139103120875677),(725,7674638256168252850309),(727,55531914207237),(735,8449622216636043550926),(749,1121522216464916676),(750,38084963802053049397657676),(751,1148540514217558056),(752,68723436593188),(755,10847149437785721061416),(756,9408771827179080302737),(762,9408965495159814340742),(767,1148542163887808564),(769,1144052860663316666),(771,37782953708079925550268453),(772,125358822842500),(773,16711950520),(774,16846094532),(778,125906363686964),(781,269902968603732939256145231916),(782,8412634140247971733645),(784,101167352021044),(790,19797352454),(792,572025878998401077),(794,1013431426019033128),(795,4697686021),(796,9482775003198496850098),(797,1157563659545428159),(798,127008962699471),(799,968387180119597189),(807,9408636703796895031348),(812,1153060607525888052),(816,213856219611140),(817,68722228437009),(818,140754468184116),(819,140203706269883),(820,218254266122244),(821,1751958533056086060),(822,222652312633348),(823,3318039),(824,224851335888900),(825,887303695867617333),(826,3318031),(827,3252501),(828,6510116881),(829,3318037),(830,3350805),(831,9408839381174766108724),(832,3252503),(833,140203236565063),(834,32039854985043497118449708),(835,8523595835),(838,3219749),(839,9408623198495906701364),(841,3350821),(842,69827176439887),(844,103366442246196),(846,3350823),(847,1769972931565568044),(848,1787960941393371154),(849,1783483730447679532),(850,1769946542883889170),(851,1819512527466643500),(852,15101296855),(855,1031427681043161140),(856,1751958535203831884),(857,1769972933713313868),(858,7181492294),(859,1148555359436914878),(860,1031446924644434117),(861,999917328869752840),(862,139100570230836),(863,572024229798355023),(865,3252549),(866,3318085),(869,3252551),(870,68916889132195394822053940),(872,1824016129241759820),(873,216060880781411),(874,9445872497402972487732),(875,1751969531729395758),(876,123709958054086),(877,101167351103496),(878,32040076400018327283007504),(879,16778977443),(880,3318097),(881,122408425141372623522463797),(882,1144037465621446861),(883,1148541614803321039),(884,1148557008100360354),(885,80273342496875),(887,1044961019980455988),(888,756685010740740136),(889,1153058408301518900),(890,1026900988382969956),(891,1134987379439861884),(893,1143994578694602878),(896,963850593599782998),(899,100065357119620),(900,756672915240050728),(902,1035908187637710950),(903,1008886589873487968),(904,828762947891413044),(905,633902377621617324592161013894),(906,7342659925882862485639),(907,9445872513349582356668),(909,9445777926760680521892),(911,657604719426961424),(914,139102583545977),(917,102815344336948),(921,102266460979345),(922,572017632728301606),(924,38387305874355907872497693),(926,1040432681274671254),(932,67627347927078),(936,1837528577726980174),(938,1787976883573596178),(939,218258896920605),(940,16980336856),(942,981902380337037398),(943,8449581671041633067068),(944,314474552821491688408776933404),(946,9408974512256620175567),(948,37782843009601632928645164),(949,9445795929614452318384),(950,76170591772475986719899784),(951,55531914272813),(952,9224227824150620070045),(954,9408884439714182652111),(955,7932987261437885997188),(959,180229),(974,1117012568181407864),(980,8389402701),(984,7674764365205163180177),(990,32947139744644019507281964),(995,53332153065480),(996,9445804950009323200717),(997,138555177050236),(998,68726255362056),(999,250093509938992619872183500836),(1000,1116972980930379896),(1002,1787980734951243780),(1007,26642399250),(1014,56631426015279),(1020,69825498636367),(1025,56631627620431),(1030,2150185511497016057568175887368198),(1032,314474552821487180410968842286),(1034,15089900570890291265540),(1038,56631157776466),(1042,140204444491960),(1043,69827377741886),(1044,8523210793),(1045,217711691661358),(1046,56631157776406),(1048,1071984270166614182),(1049,1153061708313116883),(1051,180241),(1053,140203236565127),(1054,16846127320),(1055,1153060608667255000),(1056,4685950409270827917318),(1057,125908847100037),(1058,968375087236694163),(1059,60480052568134),(1060,139104932896984),(1062,140204712886460),(1063,9445881510652762488994),(1064,1148519072331514006),(1065,1148519072331612310),(1066,1153045214162165920),(1067,9335043388883439165585),(1068,562979093835259945),(1069,77078245372370848803291298),(1070,69825901322327),(1072,68727664902197),(1073,9298010288047657279635),(1074,1153060608197492924),(1075,4686036002956609306684),(1076,123315045764145496264917068),(1079,310776963470000134),(1080,139102718148765),(1082,1153060607593390268),(1085,1148522920622260386),(1086,67103352950414751847989380),(1087,69825498669118),(1090,140204712927420),(1091,262469584678947758278638190596),(1092,77380550686333686760734917),(1094,14430011485),(1095,14610393321811267534877),(1096,55528894308390),(1097,1450044),(1098,69827377725500),(1099,9408884439714115485872),(1100,10939768894),(1102,140204712419449),(1103,33551602663466231273193518),(1106,13503584172140067930182),(1107,262474420308376188456381071364),(1109,14094467165),(1110,138548935098421),(1111,463926291520200745),(1113,572010484829143110),(1114,139102919516317),(1116,3020234788),(1118,1144014920800567422),(1120,140200551669881),(1122,572010484829044758),(1123,16711868509),(1124,69827377856604),(1125,77380034150470326601253037),(1127,140754200363223),(1128,631425288912419899384035377314),(1129,88860106489280708055728134),(1130,1148555905367113890),(1131,8389042224),(1132,120411020517526),(1133,1135030266232430748),(1134,140754200363233),(1135,12215091253),(1136,5369282601),(1137,136903694672041),(1138,1237000),(1140,4698177577),(1142,67102135271651103778979985),(1143,4021845109566949605384),(1144,16711983329),(1145,1017933926738911410),(1146,4686022489958167199788),(1148,69827176153135),(1149,441403896880578610),(1150,1071986469256175665),(1152,27179327494),(1154,3221561382),(1155,16912310364),(1157,9408839381171007447110),(1159,6510313489),(1161,563009333827764284),(1162,1783483732595425356),(1165,1143993478645817425),(1166,141303955308668),(1168,21104030004188964249659398973441818668),(1169,572025878663061551),(1170,1139538264443338916),(1173,14831853585),(1174,69827377602630),(1177,11275468809),(1180,139104932921528),(1181,139104932921560),(1185,1148555359906676919),(1186,1153045214363582624),(1187,1148555359906652350),(1188,140203706245310),(1189,6510272591),(1190,8389115933),(1191,68725986951197),(1192,14497276100),(1193,1153061709319880894),(1195,32947139726638968994381852),(1196,14497235037),(1198,1044961022799282309),(1199,1237033),(1201,335894),(1202,140204712845475),(1204,855785096552300595),(1206,6510329873),(1208,139648446742581),(1209,137454121574547),(1210,1117016417478754424),(1211,97867072192659),(1213,8117540225481078906921),(1214,8389001245),(1216,1153052362061488304),(1217,136904768676024),(1218,495452589698629654),(1219,140754200305848),(1220,936844940499099784),(1222,1013430327178879174),(1223,9150553435095270719608),(1224,17114554531),(1225,69219342092158518741434525),(1226,38387490413869084560539692),(1227,56631157776422),(1231,9445746397715736682656),(1232,9445746394417134690464),(1233,69823804758733514997424190),(1234,7969556445325915815973),(1236,8781474434586324025489),(1237,129757943210147),(1238,1040432681274720431),(1239,56631426146372),(1241,56630687973398),(1244,122609976574115),(1245,127008962560166),(1246,53330877685777),(1247,140204712960188),(1248,140202833838225),(1249,138551150108828),(1251,262472003637472711597468532780),(1253,60480052568102),(1255,6789226047682825166935),(1257,1013423728363749521),(1258,8117414159882596360325),(1260,56631627538470),(1261,126457864577158),(1262,14429741119),(1263,1013430327178879111),(1264,139103322177746),(1265,10939768893),(1266,69827377872958),(1267,138550680191037),(1268,9445881505702342918306),(1269,1135033560404377661),(1270,9445881505701738938530),(1271,125909182644429),(1272,139104932864184),(1273,9445746397716005191887),(1275,139103322169540),(1278,140202833797270),(1279,12349366324),(1280,999917328870719671),(1281,140754200223928),(1282,138553566355580),(1284,1139540462862303411),(1285,1148545463832068262),(1286,387322213545590788),(1288,572018182081609791),(1290,4095636594410358423596),(1292,32947139744651717431099436),(1293,69825498669085),(1294,5369266217),(1296,140203236532407),(1297,140203236532443),(1298,8523309085),(1299,108313439338637),(1300,1153045214363517085),(1301,1117015317564457080),(1302,56627600588807),(1304,130300651741244),(1306,1148536114761842854),(1307,8388976657),(1308,16912310332),(1309,8412706204990915739805),(1310,1324114921604702248),(1311,1153060609606852828),(1312,68725651243067),(1313,1117010915222388856),(1314,69827176046639),(1315,1153051262549884977),(1317,2751774725),(1318,14462711276232793178152),(1319,15101255837),(1320,4575283472122610548780),(1322,53332421566493),(1323,5838807047),(1324,1639378441399271473),(1325,77379554481079015601078406),(1327,7181475876),(1329,67103315912816914985099409),(1330,9298127387684947132540),(1331,32038858743756181790359570),(1332,8389361709),(1333,1013430876867543236),(1334,8389361723),(1335,84030527453283572449992722),(1336,1153058409173934249),(1337,8523849787),(1338,56631425687559),(1339,1148522920622260345),(1340,59380540940324),(1342,26642366473),(1343,59380540940356),(1348,68727664844845),(1350,8523702366),(1351,56631627014151),(1352,14765711556),(1356,8523317307),(1358,8302030208960289603637),(1359,490947890089598984),(1361,234202575329607684),(1362,108312969494662),(1364,110016861820443818581393452),(1366,1117015867655897298),(1367,968378385771675814),(1368,1148544913942167758),(1369,68726255534157),(1370,77380661434351570652512413),(1371,123709152592029),(1372,68725852823612),(1373,9298167939327409668252),(1376,932341890627543180),(1377,9445872513348978147415),(1378,127008023109777),(1379,139102919524548),(1380,9408852906269715611783),(1381,1148548762098712766),(1382,1819512527466668073),(1383,1044962122311065775),(1384,7674638247921580048519),(1385,8523218991),(1387,122060220711062),(1388,4161232925),(1389,314468809981099630207420448812),(1390,76473265944715673285705885),(1391,136904567431383),(1392,56631627382820),(1393,8301823051074750234764),(1395,125358822801540),(1396,5839044627),(1397,6912925715),(1398,1153060608197230779),(1402,3910970977696532807689),(1403,140754602909886),(1404,75264081708555524902273188),(1405,136903627415685),(1406,1026940576305135822),(1408,77380661366798129219485894),(1412,14942434715138039472204),(1413,14610393321811267543116),(1415,6510329935),(1416,25841275027464),(1417,1139548160719028412),(1418,16711868612),(1419,16711909591),(1420,140204444549335),(1421,6493974569610130817159),(1422,1148536114828992690),(1423,1135030815988236412),(1425,68725987065885),(1426,68726724984891),(1427,14967087201),(1431,140204712845519),(1432,69825498677327),(1434,69827377872990),(1436,8117490733720645378193),(1439,936844940499099788),(1440,140754603163823),(1444,139104932790456),(1446,12027736550504988786756),(1447,56631426293839),(1449,8486475169637499846790),(1451,56631426162767),(1452,14027382852),(1456,14765744324),(1460,129757876101284),(1461,9445795937860856701104),(1462,140204444524728),(1464,824251100920053800),(1465,972895730301067399),(1475,1153061707239112879),(1476,8302034753247350751377),(1479,8301967182757513920662),(1480,1153061709118496990),(1482,1153061707440578750),(1483,60480052568151),(1484,125908847050885),(1485,1153061708313141438),(1486,140754602811582),(1487,1139548160517439645),(1488,17114833071),(1489,972895731106570390),(1490,88255274414892394825711620),(1491,1148557009912316094),(1493,14497235149),(1494,990843600907141190),(1495,8389115957),(1497,4161085457),(1505,999917878962151559),(1506,136904097587335),(1507,8560050449808729710601),(1509,136904768757975),(1511,9445872513349582553256),(1512,139104932896993),(1514,77380661308244735987212496),(1516,9408852908469007302810),(1517,8264943077023875334207),(1519,68726725247029),(1520,68723033915428),(1521,7563957791726800871560),(1523,1117020816129425449),(1524,9445881511201579065520),(1525,69521425955105635693084806),(1526,824256599484973119),(1528,1071983719874216099),(1529,1148518522240155798),(1531,1139536614907412668),(1532,140204712960220),(1534,140204444549304),(1535,126457663250599),(1537,30829121195326570865147908),(1542,572013783833829438),(1543,32040297616812779986280454),(1554,1324083581899038729),(1555,10847149439983603220486),(1560,563017029805056045),(1563,13221101638),(1564,130298906689572),(1569,55528357437448),(1570,828762948495523990),(1572,1139538264174731440),(1574,136351858475049),(1575,15101255876),(1577,8389484597),(1579,572025879535558743),(1581,999917328870719511),(1585,139104932921569),(1586,10773348927599706152964),(1587,1035907085978312785),(1588,16846127300),(1591,27447959558),(1592,16980386007),(1593,8818507533770757832839),(1594,1148555359436914863),(1595,1148557009912447198),(1597,68727664771117),(1599,69826371084375),(1600,314468810017979606455237853228),(1601,262472608284899501992690466820),(1602,15235514564),(1603,6510329933),(1606,139104932520105),(1611,8412679160296561352741),(1612,1134986279256858705),(1614,32038674249289998237229062),(1615,1008926177124515936),(1616,32039854985043494433767428),(1617,8389492795),(1619,1153060608667254963),(1620,124809201172684),(1622,14610298741271156154444),(1624,77078245444448234050519202),(1625,1022421581300023446),(1628,140203236565158),(1629,454892702644117512),(1630,1071984270166999175),(1631,262474420123940274566078980100),(1632,1040453574143393927),(1636,454896551270432809),(1638,70126220757660545743331415),(1639,77380587548290036698243229),(1641,3221561349),(1644,712711),(1651,1153061708313141311),(1654,490917101146767368),(1655,3221561380),(1657,140203236565190),(1658,16912310325),(1659,32039855025575894637199399),(1668,129757876101316),(1671,9408979010358152020125),(1673,855785096552431751),(1674,69827377356839),(1677,1135026966690889852),(1682,477415098693165062),(1683,140754602934447),(1685,140200551743650),(1688,7231862353554427674757),(1691,633902378433319108630298624204),(1692,1819512527668027438),(1695,563000534983155748),(1702,105015642783906),(1704,14462711280079942778886),(1710,1008906931979452512),(1716,69827176136751),(1718,139105067081944),(1721,1116993323036344440),(1724,1121522215793655977),(1728,136349106503689),(1729,1044962122311000230),(1730,1117016417612955768),(1731,1139534415548506272),(1732,1148554259388268664),(1733,1139548160047980764),(1734,1139536614974103716),(1735,56630687858729),(1736,262472608284899501991146864644),(1737,9261310487120478986302),(1739,9408978992213727133853),(1746,125908712800453),(1750,60150848751903525773131908),(1751,1135007721545826428),(1752,1040432131183337622),(1761,70126220757663846895992982),(1762,53331011706888),(1763,140202699489462),(1765,6493961058811382956168),(1767,57430765657770606170251351),(1770,8818399452329718177942),(1771,837764099563708551),(1774,9445872497402972487837),(1776,1153061706232332450),(1778,8523251547150365147271),(1781,56630687858696),(1787,38387896242240906133602348),(1788,77380034150447230279761988),(1790,67102135271651103980306574),(1801,1130507972356915350),(1806,140204443983974),(1807,633900261816956547207403905144),(1809,9408979015856448528546),(1810,1022421581367271574),(1815,127558852305022),(1822,1819524075560075308),(1825,1139532215585407016),(1826,139102717714579),(1831,139103053307932),(1832,140754602811567),(1833,8117414157133615865989),(1841,139103053660188),(1843,1819512527667970077),(1845,571983915489803958286568579094)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2732981 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fc43b9ca050fc5 0x1e0e0b783688ef7 0x19b23c3c14519d9 0x31405f81a3145a) (w 0x157e1c5855e8f27 0x1e6e168861310c2 0x1e6a3cfcb090ed1 0x29cc1d8879b8dfe)) (q (w 0x17b43c981451052 0x2fc5478a0c8f27 0x1f743c98963018a 0x1e8e34a86848f43) (w 0x16ca3d2c3f315cd 0x25da3d3c95303ee 0x5342af47ab84b2 0x157e0e785e103c2))) (q (q (w 0x1cdc26584950095 0x12e3c4878b04de 0x1234654856308cd 0xfcc1f881f8891b) (w 0x199c04d81e283f3 0xfc62c184c1078a 0x143a027c04f0e29 0x315a38ac56702ce)) (q (w 0x21ec32144c98992 0x1eb652b8c6e8c87 0x164a025c04b0f2d 0x11840254593852e) (w 0x12e26280f50f2e 0x1e545d382cb0bbd 0x1e2418386050e12 0x77431688d28f5f)))) (q (q (q (w 0x15cc19b82130f8b 0x48c32a878f0c8e 0x1e2c2598789060e 0x1c623d7c7af0096) (w 0x1f4e06488371382 0x6623d7c5550f5d 0x49411180490246 0x12cc18387d30a5e)) (q (w 0x1ebc39b812b08fa 0xefc0b2854e8247 0x1bc42e788530546 0x63c0c986b711aa) (w 0x12c39b81ad0ea6 0x1e2c3ca878900b2 0x1ebe183852f0246 0x29b429b84570d65))) (q (q (w 0x1c0c385869f05b6 0x19242f58a890af6 0x272c0d08b4f0ae6 0x1e443d7878f09c6) (w 0x1e2c3ca87890e12 0xc1c29781770246 0x265c3c745378c56 0x123c183852f02ee)) (q (w 0x1cf23d7c4bf0f12 0xe741df82050546 0x1bc4042832b021e 0xf1c3d7818f0326) (w 0x1cdc0d68487099a 0x177c3c480590096 0x1e543a9848f097e 0x48c3c583070a5e))))) (q (q (q (q (w 0x8a44b4827e821f 0x286213fc2a305a2 0x1e440e98b251296 0x23b438c45df841e) (w 0x1cf63a981e5146e 0x132653984c904d5 0x29b422e84570bbd 0xc3c10784c903a6)) (q (w 0x1e3c3848791062a 0x37da264c78d02de 0x184c0d8838b02e6 0x1a7c52641738bda) (w 0x3a40f1820b1022 0x1e2c23e812b020a 0x1e4419b892d028e 0xb1c302826f0ea6))) (q (q (w 0x17642a7816705aa 0x1e3438482d10582 0xb1e0b78784828f 0x3d45cb81470ec1) (w 0x315c59a849d0f22 0xe4430d41478e12 0x1e4413786130362 0xbdc17c85ed0c0a)) (q (w 0x2cd424e81470bbf 0x327428c41478e12 0x170c1f4817305aa 0x18bc19b8151082a) (w 0x1e4417c82f7028e 0x24b440841478e12 0x12742bb894d0ec2 0x209c4f28337092e)))) (q (q (q (w 0x51e3848791028e 0xb0416882c70d99 0x5460a3878f0e12 0x3d4095847d0ec2) (w 0x1e2c24e87090f22 0x177c1874173892e 0x181424e817304de 0xa0c18741738e12)) (q (w 0x48e09187848507 0x336448082830f32 0x1e2c2ec879105ae 0xb1e39b87091646) (w 0x2bd22efc855093d 0x25f453480e3041e 0x100c22a8a6d129a 0x27843cb8791017a))) (q (q (w 0x1cda30dc43107de 0x3241eb861b09a2 0x186c31a86a88c37 0x24cc1e38b888c37) (w 0x100418f835d06b2 0x11ec23e852c8c6b 0x10b4198863508aa 0x27f43cc843107de)) (q (w 0x2e52216c4ad0c36 0x25142ef452d8caa 0x1e3c19b87c48bbf 0x195432385730afa) (w 0xb1c24781730f32 0x25f418782f5041e 0x1c2402c873704de 0x1482163c42d0f12)))))) (q (q (q (q (q (w 0xbdc0b9838b0722 0x17b40a388950362 0x1e4410781230f32 0x10b43c487090bb2) (w 0x14862f6852082e7 0x5ce18781730629 0x1e62091c5d90245 0x11f40b9812302a2)) (q (w 0x10b43c482c70256 0x9ac0a380fc8247 0x248c62b87910752 0x48c3c584970066) (w 0x227a07ec7090bda 0x315c3c881470ff2 0x17b424b80331246 0x3f445983e90e12))) (q (q (w 0x1e2a07ec1230f16 0x1a3a0a3c1231296 0xefc0a8c27902ce 0x9fc3c6818d04aa) (w 0x43c29b86f10a5e 0x1e1400d8307035a 0x1d4c06480cd037a 0xec338410f8816)) (q (w 0x106c3bf80e30077 0x321c22b836b021e 0x17643c881910996 0x12c39b87990e12) (w 0x48c3c5840b01fa 0xfc20b9c14700b2 0x22ac1cd84cf078e 0x2a9442d85cd080e)))) (q (q (q (w 0x76c00381ad091e 0x1cdc3cc87530d1e 0x16420580fd0096 0x9fe091878b02e6) (w 0x17ac30984551559 0x9e4160885b0b9a 0x1d4c34781db04fe 0x12c39b87090bb2)) (q (w 0x5cc24780590816 0x3f43cc81230f16 0x59413c427f84aa 0x1cdc13f816584be) (w 0x48c3c5840b0096 0x9e213fc25500b2 0xb040a842c782ce 0x14bc3c684c9031a))) (q (q (w 0x2dc4378873d0a6e 0x14574833104fe 0x1c242ec875304aa 0x38c02d877f091e) (w 0x5cc0d68799060e 0x102c07e804b0e6e 0x54602c81230f16 0x74c41587511649)) (q (w 0x2fc10786690ce2 0x2ebc168822911ae 0x1c243c8878502a2 0x16c3bf8173028e) (w 0xdaa0a8c0fd01c6 0x12440a8810f0f52 0x12c39b814702e6 0x17643c880fd0f32))))) (q (q (q (q (w 0x1e2c02c87090816 0x1e4560404b8246 0x22429740fd8c9e 0x36c58e8a010852) (w 0x2ebc17a8785097e 0xfbc2ec87990546 0x1e8a044c04b0f12 0x117422b81ed14e6)) (q (w 0x22544308d69062a 0xeca087c5ed05a2 0x12dc13641478926 0x1e2c3c8810e82a3) (w 0x2ce2044c0890246 0x82c16d4173890e 0x3a40ff828303c6 0x414084836b0da2))) (q (q (w 0x9b60a3845508ba 0x1a1413fc2f911f1 0x23242678c7b070a 0x17b4539814704da) (w 0x1c62136c7530f22 0xf1c1e983c5012a 0x1e2c2c18003099e 0x12c3c481510246)) (q (w 0x36404c43a9893e 0x2a440ff8aa51a56 0x1e641d484550212 0x17643a9854f04da) (w 0x22422c81230f16 0xe7c025878902a2 0xf6c2c64099893e 0x100c064842307e2)))) (q (q (q (w 0xea46958455024a 0x1e240a883ef0ea6 0x9b624f809b0096 0xa0c22e84570da1) (w 0xefc1368799112a 0xe7c04c82c104be 0x2243a98791093e 0x1c6204cc1230f16)) (q (w 0x8b4054826d8cf2 0x7c1608315012e 0xe641c78a3b0de2 0x2a4418f83290656) (w 0xfbc3a98099090e 0x22422c81230f16 0x1e2a00fc04b0f12 0x12c3c48123047a))) (q (q (w 0x4a404cc7191256 0x7e091878b003e 0x8f6091826d0f15 0x18fc37880d9023d) (w 0x2d8418f823d0252 0xddc23a84b701d6 0x12c3c48459003e 0xe8c591401f8112)) (q (w 0x184c2f784cf055e 0x1cdc137808988c2 0x1814091878b003e 0x5445008784803f) (w 0xfbc203832b0006 0x1e5c24481230f16 0x3660258789003e 0x2cfc2b4824715b9))))))) (q (q (q (q (q (q (w 0x133404083c70152 0xc500848f02a2 0x6b409486f1011e 0x36424483ef0ea6) (w 0x12c3c4801f0f2e 0x1aea06cc1230f16 0xfbc08fc96d091e 0x1e1406c8098847b)) (q (w 0x390a04cc1230f16 0x1cda06cc1b5165e 0x3643c441b58186 0x36600f87970096) (w 0x280453e848f111d 0x1e44001878501c6 0x283401f81008007 0x30405e800301c2))) (q (q (w 0x1cdc3c281d71c86 0x12c3c483ef0132 0x48c3c580d90f32 0x542001c01f0f2e) (w 0x1e5421983ef1756 0x36c3c2401f8006 0x10cc1f7801f0852 0x100a00fc0030f2a)) (q (w 0x13fc26a83dd03f2 0xc3ca865d086e 0x12a04cc3e50097 0x181404c826f08fa) (w 0x194c03087848133 0x1e6421b84c50aba 0x18604c80030f2a 0x1843e5847b0095)))) (q (q (q (w 0x103a025c0030f2a 0x1e1429e86570186 0x1e54069878900ca 0x12c3c5801f0006) (w 0x178c29e806480c3 0x2b0c3c440998cae 0x18439b8489003e 0x1e54025878b01a6)) (q (w 0x1e2c06986570006 0x12e00187950096 0x390c1db83c10b61 0x12c29e8563179e) (w 0x19400187950cae 0x6d200fc01f0f12 0x1bcc25885df0256 0x1e2c21b804b0f0a))) (q (q (w 0xc3ca801f01a6 0x7c069878b0cba 0x2f3a001c0030f2a 0x7a4189401f8cae) (w 0x26344ef834e8097 0x8343a44061886a 0xddc03040d3948a 0x15dc4f24061806e)) (q (w 0x40623f887481b3 0x1892091c4b107b1 0x1f420a8c47b1ada 0x6d6001806f00da) (w 0xeb20ebcc810a41 0x7a626f8575093a 0xea136c6af0005 0x761b08359003a))))) (q (q (q (q (w 0x195c28485cb0c45 0x25ea01dc5630a7a 0x11ec14b81510582 0x14f43ec89f1086e) (w 0x1ecc646800318c6 0x28b450641518cae 0x2fc06280370fb6 0x14f41b4819d192e)) (q (w 0x28320a8c1510fae 0x5444b1426f807e 0xabe61c862882a3 0xec38b81f50ce5) (w 0xee32b8037137e 0x138c15784890579 0x1f6c01d87d9192e 0x195c0ce8151006e))) (q (q (w 0x1f94516854c8077 0x168464b87b31b2e 0x1f7405f82bd0912 0x67401b87db0ec6) (w 0x103c3d9403b8076 0xee32b81510076 0xec0018c8d0f65 0x1924260875c8077)) (q (w 0x10943904151928e 0x11ec43282c1025a 0xc0463441f58cb6 0x196c23d8a3f0bf2) (w 0x92c0fa8002855f 0x9fc16d41f5855e 0x51c368836b0506 0xa125c5ed07a2)))) (q (q (q (w 0x58400141cb8396 0x9fe24b882682c3 0x2eb2141cd790005 0x16da157c49d09be) (w 0x71c00143018ace 0xd6625e8532838f 0x456260839b0229 0x1d821b0c2971049)) (q (w 0x209c2bb85751022 0x36121bbc5ed0c66 0x3ec0498ae30102 0xea6047811c81f7) (w 0x402157c333055d 0x1643d941018cb6 0xeb632a8bd48667 0x1d6a1e8c5550e0d))) (q (q (w 0x1640328779191a 0x248419b852087b3 0x29cc64043e58d0e 0x2a240d88d6907ca) (w 0xa1f8c5ed13c6 0x10a638684239b1e 0x1bd41bf86eb07e1 0x1c0419483d90dee)) (q (w 0x38721ecc31707a2 0xfc621b88e30846 0x32441b89c10e3d 0xfc43e888c10526) (w 0xe5409e813f063e 0x1c0418b83d90f02 0x1c321cac70707a2 0x14c421443d99b1e)))))) (q (q (q (q (q (w 0xcba1f8c31f0a7e 0x28c44d54423872a 0x16437b89e307e2 0x23c43bc43f1862e) (w 0xc5c1e8870107e2 0x19541dc43f18846 0x14b44c8837c8773 0x1e041dc87d11182)) (q (w 0xc5c1ca842307e2 0xe56457836886fb 0x1be424986870cd5 0x7ba1f8c56114a2) (w 0x6845a783f1070a 0x138c53f8ae103e2 0x1bd418f86eb0e1a 0x1c3c38089650df6))) (q (q (w 0x7be18b877d06fa 0x18cc43f8a45113d 0xeac1bf89dd0626 0x144436f832f0bd6) (w 0x1bec18f86eb03de 0xdf4387870112ca 0xd720f7c3170efa 0x1c7c4748003178e)) (q (w 0xc7429586790662 0xc5c09e8aa5063e 0xda2197c37d0e1e 0xcbc29c80030612) (w 0x1c3c0f786f5063e 0x2ae41d943ab86fa 0x8ec35686b307e3 0x19e40d089e3062a)))) (q (q (q (w 0x138c18b86eb135e 0x29fc2ad8ae103e2 0x1c3418f837d0e1e 0xeac38683950dea) (w 0xdf4387831f03de 0x51c56d41ef8dea 0x51e2f684970d2a 0x7bc18f803707b1)) (q (w 0x32414982a0872b 0x22644b189ff05ea 0x67409e813f0612 0x67403286f7072a) (w 0x7bc37a8317063e 0x324149875a8613 0x17721cac13d027e 0x14e438684e3135e))) (q (q (w 0x2d40718055038a 0x83c2ad8147072a 0x244c17a822d03da 0x1bdc4f18899062a) (w 0x2a9418f86eb00b2 0x1c3c37a8317027a 0xc2400181ef06fa 0x924033871e816b)) (q (w 0x4f45528055038a 0x1de418480030a86 0x37aa0a3c317016a 0x1de401b870d063e) (w 0x7bc0a38317016a 0xa642d38af8816b 0xc5c09e875b14e2 0xc7405a853d0a12))))) (q (q (q (q (w 0x363c3804147954a 0x1e4c3c08651119e 0x1c34275831f0dd6 0x14f449286f7006e) (w 0x2d418b8aa5063a 0x1d6a0a3c1470006 0xc5c0a389ff052e 0x2d4298832e828f)) (q (w 0xc264f1831683df 0x19c453e8a7501c5 0x117422b836b122a 0x18442de8617135e) (w 0x156405f80c50612 0xdf438781ef0e1a 0x1c1a184c6eb063e 0xc5456680030c2a))) (q (q (w 0x115c2de89af0da2 0x185c592861108ba 0x156418482790582 0x2d40f7870d027e) (w 0x2a9418b837d0e1e 0x2262184c6eb063e 0x258c06482a117da 0xc18b813d027e)) (q (w 0x4fc5528277028e 0x30c4554432f862e 0x1bfc1b584570bde 0xcbc05f80c50ce2) (w 0x287419a833b079e 0x26ac29f800311d2 0x1bac0f7870d0612 0x13ac1be870f063e)))) (q (q (q (w 0x28020f7c317016a 0x153413b82a11372 0xcc419d89630162 0xfbc4b286fb11d2) (w 0x3634392870d0006 0x1bac0f7877d050a 0x4fc552831f063a 0x1f4405a83170652)) (q (w 0x393c54840b5828e 0x27dc38783690186 0x51e05a81410816 0x2d40a080650e01) (w 0x50637b8003028e 0x30c3ad829504ed 0x4ec09f8a911c9e 0x4fe37b8141016a))) (q (q (w 0x1de40a3cc8d0e0d 0x1bdc0a0813f0e4a 0x7c29e848c827f 0x199421b814700ca) (w 0xdec02c879d0cae 0x1bdc09f836f06ea 0x7c0a38098803f 0xdbc37b80590f3a)) (q (w 0x7e09f837506f6 0x1960618e63080d 0xdd418d80b5003e 0x10ba00fc6f7027e) (w 0x1bea04cc31b0632 0x38c53e8b0b0b12 0x132c24780990192 0x1c3c37584cf079e)))))))) (q (q (q (q (q (q (q (w 0x151c00c80bd13ee 0x101c22a801f0e02 0x2d409f831b0dee 0x4fc18d837500ca) (w 0x98200fc0b50dee 0x12f45e140998956 0x34606d80d0827f 0x8d20a0c4ad06b1)) (q (w 0xdb416741478caa 0x48e096812283df 0x1ef211ac00b0ae1 0x2d444642618a92) (w 0xa862a5889e850b 0x34a167c5491431 0x17b46b440d38422 0x3f600580fc8423))) (q (q (w 0x7a2184c64d0f4d 0x138c01c41e9867a 0x6fe1b381be8073 0xa18bc5430005) (w 0x91400142438486 0x56e0ad8002848b 0xa0acc1590005 0x14fc001432f8a82)) (q (w 0xd6629a8002867b 0xa1bec5390005 0x92400142998532 0x8fe11f80028493) (w 0xa037c06f0005 0x57c001406d80da 0xa5614a800282bf 0xa0c0c1810005)))) (q (q (q (w 0x61400141838306 0x6260c48002830b 0xa0aec15d0005 0x6bc001416382c6) (w 0x6e60dc8002835f 0xa0c3c1870005 0x70c001429b8536 0x7060e080028387)) (q (w 0xa0e4c1c90005 0x6740ca4003838a 0x6660ce8198832b 0x5b20b8c19d02e1) (w 0x674039416d833a 0x1c60ce807080e7 0xae20e2c19d0545 0x152c1c4419d833a))) (q (q (w 0x2a4459381408547 0x2d407180c9085e 0x1ac1b7831b0632 0xb643c381b08573) (w 0xae615c833c86df 0x183a1c4c4bf15ad 0x119c2f68559111a 0x1c1c50084bf0df6)) (q (w 0xc6c18c80b5063a 0x7c15c837506f6 0xe560b0850a8573 0x141c285820102d9) (w 0x8060c4852a82db 0x17921d5c33d0a15 0xf663e88317035e 0xc6c05a88ab04d5))))) (q (q (q (q (w 0x194438786fb0276 0x260c38083d90cba 0x6be3e88317035e 0xc3c18a820f07f1) (w 0xb44375817503ca 0x34fa0bac143003e 0xae421c840108aa 0xc6c0a180b502ea)) (q (w 0x18ac09d801f05a2 0x5d64558d3e8277 0x14342ac88ab17bd 0x5d60ba82b98286) (w 0xe521ecc2210329 0x14f40b643f9867a 0x38bc18c85268803 0x108e37d831d0afa))) (q (q (w 0x2c52214c2d11129 0xf426b442d816a 0x22440d58cbb0bc2 0x1c320d5c06b029a) (w 0x99c29881a7114e 0x5d40b682d90592 0x258c05f81ab0dea 0xc7405a86eb00d6)) (q (w 0x99e00f80c507de 0x328216cc37d0845 0x31414f80bf08ba 0x1c342718039169e) (w 0xeac37a83f105b2 0x99c08786fb0276 0x2d437584c505a2 0x99e216801f063a)))) (q (q (q (w 0x2d40ba84310c11 0x99c38783ef063a 0x1c32133c01f05a2 0xc6c40e813d1376) (w 0xc7405a817507ce 0x99c380801f05a2 0x2a241c583e4827b 0x17b444a82110362)) (q (w 0x4f437a84b30df6 0x1bac52d84db091e 0x99c380801f05a2 0x78454f85e0827b) (w 0x28dc21286f5110e 0x7e438f817500ce 0xf1c1eb83dd07c6 0x31418e80b50dd6))) (q (q (w 0x1c0400f82d1017e 0x28dc71e417584ce 0x155c1bb863087cb 0xb4444a81b10716) (w 0x33bc19e850686ef 0x2a240f881ed0dea 0x15641c586e306ee 0x1bec2f688950362)) (q (w 0x4ac0ba813d0caa 0x1bac061801905a2 0x131400f831d016a 0x6654e82670e02) (w 0x276409eccbf17c1 0x1bd40a680c50b36 0x2d437581758802 0x7c1338701063a)))))) (q (q (q (q (q (w 0x179a0f6c0370e1a 0x13341e4836b0d3a 0x1bec24b826b08ba 0xc5c19b81df17fa) (w 0x6438786eb03da 0x1c0401b870d003e 0xa6438341ed84ce 0xdc386817503da)) (q (w 0x1c0418e80b50dd6 0x20aa0bac01f04ce 0x19b43348acd0abe 0x295c06286ff017e) (w 0x11741e541ed8f5a 0x19c4356882b0476 0x31405f851f0cd2 0x2ebc10782d107e2))) (q (q (w 0xe416c870c83e3 0x7b41d586f503e2 0x4ec5d78229041e 0x5d408788d70df6) (w 0xc7405a801f0dd6 0x99c38080190e1e 0x4ee03586da8033 0x103c18b8175852e)) (q (w 0x6ba0f6c0190e0e 0xa2c0ed83570332 0x175c31d8603056a 0x19444ff831b06f6) (w 0x1c1c12a829703da 0xdc00f8605063a 0x52a0d7c0190fa2 0x2ae414f414b948a)))) (q (q (q (w 0xc644f184cf0746 0x7c142848f1402 0x132c1e8870f07de 0x1c1c1e8870f050a) (w 0x8044ff831883db 0x6418e8707052a 0x205438541f186fa 0xcdc2ee88a507d2)) (q (w 0x6f441b426795d6 0x273c42e86dd06d6 0xa541af8b5704ce 0x2acc132870705f6) (w 0x138c00c86eb066e 0x1c0400f81f10e1a 0x2d5c13341f183da 0xcdc55985af11c2))) (q (q (w 0x7c211870d09c6 0x1bd40f881ed0e02 0xc6c5f88942850b 0x288421c84050c1a) (w 0x176405a8be70afa 0x1bd40f881af03da 0xa1638382850df6 0x2a2460781070d4d)) (q (w 0x38c065882914e6 0x7b438086eb14ae 0x7c4035801f0bda 0x217440641078a22) (w 0x138c0ec8aeb03d2 0x1ac3e681070e1a 0x1c0400f86eb050a 0x41e37a81f103da))))) (q (q (q (q (w 0x1ac0cf8a5710dd 0x363c1af838103e3 0x13ac0b7870d066e 0x6408383f900d6) (w 0x7b438080b5063a 0x2ada083c707016b 0xdf400141ed87e6 0xa7e12482858312)) (q (w 0x1ec121806f0159 0x30c14a842680f7 0x36bc00f81ad0e9a 0x4b4054807b011e) (w 0x78c07680ba80f7 0x1bdc12e83f300f6 0x24c3be806f1b5e 0x4b405680a9011e))) (q (q (w 0x26004807080f7 0x1d3416083231035 0x48408182bf0966 0x30c13c40bb901e) (w 0x3b607482b30e9a 0x31a407688e50175 0x2400f80290056 0x23c3f1812d08f2)) (q (w 0x78c12d8d4d00aa 0x114a004c77d0126 0x11b425380f10c02 0x78c00481f91a36) (w 0x2604a80930efa 0x9e40fc820500f9 0x300a00fc255080e 0x93c45380418082)))) (q (q (q (w 0x22440a685c704a2 0x143416087fd1992 0x7943f1880f0412 0x2ec10388ac8177) (w 0xa40158c85003e 0x1c405680550036 0x23c056807b0012 0x2c7c09680a9012a)) (q (w 0x2609680a9012a 0xa444b981870169 0x1ada00fc2991c4a 0x1dea03dc3071c26) (w 0x173c14681c50f06 0xc1c20580370672 0x1ada03dc07b0312 0x1ee183807b0b9a))) (q (q (w 0x211a054c5cf02c9 0x8fc0f140b58aea 0xca428740bb848a 0xfbc53540ed8aca) (w 0x816363821882cb 0xd406080bd0ce2 0x13ac20383f30636 0x201403583370ef2)) (q (w 0x11e419481650fc2 0xe74040874b086e 0x10dc23c832900fa 0x2320b2c56507be) (w 0x19d40f681af006a 0x28dc3a586a7010a 0x85c08088170cc6 0x109418982c1054e))))))) (q (q (q (q (q (q (w 0x2841d382391016 0x15941ce8077013e 0x594396823907ba 0x10dc23c832900d6) (w 0xcf4642846680ef 0xca41b8836d0aca 0xdc40f7807708f2 0xbd42e989a280ef)) (q (w 0x39ac0648291051e 0x840aa40858312 0x236346869f0bc2 0x27e24383290811) (w 0x28619681690ebd 0x2572080c2490395 0xd64273816382c6 0x5a6196895082cb))) (q (q (w 0x7b66d68b73035d 0xc5a103cafb07f9 0x82649d8b49033a 0x14f41f7800715cd) (w 0xfbc5a942179276 0x94601589508487 0x211414682210331 0x78a110c25d01aa)) (q (w 0xc5c5fe425d8302 0x3a46eb81ae854f 0xace090812501ce 0x72215ac1610c41) (w 0xc9a0e4c18906fa 0xc5c49c42d98d86 0xc6e0368b1a8633 0x362080c06f0201)))) (q (q (q (w 0xa6418c40d985f2 0x2cd43f689c6863b 0x138c4ca8633108e 0x12d464f43238bda) (w 0xd5e1da876a8653 0xfb21b8cb6b085d 0x1d9c16581bb0652 0xca63f884a5165e)) (q (w 0x1140f181590395 0x121c54840458306 0xd5c1b843779b4a 0xdf40c28d8286e3) (w 0xe7625489f286f7 0xdec11f84e11bf1 0x16ea1d1c37d0b02 0xe9e19e8567048a))) (q (q (w 0xeae19e81610a1d 0xf2e2558ac917d5 0x9941af85a304cd 0x138c19b82fb1566) (w 0x36942b283aa85f7 0xf7e29887c887a3 0x15f444b81fb11a1 0x191c1de83ca87e7)) (q (w 0x12ac1f784310db2 0x11602281c2877b 0x5c009800d020d 0x16da009c3d7001b) (w 0x6200bc3dd0ada 0xf2e00a800b0022 0x268419f88550019 0x12c4006433f8862))))) (q (q (q (q (w 0x159c5b44401928a 0x574284440582ba 0xc32216c56f0847 0x57c13b443582b2) (w 0x61c06e871088a7 0xba421a4467852a 0x165432442e9852a 0x1c542e581571a56)) (q (w 0xcf425f83950756 0xe5621f88fa82af 0x23221ac1df0bb9 0x8ec35686b31006) (w 0x235c11483f1041e 0xca2046c2d1175e 0x1d12194c7f10c9a 0x1a4c3cd43938726))) (q (q (w 0x175413c415582aa 0x14b457b800c887f 0x254006447f8caa 0x341eb8be8891b) (w 0x195419e81610e36 0x127e0948726893b 0x17c4253c1550bc1 0xc3c10780c503a6)) (q (w 0x12d61688229062a 0x70211dc6ab0475 0x28d20e0c28903ee 0x32144c1891062) (w 0x172c1f9877507ba 0x288c32a84ab1722 0x26412280168993 0x14a42e586410c86)))) (q (q (q (w 0x19541be857d0312 0xdec2e58c74802f 0x624183828a8133 0xdf42be828889af) (w 0x2c0405d88ca89b7 0x15f42598667109e 0x137e32a8a2306fa 0x7541828dd51961)) (q (w 0x141e53a8a0c89ff 0xce2285c2230331 0x36c2e788510baa 0x275413c4339963a) (w 0x97e12f82c68a1b 0x142a163c25711e5 0xc1c3e040498092 0x32e441d83d88a43))) (q (q (w 0x19142fe800c87b3 0x12ae25586550a5a 0x2902295c3d90f6d 0xf7c00642c98592) (w 0xf7e2be86551446 0xcc41aa88e515ad 0xdce03383728a5f 0x1ba4299c4730019)) (q (w 0x6229ac2cb165e 0x1b4037810301ce 0x9245f184870102 0x22616b80888033) (w 0x3408380810635 0x2fc1b940e78c7e 0x232081c3c90d76 0x17840f084f30cf2)))))) (q (q (q (q (q (w 0x1ee40e984b50f52 0x235c5d7820f0452 0x1ed467a862b0f82 0x14d2046c3cb0a6a) (w 0xcb40ab431b913a 0xc6e18d87c082af 0x1365ff804d085d 0xe0b0833d0005)) (q (w 0x1aec551852f0c6d 0x1c721e5c3ef01c6 0x19e4083805515a2 0xe6419580bb0796) (w 0x17fc01c831f071e 0x121c27487b71522 0x1ee41f7800d07a2 0xcae39d84590882))) (q (q (w 0x19c38e812901f9 0x55c3db80390796 0x116419584ed020e 0x3f61f787b90e76) (w 0x3f2073c12901cd 0x236046831b0112 0x1ed207ec9010d4d 0x44083408d811a)) (q (w 0x3712005c0150016 0x2c046401180ce 0x2c29a87c0802b 0x1ac44b6823a811b) (w 0x1ea410781030a46 0xb445d7831507e2 0x33d41f7862b0816 0x794046800b0a6a)))) (q (q (q (w 0x2642be866703c6 0x40e3da800b002a 0x1adc565837b11a9 0x320abc00b0afa) (w 0x174c35b8775010e 0xefc08382790152 0x22439d84590882 0x1f0400583ef1982)) (q (w 0x15f433381e302b2 0x40c00a837d0132 0x563da800b0a6a 0x2b2c709816314c9) (w 0x76c2c2818110b6 0x21e005833d0a6a 0x15cc31c84e10a29 0x23540f1864904b6))) (q (q (w 0xfbc53b89e9010e 0x159c21140878016 0x138c3fe833d010e 0x14d440382dd09c2) (w 0x36c5008331060e 0x127a043c00b07de 0x13cc16e87450cf2 0x784010815509de)) (q (w 0x8a40e985e10be2 0x22418a830f041e 0x4dc183862b05a2 0x6cc09283310816) (w 0x36c18383ef1402 0x138c2534021810e 0x8a448582dd03a6 0xb44109830f018a))))) (q (q (q (q (w 0xcc404380210fd2 0x18ac18380db1402 0x102c00a813707de 0x2992010c01509b6) (w 0x954213827702be 0x114c0834087852a 0xa54233842701aa 0x5600a802104aa)) (q (w 0xcfc4fe81130779 0xdf426440218caa 0x5600a80210016 0xb62010c5fd15f9) (w 0xf2447489150356 0x14bc3d483f1017e 0xb444b180c504e2 0x266629801507de))) (q (q (w 0xd42854103811a 0x2144094812500f6 0x2fc64c8521141a 0x258c06282710192) (w 0xfbc2ec81c5115a 0x40c29a80150816 0x280203dc0990016 0xce40cc40998146)) (q (w 0x21442e7805109fe 0xc1c06d8a01163a 0x17643da81c500a3 0x2c03d801507de) (w 0x1746328a2c80f7 0x1b0436386610d26 0x2c44748023064e 0x9c41e780e30a5e)))) (q (q (q (w 0x1ac3c184eb100e 0xfbc205853506d2 0x1ec046800b002a 0x31c33e86c680bb) (w 0x2c429780010432 0x22413889630796 0xda4275806b07de 0x1ec02e80150816)) (q (w 0x131a046c7b500bb 0x9465140a38016 0x24140d3867b159a 0x401e80c711d2) (w 0x38c1e580b10a5e 0x1ac3f583ef04e2 0x1ec04680a30fe2 0x69a000c05d002a))) (q (q (w 0x23a401e8b25004a 0x2c42978a0d03a6 0x9c407180c1045e 0xb5c4a6897d05a6) (w 0x1ac3f583ef0c56 0x1ec04680a30fe2 0x402e840b002a 0x23a418f8c4e8003)) (q (w 0x436c8331002a 0x36945484001897e 0x960c48a0a802b 0x4a45f1848d0155) (w 0x1741ed800c80bb 0x37f203dc24917c6 0xf6c04a8471097a 0x236005812901b6))))))))) (q (q (q (q (q (q (q (q (w 0x28e24983cf0a75 0x982055c0e90785 0x972063c8591992 0xa3414881e504b6) (w 0x1fc69582b28207 0x1ea0aac00b00f2 0x172c216407b8252 0x1fec2b1862715ba)) (q (w 0xd8a0b1c00b05ca 0x6ae00586e90596 0x8ee6c08c5b01c5 0x9762348499161d) (w 0x1e7456283430475 0x8ee1bf88b51456 0x39a12ec80b04b9 0x39e0d68249011a))) (q (q (w 0x10ec249827187f6 0x1cb216cc1ab1032 0xe1c45a80e70cf2 0x18143df82d904ba) (w 0x11540d5881901ea 0xd0428f86c884bb 0x195c18b88ce85b3 0x30c3a5425d84ba)) (q (w 0x24ea12ec25d05bb 0x2c5c12e431b862e 0xc7c1ad425d88aa 0x1cb46c083d31522) (w 0x6cc195c1250252 0xc1c06d8a010662 0x1efc40c83ef097e 0x97440b84610e96)))) (q (q (q (w 0xa243df433988aa 0x206419c837d0afa 0x123c25b82708513 0xce6250851884e3) (w 0xcc40d985990655 0x1efc06d8271085e 0xe3c548427187de 0xcae515856d0b76)) (q (w 0x56c142802b1521 0x9141958cc1035e 0x6240d680db1b86 0xfbc138837d0f7e) (w 0x18ac32f81af8016 0x1d2c26284550512 0x97612e881708c2 0x972138c3590a11))) (q (q (w 0x40c2ab425d918e 0xa32081c00b05ea 0x2c6a681e304b6 0x2c25f80508513) (w 0x7141f780518f7e 0x20a4119879e8657 0x206453983150346 0xcae40582d10656)) (q (w 0x1c4c2e6804d1c25 0xc1c06d83510c8a 0xcaa026c651006e 0x115412e845d162e) (w 0xd0e25e86b88657 0x4a404083e10561 0x28ac158c00b07f6 0xcac40b848f0e96))))) (q (q (q (q (w 0x2c374435988aa 0x2b14158800c86b7 0x11a2158c8b507f6 0xac424984990476) (w 0x20141ac835b1032 0x205c1f7880b08aa 0x6aa11dc74b0656 0xac6195881708aa)) (q (w 0x1741e2804700e1 0x90404d83db0b0e 0x22d442b80150316 0x22bc3fd40158016) (w 0x565488015063e 0x1d2c40b845507f6 0x974195823b06b2 0x26f400a872c808f))) (q (q (w 0x124c24c8469070e 0xd641588819008e 0x205c405825d08aa 0x30c11d874b0656) (w 0x12842a64015918e 0x67425f804c808f 0xdc0078220809b 0x12dc04c8a62801f)) (q (w 0x266005812907ea 0x1fbc21883ef12b1 0x41a00ac8c7002a 0x1204006422180da) (w 0x51e09581470caa 0x2943ac839d0019 0x288c0f940a58cb6 0xeb437383dd001a)))) (q (q (q (w 0xcd419d82de83e7 0x97606283268477 0xac625184a90b7d 0xcae24384750019) (w 0x2b020d5c4890355 0x1bc0068a4302aa 0x1104094805d0032 0x1cb424783c70492)) (q (w 0x5448784cb099e 0x22d407341559032 0xcd4487872c866b 0x11d407343598f7e) (w 0x133c1e981af0e5a 0x18ac1ac88170cbe 0x5543df87ef002a 0x28a073c2dd0fde))) (q (q (w 0x206426584cf1662 0x28e40580150356 0x20620aac3770019 0x28c40b842900a2) (w 0xb740e283ef002a 0x32028c0e70fde 0xa4a051c08d11b2 0x6cc50085d50092)) (q (w 0x39e00581e28093 0xb920d5c00b11a9 0x2c1df41af8016 0xb96005887a83c7) (w 0x27b21acc00b0879 0x2c1ba43638016 0xdde005857e86eb 0x35321bfc00b15b9)))))) (q (q (q (q (q (w 0x2c34743878016 0xe660058dc2871f 0x23b21cec00b1bb9 0x2c6cb43ad8016) (w 0xefe0058ab4877b 0x1b521e2c00b10ad 0x2c2c943cb8016 0x466005811887a3)) (q (w 0x1dda1f8c00b10f9 0x2c69543f58016 0xfb600583ec8847 0x27a20fbc00b03ed) (w 0x2c468442d8016 0x10f60058732885f 0x343a184c00b0611 0x2c6f044538016))) (q (q (w 0xace00582b288d3 0x7b223ac00b1c45 0x2c0e041ed8016 0x2ee00580ba8383) (w 0xfca022c00b0089 0x2c00b43f38016 0x2e00584de802f 0x10c423d82b10149)) (q (w 0xb745278050890f 0x36c024812480a3 0x5e406981a8824b 0xfdc0b483f0891b) (w 0x36c12143f1978a 0x4fe09f83748933 0xdd63f485550f71 0x12a415884790019)))) (q (q (q (w 0x70c0cd81ca893f 0x202421488068337 0x132c24783f08947 0x10a418543f18866) (w 0xfc4254c7f3094f 0xfc656f84330636 0x2eac3a68a650145 0xfbc64c80c302d2)) (q (w 0x324051874e897f 0x1cc407689630186 0xf4c25f84290172 0x10cc49d83ef0856) (w 0x14f44c1819d0a7a 0x2eac0a040a387e2 0x67405180db026a 0x14f41f784331306))) (q (q (w 0x91c1d640a387e2 0x1f0204cc4b70132 0x20dc39841358852 0x90c3b680c90283) (w 0xbc00382510736 0x2c5458b8ae70e9e 0xc6c14c81350186 0xdc1f784331306)) (q (w 0x1a12017c4c5062e 0x28c01742438926 0xc6c5e584a8805f 0xbe01783170866) (w 0xdc10482170931 0x6da104c0510866 0x3264061874d011a 0x5409a84290856))))) (q (q (q (q (w 0x824028843307de 0x54028802f0146 0x6dc4af8ba2826b 0x10cc09a80c30e9e) (w 0x14401780a307de 0x14743a0402f802a 0x28e0618c7100a2 0x1f9a09ac60b0f69)) (q (w 0x28c25341b78aaa 0x560178051002a 0x25c4028847d162d 0x5601780150fe6) (w 0x2c64501804d062d 0x5602880150ca2 0x32b2017c0e901cd 0x1dc4f7404d8fbe))) (q (q (w 0x28e273827080a3 0xcdc0ef849505bd 0xf0c048802e8413 0x11c42d58d730fa2) (w 0x387a017c3db012a 0x20a10bc36d07ae 0x32cc49240838c9a 0x8ac1488c730372)) (q (w 0x41c1818181012e 0xcf442181631ae6 0x58e2448e4509d6 0x2b45f1861d158d) (w 0x4a41e381b500ba 0x39140b183fb099a 0xbf43b8405d8f7e 0x8fc05d81af0bf6)))) (q (q (q (w 0x1f8424b87bf00ba 0xb2c6c4845280bb 0x205c244805d1032 0x336422e82de80bb) (w 0x58e2f6826b0d7e 0x38c02a807b1b01 0x30c3a588190882 0x6e63d48208835f)) (q (w 0x82600a87e11016 0xfec0dac1b500f5 0x6b40d780cd0412 0x58c40c84410f7e) (w 0x30c3a5805d03be 0xcdc3f784391016 0x17600a87e1100a 0x1efc0d7c1891999))) (q (q (w 0x94600a87e106fa 0x20c402785cb0be9 0xc1c50582718a52 0x15f43df82fd8312) (w 0x541be82511032 0xb7a02ec7ef00ba 0x133442e8251879e 0xb7e4a5849719b2)) (q (w 0xb7c40c83bd1099 0x1efc061874b0912 0x202c40b8397100a 0xc6e3f780150fc2) (w 0x1fbc4b180cd0411 0x17418d80150fc2 0x336412884cc8413 0xcdc0ef894b0412))))))) (q (q (q (q (q (q (w 0x543f0880b100a 0x379408342098fde 0x115417a88431ae6 0x543f0826b175e) (w 0xcb43064251835a 0xc1c3e885f506db 0x94440c8cf31076 0x1fec0e287bf035a)) (q (w 0x82421c82d10552 0x17418d80c30e96 0x1e7202ec0150fde 0x1fea104cd850b52) (w 0x16dc19e8573172e 0x8242b48c4907ba 0xb741ce8217047e 0x201402e865b08f6))) (q (q (w 0x543f08817072e 0x1dc6e787fa84a3 0x8242b48855194e 0x11ec09582170606) (w 0x1efc16e839d0cb6 0x196c4028251038a 0x1f8440b839708f6 0x51a03bc05d002a)) (q (w 0xbc20a3c47d0882 0x137414386010406 0xc0c5c74209843e 0xc1c240847e842f) (w 0x8240da421f8caa 0x255c30841b5835a 0x1efa128c5ed112a 0x646c242f1843e)))) (q (q (q (w 0x19b41f2872d036a 0x202c66c80c5017e 0xb7409582d10c0a 0x1f8403b87bf00ba) (w 0x12cc1784077802a 0x17403b8819036b 0x202c278407785ba 0x1de03b80150fc2)) (q (w 0x1dc40c81b500b9 0x6241cc405d85ba 0xc3c11b855680ef 0x4662448118836b) (w 0x39a11bc4890789 0x12cc10f42dd81e2 0xbc601d87e2843f 0x41a18dc4450995))) (q (q (w 0x5415e439781ae 0x1e426e807a857b 0xf94390812900de 0xdac63780350e02) (w 0xb4422e84570da2 0x17b435f82bd035a 0xdc3ed82f10f66 0x225400a87dd00ba)) (q (w 0x17400a82f105a2 0xaf418887d6857b 0xaf600a805d062e 0x1f9415382990f65) (w 0xaf602e8015057a 0xaf401b87a10fb5 0xc4600a805d05e2 0x1c0403e856d04c5))))) (q (q (q (q (w 0xcac01a83e10102 0xd440948a0d001a 0xec0cb8307035a 0x543d9805d0ca2) (w 0x2fc21289630e42 0x1f9406280c30e7e 0xbc416882bd0622 0x179201dc01500ba)) (q (w 0x1bc110407d8532 0x2e84244839c8103 0x1a5c0be89968443 0x12241ce820b0a3e) (w 0x1ee466c80c30e76 0x1ed424b805d006e 0x160c29942638076 0xaf61658c7707da))) (q (q (w 0x98c3e182cb1b8e 0x58a131c05d0f82 0xec0b1c4970766 0x1743dd80370f72) (w 0x31a42b6859e8623 0xd44322832b001a 0x16642208d2706c6 0xd8c12280c30e76)) (q (w 0x1f0c18b848f1a4e 0xdaa188c05d0622 0xe6622e8c6f1296 0xcdc0ef83110691) (w 0x1ed43dc87bb04c6 0x98e02e80370076 0x98c02e831711b9 0x1f602e831700fa)))) (q (q (q (w 0x98e02e80370f71 0x1f043dd81630f69 0xec03e86570cba 0x19443e1826300ba) (w 0x23120b1c05d00fa 0x40c6064311866e 0x2fc062866d0192 0x203c188849719b2)) (q (w 0x195c01b830b100e 0x58c14c803b00fa 0x6c00f434980ba 0x40c146866d0b9e) (w 0xbd41a280c90196 0x2ebc1d98cd908ba 0x20043f4849704d6 0x72a1cdc299006e))) (q (q (w 0x2ec073815b0056 0x96c0c0801f080e 0xa3414885cf0baa 0x115417a83110192) (w 0xa6418b826b175e 0x19740b183490736 0xae01d805d00fa 0x154094820900f5)) (q (w 0x123c41b80e30e46 0xcdc20d80c30e82 0x19b4081830e8177 0x32406580cd018a) (w 0xe6c01587eb0176 0xec03e865d0cae 0xb4402e81630532 0x4040a0402b8692)))))) (q (q (q (q (q (w 0xa342e7801f0177 0xbd405c8299062e 0xac48e8163175e 0x7e02e807d0ca2) (w 0x7a05dc0b90175 0xa6401580bb117a 0xc5c03e865102c6 0xe64265401f80ba)) (q (w 0x77c00f80cd0372 0x1fcc4048813066e 0x194432e802b123a 0xec02e803700fa) (w 0x10044cf800c803f 0xae21b8855128a 0x4d43dc87bb05bd 0xec00f819d006e))) (q (q (w 0x36942ed407d80ba 0x166c09e40bb801a 0x31439d82210f82 0x1edc0a680c313b2) (w 0x1eec3e1865116da 0xec03e805d04c6 0x41a03ec01f033a 0xedc2c382350122)) (q (w 0x47437280eb001a 0x4a41208093075a 0xe1c0d6896d0e4e 0xe7406481d503b6) (w 0x5432b848912c6 0x125c262862b00fa 0xec00f80c30e8a 0x136200ac05d006e)))) (q (q (q (w 0x115c06283450196 0x5440384a308ba 0x2004315801f19b2 0x5601d805d006e) (w 0x1d14048c12b0055 0x543f4865d0186 0xb7a00ac05d006e 0x16ca080c497151a)) (q (w 0x91c2b3807f05de 0x13c400f410383aa 0x23c43fb411d8076 0x40408e87eb083a) (w 0x5401d805d066e 0x1d141958c84802b 0x65c05d8da50186 0x194403e830706a2))) (q (q (w 0xdc3fa80151012 0x295c601401580ba 0x540a680bf018a 0x5600f806b0076) (w 0x31402ec1bd0409 0x5419b806b12c6 0x332203ec03b003e 0x19b469c8c43197e)) (q (w 0x2fc0bc817b018a 0x1ac03e89d9083a 0xec00a8337003e 0x7e10a8518802b) (w 0xb9201dc65d0121 0x1f6296858303f6 0x159c1e38c370a1d 0x24619b83a702ba))))) (q (q (q (q (w 0x47a080c7a5020d 0x16c1af411d80ce 0xfbc50041358676 0xfe01f82d8827b) (w 0x41c0d3832d0571 0xfbc50680350942 0x2fc062806b0816 0x28741d0803e82b7)) (q (w 0x1224548831f11d2 0x1ac07180c30e82 0xfe00a84a500b2 0x765a6801d0d9d) (w 0x4641b84130021 0x1cfa0aec46b100d 0x36420b1c74d00b2 0x1ea452b83a5017e))) (q (q (w 0x155439d419d818a 0x72e0c0828a8373 0x146a0fdca0d01c5 0xac20bdc33b02f6) (w 0x206a102c34d08fa 0x28c3db420980b2 0x38402e40a38f72 0x181c1f4846480bb)) (q (w 0x17840f082c90dda 0x221c3e681bd049e 0xb440618067106e 0x64e0c98d1281c3) (w 0x8f208fc3d3023d 0x2743f887e31932 0x64006409d80ce 0x1c740948ac5116a)))) (q (q (q (w 0x1224548831f0cf2 0x1f043dc80c30e76 0xe4a10ac7b50f66 0x1f02110c8070186) (w 0x85610a87b318e2 0x8d640480010fb5 0x8f63d980010f85 0xcd43938c670239)) (q (w 0x1fa440380c30e8a 0x9bc1ae411d87de 0x2c2c15b425b81c6 0x96c53e8705122a) (w 0xc7c17f801d079e 0x7606280bf00ca 0x189c0778bdb1b25 0xbb42b5800d1412))) (q (q (w 0x1d0406d8077116a 0xfbc0618e63003a 0x4741be818909f6 0x6426e800c803b) (w 0x36c03b812900fe 0x7404e88ad0e5e 0x4741be818909f6 0x19e43904019842a)) (q (w 0x12242048119063e 0x1f8c00a80c302c6 0x6421c87d702ba 0x6600a82150bb2) (w 0x19200ec2150aaa 0x16e42e8831f07ae 0x8fc2c0837b0746 0x1f6439f8483073a)))))))) (q (q (q (q (q (q (w 0x1f8c0fa80c30cb6 0x64110837d003a 0x7619a87308033 0x1d3c032831f0cf2) (w 0x13ec40d87f30186 0xdf400a800107de 0x11d43f240658312 0x8d41be80650fc6)) (q (w 0x15543f24065802a 0x640328235002e 0x5e09b8015042a 0x1f8a00cc1ef0019) (w 0x1f02032c81b0002 0x54205815d035e 0x1fc6d78076813b 0xf8c124800900f2))) (q (q (w 0x8c469c40ef86fa 0x7942ab81b50626 0x32406680770cda 0xdf441b80c5017e) (w 0x464077872e8233 0x2743f887c1115a 0x5741be81fd00b2 0x27600a80170816)) (q (w 0x172c290804f0be9 0x62401285291062 0xdf440d857d0f82 0x27400a840b02ba) (w 0x5e00a801700b2 0x1b1405f832704b5 0x68c06284d3013b 0x3be275880100d6)))) (q (q (q (w 0x1fd444880bf008d 0x11e400801701de 0x11e02382210fd1 0x23a40bb83311375) (w 0x34240a1831f034e 0x3be0358563034a 0x314269829d0139 0x3bc140806b0346)) (q (w 0xfe0238017007e 0x8b42c089a90e41 0x32ec1ce8ccf00d2 0x1ecc39f847b029a) (w 0x31c40fa80c30fb2 0x1ac023803f0cb6 0x4f40ca403f802e 0x16041a08343006a))) (q (q (w 0x24544dd85270d96 0x10ec19883a1079e 0xc7c6d288e9143a 0x14c4195818b02da) (w 0x201c407863d09ce 0x1f8c3f880c30e9a 0x1ff2023c017007e 0xfc00b8047053a)) (q (w 0x114201fc03f0ee6 0x19411a800101de 0x11e00a8017007e 0x193439f83bf0f65) (w 0x8d402387e50186 0xfe00a803f00ca 0x11f40918a290031 0x7f4278401987c6))))) (q (q (q (q (w 0x11e00a803f002e 0x1ff2020c5c70081 0x258c14e805d0d06 0x102c0ae8017018a) (w 0xfc02c80471036 0x2c2c2bc4017802a 0x43c3da403f8e0a 0x43a023c017026e)) (q (w 0x13cc5ac409d826e 0x2f8410082610b76 0x9342e981e5048a 0xe2c06d8aaf00ee) (w 0x218444a82f50ab2 0xb4431882f905ee 0x1f5c1be81890cbe 0x1764023809d0fd2))) (q (q (w 0x5c2f6862b0c0a 0x34540d4409d802a 0x31a08cc5ed148a 0xbd4146838b049a) (w 0xbdc43081c5112a 0x176406d82d10c62 0x5403581190bda 0x4dc08787d7002e)) (q (w 0x11e00b809d008e 0xf8c06488370e39 0x237c25684d1069a 0x1da04ec0470f66) (w 0xdf4202816501a2 0xd9c55c88f4818f 0x2a241d886ed08ca 0x30c17b80c70fb2)))) (q (q (q (w 0xe2c2aa87db0c62 0xb4443088950422 0x5c2f6809d026e 0x982023c047098a) (w 0x22541c582f7053a 0x46416888610c62 0x17b4023806b06de 0x315c3f54047802e)) (q (w 0x8a42ab409d8a96 0xe2c62986310dc6 0x17b443082d1112a 0x5c0238c53021e) (w 0x31e033811e808f 0x31c14280810e61 0x2e403b81ad048a 0x41f780db0e9e))) (q (q (w 0xc1c138407786fa 0x1dc3f2857d004a 0xdf4061823d0312 0x1fca012c015046a) (w 0x9403bc7d70002 0xf8c0a04025802a 0x1d3c1a684d10192 0x2c3f284ad0186)) (q (w 0x9600a8235004a 0x6b43ff8e2502b5 0x1d3c4b1829d05ea 0x416880c3061e) (w 0x9400a823d01b6 0x4a406485e8821f 0x1f6439f89631562 0xc1c21c82a90186)))))) (q (q (q (q (w 0x43c3f287211442 0x10942ec81c5046a 0x5c012823d05a2 0x1f52012c015008e) (w 0x31405f81bd009a 0x252c3d4836b122a 0x314c3f4804d822e 0x314c02687f2821f)) (q (w 0xdcc206835c809b 0x2fc4d286070262 0x17840f082c9018a 0x12d410781d3049e) (w 0x45c4a582290f52 0x314c1688baf062a 0x45c17e87b4822f 0x43c1be804d0afa))) (q (q (w 0x5c00a85d90872 0x136012840b008e 0x30c25981470e89 0x20414f41179012) (w 0x221c07085968233 0x28dc06280bf019a 0x6b408c8731106e 0x2e4061874f0f86)) (q (w 0x13408b84c505a2 0x11c012801718a6 0x11c02681170016 0x13608b810e8017) (w 0x17d2070cc530339 0x14c42c580a10356 0x64c3f3810719e6 0x1ed418381ad089a)))) (w 0xb4421c87410fe6 0x28600a85d9038a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,17114521721),(1,8449401510561984184360),(2,234202574994063364),(4,5111724357823105387131234514206844),(5,6845538344),(6,14631420108),(7,9187446923794593243177),(8,53332690001937),(9,123709689569484),(10,983093),(11,8322334773),(12,9445773423162395173009),(14,628950012447988001691090092048),(15,499956190064197679),(16,9408970006457164120270),(18,6845808693),(19,515044718533180521813973803150),(21,140754200305824),(23,337599656717374817488560943039392435544184),(25,563017030140936269),(27,2040039),(28,6913040391),(29,16711950493),(31,980486899010276933823638388812),(32,252566064032546757159484981252),(34,574460400068223070638363279400),(35,8523661365),(36,569519521387219274612482367529),(37,507949),(38,8486069796185764978741),(39,896320791733747847),(40,125909182554232),(43,1476534279),(44,16979533911),(46,450407796190666756),(47,55528558764037),(48,136904298946775),(49,55528357437445),(50,1134976383652405334),(52,2751758353),(54,79723788034088),(55,79723788017704),(56,75325540171817),(57,9664798761),(58,15302590611),(59,1008875593884500054),(61,981871040161447976),(62,77380661339772681620938935),(64,80274080735272),(65,1148557009844887672),(66,69822255308792517060386856),(67,9298127387683134537768),(68,8389402653),(70,968387731620339857),(72,77379812776005897749717032),(76,69521315270119998065131665),(78,1008876143908839511),(79,125908578574493),(80,4685791280263316210186939045060636),(81,8707682948089889194024),(82,9335065933273747882199),(84,1130498624762978356),(85,7637807833260030664854),(89,67076786634771),(90,572013784303525958),(91,981903479848280197),(92,17047003262),(93,1121522216465023182),(99,118211593642001),(104,100615448461398),(105,69825900978223),(108,69827377815599),(112,563003285574164521),(115,12483674284),(118,127558718431396),(119,139103724937257),(123,68725986533393),(124,9445881510652964102334),(125,41210631926533700978670774012532105336),(126,3910970977696532897798),(128,125358822178948),(129,5192925802200968673051976773378193),(131,9798992004),(133,722988116472100183356878151684),(134,76473265994285508910686260),(136,1040435979809603719),(138,9408843866630572310661),(141,1139537714687459534),(146,69521425950588290358050857),(153,1121500773101920308),(154,6912868359),(155,876630),(156,5755942663878540451868),(157,101167351103529),(159,972895730904744068),(163,140202833854621),(164,463926289976598566),(165,314473646126955815360006520848),(168,77078245444443837413441622),(169,10773132750418941878276),(170,1031444175865364637),(171,9408879931164336685096),(172,95118829191208),(174,1035945570361876582),(175,90718635196456),(176,125905154768936),(177,963856090486743068),(179,125905692565556),(180,125908578656389),(181,125905155432500),(183,127008962437172),(184,1026915284114505769),(185,923341288442667153),(186,136901479006249),(189,60480052076551),(190,1324083581899038726),(191,1324114368627269638),(192,100617059360808),(193,96218475716648),(194,127005338427432),(195,100616522227752),(196,127005875298344),(200,6308945939),(202,819750800901324841),(203,140754602909879),(204,1035923583015108649),(205,574473698252265859756737200168),(207,3689740669695564161032),(208,6913040431),(210,139103724937380),(213,140204578291884),(214,12282208403),(216,69827377856572),(217,15436669071),(219,1026938924822200416),(220,123709487808540),(221,139103053660256),(222,224855966539780),(223,314474552821518707808121888812),(224,472950223541218124266982146088),(225,8560118009300832780328),(227,8560118003803140194344),(228,8523224525002375233576),(229,7010591510958326538280),(233,4649056922773817245740),(235,21104030004188964803111264079164325932),(236,463926292795170823),(238,60480052453383),(239,53332421566534),(241,103915527053364),(244,572025879065714767),(246,534855083523314640797819764856),(248,3689740669695564349481),(249,1148541614803321047),(250,1139536614907363414),(251,12819341489),(252,14161658060),(253,387319464095432708),(254,68177841971287),(258,1031448024155660438),(259,1121514516997251124),(260,1143983582907146327),(264,69827377463343),(265,6912786479),(267,8301967178909223223446),(268,1459221259547115524),(270,69827377618952),(271,140202833535133),(275,1139536611752910900),(276,8389042221),(283,139099899142289),(285,3911173663871168208949),(286,100064014835798),(287,11879702568),(289,2576128492272047002810898098536492),(292,11879456808),(293,4686036002956273893393),(296,314474552821491685659997863964),(297,68727664648261),(298,12282388532),(299,12550823988),(300,12013690932),(301,387346952557232132),(302,1459221259950268469),(303,1031422182813835316),(304,4021840609816753848364),(306,6778568709),(307,38084963802051399526219780),(309,69825498677335),(310,1031427681042202664),(313,71939646596773111691591876),(314,103366442500148),(315,101167016476724),(316,103366039732276),(317,103366442385460),(318,1918646052143115681798),(319,572025878663061566),(321,1121522215793655848),(323,120409141018781),(324,828762948428464278),(330,101717106917416),(331,136901614297140),(333,136901613223976),(336,4095636601008770613294),(337,38085258900412034638528530),(338,828757449729155124),(339,140204444155944),(341,1819488887564034066),(342,1044961022799355956),(343,990861745399193679),(345,549702807765541160559204925560),(346,1031425482018947112),(349,124258908332187),(350,1153061709319971038),(354,14026309640),(355,1017933926738911284),(357,17114833101),(359,4021840617514677665836),(361,3020234781),(365,1842040974185308206),(366,120408201592987),(368,103916399468596),(369,139100906020916),(370,140200551833772),(371,855785096552300596),(372,1139511322648936488),(373,139100905775156),(376,136903559970902),(377,127008962355252),(381,567522279438458967),(384,9445804948358646071469),(388,9408979019155319357629),(389,138555176222816),(390,846777897297674292),(395,16712015912),(396,139104932528168),(397,37480611554697977782714396),(398,139104932519976),(401,2576175536713918192889928480145452),(404,1148541058604277856),(405,14832746653),(407,136904835899432),(409,139102583701625),(412,56631426072583),(414,15638241320),(415,140752589611168),(417,125909048418501),(419,4686036002956273967145),(421,126458200178887),(422,123709958054038),(423,126457663250566),(427,1153051260872089776),(428,139100905914420),(429,140204712902876),(432,1148554809278128180),(433,1153061707238981804),(434,1567320846489067548),(436,1026874047126208553),(437,1837526928123871308),(438,138004078985349),(440,633896634670517785849616531606),(441,1807988108998335414281),(442,126458266435680),(443,828760199649271860),(444,1148555906038071348),(445,127008761045032),(446,15638257704),(447,9335115471767049961629),(449,51132458631176),(451,12819292332),(452,140202162569366),(455,1148513574035103796),(456,892973),(458,53882311630898),(459,100615448576132),(468,7010483408622471749767),(469,1062975419294580776),(470,8191178622027387027601),(472,1842030525603495980),(473,68725987065947),(476,140204444524769),(478,1148557005885464733),(485,1153060607593136180),(486,968389382498730167),(488,1148557009911996468),(492,9408879935012694573097),(495,1148544913942257870),(505,77380661425344924375326928),(506,968382234062151812),(507,122060287959187),(508,1031448572635545640),(509,1116971880478941278),(510,136901479923764),(511,1040449725517127830),(514,127008962355240),(519,1153058409375260724),(523,101167016550452),(524,9298019301845458190388),(527,855785096552194183),(528,990910677626429492),(529,17114325164),(530,4026867729),(531,101167351906356),(534,1153061707239055532),(535,77078282337941882249027756),(538,311992023466450105863003275334),(542,12483698833),(543,116011094540340),(544,17114554525),(545,828762948495392820),(546,307041169856085835646069489692),(548,1031425481684066356),(549,262474421894859233588567752708),(551,32040076413534073967443996),(556,118208037281844),(559,6510190621),(563,968374534258720808),(564,140754602811564),(567,15101255830),(568,7674624745370176069774),(571,1139540462795194525),(575,140202833707198),(579,139103590686935),(581,1153060606586618013),(582,572013780679335944),(590,77077470622648143599534120),(591,1031448024693031127),(592,319495),(597,1148541614467678398),(602,4649142514809055911976),(605,1139536064412590180),(617,6510190600),(619,9408879910273146044456),(622,120407261945996),(626,302088200883787143912926838834),(628,15436906723),(630,999917328870793351),(636,1013430327178879126),(638,140204712501300),(642,963856090553565245),(643,3800470679228193587204),(646,66497856856305024539598900),(655,26374217734),(658,14698610845),(661,9408879914121368993833),(665,139103053660364),(674,4685950429614880137245),(675,139102650925213),(680,855784546461073543),(681,1026944425064693846),(683,1819524075560099884),(700,13503588686185123004494),(701,1648386740299874350),(711,140204511453359),(712,1144045712428351662),(717,8388976681),(718,1026922426577354792),(721,56630687965263),(722,84672462872628),(725,7674638256168252850309),(727,55531914207237),(750,38084963802053049397657676),(762,9408965495159814340742),(771,37782953708079925550268453),(790,19797352454),(798,127008962699471),(812,1153060607525888052),(816,213856219611140),(817,68722228437009),(818,140754468184116),(820,218254266122244),(822,222652312633348),(823,3318039),(827,3252501),(828,6510116881),(831,9408839381174766108724),(832,3252503),(834,32039854985043497118449708),(835,8523595835),(842,69827176439887),(844,103366442246196),(846,3350823),(848,1787960941393371154),(849,1783483730447679532),(850,1769946542883889170),(851,1819512527466643500),(858,7181492294),(859,1148555359436914878),(862,139100570230836),(863,572024229798355023),(866,3318085),(872,1824016129241759820),(873,216060880781411),(875,1751969531729395758),(877,101167351103496),(880,3318097),(887,1044961019980455988),(906,1044961020786090036),(917,102815344336948),(922,572017632728301606),(924,38387305874355907872497693),(936,1837528577726980174),(938,1787976883573596178),(939,218258896920605),(940,16980336856),(946,9408974512256620175567),(948,37782843009601632928645164),(951,55531914272813),(957,138546787385430),(974,1117012568181407864),(975,8214690364031748017880198472384556),(980,8389402701),(981,86321730314292),(982,224855966785577),(984,7674764365205163180177),(995,53332153065480),(997,138555177050236),(999,250093509938992619872183500836),(1000,1116972980930379896),(1020,69825498636367),(1032,314474552821487180410968842286),(1038,56631157776466),(1044,8523210793),(1046,56631157776406),(1048,1071984270166614182),(1049,1153061708313116883),(1053,140203236565127),(1054,16846127320),(1055,1153060608667255000),(1056,4685950409270827917318),(1060,139104932896984),(1065,1148519072331612310),(1070,69825901322327),(1073,9298010288047657279635),(1075,4686036002956609306684),(1076,123315045764145496264917068),(1080,139102718148765),(1087,69825498669118),(1090,140204712927420),(1092,77380550686333686760734917),(1096,55528894308390),(1097,1450044),(1098,69827377725500),(1107,262474420308376188456381071364),(1109,14094467165),(1116,3020234788),(1124,69827377856604),(1132,120411020517526),(1133,1135030266232430748),(1136,5369282601),(1138,1237000),(1140,4698177577),(1143,4021845109566949605384),(1146,4686022489958167199788),(1150,1071986469256175665),(1152,27179327494),(1154,3221561382),(1155,16912310364),(1159,6510313489),(1162,1783483732595425356),(1165,1143993478645817425),(1169,572025878663061551),(1170,1139538264443338916),(1174,69827377602630),(1185,1148555359906676919),(1188,140203706245310),(1189,6510272591),(1190,8389115933),(1191,68725986951197),(1198,1044961022799282309),(1201,335894),(1206,6510329873),(1209,137454121574547),(1210,1117016417478754424),(1214,8389001245),(1216,1153052362061488304),(1218,495452589698629654),(1219,140754200305848),(1220,936844940499099784),(1223,9150553435095270719608),(1225,69219342092158518741434525),(1226,38387490413869084560539692),(1234,7969556445325915815973),(1238,1040432681274720431),(1239,56631426146372),(1241,56630687973398),(1247,140204712960188),(1249,138551150108828),(1255,6789226047682825166935),(1257,1013423728363749521),(1260,56631627538470),(1261,126457864577158),(1267,138550680191037),(1269,1135033560404377661),(1272,139104932864184),(1278,140202833797270),(1280,999917328870719671),(1286,387322213545590788),(1288,572018182081609791),(1290,4095636594410358423596),(1293,69825498669085),(1294,5369266217),(1296,140203236532407),(1297,140203236532443),(1298,8523309085),(1299,108313439338637),(1301,1117015317564457080),(1306,1148536114761842854),(1307,8388976657),(1308,16912310332),(1309,8412706204990915739805),(1310,1324114921604702248),(1314,69827176046639),(1315,1153051262549884977),(1317,2751774725),(1319,15101255837),(1322,53332421566493),(1323,5838807047),(1324,1639378441399271473),(1327,7181475876),(1331,32038858743756181790359570),(1334,8389361723),(1335,84030527453283572449992722),(1337,8523849787),(1339,1148522920622260345),(1340,59380540940324),(1342,26642366473),(1343,59380540940356),(1348,68727664844845),(1352,14765711556),(1356,8523317307),(1361,234202575329607684),(1367,968378385771675814),(1368,1148544913942167758),(1369,68726255534157),(1373,9298167939327409668252),(1381,1148548762098712766),(1383,1044962122311065775),(1385,8523218991),(1388,4161232925),(1395,125358822801540),(1397,6912925715),(1398,1153060608197230779),(1412,14942434715138039472204),(1415,6510329935),(1416,25841275027464),(1417,1139548160719028412),(1425,68725987065885),(1440,140754603163823),(1460,129757876101284),(1475,1153061707239112879),(1479,8301967182757513920662),(1480,1153061709118496990),(1483,60480052568151),(1484,125908847050885),(1485,1153061708313141438),(1486,140754602811582),(1487,1139548160517439645),(1490,88255274414892394825711620),(1497,4161085457),(1506,136904097587335),(1512,139104932896993),(1516,9408852908469007302810),(1517,8264943077023875334207),(1523,1117020816129425449),(1529,1148518522240155798),(1531,1139536614907412668),(1532,140204712960220),(1543,32040297616812779986280454),(1554,1324083581899038729),(1555,10847149439983603220486),(1569,55528357437448),(1570,828762948495523990),(1572,1139538264174731440),(1574,136351858475049),(1579,572025879535558743),(1591,27447959558),(1592,16980386007),(1597,68727664771117),(1599,69826371084375),(1600,314468810017979606455237853228),(1601,262472608284899501992690466820),(1602,15235514564),(1603,6510329933),(1617,8389492795),(1622,14610298741271156154444),(1628,140203236565158),(1630,1071984270166999175),(1636,454896551270432809),(1641,3221561349),(1644,712711),(1651,1153061708313141311),(1655,3221561380),(1657,140203236565190),(1659,32039855025575894637199399),(1673,855785096552431751),(1682,477415098693165062),(1683,140754602934447),(1688,7231862353554427674757),(1691,633902378433319108630298624204),(1692,1819512527668027438),(1704,14462711280079942778886),(1710,1008906931979452512),(1721,1116993323036344440),(1730,1117016417612955768),(1731,1139534415548506272),(1733,1139548160047980764),(1735,56630687858729),(1746,125908712800453),(1751,1135007721545826428),(1752,1040432131183337622),(1765,6493961058811382956168),(1767,57430765657770606170251351),(1787,38387896242240906133602348),(1822,1819524075560075308),(1832,140754602811567),(1833,8117414157133615865989),(1843,1819512527667970077)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2732981 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x25742ca8cbd020d 0x139c298801916d2 0x5340208cc88033 0x1ffc0d680188083) (w 0x2e43a787310f86 0x28842958b9a8033 0x10400c86550afa 0x2fc02680e10142)) (q (w 0xb4421280c3018a 0x94205800b00d6 0x292005c017008e 0x4a00bc43108f6) (w 0x34c569401387ba 0x112c36283268033 0xbdc2ab84d304b6 0x31418a830f06e6))) (q (q (w 0x9609b8019017e 0x29f419d80390431 0x10635186c50cda 0x4dc01282c31a72) (w 0x9600c80bf018a 0x309c28b83551421 0x16c28f869702fa 0x11c28380e2808f)) (q (w 0xc540f382690b8a 0x31401282cd0096 0x862012c019017e 0x11e362866d0676) (w 0xbdc2ab83730896 0x136187831505f2 0x86419080b507a9 0x19b419d813506ba)))) (q (q (q (w 0x132050c6c50dc2 0x1a9a026c0bf018a 0xb0c00c80418082 0x31409b8019809a) (w 0x111c11d404d817e 0xd4c1aa862f071a 0x309461380e50a2e 0x1a5c34480e306ca)) (q (w 0x147c3348a0d0dda 0x2fc06180c518de 0x29419d8338814b 0x9a42e085c50b8e) (w 0xc541c881e703d6 0x7340e781370096 0x361c00640a5859a 0x94052804c816b))) (q (q (w 0x29cc02040258016 0x8a405f80c501b2 0x960058137004a 0x13600a83290fe5) (w 0x2963ee80011025 0x1f943eb821f0e7d 0x1d3c063801c81a7 0x54200ec00107de)) (q (w 0xc1c1de84891626 0x1f9439f85f70596 0x30c032823d003a 0xef4442401d802a) (w 0x13463887e50e7e 0x30c032823d003a 0xdcc0fd401d802a 0xc5411481a10072))))) (q (q (q (q (w 0xb4405f80c5096a 0x9400e8015014a 0x1643f8401d8016 0x9ac4a58444804b) (w 0xccc3e0404d892e 0x171c02e89b281c3 0xc540f3826914f2 0x2bac00c82cd0722)) (q (w 0x6619b86b5018a 0x1984362805b0431 0xa8a02dc68b0d22 0x170c1f483af003e) (w 0xcdc41689b3130a 0x147c6a8401f95d6 0x31400f80cd00ba 0x2c00e83370032))) (q (q (w 0x1a9c44880468033 0x2fc062806b114e 0x11e1618a98803b 0x74072c1451171) (w 0x1ac2468137008e 0x744538b10808f 0x7605f80c500d6 0x5ec36083c90dad)) (q (w 0x96c506825d026a 0x43e035896309a6 0x1d3c3ff82050fe5 0x43c069800101b6) (w 0x744161824f1992 0x30c062823d003a 0x5402380a5017e 0x5600c800b01ca)))) (q (q (q (w 0xe0442e87ad06d5 0x1ad447085a31b1e 0x99c02e401d866e 0xe0400e801f018a) (w 0xcdc6c788e10b46 0x2e0058019002a 0x286c5848b0f0da1 0x18f408d401588be)) (q (w 0x7624285328033 0x84417b838b03ad 0x7e43381b1112a 0xf5c07c807d07b1) (w 0x11e32a8ab10a62 0x4da03ec387155d 0x7f43ee40a583fa 0x5e417c8734817f))) (q (q (w 0x439f40c38aee 0x117443440c58e9e 0x3e61ba87da81cb 0x43e129855b14fd) (w 0x2e4208bc4b3028d 0xf7c1eb84af07e6 0x108c0ab41198caa 0x33cc55884050776)) (q (w 0xe1c05580e68237 0x2ae04a83db08e2 0x47614381730019 0x1e41c383a9020d) (w 0x6b407584dd00fe 0xeb4642899280f3 0xcac03c84c31b4a 0x3ae0bc89d880f3)))))) (q (q (q (q (q (w 0x47e5cb885d1329 0x72091c6551a6d 0x26fc5fc83591ca2 0x2e7a098c7e50c9a) (w 0xb1a09ac00b05d6 0xfe46d280e70016 0x139c179863d06f6 0x2640aa413d8016)) (q (w 0x2c06d816f011a 0x2834348810a811b 0x1d3406082d3002a 0x1cbc07180b1011a) (w 0x201c043806b018e 0x203c27587c102de 0x2c3f183ef00ca 0x134035819e810f))) (q (q (w 0x217414a8d8f190e 0x203c0708497139e 0x5bc005840b02ba 0x21c20584eb01c2) (w 0x11246d7404d8016 0x266005825510a6 0x1ac47484d303e1 0x57419b8099052a)) (q (w 0x102c27580e102de 0x2c026881b010e 0xa5415a404d8ef6 0x102c04cc0e1010f) (w 0x172085c00b009a 0x363c19b80e30046 0x574085802380d6 0x13420580e102de)))) (q (q (q (w 0x9e2026c00b09d6 0xfd4221405d8016 0xa085c00b052a 0x2c11f818300da) (w 0x29f4060825a8007 0x2bc22f8a1b122a 0x1c744d78003020e 0x8f439d87b5018e)) (q (w 0x1741ac810b0f72 0x138418f832d026a 0x24941d585cb0ba6 0x121c2b1833d027a) (w 0x2c1f7816100b2 0x2be005808680db 0x1b602680a500d9 0x2c175843f10e1))) (q (q (w 0x2c03680988217 0x6408681a480db 0x4ba00cc00b0ac6 0x116410d8a27014e) (w 0x276c08380710332 0x28040928049009e 0x36c1f7832d0686 0x2c12a807d070e)) (q (w 0xdc430c89728133 0x76c10d84e101e6 0x6cc0cc8519024e 0x12f427683c70662) (w 0x11cc00e84cf079a 0x2642a38a9108aa 0x89c1c3807d02ee 0x36c2b1825507de))))) (q (q (q (q (w 0x13407784c50016 0x399c71e40f380da 0x436414801505a6 0x2c62686bd0e75) (w 0x1d1404c85468283 0x50412a80f3044e 0x29426285d9021a 0x2c026806d01de)) (q (w 0x1f0c0798808814b 0x402680ef014a 0x23f467740a580da 0x161c0a18503143a) (w 0xdfc13c831f1b4a 0x1224175854708ee 0x3ce00582270ac6 0x3041698a250081))) (q (q (w 0x38c05880f30e82 0x1fa400087f300d6 0x2c12a848701de 0x1fcc3f480c30f6a) (w 0x29409b848701de 0x13402c800100da 0x122441e8134814b 0x164086873f0187)) (q (w 0x1342b180bf00da 0x13142ec80a50872 0x13402c80a50262 0x7d43eb406d8016) (w 0x13402c80a500da 0x2c14d8282809b 0x81c00781ec80db 0x1b43e08255052e)))) (q (q (q (w 0x2c02688170866 0x296219806c801f 0x2fe02680af0f7e 0x262077c4870fdd) (w 0x64262854704be 0x1efc12a80bf001e 0x29a079c00b009a 0x1c40cc812f0482)) (q (w 0x13b4092804913b6 0x74515808b079a 0x1f41c38407090a 0x89c0b5898f0132) (w 0x131405f83ef04f2 0x1efc12a800f0032 0x12600580f3009a 0x7430f83570799))) (q (q (w 0x26403e84070436 0x954113804906b2 0xfbc2b180190f7e 0x13426280bf001e) (w 0x3c02680ef0016 0x6421988488033 0x21c3df400f801e 0x126026800b0033)) (q (w 0x1efa043c80b0a89 0x1d2c04388190106 0x131421c85630186 0x13440b800f0fc2) (w 0x224c2db40498092 0x101c6d283d70b0e 0xf2c16085cd0bf2 0x158c32d8bf71b16))))))) (q (q (q (q (q (q (w 0x205c02487ef08f6 0xad2024c00b009a 0x1243e0800b0536 0x1243e082970276) (w 0xf0400e404d8016 0x26fc5fc82bd0612 0x22e32585630a7a 0x29e00582e315d9)) (q (w 0x1c741e3843d0b75 0x1ed424b896d099a 0x195c29e840f014e 0xbc40058bd10ac6) (w 0x3e0268049001e 0x14f4045840f0f85 0x134007800b0cae 0x2c3d5400f8092))) (q (q (w 0x183c16d80e48093 0x82c2da85590c22 0x17d40ca85eb085e 0xf642be839f076a) (w 0x2ac46798cb91076 0x136005853105e6 0x41c196806f1a61 0x4a408180e70006)) (q (w 0xcf40b084590e56 0x96413b40038016 0x22e2e982ac80df 0xb3a037c00b00dd) (w 0x286c4648c7b070a 0x17b434a8461129e 0xd3427c849e814f 0x94c1c140bf8862)))) (q (q (q (w 0x94c50e40ef889e 0x232463d82cf070a 0x2c13e40f38bda 0x4363488ba48207) (w 0x115c34e8a3d0541 0x252c491809d01ca 0x125c62b80330996 0x1a12072c5ed098a)) (q (w 0x7a442e892d14e6 0xa092c3370426 0x1a54125871d027a 0x1ed43dd86050cbe) (w 0x8f43d985ed0c56 0x29c39d4003801e 0x3c275823d0006 0x22439d40038f6a))) (q (q (w 0x146c0ee817c814f 0x77c36882a30d36 0x1ee419b8aeb0426 0x1ea420587bb0236) (w 0x3c3da80e50f86 0x27c292800d073e 0xc2058439014e 0x1da2001c7b5001e)) (q (w 0x166c4148a730486 0x1ac10e87bb0f52 0x3c3da8003047a 0xaac40e84e4814f) (w 0x115c20186d107ce 0x132c0c8803308aa 0x13ac2f6849704fe 0xce00587bb001e))))) (q (q (q (q (w 0x13408dc0230f71 0x3c20587bb09d6 0x1ac3e380330f86 0x29c001840b0872) (w 0xe4413040038f6a 0xce44a81b108c6 0x3644f3804d94e6 0x1814275813d0f72)) (q (w 0x3c3d98a4f0e76 0x942053c003047a 0x4be42e812505aa 0x1604160883104f1) (w 0x156407381b1030a 0x13ac3dc80a3080a 0xcf40b0872b001e 0x3c3dd812f0016))) (q (q (w 0x3c26282af01ea 0x45c3e140a388fa 0x291402640a38146 0x1cec302897d13ce) (w 0x13600784eb0bda 0x7e423682dd17b1 0x12cc234849d170e 0x25f44a6822d05ea)) (q (w 0x584076873b001e 0xcf408c87b90122 0x28c02687c30caa 0x24600180a70016) (w 0x22540d8846304c1 0x279c119822f14e6 0x13ac39d860512fa 0x1ecc527823d001e)))) (q (q (q (w 0x3ca051c0910006 0x29e2f6806b01de 0x31ec36986a50729 0x1a1c2bc88f50e06) (w 0x29c42e849b0322 0x45c3e185ed055e 0x3c26287bb09d6 0xc005847d01ea)) (q (w 0x46a076c0a30122 0x13ac02687c3008e 0x24400180ed0816 0x7dc20f40038146) (w 0x61c14a81c3038e 0x1a0453740478016 0x38c35180b10cee 0x4dc2cd882914e6))) (q (q (w 0x3c026c00b00d6 0x1cc2048c0af01ea 0xfbc000808d018e 0x41c1b681508147) (w 0x2fcc04f818d044a 0x28c3f28439071e 0x97c03b81ad070e 0x24407180c904aa)) (q (w 0x2c00180af00d6 0x131452780d28147 0xc07a80910146 0x28e02680c48123) (w 0x128419d805b1749 0x22406080f9141a 0x1ac07180b10146 0x374083405b8016)))))) (q (q (q (q (q (w 0x10c405f816901aa 0x13ac048805a8147 0xc057816f001e 0x6342a8405b8016) (w 0x14a048c00b04aa 0x25c1a5811d00e6 0x3a40738217031a 0x35c095847d020a)) (q (w 0x33da039c10700a7 0x334c10684130766 0x7c4002810311d2 0x32c52b87a90112) (w 0x226005806b01c6 0x334c1068a73181d 0x87c00281031012 0x25e005880101ea))) (q (q (w 0x2404117817f0219 0x1d1418a862d0182 0x2243f4809713d6 0x38c01180cb1002) (w 0x1ac3028a570b36 0x241c65640238016 0x1184591875708be 0x8c02d40898c0a)) (q (w 0x2bc0b7800f09d6 0x64001c00b0006 0x109439640198016 0x6413c82c1011a) (w 0x2c00187bf04aa 0x234034872c8047 0x643a580230286 0x1642011c0030f7e)))) (q (q (q (w 0x159c123830106e2 0x9540b7819900fa 0x14042db405b8016 0x1f413c82250b72) (w 0x16c0ea89c30482 0x32401a84cf078e 0x258c39680bd141a 0xb5c23084250182)) (q (w 0x18ac32f802301ea 0xfbc00c82550c0a 0x1efc3f080a30fde 0x8e005800f0006) (w 0x26439688ab121d 0x6412a825f011a 0x28c3f783ef02de 0xd600580030f7e))) (q (q (w 0x236c0ea80991521 0xe24027834f0332 0x181406d8307146a 0x28c12a816f001e) (w 0xd400580030f7e 0x1f8400c80231032 0x90401740238006 0x12403c83870156)) (q (w 0x1d2c064812904be 0x21c07183fb0ae6 0x954315849718ae 0x1efc00784c50816) (w 0xc00c806b0046 0xdb43e8402f8016 0xe3c3ce80910b1e 0x97c04f8525035a))))) (q (q (q (q (w 0xc3df830704aa 0x1d5c3a540358016 0x10e40178819006a 0x77c48a840b098a) (w 0x252c40583370f52 0x640b78805001e 0x2c00187bf0046 0x14c28687d0805f)) (q (w 0x4ac0d6847d04aa 0x7e45cc40358016 0x4ac23e8b8f0566 0xd40f188e500a2) (w 0x97c02883871b0a 0x64035816f04aa 0x1fbc3df80230816 0x8e0058003005e))) (q (q (w 0x4844e980f10f39 0xe1c0738d85025a 0x7e45cc8070806b 0x23c04a80ad12ea) (w 0x91c13c80270406 0x1443d8803502ce 0xf8c00187bf04aa 0x38c064800b025a)) (q (w 0x8c3a586630e5a 0x1fbc00c806b001e 0x97a001c003005e 0xfdc08340198016) (w 0x8e030849f178a 0x100c22c813f0655 0x2aea013c00b07de 0x9c4b180c911b2)))) (q (q (q (w 0x5a405283ef0c0a 0x8c00780030866 0x8e001843302d2 0x62013c06d0005) (w 0x2c001853d0116 0x2d042e580ba8033 0x110400c838f08d2 0x6600580030ca2)) (q (w 0x91c18f82c50b75 0xbe00585670e2a 0x112011c0230f65 0x2c0f182e1047e) (w 0x92448d894e806b 0xd43a789c30336 0x3c30282a70fe6 0x9c21b827b006e))) (q (q (w 0x1bbc0b0806f020e 0x2c001829b065e 0x2c8c01a873a808b 0x41c3da8045092e) (w 0x1bc13d86ef086e 0x58414d832f004e 0x2c0018023001e 0xc3c2cd8556804f)) (q (w 0x15dc368836b05b6 0x315c35f81df0f52 0x1c7201ac5ed066e 0xac39d812d0cc6) (w 0x1ed432e802b8076 0xdc3dc87bb006a 0x349c01783628077 0x2c8c331848f0e3a)))))))) (q (q (q (q (q (q (q (w 0x19443da80190e76 0x1ac01d87c30772 0x9c011800f0a7a 0x11c083400f8006) (w 0x11240b0826d00de 0x2c001829704aa 0x3c001853d02ea 0x2c13d40038016)) (q (w 0x9da00cc2c1001f 0x2c15240238016 0xbe00582e6804f 0x54a01dc00b04e9) (w 0x2c12a40458016 0x1260058256808f 0xc32027c00b05d5 0x2c21340518016))) (q (q (w 0x16e00581e280a7 0x105a030c00b07f9 0x2c20c406d8016 0x1e6005835880df) (w 0xde203ec00b0885 0x2c35040878016 0x23600584fc8117 0x12047c00b14cd)) (q (w 0x2c55140058016 0x25600583688123 0x4ca04bc00b06ed 0x2c2ce40998016) (w 0x28e00585a4813f 0x1992052c00b0cb1 0x2c33f40ab8016 0x2be005838e815b)))) (q (q (q (w 0xf2a05dc00b0d31 0x2c36d40bf8016 0x31e00583d0818b 0x1082069c00b052d) (w 0x2c14d40d78016 0x3b6005815e81bb 0xa52077c00b06c1 0x2c0ac40f18016)) (q (w 0x3e600582e881e7 0x2a2086c00b08cd 0x2c28640a98016 0x4660a1805c8017) (w 0x1a12089c1130955 0x19e0338a37043a 0x31208dc30b102d 0x47606980c580d6))) (q (q (w 0x155a090c9c30331 0x52c18982f90f3e 0x29cc54486950496 0x1c72097c5ed0f52) (w 0x28ec18f81290cf2 0xfbc244804f0a8e 0xc9402241298006 0x29142de84f509ee)) (q (w 0xc3c0258a591cce 0x1bf4348845f0626 0x17ec15d82be808b 0xdec03c80e70092) (w 0x1dbc27084e30f72 0x155c73381e5062a 0x5402282f505f2 0x4bc3e081290e76))))) (q (q (q (q (w 0xfbc04a87b70f76 0x563da87b30006 0x62022c0f100a5 0xa2417a830f01e6) (w 0x254078807d051a 0x66001804701b6 0x52024c0ed0045 0x1e401d40198032)) (q (w 0x3e41c382910302 0x1f8a025c0f1008e 0x124068804b025e 0x643ec809501e2) (w 0xc00a8137008e 0x41c06a80528033 0x11c078810d0092 0x8dc692874080fb))) (q (q (w 0x69c0ea8723007a 0x1740a1817100d2 0x1a6001806b0582 0xdd402e8db100f1) (w 0x33c0d380390286 0x155c5ed866f02ee 0x4dc0238069061e 0x2c40648c431052)) (q (w 0x1f5c3f3806b01c6 0xffc0dd40698006 0xc7c01c8a9106ea 0x1a400d825b141a) (w 0x38c05880c907de 0xc3eb87e700d6 0x33e3a888f480d3 0x30405088950362)))) (q (q (q (w 0x1a9c1d8866305ae 0x17b4539804d043a 0x310c05880690ef6 0x1f4035882901c6) (w 0x4dc00c87e70fae 0x1ea00ac003002a 0x3cc07340198102 0x41c076800e80d3)) (q (w 0xc40b8400f8176 0x3c40c08c448063 0x20607889ce80f7 0x28607881871a25) (w 0x3c4040808502b9 0x20624b840b01c2 0x6040c38079001d 0x35cc025408581e2))) (q (q (w 0x3c4025c0470092 0x5404088170f7e 0x2ee07280148103 0xc0c04b40818102) (w 0x11c6e7806f008e 0xdc3fe87c1100e 0x37418c800301ba 0x20605d8081002a)) (q (w 0x42c204856b0061 0xc600184890186 0x10542898149011d 0xfa443f8c7f072a) (w 0x245205dc4e3092e 0x30e643831b0eaa 0xfc50a80630cd1 0x30c2f98c7f0176)))))) (q (q (q (q (q (w 0x1a1c3fc826b190e 0x203c4148a570322 0xfe00184970ffa 0x18e17c82f70d45) (w 0xb4c56c88290d45 0x18e3ab82d300c6 0x10e401840bb9016 0xfc02c80bb0e96)) (q (w 0xc604080150816 0x20400a809d068d 0x1b40b840318062 0x27608e87c0807f) (w 0x4743dd80630e75 0x5404e86570156 0x1ee2031c0310102 0xd204ec7bb006a))) (q (q (w 0x125c59187450e8e 0x1ca401a87268177 0xa2c10d82231b96 0xb4014842505ea) (w 0x1b41608171061e 0x2ec03080970076 0x5404e804701a6 0x18c01880370102)) (q (w 0x3843df40298006 0xd62ea8ae68063 0xc3fd84bb0ff9 0x34c062831c80c7) (w 0x5401287ef0f6a 0xba012c0290fe2 0x1d0416b830f05ea 0x1246ae807b012e)))) (q (q (q (w 0xa4012804701e2 0x17241f487ce805f 0x19b4045814f00be 0x17c1f580b280bf) (w 0x1a9c52b84e303d2 0x17b454488290d46 0xa453987eb0fce 0x258a040c003002a)) (q (w 0x1d54081409d8196 0x1a8c0408c0f013a 0x29cc017882914ae 0x1fac3f38a890f6a) (w 0x5401480250bda 0x154c00b40158006 0x5e00187d9002a 0x1ff2012c4c5036d))) (q (q (w 0x1eda00bc003002e 0x102c03189f101a6 0xc00a87fd002e 0xc0128014802f) (w 0x9600187d90f6e 0x5c53982d70065 0x6b41cb807a8053 0xbe0238049012e)) (q (w 0x5c16b82110051 0x1edc04f802e8053 0x6fc05340338006 0x166c092801f055e) (w 0xa43a1847d0066 0x9400a87f7098a 0x261a00bc003002e 0x3c401d402581a6))))) (q (q (q (q (w 0x31c43bd4029808e 0x19a019c015098a 0x29cc0a5846308b6 0x279c4be88950422) (w 0x181400a8a4f0372 0x1f400b85ed1512 0x33a031c1370066 0x2f444a81b10082)) (q (w 0x13410e82d70182 0x29cc41483b100d6 0x4dc00b85ed1512 0x2d2019c03300c6) (w 0x13c052848b0256 0x54020c65b0906 0x1dbc05e837280c7 0x1f6c06484e301c6))) (q (q (w 0x82c39f89ad00f6 0xb0403c804f062a 0x1ecc02380f10052 0xa600b80330fc6) (w 0x28346d880390fb5 0x30405e80bf0192 0x18c23d80e30e7e 0x1f8c32d802900d6)) (q (w 0x1ecc0238017002a 0x8b40e440298066 0x324071831300aa 0x62414582f5051e) (w 0x2252027c04701e2 0xbc39f850508b6 0x13c3ed810f0646 0x2a2453987dd01e2)))) (q (q (q (w 0x23bc0d840558bda 0xb5c480803d04b6 0x38c35380c1017a 0x1540358829009a) (w 0xa42f68a731512 0xcc3d987dd002e 0x9632e80248053 0x942019c40b01c1)) (q (w 0x36442e8df71022 0xa400a84c5021e 0xf600b85ed1512 0x3a402e837b00d1) (w 0x28ec08285d50ba2 0xf400f87b90582 0x3d4095847d055e 0x17b45448029002a))) (q (q (w 0xf600187bb002e 0x52c48080cd00ad 0x25344be82f70aae 0xa42f68a890e76) (w 0xf601e87bb002e 0x13607880290066 0xc5417b876f01f9 0x349402ac017061e)) (q (w 0x5c0d0803909c6 0x15c017813880af 0x7f4019804f02ba 0x1722019c0290816) (w 0x1a8c1f481910116 0x15e3a386851902 0x15c16b8a3900a9 0x43c06c81e90072))))))) (q (q (q (q (q (q (w 0x17b4544860509c6 0xe600b802914e6 0xe44f58801003d 0x181401e804f005e) (w 0x5c01485ed1512 0x1efa019c04d0066 0x1efa01cc03301e2 0x54262811b0096)) (q (w 0x1b443180a2807b 0x3e024800f020e 0x3c025c06f0141 0x11c024802f1ae6) (w 0xe401e86050f7e 0x1fc039400f8066 0x4b423e81ad1ca6 0xbc6928162805f))) (q (q (w 0x8e439783e30012 0xc3c18982c1045a 0x16452b81fd0816 0x16bc00240098a22) (w 0x1627180f515d6 0xb4c017c9010aad 0x54004800502c6 0x20a452b81fd0816)) (q (w 0x1a1a002c029002e 0x40c1328c0f0826 0x38c62180cb0122 0x295c0fe80f500d6) (w 0x2601480171052 0x2104733809d0cd9 0x1400481630182 0x20a452b81fd0816)))) (q (q (q (w 0xa420580e10052 0x32040c8805e800b 0x5c271810f03d2 0x1a9c35180290bda) (w 0x17b4087811e8013 0x2102019c0170052 0x295c30282d71472 0x303c04e81028073)) (q (w 0xb0408c403d94ae 0xcc01e8a3914be 0x11c4148a730072 0x5c2f68a890c0a) (w 0x126c22740338052 0xbdc3438a6d129a 0x36408781e90012 0x2a2400a84c503b2))) (q (q (w 0x1eec01480170bda 0xec2ea8a3a8013 0x4ac23e801f0582 0xa42f68a89002a) (w 0x1cec00187bb002e 0xe40198c4d0012 0x1600780050052 0x2c02e81ff02e1)) (q (w 0x1efa004c0030212 0xfc011400b800a 0x4445f3401f8006 0x26242d58c4900e2) (w 0x4b412080930f62 0xc0c020804707c6 0x336401740338006 0x1cb45d98c430052))))) (q (q (q (q (w 0x2fc020874b0066 0x54405865b08f6 0x1403580170016 0xf8c07d402f801e) (w 0x16c18184250e5a 0x4ac23e80090582 0x2532004c0470e96 0x17b454480090e72)) (q (w 0xa400b802f102e 0x1400a880b001e 0x3742f240058016 0x54002865d062e) (w 0x15a425881f88013 0x4c26a883f0806 0x10dc32e847b0eb2 0x2c01587ca8017))) (q (q (w 0x2400a80050cba 0x34c06280088017 0xea002c00b000a 0xdc04c828b0242) (w 0x1eda004c0d3008e 0x12e41ad400b8006 0x234234801d001a 0x8f2006c2cb0c9a)) (q (w 0x102c018400f800a 0x3440b4015801e 0x5600280151032 0x5200bc00f0f7d) (w 0x1400b800b05f6 0x5624a8b228017 0x542488ab30bb9 0x5600284e31646)))) (q (q (q (w 0x5e083808712e5 0x3e404282e50515 0x3c402380650fca 0x36bc022401d800a) (w 0x12403e801d00b2 0x76005804701e2 0x3c402383050395 0x11c05c80228053)) (q (w 0x5a015c00501e2 0xac01480970096 0x13a4024801d0c0a 0x2c07880470a22) (w 0x704028401d8006 0xa2c02182e501e6 0x25c00b8187051e 0xa407880470092))) (q (q (w 0x2c00e8819002f 0xc002851109d2 0x7600287c28017 0xdf42be82490b69) (w 0x185c38e83c70ab2 0xb5c23080f7099e 0x1c74008896c8053 0x10e403a85250032)) (q (w 0x9ca008c003098a 0x4c3b2847d1112 0x443da86551446 0x164000837d0afa) (w 0x1ee4007873b0006 0x48a008c01d0016 0x195451180131302 0x8b4001837d0afa)))))) (q (q (q (q (q (w 0x44014897d0f6a 0x3c02c87b90062 0x1efc005801d0002 0x13a400b8808801f) (w 0x172008c003000a 0xbd418780b90582 0x3c402381890516 0x14007800b0022)) (q (w 0x29dc0798022802f 0x440c4828b002e 0x3c07880470016 0x206426b88048023) (w 0x3c02380f10022 0x72005c0050016 0x3e00580dd054e 0x2c00780b900c1))) (q (q (w 0x2c06e82a7000a 0x2e1c01681148017 0x25c00f8053060a 0x34c023865100c2) (w 0x36c402d400f8016 0x22402e88090e9e 0x38c40d80c905f6 0x1ac02387ff00b2)) (q (w 0xc0058005012a 0x4403088188023 0x2e43f9801d000a 0x19340554011800a) (w 0xc01a801e802f 0x3fc09340198016 0x2b4057803b0136 0x9c06f84c10846)))) (q (q (q (w 0x6400380d7016e 0x1e00180750a4a 0x134c4838c830995 0x1ac07180b1012a) (w 0x11543da80030016 0x3400c801b01ae 0x17640008439189a 0x313400340198016)) (q (w 0x10d2003c00b0872 0xcdc4a5801b9566 0x1f043db87b909c6 0x2542058007006e) (w 0xc002800b002e 0x1ee2003c0110f6a 0x1f043db873b002a 0xc04a87bf006e))) (q (q (w 0x1c00687b50016 0xdaa003c0110032 0x295c0de810314aa 0x2c404a894b09a6) (w 0x2c525806b01c6 0x104430340158006 0x26946518a6d11d2 0x543f380770fe2)) (q (w 0xc3c51c81d3011e 0x8bc0a1805d0582 0x5dc48281a70466 0x324058800d17e6) (w 0x1764000843901c6 0x1c023806b0022 0x3600180050016 0x6a00ac0c70105))))) (q (q (q (q (w 0x252c40284e3066e 0x5e00180050ff6 0x26c0c785ad0455 0x2b2c05481ab159e) (w 0x2dc2608b9d1286 0x4442be84410202 0x660018307008e 0x173435b848f1645)) (q (w 0x644a4874b1576 0x10e440b80170afa 0x2542058307002a 0x2200bc0030016) (w 0x5400b8009801e 0x1fba007c00b060e 0x54183800f0012 0x2c0088007001a))) (q (q (w 0xcfc23c8112800f 0x1044474400983e6 0x5dc0d3860709e6 0x74c6518a6d0526) (w 0x23c23787e50412 0x32405882f5045e 0x38c621830f062a 0x204c035805d0582)) (q (w 0x1400580470ffe 0x9440c400d8006 0x1c05c801d001a 0x339c4a6400d800a) (w 0x45c3dc873b0afa 0x1ecc3db80e105f6 0xc00286550002 0x27f421880088003)))) (q (q (w 0x82004c7b30caa 0x15ec3208833073e 0xc5cb80eb0ae6 0x1d54382800b000a) (w 0x45c39d800b0966 0x10dc3dc80e30196 0x243db87bf006e 0x2c32a806b0002)) (q (w 0x6003800d0006 0x5dc2b68a470351 0x2fcc216847f0026 0x2f9c2598307032e) (w 0x38c06480470caa 0x2884001800b00d6 0x1c000800d01de 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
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
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  intro h10 h12 h16 h27 h28 h32 h33 h36 h44 h52 h56 h58 h59 h64 h79 h100 h106 h120 h122 h123 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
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
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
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
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2732981 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4148,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1109 85),(R (R u106 Z2164 106) u122 122),(R u121 Z3150 121)⟩,⟨Z288,Z1372,Z2370,Z3425⟩,⟨Z713,(R u79 Z1595 79),Z2580,Z3818⟩,⟨Z967,(R u37 Z1906 37),(R u120 Z2839 120),Z4016⟩⟩,⟨⟨(R u10 (R u1 Z43 1) 10),(R u85 Z1166 85),Z2203,(R Z3205 u122 122)⟩,⟨(R (R Z379 u16 16) u136 136),(R (R Z1445 u76 76) u96 96),(R Z2408 u15 15),Z3519⟩,⟨(R u79 Z773 79),(R u36 Z1724 36),Z2630,Z3908⟩,⟨Z992,(R u37 Z1959 37),(R u120 Z2896 120),Z4041⟩⟩,⟨⟨(R u1 Z104 1),(R u120 Z1218 120),(R u37 Z2284 37),(R Z3258 u123 123)⟩,⟨(R u12 (R u10 Z470 10) 12),Z1500,(R u79 Z2428 79),Z3632⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1791 u33 33),Z2688,Z3952⟩,⟨Z1036,(R u101 Z1998 101),(R u57 Z2925 57),(R Z4063 u27 27)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1282,Z2345,Z3317⟩,⟨(R u12 (R u10 Z567 10) 12),Z1532,Z2488,Z3694⟩,⟨Z924,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R Z2777 u56 56),Z3997⟩,⟨(R u85 Z1073 85),(R u120 Z2053 120),Z3098,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4153,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1128,(R (R u106 (R Z2169 u74 74) 106) u122 122),Z3167⟩,⟨(R Z296 u69 69),Z1384,(R u106 Z2374 106),Z3445⟩,⟨(R Z723 u74 74),(R u79 Z1599 79),(R Z2589 u122 122),Z3824⟩,⟨Z971,(R u37 Z1911 37),Z2849,Z4024⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1171 85),(R Z2219 u123 123),(R Z3210 u122 122)⟩,⟨Z403,(R u21 Z1456 21),Z2413,Z3525⟩,⟨(R u79 Z805 79),(R u106 Z1755 106),(R Z2642 u123 123),Z3912⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1969 37),(R u120 Z2901 120),Z4045⟩⟩,⟨⟨(R u65 Z126 65),(R u120 Z1227 120),(R u101 Z2304 101),(R Z3263 u123 123)⟩,⟨Z512,Z1507,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3644⟩,⟨Z896,Z1811,(R u37 (R u21 Z2710 21) 37),Z3956⟩,⟨Z1040,(R u36 Z2016 36),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4088⟩⟩,⟨⟨(R u36 Z160 36),(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2354 u42 42),Z3322⟩,⟨(R u79 Z647 79),Z1544,Z2537,Z3746⟩,⟨Z928,(R u37 Z1885 37),(R u120 Z2793 120),Z4001⟩,⟨(R u21 Z1078 21),(R u57 Z2076 57),(R (R Z3102 u122 122) u123 123),Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4159,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1133 21),Z2185,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z332,(R Z1392 u123 123),Z2383,Z3495⟩,⟨(R u79 Z755 79),(R (R (R u32 (R Z1630 u16 16) 32) u64 64) u160 160),Z2594,Z3868⟩,⟨Z981,(R u101 Z1933 101),Z2858,Z4028⟩⟩,⟨⟨(R u65 Z71 65),(R u32 Z1190 32),(R u106 Z2250 106),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u10 (R u1 Z408 1) 10),(R u85 Z1478 85),(R u79 Z2417 79),Z3555⟩,⟨Z830,Z1765,(R u120 Z2674 120),Z3917⟩,⟨Z1020,(R u37 Z1974 37),(R u120 Z2906 120),(R Z4052 u27 27)⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1245 57),(R u101 Z2322 101),(R u120 Z3295 120)⟩,⟨(R u79 Z550 79),(R u32 Z1513 32),Z2469,Z3661⟩,⟨Z901,(R u36 Z1819 36),(R u101 (R u85 Z2736 85) 101),Z3981⟩,⟨(R u21 Z1050 21),Z2026,(R u121 Z2942 121),Z4098⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1325,Z2359,Z3327⟩,⟨(R u79 Z660 79),(R Z1548 u96 96),Z2551,Z3756⟩,⟨Z932,(R u101 Z1891 101),Z2804,Z4005⟩,⟨(R u21 Z1083 21),(R u121 (R u106 Z2096 106) 121),(R u57 Z3112 57),Z4139⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4166,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1144 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3187⟩,⟨(R u79 Z344 79),Z1429,Z2390,Z3501⟩,⟨(R u79 Z768 79),(R u101 (R u65 Z1698 65) 101),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3900⟩,⟨Z985,(R u101 Z1938 101),(R u120 Z2889 120),Z4033⟩⟩,⟨⟨(R u1 Z91 1),(R u32 Z1199 32),(R (R Z2274 u76 76) u100 100),Z3239⟩,⟨(R u65 Z450 65),(R u85 Z1488 85),(R u79 Z2424 79),Z3608⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1774 36),(R u120 Z2680 120),Z3944⟩,⟨Z1029,(R u101 Z1987 101),(R u120 Z2910 120),(R Z4058 u27 27)⟩⟩,⟨⟨(R u12 Z149 12),(R u121 Z1271 121),Z2333,Z3302⟩,⟨(R u79 Z556 79),Z1518,Z2484,Z3668⟩,⟨Z920,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2753,(R Z3985 u27 27)⟩,⟨(R u85 Z1064 85),Z2046,Z3052,Z4125⟩⟩,⟨⟨Z284,(R (R Z1339 u74 74) u122 122),(R u106 Z2366 106),Z3417⟩,⟨(R u10 Z690 10),(R u32 Z1562 32),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3810⟩,⟨Z943,(R u101 Z1896 101),(R Z2829 u56 56),Z4012⟩,⟨(R u85 Z1105 85),(R u121 Z2109 121),(R u121 Z3137 121),Z4143⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4149,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1110 85),(R (R u106 (R Z2166 u74 74) 106) u122 122),Z3155⟩,⟨Z290,Z1373,Z2371,Z3427⟩,⟨(R Z719 u74 74),(R u79 Z1596 79),Z2583,Z3820⟩,⟨Z968,(R u37 Z1907 37),(R u120 Z2840 120),Z4017⟩⟩,⟨⟨(R u10 (R u1 Z44 1) 10),(R u85 Z1167 85),Z2205,(R Z3206 u122 122)⟩,⟨Z400,(R (R Z1446 u76 76) u96 96),Z2409,Z3521⟩,⟨(R u79 Z774 79),(R u36 Z1725 36),Z2636,Z3909⟩,⟨Z1001,(R u37 Z1960 37),(R u120 Z2897 120),Z4042⟩⟩,⟨⟨(R u65 Z116 65),Z1220,(R u37 Z2287 37),(R Z3259 u123 123)⟩,⟨(R u12 (R u10 Z471 10) 12),(R u32 Z1501 32),Z2429,Z3635⟩,⟨Z883,Z1808,(R u120 Z2691 120),Z3953⟩,⟨Z1037,(R u101 Z1999 101),(R u57 Z2926 57),(R Z4064 u27 27)⟩⟩,⟨⟨(R u36 Z157 36),Z1288,Z2349,Z3318⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),Z1533,(R u57 Z2490 57),Z3701⟩,⟨Z925,(R u37 Z1873 37),(R u120 Z2790 120),Z3998⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u120 Z2057 120),(R (R Z3099 u122 122) u123 123),Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4156,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1129,Z2170,Z3168⟩,⟨(R Z298 u69 69),(R Z1389 u123 123),Z2375,Z3488⟩,⟨(R u79 Z751 79),(R u32 Z1608 32),(R Z2591 u122 122),Z3825⟩,⟨Z972,(R u37 Z1913 37),Z2850,Z4025⟩⟩,⟨⟨(R u65 Z65 65),Z1180,(R Z2220 u123 123),Z3211⟩,⟨Z404,(R u21 Z1458 21),Z2414,Z3545⟩,⟨(R u79 Z807 79),(R u106 Z1756 106),(R Z2644 u123 123),Z3913⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1970 37),(R u120 Z2902 120),Z4047⟩⟩,⟨⟨(R u65 Z127 65),(R Z1229 u96 96),(R u101 Z2310 101),Z3291⟩,⟨(R u12 Z516 12),Z1510,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3645⟩,⟨Z897,(R Z1812 u100 100),(R u37 (R u21 Z2716 21) 37),Z3958⟩,⟨Z1041,(R u36 Z2018 36),(R u121 Z2939 121),Z4090⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),Z1315,(R Z2355 u42 42),Z3323⟩,⟨(R u79 Z648 79),Z1545,Z2541,Z3747⟩,⟨Z929,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u120 Z2794 120),Z4002⟩,⟨(R u21 Z1079 21),(R u57 Z2080 57),Z3105,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4160,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1140 21),Z2188,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z334 79),(R Z1393 u123 123),Z2385,Z3496⟩,⟨(R u79 Z756 79),(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),Z2613,Z3896⟩,⟨Z982,(R u101 Z1934 101),(R u120 Z2886 120),Z4029⟩⟩,⟨⟨(R Z87 u74 74),(R u32 Z1193 32),(R u106 Z2252 106),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u10 (R u1 Z414 1) 10),(R u85 Z1481 85),(R u79 Z2418 79),Z3557⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1770 36),Z2675,Z3941⟩,⟨Z1022,(R Z1983 u167 167),(R u120 Z2907 120),(R Z4055 u27 27)⟩⟩,⟨⟨Z139,(R Z1256 u27 27),Z2325,Z3296⟩,⟨(R u79 Z551 79),(R u32 Z1514 32),Z2478,Z3663⟩,⟨Z904,(R u36 Z1822 36),(R u101 (R u85 Z2742 85) 101),Z3982⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u36 Z2029 36),(R u121 Z2943 121),Z4100⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R Z1336 u122 122),(R u106 Z2361 106),Z3328⟩,⟨(R Z669 u69 69),(R Z1550 u96 96),Z2560,Z3757⟩,⟨Z933,(R u101 Z1892 101),Z2806,Z4006⟩,⟨(R u21 Z1085 21),(R u121 (R u106 Z2100 106) 121),(R u57 Z3117 57),Z4140⟩⟩⟩,⟨⟨⟨⟨Z35,Z4167,Z35,Z35⟩,(R u85 Z1156 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3188⟩,⟨(R u79 Z346 79),Z1435,Z2394,Z3505⟩,⟨(R u79 Z769 79),(R u101 (R u65 Z1703 65) 101),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3901⟩,⟨Z988,(R u101 Z1939 101),(R u120 Z2890 120),(R Z4034 u27 27)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1205 u56 56),Z2276,Z3241⟩,⟨(R Z455 u74 74),(R u85 Z1490 85),Z2425,Z3610⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1775 36),Z2682,(R Z3945 u27 27)⟩,⟨Z1030,(R u101 Z1995 101),(R u120 Z2911 120),(R Z4059 u27 27)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u121 Z1274 121),Z2339,(R u120 Z3304 120)⟩,⟨(R u79 Z557 79),Z1519,Z2485,Z3670⟩,⟨Z921,(R (R (R u36 Z1840 36) u44 44) u164 164),Z2770,(R Z3986 u27 27)⟩,⟨(R u85 Z1066 85),(R u120 Z2047 120),Z3095,Z4126⟩⟩,⟨⟨Z285,(R (R Z1340 u74 74) u122 122),(R u106 Z2367 106),Z3418⟩,⟨Z705,(R (R Z1579 u15 15) u27 27),(R (R Z2566 u58 58) u178 178),Z3811⟩,⟨Z946,(R u101 Z1898 101),(R Z2830 u56 56),Z4013⟩,⟨(R u85 Z1106 85),(R u106 Z2144 106),(R u121 Z3138 121),Z4145⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4151,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R u85 Z1111 85),(R (R u106 (R Z2167 u74 74) 106) u122 122),Z3158⟩,⟨Z291,Z1375,(R u106 Z2372 106),Z3428⟩,⟨(R Z720 u74 74),Z1597,Z2586,Z3821⟩,⟨Z969,(R u37 Z1908 37),(R u120 Z2841 120),(R Z4018 u27 27)⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1168 85),Z2214,(R Z3207 u122 122)⟩,⟨Z401,Z1447,Z2411,Z3522⟩,⟨(R u79 Z775 79),(R u36 Z1728 36),Z2639,Z3910⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1961 37),(R u120 Z2898 120),Z4043⟩⟩,⟨⟨(R u65 Z117 65),(R u120 Z1221 120),(R u37 Z2290 37),(R Z3260 u123 123)⟩,⟨(R u12 (R u10 Z473 10) 12),(R u32 Z1503 32),Z2435,Z3639⟩,⟨Z894,Z1809,(R Z2697 u100 100),Z3954⟩,⟨Z1038,Z2009,(R u57 Z2927 57),Z4084⟩⟩,⟨⟨(R u12 Z158 12),(R u10 Z1296 10),(R Z2351 u42 42),Z3319⟩,⟨(R (R Z639 u5 5) u15 15),Z1536,(R Z2511 u33 33),Z3742⟩,⟨Z926,(R u37 Z1875 37),(R u120 Z2791 120),Z3999⟩,⟨Z1076,(R Z2059 u100 100),(R (R Z3100 u122 122) u123 123),Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4157,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1130 21),Z2181,Z3178⟩,⟨(R (R Z326 u5 5) u15 15),(R Z1390 u123 123),Z2379,Z3489⟩,⟨(R u79 Z753 79),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R Z2592 u122 122),Z3854⟩,⟨Z979,(R Z1931 u166 166),Z2851,Z4026⟩⟩,⟨⟨(R u65 Z67 65),Z1182,(R Z2221 u123 123),Z3226⟩,⟨Z405,(R u21 Z1462 21),(R u79 Z2415 79),Z3546⟩,⟨(R u79 Z812 79),(R u106 Z1758 106),(R Z2645 u123 123),Z3915⟩,⟨Z1016,(R u37 Z1971 37),(R u120 Z2903 120),Z4048⟩⟩,⟨⟨(R u65 Z128 65),Z1235,(R u101 Z2316 101),(R u120 Z3292 120)⟩,⟨(R u12 Z521 12),(R u32 Z1511 32),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3649⟩,⟨Z898,(R Z1813 u100 100),(R u37 (R u21 Z2719 21) 37),Z3959⟩,⟨(R u21 Z1044 21),Z2020,(R u121 Z2940 121),Z4093⟩⟩,⟨⟨Z173,Z1316,(R u106 Z2356 106),Z3325⟩,⟨(R u79 Z656 79),Z1546,Z2547,Z3749⟩,⟨Z930,(R u101 Z1889 101),(R u120 Z2795 120),Z4003⟩,⟨(R u21 Z1080 21),(R (R Z2086 u33 33) u42 42),(R u57 Z3106 57),Z4136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4161,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1142 21),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z3183 u58 58) u190 190)⟩,⟨(R u79 Z335 79),Z1422,Z2387,Z3498⟩,⟨(R u79 Z757 79),(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3898⟩,⟨Z983,(R u101 Z1936 101),(R u120 Z2887 120),Z4031⟩⟩,⟨⟨Z88,Z1194,Z2255,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z446 65),(R u85 Z1482 85),Z2420,Z3560⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1771 36),Z2677,Z3942⟩,⟨Z1025,(R u101 Z1985 101),(R u120 Z2908 120),(R Z4056 u27 27)⟩⟩,⟨⟨Z141,(R u121 Z1265 121),Z2329,(R u120 Z3298 120)⟩,⟨Z554,(R u32 Z1515 32),Z2482,Z3665⟩,⟨Z906,(R u36 Z1825 36),(R u101 (R u85 Z2745 85) 101),Z3983⟩,⟨(R u85 Z1060 85),(R Z2035 u56 56),(R u121 Z2944 121),Z4102⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z1337 u74 74) u122 122),(R u106 Z2362 106),Z3388⟩,⟨Z671,Z1553,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3767⟩,⟨Z934,(R u101 Z1894 101),Z2823,Z4007⟩,⟨(R u85 Z1103 85),(R u121 Z2102 121),(R u57 Z3118 57),Z4141⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R u85 Z1157 85),Z2200,Z3194⟩,⟨Z353,(R (R Z1441 u76 76) u96 96),Z2399,Z3506⟩,⟨(R u79 Z771 79),(R u101 (R u65 Z1704 65) 101),Z2623,(R Z3902 u27 27)⟩,⟨Z989,Z1957,(R u120 Z2891 120),Z4037⟩⟩,⟨⟨(R u1 Z102 1),Z1214,(R u37 Z2278 37),Z3247⟩,⟨(R u12 (R u10 Z460 10) 12),(R u85 Z1493 85),(R u79 Z2426 79),Z3612⟩,⟨(R u85 (R u65 Z868 65) 85),Z1782,(R u120 Z2684 120),Z3948⟩,⟨Z1032,(R u101 Z1996 101),(R u57 Z2923 57),(R Z4060 u27 27)⟩⟩,⟨⟨(R u36 Z151 36),(R u121 Z1277 121),Z2343,(R u120 Z3307 120)⟩,⟨Z558,Z1520,Z2486,Z3689⟩,⟨Z922,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2771,Z3990⟩,⟨(R u85 Z1068 85),(R u120 Z2051 120),Z3096,Z4127⟩⟩,⟨⟨Z286,Z1368,(R u106 Z2368 106),Z3420⟩,⟨Z706,(R u79 Z1591 79),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3816⟩,⟨(R Z957 u27 27),(R u101 (R Z1904 u69 69) 101),(R u120 Z2837 120),Z4014⟩,⟨(R u85 Z1107 85),(R u106 Z2145 106),(R u121 Z3143 121),Z4146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4152,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1112 85),(R (R u106 (R Z2168 u74 74) 106) u122 122),Z3166⟩,⟨Z293,Z1378,(R u106 Z2373 106),Z3430⟩,⟨(R Z722 u74 74),(R u79 Z1598 79),(R Z2588 u122 122),Z3823⟩,⟨Z970,(R u37 Z1910 37),(R u120 Z2842 120),Z4021⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1170 85),(R Z2217 u123 123),(R Z3209 u122 122)⟩,⟨Z402,(R u21 Z1449 21),(R u79 Z2412 79),Z3524⟩,⟨(R u79 Z776 79),(R (R Z1737 u33 33) u42 42),(R Z2641 u123 123),Z3911⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1962 37),(R u120 Z2900 120),Z4044⟩⟩,⟨⟨(R u65 Z118 65),(R u120 Z1224 120),(R Z2299 u173 173),(R Z3262 u123 123)⟩,⟨(R (R u10 Z484 10) u42 42),(R u32 Z1504 32),Z2437,Z3641⟩,⟨Z895,Z1810,Z2700,Z3955⟩,⟨Z1039,Z2011,(R u57 Z2928 57),Z4086⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R u10 Z1305 10),(R Z2352 u42 42),Z3321⟩,⟨(R u79 Z645 79),Z1543,(R u121 Z2516 121),Z3743⟩,⟨Z927,(R u37 Z1879 37),(R u120 Z2792 120),Z4000⟩,⟨(R u21 Z1077 21),Z2064,(R (R Z3101 u122 122) u123 123),Z4133⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4158,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1131 21),Z2183,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z331 79),(R Z1391 u123 123),Z2382,Z3491⟩,⟨(R u79 Z754 79),(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),(R Z2593 u122 122),Z3866⟩,⟨Z980,(R u101 Z1932 101),Z2852,Z4027⟩⟩,⟨⟨(R u65 Z68 65),(R u32 Z1187 32),(R Z2222 u123 123),Z3231⟩,⟨Z406,(R u85 Z1475 85),Z2416,Z3551⟩,⟨(R (R Z829 u76 76) u96 96),(R Z1761 u100 100),(R Z2646 u123 123),Z3916⟩,⟨Z1017,(R u37 Z1972 37),(R u120 Z2904 120),Z4049⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z1242 57),(R u101 Z2320 101),Z3293⟩,⟨(R (R Z538 u15 15) u27 27),(R u32 Z1512 32),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3651⟩,⟨Z899,(R Z1814 u100 100),(R u37 (R u21 Z2720 21) 37),Z3960⟩,⟨(R u21 Z1046 21),(R u36 Z2022 36),(R u121 Z2941 121),Z4094⟩⟩,⟨⟨Z179,Z1319,Z2358,Z3326⟩,⟨(R u79 Z657 79),(R Z1547 u96 96),Z2548,Z3752⟩,⟨Z931,(R u101 Z1890 101),Z2797,Z4004⟩,⟨(R u21 Z1081 21),(R u121 (R u106 Z2093 106) 121),(R u57 Z3111 57),Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4165,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1143 21),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z343 79),Z1424,Z2388,Z3500⟩,⟨(R u79 Z763 79),(R u101 (R u65 Z1692 65) 101),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3899⟩,⟨Z984,(R u101 Z1937 101),(R u120 Z2888 120),Z4032⟩⟩,⟨⟨(R u1 Z90 1),(R u32 Z1196 32),(R u106 Z2261 106),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z449 65),(R u85 Z1484 85),(R u79 Z2421 79),Z3602⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1773 36),(R u120 Z2678 120),Z3943⟩,⟨Z1026,(R u101 Z1986 101),(R u120 Z2909 120),(R Z4057 u27 27)⟩⟩,⟨⟨(R u12 Z146 12),(R u121 Z1268 121),Z2332,(R u120 Z3301 120)⟩,⟨(R u79 Z555 79),(R u32 Z1516 32),Z2483,Z3666⟩,⟨Z908,(R u36 Z1831 36),(R u101 (R u85 Z2746 85) 101),Z3984⟩,⟨(R u85 Z1062 85),(R u120 Z2045 120),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4124⟩⟩,⟨⟨Z247,(R (R Z1338 u74 74) u122 122),Z2365,Z3415⟩,⟨(R u10 Z688 10),(R u32 Z1557 32),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3773⟩,⟨Z936,(R u101 Z1895 101),Z2824,Z4008⟩,⟨(R u85 Z1104 85),(R u121 Z2106 121),(R u121 Z3132 121),Z4142⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1158 85),Z2201,Z3200⟩,⟨(R (R Z374 u16 16) u136 136),(R (R Z1443 u76 76) u96 96),(R Z2406 u15 15),Z3517⟩,⟨(R u79 Z772 79),Z1712,Z2626,Z3905⟩,⟨Z990,Z1958,(R u120 Z2894 120),Z4040⟩⟩,⟨⟨(R u1 Z103 1),(R u120 Z1215 120),(R u37 Z2281 37),Z3253⟩,⟨(R u12 (R u10 Z462 10) 12),Z1496,(R u79 Z2427 79),Z3613⟩,⟨(R u85 (R u65 Z873 65) 85),Z1785,(R u120 Z2686 120),Z3951⟩,⟨Z1033,(R u101 Z1997 101),(R u57 Z2924 57),(R Z4062 u27 27)⟩⟩,⟨⟨(R u12 Z155 12),(R u121 Z1280 121),Z2344,(R Z3313 u96 96)⟩,⟨(R Z562 u76 76),Z1525,Z2487,Z3690⟩,⟨Z923,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R Z2776 u56 56),Z3992⟩,⟨(R u85 Z1069 85),Z2052,Z3097,Z4128⟩⟩,⟨⟨Z287,Z1369,Z2369,Z3422⟩,⟨Z707,Z1592,Z2577,Z3817⟩,⟨(R Z962 u27 27),Z1905,(R u120 Z2838 120),Z4015⟩,⟨(R u85 Z1108 85),(R u106 Z2154 106),(R u121 Z3144 121),Z4147⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
