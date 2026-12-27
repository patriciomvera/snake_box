import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s2678354 : Store4 := (node (node (node (node (node (lf 57349) (lf 103916265447589) (lf 60480052314150) (lf 57349)) (node (lf 3025491222364862709779) (lf 516155) (lf 138555311210682) (lf 3025491222364862709779)) (node (lf 104463940632718) (lf 13758931085) (lf 3309923) (lf 104463940632718)) (node (lf 385069) (lf 999917328870719638) (lf 385069) (lf 385069))) (node (node (lf 13221568645) (lf 105015777091735) (lf 68726792429645) (lf 13221568645)) (node (lf 46732801122309) (lf 6778691653) (lf 8188182590) (lf 46732801122309)) (node (lf 10773348927599370608644) (lf 14027448463) (lf 117659019165736) (lf 10773348927599370608644)) (node (lf 15906218149) (lf 68725718605909) (lf 15906218149) (lf 15906218149))) (node (node (lf 11208351879) (lf 136351858458792) (lf 16040706222) (lf 11208351879)) (node (lf 47832446984199) (lf 5839052807) (lf 3227941) (lf 47832446984199)) (node (lf 56628540153895) (lf 5839151123) (lf 1490998) (lf 56628540153895)) (node (lf 11745419407) (lf 17248805081) (lf 11745419407) (lf 11745419407))) (node (node (lf 1417357) (lf 8389107771) (lf 141303956185273) (lf 1417357)) (node (lf 1794203) (lf 745549) (lf 3162443) (lf 1794203)) (node (lf 1035923583082487942) (lf 972894631594852500) (lf 2031736) (lf 1035923583082487942)) (node (lf 3691405331) (lf 59380406698020) (lf 3691405331) (lf 3691405331)))) (node (node (node (lf 1204357) (lf 846777897163571348) (lf 1071984270166999206) (lf 1204357)) (node (lf 12013723795) (lf 4228341815) (lf 68727664771132) (lf 12013723795)) (node (lf 122058542596238) (lf 5436465223) (lf 3260781) (lf 122058542596238)) (node (lf 1532077) (lf 16711885013) (lf 1532077) (lf 1532077))) (node (node (lf 11074183301) (lf 105015642742935) (lf 139104127590605) (lf 11074183301)) (node (lf 12147925125) (lf 55531042021381) (lf 17249042680) (lf 12147925125)) (node (lf 99517145063557) (lf 16040845519) (lf 136350717116456) (lf 99517145063557)) (node (lf 1433647) (lf 12839492372788973043788) (lf 1433647) (lf 1433647))) (node (node (lf 13356032135) (lf 4501284810151336230938) (lf 811091) (lf 13356032135)) (node (lf 12282159239) (lf 127008023109831) (lf 3227943) (lf 12282159239)) (node (lf 10846928735012546469894) (lf 14698602707) (lf 125358553464916) (lf 10846928735012546469894)) (node (lf 8781505959783715618958) (lf 17181688024) (lf 8781505959783715618958) (lf 8781505959783715618958))) (node (node (lf 1171591) (lf 8389107757) (lf 140754200363192) (lf 1171591)) (node (lf 12684845197) (lf 1794255) (lf 3293515) (lf 12684845197)) (node (lf 26391030841380) (lf 52232641470535) (lf 26391030841380) (lf 26391030841380)) (node (lf 12148170899) (lf 130307766132901) (lf 12148170899) (lf 12148170899)))) (node (node (node (lf 1409359877) (lf 1499191) (lf 136904835916005) (lf 1409359877)) (node (lf 7748434236364146507923) (lf 105015844192430) (lf 140754468946156) (lf 7748434236364146507923)) (node (lf 55528357437477) (lf 7449731143) (lf 3285391) (lf 55528357437477)) (node (lf 3288703013) (lf 8255152219) (lf 3288703013) (lf 3288703013))) (node (node (lf 1543577607) (lf 855785096552431766) (lf 130307430383788) (lf 1543577607)) (node (lf 954862087049461892) (lf 125907840311429) (lf 3227907) (lf 954862087049461892)) (node (lf 125906229502117) (lf 184723389923404) (lf 125356405981236) (lf 125906229502117)) (node (lf 4228243495) (lf 1576312102422495310) (lf 4228243495) (lf 4228243495))) (node (node (lf 73735) (lf 16845873339) (lf 2056419) (lf 73735)) (node (lf 188437) (lf 126458200178887) (lf 3195179) (lf 188437)) (node (lf 127005338443943) (lf 1744981) (lf 1753174) (lf 127005338443943)) (node (lf 11879702697) (lf 194620404039779) (lf 11879702697) (lf 11879702697))) (node (node (lf 13892706439) (lf 16980091067) (lf 1024123) (lf 13892706439)) (node (lf 12617728148) (lf 6241787981) (lf 3277149) (lf 12617728148)) (node (lf 101716168335525) (lf 47834259308566) (lf 101716168335525) (lf 101716168335525)) (node (lf 1482805) (lf 1044961022799544484) (lf 1482805) (lf 1482805)))) (node (node (node (lf 4630814725) (lf 30239925518358) (lf 128108541542568) (lf 4630814725)) (node (lf 46732801122323) (lf 4161241136) (lf 140754468831420) (lf 46732801122323)) (node (lf 29140078338053) (lf 4058707078566841466894) (lf 3219847) (lf 29140078338053)) (node (lf 12685025453) (lf 16846151899) (lf 12685025453) (lf 12685025453))) (node (node (lf 4765048839) (lf 136901614297257) (lf 7449927727) (lf 4765048839)) (node (lf 3691175943) (lf 1630279) (lf 3350935) (lf 3691175943)) (node (lf 1368103) (lf 5839167571) (lf 138550545711156) (lf 1368103)) (node (lf 12819243183) (lf 1827031) (lf 12819243183) (lf 12819243183))) (node (node (lf 11342520455) (lf 16845856923) (lf 1859763) (lf 11342520455)) (node (lf 155037179535378) (lf 5369282628) (lf 3309875) (lf 155037179535378)) (node (lf 127005875364007) (lf 46734747664404) (lf 136354743648356) (lf 127005875364007)) (node (lf 3691421747) (lf 59930162520133) (lf 3691421747) (lf 3691421747))) (node (node (lf 114361021612172) (lf 16980091053) (lf 1007675) (lf 114361021612172)) (node (lf 14966546583) (lf 7315628109) (lf 3277151) (lf 14966546583)) (node (lf 8560118009301034123428) (lf 999917878962176198) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 32988906012692) (lf 61029808136231) (lf 32988906012692) (lf 32988906012692))))) (node (node (node (node (lf 155655) (lf 103916265447573) (lf 131407277777063) (lf 155655)) (node (lf 10134659219) (lf 4228309039) (lf 2072701) (lf 10134659219)) (node (lf 122056126677134) (lf 15906480269) (lf 3342691) (lf 122056126677134)) (node (lf 483373) (lf 14564384981) (lf 483373) (lf 483373))) (node (node (lf 10000375941) (lf 101717107859607) (lf 68726792429613) (lf 10000375941)) (node (lf 12147925139) (lf 5704818693) (lf 8188051518) (lf 12147925139)) (node (lf 99517413531813) (lf 14966972615) (lf 125355600674856) (lf 99517413531813)) (node (lf 15906349229) (lf 68725718556749) (lf 15906349229) (lf 15906349229))) (node (node (lf 13355835527) (lf 4228358203) (lf 1007715) (lf 13355835527)) (node (lf 12282159251) (lf 56630687948871) (lf 3309861) (lf 12282159251)) (node (lf 56627600613383) (lf 14430150867) (lf 136351656640566) (lf 56627600613383)) (node (lf 16040452263) (lf 17248805073) (lf 16040452263) (lf 16040452263))) (node (node (lf 1679501) (lf 68723570860085) (lf 141303956054201) (lf 1679501)) (node (lf 14698111123) (lf 181425459019852) (lf 3195211) (lf 14698111123)) (node (lf 1384489) (lf 117112082825364) (lf 2064508) (lf 1384489)) (node (lf 11289668611578937106450) (lf 55531914428452) (lf 11289668611578937106450) (lf 11289668611578937106450)))) (node (node (node (lf 1204359) (lf 828761849185206420) (lf 1044962122311188646) (lf 1204359)) (node (lf 14161207443) (lf 4228309039) (lf 68726725247036) (lf 14161207443)) (node (lf 999903581216882830) (lf 6376005711) (lf 3309933) (lf 999903581216882830)) (node (lf 1532079) (lf 136354006221012) (lf 1532079) (lf 1532079))) (node (node (lf 13221666949) (lf 855785096552530086) (lf 139104127590573) (lf 13221666949)) (node (lf 14295408773) (lf 11953940565911115702276) (lf 3162371) (lf 14295408773)) (node (lf 125906229469349) (lf 16040714383) (lf 138549740404776) (lf 125906229469349)) (node (lf 3288719399) (lf 1826911) (lf 3288719399) (lf 3288719399))) (node (node (lf 7305658333200028598407) (lf 12819341499) (lf 811059) (lf 7305658333200028598407)) (node (lf 14429642887) (lf 118211393151111) (lf 3309863) (lf 14429642887)) (node (lf 10847144907794660253702) (lf 14430134419) (lf 1736788) (lf 10847144907794660253702)) (node (lf 1450033) (lf 17181688016) (lf 1450033) (lf 1450033))) (node (node (lf 13892706439) (lf 68723570810925) (lf 140754200232120) (lf 13892706439)) (node (lf 12684796045) (lf 14631420108) (lf 3342667) (lf 12684796045)) (node (lf 22542538801160) (lf 52232641372183) (lf 22542538801160) (lf 22542538801160)) (node (lf 12550856883) (lf 130307497435301) (lf 12550856883) (lf 12550856883)))) (node (node (node (lf 4630585349) (lf 30239992635415) (lf 128108608659625) (lf 4630585349)) (node (lf 1220629) (lf 516157) (lf 1153060609606910140) (lf 1220629)) (node (lf 29139809902597) (lf 5302181903) (lf 3342703) (lf 29139809902597)) (node (lf 7315267629) (lf 6376087635) (lf 7315267629) (lf 7315267629))) (node (node (lf 2617319431) (lf 855784546461073558) (lf 138554371571884) (lf 2617319431)) (node (lf 1237015) (lf 125908377182341) (lf 3252619) (lf 1237015)) (node (lf 125906229436549) (lf 1712335) (lf 126455917625396) (lf 125906229436549)) (node (lf 7449468967) (lf 14967070935) (lf 7449468967) (lf 7449468967))) (node (node (lf 2751537157) (lf 12819325083) (lf 2056403) (lf 2751537157)) (node (lf 1543675913) (lf 117661570228358) (lf 3244331) (lf 1543675913)) (node (lf 100616656707719) (lf 51132995510293) (lf 136353804124246) (lf 100616656707719)) (node (lf 11879686313) (lf 15504023779) (lf 11879686313) (lf 11879686313))) (node (node (lf 14026907785) (lf 12685058221) (lf 8389615707) (lf 14026907785)) (node (lf 12617728140) (lf 7315529805) (lf 3293533) (lf 12617728140)) (node (lf 97318121824393) (lf 51682885550102) (lf 97318121824393) (lf 97318121824393)) (node (lf 33538661834789) (lf 1062975421309026468) (lf 33538661834789) (lf 33538661834789)))) (node (node (node (lf 9463472261) (lf 34088551759894) (lf 136355080093864) (lf 9463472261)) (node (lf 3556941829) (lf 1613893) (lf 8255168575) (lf 3556941829)) (node (lf 55528894341157) (lf 14027448519) (lf 98967321215016) (lf 55528894341157)) (node (lf 15906250925) (lf 14698569883) (lf 15906250925) (lf 15906250925))) (node (node (lf 10134560903) (lf 136901614280873) (lf 1648378493358686254) (lf 10134560903)) (node (lf 5838659591) (lf 5839118407) (lf 3293467) (lf 5838659591)) (node (lf 30239724216359) (lf 6107603027) (lf 116560447045686) (lf 30239724216359)) (node (lf 11879702671) (lf 1827023) (lf 11879702671) (lf 11879702671))) (node (node (lf 11342520453) (lf 9224227824150620029082) (lf 1728691) (lf 11342520453)) (node (lf 155037179789339) (lf 4698177544) (lf 3350935) (lf 155037179789339)) (node (lf 127005338427527) (lf 50583239688212) (lf 138553766936676) (lf 127005338427527)) (node (lf 3959857203) (lf 55531981545509) (lf 3959857203) (lf 3959857203))) (node (node (lf 114361021612168) (lf 1135011022429913260) (lf 16980599003) (lf 114361021612168)) (node (lf 12819062927) (lf 14027432133) (lf 3293535) (lf 12819062927)) (node (lf 8560081976655523119240) (lf 999917878962176150) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 29140413874196) (lf 60480052543558) (lf 29140413874196) (lf 29140413874196))))) (node (node (node (node (lf 141838207991812) (lf 101716973625493) (lf 128108608413863) (lf 141838207991812)) (node (lf 10403094675) (lf 516151) (lf 68727664902236) (lf 10403094675)) (node (lf 122058542629014) (lf 1062963875027648652) (lf 3178861) (lf 122058542629014)) (node (lf 163831125229612) (lf 136903762043093) (lf 163831125229612) (lf 163831125229612))) (node (node (lf 11074117765) (lf 105015642841255) (lf 1639370194458083372) (lf 11074117765)) (node (lf 14295408787) (lf 6778560517) (lf 7382745150) (lf 14295408787)) (node (lf 95119098552453) (lf 16040714439) (lf 126455112319016) (lf 95119098552453)) (node (lf 15906218125) (lf 1567303803656110156) (lf 15906218125) (lf 15906218125))) (node (node (lf 11208417415) (lf 4094124083) (lf 1007699) (lf 11208417415)) (node (lf 14429642899) (lf 56630687883271) (lf 3326245) (lf 14429642899)) (node (lf 56628540203047) (lf 14698586323) (lf 138550679928886) (lf 56628540203047)) (node (lf 16040583343) (lf 17248755921) (lf 16040583343) (lf 16040583343))) (node (node (lf 11610988677) (lf 4094074925) (lf 136904835801273) (lf 11610988677)) (node (lf 10403094669) (lf 1695949) (lf 3244363) (lf 10403094669)) (node (lf 26940786663461) (lf 118761551593620) (lf 138555109113976) (lf 26940786663461)) (node (lf 12282405043) (lf 59380406452260) (lf 12282405043) (lf 12282405043)))) (node (node (node (lf 9798992004) (lf 846776247694688404) (lf 1071984270166769830) (lf 9798992004)) (node (lf 12013756563) (lf 12819325111) (lf 139105067180221) (lf 12013756563)) (node (lf 1351717) (lf 7449747535) (lf 3342701) (lf 1351717)) (node (lf 12483674284) (lf 1794139) (lf 12483674284) (lf 12483674284))) (node (node (lf 13221798021) (lf 855785096552530070) (lf 130307497500845) (lf 13221798021)) (node (lf 14295670933) (lf 125908377247941) (lf 3187075) (lf 14295670933)) (node (lf 125905424130181) (lf 8781650092566125265038) (lf 100067638165556) (lf 125905424130181)) (node (lf 4228259887) (lf 6376087639) (lf 4228259887) (lf 4228259887))) (node (node (lf 1122313) (lf 12685107379) (lf 679987) (lf 1122313)) (node (lf 14429905047) (lf 127007486173319) (lf 3326247) (lf 14429905047)) (node (lf 10847144912193109417990) (lf 14698569875) (lf 136353669906516) (lf 10847144912193109417990)) (node (lf 3288719401) (lf 17181638864) (lf 3288719401) (lf 3288719401))) (node (node (lf 1433743) (lf 12685107381) (lf 136904768684216) (lf 1433743)) (node (lf 103364428988556) (lf 1679437) (lf 3178833) (lf 103364428988556)) (node (lf 26391030841352) (lf 51682885648454) (lf 26391030841352) (lf 26391030841352)) (node (lf 12282388627) (lf 1062977070778040516) (lf 12282388627) (lf 12282388627)))) (node (node (node (lf 2483200005) (lf 34088551858214) (lf 136904835915945) (lf 2483200005)) (node (lf 3556941843) (lf 516145) (lf 140754468946108) (lf 3556941843)) (node (lf 55528894308389) (lf 7449862223) (lf 3252619) (lf 55528894308389)) (node (lf 7315234853) (lf 8255168603) (lf 7315234853) (lf 7315234853))) (node (node (lf 2617434119) (lf 101717107974313) (lf 1957999) (lf 2617434119)) (node (lf 3691175955) (lf 116561924366468) (lf 3293443) (lf 3691175955)) (node (lf 810742502202318980) (lf 1712333) (lf 1474612) (lf 810742502202318980)) (node (lf 7449600047) (lf 1827035) (lf 7449600047) (lf 7449600047))) (node (node (lf 73733) (lf 16845889723) (lf 2056371) (lf 73733)) (node (lf 172041) (lf 126457663250566) (lf 3309867) (lf 172041)) (node (lf 127005875314855) (lf 50583239802948) (lf 126459138850916) (lf 127005875314855)) (node (lf 97318457409704) (lf 15436906723) (lf 97318457409704) (lf 97318457409704))) (node (node (lf 96766553849992) (lf 139100905971885) (lf 8389615675) (lf 96766553849992)) (node (lf 12617678988) (lf 6241755205) (lf 3342685) (lf 12617678988)) (node (lf 128105521225897) (lf 119311441649815) (lf 128105521225897) (lf 128105521225897)) (node (lf 29140480991253) (lf 1062977070777794724) (lf 29140480991253) (lf 29140480991253)))) (node (node (node (lf 10000343173) (lf 101717107957927) (lf 136355080077480) (lf 10000343173)) (node (lf 5704425477) (lf 5704884293) (lf 7449862207) (lf 5704425477)) (node (lf 55528894275589) (lf 14966989007) (lf 100066832859176) (lf 55528894275589)) (node (lf 12684992677) (lf 16846119067) (lf 12684992677) (lf 12684992677))) (node (node (lf 11208302727) (lf 101717040857256) (lf 131407143362735) (lf 11208302727)) (node (lf 5838921751) (lf 6912860231) (lf 3326235) (lf 5838921751)) (node (lf 56628003282983) (lf 5704933395) (lf 125356540198966) (lf 56628003282983)) (node (lf 16040468655) (lf 14967070935) (lf 16040468655) (lf 16040468655))) (node (node (lf 92368171745412) (lf 1548349) (lf 137454121795762) (lf 92368171745412)) (node (lf 1269907) (lf 5369282568) (lf 3178821) (lf 1269907)) (node (lf 127005875298439) (lf 118761551708356) (lf 1884262) (lf 127005875298439)) (node (lf 3557187603) (lf 59930162274341) (lf 3557187603) (lf 3557187603))) (node (node (lf 114361021595784) (lf 1564735) (lf 16980598971) (lf 114361021595784)) (node (lf 14966546575) (lf 15906513101) (lf 3318163) (lf 14966546575)) (node (lf 8560118005452542083208) (lf 972895731106496662) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 32988905898004) (lf 60480052543526) (lf 32988905898004) (lf 32988905898004))))) (node (node (node (node (lf 1106053) (lf 846777897163571364) (lf 1071984270166999238) (lf 1106053)) (node (lf 14161191059) (lf 516143) (lf 68727664902204) (lf 14161191059)) (node (lf 122058542629006) (lf 1695823) (lf 3244397) (lf 122058542629006)) (node (lf 1433773) (lf 16711885015) (lf 1433773) (lf 1433773))) (node (node (lf 13221601413) (lf 100617327796375) (lf 1639378441399271468) (lf 13221601413)) (node (lf 117110136283283) (lf 55531042086981) (lf 17249050873) (lf 117110136283283)) (node (lf 125905692598437) (lf 13893165199) (lf 1376296) (lf 125905692598437)) (node (lf 8707709976289488437388) (lf 1567320846287716428) (lf 8707709976289488437388) (lf 8707709976289488437388))) (node (node (lf 13355901063) (lf 4228341811) (lf 1007667) (lf 13355901063)) (node (lf 118209782145171) (lf 12027736550504854511622) (lf 3211559) (lf 118209782145171)) (node (lf 56628540137479) (lf 14295916691) (lf 117661971955796) (lf 56628540137479)) (node (lf 16040452239) (lf 14899937488) (lf 16040452239) (lf 16040452239))) (node (node (lf 13758734477) (lf 8389107765) (lf 140754200363224) (lf 13758734477)) (node (lf 12684845205) (lf 1794253) (lf 3260747) (lf 12684845205)) (node (lf 22542605918217) (lf 1761367) (lf 22542605918217) (lf 22542605918217)) (node (lf 12550840499) (lf 130307766132933) (lf 12550840499) (lf 12550840499)))) (node (node (node (lf 1089541) (lf 846777897163456660) (lf 1071983720075411622) (lf 1089541)) (node (lf 14161240211) (lf 12819292335) (lf 141304224653501) (lf 14161240211)) (node (lf 29140078370853) (lf 6375989319) (lf 3211631) (lf 29140078370853)) (node (lf 1417261) (lf 6376104027) (lf 1417261) (lf 1417261))) (node (node (lf 1105927) (lf 828762948696850582) (lf 139104127393965) (lf 1105927)) (node (lf 117110136283269) (lf 117111747289221) (lf 3195139) (lf 117110136283269)) (node (lf 99517413499013) (lf 1712209) (lf 116560312827956) (lf 99517413499013)) (node (lf 7449485359) (lf 6376054863) (lf 7449485359) (lf 7449485359))) (node (node (lf 2751537159) (lf 12685107355) (lf 67076786634802) (lf 2751537159)) (node (lf 118209782145159) (lf 127008023044231) (lf 3162411) (lf 118209782145159)) (node (lf 100617059377319) (lf 981902380739747986) (lf 125358687682646) (lf 100617059377319)) (node (lf 3288703017) (lf 6913040483) (lf 3288703017) (lf 3288703017))) (node (node (lf 1695887) (lf 139100906021045) (lf 2056315) (lf 1695887)) (node (lf 10335977612) (lf 5436448837) (lf 3178845) (lf 10335977612)) (node (lf 26391030824968) (lf 51682885648406) (lf 26391030824968) (lf 26391030824968)) (node (lf 837769598330101906) (lf 1062977070778040484) (lf 837769598330101906) (lf 837769598330101906)))) (node (node (node (lf 4630683653) (lf 34088551858198) (lf 136904835899561) (lf 4630683653)) (node (lf 5704425491) (lf 499761) (lf 139105000063164) (lf 5704425491)) (node (lf 55528088969221) (lf 7449731087) (lf 3187075) (lf 55528088969221)) (node (lf 11879686309) (lf 14967070931) (lf 11879686309) (lf 11879686309))) (node (node (lf 4764917767) (lf 136901614297269) (lf 7449927759) (lf 4764917767)) (node (lf 5838659603) (lf 125358017388676) (lf 3326211) (lf 5838659603)) (node (lf 1026915284316102788) (lf 1728595) (lf 136351522422836) (lf 1026915284316102788)) (node (lf 11879702695) (lf 14967038159) (lf 11879702695) (lf 11879702695))) (node (node (lf 335881) (lf 12550824091) (lf 1859795) (lf 335881)) (node (lf 1476558856) (lf 4765294601) (lf 3326251) (lf 1476558856)) (node (lf 127004935774343) (lf 50583239802900) (lf 1867876) (lf 127004935774343)) (node (lf 1466419) (lf 1876069) (lf 1466419) (lf 1466419))) (node (node (lf 114358739894408) (lf 16980091061) (lf 1007707) (lf 114358739894408)) (node (lf 10403111055) (lf 7315497029) (lf 3211615) (lf 10403111055)) (node (lf 128105521160329) (lf 118211661586583) (lf 128105521160329) (lf 128105521160329)) (node (lf 32988906012708) (lf 1892455) (lf 32988906012708) (lf 32988906012708)))) (node (node (node (lf 11074084997) (lf 105015777091751) (lf 1941613) (lf 11074084997)) (node (lf 5704687637) (lf 5167947781) (lf 8188182622) (lf 5704687637)) (node (lf 10773348923201055662084) (lf 16040730831) (lf 116559507521576) (lf 10773348923201055662084)) (node (lf 11611185293) (lf 1126021967331868826) (lf 11611185293) (lf 11611185293))) (node (node (lf 13355786375) (lf 136351858475176) (lf 16040902830) (lf 13355786375)) (node (lf 47832446984211) (lf 6912925767) (lf 3178789) (lf 47832446984211)) (node (lf 30239321546759) (lf 6107619411) (lf 126456051843126) (lf 30239321546759)) (node (lf 12819226791) (lf 14967038159) (lf 12819226791) (lf 12819226791))) (node (node (lf 1155205) (lf 4094124085) (lf 2039929) (lf 1155205)) (node (lf 1532059) (lf 5369266184) (lf 3260743) (lf 1532059)) (node (lf 819750800968704134) (lf 118761551708308) (lf 138553901154406) (lf 819750800968704134)) (node (lf 3959873587) (lf 59380406698052) (lf 3959873587) (lf 3959873587))) (node (node (lf 1812127763) (lf 4228341815) (lf 16846119099) (lf 1812127763)) (node (lf 14966513807) (lf 15906480325) (lf 3342687) (lf 14966513807)) (node (lf 8560118009301034107016) (lf 999917878962077846) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 101716973740197) (lf 56631426072614) (lf 101716973740197) (lf 101716973740197))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x83a2b3c2bf06d9 0x4be054812f04e6 0x83a2b4c1e50459 0x128a094c0a90252) (w 0xce41b7456b88e2 0x15be22284a28adb 0xeec08480470659 0x7e22b8c1b9037a)) (q (w 0x15d60ec8573813e 0x85a2bbc4590811 0xed41754579888e 0x11341b7457b8776) (w 0x1244229835e8afb 0x16060ec82168aff 0xfea2c1c33906ad 0x14642714585879e))) (q (q (w 0x13c428885088b0f 0x1626222849e8a13 0xa14251458b86da 0x163e0ec81fa8b1b) (w 0xb8c26a84fd09d1 0x7a41044591830a 0xc4c18b858a8b27 0x61425c84d68627)) (q (w 0x135e1a1835e862f 0x12522c5c44b07c5 0x374006459584ee 0x166613b82088b2f) (w 0x11a22cdc14f0461 0x107c24c459d8476 0x168619c83588b3f 0x6122d1c44d06b1)))) (q (q (q (w 0x38c1cf44d589aa 0x15bc1b740e3869a 0x16660f285988b4b 0x10ca2d3c2850429) (w 0x161c28745a985fe 0x16b621d85ab85c6 0x134c2d7c5150961 0x68421945b1800a)) (q (w 0x5fa2d9c3ed07e2 0x16d6219819b0342 0x16de13782750319 0xb8c00285af09c9) (w 0x16e60ec81f68b5f 0xe7a2ddc1e50415 0x10a41f745bd81c2 0x170622582148b7f))) (q (q (w 0x6322e1c1d90429 0xa422e2c27104f2 0x94e084810304a6 0x24225bc4b9096d) (w 0x66c2d444b983d2 0x4ac1f7817f07e2 0x11241ef417f8476 0x6740c645c786aa)) (q (w 0x15a41058209051a 0x7ac22e45c983ca 0x164e05185928b97 0x12122e6c1eb0319) (w 0x11ec22e45cf88e2 0x174e13385748ba3 0xb722eac3bd06f5 0xa841aa45d780ae))))) (q (q (q (q (w 0x176e20f84848bb3 0x12c625984b10009 0x412259c2670911 0x15c16d45dd81be) (w 0x178615085308bbf 0x8b22f1c2f70909 0x14b22f2c1590b9a 0x24c1ad45e7813e)) (q (w 0x17ae0f282068bd3 0x163a2f6c1510319 0x16c40c245ef813e 0x17c609885ea8b63) (w 0x27c2f9c44703f1 0x612259c4b304ce 0x139417144d389a6 0x9cc136818c89cb))) (q (q (w 0xd5422284888beb 0x17e622a820c8bef 0x8222fdc5a303f5 0x67410445fd8052) (w 0x180604f81fa8bff 0x1632046c08d03dd 0x17aa301c5a7088e 0x37c12d4605846e)) (q (w 0x182621583ee8c0f 0x169c305c4470945 0x12b425580048c1b 0x12b605e83708957) (w 0xbaa307c0b306e5 0x76410c461181c2 0x185615983f08c27 0x5aa30bc267090d)))) (q (q (q (w 0x3740784619822a 0x187603080788c37 0x187e0fc84470911 0x3d4078805f0b2d) (w 0x188e15983648c43 0x117230cc0570c31 0x242312c34703da 0x7b4313c0a501ba)) (q (w 0x2140814629868e 0x18ae1a1837a810b 0x96612c825708b9 0x13de171858709ed) (w 0x1632127c24f04f5 0xce4256427b88e2 0xc8c18d83ca8b0f 0x11a2316c04905a6))) (q (q (w 0xc9c308462f846e 0x4162bd8109020a 0x5b2318c3b9078d 0xbfc1f7463380ae) (w 0x18de14d83648c6b 0xfea31cc05701ad 0x11aa31dc3710892 0x1b403d463d8712)) (q (w 0x19061e9840a8c7f 0xedc1bc46438822 0x7942fe86048c8b 0xd241d983788bfb) (w 0x31c1a5837c8c0b 0x19261e783fc8c8f 0x1642325c3250881 0x1022326c4370872)))))) (q (q (q (q (q (w 0x107c249464f87a6 0x1946238849e8927 0x178619c85e106b1 0x11b2329c3b30791) (w 0x1b40e446558822 0x115424983e48393 0xf961078209021a 0x1222249c1590455)) (q (w 0xafc1b9465788e2 0x196e15c83fe8cb3 0x83a315c3830c55 0x3c200fc01d003e) (w 0x1140af465d81be 0xdc2114c1bf0452 0xfc205465f857e 0x198e22c82068cc3))) (q (q (w 0x12332c4590415 0x66c1f944b7896e 0x19a60ae822e8ccf 0x82a335c06d0211) (w 0x70c115466d8266 0x15a40df822e8cdf 0x11f40c6867183ca 0x17fe2ff820a8ce7)) (q (w 0xa3c11881c10211 0x19d61e783fe8383 0x12822e4c6710b91 0xa842ad467188e2) (w 0x940cf81368cef 0x23612b808c8cf3 0x18f212bc2370bf9 0xebc18945fd894e)))) (q (q (q (w 0x6ee0dd85708627 0x1225ac4b50009 0x133c0c24005895e 0x6162688184895f) (w 0xb8a0f1c4d903c5 0x138c17144cf89c2 0x136627382e289a3 0xb8a270c4e905c5)) (q (w 0x140c1e842e389d6 0xf4628083d089c7 0x133a257c517095d 0x146400244cf8a2e) (w 0x61628c8184800b 0x1302268c51909a1 0x145426444c18a2a 0x137e28884de8993))) (q (q (w 0x12ea26cc51109b1 0x13f427944bb89fa 0x13a627e84fa89cf 0x138225ac4fd0969) (w 0x136c26244e189fa 0x12f626d84bc898b 0x8c2266c4db0999 0x105c0bf44db8bca)) (q (w 0x4542c581f682ff 0x7740ed85b089d7 0x7f40fc811309e7 0x13f60aa840a89f7) (w 0x140621881a30929 0xd7c1b282ff08a6 0x7640fc45038afe 0x145616084b08a23))))) (q (q (q (q (w 0x145e1b783730682 0xd8a280c5010921 0x10d425045198536 0x17960d2807c8ae3) (w 0x81a31ec1d7042d 0x19e407a467b8052 0x83c08683e28cfb 0xd6c1aa80930892)) (q (w 0x168e2d181f88cff 0x1a0609e81430b61 0x82401481a1026d 0x126424a8455040e) (w 0x1a1605a84b08d07 0x362343c0a30019 0x115424b407f80fe 0x1a2e229837c8d13))) (q (q (w 0x16f2346c1410c91 0xef623d83bd0692 0x7a41a580c50121 0x832347c0a301ba) (w 0x78410b463d8c7a 0x85a348c0b503c3 0x11f424a4693889a 0x1a5e0cb81368d2b)) (q (w 0x85234cc0af06bd 0xa8416f469b888e 0x4fc10c469d80ae 0x1a403080748d3f) (w 0x1a1605c86848d43 0xd8c1808027056d 0x1222351c0ad01ea 0x32c00646a588ea)))) (q (q (q (w 0x6bc25046a7818a 0x79411f46a9835a 0xb72355c20f041a 0x1a6c35446ad8572) (w 0x13b234dc1ad0356 0x64c21344ed899e 0x72614781c88d5f 0x171a358c44b07fd)) (q (w 0x1a92359c421054e 0xdc1ff46b584c2 0x1ae61e783e08d6f 0x1aee187831507f5) (w 0xf7a35bc0350d6d 0x25c1d446bd879e 0x139426c84b109e2 0x83422a84948753))) (q (q (w 0xa0423c84a28d7f 0x1b0e17c83de8d83 0x32362c3cf0d6d 0x56411946c7805a) (w 0x1b2e00a816a8d93 0x1aaa366c15d0465 0x9f425146cf8cfa 0x1b4e06682328da3)) (q (w 0x171a36ac3ab06fd 0x1b522e3c2ef05e6 0x11e425046d58572 0x138428584248daf) (w 0x1b66289843a8a17 0x1b6e0e681cf09a9 0xd5236ec0cb06fd 0x11f424b46df8676))))))) (q (q (q (q (q (q (w 0x1b8e15282da8dc3 0x127a372c14102d5 0x29c1af46e7886a 0xd0c1c2835e8dd3) (w 0x83433c80ec8dd7 0x1bbe053800c8ddb 0x102c20381c302bd 0x19ee33d82088de3)) (q (w 0x32379c0a90419 0x1b403c46f58696 0x124e14784928def 0xada37cc31f0881) (w 0x14416346fb85fe 0x852163c2df05b2 0x86237ec283028a 0x134c25a8685028e))) (q (q (w 0xc241fd46ff89aa 0x6c03c4701861a 0x53c115401b80f6 0x1c1615082da8e07) (w 0x1982383c41f07e9 0x107c1ef4661807a 0x82c2ff81368e13 0x1c2e2158496826f)) (q (w 0xfb2386c34506c5 0x19ba387c41107a6 0x324006466f838a 0xdf2389c0c30e23) (w 0x57432147158686 0x1c6620884688e2f 0x1c6e05b80bb096d 0x145e27282e30a2e)))) (q (q (q (w 0xf8a189c3130631 0xe0c26b43198542 0x17c613985f08e3b 0x8ba38fc0a90cd9) (w 0x3e407747218192 0xe3c1c9835681f3 0x10d413e86708e47 0x1c9e04f83588e4b)) (q (w 0xd7a394c3d308b9 0x1b1a395c35d0056 0xd8c107820903d2 0x1cbe0e381088e5b) (w 0xd0c159838306c1 0x1cc6253859486c3 0xf1a399c38506f5 0xa142504735865e))) (q (q (w 0x1ce620884668e6f 0xde61bc804706f5 0x9ea39dc343070a 0xca4220473d8756) (w 0x1cfe205840702b6 0xdfa3a0c0cb0701 0x102c02283870e7e 0xa1410b4743859e)) (q (w 0x119a3a3c1d90e8b 0x15fe2bf836507ce 0x1ea3a4c2cb0701 0xd1c1af41bb8376) (w 0x1d360d284328e97 0xf1a3a7c3d307e1 0x114c248473d8e7a 0x1d4617d82fd06ba))))) (q (q (q (q (w 0x10ca3a9c0bd0e8d 0x105423647558346 0x1d6613381f68eaf 0x5f22eac3490ba9) (w 0x554117417d82aa 0x8d409585ba8eb7 0xdec16786f48b77 0x18c07746f586fe)) (q (w 0x1d7e0de84408ebb 0xb8a3b0c33906e1 0x119a3b1c2f9071e 0xb409a47658712) (w 0xffc0d981488ecf 0xf4c27e476987f6 0x6342e286e08ed7 0xd1c05384b88dc3))) (q (q (w 0x21604180848edb 0xa342db870b0319 0x7e23b8c28f0edf 0x9ac24444f389e6) (w 0x4940e9817a8ee7 0x10b41f9477580b6 0x1dae209876a8eef 0x9ac0fb81950915)) (q (w 0x1de619c865e8917 0xdba327c1590c9d 0x116c10545898b12 0x1df609886088ef7) (w 0xb623bfc163047d 0xbfc15a42f785ee 0x121a3c1c0210f03 0xc941694785884a)))) (q (q (q (w 0x13f43c4c4090f0f 0x1e3611c846c8f17 0x1e3e18181a50861 0xd8a3b2c4a70ec9) (w 0x24c31b479188a6 0x18fe0e8863e8f27 0x113a3cac31d0799 0x7ac303479788ee)) (q (w 0x1d36181874c8f33 0x1aca399c3430e65 0xd1c37446b38746 0x171e17885c68dd3) (w 0x12643c7c78f01e9 0x1e7608e81fa8f37 0x16523cfc23908d1 0xf5422e459588f6))) (q (q (w 0x1e8617f849887ab 0xdc23d1c0bd0c71 0x1e9615f8341016e 0xff23d3c38b0791) (w 0x6b60d781ad0b82 0xf3c2e0c2bf07f5 0xb6419b85188f53 0x2bc37747ab86da)) (q (w 0xe8c2f183548ddf 0x1ebe18582dc8f5b 0xf223d8c1910241 0xe0c1ae47958f2a) (w 0xee406286f48f67 0xeb424f47b58012 0x15e425047b788ee 0x15ce0ed85728af3)))))) (q (q (q (q (q (w 0xcd43dcc33305d5 0x140421584908f77 0x1efe20b878c8f7b 0x52a3e0c4370ab9) (w 0x5223e1c4b50996 0x8ba3e2c4b50996 0x104c20447c78aee 0x130a3e4c3d302aa)) (q (w 0x5223e5c11f096a 0x7ea3e6c4d30992 0x115424847cf822a 0x6940d180f48fa3) (w 0x133c27783a48fa7 0x1bd416a837e8fab 0x7e400a87ca8faf 0xaec1b6401583ee))) (q (q (w 0x8d42f547cb875e 0x1f6e0d7843a8fb3 0x8c4116814f0b99 0xa742d745cd8472) (w 0x1f7e05e82168fbb 0xfc16947e183b2 0x102402484068fc7 0x1d0616787408fcb)) (q (w 0x183a3f3c14102d9 0x183e20782330572 0x1d9e1f7876707d9 0x1fa6023804304a5) (w 0x12b23f5c0410211 0x1fb605e86938d26 0x1eca3f7c38705a5 0xd0c39547b38686)))) (q (q (q (w 0x1fce1b5821a8fe3 0x1a023fac56f0acd 0x169a340c1db03ba 0x12123fbc1410d62) (w 0x8523fcc4730742 0x1762358c1410d62 0x15c0b747fb8672 0x1fdc3f9860c8ffb)) (q (w 0x5823f9c141050a 0x121a01ec03d02e6 0xa842d0417388e2 0x132a3ffc09f0fef) (w 0x168a265c769096a 0x10c16a4801813e 0x201615083589007 0x168a403c1db03ed))) (q (q (w 0xf1a404c09f0542 0x1b7a405c3b90706 0xdb236fc2a10742 0x203615f833f075a) (w 0xcc2407c4af0a09 0x30c313433189da 0xf8a276c34703da 0x19d208bc1170552)) (q (w 0x1b5a1f1c143058a 0x15c16f46278502 0x134c09f84b09023 0x11cc1c784849027) (w 0x11d41318486902b 0x206602382d2902f 0xe9a40dc0fb00e9 0x1e9a26cc4d909e2))))) (q (q (q (q (w 0x61426344f18952 0x334315481d8296 0xa1c14084d4903f 0x208e19c87ac9043) (w 0x13ee0fe810f09f5 0x188a412c31105c5 0x110c1fe46238156 0xa640b285c2904f)) (q (w 0x6c40da83fc9053 0x13c05d80d687fb 0x20b601c816c9057 0xdc2343c0a90d0d) (w 0xdc2417c56d061e 0x20c638d84b7058a 0xb140b680310ec1 0x91414c40318286))) (q (q (w 0xf7a0a1c1e3048e 0x139415383550ec6 0x15b41b8830f072a 0x50c227833901a2) (w 0xce441884b50962 0xf3c0188097013a 0xa9c36183548063 0xb8c1d686c08287)) (q (w 0x594324843709aa 0x12d428686af0d72 0xf8c0e681cf1062 0x1394068882e82cb) (w 0x12c426a86b50742 0x25c04e8339096a 0x91e1888650848b 0x73c0e6824502c9)))) (q (q (q (w 0xf3c1f181430062 0x25c04e81f10672 0x13c41640318fee 0x59638d84b706e2) (w 0x20841d787db0dad 0x50c22184a0848b 0xa9e28982e30fb6 0x143c225814309a1)) (q (w 0x1b5c23c843b0492 0xa9c25e831701b2 0xe84239848881b3 0xa9e068856c8287) (w 0xb042e3838f0751 0x27419c869d0bb2 0x3441b883a9861e 0x1fdc15383e38672))) (q (q (w 0x1abe36f82e288e7 0x25c04e833902ca 0x50c06c46c38d66 0x73c0e68295052e) (w 0x3441b8830f0d86 0xa9c04b833908e6 0x1b3a018c7f70062 0xaec35740d984ee)) (q (w 0x1aba0e6c33906da 0x1acc0e6836b0f5e 0x34c38d80d90a56 0x27404983d708be) (w 0x3620e6c0310fee 0x12dc35740d988be 0x11ce2118486854f 0x14ac35982c1054d)))))))) (q (q (q (q (q (q (q (w 0x15b41b8830f01b2 0x24c1eb8339039a 0xc43fb8097013a 0xea42e382a68063) (w 0x25c04e830f0d3a 0x86c14a816c839b 0x1fdc0e6813f009e 0x2f42b68339095a)) (q (w 0x1acc06c852a839b 0x12dc2ec838f05c6 0xce4256830f07ae 0x27404980bd0ada) (w 0xc40e687f7012e 0xce401884ad0582 0x5bc0d5814c8063 0x13c06b40d982d6))) (q (q (w 0x5aa14ac71b096e 0x2ec02783710072 0xa9e27783a6809f 0x113c090818303c5) (w 0x131c261839101b2 0x138c02b82bb0a2e 0x2f438d8005096a 0xbd41b680bb016e)) (q (w 0x14ae15f82a30753 0x164428284750f09 0xd62357c3a1099e 0xdb40f883570a56) (w 0x532295c56d0672 0x1ec4090816d0302 0x130c15f812181b2 0x34c00284b5098e)))) (q (q (q (w 0xc40f8852b013a 0x15b405d80b7017a 0xea20a6c33906da 0xb8a0c0c36d057e) (w 0xdac38d85d70616 0x133c35782a68753 0xa9e14b81cf075e 0x640b7816b0356)) (q (w 0x1c8c17a83a90026 0xce41ab803106b2 0x3441d4c639029a 0x12dc3d8804e8a57) (w 0x2042262c4c502ca 0x131417186af85e2 0x7c4018809d012e 0xce42958371061e))) (q (q (w 0xea41a9814d071e 0x131c26181208d87 0xafc1608005096a 0xa74171412180ae) (w 0x25c09083708987 0x130a090c339013a 0xce41b8830f075a 0x14ac262814d0987)) (q (w 0xc41d4809d012e 0xce4361835503e2 0x5ac3d8816c8063 0xdc416b80d6829b) (w 0x86a1d4c33906b2 0x149a295c57907f2 0x6c414c40318062 0x7cc26a86db0c66))))) (q (q (q (q (w 0xe9c1c8844f03b6 0x12d41e8829509ea 0x131c15f80d9021e 0x2ec05b82d7000a) (w 0x60405e82f506da 0xce42b6835906ae 0x6041d085168303 0xbd41b687f70576)) (q (w 0x60619c835706b2 0x5bc14b81fd0a69 0xd640c080130032 0xc42b680d10672) (w 0x175c1c587348027 0xea41d5836706d6 0x606009845f06a2 0x13c0f1c4b503c5))) (q (q (w 0x1ad41ec83dd089e 0xe3c1ca881506aa 0x91436d404f8672 0x20c40b2850f039e) (w 0x13c17184d109c2 0x1acc0688371061e 0x25c19c81cd07c6 0x1abc1aa404f813e)) (q (w 0x344027812082cb 0x5941714121813e 0xc3c05e83ad0986 0x13140908339095a) (w 0xce404b809f009e 0xa9a027c1810026 0xd5c17a80130e46 0x5ac0b781ab0552)))) (q (q (q (w 0xce404e83590032 0xb8a009c04f00a6 0x7f2027c71b0576 0x2092029c2650236) (w 0x208425184a50722 0x149413e84da8243 0x48415f84a3031e 0x1c6c02784b50722)) (q (w 0x2ec05b80b305ea 0x182a027c0bd0a3a 0x6430081fd0526 0xd5c1ac8241009e) (w 0xce41b6851b013e 0x4c22f80310ada 0x7f413383a6809f 0x133c38d84ef0032))) (q (q (w 0xbd41d483af05c6 0x1c8c19c835706b2 0x4c28d809f009e 0x9a423940318062) (w 0xa8c15d85ae809f 0x5960ae840a8243 0x60623786d10459 0x362008c0110d95)) (q (w 0x9940fe418f898e 0x5ba0e7c10f039b 0xc4426c416f8326 0x91625184a508ee) (w 0x128a14ac0690095 0x133a121c4790486 0xbd41d384ef0576 0xafc27083d0852f)))))) (q (q (q (q (q (w 0xe8427242a78576 0x98c40342a98746 0x106020816085af 0x48614e82c10241) (w 0x7821b5c42b0d11 0x10ac09a40bf817e 0xe4618582d883c3 0xe5623a81df089d)) (q (w 0x10c2009c1630025 0x3d424b83030fa6 0xf8e04f835687b3 0x1da21c8c30f0721) (w 0xf7408f44738d6e 0x130e11a803088eb 0xa62262c4130e9d 0x13460fb80150322))) (q (q (w 0x138612f826509a9 0x13be06082c106e1 0xf2a27ac65f0aa9 0x143e248850105fa) (w 0xbaa28bc09f0a61 0x4ac262451b80c6 0x17140e88074898b 0x17c07780f501ee)) (q (w 0x18406f818c8af3 0x16be2e280f501e2 0x18ce147828d0319 0x83c22a812b07b1) (w 0x15b2357c2770412 0x48c3ec46b7817a 0x1b2e3e984968d87 0x125a0cec19d0931)))) (q (q (q (w 0x7da367c42b04f2 0x1d6a08dc2650236 0x19740c646d783ca 0x8aa36dc5c50cbb) (w 0x133436c46df88b2 0xa8c3ee44cd8296 0xfe40d984cc8e6b 0xa14252860d0622)) (q (w 0xce41b680370026 0x27425b44cd8ada 0x16642af460d812e 0x35416f45998dae) (w 0xb8c3b0c2f10daf 0xb04090860d06aa 0xebc1d68339012e 0x1d8e19c83710752))) (q (q (w 0x3443b4c73506b1 0xce43b180b70176 0xb623b1c3af075a 0x12a41e5478585e2) (w 0xb8c04e871a8f5f 0xd5423888230742 0x1ec62b6833906b2 0x24c2cc86af0a89)) (q (w 0xeec28d459986b2 0x3d419780e1078e 0x34c13b82df01e2 0x2cc2cc84c30a8a) (w 0xd4422f83670716 0x1ec419c83590126 0x1f2c1b6856d057e 0x138c3cb44c38672))))) (q (q (q (q (w 0xa84090871b03c6 0xafc26180b70546 0xdb401b86c10062 0xc63b1856d0672) (w 0xc20f1c12b0e9d 0xc629a8763099a 0x130e3b5864b0f91 0x133601883390e4d)) (q (w 0xa62271c19503ed 0x63228dc4a10fb6 0xa622ccc6330bba 0x6423a45dd8d52) (w 0x99c24381fd032a 0x18cc2e286ca88eb 0x114422c8233051e 0x192c147872e8d53))) (q (q (w 0xaa2365c4fd0812 0xd5404c80a10962 0x130423a472786b2 0x1c9c23883530552) (w 0xdb401b86510622 0x2842d843118672 0xd5c3b982430132 0xdc0da83110cae)) (q (w 0x15ac2b6836d0ca2 0xc4009833908e2 0x1b643db40138ec6 0x91414b82870e36) (w 0x1f2c15f82a305ea 0x1d8c2b6833906da 0xf8a009c4cd0026 0x4e01880130672)))) (q (q (q (w 0x17fc2fa86330e05 0x32018c1e50412 0x1e2420540378186 0x192c2044099882a) (w 0x1054121c40b0143 0xa5e20b846c848b 0xa3c31985f50d85 0x340a987130462)) (q (w 0x14d401880a30152 0x13f40e2864a8063 0x116411884150aee 0x10542344311845e) (w 0x11d6093860887c7 0xc411c82350a6d 0x12a41e440318026 0x24c1ac44cd8906))) (q (q (w 0x9ec1d584cc8bff 0x150c1b383510716 0xbaa266c0310026 0x17fc35746c3866a) (w 0x4c2b283390542 0x75c3a245ff899a 0x16435046af840e 0x150c13b86ae8d43)) (q (w 0x4c2b285590256 0x1c0e215818c8d5f 0x1aba38dc1b90211 0x150c2ff84cd017a) (w 0xfba266c0310026 0x1abe1f885ff8f02 0xf3c2b18471089d 0xce410581d70aba))))))) (q (q (q (q (q (q (w 0x82c04987f68417 0x155415f84ac8417 0xc419c820b0a7a 0x5440e881788417) (w 0x9140ab800c82f3 0x83c33181290146 0x4a620a81790bea 0x82a0abc2850fbd)) (q (w 0x161a094c4cd0252 0x162c0ab4179857e 0x183417141578542 0xc40ab85408417) (w 0x1f0a094c129021a 0x8242fa81a909de 0xce410d821703ae 0x4842564157817a))) (q (q (w 0xa1432f81568243 0xce40498097013a 0xd620abc0bd02c6 0xeb434882458242) (w 0x55c19c828504f6 0xc4094853d0ab6 0x24c13b83e48253 0xa8419c84a706b2)) (q (w 0x13d20abc129099a 0xce405e84a707c6 0xc409481570a7a 0x1e0c1f74129899a) (w 0x105c1e981e302fe 0x68c2d441578256 0x199410783f107de 0x1e020bfc12b082e)))) (q (q (q (w 0x78e1f883ef0056 0xeb439a802f0019 0xd6438f80a3075e 0x157c142827b0d22) (w 0xf9604983390a7e 0xf9415f84ad0a81 0x5fc0f184590672 0xd440ab812b082e)) (q (w 0x4a420b859d094e 0x1a82094c4cd0062 0x4a429a415783a6 0x5fe0d984a08253) (w 0xd9c1a8848309e1 0x3c407087b887cb 0xbb41e385a10126 0xd441c582a109b2))) (q (q (w 0x159413b83ad075e 0xd9c2b683ab07ca 0xc42a180bd0ab2 0x1fec00981290476) (w 0x4c094823b0ab2 0x8ec1d583e4895b 0x4c11d85430d6e 0x5dc0ba807a87cb)) (q (w 0x24c13b863c899b 0x1682278c12b017a 0x13d61d784d905ea 0x2f4278856d071e) (w 0x160a2acc0130aca 0x4c2b2855909e2 0x150c25683e5050a 0x4c09480310476))))) (q (q (q (q (w 0xb8c15d82da8253 0x35419c84ef0c1a 0xf961a983a10746 0x178409480310a5a) (w 0x4a429887fb0252 0x13c623d82ea895b 0x129c1e583330a02 0xe4426c82ed0a72)) (q (w 0x4a429b83ab071e 0x14b435b83530026 0x178409484ad0062 0x4a429887fb0252) (w 0x1a4419c8244895b 0x16ca122c3a107ca 0xa1412243e5856a 0xe443b084d8848b))) (q (q (w 0xc42968245071e 0x2f42b683530252 0xd4e09480310a5a 0x13d214ec29d09b1) (w 0xd4c2b6838f048a 0x4a4018852d017a 0xd4e19c8354848b 0x5e429985db0e1d)) (q (w 0x12b423883530536 0xc429682450a6e 0x1b5a1a9c0130252 0x25c1e5832f0242) (w 0x15b41d583ad0672 0x129c018852d017a 0x4a429b83530a72 0x9142c140318026)))) (q (q (q (w 0xebc13d40318062 0x4a614385dc8243 0x185a122c0130ac1 0x35a1a9c2670be6) (w 0x12b605d839180a2 0x13d601882671011 0x1502296c09f0061 0x55418845318aea)) (q (w 0x14ce33b83588623 0xc427a809f0672 0xa6c38344f58aae 0x14de13388010c2e) (w 0x113a29cc1550131 0x3400784b703ba 0xa9c06180c905c6 0xf5c1b882bb0582))) (q (q (w 0xe8c19c80b308e2 0x3e01884b30742 0xfbc17f87d30865 0x4341e981e307e2) (w 0x179c32f81fd0a7e 0x105c0f8833906a2 0x3c3a380b304ce 0x14da007c0b30062)) (q (w 0x18cc2e642a788e2 0xc420b82a7024e 0xc41338530854f 0x13d400782a70967) (w 0x1642007c5630952 0xd62153c3a30742 0x203c21243db87b6 0x1e541da86c289eb)))))) (q (q (q (q (q (w 0x14c61c583cd0792 0x130c29bc28f0465 0xd44298455982aa 0x14e2298c00f06ce) (w 0x105c3cf45398192 0x99c4048556882f 0x3c29884170062 0x15963ff80308abf)) (q (w 0xf8a259c55f0965 0x105c299455f8472 0xa4c3f045338672 0x12cc29985450aea) (w 0x14c40078031013e 0x12ce21482ea801f 0xa741ab4531892e 0x7440c6429d86b2))) (q (q (w 0x151625a88208a67 0x160e05b83390ed1 0x16761d783ad0539 0x3c04f84830672) (w 0x17143cd45a18062 0x3c25382448b53 0xc4611c83108b9b 0x105c2af87ff0aa9)) (q (w 0x105e01885cd048a 0x7142edc0470209 0x190c20480990c96 0x1c3c1f8842902e2) (w 0xce41b383590536 0x14f41e983e3082a 0x159c20b853f0aca 0x91400783390b42)))) (q (q (q (w 0xc2007c52d0b9a 0x1bc2007c00f0ea6 0x70c32140998f0e 0x35a0b8c44105a6) (w 0x76410c85ef02ce 0x17e20b3c09f017a 0x181c0c643e38cf2 0xfb40f083f0882f)) (q (w 0x116022840a83c3 0x18cc1198159082d 0x14b606482d2882f 0x136a29fc7990319) (w 0x12d427045658c66 0x173623e87028b43 0x125c21586330a7d 0x177621484908a7f))) (q (q (w 0x178624884510ecd 0x14022f3c0070131 0x173424c45ef85fa 0x12422e6c5c5092a) (w 0x159c2aa45ef8bde 0x190c2ed81708be7 0x1f8c20545db887a 0x1194036807708b2)) (q (w 0x18cc0ac83cd0466 0xb9418182fd0aca 0x125428081a30b8a 0xccc1e544658922) (w 0x10bc24c45f98776 0x14da303c5c5031a 0x181e303853782b2 0x11ec23e85f905d6))))) (q (q (q (q (w 0x35a232c46508aa 0x59c29e84650166 0xce4402836700ae 0x5642ed864e82cf) (w 0x12543de85c50c66 0x5c2232c4110bba 0x193c119843d0192 0x5c62088159051e)) (q (w 0xb4c00382b503c1 0x1784321843d0852 0x17340c381590c9e 0x10441e98469047a) (w 0x59e1b3835102ce 0x1024203815d05a5 0x67430441e18882 0x16742f9419d8856))) (q (q (w 0xd4619c88050906 0xa8c25a84e109f5 0x197c16d80bb016e 0x173415f80570352) (w 0xd461a883390aba 0xebc1d680bb0b05 0xd42241c5670cbe 0x11920b3c09f02ce)) (q (w 0x11a411e817108aa 0x1fdc29184110b9a 0x14921a8c16706ce 0x59c19c83510906) (w 0x5c20b3c4a7013e 0x5c623285cd08aa 0x7da0b3c1670a69 0x1b243704351821e)))) (q (q (q (w 0x11540c044658c66 0x23c1cd834e8303 0x7ac2e5825b011f 0xf60db803c83d7) (w 0x6b212dc3830fe1 0x1c37d41ad828a 0x116c1b183eb0e5a 0x83c1048455092e)) (q (w 0xada1cdc277015a 0x171429f44838e56 0x14960ae872089f7 0x1a0a29fc1310c65) (w 0xfa424c458384ee 0x160a2cec2770bd6 0x129c31782370822 0x160c2ce84188b07))) (q (q (w 0x150425382370c5e 0x1fdc29145838f46 0x8dc25384690b3a 0x1ee2234c5830a3a) (w 0x165424c83cb0852 0x148c2cac3ab04ee 0xce405e88050ada 0x59c2c18469094e)) (q (w 0x5543654469801e 0x167622a82328b07 0x16622e5c3251031 0x15822ccc6330cd6) (w 0x19f435f446988d2 0x24c0b384a704ee 0x77c26945db88d2 0x82411b85408bc3))))))))) (q (q (q (q (q (q (q (q (w 0x24c398827708aa 0x2f42ca856c8be7 0x59c23485f3094e 0xf8c24b41678bb6) (w 0xf8e13b878f01ea 0x15822b6c71b04a5 0x11a404f803102ce 0x11a621e82d282cf)) (q (w 0x59a2cac3b50791 0x1a540c641678026 0x114424a45db8b6e 0x130e0e284c28be7) (w 0x560c1825f0029 0x14c0fe811d09e5 0x18f605d836e8c5f 0x59c2b087650a95))) (q (q (w 0x1e543a882ea8ccb 0xe242538595079a 0x10740b3854b0b2b 0x129c0b846658cca) (w 0x59c1b387650a76 0x102a0b8c6650822 0x193c21e85650a5a 0xf4c2e6819d02b2)) (q (w 0x199619983c68a5b 0x1d2a0b8c1710ac1 0xa41b2466b814a 0x19e615986150cef) (w 0x155a33ec1590319 0x11540fd84fb022a 0x340ae822f03ae 0x61c03080f50156)))) (q (q (q (w 0x159413c86290aca 0x362341c45f0482 0x1a0c2a546958226 0x1a0e0b880b302ce) (w 0x66c20e866100e9 0x115422c849709f6 0x340ae8069045e 0x9e403080f50156)) (q (w 0x1a862b281870c52 0x59c05986830a5e 0x1a0e0b8845f0482 0x18e235bc4930b89) (w 0x117c35046838d06 0x3dc3dd80768d43 0x13407780f781c2 0x1c4c06b805f0156))) (q (q (w 0x1a0c28f86a10166 0x5c422f824102ce 0x1bc08441718a82 0xab41f946838776) (w 0x1d7c0bd46a18852 0x1b0e0dc818c8d7f 0x192a2afc4a70abd 0x115420484fd0a6e)) (q (w 0x1b260aa84950be6 0xf2c22883d30bdd 0x74437b46cb8b06 0x15ec19a85c500c6) (w 0x103a365c6c90d96 0xbac1e586f90636 0x167429b8633085e 0x17cc24c845508f6))))) (q (q (q (q (w 0x181c2bd45f3892a 0x12542f9845508fa 0x133419a857a8be7 0x5543c546078b32) (w 0xabc05583628daf 0x114422b83d30a02 0x1b2c06487130dae 0x59c2af854d06ce)) (q (w 0x1c4c055879a8d97 0x17ce0b3854d0be6 0x1b414786070b35 0x17c02d80748b37) (w 0x744036859b0e26 0x104c2f985c504f2 0x17ce2af81550d96 0x1c05586a90dad))) (q (q (w 0x18fc0f0460782aa 0x8cc34183c308b2 0x55c02c86330b32 0x5543148607001a) (w 0x59c2af854d06ce 0x1104169840c83c3 0x10c41e282e50c7e 0x115c1e984970e56)) (q (w 0x1b5c3ba805b08a2 0xd9c0f080c90e26 0x59c2af854d02aa 0x181e37c84088863) (w 0x1cac1e2863f0b89 0x1c4c36b805b08ae 0xd9c21881e10192 0x7860b3855f0a9a)))) (q (q (q (w 0x15942cc83c30999 0xf0e006815700d2 0x125c03286330b39 0xf0c055878f01ea) (w 0x104c2a681550c52 0x1e42032c1670abe 0x1e3c07a8497004e 0x19438983c38156)) (q (w 0x59c2af84130a9a 0x171413c859a80cb 0x15e2032c0650863 0x1c4c02d84cd8156) (w 0x157c2a681e100ca 0x1d92032c5f302ce 0x1942a1853b082a 0x1852032c17102ce))) (q (q (w 0x7220f0c3d3025a 0xc9435f453b83a2 0x15dc0fd84fd021a 0x7ee0aa81d708b2) (w 0x181a2a1c05b0019 0x67c24b807d08a2 0x74c0aa817b0342 0x164314800c833f)) (q (w 0x18cc0aa8775033e 0x59c2a582330a6e 0x198436b419f82aa 0x67a0fdc45903f6) (w 0xd9c0fd85370b8a 0x5ec06f8532833f 0x15e402f802901e6 0x5f2014c00d0eea)))))) (q (q (q (q (q (w 0x341108633024a 0xa2092c0c90186 0xa606180c902aa 0xae420681bd0b89) (w 0x1134086837102f6 0xa412e81f903fa 0x67c05980d7009a 0x130c3e4402982aa)) (q (w 0xbfc073836282fb 0x13f40e381050202 0x116422d85770fa2 0x9e42e286330a6e) (w 0x1332082c6c902aa 0x30c06b800d009a 0x320cfc0b30192 0x156431983c302ae))) (q (q (w 0x7ee31481550466 0xf042bd82ff06b9 0x116422d84970b06 0xd7a0fdc1fb08aa) (w 0x71c1e0810101ce 0x116422d85770b06 0x9e42e2863308ca 0x4140aa81fb091e)) (q (w 0x59c014852f033e 0x206c079402982e2 0x5d40bb85c500c2 0x8cc11785370c66) (w 0x3f403b40e782aa 0x3cc07087bb078e 0xf64058805b00be 0x11540f681f904ba)))) (q (q (q (w 0x17c07b40b183ae 0x17140d484f281ef 0x17c07b80f304ba 0x34026805500a2) (w 0x2cc06480c301ae 0xe2c02980b101ce 0x18ba026c4130a92 0xf1403c40b189c2)) (q (w 0xadc079835d01f6 0x18cc0cd842f034a 0x17942cc40f388b6 0x5d40bb83c1078a) (w 0xd740aa80f30462 0xf0c22d84130df6 0x7e412e8497092a 0x104c07381d708aa))) (q (q (w 0xa1c149862e81e7 0x1340cf80f2820b 0x1940b8845f06ce 0xf042cc404d82ce) (w 0x3437d815706ba 0x18a41e18497092a 0x39c22a845b0862 0x134297819f0826)) (q (w 0xa6014817102ce 0x4743ce82a50b15 0x19617d82b6809b 0x1502073c0a50019) (w 0x76c0fc40298052 0x9f436f840e81e7 0x16242b782b9086a 0x14d20b8c36f06e6))))) (q (q (q (q (w 0xa6014819b8ea6 0x8f20cfc0a50c35 0x11ec3dd41a5882a 0x7ee1e585ef0796) (w 0x1dac36b80470b05 0x1504149c41307a6 0x102419282ea854b 0xd8c2f682ad0816)) (q (w 0xf4c229847d08f6 0xa940fd442f8826 0xa961d5836703f7 0x115423786e70c1d) (w 0x150423786d108a2 0xcdc068836e8863 0x140417f848f86c6 0x9c42f684310922))) (q (q (w 0x9c6049879b04f2 0x7ec21785dd0af5 0x9c420983d3033a 0xa941b380290126) (w 0x13ac35b851c83f7 0x16a2138c79b04ba 0xa6c138853d0926 0x143c229845506c6)) (q (w 0x147424985cc854b 0xf2c19788110863 0x114c22a83630536 0x134c0d485c48987) (w 0x7d4087844f08f2 0x12c426383d101b2 0x15c1608005096a 0x116c19b84310bae)))) (q (q (q (w 0xf5c04a809b07ee 0x2044296851c81b3 0x3641b1829b07ce 0x130c248849506ce) (w 0xeac1e5832f0126 0xa41d58093054a 0x2cc0b840d98482 0x14742e2856502b2)) (q (w 0x119429e41f584f2 0xa6c180827101f2 0x1154278848d06c6 0xeec3cd827908a6) (w 0x3e42b2854084e3 0x9c424885010606 0xa94049879b04f2 0xa6c24742718126))) (q (q (w 0xf2c19780931022 0x24c261849503ea 0xa9615682ea83eb 0xd8c22985dd05d5) (w 0x7d41dd83b5054a 0x90406c82710126 0x59c2a581fb0052 0xf1431b82de81b3)) (q (w 0xadc3c841f5865e 0x1e3c07a8067092e 0x7ee2e286db0786 0x166400d8059006d) (w 0x61c03681d10c7e 0x24c06a81f503f6 0x3561b383ab0526 0x10340ba81c903f5))))))) (q (q (q (q (q (q (w 0x162415c84350ed6 0x24c0aa80d106e6 0x5f40fd41f581aa 0x2cc2b28231030e) (w 0x24c0fa80d502e2 0xa406c854102aa 0x5c6234840a81ab 0x70422c85770192)) (q (w 0x320bec1590926 0x7b406483630566 0x16bc24981c108b6 0x10740be81fa8383) (w 0x124c0fd417d8382 0xd7c1b2845b054a 0x5f41e083bb076a 0x904014809306ce))) (q (q (w 0x152c06a80d90a82 0x140c740d582ce 0x5f626e82aa81b3 0x16f206ac0d50a69) (w 0x66c06a418f868a 0xe2439c850281ab 0x3540148093094e 0x3560b3854a8053)) (q (w 0x38c17540298052 0xa2c09d85c28337 0x1de03480768383 0x14620fac0c10d3d) (w 0x1e4c0fe42718126 0xc5c36c429389d6 0xc0e15b835c8557 0xd721e2c34506b9)))) (q (q (q (w 0x1cac18143d188a6 0x1bec1e8430388a6 0x80c0578499092a 0x17bc3a88302881b) (w 0x10761c4857e8607 0x126424a83e707a1 0x1f321e8c3890eca 0x1b1422683e78236)) (q (w 0x119615f85de8863 0xafc224847306e5 0xf411944698ace 0x11ce228840e807b) (w 0x123e04d8095096d 0xda6224836907f5 0x1fb21fdc2350735 0xcc2248c2bf050a))) (q (q (w 0xbbe16d82dd05de 0xbba25bc3af075a 0x159c224833f0e02 0x15c2eb82bf096e) (w 0xbbe2ae8527057e 0x1225bc0c90465 0x52422784c703ba 0x1fb20a4c3fd0936)) (q (w 0x111c1f3449b8a56 0x19242c2849f058a 0xdb21f3c2870502 0xdb61fc83730862) (w 0x5243e6809b00a5 0x19242c28369058a 0xa1c14083cf093a 0x1b1405b85b08293))))) (q (q (q (q (w 0x182c2d284390236 0x1e721b4c4a50d82 0xda630583690136 0x15f41a0811b0a89) (w 0x344058436f86de 0xb141b780b7096a 0x12441f3836d07fe 0xa061438281079e)) (q (w 0x1b8a082c09b0209 0x26c0fc436d80aa 0x131c0c2800504ca 0x159c23480bb089a) (w 0x1f12002c7a50cb2 0xdbe3248585058a 0xdce05d82c506e5 0xf9e15f87a50995))) (q (q (w 0x26c0e4843506dd 0x18bc0a781d1012a 0x7260b1825d0b8a 0x52414083730209) (w 0x7242a041058922 0xd0405b80808293 0x4740f980db096a 0x18bc1f084bb04be)) (q (w 0x125c049841f0162 0x2061e7814907b2 0x24c1ec853b0b89 0x10d409c803301ae) (w 0x2ec162836f0cea 0x58c04080030002 0x10e43d440018a82 0x16740ab86328007)))) (q (q (q (w 0x67c00681530192 0x42a081490786 0x24c29d81fa8103 0x19d409c803301ae) (w 0x10d404080bb058a 0xc000846f0942 0xda41d684910a82 0x14d2000c163020a)) (q (w 0x4001c54107f6 0x617785570922 0x166200ac1db0029 0x2cc221849f0756) (w 0x150415f863b0b82 0x9943e64033830e 0xb6a040c01509a2 0x20402880d704e2))) (q (q (w 0xcdc224843907fe 0x197c31d849d089a 0x1e9415f87530cb2 0x1fd414380048103) (w 0x9f42ce40058ea6 0x110c09c84fb0942 0xafc2e084010066 0x4640e640338a82)) (q (w 0xffc1f387cd0136 0x15416d40b1857e 0x138432684b5053e 0x2c422584d104ca) (w 0xeb40198439093a 0x2cc05d8015000a 0xf5c15f87a50102 0xbbc00081630ea6)))))) (q (q (q (q (q (w 0x424880028003 0x1a8a000c55d05de 0x2001c3d908a6 0x1c4c29b40058052) (w 0xce0ae84b6802b 0x2b400282770005 0xfac1064003800a 0xacc1f94081892e)) (q (w 0x84411f839a8163 0x2c205dc00508be 0x79400a40b18266 0x9dc00240158a3a) (w 0x1894366800c81b7 0x63423e828d0e26 0xf4c28e801503ca 0x1c4200ac0010006))) (q (q (w 0x7943198233033e 0x15c0b581390a82 0x4340988133002a 0x117c05d80db0d56) (w 0x140568003000a 0x15dc0de817a802b 0x342f6818d0cc2 0x20205dc1e903ce)) (q (w 0x131405d842f04ee 0x78423a80050256 0xc1e980150826 0x600280ad0002) (w 0x4740c2825f03ed 0x46c0a587c3098e 0x170c05f82170182 0x45418c400383b2)))) (q (q (q (w 0x5625383c8800b 0x185a040c13b1025 0xeec33240bb883e 0x20434282188183) (w 0x2060ec80950136 0x1024203804902bd 0x4160e2829081b7 0xf2a08cc8270941)) (q (w 0x19f4207411b8772 0x1c4c119411d87a6 0x1044203414983ca 0x9ac1a8414b87a6) (w 0x5ee056871c82bf 0xd2c0f680c70121 0x6f620883f0830b 0x56426d81c50f8d))) (q (q (w 0x842da41c9830e 0x111c05d83f48043 0x99c0fe81f9021a 0x1422488048177) (w 0x1ae40c98168800b 0xcd41e341118222 0x74617a8784839b 0xfca0edc4f70761)) (q (w 0xc3c2c841e18852 0x7a618d82d483cf 0x190a002c09f0009 0x102a050c4110142) (w 0xcd41e641f38c96 0x7e618183cc83ef 0x1eba0fdc4610791 0x18f2138c40f0df2))))) (q (q (q (q (w 0xe9425a833f075a 0x139c04d809f012a 0xa361c181f88503 0xa7e224859f07bd) (w 0x12d2159c0cd0b31 0x1102162c097013a 0x70e20584070386 0xde20cbc1970ccd)) (q (w 0x11141b842ef8766 0x11741ce82ea8607 0x1aaa18cc3d30592 0x16ec09980b10eaa) (w 0xd14298433787a6 0x814100836308a6 0xcfe0b380290a9a 0xd063b6834704b1))) (q (q (w 0x47421e82a5067d 0xcfe23e847b031a 0x57420583e9092d 0xf4c19f8625001a) (w 0x8fc10081310266 0x18cc0a4423f8256 0xcfe006815d0293 0x107428143518266)) (q (w 0xb433b43698712 0x1f41908074805b 0xc94194837e8643 0xdce02b86e486df) (w 0x1912022c0450de1 0x7643ac43798592 0x3bc12780f4874b 0xd6412e829e849f)))) (q (q (q (w 0xf4c0de429f9002 0xeee1dc87d6837b 0xdd40e4864b0f8d 0xf0e35386f48393) (w 0x82146c4a70519 0x4b41f783f105fe 0x52c31684088043 0xe02096c41107a6)) (q (w 0x14425843e1819a 0xb3c1be43e780aa 0x7b4063822e86fb 0x39e05580e687d7) (w 0x1cec39980830019 0xb9c3dd880a87f7 0x10be1db82ea87ff 0xae436e43b38766))) (q (q (w 0xa6c405832f05b2 0xffc1d980e706ba 0x1e2073c34309ae 0xe0c07342d980d2) (w 0x1cac1fd86ea81cf 0x1d221c2c343070a 0x71422043b38196 0x9c18082b487f7)) (q (w 0x92c0cc86c2804f 0x82411184b88333 0x714119430183ca 0x10c60ac864f07ff) (w 0x2c1e987870815 0x87c10444698696 0x1aba104c1e50496 0xf4c0f585690402)))))))) (q (q (q (q (q (q (q (w 0xd2c1a384530012 0x11a420441eb8116 0xf4c04381eb0412 0xc9406382d2810f) (w 0x2c20584090466 0x794043845d04aa 0x8140f141eb87a6 0x29c04185690413)) (q (w 0x94412a81eb0602 0xf4c043845d04b2 0x29c0f1408783ca 0x4c41f781a3041a) (w 0x7941e98159031a 0xfec11941eb810e 0xc940f280830603 0xf4c0f584090816))) (q (q (w 0xfbc0d1820c8107 0x30c21841a38262 0x21c04181a3031a 0x1102041c1e507a6) (w 0x21e02382cd0862 0x7940ae840b0812 0x7ae041800d07a6 0x16dc0ac81710c9d)) (q (w 0x1c09981e3041a 0x5c60f283d303d6 0x834219826f0319 0xfbc0f182b10346) (w 0x574006813307e2 0x7941e984090c9e 0x78c0d141eb8106 0x68e0f283d30262)))) (q (q (q (w 0x7ac1e9815d03e5 0x10ca0f9c083001a 0x4cc1f883ef0562 0x68c0b883d303e6) (w 0x10c440c840a82e3 0xf4c0b88159087a 0x320b8c1eb03ca 0x7ae00681330c2a)) (q (w 0x20c1e9840902ba 0x4cc00641f382e2 0x574043840a868f 0x20c0f283d303d6) (w 0x7aa043c1f302e2 0x5920b8c3d30106 0x9bc2194165859e 0x1b1c158820d07de))) (q (q (w 0xae1e9800d0056 0x634015834707e1 0x79420581590346 0x21c0b281710106) (w 0x1234219402b87a6 0x834175834908ba 0xfc41f781e30562 0x7940d1800d0266)) (q (w 0xf4c0b281710106 0xae043802b0592 0xd2c18c80a30309 0x20e0f282cf001a) (w 0xb9c12a84290901 0x21c29f83f2810f 0x20a0b8c47b05d6 0xa6c0b8848105ce))))) (q (q (q (q (w 0x8cc22e82550bbe 0xf4c00680c70696 0xb3c20282b903ca 0xac20985270592) (w 0x5cc12e86f28107 0x177c14d83f3083e 0xae40f283d30ac6 0xac20985270266)) (q (w 0x68e1a485d082e3 0x78617582b103c1 0x20c09981710346 0x20e16481e507a6) (w 0x40a0b8c13303c1 0x15420f0c0e1076a 0x1044041854b048a 0x11c01b40838056))) (q (q (w 0x4cc09886330466 0x2cc181403783ca 0x9742fa84870a6e 0xdc1f9820d083e) (w 0xa6c0f283d3015a 0x20c000856305b6 0x149c20280570572 0xac20885610826)) (q (w 0x2b410641f38aa2 0x21c01b83f2848b 0x1db41198319055a 0x11741b0800d018e) (w 0x7cc16783430dde 0x7941e984050106 0xab41b140378056 0xe041ce842f0686)))) (q (q (q (w 0x117401b80c70eda 0x20e1e981e50686 0x103c119832907f5 0x21e067815d0702) (w 0x20a0f9c0af06c1 0x21c0f9800d014e 0xdc0f283d30686 0x4c413a820c8107)) (q (w 0x4740ac83fe810f 0x7ce01b81e5031a 0xe740f980870901 0x29c0f2876d0682) (w 0x29e06183d30c4a 0xb3e24082e90881 0x79409882730419 0xb9c19b87108633))) (q (q (w 0x117405381f30902 0xac20883d303ca 0xd8609987108683 0x94412a820d0466) (w 0x79422e80a70682 0xd1c106434187a6 0x100c0ae811d04a2 0xdc01583190682)) (q (w 0xf4c0f2845d014e 0x10f415283628633 0x11f4043811d031a 0x117401b831908f6) (w 0xf2a18cc3d303ca 0x1d543a682fd01f2 0x1a8417542fd8952 0xa9410083f305fa)))))) (q (q (q (q (q (w 0xd8410642fd868a 0x634337843d05fa 0x7941e9811d03e6 0x29c01b802b0822) (w 0x9b4106411d8632 0x47405381e506a2 0xc66098877685fb 0xbf61e982ad05fa)) (q (w 0x7ca1a0c18b0881 0x57420783410192 0xdc17e80af001a 0xab418c82e5014e) (w 0x42a842fd87a6 0x9121a3c7af0683 0x7941cd823f0b6e 0x10440418553006e))) (q (q (w 0xc7c1a387af0056 0x103c0e283fb0652 0x20c01b83d302ba 0x794019802b0822) (w 0x10ac137811c8107 0x4cc0588337041a 0xbf4041800d015e 0xac20881e507a6)) (q (w 0x2a40064083814e 0x29e0f280cd0cd2 0x19b400680cf0cd1 0x8ca053c1e5014e) (w 0x7941e9840f0e4a 0x17d410640b1806e 0x4e40ac816b021a 0x2c208ec05703ca)))) (q (q (q (w 0x79408e86d30442 0x20c2a580130aa2 0x2c601584130a4e 0x2a4006815d04e1) (w 0x2c406683b90a6e 0x10440f283d3014e 0x4c2a88563006e 0x29e01580830a96)) (q (w 0x28c0c282590901 0xd2c22e83810732 0x4c2a880a7018e 0xdc0f283d30a96) (w 0xc0420740a38106 0x9b413981f2814f 0x47605986388163 0x2440988453082d))) (q (q (w 0x79405880dd041a 0x4cc098833e830b 0x8fc058820c847f 0x1e9a058c1e5030a) (w 0x334389805f01f2 0xac20880830952 0x47429440b18162 0xad40cb41858126)) (q (w 0x1be403082e500f2 0x1a420781490882 0x14dc054868702ba 0xf4c05180b1030a) (w 0xac209841103ca 0x1542051c083006e 0x9dc31040b182ce 0x47608e80930192))))) (q (q (q (q (w 0x47428f81670a41 0x20c0158413019a 0x2c42a5411d8146 0x9d43d083188293) (w 0xf041db81f305d6 0x191c22e838108fa 0x4740a481a30696 0x79405180370106)) (q (w 0x574053418587a6 0x5240d18171001a 0x28c01b8083023a 0x29e0c283d303ca) (w 0x100c21e876f0465 0xedc1c0845303ca 0x28c08e8149014e 0x5c601580370106))) (q (q (w 0x754011801d0641 0x125c099842b041a 0x5640ae85b7001a 0xe042298171081e) (w 0x20c08e8149076e 0x28c0158413006e 0x29c0c283d303ca 0x15340b38552803b)) (q (w 0xae22d835c8047 0xde325818b0901 0x6bc18a838f0b59 0xbe414c84a30942) (w 0x99c32b84710c2e 0x146c17c85aa8107 0xe3c2388657090e 0x15ac18a84710912)))) (q (q (q (w 0x113427740a38ce2 0x25c04e84b0814f 0x64c243411d8552 0xbda0a4c2690532) (w 0x5c60e885cf05e6 0x207a06fc0df020d 0x129c20e41858772 0x65e25383d08327)) (q (w 0xda20d1c34905dd 0xf4c05041d5894e 0x7ce04f829e8143 0x8fe3a687d3049d) (w 0x17fa122c3b50795 0x93e1e984c50256 0x1d5a12cc27701e9 0x1c8c0ed426f8476))) (q (q (w 0xcb40e2843e84e3 0x9ce06582cb0212 0xa7e19983b7078d 0x1942123c30f048d) (w 0x1002165c30d0616 0xdf20d8c1b1036a 0x70a0dac74308ae 0x1c1f242ef85a6)) (q (w 0xf4c0e186f105ca 0xbde11b846c85e7 0xd5c19d833d0e69 0x79411742fd86b6) (w 0x10841d184848603 0xabe15783648617 0x1172162c2c509a9 0x1fe2046c08f011a))))))) (q (q (q (q (q (q (w 0xc3628682e3084a 0x13fa187c0b90721 0x1aec1d8829d0c1a 0xc661938802853b) (w 0x92217ac2f50bc5 0x92623c81df0512 0x242053c0a703e9 0x6340068345049a)) (q (w 0x1bc036806905d6 0x9440c640918202 0x3fc03682eb031e 0x3fe031806100de) (w 0x3fc080c57b020d 0x17c03180610122 0x1c32048c0e901d6 0x3fe19982eb056e))) (q (q (w 0xadc006808b06c5 0x18c07f807b0076 0x15ec08180eb00be 0x664125829100da) (w 0x18407480910c66 0x1cc196408b80c6 0xec19981ba80e7 0x67c01dc00d05d6)) (q (w 0x18c02f808b00da 0xfc039409181c2 0x12c18d807a80e7 0x6fc0e281b900e6) (w 0x38417580910212 0x18c0cf80f1001a 0x15ec036808b00be 0x22c030865d00c6)))) (q (q (q (w 0x39403181008097 0x12c052800d00d2 0x2cc2c0408b80be 0x394031857b0206) (w 0x3403480ad0a6a 0x9f402f804b014a 0x18404586330a7a 0x22e031857a8097)) (q (w 0x634006847f01c5 0x1bc036806905d6 0x22c02f806300c2 0x37401d818c8123) (w 0x41c06f810901c2 0x17c03180610122 0xccc03d403b8116 0x63408281b900e6))) (q (q (w 0x15c419640738c66 0x59c2ad84710666 0x1fa412980cb0a9e 0x18cc13e80730316) (w 0x12c4154835480e7 0xea404b809d0e6a 0xce42ad827b075e 0x2cc065854f02ce)) (q (w 0xbac1c680e10206 0x1524031802f00e6 0x18cc29e808b0096 0x148a017c0610076) (w 0x66a018c7f30062 0x1ec19982d308e6 0x1bb41368199020a 0x17c031822900ba))))) (q (q (q (q (w 0xc42aa800f0112 0x145c04f805f001a 0x153c1d4854f0a7a 0x37408180b3018a) (w 0x1524017800d010a 0x18cc045805f0096 0xe7a007c0610076 0x634006834d04aa)) (q (w 0x1b403480fb05d6 0x22c01d800f00de 0x3e030806300be 0x32017c8290b71) (w 0x406a403186fa 0x3201dc5630003 0xd5a025c0cf018e 0x6540fe405d854e))) (q (q (w 0x1fba039c26b02e6 0xab421940858016 0x10441e981bd07de 0xfbc09987668113) (w 0xb942d98433056a 0x101c0c3815b05a6 0x22e1e980db0812 0x1fbc0e380470211)) (q (w 0x246192864b07f6 0x15ca052c411049d 0xf4c33c40d584be 0xf4c312800d0822) (w 0x37629c831081b7 0x37206fc4330ecd 0x5543df876b0392 0x38e20883d30472)))) (q (q (q (w 0x1ca2072c22306dd 0x59436381ed0696 0xbba074c41107a6 0x68409a82e5000e) (w 0xf4c38781bd0b66 0x11c430b40eb8822 0x1c3c20f85630a6a 0xe1c32940fb803a)) (q (w 0x1c3c21482eb094e 0x195207dc0fb0592 0x101c0e1838701ca 0x10441e980fb0816) (w 0x3ee15882ea81cb 0x1d9c0c484a70901 0xad41a582ff08ba 0x175415280fb001a))) (q (q (w 0x59439c8655043a 0x102406680e5003a 0xf4c20884070592 0x192c34540fb870e) (w 0xfbc3b380e9030e 0x3a600e841107a6 0x37c0e181870c95 0xdbc07482ff094e)) (q (w 0x33407d83870e72 0x7420883d301ca 0x23c08540e58a82 0xca419580db08ba) (w 0xb3c38b821d043e 0x62432580a10882 0x129c06f808f830e 0x74208865507a6)))))) (q (q (q (q (w 0x1d9a074c2ff0e72 0xf4c25380e9011e 0x7420886550e72 0x88c2e58642811f) (w 0x3aa047c655011e 0x241f240e9803a 0x120422e80db069e 0xb9417480df0312)) (q (w 0x101c0ae821d05a6 0x129c074808f0812 0x10441e987390caa 0x894084408f803a) (w 0x120422e80db844e 0x37c0048189069e 0xba41938323056a 0xe243f780eb05ca))) (q (q (w 0x10240ae8407003a 0x3a604783d30822 0xb3c1a780db0e51 0x37c1f281890012) (w 0xb9417483290656 0xf4c20581c302b2 0x261c4801d0822 0x61c3b382ff01bd)) (q (w 0xf4c07580090c96 0x23c074801d0822 0x1542004c54101ca 0x7407280090052) (w 0x262a080e30a82 0x116427e837501b9 0x55411c822b0462 0x492047c4150f1a)))) (w 0x1d6c06480c30a86 0x1054047823908b2 0x71432584fd01b7 0x47c415011e))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16979533911),(1,252570296601175567708568535080),(2,55531041890345),(4,136904701681718),(7,15301976164),(8,22542538678277),(9,8120885333),(10,139104932839640),(13,114361021612165),(14,127008962437301),(15,846777897163235461),(16,76170886956420411069636741),(17,1139547059529613432),(19,14228693133),(20,139103724535895),(21,118761551593651),(22,118761551339653),(23,279256165937225769),(24,69823436044574056038678660),(25,1040435979809603719),(27,1135045110847455431),(29,8322490455),(30,69520245214845787398389897),(32,1035923583082487951),(34,70126220951332925597876375),(37,118209782145156),(38,55528894136325),(39,68727664844845),(41,55528894341140),(46,309510702520629220342969499668),(50,125358352932996),(57,68723033874452),(59,114358605643911),(63,155037179535383),(64,119988027666791615414214677),(65,68726322348085),(66,1121515618052923539),(67,9335083925129450070164),(68,76171514154727767662756004),(69,5111756549705141752698081893597352),(70,75566202618122520841584795),(71,1121527714358419625),(72,1121527713754718407),(76,591805464999363113123472277638),(80,1121523316177617062),(81,68726322348092),(82,75264155698213594986782852),(83,47832447131655),(88,16980295765),(93,8560320682276428357652),(95,47832917008403),(96,1769679),(106,5704736821),(108,252556090025577527100190015492),(109,1121523316043473065),(115,1761493),(121,32989308690452),(123,85222285705349),(124,122605681148044),(136,463926289976598566),(139,454917444138770437),(140,60480052248614),(141,17181630672),(142,4612104899927212204038),(144,68725315854391),(148,8187772975),(150,9445854492903893410006),(151,101167217877125),(155,68915560935102388437680260),(161,68725584339004),(164,68727664525357),(165,1121527164602982598),(166,88255274414892394825711620),(171,11611218055),(175,562979093835259945),(179,16979255381),(183,490917101146767368),(184,8389238854),(185,8389492796),(188,56630687998007),(189,14430150837),(190,14315123807345938309124),(191,67074370428967),(192,1130504673821900894),(194,14430150839),(201,1139547610292068500),(203,1139547610292068540),(206,9445872504003733766317),(209,120411020517511),(210,9187528014426543669428),(214,56628540219439),(216,56629546967087),(218,75264192600711142965428359),(222,1121523316177797284),(224,30240126918697),(225,1044962122311254214),(230,14899937485),(231,29140078370836),(232,6241755206),(234,139104932765844),(237,427891448395448396),(240,14698070158),(241,8560320698774942154901),(243,28715308972093318854197292),(244,126457864577158),(245,70126147164364877029589126),(249,9445872431976057176117),(251,17181638861),(252,1153060608130351317),(253,1121524415219826873),(260,70126147164364327542497429),(261,3320796782122099712006),(287,138554371375252),(289,1044962122310992038),(290,17181663440),(291,8389255239),(292,32989308706842),(299,1121499673590669445),(300,139100368830604),(301,14430150789),(311,1121523315305259177),(312,3505268730307247964180),(313,69521425950598187573166215),(317,8389378103),(320,14942281582303938781205),(326,1139547610224976085),(329,65289853027061926973480996),(330,891803995751907463),(331,1121522215793655977),(334,2515273836123087788209759142428678),(335,14497276111),(338,1031444175731146949),(340,1783494178157273166),(341,4095636594410358423596),(343,972894631258914949),(345,122060220588204),(354,3136207726600731664390),(355,12027736550504988786756),(357,8389271631),(363,68723436593188),(364,114361021595783),(369,224306412503116),(377,623991906020796509971293847720),(378,68727664648261),(379,1121523865061089461),(382,414377900196921350),(384,828762948898177174),(385,67625804152854),(389,563017030409297997),(390,123315045737117300424278060),(391,3691151367),(393,4058707082415199346758),(395,224854020571180),(396,15436669071),(408,49483459706956),(416,139102583955577),(425,68726724927508),(437,1139536612424048813),(438,6778568709),(441,56628540153892),(444,1040450275608510671),(450,136904097587413),(458,563003834994483255),(466,68723168157732),(473,999917328870793351),(477,7969961827022176043140),(478,16980336855),(481,1040453574210543748),(482,120411020501188),(490,1126026365982359730),(492,1139548159980568724),(493,3726688205987186515988),(496,999917328870719671),(497,1139536062198382740),(498,76170886956420412948971652),(499,26642366473),(501,968375087236694163),(509,16040706239),(510,56631426015279),(518,633901773084893518285124313237),(562,56630687858729),(577,8412688192243150454981),(581,563000534513369133),(583,224853684822022),(584,6912925751),(585,1040432681274720431),(589,463918594536169494),(597,213856219611140),(598,5838635015),(599,213858904293420),(600,218254266122244),(601,1139541013222342862),(602,222652312633348),(606,3350811),(608,3252517),(612,3252519),(615,213861052039244),(616,247606748421128088847904817158),(617,217707194990636),(618,222105241501740),(620,558497487125069900),(623,3285319),(625,490925348289396781),(626,217709342736460),(628,3318111),(630,14295687315),(632,139105066926284),(634,4021840609816753848364),(637,1139548160047636654),(644,2990429),(645,4021840617514677665836),(648,32989040254996),(650,1787976885586771972),(658,1040432681274720391),(690,1040432681274671254),(691,56631157776466),(692,855785096552554646),(693,8389378110),(694,999899184713875598),(695,6308913214),(698,46733271162933),(704,34088551882774),(706,60480052568134),(707,47834460635191),(710,8188051511),(711,30240126828564),(712,3320765255823988736044),(713,103366442524819),(714,16980582613),(715,10402971780),(720,2250741493062791380996),(721,382843355748802580),(723,3691397158),(727,16979968148),(735,9335097462319832735908),(737,34088551882790),(738,16980091054),(739,55531042119757),(740,828762948898046100),(743,8389492828),(745,68725181440053),(748,55531511914578),(749,1153060604975890604),(751,4698177577),(752,1783455692431409196),(755,591805464999363113123472277637),(756,81919790981188),(757,846777897297813668),(760,1031425482020004013),(762,12685058222),(763,563000536661000252),(764,2097359),(765,382843355278901268),(766,139104932765880),(768,46732801359908),(769,6308683814),(770,120411020517574),(772,9335097462319832473764),(773,6308741171),(774,224855832305670),(776,13826097307),(777,30240126844950),(779,68727664902197),(780,55528894308390),(782,114361021866126),(783,563000534983155732),(785,125908578640005),(787,901179),(789,122060220833942),(791,3726512548007116963846),(792,14497276112),(793,12819292332),(794,8560320698774472663204),(800,1044962122512515238),(806,4095641104608263618604),(808,8389509214),(810,1121523316177961144),(811,8389361724),(813,109408319979558),(816,1044962122310688903),(817,1022420481855627428),(821,14497259667),(824,8389509182),(825,76473819184913246393303190),(829,846777897163571333),(831,56826302738913760392159300),(832,31131795439656287464644612),(834,218256749289476),(835,12147925126),(836,139104060145843),(838,495452590638030889),(839,14429888659),(840,4161200147),(841,391851654649405462),(842,727939572700690847966047551493),(843,1026918033095172228),(844,972894631594729605),(845,3691388975),(846,55531042111529),(849,1026937827123232949),(850,68725651243067),(853,9150431836806961201300),(854,13355319304),(856,463909248687333417),(857,68726255427661),(858,8389361723),(862,59380540940356),(871,139105000005805),(873,968378385771675814),(874,972895727079120967),(884,118761551470739),(894,56628540227631),(895,255033179546539802133392408580),(898,55531042029576),(900,130298906689604),(901,1139548160047677613),(903,1121526065091354820),(906,972895731307823254),(908,1153058409308528824),(910,14430150804),(916,1126026915805282482),(922,3320796782121629925382),(923,8188182583),(924,1153058409308528856),(926,118761215467575),(927,8560329705974935371911),(928,1040453574143393927),(930,3691397142),(931,3691421718),(937,5838921781),(942,13758578836),(952,9335178527110776414389),(956,56630687997974),(957,950360688592978068),(958,9335097462319832539309),(959,136351858475049),(977,47832447131668),(978,6912925715),(979,1153057858948612308),(981,7858979559828005453894),(982,563017029335531597),(985,14430150852),(986,127008090284179),(989,1786065),(992,15435948111),(993,30829305680793252013326340),(999,454892702778335252),(1002,418884249006489676),(1010,1071984270166999175),(1011,463901001410486280),(1013,999903582089298055),(1015,1121515618052923526),(1017,56630687752233),(1019,55531176370196),(1022,3221561380),(1026,55531042127892),(1028,55531041947701),(1029,14430150864),(1030,6912958551),(1034,68726725271643),(1035,68726724976693),(1038,30829748429675369062522886),(1040,27112497196),(1045,47831507435527),(1048,15089900570890291265540)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2678354,get4 s2678354 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2678354 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x55404780db0811 0x12b4317408f882a 0x23e047854081b7 0x11206ec3350c61) (w 0xedc1bc837f08ae 0xae42ef40458592 0x9a418b40df8c0a 0x14146854a81c7)) (q (w 0x14d42ab80290aa2 0x155c002853481cb 0xa4a074c54b0a4e 0xe2413380eb822a) (w 0x14d4072856301d2 0x32072c5270aae 0x17d412b85930a4a 0x39411b81e50926))) (q (q (w 0x262a0808f0012 0x3d2018c04b0061 0x129c233404b8bea 0x39615782ea811f) (w 0x10541e980210149 0xe0d580028043 0x17f439c840d0479 0x2410884a703aa)) (q (w 0x18d40de40a58712 0xd7c22d813681d3 0xd9410281bc81f7 0xd7c102808881ff) (w 0xa940508345030e 0xf4c0f582cd0092 0x23c32a80ff0dd2 0xc7c1e340898822)))) (q (q (q (w 0x2240e1814b0e7e 0x1ba41e9841103d6 0x102421a87368113 0x2423081c30092) (w 0xadc17282fb079a 0x2b41af836508ae 0x2942b184710112 0x28629a800704de)) (q (w 0xc7418f81fb080d 0x1cf400440ff8636 0xabc17580ff0ac6 0x1a640578457068a) (w 0x29437480a1001a 0x1dea050c53504de 0xb634c80af005a 0x28401680ad01f5))) (q (q (w 0x22629a826f0112 0xb0425882a90bb1 0x27404b82db0576 0xce42ab87a30542) (w 0x2420881670ac6 0x25e044854b00ae 0x37c14f80dd05d5 0x1844077409d8542)) (q (w 0xf0c0e6800f0152 0x154404e829f0772 0x22404b84110a96 0x14d413785270a6a) (w 0x22c2f383e4801f 0x2242a5409787a6 0xc2c10587a2813b 0xae416082f30aae))))) (q (q (q (q (w 0x48413d83ad0b0e 0x9bc29380090422 0x23c2b1853508e2 0x154404e8089001e) (w 0x184402f80ee8113 0xee434381cd011f 0x9bc0048211008a 0x32c006809d800e)) (q (w 0x14d400780890f6a 0x6d404e83ba8143 0x9bc0048211008a 0x22429a800f0142) (w 0x11618a81da801f 0x22620883d301d1 0x7fc394803705e5 0x25c173834f0112))) (q (q (w 0xf4c11d80990016 0x2e00482110822 0x16fc21482010931 0x125421e84f0806f) (w 0xad40de82010bb6 0x1c005877d006e 0xf4c00482110132 0x118c096823b0822)) (q (w 0x22a005c535001e 0xf0401082f30122 0x8440058719094e 0x104400785350012) (w 0x3a005c00f070e 0x4742ec4021870e 0xb0415d83390fee 0x2419c80bd06e2)))) (q (q (q (w 0x2c42b140378aa2 0x840058557006e 0x2e00783890a96 0x153c2a382a103e5) (w 0x129c1c481f10052 0x2140f7400f8016 0x125439481c3049a 0xca4175847b072e)) (q (w 0xf4c0048211025a 0x7c400784a70822 0xfec08540218016 0x1fbc02387e50086) (w 0xbac23d808d0386 0x10441e980090422 0x8400581f1001e 0x125412e85748043))) (q (q (w 0x7c401485470012 0x54411e40378016 0x11f40c6843d0812 0x241088021006e) (w 0xf4c253819d0e32 0x2c0f8800f0822 0xa6c12e85a28043 0x84214870f0932)) (q (w 0x7c40148547013e 0xe2400784a70016 0x694235400f870e 0x7c4004821108ce) (w 0x3e253800f0016 0x4e440e81a90485 0xee41c2402187ee 0x242e9854a8053)))))) (q (q (q (q (q (w 0xa4005800f0ac6 0x2043d1400f8aa2 0x2f410c813b09a6 0x133c0be402983b2) (w 0x243a9800a806f 0x9ac27184868013 0x7640af80288017 0x144404084d28053)) (q (w 0x3a021c1d902be 0x8ec29a40098012 0x168c14d80ba801f 0xd2c062837a808f) (w 0x21633d85348103 0x15602a809b01ad 0x2260a281470589 0x112c22483db0c01))) (q (q (w 0xfc0f4408b813e 0xc64030861d00ea 0x1d60bd8534807f 0x12a046c0ad0a69) (w 0x48c29a404b815a 0x25e10385348123 0x14d204cc12f0a69 0x8dc29a409d8ad2)) (q (w 0x29610685348143 0x14d2056c20f0a69 0x80c29a40a98152 0x2c611a8534815f) (w 0x14d205dc1e50a69 0x4c429a40c58256 0x37e099853481bb 0x14d2074c1f10481)))) (q (q (q (w 0x9d429a40fb84ee 0x4062f5853481ff 0x14d2082c5c90a69 0x7c29a410b8bea) (w 0x4763318534803f 0x14d2090c68f0a69 0x1aac29a41238cfe 0x4ae3518534824b)) (q (w 0x14d2096c5f10a69 0x19cc29a412f8ee2 0x4ce2c985348263 0x14d209ac3e30a69) (w 0x1a1c29a4087810e 0x7600e8534826f 0x14d209cc1f1047d 0xc0429a414584b2))) (q (q (w 0x54617b85348297 0x14d2016c02d0a69 0x12c29a41598412 0x1284022856a8097) (w 0x91c16e404588e2 0xe240fc415b8596 0x38e13080e282bb 0x141425a836d0849)) (q (w 0x193425784d5102a 0xfe40a381df02e2 0x19c421c821b042e 0x158a0afc56b0d22) (w 0x43c0b7416582ce 0xf64229812a821f 0x1092095c0fb011a 0x122430b816785f2))))) (q (q (q (q (w 0x4540b3416f84ce 0x59e0c182d7102e 0x11a0bdc34505d5 0x3d2023c267013e) (w 0x17ea07ac05f0152 0xfb41f7829b021a 0x68c16a417d813e 0x189a0c1c3870c0a)) (q (w 0x62628584f5062a 0x60e00482e90305 0xe020c5c4390ce1 0x16020c6c34b018e) (w 0x2920c7c5c3006a 0x1c2424b41998bd2 0x1c120cdc46f0886 0x5720cec2df0612))) (q (q (w 0x5fc2e1415d894e 0xebc189417f8516 0x20a0cfc2cb086e 0x2e425541a1850a) (w 0x31429340b9816a 0x68e14b8526818b 0x6961d782cb0f55 0xaaa001c0030b85)) (q (w 0x182c39b81a9862a 0x1b402041ab888e 0x7c07b80ec8083 0x4c2a8401f80be) (w 0xcd4047405f8a96 0x1b4054801b0666 0x30c06481b7001a 0x1b605d828f0456)))) (q (q (q (w 0x42c00680a9003d 0x7e03680c30192 0x42c04c81330019 0x1b604e828f0c66) (w 0x55c30e8697012d 0xa3c319810b025a 0x1a40f087bb013a 0x2ec00f806d000e)) (q (w 0x7e17083b0800f 0x1b621082f50d79 0x33411980410211 0x114420d81588083) (w 0x61405080b1025e 0x27605d8633010e 0x8e011808d0b5d 0x21e04680870255))) (q (q (w 0xcc204ec01d0139 0x1a7419d819d0b8e 0x2742ab88050542 0x152c2d7809300ae) (w 0x2842b080010aa2 0x61c00380b10a4e 0x10204ec0bb010e 0x158400085510772)) (q (w 0xee43f582328083 0x17c01140c38192 0x2ec09a81370186 0x106c3044023830e) (w 0x13ec00e80dd08a2 0x61c043809d0046 0x1c05080b10176 0x2ec0198040803b))))))) (q (q (q (q (q (q (w 0x942cb40238c66 0x4dc0a2812501e2 0x2c400e802301f6 0x3ba00ec0070142) (w 0x3405482b300c2 0x8e1dc812101c2 0x9608382210205 0xa3c31980670095)) (q (w 0x17e15d81a48083 0x3f403c81b70465 0x1d74020804b01f2 0xf2c12282eb00c6) (w 0x12a42fc808d0176 0x10600380a1003a 0x3841da80690049 0xcd404782eb001a))) (q (q (w 0x23427685f90082 0x7400380a10952 0x9403480228083 0x28407083b50f4e) (w 0xcd408d838a8047 0x28401182eb03ee 0x28400e84a90bf2 0xf12003c041000e)) (q (w 0x2ac072401d8712 0x9623881288047 0x9ca020c2c3033d 0x74c293404b80e2) (w 0x1e6048852680e3 0x149a043c4130a4d 0x5d4293408f8472 0x16e02d85268123)))) (q (q (q (w 0x149a02cc0590a4d 0x5dc293409d8162 0x2ae0a785268153 0x149a058c1550a4d) (w 0x54c29340c3824e 0x3e007852681bb 0x106a070c16302c1 0x58c20c40e582c6)) (q (w 0x3a60b180e881db 0x3be135810f02e5 0x187a078c0c507e1 0x6cc0d540f784ce) (w 0x13c10b821b03be 0x13e23882850e6e 0xe415f80550f85 0x1a0401a80d88073))) (q (q (w 0x1f3c02680d703ba 0xd630c8057022a 0x134202ac1b31039 0xa6405f86fd0006) (w 0xa0c0ec802f031e 0x6400b858e8007 0x6613180f2802f 0x2fe05880870c81)) (q (w 0xf9a06cc2870315 0xff40f340f38f4a 0x193425085850ca2 0x69a07cc471079e) (w 0x30e061806100e2 0x52a03cc0790201 0x33e04e80dd019e 0x1e604e80ff00f1))))) (q (q (q (q (w 0x3f608f84c10a0d 0x1ec031806b05d5 0x1ee3dd806b85b2 0x22606880890435) (w 0x30a07ec0fd02dd 0x11640cc40c38856 0x107c1fa83ef0536 0x1c403e40ff84ba)) (q (w 0x4740f1406180c2 0x34c25f814c80fb 0x13d2008c0110172 0x2e624484870746) (w 0x5a40eb810d0149 0x40613186a481a7 0xa0c13f82670085 0x40e133802e8087))) (q (q (w 0x16e02c805b0019 0x40a083c6850c25 0xefc15940438086 0x10a421583bd05d6) (w 0x38402483e08207 0x8b411783ab051e 0x12622984550302 0xa14017818f0b41)) (q (w 0x6bc155402f8382 0x16406e829481c3 0x42604383ee80b3 0x3f2061c2790185) (w 0x60c3dd40fd8546 0x42e1dc8387078e 0x16a087c3bd0f75 0x1c4030803f031a)))) (q (q (q (w 0x42c2b0403f8566 0x1c606e822e80c3 0x68a06ec3b90565 0x10b4182408f811e) (w 0xf4c084406780ce 0x7f40ca80fc8213 0x99c1a985a31012 0x2e601280b881fb)) (q (w 0x152c2b085950ac5 0x42e030855102ca 0x1eec0bd84830039 0x761c483c7039a) (w 0x8c00680c900b1 0x304168801d076a 0x19ac3a98541011e 0x1842a880090712))) (q (q (w 0x18cc01e401d8ac2 0xac03382d900ee 0xbac3dd82a500c6 0x324060806903c2) (w 0x155c2ae87f30a82 0x8c311800c8047 0xe2433580eb0aae 0x42c00e82670012)) (q (w 0x7603085510ac2 0x152c04f847101f9 0x159a011c10b003a 0x119405b8735075e) (w 0x8c41583390ef2 0x242ae861f0742 0x742a58267013e 0x158408580610aa2)))))) (q (q (q (q (q (w 0x134c40e8106803b 0x2cc15c87148047 0x24c14d80d70bbe 0x15c1c1871d0f66) (w 0x1d1c05a802e8057 0x8bc13c836a805f 0x21c023403d8aca 0xdfc19786ac808f)) (q (w 0x1661dc83831016 0x18626486950961 0xdc272851505b5 0x99412f8020806f) (w 0x7642d38511061e 0x1502010c08707a6 0x86061802101ba 0x5fc2a584451009))) (q (q (w 0x2cc1dc80230c56 0x1444187874704be 0x6142a5402380a6 0x19ac01840639012) (w 0xc61c1834304b6 0xbe41d38509084d 0x22c19d835b07be 0xc42a588050542)) (q (w 0x13402980230a82 0x158c2ae80210aae 0x27c38e854a8043 0x8601080238126) (w 0x6142ab80470a95 0x99c0d0854100c6 0x17ea010c55d0042 0xe02018c2a30226)))) (q (q (q (w 0xf40be8453080a 0xee408182790e16 0x2e201ec0dd07a6 0xf42b1847104ce) (w 0xc42ab802f0a82 0x1642a5800501aa 0x15c06b81cf0166 0x117c01080e90046)) (q (w 0x36a002c55d003a 0x4340848557004a 0x15741a981fd083e 0x74000856304ce) (w 0x155c1ee82da8043 0xc0c02881090c2e 0x43401c87c30272 0x2f41d286130006))) (q (q (w 0x42b182670aba 0x8404a809b0126 0xe0028551003a 0x17e405f803305a5) (w 0x108c005855703ae 0x9f417c82811042 0x20c32b81730952 0x99c2ae845f08e2)) (q (w 0x742a880010ac6 0x154401080030a82 0x14340b34003800a 0x29c014848f0202) (w 0x184283400b8f46 0xd417c8425016e 0x3dc0e7835301ae 0x2e00580571056))))) (q (q (q (q (w 0x5cc41082f90501 0x99c041865701de 0x158c00180570016 0x7400285510002) (w 0xbc4138856e8007 0xb7c1ac835b057a 0xf9c00b854b05b6 0x1eec26986ff1016)) (q (w 0xef4132825f0d22 0x76437e8511050a 0x1600185510046 0x15041dc810f007d) (w 0xc2a883f7000a 0x152c04f80fc8017 0x11c41dc83c90706 0x154400585630952))) (q (q (w 0x19c2005c01d08be 0x1cc32685910362 0xafc020880d02e2 0x122c07c40178032) (w 0x1f5401b844d0202 0xb8c04d80f31062 0x20340b8801709ca 0x5e3d282bf0082)) (q (w 0x2c00080130ac6 0x1b3a005c01d0006 0x2cc06e85570092 0x8c0e780d7006a) (w 0x142a880e90a82 0xc1fb845f0002 0x60058057003a 0x187c17c80d909e9)))) (q (q (q (w 0x73c00c8353006a 0x1542002c04304ce 0x27c2a58185002e 0x158c0218541000a) (w 0x6001800b0002 0x462001c6330da5 0x1621c813d050e 0x2e1d183a10089)) (q (w 0x158a00bc31504e1 0x1a00cc0e70682 0x642b0401d8002 0x17f405781968033) (w 0x642b180010326 0x4ec06985a68033 0x97413080e10556 0x19c43f980a30292))) (q (q (w 0x86000828508e2 0x8e00080750aa1 0x86c0ef82c100a9 0x1cdc3a286930292) (w 0x2f42388491050a 0x82012c0230032 0x643d1809300be 0x1c2a080250046)) (q (w 0x3fc2e740078002 0xbf200cc0010cae 0x1f405640218c1a 0x25a011c001000e) (w 0x404c40258002 0xbe00080a48053 0x232018c0010159 0x405d40338002)))))))) (q (q (q (q (q (q (w 0xde00080de806b 0x41201cc00101f5 0x4090403d8002 0x1060008122807f) (w 0x4c2021c0010109 0x40a240458002 0x1260008150808f 0xb2026c0010141)) (q (w 0x409b402d8002 0x14e00080f480a3 0x3a02ac00101e1 0x4062400f8002) (w 0x17e000809c80b3 0x33a030c00100f1 0x400840638002 0x5cc0a181888003))) (q (q (w 0x6a2008c30d01c6 0x15ac338826104d2 0x402e40678146 0x85410d844d03be) (w 0x180c36a86b08003 0xa140a0821b0166 0x11dc1c784a280bb 0xfe40e884d880e7)) (q (w 0x111414e4075886e 0x1d425084a50886 0x2c00c407580e6 0x6614280070a96) (w 0x135427a84e9003d 0xbf200fc149090a 0x1eb4138407781a2 0x169c10d844d01a2)))) (q (q (q (w 0x18341d1827080f3 0x4ec21d85130042 0x6440004021827e 0x840b6816b0d36) (w 0x15c0ad86710ad6 0x1ac415e80008043 0x1f9c0c881ad0282 0x152000c37300ae)) (q (w 0x11c017802708b2 0x9e01c8059000e 0x115c24b83b30965 0x9c02881e308a2) (w 0x642b18039077a 0x1c1dc805906ce 0x24403d80508033 0x24c00b40278152))) (q (q (w 0x11bc017858d0e6e 0xbb421484970d12 0x1d403b40178072 0x75c2d38745028e) (w 0x92023c28506ce 0xc1c023802f004e 0xe41de801705d6 0x152c02c83670ac6)) (q (w 0x7a00bc019000e 0x1f0400883a30d6a 0x19c42b580d90292 0xd9c1eb801708e2) (w 0x1c2a583f7050a 0xdcc08680228023 0x1dfc07285630072 0xa141eb845f0002))))) (q (q (q (q (w 0x61fb80070a96 0x42b0838700b9 0x21c00c40018022 0x1ea008c0010aba) (w 0x1ff400681cb0cc2 0xf4c011810d006e 0x14422d8740802f 0x1d0200cc031004a)) (q (w 0xfa4006849708a6 0xfc00b8019006e 0x842b183bd0072 0x241dc80110efe) (w 0xf5c14280010aba 0x61b380070a96 0x158400481790ab9 0x1c008c54b0026))) (q (q (w 0x62a080010aa2 0x1d12003c0690ad9 0x98412484bd00fe 0x4e2c882e303be) (w 0x34065800700d5 0xef401c87bb00a6 0x1e1dc803f00b6 0xb1a000c01d0001)) (q (w 0x136427c85c709be 0x163439b83150762 0xa8414280730336 0x6612e8040802f) (w 0x8b400680290c65 0x17c01a80cd007e 0xa14005401f80c6 0x6600c85f68017)))) (q (q (q (w 0x5041bd80b30435 0x8e01d85608043 0x1e2012c0010aad 0x9ec18a82850366) (w 0x1782013c4710e6e 0x169c10d81110d0a 0xf3c0a08005022e 0xe540444005850a)) (q (w 0x19c138833b079e 0xc5401386b30026 0x11c40a486710ad6 0x196a013c285004a) (w 0x2cc227837f0426 0x1b4009815f0726 0xc541d583cf01b2 0x11c40a486710ad6))) (q (q (w 0x152c1c18025050a 0x2cc3154013804e 0x9c2a58013009e 0xa14012856b0756) (w 0x11405883d48027 0x341a580c707d6 0x17c03180610086 0x1712013c001006a)) (q (w 0x18401380030156 0x1c2a84003806a 0x158c2a880030ac6 0xe400b80408007) (w 0xac2a582a1000a 0x154422f85410efe 0x740018563004a 0x1600e85408007)))))) (q (q (q (q (w 0xe2a880030026 0x1504150800b0031 0x152c012800f003e 0xe1c00a856301ce) (w 0x154400185610772 0x6c1bb856c800f 0x12c037800d065a 0xd243dd81cd05d6)) (q (w 0xa143468021086a 0x94004855d0a82 0x15841dc83870102 0x2e00385510006) (w 0x1c00580ed0091 0xc2b083870012 0x13a001c0010aa2 0xc05e82850936))) (q (q (w 0x1c40284007804a 0xa8423280028017 0x1c002400d804a 0x574003c0030046) (w 0x1fcc2ae40138002 0x5600180070012 0xd9401680650e79 0xe2400a800f0066)) (q (w 0x400380130ac6 0xc0088001800a 0x2cc005803c800b 0x242ae800d0ef2) (w 0x142a0804d006a 0xc000854b000e 0x0 0x0)))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h16 h28 h32 h36 h44 h52 h56 h58 h59 h63 h64 h79 h100 h110 h112 h120 h122 h123 h127 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u80 := (R u16 Z777 16)
  have u14 := (R u32 (R u16 (R u12 Z789 12) 16) 32)
  have u8 := (R u32 (R u16 (R u12 Z794 12) 16) 32)
  have u48 := (R u32 (R u16 (R u12 Z796 12) 16) 32)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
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
  have u72 := (R (R (R Z3914 u8 8) u56 56) u120 120)
  have u78 := (R (R (R Z3957 u14 14) u56 56) u120 120)
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2678354 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1325,(R (R (R Z2619 u52 52) u59 59) u179 179),(R u1 Z3 1)⟩,⟨(R Z429 u137 137),(R u63 (R u32 Z1557 32) 63),(R (R Z3155 u117 117) u127 127),(R Z429 u137 137)⟩,⟨(R (R u79 Z771 79) u80 80),(R u101 Z1938 101),Z3773,(R (R u79 Z771 79) u80 80)⟩,⟨(R u21 Z1044 21),(R Z2222 u123 123),(R u21 Z1044 21),(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z65 65),Z1373,Z2770,(R u65 Z65 65)⟩,⟨Z479,(R u36 Z1726 36),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),Z479⟩,⟨(R Z908 u17 17),(R u101 Z1988 101),Z4024,(R Z908 u17 17)⟩,⟨(R u85 Z1109 85),Z2335,(R u85 Z1109 85),(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1446 u76 76) u96 96),(R (R (R Z2856 u117 117) u120 120) u127 127),(R u65 Z126 65)⟩,⟨Z532,(R u36 Z1774 36),Z3491,Z532⟩,⟨Z945,(R u57 Z2080 57),(R (R Z4061 u56 56) u120 120),Z945⟩,⟨(R u85 Z1167 85),(R u112 Z2467 112),(R u85 Z1167 85),(R u85 Z1167 85)⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),(R u32 Z1504 32),Z3096,(R u78 (R u72 Z287 72) 78)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u37 Z1875 37),Z3661,(R u79 (R u78 Z648 78) 79)⟩,⟨(R Z985 u81 81),(R Z2167 u122 122),(R (R Z4162 u56 56) u120 120),(R Z985 u81 81)⟩,⟨(R u57 Z1251 57),(R (R (R Z2563 u52 52) u58 58) u178 178),(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1337 u122 122),(R Z2642 u123 123),(R u65 Z21 65)⟩,⟨(R u65 Z446 65),(R u63 Z1566 63),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u65 Z446 65)⟩,⟨(R (R u79 Z775 79) u80 80),(R u37 Z1959 37),Z3814,(R (R u79 Z775 79) u80 80)⟩,⟨(R u85 Z1062 85),(R u112 Z2261 112),(R u85 Z1062 85),(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z69 65),Z1384,Z2796,(R u65 Z69 65)⟩,⟨(R u78 Z502 78),Z1732,(R (R (R Z3312 u96 96) u120 120) u127 127),(R u78 Z502 78)⟩,⟨Z923,(R u101 Z1998 101),Z4031,Z923⟩,⟨Z1129,(R Z2354 u14 14),Z1129,Z1129⟩⟩,⟨⟨(R u65 Z130 65),(R Z1470 u157 157),(R u57 Z2926 57),(R u65 Z130 65)⟩,⟨(R u79 Z555 79),Z1808,Z3501,(R u79 Z555 79)⟩,⟨(R Z957 u17 17),(R u121 Z2102 121),Z4116,(R Z957 u17 17)⟩,⟨Z1180,(R u112 (R (R Z2484 u80 80) u110 110) 112),Z1180,Z1180⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),(R u32 Z1515 32),(R (R Z3100 u122 122) u123 123),(R u79 (R u72 Z331 72) 79)⟩,⟨(R u78 Z705 78),(R u101 Z1895 101),Z3668,(R u78 Z705 78)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2181,(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R u121 Z1271 121),Z2580,(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1341,Z2675,(R u1 Z37 1)⟩,⟨Z455,(R (R Z1601 u96 96) u127 127),(R (R Z3205 u110 110) u122 122),Z455⟩,⟨Z896,(R u37 Z1970 37),Z3823,Z896⟩,⟨(R u21 Z1077 21),(R u37 Z2284 37),(R u21 Z1077 21),(R u21 Z1077 21)⟩⟩,⟨⟨(R u1 Z90 1),(R Z1392 u123 123),(R (R Z2802 u117 117) u120 120),(R u1 Z90 1)⟩,⟨(R Z509 u76 76),Z1757,Z3321,(R Z509 u76 76)⟩,⟨Z927,(R (R (R Z2035 u8 8) u48 48) u56 56),Z4042,Z927⟩,⟨(R u21 Z1140 21),(R (R Z2404 u15 15) u48 48),(R u21 Z1140 21),(R u21 Z1140 21)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u85 Z1482 85),(R u121 Z2939 121),(R u36 (R u12 Z150 12) 36)⟩,⟨(R u16 (R u12 Z566 12) 16),(R (R Z1812 u97 97) u100 100),Z3519,(R u16 (R u12 Z566 12) 16)⟩,⟨Z969,Z2117,(R (R Z4129 u56 56) u120 120),Z969⟩,⟨(R u72 Z1214 72),(R (R (R Z2511 u17 17) u33 33) u53 53),(R u72 Z1214 72),(R u72 Z1214 72)⟩⟩,⟨⟨(R u79 Z344 79),(R u78 Z1536 78),(R u63 (R u57 Z3106 57) 63),(R u79 Z344 79)⟩,⟨(R (R (R u78 Z720 78) u80 80) u110 110),(R u37 Z1907 37),Z3746,(R (R (R u78 Z720 78) u80 80) u110 110)⟩,⟨Z1017,(R (R (R Z2194 u44 44) u59 59) u171 171),Z1017,Z1017⟩,⟨Z1288,(R Z2591 u122 122),Z1288,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R Z2696 u100 100) u120 120),(R u1 Z45 1)⟩,⟨Z469,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R Z3210 u110 110) u122 122),Z469⟩,⟨Z900,(R Z1983 u167 167),Z3868,Z900⟩,⟨(R u85 Z1104 85),(R u101 Z2316 101),(R u85 Z1104 85),(R u85 Z1104 85)⟩⟩,⟨⟨(R u1 Z104 1),Z1429,(R u63 Z2824 63),(R u1 Z104 1)⟩,⟨(R u12 Z520 12),Z1765,Z3328,(R u12 Z520 12)⟩,⟨Z936,(R u57 Z2067 57),Z4048,Z936⟩,⟨(R u85 Z1157 85),(R u112 (R u79 Z2415 79) 112),(R u85 Z1157 85),(R u85 Z1157 85)⟩⟩,⟨⟨(R u72 Z173 72),(R u85 Z1493 85),(R u121 Z2943 121),(R u72 Z173 72)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z3560,(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨Z980,(R (R (R Z2141 u44 44) u58 58) u170 170),Z4145,Z980⟩,⟨(R u57 Z1239 57),Z2547,(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),(R u78 Z1546 78),(R u63 (R u57 Z3118 57) 63),(R (R u72 Z403 72) u80 80)⟩,⟨(R u79 Z763 79),(R u37 Z1913 37),Z3754,(R u79 Z763 79)⟩,⟨Z1037,(R Z2217 u123 123),Z1037,Z1037⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2613,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1326,Z2627,(R u1 Z9 1)⟩,⟨(R u65 Z434 65),(R u32 Z1558 32),Z3158,(R u65 Z434 65)⟩,⟨(R (R u79 Z772 79) u80 80),(R u101 Z1941 101),Z3774,(R (R u79 Z772 79) u80 80)⟩,⟨(R u21 Z1046 21),(R u112 Z2250 112),(R u21 Z1046 21),(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z66 65),Z1375,Z2771,(R u65 Z66 65)⟩,⟨(R u78 Z491 78),(R u36 Z1727 36),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),(R u78 Z491 78)⟩,⟨Z920,(R u101 Z1995 101),Z4026,Z920⟩,⟨(R u85 Z1111 85),Z2346,(R u85 Z1111 85),(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1449 21),(R u57 Z2923 57),(R u65 Z127 65)⟩,⟨(R u79 Z550 79),Z1782,Z3495,(R u79 Z550 79)⟩,⟨Z946,(R u121 Z2093 121),Z4062,Z946⟩,⟨(R u85 Z1168 85),(R u112 Z2469 112),(R u85 Z1168 85),(R u85 Z1168 85)⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),Z1507,Z3097,(R u78 (R u72 Z288 72) 78)⟩,⟨(R u78 Z651 78),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3663,(R u78 Z651 78)⟩,⟨Z989,(R (R Z2168 u110 110) u122 122),(R (R Z4163 u56 56) u120 120),Z989⟩,⟨(R Z1256 u17 17),(R (R (R Z2565 u52 52) u58 58) u178 178),(R Z1256 u17 17),(R Z1256 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1338 u122 122),(R Z2644 u123 123),(R u65 Z25 65)⟩,⟨(R u65 Z447 65),(R u63 Z1571 63),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u65 Z447 65)⟩,⟨(R u79 Z776 79),(R u37 Z1960 37),Z3816,(R u79 Z776 79)⟩,⟨(R u85 Z1066 85),(R (R Z2273 u76 76) u100 100),(R u85 Z1066 85),(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1389 u123 123),Z2797,(R u65 Z70 65)⟩,⟨(R u78 Z503 78),(R Z1737 u33 33),Z3317,(R u78 Z503 78)⟩,⟨Z924,(R u101 Z2000 101),Z4032,Z924⟩,⟨(R u21 Z1130 21),Z2382,(R u21 Z1130 21),(R u21 Z1130 21)⟩⟩,⟨⟨Z139,(R u85 Z1475 85),(R u57 Z2927 57),Z139⟩,⟨(R u79 Z556 79),Z1809,Z3505,(R u79 Z556 79)⟩,⟨(R Z959 u17 17),(R u121 Z2106 121),(R (R Z4120 u56 56) u120 120),(R Z959 u17 17)⟩,⟨Z1182,(R u112 (R (R Z2485 u80 80) u110 110) 112),Z1182,Z1182⟩⟩,⟨⟨(R u72 Z333 72),Z1518,(R (R Z3101 u122 122) u123 123),(R u72 Z333 72)⟩,⟨(R u78 Z714 78),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3670,(R u78 Z714 78)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2188,(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨(R u121 Z1274 121),Z2586,(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1355,Z2677,(R u1 Z39 1)⟩,⟨Z459,(R u32 (R u16 Z1609 16) 32),(R Z3206 u122 122),Z459⟩,⟨Z897,(R u37 Z1971 37),Z3825,Z897⟩,⟨(R u21 Z1080 21),(R u37 Z2287 37),(R u21 Z1080 21),(R u21 Z1080 21)⟩⟩,⟨⟨(R u1 Z91 1),(R Z1393 u123 123),(R (R Z2803 u117 117) u120 120),(R u1 Z91 1)⟩,⟨Z512,Z1758,Z3322,Z512⟩,⟨Z929,(R u112 (R u72 Z2046 72) 112),Z4043,Z929⟩,⟨(R u21 Z1142 21),(R u112 Z2409 112),(R u21 Z1142 21),(R u21 Z1142 21)⟩⟩,⟨⟨(R u12 Z155 12),(R u85 Z1487 85),(R u121 Z2940 121),(R u12 Z155 12)⟩,⟨(R u12 Z567 12),(R (R Z1813 u97 97) u100 100),Z3521,(R u12 Z567 12)⟩,⟨Z970,Z2135,Z4130,Z970⟩,⟨(R u72 Z1220 72),(R u121 Z2516 121),(R u72 Z1220 72),(R u72 Z1220 72)⟩⟩,⟨⟨(R u72 Z392 72),(R u78 Z1543 78),(R u57 Z3111 57),(R u72 Z392 72)⟩,⟨(R (R (R u78 Z721 78) u80 80) u110 110),(R u37 Z1908 37),Z3747,(R (R (R u78 Z721 78) u80 80) u110 110)⟩,⟨Z1021,(R (R (R Z2195 u44 44) u59 59) u171 171),Z1021,Z1021⟩,⟨Z1293,(R Z2592 u122 122),Z1293,Z1293⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R Z2698 u100 100) u120 120),(R u65 Z62 65)⟩,⟨(R u12 Z473 12),Z1712,(R u63 Z3227 63),(R u12 Z473 12)⟩,⟨Z901,(R u101 Z1985 101),Z4017,Z901⟩,⟨(R u85 Z1106 85),(R u101 Z2320 101),(R u85 Z1106 85),(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1435,(R (R Z2829 u53 53) u56 56),(R u65 Z116 65)⟩,⟨(R u12 Z521 12),(R u36 Z1770 36),Z3447,(R u12 Z521 12)⟩,⟨Z941,(R u57 Z2070 57),Z4054,Z941⟩,⟨(R u85 Z1158 85),(R u112 (R u79 Z2417 79) 112),(R u85 Z1158 85),(R u85 Z1158 85)⟩⟩,⟨⟨(R u72 Z179 72),Z1496,(R u121 Z2944 121),(R u72 Z179 72)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z3613,(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨Z981,(R (R (R Z2143 u44 44) u58 58) u170 170),Z4146,Z981⟩,⟨(R u57 Z1242 57),Z2551,(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),(R Z1548 u96 96),(R u121 Z3137 121),(R (R u72 Z404 72) u80 80)⟩,⟨(R u79 Z764 79),(R u101 Z1932 101),Z3755,(R u79 Z764 79)⟩,⟨Z1038,(R Z2219 u123 123),Z1038,Z1038⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2615 u52 52) u59 59) u179 179),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1328,Z2630,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u65 Z437 65),(R u63 (R u32 Z1560 32) 63),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u65 Z437 65)⟩,⟨(R (R u79 Z773 79) u80 80),(R Z1957 u110 110),Z3810,(R (R u79 Z773 79) u80 80)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2252,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u65 Z67 65),Z1378,(R (R Z2776 u53 53) u56 56),(R u65 Z67 65)⟩,⟨(R u78 Z492 78),(R u36 Z1728 36),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u78 Z492 78)⟩,⟨Z921,(R u101 Z1996 101),Z4027,Z921⟩,⟨(R u85 Z1112 85),(R (R Z2351 u14 14) u48 48),(R u85 Z1112 85),(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1452 21),(R u57 Z2924 57),(R u65 Z128 65)⟩,⟨(R u79 Z551 79),Z1785,Z3496,(R u79 Z551 79)⟩,⟨Z954,(R u121 Z2096 121),Z4063,Z954⟩,⟨(R u85 Z1170 85),(R u112 Z2478 112),(R u85 Z1170 85),(R u85 Z1170 85)⟩⟩,⟨⟨(R u78 Z290 78),(R u32 Z1511 32),Z3098,(R u78 Z290 78)⟩,⟨(R u78 Z702 78),(R u101 Z1889 101),Z3665,(R u78 Z702 78)⟩,⟨Z990,(R (R Z2169 u110 110) u122 122),Z4165,Z990⟩,⟨(R u121 Z1265 121),(R (R (R Z2567 u52 52) u58 58) u178 178),(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R Z1339 u122 122),(R Z2645 u123 123),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u65 Z449 65),(R u79 Z1591 79),Z3193,(R u65 Z449 65)⟩,⟨Z883,(R u37 Z1961 37),Z3817,Z883⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2276,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1390 u123 123),Z2798,(R u65 Z71 65)⟩,⟨(R u78 Z504 78),Z1755,Z3318,(R u78 Z504 78)⟩,⟨Z925,Z2009,Z4034,Z925⟩,⟨(R u21 Z1131 21),(R u63 Z2394 63),(R u21 Z1131 21),(R u21 Z1131 21)⟩⟩,⟨⟨Z141,(R u85 Z1478 85),(R u57 Z2928 57),Z141⟩,⟨(R u79 Z557 79),Z1810,Z3506,(R u79 Z557 79)⟩,⟨(R Z962 u17 17),(R u121 Z2109 121),Z4121,(R Z962 u17 17)⟩,⟨(R u32 Z1187 32),(R u112 (R (R Z2487 u80 80) u110 110) 112),(R u32 Z1187 32),(R u32 Z1187 32)⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),(R u78 Z1532 78),(R (R Z3102 u122 122) u123 123),(R u79 (R u72 Z334 72) 79)⟩,⟨(R (R u78 Z718 78) u80 80),Z1905,Z3689,(R (R u78 Z718 78) u80 80)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R u121 Z1277 121),(R Z2588 u122 122),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2682,(R u1 Z43 1)⟩,⟨(R u12 Z462 12),(R u32 (R u16 Z1614 16) 32),(R (R Z3207 u110 110) u122 122),(R u12 Z462 12)⟩,⟨Z898,(R u37 Z1972 37),Z3854,Z898⟩,⟨(R u21 Z1083 21),(R u37 Z2290 37),(R u21 Z1083 21),(R u21 Z1083 21)⟩⟩,⟨⟨(R u1 Z102 1),Z1422,Z2806,(R u1 Z102 1)⟩,⟨(R u12 Z515 12),(R (R Z1760 u97 97) u100 100),Z3325,(R u12 Z515 12)⟩,⟨(R Z930 u81 81),(R u112 (R u72 Z2052 72) 112),(R (R Z4046 u56 56) u120 120),(R Z930 u81 81)⟩,⟨(R u21 Z1144 21),(R u112 (R u79 Z2412 79) 112),(R u21 Z1144 21),(R u21 Z1144 21)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u85 Z1488 85),(R u121 Z2941 121),(R u36 (R u12 Z156 12) 36)⟩,⟨(R u16 (R u12 Z576 12) 16),(R (R Z1814 u97 97) u100 100),Z3524,(R u16 (R u12 Z576 12) 16)⟩,⟨Z971,(R (R (R Z2138 u44 44) u58 58) u170 170),Z4141,Z971⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R (R Z2537 u81 81) u97 97) u117 117),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z1544,(R u57 Z3112 57),(R (R u72 Z400 72) u80 80)⟩,⟨(R (R (R u78 Z723 78) u80 80) u110 110),(R u37 Z1910 37),Z3749,(R (R (R u78 Z723 78) u80 80) u110 110)⟩,⟨Z1033,Z2205,Z1033,Z1033⟩,⟨Z1296,(R Z2593 u122 122),Z1296,Z1296⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1369,(R (R Z2699 u100 100) u120 120),(R u65 Z63 65)⟩,⟨(R u12 Z474 12),(R u36 Z1723 36),(R u63 Z3231 63),(R u12 Z474 12)⟩,⟨Z903,(R u101 Z1986 101),Z4018,Z903⟩,⟨(R u85 Z1107 85),(R u101 Z2322 101),(R u85 Z1107 85),(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1441 u76 76) u96 96),Z2851,(R u65 Z117 65)⟩,⟨(R u12 Z522 12),(R u36 Z1771 36),Z3449,(R u12 Z522 12)⟩,⟨Z943,(R u57 Z2074 57),Z4057,Z943⟩,⟨(R u85 Z1159 85),(R u79 Z2421 79),(R u85 Z1159 85),(R u85 Z1159 85)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1500,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R Z191 u76 76) u100 100)⟩,⟨(R u79 (R u78 Z645 78) 79),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z3632,(R u79 (R u78 Z645 78) 79)⟩,⟨Z982,(R (R Z2164 u110 110) u122 122),(R (R Z4150 u56 56) u120 120),Z982⟩,⟨(R u57 Z1245 57),Z2560,(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨(R (R u72 Z405 72) u80 80),Z1553,(R u121 Z3138 121),(R (R u72 Z405 72) u80 80)⟩,⟨(R u79 Z765 79),(R u101 Z1934 101),Z3756,(R u79 Z765 79)⟩,⟨Z1039,(R Z2220 u123 123),Z1039,Z1039⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2616 u52 52) u59 59) u179 179),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1336 u122 122),(R Z2641 u123 123),(R u65 Z19 65)⟩,⟨(R u65 Z441 65),(R u63 (R u32 Z1562 32) 63),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u65 Z441 65)⟩,⟨(R (R u79 Z774 79) u80 80),Z1958,Z3813,(R (R u79 Z774 79) u80 80)⟩,⟨(R u85 Z1060 85),(R u112 Z2255 112),(R u85 Z1060 85),(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z68 65),Z1381,(R (R Z2777 u53 53) u56 56),(R u65 Z68 65)⟩,⟨Z495,Z1729,(R u112 Z3302 112),Z495⟩,⟨Z922,(R u101 Z1997 101),(R (R Z4030 u56 56) u120 120),Z922⟩,⟨Z1128,(R (R Z2353 u14 14) u48 48),Z1128,Z1128⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1458 21),(R u57 Z2925 57),(R u65 Z129 65)⟩,⟨Z554,(R Z1791 u33 33),Z3500,Z554⟩,⟨Z956,(R u121 Z2100 121),Z4114,Z956⟩,⟨(R u85 Z1171 85),(R u112 (R (R Z2483 u80 80) u110 110) 112),(R u85 Z1171 85),(R u85 Z1171 85)⟩⟩,⟨⟨(R u78 Z293 78),(R u32 Z1513 32),(R (R Z3099 u122 122) u123 123),(R u78 Z293 78)⟩,⟨(R u78 Z703 78),(R u101 Z1891 101),Z3666,(R u78 Z703 78)⟩,⟨Z992,Z2170,Z992,Z992⟩,⟨(R u121 Z1268 121),Z2579,(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨Z35,(R Z1340 u122 122),(R Z2646 u123 123),Z35⟩,⟨(R u65 Z450 65),(R u79 Z1596 79),Z3199,(R u65 Z450 65)⟩,⟨Z894,(R u37 Z1969 37),Z3820,Z894⟩,⟨Z1076,(R u37 Z2278 37),Z1076,Z1076⟩⟩,⟨⟨Z88,(R Z1391 u123 123),Z2799,Z88⟩,⟨Z505,Z1756,Z3319,Z505⟩,⟨Z926,Z2011,Z4039,Z926⟩,⟨(R u21 Z1133 21),(R u63 Z2399 63),(R u21 Z1133 21),(R u21 Z1133 21)⟩⟩,⟨⟨(R u12 Z149 12),(R u85 Z1481 85),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u12 Z149 12)⟩,⟨Z558,Z1811,Z3517,Z558⟩,⟨Z967,(R Z2112 u97 97),Z4125,Z967⟩,⟨(R u32 Z1193 32),(R u57 Z2490 57),(R u32 Z1193 32),(R u32 Z1193 32)⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),Z1533,Z3105,(R u79 (R u72 Z335 72) 79)⟩,⟨(R (R (R u78 Z719 78) u80 80) u110 110),(R u37 Z1906 37),Z3742,(R (R (R u78 Z719 78) u80 80) u110 110)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨(R Z1282 u81 81),(R Z2589 u122 122),(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2688,(R u1 Z44 1)⟩,⟨(R u12 Z463 12),(R u32 (R u16 Z1620 16) 32),(R (R Z3209 u110 110) u122 122),(R u12 Z463 12)⟩,⟨Z899,(R u37 Z1974 37),Z3866,Z899⟩,⟨(R u85 Z1103 85),(R u101 Z2313 101),(R u85 Z1103 85),(R u85 Z1103 85)⟩⟩,⟨⟨(R u1 Z103 1),Z1424,(R u63 Z2823 63),(R u1 Z103 1)⟩,⟨(R u12 Z516 12),(R (R Z1761 u97 97) u100 100),Z3327,(R u12 Z516 12)⟩,⟨(R Z932 u81 81),Z2064,Z4047,(R Z932 u81 81)⟩,⟨(R u85 Z1156 85),(R u112 Z2413 112),(R u85 Z1156 85),(R u85 Z1156 85)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u85 Z1490 85),(R u121 Z2942 121),(R u36 (R u12 Z161 12) 36)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u36 Z1822 36),Z3525,(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨Z972,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z4144 u56 56) u120 120),Z972⟩,⟨Z1235,Z2541,Z1235,Z1235⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R u78 Z1545 78),(R u63 (R u57 Z3117 57) 63),(R (R u72 Z401 72) u80 80)⟩,⟨(R u79 Z761 79),(R u37 Z1911 37),Z3752,(R u79 Z761 79)⟩,⟨Z1035,Z2211,Z1035,Z1035⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2594,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1372,Z2753,(R u65 Z64 65)⟩,⟨(R u12 Z475 12),(R u36 Z1725 36),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),(R u12 Z475 12)⟩,⟨(R Z906 u17 17),(R u101 Z1987 101),Z4023,(R Z906 u17 17)⟩,⟨(R u85 Z1108 85),(R Z2325 u110 110),(R u85 Z1108 85),(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1445 u76 76) u96 96),(R (R (R Z2854 u117 117) u120 120) u127 127),(R u65 Z118 65)⟩,⟨Z528,(R u36 Z1773 36),Z3488,Z528⟩,⟨Z944,(R u57 Z2076 57),Z4058,Z944⟩,⟨(R u85 Z1166 85),(R u79 Z2426 79),(R u85 Z1166 85),(R u85 Z1166 85)⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),(R u32 Z1501 32),Z3052,(R u78 (R u72 Z284 72) 78)⟩,⟨(R u79 (R u78 Z647 78) 79),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z3647,(R u79 (R u78 Z647 78) 79)⟩,⟨(R Z983 u81 81),(R (R Z2166 u110 110) u122 122),Z4152,(R Z983 u81 81)⟩,⟨(R u57 Z1248 57),(R (R (R Z2562 u52 52) u58 58) u178 178),(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨(R u1 Z417 1),(R u32 Z1554 32),(R u121 Z3150 121),(R u1 Z417 1)⟩,⟨(R u79 Z768 79),(R u101 Z1937 101),Z3757,(R u79 Z768 79)⟩,⟨Z1041,(R Z2221 u123 123),Z1041,Z1041⟩,⟨Z1316,(R (R (R Z2618 u52 52) u59 59) u179 179),Z1316,Z1316⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
