import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2704272 : Store4 := (node (node (node (node (node (lf 57349) (lf 16040452263) (lf 6376087579) (lf 141304291786976)) (node (lf 13758472325) (lf 135802505322663) (lf 194620404039779) (lf 3178845)) (node (lf 10403094669) (lf 4161241136) (lf 1957999) (lf 139653412798566)) (node (lf 56628003266567) (lf 7449862223) (lf 1859795) (lf 56628003266567))) (node (node (lf 10000343173) (lf 7583703057) (lf 16980386013) (lf 3277077)) (node (lf 7674638247921714299016) (lf 8254906427) (lf 9003074085041038983332) (lf 3244399)) (node (lf 14966546575) (lf 6912794631) (lf 140203773452495) (lf 14966546575)) (node (lf 1384489) (lf 6510223437) (lf 8389615675) (lf 1384489))) (node (node (lf 11208302727) (lf 3959873587) (lf 123710025162959) (lf 3309863)) (node (lf 1243022085866012676) (lf 8389107757) (lf 9076870067985174806694) (lf 1376296)) (node (lf 15100813457) (lf 5369282568) (lf 62129789599792) (lf 15100813457)) (node (lf 12483674284) (lf 1080987069898670284) (lf 68726725247036) (lf 12483674284))) (node (node (lf 2751537157) (lf 6936804533563976614036) (lf 53332622934096) (lf 3293509)) (node (lf 12282159239) (lf 8523341871) (lf 59930162339885) (lf 139650191573046)) (node (lf 125905692598437) (lf 14027432133) (lf 811091) (lf 125905692598437)) (node (lf 8707709976289488437388) (lf 119311441649815) (lf 69826371108926) (lf 8707709976289488437388)))) (node (node (node (lf 1106053) (lf 8781505959783715618958) (lf 16846119067) (lf 3195139)) (node (lf 96216999387271) (lf 9076626847213796245654) (lf 55531981545509) (lf 3244383)) (node (lf 14832328845) (lf 1613893) (lf 69826572574799) (lf 14832328845)) (node (lf 10847144912192706764806) (lf 16040730831) (lf 16980549861) (lf 10847144912192706764806))) (node (node (lf 11074117765) (lf 132503030849681) (lf 69825498701915) (lf 3277079)) (node (lf 1543675923) (lf 16845873339) (lf 60480052543558) (lf 3252619)) (node (lf 999887088542466190) (lf 127008023109831) (lf 1144046262788341934) (lf 999887088542466190)) (node (lf 22542538801160) (lf 7584096337) (lf 16980599003) (lf 22542538801160))) (node (node (lf 11208417415) (lf 12550840499) (lf 15101321423) (lf 3244331)) (node (lf 1237015) (lf 139100906021045) (lf 132506789388457) (lf 123157382692916)) (node (lf 29139809902597) (lf 745551) (lf 132507191877809) (lf 29139809902597)) (node (lf 7315267629) (lf 5839151123) (lf 9445872513900345131196) (lf 7315267629))) (node (node (lf 335881) (lf 9002857884217955877012) (lf 123710025179345) (lf 3342663)) (node (lf 2214780949) (lf 12819325111) (lf 139104396091621) (lf 1884262)) (node (lf 99517413499013) (lf 14832738501) (lf 2023669) (lf 99517413499013)) (node (lf 7449485359) (lf 9076798002144061571222) (lf 9445881521099734106334) (lf 7449485359)))) (node (node (node (lf 1089541) (lf 7583703087) (lf 68725987057741) (lf 3293443)) (node (lf 11745222791) (lf 12416630964) (lf 486444291670442020) (lf 3342687)) (node (lf 990895282853200020) (lf 1459221259950268420) (lf 13503521126143398363182) (lf 990895282853200020)) (node (lf 127005338443943) (lf 14966972559) (lf 17114783959) (lf 127005338443943))) (node (node (lf 13221798021) (lf 132503030800529) (lf 69825364451415) (lf 3178789)) (node (lf 10403094675) (lf 16845856923) (lf 131407277777063) (lf 98965710602256)) (node (lf 1318945) (lf 117661570228358) (lf 62129856946257) (lf 1318945)) (node (lf 128105521160329) (lf 101553901350691461298487312) (lf 16846119099) (lf 128105521160329))) (node (node (lf 1122313) (lf 1482805) (lf 17114587355) (lf 3178801)) (node (lf 5838659591) (lf 16980091061) (lf 68727060930661) (lf 138550545711156)) (node (lf 55528894341157) (lf 14631420108) (lf 9445818464107210014896) (lf 55528894341157)) (node (lf 11879686309) (lf 119861130453138) (lf 9445872510601273245884) (lf 11879686309))) (node (node (lf 92368641532038) (lf 34638307581975) (lf 9445746397716005191888) (lf 3260747)) (node (lf 2147663892) (lf 140200551833775) (lf 139104396091565) (lf 123159664394326)) (node (lf 1026915284316102788) (lf 15906480269) (lf 2007219) (lf 1026915284316102788)) (node (lf 4228243471) (lf 1777878) (lf 9445881518900173848766) (lf 4228243471)))) (node (node (node (lf 1409392645) (lf 7583703085) (lf 15101305051) (lf 3244303)) (node (lf 2951695242168969035784) (lf 4228358203) (lf 9003074085041039229092) (lf 3309933)) (node (lf 10403111055) (lf 5839118407) (lf 132507192058063) (lf 10403111055)) (node (lf 127005875364007) (lf 6510223439) (lf 16577650871) (lf 127005875364007))) (node (node (lf 4764803079) (lf 1466419) (lf 12913288357382577635406) (lf 3326245)) (node (lf 7748434236364146507923) (lf 8389107771) (lf 9076870068535266394278) (lf 131951059927056)) (node (lf 6509830161) (lf 5436399625) (lf 62129789829200) (lf 6509830161)) (node (lf 385069) (lf 132506252353741) (lf 68726792364093) (lf 385069))) (node (node (lf 2751537159) (lf 29140413874196) (lf 17114587343) (lf 3277119)) (node (lf 10256777044238822162438) (lf 4228341815) (lf 68727060930605) (lf 125356540198966)) (node (lf 10773348923201055662084) (lf 7315529805) (lf 9445818463007429755056) (lf 10773348923201055662084)) (node (lf 11611185293) (lf 51682885648454) (lf 69826438225983) (lf 11611185293))) (node (node (lf 95117487743109) (lf 34088551759894) (lf 9445746397715736690848) (lf 3293521)) (node (lf 155037179535378) (lf 4228358193) (lf 130307497500845) (lf 126458870415456)) (node (lf 30239321546759) (lf 7449747535) (lf 2023603) (lf 30239321546759)) (node (lf 12819243183) (lf 6241869907) (lf 141304358904033) (lf 12819243183))))) (node (node (node (node (lf 155653) (lf 12819226767) (lf 14832853203) (lf 141304157569248)) (node (lf 1216014781417381894) (lf 7010591510958326464662) (lf 15504023779) (lf 3244381)) (node (lf 12684845205) (lf 4161241120) (lf 69826572574823) (lf 138554572243056)) (node (lf 56628540137479) (lf 7449731087) (lf 1859763) (lf 56628540137479))) (node (node (lf 11074084997) (lf 91882494582086001678942224) (lf 16980353229) (lf 3293461)) (node (lf 7674638256168252850316) (lf 4501284810151336230938) (lf 1892455) (lf 3260783)) (node (lf 14966841499) (lf 56630687948871) (lf 140203773452463) (lf 14966841499)) (node (lf 26940786663461) (lf 7583965261) (lf 8523833435) (lf 26940786663461))) (node (node (lf 13355786375) (lf 3691405331) (lf 140202833862871) (lf 3326247)) (node (lf 12147925139) (lf 68723570810925) (lf 132506789404901) (lf 126455112319016)) (node (lf 1351717) (lf 5369266184) (lf 62129655382064) (lf 1351717)) (node (lf 1417261) (lf 1080978823360118928) (lf 141304224768189) (lf 1417261))) (node (node (lf 2751602697) (lf 9002857885867424759972) (lf 53332622934048) (lf 3342661)) (node (lf 14429642887) (lf 69823216705591) (lf 13429734148748914294828) (lf 1753174)) (node (lf 99517145063557) (lf 14832771277) (lf 811059) (lf 99517145063557)) (node (lf 1433647) (lf 118211661586583) (lf 141304358985967) (lf 1433647)))) (node (node (node (lf 1204357) (lf 1450033) (lf 9224371956933029675162) (lf 3227907)) (node (lf 113809185431687) (lf 9076653869361651826838) (lf 59930162274341) (lf 3277151)) (node (lf 14832607387) (lf 6778626117) (lf 69826572574767) (lf 14832607387)) (node (lf 10847144912193109417990) (lf 16040714439) (lf 16980549813) (lf 10847144912193109417990))) (node (node (lf 13221601413) (lf 97318390276241) (lf 53332690001999) (lf 3293463)) (node (lf 5570207763) (lf 12819325083) (lf 60480052543526) (lf 3187075)) (node (lf 999903581619568790) (lf 118211393151111) (lf 1080995317645164718) (lf 999903581619568790)) (node (lf 26391030841352) (lf 6510223377) (lf 16980598971) (lf 26391030841352))) (node (node (lf 13355901063) (lf 12148170899) (lf 17114603743) (lf 3260715)) (node (lf 3691175955) (lf 16980091067) (lf 131957033582760) (lf 125356405981236)) (node (lf 55528894308389) (lf 181425459019852) (lf 141303419347153) (lf 55528894308389)) (node (lf 4094009381) (lf 1522266157846519826) (lf 9445872513900345000124) (lf 4094009381))) (node (node (lf 92918464454791) (lf 9002857885867424645268) (lf 141302345490649) (lf 3162443)) (node (lf 1543675913) (lf 140200551866551) (lf 132507057823949) (lf 1966192)) (node (lf 125906229502117) (lf 15906480325) (lf 2056437) (lf 125906229502117)) (node (lf 4228243495) (lf 9076770979996205891734) (lf 9445881521099734106302) (lf 4228243495)))) (node (node (node (lf 1409359877) (lf 3288703017) (lf 1567305453124927564) (lf 3318163)) (node (lf 13892968591) (lf 12416630952) (lf 55531914428452) (lf 3309923)) (node (lf 990895282853200012) (lf 125907840311429) (lf 13503584177088541343790) (lf 990895282853200012)) (node (lf 100616656707719) (lf 16040714383) (lf 17114783927) (lf 100616656707719))) (node (node (lf 7231862348606289805445) (lf 1080961229026328744) (lf 69825364418639) (lf 3195173)) (node (lf 14161191059) (lf 9224227824150620029082) (lf 128108608413863) (lf 1179664)) (node (lf 270353) (lf 126457663250566) (lf 62129856946225) (lf 270353)) (node (lf 8560118009301034123428) (lf 132506252353743) (lf 1144052860663316666) (lf 8560118009301034123428))) (node (node (lf 1140924423) (lf 33538661720085) (lf 140202699579599) (lf 3211569)) (node (lf 5838921751) (lf 16980091053) (lf 62129722662989) (lf 139650057355316)) (node (lf 55528357404677) (lf 1679437) (lf 8892402629997261095088) (lf 55528357404677)) (node (lf 12685025453) (lf 1761367) (lf 2089087) (lf 12685025453))) (node (node (lf 92368641532036) (lf 34088551858214) (lf 8302034753247350751392) (lf 3293515)) (node (lf 1476558856) (lf 17114325175) (lf 132507057627309) (lf 126458199326806)) (node (lf 1368103) (lf 8707854109071898083468) (lf 2056439) (lf 1368103)) (node (lf 7449600047) (lf 1835225) (lf 9408965512754617893054) (lf 7449600047)))) (node (node (node (lf 2483200005) (lf 3288670225) (lf 16980353243) (lf 3326223)) (node (lf 114908697059469) (lf 4094124083) (lf 8707908163813707907236) (lf 3342701)) (node (lf 12819062935) (lf 6912860231) (lf 132507192058031) (lf 12819062935)) (node (lf 127005875298439) (lf 7583965263) (lf 2056315) (lf 127005875298439))) (node (node (lf 2617434119) (lf 3691421747) (lf 123710025195735) (lf 3162407)) (node (lf 1220629) (lf 68723570860085) (lf 8781695141208057757862) (lf 138548129792016)) (node (lf 1319057) (lf 5369282628) (lf 62129789829168) (lf 1319057)) (node (lf 483373) (lf 123709085556881) (lf 68727664902236) (lf 483373))) (node (node (lf 1140924421) (lf 32988905898004) (lf 1843297) (lf 3350935)) (node (lf 12282159251) (lf 8523341883) (lf 62129722466349) (lf 126456051843126)) (node (lf 10773348927599370608644) (lf 6241755205) (lf 1007715) (lf 10773348927599370608644)) (node (lf 15906218149) (lf 51682885648406) (lf 69827176546398) (lf 15906218149))) (node (node (lf 11611021453) (lf 105015777091751) (lf 9445746396616225063072) (lf 3162451)) (node (lf 1269907) (lf 4228358177) (lf 139104127393965) (lf 139653010145376)) (node (lf 56628540153895) (lf 6375989319) (lf 2056419) (lf 56628540153895)) (node (lf 16040468655) (lf 8255152219) (lf 141304224686305) (lf 16040468655))))) (node (node (node (node (lf 155655) (lf 16040583343) (lf 14967070931) (lf 3162371)) (node (lf 1216014783430647814) (lf 9076653869361651925158) (lf 15436906723) (lf 3293533)) (node (lf 14832328853) (lf 4161142816) (lf 62129856897103) (lf 139654083887216)) (node (lf 10846928735012546469894) (lf 4058707078566841466894) (lf 1728691) (lf 10846928735012546469894))) (node (node (lf 13221568645) (lf 97318524493969) (lf 1826911) (lf 3162391)) (node (lf 7674638256168252850312) (lf 12819341499) (lf 56631493189671) (lf 3285391)) (node (lf 14966841487) (lf 56630687883271) (lf 131407143362735) (lf 14966841487)) (node (lf 26940786647049) (lf 62128917192781) (lf 8523833403) (lf 26940786647049))) (node (node (lf 11208351879) (lf 11289668611578937106450) (lf 15101321431) (lf 3162411)) (node (lf 12147925125) (lf 11658900734477227950124) (lf 128108608659625) (lf 131952670539816)) (node (lf 29140078370853) (lf 647245) (lf 141303419363565) (lf 29140078370853)) (node (lf 3288703013) (lf 1728595) (lf 139105067180221) (lf 3288703013))) (node (node (lf 139273) (lf 9002857885867424759956) (lf 53332622835744) (lf 3162439)) (node (lf 14429905047) (lf 69823216672815) (lf 13429788193594314162220) (lf 1835104)) (node (lf 125906229469349) (lf 15906513101) (lf 679987) (lf 125906229469349)) (node (lf 3288719399) (lf 9076798002144061571270) (lf 140204578824383) (lf 3288719399)))) (node (node (node (lf 1204359) (lf 3288719401) (lf 1810525) (lf 3252619)) (node (lf 11745239183) (lf 9076653868811560468630) (lf 59380406698052) (lf 3293535)) (node (lf 846764701211852940) (lf 5167947781) (lf 69826438291535) (lf 846764701211852940)) (node (lf 100617059377319) (lf 13893165199) (lf 16443547829) (lf 100617059377319))) (node (node (lf 11074183301) (lf 132503030833321) (lf 69825498701911) (lf 3326231)) (node (lf 5570224147) (lf 16845889723) (lf 56631426072614) (lf 3219847)) (node (lf 999903581619568782) (lf 127007486173319) (lf 1144046262788145326) (lf 999903581619568782)) (node (lf 26391030824968) (lf 7583965201) (lf 17114816731) (lf 26391030824968))) (node (node (lf 13356032135) (lf 12550856883) (lf 140202699612375) (lf 3309867)) (node (lf 5838659603) (lf 12685058221) (lf 131957033566376) (lf 126455917625396)) (node (lf 55528088969221) (lf 1794253) (lf 141303419314353) (lf 55528088969221)) (node (lf 7315234853) (lf 14698602707) (lf 9445872513899808129212) (lf 7315234853))) (node (node (lf 92918464454789) (lf 1499191) (lf 141302345474265) (lf 3195211)) (node (lf 2214780937) (lf 17114325179) (lf 132507057823917) (lf 2064508)) (node (lf 125905692565637) (lf 13758931085) (lf 2007267) (lf 125905692565637)) (node (lf 3154436111) (lf 9076798002144061472918) (lf 9445881521099733975230) (lf 3154436111)))) (node (node (node (lf 2483101701) (lf 62125695672361) (lf 1567320846287716428) (lf 3326211)) (node (lf 927837190414786694) (lf 12416614568) (lf 59380406452260) (lf 3342691)) (node (lf 990895282853150860) (lf 13691822212) (lf 13503584176538181550126) (lf 990895282853150860)) (node (lf 127005875314855) (lf 8781650092566125265038) (lf 16577781975) (lf 127005875314855))) (node (node (lf 1543577607) (lf 1080961229026295952) (lf 12913153249393756520526) (lf 3227941)) (node (lf 14161207443) (lf 1548349) (lf 131407143297191) (lf 125353990062096)) (node (lf 6509830161) (lf 126458200121478) (lf 62129856716849) (lf 6509830161)) (node (lf 8560081976655523119240) (lf 123709085573265) (lf 2072701) (lf 8560081976655523119240))) (node (node (lf 2751537159) (lf 32988906012708) (lf 14967038159) (lf 3227955)) (node (lf 47832446984211) (lf 1135011022429913260) (lf 62129722662957) (lf 1490998)) (node (lf 55528894275589) (lf 5436448837) (lf 9445818464107209818288) (lf 55528894275589)) (node (lf 15906250925) (lf 52232641470535) (lf 69827243663423) (lf 15906250925))) (node (node (lf 1155085) (lf 34088551858198) (lf 9445746397716005191840) (lf 3342667)) (node (lf 2147663880) (lf 17114325167) (lf 139104127590605) (lf 138552827412566)) (node (lf 30239724216359) (lf 5436465223) (lf 2023651) (lf 30239724216359)) (node (lf 4058562945784431820814) (lf 1794139) (lf 141304359002353) (lf 4058562945784431820814)))) (node (node (node (lf 4630683653) (lf 7583703081) (lf 139103322218701) (lf 3178773)) (node (lf 6493974569610265067656) (lf 8254890043) (lf 9003056068993060733092) (lf 3162479)) (node (lf 14966546583) (lf 6912925767) (lf 140203907735759) (lf 14966546583)) (node (lf 819750800968704134) (lf 62128917192783) (lf 8523849851) (lf 819750800968704134))) (node (node (lf 4764917767) (lf 3959857203) (lf 140202833862875) (lf 3211559)) (node (lf 3556941843) (lf 4094074925) (lf 9076843046387410583718) (lf 139647641436176)) (node (lf 1843361) (lf 43985163288584) (lf 508967238280806448) (lf 1843361)) (node (lf 163831125229612) (lf 132505178579089) (lf 68727664902204) (lf 163831125229612))) (node (node (lf 2751537157) (lf 103916265447589) (lf 53332690051153) (lf 3178821)) (node (lf 14429642899) (lf 4228309039) (lf 68726792429645) (lf 131953610063926)) (node (lf 99517413531813) (lf 7315497029) (lf 1007699) (lf 99517413531813)) (node (lf 15906349229) (lf 47834259308566) (lf 69827176546366) (lf 15906349229))) (node (node (lf 13758505101) (lf 105015777091735) (lf 1859683) (lf 3277139)) (node (lf 1532059) (lf 4228259873) (lf 1080994217999302828) (lf 139653278580836)) (node (lf 56627600613383) (lf 7449731143) (lf 2056403) (lf 56627600613383)) (node (lf 12819226791) (lf 6376087635) (lf 141304291885296) (lf 12819226791))))) (node (node (node (node (lf 141838207991812) (lf 16040452239) (lf 14698569883) (lf 3187075)) (node (lf 9731956871) (lf 9076653869361651925142) (lf 1876069) (lf 3211615)) (node (lf 12684845197) (lf 4026925088) (lf 62129856897071) (lf 139654889193596)) (node (lf 10847144907794660253702) (lf 14027448519) (lf 9224480056518695862450) (lf 10847144907794660253702))) (node (node (lf 10000375941) (lf 132503030849705) (lf 53332690034775) (lf 3227927)) (node (lf 7674638256168252833928) (lf 12685107355) (lf 61029808136231) (lf 3342703)) (node (lf 855771900466610318) (lf 12027736550504854511622) (lf 140203773255855) (lf 855771900466610318)) (node (lf 26391030841380) (lf 53331750395921) (lf 17114833147) (lf 26391030841380))) (node (node (lf 13355835527) (lf 12282405043) (lf 140202833862863) (lf 3195179)) (node (lf 98966046916740) (lf 12685107381) (lf 132506789404841) (lf 1474612)) (node (lf 55528357437477) (lf 745549) (lf 132507192107217) (lf 55528357437477)) (node (lf 4094042157) (lf 6107619411) (lf 9445872513900345131228) (lf 4094042157))) (node (node (lf 2751602697) (lf 9002839869819446395028) (lf 53332488618016) (lf 3293511)) (node (lf 118209782145159) (lf 11732696719070832541742) (lf 13429788191944442740780) (lf 1867876)) (node (lf 125905424130181) (lf 14027432077) (lf 67076786634802) (lf 125905424130181)) (node (lf 4228259887) (lf 8191327264458147414166) (lf 140203773386943) (lf 4228259887)))) (node (node (node (lf 9798992004) (lf 62125695688745) (lf 68725987057755) (lf 3260675)) (node (lf 13892722831) (lf 101717107974313) (lf 59380406698020) (lf 3318163)) (node (lf 990879889287708812) (lf 6778560517) (lf 69826438291503) (lf 990879889287708812)) (node (lf 96218610196615) (lf 16040845519) (lf 17114783975) (lf 96218610196615))) (node (node (lf 13221666949) (lf 132503030833297) (lf 69825498701903) (lf 3195163)) (node (lf 10134659219) (lf 12550824091) (lf 60480052314150) (lf 92368640737296)) (node (lf 999903581619536014) (lf 127008023044231) (lf 1974385) (lf 999903581619536014)) (node (lf 128105521225897) (lf 62128917192721) (lf 17114816699) (lf 128105521225897))) (node (node (lf 7305658333200028598407) (lf 12282388627) (lf 14967070935) (lf 3326251)) (node (lf 3691175943) (lf 139100905971885) (lf 1941613) (lf 131953475846196)) (node (lf 29140078338053) (lf 1794255) (lf 9445818464107210014928) (lf 29140078338053)) (node (lf 7315365933) (lf 14430134419) (lf 9335178535360133824700) (lf 7315365933))) (node (node (lf 92368171745412) (lf 34638307680295) (lf 141302345441489) (lf 3244363)) (node (lf 2214764553) (lf 12819292335) (lf 139104396091597) (lf 2080894)) (node (lf 125906229436549) (lf 15906611405) (lf 2007251) (lf 125906229436549)) (node (lf 7449468967) (lf 9076798001593970114710) (lf 9445881521099197104318) (lf 7449468967)))) (node (node (node (lf 4630585349) (lf 3288702993) (lf 139103322218715) (lf 3350935)) (node (lf 2951623176328392572936) (lf 1531963) (lf 9003074085041039229124) (lf 3178861)) (node (lf 14966595735) (lf 1630279) (lf 140203907735783) (lf 14966595735)) (node (lf 127004935774343) (lf 1712209) (lf 16577781943) (lf 127004935774343))) (node (node (lf 2617319431) (lf 1080961228892078224) (lf 12913288357932669026382) (lf 3309861)) (node (lf 14161240211) (lf 4094124085) (lf 9076870068535266394310) (lf 126453501706256)) (node (lf 794657) (lf 5436399685) (lf 62129722499121) (lf 794657)) (node (lf 8560118009301034123400) (lf 132505178595473) (lf 68727731888189) (lf 8560118009301034123400))) (node (node (lf 73735) (lf 32988906012692) (lf 17114587351) (lf 3178813)) (node (lf 47832446984199) (lf 1564735) (lf 68727060930637) (lf 123157516910646)) (node (lf 10773132750418941878276) (lf 6241787981) (lf 9445818464106941382832) (lf 10773132750418941878276)) (node (lf 12684992677) (lf 52232641372183) (lf 69827243532351) (lf 12684992677))) (node (node (lf 9731940485) (lf 30239925518358) (lf 9445746397716005126304) (lf 3178833)) (node (lf 2147647496) (lf 1144019321196298414) (lf 139104127590573) (lf 139652339056726)) (node (lf 56628003282983) (lf 6376005711) (lf 2023635) (lf 56628003282983)) (node (lf 11879702695) (lf 6376104027) (lf 141304359002337) (lf 11879702695)))) (node (node (node (lf 4630814725) (lf 62125695639569) (lf 15101305037) (lf 3227925)) (node (lf 7674566190327676371080) (lf 4228341811) (lf 9003074083391570215076) (lf 3211631)) (node (lf 12819062927) (lf 5839052807) (lf 140203907735727) (lf 12819062927)) (node (lf 1035923583082487942) (lf 53331750412305) (lf 8389615707) (lf 1035923583082487942))) (node (node (lf 4765048839) (lf 3557187603) (lf 15101321435) (lf 3227943)) (node (lf 3556941829) (lf 8389107765) (lf 9076870068535266164902) (lf 98967321215016)) (node (lf 15100813457) (lf 4698177544) (lf 508967238280806448) (lf 15100813457)) (node (lf 1433773) (lf 132506252353681) (lf 68727664771132) (lf 1433773))) (node (node (lf 73733) (lf 101716973625493) (lf 53332689952801) (lf 3227973)) (node (lf 118209782145171) (lf 8523341879) (lf 68726792429613) (lf 138550679928886)) (node (lf 95119098552453) (lf 7315628109) (lf 1007667) (lf 95119098552453)) (node (lf 15906218125) (lf 51682885550102) (lf 69827176415294) (lf 15906218125))) (node (node (lf 11610988677) (lf 101717107859607) (lf 6913040483) (lf 3342675)) (node (lf 1794203) (lf 4094042145) (lf 1135039063399170220) (lf 138553901154406)) (node (lf 56628540203047) (lf 5302181903) (lf 2056371) (lf 56628540203047)) (node (lf 11745419407) (lf 8255168603) (lf 141304291885280) (lf 11745419407))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa2a384c31d07b1 0x9aa141c2830af2 0xb34130c2610ae2 0xa1a135c0c502d2) (w 0x58c130428b848e 0x16742ef470b818a 0x1c3e2ae85de8e1b 0x17362e8856b0b99)) (q (w 0x12822e8c31d07bd 0x9ca24dc49b0ada 0x5640de82e502ea 0x181c30686310c92) (w 0x128600386050c16 0x1c462bc85830971 0x1772389c0d301e1 0x15f42f447158a06))) (q (q (w 0x157c13a47178aee 0xd4238dc5df0e33 0xf6a38ec449087e 0x8ec13a471f8aca) (w 0x1c8e2c883e88e43 0x432392c59d0b7d 0xfb2393c0fb0186 0x1b9a1f3c3e70aee)) (q (w 0xfb637586ed09d2 0x19b2394c47f0951 0x169c2e5472b8d5a 0x1cbe17a81c08e5b) (w 0xa1a398c2f30505 0x176a399c59305e6 0x8ec12c47358b3a 0x1ce62ae85da8e6f)))) (q (q (q (w 0x16742ee473b87b2 0x1cfe2d385c88e7b 0x13a3a0c2df0bbd 0x17dc3964743832e) (w 0x18be356862e8e8b 0x15e413247478d0e 0x5400987368e93 0x7c40f682728e97)) (q (w 0x103426785ce83db 0x1d3627485cc83e3 0x1b1a309c6130c55 0x1a3c339462b8b16) (w 0x1d3e0de834b0c9a 0x1cea3a8c24b04c9 0x172a1bfc37f0706 0x193a1c1c40d056a))) (q (q (w 0x124a327c1bd0c2e 0x162c2e547538ac6 0x1aa4313475585a2 0x18b630b862c8c4f) (w 0x172a3abc1d10381 0x13bc2e647598ade 0xc123aec4230eb7 0x3ec05c475f85be)) (q (w 0xb441324761849e 0x1d960c682828ec7 0x124a3b3c2eb0381 0x133c2e6476988fe) (w 0x1db62d185de8ed7 0x1dbe2bb85850511 0x6f23b8c5a90815 0x140c2f0464d8c9a))))) (q (q (q (q (w 0x1dd621087548ee7 0x12a23bbc5710b8d 0xf6a3bcc47f0a06 0x1664144477b8e1e) (w 0x91c2c587628efb 0x1dfe16f82728ec7 0x161a3c0c221060d 0x1cac34f45b18b62)) (q (w 0x1e1628887838696 0x157c3a0478785c2 0x169c2f447898efe 0x1e36354860a8f17) (w 0x13fa3c7c0070c92 0x76e24b849d03b6 0x1e4616482cf0381 0xd2c003878d0cdd))) (q (q (w 0x1e4e11d82548f1b 0x102a3cac42d07b1 0x9ca3cbc0ff0836 0xb4c0e047998476) (w 0xbc1b942cb8596 0xaac17b479b89f6 0x18523cec12f0252 0x92c05c46158c2e)) (q (w 0x1e7e12685868c2f 0x7023a8c0c30ea1 0x3143b147a1849a 0x1e962ce85ba8f47) (w 0x161a3d3c2df0f31 0xea423347a98b52 0xe1c27983508f57 0x153a3d6c5570aa2)))) (q (q (q (w 0x2922a7c55703aa 0x16bc0e047af8276 0x1ece15f83068f63 0x16f23dac0d307bd) (w 0x14cc2de47b789b2 0x1eee1cb84668f73 0x1a3dec4cf0b75 0x4aa305c60d0c16)) (q (w 0xf342d8460d81fa 0x1efe034833e8b63 0x1a9a3e0c2bf0b7d 0x32407847c38c9e) (w 0x1f1e1ae85ba8f8b 0x6643d0c7a1050d 0x1f2e12382628f93 0xd023e6c1910381))) (q (q (w 0x6f23e7c0690752 0x157c12b478f8f1e 0x1f063e082bf0fa3 0x9ca324c6490379) (w 0x156c24647d38ac6 0x19be337834a8fab 0x1f5e16682c70381 0x9923ecc55d0b7d)) (q (w 0x13dc24c41d783ae 0x1f762af85de8fb7 0x18163038605000d 0x17ca303c0c907bd) (w 0x3d23efc5ad08a2 0x3fc1a847e1819e 0x1f962d385ea8fc7 0x7cc28882db0f85)))))) (q (q (q (q (q (w 0x9da3f3c5db0bbe 0x14407a47e98476 0x1fb635586308fd7 0x17ca3f7c4d10b75) (w 0x2fc07b47f185e6 0x1fd60a581a88fe7 0x3c23fbc07b0145 0x8bc05147f9817a)) (q (w 0x1fd603487f48ff7 0x99a3fec2ed0be5 0xabc2c347ff8472 0xb0c2de42af8562) (w 0x1cac34342b189b2 0x10e621c872b8696 0x1ff2153c2a705a9 0x7fc04a42d58b5e))) (q (q (w 0x4ac1c687e28b5f 0x123a38ec71d025e 0x6aa3fec2590ac6 0x1584254480180d2) (w 0x4b2402c3dd1007 0x140c2ed48078126 0x202e03d81149013 0x6f40ad87ed0c89)) (q (w 0xf3421d83e48fdb 0x37c1e783ea901b 0x112c2f643eb8b32 0x204623f84aa901f) (w 0x204e025804d0511 0x1d3a40ac38b0a59 0x12b240bc50d0a1e 0x120c25c48198ac2)))) (q (q (q (w 0x20762ad84a89037 0x130240fc4d10b79 0x134424a4821862e 0x209604682089047) (w 0x12b2413c1990509 0x12a2414c47f063a 0x20641ee482b8a02 0x20be28085da905b)) (q (w 0xaca418c40d0e49 0x8c130483381fa 0x20641ec48358042 0x13a42e44819863a) (w 0x1bac28186e8906f 0x20ee18e83dc9073 0x12f23abc1f90ead 0x140c39a483d8086))) (q (q (w 0x185630a8006907f 0x120c26185950979 0x210e03383429083 0xa22422c3ad0a85) (w 0xc7425748478082 0x212e046812e9093 0x99a3b3c2f10ecd 0xa12426c58d02de)) (q (w 0xbc42f5884f8402 0xa22428c5930b4e 0x214e123828b03fa 0x21562b985ab0382) (w 0x99a42bc5970515 0x140c29d41d783ae 0x216e28085f290b3 0x217610e821b0d71))))) (q (q (q (q (w 0x4ba42fc2a90b0d 0x2186177828303fe 0x1e42431c47f0959 0x12da428c24710a2) (w 0x147c3d848658906 0x1cbc433c5f10bda 0x21a62c7851705aa 0x1ec40e082ed0bd9)) (q (w 0x17bc2b985f090d7 0xa40ec81708bdf 0x16be02285ae83b3 0x1f222f8c5890fb5) (w 0x4f438e47c98b2e 0xdfe219837e8e3b 0x1a308c611000d 0x183c00346098c12))) (q (q (w 0x183e32281bc800f 0x6f2322c6470379 0x195412241bd8c96 0x191e335834a848b) (w 0xd2a325c66d0695 0x19cc1a546558ce2 0xd2e33a834a8cd7 0xf2a336c67d0795)) (q (w 0x19ec1e546718cfe 0x19ce34a84808797 0x1892240c6930901 0x1aac31d46258d56) (w 0x199635586648c77 0x183a33ac6ab0d39 0x1aac323460f8d56 0xf2e35583ca8c8f)))) (q (q (q (w 0x1822319c6ad0c65 0x1ab432246098d5a 0x192e356864a8c8b 0x18d230fc6a90c3d) (w 0x1aa431f46358d52 0x197e354865e8c7f 0x1a8a122c6a90489 0x1a94003467b8d4a)) (q (w 0x6f635281bc800f 0x188a32ac6a50ca9 0x1a3c33046238d1e 0x199e34786668cc3) (w 0x1a1233cc68f0cf1 0x1a3c346467d8d1e 0x184634786108cff 0x186a335c68f0cd5))) (q (q (w 0x196c31c461b8cb6 0x190e32d86428c73 0x1ff232dc7c90505 0x8f43c746858296) (w 0x95c0a4868d847e 0x8c0b8468f84b6 0x12f20b8c26703ae 0x1a560ca86938b2e)) (q (w 0x211234ec23b04ad 0x182a351c22109a2 0xf6c1ef83c9063e 0x1aa611083048d4b) (w 0x1aae3b78193001d 0x1eaa356c14b04a9 0xb4131476f826e 0x1f6e1d483428f93))))))) (q (q (q (q (q (q (w 0x1ff60bb817d0f1d 0xb12422c5a70bd9 0x182a162c60f0cae 0x1a407b46578196) (w 0x1db6214876c90db 0xe761ce83a50695 0x14e22eac5d50acd 0x5ec408486f89a6)) (q (w 0x1c31480d890e3 0x119c0f8854290e7 0x926124883283e3 0x21d607a82710355) (w 0x9cc0a682410f1d 0x176423248778352 0x21ee10e830690f3 0x16a422783cd0f2d))) (q (q (w 0xf3c06e80b88f2f 0x92e06180fb0496 0x139a003c0070c51 0x9d2314c66b0d32) (w 0x21fe065887d8486 0x2112440c06910e9 0x10343b548838b22 0x159a442c4670a86)) (q (w 0xea444244898912 0x221e1b784fc910b 0x17ca444c56504e9 0xea40f8488b88ae) (w 0x162c2d38137111b 0x180409b8884911f 0x2216297845b111e 0x223e32386810829)))) (q (q (q (w 0x172a448c0690359 0xb44442436f86de 0x224e03b80a6910b 0x9da44ac55f04e5) (w 0x1ec04e489782f2 0x8744424899810e 0x226e1f983e6910b 0x3d232bc0cf0cad)) (q (w 0x167440f489d80d2 0x228637686e7113f 0x167c14e864f0739 0x228e2e085bb08ce) (w 0x1192452c3a90a81 0xe741a585410702 0x123c23f818a914f 0x228c20788a69153))) (q (q (w 0xb041d281f30c9e 0xc142a1853b0572 0x1b9c2688137060e 0x2216442821d0dda) (w 0x16fa451c2410acd 0x16442f948a78b42 0x22b60ba81aa9157 0x22be0f381e90bb9)) (q (w 0x98413482470525 0x3d401d81a89163 0x1a5c27248b380aa 0x7241ac88b58c8e) (w 0x22d60e488b4916f 0x79c0f28895115d 0x22e63238676912b 0x12542b181a304e5))))) (q (q (q (q (w 0x72427248bb891a 0x181430e80c0917b 0x6641778824917f 0x23062fa878a904b) (w 0x1b6c37085950a2e 0xbcc42246db8dba 0x231600e80f69187 0xd2a463c30f117d)) (q (w 0x18b645980d90c5a 0xc0c1a582db0c9d 0x6643c848c9841a 0x22c415a88c89197) (w 0x2a43168143038a 0xe8407b80f50176 0x162c1bb81a100d2 0xc3c3c6462d8852))) (q (q (w 0x2a406782df1176 0xe8407b80f5116e 0xddc442862d00d2 0x122c3df462d8852) (w 0x189406c88b3007a 0x2a40e484e50d2e 0x189603480f501ee 0x1a3c6c5f51105)) (q (w 0x22cc24a80d9061e 0x1a407a80f70152 0xa7c1228648800f 0x1c064658700853f) (w 0x1efa45bc2010f21 0xa7c439803d0912 0x53445882b50606 0xff41ff80070286)))) (q (q (q (w 0x189410682130872 0x3dc07a80bb0152 0x68412880690742 0x18b42c58377110a) (w 0x1efc1878604800f 0x8342898871064e 0x139434b86650cea 0x3dc05483770392)) (q (w 0xffe03480f5019e 0x122605488c70929 0x21dc30882d90c99 0x84c24481a3029a) (w 0x2a406783ff041a 0x1a41d080f701ea 0x2214128862d000e 0x1e09b846708c6))) (q (q (w 0x12b21ffc5110bb9 0x1c37644898ac6 0x79c0f28278800f 0x36400080c089cb) (w 0x22bc15c874e8c4b 0x16ec26e81c70b3a 0xddc2ce87250852 0x71c2e0462d88ce)) (q (w 0x229a45dc4df10ef 0x21c419348a78572 0x418780d90f7e 0x3dc07a80a90182) (w 0x1efa463c51300d2 0x1a9c46348c9864e 0x193c31186130cce 0x229c23383770c9a)))))) (q (q (q (q (q (w 0x4dc45d8251041a 0x1c44281370c5a 0x188e0a188b0800f 0x1c316c13708c5) (w 0x1b6e36d86de800f 0x204245dc03d0959 0x123a463c1e903ca 0xe0425448cb88fe)) (q (w 0x1a40d448cd86f6 0x234645f886c919f 0x22ea462c05d1189 0x158c13a48bb8076) (w 0x235622b870691a7 0x155a46bc2d704e5 0x11fc24645578a2e 0xd6c1af849491b3))) (q (q (w 0x2376072828c91b7 0x5cc46748df8b32 0x9a42bf85ca91c3 0x22d61af88b491c7) (w 0x2a4439803d0681 0x6940a680f501ee 0xffa472c45d026e 0x1d3c32582db0d3e)) (q (w 0x236c24788cb0ab6 0x2ec14987fe87ff 0x239407b826d0efe 0xffc0a181a50346) (w 0x6841fb842f116a 0x83409b8007110a 0x1a6a1ffc58b0426 0x239645e87ff8c9e)))) (q (q (q (w 0xb6c0de86210181 0x2a445882b50606 0x53407a80f70176 0x6841288143034a) (w 0x188609b8213041a 0x239445a82db0ed9 0x232c2ad87e6916b 0x123a45ac8b5091e)) (q (w 0x176c16d855b11ca 0xd5c45a83790bc2 0x162c1ff84650c42 0x83409b8007110a) (w 0x16942ef43ff8426 0x1bb245ac2db0c43 0xd7c24643ff87fe 0x238e2c588e291cf))) (q (q (w 0x1bfc46a85170bdd 0x22ea46ac7030e0e 0xbcc46a48e988fe 0x17d436e48d58e0e) (w 0x22dc44546dd8dc2 0x1664123828d0e02 0x170c18182d70dba 0x1bb42c588b1056a)) (q (w 0x3240d0887311d2 0x5340a180a90176 0x4dc0d280f501ee 0x1b8422b86da8dbb) (w 0x1c0445b87e48db7 0xad418182d7051a 0x166446a824711c6 0x32443988e90db6))))) (q (q (q (q (w 0x5340a1840d0dba 0x3d407b80a90176 0x1c4428137034a 0x22f445443ff87fe) (w 0x1854304869b0c7a 0x1a40d480f70152 0x83444e88db1166 0x18ec0c546db826e)) (q (w 0x124c45e847f0d2e 0x17446281a9092a 0xffc45988db0db6 0x83409b8007110a) (w 0xc0c16c864887ff 0x2ec3058261056a 0x3d407b80cb019e 0x8340a181a5029a))) (q (q (w 0xd24464463b8426 0x1a64332867d082a 0x12540bd88bd0d2e 0x234402e88c50352) (w 0x22cc46d889d0196 0xffc13682930c76 0x1c44281a104a2 0x1a41a04349826e)) (q (w 0x190430980d887ff 0x18ee249847f0316 0x10bc23283790bb5 0x1b6e16d83028ccb) (w 0x191a36ec7d50b79 0x187401e83410732 0x3dc05480c1117e 0x6940a6813701ea)))) (q (q (q (w 0x306207841104a2 0x3a0d2c0a9117d 0x18ec0d4461d8062 0xe001805d118a) (w 0x94400181a510d9 0x4dc44e81371166 0x18ee06588d08007 0x125413885b90605)) (q (w 0x18ec02e88c50352 0x8344598003113a 0xd240608251026e 0x1f82001c6e7000e) (w 0x6c0d4400780aa 0xd260e488768183 0x17b42f985170c05 0x53402e81ac8c77))) (q (q (w 0x1f5605d886c8e03 0x3d407b803b0349 0x162c37648778356 0x1c040348876910b) (w 0x188a43bc00304a2 0x188e07b81ad0176 0x177a445c39908c9 0x68431148a985ae)) (q (w 0x22ce35085108c47 0x177245bc42f0bbd 0x13c439f48bd8b4a 0x21da462c58b059e) (w 0xedc0514877826e 0x17d439648c9811e 0x5cc146472d8b16 0x6ac36c85710192)))))))) (q (q (q (q (q (q (q (w 0xb5c43a862301ea 0xad42c880690c47 0xc09b8305060e 0x72c3f6487590ee) (w 0xa3402e8173034e 0x166412380e50c46 0x1bf416f82e10db2 0xc1416b829910ea)) (q (w 0x94409b8307056a 0x138a001c8770006 0x1442311c66b0d32 0xc37146998d4e) (w 0x1b6e15c86da8007 0x1bf610682130c99 0x12e23f6c2e10609 0x231243ac51b0332))) (q (q (w 0x196417348778bea 0x19662bd85f285cf 0xcfa462c8b50e9d 0xdf425648d1861e) (w 0x23560bd847f10e2 0x28a475c31707cd 0x13c42e448ed80ee 0x12da477c1c10f22)) (q (w 0x219a478c5e90af6 0x10a4335486785ea 0x10a433748f3885e 0x115c37748f5885e) (w 0x23e6072873291ef 0x99a47dc3ab08c9 0xc5c1f748fd8afe 0x160425e48ff8192)))) (q (q (q (w 0x764086490187de 0x8a405141d984d2 0x241616083069207 0x99238dc2df0e35) (w 0x81429547c98f92 0x220e441878b120f 0x24261f380c904f1 0x3a485c0c504d1)) (q (w 0x91c47c490d879e 0x244604680a2921f 0xbbc41349138452 0x2456043809c904f) (w 0x3d248bc3890a59 0x1394182491980ae 0x246e463830489cb 0xd0c19d8057064d))) (q (q (w 0x247e4668464923b 0x9ca490c0510369 0x9da491c2dd02fe 0x192430886570306) (w 0xdd425449258c9a 0x247e48f892786f2 0x144a494c3170675 0x85c183492b8d3e)) (q (w 0x24b622683e4842f 0x12aa497c1cd02ad 0x166c2ad85f30a02 0xafc2de49318b7e) (w 0x23ee09a88fa9267 0x25249ac2df0605 0x10fc09581290406 0x134429d4203869e))))) (q (q (q (q (w 0x24e62c987e4926f 0x1b7249dc4e90b8d 0x10441e46dd89a2 0x24f6275849a907b) (w 0x119236ec2bf0db9 0x13dc2e7493f8752 0x250e24184989283 0x67a427c205109d)) (q (w 0x34430a49458092 0xd2c3528947819a 0xdfc1c249498cde 0xe16284831906ff) (w 0x43a4a5c0c51099 0x118a08bc117023a 0x2536207811d884e 0x253e1608349060d))) (q (q (w 0x3c24a8c0d307b9 0x1ee42ee4953826e 0x255628f85ee8f73 0x11da4abc207025d) (w 0x145c2f44959877e 0xa74451495b8b1e 0x147422385ee9147 0x257e22585ee92bb)) (q (w 0x258628e84590bdd 0x1d024b1c21b0609 0x4fc23c49658b3a 0xf9402583e892cf) (w 0x25a6274849887cb 0x11c24b5c13d08e9 0x19407a496d884a 0x17a448385ec92df)))) (q (q (q (w 0x25c62168964920f 0x1d624b9c17304f1 0x162449d47598afa 0x25d6281873c9277) (w 0x13fa4bbc1f90aa9 0x1124239497983be 0x25f621d877092f7 0xc0241bc589106d)) (q (w 0x16b4205497f85be 0x1f40894981887a 0x1ede16087b69307 0x261620f813d08e5) (w 0x8ec4c3c2df04e9 0x259e22589669313 0x262e11083ad0a81 0x15024c6c3cd07c9))) (q (q (w 0xafc12a498f843a 0xef403e80a69323 0x2656168874c9327 0xa324cbc1390d51) (w 0x1664146499985e6 0x13a42fa85c69337 0x144a4cec5890b4e 0x164c3f8499f83de)) (q (w 0x91c2c682668fe3 0x268e31f818a9343 0xc0a4ccc5931331 0x1c7c13b49a5857e) (w 0x1f5c1768248934f 0x8a4124c1c10f62 0xcbc48649a9845e 0x24362ca83e707d2)))))) (q (q (q (q (q (w 0x1d0e19780870e85 0x26ae20f807d021d 0x15424d6c1fb0a59 0x1734165851b044e) (w 0x26be2cb82848aa3 0xd2a4d8c58f096d 0x1e7a4d9c35f07ee 0x163c25f479f8b2e)) (q (w 0xb943a749b58a2e 0x7bc0c249b785c6 0x1a524dcc4a9095a 0x3b423249bb8906) (w 0xafc27349bd8682 0xf344be49bf8296 0x25040e0497d882e 0x250617782e90f22))) (q (q (w 0x9d249cc7671271 0x270e06989c18e3e 0x171c0ee82a50381 0x1a3412b49c58b96) (w 0x16441e6892c8d1b 0xca41c883ee925b 0x8ac0da4095812a 0x127a0afc06d02be)) (q (w 0x5b4189839189f2 0x15ac2d687b106a2 0x26ee26289ba82db 0x18d406b889702b1) (w 0x271e32686490c22 0x272610383930a55 0x35c13b803f07b9 0xb7c216877a9397)))) (q (q (q (w 0x209e2cb88268ef7 0xf6a40dc1991035 0x5ac2f847398e72 0x145c2c787e48be3) (w 0x133c15a85ce939b 0x119c2a18307081a 0x4e611083af0272 0xcea3a1c06b0e85)) (q (w 0xb7c38a49cf86ba 0x274e1b5831493a3 0x27562f9857d07dd 0x275e2ce842d0bb5) (w 0x12e44ecc38b0661 0x277641e89db8d2a 0x13f23b5c2b50ed5 0x18b24efc37103be))) (q (q (w 0x15743ca462d885a 0x206a4f0c66506ea 0x934419481b8b2e 0x279609b830693c7) (w 0x1562018c0310629 0x25e24f3c4ef0772 0x17d44e6437186e2 0x1d0e071874292f3)) (q (w 0x220a4d5c1411355 0x15ec0b648838b22 0x258e099896282db 0x2524dfc1cb137d) (w 0x162c47740958b2a 0xe16219838491df 0x154231dc58f0c75 0x240394551898e))))) (q (q (q (q (w 0x6fc11b407180e2 0x15d425f4073846a 0xe6c1c242358976 0xe162108994846f) (w 0x12ee2e689df0229 0xa6405488bb0f1d 0x69c12c825503ce 0x5ec11d879904ee)) (q (w 0x69c0e38254897f 0x12fe0bd823b097e 0x8ec25f801304b1 0x52c23f817b0352) (w 0x26560aa8258897f 0x25624e6c5f70f15 0x5ec13b49598bf2 0x16a420d875493d3))) (q (q (w 0x1216242858693d7 0xf724f6c36b0b99 0xc744f7c3c9019a 0x27ce1f8847493e3) (w 0x9ca461c5931185 0x12aa4fac2990536 0x7a40f387d38fa6 0x27e618e84a893ef)) (q (w 0x34c07949fb88fe 0x245e0fd891693fb 0x27fe2d385930b0d 0x10da500c0cd07b5) (w 0x1232501c64b0d0e 0x28162b0830b09a6 0x281e06a824304ed 0x56a504c1ef0a29)))) (q (q (q (w 0x18c40ad4a0b838a 0x283e06989a6941b 0xfba508c5230be5 0x11da509c5910886) (w 0x150250ac3b9083e 0x19b250bc1e503de 0x4cc10b466d87fa 0x201e17a8806842f)) (q (w 0x28662d184310bb5 0x177250dc13f0251 0x10cc3a74a1d8e32 0xed41a84a1f8862) (w 0x17dc4614a218776 0x11941ab84629447 0x1d3c185848c944b 0x18443208186944f))) (q (q (w 0x144430586a09453 0x1c243ca837d063e 0x65426284b89457 0x184431b4a2d8906) (w 0x18fc0c24a2f82b2 0x10cc2f04a318c92 0x9dc2b184aa9467 0x27b61b489ec946b)) (q (w 0x1dda51bc14b04b1 0x77408a47778afe 0x1a0420941df83be 0x6c5174a398c8e) (w 0xf62517c25504ae 0x28f62198a3b8632 0x952173c1bd05cd 0xa3c3e54a3f82a2))))))) (q (q (q (q (q (q (w 0x10ac213866e9483 0x29160f485109487 0x291e11d80d304e9 0x28b2524c1730981) (w 0x10c1984a2d8b2e 0x293626184b89497 0x27f2527c14b0359 0xcc42604a5180d2)) (q (w 0x29560bd827294a7 0x295252bc17b0355 0x13643a74a558476 0x283e0bd8a0e94b3) (w 0x25161428945050d 0x181a52dc3170469 0x1304303c28d062e 0xbc18a4a5d8b2e))) (q (q (w 0x9dc2b2895094bf 0xf6a531c0d314c3 0x2c40074a6581aa 0x10b4069871a8163) (w 0x29a60b9880094cf 0xc12535c7dd04e5 0x22244a84a6d826e 0x28fa538c0d314df)) (q (w 0x156c4fc4a3f857a 0x29d62818a738e2a 0x9e253bc2470509 0x32441d4a7987ae) (w 0x72c0e7848e94f7 0x8f411f87fc94fb 0x5ec244877e94ff 0xc9406b882c9503)))) (q (q (q (w 0x5ec24482729507 0x15a42bc82628913 0x2a0453c8a6a950b 0x144a535c17b05be) (w 0xf542b34a798f86 0x2a261298306950f 0xf7a545c59d0b79 0x26f61d4831d137a)) (q (w 0x25d2546c42d127d 0x18443204a8f85be 0x103c40b4a919372 0x2a560a1825a9527) (w 0x2a5e26a84d30e9d 0x22fa023c0470665 0x195c3244a99803a 0x2a7615a82569537))) (q (q (w 0x12323dac42d0f69 0x952246c493125e 0x904139492f847a 0x10bc28685da953f) (w 0x2a8e47486109543 0xc741e3843107b1 0x51c10981ac954b 0x22e645c83b0954f)) (q (w 0xe841a1835b08cd 0xc2c47384669553 0x182432948e78742 0x2aae111805f00ae) (w 0x1cf2556c2db1179 0x68c4654aaf8a62 0x1a40794ab19022 0x2ad603483429567))))) (q (q (q (q (w 0x2ade32481790c15 0xc0255cc21d0a85 0xfdc2dd4abb843a 0x103c1ce4abd8b3e) (w 0x16f255fc46308ca 0x1922560c5a10576 0x12c1984ac38a16 0x2b1e08f809c958b)) (q (w 0x2b2616082190601 0x2b2e2a081c90a71 0x24624d2c1371349 0x10343b7491981a2) (w 0xe401b8a60959b 0x191431e4acf81a6 0x16ec1ab853895a3 0xdec19d4ad389ae))) (q (q (w 0x2b440c34ad586ee 0xb8416d864c95a3 0x140c40e871495af 0x2b662d28714903b) (w 0x283a56dc55b0955 0xe842334a0f884a 0x68c3cc4add8822 0x60c5414adf8602)) (q (w 0x7ac0f984aa9507 0x1e640d1825495c3 0x15020d1c23b0602 0x1aa2571c38106ee) (w 0x112c5114ae58266 0x2b9e00f81ac9447 0xf72574c5f71089 0x2bae4a38615064a)))) (q (q (q (w 0x4bc02281ff033d 0x2bb609e899905e6 0x2bb21fdc3fb0acd 0xdf439a4aed8896) (w 0x2566225895895df 0x2bc617985f90bdd 0x16f2579c2f312f1 0x7940c54af589be)) (q (w 0x14e257bc1a9035a 0x17ec1c24af98a2a 0x2bee2d085bc870b 0x17720c5c1b90315) (w 0x282c0d54afd85be 0x129c13c4a0b8352 0xd2c18f861495ff 0x2c0e09b80f49603))) (q (q (w 0x96a582c13708cd 0x2bd2583c2bd02a2 0xbd43f24af58582 0x69a3f2c58f0a46) (w 0xae457d4b0982b6 0x268e4d1864895f7 0x12f2573c01715cd 0x4c0604b0b8336)) (q (w 0x4c00d81ac8183 0x1dd62fb8774961b 0x2bda4acc14112b1 0xaf412d4b0f8c7a) (w 0x7240d64b11828a 0x188617186209627 0x52c11d81450941 0x13e043804e8943)))))) (q (q (q (q (q (w 0x2c562d282990bbd 0x83c0d581ef0a79 0x145c24189b08a7b 0x164c1464b178986) (w 0x85410786489633 0x24be15d892e9637 0x230a150c2a10acd 0xd41a04b1d8bea)) (q (w 0x4bc1c985f2806b 0x120c28b8a4c963f 0x5ec2574a4d8b1e 0x2c8e33086369643) (w 0x2c962c785231399 0x21f2593c4c3092d 0x235c2f740d581aa 0x2c8425685010ac6))) (q (q (w 0x120c593487d82f6 0x2c861ab833a91af 0xf72593c26f0acd 0xa0a594c0d7063e) (w 0xb743264b2b81c2 0x7bc0f5873c965b 0x2cc64db8a02965f 0x26d2599c2f3135d)) (q (w 0x8ec4e54b35898e 0xd141a384369397 0x255617a8954868b 0x15a43a44b378f22) (w 0x2ce645d89b88e93 0x170259dc0770065 0x157c12a4b3d857e 0x28bc0e28300967f)))) (q (q (q (w 0xaf43264b4184aa 0x4f423b4b43856e 0x1ec03e84fc968b 0x284227ec1150b9e) (w 0x17ba508c58f05ea 0xaf43a74b478a02 0x17d459b872c9693 0x2cde15c83028e5b)) (q (w 0x46416582250139 0x2d2e03b810f022a 0x702029c05301e9 0x454088807b01fa) (w 0x18c40ac4b4d8596 0x16340b28a40969f 0xbbc17481c09483 0x18f423f89b896a3))) (q (q (w 0x262e280898a96a7 0xc125aac5070a81 0x61a5abc2dd0422 0x2d6650380d503d6) (w 0xc1a5adc2b30381 0x142c2ee4b5d838a 0x2d860e6825496bf 0x2b5c2ee85330601)) (q (w 0x167415f85bd0562 0x1774522830096c7 0x2d9e1d9847696cb 0x18340e04b698bf6) (w 0x22bc180460d96a2 0x2db6285853a96d7 0x12e440a82ef12ad 0x72c0ac49578d2a))))) (q (q (q (q (w 0x26625b7c25904ae 0x27240964b718192 0x146e28d84b896e7 0x22625bac44916d1) (w 0x13dc0e0489980d6 0x2de61b4831496ef 0x2dee24e89d30931 0x28a25bec8af16d9)) (q (w 0x2dfe2ee805f0a16 0x127424c802f13a5 0x2266115889893a7 0xd4252cc4d714b1) (w 0x28a25c0c419083e 0xde429d4b83942e 0x149c2f94b858a86 0x2e2610282ca970f))) (q (q (w 0x25aa5c5c13312dd 0x219c4354b8d8842 0x24a61cb892890cf 0x2e3e290858f1399) (w 0x2db25b5c2e116d5 0x140411a4b6d8422 0x2e4e18e87789723 0x2e5609789c90be5)) (q (w 0x3a344c60b0d11 0x5cc13b48139026 0x1ffe3ff84e2972f 0xa323c0c1330f01) (w 0x112c4b542ef85de 0x2e660c1878e92d7 0x15025c8c3171721 0x8940e043af875e)))) (q (q (q (w 0xb6416e878e9737 0x2cb616c8b2c973b 0x160c126851b0381 0x2e7e2cb8b51051a) (w 0x150a5d0c3ab0681 0xc944024ba385fe 0xe0c12b4ba581a2 0x12860a484a08707)) (q (w 0x14941c783930f39 0x17ac1c788448f3b 0x16244b44ba78b4e 0x1f3429184b892d3) (w 0x7023e6c58f0382 0xbb40e04ba989e2 0x2eb607083309757 0x24e24f1c9e30381))) (q (q (w 0x24e616582d30a3e 0x2ebe2d4841b0b9d 0x1cba5c8c1731721 0x21d40e0472f85da) (w 0x4ba5d8c57b0b56 0x130c4a14bb396a2 0x196e5a8865a9287 0x3da1cfc39f08c9)) (q (w 0x2d0a5dac0630266 0x16ac5bb4bb78c22 0x13dc5a889e296ef 0x108c2e349e38b9e) (w 0xd643144bb989ea 0x2eee02a80f48c53 0xb2c2e58b770b99 0x18a6314898e96ef))))))))) (q (q (q (q (q (q (q (q (w 0xb2c0e084fb0b99 0xbbe0cc82ee977b 0x206a5dfc2111685 0x51412a4bc18a46) (w 0x25ee4bd852c9787 0xf42177c59705dd 0xacc05bc0b7080e 0x6aa159c24d0f3e)) (q (w 0x514326405980b2 0x2441038a52880f 0x11644034a538126 0x279e2fd89e6900f) (w 0x2ee243ac59710e9 0x7244724bb98b12 0x24062ca890091cb 0x2dda49cc5f51271))) (q (q (w 0x14843ce4b778b12 0x294e0ff8a528f3b 0x27da4a0c5891281 0x145ac49f782fe) (w 0x278e2c489e296b3 0x1d462c582d10ea1 0x278a44cc13b1131 0x4ec5a549e38596)) (q (w 0x211459289c49697 0x23be17688ee964b 0x172c2e685ab1751 0xb7c5234ba98596) (w 0x4cc03280f6978b 0x6542cb8956978f 0x15cc2bf828c92af 0x2f2e0e7853a9793)))) (q (q (q (w 0x212e5a8884b0c19 0x25e2396c44b0e59 0x17d42d387e511de 0xdbe1b7873e91df) (w 0x96239fc7c30a29 0x4cc07a4bcd8292 0x2e1a5e8c063179f 0x11da5c3c45905ea)) (q (w 0xbec3e84bd3876a 0x2f561b083148fa3 0x140414682d70bc1 0x32425e82350b06) (w 0x165c3ca83db062e 0x1eec2ac4795885a 0x172a3ddc3070416 0x1e1a5ebc57b0ada))) (q (q (w 0x1e1e38785db0cca 0x1a325ecc23f04b1 0x2f6e583825b02aa 0x11ca5eec0d107b5) (w 0x294c1044bdf876a 0x1bac57986ee94a7 0x2f8e43686c097c3 0x2f8a5f2c0c91565)) (q (w 0xadc37e4be7826e 0x2fae0cc81c097d3 0xc125f6c20d0fd9 0x2b5c5dfc303177e) (w 0x2fbc02f861097df 0x1b9c267868497e3 0x10841698b770b9a 0xa54372865b037e))))) (q (q (q (q (w 0xa242bf89e28d0b 0x6ac0a581730dce 0x6fc10e8421035a 0x1b942fd865b0dd6) (w 0x3b45f386850b2e 0x1b1c14a80c917c6 0x1a1641382ca81db 0x27a076c0ed1565)) (q (w 0x46607f81191442 0x3b436049e3821e 0x23c09740ed8daa 0x10741a84b778892) (w 0xfc423d4be3882e 0x2fce4d681b497cf 0x276a5fac1f90381 0x2d224edc1950b2e))) (q (q (w 0x1c3c12b866505c2 0x28942b2855d078e 0x2d262168795116a 0x109411c838308c5) (w 0x1bbc2d388c31332 0x4dc07880c91692 0x24821c1c6c70dca 0x230e18380f70416)) (q (w 0x2b5a1c1c1950705 0x4dc54649218432 0x2f8409b8b4897ef 0x2fe60ca852f0dca) (w 0x1e1a461ca951185 0x28943ca855d078e 0x1b243698137085a 0x128c29785f517f2)))) (q (q (q (w 0x4e43594787832a 0x1f340a181b50456 0x8e42c1824d04b2 0x174c0ca8be11332) (w 0x3dc06480510b4e 0x2a56372813701e2 0x1ac40af8899001d 0x93412787cd0272)) (q (w 0x4dc3e289990b06 0x169c54a86c90d9e 0xe0c0ca87870c02 0x1c44303413981da) (w 0x176c16b8501046a 0x10b43ca855d0e1e 0x2dc4377424d8b2e 0x1b9409b8b4901e2))) (q (q (w 0x65409c85710c56 0x16a41a8413981da 0x4f43ae85cb16ea 0x1a5410288150842) (w 0x172c5eb8bc90972 0xe0e21081950b2e 0x181e3778bf10dd5 0x1a540a1838b17e5)) (q (w 0x8e42c1871104b2 0x17ec3034259832a 0x230c15a82bd0706 0x3dc06480cd01a2) (w 0x276a303c19501e2 0xe0c5eb86950096 0x27ca1c1c42107a6 0x2712358c351087e)))))) (q (q (q (q (q (w 0x82c0da89dd0af6 0xa3417782d70602 0x245a3c3c1950b2e 0x6d423b82350a92) (w 0xf740288425062e 0x15262b280f30e3e 0x50c2a480c90f0d 0xad412b825b0472)) (q (w 0x65421083d30706 0x45405881128707 0x2d4403d815f1132 0x2c62cb8195051a) (w 0x96441e806d001d 0x1acc0588583049e 0x276a058c4210b2e 0x165c2c18259107a))) (q (q (w 0xbbc16580b084b3 0x2e6a058c3d304b2 0xb408981b501fa 0x3c0af8b4b00ee) (w 0x38421081950d66 0x7ec165402d81b6 0xf740da8317046a 0x95c12d85650286)) (q (w 0x3cc028802d056a 0x17ec0ca80b10192 0x181c09881330706 0x4e407686c71446) (w 0x154427786b0805b 0x2c609e8be30bf6 0x2c440a8bad05dd 0x12e434a838b1446)))) (q (q (q (w 0x4e4016856d0ae2 0x3b40ca859707a6 0xcec1858a42805b 0x3441eb805f0c16) (w 0x24fc07880f7019a 0x1b9c37581370752 0x2b1c08941398dca 0x6bc0d882cb00f6)) (q (w 0xa3414482ef16a2 0x27a0afc1950b2e 0x3fc51084730242 0x31c03680770226) (w 0x93c12b82b509fa 0x48609e82390afe 0x46603b813d0231 0xad416581e30d19))) (q (q (w 0x15c03b81190226 0x3cc007805100be 0x57c06480e101b6 0x2f1c09e86b30242) (w 0x131c37383f1160e 0x2f6a090c421098a 0x142c0fa41af9686 0x62404181af0422)) (q (w 0x184430586410c32 0xb8417d8bda8107 0x6be11f8a9c8313 0x48607683d30241) (w 0xc1a041c1af0105 0x1b1a0d7c3031242 0x20c08941218242 0x15c03b81190312))))) (q (q (q (q (w 0x3cc007805100be 0x32407080db01e2 0x1bbc09e815f046e 0x2f1c51184210d66) (w 0x15c431586e70dd6 0x68425181390242 0xb407684c5098e 0x26541878752805b)) (q (w 0x2814337408382aa 0x3b61ed86a5078e 0x163c2fb844b1649 0x6e45a141218b4e) (w 0x184409ccbef035e 0xb601686d482bf 0x95a0c4c06b009d 0x160c4d741af847a))) (q (q (w 0xc5c28082d70982 0xf6c1ef87390e1e 0x2dfc4fe41b18b2e 0x29c418f827901aa) (w 0x29c212cc0d30e32 0x34c50e850114b6 0x131c1c1c0d312e6 0xb7c12c86cf09fb)) (q (w 0x9660d084a3178a 0x9d407882fb0d39 0x4822a4c0d30476 0x34c4a986c90842) (w 0x9642a486d30c56 0x2e4439c4121805a 0x15463da89a704b3 0x4842a48a510d7d)))) (q (q (q (w 0x2d7412d402d805a 0x34c2a84121857a 0xfc1ef4551885a 0x255a303c0d704ee) (w 0x120c4dd89db0096 0x20bc52e4619898a 0x22a42bd857f0b36 0x140439d46958b36)) (q (w 0x1b264dd8a2d062e 0x2ea2369c21b0359 0x1540af471f8332 0x1cee05e80bf01de) (w 0xbba3a9c3f11719 0xd941b38777022e 0x2ee425d82cb17ce 0x112421f869506a2))) (q (q (w 0x4f41e98753084a 0x2dd40584117832a 0x2c609e83d3022e 0x3a40d8842513e5) (w 0x6ac1298173060e 0xf4c10e873b035a 0x1ddc3424117827a 0x2dd435884ef0eba)) (q (w 0xa5436081170dd6 0x1b94210813d0162 0xb405d83d30daa 0x45e0ca824c8163) (w 0x172c06482d30cb5 0xc0a126c6950362 0x1c7c12642d3826e 0x131c08b424d885a))))))) (q (q (q (q (q (q (w 0x7045a88832822f 0x209c16585cd09e2 0xa54126856b0ae2 0x1bac231840d022e) (w 0x10b436a813717ee 0x3a40af40b18162 0x45e05e80bf01a2 0xd0c1a0830b1601)) (q (w 0x57e02b815e849b 0x2fc0af811701e9 0xdf4459415f817a 0xd961ef87390d4a) (w 0x1b9c0af80ef0499 0x10c42398619072e 0x2fc2e983d3084a 0x1bac11b813d017a))) (q (q (w 0x1b2407686e682bf 0xf4c1f8823702be 0x10843758117017e 0xd6429d40ed805a) (w 0xb6c2ec8a1f131e 0x5cc18081b105c2 0x6b40d58253028a 0xa54360821d0e76)) (q (w 0x1b54375811701da 0x2c42e9802d0c02 0x45e0a58af681db 0x2c407685fb0dc9) (w 0x1db41708a2a81db 0xe644a483c71432 0x4dc2328a25085a 0x116c21686010a5e)))) (q (q (q (w 0x2fc2e980b101da 0x2c3a058c02d017a 0x3ec00740ed8c12 0x57e088811500ee) (w 0x1b1a0d8c355067d 0x3445dd40b18162 0xf6c0f9870e849b 0x12421b2c3650e72)) (q (w 0x1b2c54b801d0036 0x13142b182411452 0x9e406a8b5f0862 0xe0c11b831f04ea) (w 0x1c642518a710e36 0xdf60d080d305be 0x3545868179117d 0xdf435f821d04f2))) (q (q (w 0x5e616f80d30d9e 0x19121bec2df09f9 0x1444034869f154e 0x130c12081750d96) (w 0x9d413c8a1d0866 0xdf435f871b0706 0x2f1416f81790a5e 0x2c4069802d0946)) (q (w 0x52c0a289c68163 0x124654481ac82f3 0xc1c18182db0df9 0x5e611d81788977) (w 0xfc42fb842112d5 0x2c41e986ef0dca 0x15c649c875c89fb 0x69c02a81eb176d))))) (q (q (q (q (w 0x1561838253035a 0x89404682f50411 0x4ec5a685230322 0x18660f58a2884a7) (w 0x1aca32dc23b172d 0x109412987f11316 0x4dc3b7893f081a 0x14f457c42538b4e)) (q (w 0x1a7c08b831106ba 0x1814304865d0c7a 0x1f3c55a8319063e 0xea412986c100d2) (w 0x45e13686ef0946 0x4dc10e80550609 0x45a02ac0bd017e 0x45e05e80bf0176))) (q (q (w 0x94e0698acf1605 0x7ac12980551451 0x34c11d8a4704ee 0x128c37581170daa) (w 0xb405e80bf0162 0x2f8436a402d89fa 0x256c16b84251386 0x1bbc2d385f512f2)) (q (w 0xb6058802d0a5e 0x9404f40558d8e 0xf1c1ed40b18056 0x2b0a129c431022f) (w 0xe8c2a1854109b6 0x299218fc66f1636 0x4ec5a6435d8792 0x13f6043809e89b7)))) (q (q (q (w 0x1a6229ec0d7112d 0x16244a146858c9e 0x1a6611d89e88d2b 0x1a62352c56107b1) (w 0x10f44ad46b181a6 0x1afe22c8954887b 0x5360a6830f0925 0x27e2249cacf0c21)) (q (w 0x298a364c7090ac2 0x2d1a365c17b063a 0x34c538880505ae 0x1c3e42e88908d9f) (w 0x2e3a38cc0bb01e5 0x10941ef471b888e 0x1b3e06986cf0e3f 0x1afe4b086bf1755))) (q (q (w 0x144a369c0670da5 0x1ce634f887111aa 0x2a9a39dc47f123d 0xc743df475380ba) (w 0x8a611481c08eef 0x1e1e42c85031561 0x1e56404855d0e11 0xc1c18182191659)) (q (w 0x1f1602e89468f6b 0x1ca23e6c05d0fe5 0x11923e7c5050646 0x216c29d482793c2) (w 0x209e2168826905f 0x20ce2ed81f30a21 0x127c24d84830995 0x6b418484cf0286)))))) (q (q (q (q (q (w 0x87c03388430a86 0x158459c83de80cf 0x286210fc709063a 0xb6456844cb8a06) (w 0x20f6390827705ba 0x20a432581ef1255 0xad43dd482993f6 0xc423ddc837081a)) (q (w 0x20de1a0833b002e 0x1b3a03ac0750229 0x2f430a46cf863a 0xf542544843817e) (w 0x5c24a485b8ac2 0x1eec4ce4015802a 0x223a00bc5a709d2 0x1eee2318495944a))) (q (q (w 0x21c618e82df14e1 0xa3244bc9470cc5 0x175c593489981c2 0x222441d45d7943a) (w 0x22a602f88d09113 0xc96068832507bd 0x2a42459c3c91401 0x29ca461c31d13e2)) (q (w 0x176440248d185be 0x23560698a710ba2 0x1824186805f067d 0xe0421b8a030d0e) (w 0x254440283df078e 0x27c418e80d31506 0x1a1e1b585ce861b 0x29da44cc19b1131)))) (q (q (q (w 0x245e0ca828f0b2e 0x952490c21d0ebd 0x18f40aa8645056e 0x35c51f81871452) (w 0x8ec3cc80d504ea 0x12d41c5852a9257 0x15f45e483ef0402 0x8062c985ed0bde)) (q (w 0x2192295c13710d9 0x5d455b48658a32 0x24e62248bde82eb 0x1a9649383770d49) (w 0x9da493c22f0381 0x2f405f81750cae 0x1340ce49558476 0x220a4abc4b9096e))) (q (q (w 0x23fc1a048838bee 0x1e5c4f948ff81ea 0x27ca20bc417027a 0x1341464973827e) (w 0x265603286b29317 0x177220bc43f082d 0x2fac26049bb95b6 0x160426049c78906)) (q (w 0x27362c889cc93b7 0x26c219ac3e10669 0x28ba1f0c5210652 0x3c2290c4d909a2) (w 0x123a009c0f50026 0xae450f415382a6 0x229c32449b18582 0x110c57449dd929e))))) (q (q (q (q (w 0x169c30049e18b22 0x29324f4c5cd0b9e 0x2f0a026cb17009a 0x103c1a54a018586) (w 0xdc01c84ac940b 0x2e2474c8e901ea 0x2e61e7824f01be 0x3d412080370f1d)) (q (w 0x139413a82790026 0xeb4033403790fe 0x193c34d84e680cf 0x21be1d2886e9457) (w 0x16862d0859f14b1 0x51c46581c9034d 0x28b615f8300828f 0x261234ac4e90d29))) (q (q (w 0xfdc1ec4a5b8776 0xd6c5904a5d878e 0x134429b883694c7 0x29961af8a388a6f) (w 0x2732395c72b0869 0xb7c50e49cd8886 0x24de10e8936943b 0x127a138c2710ba1)) (q (w 0xe4c4ea4a7389ea 0xe4e0978591071a 0xcca53bc0c90e41 0xb8c45e4387870e) (w 0x157c2db82569513 0x2a4607289988b6f 0x2a5626b867d0825 0x167416f87b912fd)))) (q (q (q (w 0xf1c2188bdc8f73 0x2fc05e84130c22 0x3944254a9d8cfa 0x2ade10c8bca9563) (w 0x4323f7c59d0fdd 0x54459f4ac380f6 0x27e2563c2b10586 0x2af41ec49f98a06)) (q (w 0x10ec1f24ae9878e 0x2bde2ae83dc8877 0xca42c3840906a1 0x62c0ad44098906) (w 0x181430886310c82 0xec00d80d3019a 0x20040d680f701ea 0x1cd20c5c21d00d2))) (q (q (w 0xc120d6cae30a12 0xda43434af9965a 0x18221b4c56d0af6 0x291c45f456d817a) (w 0x2b8448d468781aa 0x170c132491b88fe 0x230a2e1c58b0afe 0x119a461c05f00ae)) (q (w 0xca44324ae18822 0x28b610e8a2c90cb 0x2642580c42b07bd 0xe3c1f34b038476) (w 0xec07a438f8716 0x7bc53c4b0780ae 0x29e623f84ad0e52 0x2c3e0e781c9060d)))))))) (q (q (q (q (q (q (q (w 0x1a4a3f0c0570fc1 0x14c1114b178906 0x1914308865301a2 0xc1c18181e70c9a) (w 0x2c6e109889080a7 0xa9e08782a70229 0x96a590c3550621 0x155a592c1c7038a)) (q (w 0x37400745578bf2 0xd4206ec90d01c6 0x12942eb490d8772 0x11da1eaca3507aa) (w 0xe3402345d79062 0x21640e288ca808f 0x9040ba438d89aa 0x2c9e1d48538946b))) (q (q (w 0x219210ac2150a85 0x263419948658b2a 0x16641f7492d925a 0x15c305498d81ca) (w 0x3245e74b3980be 0x2dcc2f94b4780ca 0x25c00c80f69693 0x15142e5401980b6)) (q (w 0x3243f5405b8b9e 0x1fae2218882812f 0x114c441c5911181 0x130c43248c18a3a) (w 0x20ce41985de90cb 0x224a558c13b1561 0x38c097489380da 0x24d609b89349697)))) (q (q (q (w 0x166412780df0511 0x2d7615a8934969b 0x1dc4768913124d 0x2dc60e38304924f) (w 0x4dc16f8037126a 0x4d609a896e96e7 0x241a4b7c0870145 0x71c01b49078b5a)) (q (w 0x2714102878a96ff 0x2fd24e2c5a70bda 0x140c4dd4b8d8556 0x2e3e102852c9377) (w 0x11fc46388e90f1d 0xac1b683148f1f 0xdb605f856c8057 0x2fd21bac3750d49))) (q (q (w 0x28022b6c2a503a6 0x1fca352c7b70abe 0x120c26648c78e96 0x6ac0b982350982) (w 0x2ad419f8535062e 0x292229ac0690342 0x8744c781ab0a02 0x99413f86169493)) (q (w 0x8141464617848e 0x165c0cc881b1723 0x120c4ec8692972f 0x9924ecc3cf001a) (w 0x99612382a504f6 0xacc42b825d16f5 0x15f4005858d0906 0x12e2005c0b5079e))))) (q (q (q (q (w 0x2cc005826513b2 0x2e2c684830b2e 0xa341c580df0661 0xab400686930972) (w 0x120c123800b0b0e 0x274a006c58d0b2e 0x185c057885704be 0xabc15482ad001a)) (q (w 0x120c2cb800b0b0e 0x9a2005c58d048e 0x5ac24c81dd0186 0x91c24181990382) (w 0x2e3a006c00b0b1a 0x97c2f2849909da 0xa3414485870382 0x91c05780b3172e))) (q (q (w 0x1a4c1c5800b0b1a 0x165c241800d0972 0x12640ee8268801b 0x2e5a057c58d02d6) (w 0x3405781c101b6 0x2e12384830016 0x9a40e083d110bd 0xcc44e984ed069e)) (q (w 0x1634004816f0932 0x16c5bc8496801b 0x14b43c884e91762 0x12e4025832d172e) (w 0x91c2cb819b0d26 0x3c24185f10b1a 0x1cf4377405b8016 0x1b8c4eb86e48167)))) (q (q (q (w 0xcc434940b58dde 0x1e440cc881b0a4a 0x240b789d304d2 0x1634123848300b6) (w 0x16e05a86ed0013 0x9a427f82c90381 0x12644e98313015e 0x3c0b7800d093a)) (q (w 0x12e425b881b0336 0x163412384830b2e 0x1e445ad400d8016 0x169c2918767016e) (w 0x120c2f8800913fe 0x26006858d048e 0x76c24c816f0629 0x161c1e8834d09fe))) (q (q (w 0x91c24185970f62 0x145c004800b0b1a 0x274c05740b5801a 0x1634123848302d6) (w 0x15142a38470815f 0x100c1a68315092e 0xab42c383d1080a 0x205414683f100b6)) (q (w 0x165c0cd86930096 0x2c2c682470906 0x2c007800d0a02 0x2de05780b50382) (w 0xd44202840308e1 0x14642a285470b0e 0x16c1f884ff0552 0x12644e9831304d2)))))) (q (q (q (q (q (w 0x2d405b816f093a 0x91c24185970382 0x2400685010b1a 0x2b143494009815e) (w 0x240cc8525172e 0x2600682470906 0x2c2a006c16f001d 0x13fa02dc597065e)) (q (w 0x12641a882c90a32 0xbc30e831304d2 0x2d62c68483001e 0x16c405a800d0939) (w 0x12dc0cc80af0382 0x16341238597097a 0x120c004805b0016 0x146c2e284fe801b))) (q (q (w 0xf340e085870332 0xc4c13483510b62 0x5bc24e849913a6 0x91c2cb80af001e) (w 0x120c02d800b0b1a 0x26004800d0652 0xf3c20480c30171 0x165c123832f001e)) (q (w 0x1d9c2d9400b8b1a 0xd3415684f909ea 0x127c0b58b50801b 0x16342d48351001a) (w 0x2e1a6800a80b7 0xbc43d8816b093d 0x2c1a885b3001a 0xab43df830900b6)))) (q (q (q (w 0x37c1e7899b0b0e 0x91c2418597001e 0xcbc25983170b1a 0x130c26286c50652) (w 0xf341a8400b8012 0x1d9c0b684f90b0e 0xc2424f88dd05e2 0x91c24185970f7e)) (q (w 0xca425983170b1a 0x131426186c502de 0xad4485400d8012 0xc2424f84cf1516) (w 0x1c0c00687050f7e 0xc5c2c682470906 0x131426186c502de 0xf343d4400d8012))) (q (q (w 0xd441898a7280b7 0x5bc006805b015f 0x91c24185970016 0x2ba005c3290b1a) (w 0xca006c58d02de 0x2c8c59040af818a 0xffc00f81cb02b6 0x8743df83011122)) (q (w 0x94406f899b05ae 0x2a2c37640b5848e 0xfd40ad800d0396 0x19d432386391412) (w 0xe8c1cd865d0cc6 0x22441ff853b1642 0xc2424f84cf1002 0x128c243821d0f7e))))) (q (q (q (q (w 0x442c682510906 0x1b0405a800f02de 0x121c19783290016 0x242598317098a) (w 0x251c1e383dc8017 0xe6c32e86630c8e 0xffc00f8b210746 0xc5c10e87bf1122)) (q (w 0x131424386c10dc6 0x286a005c00b0012 0x1baa05ac0ff087e 0x2e00484c30016) (w 0x7044e381991721 0x2de00582470b2e 0xe420adc5971131 0x3a0b6c58d02d6))) (q (q (w 0x130c37541db818a 0xb3405b425f8012 0x23b2132c269058e 0x1f5c00781fb040e) (w 0xe5c260826901c2 0x4c435981730286 0x19c40088911492 0x120c2cb806901ea)) (q (w 0x2c261858d048e 0x2426286c1043a 0x9920fdc0db0192 0x8740fd88910286) (w 0x97c2c682470d82 0x2ca0fdc009098a 0xa344cc850105ae 0x1bb440081730982)))) (q (q (q (w 0x1b04123821d0b2e 0x131412f800b0906 0x2acc36040b38012 0x7ec05d80b30192) (w 0x76a059c009098a 0x10840af41db8186 0x1acc37280e105a2 0x62c0338131026e)) (q (w 0x2f9405d86eb0dc6 0x1b042c68251090e 0x131426184a301ca 0x1302033c0b30012) (w 0xbbc4cc842112f6 0x2004372839702e6 0x87409881371492 0x1bac371818b00d2))) (q (q (w 0x9441f885970946 0x5b20c5c6c1048e 0x2dc1a882cf13da 0xfcc2d5846b0882) (w 0xf3c1f5858707de 0x2c033818b00b6 0x121c00484c3098a 0x120c123858d0166)) (q (w 0x2e3c14640b78b2e 0x34007819b0982 0x2c033818b00b6 0x121c00484c3098a) (w 0x120c123858d0166 0x173a0b6c0b70b2e 0x2d420fdc5c908da 0xa343c881fb09ee))))))) (q (q (q (q (q (q (w 0x15f412384b10a4a 0x11041f3859707de 0x2cc033818b02da 0x121c241858d0986) (w 0x97e00484c50016 0x996034885d0355 0x28604783b50141 0x2841328bc70d5d)) (q (w 0x8cc05d80270042 0x7ec0b784f704d2 0x6640cd8791001e 0x15f412f84c102e6) (w 0x62c22083ef07ce 0x130c262800b00ce 0x163405984870012 0x2dc2cb8483048e))) (q (q (w 0x76c134402782da 0x66c3c8800f02de 0xfcc1c784c10332 0x19c0c5816d004e) (w 0x2426184c50016 0x91c2c680b3090e 0x9e05b85970906 0x66c26085e70519)) (q (w 0x16c229800d001e 0x131400580670316 0x2cc24380090986 0x165c24182470b1a) (w 0xfca006c027016e 0x169c00683e70eea 0x2cc033818b004e 0x2426184c50016)))) (q (q (q (w 0x1e12004c483090e 0x7a4299838107ee 0xd7c18085df0bba 0xafc392859d1266) (w 0x79c1ac874e8017 0x229c18383030b82 0x1d741a8400d929e 0x1084168813d16ea)) (q (w 0x9e02a85fb082e 0x16f45b2835f0f05 0x16fc1fb859d0e4a 0x1cf438683810b3a) (w 0x218c4cf872880b7 0x4c01f868680cf 0x34c538871304f2 0x2ce07483028143))) (q (q (w 0x166c2ad882b0be5 0x5b623e8820816f 0x62e52288950f85 0xb0418081c90b79) (w 0x138c187833a83f7 0x8ce335823706f2 0x298c3d28359139d 0xde401a860a84bf)) (q (w 0xf1c1e4874f0466 0x1a6c39a83df07b2 0x19343278649143e 0x1c340f98734806b) (w 0x9ee02583348467 0x10ea146c13f16ed 0x108c5de42a5879a 0xabe22c8392855b))))) (q (q (q (q (w 0x2c02159c13b1095 0x2f45ec42c78632 0x57e09d815e8593 0x230a178c2dd09c9) (w 0x77c153432d80d2 0x10fc5a241df86e2 0x7dc4ab42a78832 0x10f2198c5530972)) (q (w 0x85a19ac5f90b5a 0x7dc25c434d8582 0x7de2c7857b0f62 0x1e921b8c44b12b5) (w 0x191c3408a590826 0x167c1fb85be8723 0xf260e2848e8727 0xf4621082d10229))) (q (q (w 0xfae14d829904e9 0x5bc0b28bd50661 0x235c4a184830b2a 0x5d2198c58d0986) (w 0x9042af826f03f6 0xefc481426f8486 0xe5410285288807 0x1016071832b025e)) (q (w 0x3c0ed807707a1 0x2bba204c1410496 0x9bc13c443b86f6 0x1cd2137c2df04ea) (w 0x12ba1bbc37906ee 0xcfa1bcc1eb03e6 0x11e221ec3411642 0x1d7a220c47506c6)))) (q (q (q (w 0x21fa229c1330442 0x181412080ab0542 0x73424686310c1e 0x11fc3b488d90036) (w 0x3fc20c840a8157 0x6ec16c80368543 0x11c60b98a0688db 0x11f62d680ff1691)) (q (w 0x12362d684510bd9 0x127e54083171211 0x1df2258c56b11f9 0x231c5db44b3848e) (w 0x1a8410e8a4489cb 0x13e606786571452 0x3c19789db07dd 0x109428084f90022))) (q (q (w 0x188455688b702e6 0xb14125829d13ea 0x16540e382df10fe 0x139436880c90dfe) (w 0x24d437a8b73019e 0x1d7c44a82df10fe 0x119a27cca67026e 0xc9c522839d14c6)) (q (w 0x190c32586670d4e 0x22dc0c3863d0c82 0xb1414e89f5155a 0x13940e3876d14ce) (w 0x1d7c44a8b73019e 0x4dc49a82df10fe 0x10442dd45258946 0x22dc0c5874f14b2)))))) (q (q (q (q (q (w 0x62e2ce873d0572 0x1db444a84a30a4a 0x4dc3af81c705be 0x22540c54525926a) (w 0x62e0e382df0eda 0x88419581890d6d 0x1a9c1a98a4506a2 0x18f4321800f0c96)) (q (w 0x5cc51481870022 0xa744fa8aad116e 0x62c27c82c50f2e 0x1bcc36686c30496) (w 0x3240e3876d14ce 0x22545b980cf09ca 0x24d416f887f0ebe 0x3da0c3c525026e))) (q (q (w 0x24120c4c0f10f8a 0xe74570418b8426 0x2afc21584270696 0x137c53e8a8a853b) (w 0x8ce2168232873b 0x192c59c81b10681 0x6c6289869f0d42 0x17a226fc3331019)) (q (w 0xcdc1ec44e588ae 0x144e427894489f3 0x17a2114c22f0451 0x27bc45f45258ad6) (w 0x151e48c86148a53 0x1fea2a9c5311515 0x2994545458780f6 0x1ec43cf45ab8e4a)))) (q (q (q (w 0x39410045b18382 0xfbc25a85f28403 0x12d62d3860287df 0x119a05cc0fb0171) (w 0x2ce4521400d801a 0x1dbc1d484110682 0x7940f484ae8b67 0x16ea2e2c379060a)) (q (w 0x1186208846106b2 0x8522efc2dd0c1d 0x14244db821589b2 0x9c440c45e58752) (w 0xb7c0bd849e84e3 0x135c5d185bc893f 0xd3c48345e78746 0x111e2238b668bdb))) (q (q (w 0x6a22f8c35b0f8d 0x32c492461781d6 0x1906069889c8c3b 0x22fa18fc60b063d) (w 0x30445f4647940e 0x4b408389128cbb 0x2bc2083c08d0276 0xad403a46758a2e)) (q (w 0x3dc05d87810132 0x1d6110813300ca 0x2663a782110c45 0x17b2343c2431469) (w 0x185c39b45ed889a 0xb8c06580cf0942 0xb8e0bd87990d32 0x7d2150c43f0541))))) (q (q (q (q (w 0x7b4287817f13ee 0x231c32b417f85ca 0x9dc0f58b9883db 0xe7a0fac23b0e42) (w 0x96a1cfc34b1486 0x12861618a8b039a 0x12ea30bc4111525 0x28ba25dcbed1686)) (q (w 0xf02349c257017a 0xc4c1a843c18712 0x1a662af89328627 0x151e05f80bd0a8d) (w 0xf02357c8f30271 0xeec23d436786ce 0x11ee160864e8783 0x62234cc69904ad))) (q (q (w 0x62414e45478a8e 0xe00186c68313 0x106e20d842306a1 0xd2211cb0701d9) (w 0x8d201ac7e70632 0x45a18cc5190652 0x7944954117884e 0x1b0e22b80dc8a33)) (q (w 0x2cb406b801b0c21 0x281c12a8257147e 0x35e11d879904ee 0x1b1616f82dd0e7d) (w 0x1a1e13a868704f1 0x289a193c3270679 0xafc0d1433d94fa 0x68c29e8b9c8d9b)))) (q (q (q (w 0xbd4096453d8476 0x1f5c56146d1811a 0x30c07d86d10492 0x43403d82488de7) (w 0x81c05146f58da2 0xf02103c9ad0a5a 0x1dc1e143c18282 0x1caa1e1c7e3021e)) (q (w 0x2ca445f452d8b46 0x296237fc5650486 0x265407a47038a12 0x1d7e15f869c8e0b) (w 0x9da3b4c1731369 0x2d842de477595a2 0x2554324477d8586 0x1e0e11d8a010d3a))) (q (q (w 0x1ef22efc2d90bbd 0x1e7e2f485550b36 0x2c7a3d4c7c90d8d 0x28e43f747b188b2) (w 0x20241ea88d48f7b 0xe421eac0d30a06 0x2a24569843305ca 0x167450c87350e7a)) (q (w 0x274021838685cb 0xe1e023807b0fee 0x17aa3e1c393086d 0x219a2f5c51f12ee) (w 0x10ac44547c588ae 0xd3c226892c8f8f 0x1f9e20784628f93 0x1f8a3f7cafb0e9d)))))))))) (q (q (q (q (q (w 0x1f8e146812b14b6 0x15bc2c2829304c5 0x173a3fdca1305e6 0x17f44c6858b0afa) (w 0xbde1f887fb05ee 0x162e28588af0a81 0xaec11e889f0d25 0x1b9a349c59d0562)) (q (w 0x14bc2618365029a 0x73442c43658946 0x4dc58788ca8987 0x256437386e502a2) (w 0x17d44b0841b133a 0x1ba415e82170d66 0x70c3978251005a 0x17dc225897282a3))) (q (q (w 0x8644f286e50842 0x1acc1e981510dd6 0x2cfa0a8c2bd042e 0x2c3c1838933038a) (w 0x10344ac47fb857a 0xd2610c83490dd6 0xa9c4ae8a1506a1 0x202622583bf0bf2)) (q (w 0x19ec57585150a7d 0x280c345869106ae 0x2bdc1ed837b086e 0x95c0a780bd01d2) (w 0x15742cf8b3d1322 0x1bac3db84d90abe 0x1b9439783491012 0x70c3fd8131026e)))) (q (q (q (w 0xaf410b86b30372 0x544376414f8dde 0xb2a0a7c6ef029e 0xd443ae807d1226) (w 0xefc2fd8b75054e 0x1c920a8c421027e 0xafc4998b63152a 0x11c50d41b98b3a)) (q (w 0x1b54072898d0012 0x1bb422288a10f72 0x26c07180b4854f 0xad4088811303b6) (w 0xf340dc86c7054e 0xed41a883f501fe 0x116c2fe84770776 0x174c22286ed027e))) (q (q (w 0x21c3fb409b8dd6 0x15b405141b983b6 0x48c1a8807d0226 0x24e4239843f024a) (w 0x29d43744123827e 0xd443cb86e300aa 0x4fc49c81230776 0x108437786eb05ae)) (q (w 0x4963cb83f08247 0x1d5c5c684fb05ed 0x28c035804303f2 0x47c07e811b09fa) (w 0xb441e8811303b6 0x1f409f84210d8e 0x84063404388d6 0x28c04f81f909b6))))) (q (q (q (w 0xe5204fc0fb023e 0x136c1a8832b040a 0x1dc080807d001e 0x27e08f80fb013e) (w 0x23c36a8a771435 0x1f403d83511562 0xb2c2b68910818f 0xfc404f80c70226)) (q (w 0x11bc21082d7027e 0x240204fc25108d6 0x1e740cd8009099a 0x38c20283950e86) (w 0x23c1f884090656 0x27c363804306a2 0x4fc2fb846f08d6 0x21c071812f0087))) (q (q (w 0x1e5c510840908ee 0x544210813f088a 0x57a04fc6c707e2 0x11145a540c783b6) (w 0x46e043813f07e2 0x57e23b844507e1 0x4fc08d81250086 0x1ba208dc1510842)) (q (w 0x3241e280551076 0x1e5c05a87710dc6 0x46c2348a2101fe 0x27c1288421010e) (w 0x11bc20b8a208237 0xb2c4c183508337 0x7e6096808d011e 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1026874047126208553),(3,30239321489415),(4,127008962437301),(5,572025878998401077),(6,37782510945688110338900000),(9,2147663877),(10,59380405968901),(11,633902378470253129724186075168),(12,360305563516649477),(19,1139543212379873367),(21,1613965),(22,1139537711398051893),(24,13691822245),(26,1416267481563153874216585487480240383430344748),(27,279253416419786774),(33,636377653606226671751524769937),(35,15436669071),(38,1148550411634647175),(39,7305658333200229924999),(41,2271845295311850058362288504717316),(42,139103724535895),(44,26391030841351),(45,4686036006255144190012),(51,110621361578704934185582662),(56,11275468937),(57,131953274978448),(58,990879886535688209),(65,55528894136325),(74,571993285661066193087746924678),(75,10134560800),(76,269901155030468521481365495852),(77,76171182086307895458275455),(79,1139534415346671668),(80,47832917008416),(85,2089338273617826009991372601466886),(87,7231938918596048126085),(88,7674732831760427630725),(89,34088887181333),(90,1013430322749120654),(91,77078097798420454123036742),(92,118209782120595),(96,22542538678277),(99,990895284262412422),(106,47832917008403),(107,3726634149045950914598),(110,1040453574210543748),(118,252556090025577527100190015492),(131,72845971923003323599675537),(139,53332421566486),(140,8301732974134400450693),(141,1139534415346671751),(142,436899747497435168),(144,29140078297108),(145,628950013370514389000873476241),(146,16980336857),(154,6509740049),(156,1819524076029780000),(163,463926289976598566),(166,55531914207237),(167,69275071455277),(168,139104395993233),(169,486444291670253573),(173,1040435979809603719),(175,9445746396616292171936),(182,9076870067981147463751),(184,604183654732200676539210301577),(186,17531453724441157293981700),(188,1764713253186938012756388855562244),(191,572013781216280623),(195,572013234279079976),(196,37783101264014815430705172),(197,68722496970784),(205,1139534415347196049),(209,279256165937225769),(210,234199826416320516),(214,572025879736737840),(215,32989308690452),(216,311994743918447590107106361362),(220,62870821134044052854055057),(222,220455974060076),(235,9002839869819446468756),(236,4949472500775113761823840770670740),(237,12147925126),(239,76171182140351088638034068),(246,1787959292192882711),(248,5132068673494926788620288161873952),(250,255033179546553311831286497284),(251,77078282337941882249027756),(252,626464763378940312633465847953),(253,68727664525357),(256,77380661375799829842084023),(257,68010157747887788702957702),(259,628946084324630586615332479116),(266,563012081197359145),(267,4026900497),(271,10847149437785720930344),(276,132503634845841),(281,572025878663061551),(282,1071984270166769830),(283,69826572378191),(290,14646976032994075500562),(292,140199880671404),(293,14429888659),(294,47831507533831),(297,69825095983126),(300,574473998380395573308752715798),(303,69827377602630),(304,846777897163456660),(306,131951059345446),(309,101167217877125),(311,4686035974914968829956),(312,463922444504653879),(317,126458401448087),(321,855785096552431766),(325,9076653869361651949718),(326,1013423728363749521),(334,15053106176229332672544),(335,19042574141505591390339090),(336,137454054760658),(338,9076811514592278274183),(342,1153060606586601646),(343,9408807865323961450646),(344,563017031214342189),(345,999899734134145169),(354,4575067281746565644332),(355,53332153065494),(356,3557064723),(357,16980091054),(361,6510067772),(362,1148553160883421371),(369,572013781216305193),(370,38388006967750141160382519),(371,4648863265240792809516),(375,1040432131183337622),(376,30239724142614),(390,567510184340676663),(393,1031444175261311109),(396,8892375605649576943782),(399,2576145821316349534419402820206596),(402,56631157776391),(403,807167736395668423811933470726),(406,463924643527835657),(408,596759038729724023150615118005),(410,1148550411634614491),(414,267425577478554614063455223854),(418,1576329145255452749),(421,224306412503116),(422,8388976657),(430,51682885427219),(434,4888637664358511556523393984831510),(435,1080995317242536077),(436,1139535514053419196),(438,216057591799814),(439,77380661434362020106969276),(440,9445881521099398504673),(442,56630687965263),(443,69827377635407),(444,56629546967087),(446,8892371067959182549047),(447,38387453479846891496267846),(449,8560329651539981877303),(450,1139543212245655733),(451,8486398587000874860689),(454,572019281996062765),(455,1076479072627450006),(456,2576175538829280073252304631316526),(457,68725852823612),(462,572025878931587117),(463,1010278759292085874705953980433),(471,508967237542346769),(480,9445746396616225038481),(481,594277717488728213050944028805),(484,486444291670286381),(485,1751949738842415122),(488,9335065910729732423820),(490,4686022496006085206071),(496,9408884439714182652111),(498,9076798002144061571207),(499,999917878962077846),(501,33539064520726),(502,130300450308196),(503,42374213577181429352227435052864430230),(509,441403896880578610),(511,5369282601),(513,72846082454832482526281868),(515,14905230449475850674213),(523,140754468741339),(525,16980353230),(529,2068939489489641863547187101761540),(540,4649007398023202455628),(541,69827377619015),(542,1459221259547115524),(544,9445746397715736666272),(547,77380661380305079072579744),(553,69826572115985),(560,563017030140936269),(566,32439284269078),(568,91815059841043),(573,1842040971165384750),(574,631423777828923345248166854816),(576,222108194734179),(578,75566940623003356736667826),(580,463909248687333417),(582,1153061708849963198),(584,1955571067137462280200),(585,14942254543110095839236),(586,37480279499793302372859936),(589,1062977070777794724),(591,67103352950395507508174889),(592,572025875709927444),(600,1130504673687797908),(601,7932928714644005372054),(602,1157565308813050080),(605,1819524072003149856),(607,463926290647785513),(609,4685981958108189401125),(613,572019281995980887),(621,1139531663681945745),(623,609136020865056176677292982406),(626,9445881521099734106327),(636,423386199232225349),(638,7674566190327542120583),(649,609138741132487128346504085672),(652,2069055869756830250668593640701991),(653,74357830281905344559308966),(656,2535581007850779731441294495596550),(658,9445881518900643741918),(660,3210048749388089573380),(661,6509895700),(662,38387933104204405648506956),(666,609139043659274545730377252905),(667,97927603583770076916531249),(670,215419702752330950350376943620),(675,1842020079907446816),(676,47832447229972),(679,9445818464106941382829),(680,8560329651540653170743),(681,4686036006805504139324),(683,77077913376038260135559344),(696,9445881522748665733303),(707,8892267487368991350926),(709,572024230469304367),(720,4612240023311276949550),(725,4686035997458245992508),(727,113260906021007),(728,631423173033954123608812273836),(729,37783101264019216564535314),(731,563017579627978772),(737,9482766002593493065876),(738,56629546836000),(742,1153060608667254972),(744,56631157776406),(746,4685972948162437439538),(747,633893310382759229058416877628),(751,213859239911468),(754,21104030014093996090214894626947915817),(755,563017031214538785),(757,633902378359595188228338614447),(758,77380661402831324217827543),(759,1153061708313116862),(760,68727664648261),(770,213856219611140),(771,423386197420032007),(772,216055242866692),(773,218254266122244),(774,8191178623127905370262),(775,213858904293420),(776,222652312633348),(777,3318039),(778,224851335888900),(779,314474553005990655443782287404),(780,30829932870091758138081284),(781,3350799),(782,255033179546539802133392449540),(783,3252501),(784,69825297080375),(785,33853944789827131569438764),(786,688378080897308045903734677522),(787,3252503),(788,2515298598551167508531403343364137),(789,16980549684),(790,69825498677335),(791,3219739),(793,3219749),(794,3252517),(796,3350821),(797,77078319285472674971369662),(799,3252519),(800,47832447131680),(801,3350823),(802,216057927548972),(803,26296165952674365354065924),(804,217707194990636),(805,216060075294796),(806,222105241501740),(807,224854020571180),(810,220458121805900),(811,218256749289476),(812,9408947493957323702462),(813,91812912341014),(814,1918646052142645919750),(815,3252549),(816,3318085),(818,572024229395554336),(819,3318087),(821,222657145061452),(822,1801492083522560018),(823,217709342736460),(824,1837518131762454546),(825,224307217989731),(826,9408924972110761935031),(828,3318097),(830,3318109),(831,3318111),(834,33854018585804027250196524),(835,2287643987311497232388),(836,192965498683396),(838,18135842856281024290144260),(839,18135842856281025699545094),(841,38388006967722100727808006),(842,1139543212379906212),(844,563009331076177940),(846,32989040254996),(849,68727060865041),(850,563012079385419817),(852,62126567981073),(853,63777626210742464689619076),(854,454896551270432809),(855,38387564173826530413551648),(856,463918594066391081),(863,1153061708514320556),(865,1148544913069760644),(866,33551454981412405790564396),(868,60480052510807),(869,56630687752233),(870,562984041973194793),(871,1153061699252314167),(872,9408839372927153684625),(873,2751758353),(877,69827377455136),(878,563012082606833717),(889,9408839376225688510609),(890,631416522355323563336361214097),(894,222105241526313),(895,3209981195395692404740),(896,55528558764037),(897,314474553079813667132507897902),(898,9663938582),(900,56631157776466),(901,846777897163497605),(902,69827377741886),(903,131951059345444),(904,1071984270166614182),(905,47832447057940),(906,572024230469492798),(907,1153061708313116883),(908,9999400968),(909,1148557008704381135),(910,1013422079700615318),(911,122601385541654),(912,34088551882774),(913,9408839395470833500310),(914,69827377725500),(915,846776246486589580),(916,60480052568134),(917,3542202753600629358668),(918,9408979020803848503477),(919,17114325164),(920,1148519072331514006),(921,1148519072331612310),(922,69827377872990),(923,30240126828564),(924,970583076095590595141503926313),(925,463926293466570784),(926,69827377872958),(927,38085258954455229361668140),(928,69827176415287),(929,1040449722765156487),(930,9408979022453115945148),(931,2875675),(932,1112492474403037332),(933,30240126607365),(934,9445872508951536042172),(935,3320765255823988736044),(936,139100570427539),(937,55528357437445),(938,1153060609606779061),(939,105015844151461),(940,1153060607593439420),(941,9445872508950931939516),(942,1153060609002676412),(943,68723168157716),(944,945856537129287827),(945,1139511873076895892),(946,7010591510958125162646),(947,140200551833772),(948,9408924972660920205351),(949,1153060607592603709),(950,69825498669118),(951,7584096348),(952,9335052421375286984858),(953,572019281996005438),(954,2068949397241602388652804836343814),(955,56630687858729),(956,572019281996062790),(957,572010484828921878),(958,563017027187785773),(959,69822679760934),(960,7583793169),(961,37781145733485025370161193),(962,33854018585810625662386222),(963,4685981960860659916841),(964,69825297047590),(965,9445881522749001547998),(966,9408979020803647135934),(967,255046175609776619139333505028),(968,139100905971886),(969,32989040255012),(970,572019281996005463),(971,16980336855),(972,34088551882790),(973,626464158473250091408106291333),(975,42540468488705584999568901700238418012),(976,74355948497810652302508182),(977,1139511873076895877),(978,69827377856604),(979,69822679785510),(980,9002857885867223064628),(981,62128917282848),(982,633898146676441616215547707565),(983,936845489248256136),(984,77078245480468785201938582),(985,68723033899040),(986,1819516375891632160),(987,68727664943149),(988,572025879736582199),(989,4575229431126910681120),(990,314474553079768623989408776268),(991,4698177577),(992,68725651185684),(993,105785658358789363949223996),(994,9445881518900375117996),(995,53332153065504),(996,9408947489558740271319),(997,9002857885867559002276),(998,29139809861637),(999,508963389520404559),(1000,553977392339886100),(1001,495452588020785190),(1002,9999556640),(1003,12685058222),(1004,68725651431484),(1005,62128917086216),(1006,69825297104947),(1007,1148553160883396798),(1008,3691249671),(1009,68010268680573601973452945),(1010,1153061709319823535),(1011,563003286044237856),(1012,30240126844950),(1013,77078356133924276428005582),(1014,69822209974304),(1015,37782916765043935490195500),(1016,1148555359906676919),(1017,29139205685253),(1018,55528894308390),(1019,7674638263316085088398),(1020,29139205799955),(1021,68723033874464),(1022,31131979875570177766735876),(1023,33853944789819433645621292),(1024,3221561382),(1025,60480052420678),(1026,495452589698629654),(1027,1148531716178313370),(1029,8117414164280642797713),(1031,9445881521099733999806),(1032,60480052568102),(1033,74356280539203979342659716),(1035,38387490413869084560539692),(1038,572019281995808830),(1039,563017031214735420),(1041,563012082606833700),(1042,8781690611216795689105),(1043,572010484829118496),(1044,311994743623349231121865490508),(1046,463918595072901142),(1047,631424986976067842365536960560),(1048,121504558719036),(1049,110621398517234025747955790),(1050,846777897163235461),(1051,1459221260218761286),(1052,131956831412335),(1053,56630687973398),(1054,252556392699817353217094893574),(1055,572025879736934494),(1056,8892371100950437871782),(1057,224853684822022),(1058,9445881522749001416894),(1059,74355727132375417770549383),(1060,60480052453414),(1062,8449437547608159715461),(1064,77380661434328480975610037),(1065,9076626847213997645974),(1066,76473819184913246393303190),(1068,572019282331623472),(1069,495452590235639891),(1072,8191183131675536392342),(1074,1085494519158989007),(1076,9445881516150925017260),(1077,9445881518899099713708),(1078,2751725588),(1079,508967237811183693),(1080,69825901289527),(1081,3173083187703512612868),(1082,8892375605650314944687),(1083,1148557009375109293),(1084,4685972947612547407904),(1085,62126433837088),(1086,77380661294669605875671081),(1087,4161200147),(1088,283757016315666464),(1089,9408979020804720935127),(1090,16443154556),(1091,1080994217999442092),(1092,463918594536169494),(1094,626473226744986180251499757600),(1095,558497487125069900),(1096,3221561380),(1097,7674638261117061832837),(1098,69822679752751),(1099,178676478173188),(1101,1008928376751702166),(1102,2751725590),(1104,1135032458946682940),(1105,441397847553171511),(1106,62129789739056),(1107,8389361723),(1108,6778568709),(1109,9408965508355497582782),(1110,247724370938896392),(1111,69827176046639),(1112,9002857884217284788372),(1113,6308945939),(1114,8523595835),(1116,33853465129440271045066768),(1117,56631425687559),(1118,69826370846779),(1119,234198726703366148),(1120,1148557009375387855),(1122,38386863166017186210103340),(1123,30240126795781),(1124,8892262985418631422092),(1125,59380540940324),(1126,56631426277455),(1127,2751774756),(1128,4685981961960171429943),(1129,54429986775062),(1131,9003096605238333579460),(1132,59380540940356),(1133,55531578957860),(1135,968378385771675814),(1136,11207516196),(1137,77380587498732848476881044),(1138,37480832969660160073408558),(1139,454917444944371744),(1140,463926293533294599),(1141,999917878961684551),(1143,1148557009375518901),(1144,633902378211985201893505482950),(1146,1783495277937418316),(1147,14967038078),(1148,1148536114828992690),(1149,6510329873),(1151,74357129229057795259891720),(1152,70126220933327874010955926),(1158,1085491219885859022),(1159,1148536114828992693),(1161,8892267488468502978700),(1162,6493974569610130817159),(1163,1040435979809628329),(1165,56631627210784),(1166,12027736550504988786756),(1167,463924644199129120),(1168,572019278774345760),(1169,56628540227631),(1170,255033179546539802133392408580),(1171,72845455315073572302602373),(1172,14027382852),(1175,68723436593188),(1176,5172623582532897679568312717508646),(1177,68727664902197),(1178,69825498415159),(1179,563012083211083817),(1180,8302025743848468381841),(1181,9445872513900143747292),(1182,8892375604549394137252),(1183,62128917299232),(1184,76473782494107423842164917),(1186,609136019573626447386241253544),(1188,3468393257657849970692),(1189,1031425481885761669),(1190,563003285842878496),(1191,68725651120160),(1192,47834259308599),(1193,6509740052),(1197,9445881521099398504670),(1198,9445881516150522241214),(1199,1153061708313141438),(1201,4161085457),(1202,69827377741879),(1203,9445881507353825247377),(1204,9335137996365948010660),(1205,1153061707440685272),(1206,9445746396616225063007),(1207,7674638256168252833927),(1208,572025878663061559),(1210,572025879736934462),(1212,1148557009375518910),(1214,1139534415481462938),(1215,69823015346224),(1216,9408852908469007302810),(1218,1013431976446263501),(1219,69822679760918),(1220,69822679785494),(1221,74356280566225577106915463),(1222,999917328870719671),(1223,62129789599785),(1224,68723033915428),(1225,8892253978219376681096),(1226,1179657),(1227,62128917037073),(1229,7932955736241568268438),(1230,1148557009375502556),(1232,8449437548707872800916),(1233,30829748465705265861550086),(1234,68725986803765),(1235,423386197419933718),(1236,1148550408278778001),(1237,1013422626436186257),(1239,8523251547150365376678),(1240,38388006886672702141603886),(1241,1837528577726980174),(1242,9408924972660920205478),(1244,88859848212345678522023942),(1245,572019281995743270),(1246,508963389252026455),(1247,110016271317446433922424869),(1248,423386197889835030),(1249,51682885484599),(1250,77380661434359821083853020),(1252,131957436235919),(1253,391858251249393671),(1254,1148557009174143191),(1256,572024230469492791),(1257,9003056068993060470933),(1258,631423777755100336306609701014),(1259,572025879535558743),(1262,1783494178089844768),(1263,131957302001805),(1264,1148557008301646014),(1265,557139514502138156813596590216),(1266,6510051376),(1267,9335137996365679403184),(1268,76473561182726933536538812),(1269,140754468692149),(1272,6912925715),(1273,9445746397716005175456),(1276,572019281996038231),(1277,60480052568151),(1278,47832446959624),(1280,562979093835259945),(1281,4649011904371877331020),(1282,15053106167432971141196),(1283,47832447107091),(1285,88255274414892394825711620),(1286,14315123789751604518916),(1287,1004359347591372841),(1288,1148555359436914863),(1289,9408852905719624155286),(1290,9445818456959444689056),(1291,62127776063527),(1292,69826371084375),(1294,69826370789398),(1295,38386900045993434027507756),(1296,123709689569425),(1297,140204712927415),(1298,53332622811168),(1300,30829305680793252013326340),(1301,37480722248663321169739820),(1302,563012079989465129),(1304,17531416839961858464342022),(1305,572017631654699070),(1307,454892702778335252),(1308,432396697558696012),(1309,51682885648463),(1310,69824827506767),(1311,55528894382125),(1312,1031427681043259561),(1313,1783478785128718412),(1315,47832917008437),(1317,117661570228361),(1318,1148550411634647206),(1319,454892702644117512),(1320,47832447131668),(1321,4990062091780815740242813030621350),(1322,463904850171043881),(1323,463901001410486280),(1324,37783101318059662709833774),(1325,1013431976446238865),(1326,51133398310982),(1327,13691822229),(1328,391851654179504150),(1329,6241755206),(1330,490945142183379022),(1331,69825498636343),(1332,11207573545),(1333,572013783363805225),(1334,6510067760),(1335,391851654649405462),(1336,47833453936695),(1340,311994743623349224523654709292),(1341,83020040822866),(1343,31131795439656287464644612),(1345,56630687752199),(1346,1112492474403037348),(1347,4501446958981254275122),(1348,69826370822199),(1349,69827377856572),(1350,572019281593294880),(1351,572025879736934455),(1352,1148536114761842854),(1355,34156176249234388490338350),(1356,310776963000320006),(1357,2140070035821533782020),(1358,1002769818758124531896023425045),(1359,34088820334630),(1360,572024229798355023),(1361,14942326625993236824068),(1362,69825901322327),(1363,55528357437448),(1364,53331481591816),(1365,277313379838514095941117673481),(1366,8523726907),(1367,4686036006805369921598),(1368,999917327058567313),(1370,5369266217),(1371,62129789444141),(1372,62129655382057),(1373,62126568210473),(1374,68726725271643),(1376,68726724976693),(1379,563012082606710829),(1380,68727060545581),(1381,62129789599789),(1382,14831984737),(1383,47832446869511),(1384,30829748429675369062522886),(1385,563017031214809165),(1386,6375989316),(1387,222109872152620),(1388,572019281995743291),(1389,67627347927078),(1390,68725986926624),(1391,2287666511357753499685),(1393,62128782958640),(1394,7583809553),(1395,37936372719621),(1396,563009333156831302),(1397,15089900570890291265540),(1398,77077507516117049700319382),(1401,1148557009375518903),(1402,68727664844845),(1404,1819484489249030176),(1405,8389492795),(1406,69827176546359),(1407,4095641094161963606038),(1409,68723168157732),(1410,6510313552),(1411,2617507847),(1412,722987208006830026910370938884),(1414,26391030702085),(1415,7315234848),(1416,29140078370836),(1417,490917101146767368),(1418,69825297096763),(1419,8560329707622524969126),(1420,9408695262138332397718),(1421,3020234788),(1422,1148557009375445175),(1426,29140346839060),(1427,62129789829217),(1429,855785096552431751),(1430,222105577119788),(1431,69827377356839),(1432,237713202851774116047855476780),(1433,9408879910273146044582),(1434,9408924972108949561510),(1435,68723637968928),(1436,26642366473),(1437,7231862348606625349765),(1438,68726725247029),(1440,247606748421128088847904817158),(1441,222105442885678),(1443,1237009),(1446,968375087236694163),(1447,14315123785353289572356),(1448,12819292332),(1449,118478530806414892184436742),(1450,508963388110798895),(1451,62126098341920),(1452,10847144930335655264275),(1454,103912372445239),(1455,572024230469156911),(1457,1819524076835577909),(1460,76473450434700800018735264),(1461,69827176136751),(1462,69826572550191),(1463,88255274419400942389723140),(1464,34088954470432),(1466,9335137992517053178016),(1470,572024230469533743),(1471,2287671014957112360982),(1472,15101305038),(1473,279805279438555332391464910852),(1474,62129655373872),(1475,1148555360443424943),(1476,139104261497021),(1477,180241),(1479,1144046262788145343),(1481,572019281996062807),(1482,5172633493308612027649046307143830),(1487,72846340961463739788607638),(1488,53331011706888),(1490,60480052453383),(1491,9445881522749001294014),(1495,1139544861982810300),(1497,8191178622027588354190),(1498,2751627281),(1499,2250741493062791380996),(1503,1819516376025833504),(1504,9408884439714383716527),(1507,163857),(1508,1130507972356915350),(1510,238718270792957957),(1512,2751643665),(1513,77379554490089513927573649),(1517,3726512548007116963846),(1521,139103322218702),(1523,9445746396616090845344),(1524,1819487788119498793),(1526,69822142816288),(1531,69826572460119)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2704272,get4 s2704272 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2704272 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x136c0e0879b06a1 0x81603b808d011e 0xfc44c480e50da9 0x3c102812f0192) (w 0x10c0fc80fd01f6 0x1bbc08d8151024a 0x4fc21084770bee 0x1ba2021c09f0336)) (q (w 0x1bbc37180550f2a 0x10c212844b088a 0x544375809f04a2 0x244fe86d48087) (w 0x292c0208235099a 0x2ec27e805100d6 0x15416883d1018e 0x1f410387950dd2))) (q (q (w 0x1bbc51083510dc6 0x1094225843f088a 0x10c49c81510dd6 0x1ba204fc13f0842) (w 0x2e3c36a84c110e2 0x4b44a0804b0092 0x2ebc04389df016a 0x1b1c16880c70226)) (q (w 0x1bbc2d4893902a2 0x1e5c37184750bee 0x1dc42c0856f0aee 0x10c2398a2101fe) (w 0x2d604f813f0842 0x48c3748a7b0fc5 0xf1405a825100aa 0x3fc3cb87710dc6)))) (q (q (q (w 0x11cc23a8a210bee 0x10840a88043013e 0x2a1c41b4043827e 0x16ec32f829b0a62) (w 0x28e433784810b7e 0x10c450f87bd0cd6 0x16742858503046e 0x142c2f2839080ab)) (q (w 0x2416f86d4813f 0xcf437382bf0d8e 0x8dc2b083c714b2 0x1c34285852f1072) (w 0xea410a40b5962a 0xd0a063c74f0722 0x15208dc5f10746 0x8dc28580c70376))) (q (q (w 0x1b1a02ac431085a 0x5a436340c7859a 0x4960ae86c68247 0x1b1a0a8c2630d8d) (w 0x9ac363415d84ce 0x66e14586c682d3 0x1b1a0fcc2690d8d 0x1c9c363420584c2)) (q (w 0x85638586c6840f 0x1b1a062c0c50d8d 0x163436340c38186 0x58e0b186c6846b) (w 0x1b1a130c28f0d8d 0x5943634247848e 0x5ae0b586c682cb 0xa520b7c16f0d8d))))) (q (q (q (q (w 0x944148426384a2 0x97612e86c684cf 0x1b1a134c2d10d8d 0x1d8c363426b859e) (w 0xa3e3aa86c68517 0x1b1a148c7cb0d8d 0x1f5c36342958f46 0xa9e41a86c68537)) (q (w 0x1b1a0ebc1d70d8d 0x214436342cd8f22 0xb4642986c6859f 0x1b1a17bc84d0d8d) (w 0x5c4363424b8496 0xcae44286c682e3 0x1b1a1a4c8770d8d 0x238c36343919162))) (q (q (w 0x7660ec86c687a3 0x1b1a202c90f0d8d 0x268436344099296 0x11a64d486c6886f) (w 0x1b1a1c2c3850d8d 0x2a14363446b93d6 0x133642a86c68903 0x1b1a124c2490d8d)) (q (w 0x1d2436344db9482 0x14fe39686c68a2b 0x1b1a2b6c7510d8d 0x944016458191de) (w 0x163648b86c6805b 0x1b1a2ddc5c30d8d 0x76c36340af815e 0x2600486c683b7)))) (q (q (q (w 0x1b1a0efc25103bd 0x12cc36342518662 0x12c625886c68663 0x1b1a259c6f30d8d) (w 0x6e436345c38dea 0x38406d800e8373 0x19ee05f8bcc8bcb 0x163c2f984b50bdd)) (q (w 0xa6c4058248896b 0x11ee15c847a8d8f 0x170e2e186d10535 0x1660ba80590c21) (w 0x1b4630888a909c5 0x183c3268abd0d2e 0x60c120825f102e 0x143c13c8275094e))) (q (q (w 0x1bce386887f0e7a 0x11ec326869b0da1 0x1cac1c98abd0572 0x2f1c1d846d184be) (w 0x138c18783430156 0x2ce421a8347157a 0x19dc34b868b0c22 0x183c0de864d0c92)) (q (w 0x1b44253877f0482 0x143443886f3019e 0x16740fd873d0a1e 0x116c0dec70d10fe) (w 0x2992187c2df0342 0x19de3928a8b0726 0x6f4379814d0cad 0xd1c55e84e308fe)))))) (q (q (q (q (q (w 0x1924348869b086a 0x19dc15f82b908f6 0x140c286850f03f6 0x116c2ce873d0e1a) (w 0x28520dec2df07a6 0x5cc323468b827a 0x6c442d4647966a 0x2224138831d13e2)) (q (w 0x45e06981171076 0x1ba432383170a51 0x1dec37782f1022e 0x4c38986c10a5e) (w 0x34c07a8acf058e 0x14a6016858084e3 0xafc05e814f00a5 0x1ba429486ed04e2))) (q (q (w 0x1bbc23682f1022e 0xb1c38980130ef6 0x4dc37180d30a5e 0x1ba41b2855080a7) (w 0x269c1ed817b0ac2 0x14c371842d01a6 0x269c12c83de80a7 0x10341ac87a4822f)) (q (w 0x109421884731172 0x15841b2414f872e 0x9ba12cc3db022e 0x14bc0a78ab5003a) (w 0x294403480f50262 0x9c37682590866 0x34c37286cb0dd2 0x1a41f880f50266)))) (q (q (q (w 0x9e02986e301a6 0x34c1c185d9022d 0x1764469833c80a7 0xf6a08bc3eb0862) (w 0x22842688117016a 0x142402984c50dce 0x14e06985b50a16 0x27a05ac9d705c9)) (q (w 0x270c1ed8621078e 0x1674034811b00aa 0x1b0405a850901a6 0xf5437480b500a6) (w 0x1ba2029c6e30b3a 0x9c360887106fa 0x9e37180530dd6 0x17a2029c1c90791))) (q (q (w 0x1562c885ad089a 0x2a84208840f0c45 0x7ec2ce85bf0b7a 0xb7c2ce830f0dca) (w 0xb0430b86e4813f 0x16f41878afd15f6 0x2c1205ac7a50b3a 0x10a440b861706b2)) (q (w 0xb0415c80b50dca 0xc3c04f896515fa 0x27e2ce852f090e 0x1c3421283f3093d) (w 0x45e16f8027037a 0x1a1403488951159 0x16c1c082c10572 0x1b0408b870d0e7a))))) (q (q (q (q (w 0x3a08dc2df0a5e 0xefc11887431126 0x225418281330d66 0x7ec374852f0d0a) (w 0x92c372813d0b3a 0x19dc15c800b004e 0x6840c3873d0702 0x2cea0a7c2df0e1a)) (q (w 0xed40b1806d0162 0x2e0400781db011e 0x2b94359809b0e86 0x4f4125814f0dd6) (w 0x16d40c3800b0dca 0x1ba40d082df004e 0xae457381748137 0x2aec10e88010a6a))) (q (q (w 0x1654360811b0dd6 0x21fc39e8501004e 0x26c16f859d03f6 0x269404f409b8dd2) (w 0x1b94360873d1072 0xb7c01381bd022e 0x1cf204fc09b0946 0x45e25180b19072)) (q (w 0xafc40b84dd0169 0xc0c59b84290582 0x1b9c09b873d0e1a 0x6f404f811b0dca) (w 0xb7c04d81170a5e 0x2894337409b804e 0x27e05f80e90c16 0xa8205ac0090005)))) (q (q (q (w 0x15e40ae4117879a 0x514589411b8ad2 0x2141d38018829f 0xd7c27140198446) (w 0xafc2df8933010b 0x6f6332874e82bb 0x2120fdc5df169d 0x6ec4978ac10296)) (q (w 0x6ee1078b54810b 0x126a025c04b1315 0x1962107c4ed02d6 0x200c1ec42598aea) (w 0x9be21585050646 0x9c614d81230721 0x2572163c1411271 0x48c0fc42e58bf2))) (q (q (w 0x7e21acc0c7061f 0x2494568436582d6 0x8ec3f487fb017a 0x6f21bec2f108da) (w 0x104420781c90db6 0x24cc09b8b6b060e 0x6f62ce82bf0e4a 0x14ea1c1c4290fcd)) (q (w 0xaf410c8255039a 0xe9e01f8a30839b 0x86429d81cf0601 0x1d61d68074839f) (w 0x864397859b105d 0xeb60e187b709b2 0x45208bc5ad022d 0x14e21e4c077018a))))))) (q (q (q (q (q (q (w 0x285c56d43d58736 0xc0a1efc5030b16 0x79456d442b96e2 0x143c39e41e5915e) (w 0x1e6401d87208863 0x27845c485cc88db 0x127e21085f7139a 0x2f4a20ec41d0eb5)) (q (w 0x105c1a844e38892 0x16602c864c882f 0x16a43a08a2112d9 0x1d142e586ef0b36) (w 0x34c5c586b30842 0x13b631583f10dc6 0x114c294c0430d65 0x17dc37785fb0dd6))) (q (q (w 0x20f2276c26909da 0x1611d80050152 0x2f437482d903e9 0x55401680d3148e) (w 0x8ec51f869d0f26 0x1d142b485e882ab 0x14d62d385f70896 0x17ec5ba875d082d)) (q (w 0x140429a86ef1072 0x4f401686e913f6 0x1b8c0aa82b50842 0x1620aac4ed0dce) (w 0x14a220bc2dd05b2 0x172a276c0d31716 0x12ea29ac5c9110e 0x287a25dc7cd0c22)))) (q (q (q (w 0x20fc5698aad05c2 0x16743db850312ea 0x1434219837e8aa3 0x136c360437786ee) (w 0x136e206879e86ff 0x2c622bac2df0015 0x33c30243e387c6 0xc4c49e45798196)) (q (w 0xf443945c986a2 0xd441dc8be68b97 0x17ec49d85a916ea 0x1b022d4c13d0842) (w 0x16140a8416582ca 0x5cc53045e98ade 0x34c25b84b9062e 0x9e418b87688c0b))) (q (q (w 0x181412c82d714e2 0x18162c7851701a6 0x22f228cc5190f31 0x164427246178532) (w 0xe0434244e58b4e 0x157e2af87dd15fa 0xa6a323c2e116bd 0x9841238285031a)) (q (w 0x19de0ed81148cb3 0x1cca365c24715d9 0x1b9412386cb04c2 0xa6c18746cb826e) (w 0x854007430f8492 0xbcc2c982610cb2 0x1a2c2468350842b 0x17e432cc2e5091b))))) (q (q (q (q (w 0xfc422046d18896 0x149c187444186a2 0x203c4af856b0882 0x1ca187c0c50896) (w 0x76404982090232 0x48c011816f0492 0xe520b7c0c503f2 0x42c510893904f6)) (q (w 0x24c104880700e6 0x15ac2f1816f0536 0x27ec37340738896 0xe4411a86e30dd2) (w 0x92414d85010246 0x3140398b870be6 0x112c368847d061e 0xfc44c240738262))) (q (q (w 0xd8403880328127 0x20406280930776 0x2e04040811504ba 0x91c13f807306a2) (w 0x1b4423e80c5042a 0x39407080db001e 0x1b2c372844b0b26 0xce1798131026e)) (q (w 0x4b40b881190d65 0x10243f881ff0ad6 0xcc1428513128a 0x36c10a800f018a) (w 0x91c22582f301c2 0x4dc36586e50b26 0x9c2019c1310266 0x1fc40f181c10ad6)))) (q (q (q (w 0x2e14280873f05aa 0x174c268893715f6 0x164c1d686c1043a 0x163400484a30dce) (w 0xbcc0ad844b03b6 0x112c33a86eb048e 0x36c0078a230dda 0xcc12382f302b6)) (q (w 0x1ce09b86e480e3 0x15ac3d8407180e2 0x48c08a81f91702 0x76c07d800f00fe) (w 0x112c095860d0536 0x91c179815b05de 0xcc03881310b26 0x278c359407180e6))) (q (q (w 0x3c09980230052 0x8e09880e101b6 0x5cc38682fd034d 0x218414186c1084a) (w 0x8a014c1310eca 0x50c5a880291062 0x75c37682b50536 0x91c14585150236)) (q (w 0x8e03886ef0ad2 0xd4408083bb09f9 0xa04020828d024e 0x21c2bb85730542) (w 0x1d5c51081b88053 0x2d4417480c70902 0x4cc35980290506 0x8c06285e503b6)))))) (q (q (q (q (q (w 0x4c42b985770542 0x38442384fc8047 0x31c03d8207001e 0x432014c24702d2) (w 0x10603b82a70232 0xa6c40f89130dd5 0x1dc3738041056a 0x36c0ed800f05ee)) (q (w 0xa45a8819b01c2 0x91c02186ed0b3a 0x11d402185fc8053 0xd445c083f1087e) (w 0xa41da83bb077e 0x8c09886ef0d66 0x233a014c0710266 0x1aac14886c10286))) (q (q (w 0x5a4409898d0ade 0xb440b98b510536 0x111412583310336 0x91c011802901ca) (w 0xd1c21a402380e6 0x13742f888d88053 0x1ce09985288083 0x314558807b021d)) (q (w 0x106407f800f0406 0x206222824b01ca 0x442049ca6911bd 0x49a061c0fb0186) (w 0x4440ed85e5010e 0x4044b7410d8792 0xa341a8410183b6 0x1f4007810f81c2)))) (q (q (q (w 0x3f41148101022a 0xf241df810d01fe 0x40408940c38186 0x2d4403d822f022a) (w 0xd42061c3bf0186 0x100c224843f00fa 0xa6c5a88107011a 0x4a2080c3bf018e)) (q (w 0x3a083c12d04fa 0x3ec07e810f124e 0x23c2c3810716a2 0xbec386842506a2) (w 0x1bb4377859d0b7e 0x30c2068419083e 0x8c03983bf0202 0x4cc35980710262))) (q (q (w 0x41c04380808187 0x20607f843f13e6 0xd441e083bb02bd 0x1bb2040cb810102) (w 0x263419486ef0162 0xa341c882d70ade 0x28c0728ab103a2 0x42c084810507e2)) (q (w 0x138c1da810708f2 0x4c40408449011e 0x30c03885fd04c2 0x1ad2040c02300e6) (w 0x122c051c6b70012 0x2ad44c78ab9094e 0xbec2a940b187fe 0x11dc212870d0e6a))))) (q (q (q (q (w 0x99438780b1072e 0x1aec2fe81311702 0x1ae413086c100e6 0x20403886bd0186) (w 0x1e92058c0230266 0x175c20682fb155e 0x3f6098839708ee 0x2ae428184d10145)) (q (w 0x2c422480fd131e 0x20435c86bd0d76 0x1c403980c30bfa 0x4cc01182610d82) (w 0x24a011c1370dca 0x17ec20e407185ae 0x2062d3836e80e7 0x2312049c3930fcd))) (q (q (w 0x17b2051c6650706 0x17e422340b18b22 0x40606d87608187 0x1f12082c5910f91) (w 0x7a40f241078b22 0x42e28587028213 0x11f2086c2bf0d31 0x163c1f7410f88a2)) (q (w 0x44e2ce8b6a8223 0x1b1a08ac13b0b85 0xc8c1bb411b8276 0x49e0a481788247) (w 0x262095c4d70a6d 0x11fc47440998392 0x5be11586c082bf 0x1b020b8c22d0d81)))) (q (q (q (w 0x13243604125824a 0x6e626286c082f3 0x1b020e4c4c70d81 0x89c36041d78462) (w 0x79611286c083b3 0x1b02036c06d0d81 0x58c360406b80d6 0x7a613086c082c7)) (q (w 0x1b020c6c18d0d81 0x644360418f831e 0x65e0cb86c08323 0x1b020cac1950d81) (w 0x59c360416182c2 0x64e0c986c082cf 0x1b020d9c1b30d81 0x6d436041b7836e))) (q (q (w 0x6760d0819c836b 0xa4a0cfc1a1033d 0x68403742038342 0x6860d0826280df) (w 0xc0a103c0cb0ff1 0x2a2a10ac30516fe 0x12720a7c2c3029e 0x12f2112c23502ca)) (q (w 0x7f40ce4227832a 0x89e2cb822683fb 0x182c37e808513b9 0x1a6c34780bd0c22) (w 0xafc2a3824d0f9a 0x88c208839e810b 0x182c30a865313ba 0x2f6c05f80bd06da)))))))) (q (q (q (q (q (q (q (w 0x79c09b82bf0126 0x7bc2af4229934a 0x8ae13a82790482 0x19c1e38aeb0d4d) (w 0x19e4f8831d1052 0xb7c57e8af50455 0xefc4b3422b8b3a 0x1bbc37286b30bf2)) (q (w 0x9c376422d87e2 0x5bc03680a6804f 0x6740e4407980f2 0x145c2bd84b70982) (w 0x3141ac419d92b6 0x12d2118c57f0ad6 0x1d3a12ec2f50a46 0x1044217845d0b16))) (q (q (w 0x143439442618b3a 0x5c40ec81c084c7 0x9c62fa857084cb 0x67a13ac4450dc5) (w 0x198c21e4087810e 0x9f628283d484f7 0x34c4a884a50fd1 0x84037427f8ac2)) (q (w 0x1be01686e88043 0x95c0acc01b02b1 0x191415d823d125e 0xec07642818c66) (w 0x20c079823f14fe 0x1fd4034814b146e 0xe401e80f28077 0xf61ab8a028073)))) (q (q (q (w 0x10da041c3551171 0x1ee402d40ed82ca 0x14645a0405b85be 0x11b418080d51246) (w 0x68e16e823b0346 0x6de0ca81c9036d 0xa2e00f801d0e6d 0xf6a146c2bb035d)) (q (w 0x2a7a149c3dd06f6 0xa8610986fd165a 0x16fc2d08ae31475 0xa9e15f87d9167a) (w 0x245215dc55b0b79 0xb8421842c380d6 0xbbe216832485d3 0x171c16683630bd5))) (q (q (w 0x18ac2d384ef0102 0xb3628f82ca8103 0x21f217bc3331135 0x6ca187c31d141e) (w 0x64428d4323824a 0x5ec3e943258392 0x25a44f380308667 0xaa42bd8265092e)) (q (w 0x1624274874d1276 0x59424d403182f2 0x15a429242a982f2 0x155c2a781f6868f) (w 0x1c5c50941f78a2e 0x9e418b85010192 0x110c0bd887d0666 0x13040248a1286af))))) (q (q (q (q (w 0x145c38b858f033a 0x126221895b0af6 0xd441dc84f30aa9 0x137a024c0490652) (w 0x234043419d854a 0xf1c33d8948810f 0x272152c7090aca 0x150410580a506ce)) (q (w 0x126204ec5011392 0x5862c484f702c2 0x2e52148c1250521 0xd662c9845705e6) (w 0xbda1b0c611177d 0xf9c2c2838b0096 0x115c17983e90fe2 0x3941f985a70b26))) (q (q (w 0x223a1b1c6d50c06 0xc74213836794c6 0x1bac137893f0ede 0x1ba409b85b50dc6) (w 0x180c1b186e506df 0x64c073833086c7 0x9ac14840e783d2 0x14d2135c62b03d2)) (q (w 0xa46167826b06fe 0x80622b82f30401 0x16ca167c6d506c6 0x1ba418e89bd13e2) (w 0xdbc37586ed0dc6 0xb3e16786e50663 0x7a42d3862b0521 0xd8e0f484048523)))) (q (q (q (w 0x1e021b7c1731059 0x1c1435980cb176e 0x2e5404b809c86ef 0x21fc1b040978be6) (w 0x3241be875e813b 0x15f42d387230dda 0x4ec04e82d7012e 0x248c1d488f706ee)) (q (w 0x1bac09b87e1118e 0x8ec1f985d30dd2 0x1b9416783310b22 0x1d3c1bd8728812f) (w 0x14e4565835f1456 0xb6416e85f30a02 0xcc61fb842505ae 0xc5c13e8a630871))) (q (q (w 0x3242e783e7099e 0xb4c2158037056a 0x174c1e985910662 0xfdc212840d0752) (w 0xde2d38137127e 0x1b8c18e826f06cd 0xfdc376832b006e 0x1ed201bc137127e)) (q (w 0x9f409585b90cc2 0x1b3c21c8ae306f6 0xdc2da84110c06 0x1dbc09b893f07ee) (w 0xb3c2e986e90dd6 0xde372809707e6 0x5e2fa8179002d 0x2304082808106a1)))))) (q (q (q (q (q (w 0x187204bc5f50b22 0x1514455426f8242 0x83c2bd81070e5e 0x5e422b82250552) (w 0x9f61fc83fa841f 0x2362167c23b111e 0xc1419b82b711ca 0x140416b87290606)) (q (w 0x118c2128883108a 0x247c47382cf08ce 0x14bc00b86e708fe 0x248c2fa85b50b22) (w 0x14c59642cf8476 0x19ac23d83070606 0x297408e40538696 0x1b9c23f88e71052))) (q (q (w 0x14bc2e980170f8e 0x188c3f74017863a 0x1f1c2e2894d1052 0x47618e87fb15ba) (w 0xd4416782710da9 0x4dc37488c1012e 0x23ac5d04097820a 0x4d403284250192)) (q (w 0x1cec140413591f6 0x79c11186530c96 0x26943d987fb0126 0x3a0f3c137057e) (w 0xd442e483bd12de 0x594107802b1192 0x3da015c1d702f2 0x29e419c83370156)))) (q (q (q (w 0x103c4538467129e 0x11fc48d891f00a6 0x92c09d802b0dce 0x79c1b186d50fc2) (w 0x1bb456e81350d66 0x14bc2e98105012e 0x1ba409b83f3006e 0x3422e88368057)) (q (w 0x6c423d865f0d92 0x2534414834b0cde 0x1f1c37685c515ba 0x1b8c18e89f1002e) (w 0x174c37481370056 0x7d2006c0370a5e 0xb6459681fb1546 0x2c0c15f87fb0606))) (q (q (w 0x3600686e4802f 0x2734210838908ed 0xae22185f70fd6 0x40c04880e30251) (w 0xd4201bc29b03b6 0x25bc052807d0116 0x11c50940539442 0x110c5ca812f0afa)) (q (w 0x2240e0408b8b22 0x11bc4b780a500f6 0x14c1a780b1033a 0x462029c59100d6) (w 0x38c007811500da 0x22a044c24b0886 0x25e0ed813d01c6 0x1e2044c0890115))))) (q (q (q (q (w 0x2ae20c80799442 0x22609e80970111 0x25e33b80ab001d 0x5bc02940ab80f6) (w 0x22439782ed0156 0x1cba029c13d0496 0x2c60298089018e 0x4fc081c0e50115)) (q (w 0x1bac3c086b305ae 0x4c41798102820b 0x2da081c1050606 0x14842de853b094e) (w 0x1c840c182d705fa 0x1bb400b80e90fd2 0x1a7405e80bf0086 0x1acc08186d50476))) (q (q (w 0x164422186eb0f02 0x1aa435940178dd2 0xac16b81310282 0x5c15f86ed13c2) (w 0xb5c04440178dd6 0x1aca015c6b3002e 0x5c37587810162 0x2d1c0454089801a)) (q (w 0x1aca015c2d70056 0x4f40158ae500a6 0x3400b8089056a 0x288c36a40178dd6) (w 0x43c510402b89da 0x2dc2df840d08e6 0x1bb422582f3027e 0x1b5435985931446)))) (q (q (q (w 0x174c186878107e2 0x1ba4371831d08b6 0xac37640538dd6 0xae3718053057e) (w 0x17dc27682910da9 0x3241b740538dc6 0xc0c16b819b050a 0x164c0f48023048e)) (q (w 0xc3436a4089863a 0x116c2e980890117 0x1b8c006802b0dd2 0x2ba419e4089802e) (w 0x1f3c23f84d10a0e 0x22a058c31d13f6 0xad405886e706fe 0x14c37680890572))) (q (q (w 0x1bac00b86e30056 0x3422d85d30dd2 0x13c45f185cc802f 0x25f2015c5f91182) (w 0x147c1a881c10556 0x273446080730056 0x23c1a8402b93c2 0x147426d80c280a7)) (q (w 0x1a2c08b83510766 0x164422185f9027a 0x552039c10702e2 0xecc1a840898b52) (w 0x1a2c4b584790832 0xfc422585f9027a 0x2c65f189c48117 0xae4e682cd0055))))))) (q (q (q (q (q (q (w 0x17e401580730dd9 0x5c045800d002e 0x1d2c3ed400d801a 0x8841d740178516) (w 0x1ce0f680f08057 0xd42045c6030401 0x24410440b789f6 0x3c28f81d9031e)) (q (w 0x4940b182490e5e 0x30e22883508123 0x40e57182d90d89 0x1d9c2d8858507c5) (w 0x2f04241858902c2 0x4160ca81b9162e 0x1392083c2ad06a1 0x1c44548410f8bea))) (q (q (w 0xf844864115832a 0x110c4ad857b03ee 0x2e0a094c3350bf2 0xd420aac0170752) (w 0x23042fa808100aa 0x1ec0b780a680ab 0x163c47840818276 0xc942bd8a10814f)) (q (w 0x1d9c4d741638b1e 0x91c0f4819504d6 0x7a40ca8b328307 0x1c6c058418f848e) (w 0x110c2c785f70c56 0x1ac071804e8163 0x442027c32f032e 0x9cc13b82d70192)))) (q (q (q (w 0x8e42bf858502e6 0xc5401281f9036a 0xdac27f81d503ba 0x8d424c849d13a6) (w 0x3424181b902ca 0x38e0c7800c804b 0x125c1a981670629 0x8442678a2b0932)) (q (w 0x14040e688a50a72 0x1cbc0e084b5052e 0x8ec1d488f704ba 0x4142c481610daa) (w 0x174c24384830372 0x1bb437586e5001a 0x239c280816c820b 0xb220b0c86f14c6))) (q (q (w 0xd0429c8b390916 0x2b541bd83810d06 0xfdc0b0888f082a 0x65409b876f127e) (w 0xea4373800d0b1e 0xaa0b0c6e50dd6 0x8844cb88fb0206 0x2cb410386108057)) (q (w 0x28fc09b87e1013a 0x58436a823b002e 0x41437386eb0dca 0x1f8430887b4802f) (w 0x21ac0e18005026e 0x128c2e988f704ba 0x6c375800d0b1e 0x80436a8b030ebe))))) (q (q (q (q (w 0x5c15f85b50c06 0xb400640058dca 0x56200bc0050dc6 0x2bec497828d09a2) (w 0x1fec10886390c9e 0xafc09b89e5053a 0x1437180170dda 0x182a002c6eb0dca)) (q (w 0x24fa00bc63f16b2 0x45204ecadd1486 0x3400281c90a2e 0x6cc32b865a8207) (w 0xb7416c820b0c92 0x4dc4d289e50ff6 0x1d7c0a1801b04ce 0x43c37682bf1606))) (q (q (w 0x145c37281030daa 0x6e00680050392 0x8a412c80d10e3d 0xafc18187fb05ae) (w 0xc5c09b86ed0f66 0x26d425c802d0dce 0x1b942c78195149a 0x140e485170a5e)) (q (w 0xb600d86e3001a 0x2f43f486070c31 0x34c5238425017e 0x1b5411d86050a92) (w 0x128c00d86e3005a 0x1600680050392 0x1e4007401b9446 0x13c5588117049e)))) (q (q (q (w 0x1acc0a082f311be 0x1422182bf0f02 0x1bb400681950dd6 0x134404c402d8036) (w 0xa342db829315a6 0x140429c85410f82 0x1f7c1cb80bb078a 0x11cc1e183f51302)) (q (w 0x4b40478b8106a2 0x36c007806d0232 0x296c3f180c901c2 0x1e04359814107e2) (w 0x14225858f057e 0x1bb401686e305e6 0x6e00686eb0036 0x1e5c3f280b710d5))) (q (q (w 0x1bc3718275093e 0x163c25185f70e36 0x2b42016c005001a 0x35c560855d1396) (w 0xafc2688ac7103e 0x3ec189800e80f3 0x77c4d5807d06e6 0x6e41f08b8106a2)) (q (w 0x1f602781170906 0x2e1434082110c1d 0x2cf42cf8a390826 0x2b1c40f830b1582) (w 0x1f437386dd09a2 0x1acc09e81171442 0xafc3af87810176 0x3437686eb08b6)))))) (q (q (q (q (q (w 0xb400d86d5000a 0x264403c81fa80fb 0x272c2ae877d0476 0x2f43f481eb1452) (w 0x291c2a480d3017e 0xb4376807d0dc6 0x128c00d86d50476 0x1eb200dc6eb001a)) (q (w 0xb5443480a704ca 0x72428b858f0896 0x6c016c5f9066a 0xd8c002c00d000a) (w 0x2bc017811a8037 0x1034359806d00ee 0xfcc3b7802b01ba 0x70c372800d0946))) (q (q (w 0x9740028249024a 0x174c00d86d511ee 0x1dd200dc6eb001a 0x2b3c17882d90432) (w 0x3d405081f10dfe 0x34c09b80f10026 0x1b9437583a904d2 0x169c251862b0dc6)) (q (w 0x3400281830daa 0x14071402b8036 0x1f8400b809c805f 0x1bac06981370026) (w 0x82200bc6e50dc6 0x64417a808d03ca 0x128c00b40778a46 0xac376801b001a)))) (q (q (q (w 0x2aa00bc02f0daa 0x4fc12582490536 0x1a8c359804f00ee 0x1bb401286e70dd6) (w 0x110c058802f0daa 0x6e0068005002e 0x5bc03d82c3012d 0x112c25982490536)) (q (w 0x2e2c3598077027e 0x5c002800d01a6 0xbc36a801b0dc6 0x152c0368080802f) (w 0x4d44ad81e10d66 0x244118807f0536 0x1b0c0b182650382 0xfcc47b82d50496))) (q (q (w 0x72409486e50ba6 0x163c00280170a2e 0x994191401b801a 0x6544d782eb0ece) (w 0x960e4824703d2 0x340028581002d 0x253421289488057 0x4c30287c715ba)) (q (w 0xac376813701a6 0x1b5400d86e30392 0x340028017004a 0x3400b802d0dca) (w 0xc145f48302800b 0x2f2404385ae801b 0x3941ac82af025e 0x5e45d88728027))))) (q (q (q (q (w 0x12c2f9838f05ed 0x1c8c1f3857d0b0a 0xbcc009401b8b22 0x67a009c443027a) (w 0x16d4045402583fe 0x140422b87f08057 0x1410e88a50daa 0x1cc42c28110805b)) (q (w 0x2aec3b5853a805f 0x15fc017404b843a 0xf92017c8f901ca 0xd92027c00f07e6) (w 0x21ea03bc235018e 0x12c450840798046 0x284a01bc29b006e 0x1c6419780c90bd2))) (q (q (w 0x110c01b820503b6 0x22045364037827a 0xb4372407d826e 0xb637586ed0b4e) (w 0xb203fc2b51119 0x4a015c6d50056 0x68451682d7005e 0xac51186ed0886)) (q (w 0x4e00286eb0daa 0x91c01180710609 0x1bac36a821d0026 0x87403e4013800a) (w 0x1b9400280130dd6 0x3ac3188a0a8057 0x12a016c0c10af2 0x278428082d70842)))) (q (q (q (w 0x1bac01585f7139a 0x2f420b404b800a 0x280410e8a2d0ebe 0x8ec375867b0476) (w 0x12c37680050026 0x50c01b86e88097 0x874101889114ae 0x4c025802b04da)) (q (w 0x4e00280690dd6 0x6ec29d83a509cd 0xb9c03781f31236 0xaf415b86ed0d36) (w 0x4dc4f287b30a8e 0x1b8c372821d14da 0x174c00286eb0026 0x4dc2a3829c8057))) (q (q (w 0xac358806f0dda 0x1b9437180050dd6 0x1fc4f2402b8026 0x1bb42d3802b0656) (w 0x1bac002821d026e 0x24dc58440378dca 0x11ec58681f303d6 0xa740c482c10c72)) (q (w 0x874536813713ca 0x1b8c372802b006e 0xae00286eb0026 0x13b436a40379446) (w 0xac00986e3006e 0x11401240378dda 0xe4c5718b30804b 0x49c33f835d068a))))))))) (q (q (q (q (q (q (q (q (w 0x2c0c0d182d9165a 0x8ec50082bf145a 0xb1c1e18472808b 0xa34206800f0176) (w 0xb9c15380e101b6 0xfc40f587e314b6 0x1ecc09886a51002 0x1acc2258a2d05ae)) (q (w 0xdc2e987b30266 0x1bac00986e30056 0x174c02286d5000a 0x1b8c015803708b6) (w 0x87400286eb0026 0xf6a022c0050dd6 0x2ae45c285c1007a 0x1edc26c855d0b3e))) (q (q (w 0x1f0a01ec21d0582 0x13f40ed404b95c6 0xe5c359807700f6 0x263c02880630dce) (w 0x7cc12481ab126e 0xb9c09e81e303d6 0x21ec18282c10572 0xdc2e9821d0046)) (q (w 0x91c00286eb0056 0x27f2022c0450daa 0x2202031c05d161a 0x5d41ae804b05f6) (w 0x2cb433f82d9043a 0x6aa025c0d3007a 0x2cb40258a070926 0x87403180d3007a)))) (q (q (q (w 0x87401e80630d0e 0x116c01b804501a6 0x1437580130dc6 0x1e2009c02b0ba6) (w 0x2832015c6a50582 0xb6432287390bbe 0x110c246403785ba 0x4c17285f90b22)) (q (w 0x1160b58150807b 0x140418b80c913a9 0x5ec199848904f2 0x1340fe404b8b22) (w 0x8ec500404d949a 0x16b4226863a80e3 0x13412884eb06a2 0x1bb2026c51710ca))) (q (q (w 0xcd402440798112 0x1260df85f90a2e 0x16144d280770005 0x6c1f482d70ece) (w 0x22741f980bb0192 0x1bb42c883d310da 0x4dc0098005163a 0xaec48f401b8dca)) (q (w 0x1b5203bc74f0ffe 0x6e2e988f70036 0x1e3428082d70665 0xafc3c1407d9106) (w 0xda03fc2dd05b2 0x5ec52b81a700ba 0x1dc2088930806f 0x121c01b82f90126))))) (q (q (q (q (w 0xb6416e807f0006 0x4c29785d305ae 0x1409b818b02f6 0x8e411a8044806f) (w 0x9cc001872f056a 0xdc4d2804b05a6 0x4c03e86ed0406 0x5ec136859107a6)) (q (w 0x6c2e988f7000a 0x4a00dc6e90dca 0x8340424037963a 0x4dc4f2818b008b) (w 0x1b8c009852f057e 0x6c37280370dda 0x2a644364037800a 0xcc126877713e2))) (q (q (w 0x1b8c37480370067 0xde36a80050036 0x164c5d382710185 0xbcc00986ed0bea) (w 0x174c09b811c8097 0x12c37480130a5e 0x1b9437186d5006e 0x1ba436a80330036)) (q (w 0xce002801b0dc6 0x1ba400985f5061d 0x6c37180050066 0x5ec0608712806f) (w 0x1de1508af88097 0x62c03b804b0c21 0x14541817b140e 0x1ba401b86ed026e)))) (q (q (q (w 0x6c37186e50066 0xb5c0d0802e8037 0x2bcc37682bf0606 0x4dc00280130036) (w 0x6c37180b50dca 0x1eca017c0050dca 0xbc29787fb008a 0x4c00d8af30dda)) (q (w 0xce3728137000a 0x21d40cc854d14a5 0x40400782310b62 0x9642b5857d03b6) (w 0xbcc3f8815b0bde 0xbc1e98033048e 0x4c00d85170b1e 0x1fec0228306805f))) (q (q (w 0x1415f80130a5e 0x1bb422b86e3026e 0x1b94009801b15e6 0x12019c6d5005e) (w 0x1c0445f4037816a 0x2092022c21b176a 0x114359811b08d2 0x56c0ed824d1166)) (q (w 0x118c206803705e6 0x2412380230dce 0x1401784250066 0x4c00d85170dca) (w 0x23dc3c5402f8daa 0x145c2c785d30bea 0x1a5c2cd815c8067 0x2b7c16b85df0c76)))))) (q (q (q (q (q (w 0x2c0c15f80710296 0x14bc01986ed08ae 0x14017801b0026 0x114422c81068067) (w 0x25e43c587e505da 0xde28b858f0bea 0x1b9c29e84711499 0xafc038814b0292)) (q (w 0x1b8c01b86ed1606 0xbc00d80130066 0x1340014033800a 0x1b8c02a802f04da) (w 0x6c2c780130a2e 0x6e00286e50066 0x1400d81370c81 0x196200dc02f0dca))) (q (q (w 0xbe2c985f905e6 0x6c22580130036 0x2f8c4ce40338daa 0x12fc16b86e705ca) (w 0xde009800514aa 0xd2429f86bf17c5 0x1bb400985f9006e 0xdc1b886e8806f)) (q (w 0x6c2fc86ed0b4e 0xf201bc0330026 0x6c2fc835705ae 0xf600280330026) (w 0x21f401e831d0dc5 0x4c00d85f90896 0x54201ec033000a 0x12410181d303a2)))) (q (q (q (w 0x256c2bf8517068e 0x8b2022c5f90896 0x11437180d317a2 0x257c43482d70d9a) (w 0xf437485170896 0x174c019826d006e 0x6c2fc845b000a 0x9bc4a940058026)) (q (w 0x6e09b823b1246 0x6a019c0651555 0x4dc463869d056e 0xde03f86cc8037) (w 0xf6034849110d9 0x32c3088b2d0019 0xf444e80070426 0x1e11d867b026e))) (q (q (w 0x268a006c3871319 0xa640e581eb0ffa 0x20044488305161a 0xf6436821d10f6) (w 0x116593835f0d5d 0x1437740499072 0x23fc02b86928097 0x1674158857304c2)) (q (w 0x1e5c07f86ed0816 0x109420683a9079a 0x1363d5893f07ee 0x12649f80490f55) (w 0x2f402b81550fd1 0x39407880f50daa 0x128c19483e70192 0x109402683510092))))) (q (q (q (q (w 0x12c22d83f3127e 0x1abc02540498dd6 0x1bac0248353127e 0x13602980a48093) (w 0x23c1db81d70f5d 0x2aa41a88051132a 0x1bb4447879706a6 0x140de86ee80a7)) (q (w 0x4ec4c9804c80ab 0xf3c08086d4809b 0x1fcc00780bb0cae 0x1ac03680f701ea) (w 0x23d40eb804d00a2 0xe5c1d583a10d66 0x1bb4029879708ce 0x1bbc217842900aa))) (q (q (w 0x2e2029c0050092 0x1b5407b800f0176 0x1d04028806b00da 0x223c3cb85a3009a) (w 0x1437781bd0dda 0x11941cb8463144a 0x23ec1cc86b303ae 0x4dc024805308ca)) (q (w 0x176c3e885e08093 0x161c22a8bb280a7 0x4ec07283b7011e 0x280435687fe80ab) (w 0x1ae5a887a080cb 0x2ac2038cb070975 0x4ec1e6844f001a 0x1a2c5b48350801b)))) (q (q (q (w 0x1de2fd8445027a 0x10d200fc01f0621 0x944cd407d8636 0x96023898d0b0a) (w 0xc2023c4451561 0x4ba018c4210bf6 0x6aa012c0e5004a 0xaca03fc1770212)) (q (w 0x36227800d045e 0xba040c195173d 0x18a442c402f8896 0x21610e85030996) (w 0x95a043c1ef0959 0xd6c48e40898166 0x4e4357842f0cce 0xea43b78bf7127e))) (q (q (w 0x22e37786eb026e 0x23619080570681 0x140c3b78045127d 0x22c37786eb026e) (w 0x1aca022c0130dca 0x108409e804300ea 0x1cd2021c0450dda 0x14cc327843b1366)) (q (w 0x44c39286610256 0x2d8c49987b30db6 0x1d62ce82b1057e 0x175a045c6ef0086) (w 0x9d435983f51442 0x17f417e81ad0b56 0x116c15f81330016 0x4c402280430b6a))))))) (q (q (q (q (q (q (w 0x1dca045c6ef0116 0x191c1cd83a30a5a 0x1a32047c3df05c2 0x24607b805700be) (w 0x24e59284c304b5 0x2bf440e85a300f9 0x12aa03ec50305be 0x1c5204bc4a9074e)) (q (w 0x158c2ad825705f6 0x193433f807d012e 0x1f62818aad00a6 0x10f204cc5290dd9) (w 0x3bc30883210ef2 0x198403e80bf017a 0x1f62818aad0c9a 0x1f2049cab70125))) (q (q (w 0x1d42ce82b105d2 0x114021845b0dde 0x5f425740438116 0x140c049407d8642) (w 0x21641d189be8127 0x364164821d131e 0x193432786130d36 0x3cc049868f0c2e)) (q (w 0x140c03e82e300d2 0x224204ec45b011e 0x184410e8aad080e 0x23c04e80bf017a) (w 0x1bbc281807d08b6 0x4c021808b008a 0x1be03786ec8087 0x21c4383407d8086)))) (q (q (q (w 0x214518408b89da 0x156c12b86470c2e 0x24c4248ba50ac6 0x140c5c9823713f2) (w 0x11403e808b0dde 0x14c41a140858086 0x7c2098a191672 0x44c330867d0c92)) (q (w 0x134426c82bf16c6 0x96c11f86ef09ae 0xafc08687c104ae 0x114042828d08b6) (w 0x3ac13d401f8086 0x2e4c5d288051086 0x1bbc03e831d0a06 0x1f600f80bf0086))) (q (q (w 0x1d42f38a9d0e49 0x1bbc2ce82bf16c6 0x7c03e804508b6 0x225c21e401f8086) (w 0x4e009801e8087 0x1baa00fc0eb0085 0xde439e40138026 0x97c25088170e9e)) (q (w 0xa3418e8123154a 0x1b9402486e28087 0x1263cb8076808b 0x1e403ac6ed0842) (w 0x1de36a80450026 0xcfa03cc0050dc1 0x12203ec0f50b96 0x7240ca831917c6))))) (q (q (q (q (w 0x11437486ed0026 0x1c1a024c6e300ee 0x1bc0244077800a 0xb2409b80708093) (w 0x2102038c7f50296 0x6a43df8173062e 0x1a5446b81430612 0x216034858909d2)) (q (w 0x1b9400380710db1 0x1f3421140078092 0x52c16487f500d2 0x214373813700e3) (w 0x1c372826d0026 0x1ba40248013010a 0x1b4c29440078dc6 0x1b8c04286e70296))) (q (q (w 0x12400986e9000e 0x1e037804b0dda 0x23d441940498aea 0x6f436b406f8d42) (w 0x24a2042c0070092 0x89c3ff85590916 0x160c0e181711322 0x39446f80810472)) (q (w 0x1c9416b84cf06be 0x2c17082db1266 0x7240ca85ff057e 0x2140de86f90de2) (w 0x174c2da80130a5e 0x6aa040c0070b3a 0x22e2ce88af165e 0xa1c1af823900c9)))) (q (q (q (w 0x24cc0d0872505ae 0x39415f800b05b6 0x165c034808b0b3a 0x14bc00381bd0df2) (w 0x2140de86f10026 0x1b52032c0070102 0x1b44c940498092 0xcbc38e8095001e)) (q (w 0x6fc0b88585049e 0x2e7c46f8901025e 0x7240ca80e5027a 0x2c16b86e904ea) (w 0x2f6c01c833e80db 0x1ffc11f848b1672 0x128412b825b0c92 0x1674499835f0226))) (q (q (w 0x1b8a01cc2bf0e4a 0x1c009804900da 0xdc36a404980ca 0x1c201bc0070092) (w 0xb6c3ff8a4f05fa 0x24cc005872506be 0x22c01b826d057e 0x14bc0248069029e)) (q (w 0xde003859d0026 0x16aa024c28d0071 0x3a42b28253147a 0x2a7456b87fb0efa) (w 0xd7c00582db0072 0x167449982bf0e4a 0x4c2978037037a 0x14a003c04b000e)))))) (q (q (q (q (q (w 0xc6c25383b10052 0x2ce41458343067e 0x249433c867f00e6 0xadc5a1801b0c92) (w 0x1a743d3887f0396 0x8ec0bf82df0e6e 0x1754536400b978e 0x2dbc111847f1022)) (q (w 0x191451886350ca6 0xb84536401b8c92 0x2b400d40298212 0x24443982b7047e) (w 0x484078800b178e 0x4dc07b805f00ae 0x14a4372400b8052 0x2c5e3801b8dda))) (q (q (w 0x2e00380130a5e 0x2eda01bc2b7035d 0x2f405f89350fc2 0xc4201cc029026e) (w 0x2aa403e878f0cc2 0xb4c01982db15ae 0x4dc05e80bf13ca 0x10f2032c0390052)) (q (w 0x184459c832102be 0x2d0c036c6490cc2 0x2f405f8065056e 0x21e2032c029026e) (w 0x6144dc84ab0672 0x15e02b836d0c7a 0x158c02b801701e9 0x10ac4f281c504aa)))) (q (q (q (w 0x2fc01c8065057a 0x5e0148137017a 0x261c2368bb70111 0x2fc11d817f05be) (w 0xc8421e4029817a 0x1e3c01cc6610c22 0xb8416d8ad70066 0x3e2019c303060e)) (q (w 0x22d42d282a30802 0x194c3178645047a 0xec202bc3010446 0xcfc21e830b04c6) (w 0x19e43088321011a 0x42402b40658cc2 0x3bc0328ad70602 0x2f405f80330266))) (q (q (w 0x1b6036864c80e3 0x1ce03681090fd9 0x23340c086890869 0x17742ad85a315b6) (w 0x1945a1850f0bc2 0x1cc09980ef05f6 0x2f405f8071056e 0xadc0394017802e)) (q (w 0x1ce04c804480e3 0x1ca03ecb7506a1 0x2c00b82bd042e 0x2e009852f000e) (w 0x5e17486db00d9 0x3bc02b806515ad 0xafc17480170266 0x6f402480bd017e))))) (q (q (q (q (w 0x1b5402386b2802f 0x70c1a686e3008a 0x2c0248029002e 0x2e009852f000e) (w 0x5e11d89230c39 0x1bc2005c00b0095 0x27a014c6f7005e 0xbbc36485d10a1a)) (q (w 0x11655289f1085a 0x4dc31687c70929 0x10c5e3801b085a 0x1c40194043954a) (w 0x159400f883a8067 0xc1c0e282551196 0x27c401982bd161e 0x20a019c31d017e))) (q (q (w 0x174419f83410866 0xcc09980e901de 0x14bc5528043008a 0x18dc5b74033863a) (w 0xcb4308856308fe 0x3c407b80d100be 0x10e09b89f10e26 0xc34377802f0da9)) (q (w 0xbe01980430dca 0xde41e388cd0361 0x9fc4a885d1100a 0x27c418e80d3148e) (w 0xe0404381b08087 0x20ec4028561078e 0x1164f8831d0ba2 0x34400f836d16a5)))) (q (q (q (w 0xbc05f8043008a 0x2c18e852f0066 0x10d2005c0070026 0x129c02985dd0b46) (w 0xbec17f867f1002 0xc8418d868f1686 0x1a403f8b1110da 0x158c45d402f8a56)) (q (w 0x10f2019c68f04ae 0x2d0c17f866115ce 0xec436802f0f7e 0x2c44171807f0066) (w 0x5a017c06901e6 0x26aa00bc23b0cf6 0x944b7811f0042 0x1ec3fb804d06a2))) (q (q (w 0x1540068445045e 0x1af437d83bf008e 0x5c03c8029000a 0xbc5e38037026e) (w 0x3cc09880c91622 0x1c251801310da 0xe2006c00b00d2 0x1a43fe864d0fea)) (q (w 0x3e200bc0bd017e 0x143420084350e8e 0x169455682d30546 0xadc11e88b505b6) (w 0x5c0a28b1a8043 0x2f4034807f0042 0x2c003800d0096 0x22e40998546801b)))))))) (q (q (q (q (q (q (w 0x14bc552842d0696 0xdd43bb8355054a 0x6a00bc31d07fe 0x280c52e8bc70f82) (w 0xd54152886d08be 0xc741ff83750eee 0x19c00f401b802e 0x5c022801b017e)) (q (w 0x1ddc1ff837506aa 0x1c005800d063a 0xd2003c0130a5e 0x237a005c59d143e) (w 0x1044502400d96a2 0x27ec55288168027 0x61c56c82c4802f 0x6e00382df126a))) (q (q (w 0x14241f5803f063d 0x94c538887f04f2 0x34c16f8a1d12fe 0x7a010c21d00c6) (w 0x21b418e80f5003a 0x1caa00ec0690eee 0x227200fc3a307ea 0x96003886d005a)) (q (w 0x1972014ca8f030d 0x87c3c2402d800e 0x8cc009840f0c86 0x275c23084630f8e) (w 0x10b449f859d085a 0x187c31386248027 0x1b6c07a86490152 0x8c436818b17da)))) (q (q (q (w 0x1bba017c00700d2 0x297a019c00516ba 0x160c01981f906d2 0x1bb41f689690552) (w 0x8d424386ef0136 0x5e40b2852f000a 0x1bba019c6d5000e 0xd636a800514ce)) (q (w 0x17342e787d50b75 0x4dc003823504d2 0x121c04d83ed0dda 0xde00286ef0a5e) (w 0x2194374817b0049 0xd401986e3090e 0x1bb401b841b026e 0x80c00286ef0136))) (q (q (w 0x13a012c6d50066 0x13d4062835108aa 0x27a43ac83d10ae6 0x92c3cb8269051e) (w 0x116c3008007046a 0x14377809b0dda 0x1bac566800702ca 0x1b8c37786eb1242)) (q (w 0x9436a8137000a 0x17407b4005806a 0xce0038150804b 0x7e201ac00702d1) (w 0x1c1024037800e 0xee00381568073 0x8d2021c0070c55 0x1c1234045800e))))) (q (q (q (q (w 0x126003816a808f 0xa52026c00704d1 0x1c14d404f800e 0x15600382d080a7) (w 0x91202bc0070495 0x1c195405d800e 0x18e003829e80bf 0x22fa032c0070589)) (q (w 0x1c0d24067800e 0xe003800280db 0xe12038c0070f51 0x1c2354073800e) (w 0x1ee00384cc80f3 0x2203fc0070ad9 0x1c0ed4009800e 0x20e00382248103))) (q (q (w 0x8a042c00702c9 0x1c0f44023800e 0x2260038124810f 0x3b2045c00706fd) (w 0x1c135408d800e 0x1e00380e6811f 0x1bb2048c0050dc9 0x12c04d80910062)) (q (w 0xb7c4b180988063 0x24c03980768127 0x12c04880310136 0x262018c6d50dd6) (w 0x244547807388a6 0x1e2203bc6e90062 0x5cc19d8351003e 0x12dc25c83170652)))) (q (q (q (w 0x16541e985010a12 0x28745448a9a803f 0xb7c5b6801f039e 0x4418484cf000a) (w 0x21424c836b062a 0x6e40418031008a 0x242002c0770906 0xc9a008c03100e6)) (q (w 0x164000806115ce 0x42c1fe85670486 0x3f433486731572 0x2b2418282b908f6) (w 0x6b428584251576 0x121c39e85fd0e1a 0x2441e985d30a5e 0x274410e82df0b6a))) (q (q (w 0xc4008859d000a 0x9a002c6e30003 0x4048800509da 0x14a000c6d50096) (w 0xc0c16b8283031a 0x22c15a80f10192 0x8c043808d0176 0x1f5401b40058002)) (q (w 0x40028047008a 0x124470800c8023 0x400280470286 0x7c0268010803f) (w 0x4637680010046 0x12c13683d3005d 0x4600280010022 0x69c0e582db00c9)))))) (q (q (q (w 0xc1416b88df02e6 0x4600886e2803f 0x8c243801d0dd1 0x1400880010012) (w 0x185400c86548003 0x19c433686510c36 0x409b80030796 0x228c23f8186800b)) (q (w 0x16943108665000a 0x1db406781c700ca 0x854181887f112a 0x1b5416f809b14da) (w 0x409b80030dce 0x20401c40058dca 0xb5c1818089056a 0x1c02a828700d6))) (q (q (w 0x11c0728003010e 0x1400085990046 0x6a002c6e50dc6 0x4dc2158b570052) (w 0x1436a82df0006 0x1ba2004c6e50002 0xb5c0b981951376 0x21c07282870512)) (w 0x142cc86e50006 0x1b8c0008009008e 0x7 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,229),(1,15033426006),(3,118209782013992),(5,21104030011617511733188256700440100908),(6,968374537145385126),(9,38388006895679899919777824),(10,59380405968901),(11,38387195256955056685531180),(15,35726714508422124295412815681009557536),(16,572019280921944105),(17,1499169),(18,22542136016901),(21,824227458869207081),(22,184668476852551686),(23,6752080356855620485161),(25,1098981675520901284),(26,12349448325),(28,103366442385556),(29,1315075283132653572),(30,4169207377580372672518),(32,563017030543646797),(33,2072821),(35,1499315),(37,126),(38,2072765),(39,139100570443909),(43,1761427),(45,572025878998384695),(46,1787960941527588882),(47,2007164),(49,2324532975707915386898),(51,11546080100356),(54,12645793054724),(55,980486899010303955421402611788),(56,1098981675520901253),(58,132506252402812),(60,17181941979),(61,9335183005970855198870),(62,76473450434699700372865184),(63,16980050067),(67,12416639016),(68,11611185192),(71,139100503253032),(75,272377942098461814094416937000),(76,15100510224),(77,8523849783),(81,2576175541549400078886664677982240),(106,47832917008403),(145,572025879065714767),(163,463926289976598566),(166,55531914207237),(169,486444291670253573),(197,68722496970784),(198,100617059360808),(201,100616522227752),(202,127005875298344),(219,72846303856306410151280680),(277,38388006963242143821783062),(281,572025878663061551),(294,47831507533831),(297,69825095983126),(318,53882311630898),(357,16980091054),(372,69827377815599),(454,572019281996062765),(462,572025878931587117),(553,69826572115985),(560,563017030140936269),(573,224858516987950),(578,75566940623003356736667826),(613,572019281995980887),(636,423386199232225349),(680,572025879736934487),(772,216055242866692),(773,218254266122244),(775,213858904293420),(776,222652312633348),(790,69825498677335),(804,217707194990636),(834,33854018585804027250196524),(877,69827377455136),(896,55528558764037),(902,69827377741886),(926,69827377872958),(935,3320765255823988736044),(937,55528357437445),(942,1153060609002676412),(950,69825498669118),(962,33854018585810625662386222),(963,4685981960860659916841),(978,69827377856604),(989,4575229431126910681120),(999,508963389520404559),(1041,563012082606833700),(1043,572010484829118496),(1078,2751725588),(1085,62126433837088),(1087,4161200147),(1102,2751725590),(1108,6778568709),(1113,6308945939),(1114,8523595835),(1128,4685981961960171429943),(1133,55531578957860),(1165,56631627210784),(1208,572025878663061559),(1219,69822679760918),(1233,30829748465705265861550086),(1239,8523251547150365376678),(1240,38388006886672702141603886),(1248,423386197889835030),(1272,6912925715),(1292,69826371084375),(1294,69826370789398),(1295,38386900045993434027507756),(1298,53332622811168),(1300,30829305680793252013326340),(1305,572017631654699070),(1331,69825498636343),(1333,572013783363805225),(1335,391851654649405462),(1336,47833453936695),(1349,69827377856572),(1350,572019281593294880),(1351,572025879736934455),(1355,34156176249234388490338350),(1363,55528357437448),(1366,8523726907),(1374,68726725271643),(1384,30829748429675369062522886),(1387,222109872152620),(1402,68727664844845),(1407,4095641094161963606038),(1429,855785096552431751),(1446,968375087236694163),(1448,12819292332),(1470,572024230469533743),(1526,69822142816288)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2704272 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0xa1c007803516a1 0x166402380e500ae 0x3a002c007010e 0xa004c07f009e) (w 0x118400b401194ce 0x11fc38682db073a 0x2caa00bc59d085a 0x2d4400480870326)) (q (w 0x1b5404386ed011e 0x4dc00940098022 0x2600480110006 0xf64253814700c5) (w 0xf1c3b68a1904fa 0x182a009c47f085a 0x4c03786850ea6 0x28943dd85a31432))) (q (q (w 0x22cc3168bed104e 0x22d45338137049a 0xc004842d0dce 0x62c05140138002) (w 0x10b42ce84610466 0x5c57a800a8033 0x8c17d86d91516 0x1c3445a84610032)) (q (w 0xc21689710466 0x4c00480010b3a 0x2e00086e68013 0x1b5400480231519) (w 0x8aa001c0030022 0xb7c50e8a6f15fe 0x33444e400981a6 0x4e01680248023)))) (q (q (q (w 0x1d4001c0030dc9 0x121200cc09b002f 0x37c5a6807b032a 0x23c038800f079e) (w 0x11c2cc8087000e 0x1b7a003c0010086 0x634165400f800a 0x11c0478007001a)) (q (w 0x6400286d4800f 0x3401786d4801b 0x1f2006c0170032 0x5e2fd842100f2) (w 0x6da006c00d0dc5 0x3d418280510416 0xb5c14480c90046 0x21c2cb8195050a))) (q (q (w 0x343754019808e 0x260058009001b 0x17ec026875d002d 0x5e001813d0dda) (w 0xf1c459805d0acd 0x48c3a78a1f0c92 0x1ba423f804105d2 0x1b5401180190db6)) (q (w 0x5c2ce800915ea 0x19a004c00b001a 0x11fc43689f1029a 0x340058023049a) (w 0x268c1eb88b4802f 0x334036802d1152 0x21b403480f5154e 0x8c5f6824d04da))))) (q (q (q (q (w 0x5e00b800d0016 0x1a7c27081530c11 0x9043c285110d0a 0xdec01f81ef0ac6) (w 0x27044c3825304f2 0xb7c43f8a71143a 0x5c36a80d314d6 0x182a006c00d0016)) (q (w 0x19244d180110026 0x340044011849a 0x26400140098dd6 0x3636a800908a6) (w 0x10d455e84d10dcd 0x142402d847b0d22 0x2a3c386873d0a16 0x24001845b05be))) (q (q (w 0x636a8001001a 0x246c1c68aad012d 0xe004850308fe 0x1e1368007001d) (w 0x8745f6801f10f5 0x8c0238009000e 0x1400040078002 0x1c000826d005e)) (q (w 0x18c401d40018dc6 0x234400040058c1e 0x1e1a003c0090a06 0x1f3c2658aad152e) (w 0x140c005891b0006 0x1c36a80230012 0x142451940038002 0x54a003c0010012)))) (q (q (q (w 0x9045688a29152e 0x9e401f850b0ac6 0x29c41298a1d130e 0x1c06a800301a6) (w 0xb7c000800b0012 0x1e00480010042 0xad4019808916a1 0x26bc01182d70606)) (q (w 0x11c02f8087032a 0xc37480070daa 0x1764459803c8007 0x874182824d0a76) (w 0x2400386d50046 0x1842006c0030002 0x134c56b8a1f1166 0x1c04126800d09aa))) (q (q (w 0x87443d83050532 0x1c36a802317da 0xc000800b0012 0x1e00386d48007) (w 0x1c3417c84f90a85 0x123c46d85611362 0x13442ce8b7d1046 0x3600480010006)) (q (w 0x2ec07b80150009 0x2df400681430072 0x2a2c15a82b90582 0x21c00584d10f4a) (w 0x8c001859d0012 0x15440084005800e 0xac18382b917da 0x9b40118005043a)))))) (w 0xc0008009000e 0x96 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h15 h28 h32 h33 h36 h42 h44 h52 h53 h58 h59 h60 h64 h76 h78 h79 h96 h100 h106 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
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
  have u17 := (R (R Z3995 u42 42) u106 106)
  have u81 := (R (R Z3996 u42 42) u106 106)
  have u97 := (R (R Z4082 u42 42) u106 106)
  have u117 := (R (R Z4119 u42 42) u106 106)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2704272 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1168 85),(R u37 Z2291 37),(R (R Z3315 u96 96) u124 124)⟩,⟨(R u78 Z291 78),Z1385,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3742⟩,⟨(R u78 Z702 78),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2806,Z4153⟩,⟨Z955,(R u37 Z1972 37),(R u121 Z2942 121),Z955⟩⟩,⟨⟨(R u65 Z63 65),(R u32 Z1202 32),(R u78 Z2371 78),Z3417⟩,⟨Z402,(R u21 Z1462 21),Z2593,Z3821⟩,⟨(R u79 Z765 79),(R u36 Z1775 36),Z2849,(R u79 Z765 79)⟩,⟨Z989,(R u36 Z2022 36),(R u57 Z3112 57),Z989⟩⟩,⟨⟨(R u65 Z117 65),(R u57 Z1248 57),Z2413,Z3505⟩,⟨(R (R Z484 u14 14) u42 42),(R u32 Z1515 32),Z2646,(R (R Z4023 u42 42) u106 106)⟩,⟨(R u78 Z818 78),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u78 Z818 78)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2058 u100 100),(R (R (R Z3184 u58 58) u64 64) u190 190),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u36 Z157 36),Z1335,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3639⟩,⟨(R u79 Z555 79),(R u32 Z1562 32),Z2772,Z4064⟩,⟨Z922,(R u101 Z1932 101),(R u57 Z2926 57),Z922⟩,⟨Z1128,Z2205,(R (R (R Z3236 u59 59) u64 64) u191 191),Z1128⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1180,(R u101 Z2322 101),Z3319⟩,⟨Z332,Z1391,Z2551,Z3753⟩,⟨(R u78 Z706 78),Z1712,Z2814,(R u78 Z706 78)⟩,⟨(R Z960 u17 17),(R u101 Z1987 101),(R u121 Z2977 121),(R Z960 u17 17)⟩⟩,⟨⟨(R u65 Z67 65),Z1218,Z2385,Z3427⟩,⟨(R u1 Z408 1),(R u85 Z1482 85),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3854⟩,⟨(R u79 Z772 79),Z1808,(R Z2854 u117 117),(R u79 Z772 79)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u36 Z2028 36),(R u121 Z3137 121),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z128 65),(R u121 Z1268 121),(R u79 Z2417 79),Z3521⟩,⟨Z512,Z1533,Z2686,Z4041⟩,⟨Z897,(R u37 Z1879 37),Z2895,Z897⟩,⟨(R u21 Z1080 21),(R u57 Z2080 57),Z3206,(R u21 Z1080 21)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),Z1339,Z2466,Z3651⟩,⟨(R u12 Z566 12),(R u79 Z1591 79),Z2790,(R (R Z4117 u42 42) u106 106)⟩,⟨Z926,(R u101 Z1936 101),(R u121 Z2930 121),Z926⟩,⟨(R u21 Z1133 21),Z2219,Z3258,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨Z35,(R u32 Z1191 32),Z2343,Z3325⟩,⟨(R u79 Z343 79),(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R Z2564 u52 52) u178 178),Z3757⟩,⟨(R u78 Z720 78),(R (R Z1737 u33 33) u42 42),(R Z2829 u53 53),(R u78 Z720 78)⟩,⟨Z969,(R u101 Z1999 101),(R u121 Z3037 121),Z969⟩⟩,⟨⟨(R u65 Z71 65),Z1227,Z2394,Z3488⟩,⟨(R u65 Z437 65),(R u85 Z1493 85),Z2627,Z3901⟩,⟨Z777,(R (R Z1813 u97 97) u100 100),Z2862,Z777⟩,⟨Z1035,Z2035,(R u121 Z3150 121),Z1035⟩⟩,⟨⟨Z141,Z1288,(R u79 Z2424 79),Z3545⟩,⟨(R u12 Z521 12),(R u78 Z1545 78),Z2764,Z4048⟩,⟨Z901,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2907,Z901⟩,⟨(R u85 Z1103 85),(R (R Z2112 u97 97) u106 106),Z3210,(R u85 Z1103 85)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z1358,Z2482,Z3666⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1597,Z2794,Z4124⟩,⟨(R Z932 u81 81),(R u101 Z1941 101),(R u121 Z2934 121),(R Z932 u81 81)⟩,⟨(R u21 Z1143 21),(R (R (R (R Z2273 u76 76) u100 100) u106 106) u124 124),Z3262,(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u32 Z1197 32),(R u78 Z2359 78),Z3385⟩,⟨(R Z379 u136 136),(R u21 Z1449 21),Z2589,Z3816⟩,⟨(R u79 Z761 79),(R u36 Z1770 36),Z2838,(R u79 Z761 79)⟩,⟨Z980,(R u36 Z2016 36),(R u121 Z3041 121),Z980⟩⟩,⟨⟨(R u1 Z92 1),Z1235,(R Z2408 u15 15),Z3496⟩,⟨Z455,(R u32 Z1504 32),Z2642,Z3914⟩,⟨(R u32 Z797 32),(R u36 Z1825 36),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u32 Z797 32)⟩,⟨(R u21 Z1044 21),Z2051,Z3178,(R u21 Z1044 21)⟩⟩,⟨⟨(R u36 Z151 36),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u79 Z2428 79),Z3610⟩,⟨(R Z538 u15 15),(R u32 Z1554 32),Z2768,Z4057⟩,⟨(R Z906 u17 17),(R u37 Z1908 37),Z2911,(R Z906 u17 17)⟩,⟨(R u85 Z1108 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3231,(R u85 Z1108 85)⟩⟩,⟨⟨Z285,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2486,Z3694⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u32 Z1608 32),Z2798,Z4134⟩,⟨Z944,(R u37 Z1961 37),(R u121 Z2938 121),Z944⟩,⟨(R u85 Z1157 85),(R u37 Z2281 37),Z3298,(R u85 Z1157 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1169 85),(R u101 Z2307 101),(R (R Z3316 u96 96) u124 124)⟩,⟨(R (R Z322 u5 5) u15 15),Z1388,(R u121 Z2516 121),Z3745⟩,⟨(R u78 Z703 78),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2811,Z4163⟩,⟨Z956,(R u37 Z1974 37),(R u121 Z2943 121),Z956⟩⟩,⟨⟨(R u65 Z64 65),Z1205,(R u78 Z2375 78),Z3418⟩,⟨Z403,(R Z1470 u157 157),Z2594,Z3822⟩,⟨(R u79 Z766 79),Z1782,Z2850,(R u79 Z766 79)⟩,⟨Z990,(R u36 Z2023 36),(R u57 Z3117 57),Z990⟩⟩,⟨⟨(R u65 Z118 65),(R u57 Z1251 57),Z2414,Z3506⟩,⟨(R u78 Z491 78),Z1518,Z2674,Z4027⟩,⟨Z883,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R (R (R Z2885 u52 52) u64 64) u184 184),Z883⟩,⟨Z1076,(R Z2060 u100 100),Z3188,Z1076⟩⟩,⟨⟨(R u12 Z158 12),Z1336,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3641⟩,⟨(R u79 Z556 79),Z1566,(R Z2776 u53 53),(R (R Z4114 u42 42) u106 106)⟩,⟨Z923,(R u101 Z1933 101),(R u57 Z2927 57),Z923⟩,⟨Z1129,Z2211,Z3239,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1182,Z2325,Z3321⟩,⟨Z333,Z1392,Z2560,Z3754⟩,⟨(R u78 Z707 78),(R u36 Z1724 36),Z2815,(R u78 Z707 78)⟩,⟨(R Z962 u17 17),(R u101 Z1996 101),(R u121 Z2979 121),(R Z962 u17 17)⟩⟩,⟨⟨(R u65 Z68 65),Z1220,Z2387,Z3428⟩,⟨(R u1 Z415 1),(R u85 Z1487 85),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3866⟩,⟨(R u79 Z773 79),Z1809,(R Z2855 u117 117),(R u79 Z773 79)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u36 Z2029 36),(R u121 Z3138 121),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z129 65),(R u121 Z1271 121),(R u79 Z2418 79),Z3522⟩,⟨(R u12 Z515 12),(R u78 Z1536 78),(R (R Z2698 u100 100) u124 124),Z4042⟩,⟨Z898,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2899,Z898⟩,⟨(R u21 Z1081 21),(R (R Z2086 u33 33) u42 42),Z3207,(R u21 Z1081 21)⟩⟩,⟨⟨Z173,Z1340,Z2467,Z3661⟩,⟨(R u12 Z567 12),Z1592,Z2791,(R (R Z4120 u42 42) u106 106)⟩,⟨Z927,(R u101 Z1937 101),(R u121 Z2931 121),Z927⟩,⟨(R u21 Z1140 21),Z2220,Z3259,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u32 Z1193 32),(R (R Z2351 u14 14) u42 42),Z3326⟩,⟨(R u79 Z346 79),(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3773⟩,⟨(R u78 Z721 78),Z1757,(R Z2830 u53 53),(R u78 Z721 78)⟩,⟨Z970,(R u101 Z2000 101),(R u121 Z3038 121),Z970⟩⟩,⟨⟨Z87,(R Z1230 u96 96),Z2399,Z3489⟩,⟨(R u65 Z441 65),Z1496,Z2630,(R (R Z3907 u42 42) u106 106)⟩,⟨(R u32 (R u12 Z794 12) 32),(R (R Z1814 u97 97) u100 100),Z2863,(R u32 (R u12 Z794 12) 32)⟩,⟨Z1037,Z2045,(R Z3155 u117 117),Z1037⟩⟩,⟨⟨(R u12 Z146 12),Z1305,Z2425,Z3546⟩,⟨(R u12 Z522 12),(R u78 Z1546 78),Z2765,Z4049⟩,⟨Z902,Z1905,Z2908,Z902⟩,⟨(R u85 Z1104 85),Z2170,Z3211,(R u85 Z1104 85)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2483,Z3668⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u79 Z1598 79),Z2795,Z4126⟩,⟨Z936,Z1957,(R u121 Z2935 121),Z936⟩,⟨(R u21 Z1144 21),(R (R (R (R Z2275 u76 76) u100 100) u106 106) u124 124),Z3263,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u32 Z1199 32),(R u78 Z2365 78),Z3390⟩,⟨Z383,(R u21 Z1452 21),Z2590,Z3817⟩,⟨(R u79 Z762 79),(R u36 Z1771 36),Z2839,(R u79 Z762 79)⟩,⟨Z982,(R u36 Z2017 36),Z3105,Z982⟩⟩,⟨⟨(R u1 Z102 1),(R u57 Z1239 57),Z2409,Z3498⟩,⟨Z459,Z1507,Z2643,Z3916⟩,⟨(R u79 (R u78 Z805 78) 79),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u79 (R u78 Z805 78) 79)⟩,⟨(R u21 Z1046 21),Z2052,(R (R (R Z3179 u58 58) u64 64) u190 190),(R u21 Z1046 21)⟩⟩,⟨⟨(R u12 Z152 12),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2435,Z3613⟩,⟨(R u79 Z550 79),(R u32 Z1557 32),Z2769,Z4058⟩,⟨(R Z908 u17 17),(R u37 Z1910 37),(R u57 Z2923 57),(R Z908 u17 17)⟩,⟨(R u85 Z1109 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u85 Z1109 85)⟩⟩,⟨⟨(R u78 Z287 78),Z1372,Z2487,Z3697⟩,⟨(R u79 (R u78 Z645 78) 79),(R u32 Z1609 32),Z2799,Z4140⟩,⟨Z945,(R u37 Z1969 37),(R u121 Z2939 121),Z945⟩,⟨(R u85 Z1159 85),(R u37 Z2284 37),Z3304,(R u85 Z1159 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1170 85),(R u101 Z2313 101),Z3317⟩,⟨(R (R Z326 u5 5) u15 15),Z1389,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3747⟩,⟨(R u78 Z704 78),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2812,Z4164⟩,⟨(R Z957 u17 17),(R Z1983 u167 167),(R u121 Z2944 121),(R Z957 u17 17)⟩⟩,⟨⟨(R u65 Z65 65),Z1214,Z2382,Z3422⟩,⟨Z404,(R u85 Z1475 85),Z2610,Z3823⟩,⟨(R u79 Z770 79),Z1785,Z2851,(R u79 Z770 79)⟩,⟨Z1001,Z2025,(R u57 Z3118 57),Z1001⟩⟩,⟨⟨(R u65 Z126 65),(R Z1256 u17 17),(R u79 Z2415 79),Z3517⟩,⟨(R u78 Z502 78),(R Z1525 u14 14),Z2677,Z4030⟩,⟨Z894,(R u37 Z1873 37),Z2887,Z894⟩,⟨(R u21 Z1077 21),Z2064,Z3193,(R u21 Z1077 21)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1337,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3642⟩,⟨(R u79 Z557 79),Z1571,(R Z2777 u53 53),(R (R Z4115 u42 42) u106 106)⟩,⟨Z924,(R u101 Z1934 101),(R u57 Z2928 57),Z924⟩,⟨(R u21 Z1130 21),Z2217,Z3252,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u32 Z1187 32),Z2329,Z3322⟩,⟨(R u79 Z334 79),Z1393,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3755⟩,⟨(R u78 Z718 78),(R u36 Z1725 36),Z2823,(R u78 Z718 78)⟩,⟨Z967,(R u101 Z1997 101),(R u121 Z2981 121),Z967⟩⟩,⟨⟨(R u65 Z69 65),Z1221,Z2388,Z3430⟩,⟨(R u1 Z421 1),(R u85 Z1488 85),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3868⟩,⟨(R u79 Z774 79),Z1810,(R Z2856 u117 117),(R u79 Z774 79)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u36 Z2030 36),(R u121 Z3143 121),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z130 65),(R u121 Z1274 121),Z2420,Z3524⟩,⟨(R u12 Z516 12),(R u78 Z1543 78),(R (R Z2699 u100 100) u124 124),Z4043⟩,⟨Z899,(R u101 Z1891 101),Z2903,Z899⟩,⟨(R u21 Z1083 21),(R u121 Z2102 121),Z3208,(R u21 Z1083 21)⟩⟩,⟨⟨Z179,Z1341,Z2473,Z3663⟩,⟨(R u12 Z570 12),(R u79 Z1595 79),Z2792,(R (R Z4122 u42 42) u106 106)⟩,⟨Z928,(R u101 Z1938 101),(R u121 Z2932 121),Z928⟩,⟨(R u21 Z1141 21),Z2221,Z3260,(R u21 Z1141 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1195,(R (R Z2354 u14 14) u42 42),Z3327⟩,⟨(R Z349 u69 69),(R (R (R Z1446 u76 76) u96 96) u124 124),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3774⟩,⟨(R u78 Z723 78),(R (R (R Z1760 u97 97) u100 100) u106 106),(R Z2832 u53 53),(R u78 Z723 78)⟩,⟨Z971,Z2009,(R u121 Z3039 121),Z971⟩⟩,⟨⟨(R u1 Z90 1),(R Z1233 u96 96),(R Z2404 u15 15),Z3491⟩,⟨(R u65 Z447 65),Z1500,Z2639,Z3910⟩,⟨(R u12 Z795 12),(R (R Z1815 u97 97) u100 100),Z2869,(R u12 Z795 12)⟩,⟨Z1038,Z2046,Z3158,Z1038⟩⟩,⟨⟨(R u12 Z149 12),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u79 Z2426 79),Z3557⟩,⟨Z528,(R Z1548 u96 96),Z2766,(R (R Z4054 u42 42) u106 106)⟩,⟨Z903,(R u37 Z1906 37),Z2909,Z903⟩,⟨(R u85 Z1106 85),Z2181,Z3226,(R u85 Z1106 85)⟩⟩,⟨⟨Z247,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2484,Z3670⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u79 Z1599 79),Z2796,Z4131⟩,⟨Z941,(R u37 Z1959 37),(R u121 Z2936 121),Z941⟩,⟨(R Z1154 u151 151),Z2276,Z3292,(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u32 Z1200 32),Z2369,Z3412⟩,⟨Z400,(R u21 Z1456 21),Z2591,Z3818⟩,⟨(R u79 Z763 79),(R u36 Z1773 36),Z2840,(R u79 Z763 79)⟩,⟨(R Z983 u81 81),Z2019,(R u57 Z3106 57),(R Z983 u81 81)⟩⟩,⟨⟨(R u1 Z103 1),(R u57 Z1242 57),Z2411,Z3500⟩,⟨(R u12 Z462 12),(R u32 Z1511 32),Z2644,Z3917⟩,⟨(R u79 (R u78 Z807 78) 79),(R (R (R u36 Z1841 36) u52 52) u164 164),(R (R Z2882 u52 52) u184 184),(R u79 (R u78 Z807 78) 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2053,(R (R (R Z3180 u58 58) u64 64) u190 190),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u12 Z155 12),Z1325,Z2437,Z3632⟩,⟨(R u79 Z551 79),(R u32 Z1558 32),Z2770,Z4061⟩,⟨Z920,(R u37 Z1911 37),(R u57 Z2924 57),Z920⟩,⟨(R u85 Z1111 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u85 Z1111 85)⟩⟩,⟨⟨(R u78 Z288 78),Z1373,Z2488,Z3703⟩,⟨(R u79 (R u78 Z647 78) 79),(R u32 Z1614 32),(R Z2802 u117 117),Z4147⟩,⟨Z946,(R u37 Z1970 37),(R u121 Z2940 121),Z946⟩,⟨(R u85 Z1166 85),(R u37 Z2287 37),(R (R Z3312 u96 96) u124 124),(R u85 Z1166 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1171 85),(R u101 Z2320 101),Z3318⟩,⟨(R u79 Z331 79),Z1390,Z2541,Z3752⟩,⟨(R u78 Z705 78),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2813,Z4167⟩,⟨(R Z959 u17 17),(R u101 Z1985 101),(R u121 Z2945 121),(R Z959 u17 17)⟩⟩,⟨⟨(R u65 Z66 65),Z1215,Z2383,Z3425⟩,⟨Z405,(R u85 Z1481 85),Z2613,Z3825⟩,⟨(R u79 Z771 79),(R Z1791 u33 33),Z2852,(R u79 Z771 79)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2026,(R u121 Z3132 121),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z127 65),(R u121 Z1265 121),Z2416,Z3519⟩,⟨(R (R Z509 u76 76) u106 106),(R u78 Z1532 78),Z2680,(R (R Z4039 u42 42) u106 106)⟩,⟨Z896,(R u37 Z1875 37),Z2888,Z896⟩,⟨(R u21 Z1078 21),(R u57 Z2076 57),Z3205,(R u21 Z1078 21)⟩⟩,⟨⟨(R u36 Z160 36),Z1338,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3649⟩,⟨Z558,(R Z1579 u15 15),(R Z2778 u53 53),(R (R Z4116 u42 42) u106 106)⟩,⟨Z925,(R u101 Z1935 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z925⟩,⟨(R u21 Z1131 21),Z2218,Z3257,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1189,Z2332,Z3323⟩,⟨(R u79 Z335 79),Z1422,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3756⟩,⟨(R u78 Z719 78),(R u36 Z1728 36),Z2824,(R u78 Z719 78)⟩,⟨Z968,(R u101 Z1998 101),(R u121 Z3036 121),Z968⟩⟩,⟨⟨(R u65 Z70 65),Z1224,Z2390,Z3443⟩,⟨(R u65 Z434 65),(R u85 Z1490 85),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3900⟩,⟨(R u79 Z775 79),Z1811,Z2859,(R u79 Z775 79)⟩,⟨Z1033,Z2031,(R u121 Z3144 121),Z1033⟩⟩,⟨⟨Z139,(R u121 Z1277 121),(R u79 Z2421 79),Z3525⟩,⟨(R u12 Z520 12),Z1544,Z2753,Z4046⟩,⟨Z900,(R u101 Z1895 101),Z2906,Z900⟩,⟨(R u21 Z1085 21),(R u121 Z2106 121),Z3209,(R u21 Z1085 21)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1352,Z2478,Z3665⟩,⟨(R u12 Z576 12),(R u79 Z1596 79),Z2793,(R (R Z4123 u42 42) u106 106)⟩,⟨Z929,(R u101 Z1939 101),(R u121 Z2933 121),Z929⟩,⟨(R u21 Z1142 21),Z2222,Z3261,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u32 Z1196 32),Z2358,Z3328⟩,⟨(R Z375 u136 136),Z1447,Z2588,Z3810⟩,⟨(R u79 Z757 79),Z1765,Z2837,(R u79 Z757 79)⟩,⟨Z972,Z2011,(R u121 Z3040 121),Z972⟩⟩,⟨⟨(R u1 Z91 1),(R Z1234 u96 96),(R Z2406 u15 15),Z3495⟩,⟨(R u65 Z450 65),(R u32 Z1501 32),Z2641,Z3911⟩,⟨(R u32 (R u12 Z796 12) 32),(R u36 Z1819 36),Z2875,(R u32 (R u12 Z796 12) 32)⟩,⟨Z1040,Z2047,Z3168,Z1040⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u79 Z2427 79),Z3598⟩,⟨Z532,Z1553,Z2767,Z4056⟩,⟨(R Z904 u17 17),(R u37 Z1907 37),Z2910,(R Z904 u17 17)⟩,⟨(R u85 Z1107 85),Z2188,Z3227,(R u85 Z1107 85)⟩⟩,⟨⟨(R u78 Z284 78),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2485,Z3689⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R Z1601 u96 96),Z2797,Z4132⟩,⟨Z943,(R u37 Z1960 37),(R u121 Z2937 121),Z943⟩,⟨(R u85 Z1156 85),(R u37 Z2278 37),Z3293,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1201,(R u78 Z2370 78),Z3415⟩,⟨Z401,(R u21 Z1458 21),Z2592,Z3820⟩,⟨(R u79 Z764 79),(R u36 Z1774 36),Z2841,(R u79 Z764 79)⟩,⟨(R Z985 u81 81),Z2020,(R u57 Z3111 57),(R Z985 u81 81)⟩⟩,⟨⟨(R u1 Z104 1),(R u57 Z1245 57),(R u79 Z2412 79),Z3501⟩,⟨(R u12 Z473 12),(R u32 Z1513 32),Z2645,Z4017⟩,⟨(R u79 Z812 79),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R (R Z2883 u64 64) u184 184),(R u79 Z812 79)⟩,⟨(R u85 Z1060 85),Z2057,(R (R (R Z3181 u58 58) u64 64) u190 190),(R u85 Z1060 85)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1328,Z2444,Z3635⟩,⟨Z554,(R u32 Z1560 32),Z2771,Z4063⟩,⟨Z921,(R u37 Z1913 37),(R u57 Z2925 57),Z921⟩,⟨(R u85 Z1112 85),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u85 Z1112 85)⟩⟩,⟨⟨(R u78 Z290 78),Z1375,(R u57 Z2490 57),Z3706⟩,⟨(R u79 (R u78 Z648 78) 79),(R u32 Z1620 32),(R Z2803 u117 117),Z4152⟩,⟨Z954,(R u37 Z1971 37),(R u121 Z2941 121),Z954⟩,⟨(R u85 Z1167 85),(R u37 Z2290 37),(R (R Z3313 u96 96) u124 124),(R u85 Z1167 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
