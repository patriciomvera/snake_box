import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2739389 : Store4 := (node (node (node (node (node (lf 57349) (lf 11611185293) (lf 1794139) (lf 3227955)) (node (lf 1171471) (lf 1499191) (lf 59380406698052) (lf 139647641436176)) (node (lf 1532059) (lf 4026925088) (lf 13503584176538181550126) (lf 126458199326806)) (node (lf 56627600613383) (lf 5436465223) (lf 17181941948) (lf 56627600613383))) (node (node (lf 4630585349) (lf 16040452263) (lf 53332690034775) (lf 3293515)) (node (lf 7674638256168252850312) (lf 4228358203) (lf 60480052543558) (lf 1925155)) (node (lf 999903581619568790) (lf 5839052807) (lf 62129722499121) (lf 15772467302)) (node (lf 127005875364007) (lf 8781650092566125265038) (lf 141304291885280) (lf 127005875364007))) (node (node (lf 4764803079) (lf 97318524493969) (lf 15101321423) (lf 3277151)) (node (lf 12147925139) (lf 68723570810925) (lf 68727060930661) (lf 131952670539816)) (node (lf 811043) (lf 4698177544) (lf 9445818464106941382832) (lf 811043)) (node (lf 101716705222821) (lf 123709085573265) (lf 3227925) (lf 101716705222821))) (node (node (lf 2751537159) (lf 1482805) (lf 141302345490649) (lf 3252619)) (node (lf 12282159239) (lf 69823216705591) (lf 139104396091565) (lf 125356540198966)) (node (lf 99517413531813) (lf 1053962173398220994) (lf 8523849851) (lf 99517413531813)) (node (lf 1433763) (lf 14497120404) (lf 3326245) (lf 1433763)))) (node (node (node (lf 1106053) (lf 8707709976289488437388) (lf 6376087635) (lf 3350935)) (node (lf 96216999387271) (lf 30239925518358) (lf 59380406452260) (lf 12080930868)) (node (lf 12684845205) (lf 6778626117) (lf 140203907735759) (lf 139652339056726)) (node (lf 88858040197222780681601030) (lf 7449731143) (lf 69827243663423) (lf 88858040197222780681601030))) (node (node (lf 10000343173) (lf 1450033) (lf 69825498701903) (lf 3244369)) (node (lf 5570207763) (lf 4501284810151336230938) (lf 1071984270166769830) (lf 16912449571)) (node (lf 270353) (lf 12027736550504854511622) (lf 62129789599792) (lf 16108052592)) (node (lf 8486285992611741450374) (lf 62128917192783) (lf 3187075) (lf 8486285992611741450374))) (node (node (lf 2582715319200744800263) (lf 132503030833321) (lf 14967038159) (lf 3195235)) (node (lf 12147925125) (lf 16980091067) (lf 68727060930605) (lf 13087703092)) (node (lf 29140078370853) (lf 745549) (lf 1007667) (lf 29140078370853)) (node (lf 128105521160329) (lf 132505178579089) (lf 3227927) (lf 128105521160329))) (node (node (lf 139273) (lf 32988906012708) (lf 1153045214564909264) (lf 10939924496)) (node (lf 2214780949) (lf 17114325179) (lf 9298240007368015970476) (lf 138550679928886)) (node (lf 125905424130181) (lf 7315529805) (lf 8523833403) (lf 125905424130181)) (node (lf 1053944579064430754) (lf 52232641470535) (lf 3260711) (lf 1053944579064430754)))) (node (node (node (lf 1335431) (lf 7449485359) (lf 14899962010) (lf 3342661)) (node (lf 13892706439) (lf 12416639127) (lf 129757943210148) (lf 1597603)) (node (lf 846764701211852940) (lf 15369609413) (lf 140203773255855) (lf 131956428636256)) (node (lf 88859811120685952352403462) (lf 4058707078566841466894) (lf 69827176415294) (lf 88859811120685952352403462))) (node (node (lf 13221601413) (lf 3288703017) (lf 12913288357932669026382) (lf 3178845)) (node (lf 10403094675) (lf 104466222637210) (lf 132506789388457) (lf 98967321215016)) (node (lf 1319057) (lf 127008023044231) (lf 132507057660081) (lf 139654083887216)) (node (lf 26940786647049) (lf 62128917192781) (lf 3260675) (lf 26940786647049))) (node (node (lf 13355835527) (lf 1080961229026328744) (lf 53332690051153) (lf 3309933)) (node (lf 3691175943) (lf 16980091053) (lf 59930162339885) (lf 126455917625396)) (node (lf 55528088969221) (lf 1679555) (lf 67076786634802) (lf 55528088969221)) (node (lf 8560118005452542083208) (lf 1080978823360118928) (lf 3195163) (lf 8560118005452542083208))) (node (node (lf 92918464454789) (lf 103916265447589) (lf 1153045214162190496) (lf 13087408144)) (node (lf 2147663892) (lf 1144019321196298414) (lf 62129856897103) (lf 15302418532)) (node (lf 8412490009117514285188) (lf 3984911095072614285324) (lf 68727732019261) (lf 8412490009117514285188)) (node (lf 3288702989) (lf 51682885648406) (lf 3195179) (lf 3288702989)))) (node (node (node (lf 873787397950718084) (lf 4228243471) (lf 1567320846489067610) (lf 3162443)) (node (lf 2951695242168969035784) (lf 12416630964) (lf 1892455) (lf 15301640227)) (node (lf 103364831641740) (lf 1630279) (lf 1974385) (lf 15772450916)) (node (lf 100616656707719) (lf 14027448463) (lf 141304359002337) (lf 100616656707719))) (node (node (lf 7231862348606289805445) (lf 3288670225) (lf 15101321435) (lf 3293533)) (node (lf 3556941829) (lf 68723570860085) (lf 131957033566376) (lf 123156577386536)) (node (lf 1335331) (lf 4765294601) (lf 9445818464107210014928) (lf 1335331)) (node (lf 26391030824968) (lf 7583965201) (lf 3350935) (lf 26391030824968))) (node (node (lf 1122313) (lf 3557187603) (lf 53332622934096) (lf 3244399)) (node (lf 47832446984199) (lf 8523341883) (lf 139104396091621) (lf 139650057355316)) (node (lf 55528894275589) (lf 1794255) (lf 1892567) (lf 55528894275589)) (node (lf 1342104577880981538) (lf 1522266157846519826) (lf 3178789) (lf 1342104577880981538))) (node (node (lf 112709673787525) (lf 103366442524836) (lf 59930162520133) (lf 126453501706256)) (node (lf 155035032051730) (lf 4094042145) (lf 69826438291535) (lf 16913031292)) (node (lf 30239724216359) (lf 13758931085) (lf 68727664771132) (lf 30239724216359)) (node (lf 7315365933) (lf 14564384919) (lf 3326251) (lf 7315365933))))) (node (node (node (node (lf 155653) (lf 15906218149) (lf 6376104027) (lf 3178813)) (node (lf 1216014781417381894) (lf 34638307581975) (lf 59380406698020) (lf 11274616867)) (node (lf 1794203) (lf 1614019) (lf 140203907735783) (lf 15772336214)) (node (lf 56628540203047) (lf 6376005711) (lf 16980476092) (lf 56628540203047))) (node (node (lf 2483200005) (lf 16040583343) (lf 69825498701915) (lf 3342667)) (node (lf 7674638256168252833928) (lf 4094124083) (lf 60480052543526) (lf 1925283)) (node (lf 999903581619568782) (lf 6912794631) (lf 62129789829200) (lf 131956831289446)) (node (lf 127005875298439) (lf 1712209) (lf 141304291786976) (lf 127005875298439))) (node (node (lf 2617434119) (lf 132503030849705) (lf 17114603743) (lf 3293535)) (node (lf 12147925125) (lf 11658900734477227950124) (lf 62129722662989) (lf 138549740404776)) (node (lf 1351843) (lf 5369282568) (lf 9445818463007429755056) (lf 1351843)) (node (lf 128104984289445) (lf 132505178595473) (lf 3277077) (lf 128104984289445))) (node (node (lf 2751537157) (lf 33538661834789) (lf 141302345490641) (lf 3187075)) (node (lf 14429642887) (lf 69823216672815) (lf 139104127590605) (lf 126456051843126)) (node (lf 125905692598437) (lf 1679437) (lf 8389615707) (lf 125905692598437)) (node (lf 1925295) (lf 1605780) (lf 3162407) (lf 1925295)))) (node (node (node (lf 1204357) (lf 1433647) (lf 8255168603) (lf 3178821)) (node (lf 11745239183) (lf 34088551759894) (lf 130307766132933) (lf 12214255651)) (node (lf 12684845197) (lf 5167947781) (lf 140203907735727) (lf 125359358771296)) (node (lf 88859811120685952419553314) (lf 5302181903) (lf 69826438225983) (lf 88859811120685952419553314))) (node (node (lf 11074084997) (lf 3288719401) (lf 69825364451415) (lf 3293521)) (node (lf 5570224147) (lf 12819341499) (lf 132506789404901) (lf 16912769148)) (node (lf 6509830161) (lf 127008023109831) (lf 62129655382064) (lf 16913358972)) (node (lf 1384489) (lf 53331750412305) (lf 3195139) (lf 1384489))) (node (node (lf 10134560903) (lf 132503030833297) (lf 17114587343) (lf 3342691)) (node (lf 1237015) (lf 12685058221) (lf 62129722466349) (lf 117659824472116)) (node (lf 55528357437477) (lf 745551) (lf 811091) (lf 55528357437477)) (node (lf 6789194545579406164104) (lf 132506252353681) (lf 3277079) (lf 6789194545579406164104))) (node (node (lf 2751602697) (lf 32988906012692) (lf 1013431976446263456) (lf 92368640737296)) (node (lf 1543675913) (lf 12819292335) (lf 9298226494919463764140) (lf 139650191573046)) (node (lf 125906229502117) (lf 6241755205) (lf 13946306041455445753914) (lf 125906229502117)) (node (lf 1417261) (lf 47834326425623) (lf 3309863) (lf 1417261)))) (node (node (node (lf 1597575) (lf 4228243495) (lf 68725987057755) (lf 3162439)) (node (lf 13892968591) (lf 12282290327) (lf 1062977070777794724) (lf 14362001443)) (node (lf 87971266199692) (lf 13758931077) (lf 9372026984762366017742) (lf 138553498501216)) (node (lf 100617059377319) (lf 14027448519) (lf 69826371108926) (lf 100617059377319))) (node (node (lf 11074183301) (lf 62125695672361) (lf 12913288357382577635406) (lf 3195229)) (node (lf 84672462880915) (lf 1548349) (lf 131957033582820) (lf 100066832859176)) (node (lf 1843361) (lf 1035945575865442498) (lf 141303419314385) (lf 139654889193596)) (node (lf 26391030841380) (lf 53331750395921) (lf 3293443) (lf 26391030841380))) (node (node (lf 11208417415) (lf 1080961229026328720) (lf 53332690051105) (lf 3342701)) (node (lf 5838659591) (lf 1135011022429913260) (lf 13429734148748914294828) (lf 15772057652)) (node (lf 29140078338053) (lf 1794253) (lf 2089191) (lf 29140078338053)) (node (lf 8560118009301034123400) (lf 6107619411) (lf 3244315) (lf 8560118009301034123400))) (node (node (lf 92368171745412) (lf 101716973625493) (lf 6913040483) (lf 117657408552976)) (node (lf 1476558856) (lf 4228358193) (lf 62129856897071) (lf 15436636262)) (node (lf 8412526037914533249156) (lf 14027432133) (lf 68726792364093) (lf 8412526037914533249156)) (node (lf 7315267629) (lf 47834259308566) (lf 3244331) (lf 7315267629)))) (node (node (node (lf 1089541) (lf 7449600047) (lf 1567320846287716428) (lf 3195211)) (node (lf 6493974569610265067656) (lf 12416630952) (lf 61029808365607) (lf 15302156388)) (node (lf 14966546575) (lf 5839118407) (lf 62129856946257) (lf 131956697071716)) (node (lf 127005875314855) (lf 16040714439) (lf 141304358904033) (lf 127005875314855))) (node (node (lf 1105927) (lf 7583703081) (lf 123710025162959) (lf 3342685)) (node (lf 1243022085866012676) (lf 4094074925) (lf 1941739) (lf 125355600674856)) (node (lf 303139) (lf 5436399625) (lf 9445818464107210014896) (lf 303139)) (node (lf 97318121824421) (lf 62128917192721) (lf 3244303) (lf 97318121824421))) (node (node (lf 1140924423) (lf 3959873587) (lf 53332622934048) (lf 3285391)) (node (lf 10256777044238822162438) (lf 4228309039) (lf 132507057823949) (lf 13087719478)) (node (lf 88253503491431971867082756) (lf 1925327) (lf 1892535) (lf 88253503491431971867082756)) (node (lf 1433773) (lf 14564237461) (lf 3195173) (lf 1433773))) (node (node (lf 11611021453) (lf 103366442524820) (lf 59930162520101) (lf 15771762704)) (node (lf 155037179535378) (lf 4161241136) (lf 69826438291503) (lf 17047249022)) (node (lf 56628003282983) (lf 15906480269) (lf 68726725247036) (lf 56628003282983)) (node (lf 12685025453) (lf 999917878962077846) (lf 3178801) (lf 12685025453))))) (node (node (node (node (lf 155655) (lf 15906349229) (lf 6241869907) (lf 3211583)) (node (lf 1216014783430656015) (lf 34088551858214) (lf 486444291670442020) (lf 11275624488)) (node (lf 14698111123) (lf 1630403) (lf 132507192058063) (lf 131955757547606)) (node (lf 56628003266567) (lf 7449747535) (lf 140754468831420) (lf 56628003266567))) (node (node (lf 4630683653) (lf 16040452239) (lf 53332690001999) (lf 3178833)) (node (lf 1543675923) (lf 8254890043) (lf 56631426072614) (lf 16107044899)) (node (lf 999903581619536014) (lf 56630687948871) (lf 62129789829168) (lf 138553901154406)) (node (lf 6715398561535624495238) (lf 6510223439) (lf 141304157569248) (lf 6715398561535624495238))) (node (node (lf 4764917767) (lf 132503030849681) (lf 14967070935) (lf 3318163)) (node (lf 1220741) (lf 12685107381) (lf 62129722662957) (lf 139649252048936)) (node (lf 1368227) (lf 5369266184) (lf 1007715) (lf 1368227)) (node (lf 101716168319113) (lf 132506252353741) (lf 3293461) (lf 101716168319113))) (node (node (lf 73733) (lf 29140480991253) (lf 141302345441489) (lf 3219847)) (node (lf 14429905047) (lf 11732696719070832541742) (lf 139104127590573) (lf 15772074038)) (node (lf 99517145063557) (lf 5436448837) (lf 8389615675) (lf 99517145063557)) (node (lf 1532067) (lf 14497120404) (lf 3211559) (lf 1532067)))) (node (node (node (lf 1335429) (lf 3288719399) (lf 6376087579) (lf 3227973)) (node (lf 13892722831) (lf 105015777091751) (lf 130307497435301) (lf 12215148598)) (node (lf 12684894357) (lf 6778560517) (lf 132507191861423) (lf 126458870415456)) (node (lf 88859811084653856798556166) (lf 7449862223) (lf 69827176546398) (lf 88859811084653856798556166))) (node (node (lf 13221568645) (lf 62125695688745) (lf 69825364418639) (lf 3227987)) (node (lf 3025491222364862709779) (lf 12685107355) (lf 128108608659625) (lf 17046683683)) (node (lf 794657) (lf 118211393151111) (lf 141303419363565) (lf 17047576702)) (node (lf 26940786663461) (lf 6510223437) (lf 3227907) (lf 26940786663461))) (node (node (lf 13355786375) (lf 132503030800529) (lf 9371954918371161194702) (lf 3178861)) (node (lf 3691175955) (lf 139100905971885) (lf 68726792429645) (lf 123157382692916)) (node (lf 29139809902597) (lf 181425459019852) (lf 811059) (lf 29139809902597)) (node (lf 8560118009301034123428) (lf 1080987069898670284) (lf 3293463) (lf 8560118009301034123428))) (node (node (lf 335881) (lf 29140413874196) (lf 1153045214564909216) (lf 98965710602256)) (node (lf 2214780937) (lf 17114325175) (lf 1957999) (lf 14362894422)) (node (lf 125906229436549) (lf 7315497029) (lf 2072701) (lf 125906229436549)) (node (lf 3288703013) (lf 52232641372183) (lf 3326247) (lf 3288703013)))) (node (node (node (lf 1335443) (lf 3154436111) (lf 68725987057741) (lf 3211591)) (node (lf 1187857) (lf 855785096552431766) (lf 127558718357668) (lf 14362632278)) (node (lf 103364831690900) (lf 15369543813) (lf 8855513644349823500462) (lf 139653010145376)) (node (lf 96218610196615) (lf 14966989007) (lf 1153061708313116862) (lf 96218610196615))) (node (node (lf 13221666949) (lf 3288702993) (lf 123710025195735) (lf 3244381)) (node (lf 1220629) (lf 4094124085) (lf 128108541542568) (lf 13087604776)) (node (lf 15100813457) (lf 963883583311200390) (lf 141303419314353) (lf 15100813457)) (node (lf 22542538801160) (lf 7584096337) (lf 3318163) (lf 22542538801160))) (node (node (lf 13355901063) (lf 3691421747) (lf 53332689952801) (lf 3162479)) (node (lf 5838921751) (lf 1564735) (lf 13429788193594314162220) (lf 131953475846196)) (node (lf 55528894341157) (lf 1925325) (lf 2089175) (lf 55528894341157)) (node (lf 385069) (lf 5839151123) (lf 3277083) (lf 385069))) (node (node (lf 1155085) (lf 103915996881045) (lf 1594330349893869602) (lf 123154966773776)) (node (lf 2147663880) (lf 4228358177) (lf 69826572574799) (lf 1925315)) (node (lf 8412526040113556504708) (lf 15906513101) (lf 68727664902236) (lf 8412526040113556504708)) (node (lf 4094009381) (lf 51682885550102) (lf 3260715) (lf 4094009381)))) (node (node (node (lf 1409359877) (lf 4058562945784431820814) (lf 1567320846489067596) (lf 3244363)) (node (lf 7674566190327676371080) (lf 12416614568) (lf 56631493189671) (lf 15435874339)) (node (lf 855771900466610318) (lf 6912860231) (lf 62129856946225) (lf 138553766936676)) (node (lf 127004935774343) (lf 13893165199) (lf 141304224686305) (lf 127004935774343))) (node (node (lf 1543577607) (lf 7583703057) (lf 15101321431) (lf 3211615)) (node (lf 12147925139) (lf 8389107765) (lf 1958123) (lf 126455112319016)) (node (lf 319523) (lf 5436383241) (lf 8892402629997261095088) (lf 319523)) (node (lf 101716705222823) (lf 101553901350691461298487312) (lf 3326223) (lf 101716705222823))) (node (node (lf 2751537159) (lf 3691405331) (lf 53332622835744) (lf 3309935)) (node (lf 12282159251) (lf 8523341879) (lf 132507057823917) (lf 117659958689846)) (node (lf 88255274378863047984037892) (lf 1794243) (lf 1761463) (lf 88255274378863047984037892)) (node (lf 1417379) (lf 1769668) (lf 3227941) (lf 1417379))) (node (node (lf 13758505101) (lf 101167217803412) (lf 55531981545509) (lf 131951059927056)) (node (lf 155037179789339) (lf 4161241120) (lf 13503521126143398363182) (lf 123159664394326)) (node (lf 30239321546759) (lf 1062963875027648652) (lf 17181941996) (lf 30239321546759)) (node (lf 15906250925) (lf 15101272279) (lf 3211569) (lf 15906250925))))) (node (node (node (node (lf 1161947396767268868) (lf 15906218125) (lf 8255152219) (lf 3277119)) (node (lf 9731956871) (lf 34088551858198) (lf 55531914428452) (lf 12080021539)) (node (lf 14698373275) (lf 1613893) (lf 132507192058031) (lf 138552827412566)) (node (lf 56628540137479) (lf 6375989319) (lf 2089087) (lf 56628540137479))) (node (node (lf 4630814725) (lf 8781505959783715618958) (lf 69825498701911) (lf 3211601)) (node (lf 3422724115) (lf 4228341811) (lf 60480052314150) (lf 16107462768)) (node (lf 1318945) (lf 56630687883271) (lf 508967238280806448) (lf 139653412798566)) (node (lf 8486322024707362447522) (lf 7583965263) (lf 3162371) (lf 8486322024707362447522))) (node (node (lf 4765048839) (lf 97318390276241) (lf 17114587355) (lf 3342687)) (node (lf 1482901) (lf 139100906021045) (lf 68727060930637) (lf 100067638165556)) (node (lf 1351717) (lf 647245) (lf 1007699) (lf 1351717)) (node (lf 128105521225897) (lf 123709085556881) (lf 3162391) (lf 128105521225897))) (node (node (lf 2751602697) (lf 33538661720085) (lf 141302345441441) (lf 3277179)) (node (lf 963870385950048390) (lf 12819325111) (lf 8855504637150434525356) (lf 131953610063926)) (node (lf 125906229469349) (lf 6241787981) (lf 8523833435) (lf 125906229469349)) (node (lf 1925307) (lf 1761367) (lf 3227943) (lf 1925307)))) (node (node (node (lf 1597573) (lf 4228259887) (lf 4501428942933745877018) (lf 3293509)) (node (lf 11745222791) (lf 105015777091735) (lf 129757943210180) (lf 1597475)) (node (lf 12684796045) (lf 1459221259950268420) (lf 140203773452463) (lf 15772418144)) (node (lf 88859811120682653817520134) (lf 7449731087) (lf 69827176546366) (lf 88859811120682653817520134))) (node (node (lf 11074117765) (lf 7583703087) (lf 12913153249393756520526) (lf 3277139)) (node (lf 10134659219) (lf 12819325083) (lf 132506789404841) (lf 17046986878)) (node (lf 6509830161) (lf 127007486173319) (lf 132507192107217) (lf 138554572243056)) (node (lf 26940786663433) (lf 7583965261) (lf 3252619) (lf 26940786663433))) (node (node (lf 11208351879) (lf 797232803100295312) (lf 1843297) (lf 3244397)) (node (lf 5838659603) (lf 16980091061) (lf 68726792429613) (lf 125356405981236)) (node (lf 55528894308389) (lf 1695949) (lf 679987) (lf 55528894308389)) (node (lf 8560081976655523119240) (lf 1008921229322190992) (lf 3326231) (lf 8560081976655523119240))) (node (node (lf 92918464454791) (lf 32988905898004) (lf 1153045214564843680) (lf 100065222246416)) (node (lf 2214764553) (lf 17114325167) (lf 69826572574823) (lf 15033983072)) (node (lf 6641602578041397330052) (lf 7315628109) (lf 68727732019293) (lf 6641602578041397330052)) (node (lf 4094042157) (lf 51682885648454) (lf 3162411) (lf 4094042157)))) (node (node (node (lf 1597587) (lf 7449468967) (lf 1567305453124927564) (lf 3293511)) (node (lf 2951695242168969052168) (lf 101717107974313) (lf 129757741613220) (lf 15033720928)) (node (lf 103364831690892) (lf 1026932878448541828) (lf 9372022478413690945710) (lf 126459138850916)) (node (lf 127005338443943) (lf 16040730831) (lf 141304359002353) (lf 127005338443943))) (node (node (lf 13221798021) (lf 7583703085) (lf 140202833862875) (lf 3277149)) (node (lf 3556941843) (lf 8389107771) (lf 131957033582760) (lf 117659019165736)) (node (lf 15100813457) (lf 5436399685) (lf 132506789224625) (lf 15100813457)) (node (lf 26391030841352) (lf 6510223377) (lf 3326211) (lf 26391030841352))) (node (node (lf 7305658333200028598407) (lf 3959857203) (lf 53332555735073) (lf 3211631)) (node (lf 47832446984211) (lf 4228341815) (lf 13429788191944442740780) (lf 138550545711156)) (node (lf 55528357404677) (lf 1695939) (lf 2089143) (lf 55528357404677)) (node (lf 483373) (lf 6107586579) (lf 3293467) (lf 483373))) (node (node (lf 9731940485) (lf 846777897163456660) (lf 1876069) (lf 125353990062096)) (node (lf 2147647496) (lf 4228259873) (lf 69826572574767) (lf 16107724912)) (node (lf 1368103) (lf 15906480325) (lf 68727664902204) (lf 1368103)) (node (lf 7315234853) (lf 14564384967) (lf 3309867) (lf 7315234853)))) (node (node (node (lf 2483101701) (lf 12819243183) (lf 1826911) (lf 3260747)) (node (lf 7674638256168252850316) (lf 1531963) (lf 61029808136231) (lf 15436374118)) (node (lf 999887088542466190) (lf 6912925767) (lf 62129856716849) (lf 139653278580836)) (node (lf 100617059360903) (lf 16040845519) (lf 141304291885296) (lf 100617059360903))) (node (node (lf 2617319431) (lf 91882494582086001678942224) (lf 140202833862863) (lf 3244383)) (node (lf 1220755) (lf 8389107757) (lf 1941613) (lf 15771959336)) (node (lf 417827) (lf 5369282628) (lf 9445818464107209818288) (lf 417827)) (node (lf 128104984289447) (lf 132506252353743) (lf 3178773) (lf 128104984289447))) (node (node (lf 73735) (lf 92484965266054652776169490) (lf 53332488618016) (lf 3342703)) (node (lf 14429642899) (lf 8523341871) (lf 139104396091597) (lf 123157516910646)) (node (lf 88255274414894044026257412) (lf 1925339) (lf 139653413519542) (lf 88255274414894044026257412)) (node (lf 1925293) (lf 1769620) (lf 3309861) (lf 1925293))) (node (node (lf 11610988677) (lf 103366241058964) (lf 59930162274341) (lf 138548129792016)) (node (lf 1269907) (lf 4161142816) (lf 13503584177088541343790) (lf 125358687682646)) (node (lf 56628540153895) (lf 1695823) (lf 140754468831420) (lf 56628540153895)) (node (lf 12684992677) (lf 15034163414) (lf 3195187) (lf 12684992677))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x164239ac31f07dd 0x151c2c847378ac2 0x12942a682888e73 0x1cf618f83f48e77) (w 0x76417181790509 0x16bc2ec85f302ba 0x1c2d385ad0b52 0x1d0606a80f08e7f)) (q (w 0xa1a3a1c4ef0b1d 0x1d1e2c887458a92 0x1d26220843906c1 0xa1a3a5c54f07e1) (w 0x15842bc474d84aa 0x17a632d85e88e9f 0x186a3a8c4730941 0x136424747538cca))) (q (q (w 0x1d5e2b0858c8eab 0x16323acc25504d9 0x1d761f7875b8a8e 0x7a23afc5610b1d) (w 0x50c0b081670e32 0x1d8e16e85908ec3 0x16023b2c19d00ad 0x19942e847678b32)) (q (w 0x1d623b4c63d0ba3 0xa123b5c01f003a 0x160a10ac219042a 0x13642c24219897e) (w 0x16d62da85cc8edb 0x18822e6c4ef0a51 0x7641a685f70c8a 0x1dc6060827a8edf)))) (q (q (q (w 0xe2e1c5838f0eb9 0xe3e0ec85b90bf1 0x16022fcc54d090d 0x19842e4475d859e) (w 0x173e2dc85ce8b93 0xbfa3b9c0ff0031 0x3fc059477585ba 0xb3c13d4777817e)) (q (w 0x1dee0c982948ef3 0x121a3bcc0c70ef1 0x12fc2c2477d88e6 0x1e062b385908eff) (w 0x164a2fbc5f703b1 0xe6c28b478389de 0x41608284108737 0x1e1623984ef0941))) (q (q (w 0xa123c3c73907e1 0x8f4180478985ba 0xd343a986568f17 0xcfa3c7c4fd0f1b) (w 0x15243b14791860e 0x1e5621387938f12 0x17cc3cbc6610b59 0xb340f44799800e)) (q (w 0x1e5c30e42c7858e 0x9a23cbc34d000e 0x1514241479b84aa 0x1e7e21383ee8f3b) (w 0xa123d0c1030821 0xb440f447a384aa 0xabc17847a58592 0x16da157c125023e))))) (q (q (q (q (w 0x15842ba45b78b72 0x1e9e16e87a28b73 0x1b9a3d4c14f090d 0x117a3d5c6e10982) (w 0x35414547ad876a 0x1ec615e83008f5f 0x15da3d9c0d507e9 0x14742bb47b58992)) (q (w 0x16bc2d680068f6f 0x16be1d185408b5b 0xd023dcc1010241 0xaf42bc47bb80da) (w 0x1efe1c7865e8f7b 0x7a23e0c36d0ae9 0xed41a147c3832e 0x1e640ec47c580da))) (q (q (w 0x1f1e18384948f33 0xaf43e4c54904d5 0x17cc0ec47bd8f7a 0x1f2e2a682848be7) (w 0xd323e6c5450901 0xb140f4461d8c3a 0x151c2bc47cf8596 0x1f4e22387a08fa3)) (q (w 0x9ea3eac02b00e5 0x1a433547d783fe 0x139424847d980da 0x1f762a485908fb7) (w 0x169e2d485a7000d 0xd822d4c0d101e9 0x2d407847df8206 0xb643df47e18196)))) (q (q (q (w 0x16342c8821b09fa 0x1f8e12a82888f7f 0x12523f2c0b507bd 0x13042ba47e7862a) (w 0x1fae05c80f68fd3 0x4523f6c14f0369 0x1ec04f47ef81fe 0x45403b87728fe3)) (q (w 0x27a3b9c3db0232 0xc541f247f38496 0x1fde09886808feb 0x9ac3fcc0b507c5) (w 0x1ff603687ec8ff7 0x1ffe35b84270d89 0x15da400c1030229 0x18f2401c4c90582))) (q (q (w 0x10cc3a9c34d0ea6 0x201e15682d2900b 0x1632404c2390601 0xe743ef480b89ee) (w 0xc143a481250242 0x1d2618383e4873b 0x120a3efc12705f9 0x203e136880d8a9a)) (q (w 0x1282408c06d036d 0x20561f988138a96 0x28240bc3b90685 0x13bc2c648198116) (w 0x207603d81189037 0x128a40fc307092d 0x13ec3b7482188e6 0x152c252482389f2)))))) (q (q (q (q (q (w 0x209e27784a2904b 0x15da414c5450941 0xe8c238482b8982 0x20be2608488905b) (w 0x89a418c3b90689 0xc7c25248338116 0xfca41bc473106b 0x4041584839904a)) (q (w 0x20f618384869077 0xfba41fc1010229 0xfca420c31f104a 0x13bc3ab4843863e) (w 0x16de2db8006908b 0x129a423c3b90a55 0x22c0924849863e 0x21360b6827c9097))) (q (q (w 0x9f22e6c3b90b99 0xb5414a47d78fae 0x1492428c177109f 0x8e433e485389de) (w 0xf2c05148558476 0x2166017811890af 0x5c242dc4730949 0x21760a1802f0402)) (q (w 0x145a0d3c145034d 0x12f42894517897a 0x145625e85148a27 0xcd2199c3050665) (w 0xc0c18b4305860a 0x6960a281a4862f 0x139a0d4c1450351 0x12ec27443358976)))) (q (q (q (w 0x13a625d84ea89cf 0x5ba0b8c14302e1 0x50c0b9416f8286 0x5d60a1817482e7) (w 0x63a1cdc4bd0735 0x4f40c4418f827a 0x64609e81908313 0x6320c5c13d0315)) (q (w 0x4fc12f418d827a 0x56e09d815a84bf 0x57a0aec13b02b9 0x4cc1ce415f8276) (w 0xe2e216838a873b 0x1cfa275c3030ee5 0x16cc003473f8276 0x16ae2d580068b67))) (q (q (w 0x762003c5b1000d 0x17c40ec45b18bde 0x7662fa81d88bdf 0x97a2f8c60104bd) (w 0x18641a6425f8bfe 0x17fe30d834c8beb 0xd32300c61f0699 0x188c1a646198c42)) (q (w 0x186e31683d8869b 0x11d21ecc62f07b1 0x192423a461f8c96 0x15ae333856a88eb) (w 0x178a2e3c6630b8d 0x198c30945e38cc6 0x188633186548c27 0x17d22d8c6630b61))))) (q (q (q (q (w 0x19942ed45f58cc6 0x188e33286328bb7 0x17ba2d5c6650b55 0x199412f45ef8cca) (w 0x17fe33285fe84bf 0x170223ac66508e9 0x19842ee45c18cc2 0x179e33085e68bbb)) (q (w 0x17c2306c6610c19 0x198430d45f18cc2 0x1e32d80068c37 0x18020ecc65b03b1) (w 0x19142e246018cb6 0x175e32285d68b8b 0x185a307c6450c1d 0x191431546178c8a))) (q (q (w 0x18b632286388c57 0x16ca317c6450c85 0x191430c45b38c8a 0x16f630485bc8c33) (w 0x17b22f0c6090bc1 0x1bd400c45ed8c12 0xd5e1ab80188c13 0x62181c3030031)) (q (w 0xd4400c46338d1e 0xd761ae801886a3 0x6231cc6b50031 0x1be400c46438de2) (w 0x192637d80188c8b 0x62325c6f70031 0x1b6c00c46558dda 0x198637980188cb7)))) (q (q (q (w 0x62331c6ef0031 0x19c400c46658d92 0x5e00b83608033 0xd82333c69106c1) (w 0x4c1b0400f801e 0xd8635186668027 0x18ca304c6a30c11 0x50430f46338272)) (q (w 0x11d60a084748c3f 0x190a31cc6850c71 0x1aac32246438d36 0x192635786488c8b) (w 0x1952325c6a70c95 0x1a3432d46558d2a 0x198634f86608cb7 0x1992331c6970cc5))) (q (q (w 0x19a400c46658d12 0x13ae09884ea8033 0x203a333c54d04d9 0x12fc24b4669829e) (w 0x1a3e0a784888ce3 0x1a460a785f904d1 0x1a8e12c82570f31 0x1ad6137826b029a)) (q (w 0xcd4364c2050b01 0x1bb612a826a8db7 0x1bbe11e84c1108d 0x121c0f9836d0edd) (w 0xc7c36846f18906 0xf5419085ac8de7 0x1b4237ac3f107ea 0xbfa37bc6d509de))))))) (q (q (q (q (q (q (w 0x59413e46f9847a 0x1b6e36d857c8df7 0x1dce21f83bf08d1 0xf8a407c14f04d1) (w 0x4b43d6485f860e 0x218e019827890c3 0x219624185450ae9 0x117a433c3b50689)) (q (w 0x1f242bc48698762 0x5ec0c0879890d7 0x16c430182c290db 0x180e06685ac8587) (w 0x1e02437c06d01ed 0xec41a647818846 0x130c1a648718752 0x21d62b3840e90e7))) (q (q (w 0x9fa43bc5890aa1 0x148a42ec11910ba 0x5fc41048798986 0x1c2e580da90f7) (w 0x86610c852a90fb 0x21fe07a8283036d 0xa140a8825b0f31 0x162c22e4881836a)) (q (w 0x221611d83009107 0x221e09e813b0365 0x2ca444c4450f41 0x2ce05e80ff01be) (w 0xd1206fc0070b95 0x194426b45cb88fe 0x974143488b8c32 0xaa2447c0cd111b)))) (q (q (q (w 0x1b443f489181f6 0x11f623e855090ff 0x106a449c54f050d 0x100c44ac5f50c62) (w 0x226603681b8912f 0x31c1ef489b828e 0x227e2a48284913b 0x1922450c17d0511)) (q (w 0x228e396800f0026 0x26a452c4bf0a45 0x1c7a453c08700f6 0x120c34c48a98906) (w 0x148a455c13b0282 0x34430148ad871a 0x22be03680f48c07 0x3dc458c3070ff1))) (q (q (w 0x22ce03683b5068a 0x120245ac4ef0a45 0x158441548b78982 0x22ee1da85289173) (w 0x22f624184730321 0xf8c1bc8031062d 0x1542018c0c70232 0x15942bc48bf84b6)) (q (w 0x22ce09688b29183 0x128a044c0890141 0x163a461c4f302f6 0x3da462c20f0422) (w 0x10c0da48c7816a 0x1352464c05d01ea 0xda4465c5f50c9a 0x7cc46548cd83e6))))) (q (q (q (q (w 0x83444f88c4919f 0x94244489f841e 0x18962fa862491a3 0x12242a681ad0509) (w 0x7cc26a48d38902 0x169c2df80ba91ab 0x20ce175883291af 0x236607a81af0511)) (q (w 0x235a46dc02501ed 0x173c1a648dd861a 0xe3a2e7c8c901b6 0x8ac17e834d05b2) (w 0x51c0f6827f0566 0x2d405288ab0b9e 0xeb407b80f5119a 0x108c1c188b300da))) (q (q (w 0x234c18687968b9f 0x29406888ab05ba 0xeb407b80f5119a 0xe0c45985cf00da) (w 0x11fc3dd45cf8846 0x171c06d88c9008a 0x2940f984d50c9a 0x171e03680f501ee)) (q (w 0x122406d830d01bd 0x3d407b80a51192 0x17c42f940df80da 0x11f43dd4797854e) (w 0xbf43cb887d008a 0x51c0a8827f0566 0x2014204840b01be 0x171c455822b0462)))) (q (q (q (w 0x3dc07a80b5014a 0x22cc130806d075a 0x154206fc5cf0706 0xc3423c85a7027e) (w 0x13fc43d83290f76 0x102c30986210456 0x1354465864d0812 0x3dc052838303e6)) (q (w 0x11e603680f501a2 0x11f605288dd0911 0x22042d982d70bed 0x8c423e81ad02a2) (w 0x34423c88ab0456 0xeb407b80f5014a 0x9842e780df00da 0x4b422f845b1166))) (q (q (w 0x11e627e858e81bf 0x129223ec55d0dd1 0x83414545c78a9a 0x4fc3c445cf841e) (w 0x405d4621827a 0x1a943b7488181b6 0x16842c784ed0a7e 0x15b411482f3056e)) (q (w 0x7bc2b088c50b0e 0x4f409d81b491a7 0x12fc26688d291bb 0x15843a784230aea) (w 0xe0c1d188b3089e 0x7bc2bd48d388be 0x2372470c4cf11bf 0xadc46048dd80da)))))) (q (q (q (q (q (w 0x1eec43d832891c7 0x2ec000830d01b6 0x1b407b80f5014a 0xca43dd487b89fe) (w 0xd943e6857491cb 0x197c43d48e7899a 0xe3c2e285b50c2e 0x238c22f83830bee)) (q (w 0x2384130822b11ba 0x22cc09688d3025a 0x4b422d40df81be 0x129206fc0df10f7) (w 0x83441048d3808a 0x11cc24148e18422 0xe1c1c684a091d3 0x23b603681b491d7))) (q (q (w 0x236a477c8d710dd 0x10c46948db80c6 0x23c6239848091a7 0x1222468c15111a1) (w 0x9fa479c36b06de 0xdbc46748f5859e 0x21f4022834291ef 0x54407a80f7014a)) (q (w 0x23e6228812d0362 0x17fc16c865708f1 0x120c47485450ede 0xa6c13e447991e6) (w 0x23e407b8281016a 0x22ac23c81470362 0x6ac201842911ee 0x8ac09680df1166)))) (q (q (q (w 0xe3c32944798462 0x170c05d48f991aa 0xacc17e82d903b2 0x3dc05a80a504fe) (w 0x4ec0d8815101ea 0x8c41158261028e 0xb643c045c3825a 0x1efa47dc8f911ee)) (q (w 0x23ec24188e90a8a 0x151447c848291f7 0xe142c9858d05b2 0x170c46e836711f6) (w 0x37c459847908ba 0x11e6118822b025a 0x16422e1c36b0689 0x23f616c88fb8ad2))) (q (q (w 0x120247fc4031009 0x11cc469490186de 0x11442f87ba9207 0x54405280b510fa) (w 0x4b40d880f501ee 0x179446a88bc920b 0x2942db85ab0ca6 0x160a45ec1b501ee)) (q (w 0xacc17e4907859e 0x232403688bc9213 0x4b411588af11e6 0x19342f18190917b) (w 0x122424388d508e6 0x22f403188db036a 0x22cc48288c911e6 0x178e115812d01be))))) (q (q (q (q (w 0xacc17e82d70be5 0x34405a85ad04ee 0x54407a80f7019a 0x8c411581470362) (w 0x106c1a588e4917b 0x193432886130c5a 0x6d4244817f11aa 0x334477806311b6)) (q (w 0x22f446488f3115e 0x9842f182810536 0x4b406f88b30356 0x184e25f857c8bc7) (w 0x1ab435288ab0b2e 0x22cc23c85e30d52 0x178e036834288f3 0x17ac459c5b501b5))) (q (q (w 0x22f624384730322 0x10a422e83850b19 0x133c0f7857691ab 0x241616c82fc91cb) (w 0x121c485c0c710bd 0x1542486c13b0282 0x15da23dc56f08f6 0xe941a147cd8f9a)) (q (w 0xd0c1d285f4921f 0x2ec46b85bf008a 0x4b407a80f7014a 0x105413081b102a2) (w 0x235a0d8c90d0826 0xdc18145bf814a 0x236c45e81b49223 0x21ba45ec00300c6)))) (q (q (q (w 0x243413088bd0b7e 0x4b4457812d1192 0x23be06688ee917b 0x1224141857305f9) (w 0x23bc03188db036a 0x8ac46488bd115e 0x6c44868261025a 0xd1206fc0df08f2)) (q (w 0x1e7447241b1876e 0x3043214479899e 0xb3c0988030917b 0x236e02e85a89193) (w 0x5fc472c0230369 0x1564031871701ee 0x236c34c80cd0b66 0x97403185b291df))) (q (q (w 0x17dc47788d901ea 0x1c7246cc8db0d32 0xb5c17e82b71192 0x4b42ae86e111b2) (w 0x8e433b82310456 0x23661d6834c9193 0x3c00b80130c85 0x2436269857491df)) (q (w 0x232246fc1f311bd 0x18c0dc40df81be 0x2d443748c982a2 0x3dc02185be9227) (w 0x221e44381b701ea 0x221a48ac0c90c89 0x37c13088c900da 0x245e1d2845c910f)))))))) (q (q (q (q (q (q (q (w 0x244248cc0c707c5 0x10a42c849118286 0x24762b4858e9237 0xb3448fc4e10afd) (w 0x221e09688869243 0x248e04683c3013d 0xf0c282832b0741 0x1602195c449011a)) (q (w 0x157437049258b2e 0xbfc2aa871f05ba 0x37e44380df025a 0x221e30c865109a5) (w 0x3da493c65f09f9 0x113c1ff806d0fca 0xadc48240df81be 0x8ac11885f6920b))) (q (q (w 0x23d606388f49253 0x2482495c2df05fd 0x4c32a492d8b2e 0x24be3818017001e) (w 0x37a498c0c710b9 0x181c17240df825a 0x24ce47e876e8c0f 0xd3249ac30d0681)) (q (w 0x5fc0da49378612 0x24ee16a87389273 0x247a49ec077013d 0xd0248fc1e9058e) (w 0x3c18b493f860e 0x10a421186189283 0x10a4211861c9287 0x10ce2018432928b)))) (q (q (q (w 0x228e39680171145 0x11721d9c3b308bd 0x91404f4947876e 0x252e2b185749293) (w 0x1d1a4a6c2bf0601 0x218c13d474785ba 0x51c0bf81b290c7 0x1dfe159877e929f)) (q (w 0x20124a8c07d0231 0x137c2be49538826 0x914045809e92ab 0x31c3e7827a92af) (w 0x256e043809a92b3 0x11720d8c0690361 0x1b824aec33f070e 0x56a4afc6bb052e))) (q (q (w 0x15542d049618bc2 0xe944ae4963889e 0x259602f80f492bb 0xa224b3c5cf05fd) (w 0x9fa4b4c13d027e 0x238417f496b818e 0xc24266848092db 0xcfc02f832892df)) (q (w 0x23ac22e4971868a 0xb6c0c1828492e7 0x25de0c3828892eb 0x17dc2f985b30c06) (w 0xe141c084a092f3 0x13fa4b9c97312f7 0x8d4180497d8cae 0x25fe0fb815a846b))))) (q (q (q (q (w 0x251a4c0c2bd0aed 0xb7417e49478256 0x261606582949307 0x15f24c3c4c10a49) (w 0x8f442349898b3a 0x262e26c857c908f 0x124a4c6c4c10f99 0xaf44c6498f897e)) (q (w 0x67e0cf8294931b 0x12824c8c3b508b9 0xcfa4c9c4f1063a 0x13942c14995863e) (w 0x266627a858c932f 0x1bd406780d30b6d 0xe424cdc61d069a 0x13d418d838b8716))) (q (q (w 0x267618383dc8723 0xf7a4cfc31f0685 0x1a441849a187fa 0x205e03488169063) (w 0x116a426c0c31099 0xc024d1c4130842 0xfca46fc2bf11be 0xd41ef49a581aa)) (q (w 0x4b4078403587ba 0x1ede3db858e934f 0x4924d4c50b0b29 0x11aa4d5c595044a) (w 0xf2c23749ad826a 0x4924d8c59d135f 0xa9445f40938126 0x142421f8594917f)))) (q (q (q (w 0x24e22080929367 0x16524dac4430b29 0x1d8a4dbc5090896 0x136424849b98ac2) (w 0x26f6099846c9377 0x26fe26c84df062d 0x26e24e0c06901e9 0x5dc14549c3884e)) (q (w 0x2460488124938b 0x11ba4e3c4ef0ebd 0x19c07b49c98886 0x272e10384e680cf) (w 0xbea4e6c4350821 0x10dc20849cf85ba 0x274e03e811693a3 0x11aa3dac2bf0f69))) (q (q (w 0xb7414349d58266 0x14a24ecc25513af 0x139a4edc23d0772 0x8ec29449dd840a) (w 0x278615e826893bf 0x278e1e4807d0145 0x1db2484c9090b05 0x85c27f49e58b3a)) (q (w 0x27a62cc857c93cf 0x17aa4f5c5e70321 0xa5c13d49ed8c56 0xa5c0b3827c93df) (w 0x27ce15e82fc93e3 0x20ea4fac74b0511 0x7a43e789f785d2 0x1d924fcc24b048a)))))) (q (q (q (q (q (w 0x44a3b2c331010e 0x2943cc49fb80fa 0xa144ba828905ae 0x141c121853a93fb) (w 0xc124ffc5850f4a 0x280e2548a018ab2 0x28161b784030699 0x281e17082e30edd)) (q (w 0x622504c03702dd 0x282e25084a5042e 0x28361a180ed08b9 0x135a507c7a50b05) (w 0xa1a26bc14f057a 0x284e06a8a118e96 0x15f410282ab03d1 0x16dc50242ab8b02))) (q (q (w 0x15e413585770046 0x1a8c1354a1584d2 0x285e16085788d47 0x177406c88a102b9) (w 0x28662fb85f30b66 0xb0413481f70af5 0x4ec09f89e09437 0x4f441a4a1d8d0e)) (q (w 0x209c34e48358282 0x1a0c25684b10d4a 0x4f60a0813d11ba 0x1a4a37dc0c90df5) (w 0x12bc34e88350aba 0x22ac26086830d4a 0x4f609e869911ba 0x4f609e85570d59)))) (q (q (q (w 0x1de2341c8dd0d05 0x4f435486a5852e 0xa40e8413d8d06 0x384319482782ca) (w 0x2bc14988271157 0x1f3a057c297027a 0x9e4149c6a10272 0x87c0e64827852e)) (q (w 0x4f44138193052a 0xa5209ec0af052e 0x23760c9882785d6 0xac40cc80b10c65) (w 0x23740f482e7052a 0x4f4019827502c2 0xa5c3508139015e 0xa5406e88aa815f))) (q (q (w 0x594149819305d6 0x2bc14b827b04fa 0x4e63ad83f0815f 0x25a2057c0af0d05) (w 0xacc2c1413d81aa 0xc04149c4bf04eb 0x8f41dd812f0a56 0xeee03787648563)) (q (w 0xf62319c36d067d 0x107c2ca46838c02 0x107c40d46a189da 0x1584213858c8eb7) (w 0x2bc09e868a8ecb 0x25a62aa86929157 0x1a2c31086ad1156 0xe4c50140af815e))))) (q (q (q (q (w 0x2bc50e46218952 0xdec10383348d5b 0x287615985809157 0x9a250fc0b50e91) (w 0x90440c4a218566 0xe561ca84709447 0x21ea20dc3670835 0x156c34e4a25884e)) (q (w 0x4f609e868b106a 0x23541c085470f3d 0x1a761b3852a8d17 0x160241ac12d0601) (w 0x1a1c09d813f1442 0xf142a14a21815e 0x2884354454389be 0x13642c14a218d5a))) (q (q (w 0x28841fe85a0944f 0x1a62514c13d0d26 0xf8c1838487144e 0x9a415981411452) (w 0x4ec09f826d016a 0x1aa20a0c0af0d0e 0x28840a085970d5a 0x168c09e89688283)) (q (w 0x4f434983fd0282 0x4fc13687e51442 0x2be05786870276 0x1dca09dc37b1395) (w 0x38c1dd413d8b36 0x50609b89fa827f 0x135a1ddc5211199 0x7b423c44d783ea)))) (q (q (q (w 0xe46216839088f3 0x239a343c4af13fd 0xe9c1c8469386ce 0x1a6623987a88723) (w 0x462354c37b0669 0x234c3cc46ad9156 0x9a410782a1014a 0x1e8c14481b304da)) (q (w 0x1dce057817f04aa 0x1dcc0d981ef04d1 0x9b23b9c17f04aa 0x6d412a8773003a) (w 0x1dce0a7847302fe 0x6d23ccc15904d9 0x26ba3d4c18100ba 0x5fc14448ab8b36))) (q (q (w 0x16be27685ae919b 0x239e1ea80cf07e5 0xa844bc4969863e 0x2bc14482870306) (w 0xa841518284935f 0x83c3e584a29397 0xc7c25047cb8422 0xcfa4ffc47313f7)) (q (w 0x3540794a2190be 0x23be38c88ee944f 0xfc2514c03f0311 0x18f42184a2b819e) (w 0x1e441f24a2d8bfe 0xc242618480945f 0x9741444a318a96 0x7b40af4a3381ae))))))) (q (q (q (q (q (q (w 0x28de06a89f4946b 0x15a51cc31707c5 0x896112850d0666 0x20aa286c50f0951) (w 0xd123cec4c10f3a 0x5c00c4a3b804a 0x28f633d8013001e 0x11ba1cac39508d9)) (q (w 0x85c2944a3f878a 0x151c4cc4a41841a 0x290e1fe83dc9333 0x148c29481f31115) (w 0xf6620483d8948b 0x8d2523c2bf0af1 0x13143b742358252 0x2bc243848306da))) (q (q (w 0x159c215858c9493 0x293609a811e9497 0x1dba527c7450b1d 0x2946057842b085a) (w 0x294e1e383c1001d 0x295622e836708b5 0x208a3dfc0af0f7d 0x2bc35a4823815e)) (q (w 0x21b6057886c8d6b 0x169a378c0af0de1 0x2bc00345a7815e 0x16ae05785aa800f) (w 0x16b22dbc0af0b6d 0x2bc2d945ad815e 0x17de05785f68b67 0x17ca1c7c0af071d)))) (q (q (q (w 0x2bc2d845f3815e 0x17be05785ee8b63 0x1bd20ecc0af03b1 0x2bc43e46f5815e) (w 0x24ce057893290fb 0x1e5a3b7c0af0edd 0x2bc4944797815e 0xb0e05782c29253)) (q (w 0x16fa46bc0af11ad 0x2bc47c45bf815e 0x180e057860291f3 0x266a4bcc0af12f1) (w 0x2bc4fe499b815e 0x281e0578a0693fb 0x2852351c0af0d45 0x2bc50c4a15815e))) (q (q (w 0x28661d2876e815f 0x295e2d985eb0319 0x296620d86010c6d 0x62252dc5b30bed) (w 0x234c52ec5b30bd6 0xc8c2524a5f814a 0x13f42d6865894c3 0x1cd43cf83890642)) (q (w 0x5742d985de94c7 0x17cc2f3818894cb 0x29a6216859294cf 0x5c00780130cc5) (w 0x16dc1a64a6b8e1e 0x29be0bf883694db 0x1dba538c14f04d9 0x15ec2b28563099a))))) (q (q (q (q (w 0x81408c4a738af2 0x5143e14a75840e 0x17d431884168f87 0x9ac0118a6494ef) (w 0xe0c2914a6584d2 0xfba53cc4f50b1a 0x1a8a53dc42d0636 0x9bc069801f03da)) (q (w 0x181a53ec0f101ee 0x554134460783b2 0x2a0614b827894ff 0x2a0e21284210c39) (w 0x1bea542c21109f9 0x3241f146fb852e 0x95406a82868193 0x2a2625d857e950f))) (q (q (w 0xc12545c4270e6d 0x53c0dc4a8d809a 0x2a460368a26951f 0xa12416c82d067d) (w 0x5fc0db4a9382fe 0x2a4e12a8a92952b 0x1cb254bca890e55 0x22ec2778a998aaa)) (q (w 0xd140a3881e9537 0x24ba40fc4bb0372 0x5fc18f86e50aba 0xd6c1aa81b70682) (w 0x12f44da4a9d86be 0x12ec25b8490953f 0x2a8e264876e9543 0x53c552c2790da5)))) (q (q (q (w 0x1b940bf81b3028e 0x5fc51b4aa78aae 0x2aae18c84a89553 0x5dc2ac87950e05) (w 0x207a556c4bd0952 0x160c395481f80da 0x1cac4c38728955f 0xa242a789a49563)) (q (w 0x123a55ac0d51567 0x77c504c4911412 0x2a42a84ab78976 0x2aee06b83f09573) (w 0xbfc20f812708d5 0x156c37282dd1372 0x1cb42ce872b0452 0x12ec1e585390b36))) (q (q (w 0x77c1278251097a 0x49c1574abd83c6 0x14c02782ff083e 0x1b940d282dd1372) (w 0x1cac11484a90ab6 0x14e42cd872d0b3a 0x94425e84bb0796 0x2afe0f181df049e)) (q (w 0x14602a8051055d 0x78c2ad8559060a 0x2af4230846706b6 0xf2c29c859b157e) (w 0x93c12884bb097a 0x49202ac1e303be 0x1134029804f0262 0x156c2ac82f1034a)))))) (q (q (q (q (q (w 0x79c25e84a90aa6 0x93c02a835f06b6 0x142029c1e303be 0x1d1a0d2c1e30262) (w 0x280a157c42701aa 0x1e542268177034a 0xd7c1ad84bd07ce 0x77c12780550e1e)) (q (w 0x78c372872d00a6 0x1562ac870280a7 0x14e2a9855b00a6 0x69615982bd152d) (w 0x273c1afc5530e59 0x11362ad86e50452 0x49c237812d0e1d 0xb7439b82ff083e))) (q (q (w 0x2a2439585530e5a 0x156c372844d0566 0x94402985350a6e 0x14e11481e303be) (w 0x15f2226c27505f5 0x1d8424844618976 0x12ec0f381e30e32 0x14de3ee828488cf)) (q (w 0xb543cac12d05fd 0x273c1598278952f 0x6f40dd85530e5a 0x26920dec0530452) (w 0x2af606a88939126 0xbfc09380511405 0x12a42a9872d05ba 0xd6c0f184bd037a)))) (q (q (q (w 0x2aba028c2810452 0xbec15981bd857a 0xd7a501c2290976 0x280c369435f85ba) (w 0x6f2028c35f00a2 0x1b4a501c2b30976 0xacc0e18279037a 0x12ec02881c705f6)) (q (w 0x1461af80530452 0x1440dec55b0dc9 0x156c06a86e480a3 0x14418c841f07ea) (w 0x17ba198c3310e06 0x63452485e503ea 0x13d427b85450ace 0x23f42c987630086))) (q (q (w 0xb7429b8747139e 0x107c0d584990452 0x1ca4256871900a2 0x1cb2029c053095e) (w 0xcc450047938f26 0x14c396433186b6 0x1b9425e84a90aa6 0x154c3c940538ab6)) (q (w 0x156c372805302ee 0x1461988051083e 0xbec39b82b3155d 0x14e20f82290976) (w 0x299c198c2bb14fd 0x14c38c82130f27 0x124425288d311fa 0xa5414b81c10da6))))) (q (q (q (q (w 0xfd42a7854b0196 0x107c0d584bb07de 0x144390831f0502 0x157c18f83ef1276) (w 0x161c02887210e06 0xb74029455f883e 0x14e2af855d0dca 0x7e44bd89750edd)) (q (w 0x15242a2856706d2 0x1d0c4298529123a 0x144390822909de 0x4a433d455f85ba) (w 0xbfc2af8729049a 0x157e11482dd139e 0x24ee3a1854513f5 0x9343948a0189de))) (q (q (w 0x292602887210cf6 0x2924114812905fd 0x157c372855d0e06 0x13bc18f881494ff) (w 0x1a8a557c0510e42 0x1824137801b03ee 0xa5c04380ff0da6 0x3a414a81250242)) (q (w 0x214c55780cb01a6 0x4a433d824d0e52 0x1443908229024e 0x8a418082d505be) (w 0x9ec3f08294957f 0xbd450186d3052e 0x29fc16a8abf0566 0x157c372855d0e06)))) (q (q (q (w 0x70413f405380a6 0x35407880b504f6 0x26920e0c2b305ea 0x15242a38289093e) (w 0x1cac260882b0a4a 0x9342ca87290b32 0x4a4387867b0886 0x8a425e80d5025a)) (q (w 0x1c823f0c0510e42 0x20f41f14a7f9086 0xc0416a87e0907b 0x1b9411484670382) (w 0x1cb42aa87030aae 0x93455841c180a6 0xa2c33d849f0b06 0xacc55e80d50252))) (q (q (w 0x119c0e082ff05f6 0x14439082290976 0x155c37285550e06 0x29ca0e0c0530e5a) (w 0x102c2b5843108a6 0xfcc1f88551064a 0xa240c385ad07aa 0x18f40ec85f308e6)) (q (w 0xa0c4fe41d98bde 0x5540ac81d901b2 0xc04134826b05ae 0x9544ba822905f6) (w 0x76650180510e42 0x12440a38a0304d1 0x1b4c12a81d90e32 0x155c38186e50382))))))))) (q (q (q (q (q (q (q (q (w 0x12ec029872d0aaa 0xc744bd833e80a7 0x76616d876e8383 0x210a2b5c3ed0515) (w 0xc7c55e47e18196 0x29ce011815a93fb 0x2ac60fa81f90905 0x21b255fc2dd1531)) (q (w 0x2512560c25704b2 0x11cc4bd4ac38b5a 0x124c3148719077a 0x9c18383650b5a) (w 0x6e41a08181028e 0x1b44b485e3036e 0x1c8418f82290976 0x1574372462980a2))) (q (q (w 0x8a40368a95158b 0x1c0a563c0510e42 0x94428c8ac70c52 0x78c0ef824f012a) (w 0x1e22314c0530d7e 0x1dba2e3c17f0b8e 0x8c43e4ac7857e 0x3d407b8181014a)) (q (w 0x1b454a81b70372 0x18a411483e7025a 0x14439080530d7e 0x2b2e0a681b89593) (w 0x3dc0dc80231335 0x13e4096806d14aa 0x1cd42a383d30b1a 0x18a45648703084e)))) (q (q (q (w 0x1afc02887210452 0x155c396462980a6 0x2042314c6291593 0x8a431486e502fe) (w 0x14c02887210d7e 0xc9c06c883880a7 0x1c0c55486e48c53 0x16542aa8557083e)) (q (w 0x1c841148a97097a 0xc7c3d9483980a2 0x155c20f87030dca 0x1c8425e85950aaa) (w 0x10843814a9780a2 0xadc3b784591536 0x1cac0fc84c70ae6 0x13c4544852b09e6))) (q (q (w 0x93439483b51176 0xbfc159812f0cf6 0x8a454b82d505f6 0x20e435f80510e42) (w 0x169413a83009073 0x4b422782290976 0x20e602988390a6a 0x9f254bc5dd0be5)) (q (w 0x3bc1a04a9b818e 0x1b94183831f0dda 0x15542ab84970e06 0xc0402887210976) (w 0x2a6c554c6d3057a 0x1cac0e181c70966 0x77c29a859904a2 0x14c028822903c6))))) (q (q (q (q (w 0x1b92259c8390e1e 0xf6c4164acd8aae 0xc7c25d8497060e 0x155438180510e42) (w 0x20b413e8aa8905b 0x118439581370452 0x70c0e384b104a6 0x12cc02981e303be)) (q (w 0x2b32416c8390e1e 0x1c84114806d152a 0xb544da4aa980a2 0x2aa435f49b5897a) (w 0x14425a482d905a 0xacc15e8aa49553 0x70c4da822905f6 0x12cc0298aa9038e))) (q (q (w 0x70e41688390e1e 0x12ec17d82b30afd 0x1c3c25989b50452 0x70e0e1872b1072) (w 0x12ce0e1855f0e59 0xacc369814704f1 0x8a44e78a930366 0x5fc0e1872d05ba)) (q (w 0x14439084b30d7e 0x12cc0e3829a8967 0x12ce56280530502 0x292413c889b0d7d) (w 0xbfc17d81290566 0x1cb4114829505aa 0x20b625987030386 0x2134394824d0969)))) (q (q (q (w 0xc04094867b155e 0x37430488630566 0x14c028822901c2 0x12cc38181c30e5a) (w 0x1cd2416c82d0196 0x1b454e4839883e 0x8a406383e3060e 0x71c35f80510e42)) (q (w 0x1c62416c053105a 0x53c05a83e3062a 0x18242a7826904d6 0xa5407080dd0fc2) (w 0x19ec12686bf053a 0xbec18082d50252 0x1c843698229034a 0x14d4259870300a2))) (q (q (w 0x26120d2c82d00a6 0x2924557853585aa 0x94c1288095038e 0x78c0ef81a50e52) (w 0x1c0c0e1872d00a6 0x27f439040538966 0xb7402884b30e06 0x70c39680530dca)) (q (w 0x171c2b5853680a7 0x69a0d2c17f05ba 0x6ec24841c38aba 0x155c0d381bb837e) (w 0x12ec0f188370e32 0x144390805302ee 0x14c25d81ba837f 0x15540df87028377)))))) (q (q (q (q (q (w 0x51c1468aa4837f 0x13c09282b31406 0x69c09a82fb0366 0x1c3c35f824f0352) (w 0x6ec065841f0b16 0x152c42183ef0f3e 0x20dc25284a70e32 0x8a40f181df063e)) (q (w 0x6fc396805302ee 0x1b92027c0510e42 0x78c0e1855d0abe 0x1440df872d00a6) (w 0x197a027c04f0e06 0x16742c24051871e 0x69e18f870280a7 0x1dba0d4c14704d1))) (q (q (w 0x99c18041bb89e6 0x13040a788e8837f 0x71e2b085768387 0xed418f8a0d07e9) (w 0x9462138990849f 0x17aa129c2dd138d 0x12ce505828d8b66 0x1dba29bc0c7145d)) (q (w 0xd0a2afc4c50986 0x19ec0348555034e 0xff41fd41a78746 0x32c06a8703087a) (w 0x1f8616a8a868ad7 0x2e4416c0b712f1 0x26161fd8702909b 0x1eca506c2b304d5)))) (q (q (q (w 0x104c22c47b3884e 0x2ae2517c9450c3a 0x180c2d680f304ba 0x26ba524c345061a) (w 0x15424d7c0b70582 0x2dc12c80f30156 0x2a761a2830d0b5a 0x25e4552c0b90f31)) (q (w 0x121c4bf84809553 0x177452480650672 0x1584191831d145e 0x21b24bfc47312de) (w 0x6c05b82b90582 0x5bc0da826d04d2 0x1b4c35f81df028e 0x292605b8a6c945f))) (q (q (w 0xa12536c25704d1 0x13e42c64aaf84b6 0x1f9453e4ab98852 0x83c2aa870307fe) (w 0x2b3e15e830105fa 0x258e2b689630e05 0x14de18f83ff0a6d 0x2b3c369896307ce)) (q (w 0x4b4227856d0b42 0x2b4e01285be95a3 0x12f429e83a315a1 0x2b46394804f0976) (w 0x2b3e096844f159d 0x2b562db8611061d 0x13fc32b89a30bfd 0x258c41b89ff042e))))) (q (q (q (q (w 0x1c64239896f12e6 0x161c09687290962 0x258e2b6844f0b42 0x155438180d51599) (w 0x258c35f806d01ea 0x113c2d0812d15a2 0x154c39049638ada 0x15b422785a112c6)) (q (w 0xc6418f898492c7 0x35402a49858686 0x2614390855b0dca 0x1a409480f50196) (w 0x118c23283cb0cf6 0x12ec25e853d0746 0x240c54e4463809e 0x17f411f806901ea))) (q (q (w 0xc0446285f30bde 0x15dc2678473120a 0x11aa4c2c561057a 0x1a8a54ec43d07fa) (w 0x13ec032805f01de 0x1c0c18f89ff0686 0x133c4c28127153a 0x2b4615e85610aee)) (q (w 0x1fac56bc9030b65 0xef412c806901ea 0x17dc202862b0aa2 0x241418088c50ede) (w 0xaf42bb84cf08e6 0x101439a4ad98ac2 0x2a7453b87030806 0x2b444bd8ad9024e)))) (q (q (q (w 0x25bc38782bd0e9e 0x15ac5624ad188e6 0x15ae07a83430632 0x13ec23cc47914b5) (w 0xb743af82ff111e 0x17c5628ad9920a 0x282a2b5c56b00ca 0x17c2d58ad90bca)) (q (w 0xc7c4b4834300ca 0x11cc0d5856b0e06 0x1c0c18f8a208ad7 0x15ac09380c7153a) (w 0x6c56c4adb8da6 0x15741f086e5062e 0x3d4481835507fa 0x2b7607b80b50e32))) (q (q (w 0x2b641de89ed1415 0x194034805f0676 0x27b6239897b12de 0xd0427d830d14bd) (w 0xc7c41b89ff01aa 0x3d407b8add0e06 0x1c64239870f13da 0xf4c21583ee93db)) (q (w 0x2a743818ad9863e 0x4a41de86270bfe 0x2b6c4bd89ed024e 0x1c64239896f15a2) (w 0x14cc25784b10e42 0x166c39681ab08c6 0x296a231c7290e1e 0x11c16f8023014a))))))) (q (q (q (q (q (q (w 0x241407a80f7057e 0xc0440882ff0372 0x178c33d82390252 0x14ce03683a30796) (w 0x23144f6c5b10c99 0xc041b781f309a6 0x24142b0874f0aee 0x1d7c24f834095a3)) (q (w 0x6e443682f3004a 0x1b4c13f8147036a 0x2b4415982bd057e 0x3d407b80a5016a) (w 0x11dc35f806d120a 0x2b6e12c887c95a3 0x6c12b823110d9 0x5bc51781b50372))) (q (q (w 0xd041838497028e 0x2a74381831f12d2 0x1b425d81df04c2 0x29dc3a741df8d7e) (w 0x2b7642f8340945f 0x2a743818adf863e 0x49c0ef86d3018e 0x1b424c84b515a2)) (q (w 0x1cb435f85330a7a 0x12f4394804f0e1e 0x16cc49441df8976 0x1fb43f583010086) (w 0x3dc07a80a5057a 0xc3446b4ad180da 0x1b42f18345008a 0x15643904ae1814a)))) (q (q (q (w 0x52c11881b895c7 0x1efc1f6870295cb 0xf82573c38115c6 0x34c46b43e187fa) (w 0xc1c18683e10e06 0x2b445708ae70f76 0x3d407b80a5016a 0x1c645728561120a)) (q (w 0x14cc29e87210956 0x12ec25e8729009e 0x294438143e180da 0xbdc4628a9d0e6e) (w 0x9a40dc88f304ae 0x158415e814f0e9e 0x2b46093806d15ca 0x1b4c036890b0689))) (q (q (w 0x12ac38c83e115a2 0x12f4027853d0e42 0x1c3c39485330976 0x2b4631283bc9217) (w 0x1efc1de842b0c49 0xe141c1858c8c4b 0x1a4c54e87030c4a 0xf8409381291216)) (q (w 0x1c84255871915ca 0x1b4299853d03be 0x1cb42b084630d7e 0x12f44b1870f0b36) (w 0x77e394804f0976 0x216a1f0c0dd0eed 0x19ea231c181064e 0x4b4094870f0796))))) (q (q (q (q (w 0x8e44da82fe8c4b 0xf2c299867b0e5a 0x12ec25e853f0c4a 0xe1c30e4533809e) (w 0x117c22e8413082a 0x942d685330e1e 0x3d407b8045014a 0xe8c2f1806d068a)) (q (w 0x12ec25e853f0c4a 0x15ac3964533809e 0x18941d183cb034e 0x12c438c84af0e42) (w 0x14ec29f85330d7e 0x1ca425d84bd009e 0xc1c4bf833e834f 0x1c0c2ae89190dca))) (q (q (w 0x11744c284270da6 0x1b4c29b87028ad7 0x15ac3968acf0aaa 0x1c8438c81a70e1e) (w 0x14cc35f84af0962 0x14ec29f83a30c4a 0x13c25d84bd03be 0xb6448441a78e52)) (q (w 0xdac22f41df8976 0x22ca299c3ad068a 0xd0449482dd0646 0xacc183830105fa) (w 0x2b7c0ef858307c6 0x2d42cb872d0976 0x1b407a80f7014a 0x1674387812d0d7e)))) (q (q (q (w 0x77e39481a70e56 0x1b4c2d680430fd9 0x251446580df11a2 0x1b42118429084e) (w 0x24aa29bc719014a 0x159c30c89331252 0x23f422e83a50f7e 0x12ac38c8ae50a6e)) (q (w 0x165c39681df0e42 0x1b429980f701ea 0x1674387812d0d7e 0x77e39481a70e56) (w 0x117402280251585 0x14f41d185e3068a 0x3dc052853303be 0x1c3c096806d01ea))) (q (q (w 0x12f42cb859d0e5a 0x1cac394804f0976 0x1cac23086bf034e 0x8c24341df834e) (w 0x240c05285ad061a 0x14de23980f501ee 0x1b4a2b5c6031589 0x15ac07880b7120e)) (q (w 0x14dc032805f0b5a 0x109c38184bb128a 0xc24480845e8a6f 0x1574381456b875a) (w 0x1d8c39a86e50c4b 0x225422d8407080a 0x25cc2b5853708b6 0x14de096872b08e6)))))) (q (q (q (q (q (w 0xbf438182dd1589 0x1b4c22e8a03084e 0x12c429e84670746 0x13c25d84bd0e32) (w 0x17c2d585fc9167 0xd0c480c23f00ca 0x223c18c889f03de 0x2ab404a82ff05fa)) (q (w 0x1b941d183cf05ba 0x1c84257855b0a7a 0xd5425e88b30a6e 0x6ac02784bb06b6) (w 0x1c3c09685970e5a 0x15f4394872b0b3a 0x12ec0d3872b03be 0x77e16c891c834f))) (q (q (w 0xd561c0899907dd 0xd6e25d8907156d 0x6f21e7c4bb120d 0x160c25b82b3139e) (w 0x1b4c0a7871906b6 0x12ec03681b9079e 0x69c35f823b0a32 0x6f64dc81bc86b7)) (q (w 0xbec15b8a5100a9 0x14a426384f70b16 0x15843da823b0a56 0xe8c2374055834e) (w 0x6f420f80550a6f 0x107c29b4055824e 0x6f6277881b0a52 0x8ec09380550e42)))) (q (q (q (w 0x1562b081a70d7e 0x3c2394c55b0e41 0x6f439448b3814e 0xbfc16e86e50266) (w 0x1cac2cf856100aa 0x161c28c823b06b6 0x1560d386bf0e1e 0x6f641081ad11d1)) (q (w 0x1c621adc17f11d9 0x69c260851b103e 0x23b61b38a76903f 0x1b4a483c06d0689) (w 0x84c0db490b879e 0x17cc0be85ac92c7 0x26161b7845e92ff 0x161c28c85a308c1))) (q (q (w 0x154395844f034e 0x163428e881e9333 0x22ea501c561034e 0x2b1240fc1a7103e) (w 0x14743b7875f05c2 0x109c381881f045a 0x131c50184230852 0x2b1a40fc1a70992)) (q (w 0x29e439b880b0542 0x15d42bb84150826 0x202e2b081a7103e 0x1144501c23b0a55) (w 0x158440f85751016 0x1afc0d380551332 0x202e11d82fa80ab 0x2a241598a9f05aa))))) (q (q (q (q (w 0x1cb435f81a70b32 0x1554381481f80aa 0x31c44d827e9333 0x1c844a78aa09513) (w 0x1afc2ab85530dca 0x130438c8519129f 0x207c39580550e5a 0x69c35f823b034e)) (q (w 0x1b4c54486be953f 0x2a2617d82b3057a 0x16b42a487b50be5 0x18c02e8a330512) (w 0xb5c54a80d502fe 0x154c38186e50e42 0x1cb410d85550aae 0x2a7c35f852500aa))) (q (q (w 0x69c387881f0e56 0x158c2018574953f 0x207c544872a9543 0x69c11d8a9f0e1e) (w 0x2a9c38c481f8d7e 0x155c390894f0536 0x4b418085530566 0x1afc02a872d0a32)) (q (w 0x21c202ac1a7103e 0x207e22d845d0826 0x253e06780d30b6d 0x15da544c3ff07bd) (w 0x1dba54fc5650572 0x8ec02a4aa7882a 0x1ca202ac1a70d7e 0x69c29486bf89de)))) (q (q (q (w 0x159c40d8728955b 0x54c1374ab7834e 0xebc3b7899b0172 0xf3c3698aad06aa) (w 0xb6416f81a705ea 0x2b0e16e86e5156e 0x1dba567c2bb1215 0x2ab41aa8acf075e)) (q (w 0x69c55b8ac30602 0xb7437282d905be 0x26d62cc89b486ab 0xd5638783550e5a) (w 0x284c2c986bf0dc9 0x27a439646bf834e 0x1c3c25d83550d7e 0x2afc56243558e56))) (q (q (w 0x113625d844c8d7f 0x1132556c4f70be5 0x1cac1aa87030d7e 0x34c53384a286ab) (w 0x13bc40d81390a8a 0x69c16c844d8e52 0x2ade14080550356 0x26d439682dd0dca)) (q (w 0x69c47e844c936b 0x15450986e50356 0x1cb42cc8460889b 0x8dc11789b5089a) (w 0x2b8a226c72b034e 0x1afc0d3859309de 0x1dba35fc5550e5a 0x1afc38149b583de)))))))) (q (q (q (q (q (q (q (w 0xd563878355089a 0xb7c37287b5156d 0x2b240d389b90ac2 0x131c3b7444d86aa) (w 0x1c8424f83250a4a 0x151c1e9835f0f6a 0x27d416d83f507e2 0x113437280d505ae)) (q (w 0x16b235fc355034e 0x17cc02383d5003a 0xfd41f880f501e2 0x1b9406a82d713ea) (w 0x8dc11782f7089a 0x1cb2226c1a70d7e 0x113439b8a13159a 0x1896312844d86aa))) (q (q (w 0x113435fcabf0e05 0xbea312c6250dca 0x284e15f89f5846e 0x1c0c1aa87371531) (w 0x26421aac625089a 0x69c1aa844d825a 0x14a40f9852286ab 0x2ade09689f28c4b)) (q (w 0xfcc561c3210b59 0x153c12c80e90172 0x1dbc0fb826904de 0xf3c1b486d30c3a) (w 0x69c17b85290a4a 0x2b1625d85830566 0x16b44b2c0d312c9 0xacc53e80b9016e)))) (q (q (q (w 0x17cc48584bb0b06 0xb645628301046e 0x10b40d3858b05be 0xd542ab872d0856) (w 0x29f625d85830566 0x22462b482571121 0x1756300876f0baa 0x18061d783210685)) (q (w 0x16b42e988910be5 0x3bc05b85d50c02 0x10ac21681a70172 0x12ec2c182b306aa) (w 0xcfa2eac3cf0da6 0x1d0c39446018612 0x1b4c2ea826b0a92 0xbec11b822f079e))) (q (q (w 0x160c1598a7d05fa 0x69c25d85570e5a 0x2a1c48543cf8e56 0x11842cc872d05ba) (w 0x1c3c39583cf0dca 0x1824037895a879f 0x4a433d810f017e 0x43e02a804f024e)) (q (w 0x43c2ae89830dc9 0x160c01a83df0566 0x1c0c2aa872d07fa 0x1c3c39584bb079e) (w 0xf3e2138ac8821f 0x354020803f1565 0x12ec55f890888c3 0x2a2225dc6e5025a))))) (q (q (q (q (w 0x182607885d5816a 0x1c0c1e786e501aa 0x19ee096844f06aa 0x43c33d855d0975) (w 0x51c3ce410f8e56 0x27c413e82b30e32 0x43c02a829713de 0x17bc2f244bb834e)) (q (w 0x1ca60c6825b0cf7 0xa2c14384f7008e 0x1ed455e89c70ebe 0x1540d5856105ba) (w 0x14a2395c1a7021e 0xe1c1c68abd05ee 0x1a742bd48918706 0x242626382f505ee))) (q (q (w 0x9fa25dc0c70975 0x15e426082b30ec2 0x78c2b184031542 0x43c1aa805503ce) (w 0xbe434e41e3834e 0x24243a285770aea 0x31c0f18a2d098e 0x3541aa872b1122)) (q (w 0x69c08784bb0dca 0x119c2568a7e83c7 0x102455084c10e32 0x69c087835500aa) (w 0xe1c1c6881483cf 0x119e1af8a2d0e42 0x16aa34ec88f11ad 0xd1c218863d12d2)))) (q (q (q (w 0x1a741af84670e42 0x3d400e846103ce 0x1b9406a872b01e2 0x1b4c0f183550976) (w 0x131c53b41e38e06 0x10b4215874f0aee 0xd542ab872d0ac2 0x43c15e81a70e06)) (q (w 0x158c50a41e783c6 0x2dc3908467030e 0x1bb4144835f1212 0x354543872b1122) (w 0xaf40f386e504aa 0x69c087870306aa 0xd9c291434783c6 0x72a1afc4c70aea))) (q (q (w 0x16414c82bd0352 0x35414480f502ee 0xd1c0f386e504aa 0x13c38181e304c2) (w 0xcfa027c10f00aa 0x1dbc1838383070e 0x167c1fe846c80ab 0x15b41aa841f0a32)) (q (w 0x43c2c3804f0e1e 0x19ec0c641a9834e 0x1c3c09981a88397 0x78e1af876e8353) (w 0x13e02781a91531 0x6a61aa84270d7d 0x1ed44308905154d 0x43c2b081a7025a)))))) (q (q (q (q (q (w 0x13c1aa84290846 0x1b940d4858f09ee 0x158421387030aba 0x69c087804f06aa) (w 0xb542d285948353 0x15b420f8519097a 0x1cb40d3810f089e 0x79e1aa804f0352)) (q (w 0x127c0c187b503c5 0xa2c12d85530e42 0x79c55e8745050e 0x10841e786e501aa) (w 0x43c0278355084a 0x26640d4872d034e 0x17da027c1a90e5a 0x250c087c2df05b2))) (q (q (w 0x13bc4148742834f 0x5dc42787428353 0x79e2b4874283c7 0x9a21a3c0c50fe9) (w 0x1ce439a435583da 0x119e39a87be879f 0x128a25dc56707a6 0x104c3b744bd8a8a)) (q (w 0x1afe2098a188d3b 0x1b4e20a83ad08bd 0x14a21d9c4150765 0x3642d646e58436) (w 0x18a60c386288e07 0x1c3e109821b0945 0xbec3d181ad04d1 0x7e429541ad84aa)))) (q (q (q (w 0x17406980f28e33 0xe341c185288e43 0x1cb609486f88e57 0xfca3b0c0270371) (w 0x1fd64a785b7064e 0x20a61a6842b11f9 0x1d5a427c4070aa1 0x4d434048918712)) (q (w 0x242e22188aa9213 0x4cc42ec2cf10b9 0x285626785769333 0x64250cc55b0e4d) (w 0x29f60da81b9041a 0x1741f980470369 0x15942bb4a7f81a6 0x2a9e16e858e9533))) (q (q (w 0x28d60da8a35036d 0x16da559c49f0515 0x1c9a55fc34d0642 0x2b262ad8ac58aae) (w 0x1b1c566c5570db1 0x2b7e09680f6959f 0x9ba570c12d08bd 0x2852571c2bb02aa)) (q (w 0x57c0d94a15857e 0x2b9e15b8a9882bf 0x1d824f5c9eb0be5 0x7447247618042) (w 0x7401181b891cb 0x1b7c2cc875c95d3 0x242e09b890a95d7 0x148a576c5e514f9))))) (q (q (q (q (w 0x9ba577c3810712 0x2bce0a48af18576 0x23ea57ac1f30371 0x52439f48fb85c2) (w 0x15a39fc14f04aa 0xa842c84af7810e 0x85c2934af98ad2 0x1c7a293c22d036e)) (q (w 0x17ca57dc6e10aae 0x29b257ec233045a 0x155c3734a6d8572 0x1c42580c98b15ff) (w 0xd0a581c5990b2e 0x162c2534b05807a 0xd02583c17f1526 0x129a030c32100c2))) (q (q (w 0x16743734b0982fe 0x12ac2474b0b8dbe 0x223606b888c961b 0x2c3e36c85530da1) (w 0x7a2588c4e502dd 0x13c3d241e9809e 0x1f3e02787ce8f4b 0xb1a1cec04f0739)) (q (w 0x13c00742c7809e 0x4e0278012801f 0x247a00bc04f002d 0x13c4a0491f809e) (w 0x256602789589283 0x1a1a155c04f0555 0x13c4fc4687809e 0x283e0278a0e93f3)))) (q (q (q (w 0x1f0a529c04f14a5 0xd9c19f404f809e 0x2c4e2a9869e8f87 0xc841f94b158d5e) (w 0x3c3324b1781b2 0x2c6e07082949633 0x154258ec2db0bed 0x281c5164b1f814e)) (q (w 0xdec53a8334940f 0x2c8608c89250b06 0x2c8e00780170cb5 0x1b9a575caeb0dd5) (w 0x2c82592c66f1362 0x4c3304b21859e 0x2c62593c00f002e 0x18e258cc0170026))) (q (q (w 0x26a2594c00f002e 0x2cae16389a985de 0x282a596c2ef03d1 0x1dc01c4b2f91a6) (w 0x2cc615e857a8073 0x1252599c54904d1 0x11fc5324b35895a 0x29940f682fa966f)) (q (w 0xaec2fb4b3984d2 0x3743214b3b856a 0x2cfe5998578967b 0x11ba4d5c2ef1355) (w 0x1f419a4b418266 0x2d0e08c858300f6 0x2d1600a800d0cb5 0x3fc0f4807f0cb5))))))) (q (q (q (q (q (q (w 0x2d1408c81150202 0x2d16276859480ff 0x2cae2cb8b2b1249 0x2cd25a3c2b705f9) (w 0x51c3be4b3582ce 0x2d2e045809a9693 0x16645a6c7a50b01 0x16e02d80f4969f)) (q (w 0x1fe34687a500fd 0x1ec5a8c10103d1 0x2d4e3d28119022a 0x1aca5aac5d902b9) (w 0x59c5404b578aae 0xbac17381e896b3 0x2d6e2398a0a85cf 0x23c02b4b5d8bca))) (q (q (w 0x7fc2c24057832a 0x2d862ab868c96bf 0x2d8e2cc859b0e5d 0x2c0e3888b031315) (w 0x166422189ab169d 0x2ca60098b289357 0xbfa591c0131645 0x7a25b2c2db045e)) (q (w 0x63241fc7a5107e 0x28cc4468b678426 0x2dae0cc8b1a96d3 0x198a5b6c01b0b6d) (w 0xc025b7c0dd01c2 0x2dce0fa8b7183da 0xd025bac4f70b1d 0x2dde19083f3007a)))) (q (q (q (w 0x2a06540816105cd 0x2de60ce84ad03a1 0xd12540c2c71501 0x67403f4b7b86ce) (w 0x14bc254407f832e 0x2dfe0fb826896fb 0x43c2c7851d05f5 0x158415e85771006)) (q (w 0x2e0e087875e9703 0x2e162c78a8505f5 0x16745c3c3bf08dd 0xb9c3dc81e89713) (w 0x2e2e46282fa8f73 0x1a7a5c6c4f70a49 0x7d40ae4b8f8ab6 0x1f6a5c8c26d04d6))) (q (q (w 0x27dc0f44b9382c6 0x16741e5847093ef 0x2e5e2208b88972b 0x1b6c2be837508dd) (w 0x229a5ccc5990886 0x16744c548a780de 0x136425884909737 0x2e7e2d68a82973b)) (q (w 0x2e860cb82410399 0x295a5d1c8c51719 0x2e962c7806509ee 0x2e9e331803b0b65) (w 0x48a453c247114d 0x60c2514ba98216 0x131c5514bab89e6 0x2eb600481749547))))) (q (q (q (q (w 0x14925d7ca4114ad 0x295a5d8c52b070a 0x4a44e04bb38416 0x2e2e16f8b8a976b) (w 0x3ca5c6c22f1719 0x1e125dbc0d300be 0xc1c4c74bb9863e 0x2eee2d6863e931f)) (q (w 0xb5c0ec4bbd8862 0x374070864483b3 0x2f0609d8118977f 0x1e2a4f6c9ed09a5) (w 0x40c089478b8252 0x2f162f38a829787 0x5725e3c18714b5 0x16cc0874a97952e))) (q (q (w 0x2f2e11b83009793 0x46258ec2d71639 0xbe42954bcd8566 0x34c1938814979f) (w 0x111c2258b2297a3 0x50c5ce86a697a7 0x1cfe0a6873e97ab 0x19a583cb0707dd)) (q (w 0x179c57e40678256 0x2c8a5ebca7d0372 0x1dfc3344bd98872 0x7fc0b7477f84de) (w 0x123c588849497b7 0x140c28288a29623 0x2f7617481e88a07 0x7a25efc2451031)))) (q (q (q (w 0xb64411483b9076 0x2cb25f0c5910b1a 0xb9c0924b2d85d2 0x2f96255849097c7) (w 0x2cea5f3c3ab08b9 0xb9c41d4be98b66 0x15f241dc58309ca 0xda44454beb89c6)) (q (w 0x2fbe02e80f497db 0x1dba5f8c447164d 0x2fb44ef4bf384ae 0x13945af87da97db) (w 0x2d7e2c585288fb7 0x6ea5fac22f1675 0x52413441bb89e2 0x2fe60a485f697ef))) (q (q (w 0x150a5fdc3fd0069 0x4cc54e45438b3a 0x23e60f988f897fb 0x26aa4fbc7cf13ed) (w 0x141c11249ab8266 0x1f2e0c187ca844b 0x1fa5b4c00516d1 0x4c4453407f8336)) (q (w 0x8861108224914f 0x247a112c7a51075 0x1a6c17782e985d2 0x247e16e8a869077) (w 0x4a45ffc06901ed 0x300e4d48b4c9803 0x1492602c3910edd 0x212c3dc4c0783f2)))))) (q (q (q (q (q (w 0x14428047b985ce 0x212e0a6826c8a03 0x1502604c3c108dd 0x9ea10fc2ab043e) (w 0xbd43e44c0b858e 0x2f940ff8a088f93 0x2f5426c86869413 0x1922343c59d0a32)) (q (w 0xb1c2c04bd581c2 0x303e2a986ae981b 0x30460eb82b514c9 0x1dfa609cae50f7d) (w 0x964136477f829e 0x9bc0ac86a2982b 0x34c1f84c1795c6 0x136450489e49833))) (q (q (w 0x2fc1ef4a098956 0x307628385409837 0x1aca364c6c90af9 0x30864378c1f8ab6) (w 0xcec4cd83d30f3d 0x3082611c065074a 0xad44944c21825a 0x2f5c12b826c984b)) (q (w 0x309e115892a97af 0x30a62ce85970e29 0x2fd617e8bf505fd 0x53453e4c2b821e) (w 0x1dc0628118985b 0x30c603686b2985f 0x1ad459d814d0b65 0x2d34373820b17ae)))) (q (q (q (w 0x12643bf86e11412 0x1acc3638af30d1a 0x29041b484d69867 0x43c0c882fb171a) (w 0x16ac2d986530bca 0x1bac0db814d129e 0x2c2c2cc823b17ae 0x30c407980cf1866)) (q (w 0x1b1c36f872115e6 0x1264610855b0d66 0x2c2e04681248323 0x7b42954bd78882) (w 0x8bc60b4c2183ee 0x30ce1d785229863 0x314356c6ad0b05 0x8dc0874c358266))) (q (q (w 0x30e60968250986f 0x20ca61dc1690fcd 0xdb45284c3d8482 0x1f745ba84870906) (w 0x30fe2a4854d04c6 0x2e345348a4b10e5 0x253c2d685f309ee 0x2b8c15a8c3f0f32)) (q (w 0xbea439c0d3019e 0x21ce06988731862 0x9bc1368257187d 0x9341e58c1c9863) (w 0xcfa60ec59d169a 0x100c212894f126e 0x2cec60b493787da 0x8bc27b821c987f))))) (q (q (q (q (w 0x16ec0c78083187e 0x20e2d985ad0bd6 0xcec17c82930a55 0xf5412c83f304d6) (w 0x3cc00f805f0106 0x20e4398c3101e2 0xb7c0c7c2f5182d 0x300424c80828527)) (q (w 0xc02041c39115c6 0x21d22ddc2fd186e 0x130c619487587a6 0x17e2618ca4b069a) (w 0x17e60ac8799061a 0x16dc35184f71861 0x9ac137825902aa 0xf4c518861c8f33))) (q (q (w 0xc5a618c3f10dea 0xa4c0414c3386e6 0x3c4079808380be 0x2e6437586e10356) (w 0x12b4600866f026a 0x21ca61bc4af0dce 0x30dc06780d31792 0x1b9c09a8b990dd6)) (q (w 0x1b8457185f9095e 0x30de600866f095a 0xed407889371321 0x30dc36f812d10c2) (w 0x1b842fc84af0dce 0x6ac0414937895a 0x1bac37086e701e6 0x19bc60e81271732)))) (q (q (q (w 0x24dc34680f10252 0x9645ba8be88107 0x9bc13682f50a92 0xc0c05f883e986f) (w 0x51c24a8ba116f2 0x30ec2a986eb186e 0x19402f80831726 0x1643378c1d0dce)) (q (w 0x3c407981270252 0x2c8a041c9370d1a 0x2e5c12684390a86 0x43c43986e7164a) (w 0x17e433785b3026a 0x2b8c06980cf1802 0x2c9601084868a87 0x21d22a1c5430dc1))) (q (q (w 0x1864528841d01f2 0x2cec1d785d70c5a 0x160c25f8b8d0a56 0xacc15d82b505f2) (w 0x2fc32d48758ada 0x74441f806f16f3 0x21d413781471742 0x74637386eb0d1a)) (q (w 0x7440ce8b7900fd 0x16ec0ea8b3a833b 0x16ee2d981d19856 0x4d40ce80f700ca) (w 0x113c60083910cde 0x30ec5c980d3019e 0x20c2a986eb0a86 0x150c34386e7126e)))))))))) (q (q (q (w 0x24dc04185530dd6 0x295461140838d8e 0x4b407b842708ba 0x150e2a986ea833b) (w 0xa6404186df033a 0x2bda041c1910ab6 0x95c135419180de 0x22345d28a26833b)) (q (w 0x1d1455e83210516 0x2aac55e493781aa 0x271406a8a4f09da 0x2aae25789c581aa) (w 0x247c16e89370daa 0x1bb249bc1ab0932 0x95414380f105ea 0x154c36c4b7981aa))) (w 0x20c49b8b79174b 0x126f 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(7,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(24,125356943515808),(26,1769605),(28,7231862348606625349765),(39,1040433780048076967),(40,201764276387884),(41,1139543212715417788),(42,59543101902760243466977324),(43,7305698876042572267655),(45,17593662578695),(48,47833319546887),(51,53329065574417),(63,76473081247587506098176054),(65,9335092931772841115668),(68,62870636662092568298848391),(72,8191286718314249896071),(73,8301967182757513920662),(87,16617114660564635238629881849370001412),(89,14429888659),(100,13154820229),(111,1026920227353051177),(130,14899962003),(135,222109872152620),(156,572017632124526614),(157,138554573168781),(158,1148550411231887567),(159,1040449722765156487),(160,1013422626436186257),(173,10773132750418941878276),(174,10773348923201055662084),(175,722987208006830026910370938884),(183,810742502202318980),(184,1026915284316102788),(185,1026919682362613892),(186,1026919682631049348),(196,10846928735012546469894),(197,10847144912193109426215),(198,10847144907794660253702),(199,30527701473738745297666054),(200,7305671852795540676743),(206,32989308690452),(207,7010591510958125006983),(210,572013783363805225),(211,4685909896117984157740),(212,572019281995808830),(214,279256165937225769),(216,6510116881),(221,34156250045217882449068076),(222,4058770141607484596265),(223,238717171012993045),(224,56631426146372),(225,4612194981816908029993),(227,69827377856572),(229,30829748429675369062522886),(232,1819524076029780000),(236,3320765255824324354092),(239,8523726907),(241,455617248347862556790955499559),(243,572019281995743291),(244,102266259734690),(266,30239925592079),(268,1139514067401703472),(271,633901773564607953840278855842),(272,72846599139315178533879943),(274,1139536612088463522),(282,4026900497),(295,508963389252026455),(296,572019281593294880),(297,572025879736934455),(303,14499402080404399087634),(314,16980475965),(326,162179173105668),(329,38387121298823281423581190),(341,1153060605646979234),(343,69825498636343),(344,139095805009937),(353,4575067281746565644332),(355,1139514621721690274),(371,105015642783906),(372,633902378470253107180977111202),(385,887298196832829572),(386,117661570228358),(395,125358017388676),(405,1085494518219399313),(408,55528894382125),(409,126458200178887),(410,1080994217999302828),(419,15369699461),(422,224306412503116),(424,923326993851793540),(426,270245118056210477),(427,932334193106534532),(429,56628540153892),(430,986377388634980484),(431,563017031214809165),(432,119860593524899),(453,38387453479846891496267846),(455,224854020571180),(456,69826572378191),(458,1153045214162182304),(461,1144045712428294318),(462,1013422079700615318),(473,563003284902903825),(477,4575283472122811891761),(487,572013783833829438),(492,1801492083522560018),(496,1499283),(525,1567320846287716433),(537,12913288357382778961998),(550,7584096350),(560,47832446869511),(561,463926292795170823),(563,314473646348478894724377853996),(570,216060880781411),(572,309515537338333352333466976260),(573,37782953708079925550268453),(574,138552894521398),(601,255045269358156281734655688708),(605,38387527266825385827483692),(606,67627347927078),(619,110016271317446433922424869),(627,1135039063399170220),(628,1135037413527748780),(629,8006774240481503223942),(640,38085258954455229361668140),(641,8892407130847169839230),(646,9408884439712303276198),(649,1144046262788341966),(650,1080995317645164718),(651,1144045712428351662),(659,4169450593401734242312),(665,53331481591816),(666,828762947890700311),(667,1153045214564450385),(673,127005807853622),(687,34156176249234388490338350),(693,454917444944371744),(723,213856219611140),(724,30238717313031),(725,216055242866692),(726,218254266122244),(727,9445818460804647608401),(728,213858904293420),(729,222652312633348),(730,3318039),(731,224851335888900),(732,69827377856604),(733,38387563975633508300275716),(734,3350799),(735,234199826416320516),(736,3252501),(737,51132660031496),(738,3318037),(739,572013782222954537),(740,3252503),(741,490947890089598984),(742,572019281995628561),(743,30239858483222),(744,3219739),(746,15034138645),(747,3318043),(749,3219749),(750,3252517),(752,3350821),(753,5369282601),(755,3252519),(756,3285287),(758,3350823),(759,216057927548972),(760,14646976032994075500562),(761,217707194990636),(762,213861052039244),(763,222105241501740),(764,55528894136325),(767,216060075294796),(768,55530706542662),(769,218256749289476),(771,4648863265240792809516),(772,123159663869974),(774,3252549),(775,3318085),(777,17181941869),(779,3318087),(780,222657145061452),(781,1787978535861379090),(782,217709342736460),(783,224307217989731),(784,8781695141206916644998),(785,3219805),(786,62129789599789),(788,56630687752199),(789,3318097),(790,3318109),(791,3318111),(793,59928753053766),(796,756685010740740136),(801,1026900988382969956),(802,1134987379439861884),(804,1143994578694602878),(805,1080944183911415920),(810,963850593599782998),(813,819735405523927094),(816,1035908187637710950),(817,1008886589873487968),(818,810728206269186100),(819,54429382639636),(820,486444288650321940),(824,125907236061293),(829,162181857787948),(833,3320801288470640820242),(835,9335137995816192188585),(837,4685909891720273322016),(839,486444289657053225),(840,454900949786730537),(841,68726255394893),(844,463926291520200745),(846,309514329703916443748513726508),(848,1153061705090981983),(849,18135842856281024290144260),(850,139100503318697),(852,1080994217999040653),(854,9335133490564545380500),(858,18135842856281025699545094),(863,309514329703929954547395837996),(868,17181941933),(873,68725986926624),(877,1153060608935755980),(882,508950742586228783),(886,32989040254996),(887,68727060865041),(888,250093509938992619872183500836),(889,1035926876180766772),(890,1787980734951243780),(891,8855473082259450224692),(892,62126567981073),(893,100617462030469),(897,14647106637931078631428),(903,56631426015279),(908,508950742452011053),(912,47831507435527),(916,252556392626012362523747344390),(917,62128782958640),(918,7583809553),(922,56631157776466),(923,69827377741886),(924,69825297276990),(925,463909248217432086),(926,56631157776406),(927,314454301432251563378183651334),(928,47832447057940),(929,572024230469492798),(930,67624126308374),(931,69825297047574),(932,14496727109),(933,51682885394454),(934,34088551882774),(935,69827377725500),(936,60480052568134),(937,192970331111500),(938,1139543212447015108),(939,69827377872990),(940,30240126828564),(941,1004372544080191591),(942,17181941941),(943,69827377872958),(944,37936372719621),(945,69827176415287),(946,572025879535558743),(947,140204712927420),(948,2875675),(949,30240126607365),(950,1153060609002873020),(951,3320765255823988736044),(952,103366442524819),(953,463926290647785513),(954,69822679744544),(955,1228947),(956,16980050101),(957,7010591510958125162646),(958,56631627382820),(959,9445872431973909471252),(960,69825498669118),(961,572019281996005438),(962,572019281996062790),(963,572008835561537558),(964,69822679760934),(965,7583793169),(966,201766424133708),(967,33854018585810625662386222),(968,13221101638),(969,2048666987335829961805140569939974),(970,6510067760),(971,19042574141505591390339090),(972,21103786595460937071291597450251386884),(973,32989040255012),(974,563012082606768164),(975,572010484829143110),(976,1818843),(977,34088551882790),(978,139100905914530),(979,69822679785510),(980,56627600588807),(981,8855464076159572877366),(982,62128917282848),(983,47832917008422),(984,68723033899040),(985,572010484829044791),(986,68727664943149),(987,38388007008284184792236081),(988,67102135271651103980306577),(989,4698177577),(990,68725651185684),(991,38387896282777701094899756),(992,563017029805252677),(993,51132458647620),(994,62128917102633),(995,127558718095429),(996,553977392339886100),(997,56628540219439),(998,563009333827764284),(999,103915996954786),(1000,68725651431484),(1001,2089179),(1002,92370050818182),(1003,101167217877140),(1004,11275468809),(1005,1153060608398893229),(1006,69825297104947),(1007,10805035068),(1008,105009199374389),(1009,30240126844950),(1010,1769493),(1011,127558718095493),(1012,563017031214735452),(1013,29139205685253),(1014,454892702174330888),(1015,103364831641747),(1016,7674638263316085088398),(1017,72845455256526777146785932),(1018,15089900570890291265540),(1019,139648782286864),(1020,1605653),(1021,107756166488114),(1022,55528894308390),(1023,9371909852130196578344),(1024,120409141018772),(1025,563017031214342189),(1026,4649007398023202455628),(1027,1135011022027194523),(1028,32988100558865),(1029,62126568210473),(1030,59380406312996),(1031,454896551270432809),(1032,3221561382),(1033,60480052420678),(1034,495452589698629654),(1035,7583875089),(1036,7674638264415596716168),(1037,572024230469492830),(1038,846771848440086673),(1039,15053106176229332729888),(1040,60480052568102),(1041,38387490413869084560539692),(1042,56630419439654),(1043,828762948495523990),(1044,15053115169133661093947),(1045,563017031214735420),(1046,2089231806845364757556692634476548),(1047,563012082606833700),(1048,7583858705),(1049,8781474434586324025489),(1050,6510051376),(1051,56631627538470),(1052,122602459422802),(1053,633902378470253127522613370980),(1054,81370639253540),(1055,9334836222201068519572),(1056,56631157776422),(1057,56630687973398),(1058,572025879736934494),(1059,7584186385),(1060,60480052453414),(1061,238718270792957957),(1062,255033179546553315131432206357),(1063,441403896880578610),(1064,828762946816958503),(1065,572019282331623472),(1066,131951059410985),(1067,72846082459336082153635976),(1068,846767450393575557),(1069,56631627399206),(1070,9335079421529151504532),(1071,1212485),(1072,7584096348),(1073,103366442524805),(1074,563009333827960868),(1075,62128917086216),(1076,508960090381459488),(1077,563000534983155732),(1078,31131979875570177766735876),(1079,2751725588),(1080,1837530776884428881),(1081,314470925859524853243891081236),(1082,42039411512521094550978215944732811282),(1083,4685972948162437439538),(1084,508967237811044429),(1085,6510329948),(1086,3173083187703512612868),(1087,283757016315666464),(1088,688378080897308045903734677522),(1089,4685972947612547407904),(1090,62126433837088),(1091,33853944789827131569438764),(1092,1794263),(1093,37480722248671019093557292),(1094,47832917008403),(1095,4161200147),(1096,572025878461669447),(1097,391851654649405462),(1098,558497487125069900),(1099,558498586838024268),(1100,3221561380),(1101,11073355817),(1102,1769653),(1103,69822679752751),(1104,247725470047715335),(1105,1144034165945630846),(1106,130299712094288),(1107,95119098388615),(1108,9371972879435973804068),(1109,9408924968812025217169),(1110,508966137896763471),(1111,2751725590),(1112,565269),(1113,28039694172179),(1114,572019282331623504),(1115,563012082607079492),(1116,572025879736918076),(1117,62129789739056),(1118,8412530531066719535204),(1119,441397847553171511),(1120,68725651243067),(1121,508963389318750249),(1122,69827176046639),(1123,9999482888),(1124,55528558764037),(1125,37480832969667857997201452),(1126,463901001544704022),(1127,37480832969667857997201457),(1128,486444287844851717),(1129,56631425687559),(1130,572024229395554336),(1131,234198726703366148),(1132,1837521980321570894),(1133,30239321489415),(1134,828762948495548566),(1135,68725651120160),(1136,56631627227183),(1137,8389361723),(1138,22542538678277),(1139,5839044627),(1140,59380540940324),(1141,56631426277455),(1142,432396697558720590),(1143,1026940575633997924),(1144,59380540940356),(1145,55531578957860),(1146,16980025508),(1147,37480832969669508069965873),(1148,37480832969660160073408558),(1149,69825297080375),(1150,8523595835),(1151,4649007399672469897292),(1152,277313379838514095941117673481),(1153,56631627014151),(1154,69827377455136),(1155,5369266217),(1156,1144038011215790096),(1157,140203907621009),(1158,901258132033129809413424119852),(1159,53331616120840),(1160,108312969494662),(1161,9999556640),(1162,9297974246605583335548),(1163,53332622827552),(1164,1605813),(1165,572024229395554366),(1166,69826370846779),(1167,69824827285557),(1168,1153060609002479789),(1169,8892262985418631422092),(1170,140204713058492),(1171,15053047628335000698926),(1172,222105241526313),(1173,69822209974304),(1174,1148557009375109293),(1175,981902380337037398),(1176,1026924081281564832),(1177,38386863166017186210103340),(1178,55530034888709),(1179,9335092931778344312852),(1180,463901000940683272),(1181,4685981961960171429950),(1182,7674638256168252850309),(1183,13221019656),(1184,1026940575633998021),(1185,1824027674583752780),(1186,1783495277937418316),(1187,6510329873),(1188,72845455265533976401526924),(1189,68726725247067),(1190,68722698330144),(1191,224855966539780),(1192,923341288442593425),(1193,311998672410875029833604776012),(1194,140754468872397),(1195,8892267488468502978700),(1196,101167217885346),(1197,6493974569610130817159),(1198,53331616104480),(1199,8412548563055132721192),(1200,15089670863666976956420),(1201,283753167957860360),(1202,5838733319),(1203,279253416621113366),(1204,6912925715),(1205,12617949348),(1206,463926291117498400),(1207,68726255534157),(1208,12027736550504988786756),(1209,463924644199129120),(1210,56628540227631),(1211,463901001544548359),(1212,255033179546539802133392408580),(1213,56631426162767),(1214,14462814868921438027822),(1215,143617668984422448746939432964),(1216,68727664902197),(1217,69823015346208),(1218,490945691066671136),(1219,563012083211083824),(1220,139104396083425),(1221,140754468872421),(1222,563012082606833717),(1223,1044961018638082117),(1224,62128917299232),(1225,62129319985231),(1226,56630687957060),(1227,139103590383789),(1228,9335079445719279796372),(1229,3468393257657849970692),(1230,1769541),(1231,56630687957000),(1232,15101255828),(1233,563003285842878496),(1234,47834259308599),(1235,6509740052),(1236,1153061708514443439),(1237,1148557008301211798),(1238,1013431976446263441),(1239,2535556234542699721019508113186820),(1240,9335137992517187010705),(1241,9445881516150522241214),(1242,27203708975711765798461486),(1243,1153061708514320574),(1244,69827377741879),(1245,1139543212447015076),(1246,140752589668568),(1247,1139543212782297220),(1248,2147663889),(1249,572025878663061559),(1250,8560329651539981877303),(1251,572025879736934462),(1252,1153061707440586912),(1253,33539064520742),(1254,123709756727450),(1255,69823015346224),(1256,140202833830042),(1257,923341288442642577),(1258,123709958062288),(1259,69822679760918),(1260,69822679785494),(1261,7584202769),(1262,1135039063399170237),(1263,62129789599785),(1264,68723033915428),(1265,8892253978219376681096),(1266,1139543212245655740),(1267,13503584177088541343783),(1268,140204713017569),(1269,30829748465705265861550086),(1270,33853944789819433645621292),(1271,846777347407683732),(1272,1031424932129874068),(1273,68723637919776),(1274,62126568210477),(1275,1148517422460141730),(1276,9408924944619749523601),(1277,60480052543575),(1278,56630687809591),(1279,60480052568151),(1280,572019281995948094),(1281,62129655382057),(1282,1837528577726980174),(1283,237713202851774116047855476780),(1284,76473450461726246408978600),(1285,88859848212345678522023942),(1286,103907406004244),(1287,139104060031138),(1288,423386197889835030),(1289,68727060545581),(1290,68727664844845),(1291,563017029805056045),(1292,139650258681958),(1293,563000534513369133),(1294,17181941821),(1295,14496079893),(1296,9932767302),(1297,7674633757517434462344),(1298,69825498677335),(1299,47832446959624),(1300,10846928735012546469897),(1301,51682885648403),(1302,4649011904371877331020),(1303,38388006891177951170756668),(1304,62129185644621),(1305,47832447107091),(1306,88255274414892394825711620),(1307,51682885427238),(1308,125358016987268),(1309,43981874462725),(1310,981897982155816976),(1311,9445818456959444689056),(1312,62127776063527),(1313,15101255876),(1314,307043285955912527111399260236),(1315,68727664771117),(1316,27203708975707365268570116),(1317,69826371084375),(1318,8302034716959037333646),(1319,572017629976780822),(1320,38386900045993434027507756),(1321,1013429776952729733),(1322,53332622811168),(1323,30829305680793252013326340),(1324,4575211414528773963852),(1325,2140029502323630850052),(1326,16322195845417701916852228),(1327,2089330841746017833618149363326980),(1328,56631425810439),(1329,21103766337813157110295239067227537412),(1330,247606143699950350403966746630),(1331,17531416839961858464342022),(1332,572017631654699070),(1333,1008926177124515936),(1334,68723436593188),(1335,463926292795285545),(1336,454892702778335252),(1337,10773132750418941878293),(1338,130303739035796),(1339,432396697558696012),(1340,572024230469533775),(1341,69824827506767),(1342,88859811120683203371794438),(1343,391858250309730311),(1344,76471605571119701638324386),(1345,1783478785128718412),(1346,13503521126143398363185),(1347,47832917008437),(1348,15034138772),(1349,572025878663061566),(1350,117661570228361),(1351,454892702644117512),(1352,47832447131668),(1353,463904850171043881),(1354,463901001410486280),(1355,30225285519868054475153412),(1356,68726724984891),(1357,12349513892),(1358,123709488234656),(1359,68726724976693),(1360,68726725271643),(1361,37783101318059662709833774),(1362,55528894382085),(1363,69827176546359),(1364,2089338270595511465460598718169106),(1365,72846303788721623441850423),(1366,14610393325660497461292),(1367,34088820334630),(1368,55531914371117),(1369,4095641094161963606038),(1370,47833453879334),(1371,68725986803765),(1372,572024229798355023),(1373,423386199232012307),(1374,47833453936695),(1375,27204041026120539034501124),(1376,31131795439656287464644612),(1377,1787976885586771972),(1378,126456119148646),(1379,37782252628212985899728942),(1380,12281954406),(1381,238717171281231877),(1382,100617394569268),(1383,98964502659124),(1384,33853465129440271045066768),(1385,310776963134562310),(1386,3689691126247949647876),(1387,14942326625993236824068),(1388,69825901322327),(1389,25993897608793307228454916),(1390,9932685320),(1391,6509723656),(1392,6510313552),(1393,55528894341140),(1394,55528357437448),(1395,8389492795),(1396,26391030702085),(1397,9334872255943473365046),(1398,118478493701241618152095750),(1399,62129655373895),(1400,29140078329876),(1401,29140078370836),(1402,490917101146767368),(1403,7305658333200229924999),(1404,69825297096763),(1405,125352782102582),(1406,1783487578738401321),(1407,140203839586358),(1408,9445881522747859664950),(1409,9408979014206710743136),(1410,43985162919943),(1411,314467903028444469007130992681),(1412,495452588557656105),(1413,8191286718314249896081),(1414,1085497268072390852),(1415,98964503052340),(1416,76473118411307575420452996),(1417,17114095718),(1418,10939777126),(1419,47834259185671),(1420,981897982156111924),(1421,855785096552431751),(1422,222105577119788),(1423,549493036112060435),(1424,9408979013654069641364),(1425,981897982156128310),(1426,454917440850173957),(1427,1035947774888738918),(1428,981897982156013608),(1429,9408979020803646857378),(1430,140200551743650),(1431,88859848212345678522023959),(1432,68726725247029),(1433,67623992074276),(1434,1040457421158785193),(1435,18112131077400955559801738128393388038),(1436,247606748421128088847904817158),(1437,222105442885678),(1438,8412539539365485903972),(1439,563000534983155748),(1440,140752589668560),(1441,76473413554704755757056145),(1442,1153061707239112815),(1443,68723637968928),(1444,90716622331972),(1445,6494042131851214160008),(1446,140754468323490),(1447,1148557008301310114),(1448,95669055668379),(1449,9334836216703376064657),(1450,14315123785353289572356),(1451,140199007273000),(1452,1031427681043259561),(1453,88859848225856477404135430),(1454,118478530806414892184436742),(1455,4685981953712290521136),(1456,17114095670),(1457,1157565307067269232),(1458,62126098341920),(1459,10847144917140509089798),(1460,10847144930335655264275),(1461,855785096552456327),(1462,224859053506566),(1463,1008906931979452512),(1464,32988369035296),(1465,3020202016),(1466,572024230469156911),(1467,47834259292167),(1468,47832447229972),(1469,51132458631176),(1470,72846525433434467273851046),(1471,490925348289396781),(1472,1819524076835577909),(1473,1819524076835553324),(1474,906210496653181138926179958844),(1475,9445818456959444705440),(1476,9335137992517187395744),(1477,69827176136751),(1478,69826572550191),(1479,12282257510),(1480,88255274419400942389723140),(1481,1139538264442904745),(1482,9335137992516784357521),(1483,1139543211977072800),(1484,9408979020254294057120),(1485,139104396026081),(1486,1139543212245196964),(1487,29319956398883712532529156),(1488,70126220762169095992148113),(1489,572024230469533743),(1490,127005673635892),(1491,122412004034924345624248324),(1492,8191210156570828718221),(1493,508963389318815791),(1494,1026919682631049351),(1495,279805279438555332391464910852),(1496,62129655373872),(1497,52894267924096489921495044),(1498,180241),(1499,5838635015),(1500,572019281996062807),(1501,192965498683396),(1502,311989907624873321228211896324),(1503,1135007721545826428),(1504,9298240007364928602260),(1505,120407261872268),(1506,1328615222764298316),(1507,255033179546521786635035754500),(1508,4685756745689214271492),(1509,62126433869856),(1510,87970863480893),(1511,508966136889974817),(1512,60480052453383),(1513,1148540514217672758),(1514,9371770231199187894398),(1515,8301967182756507205777),(1516,8302039249149591207990),(1517,851279296895164548),(1518,1148522920018280610),(1519,8892267488468502978696),(1520,38387896242240906133602348),(1521,67102135271651103980306574),(1522,1085497268072390820),(1523,436900846203306001),(1524,2250741493062791380996),(1525,140754468774093),(1526,2515298598551167508531403343364137),(1527,22542136033287),(1528,9408875428115539132518),(1529,27203708975707367282163756),(1530,1819516376025833504),(1531,270245118056177705),(1532,14905230449475850674213),(1533,15101255813),(1534,15101255888),(1535,2147647505),(1536,163857),(1537,9445881522748665872546),(1538,314470925453696491319198072876),(1539,508967235126427693),(1540,9445746397715132317841),(1541,9334881263145949872276),(1542,1153060604975890594),(1543,15503483006),(1544,30225322444884697820577798),(1545,2576168110887034316544274585690120),(1546,29139474219027),(1547,3726512548007116963846),(1548,51682885648391),(1549,1769619),(1551,127004867739688),(1552,62127776047141),(1553,38386973864500975115010057),(1554,1819487788119498793),(1555,69822142816288),(1556,1157564208629399648),(1558,727939572700690847966047551493),(1559,103364831617157),(1560,34155881069802362478182404),(1561,125358352932996),(1562,9335133490567028637829),(1564,69826572460119),(1565,127558718136453),(1566,8781474434036165558417),(1567,14905424104259827433478)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2739389,get4 s2739389 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2739389 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ac260ec0bf0cc9 0x20c49b8b791522 0x4044e983348107 0x91c12081e9141e) (w 0x1fbe05f87ee926f 0x274e15d8b7104dd 0x283e0a281971699 0x14bc0e78a8d0951)) (q (w 0x12bc2378b890a62 0x14bc5d683048a5f 0x12bc2378b7d1712 0x14be2ad86e0860b) (w 0x74a298c55b0dcd 0x12a43108299009a 0x14ac27682290ab6 0xb2402785310a46))) (q (q (w 0xe8c2c0857d097e 0x4cc25687db08de 0xf9c544404f8a5e 0x1b6c1bb83e283a7) (w 0x11dc164c0b50afa 0x156c2208bd88c43 0x1884164804f17d6 0x156c591404f8106)) (q (w 0x4cc5cb83050872 0x15f426f858105a2 0x13c507868707ce 0x13e04180b503a6) (w 0xf8c1838907183d 0x4cc23783a3016a 0x188609a89b0860b 0x307c0a7880d04d1)))) (q (q (q (w 0x15f415984bf0a5e 0x8e40dc452f8b02 0x14be504852e8d0f 0xd8400980170605) (w 0xf8c36dc3150622 0x2d418284410872 0x25041f142c98592 0x1f6e0d08b4c860b)) (q (w 0xb26041852f0591 0x2e4077805d0b75 0xb242ea405d816e 0x13e04183e7009e) (w 0xbf2164c1450fb5 0x1d241a2452f825a 0x16ea3a4c3a308ca 0x2dc05c80d301d2))) (q (q (w 0xd0c1848abe8fb7 0x17c2d9480d868a 0x1ab24a0c1d101ea 0x122504c1330f4a) (w 0x16dc042818b0642 0xebc1a685bd0bda 0x82c5118677101a 0x17c2dd40498356)) (q (w 0x2143ed80f4810b 0x28e2042c0b70172 0x904038809f00fa 0x1d2433780490116) (w 0x21450480ef0252 0x1a3405b80b9016a 0x10b421581330fb6 0xc641d040498dce))))) (q (q (q (q (w 0x48c00b83f30446 0x9a407f81050a9e 0x27c0a3865b00fa 0x288c1208ba100de) (w 0x21d43a4866f0116 0x2dc05a80ef0252 0x2504216841f0266 0x12b461d8b93107e)) (q (w 0x2e405a84990092 0x1b9c3ed868d016e 0x12b425440498266 0x30c418c84ed0dc2) (w 0x1241c883f50272 0x1b9c3ed813300fe 0x2e405a855b0532 0x20c02785870b46))) (q (q (w 0x29441b685248093 0x16cc37a80610b16 0xb7c16c810f0be6 0x6e4133814905f6) (w 0x1acc3ed823b00ba 0x2dc05c855b0dce 0x74a024c0490106 0x20c05a80490b3a)) (q (w 0x113c5444049809e 0x1e0416f8a6280bb 0xe944cd83d31496 0x117452a807f884e) (w 0x109c2d18519025a 0x161c0278049089e 0x12604180b70172 0x2e22027c5ab15d9)))) (q (q (q (w 0x182c18741058266 0x74e1b283408317 0x126024855b0d8d 0x12122ddc0d317dd) (w 0x1b3c2af80250046 0x12b42a6825b14ae 0xa2c4468b750856 0x27141c88321050e)) (q (w 0x1d1424c8abd0e8e 0x12160d580d505ba 0x2234574817d11ad 0x1214358823b0516) (w 0x5f616e80d50daa 0x17ba242c2dd1555 0x13f4036865715ca 0x12ac12d81790d9e))) (q (q (w 0xa1c1458a4f085a 0x12143588747138a 0x247c16e817d0a32 0x12406a80830932) (w 0x53c0a480ae8093 0x5f60df81b8815f 0x109c299807f08b9 0x2e9a0dfc0b9016e)) (q (w 0xacc59d8c2f0fde 0xb6449444858262 0x1aba2dec30105fa 0x156c2a147478aae) (w 0x1cc2507c0490a87 0x9540574a3995fe 0x295c1908adc815f 0x3bc17a8269015e)))))) (q (q (q (q (q (w 0xa2405b80b9016a 0xb6c16b825501aa 0x17c52b40af950e 0xb6c05780f500da) (w 0x2dc05c8a870512 0x20c24c825501aa 0xe0444a4083941e 0x20c0248ba4815f)) (q (w 0x162c2af85248093 0x283e16f82d905ee 0x10ac544c3d307e1 0x14a42658aac951b) (w 0x187457e83af0a56 0x2ab61ea8aba9557 0x1e8a55dc13116a5 0x2aaa55fc2e302f2))) (q (q (w 0x2b761f883d30dea 0x2282576c0870139 0x22c434848a181b2 0x287c1374b538efe) (w 0x249a50fc14f0d22 0x9544664927871e 0x2dc62a583ee919b 0x20f25bec0d51199)) (q (w 0xbbc1554b938a96 0x1a3e183868e8557 0x1a8a5a9ca1d16a5 0x16bc2f14ba1976e) (w 0x12d436886f313fe 0x1a6a2d7c6cf0d62 0x10dc3d04ba596a6 0x2df438b4ba78d8a)))) (q (q (q (w 0x155c2a98bad8dc2 0x2e9e5d38b530e3e 0x2ede4778b531651 0x154c2ca84b5043d) (w 0x87e1df843f0a12 0x87c38f8b530d89 0x87e26f8ba7176e 0x15f410f8ba50d09)) (q (w 0x142622589a8843f 0x2e960a8830d090d 0x9aa5d3c4ed13fd 0x9542c082b30baa) (w 0x1d742ab86df0d9a 0x17e45d045d587ce 0x7a25d0c26f02aa 0x10dc4e882ad1352))) (q (q (w 0x142c3f08594976f 0x10dc4e882ad03d2 0x142e23085b2855b 0x1d9a3f0c0b70172) (w 0x2c8a4e8c6c9176e 0x27464aa89d10aae 0x26225dbc4390f41 0x27445db88a309be)) (q (w 0x2f66155859493a3 0xb6c16b87e10bed 0x2a1c19880f101ea 0x4123f0c25501aa) (w 0x152c4fd41058882 0x1a8440a4beb8e6a 0x5fc18f8ab497df 0x30ae3fc86ec956b))))) (q (q (q (q (w 0x2af440a82d51689 0x2ac44654b4581aa 0x1a6440788e90612 0x2c1a61bc473029e) (w 0x20960bf831f104a 0x3545a2841f07e9 0x2d163ae86cc960f 0x15f425f885f0901)) (q (w 0x30ee15986ed016a 0x14264db850917b9 0x2f762398c3b0b01 0x2c2442082d50d41) (w 0x1aec18f817f1526 0x23ac27f46a197ba 0x27fc39a865702f6 0x29c01285ab106e))) (q (q (w 0xacc407826f0a9e 0x1a6447484bf0afe 0x11cc2c3814f08c6 0x1b82053c51916ae) (w 0x1a84053857f8aae 0x1a8650e880e814f 0x1c5a549c5530d7a 0x2a4e12a8a930aa6)) (q (w 0x16ca584c5570dc5 0x964012892914fe 0x1a44137854f04ae 0x2c225eec14f101e) (w 0x29e0538a930aa6 0xba2549c75d0d61 0x2a4a174c5951352 0x112c5f84a9394de)))) (q (q (q (w 0x255434f86d11656 0x2a4e5498bf18aa6 0x26dc47784471655 0x2a4c34d86cf1076) (w 0x155c363483b92aa 0x155c5e982e8936f 0x25544db8b61174e 0x29c5f880a71076)) (q (w 0x29e053883b0afe 0x1cf439a82830e71 0xf9c36287ff1082 0x30da174c7730d72) (w 0x27fc2a783d309f2 0x1a84362457f8e6a 0x85c49346a184aa 0x1ce42c9879f0712))) (q (q (w 0x109c16e87a711fa 0x95417483310d42 0x14e41d185e285d3 0x27fc47484ed097e) (w 0xe26362814f063e 0x14e6481854f0f25 0x27fc39e873509f6 0x15fc41dc8fd106e)) (q (w 0x126425a8389084e 0x1c9a1c4c5190ada 0x12d61c482610092 0x15fe13080490d79) (w 0x1dfc096806d037d 0xe2425a857f0a32 0xba6053851905d2 0xba61748b530d71))))))) (q (q (q (q (q (q (w 0x1ce416a829d0529 0x1cd437081770196 0x98441288410e7a 0x1c5a1c4c6bb084e) (w 0x1c2c38f83890092 0xba6053826105d2 0x16457284bb1265 0x82c122808b0142)) (q (w 0xedc3368131169a 0x117452a83a3074a 0x4b421386890a32 0xba43ae86b10db2) (w 0x1ac34340a7814e 0xba40538b4480d7 0xe263ae86ce814f 0x23a2053c2e9014e))) (q (q (w 0xc0460b88f904ca 0x12d60318ae485d3 0x29a2bfc31f0f75 0x9140f440a79316) (w 0x1a1e183857e848b 0x6f642984ef0379 0x1ce638d8b530da9 0x155c3b782d70d65)) (q (w 0x1b0436282370762 0x151c39a477f841e 0x2df437348259036 0x154c36a87230aae) (w 0x29c39886c10eba 0x1a2c25d86189083 0xbf422e8a55021e 0x12ee21383010462)))) (q (q (q (w 0x210409686c10566 0x22942be4841814e 0x10842ca877f09da 0xb544c8841f084a) (w 0x29c362830105fa 0x221412888410566 0x160409688410566 0x1dfe10d86068afb)) (q (w 0x155c3868b7d0dbd 0x1c543ae86cd0aa6 0x214a420c57d0d72 0x1d74024870d0c26) (w 0x29c388823b1082 0x2c72053c57d0d72 0x15f618082fd046e 0xf4c2b382bb08cd))) (q (q (w 0x184e19b848888cf 0x119c16181f503f2 0x4b422e868b11fa 0xf4c3cf878105be) (w 0x2e453148418d76 0x184a4c5c0cf182e 0xb3c063827f028e 0xc0447c898b0d62)) (q (w 0x292c47e85191082 0x1e7c022878105be 0x1a2c52c83d307e2 0x28940968a5508ba) (w 0x165c3ff856d0d8a 0x1aec1f3844f014e 0x21060638b208c27 0x210435887e116ad))))) (q (q (q (q (w 0xac4335812d0262 0x1aec30985a30d82 0x2252309c44f014e 0x68428648f991e6) (w 0x1436031894e8343 0x1d424c5c0630fd5 0x21724dbc4f1064a 0x233c244485d818e)) (q (w 0x266c18681511192 0x1a2e345845c94c7 0x2a4e39a833b1825 0x22ba261c4c31405) (w 0xfca590c34d129e 0x15b45314b2b87aa 0x11725bec5190c26 0x156c3754ba7825a))) (q (q (w 0x1cd45498bd38e4e 0x101c1f880d507de 0x2df45d383d308b6 0x146422780a70b2e) (w 0x4b448b812d0c26 0x2df60968a549527 0x233c4684a939526 0x2c8403188c901ee)) (q (w 0x53c47a86d8919f 0xd9424448d1828e 0x23e4590c45f06d2 0x108409688cf11a2) (w 0x165c5498427084a 0x113c053856d0a32 0x68455d48f98c26 0x12e433e80b50e46)))) (q (q (q (w 0x1a9c4a3886f0e6a 0x35437383ef0632 0x4b453183d307e2 0x23e42d186130ada) (w 0x686226844f014e 0x1c8c098885d0091 0xe141d587510cfa 0xeae096845d0702)) (q (w 0xeae1d583a9174d 0x682226c3b10985 0x68647c83ab16fa 0x1eb21d5c12d119d) (w 0x184c21283ab112a 0x4b42b681a10842 0x53c47a86d48343 0x23cc59043ab828e))) (q (q (w 0x684226812d0756 0x1a2a0d0c61311f2 0x8c43df43ab884e 0x21bc03f873515d2) (w 0x33c096845d0756 0x12ea03fc42707e2 0x109c09683ab08ce 0x51c0358676889b)) (q (w 0xb3c42e827f0262 0x225422686cf018e 0xeac213856d08b6 0x29c2cb871f025a) (w 0x6843098519089e 0x165c38f842716fa 0x11360d0844f014e 0x181436782bb0bdd)))))) (q (q (q (q (q (w 0x35409882e51082 0x116c44a83d307e2 0x119e15085870ada 0x2cec09888410d9d) (w 0x86c23384210c32 0x160c1d484bf0a4a 0x221417f82b30432 0x1c6c15886770476)) (q (w 0x29c2d18613025a 0xac60d0844d089e 0xec4501836f15c1 0x684226871b0562) (w 0x86c27e41a18c26 0x169c30542b18b1a 0xc7c4ce83408753 0x152c59783f4889b))) (q (q (w 0x12a2233c735063e 0x18e435e84ab0346 0xf9c1ff83470e6a 0x32c18c8777089e) (w 0x292c1f883ef09da 0xabc52c86b307a6 0x1b042cb86c50756 0x68422780a70ada)) (q (w 0x15b41d288948343 0x2f4a25cca5508ba 0x35452a873500fe 0x12e41e9840707e2) (w 0x2bfa03fc59708b6 0x29641e983f101aa 0x68403f85a3074a 0x295422780a70ada)))) (q (q (q (w 0x1fe4c8845d08b6 0xcfc18f85530d79 0x21841da889506d6 0x15b43ff85970d82) (w 0x109422780a707ce 0xf920d0c07f0842 0x3d405a83ed127e 0xf9c1ff806d10de)) (q (w 0x4b403f81a1089e 0x6862778a4a80ff 0xf4c2f286230835 0x1c0a25cc73508ce) (w 0x85c4be40d781ae 0x12ee4ff88370bfe 0xd0c19f8021061d 0x15ac5e28a288987))) (q (q (w 0x20dc23984f30686 0x182e1da831f13fe 0xdac261860d1505 0x12ea309c45f067e) (w 0x2caa300c31f0c02 0xc2454185ad01ae 0xc7c314833f061a 0x1d603a81188c47)) (q (w 0x2252345c31f160d 0x16da381c52306de 0x22723bbc0b9016e 0x188c30947ff87fe) (w 0x165c6014623863e 0xfc41e9841a9083 0x188a20dc45d08b6 0xc7c40a84ff076a))))) (q (q (q (q (w 0x195c318841b084a 0x118452b85ab0b4e 0xa2405c80b705b6 0x3544d38a8701ea) (w 0x161c03f81ab0ada 0x2d3220dc12d04aa 0x165c4d4875d0d12 0xfcc02486f28c47)) (q (w 0x1c0e381845e90bb 0x235c1ea87ff10b9 0x269c07a8461003a 0x106c22783e701aa) (w 0xf4c057441b825a 0xfc422e845b14aa 0xd5418040af87ea 0x16cc52b89791676))) (q (q (w 0x2dc1448c1105b6 0x4b412a87e1150e 0xd8c281435581aa 0x12bc2f284a90bfe) (w 0xc644b4872716d2 0x28cc2d189a502ee 0x1b6446b875d07aa 0x109421087a106aa)) (q (w 0x118400e80af083e 0x3544d382af01ea 0x113c2b6841b025a 0x184a057c07f0356) (w 0xd561da831f0c16 0x106e2a583e90941 0x12e2281c3db1575 0x2bc03f81ab0ada)))) (q (q (q (w 0x2c9225cc45b08ba 0x2c22305c7eb02b2 0x217602484b9015e 0x117461181bf01ed) (w 0x21743938c3914aa 0x6fe02484b90da2 0x253c00f8667165d 0x17b407880f707da)) (q (w 0x2e405b87f48973 0x279c25244b98972 0x12e42a583e90836 0xfa62ff834d0cae) (w 0x109c18f86010c25 0xeb40df8421084a 0x2bc03f81ab07d2 0x6fc2108425084e))) (q (q (w 0x6ac05781bf06aa 0x109c0578acf00fe 0x2b14371407f837e 0x1240df842700fe) (w 0x51c13f407f815e 0x2be2c184bf11d2 0x2daa0dfc0dd17a9 0x8424443e985ce)) (q (w 0x31c02e441b803e 0x176096807f07ce 0x116c03fca551129 0x18065b58b3c8973) (w 0x248460682e70ef6 0x22f46054613852e 0x1bec14b81930332 0x1c2c3b986cc8ccf)))))))) (q (q (q (q (q (q (q (w 0x1dce38686b90dbe 0x1b3a350c6a10e3d 0x1ac436386d114de 0x2c1c4ec86a090bb) (w 0x1af4359831f01aa 0x1a845a98bac8d43 0x1743b9859d10ba 0xc7c2e38c288ee7)) (q (w 0x1c3405386b90dbe 0xb7455e40a780ba 0x1af435985c7863e 0x22f62ce875c90bb) (w 0x29c5cd8773014e 0xc3c11c8aca814f 0x1874313860d077a 0xd041a183650bfe))) (q (q (w 0x1dce216842b0c4f 0xf9c1ff806d0899 0x174386805d0d72 0x28fc5c48304889b) (w 0x107c2c587a10fbe 0x87c5d0883b016a 0x85c358859d0566 0x160435d89ff106e)) (q (w 0x29c2ce82810d7a 0x25ec31347df889a 0x1dcc39a854b07a6 0xc7c03685e30c4f) (w 0x146402e8b53043e 0xb64436421f8b3a 0x8a418682fb159e 0x25a442d8ae50f76)))) (q (q (q (w 0x1bcc36785af00da 0x1f7c2ce8281043e 0x29e159844d014e 0x16743688b530e2d) (w 0x87c0538580843f 0x2e6c226859d0fbe 0x16dc41440a7889a 0x2b94186897b10da)) (q (w 0xd942398463106e 0x16743ae80a6843f 0x155c36f40a7889a 0x1dce5838b568b5f) (w 0x6041a68b6d1621 0xc1c1b28391094e 0xc7c2bf89690bc6 0x1a823efc4ef1496))) (q (q (w 0x1aec5dc86c50aae 0x1a8605386b10d82 0xc3c5dc814f159d 0x60401385b70c22) (w 0x1ce411d81b70372 0x25a42bf85e306ca 0x1a8418f8ab500da 0x78a350c75d014e)) (q (w 0x205425385450196 0x1b1442e84ef13f6 0x78e18f86c10ee6 0x1b9c2ab86270e61) (w 0x2b52313c31f0daa 0x6e45678181029a 0x189c11d87df1022 0x1b42bf85e306ca))))) (q (q (q (q (w 0xc7c4b481e3156a 0xa7423b84b700ba 0x18420f1c0a70d42 0x1d740f146a1929e) (w 0x1aec3c286c483c7 0x87c2f147398d82 0x1cc44b4806d0afe 0x87e18f87390e36)) (q (w 0x1c7c03688d10371 0xc7c39c821f0476 0x29c22681e30b32 0x222c0fb88988ee7) (w 0x214c4ef8a4b06d2 0x1dcc2778bb90722 0xc7c39c821f0476 0x78c2cc80a70ada))) (q (q (w 0xda42ff421f889a 0x8dc2f288530a52 0xb7c16e8a670312 0x1514021874305b2) (w 0x27ec40a84a71496 0x1b04362839109de 0x9c56a4739863e 0x20440dc83af0302)) (q (w 0x25a4036857f0bc6 0x1cc43b9c23b063e 0x246431347df88ee 0x1b42bf85e3060e) (w 0x69418f847700ba 0x1dcc2cc87390fbe 0x87c23b85990e72 0x78e22680a703c6)))) (q (q (q (w 0x53c36880c71331 0x8ec38b806d0372 0x11340f186bd0e46 0x49c4e4421f814e) (w 0xacc50183010746 0x27a42cc8767097e 0x263c48346278476 0x32c56e47399406)) (q (w 0xb6416f829514a2 0x21d23b9c39105aa 0xbfc13380f3019e 0x247c371877305f6) (w 0xa74368814d0292 0x1af4036823b0722 0x2c9c27184928ee7 0x1f7e22084390db6))) (q (q (w 0x1ce41d788f50ee5 0x20440dc8177028e 0x87c313872700da 0x78c35e87230476) (w 0x29c02e84b7089a 0x78e2a6870e814f 0x1cf210fc6f3160d 0x28b2226c9ff0b16)) (q (w 0x2e62313c3d31462 0x1d1c34647738266 0xc7c597844c9053 0x7b4429483b88e6) (w 0x157c11b885290bb 0x2084525832714ce 0xb642778785136e 0x175438a487585be)))))) (q (q (q (q (q (w 0x1e4a2eac05d1852 0x1d442c683270a92 0x1e4e16f82d91042 0x127c1fa853907dd) (w 0x1dec0608c0a8a73 0x1bec5b58b6f0cc6 0x19d2445c697052e 0x30045d085f9090a)) (q (w 0x27fc27d83df016a 0x12161f383ff12d2 0xcc448180cf14b5 0x23f43ee878709f6) (w 0x1e1e3ee8aa50b26 0x2a02242c05d0909 0x1a5c44588cf85d6 0x222c24286cc9117))) (q (q (w 0x1c2c2ea85c70dbe 0x25a4554448580ba 0x1b622eac2550662 0x175410fc8bd043e) (w 0x29c242859d05ae 0x27422eac4730e1e 0x20a4445c59d020a 0x29c24285d51053)) (q (w 0x1674543821e8bab 0x20a42ea80a7090a 0x222a10fc0a7090a 0x1b2436788ef055a) (w 0x1c7c45e89550ece 0x1674082821f0d36 0x2f22082c0a7090a 0xfc43a583d50662)))) (q (q (q (w 0x23a41b682e8843f 0x30fc0aa80e9090e 0x16cc2a8810f1676 0xc9c10f80cf07d6) (w 0x1e4c2c48539094a 0xb7c16c84730b8e 0xab62c589fe843f 0x430580b90525)) (q (w 0x87e23982ad043e 0x297c07a42938a32 0xab609480691802 0x28f2174ca1d05f9) (w 0x2e2423783c50f42 0xba409381291362 0xa4c2ce8787083e 0x240c14642938ada))) (q (q (w 0xa364b4844d1076 0xa34174c0651269 0xd02146c1ab063e 0x1a460082ad004a) (w 0x13ec20f86210cda 0x1bcc4ff83cf106e 0xa342ce875d08e6 0x4142e381ab0526)) (q (w 0x9aa146c0a7090a 0x17bc2d582bb0172 0x119c069854f0bca 0xa4e4b4873d0e6a) (w 0x34c53382bb0469 0x188440a84a70cee 0xc7c149841f0b16 0xab616f82d90b8e))))) (q (q (q (q (w 0xfae34d86fb0c25 0x28fc3d08b9711dd 0xab41e7841f0266 0xa3437083eb0d9e) (w 0x12142ce81050b8e 0x16ca082c0a70356 0x9ac58e80b70172 0x1f8412a82f50662)) (q (w 0xc9c52e428d8c52 0xfd2156c8210ea2 0x28aa1f5c0d3064e 0x2e40c7444d87aa) (w 0xa342d7418f8c16 0x31c05744858e2a 0x14e636680af859e 0x14e2242c05d090a))) (q (q (w 0x12ca29cc05d150e 0x1c52259c31f12d2 0x121402e85390b5e 0x14e62cc868a890b) (w 0xa3429c80af0db1 0x155c398428d890a 0x162623984b28a73 0xc9c1f5862707e5)) (q (w 0x16222eac05d01a6 0x6ac4db85d5031e 0x29c14684730e1e 0x63e14681051472) (w 0xa340c780af159d 0x20cc27682ac815f 0x64c12080b70172 0x6ac15987a5182e)))) (q (q (q (w 0x229c354809a831f 0x24dc324806f010e 0x1abc61a87ef0b06 0x82c0c7428d826e) (w 0x1abc2ea828d0f4a 0x1a044db8a870dd6 0x12143b987310e5a 0xa360578105014e)) (q (w 0x1b621f4c3e90c91 0x27f43b986eb0d4a 0x29c24280af051a 0x30ac57d40af820a) (w 0x1c2c38f87670566 0xcd41bb838900ba 0x27a42cc8767040a 0x174057870b0e3e))) (q (q (w 0x2ee438840af820a 0x21d410f420580ba 0x4a433e421f8b8e 0x1a9c159818f05fa) (w 0x33c056418f8dce 0x98c07e85b307aa 0x120c2eb82b502b2 0x2d425f8c3f182e)) (q (w 0x11cc0c786ad0b06 0x19f461e87a4815b 0x3d405a81290d5a 0x13b40bb803f01e6) (w 0x34c19382ad10b6 0x6ac05680050002 0x27fa056c6e70d4e 0x171c09980ad09f6))))))) (q (q (q (q (q (q (w 0x87c3c3842b040a 0x2b65dc856d0356 0x3f637386a50da9 0x2b62e380ad1772) (w 0xc0411b8a671091 0xb6438d84ef0b8e 0xe7c5d4418f85be 0x22c1d18513013e)) (q (w 0x19dc29482411066 0x64c0c7812905ee 0x161c0d582b30f4a 0x13bc2e386e10d36) (w 0x1a8a0c7c2d50e36 0x8dc13780f7003e 0x12fc42982f305ee 0xb7c3568583016a))) (q (q (w 0x1c2c099871b031e 0x29c08280af015a 0x13bc5e8893b00ba 0x2bc05380ad0e36) (w 0x180414a418f820a 0x257c37d8667119e 0x1a6c370818f0d9e 0x41405785c7015a)) (q (w 0x129a056c0a70356 0x214a057c8150506 0x179411b85ff0996 0x129c021818914ce) (w 0x292c18f8391102a 0x41616f82d909de 0x28020c7c2dd1275 0xebc3c84105820a)))) (q (q (q (w 0xf4c1c68a2d07ba 0x210c39e83ff102a 0x1c5458183e7063e 0x81602e80d50b8e) (w 0x2e7210fc05d0b5e 0x1dec1138221038a 0x89412182eb011e 0x1c42131c19907ce)) (q (w 0x198c5b78263020a 0xf9c1ff8c1b068e 0x17436f86970356 0x174102821f0e2a) (w 0xf4c1c68bbc840b 0x269439e88150172 0xc7c06a8b790c52 0x1664580421f92d2))) (q (q (w 0x144459142638e62 0x2d3c2218bd90fa6 0x138c2ab85990d1a 0x20e43dc428d93d2) (w 0x27ec34080cb0a96 0x1abc18f89db102a 0xc9e12b8c10855b 0x91c03d82d10411)) (q (w 0xab4340816309ca 0x17a4514416393b6 0x10c41d786410686 0x152c1e984a5145a) (w 0xab618f873d1086 0x8f403483b9012d 0x49434080810252 0x20635782e70f72))))) (q (q (q (q (w 0x107c04081db0449 0x32c06983270526 0x58c27984f1055a 0xa3435786eb0266) (w 0x1744b4821f04c6 0x6ac23b82051736 0x19f2040c0ad014e 0xaec11a841f0f72)) (q (w 0x15141938a670b1a 0x27ec5e884a70196 0x1a9c4b4831f102a 0x25e10581db0dce) (w 0xc9c59c82bb14cd 0x3cc458834082c7 0x13ec252816300be 0x20542c5854f0a96))) (q (q (w 0xc7c48f873d1086 0xb7c149416392d2 0x89210fc91f079e 0x1b9c3538477012e) (w 0x2e40a98af0812f 0xc7c25284b314ce 0xc2c032834082a7 0x2cec41185b304c7)) (q (w 0x54c2a68b390576 0x10ac04b84fb0b16 0x58c0698327043e 0xc7c4b481050266) (w 0x6ac040891f08ee 0x29c05682051736 0x18f413185aa8103 0xf4c1c68431145a)))) (q (q (q (w 0x18a44d2881507ea 0x25e4b4831f01aa 0x25c56786a515d5 0x41407e415380ba) (w 0x6ac04081530b8e 0x29c05682051736 0x1dcc22188408103 0x174040870d0d3e)) (q (w 0x2c9a056c0810e4e 0x2e5c4c484df176e 0x247452840fd8266 0xbec28f83af046e) (w 0x82c2158a0f101a 0x2145048c3101de 0x1a7c05a80b70172 0x1c3407e87230722))) (q (q (w 0x20438b80ad00ba 0x3cc02f879882a7 0x1c8c1c881530bf2 0x2b402e870d01fa) (w 0x19e20a9c0810e2e 0x2d40428b430252 0x2b407e87230266 0x216040805d0e1a)) (q (w 0x30c4453841f0f71 0x21460085f90cf2 0x30d43f7866101c2 0x4cc34f81530566) (w 0x1b8c07e87230722 0x29c02e870d123e 0x2160408717015a 0x21cc57185f91791)))))) (q (q (q (q (q (w 0x21406980cf0fb6 0x1c5c05680fd0e46 0x216040805d0e1a 0x31c056c1330d59) (w 0x21436888bd059e 0x21602e80810e1a 0x16542378397164d 0x110c15581330fa6)) (q (w 0x27a427185990d3e 0x174040870d010a 0x250207ec0810e4e 0x11ba0a9c0b9016e) (w 0x89c28983970882 0x64c175808b0482 0x58e0998b9b169a 0x144c33080dd17ad))) (q (q (w 0x64c175822700de 0x22c1208a23127a 0x19e40b187491576 0x2d40a9812901de) (w 0x161c5cd87230d3e 0xf0428941538266 0x22c1208a23044e 0x8940b1c19305d6)) (q (w 0x3004079867900b2 0x161c5cd869f02a6 0x7143ef41538266 0x58c46e87b90392) (w 0x4cc5cd869f03b6 0x1f6c6008679044a 0x1c8c34f81530196 0x247c37185871736)))) (q (q (q (w 0x21402e870d014e 0x23d202ec08101fa 0x21402e86d102ce 0x1de202ec081014e) (w 0x172040c2810536 0xf9c3ff40498092 0xb744e240858092 0x12445e8084814f)) (q (w 0x21416780ac81fb 0x12406380fd0092 0x160c246827e815b 0x206040804881fb) (w 0x1720a9c2cf0091 0x8ec2984163983e 0x51c0b1806d0372 0x2040a989e504fe))) (q (q (w 0x17405680850092 0x3f2040c049018e 0x2040248b35059e 0x124063805d015a) (w 0x1762d885fa8093 0xb743594081847e 0xad413440858d8a 0x295c2f281590bde)) (q (w 0xa1c06c8331031a 0x2b612a87a3111a 0x25fa06cc12d10dd 0x12fc4c040fd82f2) (w 0x25ec1c18b7082a7 0x71612581e882c7 0x2e407e86030511 0x2b6a0e4c255016e))))) (q (q (q (q (w 0x9ac01e806504aa 0xbc2102c0f101ee 0x12434a421f8446 0x1fb410681b88447) (w 0x11b2112c14f00da 0xc0c5214263887a 0x4c00b8361051b 0x164a149c3c714a6)) (q (w 0x2992155c42909ea 0x3c2156c4c90982 0x120a185c0f5003a 0xadc528415782ae) (w 0x238c2f94335857e 0x194433434791be 0x2914265836d12f2 0xe2621183b50a46))) (q (q (w 0x1ad21cbc2c117ed 0xd321cfcaf31716 0x289452a83cf8826 0xb942b088d5084e) (w 0x4b41c785ef0c0a 0xfc02084a485cb 0x2682242c90301ea 0xfc52d44cb818e)) (q (w 0xa2c18580f504b6 0xfe4478967050e 0xcf407a85bf01ed 0x11cc2428487061a) (w 0xec61d8887889cb 0x124a288c1291011 0x9ac0a3854902a6 0x1b2a0a9c2bd04de)))) (q (q (q (w 0x7cc0d9451f8092 0x19822c4c14b11d2 0xaf417d45af89de 0x175e26c8be48bab) (w 0x17a61e9840307dd 0x130a2fdc36b0f85 0x29da290c4c10a42 0x1d4c217460186de)) (q (w 0x182e16e8a4e8c0b 0x1242309c23b130d 0xc7419f46278286 0x199e2cb876c8c83) (w 0x1a360a184d9092d 0x10ca34fc3870edd 0xdfc2ff863d06aa 0xdbc25686610a2a))) (q (q (w 0x100c4ef85230d0a 0x3400a88611322 0x4b427681e10022 0x19521aac6a7076a) (w 0x145602484338aaa 0x162c35785950b4a 0x4400a800d09da 0x1aba31ec2d5083e)) (q (w 0x12432a86a58aaa 0x1aa60088015001a 0xd5424b82d700a9 0x13042ca869b0c4e) (w 0x1abc35486ab0b4a 0x8bc25f836f034e 0x18f445d8523046e 0x113c0a1851905aa))))))))) (q (q (q (q (q (q (q (q (w 0x2644201841f076a 0x1dba02ac861025a 0x2d1c20a8573115a 0x8dc201812d05fa) (w 0x1a920d3c795045e 0x16bc35743558852 0xd5438185550ab2 0x69c35580490caa)) (q (w 0x544c888610806 0x4b41da8011001a 0xd560a18a9a834f 0xfd202ac055034d) (w 0x25ac34441a78636 0x18f6170891c8b5f 0x1a22352c4131295 0xaf42d746a986aa))) (q (q (w 0x167a2d7c1430566 0x191c21746c98fa6 0x15426586968c8f 0xa6c2bf8b8e8df7) (w 0x4400a800d0c72 0xb743db89ce8e07 0x25c58947498ac2 0xa5c32d87490d5e)) (q (w 0xacc1f183070e06 0x1aac063835504fe 0x50c37d86950092 0x4400a800d00aa) (w 0x46403e836086ab 0x2d43e9813317ae 0x2a1c37686af05aa 0xf9c32d80e7123e)))) (q (q (q (w 0x4402486ab057a 0x155c073c00d002a 0xb4c15e878b0032 0x15434b81e503ba) (w 0x12435583550cca 0x1bee0088015001a 0x16cc1e9842b1831 0x18b405c80b7082e)) (q (w 0xe7c0828b8e8ea7 0x50c24b830716ee 0x77416980e70502 0x12fc415869b03ca) (w 0x153c3c580190d2e 0x15dc263875304d6 0x1abc3a78b810ac2 0x1aac15e80550df6))) (q (q (w 0x341aa86650092 0x10cc073c011002a 0x41600a800d0022 0x12fc09d8bcd0aed) (w 0xb4e2ae865a83bb 0x2f5c1b083c71539 0x32c00c88890266 0xbc416e89d90e5a)) (q (w 0x1a5c0f281e10cb6 0x1abc073865500aa 0x341aa8665020a 0x19542ae8011002a) (w 0x4400a800d01ce 0x39e07287b880ab 0x29aa082c0550519 0xd5c1ae8105025a))))) (q (q (q (q (w 0x2c72082c05506a2 0x301a0f0c57d057e 0x15ac1c441e5846e 0x18bc1c3842f0ede) (w 0x151420585f70942 0x271c3a1891d0a92 0x156433084ef0f06 0xbfc4478237045e)) (q (w 0x192408283e705ba 0x1812082c2d30aaa 0x1fa2146c3af074e 0x19c447742f18ac2) (w 0xe2603d811086ab 0xf721cfc0b507c9 0xd544c0443387fe 0x9bc2a481471056))) (q (q (w 0x27ea1aac2bd04d6 0x113c04b467189de 0x31c1aa86648d37 0x191418183e3016a) (w 0xd5c082892f0092 0x41602a835d06a2 0xd561e98aa107dd 0xfca2b8c571179d)) (q (w 0x2b4c07b46658a8e 0x13d43ab46fb81ea 0x2dc2d5476d8e56 0x11cc387896c8ee7) (w 0xf041e388a28ef7 0x2da45e28aac8f0f 0x19402f84b28f23 0x1e4e20a845e8967)))) (q (q (q (w 0x26e05183990135 0x27821ccc42507e9 0x1574375479984aa 0x2d436c87590f6f) (w 0xf7c3e1c0c7028e 0x1e6c07589ae8fb7 0x59c36c82550eb2 0x51c03680650d8a)) (q (w 0x134c35247df8e4e 0xb042d6864f0c3a 0x1d643cd80b70172 0x59c49c86c48d4b) (w 0xeb419186a50db2 0x219c1a28341074a 0x1ccc2ae86eb0fbe 0x1c9c1838477028e))) (q (q (w 0x1f6c1fe87150ab2 0x59c3cd86d88d4b 0x3d414181b50d8a 0x1bac159812d0a5e) (w 0x12340a3855d0b06 0x1a943ed83fd0e2a 0x1edc13a879a8fbf 0x1b436281670db2)) (q (w 0x12340a386a50fbe 0x1a9644c86c484eb 0x1f7e02f804301e9 0x9d63e1827507c5) (w 0x1c9a0b9c0df02e5 0xf9c0b947c38efa 0xf8a0b9c2750d8a 0x5ce0b980370066)))))) (q (q (q (q (q (w 0x1c7c0a385590f85 0x1c5452187e1860e 0x1c7a0b9c27502e6 0x9d43f047c38f86) (w 0x1b643fc87588fc3 0x192409f86808fd3 0xf8c05a80c11802 0x7e40f98300827f)) (q (w 0xcf4203845e83f3 0x3341eb80f50aa2 0xf5e30c85b304ba 0x1c26a83d91321) (w 0xbf44478b47117e 0xf5c32885f7163a 0x1214184830d03f2 0x11cc3bd88e912e6))) (q (q (w 0x59409f87270f86 0xf9c0a3812d0fd2 0x1c7c3ed83fd0e2a 0x1bac13a81730fc2) (w 0x17c2d4413f8aba 0x15dc1c78a0482e7 0x1d1418d825b0af2 0xbdc5088abd050e)) (q (w 0x3d411582f90462 0x1ccc0a3806d1132 0x4fc38480d50092 0x100c18d8a2c84eb) (w 0x2e4c1f883d787e6 0x1721ecc12d018e 0x1a42e7823f05ae 0xf6407a830105fa)))) (q (q (q (w 0x59c38f84c1099e 0xdbc2b9879b0db2 0x3540248733028e 0x59c454405d8d8a) (w 0x1e6c2bb86d90a8a 0xf6407a4407828e 0x12241f9833907b3 0x31c38f8b9311e6)) (q (w 0x101c15e86d902ce 0x124399814700ba 0x1b6202ec6c501aa 0x2194598871f02ce) (w 0x235c5134407828e 0x223414580470672 0x2da22d4c0d5157a 0x5cc2d985e512d2))) (q (q (w 0xb6c17a8b1d0bde 0x2d9a2d4c30d0b52 0xa2458b82db0cf6 0x12642a6854b050e) (w 0x19ee38f87c3090e 0x158c3a2831b03b1 0x16a43e8857907e6 0x1c7c26784cd0cf6)) (q (w 0x3540a3826102ce 0x1b1402e840711c6 0x1c24024873304ea 0x1ccc3cc86d9027e) (w 0x51c09f87090092 0x289c5b480ba80bb 0x17945b3800108c2 0xa2458e85ef0b8a))))) (q (q (q (q (w 0x35414382db05ae 0x1abc06083e883b3 0x153441e4275852e 0x5840b286d904ea) (w 0x8fa13ac1470db2 0x16cc2fe80d300b6 0xbf410785f70bde 0xf5c3a5405b8602)) (q (w 0x16c1ebc12d01d2 0x95c1378b3f0172 0x1b1413a82bd04b2 0x1c240248733028e) (w 0x2f7444c42758a9e 0x100c39a43e9857a 0x17ac31b8a7d082e 0x1e5c2d980070a5e))) (q (q (w 0x1e036854f14fe 0xc3400380cf07b1 0x15e444c822b00da 0x1534243854900ba) (w 0x12439983e90db2 0x1e0a3813f0e12 0x226417c806d0df5 0x121c53f83e9000e)) (q (w 0x130426784cd04ea 0x1c240248733028e 0x153402e86eb027e 0x1f445140078a9e) (w 0x6fc200895717ae 0x7a420b83cb05d6 0x5ac0b681270e2a 0xa9c36c82fd0a5e)))) (q (q (q (w 0xa7c12b88e3056e 0x193432885b10c5a 0x12439986af09a6 0x174375813f0e12) (w 0x9d639880070e3e 0x9d41b68369120d 0x8e411d822b0d02 0x8c444c42759136)) (q (w 0x9d60a38275053f 0x181a153c54f07ad 0x7e418082fd041e 0x9bc59f836f054e) (w 0x59c36c82bd04ae 0x1c38f82750d8a 0x1c240248733028e 0x22ca003c05d027e))) (q (q (w 0xbe42f985f1019e 0x27bc362889b0456 0xafc15b86d9018e 0x1c2bb89810566) (w 0x1c2402487330a92 0x1e02e86eb027e 0x237213ac1470d49 0xa5c0b28959037e)) (q (w 0x1b643578275054f 0x1ccc0a3800713c2 0x1bac09f87090092 0x12cc4cf427580ba) (w 0x1c7c393847309ca 0x1bac36281670ab6 0x1c4f086d900ba 0x1c240248733028e))))))) (q (q (q (q (q (q (w 0x15fc50c436d827e 0x1b40da87df0df6 0x51c00389e106da 0x4fc38480490e66) (w 0xa9a1b6c05d0dd6 0x12c3ea42a78d5e 0x25641738bdf052a 0x228a025c0c70fae)) (q (w 0x6fc08182e717ae 0x30bc08a820100fa 0x5dc02582710232 0x1b439881b50796) (w 0x1a0415386c50476 0x49c09681290e2a 0x17437586af06da 0x278436c80c704ea))) (q (q (w 0x1243998147000e 0x462003c13f0e12 0xc3a025c113100e 0xc5401c405d86ca) (w 0x7bc0f6826e827f 0xf1c1e08b1884e3 0xa9e491851684eb 0x9d21b6c23d0b99)) (q (w 0x4dc2368471086a 0xf66276875687af 0x23a21f4c3230681 0x101e262885303da) (w 0x148a243c25b01f9 0x40c58c44c5876a 0x8ce119852a89cb 0x2c32088c1010221)))) (q (q (q (w 0x16b228bc6db09b6 0x1b322d4c06500be 0x17945b345c5825a 0x47a2e6c289050e) (w 0x13045014637810e 0x19ee30684c28ca3 0x6ec294822f0be6 0x132420083a311c6)) (q (w 0x2e0a0ddc4c1098e 0x18642aa86d909de 0x6ec379831d0d96 0x126420084c9098e) (w 0x1a962aa86ca8377 0x1d0453347458de6 0x8411784a50b7e 0x15142b88665007a))) (q (q (w 0xd0c501852b057e 0x15ec4718575132a 0x1b6424c87450d4a 0x6ee0dd83a3116a) (w 0x9c1a6823712c1 0x25bc4c986510a56 0x11cc26088e911e2 0x15c620083a30d9e)) (q (w 0xff43a2859f07ad 0xc1c19f89950d96 0xd641e8856d0746 0xf5e24c83530a32) (w 0x130c010805f0751 0x25a44ca85fb0686 0xf741fe86cb0de6 0xe8c2b8847707ae))))) (q (q (q (q (w 0x22da0ddc1bb0932 0x6ec1e643a988e6 0x6ee28c835306b2 0xf5e1a983590799) (w 0xf7c08488a50b05 0x13bc1eb83fd139a 0x147c28c83a30db2 0x6ec36b851f0aaa)) (q (w 0x6ee46989768213 0xf5e22284491631 0x39a158c2b10b21 0x2dcc24440e78262) (w 0x1a0a244c12d03f2 0x1dba054c4090152 0x101c5d583b10c7a 0x1ac21d8c4ef08e6))) (q (q (w 0x1640378229152a 0x21c0988aed013e 0xf74336837906e6 0xfec20f83d7128e) (w 0x15c62ae86c701c6 0x3072328c12d1305 0x2be456346a5818a 0x15842c887570436)) (q (w 0x4c40268aec8e8b 0x1a942ac86d10ae2 0xde40d8866d07be 0x1b341ee830706e6) (w 0x19b413a8bfc809b 0xd4c02680b51802 0x1e8458c404d87be 0x38c1fd832d06a7)))) (q (q (q (w 0x1341ef86a507ae 0xc6407183fa809b 0x2d4408f4571867e 0x38c04388a700ae) (w 0xacc32840578262 0x1b3434483e309d6 0x1574363804d07fa 0x1a2402b84eb8d4a)) (q (w 0x1640d8866d00af 0x1ac419f8319068a 0x1341fe86cd120e 0x47a3e1c85f0e97) (w 0x38c043832d09ca 0x4c43e186a500ae 0x2b7c02c80690cda 0x15e02683fd0d9a))) (q (q (w 0x180c16a8aaf0be5 0x9c0f687cb024a 0x5fc1ad8a95011a 0x15643d086d11632) (w 0x49c065855d0d8e 0x19c43780f30cda 0x1d2c02b86b100da 0x15e02683fd0d9a)) (q (w 0x4941d08101043d 0x15741fc83f7023e 0x712033c08d0262 0x161c03341c592ae) (w 0x19b41d18353009a 0xff43668057076e 0x7bc17f4057809a 0xb7401f8651043f)))))) (q (q (q (q (q (w 0x4ac4e043a1825a 0x15741d086c687ef 0x1341fe86cd0196 0x48404684e487f3) (w 0x2f342974121824a 0x223c36380e700f6 0x235c344812105aa 0x4b418580f500be)) (q (w 0x2d41fc83f70cda 0x15c02683fd0d9a 0x1b341fb866d0262 0x1bea272c04d07fa) (w 0xedc0d88343008a 0xb543c0861c876f 0x17040988121074a 0x402280bb0686))) (q (q (w 0xd4a05dc0a501d6 0x1bec1a283a300ce 0x14cc1db866d0176 0xfe427280eb01d2) (w 0xff4366858700ae 0xec45224057809a 0x1bdc1da89c70556 0x19e3c086d10daa)) (q (w 0x19c1e481c5013d 0x47c092810105aa 0xd8c34480e3010e 0x1b1c275813100fa) (w 0x1341fe86cd0aba 0x6c202bc55900ae 0x1a407b80b510be 0x1b3402b866d0256)))) (q (q (q (w 0x296202bc04d07fa 0xf8a033c7810e6e 0x2ee183833d118e 0x123a090c2bf14b1) (w 0x71625881258db6 0x71436780bb0911 0x1ac40e386d709be 0x48418081f31252)) (q (w 0x112422286191266 0x23f41da84570daa 0xd8c1d2806705be 0x1b3402b841f07ae) (w 0xdf2033c04d07fa 0x1f426f89570a06 0x1a2420986d70262 0x107c4a3866d00ce))) (q (q (w 0x1b541d1805707ae 0x1341fe86cd076a 0x1341fe86cd10f6 0x107c5d38057083e) (w 0x1341fe86cd00ae 0x15e18a83e2809b 0xfa033c5a901e9 0x165c4aa40bb83de)) (q (w 0x1342aa86d88243 0x23842428a5a838b 0x2e43b942ab88e6 0x58e1c0816286a7) (w 0xe063da8549072d 0x3ca1d8c76b0fd5 0xd5453b43b78fb2 0x2be410d805086ab))))) (q (q (q (q (w 0x10ac52587370562 0x152c59743d78ac2 0xdf21fcc3f507de 0x106203cc31300f2) (w 0x9fa20cc41d0692 0x175c353441d817a 0x1226355814300aa 0x1a9a272c1050c95)) (q (w 0x226435b405580aa 0x40c21c8a4c89d7 0x5ac166827e8a07 0x2f406184e48c97) (w 0x1b442a81b68d13 0x1ae44ef87108d4b 0xe34201878e8d4f 0x16442c782110a3a))) (q (q (w 0x15844c0836f05f6 0x1dba367c2bd0e9e 0xbf42bd820f06d2 0x1bee46f88e30602) (w 0x1ca23a5c33b15c1 0x1041458287035e 0xdac1a285fb07da 0xdbc3c6472986ce)) (q (w 0x15843a78577170a 0xe342b085790806 0x2c5a3b9c75f0e6e 0x16bc297478d8a9e) (w 0x3400a85148f87 0x279c3a845158022 0x4dc45547d590b6 0x1f8607482fc8fb7)))) (q (q (q (w 0x295422d86bf08b9 0x1cac1d786048d7f 0x16e4394852a8fd3 0xadc19a8aa3075e) (w 0xb7427b87b50e92 0x15843b1838d0856 0x2a1444f80508e53 0x249c10b87ae80a3)) (q (w 0x1ca43b982b7057e 0x15843b1838d05ba 0x147c36b86cb0d8e 0xbec0f985768e53) (w 0xc3419f4763857e 0x18641c8838509a6 0x16e41b486328fdb 0x2c142d646338bf6))) (q (q (w 0xf543b787ed070a 0x1d5c1fa83ef07a6 0xe3c2f98a510ca6 0x86c3ab47ed8bee) (w 0x1a3402a47ff8e6e 0x201e09a8bd68d1b 0x4fa149c3c10525 0x4c43dc413f818a)) (q (w 0xe6618d83988f73 0x259a404c0b71829 0x1b4259480d85b6 0x1c244e786dc8967) (w 0x4ec53a804a9053 0x20ee05387329073 0x71a41ec4391681 0xafc11a4841897e)))))))) (q (q (q (q (q (q (w 0x216e00784e490ab 0x16e242fc10301fe 0x17d43188aa3082e 0x158c20185788c63) (w 0x21d6167811890e7 0xa8e15182a1050d 0xe5423583bf0b3d 0xefe1e58948872b)) (q (w 0xa4e09b82931539 0x1c0444480490e02 0x157437148798092 0x188621e862090f7) (w 0x10f4445c0490e01 0x1b8a452c9bd1147 0xfec072872d05ba 0x22242358b270726))) (q (q (w 0x222c43c86790266 0x1664393859d0e46 0x10d45934393914a 0xe4e44583930876) (w 0x228c4ea83731485 0x222a1c9c88b0726 0x22421c9c39307fa 0xe0c3ab4879870e)) (q (w 0x1243614383870a 0x84c10d84a69123 0xd0c02e83409147 0x11b621c846c80bb) (w 0x2296094823d0ee9 0xfa39dc17f0e75 0x16da01fc1d705ae 0xe1c44b48a7829a)))) (q (q (q (w 0x22a61d88be8912f 0x22ae38385590e49 0x2a1443885fb08bd 0x17fc30b865f0652) (w 0x6342f285eb0bda 0xa944e581df1236 0x7bc3c082af0586 0x227c1d080d11152)) (q (w 0x194416e888f0eea 0x15d22f5c499025a 0x1443b78aa3082a 0x15843af82b71236) (w 0x227c24c85eb00a3 0x1dd40f782dd0f02 0x1422f5c651025a 0x7bc16e8781113e))) (q (q (w 0xcb40c8867880a3 0xd8c5428b27047a 0x17b433085ff0cbe 0x295c0c6801b0bca) (w 0x272c0ef891b02ee 0x1441618889054a 0x1c0436886bd0166 0x32c0f78781055e)) (q (w 0x227c1d080d11152 0x194416e888f0eea 0x3da028c5eb025a 0x25320c6c0f10a1a) (w 0x21c43c941918462 0x207c2128421069a 0x81c1bd84e8854b 0x133c55881c6840f))))) (q (q (q (q (w 0xdee21387fe865b 0x18cc27c8745145d 0xf4c1f3851f0dae 0x133e2a5831f0942) (w 0x17fc2d481d30685 0x74e27f86570cb2 0x16ac2f28b071451 0xd0c2f1802100be)) (q (w 0x166c0e983850382 0x1b3436a84cf0db2 0x128410b83d507a6 0x862a5831f094a) (w 0xd1219bc33707dd 0x243a267c3090d26 0xc4c1f244e98636 0x91612582448a1b))) (q (q (w 0x78443084150c31 0x25942db41e1825a 0xfe62f283f88bd7 0x1d143c9c1f9038d) (w 0x116c52a82e50826 0x24141bd88d50e6e 0xb962138561025a 0xb923a2c51b038d)) (q (w 0x1ec3f942e58502 0x1d3c30081c68fe7 0x11ae1e5846a903f 0x104c20a8c0509a5) (w 0x194c17a874f038e 0x1cdc1bd838f0d7e 0x19b2438c42711fa 0x11bc084827506da)))) (q (q (q (w 0x1584368875b0266 0x147c2cf86d50dae 0x1d92084c587009a 0x42436642758dee) (w 0x147c36b86cb04ea 0x29dc5234109809a 0xb7c379863314a2 0x1d5c525858f085a)) (q (w 0x1b5c2b086cb03be 0x156c227804d0a3e 0x86010873484eb 0x10ac1b6c335145d) (w 0x1bcc31980210cdb 0x147c36b844f0a32 0x13e427d804d0d96 0x42413a855b0da2))) (q (q (w 0xb9436540218ab6 0x426026851f0dae 0x8608480210d99 0x2a0a084c6fb08bd) (w 0xed420a83430b52 0x844253427590c2 0xb9645182ff041a 0x15d2010c0211599)) (q (w 0x116620a845906d2 0x8ca36ac2db0b61 0x154c37942338992 0x8406a86c68de7) (w 0x1cec58746f78d96 0x71436586f30dee 0x1b6401086b10d8e 0x1bce0e286ca8d63)))))) (q (q (q (q (w 0x1ac402689c30d95 0x1ac601086cd0d8e 0x1b5a37bc1c50a3d 0x69a358c6f70d62) (w 0x84363842501aa 0x1d2c47341a78d9a 0x3d4230830b0b6e 0x268c0d388d901aa)) (q (w 0x1b5c01086c70d9a 0x1b3409683e70a3e 0x1e420d3c6cd15c2 0xc2c23088d712d2) (w 0x10542e280f501e2 0x8436380d5034e 0x147c36b86b10356 0x1e420d3c6cd07ce))) (q (q (w 0x35c2db83d51086 0x1a6c0d386f281af 0x8436586c70da2 0x17162c38555034f) (w 0x1d7c358cab31579 0x1b2c28f80d50dae 0xb7402680210d8e 0x1b1c36885c50db2)) (q (w 0xebc516404d8042 0x19942958aef07e2 0x132411b85470ac6 0x2f3c2bb451f8f6a) (w 0x69a2e2c3af098e 0x1b642aa86d90aa6 0x1b2e37b86d6834f 0x12643af81c50e51)))) (q (w 0x1b1c36582dd009a 0x2e1a010c1a70042 0xdac3e0404d887e 0x71607581b4834f) (w 0x25e2060c0c11229 0x354457443f819a 0x1b2e2d68aaa8d8f 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,17047003262),(7,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(16,1474612),(24,125356943515808),(26,1769605),(28,7231862348606625349765),(31,32439284269078),(36,2072663),(37,9297969755651279323276),(38,9445881516150522241184),(39,252556090025577527100190015492),(40,572013234279079976),(41,1139543212715417788),(42,1966243),(43,15369142405),(45,2271845295311850058362288504717316),(46,1459221259547115524),(48,47833319546887),(51,218255205777426),(53,2751758353),(58,103364831641613),(60,1062963875027230853),(63,37480279499793302372859936),(64,33852062992223840661471248),(65,1139537711398051893),(66,1144014372185038888),(68,62870636662092568298848391),(72,8191286718314249896071),(73,8301967182757513920662),(75,567510184340676663),(77,7637744768020833730696),(83,1044962115666501687),(84,3505268729207736336405),(86,252570296601175567708568535080),(87,4058747614811174461495),(89,14429888659),(93,2287671014957112360982),(96,1135006621899997308),(100,13154820229),(107,8296488481604386996760089563545604),(108,6509895700),(111,1026920227353051177),(115,8191322743263783567505),(126,17531453724441157293981700),(130,80273342496881),(132,37782510945688110338900000),(135,222109872152620),(136,846779545021481100),(144,140204713058509),(146,1062977070777974990),(156,572017632124526614),(157,138554573168781),(158,1148550411231887567),(159,1031414484353220741),(160,1013422626436186257),(169,8560320682276428357652),(171,486444291670253573),(173,10773132750418941878276),(174,10773348923201055662084),(175,722987208006830026910370938884),(177,56630687965263),(183,810742502202318980),(184,1026915284316102788),(185,3691249671),(186,1026919682631049348),(190,1955571067137462280200),(196,10846928735012546469894),(197,1747451636101980164),(198,1842020079102066708),(199,4685981961960171429943),(200,68722496970784),(206,32989308690452),(207,7010591510958125006983),(208,572019281995980887),(210,572013783363805225),(211,68727664648261),(212,572019281995808830),(214,279256165937225769),(216,6510116881),(221,463924641380319239),(222,4685981960860659916841),(223,1144014920800567422),(224,56631426146372),(225,4612194981816908029993),(226,184668477859225621),(227,69827377856572),(228,119988027666791615414214677),(229,30829748429675369062522886),(232,1819524076029780000),(233,311994743918447590107106361362),(236,30830818381368439580491816),(238,76171182140318101141430394),(239,8523726907),(240,37783101264016467181428791),(241,56629077106735),(242,62129789444141),(243,572019281995743291),(244,102266259734690),(252,7315234848),(258,387342556859727892),(259,138554371768461),(266,30239925592079),(268,1139514067401703472),(271,34088954470432),(272,72846599139315178533879943),(273,16980295843),(274,55528894357545),(281,563012081197359145),(282,4026900497),(290,1085469776657268881),(295,508963389252026455),(296,572019281593294880),(297,572025879736934455),(303,14499402080404399087634),(305,1153045214162247840),(312,29140346839060),(314,37783101264019216564535314),(326,4169396558455429054545),(329,123709689618577),(335,3020234788),(337,33539064520726),(338,15053106176229332672544),(339,5152328798668263857952305454391436),(341,255046175609776619139333505028),(342,2535581007850779731441294495596550),(343,69825498636343),(344,110621398517234025747955790),(353,4575067281746565644332),(355,1139514621721690274),(356,1153060608331407527),(361,968354193227153462),(370,56629546836000),(371,105015642783906),(372,6778568709),(376,572025879736918108),(385,887298196832829572),(386,1026940575633997972),(389,2147663877),(395,125358017388676),(403,3689614556259667820550),(405,1085494518219399313),(406,572025878931587117),(408,55528894382125),(409,126458200178887),(410,38388006886672702141603886),(411,423386199232225349),(419,1783494178089844768),(422,224306412503116),(424,923326993851793540),(425,216057591799814),(426,309517654360668408464068411462),(427,932334193106534532),(429,56628540153892),(430,986377388634980484),(431,563017031214809165),(432,119860593524899),(438,2576175533691308446406931156402222),(445,572025878663061551),(448,563012079385419817),(449,69827377635407),(452,6936754982421592703121),(453,38387453479846891496267846),(455,224854020571180),(456,69826572378191),(457,139103657795686),(458,76776087717974078654111904),(459,562979093835259945),(460,53332153065494),(461,1144045712428294318),(462,1013422079700615318),(463,14497120277),(464,69825498374166),(468,563012082741321796),(469,572010484829118496),(472,30240126795781),(473,563003284902903825),(475,92368640589844),(477,4575283472122811891761),(479,72846082454832482526281868),(487,15053106167432971141196),(491,2576175538527269983786079416197164),(492,131400163369054),(496,1499283),(500,56629412298759),(501,56631157776391),(507,6509740049),(508,118478530774899041715535912),(515,572019281996062765),(524,191323345518685),(525,59380405968901),(526,103366241058963),(537,15034138820),(543,255033179546539802133392449540),(550,6308945939),(556,563017030140936269),(560,47832446869511),(561,463926292795170823),(563,10847149437785720930344),(565,8892344075504449749137),(566,1153045214363582624),(570,216060880781411),(572,309515537338333352333466976260),(573,37782953708079925550268453),(574,138552894521398),(578,463926293533294599),(579,16624611785777595736539140),(580,127008962273404),(601,463924643527835657),(602,55528357437445),(604,4575229431126910681120),(605,311994743623349231121865490508),(606,67627347927078),(609,1459221260218761286),(610,62129789829217),(613,15101255861),(615,68726255362056),(619,110016271317446433922424869),(626,131951194325124),(627,1135039063399170220),(628,53332153065480),(629,963862685005774884),(640,38085258954455229361668140),(641,1013430322749120654),(644,9445881516149313994914),(645,14942254543110095839236),(646,118761014329477),(648,4026867729),(649,1144046262788341966),(650,17114833059),(651,8892371100950639263949),(655,38085775512838786680987670),(656,97927603583770076916531249),(659,4169450593401734242312),(663,6510067772),(664,131956898398262),(665,53331481591816),(666,828762947890700311),(667,1153045214564450385),(668,131953677287536),(673,15503179830),(687,34156176249234388490338350),(693,454917444944371744),(696,8191327264453113282628),(702,1819516375891632160),(703,56630687858729),(708,463926289976598566),(723,213856219611140),(724,26642366473),(725,216055242866692),(726,218254266122244),(727,10939768893),(728,213858904293420),(729,222652312633348),(730,3318039),(731,224851335888900),(732,69827377856604),(733,47831507533831),(734,1819524072472911904),(735,234199826416320516),(736,3252501),(737,51132660031496),(738,563017031214538785),(739,69825901289527),(740,3252503),(741,490947890089598984),(742,118478493705750165850341382),(743,30239858483222),(744,3219739),(746,68723637919792),(747,1139543212379906212),(749,3219749),(750,3252517),(752,3350821),(753,5369282601),(755,3252519),(756,51133398310982),(757,1842020078497972228),(758,3350823),(759,216057927548972),(760,14646976032994075500562),(761,217707194990636),(762,213861052039244),(763,222105241501740),(764,55528894136325),(765,6241755206),(767,216060075294796),(768,490945142183379022),(769,218256749289476),(770,3542202753600629358668),(771,4648863265240792809516),(772,123159663869974),(773,69826370789398),(774,3252549),(775,3318085),(777,563012083211083817),(779,3318087),(780,222657145061452),(781,1787978535861379090),(782,217709342736460),(783,224307217989731),(784,1139543211977138321),(785,1148557009375445044),(786,62129789599789),(787,129757943210147),(788,56630687752199),(789,3318097),(790,3318109),(791,3318111),(792,2576175538829280073252304631316526),(793,69827377602630),(795,8191075029339883053191),(796,756685010740740136),(798,69826370822199),(800,56630218186820),(801,1026900988382969956),(802,1134987379439861884),(803,15052975561944064507982),(804,1143994578694602878),(805,1139536611954237588),(808,69825498415159),(810,963850593599782998),(813,819735405523927094),(816,1035908187637710950),(817,1008886589873487968),(818,67625804152854),(819,1148557009375502524),(820,486444288650321940),(822,314474552452552298936912150574),(824,572019281996038231),(829,1787984033016807494),(833,3320801288470640820242),(835,108308808261673),(836,131953543258246),(837,1153061699252314167),(838,139103590449315),(839,887268506998317097),(840,454900949786730537),(841,68726255394893),(844,463926291520200745),(845,1013379192303837239),(846,309514329703916443748513726508),(847,28715308972093318854197292),(848,178676478173188),(849,18135842856281024290144260),(850,131951059345446),(851,8855446054063475261520),(852,12349366324),(854,9335133490564545380500),(856,4095641102958056628246),(858,18135842856281025699545094),(863,37782510954677715259981856),(867,47832447131680),(868,141304157569243),(869,2576145821316349534419402820206596),(871,572025878998401077),(873,68725986926624),(874,1751934893556162604),(877,125908712800453),(882,508950742586228783),(886,32989040254996),(887,68727060865041),(888,250093509938992619872183500836),(890,1787980734951243780),(892,62126567981073),(897,833258300979732548),(903,56631426015279),(908,508950742452011053),(912,47831507435527),(917,62128782958640),(918,7583809553),(922,56631157776466),(923,69827377741886),(924,8560320664683437228073),(926,56631157776406),(927,314454301432251563378183651334),(928,47832447057940),(929,572024230469492798),(930,4686036006805504139324),(931,12282257534),(932,572025879736582199),(934,34088551882774),(935,69827377725500),(936,60480052568134),(937,1002769818758124531896023425045),(938,1139543212447015108),(939,69827377872990),(940,30240126828564),(942,17181941941),(943,69827377872958),(944,37936372719621),(945,68727664525357),(946,572025879535558743),(947,140204712927420),(948,2875675),(949,30240126607365),(950,572025879736737840),(951,3320765255823988736044),(952,103366442524819),(953,4686036006255144190012),(954,69822679744544),(955,224853684822022),(956,16980050101),(957,56631627210784),(958,56631627382820),(959,4649079440771954163756),(960,69825498669118),(961,572019281996005438),(962,572019281996062790),(963,9371959419221404950654),(964,69822679760934),(965,7583793169),(966,47832447213575),(967,33854018585810625662386222),(969,572025876179689504),(970,6510067760),(971,19042574141505591390339090),(972,68723168157732),(973,32989040255012),(974,563012082606768164),(975,572010484829143110),(976,1818843),(977,34088551882790),(978,139100905914530),(979,69822679785510),(980,56627600588807),(981,8855464076159572877366),(982,62128917282848),(983,47832917008422),(984,68723033899040),(985,572010484829044791),(986,68727664943149),(987,139652406165558),(988,8191178622027722571921),(989,4698177577),(990,68725651185684),(991,38387896282777701094899756),(993,89618587066430),(994,62128917102633),(995,127558718095429),(996,553977392339886100),(997,56628540219439),(998,563009333827764284),(999,103915996954786),(1000,68725651431484),(1001,2089179),(1002,110621361578704934185582662),(1003,101167217877140),(1004,11275468809),(1005,1148550411231936657),(1006,69825297104947),(1007,2617507847),(1008,34088887181333),(1009,30240126844950),(1010,1769493),(1011,127558718095493),(1012,34155696606866874814832688),(1013,29139205685253),(1014,2576175537620022149189554646925356),(1015,12617777299),(1016,7674638263316085088398),(1017,8892267487368991350926),(1018,15089900570890291265540),(1019,139648782286864),(1020,1605653),(1021,107756166488114),(1022,55528894308390),(1023,69827377741871),(1024,120409141018772),(1025,563017031214342189),(1026,4649007398023202455628),(1027,1013423728363749521),(1028,3557064723),(1029,62126568210473),(1030,30239724142614),(1031,454896551270432809),(1032,3221561382),(1033,60480052420678),(1034,495452589698629654),(1035,7583875089),(1036,7674638264415596716168),(1037,572024230469492830),(1038,846771848440086673),(1039,4686035997458245992508),(1040,60480052568102),(1041,38387490413869084560539692),(1042,572019281996005463),(1043,828762948495523990),(1044,9371909859826039488560),(1045,563017031214735420),(1046,2089231806845364757556692634476548),(1047,563012082606833700),(1048,7583858705),(1049,8781474434586324025489),(1050,6510051376),(1051,56631627538470),(1052,9298240007364391731348),(1053,76776087749504217673031735),(1054,140752589643984),(1055,9334836222201068519572),(1056,130300651741244),(1057,56630687973398),(1058,572025879736934494),(1059,7584186385),(1060,60480052453414),(1061,238718270792957957),(1062,255033179546553315131432206357),(1063,441403896880578610),(1064,828762946816958503),(1065,572019282331623472),(1066,8388976657),(1067,72846082459336082153635976),(1068,846767450393575557),(1069,8855419053362740609158),(1070,4685981960860659458085),(1071,1080977173958058118),(1072,7584096348),(1073,103366442524805),(1074,563009333827960868),(1075,62128917086216),(1076,508960090381459488),(1077,563000534983155732),(1078,31131979875570177766735876),(1079,2751725588),(1080,4686035999657739083820),(1081,68725852823612),(1082,1139510222265680012),(1083,4685972948162437439538),(1084,69827377619015),(1085,126458266435638),(1086,3173083187703512612868),(1087,283757016315666464),(1088,688378080897308045903734677522),(1089,4685972947612547407904),(1090,62126433837088),(1091,33853944789827131569438764),(1092,1794263),(1093,139103657705574),(1094,47832917008403),(1095,4161200147),(1096,92367298945064),(1097,391851654649405462),(1098,558497487125069900),(1099,558498586838007879),(1100,3221561380),(1101,11073355817),(1102,1769653),(1103,69822679752751),(1104,391843407506776071),(1105,56629546967087),(1106,69826572115985),(1107,15089675365617135403014),(1108,18438148129687274130653190),(1109,138546787434582),(1111,2751725590),(1115,563012082607079492),(1116,572025879736918076),(1117,62129789739056),(1119,441397847553171511),(1120,68725651243067),(1121,508963389318750249),(1122,69827176046639),(1124,55528558764037),(1125,37480832969667857997201452),(1126,463901001746030614),(1129,56631425687559),(1130,572024229395554336),(1131,234198726703366148),(1133,30239321489415),(1135,68725651120160),(1137,8389361723),(1138,22542538678277),(1139,5839044627),(1140,59380540940324),(1141,56631426277455),(1142,432396697558720590),(1144,59380540940356),(1145,55531578957860),(1147,37480832969669508069965873),(1149,69825297080375),(1150,8523595835),(1151,4649007399672469897292),(1152,277313379838514095941117673481),(1153,56631627014151),(1154,69827377455136),(1155,5369266217),(1156,1144038011215790096),(1157,140203907621009),(1158,901258132033129809413424119852),(1160,108312969494662),(1161,9999556640),(1163,53332622827552),(1164,1605813),(1165,572024229395554366),(1166,69826370846779),(1167,69824827285557),(1169,8892262985418631422092),(1170,140204713058492),(1171,33854018585804027250196524),(1172,222105241526313),(1173,69822209974304),(1174,1148557009375109293),(1175,981902380337037398),(1176,1026924081281564832),(1177,38386863166017186210103340),(1185,1824027674583752780),(1186,1783495277937418316),(1191,224855966539780),(1192,923341288442593425),(1193,311998672410875029833604776012),(1196,101167217885346),(1197,6493974569610130817159),(1198,53331616104480),(1199,8412548563055132721192),(1201,283753167957860360),(1202,5838733319),(1204,6912925715),(1207,68726255534157),(1208,12027736550504988786756),(1209,463924644199129120),(1210,56628540227631),(1212,255033179546539802133392408580),(1216,68727664902197),(1218,490945691066671136),(1221,29139809861637),(1222,563012082606833717),(1224,62128917299232),(1225,62129319985231),(1227,139103590383789),(1229,3468393257657849970692),(1230,1769541),(1232,15101255828),(1233,563003285842878496),(1234,47834259308599),(1235,6509740052),(1237,1148557008301211798),(1238,1013431976446263441),(1240,9335137992517187010705),(1241,9445881516150522241214),(1242,27203708975711765798461486),(1243,508963389520404559),(1244,69827377741879),(1245,1139543212447015076),(1247,1139543212782297220),(1249,572025878663061559),(1251,572025879736934462),(1253,33539064520742),(1255,69823015346224),(1257,29140078297108),(1258,123709958062288),(1259,69822679760918),(1260,69822679785494),(1261,7584202769),(1262,1135039063399170237),(1263,62129789599785),(1265,8892253978219376681096),(1268,140204713017569),(1269,30829748465705265861550086),(1270,33853944789819433645621292),(1272,1031424932129874068),(1273,68723637919776),(1274,62126568210477),(1275,1148517422460141730),(1276,9408924944619749523601),(1277,60480052543575),(1279,60480052568151),(1281,62129655382057),(1282,1837528577726980174),(1283,237713202851774116047855476780),(1285,88859848212345678522023942),(1286,103907406004244),(1288,423386197889835030),(1289,68727060545581),(1290,68727664844845),(1291,563017029805056045),(1292,139650258681958),(1293,563000534513369133),(1295,972833048876195881),(1296,9932767302),(1298,69825498677335),(1299,47832446959624),(1300,10846928735012546469897),(1302,4649011904371877331020),(1305,47832447107091),(1306,88255274414892394825711620),(1307,51682885427238),(1309,43981874462725),(1311,9445818456959444689056),(1312,62127776063527),(1313,15101255876),(1315,68727664771117),(1316,27203708975707365268570116),(1317,69826371084375),(1319,572017629976780822),(1320,38386900045993434027507756),(1322,53332622811168),(1323,30829305680793252013326340),(1328,56631425810439),(1330,247606143699950350403966746630),(1331,17531416839961858464342022),(1332,572017631654699070),(1333,1008926177124515936),(1334,68723436593188),(1336,454892702778335252),(1337,10773132750418941878293),(1338,130303739035796),(1339,432396697558696012),(1340,572024230469533775),(1341,69824827506767),(1343,391858250309730311),(1345,1783478785128718412),(1347,47832917008437),(1348,51683154124822),(1349,572025878663061566),(1350,69825095983126),(1351,454892702644117512),(1352,47832447131668),(1354,463901001410486280),(1355,30225285519868054475153412),(1356,68726724984891),(1358,123709488234656),(1359,68726724976693),(1360,68726725271643),(1361,37783101318059662709833774),(1363,69827176546359),(1366,51682885427219),(1369,4095641094161963606038),(1370,56630687752233),(1371,68725986803765),(1372,572024229798355023),(1373,1139506374109200529),(1374,47833453936695),(1375,571987392802971689),(1376,31131795439656287464644612),(1377,1787976885586771972),(1380,12281954406),(1384,33853465129440271045066768),(1385,310776963134562310),(1387,14942326625993236824068),(1388,69825901322327),(1393,55528894341140),(1394,55528357437448),(1395,8389492795),(1396,26391030702085),(1398,7674566190327542120583),(1401,29140078370836),(1402,490917101146767368),(1403,7305658333200229924999),(1406,1783487578738401321),(1407,140203839586358),(1411,9445881440274957778999),(1413,8191286718314249896081),(1414,1085497268072390852),(1418,10939777126),(1421,855785096552431751),(1422,222105577119788),(1423,549493036112060435),(1427,1035947774888738918),(1428,981897982156013608),(1430,140200551743650),(1432,68726725247029),(1433,67623992074276),(1435,18112131077400955559801738128393388038),(1436,247606748421128088847904817158),(1437,222105442885678),(1442,1153060607860932660),(1443,68723637968928),(1444,90716622331972),(1445,6494042131851214160008),(1446,140754468323490),(1448,95669055668379),(1450,14315123785353289572356),(1451,140199007273000),(1452,1031427681043259561),(1453,88859848225856477404135430),(1454,118478530806414892184436742),(1455,4685981953712290521136),(1456,17114095670),(1457,1157565307067269232),(1458,62126098341920),(1460,10847144930335655264275),(1463,1008906931979452512),(1466,572024230469156911),(1468,47832447229972),(1469,51132458631176),(1471,490925348289396781),(1472,1819524076835577909),(1477,69827176136751),(1478,69826572550191),(1480,88255274419400942389723140),(1482,9335137992516784357521),(1483,1139543211977072800),(1485,139104396026081),(1486,1139543212245196964),(1487,29319956398883712532529156),(1488,3726634149045816639508),(1489,572024230469533743),(1490,55531914207237),(1495,279805279438555332391464910852),(1496,62129655373872),(1497,52894267924096489921495044),(1498,180241),(1499,1843419),(1500,572019281996062807),(1501,192965498683396),(1503,1135007721545826428),(1504,9298240007364928602260),(1505,120407261872268),(1507,255033179546521786635035754500),(1509,62126433869856),(1512,60480052453383),(1513,139646433280054),(1517,851279296895164548),(1519,8892267488468502978696),(1520,38387896242240906133602348),(1521,67102135271651103980306574),(1522,1085497268072390820),(1523,436900846203306001),(1524,2250741493062791380996),(1525,60480052510807),(1526,2515298598551167508531403343364137),(1527,633902376145341804362129260566),(1529,27203708975707367282163756),(1530,1819516376025833504),(1532,14905230449475850674213),(1533,15101255813),(1534,15101255888),(1535,2147647505),(1536,163857),(1540,9445746397715132317841),(1543,15503483006),(1547,3726512548007116963846),(1549,1769619),(1551,127004867739688),(1552,62127776047141),(1554,1819487788119498793),(1555,69822142816288),(1558,727939572700690847966047551493),(1559,103364831617157),(1561,125358352932996),(1564,69826572460119),(1567,14905424104259827433478)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2739389 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2282366c8e511ad 0xacc03a46d18f1a 0x3dc05a878b0132 0x1d611e812900d2) (w 0x2661e484df06f9 0x139211ec25d090d 0x1d6205fc0c5017e 0x334068873f038a)) (q (w 0x5fc3d188cd05c2 0x60c3e5821c838b 0x121e171821509f6 0x87236bc3b10c05) (w 0x1a3c1f2421d913e 0x84c5e3468f8ae6 0x1b6612a874d0512 0x2f9a379c0490e5d))) (q (q (w 0x9ba37bc34d1506 0xb040e386fb83ee 0x1cee02486fc8e53 0x29223a5c0490dfd) (w 0x2cec2de475b8172 0x2dc53245bd984e 0x15244c0478d84d6 0x1f06099804a8f23)) (q (w 0x1f2e61787ef0209 0x17ae05c80b70bd5 0x1a3a450c94303a1 0x53c4328669016a) (w 0x1a3e15f838e8cd3 0x6323c8c79104d5 0xe941a685eb8bd6 0x116c22e8a550826)))) (q (q (q (w 0x6360c682a4915b 0x46206fc0df0041 0x1f7c02748b18f9e 0x1efc18d87ec9167) (w 0x1a4615e8690916b 0x3a45ec4211511 0xb5c5a3450d8a1a 0x2b610680ac918f)) (q (w 0x8f6143823d0515 0x48a467c2bd0359 0xe22468c08b05de 0x3fc46889f70f9e) (w 0x232407e4389817a 0x216a468c811056e 0xf4242dc0170026 0x2442f811300ee))) (q (q (w 0xf462b386048013 0x72a42fc4f51545 0x6bc0e548d9841a 0x1dd407b82bb113e) (w 0xb743c482fd056a 0xc0a0d7c255025a 0xf7401a84110162 0x104615e86ec8163)) (q (w 0x5e42f981c91521 0x237612a80d50512 0x15da0c5c5f50315 0x23722fac2c116fe) (w 0x17ca46ec255072e 0x9541cb86ed0392 0x1b5616b86d48393 0x107c22188250d89))))) (q (q (q (q (w 0x173c37248258d82 0x3d423080d68b9f 0x8206bc0d50616 0x112c58546e590c6) (w 0x19405c80f290c7 0x344454802091c3 0x19441d08779113e 0xa6c0428775111e)) (q (w 0xe8609685870d66 0x823c9c793021d 0x2f0c182489d913a 0x1dc1f180570626) (w 0x171420b40578262 0xc162a383d30fa2 0xc6c218c8730861 0xbd418283f307e2))) (q (q (w 0x179c5b485a901ea 0x2c742f9862d0c5e 0x12641ff844f0a3e 0xb5c35b80d50d82) (w 0x1ae2182c2db05ba 0xf4c475869b03c2 0xc7c42183f50a96 0x35436083050d7a)) (q (w 0x26020f0c2dd0d6e 0x82182c2bd1666 0x31c01044cb8996 0x245a477c2bd1153) (w 0x131c2bd48f5884a 0x243e2248b2891f3 0x83c4e98bf304d5 0x116a48ac2fd0602)))) (q (q (q (w 0x31c45849178826 0x13dc4628528818f 0x22c65af82fe8a53 0x2cca490c1f710a5) (w 0x7e4180898103da 0xebc1a249358576 0xb2c0104937834e 0x5860b080208597)) (q (w 0x8213cc2790041 0x9ec010427d84fa 0x9fe13f802084f7 0x8213bc2770041) (w 0x2f401040c38186 0x9ce1398020817b 0x820b2c1650041 0xb140104297852e))) (q (q (w 0x59e0b38020858b 0x820b5c16b0041 0x98414e416d82da 0xa661308298853b) (w 0x5d20b7c26102dd 0xb3c010417584c2 0xb361668020859f 0x823e7c7cf0041)) (q (w 0xb1c01047d78fae 0x2ce0598020858f 0x82496c92d0041 0xc401049199232) (w 0x24e64ac80208063 0x8249dc95f0041 0x27e4010493d93e2 0x1d763ae8020927f)))))) (q (q (q (q (q (w 0x82064c0c90041 0x2d64010494193ee 0x1de63bc8020928f 0x82041c2610105) (w 0x98402549319262 0x25261308bda8097 0x823b8c7710041 0x1a24010464b8c96)) (q (w 0x20e613088388d13 0x8243ac8750041 0x304010441d883a 0x98613087c08183) (w 0x821c4c3890041 0xe343024021818e 0x31e2b0858f0e6e 0x1f061c188790685))) (q (q (w 0x9ba4a5c76d085d 0x37432a494d8292 0x51c27540dd81c2 0xc440928497095a) (w 0x12fc37f851d0e02 0x71c45c8757108a 0xb8439f44eb925e 0x9b405c89788e7f)) (q (w 0x1e8c55f873f05c2 0x344066817f04aa 0x1cfe05c884a85c3 0x2a8415088c51369) (w 0x1d7c0e38a790a4a 0x212e2b0835f0eae 0x20763e7881d1281 0x1a3a162c2c504fd)))) (q (q (q (w 0x105447c468f856e 0x10de21b87da91f3 0x134a3edc4ef0c15 0x2a8432685b305d2) (w 0x18cc41185b10bee 0xa1c24f818704b6 0x223c3af84fb0516 0x21cc30049558e6e)) (q (w 0x28fa300c74f038e 0x3fc27249578266 0x186c31f842e92b3 0x10262a885910812) (w 0x14c5fd89bf1485 0x16b452a861c80a7 0x1c1a30dc0b901d2 0x2d413e463f88fa))) (q (q (w 0xfec06588cd01e6 0x257e0a48af4919b 0x1ab616788a90d59 0xc9c59c82bb0395) (w 0x259e1b784d292c3 0x25ae15e85791302 0x1dba4b6c9430d7d 0x32c4d5497791aa)) (q (w 0x1b545aa497b8e12 0x85c10d87a28dab 0x15942608a9692fb 0x25fe2bc8a1b0af6) (w 0x29b454f814f12cd 0x230c351496783ae 0x9ac0a4814d0a9a 0x127c3c748c384de))))) (q (q (q (q (w 0x28dc3d9813910f2 0x16e417184150826 0x4e606a84271516 0x13c4192881307dd) (w 0x20d453b4425884a 0x71c1b78be103e6 0x1d5c27c85610af2 0xcd42f783f88f67)) (q (w 0x45408081e90416 0x18cc43886b90266 0xadc34285c7063e 0x23bc13f816b057e) (w 0x1aec44882bd0566 0x12ac05386b287f3 0x1ac455348138ab6 0x1802358c0d505ba))) (q (q (w 0x1d5c21689ff07f2 0x12921fcc8910eca 0xf4c3d982bf14ce 0xc7c1f583ef0a96) (w 0xb7c16c83f90b16 0xfe644885610d62 0x13ec30086330669 0x1d7c18f8427085a)) (q (w 0xfe644883f90e6e 0xacc15e88131261 0x1ac61fc86bd1122 0x10b444881330c02) (w 0xbf23d9c4270d72 0x49c23547938f26 0xff43f280f1076e 0x26b2235c43d0196)))) (q (q (q (w 0xcfc3ec87e58746 0xc641ee83070682 0x10f423583fd07f6 0x2c4183857088d7) (w 0xe8c1e3885b07ba 0x3c41db8127153a 0x10f405a83fd0d0a 0xcfc3f2866a8163)) (q (w 0xc641ee83071062 0x10f405880cb07f6 0xf7c23586c107fa 0xf044d640b187fa) (w 0x10ec1fe8c010cd6 0x2c64d080b50162 0xede1e084411359 0xe521eec59b1365))) (q (q (w 0xe562c384410266 0x23bc1f283071061 0x4f436088910f16 0xedc33583950d8a) (w 0x4f605886b70092 0x145c35d8a151169 0x1ac41fc81c70d7a 0x1ffc1b181330a32)) (q (w 0xf144ea841f11fa 0x22442b0813d1652 0xe565db80b10d6e 0x1af418f899d067d) (w 0xe5436283a30aa6 0x11a21dbc0b10d6e 0x1b142cd83b70886 0x1b242364395872a))))))) (q (q (q (q (q (q (w 0x19ac1e3813510b6 0x1241ef80b51802 0x2c435b8395027a 0x156c41286bc827b) (w 0x1bb433586b3135a 0x2d447788a91802 0x2c435b8891072a 0x110c2cf43b7827a)) (q (w 0x19ac4d6813708e2 0xedc1f283071062 0x1adc1ca86c10092 0x2ca209ec13d0162) (w 0x1f6421b813713c6 0x3545ab439580b2 0xf741ca80f5076f 0xdbc0fc88b4872b))) (q (q (w 0x1d3c0e382d90f66 0xe54362856107f2 0x224411482f7041e 0xb5428c80b10d6e) (w 0xf162b088b4872b 0x2141fc855b0d79 0x4a4335890b0d8a 0x2c435b83950602)) (q (w 0x1b143d98736872b 0xbf4094866b1216 0x2c435b8891072a 0x1af404b8b56872b) (w 0x1adc22785870aa6 0x1ac436243dd8162 0x1adc099839507ba 0x72c3d743958162)))) (q (q (q (w 0xec35980850416 0x40431c855b03d2 0x1fbc13f802f0402 0x23bc15e8119022a) (w 0x1af434282b3056e 0x2143a48c1e810b 0x15841fc87b50d7a 0x1adc44881330d8a)) (q (w 0x2161ca86c10162 0x2af412d804711b1 0xa1c145851f05f6 0x1acc06a869b03c2) (w 0x1b0435b844f0aae 0x2c435b88910b0e 0xf76042813d072a 0x784145803b0395))) (q (q (w 0x18e410580d50d36 0x155c3f789410d66 0x9fc498816d02d6 0xadc47782bd057e) (w 0x2142c383dd0566 0x4f43428133072a 0x21605886b71122 0x104c3b787b50f1d)) (q (w 0x21e451283f911fa 0x109c22c837b0eca 0x22442b080850d72 0x11741da878e8163) (w 0x1d9409683f90756 0x1584213845906f6 0x2c43cf83d31122 0x23d2058c0850d72))))) (q (q (q (q (w 0x4f604286b9025a 0x3d40b5c0410b6d 0xd341db83f50616 0x113422d8a550826) (w 0x2c409686c51122 0x5b609e80850d72 0x1acc05885570d89 0x2dc4bc81ca83c3)) (q (w 0xfc12a87e3126a 0xc7c0ec403f901a 0x2a0c06b834c83b3 0x239c0ec88df082a) (w 0x78401f88d704ba 0x3c418580f500be 0x108409e812d1122 0xedc04286b902da))) (q (q (w 0x248a01fc0b10d8a 0x1b12058c93f00ee 0x35e01f86b70aaa 0x104c0f9890512ed) (w 0x4b45c58301082a 0x158415e874f1302 0x5b62118916827b 0x1ae20ecc445121d)) (q (w 0x35e06b8085027a 0x1e4c0f4820b0d1d 0xd3430c81010402 0x5b420a81150232) (w 0xb7c462879483c3 0x117c52383690ede 0x24140b681e10b72 0x78609686850ac2)))) (q (q (q (w 0x244459680e30121 0x1b1408c89190402 0x1ae4342827f03c2 0x35c05988a9010a) (w 0xdfc01f86b703b2 0x155435b40919652 0x104c30c41d9807e 0x1b143a78793082a)) (q (w 0xdfc04882b303b2 0x21435c812d1652 0x7860d8866a8123 0xc040478229013e) (w 0xc431c80210566 0xc44189837906e6 0x1a140488919060e 0x2cc04286b9025a))) (q (q (w 0x23e01f86b701ae 0x1ae448c83070361 0x23c098866b010a 0x78435c408f81ae) (w 0x38c31b4091810a 0x24409880570c72 0x111408183e3060e 0x1adc059808f06b2)) (q (w 0x23e06b88a9007e 0x21435c855d0741 0xfc35b808f0d86 0x149201fc1d90d8a) (w 0xaec11b826903ee 0x23e0238a66810b 0x46203ac3b900e9 0x148a048c0770186)))))) (q (q (q (q (q (w 0x290425e40d7874e 0xbf20ecc4ef0a52 0x83425e41e1843e 0x13ec3af421f918a) (w 0x1e8c021874c84bb 0xc041078c1686b3 0x16121b9c12d0a5e 0x1c221bcc59d059e)) (q (w 0x1104604437f8092 0x19cc09a86ac872b 0x1243828709114a 0xe863ae859d0b32) (w 0x223c204856912f1 0x5644f4870905ba 0x23c43be81c1097e 0x25d42398331089e))) (q (q (w 0x2cec3f0415984aa 0x1d3444785b3187e 0x1d9c05b8a0c876f 0xb7416b870912f2) (w 0xcc40ac830d076e 0x95423981bb12ea 0x1f8a0acc74b0742 0xee634a87a712f6)) (q (w 0x1c121eec3590395 0x160425f859d171a 0x1e9c1ac81cb0b06 0xad43b3870905ba) (w 0xf7e12a83310566 0xb741068359076d 0xee42a987091052 0x222c1ef826b0172)))) (q (q (q (w 0x9540d5828102b2 0x56602483a10e96 0xe860368a8f0ef1 0x24bc27684df0a7d) (w 0x2e5c20f82dd0b26 0xf2c4d88bb70e12 0x19cc2ce890b026a 0x8a411d82390e0a)) (q (w 0xa6c01f874b0742 0x566024828102b2 0x8e64c585b30b79 0x1ec202bc0c500ad) (w 0xe86388872f025a 0xd7c0ef82df14a1 0x1ed427789c7108a 0x2b4433d43b78ac2))) (q (q (w 0x10b41c543b98c3a 0xfa1c5c38309f2 0x21b453043df928e 0x95c12c814d1186) (w 0xfe6135826f0a9a 0xd1419f801d02d5 0x5ae16e86ce803b 0xcfe06680d10b4d)) (q (w 0x8e21fdc04510f9 0x231449544098f52 0x18641a687930d1e 0x158409783b302da) (w 0x59e0b3803e825f 0x1e8a1c1c3831441 0xa8448e40ad815a 0x11242228a6a886f))))) (q (q (q (q (w 0x11ae1c6892688d3 0x15243ee846d954e 0x137e5cd86fe88e3 0x67a28fc2df16e9) (w 0x9f4175891101c2 0x1aa449c83e107c6 0x4b433a419f9152 0x14fe03e8aec8a4b)) (q (w 0x23c21a4c349085d 0x19b22b8c4cd034e 0x163c39b84fb09f2 0x13841bc45858ac2) (w 0x22a432586ac86f3 0x160a1bcc12706f2 0x20fc049885b09c6 0x38416788a91002))) (q (q (w 0x2562049c6ad05ce 0x21d413f8115005e 0xbe04982cf0d12 0xde4017859d0eb9) (w 0x188434a402f824e 0x4402a80490032 0x4a40178015001a 0x3fc05e8114805f)) (q (w 0x2f645481148127 0xde607088070025 0x1f41bc830307c5 0x2f408188a90232) (w 0x462049c0930122 0x24c173807b1152 0x42c148811c8127 0x1f3c173808b077e)))) (q (q (q (w 0xa3c08f40bd8596 0x2f4049411d8246 0x19e2049c127033e 0x22a42ad83e30d0e) (w 0x48e2ad8678817b 0xfc04980bd0ce5 0x132c094819f052e 0xdf418387028127)) (q (w 0xe0a05ecbc306c2 0x100453b828f8636 0x22a405e807d06c2 0x42c04e40bd852e) (w 0x1104046811d00e6 0x71c1b784bf017a 0x22a42d7827f0af2 0x1a5400c85610796))) (q (q (w 0x440a186af0d56 0x132c0498015001a 0x67c14b8557024e 0x24e017812d0252) (w 0x2f647e857f13d5 0x1cc438f83a90e4d 0x7dc05e810b8e66 0x1c72148c1b9036e)) (q (w 0xa440e380bd0296 0x2f608581b70372 0x2f438284eb0e0d 0x1b6c181803b0216) (w 0x1641f183070626 0x156c04f809d0452 0x8408d82b30416 0x216c03e814112a2)))))))) (q (q (q (q (q (q (q (w 0xa04237883d083e 0xf844548055007e 0x167c2658127072a 0x67c14b8557005e) (w 0x21c08e40558126 0x216c27281030872 0xe5402a83c70012 0x167c09388a907c2)) (q (w 0x155c017819f0126 0x277c24f81228013 0xbd43a240558bc6 0x11bc20f87370eae) (w 0x49c35280550746 0xfc017867f0b3e 0x1a04049867d052e 0x67c09480090aae))) (q (q (w 0xbe09385368013 0x13bc02ac55b0e19 0xb3c2c140938e22 0x21cc5288604813b) (w 0x1d5c3b682df05ea 0x27438984c90ebe 0x24c0ef86a706d2 0x1c54388823b097e)) (q (w 0xfc09680090aae 0x152049c19f052e 0x1c4411d809310a6 0x155c38a8297007e) (w 0x24e096819f0012 0x1c4a05ec55d0df9 0xb3c122883307b2 0x5dc13f82c50f9e)))) (q (q (q (w 0x22a444c8811028e 0x149434b8297007e 0x242ab87150252 0x42e049812d033e) (w 0x160c13f848d1261 0x1c4c16788a91232 0x49c08582f70e6e 0x242ab8715052e)) (q (w 0x2aea085c12d033e 0x1ec125820904e6 0x1cec07381db09c2 0x1fca08dc697059e) (w 0x40c04380130792 0x248c04881170cc6 0x39c165807b0496 0x42c20f86970166))) (q (q (w 0x49c09485250126 0x2d42048c12d0012 0x1643f9811d17be 0x29ac0dc83c3011a) (w 0x9fc4a88801028e 0x180445482b305f2 0x1c4c04886fd085a 0x49c085841f0236)) (q (w 0x4a42928297007e 0x242ab87150d2e 0x26049812d033e 0x1d52048c0490db9) (w 0x10ec1b040938962 0xa6c466410b886a 0xfc1fe83110216 0x71a085c2811222))))) (q (q (q (q (w 0xc0c31384bf0b5e 0x13944dd86450c92 0x196a08dc5551222 0x1eec18c855d0216) (w 0xfc0368661060e 0xc0c08d84ab0962 0x30cc5fe410b89ca 0xc7c1e2410b8216)) (q (w 0x180208dc8fd0fda 0x71c5c5811b085a 0x158422785af142a 0x19143218363020a) (w 0x42c32a83110092 0xc0c3a3811d8606 0x154c34586608247 0x42c32a81230cb6))) (q (q (w 0xc0c08e86af0b36 0x15fc330411d89ca 0x139425884ab007e 0x47418b4123860e) (w 0x48c4208626823b 0xc0c02486450b5e 0x47608e810b0caa 0x166c18f8b0716c1)) (q (w 0x139408e86af162a 0x42e08586550606 0x16c208ec69901bd 0x232c326842311fa) (w 0xda44c2412389aa 0x4b43bd89730246 0x1df40fb8473020a 0x190c183866111e2)))) (q (q (q (w 0x155408586630c92 0x52e32a85590caa 0x245a0cfc5590ca9 0x17f42ff824590e6) (w 0x1dec2d78301047e 0x7dc1818105025a 0x70447884cd0efa 0x198418381b108e6)) (q (w 0x47408586630c86 0xc1c0a5819f0cc2 0x476321810b0cc6 0x52e46a816d1265) (w 0x1aa20b6c561084e 0x19140d586910e06 0x190c18183070092 0x3545b0419f823a))) (q (q (w 0x11cc0e084ba84e7 0x1640e784af0cc2 0x1abc13988bd01ea 0x7cc10784cd02da) (w 0x1f0c41a87cd0452 0x124322812d0b5e 0x2444183810509ca 0x198c3218303028a)) (q (w 0x67c01f811d0216 0x196c09c8654823b 0x303c25f855b0ab2 0x244408284e517ca) (w 0x42c331811d0606 0x16a41f485b68273 0x187413f80b70172 0x105420982b3069a)))))) (q (q (q (q (q (w 0x158455c85b9038e 0x16bc181416d816a 0x115c46980f4833f 0x187400e85b70b52) (w 0x70420a8413069a 0x67c2bb85450af6 0x198425f80b70172 0xc1c08586630272)) (q (w 0x16414180f4803b 0x128c49e81cf0cb6 0x8a449484ff007e 0x4b43e188350e1e) (w 0x15140e086190cba 0x2a642bb84150826 0x7413f82b30af6 0x51425f848b02da))) (q (q (w 0x47409c8661016a 0x2444181810b0cc6 0xa6a00ec105060e 0x24440b6c27d0aba) (w 0x158c50b890c8383 0x16dc329834d0826 0xeb40e080b70172 0x241c32a831d0646)) (q (w 0x12c401f857f0f76 0x4e4330801d0c4e 0xc1c08284e5016a 0x47423b810b0cc6) (w 0x67c435401d8606 0x241c22b886e833f 0x3dc22b834484e7 0x12c412681cf00b2)))) (q (q (q (w 0x67c139c273007e 0x640a2891109ca 0xc1c08e83030362 0x9ca0cfc10b0cc6) (w 0x16bc2bd4273828a 0xa462588491097e 0x15fc32a88a90381 0x67c1398291007e)) (q (w 0x6c409c80190cc2 0xc0c488830709ca 0x740858663023a 0x42c0968662803b) (w 0x29411c816c8217 0x42c43788af016a 0x155432487bb0646 0x2e741118661007e))) (q (q (w 0x139400e86ab0912 0x4741818911060e 0x4b448983e2803b 0xfc00e8a430cc6) (w 0x290a085c6450446 0x7e4091411d803a 0x117421188948247 0x48c240833d08be)) (q (w 0x11cc3bd89730ad6 0x9340e784af0cc2 0x300407b801900b2 0x5140a1810509ca) (w 0x192408e8663025a 0x1a34321810b0a2a 0x743fc8645003a 0x1912085c6450446))))) (q (q (q (q (w 0x7448c411d8092 0x2dc20486488273 0x252443786610cce 0x125c01f8b0d028e) (w 0x74272809309b2 0x250c19e845c8127 0x15ac0918b3b11e2 0x48e239877b12e6)) (q (w 0x2c9c0d7855b0cb5 0xacc49286490246 0x3dc078803d06e6 0xd7408280930c86) (w 0x198c272812d06a2 0x1fe408e86551486 0x191408583570272 0x39406e403d803a))) (q (q (w 0x37621e84688127 0x132085c1290a49 0x314286404d8b36 0x4761a78516818b) (w 0x1f2a091c1350729 0x541c441458262 0x67e108821e82db 0x1e420d7c4f710bd)) (q (w 0x15845c541c1857a 0x2c600680b0843f 0xe2a111c1311039 0x131c2904273864a) (w 0xb2e23984848523 0xf5a0eec56d03b9 0x19a450f43038696 0x91e123803e8627)))) (q (q (q (w 0xfa124c249007d 0x12c401f416182c2 0xcf6256803e864b 0xfa1a5c4af007d) (w 0x90c01f424d849a 0x906120803e8487 0xfa038c071007d 0x59401f406f80de)) (q (w 0xa5e14b803e82cb 0xfa0c9c193007d 0x65c01f4195832a 0x66e0cd803e832f) (w 0xfa0b4c169007d 0x73401f41998332 0xfe0e7803e839b 0x5ba0b8c1ab02e1))) (q (q (w 0x6ac14d416f8356 0xa6e0d584b6839f 0xa72039c1ab00e5 0x2ec17e41ab8356) (w 0x257c0e340bb85fe 0xb84324429d8582 0xf43f183970aaa 0x157432d825502fe)) (q (w 0x139419284ab0cc2 0x5bc48c42e18272 0x7409284950406 0x80e170835706ba) (w 0xc121a7c1670929 0x49424a84bf028e 0xd3c01e835706ba 0x496101801d05c2))))))) (q (q (q (q (q (q (w 0x181a101c3250929 0x14bc180820f14da 0x4b415e817503d6 0x5d60a3803d0f32) (w 0x740ba81250865 0x4962c381430cc6 0x1fea0a1c7f904dd 0x125c25f85770a92)) (q (w 0x11e20a1c143028e 0x8945478a6d0086 0x5d6036814f0ffa 0xf409e85550c91) (w 0x2d437682d2844b 0x198c1fe801d07ca 0x89601e82bd044a 0x192410f8ba113d9))) (q (q (w 0xdbc00c82571216 0x3004135826f03ee 0x41415e87bd0382 0x89432a803d09ca) (w 0xaf400e814285a7 0xdbc08d42e1807a 0x1d3c10f81c7142a 0x190c22186490ac2)) (q (w 0x414237841f05c2 0x89432a803d057a 0x2a7c2e58a6c8237 0x2154288864300b6) (w 0x640a180690252 0x139408283a30796 0xb4c05b80b9003a 0x89432a803d057a)))) (q (q (q (w 0x43c2c286ce8033 0xaf43a781c706de 0x2264192848e85c3 0x28540fb81f30c86) (w 0x12fc1b7875305c2 0x19242b0874f038e 0x4cc00c811b0b36 0x7427282d3057a)) (q (w 0x89432a844f007a 0x24a44b383468033 0x1ad405b85b30b5a 0x17ac2dd898b0ca6) (w 0x105437b411b857a 0x16dc2fe8347047e 0x2e405b83530b5a 0x4b415e8245182e))) (q (q (w 0x19820f9cab7041e 0x190c0f982cb0aa6 0x24d4107811b0406 0x1ec43248125156e) (w 0xf4082812d027a 0x64331801d09ca 0x20200cc2250caa 0x85c238401d918a)) (q (w 0x206143828b04b6 0x197a082c0190271 0x12ec3ea83d30fea 0x20208dc969063e) (w 0x158416e8aa7142a 0x93409b88568103 0x295a09cc077024b 0x80e023831f11c2))))) (q (q (q (q (w 0x9340cd834b007d 0x8961f081048337 0x28c04f808700e2 0x2c0394245826a) (w 0xa408081128017 0x21c09a800b007a 0x2e355808b03d2 0x95c4368a7f009d)) (q (w 0x1ff40a7854f04b2 0x125c159871d101e 0x29d40f587070412 0xac01680290192) (w 0x28c02c82810036 0x28c122800b044a 0x2e09a809f010e 0x1dba00dc3250a79))) (q (q (w 0x105421484510a52 0x13e43a840298ac2 0x92412181e88057 0x136c1888492805b) (w 0x1ce308805c807b 0x130a04fc4f101ad 0x16dc30e8611074e 0x326032805f0b52)) (q (w 0x35e38381c70e11 0x3544d2849d0fc5 0x77424b42258a96 0x70c33283070e3e) (w 0x1c398831f0afe 0x9161e9855083bb 0x20e1f380831115 0x9ac124c02302b9)))) (q (q (q (w 0x17bc15c825714da 0x130418942878bb6 0xb8615d89f485a7 0x9645608043009d) (w 0x53c53885f901e6 0x2262182c7fd00da 0xc460a787110476 0x106020804501e5)) (q (w 0x1f9a189c2b304ed 0x72a1a3c33d02d2 0x1243894351842e 0xd761b38a2c86af) (w 0x9f21b0c36515a1 0x1d243b9436382ce 0x2b459c437385ba 0xd6417d888d12ea))) (q (q (w 0x2b616d8255035a 0xde601380250eb1 0xfc21bec2b90339 0xd321c1c3f3070e) (w 0x2a8c2638a6d114e 0x8cc28085228713 0x184306830e8467 0x131c1c4861d0002)) (q (w 0x17ec2ba40618982 0xe2e5038389898e 0x29da1cac36f13d9 0x1bc4ad4397875e) (w 0x97616f825c8753 0x1600280b70d45 0x1a7a1dfc9690b51 0x163c3a887570e1e)))))) (q (q (q (q (q (w 0xf162b084731046 0x1cea1e4c42707d5 0x46a1ebc7130aaa 0x25bc174834302c6) (w 0xf66239831f0966 0xfa63928ab50dd1 0x5c009800f0209 0x4e1fe8262801f)) (q (w 0x153c1e9873f1335 0x58413c40178e6a 0xfae2d98bf484f3 0xc7c21085fb1129) (w 0xfce212899110c2 0x9e614b82cd04f1 0x9d2166c54d1721 0x93e18f824f12d2))) (q (q (w 0xfaa13ac1ef0e31 0x177432743eb911e 0x274c21f440982ba 0x213a212c9750843) (w 0x2b5c36c4405880a 0xbf416b8b1d0daa 0x10ce3cc82bd126a 0x25aa21ac3930e49)) (q (w 0x1bec0e044098812 0x10f6046800e8877 0x299a228cb9b02b1 0x1dac4334457842e) (w 0x1b5c078445d86f2 0xb5c11b882c88d3 0x95429788350dda 0x11c609683b116ca)))) (q (q (q (w 0x11e61be89ed0381 0x181c2b2840914d9 0x8fc1d984790172 0xbf410782870bfa) (w 0xaf40968935106a 0x102628e8bd0850f 0xdf413581e30c0d 0x11e620a886883c7)) (q (w 0x26c10483750799 0x91c04dc07b0146 0x11741da8bae8413 0x1ec12380a286eb) (w 0x16cc2be40a38262 0x130412443cd82e6 0xe3c5738a6d06fa 0xa9449a822f0bc2))) (q (q (w 0x92615e812d106a 0x12162f38b690b59 0x12263698a831321 0xbbc0458241044d) (w 0x2772177c50f032e 0x309417e448b86ee 0x234c43e448d85fe 0x124e27189e8891f)) (q (w 0x125e061885904fd 0x28d224ec0091109 0x239419f80eb0bb2 0x12b615a877e867f) (w 0x57a119c5270465 0x2ba410d82130c26 0x63415f85e10d1e 0x1e540968835054a))))) (q (q (q (q (w 0xd741f8415f8476 0x158c5018bb10af6 0xafc3da84c90a8e 0x1cac218418d8476) (w 0x18c5748a268437 0x86c17a887e86bb 0xb5c11d80fd155a 0x3540c68b1d0c5e)) (q (w 0x28cc28581b681fb 0x3540c68b1d01fa 0xd7411e823b06ba 0x3f606a823b031a) (w 0x6361c082bf0939 0x230210dc957001d 0xaf40e4423d8572 0x1b1a0e4c2db05ae))) (q (q (w 0x13a400b4381825a 0x10844d3443180da 0x1086096825512ea 0x246224ec0691201) (w 0x104c402895d060e 0x1c427244af8da6 0x142d944b180de 0x22ec04282f3163a)) (q (w 0x2d9416a859509da 0x264420f825507d6 0x22a413f44b7825a 0x2e436a874c899b) (w 0x10443cc882b01d2 0x6226ac7b5057a 0x1bc038811301fe 0x6612689e300fa)))) (q (q (q (w 0x3c082807d0751 0xad4210405780ae 0x44e09683b10dda 0xfa210c1ed1639) (w 0x15a01fc167064a 0x4408244db8262 0x4fa006c015001a 0x4ac5ff401182d2)) (q (w 0x4b40b984b6802b 0xd641ba412b88ba 0x4aa09fc88f0f46 0x3a43a6412b8b4a) (w 0x180c3f1416993e6 0x75c4438a9e896f 0x7260e488ce89c3 0x5f6036817d10dd))) (q (q (w 0x3342d98b1d0919 0x5f445788db0462 0x8c612a873f025a 0x27aa246c1cf0ef1) (w 0xa840fa821310da 0x204444c82ff15d2 0x138e437823b110a 0x1316262836f1141)) (q (w 0x1396482812f0039 0x13a62d680a51721 0x4c44f1843d0141 0x2841e1800e8143) (w 0x164a050c24d13c6 0x164a21ec2e312fa 0x2f8a27fc58d0f92 0xf0c04687f30892))))))))) (q (q (q (q (q (q (q (q (w 0xf0e006813101ca 0xb740d6835917d1 0x4c405041ad957e 0x19bc280c0590143) (w 0x1a02285cc0101ee 0x136a280c0f70a02 0xf0e1f0824d0786 0x1852108c211124d)) (q (w 0x2bda194c32906a6 0x129226dc06f0332 0xcf4248450d8fbe 0x8e63ef82388923) (w 0x12c408280330135 0x2aec08b83a901fe 0x91c16881db0262 0x3a019c00d00f6))) (q (q (w 0x4a04dc3c1078e 0x2684029859d021a 0x43603781048027 0x4cc026859b0435) (w 0x45e1208b4a809b 0x1d6a10dc2c11299 0xc3a123c31d0646 0xc7421742d1804e)) (q (w 0x854520821c8783 0x3441f5421585c6 0x2d3210ec2dd13b2 0x39c22480570482) (w 0x3409888890066 0xb8e44483c28067 0x1e920f4c00d03d1 0x343e743c3801a)))) (q (q (q (w 0xb1e00682c6878f 0xb9a287c00d1271 0x344a042e7801a 0x145e0068b4c8a2b) (w 0x2aea290c00d0f71 0x340734523801a 0x86006802081cf 0x1422111c00d0445)) (q (w 0x340164509801a 0xb61d28640801b 0x45c1e1811103d1 0x5ec0cf81b68223) (w 0x6de211876e82f7 0x19e22980671505 0x1320fdc1fb0fe1 0x2fb4429404d8fa6))) (q (q (w 0x108e11d84ef0342 0x1a72229c0e10209 0x99c2bd4525882a 0x2f0c050452790ca) (w 0x432294c07100ee 0x14a4082453780e2 0x1ec153853a8a53 0x76e0ed824b09ba)) (q (w 0x172125c2170949 0x72c25b42a7808e 0x25f410a44b78be6 0x5cc25b421584aa) (w 0x7b410782d70a77 0xec4180879b05fa 0x1dd444f83dc8b07 0xf7609682dd0f4e))))) (q (q (q (q (w 0x1cc40b98b65096d 0x160c15d82b507ba 0x9aa1eec12d0762 0x102c3f445858fc2) (w 0x147c44f843d1482 0xb842c282b50396 0x275c48f87a706b2 0xf74388871505ba)) (q (w 0x194439842e184aa 0x5cc2d98b3b08e2 0x25d409680b9016e 0x21721eec2550226) (w 0x8c05b897903ee 0x7de12a879b04d6 0x94c2d185810e25 0x121c31e81f70566))) (q (q (w 0xf74388871509de 0x16320fbc2e104aa 0x25c2170c4f50852 0x2284214861706d6) (w 0x218461c899103a2 0x1c8a1b5c12d076a 0x7dc1b583dd8a62 0x102e2ac870886d7)) (q (w 0xdae0fb836b17a5 0xc8c214c05f0685 0x218426289908a63 0x1c12262c12d09de) (w 0x1b9c39780490aba 0xca262c13d098a 0x15741bf403387c2 0x1844148437f8e66)))) (q (q (q (w 0x181c3bb824715ce 0x1ec447c8205041e 0xaf449a8ab70492 0x21844c8840306fe) (w 0x1bac1da8531025a 0x7dc1b584c50e62 0xce019873a841f 0x83c0fb80550dbd)) (q (w 0x276c019867480ab 0x105a1b5c71109de 0x1584422887306be 0xdac38982bd0e9e) (w 0x1c4427781d10c5a 0xce019871286bf 0x21cc17b862f1295 0x271c1db88451702))) (q (q (w 0x19d41af8033057a 0x15427789db0b46 0x83c38886df0e2a 0x14cc44b403383ee) (w 0x1f1403689910f5a 0x2574022832880ab 0x2d41f183070f76 0x116024886f115e)) (q (w 0x6d418a82670285 0x21f401d87df020a 0x2dc4c5806d07ce 0x4f4397414390de) (w 0x8ec398804503ef 0x116019812d02fa 0x1ce202ac12d00a9 0x70c09e871f000e)))))) (q (q (q (q (q (w 0x126414d83b500aa 0x21f20e1c033008a 0xf8c18387bb0646 0x21bc45780b5016e) (w 0x12409681c51316 0x1140e1873103ee 0x3340d640458066 0x156438640cd93b2)) (q (w 0x114389873b035b 0x7de2ae86de8387 0x1c4c0e181c50e76 0x70e01980450e2a) (w 0x5d438583e10285 0x3d44c5886f016e 0x9120a1c6df00da 0x13c30f834d04ca))) (q (q (w 0x1bf41c885bb0bd6 0x2dc0ba816b0286 0x24dc4c5886f01ea 0x1ad2027c06d0ac2) (w 0xaf410f88110086 0x200c03680f30476 0x20420a1c7110ac2 0x6ac11d86cf10a2)) (q (w 0x1c440b586df01ca 0x16cc15381b481cb 0x15e42fb82670c1e 0x258c5ba4175847a) (w 0x2a3453b41b5845a 0x2e405b80e902ea 0x39437e83910286 0x24dc401804f0622)))) (q (q (q (w 0x1b43888561036a 0x25a456c8060809f 0x212c2ae86fd0722 0x13c0e284ef0dbe) (w 0x1c540e18561036a 0xcc03680450e22 0x15542a9888a8067 0xdd41018428808b)) (q (w 0x35405b82890b9e 0x1c1c12a813f16f2 0xed42aa80450dd2 0x1b72022c0330aae) (w 0x9242b685550256 0xca022c033008a 0x1f7a022c0450aae 0x2dc1098a57025a))) (q (q (w 0x35454382890172 0x7ca027c25516f2 0xe8449a828712ca 0xcc2aa87050b0e) (w 0x20c027812d0e5e 0xcc2aa80450e0a 0x13e4458724808b 0xc1c096839f10dd)) (q (w 0x15541ff806190ce 0x396022806d0066 0x16ec45680b7173d 0x4ae4c5886f0da6) (w 0x1c14041872f025a 0xcc2aa804501ca 0xacc1798218808b 0x1c1c22e847107d6))))) (q (q (q (q (w 0xed429885550dba 0x11401983f30aae 0x1bcc38240e5825a 0x396019855501ca) (w 0x1d442a685730f19 0x13c44c9809f0c4a 0x1eb42098805063a 0xed429886d31322)) (q (w 0x17204fc705025a 0x12ec30683bf0fd6 0x1b4c47a89a30c3a 0x27c096824f063e) (w 0xcc2aa858701ca 0x154382409f808a 0x1f1439740558aaa 0x15602a8049063e))) (q (q (w 0x18603680610e09 0x178c1d684550861 0x154030831f0256 0x15541ff8045013e) (w 0xd4c2e640458066 0x9545bc80d502e6 0xebc1e98a2c80ab 0xd0c4d283f5074e)) (q (w 0x3bc3f182130406 0x2de406a8a87016e 0x1c342a9803280c3 0x354271409f808a) (w 0x21bc2dd80f5016e 0x3962aa806d0dfa 0x4ae18d83a70bc5 0x264c1e983890699)))) (q (q (q (w 0x8944d287770cca 0xc7c0b980d50e82 0x2b9c20482ac827f 0xb9417e860704ae) (w 0x4fc15e87b1126a 0x25a439d87130b0e 0x1c442aa86fd063e 0xf4c401838a827f)) (q (w 0x269439e86651326 0xc7c06a8a87044a 0xc7c5f7873c8287 0x6d626d810482eb) (w 0x32c4318333018a 0x1f4c1f082ed02ea 0xffc09f81270b4a 0xc7c40b86750932))) (q (q (w 0x1c4c04f81430dbe 0xcc2aa86fd0e76 0x62a062c0450e22 0x4fe470884307a6) (w 0xebc09f80e902a5 0x4ac2f183070e16 0x39414d857f05a6 0x27c24c831f018a)) (q (w 0x1c4437e873b0e26 0xcc2aa83ff008a 0x1162ac887a8067 0xfac13a82a1096d) (w 0x5cc1d88b650b06 0xe8c5fe409f808a 0x1d3204fc09f018b 0x1bb41a282f501da))))))) (q (q (q (q (q (q (w 0x268452180b5060e 0xcc06280450066 0x87204fc033013e 0x14fc00740c58762) (w 0x136c281832f0136 0x32c1598145010e 0x39609980f1040a 0x45c01d80770ca9)) (q (w 0x2e405b85230b66 0xf8425880e5016a 0x1d433980c50dba 0xa3201dc1d10266) (w 0x147c10a843d0ace 0x11dc021888f12c2 0x5643c482dd13b2 0x396383844f04aa))) (q (q (w 0x24c05f80770221 0x26c051852101c2 0x3861f084b10f42 0x28c0888aed017d) (w 0x10e4007809b00fa 0xf8425880e10882 0x4a433980e50dba 0x1c1c380803b024e)) (q (w 0xee019809f0e12 0x1c24066855b0db9 0x22640a683930ab2 0x27e019803b0476) (w 0x22640a680cd0c7d 0xec04f87330476 0xff409982628077 0x1d5a04fc56d0b3e)))) (q (q (q (w 0x14741c78879140a 0x87c3a7860f0522 0x2e044c087b1120a 0x2fe2b08803057a) (w 0x13aa066c09f0e12 0x105c20088730246 0x167c3a786730c5a 0xaf40948b810b8a)) (q (w 0x27c3848561019a 0xcc01d856d089e 0x96441084e88077 0x179c23485a90312) (w 0x19421b85f30bba 0x3dc078820500be 0x2d44d0409f89de 0x812072c09f019b))) (q (q (w 0x13bc07281e5019a 0xebc1e8878281cb 0x76416f851f074e 0x39622780e501db) (w 0x3dc02f80650d45 0x9c4490826e8223 0x13bc0f280cd022f 0x32c4038512829b)) (q (w 0x90417581931066 0x2dc2d4852301ea 0x126404f85f3016a 0x2f2a04fc44f01da) (w 0x1b74339809f03ca 0x1c1c06281df13b6 0xec277803301ca 0x6a42b383c0813f))))) (q (q (q (q (w 0x31627782dd154e 0x23e250808f0945 0x151413582f50e85 0x18bc062808f0a9a) (w 0x13bc0ef84ff0bee 0x33422780ed018b 0x1e1402e40cb829a 0x2dc07785b30646)) (q (w 0x17dc30780c50172 0x382062c4ef03be 0x20a42a4881b083e 0x3140f28085046e) (w 0x32c38381290ce6 0x13bc019844f01da 0x21604f81270076 0x109204fc1e5022d))) (q (q (w 0xad42ae86eb04aa 0x3dc078820500ca 0x32e38480cd0e12 0x1a04444878717f9) (w 0x21438480cb0252 0x3d2042c03b0066 0x97406240cb90fa 0x31605f85611006)) (q (w 0x1c2406684110f6d 0xcc2278085018a 0x60425340858076 0x13bc04f40c58646) (w 0x214c1d784d6813f 0x36c404823b13be 0x17dc1c785b50ca6 0x3cc04f86b5086e)))) (q (q (q (w 0x13bc06281c500da 0x2262070c44f01da 0x16cc11d81df17f2 0x3b407080b9016e) (w 0x31627780c5089e 0x1c2411d8a950f6d 0x1b401d8033018a 0xaf41fc403b810a)) (q (w 0x155c36e40858436 0xea070c1c9018b 0x2e41e640e58aa6 0xe5c29540ed816e) (w 0xbdc2b1856f1762 0xb6c4bf80ed09aa 0x2e412a81690f32 0x1dc04940ed857a))) (q (q (w 0x12c405185210096 0x26c07686dd07c2 0x155422780750ce6 0x1554072870081db) (w 0x1bb406240e58076 0x155438387670566 0x8bc28e808e822f 0x13242a681e30baa)) (q (w 0xaf420881c104d6 0x21408b837d0b0e 0x39401d8033022e 0x1e8404d846e810b) (w 0x19cc09b85990886 0x1c1c4f484bf108e 0x2d407640e58aaa 0x1f4c22180e50ada)))))) (q (q (q (q (q (w 0x155407280e10266 0xee019803b010a 0x2de4042c55b0dd1 0xec04183e7009e) (w 0x179c61685ac81c3 0x1242e3873281cb 0x45e024873281db 0x147c21b842314cd)) (q (w 0x2f442a6854504d6 0xe44338809f1092 0x3b408b84ef1772 0xd1204fc03b01c2) (w 0x105c52585a90a36 0x183c31685f305a2 0x132415e8b81043e 0x1c7a070c4c70982))) (q (q (w 0x51c07087270922 0x9bc25f84c104b2 0xaf40e087bd04d6 0x1752070c37d089e) (w 0x17cc57e88110426 0x1c8407980cf01ca 0x1b4076c21b1522 0x1cd2070c37d01c2)) (q (w 0x153c4c98671145a 0x9ac26385e90a9a 0xc7c15e81c10f7a 0x113c04f80e1029b) (w 0x21204fc03b0066 0xf9c041804f123e 0x38601d8117010b 0x20543bb80eb00e5)))) (q (q (q (w 0xc7c2778bb917a2 0x2e401d811701c2 0x2b0c1a04073813e 0x24dc070c18b0c3a) (w 0x17143a9874e82a7 0x158415e8b81017e 0x1560308054817f 0x29dc18d83a70685)) (q (w 0x131c1194061899e 0x54c0708565075e 0x18d20bac12b00da 0x158c20b80610b52) (w 0x130441583091662 0xfc2030c2bd131a 0x5d407483d310e6 0x18438f8491110a))) (q (q (w 0x1e2c34081371072 0x2fc0038727057a 0x2e405a8033089e 0x27c039856d016e) (w 0x3240a940bf8076 0xe445dc8ad90c66 0x6d2064c31f0ac2 0x48c0088333037e)) (q (w 0x1c7c1f0859f0962 0x1bac1f384990ada 0x324340844f0286 0x149a0a1c31f102e) (w 0x13044db896f06aa 0x1720a9c31f08e6 0x1b40ee81818d42 0x1a0409b81530286))))) (q (q (q (q (w 0x2fc18f88170192 0x2d405c80b700e6 0xec019844f013e 0x27e2a9804e80e7) (w 0x2fe01d807307ce 0x28c0088bbf0a41 0x1f4c1f0809b0962 0x1c7404b86e90886)) (q (w 0x3260248587089e 0xad407980d314cd 0x25c5718ba10966 0x11cc4ff883709e6) (w 0x19fc2c3844f0192 0x326024831f102e 0x1264064855707d1 0x1cc0248033017e))) (q (q (w 0xaec25640c98076 0x4a43c589db0df2 0x12c03b8bbe8287 0x26c25880a30a42) (w 0x4dc22187d307c2 0x161c22780970dd2 0x3a409f41538092 0xebc11d817d151e)) (q (w 0x1b42bf812b0bc6 0xc7c40b867f02a6 0xcc06480b5017e 0x2fe01d80730092) (w 0x32637184910dc1 0x1242095cc010cf1 0x9bc25f8677028e 0x4fe15e81c11802)))) (q (q (q (w 0x4ac09f84c10381 0x4422985208257 0xf8404d84b10146 0x4638b84430fa6) (w 0x2de437181c10982 0x13040a380c88147 0xaf40e0826f097e 0x2de409580a30ab6)) (q (w 0x2fc039803b0066 0x4ae0a1866e8147 0x4ac2ad81430cf1 0x4ae227858700aa) (w 0x15409fc5530dc5 0x4202ac44f0b0e 0x1542a9844f00c2 0xcc05180b70256))) (q (q (w 0x4605f803b00e6 0x156036837d01d9 0xfc42a8894f0c3d 0x5d42b183d310e6) (w 0x2264547826704ca 0x8ec05b80b900da 0x1cc2c3801100aa 0x29da008c0bf0076)) (q (w 0x21cc3e884f10712 0x1cf442188150cca 0x3ac0c04055863e 0x53405c805500e7) (w 0xc7c4b482bd00c2 0x2fc01d8033089e 0x156439140118022 0x87c29c403b8022)))))))) (q (q (q (q (q (q (w 0x51c248871b1742 0x70413786e7097e 0x1cbc15e872316f2 0x11fc1a040558092) (w 0x17c24889810e36 0x80c52b88390cca 0x1f8c05681470266 0xaf439180d50f32)) (q (w 0x2e405a80490e5e 0xec3828055016e 0x105a02ac0330022 0x8f431d847b07a6) (w 0x253c12b8a6d153e 0x1a45da805b099e 0xf72030c2bd0252 0x259a02ac01100aa))) (q (q (w 0x23743bb823d0ca6 0x193a051ca910da2 0xdbc26980cf01ca 0x2bcc0e080f3060a) (w 0x28c03687210f7a 0x43c1b78752815b 0x1b3c3a7829d038e 0x68c58d40bf857a)) (q (w 0x98404681fa81cb 0x1e46178077001e 0xbb404d80e5020a 0x20e405f87310fa6) (w 0xf8433e80ad016a 0x6ac15e85110266 0x15403680a30dce 0xec38280490e5e)))) (q (q (q (w 0x44019844f0e46 0x19f444482928077 0xcc38280cd1802 0x228c3af40558022) (w 0x18cc39488230ede 0xdf418f827315b2 0x8f450d83c480f3 0x1fd453b80e10a9e)) (q (w 0x18741a680b9077e 0x9cc56c863300f2 0x2bfa046c969063e 0x1cbc0468731012e) (w 0xcc22780550092 0x1c32008c03b0022 0x14433a403380a2 0x7340bb87888077))) (q (q (w 0x51c600803b049a 0x1561a582550eb2 0x5cc3ba889f14ad 0x95404a810b0f12) (w 0x222400c800e811b 0xd645d98522812b 0x1443c482dd0e26 0x2e405b808d0076)) (q (w 0xcc14c8055016a 0x142a019c2550022 0x25201dc12d1112 0x6c433781310656) (w 0xec05a83e3060e 0xcc36f86dd0dc6 0x114438340338022 0xec2ac84348077))))) (q (q (q (q (w 0x73202ac0110066 0x4c374408d849a 0x4401980550dba 0x1c9c2aa87008067) (w 0x256600850080ab 0x1e8c3ca820d1675 0x2dc2d98b1d0a5e 0xec41988889012a)) (q (w 0x175c096871f02e6 0x155438a80070e66 0x154c384409584aa 0x1baa04ac055012a) (w 0x254056c6dd0aaa 0x2fe3108680812b 0x155439980cd1802 0x25405680cd8076))) (q (q (w 0x112019c0110066 0xfec1a040958502 0x25401940e181ea 0x2542ad804e812b) (w 0x1640cd40338066 0x25600a80f70d02 0x1c1a072c11d001d 0xca075c7330aaa)) (q (w 0x154c39940ed810a 0x4ae1f3804f023b 0x20c02780ed0239 0x1b8a019c03307ce) (w 0x382076c0330462 0x14cc30780b7061e 0x4b42de886f1316 0x8e208ec47700da)))) (q (q (q (w 0x1ff40a78809025a 0x3b4140811d0e2e 0x10d438640ed8066 0x22ca076c0ed023b) (w 0x20243fe806d1316 0x3b20a1c12d029e 0x7fc4cb414d8ab2 0x175c586803702de)) (q (w 0x8c40a1403789b2 0x53439d80370dfe 0xde07680330022 0x8a428388330ce5) (w 0x2a3c28b82c900d6 0xec37f86dd029e 0xdc2ce85591736 0xcc036801101da))) (q (q (w 0x156402a40379156 0x8c4062406b806e 0xcc035873b0e12 0x1c22019c03701d6) (w 0xcc2ac803b018a 0xce008803700aa 0xf2c091883d01c9 0x4ac0428032806f)) (q (w 0x14ea019c0330106 0x5ac019406b8762 0x216341847a8107 0x31632c89450561) (w 0x11604180450db9 0x16a460b80410681 0x17cc4f6825908fe 0x87c394826b04de)))))) (q (q (q (q (q (w 0x1d3c2b0898106de 0x156c3804041857a 0x116022855d0107 0x207a072c37d0081) (w 0x3a42a78a8d14f6 0x1d4c08789350bea 0xdbc36782d90082 0x15844c082bd0e9e)) (q (w 0x4428c8045027a 0xb6c03540418066 0x20d40f68ab705ae 0x11609682bd0f32) (w 0x1ae37e85550e29 0x10402a85530815 0x253c03386f481db 0x42430e80b9016e))) (q (q (w 0x1b4c48a8067869a 0x1c3409689a311ea 0x19c04a4109857a 0x1c47a86d30dd6) (w 0x1c5409680451346 0x4242a98109057a 0x3b402080330022 0x136221804c808b)) (q (w 0x23434040678e4e 0x1f8c14c8bb502ee 0x104008828101aa 0x14dc0cd408d81da) (w 0x16c0308326812b 0x21543f580b701a6 0x1a46008129176a 0x1bac1f080950d02)))) (q (q (q (w 0xaf428c8007011a 0x114033834b089e 0x4402080ed0066 0x4402280670aa6) (w 0x19c08440458082 0x3b402280a30a86 0x4428c80330082 0x10612a884c8067)) (q (w 0x8f4209808509c1 0x11612b8a6d153e 0x91c26984130ae9 0x129c41086d30c9e) (w 0x25f40748603097a 0x2e44bc86d90306 0x2cda02dc255016e 0x1141d2802d0a62))) (q (q (w 0x29b454f823d06de 0x95405b805b0572 0xd341c284c2805b 0x91c3bb84a10c22) (w 0x158c20a81550376 0x17d450d879b0a8a 0xb612a802d0582 0x127c1de834909fd)) (q (w 0xde41a28341063a 0x18ac31784690b52 0x2cec08985f312f2 0x1e9c44781f5056a) (w 0x121c16e87590dda 0x1e52022cc0104aa 0x8fc239882110ee 0x299c2ee85fd1722))))) (q (q (w 0x1e5202dc5f30bde 0x16a030c19f05be 0x21f415a82590156 0x3c40228c010222) (w 0x3dc032805f13a6 0x234a02dc061025a 0x36c0008903059a 0x19e2ee85a901e6)) (q (w 0x4433a82e30dbd 0xacc31f8053010b 0x19c001800500a7 0x442fb85f30b6a) (w 0xbea001c0331802 0x30040cf82df00a6 0x4428c805b008a 0x58066)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,292663440533266009943266488995129416024084),(2,532352604862666151671055581204),(3,17047003262),(4,12281348129),(5,5111724357823105387131234514206844),(6,132503634845736),(7,14631420108),(8,1966133),(9,139104395993303),(10,6509723665),(11,31133308234818612279812137),(12,72845344517508942663163944),(13,72846562344935913623519272),(14,314473646348316744244521140240),(16,95668250181684),(20,2576175538829316989266697464004652),(21,572013784303525958),(22,2535578530158677638941792796999701),(23,1153045214563803169),(24,125356943343668),(25,835637),(26,1769605),(27,9445818460258449498257),(28,7231862348606625349765),(29,8892344071100228616247),(30,1085495068914720932),(31,72846230033291969760231464),(32,31131979925116371207553045),(34,38387527307355031547060244),(36,2072663),(37,9297933720256385220661),(38,17114734817),(39,126458199507046),(40,572013234279079976),(42,126452293746774),(43,65894058020277163503263784),(45,314470623701901975071848988692),(46,1459221259547115524),(48,69825901371439),(53,123153758814294),(55,79723788034088),(56,79723788017704),(57,3689740666393942204420),(58,10738343953),(60,4686036001306335158292),(63,37480279499793302372859936),(64,38388006963242143821783062),(65,117660025929814),(66,67707778430746183489355792),(68,62870636662092568298848391),(71,272377942098461814094416937000),(72,139102583701558),(73,100615448461398),(75,567510184340676663),(76,9335137981520325779596),(77,123709689569425),(78,16980475956),(79,140202094854246),(80,1085487366695616552),(83,1044962115666501687),(84,3505268729207736336405),(86,100064014549046),(87,4058747614811174461495),(88,77077913263409231419187252),(89,14429610036),(93,34088551710742),(94,123157584019542),(95,76776124683521469310812176),(96,1134989028707237940),(97,10000310324),(98,980486899010303955421402611788),(99,38388006891177951707627582),(100,71333338710752372277559336),(101,25993897514199572105183236),(102,8892344022721716994103),(107,9372081014205542219836),(108,6509895700),(110,122609976574048),(111,1026874047126208553),(112,25994414122120525027278852),(114,572025879669415956),(115,999917327058567313),(117,138546921832534),(126,38085775512838786681069609),(130,9798992004),(133,15033565217),(134,657605269384101928),(135,222109872152620),(137,463924091624529940),(139,139646433460311),(141,311994743623349229471994052612),(142,126452159529056),(144,140204713058509),(145,140752589545617),(146,8892344033168151609384),(151,572025878662987793),(156,8892344033167883149352),(157,138554573168781),(158,69827377766453),(159,140199947190326),(160,1013422626436186257),(162,103363824894065),(165,2576175541549400078886664677982240),(171,486444291670253573),(172,1139536065151549495),(173,10773132750418941878276),(174,10773348923201055662084),(175,4612194978517433614377),(176,95118829191208),(177,56630687965263),(178,90718635196456),(179,125905154768936),(180,562984041973194773),(182,9408839364679943987252),(184,1026915284114505769),(185,3691249671),(189,572013780679335944),(196,10846928735012546469894),(198,824227458869207081),(199,4685981961960171429943),(200,68722496970784),(201,100617059360808),(202,96218475716648),(203,127005338427432),(204,100616522227752),(206,32989308690452),(207,69825900978223),(208,572019281995980887),(210,572013783363805225),(211,68727664648261),(214,123159731552352),(215,38388006967750691788636218),(216,6510116881),(219,314466089934844941142948429868),(222,4685981960860659916841),(226,572013781216305193),(227,69827377856572),(228,68723168157737),(229,30829748429675369062522886),(231,12416630825),(233,311994743918447590107106361362),(237,5192925804921125558695574080061585),(239,8523726907),(240,4161118240),(243,572019281995743291),(244,12483674284),(251,123159731503158),(252,7315234848),(258,387342556859727892),(259,138554371768461),(260,4868332958839897586125879383228456),(264,33854018585804027250221100),(271,69827377463343),(272,72846599139315178533879943),(273,1148513572424392756),(274,463925193283657781),(282,4026900497),(288,97318524297256),(289,132503030849576),(291,3800434644936837996565),(293,499956190064197679),(294,132503030603816),(296,572019281593294880),(297,572025879736934455),(302,69827377815599),(303,14499402080404399087634),(313,572025879065714767),(315,846777896022474804),(316,1139511322648936488),(317,103366442254388),(318,101166076821556),(319,103365100077108),(323,311998672964299872239903744040),(327,666602572228517967),(331,101717106917416),(335,3020234788),(337,33539064520726),(338,15053106176229332672544),(341,255046175609776619139333505028),(343,69825498636343),(344,110621398517234025747955790),(353,4575067281746565644332),(354,102815344263220),(355,139100905914420),(357,56631627087879),(359,16980090932),(368,572024230469443663),(370,56629546836000),(371,12819292332),(372,6778568709),(375,1148544910317723688),(376,572025879736918108),(385,314474553042879636692636508204),(386,3726485526409218695188),(389,2147663877),(393,828752501322260532),(395,125358017388676),(402,132506789388328),(406,572025878931587117),(410,38388006886672702141603886),(411,423386199232225349),(414,128108608659496),(415,30225174866423560580292629),(419,127008962027560),(421,132506789404712),(422,224306412503116),(423,1044961020785098792),(424,33551454891329966674599942),(425,216057591799814),(427,123153624596567),(428,34088551882759),(429,56628540153892),(430,391843407372558341),(432,33853465129440271045009424),(433,1031425479670136872),(438,2576175533691308446406931156402222),(441,572025878998384695),(445,572025878663061551),(446,68723436593172),(448,53332152868905),(449,47834259382294),(458,33853944789828779494457388),(460,53332153065494),(461,1144045712428294318),(462,1013422079700615318),(468,6493974569610130808872),(469,572010484829118496),(473,563003284902903825),(475,572025879736934487),(476,277328795487595776311523065872),(477,4575283472122811891761),(481,16980091054),(483,12685000756),(484,572013784035155975),(487,15053106167432971141196),(491,140202765942880),(492,38085775508339036284182582),(495,1031427681042202664),(496,1499283),(500,9298194941127789568041),(507,6509740049),(514,53882311630898),(515,572019281996062765),(517,139653479907414),(520,68723168157716),(524,191323345518685),(525,59380405968901),(526,103365100068916),(528,1819488887765344293),(537,309516141690580706306711240708),(541,562982942327283732),(543,255033179546539802133392449540),(550,6308945939),(553,100615448576132),(555,33549831559837081724575750),(556,563017030140936269),(560,47832446869511),(561,463926292795170823),(563,10847149437785720930344),(565,33854018585813373099032620),(566,2576168110887034289502884068704300),(570,216060880781411),(572,563012082338471968),(574,138552894521398),(578,119989651124386389173518340),(579,572013781216280623),(580,14610384318460303433760),(581,1135039063399112893),(582,139100435152937),(583,31133455804254404632264708),(584,1062976521021718568),(585,1148557008570163405),(587,103364831518772),(590,33851730937318615227187209),(599,311998672410875029833604562976),(600,1080944184649654312),(601,463924643527835657),(602,55528357437445),(604,4575229431126910681120),(606,67627347927078),(613,15101255732),(614,12617809972),(621,7305734894393895215144),(623,9335137992516649648214),(626,21104030036377219028752585192215216160),(627,1135039063399170220),(639,4685968442361840410644),(644,1153061708514320556),(646,463924642386804743),(647,12349456436),(650,140199410892852),(657,139099899068561),(658,37782510950185111554211884),(660,72843684256498013764108328),(663,6510067772),(664,6912868359),(665,53331481591816),(666,828762947890700311),(667,80274080735272),(687,34156176249234388490338350),(693,454917444944371744),(696,563017030543646797),(702,1819516375891632160),(703,56630687858729),(706,279256165802983447),(708,463926289976598566),(723,213856219611140),(724,26642366473),(725,216055242866692),(726,218254266122244),(728,213858904293420),(729,222652312633348),(732,69827377856604),(733,47831507533831),(735,234199826416320516),(736,3252501),(737,51132660031496),(739,69825901289527),(740,3252503),(744,3219739),(753,5369282601),(755,3252519),(756,51133398310982),(757,1842020079907446816),(758,3350823),(759,216057927548972),(760,14646976032994075500562),(761,217707194990636),(762,563017027187785773),(763,222105241501740),(768,4686035997458581536828),(772,123159663869974),(773,69826370789398),(775,3318085),(780,222657145061452),(781,1967626491485306554722645574828038),(782,217709342736460),(785,1148557009375445044),(788,56630687752199),(789,3318097),(791,3318111),(792,2576175538829280073252304631316526),(793,69827377602630),(798,69826370822199),(799,138546787303478),(803,15052975561944064507982),(808,69825498415159),(839,224858516987950),(841,68726255394893),(858,18135842856281025699545094),(863,37782510954677715259981856),(867,47832447131680),(869,2576145821316349534419402820206596),(870,1918646052142645919750),(873,68725986926624),(876,255033179546553311831286497284),(882,103366442131508),(886,32989040254996),(887,68727060865041),(888,250093509938992619872183500836),(889,131949717749847),(918,7583809553),(923,69827377741886),(925,139103255052384),(926,56631157776406),(927,29140413915141),(928,47832447057940),(932,572025879736582199),(933,139103523487844),(935,69827377725500),(940,30240126828564),(942,17181941812),(943,69827377872958),(944,37936372719621),(945,68727664525357),(946,572025879535558743),(947,140204712927420),(948,2875675),(950,572025879736737840),(951,3320765255823988736044),(952,103366442246196),(953,4686036006255144190012),(954,69822679744544),(955,224853684822022),(957,56631627210784),(958,56631627382820),(960,69825498669118),(965,7583793169),(967,33854018585810625662386222),(970,6510067760),(971,19042574141505591390339090),(973,32989040255012),(974,563012082606768164),(981,8855464076159572877366),(982,62128917282848),(986,68727664943149),(989,4698177577),(990,68725651185684),(991,38387896282777701094899756),(992,69827377618952),(995,127558718095429),(998,563009333827764284),(1001,2089179),(1003,101166680801332),(1005,572019281995685910),(1009,30240126844950),(1015,12617777299),(1019,139648782286864),(1022,55528894308390),(1024,120409141018772),(1029,62126568210473),(1030,30239724142614),(1032,3221561382),(1034,495452589698629654),(1035,7583875089),(1036,7674638264415596716168),(1039,4686035997458245992508),(1041,38387490413869084560539692),(1043,828762948495523990),(1044,9371909859826039488560),(1045,563017031214735420),(1047,563012082606833700),(1050,6510051376),(1053,76776087749504217673031735),(1054,140752589643984),(1057,56630687973398),(1059,7584186385),(1066,8388976657),(1072,7584096348),(1075,62128917086216),(1078,31131979875570177766735876),(1079,2751725588),(1081,68725852823612),(1086,3173083187703512612868),(1088,688378080897308045903734677522),(1089,4685972947612547407904),(1091,33853944789827131569438764),(1094,47832917008403),(1095,4161200147),(1097,391851654649405462),(1100,3221561380),(1101,11073355817),(1102,1769524),(1103,69822679752751),(1105,56629546967087),(1106,69826572115985),(1108,1220660),(1111,2751725590),(1112,4685981953712290398240),(1114,1416267481563153874216585487480240383430344748),(1115,563012082607079492),(1116,572025879736918076),(1118,53332421566486),(1119,441397847553171511),(1122,69827176046639),(1123,68723436609568),(1124,55528558764037),(1128,309515537449040839474745253906),(1129,56631425687559),(1130,572024229395554336),(1131,234198726703366148),(1136,3556950021),(1137,8389361723),(1140,59380540940324),(1141,56631426277455),(1142,432396697558720590),(1145,55531578957860),(1146,53332153065504),(1147,37480832969669508069965873),(1149,69825297080375),(1150,8523595835),(1151,4649007399672469897292),(1154,69827377455136),(1155,5369266217),(1156,1144038011215790096),(1164,1605684),(1165,572024229395554366),(1170,140204713058492),(1171,33854018585804027250196524),(1173,69822209974304),(1174,1148557009375043636),(1175,981902380337037398),(1178,68723033874464),(1181,8412548518521824772136),(1192,923341288442593425),(1193,311998672410875029833604776012),(1194,314474553042884124347197653014),(1204,6912925715),(1206,8214690364031415881901383115702304),(1207,68726255534157),(1209,463924644199129120),(1210,56628540227631),(1224,62128917299232),(1232,15101255828),(1233,563003285842878496),(1234,47834259308599),(1235,6509740052),(1243,508963389520404559),(1244,69827377741879),(1245,1139543212447015076),(1249,572025878663061559),(1253,33539064520742),(1255,69823015346224),(1259,69822679760918),(1265,8892253978219376681096),(1269,30829748465705265861550086),(1277,60480052543575),(1279,60480052568151),(1281,62129655382057),(1285,88859848212345678522023942),(1288,423386197889835030),(1289,68727060545581),(1290,68727664844845),(1292,139650258681958),(1293,563000534513369133),(1298,69825498677335),(1300,10846928735012546469897),(1302,4649011904371877331020),(1309,43981874462725),(1313,15101255876),(1315,68727664771117),(1317,69826371084375),(1319,572017629976780822),(1320,38386900045993434027507756),(1322,53332622811168),(1323,30829305680793252013326340),(1332,572017631654699070),(1337,10773132750418941878293),(1339,432396697558696012),(1340,572024230469533775),(1347,47832917008437),(1350,69825095983126),(1352,47832447131668),(1354,463901001410486280),(1358,123709488234656),(1360,68726725271643),(1361,37783101318059662709833774),(1363,69827176546359),(1369,4095641094161963606038),(1370,56630687752233),(1372,572024229798355023),(1374,47833453936695),(1380,12281954406),(1384,33853465129440271045066768),(1385,310776963134562310),(1388,69825901322327),(1393,55528894341140),(1394,55528357437448),(1395,8389492795),(1396,26391030702085),(1401,29140078370836),(1423,549493036112060435),(1437,222105442885678),(1442,1153060607860932660),(1443,68723637968928),(1444,90716622331972),(1453,88859848225856477404135430),(1454,118478530806414892184436742),(1457,1157565307067269232),(1458,62126098341920),(1463,1008906931979452512),(1469,51132458631176),(1480,88255274419400942389723140),(1482,9335137992516784357521),(1483,1139543211977072800),(1485,139104396026081),(1489,572024230469533743),(1490,55531914207237),(1498,180241),(1499,1843419),(1501,192965498683396),(1503,1135007721545826428),(1504,9298240007364928602260),(1520,38387896242240906133602348),(1522,1085497268072390820),(1524,2250741493062791380996),(1525,60480052510807),(1533,15101255813),(1536,163857),(1549,1769619),(1552,62127776047141),(1555,69822142816288),(1561,125358352932996)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2739389 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xa029c2b50339 0x146402d8045000a 0xe01980530022 0x6403e83db0131) (w 0xf2c091883d001e 0x19cc2ce8133172a 0x300400187070dfa 0xcc008851900b6)) (q (w 0x7dc009863e8007 0x137c37e40058022 0xc57180050e0e 0x1464019805b008a) (w 0x5cc5f440038022 0x4b405b80b90ca2 0x183c187400580c2 0x43c29980e10556))) (q (q (w 0x20d4297849d05b2 0x18409680b70172 0xb2c02e4045800a 0x183c2d985a90646) (w 0xad459d805b8be6 0x4b405b80b9008a 0xcec441404580c2 0x17940c48a0b0946)) (q (w 0x3d2033c05f06a6 0x9a42a68067091e 0xaec0f0883503da 0x2dc05c8005008a) (w 0x1612002c061025a 0xb744eb835917d2 0x2dc05c8255090e 0x16cc191805c808b)))) (q (q (q (w 0x127415580618c1e 0xc0416f82d9021e 0x103407d406785fa 0x95c47e85690552) (w 0x8fc2fe85d10bde 0xac1de408d85f6 0x14c41a0805d0612 0x183c31585b30646)) (q (w 0xbec0cf808c8057 0x4a4077802b021e 0x25605b80b900ce 0x24aa02dc05b0bed) (w 0x10ba04cc05b033e 0x12f447581851776 0x164c2c785450ace 0xbd40158b3b09f6))) (q (q (w 0xad404c812901de 0x1405b80b9012a 0x26615a8098812b 0x162c1b8840f048d) (w 0x3e425183390676 0x3d420c8a291416 0x21f431d85e50ba6 0x2e43bb83530b5a)) (q (w 0xc8c28640a3816e 0x15242a6854f0146 0x7e40f681f104d2 0x75c02281e10602) (w 0x212051c2bb03aa 0x21631f80110026 0x2edc00c8b97001d 0x49c04286fd0ce6))))) (q (q (q (q (w 0xaec11a863f0146 0x1405a8045012a 0x4428c80330006 0x162f38b5a8007) (w 0x16e12e890500b5 0x3bc046802b021d 0xaf412e805b0252 0x4f407280b70172)) (q (w 0x39c00c80dc8057 0x49c00886750dbe 0xe6a00cc0b51342 0x24c03784db0442) (w 0xf2c03b81050036 0x1bfc1f0804b049a 0x6437e86dd0ce6 0x24d450a8855024e))) (q (q (w 0x4f4022802b03d6 0x15842b685870932 0x2d415e81c7097e 0x1464019800301ca) (w 0x249438440038022 0x2b410282b30aba 0x10fa00cc12d0226 0x1c52015c25512ea)) (q (w 0x2fc384404587ae 0x11406680ad0aae 0x440758c010032 0x1c2200cc0030066) (w 0x2b4025c55d0aae 0xc00c8411010b 0x20d4210852e8033 0x5cc2d98b3b0f36)))) (q (q (q (w 0x3344ba8045025a 0x2dc042808d84aa 0x127406540958172 0x20d449a877b0596) (w 0x2e4096802d050e 0x170a016c2bd016e 0x1ddc31d841706ce 0x17d450d81870ac6)) (q (w 0x3a407780410fc6 0x25d40b4843305ae 0x21405b80b904aa 0xc00c8095005a) (w 0xe01980110a32 0x2fac39e84f90c35 0x2b644b484270792 0x289447a807e8033))) (q (q (w 0x1ba2016c427025a 0xe7426d40418122 0x1f41738bbf020a 0xf2c005807b00ee) (w 0x12433f83e1049a 0x300401683570082 0x171c56c83e700f2 0x19e04c80668017)) (q (w 0x23a42a780731085 0x7e418081ed04d2 0x2e44b480670576 0x10b41b04067863e) (w 0x3bc39e83410686 0x64033812901d2 0xc7c28c8ad90016 0x11cc2ef8b908017)))))) (q (q (q (q (q (w 0x19425985b30a9a 0x1d0407880f701a6 0x17c02e401992d2 0x17642ef85a70c1e) (w 0x210c021845680cf 0x15342a789fb094a 0x10e18f815d04da 0x1bb447081f50db1)) (q (w 0xdf44b480d50eb2 0x27ec22b84a480ef 0x9bc13682c10a9a 0x40328341004e) (w 0x10ea000c37d063e 0x403380430582 0xc7c1be807707b2 0x4b400c400192d2))) (q (q (w 0x10e2ab80408033 0x400c8097022e 0x600583e70a32 0x228c1e988eb03a5) (w 0x8944d2873d102a 0x25a418f80d5150e 0xe3412581d28033 0x210c40a854b07a6)) (q (w 0x1964b4831f0e7a 0x34c039835316b9 0x405c801900ca 0xc18f85190016) (w 0x10ba000c0330022 0x127c27f858f0ace 0xbd417c862f1022 0xc8c18e86b51676)))) (q (q (q (w 0x1b40bd8af310de 0x1534469400381b2 0x172005c6b504d6 0x2cec17c860f0ec2) (w 0xc1443780030f76 0x2bcc0e2817b0016 0xaa001c06d01e6 0x14c04282550e7e)) (q (w 0xcc0798af30006 0x182001c00100da 0x1b443685f70ffa 0x3ea005c0b70172) (w 0x13e4206842f0ed2 0x15a40ef852f0552 0xad412b88fd05b2 0x2c0a4829e8033))) (q (q (w 0x2dc036817b0032 0x2140e4808c8017 0xc00580b70172 0xe00080330022) (w 0xd3456881290bd5 0x5c28c8ad9084e 0x178c0b1857f06ca 0x2d8c237400b863e)) (q (w 0x17a43de8045022e 0x21bc0938455145a 0xd9400b841f0746 0xc7c2f181630afe) (w 0x1ca00bc5190016 0x19400b80b90236 0x178c0b183650016 0x4001831f0afe))))) (q (q (q (q (w 0x600885190066 0xe2b08a511169 0x1d3c10f82d906de 0x1bfa005c773038e) (w 0x1cc2008c71f0aaa 0x206200bc7050aaa 0x2e6c38240198482 0x6bc01485b88057)) (q (w 0xce3af87370f02 0x29da022c415079d 0x254400740538856 0x2f94393405d9002) (w 0x2b6441140618e3e 0x168c3ae406593fe 0x1de159827e80cf 0xb74096807985fa))) (q (q (w 0x22a4000816701d6 0xacc13d407d8002 0x21bc0e780b505fa 0x4b414082dd00fa) (w 0x1c1c23e800101d6 0x1440f382c280fb 0x1fe00082dd0ca2 0xf9c0278ad90059)) (q (w 0xf9c15780410ab6 0x22f40e9402d80fa 0x2af416d80af12d2 0x21606a8399063e) (w 0xf9c096844f0c11 0x1ccc021807d01aa 0xb603e83e7005a 0xb438984cb0e0d)))) (q (q (q (w 0x29c02740438002 0x10c1f383250b8e 0x13c19e80a680fb 0xf9c03e872f0fb6) (w 0x27a03ec04301aa 0x1f4046c733012e 0x1f602183e7005a 0xfa425585531075)) (q (w 0x24603e82810086 0x13d415180470d95 0x2a3455e888f0516 0x35416e860b139e) (w 0x23404ac23b06ba 0xb403e80910e5e 0x14d2016c04307ce 0x30417e80f10332))) (q (q (w 0xf7c1b182b3016a 0xb40208009052e 0x1f6000804307ce 0xc7c07a802500e5) (w 0x1ce036857f10de 0x156c004804f00fa 0x10c1f3802d0082 0x26ea016c00108ee)) (q (w 0x4021c167064a 0x4227806680fb 0x42d18b4480cf 0x155403384cb011b) (w 0x1f6016807d0002 0x90c0ca806f007d 0x10c016403f8002 0x444e40438002))))))) (q (q (q (q (q (q (w 0x113c04cc3ff0123 0x11941208088813f 0x1fbc0a280910962 0xb3c3ae85230266) (w 0x1c1445286731152 0x19ca044c0010092 0x2edc3c5800f0246 0x1d9c2cc84930566)) (q (w 0x27c37e80890e12 0xb402180490e0a 0x14d4078404380fa 0x2d4004819305fa) (w 0xf7c1b182b3058e 0x1f40218041052e 0x1232021c001005a 0x123203ec0010502))) (q (q (w 0xb4021855d0002 0x426c809c8113 0x22a41f24091805a 0xffc0368867060e) (w 0x10c0488705089e 0x401680490112 0xb3c44d827e8123 0xac11d80011152)) (q (w 0x10c04480910dfa 0x1c32015c02d0092 0x51c13f402d8996 0x84449381790366) (w 0x1dcc3b182b3056e 0xb742b0875f034a 0x122c24a40438002 0xac2b6833d0922)))) (q (q (q (w 0x62044c00102ce 0x22a40b682230962 0x6600081350886 0x1d8c0978b470039) (w 0x158416e8795025a 0x2763e381b08123 0x41418a80710071 0x4c40ed81e9007e)) (q (w 0x59c45480b3058a 0xaa01cc001064a 0xac2b08ab90122 0x16c1d18a3a807f) (w 0x42c2a080691802 0xb1401c800d0cea 0x1d8c44784ed1152 0x15b42d082dd154e))) (q (q (w 0xac2b0858702ce 0x1c4400083250932 0x2ae4048403f807e 0xac2b0803f0dfa) (w 0xfc0d68051007f 0x16c02886fc80b7 0x13943ca403f807e 0xb7409687631236)) (q (w 0x168401c405b8ac2 0x15642aa802b0ada 0x274340803f002e 0x5c192806b0aaa) (w 0x1a60008167007e 0x6c41fb8ad30029 0x5b408640158002 0x19cc09880a10162))))) (q (q (q (q (w 0x1f4c497844b002a 0x1a4384812d02e6 0x5c192803d00d6 0xf60008167007e) (w 0xac01fc25300a1 0x1a412981ac80d3 0xfc37e40698056 0x1a601e802b00d2)) (q (w 0x4b443084af1321 0x1a403580918002 0x187201ec02b007a 0x3d4185805f090a) (w 0x21409686d311ea 0x15f202fc0d5117a 0xe0c15286190d1e 0xc2c23088d707aa))) (q (q (w 0x269c5b2847901ea 0x406a88bd025a 0x2661f3809880d3 0x59c03c403d807a) (w 0x1e600088a905ba 0x35c550868f0c8d 0x19cc1e5801b097e 0xb1400680790252)) (q (w 0x59c2b684cb1152 0x9744dc8587089e 0x158455384f909da 0x1c2200dc0010056) (w 0x1e600084cb009a 0x1dcc04ec2b30999 0x1e416e81670036 0x41200dc0010056)))) (q (q (q (w 0x132c382409f8752 0x6e01e80010036 0xa2c12d832106a1 0x2a9c4eb88930ec6) (w 0x3542b085c705ba 0xc6416a8abc8147 0x65c04584a9044e 0xdc26e852d03d2)) (q (w 0x3434080610e4e 0x11dc45482c5009a 0x2ed4000832502ce 0xac051809701aa) (w 0x7f404f400d889e 0xddc09d84e7083a 0x12441a38089069e 0x25c09a8723067a))) (q (q (w 0x15b45da80a30cfa 0xac06a844f02ce 0xf400d8001001a 0x59c04e8748801b) (w 0x6200dc0010056 0x1f4c33980198136 0x132c099870900ea 0x6c01bc0010a32)) (q (w 0x12440448bc08037 0x22a40b3802b0ada 0x1f4c00c40618002 0x184393867900eb) (w 0x25c06a8bb50266 0x6c01585190146 0x3601e800d089e 0x1d7c5a387c1124d)))))) (q (q (q (q (q (w 0x5fc0bc828300aa 0x1b443780f5067e 0x26e200dc0010322 0x1584613890508da) (w 0xbf40038312807b 0x2d419f82830aa6 0xf4036886f01ea 0x11dc00d84990322)) (q (w 0x15da00dc0010056 0x152412d8579072a 0x8ac17b82f9050a 0x5fc1ad8a9503da) (w 0xb4380403d80da 0x4096803d005b 0x2262ac86fc807b 0xbe449381791021))) (q (q (w 0x2a9c3e08763056e 0x1e42b082dd06e6 0xf424c806d0112 0xf6096802b08ee) (w 0xf438284cb0e21 0x6e000801b025a 0xacc454889b04ed 0x400d823b0602)) (q (w 0x1b454a802c807b 0xc4a016c0010476 0x403589cf1152 0xacc2a988288113) (w 0x445484cb04ee 0xb444c81470112 0x6c11d803d025a 0x6e0068281039e)))) (q (q (q (w 0x10a016c09501f9 0x134393803d851e 0x2a4405a8ab50e1a 0x154c003827c8087) (w 0x4b402184ab014e 0xac54880b50d8e 0xf439840438002 0x2ad402187230aa6)) (q (w 0xb40158a91016a 0x73c00d86c7025a 0x3600682810056 0x6e53b81a716f5) (w 0x221c1b481a7120d 0xb62b085b9148e 0x1e3a01ec0010d99 0x11420985ed08ce))) (q (q (w 0x116422d88f506f6 0x10e2b084270eca 0x1dba022caa31405 0x9cc56c8633120a) (w 0xa2044c31f05ca 0x1eb44c887b50826 0x156401c40298ac2 0xe401486e68073)) (q (w 0x241446a812f0cde 0x1b7c2b685a1025a 0x2b436e85610b0e 0x10a014c02b001a) (w 0xa201cc4271322 0x6dc35f40298132 0x1b4c0c88c27120a 0x2b403687c1025a))))) (q (q (q (q (w 0x3401586df0052 0x132c36e40298132 0x10e00680290002 0x2b6404482bf103d) (w 0x12fc03b81c68117 0x22a401584770192 0xee203bc00102ce 0xc7c04586330252)) (q (w 0xac23b807715b2 0xedc03086e280ef 0xa3c09980770a32 0x4454802b089e) (w 0x1bac02686e680ef 0x205c03a866e8117 0x19ba03ac519063e 0x18425f8137108e))) (q (q (w 0x146403a86e30192 0x11dc03b86eb0116 0x34021800102ce 0x6c01640618052) (w 0x101200dc56100da 0x195c523847504be 0x113447e82b10f7e 0xa3c00d8ad90856)) (q (w 0x11dc02686eb0ac2 0x1464454802b089e 0x51c13e402d8002 0x18411d81cf1132) (w 0xb437380011152 0x10c0308029001a 0xa5c45483628053 0x1724440402d8002)))) (q (q (q (w 0x3d42f980a50b82 0x21bc0c88c27120a 0x10e000806d0012 0xa4025802d0056) (w 0x24144f5404b801a 0xf43938ae9041a 0x4004855711ae 0x64407a8073019e)) (q (w 0x1b4004886f0b76 0x12c23b855b0002 0xac014800d005a 0xa642a876e801b) (w 0x9f2015c06301ed 0x413d402d8002 0x186000827e8097 0x22a2031c00104ed))) (q (q (w 0x406140738002 0x22e000815a80ef 0xf1a04cc001059d 0x43eb409b8002) (w 0x27e00080b2813b 0x24b2052c0010be1 0x401840ab8002 0x2be00087968063)) (q (w 0x235a058c0010585 0x42df40b38002 0x2e600080de816f 0x24ea05fc0010a1d) (w 0x437240c18002 0x326000875c8187 0x1452065c0010c45 0x426540cd8002)))))))) (q (q (q (q (q (q (q (w 0x35e000877081a7 0x8206cc0011231 0x40b240218002 0x26000800881b7) (w 0x58206ec001052d 0x413c40df8002 0x3960008a7281c3 0x57a073c001092d)) (q (w 0xafc23540018002 0x1dcc39b875f056e 0x3b60a3806081d3 0x3be2b384030b21) (w 0x4e2063c2dd018d 0x40c050407180e2 0x38c043806f023e 0x2a445f406f8262))) (q (q (w 0x14cc239897311f6 0x127402880b101ee 0x227c0f7805b0e3a 0x2e43ca82fd111e) (w 0x16e00682dd025a 0x21e00681b10ced 0x120447b83bb08bd 0x4b4028849b010e)) (q (w 0x15a44e5863d1236 0x227c3c081ef0162 0x4b405c877505fa 0x4c4006830705ba) (w 0x15b404c80d90062 0x43a028c05b001a 0x7417f82df12da 0x241450a88d5025e)))) (q (q (q (w 0x19ba00ec5610da6 0xc418381310362 0x1ba4006809901b2 0x2e402886e1003a) (w 0x17da028c00d025a 0x47202dc6d312da 0x8c012877d0ab2 0x1f424e80f7016e)) (q (w 0x7bc44f888f0e26 0x2ec06882ff05fa 0x96006870b05ba 0xc3407b80230ef9) (w 0x249c2398ba5093a 0x1d7c2fb838d0b66 0x34401289051372 0xbf405d889f03de))) (q (q (w 0x1c2c16e888f05fe 0x2640184023801a 0x1bc2944025801a 0x2342037c09f00e6) (w 0xe34037860105f2 0x28544dc875f083e 0x42c01287130ac2 0xb744478023024e)) (q (w 0x1c2c36f86fd0e22 0x412011c00d00a2 0x16a028c0d70186 0x36c016405b920a) (w 0x1574011407780ee 0x6641e1805080fb 0x38417382950326 0x74383405181ba))))) (q (q (q (q (w 0x37403b809300a2 0x2403e86ff0172 0x8c05e800d0046 0x284c5738032803b) (w 0xfc03f40238982 0x19c02d86e88067 0x22c411b822f0066 0x2e409683b51322)) (q (w 0x3400e85190b0e 0xc615980308067 0x1c4c09885611056 0xb743968675011a) (w 0x161c019870b0dbe 0xce006801d0a32 0xb7c292403f8aba 0xbc43da890505c2))) (q (q (w 0x14438385610046 0x2e406e80770126 0xfc37f86fd0012 0x76006801d0066) (w 0x11640324023855e 0x11cc39b82d9065a 0x209a019c561084e 0x2fc01fc0dd0326)) (q (w 0x12403b8bbf00a3 0x8c1f3804101ba 0x4b401c405b803a 0xe602d8023003a) (w 0xfbc24f8589015d 0xf4c3c08a4b080a 0x12e202dc473084e 0x12d42d64067825a)))) (q (q (q (w 0x292c02d80c5124e 0x289452a80670ace 0x16ec22688fd0756 0x4b4213871d184e) (w 0x741578049001a 0x6440a5405b8072 0x109c2b0845906f6 0xcc50a800280cf)) (q (w 0x2417a86e1038e 0x1cdc47e845900ce 0x7421389c306f6 0x16c01c800d0ac2) (w 0xce04e81708007 0x16e006874b0e39 0x104001800904a1 0x8e00e83e70046))) (q (q (w 0xc00e80010071 0xd5c00e40018046 0x2acc04040038002 0x35416e860b1126) (w 0x74000870b0047 0x2dbc0284039801a 0x14600080dd00ee 0x23242a883d30de1)) (q (w 0x19e2d980a502a2 0x33c1ea8b1f01e1 0x16ec239827300ce 0x285461385f30bee) (w 0x24482870b0ac2 0x3400e80010dbe 0x1fe06788ae80fb 0x16cc015c03d0055)))))) (q (q (q (q (q (w 0x17dc03e89eb00fe 0x24140288c270b76 0x285401c86df0012 0x400185610e16) (w 0x275a01cc00d003a 0x18c40d388b70a9a 0x29e406a8a8d0546 0x742608ba31172)) (q (w 0x1584000870b0072 0x27aa040c00d0006 0x240a381b30b76 0x8ec03e818d15ce) (w 0x20436f805100c2 0x22e45d180730566 0xe42608561003a 0x34000870b0006))) (q (q (w 0x1c6c37f80130003 0xe006871d001a 0xe00183e700b5 0x1bfa009c0d30001) (w 0x76006800101a6 0x85c24f825b124d 0x1d8c14589d7085a 0x3544dc8abd154e)) (q (w 0xc00e856105ba 0xf84229803e8073 0x30401fc077017e 0x6a028c00d0dc2) (w 0x224005828f0606 0x2403980510322 0x422780390dc2 0xe0068003003a)))) (q (q (q (w 0x6e009803b0001 0x16cc030830d1691 0x34447182b30bee 0x31c4aa80ef10e6) (w 0x4227825d0ae2 0x1d8c44780730e6e 0x76001856105ba 0x404339807b03d1)) (q (w 0x843ba81150252 0x1dcc10588c50566 0x1cc2b082dd01d2 0x6c00e80010266) (w 0x1674064401b8026 0x7600987070002 0x10c010c0dd007d 0x4c00d86dd003a))) (q (q (w 0x6c00987048037 0x3c08381148037 0x141c282809b03d2 0x278c103807b0a7a) (w 0x9341e5834b024a 0x29a00ec00d026e 0x2af424f804f0696 0x35416e8a4f0516)) (q (w 0x6a01cc3e70082 0x2f82011c0030046 0x15c412e8ad906da 0x285400d8001089e) (w 0x2a01dc0030ac2 0x4cc147803b0062 0x285400d800100e6 0xc600680030ac2))))) (q (q (q (q (w 0xee06e801b0072 0xc400d803f0071 0x2e9405940318076 0x16ec239886f12d2) (w 0xe600d80030012 0xba44f583ed11f9 0x2b9406780b7007a 0xa04437806d01ea)) (q (w 0xc0048c270b76 0x16aa01cc0390036 0x249c32b84d102ae 0x153412d878f09fa) (w 0xa2c1c38047042e 0x182c50889d7151a 0x69416e888f157a 0xf9c01c804101aa))) (q (q (w 0x19a01cc01b0006 0x15c41398a51089a 0x6c2b0800308e6 0x19201dc5f70be6) (w 0xc00d85610ae2 0x1fc01585ac807b 0xae2dd85f313d6 0x246138905007a)) (q (w 0x6c0018561142a 0x14c471403d8046 0x15c4139803b11fa 0x4227846304ba) (w 0x6c0018561142a 0xacc025403b8046 0x158450a80730016 0x73c01d80030036)))) (q (q (q (w 0xc401c8003807a 0x18410081708017 0x34039811901ce 0x34019802c8063) (w 0x8c01086e68067 0x2c00d86f30006 0x2e00681588007 0x1dec20381df011d)) (q (w 0x6e00184ef08e6 0x4c000800b0e0d 0x39417c80f68047 0x1764295808b003e) (w 0x1dbc2d8869311e6 0x13dc27a82b7057e 0x1d7c2dc81c70806 0x8c26082dd0e6e))) (q (q (w 0x3400986ff0006 0x8e0058000803f 0xbc4501840311d9 0x1c1c26087370eda) (w 0xb7400f823b0046 0xc000844f0dba 0x7e00680130dfe 0x4c37f801b0105)) (q (w 0x3400f80090502 0xacc09980308027 0x7c00480010602 0x4e00180130476) (w 0x7e2d885d90115 0xc277818f0025 0x77c2af81bc8047 0x1dec00d89b70342))))))) (q (q (q (q (q (q (w 0x2400184ef00b6 0x4c1f380230082 0xc27a8a688037 0x157c0ab40238026) (w 0x153412d81cb14ae 0x275c145804709ee 0x35455e8a8d0c16 0xc011888d0036)) (q (w 0xb7400983e700b6 0x8e0018013012a 0x13c011855b0081 0x6e00983e70036) (w 0x8e00d80a30025 0xbfc15b802f0089 0x13dc20f842b1016 0x8ec3af87370eda))) (q (q (w 0x4c00082dd0046 0x15b400185190b3e 0x172011c5870036 0x4cc377866f0246) (w 0x1eac0e382b300e6 0x167c00080230dc2 0x6c2b680030a32 0x142000c00d0b0e)) (q (w 0x14aa011c0010502 0xcd439b82f3066e 0x20bc24188f30a96 0x6c26085611746) (w 0x7a017c0030026 0x18c05a80f70836 0xafc5d1802f028e 0x16e40e382b3056e)))) (q (q (q (w 0xc06e80230982 0x4004801b0ac2 0x309c1db802a8047 0x8ec0c68301056e) (w 0x414080090046 0x600d80130006 0x19dc1c183b30051 0x2cc3e980a107aa)) (q (w 0x231c185805908c2 0x268c4d3880d01ea 0x4406a871f025a 0x4404b8001001a) (w 0x25a001c001001a 0x16c001871b00d2 0x1b8438f80110aaa 0x1fda001c001001a))) (q (q (w 0xb2c0008025002a 0x2a72008c555025a 0x2d46198c011212 0x1ac4d08bfb1486) (w 0x3400085550022 0x3c22380ca8023 0x4842cb80ab0a12 0x264447f8860801f)) (q (w 0x1cec09689730ad6 0x1c24007801708e6 0x4400580010022 0x2e00080eb015a) (w 0x25a417480b3134d 0x18a406a831f012e 0xc00583e70082 0x112402b400b8002))))) (q (q (q (q (w 0x934098806f088a 0x27c0488681002e 0x2642007c0010aaa 0x28400b886112a6) (w 0x19cc3e98c1b0a6e 0x54007870907fe 0x4b4165897312de 0xc0058473089e)) (q (w 0x1e400b400f8002 0x1ac008c001006e 0x212007c001001e 0x29da009c00100d2) (w 0x30842bd85630d26 0x2b9c00f82bf0f6a 0x4c04b401b8982 0x1424440138002))) (q (q (w 0x4b416583d9063e 0xf62002c0010026 0x1b7c37580750002 0x2c0008013000a) (w 0x62001c00f0006 0x840014005809a 0xc20587268007 0x1a402f400b8002)) (q (w 0xe0c00d400f8002 0x1f341058547004e 0xacc04d882b0f3a 0x167c260812300ba) (w 0x1c7c02487330e62 0x438a8073026a 0x50418b4013801a 0x7429b80ff07c6)))) (q (q (q (w 0xc39380730026 0x400687150092 0x3c38a801300e2 0x3543998bb50d02) (w 0x4375800b0092 0x26c06f82088017 0x14dc17780a1019a 0x5cc00a86730262)) (q (w 0x1bf41ff812d1836 0xc02a80110fa6 0x155436e80010aaa 0x1433c40118016) (w 0x1f4c0078bb50e1a 0x154c06a8555009e 0x16008800b0006 0x140058003027d))) (q (q (w 0x140018ac8800b 0xe0405c40038002 0xc00086eb0e2a 0xf6450c4005801a) (w 0x1c7c005c0490e66 0xc00080b90502 0x438a8005001a 0xd40198002800b)) (q (w 0x15541ff81cf00e6 0x12007c0050006 0xb2002c00f0aae 0xc0e7800f80e6) (w 0x268400587088023 0x1c7c03680f7016a 0x400180090502 0x140038011001a)))))) (q (q (w 0x16002804d0002 0x5c55a85530e45 0x400186e70e62 0x400287310aae) (w 0x6e40a3800e8003 0x73c001806d0476 0x3b2002c0030002 0xc040dc80b50566)) (q (w 0x8ec001806d10de 0x400280030012 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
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
  intro h12 h14 h15 h28 h32 h33 h36 h44 h52 h53 h58 h59 h60 h64 h76 h78 h79 h96 h100 h106 h110 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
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
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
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
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2739389 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1108 85),Z2276,Z3557⟩,⟨Z300,Z1341,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3917⟩,⟨(R u79 (R u78 Z647 78) 79),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R Z2832 u53 53),Z4126⟩,⟨Z946,(R u37 Z1959 37),(R (R (R Z3207 u110 110) u122 122) u125 125),Z946⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1168 85),Z2383,Z3668⟩,⟨Z404,(R u21 Z1449 21),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4006⟩,⟨(R u79 Z773 79),(R u36 Z1774 36),Z2875,Z4149⟩,⟨Z980,Z2009,(R (R Z3313 u96 96) u124 124),Z980⟩⟩,⟨⟨(R u1 Z92 1),Z1214,(R u79 Z2417 79),Z3754⟩,⟨(R u106 Z495 106),Z1518,Z2764,Z4030⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2910,(R u21 (R u1 Z849 1) 21)⟩,⟨Z1026,Z2046,Z3415,Z1026⟩⟩,⟨⟨(R u36 Z151 36),Z1288,Z2467,Z3854⟩,⟨(R u79 Z555 79),Z1566,Z2794,Z4057⟩,⟨Z920,(R u101 (R Z1904 u69 69) 101),(R u57 Z3106 57),Z920⟩,⟨(R u85 Z1065 85),(R (R u106 (R Z2167 u105 105) 106) u122 122),Z3496,(R u85 Z1065 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1128,(R u37 Z2287 37),Z3613⟩,⟨Z332,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3984⟩,⟨(R u78 Z703 78),(R u36 Z1724 36),Z2840,Z4132⟩,⟨Z957,(R u37 Z1970 37),Z3226,Z957⟩⟩,⟨⟨(R u65 Z63 65),Z1182,Z2390,Z3691⟩,⟨(R u1 Z415 1),(R Z1470 u157 157),(R Z2643 u113 113),Z4013⟩,⟨(R u32 (R u12 Z794 12) 32),(R Z1791 u33 33),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4155⟩,⟨Z985,Z2019,Z3318,Z985⟩⟩,⟨⟨(R Z113 u131 131),Z1221,(R u79 Z2426 79),Z3767⟩,⟨(R u106 Z505 106),(R u78 Z1536 78),Z2768,Z4037⟩,⟨Z894,(R u37 Z1875 37),(R u57 Z2925 57),Z894⟩,⟨Z1035,Z2053,Z3425,Z1035⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2482 u110 110),Z3899⟩,⟨(R u12 Z566 12),(R u79 Z1595 79),Z2803,Z4063⟩,⟨Z925,(R u37 Z1908 37),(R u57 Z3118 57),Z925⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2181,Z3503,(R u85 (R Z1075 u69 69) 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1133 21),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3641⟩,⟨(R u79 Z344 79),(R u123 Z1377 123),(R (R Z2589 u113 113) u122 122),Z3992⟩,⟨(R u78 Z718 78),(R u106 Z1755 106),Z2852,Z4137⟩,⟨Z962,(R Z1983 u167 167),(R (R (R Z3234 u59 59) u64 64) u191 191),Z962⟩⟩,⟨⟨(R u65 Z68 65),(R u32 Z1193 32),(R Z2406 u15 15),Z3742⟩,⟨(R u65 Z437 65),(R (R Z1496 u89 89) u125 125),Z2686,Z4017⟩,⟨(R u79 (R u78 Z805 78) 79),Z1811,Z2901,Z4164⟩,⟨Z1001,Z2025,Z3323,Z1001⟩⟩,⟨⟨(R u65 Z127 65),(R Z1230 u96 96),Z2437,Z3816⟩,⟨(R u12 Z520 12),(R u78 Z1546 78),Z2772,Z4043⟩,⟨Z899,(R u101 Z1890 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z899⟩,⟨Z1039,(R Z2060 u100 100),Z3443,Z1039⟩⟩,⟨⟨Z179,Z1325,(R Z2487 u110 110),Z3905⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R Z1601 u96 96),Z2812,Z4088⟩,⟨Z932,(R Z1931 u166 166),Z3167,Z932⟩,⟨(R u21 Z1079 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3519,(R u21 Z1079 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1143 21),(R (R Z2352 u14 14) u42 42),Z3661⟩,⟨(R Z379 u136 136),(R (R (R Z1443 u76 76) u96 96) u124 124),Z2594,Z4001⟩,⟨(R (R u78 Z723 78) u110 110),Z1765,Z2859,Z4143⟩,⟨Z970,(R u101 Z1988 101),Z3293,Z970⟩⟩,⟨⟨Z87,(R u32 Z1199 32),(R u79 Z2412 79),Z3747⟩,⟨(R u12 Z473 12),Z1507,(R (R Z2699 u100 100) u124 124),Z4025⟩,⟨Z830,(R u36 Z1822 36),Z2906,Z830⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u36 Z2030 36),Z3328,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z141,(R u57 Z1245 57),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3821⟩,⟨Z532,(R u32 Z1557 32),Z2790,Z4049⟩,⟨Z903,(R u101 Z1895 101),(R u123 (R u121 Z3039 121) 123),Z903⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),(R (R Z2086 u33 33) u42 42),Z3488,(R (R u21 (R Z1059 u5 5) 21) u53 53)⟩⟩,⟨⟨Z286,(R (R Z1336 u89 89) u122 122),Z2547,Z3911⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u32 Z1620 32),Z2823,Z4100⟩,⟨Z941,(R u101 Z1938 101),(R (R (R Z3181 u58 58) u64 64) u190 190),Z941⟩,⟨(R u21 Z1085 21),(R u123 Z2206 123),Z3525,(R u21 Z1085 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1109 85),(R u37 Z2278 37),Z3598⟩,⟨(R (R Z322 u5 5) u15 15),Z1358,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3981⟩,⟨(R u79 (R u78 Z648 78) 79),(R u101 (R u65 Z1692 65) 101),Z2837,Z4128⟩,⟨Z954,(R u37 Z1960 37),(R (R (R Z3209 u110 110) u122 122) u125 125),Z954⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1170 85),Z2385,Z3670⟩,⟨Z405,(R u21 Z1452 21),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4008⟩,⟨(R u79 Z774 79),(R u36 Z1775 36),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4150⟩,⟨Z982,Z2011,(R (R Z3315 u96 96) u124 124),Z982⟩⟩,⟨⟨(R u1 Z102 1),Z1215,(R u79 Z2418 79),Z3755⟩,⟨(R u78 Z502 78),(R Z1525 u14 14),Z2765,Z4032⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2911,(R u85 (R u65 Z862 65) 85)⟩,⟨Z1028,Z2047,Z3417,Z1028⟩⟩,⟨⟨(R u12 Z155 12),Z1293,Z2469,Z3866⟩,⟨(R u79 Z556 79),Z1571,Z2796,Z4058⟩,⟨Z922,Z1905,(R u57 Z3111 57),Z922⟩,⟨(R u85 Z1068 85),(R (R (R u106 (R Z2168 u105 105) 106) u110 110) u122 122),Z3498,(R u85 Z1068 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1129,(R u37 Z2290 37),Z3632⟩,⟨(R u79 Z334 79),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2579,Z3985⟩,⟨(R u78 Z705 78),(R u36 Z1725 36),Z2841,Z4133⟩,⟨Z958,(R u37 Z1971 37),Z3231,Z958⟩⟩,⟨⟨(R u65 Z64 65),(R u32 Z1187 32),Z2394,Z3694⟩,⟨(R u1 Z421 1),(R u85 Z1475 85),Z2674,Z4014⟩,⟨(R u12 Z795 12),Z1808,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4159⟩,⟨Z989,Z2020,Z3319,Z989⟩⟩,⟨⟨(R u65 Z116 65),Z1224,(R u79 Z2428 79),Z3774⟩,⟨Z512,(R u78 Z1543 78),Z2769,Z4040⟩,⟨Z896,(R u37 Z1879 37),(R u57 Z2926 57),Z896⟩,⟨Z1036,Z2057,Z3427,Z1036⟩⟩,⟨⟨(R u36 Z160 36),(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2483 u110 110),Z3900⟩,⟨(R u12 Z567 12),(R u79 Z1596 79),Z2804,Z4064⟩,⟨Z927,(R u37 Z1910 37),(R Z3129 u53 53),Z927⟩,⟨Z1076,Z2185,Z3505,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1140 21),Z2332,Z3642⟩,⟨(R u79 Z346 79),(R u123 Z1387 123),(R Z2590 u113 113),Z3997⟩,⟨(R (R u78 Z719 78) u110 110),(R u106 Z1756 106),Z2853,Z4139⟩,⟨Z967,(R u101 Z1985 101),(R (R (R Z3236 u59 59) u64 64) u191 191),Z967⟩⟩,⟨⟨(R u65 Z69 65),Z1195,(R Z2408 u15 15),Z3743⟩,⟨(R (R Z455 u89 89) u105 105),Z1500,(R (R Z2694 u100 100) u124 124),Z4018⟩,⟨(R u79 (R u78 Z807 78) 79),(R Z1812 u100 100),Z2902,Z4167⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2026,Z3325,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1232 u96 96),Z2439,Z3817⟩,⟨(R u12 Z521 12),(R Z1548 u96 96),(R Z2776 u53 53),Z4045⟩,⟨Z900,(R u101 Z1891 101),(R u123 (R u121 Z3036 121) 123),Z900⟩,⟨Z1040,(R u57 Z2076 57),Z3445,Z1040⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1328,(R u57 Z2490 57),Z3908⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u32 Z1608 32),Z2813,Z4090⟩,⟨Z933,(R u101 Z1932 101),Z3178,Z933⟩,⟨(R u21 Z1080 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3521,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1144 21),(R (R Z2354 u14 14) u42 42),Z3663⟩,⟨Z400,(R (R (R Z1445 u76 76) u96 96) u124 124),Z2607,Z4002⟩,⟨(R u79 Z765 79),(R u36 Z1770 36),Z2862,Z4144⟩,⟨Z971,(R u101 Z1996 101),Z3298,Z971⟩⟩,⟨⟨Z88,(R u32 Z1200 32),Z2413,Z3749⟩,⟨(R (R Z484 u14 14) u42 42),(R u32 Z1511 32),(R u101 (R u85 Z2736 85) 101),Z4026⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1825 36),Z2907,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1016,Z2031,Z3385,Z1016⟩⟩,⟨⟨(R u12 Z146 12),(R u57 Z1248 57),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3823⟩,⟨(R Z538 u15 15),(R u32 Z1558 32),Z2791,Z4052⟩,⟨Z904,(R u101 Z1896 101),(R u123 (R u121 Z3040 121) 123),Z904⟩,⟨(R u85 Z1060 85),(R u106 Z2158 106),Z3489,(R u85 Z1060 85)⟩⟩,⟨⟨(R u78 Z287 78),(R (R Z1337 u89 89) u122 122),Z2548,Z3913⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2824,Z4102⟩,⟨Z943,(R u101 Z1941 101),(R (R (R Z3184 u58 58) u64 64) u190 190),Z943⟩,⟨(R u85 Z1104 85),(R Z2218 u105 105),Z3545,(R u85 Z1104 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1111 85),(R u37 Z2281 37),Z3608⟩,⟨(R (R Z324 u5 5) u15 15),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R Z2564 u52 52) u178 178),Z3982⟩,⟨(R u78 Z651 78),(R u101 (R u65 Z1698 65) 101),Z2838,Z4129⟩,⟨Z955,(R u37 Z1961 37),(R (R Z3210 u110 110) u122 122),Z955⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1171 85),Z2387,Z3689⟩,⟨(R u1 Z408 1),(R u21 Z1456 21),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4009⟩,⟨(R u79 Z775 79),Z1782,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4152⟩,⟨Z983,(R u36 Z2016 36),(R (R Z3316 u96 96) u124 124),Z983⟩⟩,⟨⟨(R u1 Z103 1),Z1218,(R u79 Z2421 79),Z3756⟩,⟨(R u106 (R u78 Z503 78) 106),(R u78 Z1532 78),Z2766,Z4033⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R u57 Z2923 57),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1029,Z2051,Z3418,Z1029⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1296,Z2478,Z3868⟩,⟨(R u79 Z557 79),(R Z1579 u15 15),Z2797,Z4060⟩,⟨Z923,(R u37 Z1906 37),(R u57 Z3112 57),Z923⟩,⟨(R u85 Z1069 85),(R (R (R u106 Z2169 106) u110 110) u122 122),Z3500,(R u85 Z1069 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1130 21),(R u37 Z2291 37),Z3635⟩,⟨(R u79 Z335 79),Z1372,Z2586,Z3986⟩,⟨(R u78 Z709 78),(R u36 Z1728 36),Z2842,Z4134⟩,⟨Z959,(R u37 Z1972 37),(R (R (R Z3232 u59 59) u64 64) u191 191),Z959⟩⟩,⟨⟨(R u65 Z65 65),Z1189,Z2399,Z3701⟩,⟨(R Z429 u137 137),(R u85 Z1481 85),Z2677,Z4015⟩,⟨(R u32 (R u12 Z796 12) 32),Z1809,Z2887,Z4161⟩,⟨Z990,(R u36 Z2022 36),Z3321,Z990⟩⟩,⟨⟨(R u65 Z118 65),Z1227,Z2429,Z3810⟩,⟨(R u12 Z515 12),Z1544,Z2770,Z4041⟩,⟨Z897,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z2927 57),Z897⟩,⟨Z1037,(R Z2058 u100 100),Z3428,Z1037⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2484 u110 110),Z3901⟩,⟨(R u12 Z570 12),(R u79 Z1598 79),Z2806,Z4084⟩,⟨Z929,(R u37 Z1911 37),Z3158,Z929⟩,⟨(R u21 Z1077 21),Z2188,Z3506,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1141 21),Z2343,Z3644⟩,⟨Z353,(R Z1388 u89 89),(R (R Z2591 u113 113) u122 122),Z3998⟩,⟨(R (R u78 Z720 78) u110 110),(R u106 Z1758 106),Z2855,Z4140⟩,⟨Z968,(R u101 Z1986 101),(R Z3261 u125 125),Z968⟩⟩,⟨⟨(R u65 Z70 65),(R u32 Z1196 32),Z2409,Z3745⟩,⟨Z459,(R u32 Z1501 32),(R (R Z2697 u100 100) u124 124),Z4021⟩,⟨(R u79 Z812 79),(R Z1813 u100 100),Z2903,(R u79 Z812 79)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u36 Z2028 36),Z3326,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z1239 57),Z2444,Z3818⟩,⟨(R u12 Z522 12),Z1553,(R Z2777 u53 53),Z4046⟩,⟨Z901,(R u101 Z1892 101),(R u123 (R u121 Z3037 121) 123),Z901⟩,⟨(R u21 Z1044 21),(R u57 Z2080 57),Z3446,(R u21 Z1044 21)⟩⟩,⟨⟨Z247,Z1331,(R (R Z2511 u33 33) u53 53),Z3909⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u32 Z1609 32),Z2814,Z4094⟩,⟨Z934,(R u101 Z1934 101),(R (R (R Z3179 u58 58) u64 64) u190 190),Z934⟩,⟨(R u21 Z1081 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3522,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1154 u151 151),(R (R Z2355 u14 14) u42 42),Z3665⟩,⟨Z401,(R (R (R Z1446 u76 76) u96 96) u124 124),Z2610,Z4003⟩,⟨(R u79 Z771 79),(R u36 Z1771 36),Z2863,Z4146⟩,⟨Z972,(R u101 Z1997 101),Z3304,Z972⟩⟩,⟨⟨(R u1 Z90 1),(R u32 Z1202 32),(R u79 Z2415 79),Z3752⟩,⟨(R u78 Z491 78),(R u32 Z1513 32),(R u101 (R u85 Z2742 85) 101),Z4027⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1831 36),Z2908,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1020,Z2035,Z3390,Z1020⟩⟩,⟨⟨(R u12 Z149 12),(R u57 Z1251 57),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3824⟩,⟨(R u79 Z550 79),(R u32 Z1560 32),Z2792,Z4055⟩,⟨Z906,(R u101 Z1898 101),(R u123 (R u121 Z3041 121) 123),Z906⟩,⟨(R u85 Z1061 85),(R (R (R u106 (R Z2164 u105 105) 106) u110 110) u122 122),Z3491,(R u85 Z1061 85)⟩⟩,⟨⟨(R u78 Z288 78),(R (R Z1338 u89 89) u122 122),Z2551,Z3914⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R Z2829 u53 53),Z4124⟩,⟨Z944,(R Z1957 u110 110),(R (R (R Z3205 u110 110) u122 122) u125 125),Z944⟩,⟨(R u85 Z1106 85),(R u106 Z2250 106),Z3546,(R u85 Z1106 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u85 Z1112 85),(R u37 Z2284 37),Z3610⟩,⟨(R u79 Z331 79),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3983⟩,⟨(R u78 Z654 78),Z1712,Z2839,Z4131⟩,⟨Z956,(R u37 Z1969 37),Z3211,Z956⟩⟩,⟨⟨(R u1 Z45 1),Z1180,Z2388,Z3690⟩,⟨(R u1 Z414 1),(R u21 Z1458 21),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4010⟩,⟨Z777,Z1785,(R (R Z2882 u52 52) u184 184),Z4153⟩,⟨Z984,(R u36 Z2017 36),Z3317,Z984⟩⟩,⟨⟨(R u1 Z104 1),Z1220,(R u79 Z2424 79),Z3757⟩,⟨(R u106 (R u78 Z504 78) 106),Z1533,Z2767,Z4034⟩,⟨Z883,(R u37 Z1873 37),(R u57 Z2924 57),Z883⟩,⟨Z1033,Z2052,Z3422,Z1033⟩⟩,⟨⟨(R u12 Z158 12),Z1305,Z2480,Z3870⟩,⟨(R Z562 u76 76),(R u79 Z1591 79),Z2802,Z4061⟩,⟨Z924,(R u37 Z1907 37),(R u57 Z3117 57),Z924⟩,⟨(R u85 Z1073 85),Z2170,Z3501,(R u85 Z1073 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1131 21),(R Z2299 u173 173),Z3639⟩,⟨(R u79 Z343 79),Z1373,(R (R Z2588 u113 113) u122 122),Z3990⟩,⟨(R u78 Z714 78),(R (R Z1737 u33 33) u42 42),Z2850,Z4136⟩,⟨Z960,(R u37 Z1974 37),(R (R (R Z3233 u59 59) u64 64) u191 191),Z960⟩⟩,⟨⟨(R u65 Z67 65),(R u32 Z1191 32),(R Z2404 u15 15),Z3703⟩,⟨(R u65 Z434 65),(R u85 Z1487 85),Z2680,Z4016⟩,⟨(R u32 Z797 32),Z1810,Z2888,Z4163⟩,⟨Z995,(R u36 Z2023 36),Z3322,Z995⟩⟩,⟨⟨(R u65 Z126 65),(R Z1229 u96 96),Z2435,Z3813⟩,⟨(R u12 Z516 12),(R u78 Z1545 78),Z2771,Z4042⟩,⟨Z898,(R u101 Z1889 101),(R u57 Z2928 57),Z898⟩,⟨Z1038,(R Z2059 u100 100),Z3430,Z1038⟩⟩,⟨⟨Z173,(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2485 u110 110),Z3902⟩,⟨(R u12 Z576 12),(R u79 Z1599 79),Z2811,Z4086⟩,⟨Z930,(R u37 Z1913 37),Z3166,Z930⟩,⟨(R u21 Z1078 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3517,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1142 21),(R (R Z2351 u14 14) u42 42),Z3649⟩,⟨(R Z378 u136 136),Z1422,(R (R Z2592 u113 113) u122 122),Z4000⟩,⟨(R (R u78 Z721 78) u110 110),(R Z1761 u100 100),Z2858,Z4141⟩,⟨Z969,(R u101 Z1987 101),Z3292,Z969⟩⟩,⟨⟨(R u65 Z71 65),(R u32 Z1197 32),Z2411,Z3746⟩,⟨(R u12 Z462 12),(R u32 Z1504 32),(R (R Z2698 u100 100) u124 124),Z4024⟩,⟨(R u78 Z818 78),(R u36 Z1819 36),Z2904,(R u78 Z818 78)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u36 Z2029 36),Z3327,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z139,(R u57 Z1242 57),Z2450,Z3820⟩,⟨Z528,(R u32 Z1554 32),(R Z2778 u53 53),Z4048⟩,⟨Z902,(R u101 Z1894 101),(R u123 (R u121 Z3038 121) 123),Z902⟩,⟨(R u21 Z1046 21),(R u57 Z2083 57),Z3447,(R u21 Z1046 21)⟩⟩,⟨⟨(R u78 Z284 78),(R Z1335 u89 89),Z2541,Z3910⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u32 Z1614 32),Z2815,Z4096⟩,⟨Z936,(R u101 Z1937 101),(R (R (R Z3180 u58 58) u64 64) u190 190),Z936⟩,⟨(R u21 Z1083 21),(R u123 Z2204 123),Z3524,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1157 85),Z2382,Z3666⟩,⟨Z403,Z1447,Z2613,Z4004⟩,⟨(R u79 Z772 79),(R u36 Z1773 36),Z2869,Z4147⟩,⟨Z979,(R u101 Z1998 101),(R (R Z3312 u96 96) u124 124),Z979⟩⟩,⟨⟨(R u1 Z91 1),Z1205,Z2416,Z3753⟩,⟨(R u106 (R u78 Z492 78) 106),(R u32 Z1515 32),Z2753,Z4029⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2909,(R u21 (R u1 Z847 1) 21)⟩,⟨Z1022,Z2045,Z3412,Z1022⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),Z1256,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3825⟩,⟨(R u79 Z551 79),(R u32 Z1562 32),Z2793,Z4056⟩,⟨Z908,(R u101 Z1901 101),(R (R u123 Z3050 123) u124 124),Z908⟩,⟨(R u85 Z1064 85),(R (R (R u106 (R Z2166 u105 105) 106) u110 110) u122 122),Z3495,(R u85 Z1064 85)⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z1339 u89 89) u122 122),Z2560,Z3916⟩,⟨(R u79 (R u78 Z645 78) 79),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R Z2830 u53 53),Z4125⟩,⟨Z945,Z1958,(R (R Z3206 u122 122) u125 125),Z945⟩,⟨(R u85 Z1107 85),(R (R (R Z2274 u76 76) u100 100) u124 124),Z3555,(R u85 Z1107 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
