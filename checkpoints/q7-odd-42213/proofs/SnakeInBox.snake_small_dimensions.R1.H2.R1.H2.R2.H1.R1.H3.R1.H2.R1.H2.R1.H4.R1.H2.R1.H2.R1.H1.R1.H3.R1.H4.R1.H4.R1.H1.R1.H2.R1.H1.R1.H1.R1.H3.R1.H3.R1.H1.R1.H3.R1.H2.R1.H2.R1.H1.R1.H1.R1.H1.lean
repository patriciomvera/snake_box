import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (lf 57349) (lf 483363) (lf 16040730831) (lf 69827243663423)) (node (lf 13758734477) (lf 3691421747) (lf 135254360342726) (lf 3260711)) (node (lf 12349243528) (lf 16845856923) (lf 1594330349893869602) (lf 3342715)) (node (lf 125905424130181) (lf 5302181895) (lf 69826438291503) (lf 139650057355316))) (node (node (lf 1089541) (lf 7315365933) (lf 6510223377) (lf 17249059068)) (node (lf 936845489248256140) (lf 33538661720085) (lf 1810525) (lf 3293509)) (node (lf 10403094669) (lf 8523341883) (lf 1062975421309026468) (lf 11274616867)) (node (lf 88858040197222780681601030) (lf 5436383241) (lf 62129655382064) (lf 1925315))) (node (node (lf 7231862348606289805445) (lf 4228243495) (lf 14295916691) (lf 3293449)) (node (lf 12013756563) (lf 34638307581975) (lf 139103053717709) (lf 3277149)) (node (lf 1261710) (lf 4228358177) (lf 8781695141208057757862) (lf 15435874339)) (node (lf 8486322024707295297670) (lf 1794243) (lf 1859763) (lf 14362214486))) (node (node (lf 2751537157) (lf 8781505959783715618958) (lf 972894631594852500) (lf 3293467)) (node (lf 1745045) (lf 12416622761) (lf 53332690051105) (lf 3244397)) (node (lf 29140078370853) (lf 6778560517) (lf 1639371844329701452) (lf 125355600674856)) (node (lf 128104447402121) (lf 15906480325) (lf 16980598971) (lf 16913317990)))) (node (node (node (lf 286739) (lf 1433763) (lf 16040714383) (lf 69827176546366)) (node (lf 11745239183) (lf 3691405331) (lf 15101272277) (lf 3195179)) (node (lf 14497022088) (lf 4094074925) (lf 55531981545509) (lf 98965710602256)) (node (lf 125906229436549) (lf 56630687948871) (lf 13503584176538181550126) (lf 123157516910646))) (node (node (lf 2483200005) (lf 15906250925) (lf 123709085573265) (lf 3187075)) (node (lf 1543675923) (lf 32988905898004) (lf 1567303803656110156) (lf 3293511)) (node (lf 14832328845) (lf 69823216705591) (lf 61029808136231) (lf 12214255651)) (node (lf 96218610196615) (lf 5369266184) (lf 811091) (lf 117661971955796))) (node (node (lf 4764803079) (lf 7449600047) (lf 8043744303020015894674) (lf 3195157)) (node (lf 46732801122323) (lf 34088551759894) (lf 53332690034775) (lf 3244383)) (node (lf 6509830161) (lf 4161241120) (lf 128108608659625) (lf 917539)) (node (lf 26391030841380) (lf 5436448837) (lf 17114783959) (lf 126458870415456))) (node (node (lf 92918464454791) (lf 7583703087) (lf 52232641470487) (lf 3244321)) (node (lf 12147925125) (lf 4094124083) (lf 53332622934048) (lf 3211631)) (node (lf 55528088969221) (lf 11953940565911115702276) (lf 139104127590573) (lf 16912810024)) (node (lf 128105521160357) (lf 8707854109071898083468) (lf 141304224768221) (lf 17047576702)))) (node (node (node (lf 1335429) (lf 1925307) (lf 7583965263) (lf 141304358887615)) (node (lf 13892706439) (lf 12148170899) (lf 6241869907) (lf 3326251)) (node (lf 1269907) (lf 16980091067) (lf 55531914428452) (lf 117657408552976)) (node (lf 1368103) (lf 118211393151111) (lf 140203773255855) (lf 12214730806))) (node (node (lf 10000343173) (lf 12684992653) (lf 1728595) (lf 3260675)) (node (lf 1812127763) (lf 846777897163571364) (lf 14832853205) (lf 3244363)) (node (lf 14832607373) (lf 140200551866551) (lf 60480052314150) (lf 14227767331)) (node (lf 127004935774343) (lf 181425459019852) (lf 2056439) (lf 15772319828))) (node (node (lf 11208302727) (lf 11879702671) (lf 51132995510293) (lf 3162391)) (node (lf 1220755) (lf 9076653869361651925158) (lf 69825498701903) (lf 3342687)) (node (lf 319523) (lf 1614019) (lf 1941739) (lf 17046683683)) (node (lf 97318121824421) (lf 7315497029) (lf 16577650871) (lf 139653010145376))) (node (node (lf 11342585993) (lf 7583703081) (lf 47834259308566) (lf 3178789)) (node (lf 47832446984211) (lf 8254906427) (lf 141302345441489) (lf 3309935)) (node (lf 88253503491431971867082756) (lf 125908377182341) (lf 1135037413930401964) (lf 116560312827956)) (node (lf 128105521160329) (lf 7449747535) (lf 139104127525053) (lf 128105521160329)))) (node (node (node (lf 1597575) (lf 4094042157) (lf 7583965261) (lf 1153061709118554302)) (node (lf 114908697043081) (lf 6863008549520194945170) (lf 6376087579) (lf 3277119)) (node (lf 14698111123) (lf 16980091053) (lf 130307497435301) (lf 15771762704)) (node (lf 56628540153895) (lf 1035941177349128326) (lf 62129856716849) (lf 14362894422))) (node (node (lf 13221601413) (lf 1433647) (lf 6107619411) (lf 3350935)) (node (lf 3025491222364862709779) (lf 846777897163456660) (lf 15101305045) (lf 3211601)) (node (lf 120958896783500) (lf 17114325175) (lf 128108608413863) (lf 15033172003)) (node (lf 127005875298439) (lf 1925325) (lf 2056419) (lf 123159664394326))) (node (node (lf 13356032135) (lf 16040452263) (lf 50583239688212) (lf 3293463)) (node (lf 14295408787) (lf 1107989974220161190) (lf 12913288357932669026382) (lf 3309923)) (node (lf 1368227) (lf 5704884293) (lf 1941613) (lf 13087604776)) (node (lf 97318121824393) (lf 14832771277) (lf 8255135803) (lf 16913301604))) (node (node (lf 11611021453) (lf 97318390276241) (lf 118761685926086) (lf 3326245)) (node (lf 12416360585) (lf 12819325107) (lf 140752589619408) (lf 3187075)) (node (lf 95119098552453) (lf 1026937276495052932) (lf 62129856897071) (lf 126455917625396)) (node (lf 8560118009301034123400) (lf 7449862223) (lf 1139548160517701820) (lf 8560118009301034123400))))) (node (node (node (node (lf 155653) (lf 1342104577880981538) (lf 14027448463) (lf 69827243532351)) (node (lf 918828891648401540) (lf 3959857203) (lf 123709622509781) (lf 3309863)) (node (lf 14496727176) (lf 9224227824150620029082) (lf 15504023779) (lf 9663963152)) (node (lf 99517413499013) (lf 6912925767) (lf 13503584177088541540430) (lf 13087719478))) (node (node (lf 1409359877) (lf 11879686309) (lf 7583965201) (lf 17249059040)) (node (lf 936845489248256136) (lf 32988906012708) (lf 53332555817045) (lf 3211591)) (node (lf 12684845205) (lf 4228309039) (lf 1062977070777794724) (lf 11275624488)) (node (lf 88859811084653856798556166) (lf 5369282628) (lf 1007715) (lf 1597552))) (node (node (lf 1105927) (lf 3154436111) (lf 14698602707) (lf 3326217)) (node (lf 14161240211) (lf 34088551858214) (lf 14832804045) (lf 3293533)) (node (lf 1556634) (lf 4228259873) (lf 9076843046387410583718) (lf 15436374118)) (node (lf 1384489) (lf 1925339) (lf 1728691) (lf 16913186902))) (node (node (lf 2751602697) (lf 1450033) (lf 990909030104334484) (lf 3326235)) (node (lf 12147925125) (lf 101717040857256) (lf 53332689952801) (lf 3260781)) (node (lf 55528357437477) (lf 55531042086981) (lf 1639371844329504812) (lf 126455112319016)) (node (lf 101716705222821) (lf 13758931085) (lf 17114816731) (lf 139653412798566)))) (node (node (node (lf 1161947396767268868) (lf 1532079) (lf 1071971074416623758) (lf 69827176415294)) (node (lf 13892722831) (lf 92484965266054652776169490) (lf 123159866687700) (lf 3244331)) (node (lf 118759605043336) (lf 1423171021246464044) (lf 59930162274341) (lf 100065222246416)) (node (lf 6641602578041397330052) (lf 56630687883271) (lf 140203773452495) (lf 125356540198966))) (node (node (lf 4630683653) (lf 12684992677) (lf 123709085556881) (lf 3195139)) (node (lf 1812111379) (lf 101716973740197) (lf 139103322218715) (lf 3342663)) (node (lf 14832607387) (lf 69823216672815) (lf 60480052543558) (lf 12215148598)) (node (lf 127005338443943) (lf 647245) (lf 811059) (lf 123159530176596))) (node (node (lf 2617434119) (lf 4058562945784431820814) (lf 1744981) (lf 3227925)) (node (lf 46732801122309) (lf 101717107957927) (lf 69825498701915) (lf 3277151)) (node (lf 158336117121040) (lf 34088887386144) (lf 15638249700) (lf 1335408)) (node (lf 22542538801160) (lf 6241787981) (lf 17114783927) (lf 15772418144))) (node (node (lf 11342520455) (lf 3288703017) (lf 52232641372183) (lf 3277089)) (node (lf 14295408773) (lf 8254890043) (lf 53332622835744) (lf 3244399)) (node (lf 29140078338053) (lf 125908377247941) (lf 130307497500845) (lf 139649252048936)) (node (lf 101716705222793) (lf 1695823) (lf 141304224653533) (lf 2064496)))) (node (node (node (lf 1597573) (lf 1053944579064430754) (lf 62128917192783) (lf 1153061709118619886)) (node (lf 13892968591) (lf 12550856883) (lf 8255152219) (lf 3195187)) (node (lf 1532059) (lf 12685058221) (lf 59380406452260) (lf 123154966773776)) (node (lf 30239724216359) (lf 127007486173319) (lf 1076488969238724782) (lf 16912924726))) (node (node (lf 11074084997) (lf 15906349229) (lf 5839167571) (lf 3293443)) (node (lf 3422740499) (lf 846777897163571348) (lf 16980353243) (lf 3260747)) (node (lf 103364428988556) (lf 17114325179) (lf 135805726957799) (lf 14228414548)) (node (lf 100617059360903) (lf 1695949) (lf 2023651) (lf 14227996756))) (node (node (lf 13355786375) (lf 16040468655) (lf 50583239802948) (lf 3211543)) (node (lf 12147925139) (lf 1107989974287311026) (lf 69825364451415) (lf 3162467)) (node (lf 417827) (lf 1630403) (lf 1958123) (lf 17046986878)) (node (lf 101716168335525) (lf 7315628109) (lf 2056315) (lf 126459138850916))) (node (node (lf 756683911430455428) (lf 62125695639569) (lf 51682885550102) (lf 3195173)) (node (lf 47832446984199) (lf 4501284810151336230938) (lf 123709823844560) (lf 3342703)) (node (lf 88255274378863047984037892) (lf 1026937276964839618) (lf 1957999) (lf 117659824472116)) (node (lf 6789194545579406164104) (lf 6375989319) (lf 1153060609606910172) (lf 6789194545579406164104)))) (node (node (node (lf 1335443) (lf 7315267629) (lf 62128917192781) (lf 1153061708850118846)) (node (lf 792713258540826760) (lf 1482805) (lf 4501428942933745877018) (lf 3326271)) (node (lf 14698373275) (lf 1135011022429913260) (lf 1062977070778040516) (lf 9664593936)) (node (lf 56627600613383) (lf 5436399685) (lf 62129789829200) (lf 15033983072))) (node (node (lf 11074183301) (lf 3288719399) (lf 5839151123) (lf 3178761)) (node (lf 10403094675) (lf 1499191) (lf 139103322218701) (lf 3293521)) (node (lf 120958896734348) (lf 17114325167) (lf 131407143297191) (lf 15033720928)) (node (lf 6715398561535624495238) (lf 1695939) (lf 2056403) (lf 125358687682646))) (node (node (lf 891803995215036551) (lf 12819226767) (lf 117112149942421) (lf 3326231)) (node (lf 117110136283283) (lf 101717107974313) (lf 12913288357382577635406) (lf 3342691)) (node (lf 1466531) (lf 6778626117) (lf 62129722662989) (lf 116559507521576)) (node (lf 128104984289447) (lf 15906513101) (lf 1702429936633724986) (lf 139653278580836))) (node (node (lf 13758505101) (lf 97318457409704) (lf 135254427492562) (lf 3162407)) (node (lf 14563844233) (lf 12819325083) (lf 1153045214430691536) (lf 3219847)) (node (lf 125905692598437) (lf 1630279) (lf 69826572574799) (lf 15772057652)) (node (lf 8560118009301034107016) (lf 7449731087) (lf 1153060608667254972) (lf 8560118009301034107016))))) (node (node (node (node (lf 155655) (lf 1433773) (lf 16040714439) (lf 69826438225983)) (node (lf 9731956871) (lf 3557187603) (lf 14564384981) (lf 3326247)) (node (lf 14497022100) (lf 1548349) (lf 1876069) (lf 10939924496)) (node (lf 125906229502117) (lf 5839052807) (lf 13503521126143398363182) (lf 116560447045686))) (node (node (lf 2483101701) (lf 12685025453) (lf 62128917192721) (lf 17249042656)) (node (lf 936845489248239752) (lf 32988906012692) (lf 53332555767885) (lf 3227975)) (node (lf 14832328853) (lf 8523341879) (lf 1892455) (lf 12080021539)) (node (lf 88859811120685952352403462) (lf 4698177544) (lf 1007699) (lf 2064579))) (node (node (lf 1543577607) (lf 7449468967) (lf 14430134419) (lf 3178765)) (node (lf 945853788618653843) (lf 34088551858198) (lf 16980353237) (lf 3342685)) (node (lf 12751945870) (lf 4094042145) (lf 9076870068535266164902) (lf 1925155)) (node (lf 26940786663461) (lf 1053962173398220994) (lf 1126035161941164210) (lf 139652339056726))) (node (node (lf 9740061023700435124228) (lf 3288719401) (lf 990910679573102740) (lf 3178785)) (node (lf 14295408773) (lf 1531963) (lf 53332555735073) (lf 3309933)) (node (lf 29139809902597) (lf 46734412128261) (lf 1639370194458083372) (lf 15771959336)) (node (lf 97318121808009) (lf 15906611405) (lf 17114816699) (lf 1925232)))) (node (node (node (lf 1106053) (lf 1925295) (lf 1712209) (lf 69826371108926)) (node (lf 113811198713999) (lf 12282405043) (lf 1794139) (lf 3260715)) (node (lf 155037179535378) (lf 12685107381) (lf 59380406698052) (lf 13087408144)) (node (lf 8412490009117514285188) (lf 12027736550504854511622) (lf 140203773452463) (lf 126456051843126))) (node (node (lf 4630814725) (lf 11611185293) (lf 123159329751244) (lf 3227907)) (node (lf 3422724115) (lf 99517816152213) (lf 15101305051) (lf 3162443)) (node (lf 14832279693) (lf 11732696719070832541742) (lf 60480052543526) (lf 1597475)) (node (lf 100616656707719) (lf 745549) (lf 679987) (lf 125358553464916))) (node (node (lf 4764917767) (lf 11879702695) (lf 51132995625029) (lf 3293461)) (node (lf 1243022085866012676) (lf 105015777091751) (lf 53332690001999) (lf 3293535)) (node (lf 1335331) (lf 4161142816) (lf 15638249640) (lf 2064419)) (node (lf 26391030841352) (lf 7315529805) (lf 16577781975) (lf 15033303136))) (node (node (lf 9731907717) (lf 7583703085) (lf 51682885648454) (lf 3293473)) (node (lf 14295670933) (lf 4228341811) (lf 53332488618016) (lf 3260783)) (node (lf 55528894341157) (lf 117111747289221) (lf 139104127393965) (lf 100067638165556)) (node (lf 128105521225897) (lf 5436465223) (lf 141304224653501) (lf 17046683760)))) (node (node (node (lf 1204359) (lf 1417261) (lf 62127843434513) (lf 9445881521099734106302)) (node (lf 927837190414786694) (lf 12282388627) (lf 6376087635) (lf 3178813)) (node (lf 1794203) (lf 139100905971885) (lf 130307766132933) (lf 125353990062096)) (node (lf 56628003282983) (lf 127008023044231) (lf 1144045712696787118) (lf 139650191573046))) (node (node (lf 13221568645) (lf 15906218125) (lf 6107603027) (lf 3318163)) (node (lf 5570224147) (lf 828761849185206420) (lf 123709890928845) (lf 3293515)) (node (lf 120956615032972) (lf 12819292335) (lf 131407277777095) (lf 14362001443)) (node (lf 127005875364007) (lf 1679555) (lf 2023635) (lf 16913170516))) (node (node (lf 11208351879) (lf 12819226791) (lf 50583239802900) (lf 3227927)) (node (lf 14295408787) (lf 1107986675685277862) (lf 69825364418639) (lf 3195235)) (node (lf 811043) (lf 1728707) (lf 1925347) (lf 98967321215016)) (node (lf 128104447402149) (lf 3984911095072614285324) (lf 8523833435) (lf 15772450916))) (node (node (lf 1206988890464952324) (lf 7583703057) (lf 119311441748167) (lf 3227941)) (node (lf 1252030384766599174) (lf 12819341499) (lf 140752589652184) (lf 3252619)) (node (lf 88255274414894044026257412) (lf 954875284410613892) (lf 69826572574823) (lf 123157382692916)) (node (lf 8560081976655523119240) (lf 7449731143) (lf 1153060609606910140) (lf 8560081976655523119240)))) (node (node (node (lf 1597587) (lf 4094009381) (lf 62127843418129) (lf 1148555360443678910)) (node (lf 936828446616682632) (lf 33538661834789) (lf 14698569883) (lf 3350935)) (node (lf 14698111123) (lf 1564735) (lf 1062977070778040484) (lf 16912613392)) (node (lf 56628540203047) (lf 4765294601) (lf 62129789829168) (lf 15302418532))) (node (node (lf 13221666949) (lf 4228259887) (lf 14430150867) (lf 3211529)) (node (lf 12013707411) (lf 34638307680295) (lf 15101305037) (lf 3178845)) (node (lf 12819062927) (lf 1144019321196298414) (lf 9076870068535266394310) (lf 15301640227)) (node (lf 8486322024707362447522) (lf 1794255) (lf 2056371) (lf 126458199326806))) (node (node (lf 1122313) (lf 16040583343) (lf 990910679573217476) (lf 3162395)) (node (lf 1220741) (lf 12416639157) (lf 1843297) (lf 3178861)) (node (lf 1859747) (lf 6778691653) (lf 62129722662957) (lf 117659019165736)) (node (lf 101716168335497) (lf 14027432077) (lf 17114833147) (lf 15772467302))) (node (node (lf 11610988677) (lf 97318457409680) (lf 1108004270019068102) (lf 3211559)) (node (lf 14564139157) (lf 16845889723) (lf 1859683) (lf 3277179)) (node (lf 99517145063557) (lf 5839118407) (lf 69826572574767) (lf 12080513076)) (node (lf 385069) (lf 4058707078566841466894) (lf 2089087) (lf 385069))))) (node (node (node (node (lf 286727) (lf 1925293) (lf 13893165199) (lf 69827176546398)) (node (lf 113809185431687) (lf 3959873587) (lf 15101272279) (lf 3162411)) (node (lf 118759605043336) (lf 4094124085) (lf 59930162520101) (lf 92368640737296)) (node (lf 125905692565637) (lf 6912794631) (lf 13503584177088541343790) (lf 117659958689846))) (node (node (lf 4630585349) (lf 11879686285) (lf 101553901350691461298487312) (lf 3162371)) (node (lf 1204243) (lf 29140413874196) (lf 1567305453124927564) (lf 3260743)) (node (lf 12684845197) (lf 8523341871) (lf 56631493189671) (lf 12080930868)) (node (lf 100617059377319) (lf 5369282568) (lf 1007667) (lf 17047249022))) (node (node (lf 2617319431) (lf 4228243471) (lf 14698569875) (lf 3178773)) (node (lf 1220629) (lf 30239925518358) (lf 16980353229) (lf 3211615)) (node (lf 1556622) (lf 4161241136) (lf 9076870067985174806694) (lf 1925283)) (node (lf 22542605918217) (lf 1679437) (lf 17114783975) (lf 125359358771296))) (node (node (lf 9731907719) (lf 62125695688745) (lf 1761367) (lf 3211553)) (node (lf 14295670933) (lf 4228358203) (lf 53332622934096) (lf 3342701)) (node (lf 55528894308389) (lf 55531042021381) (lf 139104127590605) (lf 11275206696)) (node (lf 128104984289445) (lf 15906480269) (lf 16846119099) (lf 2064619)))) (node (node (node (lf 1204357) (lf 1532067) (lf 6510223439) (lf 572024230268092478)) (node (lf 11745222791) (lf 12550840499) (lf 6376104027) (lf 3309867)) (node (lf 155037179789339) (lf 139100906021045) (lf 59380406698020) (lf 116557896908816)) (node (lf 8412526040113556504708) (lf 127008023109831) (lf 131407143362735) (lf 15772074038))) (node (node (lf 9463472261) (lf 15906218149) (lf 114912791199888) (lf 3252619)) (node (lf 5570207763) (lf 101716973625493) (lf 139103053766869) (lf 3195211)) (node (lf 14832607381) (lf 12819325111) (lf 56631426072614) (lf 1597603)) (node (lf 127005875314855) (lf 745551) (lf 67076786634802) (lf 126458065109076))) (node (node (lf 4765048839) (lf 12819243183) (lf 51132995624981) (lf 3326229)) (node (lf 1243039678052057092) (lf 855785096552530086) (lf 69825498701911) (lf 3318163)) (node (lf 303139) (lf 4026925088) (lf 15638233256) (lf 2064547)) (node (lf 26391030824968) (lf 6241755205) (lf 16577781943) (lf 16913268832))) (node (node (lf 11342520453) (lf 3288670225) (lf 51682885648406) (lf 3326241)) (node (lf 117110136283269) (lf 4228341787) (lf 141302345474265) (lf 3285391)) (node (lf 55528894275589) (lf 125907840311429) (lf 1067481769849749676) (lf 13087703092)) (node (lf 128104984289417) (lf 6376005711) (lf 141304224522429) (lf 17047715966)))) (node (node (node (lf 1335431) (lf 3288703013) (lf 6510223437) (lf 1153061709118619838)) (node (lf 26940249612297) (lf 12550824083) (lf 8255168603) (lf 3326269)) (node (lf 12550627475) (lf 16980091061) (lf 130307766132901) (lf 126453501706256)) (node (lf 30239321546759) (lf 963883583311200390) (lf 62129856946257) (lf 14228676692))) (node (node (lf 11074117765) (lf 8707709976289488437388) (lf 5704933395) (lf 3326211)) (node (lf 3422773267) (lf 846776247694688404) (lf 139103322218709) (lf 3342667)) (node (lf 120958896783508) (lf 140200551833775) (lf 131407277777063) (lf 14362632278)) (node (lf 127005338427527) (lf 1794253) (lf 2023603) (lf 139652204838996))) (node (node (lf 13355835527) (lf 11745419407) (lf 46734747664404) (lf 3277079)) (node (lf 12147925139) (lf 1107989974287311014) (lf 12913153249393756520526) (lf 3228003)) (node (lf 1351843) (lf 1613893) (lf 2056427) (lf 100066832859176)) (node (lf 101716705222823) (lf 14027432133) (lf 8523833403) (lf 15301738596))) (node (node (lf 9731940485) (lf 97318524493969) (lf 1108004270019068102) (lf 3309861)) (node (lf 1252047976952643590) (lf 12685107355) (lf 140752589652176) (lf 3162491)) (node (lf 99517413531813) (lf 1026932878448541828) (lf 62129856897103) (lf 125356405981236)) (node (lf 8560118005452542083208) (lf 5302181903) (lf 1153060609606779068) (lf 8560118005452542083208)))) (node (node (node (lf 873787397950718084) (lf 7315234853) (lf 7584096337) (lf 141304359002337)) (node (lf 7674638247921714299016) (lf 29140480991253) (lf 1126020867820241050) (lf 3227973)) (node (lf 14698373275) (lf 4228341815) (lf 1044961022799544484) (lf 139647641436176)) (node (lf 56628540137479) (lf 5436399625) (lf 62129789599792) (lf 15436636262))) (node (node (lf 13221798021) (lf 7449485359) (lf 14698586323) (lf 3227913)) (node (lf 14161191059) (lf 30239992635415) (lf 16980386013) (lf 3244381)) (node (lf 12751945870) (lf 4228358193) (lf 9076870068535266394278) (lf 15302156388)) (node (lf 8486285992611741450374) (lf 1925327) (lf 1859795) (lf 15772336214))) (node (node (lf 2751537159) (lf 16040452239) (lf 990910679573217428) (lf 3195163)) (node (lf 1482901) (lf 12416639145) (lf 53332690051153) (lf 3195245)) (node (lf 1351717) (lf 5704818693) (lf 62129722466349) (lf 123156577386536)) (node (lf 128105521160359) (lf 14832738501) (lf 16980599003) (lf 15435956326))) (node (node (lf 13758472325) (lf 1466419) (lf 135254427492550) (lf 3227943)) (node (lf 14564139145) (lf 12550824091) (lf 6913040483) (lf 3309947)) (node (lf 125906229469349) (lf 6912860231) (lf 69826438291535) (lf 16912908340)) (node (lf 483373) (lf 14027448519) (lf 69827243663455) (lf 483373))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11b23f8c38308d9 0xb5a3f9c389099a 0xb4a167c2cf0b6e 0x5f415c42d7851a) (w 0x10cc23747f581d2 0x37406f818a8fef 0x8ac11681328ff3 0x1ff62d2860a8ff7)) (q (w 0x11da3ffc24f028d 0xe0c23948018b92 0xcac0c982c29007 0x19c434581730406) (w 0x189c31686290c5e 0x97c04a48058016 0x16dc2e0853e900f 0x202e2ba86089013))) (q (q (w 0x20362da85bb0c25 0x182c407c5a70589 0x204e2d6846e9023 0xb1240ac5bb08bd) (w 0x17742f948178502 0xa5c14a833c9033 0x207621984549037 0x4ca40fc5c908f5)) (q (w 0x11fa410c11101ae 0x1a0223cc4790b6a 0x13fc295447f8dde 0x208e073845e8d03) (w 0x1b8a412c6fb0d5d 0x12243af46e38dde 0x17742fb48278eb6 0x177418a85f69053)))) (q (q (q (w 0xce4167482b8c3e 0x20be2d48510905b 0x20c62e5833905a5 0x181a419c281054d) (w 0x20de23688358b4a 0x84a41cc5dd0be9 0x55c0bb817f0faa 0x20f6192860a9077)) (q (w 0x20a241fc1b100b5 0x1bec32f48418c3e 0x210e32980f48cbf 0x402422c5b70565) (w 0x8c419484781be 0x90c1614849804a 0xc741a64243848e 0x212e2ac85f8848f))) (q (q (w 0x18d432c484d8942 0x19662de85f48c6b 0x1eda427c1910585 0x1eca428c78101ce) (w 0x167a429c77d01ce 0x174c30548558aea 0x1a3c36786b490af 0xb5242cc2030762)) (q (w 0xa44159485b835a 0xfdc1fd883690bb 0xfee0bb82b887ef 0x1a4610186390d21) (w 0xb4a41bc43d08bd 0x6b4167485f8b96 0x218e219845690c3 0x1442432c29505a5))))) (q (q (q (q (w 0xc5c2fb48678b56 0x195637a865490d3 0x21ae06f80e10ee1 0x1db2436c4c508bd) (w 0x1d5a437c75505be 0x21be43782e105ba 0x3d432dc6390cb5 0x21ce111821290e3)) (q (w 0x21a243ac3250699 0x31243bc4c50bba 0x21ee14a88798222 0xc5c159487d81b2) (w 0x3b4440c28d10ff 0x221619882129107 0x7da443c4ff0a21 0x17ea444c15702b2))) (q (q (w 0x1754305488b8ab2 0x16d42e182d4911b 0x22462ef849e911f 0xb52449c5cb05a9) (w 0x16b422b489584fe 0x1a3e3478202912f 0x183244cc4bf09f5 0x12fc434489b8aea)) (q (w 0x111c08c849e913b 0x13fc2ba852a8233 0x22862e882d4913f 0x228e0ac815b0e56) (w 0xb0a452c1670551 0x16b415248a7864a 0xec441286e89153 0xe8a456c5851157)))) (q (q (q (w 0x177430948af86ae 0x22ce37a862c9163 0x15c245ac00b0d16 0x22de28d851f045e) (w 0x118a45cc3150425 0xad415c85c30bde 0xc3e18788b89177 0xec400588b30d61)) (q (w 0x22e614082a29167 0x13b245ec4cf08d9 0x12cc24f48bf8292 0x159c28e48c1822a) (w 0x231614082c29187 0x231e18883190425 0xfa62b6803d07d1 0x51c0a082fb0679))) (q (q (w 0x18de31c86369193 0x143231cc2910189 0x233622988cb8b52 0xacc197822b0425) (w 0x233e14682d7056a 0x179c468c2930b89 0x35c42e48d38886 0x23560b381c890bb)) (q (w 0x11b246bc2930425 0xc9446248d98866 0x23762ef85c491b7 0x144246fc15f054d) (w 0x107c27648e182ce 0x9340eb81ba91c7 0x239e2f2821291cb 0x13aa474c2710399)))))) (q (q (q (q (q (w 0xd7422948eb884a 0x18bc316800a91db 0x18be08981428c5b 0x1bca477c35d0eed) (w 0xd743c548f18d22 0x23d6131834c91e7 0x5640da88d705a5 0x23e6063845891ef)) (q (w 0x84a47dc28d0561 0x107c1d348fd8356 0x22d645a820291ff 0xe8a480c42109d9) (w 0x1a2c1014903883e 0x24162d582c28d17 0x84a358c6b10761 0xe8a189c313061a))) (q (q (w 0x16f415b490786ba 0x242e08a849e9213 0x107c483490d8bc6 0x24462b5851c921f) (w 0xa9a489c27111a9 0x8ac1594915912e 0x3060608298922f 0x147214cc0770275)) (q (w 0x169c30549198ad2 0x247625284529237 0x189e31486270015 0xf12314c55711cd) (w 0x177430a48e7822a 0x23960ac88e4923f 0x9242c2832111e1 0xb1a478c6070c16)))) (q (q (q (w 0xdc428f49218b5a 0x249619c861c9247 0x292493c111026d 0x282494c07904f2) (w 0x1be432e40a180f2 0x24ae1b884648cbb 0x24b622082950b89 0x187243ec44110f9)) (q (w 0x1ec216492f8666 0x272498c09b0146 0x45409b493380da 0x24de088813e926b) (w 0xe9a05dc0bb0281 0x10f423d493980ba 0xc0417f85c49277 0x24f602e81008603))) (q (q (w 0x20961d888250d8d 0x1dc499493f89b6 0xc6e17b831a9267 0x17940dd83310c39) (w 0x24ba198c1590416 0x95c04a492f8bca 0x250e137834e9283 0x51c0a1840711cd)) (q (w 0xffc27948e786a6 0x251e2d5850e928b 0x168c3074949854e 0x16a4295460f8a56) (w 0xac24a6c4711297 0x8a42fa85bd0446 0x254621183a6929f 0x28a4a9c0930289))))) (q (q (q (q (w 0x15d430349558112 0x256603c813a92af 0x11da4adc58d0425 0xd5c290495d8886) (w 0x258627f852c92bf 0x16524b1c05905a9 0x8b409d4965880a 0x15fc2c0885892cf)) (q (w 0x25ae2d4852e92d3 0x4224b6c5030a7d 0x15d4296496f80a2 0x42c01982b492e3) (w 0x168c295497381c6 0x25de1bd854692eb 0xc408249798ae6 0x37c15c497b8212))) (q (q (w 0x25fe21183a892fb 0xe0c297498180c6 0x11c24c2c4ff1307 0xdec297498792d6) (w 0x262e25f85f69313 0x24ea181c1130605 0xcc15c498d8906 0x44c09b40318062)) (q (w 0xe0c4b5846c931f 0x26462fa87e692d7 0x264e3d985750f5d 0x11c24cac3830f81) (w 0x93c43949978706 0x2666029854290e7 0x150a4cdc5c10561 0x170415a499d8b8e)))) (q (q (q (w 0x26862e68546933f 0x148231bc6370015 0x18c1d449a38452 0x269e21185a0934b) (w 0x51a4d4c1b905a9 0xcdc44249ab8112 0x26b60c482b4910b 0xa3416b825505a9)) (q (w 0x21562118854935f 0xb3a48bc9170569 0x26ce0c889b1863a 0x18724dac5750b39) (w 0x26e618e89b78ae6 0x51a4ddc31d05a1 0x26f619a82cf04ae 0x14ba4dfc88505ad))) (q (q (w 0x26bc46749c189fe 0x26fe2e589be919f 0x1faa4e1c3830749 0x17124e2c71d04e6) (w 0xaec45149c7817e 0x272625b845e9147 0x20c24e5c03508c1 0x16e429049cd851a)) (q (w 0x185a4e8c5f3139f 0x274e31482130666 0x186630c85b10c35 0x63230dc35d0fb1) (w 0x201a4eac037045a 0x1544a048078812 0x27560ab89d49283 0x164a0dec1590379))))))) (q (q (q (q (q (q (w 0xd4c1cc45938aa6 0xe5e1a983968733 0x11221b9c35106e5 0xd441ba444986aa) (w 0xdde1a8837686eb 0x6ea1bcc35106f1 0x5640e041bb82b2 0x6fe0ac81be8383)) (q (w 0x15ba2cac5530b29 0x15442b8456f8aa2 0x6360ab818c8ae3 0x63a0c5c1570315) (w 0xbfc060418f82ae 0xbfe16e89cc8183 0x2592439c15710e5 0x5440d049658aa6))) (q (q (w 0x6960a881a48343 0xa2a0d1c1510345 0x55c3fc428b82a6 0x5c60a781708ff3) (w 0x5d20b9c14f02e5 0xc544a74175829e 0x23de2e788f6929f 0x1ffa1fbc4d507ed)) (q (w 0x53c402425184a2 0x18ce319800a900b 0x2a315c62b0015 0x1a1c101400b8c62) (w 0x1a1e34482028c63 0xa2a101c68d0405 0x1ab41d8428b8d26 0x1a3635783b08d13)))) (q (q (q (w 0xec2349c6b30761 0x1adc1d846ad8d6a 0x1abe36b85008763 0x1402359c6db0a01) (w 0x1b6428046b58daa 0x140636985008d6f 0x176a369c6fd0bb5 0x1bfc2ed46d58e02)) (q (w 0x176e37b85da8daf 0x19ea328c6f90ca1 0x1be4318467b8df2 0x1a2637c86888c63) (w 0x176a280c6f90a01 0x1bec32445db8df2 0x19ce37d86728c93 0x18aa36cc6fb0dbd))) (q (q (w 0x1bec343462b8df6 0xa2e37d828a8d0f 0x1ad2346c6fb0d19 0x1bd431f46b58df6) (w 0x192e37a864a8c7f 0x19fa33ac6f50ce9 0x1bd434f467f8dea 0x1a9637a86a48d3f)) (q (w 0x1bb2357c6f50d5d 0x1bbc35346db8dde 0x2e377800a8d4f 0x1a4a101c6ef0405) (w 0x1b3c32046938dde 0x1936367864c8c83 0x19b2330c6cf0cc1 0x1b3c350466d8d9e))))) (q (q (q (q (w 0x1aa636786a88d43 0x1b0a35dc6cf0d75 0x1b3c36646c38d9e 0x18ce36786328d9b) (w 0x1a6a356c6cf0d59 0x1a7433c469b8d3a 0x198e34e86628cf3 0x190a342c69d0d09)) (q (w 0x1a7432746438d3a 0x1a5e34e86968c9f 0x7a337c69d0cdd 0xeec00f469d8f42) (w 0xd561aa801e8777 0x7a1a8c351003d 0xd4c00f46cf8e5a 0xed61da801e86a7))) (q (q (w 0x7a1e0c3c1003d 0x1e7400f46df8eb2 0x1bbe3cb801e8ddb 0x7a37ac7a5003d) (w 0x1e8c00f46f78f4e 0x1bee3cc801e8df3 0x7a37ec783003d 0x1e6c00f46ff8f3e)) (q (w 0x1cb63b7801e8e03 0xf1200fc70d003d 0x1cbc1e2401d803a 0x4e00983c48e1b) (w 0x1c3200cc0190789 0x1d1c34e43c58e8e 0x3060ad80c08d3b 0x1aca367c14d0d9d)))) (q (q (q (w 0x55435b46b382aa 0x14060aa85008d6f 0x1aba35ac1550d69 0x1c8c36f46af82aa) (w 0x1bb639f86ec8dbf 0x1bd2377c7330ddd 0x1d4c37b46f58e9e 0x1be63a586f88def)) (q (w 0x1bf237dc7370df5 0x1d0c37f46fd8e56 0x1c0639d87008dff 0x7a386c7270e59) (w 0x23dc167401f8e0a 0x1cb62d582a68e0b 0x144a397c1671291 0x219c151475982ce))) (q (q (w 0xa0c45a476f82ce 0xa940b28783850a 0xcc0c647978552 0x150a3ccc2b5122e) (w 0x17da3cdc1af0b9e 0x1e7e2b7879d8466 0x217a3d0c2810549 0xe0c3bc47a3910a)) (q (w 0x10ec1c2862c8f4b 0x1de23d3c46f08e6 0x1f6a42fc77d0aea 0x9d41a648f786ba) (w 0x27360be82b49293 0xd423cfc79f0be5 0x275e23288230882 0xa8a4ecc1af0a7d)))))) (q (q (q (q (q (w 0xd5c23149db82ce 0x151c2b9860893bb 0x26a4efc5b90ba6 0x22ca4f0c24f04b6) (w 0xea2459c437086a 0x106c27649e3883e 0xae40af851093cb 0x116422980c70b52)) (q (w 0x27a644b82a493cf 0x6560ca819b1169 0x7224f5c5dd0c2d 0xc2a4f6c15f0322) (w 0x223234ac6310d2a 0x106c1d849ef8996 0x2c408649f18826 0x27d62ad859a93e7))) (q (q (w 0x16824fbc19912c1 0xc0a426c4ed109a 0xb040e649f9851e 0x27f62b9861293f7) (w 0x16ba4ffc271069d 0x53c0e44a018d6e 0x110c4604a0382a2 0x111406248c18bbe)) (q (w 0x35c0888291140b 0x1ab43728564940f 0x282e14482c49413 0x13a2506c4a308a5) (w 0x27aa507c4a30996 0x12844454a118b92 0x28561f2856e9427 0x213250bc5ad0589)))) (q (q (q (w 0x1740e74a19883e 0x2140a34a1b82be 0x279625289e4943b 0x287e34486bd0951) (w 0xfc1bb4a21891e 0x17e2511c3e1056e 0x6642974a25898a 0x28a61f285f6944f)) (q (w 0x142e0e7850b0b41 0xb0a515c0770149 0x129442c4a2d8b4e 0x182c273857b0bae) (w 0xb1a517c9ef0c1a 0x128422a4a31832e 0x166a51ac5f91467 0x1e404d4a378ab2))) (q (q (w 0x107c2cf4a39810a 0x28f6063845e9477 0x118c1f1803906ed 0x16ba51fc0ed0276) (w 0x172430e4a41850e 0xadc2e18a3e9487 0x1822522c13b13aa 0x1832523c23d047e)) (q (w 0x11f2524c23d047e 0x1b742b14a4b8ba2 0x293e10d8a4d8d12 0x8f411d8a2d148d) (w 0x29460158512945b 0x27aa529c21b0ac5 0x16ac2974a558672 0x29662e4848094af))))) (q (q (q (q (w 0x16ba52dc23d0585 0x53c0e54a5d89fe 0xd8c4664a5f82a2 0x298e026852e94c3) (w 0x22ca532c4ff0a1d 0x299e22a845906c6 0x29a61f983f90a55 0xb0a531c04b14c5)) (q (w 0x13fc2864a6b863a 0x29460b48a5094db 0x29be1e783d30a25 0x17da538c5d105b1) (w 0x1b9a539c2b70b7a 0x182a53aca530d22 0x29e61908a778bae 0x298a53dc3d30a19))) (q (q (w 0xc141a44a7d89fe 0x17ca540c31d14ff 0xfc43034a838ab2 0xe9a542c4d109d6) (w 0xfc1a84a87881e 0x43632f810c9513 0x72a32fc1b505b1 0x643764a8b8052)) (q (w 0x185a546c013003a 0x6440e64a8f8c4a 0x2a4e18e860a9523 0x2332544c1571511) (w 0x11e254ac3c9079a 0x1bac2c24a9786f6 0x2a6e2eb86089533 0xb6254ec3df0081)))) (q (q (q (w 0x1bcc2c24a9f8322 0x2a8e35286b09543 0x9ac3474aa5871a 0xc9c1a64aa784ca) (w 0x2aae26287c29553 0x7400980190df5 0x1a641964aad8f7e 0x2ac621a8452955f)) (q (w 0x14ba559c5e10bf1 0x66427f89f707ea 0x2ad618e87fc93ef 0x117c23083df06ed) (w 0x2ade00780db07bf 0xdda55cc3570749 0x26242404abb8026 0x134426586ac9313))) (q (q (w 0x134426586b0957b 0x2b0624784da957f 0x1ab4506c4351419 0x2b161ff842c9587) (w 0x1fa2563c42109d5 0xac2564c5570c26 0x2b22565c15b02ae 0xdec2404ac98aa6)) (q (w 0x12042df8542959b 0x7400c86f8959f 0xc944084ad18fca 0x36e06d84609023) (w 0x2b4e0af81990391 0x164a56ac4c70275 0x2b5e50888b104ba 0x4ea56cc44506a9)))))))) (q (q (q (q (q (q (q (w 0x21404d4adb80f6 0xe8c1f984ea95bb 0xf841bb4adf881e 0x2b8e53484ea95c3) (w 0x2b96191819d0585 0x14aa573c19f058d 0x2b8c1f8c3f107da 0x2ba61bd83a295c7)) (q (w 0x5c2575c6e90b0d 0x10141cc4aed843e 0x195c07a4aef8a6a 0x3cc0d14af18016) (w 0x2bd606f82b295e7 0x269a57bc5cb123d 0x2bee3b38af984ea 0x119257ec4490b89))) (q (q (w 0xe0c3b14aff896e 0x26a62e789a89603 0x11ea581c35d0749 0x1444cc4b05890e) (w 0xb5402881069333 0x2c262ac850c960f 0x13aa42bc8570bed 0x19c36f4b0b883e)) (q (w 0x2c3e447847c961b 0x422588c4250b41 0xdfc2954b1380ce 0xe0c1d14b158aee) (w 0x201c30e4b1786ae 0x63648b818c9633 0x216258dc5690bf1 0x182c1fa857d0bae)))) (q (q (q (w 0x2c6258ec46d0c1a 0x15cc4974b198b7a 0x2c861ae89e6963f 0x24f2591c41f09cd) (w 0x37436f4b25818e 0x140c28e4b2781a2 0x37403681009653 0x2cb621e847c9657)) (q (w 0x181a597c41f0b41 0xfdc1fe4b318af6 0x14421fbc57b06fa 0x232c22b43fd86ba) (w 0x2cce1ae84589197 0x2cd6247849508a9 0x2cde0a881530585 0x2ce622e803d08bd))) (q (q (w 0xae415982911511 0xa042d74b3b88c6 0x2cfe12f8146967b 0x12244114b418c32) (w 0x2d0e04981469047 0x2d16170817f0571 0x207a520c2eb1481 0x13ca5a3c43d090a)) (q (w 0x74429f4b49881a 0x2d3602e83a49697 0x62a5a7c5cd08f9 0x14642314b51845e) (w 0x2d562ee889c96a7 0x40a5abc5670bf1 0x2d6606e813b005e 0xd325adc0710201))))) (q (q (q (q (w 0x12d42324b5d84de 0x2d7e1c88478896b 0x12025b0c0c70549 0x3844364b638722) (w 0x2d9e21e848516cb 0x28a5b4c5bb0bed 0x16ec23d4b6b84a2 0x110422f4b6d8b62)) (q (w 0x2dc611a857096df 0xd1a5b9c5030a3d 0x100430c4b75864a 0x2de62dd85f296ef) (w 0x2dee1eb83db08ba 0x13ca5bec07b0271 0xc941624b7f897a 0x167a5c1c2811703))) (q (q (w 0x15c25c2c2750846 0x110c23d45718466 0x2e26138859e970f 0x20de0738485106d) (w 0xb525c5c1491291 0x2d4428d4b8d852a 0x16825a8c5bf0a3e 0x2e462fc8b8f8ab2)) (q (w 0xb62123c2470c39 0x172c2e18b938672 0x2e5e18e8346972b 0x24925ccc40d09ed) (w 0xa7c2d74b9b8b96 0x156446385f8853f 0x2e7e25b845c973b 0x2e8625b861f1031)))) (q (q (q (w 0xad25d1c1af05a9 0x14c5874ba581ce 0xd1a587c5d100a2 0x24ea5d3c31d04c6) (w 0x12842fc493b8ba2 0x2eae14682b49753 0x2eb60bf80d30569 0x6925d7c2f1068d)) (q (w 0x8b40c54bb18cfe 0x2ed602b81469767 0x1aee21386bb0d05 0xaca5c9c5cb1725) (w 0x5fc5d54bb785b6 0x204c1634bb985b6 0x4c00e86ee9777 0x27e25dec7b10032))) (q (q (w 0x38c37749f98666 0xe5456c4bbf81a6 0x2b662e6847908f6 0x20fe1ca8085107d) (w 0x2f0606880dd0ddd 0xb1c18f80a91169 0xac245ac2c315ca 0x11c25e1c17f051e)) (q (w 0x171c29e4bc58866 0x15042e68396978f 0x123c1d84bc98a7e 0x173c4684bcb87a6) (w 0xca4195885891a3 0x2f3e01f818a979b 0x2aca3cdc5030f35 0x18da559c213118e)))))) (q (q (q (q (q (w 0x22425e8c0c90196 0x185a448c4ab0886 0x16ec2da8bd38c3e 0x2bde4428af697ab) (w 0x8cc5ebc2f50425 0x2b425ecc5f70be6 0xa92568c7e50026 0x35423047838f06)) (q (w 0x2f6e245810488c3 0x11b45eec39b09cd 0xa140168af097bf 0x114415282a90502) (w 0x2f86243847895e3 0x1e6a2b5c56b0a41 0x28c40b9479b8a92 0x1a2c319867501e6))) (q (q (w 0x125c36a4be38d1e 0x97c204859297cb 0xb1c027847097cf 0x1ab436b4be981e6) (w 0x2fb6219899697d7 0x1b3a5f7c37b08e5 0x5444c14bf181d2 0x3bc4e6498382aa)) (q (w 0x27361388a0281df 0x280e0aa814f07f9 0x220e3a682db1105 0x2fce0bf83170561) (w 0xa345f98a030e79 0x220c39882db0e9a 0x2fce2b98af69107 0x25b25f8c0d317e1)))) (q (q (q (w 0x2ea4229496d836a 0x1744234ba98866 0x1c840a781510396 0x11ba441c2dd1106) (w 0x229c3a84835906a 0x2fde2e182b497eb 0x1c84084805d14bd 0x1ac5f8810497f3)) (q (w 0x2fd25f8cbf90212 0x27343a44bf58c3e 0x2fc41708bf98e42 0x1d042e3861697e3) (w 0x174c4c1831d0ea2 0x5442d78b37114e 0x1ca4219815502a6 0x1cd424487311106))) (q (q (w 0x5445fa8bf1090e 0x2fc6441872902a6 0x1ca25fac1851231 0x1ca459b8883064a) (w 0xc142fc48839106 0x16841a784a10ab2 0x10940a48bfb89da 0x37c5ad4bfd84ea)) (q (w 0x2ff438189cd0e42 0x2fc439c85dd0e92 0x20fe034883e97e3 0x273439082e117e1) (w 0x220c3a84bf18e92 0x1284273488397e2 0x2ffe2b9861897e3 0x1202600c3e106e9))))) (q (q (q (q (w 0x301630e8c038b76 0x25c60aa815112e1 0x301e22081110c71 0x2d6a441c8830e99) (w 0x1740e54c0985c2 0x303645585869817 0x303e29f8405072d 0x1b3a608c06b0201)) (q (w 0x40416a806f052a 0x304e2e781af1822 0x222a60ac5730b35 0x3d441a488b860a) (w 0x176c344857b09aa 0xf3c25386bd0ca2 0x115422b88330926 0x8040a78009000e))) (q (q (w 0x54c2d7874909ba 0x10cc441872502aa 0xf9c11a856e800f 0xa8c18285f68013) (w 0x220c392814f02a6 0x140c2a48c0e8bb7 0x1cf40d785cf0f36 0x30444c18a030e82)) (q (w 0x1ca44e6872105be 0x176c30f875111b6 0x12fc3a48007018e 0x174c3a6846702a2) (w 0x1c940aa81530b5e 0x2f6a003c4331106 0x40a2edc44b08ce 0x112c2338c178916)))) (q (q (q (w 0x53c0a88c0b1833 0x2faa605c721000e 0x13ac24984a50826 0x1a4a209c20109d2) (w 0x133426486d313ca 0xd043a482010826 0xb7c3948b3711b6 0x5442ed82a31816)) (q (w 0x5540a985af029e 0x220c39280070e72 0x54c15340078866 0x8064418725029e) (w 0x262a003c007018e 0x53c0a982a3060a 0x17da209c8830e4a 0x16ec23145db898a))) (q (q (w 0x176e2ee85da9317 0xa8c18288db0ea2 0x1d340038731029e 0x54c0a888830e4a) (w 0x255613b895497d7 0x1c0c2068c0b80e2 0x44c1098bfd109a 0x289409d8137046a)) (q (w 0xc1419f8341098a 0x31c4e682a30e42 0x187c39c87490402 0x2fac46d87510bba) (w 0x5340a98151166e 0x1c398814f0e8a 0x1e44187250e9a 0x1d025f5c0c70209))))))) (q (q (q (q (q (q (w 0x80406389831826 0x1e003872905be 0x12a2100c5d50b5d 0x1c5fc49838796) (w 0xfb42d288bc800f 0x173c4b64a85950a 0xf4c1e585a097f3 0x306e14983029827)) (q (w 0x104a509c3051425 0x104e003873516da 0x40c60ec37b1271 0x104c39c841f08f2) (w 0x53c0a982a7018e 0x220c39280070e6a 0x166a60fc7490827 0x20e42ac856917e6))) (q (q (w 0xdd25f9c745029a 0x308e2638c21807e 0x30962fd851d0a36 0x11d410985e111a1) (w 0x166c2b9853d12da 0x140c61285590ad2 0x2fcc3a889710e82 0x1cf43a2814d0ba2)) (q (w 0x121c39c841f1406 0x53c0a982a3060a 0x1cd460f84850e62 0x5364418725000e) (w 0x15642fa85b91849 0x1ca459b833f0b42 0x54c1518305029a 0x1cc4501873d029e)))) (q (q (q (w 0x121c39c841f090a 0x1c9460f80070e6a 0x1cc20a6c7491106 0x1cf420984851406) (w 0x53400387350a92 0x5344e68720829b 0x27f4296414d8e92 0x1cd42e4815502a2)) (q (w 0x25c43a885dd000e 0x1d343a4814d0e82 0x55602e83a8829b 0x231419f83411099) (w 0x1c408082df0e52 0x17743908bfd0e06 0xc140638623139a 0x1d2420f82a3054e))) (q (q (w 0x1c940a7815302a2 0x104e39c814d1106 0x1d340038735090e 0x1cc606388328e07) (w 0x1bc367844508f5 0x174416f8107161e 0x54c0a888a70e52 0x31c38180070e6a)) (q (w 0x1c940a78153054e 0x187c3a640079106 0x104c3a6414d829a 0x1e0038751029a) (w 0x297c02e87030205 0x1c39082a7018e 0x53c441872502a6 0x5361f38b70800f))))) (q (q (q (q (w 0x2dea0a7c0e7177d 0x1744596415187b2 0x104e2e8885a82a7 0x3042367c2e11759) (w 0x39c4eb470385be 0x1c962e48ad68e43 0x1202394c5b113bd 0x13541fb47358ba2)) (q (w 0x1ce62e38a8e87ef 0x15062a085b30a89 0x2ada2a2c2910d9d 0xf2c54a46cf8882) (w 0xfde20883f68e7b 0xec23a0c1671065 0x23823a2c4a3094a 0x16ec5a9474989fe))) (q (q (w 0x13142fb85fb14e6 0x2b823a6c0ed062e 0x17ec2dd8463007e 0x3b418b886914e6) (w 0x284c3ac4751898a 0x4ea42dc76f11da 0x220e2fd80098012 0xa9a4b6c6b30b5d)) (q (w 0x187c458497182de 0x275e0cc82c6939b 0x21a62ef84b310d1 0x23b422b8bd10e89) (w 0x172c52a49df800e 0xb9c17482c293fb 0x8f4482852c9407 0xe0c2954905847e)))) (q (q (q (w 0x277252fc4ff1427 0x2a3e23683a30862 0x14c2546c7d51519 0xe142ba84710096) (w 0xec435686370d6e 0x2a5600385a907ee 0x1fba55bc0470341 0x2b5e3bf879305fe)) (q (w 0x136257ac2e115e9 0x13b2596c68d0d8e 0x156c2864b378942 0x12025a9c5a906b6) (w 0xb1a5b8c5c90886 0x16225bdc0f10512 0x191c0664bad848a 0x2f6a5dfc0070c4e))) (q (q (w 0xfbc1d34bf385c2 0x5d260fc37d11b2 0x34c0824c25842e 0x39c0c68ba4984f) (w 0x30a62c68540831b 0x30ae20f84210e35 0x256a616c58d0c39 0x256e2e385470aa6)) (q (w 0x1444286821f0ac5 0x3cc5df4c2f8b52 0x12fc2fc4c3181e2 0x30d625e84f69867) (w 0x1256248849509cd 0x30de11d82450b3d 0x2822598c5a51661 0x30e62cd859f0436)))))) (q (q (q (q (q (w 0x254a5dbc28d176d 0x8c45eb49538676 0x50409a813704b6 0x12c07b42318286) (w 0x11e212dc2c50586 0x157442c4bd780a6 0x1c288850f07a2 0x175426986069877)) (q (w 0x30fe4078608987b 0x2162519ca3309e5 0x310600384d309aa 0x310e21584290025) (w 0x13a2622c61f13f9 0x23c2623c4eb0796 0x1c4b448f1800e 0x28be0038a2e92d3))) (q (q (w 0x6523cbc0070f2d 0x1c3134195800e 0x2e003800a8c4f 0x22ca315c0070c55) (w 0x1c31b48b3800e 0x18b6003862c8c6f 0x1a3a319c0070c65 0x1c348468f800e)) (q (w 0x1a2e003868a8d23 0x1a1a318c0070c61 0x1c1014687800e 0x1e9e00387a68407) (w 0x2162533c00714cd 0x1c5534859800e 0x1a560038694954f 0x2c7253ac00714e9)))) (q (q (q (w 0x1c45a4b1d800e 0x2f360038bcc916b 0x1e0a578c00715e1 0x1c5e84783800e) (w 0x1e0038be297a3 0x1f7a5f1c0710e2d 0x68a624c57b0afe 0x1e4a625c6330d06)) (q (w 0x1a4c3604c4d85be 0x18cc34749839306 0x314640482d4989f 0x140c0d785490a7d) (w 0x1eec0b3875c98a7 0x315e03881f298ab 0x19da62cc4210e39 0x68262dc1730c66))) (q (q (w 0x183262ec68b0cfe 0x643804c5f899e 0x31863e5801d0026 0x2a9a631c6370761) (w 0x31961a4834f063e 0x319e207837d0745 0x11ea634c1991309 0x31b62228c6b8ba2)) (q (w 0x17ca637c167054d 0x8cc09d4c718b7a 0x56447e4c73846a 0x26be16e89ae91fb) (w 0x11e263acbd70205 0x31e656c8c778732 0xa8c152802918b5 0x115c150851298f7))))) (q (q (q (q (w 0xdf42364c7d86ba 0x2f443594c7f89aa 0x210a640c383070a 0x80c55748438c56) (w 0x320e0b682a2955f 0x17340d883950a85 0x321e0548bbe990b 0x322626684c90d61)) (q (w 0x235a645c23f0b09 0x235e16787a3034e 0x26b607182dd1359 0xf961f283db09e5) (w 0x2e8a646c35918c5 0x22cc22b4ba38b9e 0x25de0c88976991f 0x151a648c4bf0bf5))) (q (q (w 0x155c2fa4c93835e 0x2fac40e4c958aa2 0x146c610851c97d7 0x30862aa85510772) (w 0x314a64bc1910a8d 0x148c3ea4c998b9e 0x32761ab8ae89937 0x4024ecc5cf13b1)) (q (w 0x17446281c70e62 0x327e0b381ce8e63 0x15542a981e71695 0x14fc02c853c83cf) (w 0x32862aa85531697 0x1ec2651c3970a8d 0x6641614bed97da 0x329e0cc81cc994b)))) (q (q (q (w 0x1f9a652c2811949 0x57c4af4ca9992a 0x15542a881cf0752 0x32b6168878e9957) (w 0xb62657c5c70c29 0x28943f34cb18b9e 0x59c28e87d49967 0x15542a881cf02be)) (q (w 0x14745e7851a996b 0x15542a88207179f 0x32e606487b0996f 0x40265dc6af0b5d) (w 0x219434e4cbd81ba 0x32fe078846e90cb 0x330606980e30d39 0x1f9a661c055028d))) (q (q (w 0x1f52662c4a10bf2 0x15c4644cc786ba 0xd5c1ae8c9a9993 0xb7415a4c9b8aa2) (w 0x155c4924ccb851a 0x83466449258aa6 0xc5c3f34cc99792 0x632667c77b199b)) (q (w 0x32a20c6c28d05ba 0x210c2384ca9860a 0x10f4242847a99a3 0x173426787bf19a7) (w 0x9ea66ac4cf0f7e 0x40266bc20d040e 0xe5a66cccd703da 0x171c5e38b471942))))))))) (q (q (q (q (q (q (q (q (w 0x38466c8cd50fd2 0x154c0a4871900e2 0x335666b8555077e 0x155c123c5c7048d) (w 0x1f2c66a82630aa6 0x1814654834a99b3 0x1f94311841f0b3e 0x1f2c3f48cd504c6)) (q (w 0x6bc43a878e8697 0x33641a54ca98a7e 0x1efc2e68ca88697 0x154c66b8263099e) (w 0x91c3f44ca98aaa 0x154c13185571952 0x32a606f8c08848f 0x6443c788c50ef6))) (q (q (w 0x187429f831d0672 0x15542a985570b8e 0xdec64d83a299ab 0x1efc2e681e70a7a) (w 0x1c6466a87e9099e 0x154c123814909c6 0x241a123ccd70aaa 0x1efc2e6854706f6)) (q (w 0x107c2aa8553099e 0x1fa4574895a9937 0x1f941ae841f1936 0x91c2a481db0faa) (w 0x1d1c103834b0f62 0x1f2c66b85550422 0xd1c1828a24848f 0x18941d1835d0f62)))) (q (q (q (w 0x256c564831d06f6 0x81c2fe85c70c3a 0x8443a385530aae 0x76c13185550aa2) (w 0x1f9420f85490faa 0x1f9a1a5c7cb19ae 0x188c27384a10be6 0x155c3f2841f0696)) (q (w 0xd2e12387cb0aa2 0x8343ea883b0a39 0x20ee2aa85510422 0x27662aa855313b1) (w 0x27641df8cc90a81 0x335c2aa85530696 0x2ba648d82c29593 0x1fa41928ac90322))) (q (q (w 0x335c4ec878f048e 0x25f43bd42478696 0x75c1a388c5060a 0x79c29f831d0322) (w 0x1e3c12385c70c3a 0x154c2ab834b13b2 0x79e66b82630aaa 0xc14123cc330fcd)) (q (w 0x15442ab834b868e 0x171c30e4ac984c6 0x155c18e83250fd2 0x2b240f34c9b8aa6) (w 0x10f459c4ac99936 0x223c23d4cc9896e 0xb3c18e834a99ab 0x1e3c0d789d903da))))) (q (q (q (q (w 0x15442ab81e71592 0x2d6a0f3ccd704c6 0x874343434b81c2 0x173c64949d98cfa) (w 0x320a564c5550aa6 0x188c4c84c938612 0x33662fe85510aae 0x2dd41828cdb848e)) (q (w 0x337613185510aae 0xc142a88557048d 0x202c2d18a12848f 0x91c66c4cdf8aea) (w 0x91e1318347060a 0xc7466cc2df059d 0x91e66e878f048e 0x40266ec30515e9))) (q (q (w 0xb845d280e703ca 0x16dc0f387dd17da 0x91c3f485c90f7e 0x794160898483cb) (w 0x172c3c785c90f7e 0x1f7441d82470fd2 0x33741a341e583ce 0x7962db826303ca)) (q (w 0x15442ab83051965 0x16bc24b86d29077 0x67c316843b08de 0x80c34584ff058e) (w 0x3cc16088b497db 0xc7c0b6816f17da 0x98c1a382a3054a 0x79c3ee828115ca)))) (q (q (q (w 0xac064862c97db 0x12845f4881d08a6 0x1f9c3d885f90866 0xc24183883b0d16) (w 0x15442ab8bed060a 0x79c3ee828115ca 0x1f9c5d487b097db 0xd5c15183051076)) (q (w 0x1f5428e851b02be 0x7943bd828117da 0x17242e587bf0f1e 0x15442ab82470fd2) (w 0xa0465641e58aaa 0x57c0f182a304fe 0x15441a3831d0a3a 0x30820f1c2630aaa))) (q (q (w 0x78e0f281e31076 0x1f9435e8b150d11 0x28ea123c4dd094e 0x98c42c8a4d0af2) (w 0xe8a5d4c1e70fba 0x2ea45f6c37f07e2 0x1f7427f82470f96 0x116421a83d303ce)) (q (w 0x144428682a108ae 0xc240f387dd09fe 0x91e41d87b1060e 0x1f5441d87b106ba) (w 0x18743f441e383c6 0x1e3c610c3251753 0xc742a9855719b2 0x79413181e3068e)))))) (q (q (q (q (q (w 0x32b6065897083c7 0x32ce2a985570c39 0x32ca654cca90e31 0x2e5e1318b9703ca) (w 0x1e3c16d828d05a1 0x2e5c3f48ba716ea 0x78c3bd81e504c6 0xb4623582c883cb)) (q (w 0xb8408082ad03ed 0x78c3bd81e519ba 0xc4035869c855b 0x337414882ad03d6) (w 0x78c3bd81e5060a 0x155c18e8c2083c7 0x88428741e58aa6 0xb8442341eb843a))) (q (q (w 0xc942e487e8855b 0x172430941e583ca 0x2e9e2a98557172f 0x308618383090d21) (w 0x32ce14182850329 0x229a0f1c1e319ad 0x1aaa66ec19914ae 0x4440a04ce18c6e)) (q (w 0x33961ae874899c7 0x261a673c1670fa9 0xd1a4c3c38b01e6 0x34434e4ce99076) (w 0x33b60688b5a99d7 0x27408081210281 0x3745ad4cef810a 0x33b4677869d19e3)))) (q (q (q (w 0x13741df83b9085a 0x9f413d81ef03da 0x9f6103820d03c6 0x39c677c4890209) (w 0x1f2c30f87e699e7 0x4bc2f9427d84fa 0x155c08087e7192a 0x12fc2f9412f8aa2)) (q (w 0x7bc0f6812e992b 0x1862097c27d03c6 0xb0a67ac553063a 0x1e3c52bc19914ae) (w 0x33d667a81e70fba 0x184a67bc5ad08d9 0x154c2ab8cf50b96 0x1f745d387bf0706))) (q (q (w 0x9f4097876503ce 0xc94167878e825f 0xc144c8427d863a 0x15442ab8cda9323) (w 0xd1c182812f0fd2 0x98c66b81ed04fa 0x4be09787e903c6 0x2ba20f1c0c91085)) (q (w 0x6641928cdd05a2 0x1440ec81be84fb 0x6f402c815285a3 0x16423e4153837e) (w 0x7041cc873488fb 0x4bc1df820d08fa 0x121421e85c903ce 0x1874535878e88fb))))) (q (q (q (q (w 0x6442a98557124a 0x74428e4ba7825e 0x172c0de81db83b6 0x14bc3ea85ab174e) (w 0x15542a8820d130a 0x1f741c1812f0322 0x15440ed4ba783ce 0x1efa0edc12f0aaa)) (q (w 0x33a223ec47d174e 0x14c42d4846d0c0a 0x64413183830a5e 0x1f7423e87e9025e) (w 0x15d43f24ba783ce 0x6440ed87d512c2 0x1fa40f387dd025e 0x12140a9447d88fa))) (q (q (w 0x8345d387bf08fa 0x1bca0a9c12f03ce 0xe0c3df447d8d22 0x70c13d4ba7890e) (w 0x1d9266bc20d040e 0x1f540edccd703b6 0xe0c5f087be99af 0x64466b89c106f6)) (q (w 0x1f2c0f387dd025e 0x336e1ba852099af 0x91e0ed82470fa9 0x192674c57910b1) (w 0xd3c1d4863d0292 0x10dc12384170c56 0x14444ef816f1166 0x98c0e1835d070e)))) (q (q (q (w 0xfd427f81530f62 0x1f5466b89c112c2 0x6440f387dd03b6 0x98c46a8765025e) (w 0x76c3ea812f0322 0x31c6628b32848f 0x1ec42a885570572 0x1dec0ed87d502a6)) (q (w 0x4bc0e881d7048e 0x54e123877b199a 0x4bc16882dd108d 0x54c0de820d03ce) (w 0x79c10682470ef6 0x133c585412f825e 0x107c26784e682a7 0x7460388718837b))) (q (q (w 0x21620ebc27f0585 0x32520edc55d0ab6 0x2b620f3c5510aae 0x15c1cc424792f6) (w 0x32561ae845685a3 0x1432662c15f0a41 0x1152576c51115da 0x33361ac835f1166)) (q (w 0x13ca66bc2870585 0x18cc5534cf58906 0x5a41b3851099f3 0x66c1c589c099f7) (w 0xea41e784ec9383 0x29ec2764cfd882e 0x2a6a67fc41706b6 0xc5c6194d018642))))))) (q (q (q (q (q (q (w 0x16ba681c5510aae 0x340c3bd4d058512 0x1a2c0cb862c9a0f 0x342e1388b2e9a13) (w 0xd1a686c2710b41 0x6643ee4d0f84e2 0x1f741bd8ac89a23 0x341e1848d069a27)) (q (w 0x345625083050bf5 0xb3a16dc2db05ad 0x200c3ee4d17835e 0x346e13683469a33) (w 0x167c68ec21b0b35 0x243e48787d49a3f 0x154c2ab83390c29 0x129a30ac7e90b96))) (q (q (w 0x1354349c6930d82 0x348e1e9859a9a43 0x1a4a692c35b0745 0x172c4924d27879e) (w 0x13b2492c4cf0fd2 0x9a442c4d29894a 0x26c09481409a57 0x15542a885209a5b)) (q (w 0xbbe177810e9a5f 0xe8a698c6870cf9 0x68a699c3ef07e6 0x34d62be8d319a62) (w 0x1a3a69bc5d11319 0x51a69cc3270642 0x25d44054d3b9282 0x340c3f34d3d8aea)))) (q (q (q (w 0x330460481be9a07 0x51c2e78cc31282 0xefc10682d7059e 0x1ac04a4cc185ba) (w 0xefc1068c090202 0x83446480df05c2 0x6445e487dc9a7f 0x1f542a788d519ca)) (q (w 0x1d942aa83bf0aa6 0x34bc00783749793 0x7242e2815f0892 0x173c2a381910596) (w 0x1ec45e48cb70a9a 0x154c2ab8489072e 0x15541e183bf0772 0x3e16f87650ef6))) (q (q (w 0x73402e89c70205 0x15542ab82d90322 0x6521e1c29504e2 0x73c0e6816502c2) (w 0x1740688102938f 0xf0c2e787dd138e 0xf0e138877b014e 0xd40e78d2f19cd)) (q (w 0x374081805d0066 0x9c400783c30d3a 0xb7c3b284670ef6 0x1f742e7853e801f) (w 0x153c46a8ce50322 0xdd43d88d2f0faa 0x15541dc85530912 0x48c61943c38eca))))) (q (q (q (q (w 0x14c09f810319cf 0x173c0dc854700ae 0x15542a885530aae 0x1ec42198a32827f) (w 0x384063840d0f96 0x19c21187189467 0x15d42cf8a330206 0x62c1e1813f0fba)) (q (w 0xc74190800f001a 0x1f9c3f28271040e 0x1d943e58d030ef6 0xc14619400f85be) (w 0x3c519c347027f 0xb7c3b287e504e2 0x1f9c3e585510aae 0x9c40c583c2801f))) (q (q (w 0xf0e3bd82070386 0x168c0c889b11015 0x15d45d38a130a62 0x73406e893c9363) (w 0x6443b282710786 0x1f742e785471592 0xefc2a983971362 0x2b262338d030aaa)) (q (w 0x2b244bd8ceb0209 0x1ac0c781f29593 0x173c0dc8ca10a92 0x26c41e187dd0eca) (w 0x34681812f040e 0x1f742e78546831f 0x1c643b2826f10aa 0x25bc029806700d6)))) (q (q (q (w 0x154c564818f0212 0x1f2c3f2800f0aaa 0x1a2c2118c36801f 0xd3468383070296) (w 0x1dec46d832516ea 0x202a0c7c7cb1a06 0x68c34583c38bae 0x19f40c7826904da)) (q (w 0x189c315862d0cca 0x340c3bd88db064a 0xd7c431418f8f96 0x12243d8818f0196) (w 0xc9416280f101e6 0x1f2c681877b0502 0x9d40e88102831f 0x4fc3d08b75018e))) (q (q (w 0x155c0e1818f027f 0x1dec3f287e70aa2 0x20120c7c7cb1a06 0x341c183816502ce) (w 0x9c43988b75039e 0x3c40c7876505c6 0xa0419282c501e6 0x1dec3f2800f0f1e)) (q (w 0x3e3f387cb1a06 0x2f220c7c48718d9 0x40c01980351a5e 0x1a7466480dd0f62) (w 0x7463b28271090e 0x28cc18e8bb517c1 0x1d94138818f03a2 0x1dec2a8855705be)))))) (q (q (q (q (q (w 0x2fc58241d19a06 0x25ec0828b0f0d3a 0x174424381d10212 0x34d430640bf8fca) (w 0x15442ab813e83a3 0x4fe681877b090e 0x20ec1ba8d2f0a9d 0x1cc45ba818b196a)) (q (w 0x1d94171827112f6 0x121c1dc8207027e 0x1dec05f878f064a 0x3c3df87e51a06) (w 0x34e2007c7cb0fce 0x18c1a381cf02c2 0x32c43ee40bf84de 0xc840e689c70322))) (q (q (w 0x1e5a09fc347063a 0x40a398c2a902c2 0x9bc1a3496f80ce 0x271e1fa83b09363) (w 0x14c2495c0eb1255 0x2b261678a338322 0x412587c4b908c9 0x153c5e34ba785c2)) (q (w 0x187c0f34bc98fba 0x1f2c00787e90fce 0x155c4c88b74801f 0x22043f341e78aa2) (w 0x1e3c3e5c2dd01be 0x1374138862303ce 0x4020f3c00f0fd2 0x79c3f247998f32)))) (q (q (q (w 0x1ff43f841e78eca 0x1f74660831d1323 0x79c170828d1746 0x34fc00787e9099e) (w 0x37c5f941e783ce 0x13a468a834e9943 0x28ba65ac00f0aa2 0xc243d88b1d0836)) (q (w 0x27bc1a3857d1076 0x3c26787fd0c1a 0x1a740368a2a945f 0x1c640428111085a) (w 0xefc1dc8cb50292 0x51c00784dd025e 0x28bc18e87e70286 0x1dec26e82710c46))) (q (q (w 0x3c3f484cf03ce 0x1fc44784a2b8eca 0x1f92478c5d50872 0x168c2964a2b9456) (w 0x32d62ba8957145f 0x345c0c8896b0fb9 0x344a660c2df19b2 0xc743fe88bd0fe2)) (q (w 0x332600784cf1982 0x18ac184816b0545 0x14a40d1867d0d0e 0x1ff430688bd048a) (w 0x236c19280f101e6 0x133c53c82811022 0x33243c7416b801e 0x1fa451581c302d6))))) (q (q (q (q (w 0x218a0b5c1e70ef6 0x38469787b106ae 0x79e10380c70ff2 0x122c03b892d0d39) (w 0x24c408180a5010a 0x155c0f38cab00ba 0x172c233812f0aaa 0xee4216876502d6)) (q (w 0x1fe61df800f09ba 0xa8c0e7839d19ed 0x1fe43ea81670ede 0x2c2c0a483410e32) (w 0x1d944928271083e 0x3c0b582ff0ef6 0x204c1c288429457 0xa8c1b0828519ee))) (q (q (w 0x1f92664c1670ede 0x33c438c4a2b9456 0x33045154cf197fa 0x28ae0078925063a) (w 0x107c3f887f91791 0x1c64219846d06f6 0xd3441d81490f62 0x154c3f28271068e)) (q (w 0x1d9451589250aaa 0x21923fcc00f02d6 0xce466c81ad19e2 0x1fe416f85cb0aae) (w 0x18940b5800f0fca 0x13740b585fd0c2a 0x1bc65e4615801e 0xadc56987dc8ff3)))) (q (q (q (w 0xc5c30e85b70b8e 0x5ac2a9855701be 0xc743bd86150f1e 0x65c5df492584e2) (w 0x30c416282c90512 0x10cc40e84530056 0x17e42508a250f62 0x9c44928347060a)) (q (w 0x18543c785510aae 0x2fbc4ad49258fca 0x1d1c10381910582 0x1d92515c5550422) (w 0x155c4928bfd1952 0x1c62492c00f0ef6 0x2b4e00781491812 0x24963f289250fcd))) (q (q (w 0x31c0f387410fa9 0x20ec5ed41e78eca 0x32da5e4c00f09ba 0x59c3ea8c9b0a9a) (w 0x79c5e482a3068e 0xa6c171828108ce 0x1d9413886150f1e 0x18b20f3c7e5124a)) (q (w 0x2dec5dd8bc981e6 0x2fbe18f868a9777 0x23125f5c48b17d5 0x3462654c347038a) (w 0x1e3c0b582c11456 0x87c5974a2b8c2a 0x2eec3458b2f84da 0xa418f83231456)))))))) (q (q (q (q (q (q (q (w 0xa0400782a50546 0x28ae49286150f1e 0x27c42ad836307a9 0x1fcc2ec86b10e8a) (w 0x33c27f84330b5e 0x191c34781a300ea 0x18cc316867d0c8a 0x31ec31586270c6e)) (q (w 0x9d413480f301e2 0xd1c46282c504da 0xa40f381c31456 0xa0400782a50546) (w 0x1f9449286150f1e 0x18cc065845480eb 0x1fcc348868f0e8a 0x10cc140800f15ca))) (q (q (w 0x1916245810887ab 0x256c5e381df03c2 0xdec07883d50fba 0x10cc46c87f717d2) (w 0x20ec18483070f62 0x1d1c2a9820700ea 0x119c26e85550422 0x18543c7828102d6)) (q (w 0x1d60f3800f124a 0x1b4c21d8a5d02e5 0x1a2c10186330cea 0x138c2d046d38d1e) (w 0x1d1e136821f069e 0x1b4c3f9c19f130d 0xc7c1918c9b0fba 0x79c0e1816b0bfa)))) (q (q (q (w 0x1d1c15280290992 0x1d414082a30fca 0x3c30a878f124a 0x156c53080ce8da7) (w 0x189c63d8c890c8e 0x138407980f10c5a 0x1d1c3698349058a 0x1d40f381c30fca)) (q (w 0x3c15282a30052 0x249430a878f0502 0xd044f288588da7 0x243a3a3c00f0646) (w 0x1f742e3853f0a92 0x644078846b07aa 0x154c3a388c5058a 0x132426682810aaa))) (q (q (w 0x1ec41838309001e 0x10cc5f487e51076 0x5ac369883b0f62 0x249430a878f0502) (w 0x1d9203ac07503ce 0xd2413880df15a6 0x1a720b5c7e5068e 0x1c64028806d140e)) (q (w 0x3c0a480df0202 0xb5c16a831d0692 0x1efc2e8828d05ba 0x12541d841e780ea) (w 0x18041e986b30b5e 0x139c2d085750af6 0xa8c0b3841f1476 0x17c31643d5801e))))) (q (q (q (q (w 0x4fc0c881c902ca 0xf5413f828505b2 0x1efc2e886910d16 0x29e4138831d00ea) (w 0x4fe19381e70ef6 0x7241eac27f153d 0x4fc5d444958546 0x155c138849502c2)) (q (w 0x1d43df85d10aa6 0x4fe0f3877b063a 0x31c30ac06f0201 0xa540d682a50d3a) (w 0xb7c16982cf04fe 0x1efc2e8813f0eca 0xc740f3877b00ea 0x121465c413f8fca))) (q (q (w 0x17402f81030c5a 0x9c43f246d3818e 0x1d1e3b2813f068e 0xa9434e827f0825) (w 0x2d6c67680c701ba 0x3c1a481490e32 0x243e16f80750f7e 0x79c3bd813f0e8e)) (q (w 0x1efc0f2816a827f 0x5ae09f878f00ea 0xd1c46281c50545 0x5ac3bd81e78502) (w 0x1e3c03a87bf03ca 0x2c32b416b827e 0x2a4014874784b6 0x205c46282a30096)))) (q (q (q (w 0xab43bd82810f42 0xd240a4871900e2 0x1d43df81e5001e 0x1e3c0b58765055b) (w 0x17455c413f827e 0xdec47f87e482d7 0x6643ee85cd0a8e 0x3c2aa85530322)) (q (w 0xea2492c0750f7e 0x1a742108545198e 0x1bc038806b0e32 0x28d2515c00f00ba) (w 0x28d62a885570862 0x59c1ae872d11c1 0x139c20f87e494bb 0x15442ab85f90942))) (q (q (w 0x4fc3f3800f060a 0x237e13f88de827f 0xb7c0d6841303e6 0x158a209c06b025e) (w 0x103c370868b186e 0x10dc459850d0c5a 0x25c422b84a50b52 0x34bc3ea835d1666)) (q (w 0xa04462883302be 0xdd4209878f03ca 0x374068869d0086 0x1d43df83b9018e) (w 0x20ec3d883070612 0x111443d46e1801e 0x21ee1af84589077 0x4dc31584a10196)))))) (q (q (q (q (q (w 0x29c07b81110ca6 0x2a7e042893094c3 0x4bc1df81490e32 0x168255cc00f09ba) (w 0x281c3df4ad38442 0xd5c6974ba980ea 0x321c59984590faa 0xaac16282c30096)) (q (w 0x20ba155c77b04fe 0x1f54417c8ed06ba 0xaac15b815f0312 0x1dec2fc84a10042) (w 0xb0a155c5570aa2 0x120413f83951a22 0x1efc2aa85570b8a 0x321c5054bbb80ea))) (q (q (w 0x28d4229835f177e 0x15442fc84a10862 0xe742294a358aae 0xb0c0e585ad1937) (w 0x1f740af819919ba 0x17242e682b70fd2 0x10c51a8bbb0b6e 0x12845d482ab0d3a)) (q (w 0x37c2a885570bf2 0x1dec03a87bf03ca 0x10dc02f8bbe8557 0x1e3c15587e68aa3) (w 0xaae3b2877b0f96 0x33e23f3c93d1249 0xa1c144805f00c2 0x1f9c16181cb0392)))) (q (q (q (w 0x1efc0f282b902be 0x333c15580df00ea 0x1d943bd87cb0f1e 0x32ac36989e88557) (w 0x1043ea868b06ae 0x12540af816702c2 0x13b41a084958686 0x4ec05284a1081a)) (q (w 0x8403680dd00ee 0xefc106869d012a 0x4441938321025e 0x18743f481470286) (w 0x1d43df85d1063a 0x1b4e00785530aae 0x1f2e53885c30901 0x1efc2e88cc3176a))) (q (q (w 0x9ac42c47d580ea 0x4fc27084a5069e 0x12542764925801e 0xc14052840d124a) (w 0x8403680dd00ee 0x1f5434e80950da6 0xc9c0a181470222 0x1fa426584d10642)) (q (w 0x154c2ab831d0c3a 0x4fc09783bf041a 0x1d43df85d1001e 0x125606e8cea827f) (w 0x1b42abc42d0149 0x4bc1df83b900ee 0x20ec34e800f09ba 0x1b4e03a87bf092a))))) (q (q (q (q (w 0x2a7a3eac14916b9 0x4bc1df86d300ce 0x4fc3ea871909ba 0x4fe00787650556) (w 0x12542e683950a8d 0x32940c887e70fba 0x1e3c17181e5118a 0x154c155829b027e)) (q (w 0x1d9403a87bf0aaa 0x24ec66e878e827f 0xdec03a87bf090a 0x11ec2e687e90fba) (w 0x121440f876508f2 0x1efc09f87b1087a 0x28ac080413f80ea 0xaae09f82e101be))) (q (q (w 0x104e06384130929 0x4ec0a48421166d 0x1bc03880830e32 0x3c1dc82070202) (w 0xc743818864840f 0x81c0378305121e 0x174416f84130202 0x81e09f80750f7e)) (q (w 0x2ccc2d482a10a21 0x1dc2ab441391da 0x137409783bf0772 0x1f92097c06f001e) (w 0x4bc38c81491292 0x12c1828a610d3a 0x1efc0f28817118a 0x81c3c782ad0dc2)))) (q (q (q (w 0xaac3bd813f001e 0xd740b9400f80ea 0x2d406484571066 0x194c338825b0006) (w 0xd3411d86870c62 0x2314007806b1572 0xa041848307102e 0x81c3c782ad03ca)) (q (w 0x1d43df82ab0ef6 0xe62007c13f0386 0xcf45da412f877e 0x11ec40f85cd025e) (w 0x10f4242893b08f2 0x844106800f0f62 0x18b2007c0750f7e 0xfbc2cf40758196))) (q (q (w 0x214383412f87f2 0x7960268c86827f 0x81e21987f708da 0x8360118169039d) (w 0x3c4108c0f30c6d 0xab630f89ea8557 0x1f243f08b550fc5 0xd8c53d84528773)) (q (w 0x125624985ae877f 0x32522a9c3af094d 0x322c54d45558866 0x1a7669c84d50aaf) (w 0x155e37585570d15 0x114a369c73d09d9 0x2dec63146e186c6 0x8ec0d247198332))))))) (q (q (q (q (q (q (w 0x72a3b2c1cb039e 0x174c303477b809e 0xa345c9478f8bf2 0x6923d8c7930fde) (w 0x30940ba81cd03fa 0xc9430447bf8eca 0x1f9636b85ae8fbb 0x18cc33e86770f7d)) (q (w 0x30940e547e78c56 0x7323f4c199194e 0x1862432c1cb184a 0x31143c0490f982a) (w 0x24963b6877f0eea 0x24f6184816d0551 0x182c3068493138d 0x2d524e3c6331a72))) (q (q (w 0xcec48f4a2b8c3e 0x115251ac5c70b1a 0x1df2530c4571a4e 0x19fc3df4a7b9712) (w 0x2a7e34486b10ce2 0x220606f82dd1101 0x2ae62d782bf10c9 0x1acc33886850f7d)) (q (w 0xbfc3c445018a02 0x16bc2498a9e966f 0x14063f380b30a02 0x1acc33b84931571) (w 0x3c431b86330762 0xdf41ce83830a02 0x140602683cf0866 0x140254fc63501e9)))) (q (q (q (w 0x10cc23687f706be 0xd7c1be8c628a03 0x115428084569573 0x271a280c5550866) (w 0x2ec434545558c6e 0x2d564408794938f 0x16ba5aec2ff0f21 0xbfc5aa4ba985d6)) (q (w 0x26cc44d4bb18f22 0x6e42a149b3996a 0x174c54982d29777 0x8c5454c158b62) (w 0x8c01481ce9517 0x9ac23e8c8a984b 0x9141038c2504e2 0xc943068ae907ea))) (q (q (w 0x29e4219846d04fa 0x32ae16e87929917 0x309454fca9f154d 0x322c421804d0152) (w 0x13428080a914f2 0x322e3fb843308da 0x32de042806700b5 0x1e2465cc61f1139)) (q (w 0x21043e64cbd8bba 0x330e3f683171983 0x81c61282710fd6 0xcec4d54cc78942) (w 0x14046458cc6999f 0x1ec41388bb0998f 0xfb41fa859a8f63 0x33b6026884299d7))))) (q (q (q (q (w 0x33c63fb843308da 0x114c236802b03c9 0x33de28084330fee 0x33e60b083090551) (w 0xaa40e7833f1235 0x340e013802d054e 0x15520f1c0cb03c5 0x115c67c83cf1a06)) (q (w 0x2a9c1848b748aab 0x340e31686330d16 0x182c1fa85d50761 0xcfc3488d078c1a) (w 0xfd43494d1184ca 0x344e305860d0baa 0xe741c181a50399 0x344c193868b0cfe))) (q (q (w 0x2232688ca791a22 0x5844028ab90652 0xa04078883302ce 0xf3c3fb846d009a) (w 0x2236219845508ae 0xd6455c8c810401 0x806064843306ba 0x29e446d81931a05)) (q (w 0x1fdc219846d009a 0x340e64580c90196 0x1f9e015835d0fcd 0x1cbc15482210ac5) (w 0x5944464d1582ce 0x15f4306488d9066 0x216e1ae885a9a2f 0x201268cc32914ed)))) (q (q (q (w 0x20160b3828102c2 0x1fdc236804d1a21 0x10cc22a8457079e 0x5846788285054a) (w 0xa142aa4d1182ca 0x1346888555854e 0x10cc22a87f708da 0x10cc236804d03c6)) (q (w 0x340c4464d118fee 0x16a681cc8b1a22 0xb9c3054d11810a 0x9143064d2f8bae) (w 0xe7452481cd1a72 0x129425186ad10b2 0xa14152837d1a5e 0x11b40b2816119e2))) (q (q (w 0x1554219845508ae 0x10cc236804d08aa 0x11b402681e30fee 0x6f22aac7f70866) (w 0x64c1fa8585094a 0x3294462860d1a0e 0x22345e886f3064a 0x11b40268c8b0aaa)) (q (w 0x155668187f70866 0x1fb43a588c71981 0x31143ed488d801e 0x210a524c78b0f8e) (w 0x73a645c04d02ca 0xa0c6768027153e 0x115c0268c8b054e 0x2a7e3fb843308da)))))) (q (q (q (q (q (w 0x1fb4645c61f0f99 0xe6c2d0888c9983 0x128452485210ab2 0x124c2d784fd06ae) (w 0x30dc3f5488d8866 0x22341ce839b039a 0x99411c816702be 0x1af41be8688911b)) (q (w 0x1aba676c3cf094e 0x22342d7868b0706 0x10cc1838ced0926 0x1ada446c16102ce) (w 0xdf41c18cf18d5a 0x340c35687e49a07 0x22341524d3586fa 0x115c54f8285054e))) (q (q (w 0x1404219846d08aa 0x172c16c488d8aaa 0x34fe1e98564953f 0x1df26a0c4bf0f8d) (w 0xe743f34cc7998e 0xeac2a947e78706 0x1340f1888c8aa7 0x350e3fb843308da)) (q (w 0x9bc13883cb0d75 0xa461283a90eca 0x1f9c22982070046 0x1aee219837d0706) (w 0x1343b2c0a91085 0x2a435d4d4588da 0x10cc236804d111a 0x125235dcd430fee)))) (q (q (q (w 0x59c1e78ab90d6e 0xa04419845508ae 0xea2446c3830866 0xc7c1e588c5038e) (w 0x16bc24986d5094e 0xa0421981671902 0x1a2a6a1c4510d8a 0x92a6a3c1c90326)) (q (w 0x2a9c19181930486 0xd6455c85d9000e 0x350c64084530b5e 0xdf41c18583111a) (w 0x18dc37986330866 0x160e0b081670502 0x1b522ecc1991169 0x14826a4c49305d6))) (q (q (w 0x5944194d4b8be2 0x18cc4464d4d8196 0xe744fd488d9a9a 0x350c1388453068e) (w 0x18dc21985830542 0x3c4079888d1a9a 0xc1c5538d468b07 0x223614082a30612)) (q (w 0x3534319862d0b06 0x23122c1c0f101e6 0xe740e749fb838e 0xb0c17885ae9a87) (w 0x160c10385009a8f 0x1aec3fb843308da 0x9c46634d4f8aaa 0x353c0158453184a))))) (q (q (q (q (w 0x1fdc23685830a02 0x160e21986bb0aaa 0x2bc414e83071a69 0xd640e784e70946) (w 0x11b4026839d0736 0x2f443a246bb8866 0x1aec2298cc788ae 0x11b41be87f7009a)) (q (w 0xd1457846bb8866 0x331c026839b09d6 0x331e1be804d0866 0x10cc6638bdd08a5) (w 0x34d45d482a497bb 0x10cc6818ab9050a 0x1d145e884571753 0xdf421984a3094a))) (q (q (w 0x11b45ee86ba998f 0x160c2aa84330fee 0x16bc1758c648d77 0x34d468186ad09ca) (w 0x1ec415f837d0752 0x11b413881910efa 0x8c01481cf0396 0x155421987f7040e)) (q (w 0x11442c184a50946 0x33da2aac6bb0a02 0x210a2aac5550d76 0x134319862d111a) (w 0x3243fb843308da 0x59c2198c950196 0xd1427546bb8aaa 0x69416089f305e6)))) (q (q (q (w 0xfb436e865d0cf6 0x1345278a5314ea 0x13fc138821b0476 0x29440e585ab0b46) (w 0x8c014820d19f6 0x160c25184a5040e 0x1fdc35d85010aaa 0x81a2c1c43308da)) (q (w 0x15542c1845306ce 0x81e21986bb0a02 0x15a42e5888513d5 0x17742f9874b0f22) (w 0xe145d44501801e 0x2b444638b568aab 0x4542048be70b1a 0xce40a181470c3a))) (q (q (w 0x1f5c3a587910b96 0x33122c1c00f0bba 0xa142fc82a70b72 0x128457880f5060a) (w 0x1141d3465d86ae 0x1976235865d0cf7 0x1aee1ac83851571 0x102430e47b188e2)) (q (w 0xce456889f3828e 0x1e442e584b3098e 0x1fb43f585dd0b06 0x133436185529573) (w 0x29bc2b18a4d0dca 0x11543978b3519f2 0x1e222b1c1670866 0x1243bd4b5793fa)))))))))) (q (q (q (w 0x131c040813a8ef7 0x1024463821315a2 0x4540898be70b1a 0xce40a181470c3a) (w 0x17743a587910b96 0x72a5d4c00f018e 0x2ea43f54bdd808a 0x2f722b1c2070ac6)) (q (w 0x1dee3bd84710096 0x158e55c85630fd9 0xe9c15080bf084d 0x1ae435d805f0ef6) (w 0xec4356868d17a2 0x52a05fc0c90866 0x34e41a3834904de 0x2fa213c1610542))) (q (q (w 0xcd413d40bf86b2 0x28c04e8147044e 0x17438d84290116 0xf2c56883a9134a) (w 0x2fc2298693078e 0x1e4425f8231022a 0x2984063874b0f9a 0x81c26784d309aa)) (w 0x1fac00784330ac6 0x17f 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,16617114660564635238629881849370001412),(4,1067478470777864340),(5,220453289377796),(7,235),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,657604719426961424),(24,846777897163235461),(58,14647097629632178044934),(80,936845491127328910),(93,10000425102),(95,50779016886346836726947881),(96,100067639189659),(109,7969952822025031950483),(119,7859141737249454235781),(134,216060074876946),(140,137453719216275),(151,62128782958640),(159,756683361539653648),(166,16913375373),(167,99515802632276),(168,9445872495206566863053),(169,572019281593294880),(170,9194569796),(181,13221568582),(184,10773132750418941878276),(185,10773348923201055662084),(186,10773348927599370608644),(197,810742502202318980),(198,8412674664949647474820),(199,123709488029843),(202,31131979875570177766735876),(208,10846928735012546469894),(209,10847144907794660253702),(210,10847144912193109417990),(221,819750800968704134),(222,572019281593335895),(223,1035923583082487942),(224,1035927981531652230),(232,21103786597938932179741861096685101062),(235,98410451886118),(237,34156176249234388490338350),(241,3136189716049103593478),(242,319784162389303300),(243,279256165937225769),(245,55531914371117),(256,2576081446922891215255984782090246),(257,220455974060076),(259,51682885673001),(262,454889953395122181),(264,15089828495700107870212),(280,1053963269956649108),(289,30239925592079),(291,1040450275608297634),(296,1450159),(301,10256777048639016419346),(318,572013783363805225),(325,14499402080404399087634),(332,990895282047819909),(335,4501446951832146714645),(341,1842020080041517060),(342,1148557009711014078),(359,104465954168998),(360,126457663250575),(363,1107989974287311029),(365,1107989974220185769),(375,155037179830299),(383,17114259637),(384,1108009767241474203),(385,1126004373065261234),(391,9335106447525834768546),(393,1053946228801650850),(397,1135011022027194523),(408,77078097870476401913946246),(421,117110337773713),(424,887298196832829572),(425,896305396087570564),(426,950348591616016516),(441,125358554316997),(442,116561924366468),(443,125358017388676),(444,125358554259588),(459,117661570228358),(460,126457663250566),(472,224306412503116),(474,923326993851793540),(476,9445768893167844507744),(477,932334193106534532),(479,454917444139106381),(480,986377388634980484),(481,572019281995743291),(482,119860593524899),(490,1107989974219120679),(495,8412688192243149996164),(498,130307229155533),(500,626464158473250091408106291333),(504,56631426162767),(507,69826572378191),(509,6936804533563641110676),(510,55531914567716),(521,3726656680788855595061),(531,1000342599087504884845334798357),(548,981902380739747986),(560,972894631594852499),(572,14497276102),(574,201764276387884),(575,3285287),(586,441403896880578610),(602,8302007727800557535380),(640,77380661434350473623502902),(645,34155881006742070077235208),(672,1071984270166769830),(674,125906229469331),(680,25692736060536827769069572),(681,191321466445903),(682,20937369397428294509511228730533912596),(683,8032148673669726410788448611188780),(693,8449626711987856973988),(695,130307430383788),(696,138554371571901),(705,9408979009251392127030),(713,131407076245678),(714,139654017433774),(748,255032272667680626076328968196),(749,1153061709319676092),(775,4685968447312394502206),(778,101166412365957),(780,140754603065534),(781,138553766617157),(787,213856219611140),(788,1148555905367113890),(789,216055242866692),(790,218254266122244),(791,1556667),(792,213858904293420),(793,222652312633348),(794,3318039),(795,224851335888900),(796,945855437886095507),(799,3252489),(800,3318025),(801,3350793),(802,1008923978503749768),(804,3219733),(805,3252501),(806,3318037),(807,3350805),(808,3186967),(810,3252503),(812,1153060608666992819),(813,3350807),(814,208047409677571340529015819915944450618853777054294036),(815,9076838520244908998831),(816,3318043),(817,3350811),(822,3318049),(823,3350817),(825,3219749),(826,3252517),(828,3350821),(829,43985162919943),(831,3252519),(832,60480052568134),(834,3350823),(835,216057927548972),(836,213861052039244),(837,217707194990636),(838,216060075294796),(839,222105241501740),(840,224854020571180),(841,432396697558696012),(842,274751466596843564),(843,3350845),(845,3350847),(846,67133437463523811758016901513461768236),(847,3252549),(848,3318085),(850,3252551),(851,3285319),(852,3318087),(854,222657145061452),(855,218259904036963),(856,217709342736460),(857,224307217989731),(858,216060880781411),(859,222108194734179),(861,3320805793169309999122),(865,3318109),(870,3318111),(871,1026939476591943827),(873,3726679202636424126496),(874,1837537925454839866),(875,1819523526945357882),(876,3219821),(877,3285359),(879,756685010740740136),(880,454914145604223053),(881,3285357),(886,1026900988382969956),(887,954843394345042004),(890,138548264091780),(891,1143994578694602878),(892,80273342496880),(893,963850593599782998),(894,819735405523927094),(895,1035908187637710950),(896,1008886589873487968),(897,100616656552071),(898,8634116662475946909868),(902,810728206269186100),(908,2089311044680208033113542966165508),(912,66498890031610684440100996),(914,9445881522747927617742),(916,9261305965378909757502),(918,54429382639636),(919,486444288650321940),(920,2213848004916915896326),(922,118211594469559),(924,9408974522152426143934),(926,55531042119757),(928,454893802491289620),(930,1837521980522930254),(931,25994192765705135744663556),(932,463926291520200745),(934,1153060608197435573),(936,1153060608130326709),(940,486444289657053225),(946,243207025671061508),(951,454900949786730537),(957,391858250309730311),(961,18135842856281024290144260),(967,76473265944723366846775390),(971,18135842856281025699545094),(972,8412544059460740776084),(973,1040457421293019305),(974,9445872513899875238061),(975,9445872513899271258316),(976,32989040254996),(977,77077654905422054654574754),(978,1035926876180766772),(979,1787980734951243780),(984,27204041057649034826792978),(991,48855051561269917769169213553247305732),(997,9076766467049387384998),(1002,53330475032593),(1006,69827176546359),(1010,122106156801986368461291570),(1011,14457078634785612051209858368500023302),(1012,722988116472113698553806782468),(1016,56631157776466),(1017,56630687752199),(1018,846777897163497605),(1019,51682885672982),(1020,12349415557),(1021,95118830026900),(1022,69825297276990),(1023,11879702670),(1024,1148536666665402566),(1025,56631157776406),(1026,2576009637333004807194080471728132),(1027,131401304367238),(1028,1071984270166614182),(1029,572024230469492798),(1030,140754603065555),(1031,67624126308374),(1032,69825297047574),(1033,51682885394454),(1034,1130524467246309524),(1035,34088551882774),(1036,1153061709319864540),(1037,1144019320726470803),(1038,50583374045204),(1039,140202229817554),(1040,103366240919692),(1041,1013430876733325493),(1042,192970331111500),(1043,977373484559269928),(1044,1153061709319733436),(1045,9408979012007419617453),(1046,140200082071718),(1047,55531511914532),(1048,140200082071730),(1049,30240126828564),(1050,572017632124526614),(1051,120960709206197),(1052,1153061709319864508),(1053,118209782120595),(1054,69827176415287),(1055,1040449722765156487),(1056,1148557008301686972),(1057,243207025469734916),(1058,1112492474403037332),(1059,12349513864),(1060,30240126607365),(1061,1139548159443697773),(1062,626473224678613065226743316512),(1063,91813382119474),(1064,1143996227424780340),(1065,81921133150260),(1066,572019281995628561),(1067,77380587498732844852428862),(1068,3320765255823988736044),(1069,77380586962747861326274601),(1070,103366442524819),(1071,1035926878865449012),(1072,855785096552456327),(1073,47834460618772),(1074,88255274414892394825711620),(1075,55529901023268),(1076,140754468692149),(1077,9999908916),(1078,1139529467276443796),(1079,101708449873960),(1080,1842001935952134150),(1081,1053947328648847525),(1082,69822679744544),(1083,1153061709319676085),(1084,115460667506835),(1085,50583239294981),(1086,14295687315),(1087,1139511872942653588),(1088,16980041909),(1089,9445872501804106219668),(1090,9408893424920318804130),(1091,56631627382820),(1092,1044936279962443912),(1093,1153060607592603709),(1094,14906752667249883291684),(1095,116010826260646),(1096,1139534415481462938),(1097,1148519072331612326),(1098,1107986675685179443),(1099,46733808001044),(1100,1153060607929024720),(1101,572019281996005438),(1102,1153060609606820021),(1103,572019281996062790),(1104,968375087236792486),(1105,118209849516195),(1106,454896551270359060),(1107,69822679760934),(1108,45633759518740),(1109,201766424133708),(1110,33854018585810625662386222),(1111,13221101638),(1112,1153061709319946478),(1113,3136320334185749331972),(1114,255032272667680624427061526532),(1115,76170960756909156876255428),(1116,32989040255012),(1117,636377652609971868687901425812),(1118,572010484829143110),(1119,53332488618001),(1120,16980336855),(1121,9335097462319832735908),(1122,34088551882790),(1123,1139539361270186146),(1124,139650191966350),(1125,486444290798026772),(1126,486444291267928132),(1127,74357571811289139212730516),(1128,9224412492627606724791),(1129,9076816018191838306487),(1130,454892702644117542),(1131,631420149206582906963197501602),(1132,51682885673030),(1133,69822679785510),(1134,9335160511064878760114),(1135,98417364082708),(1136,454917442998018089),(1137,62128917282848),(1138,833265998501306502),(1139,128656552288446),(1140,62125158744072),(1141,508960090515308561),(1142,55531511914578),(1143,1026919676791791668),(1144,38387527266825385827483692),(1145,1026920776303419446),(1146,11878776864),(1147,1144039658134085701),(1148,81919790981188),(1149,846777897297813668),(1150,8634116660276118233255),(1151,62128917102600),(1152,53332488224785),(1153,62128917102660),(1154,463901001477644326),(1155,55531042111558),(1156,1130506872711053460),(1157,137453719216338),(1158,140202498285778),(1159,9445881488105458729040),(1160,8560320698774472466596),(1161,508962286787174438),(1162,382843355278901268),(1163,828761849185280148),(1164,9335097462319832473764),(1165,69825297104947),(1166,436895898602676292),(1167,9445881522749001547966),(1168,45633423851542),(1169,8560320698775009263749),(1170,810717208602132532),(1171,120958896734355),(1172,936843841591451784),(1173,1031445275444158597),(1174,9224480046622218576019),(1175,140204243271867),(1176,8265069183311872639112),(1177,114358941237381),(1178,120960977436820),(1179,12751888526),(1180,9194569798),(1181,118761685950647),(1182,55528894341140),(1183,4649007398023202455628),(1184,113260906021007),(1185,32988100558865),(1186,1013430876934627527),(1187,59380406312996),(1188,62126567981073),(1189,60480052420678),(1190,495452589698629654),(1191,9445872477612233072813),(1192,62127104729096),(1193,140201625510042),(1194,936844941103079560),(1195,572024230469492830),(1196,990895283725566097),(1197,631419243840446821342454792354),(1198,1108005919353659590),(1199,1062975421308764229),(1200,60480052568102),(1201,9076694401758298259591),(1202,139654017376430),(1203,990895283725705364),(1204,38387490413869084560539692),(1205,56631157776422),(1206,15053092659383337893938),(1207,118757189099655),(1208,454892702778163205),(1209,972878686729945221),(1210,67627347927110),(1211,9076870067985173766183),(1212,9076838540034976899143),(1213,14497022085),(1214,103366442524836),(1215,62126970511368),(1216,62126970707985),(1217,3431499767861364768844),(1218,56631627538470),(1219,463918594066268167),(1220,9076766473640617984038),(1221,1130524467044843668),(1222,135255031472341),(1223,120958897053844),(1224,572013783833829438),(1225,1035944471051493460),(1226,117655261208647),(1227,56630687973398),(1228,9076843046387410083975),(1229,1022420481855627428),(1230,9408884439714182512806),(1231,1022418282630906004),(1232,8781690634858913120422),(1233,8449626707038779580580),(1234,43985028849681),(1235,62129655119889),(1236,1040432681274720391),(1237,12752117905),(1238,1031424932129947781),(1239,135252212621487),(1240,34088887328785),(1241,6789226047683496304734),(1242,572019282331623472),(1243,1148555360443285615),(1244,1148555360442638399),(1245,9076626847213796245567),(1246,12349530287),(1247,77077654905422054855901346),(1248,463926292795170823),(1249,56630687858696),(1250,138548129177641),(1251,30829748465705265861550086),(1252,9335065929974743187604),(1253,7969952822021810364549),(1254,1148557009711120609),(1255,1130533264211607716),(1256,77380587570812985120686244),(1257,77380661402828021924462754),(1258,125355601207437),(1259,463901001544704022),(1260,1328595429071634469),(1261,454896551270432809),(1262,990909030103941189),(1263,250093207523088300872695193606),(1264,860283745827127432),(1265,62128917086216),(1266,508960089911697440),(1267,56826302738913760392159300),(1268,382843355748802580),(1269,1153061709319946430),(1270,91820294275113),(1271,69825498669118),(1272,1837530776884428881),(1273,1148555360443424958),(1274,508967237811044429),(1275,463926292258414633),(1276,1148555356550946997),(1277,2287643992259299680265),(1278,140754603188407),(1279,62126433837088),(1280,14905518706793661481010),(1281,33539064520742),(1282,968371786755506323),(1283,14429888659),(1284,4021840617514677665836),(1285,34088551628819),(1286,53332421550148),(1287,572010485097603104),(1288,1153061709319692478),(1289,60480052543575),(1290,130307430523052),(1291,45633893752854),(1292,76473782309401008938549280),(1293,90718903599145),(1294,12751872135),(1295,418884249006489676),(1296,427893097528672332),(1297,71637267414776882990039188),(1298,1139548160517644476),(1299,463924642386993193),(1300,9445872513899875115196),(1301,140204712927413),(1302,69822679752751),(1303,67627347927078),(1304,247725470047715335),(1305,91816603738182),(1306,1153061709319823535),(1307,130299712094288),(1308,792728651904909447),(1309,62129789739056),(1310,990910679573217301),(1311,8412706206641659805877),(1312,441397847553171511),(1313,1148555359906619582),(1314,68916889244796382031970452),(1315,69827176046639),(1316,9335079391288017813558),(1317,972895731106496695),(1318,4132561614353581309996),(1319,4132561614353581310001),(1320,486444287844851717),(1321,1639371844329504817),(1322,1153061709319946423),(1323,463909248687333417),(1324,140202162667718),(1325,247725470584791078),(1326,454910295165706260),(1327,60480052568151),(1328,3542180232853445001236),(1329,56631425687559),(1330,59380540940324),(1331,30528771529027799841030148),(1332,56631426277455),(1333,105007051849766),(1334,59380540940356),(1335,55531578957860),(1336,968378385771675814),(1337,77380587498732848476881044),(1338,33853944681723146380099628),(1339,69825297104955),(1340,8523595835),(1341,810708411435352105),(1342,56631627014151),(1343,12684083232),(1344,12819341344),(1345,1153060609606778989),(1346,4685909891720273322016),(1347,53331616120840),(1348,108312969494662),(1349,22542538678277),(1350,1026940575633997924),(1351,66498779058364432614293574),(1352,91812442480648),(1353,105011884277854),(1354,2576145824339438990847552293847044),(1355,14497275975),(1356,14610325770565971460142),(1357,69826370846779),(1358,66800715437450194964250757),(1359,1148522370866495654),(1360,15053047628335000698926),(1361,179776191578188),(1362,30830929201458765682499590),(1363,222105241526313),(1364,69822209974304),(1365,121510397911126),(1366,981902380337037398),(1367,4648863265240792809516),(1368,50583642480708),(1369,76473266007791356970631330),(1370,105011884048467),(1371,10846928735012546469897),(1373,8634103167071704154309),(1374,1824027674583752780),(1375,1783495277937418316),(1376,12913288357382778961998),(1377,14942299595603071041604),(1378,123159329734855),(1379,53332622442513),(1380,7010591510953762545734),(1381,103366442524835),(1382,135254360342599),(1383,9076843046386672386214),(1384,119860593524848),(1385,508950742452011053),(1386,1139523418284261516),(1387,138546921259060),(1388,1040450275608117380),(1389,990904630581035153),(1390,792713258406576263),(1391,53331616104480),(1392,130307430326404),(1393,463924644199129120),(1394,56628540227631),(1395,463901001544548359),(1396,572008833883758630),(1397,14462814868921438027822),(1398,88255311515560969450618884),(1399,131407277514886),(1400,28110661563314022130049030),(1401,727939573918184966781059522583),(1402,103366241173673),(1403,633902378470239620021729198242),(1404,7584186385),(1405,92366224818193),(1406,619044376919506660841263349906),(1407,9335065929974743072916),(1408,1035920279111000104),(1409,55531042029576),(1410,135255031472338),(1411,74356907728502485467431047),(1412,130298906689604),(1413,62128917299232),(1414,6198763614035793444904),(1415,1013428677709955220),(1416,508966138030718993),(1417,118759605018759),(1418,62129319985231),(1419,108308808261712),(1420,77078097654299220142841990),(1421,9335178527112722612397),(1422,2576145822525718206518734099038252),(1423,140204242853999),(1424,6936804533558808641621),(1425,62128917299292),(1426,12348203017),(1427,92368977051688),(1428,1062977070912282788),(1429,12349218949),(1430,4649011904371877331020),(1431,62128916897829),(1432,572019281391935567),(1433,55531511914516),(1434,52232909922324),(1435,1148541062429278262),(1436,990910679573217413),(1437,544758000333941088814342766726),(1438,549493036112338997),(1439,16040575151),(1440,140754602672303),(1441,13893091503),(1442,1031427680908943508),(1443,17114521813),(1444,123709823844433),(1445,9076870068535266394247),(1446,9194487876),(1447,1040450275608510662),(1448,70126147096801536703266948),(1449,62129185644621),(1450,1144053405720756278),(1451,9445881522747523989558),(1452,120960776110213),(1453,101166412365969),(1454,140199880163382),(1455,118761685901447),(1456,81917643235378),(1457,1108003719927685255),(1458,139102718173394),(1459,16980304085),(1460,1153060607593439420),(1461,936844939492442248),(1462,16846094551),(1463,990910679572709523),(1464,140202431144134),(1465,1044962122512498852),(1466,69823015346224),(1467,1153061706366836926),(1468,1153060608667254995),(1469,47832447107091),(1470,990904630581084305),(1471,123709555343565),(1472,69822679760918),(1473,69822679785494),(1474,7584202769),(1475,135254628827351),(1476,62129789599785),(1477,62128917037073),(1478,1107986675685179539),(1479,130299711848496),(1480,76473782453557429774450736),(1481,140200014921894),(1482,140201894011046),(1483,1153061709118554327),(1484,140752589652049),(1485,140204511707319),(1486,76473782516625420837994605),(1487,9335065929974743187652),(1488,1148557009039925461),(1489,1040432681274720425),(1490,959367887847833764),(1491,118759403888788),(1493,828762948898160788),(1494,13503584176538181550119),(1495,67623992123440),(1496,1139510219983683638),(1497,810740302977540228),(1498,13356220551),(1499,846777347407683732),(1500,1031424932129874068),(1501,74357498236005667501957255),(1502,981901280825409620),(1503,234198726703366148),(1504,116558232862804),(1505,8449455565305607004329),(1506,47834460635158),(1507,9408911461862038323398),(1508,14647106637931078631428),(1509,1837528577726980174),(1510,38386715538020300621275180),(1511,71335183677961894102401192),(1512,1842018980395655174),(1513,9408979025753060155582),(1514,1148557008301613246),(1515,118761685328007),(1516,633901773896631326170330546338),(1517,1008923978503749780),(1519,3579091739247999860805),(1520,15101255878),(1521,1035920832222511120),(1522,1837537925454880826),(1523,16040902799),(1524,391858251249369095),(1525,67707742059747063718666325),(1526,56631426146372),(1527,1783460090746355756),(1528,121502545199184),(1529,8265105231902517043348),(1530,9335097462319832539309),(1531,950360688592978068),(1532,8781695141208258961583),(1533,76473781971622239651889184),(1534,1139548152262303761),(1535,140754602672239),(1536,130306356584580),(1537,138005219827910),(1538,9408947493956518199486),(1539,117110136275091),(1540,99517144924305),(1541,114360954724497),(1542,38085295888482371839295534),(1543,609136625549358436973200851078),(1544,101166412365959),(1545,62128648724528),(1546,9261094287950891442270),(1547,1008923978503454856),(1548,1008887689518964821),(1549,1126004373065261239),(1550,13355786320),(1551,47834460708872),(1552,224854221955118),(1553,1139532215988297893),(1554,26391030702085),(1555,118759605313683),(1556,9408884439712303276198),(1557,9664471121),(1558,9408965512754147868847),(1559,13429734144349726933060),(1560,3209981195393813356548),(1561,1139548160517742780),(1562,140752589553869),(1563,62127776063527),(1564,34156213138218936416452684),(1565,279804977871408416812245041188),(1566,69826371084375),(1567,572017629976780822),(1568,38386900045993434027507756),(1569,8634089656273022886021),(1570,140204712927415),(1571,53332622811168),(1572,126452360929359),(1573,30829305680793252013326340),(1574,138550881624118),(1575,2140029502323630850052),(1576,74357719601440899483492518),(1577,9076870067985376010409),(1578,8412679160296561352741),(1579,6789194545579406164113),(1580,138548129570897),(1581,30224768984008543076139012),(1582,17531416839961858464342022),(1583,572017632325853246),(1584,1008926177124515936),(1585,3320765255821304053764),(1586,1819487238497837088),(1587,53332153065540),(1588,463926292795285545),(1589,118761685926071),(1590,118761685704851),(1591,454892702778335252),(1592,1153060608667254963),(1593,130306893258900),(1594,118761685418119),(1595,1035946675981107334),(1596,7969961827022981349508),(1597,247606143699950350403966746630),(1598,3984951630218375176245),(1599,69824827506767),(1600,30226798337552225449451541),(1601,454896551270432813),(1602,8560329705974398263431),(1603,234199826416320516),(1604,1783478785128718412),(1605,1157565308946219104),(1606,27203967239140392348729348),(1607,25692551701197325070286852),(1608,1153060608667295932),(1609,55528894382125),(1610,55531042127892),(1611,9076870067985174806567),(1612,1071983720276615337),(1613,414377900465774601),(1614,13356277840),(1615,454892702644117512),(1616,1008923978503725225),(1617,609138438938087858917432672390),(1618,463904850171043881),(1619,463901001410486280),(1620,2287666511357753499685),(1621,138550881722422),(1622,454910295165779973),(1623,9445881521099197178046),(1624,1040435979809603750),(1625,31131795439656287464644612),(1626,572019281996005414),(1627,108862792409223),(1628,1148557009979449525),(1629,14647264289761727758386),(1630,9408978988365301678134),(1631,423386199232012307),(1632,1157564200911765600),(1633,9335043392729313575008),(1634,1062975421309026341),(1635,2555831227387850161384702540685318),(1636,30528845325001400611414057),(1637,100617461989524),(1638,3394583758416468148230),(1639,17114194065),(1640,26297162157927934854217732),(1641,16510542037),(1642,9076770979994460938406),(1643,34088820334630),(1644,104465886945446),(1645,71335072983978957992132740),(1646,572013782222954537),(1647,572019281995948094),(1648,179771359150084),(1649,1204366),(1650,463926292661051433),(1651,9335178530961348583573),(1652,279808000370424894123485380652),(1653,62129655373895),(1654,3542193746401441669189),(1655,123709353820308),(1656,3763586205431351590988),(1657,123709353820341),(1658,1013430876867567824),(1660,29140078370836),(1661,454917444138770437),(1662,53331481591816),(1663,454917444944371744),(1664,8523726907),(1666,549493036112338963),(1667,15053115172981817532478),(1668,143617668984422448746939432964),(1669,62129655521321),(1670,62129655382057),(1671,62126568210473),(1672,891803995416363143),(1673,38386936971016125895204926),(1674,110016382110509113201205268),(1675,572019281391763503),(1676,69825297080375),(1677,62126568210477),(1678,508967236401504301),(1679,62129789599789),(1680,38386936975519726462230604),(1681,508967237274173517),(1682,55530706542662),(1683,432396697558696005),(1684,436895898468458528),(1685,34155475169369098174210092),(1686,995392284404072584),(1687,69825297096763),(1688,30829748429675369062522886),(1689,6375989316),(1690,2555831225272008593607271031193650),(1691,123709488275639),(1692,222109872152620),(1693,113262449713296),(1694,572019281995808830),(1695,1639370194458222636),(1696,1139536064882180192),(1697,319793509916024868),(1698,28412966863737468869582852),(1699,3615931166055800913958),(1700,1837537925454864445),(1701,76473007717346079250292900),(1702,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fac3eb85010fd9 0x168426f8692844f 0x2cd467c83cf1412 0x9c4097845508ae) (w 0x158e1e885a08a03 0x304c34946b98792 0x310c031871e9573 0x8ac0c585dd039e)) (q (w 0x27442fd85f302be 0x13dc20685a10ab2 0x1f424e8c271001e 0x12fc4e84b5796ae) (w 0xdc5d949d196ae 0x17e409d85b90a42 0x73c640829e9753 0x22438f8063074e))) (q (q (w 0x2ea44638335028e 0xa6c21985a10ab2 0xa7e0078753018e 0x734238804b1085) (w 0xa7c5d4c3a10736 0xd5c06480cb0866 0xa7e524861f0f2a 0x2f9c2c68b9d0b39)) (q (w 0x172c30e81470ae6 0x1e2439d85dd0672 0xa7e007829f0fa2 0x18740a3840918c1) (w 0x1e2419c85cb098e 0xa7c2f484bf0fa2 0xa6c246849713a2 0xa7e1ab8a4904e2)))) (q (q (q (w 0x136436386b90d19 0xa7e138812f053e 0x17a6097848f1571 0x16f454f83a11521) (w 0x16842ce85730c3a 0x27b454f46b98b96 0x27462dc85bd0a42 0x18742b98ba91711)) (q (w 0x9c435c855913a2 0x1e4c2e5833906ae 0x114c14f87ef0fb2 0x32c13884330bd2) (w 0x158c1d8429f8192 0xf44504456393e2 0xa841a784e30b42 0x158c5e8877b02c2))) (q (q (w 0x10cc2808271025e 0xa843bd46b98992 0x1d142708bd1069e 0x9c409786b908a6) (w 0xd1a35cc4330a02 0xf4450489d18612 0x4bc5c485a10c0a 0x109c3bd49ed84e2)) (q (w 0xec4356866f17a2 0x114c26989ed0792 0x140435c85e9053e 0x81c2198271025e) (w 0xa1431b40bf817e 0x1cbc15383671796 0xa7e0b3845508ae 0xd9c14283f319a1))))) (q (q (q (q (w 0x10cc22b82a7053e 0x3224253429f82ce 0xd742298a6f091e 0x3245e8862d0d8a) (w 0x59c3bd829f0196 0x2fe1038433017e 0x1af423880f10c4d 0xa7e1e784a719da)) (q (w 0x11c2280c0f10171 0x18b42aa86b981e2 0xf3c14f84cf1912 0x353422a8457166a) (w 0xa7e219828117d2 0xfbc18f89fb074d 0x1b4426c86d507e6 0x1acc2d78427092e))) (q (q (w 0x2f4444681610bb2 0x189c332862d0c66 0xa045f4829f0192 0x1b52213cd4d0866) (w 0x14c435985af05e2 0x25b22aac281118a 0xb1c16281990c06 0x2fc21382068bb3)) (q (w 0x1d141ac8452884f 0x18b421384cd1912 0x81c14f80c917a2 0x10cc1408be91a9a) (w 0x123c253429f817e 0x59c21988ed14de 0x1b82213cbd10d8a 0x109c2668c890e8a)))) (q (q (q (w 0x20cc0648bd10c5a 0x35345f4829f02ce 0x81c21980bf0502 0xfbc33d8470817f) (w 0x125c2d7429f87e6 0x210c23886bb1902 0x109e21980c90196 0x195c1f980f508e1)) (q (w 0x10cc5e8800b0762 0xd22005c0c90196 0x19b434c814b065a 0x14c233dc68f0406) (w 0xe743df46998332 0x2cb2370c471132e 0x9c42f447bf879e 0x2e246608226911b))) (q (q (w 0x1efc1f783f915ae 0x15d450042278942 0x348411347bf8bfe 0xf3c1038b35017e) (w 0x89e219845508ae 0x17c432804b08e1 0xa7c3568677070a 0xce44db429f8002)) (q (w 0x1df42ee85cb1872 0x2fea432c7810eda 0x2d542c185dd04e2 0x138425288650b07) (w 0x10cc22a84a109be 0x133c56b84c9099a 0x89e05f8207044e 0x2eac48b8157137d)))))) (q (q (q (q (q (w 0x1e4c3f78cab051a 0x1b82432c00f0efe 0x1b8605486770d06 0x10cc42187e708e1) (w 0x2ec449247e78056 0x168248bc0c710ca 0x26fe2f985591732 0x2cda4f6c5dd16ae)) (q (w 0x4024fdc5dd1972 0x1e5416e8bab1436 0x249448b827113f6 0x1f9a432c0c710ca) (w 0xd6414f86ad0dc2 0x114a370c4330056 0x9c437087e78bd2 0x134c219877d122f))) (q (q (w 0x1e42500c86509aa 0x10cc48b8a011102 0x245e43284d509a6 0x173c37089c30fc1) (w 0x4040ab805d119e 0x1dfc3c98cab1756 0x219426984d5122e 0x2fc103800f018e)) (q (w 0x1b842294865844e 0x15cc3be8b8909be 0x17742e583390c3a 0x133421987810eda) (w 0x1b8248bc4c9099e 0x160a370c4c9099a 0x114c25084df09c2 0x245c26784330dc2)))) (q (q (q (w 0x89c43284cf15ae 0x26fa113c0bf040e 0x1df42ee861f04e2 0x34842c1c7750f02) (w 0x115c1e78b350942 0x2732370c43308aa 0xc3c432c5c70b1a 0x17742fb874b0fbe)) (q (w 0x1fb464587cd001e 0x245c138812e922f 0x2cb41f983f90d32 0x26fe0788a0a922f) (w 0x9ac138869d154d 0x18dc0168027039e 0xa7c35683b10de2 0x9f44df869d89aa))) (q (q (w 0x72a48bc917064a 0x2dec31b802d004e 0x2cd448b86e09387 0x115422b83cf0942) (w 0x2e243f546e18866 0x2cb41f783f9122f 0xf3c3708d211403 0x10cc22a8457166a)) (q (w 0x9c46128bbe8dc3 0x286e01183a89417 0x29263ba84bf0b05 0x1a72548c5690315) (w 0xc944df827d06b2 0x89c2198a4909a6 0x1df234ec0bf040e 0x11ac16481971416))))) (q (q (q (q (w 0x402524c325137e 0x12842c18a49169a 0x10cc171869d08a6 0x89c37080c70576) (w 0x33122c1c207017e 0x9c42d081cf0ab2 0x1f6c28187ed0d3b 0x1a743e64a498fc6)) (q (w 0x28ac3e387c90a06 0xe6c4cb839d1492 0x29261ab843308d6 0x15cc2d58a6b0c31) (w 0x2ae60cc86990a5e 0x10cc5248c3108e1 0x1b8401580bf040e 0x160c10380bf044e))) (q (q (w 0x12844468cc29493 0x81c524843308a6 0x9ac34345838b06 0x16145df86e9184a) (w 0xa1c0cb81931416 0xc9416282c9187e 0x19ac0a583489493 0x16bc2eb82030d2a)) (q (w 0x9bc15f85570d5e 0x30940e5826504d6 0x282c61880230052 0x26fc13e8a4901e6) (w 0x1b8421984d5064a 0xe7434e87ea8aaf 0x1f6428183570736 0x19ac4cb87e08cd7)))) (q (q (q (w 0x1faa335c43308d6 0x11c407980a91416 0x155c2c184330cd6 0x81c05f82270dc2) (w 0x114c44687ea8cd7 0x10cc2ab85830cd6 0x155e10380bf044e 0x1c12109c00f0425)) (q (w 0x3c4674583801e 0x1a7600788c68cd7 0x22da189c00f0625 0x3c47346e1801e) (w 0x21ce00788728e0b 0xc3a442c00f1109 0x3c4e9430f801e 0x1e8e00787a2911b))) (q (q (w 0x62009c00f0025 0x3c00e4019801e 0x22de0078aba803b 0x2bda463c00f17b1) (w 0x3c55948cf801e 0x274e0078c4291cf 0x23f2118c00f0461 0x3c46b48fd801e)) (q (w 0x235e1e583a2801f 0x70c2ab4a0b8d26 0x2ace5458bbe8aaf 0x162255dc2871a8d) (w 0x2bde2cd85a1047e 0x2fc5a6c02b177d 0x3cc3d84b578386 0x1324113843316ae))))))) (q (q (q (q (q (q (w 0x1ec60e182070aae 0x2d5e5bd8a8b0199 0x11c418f83591a69 0x3c45cec0ad137e) (w 0x133c11384330f62 0x70c10385570992 0xd3415e85ae8f63 0x29065208aa70dae)) (q (w 0x193c35b8c6516ae 0x138425287450d5a 0x2fc21987b108a6 0x155c26784c9099a) (w 0x1ec60e18207044e 0x1adc6328a411385 0x12943a286ad053e 0x1ec422a845709c2))) (q (q (w 0x133411380bf0866 0x70c10384c9099e 0x270c1d8429f8aae 0x2acc22a8457094a) (w 0xa7c0cc8b7b130e 0x89c2ab84cd0992 0x70c05f82070866 0x5d610f8174844f)) (q (w 0xa7e079838508e1 0x3320bac1750391 0xec432789970152 0x2cdc3e845578056) (w 0x4c38647b18eea 0x270e16081c8930f 0x52a520ccbb0d15 0xd3a559c66d00c6)))) (q (q (q (w 0xc8c3474b378296 0x2eae21988ec9753 0xd741134bb1844e 0xefc67d87189767) (w 0x10cc27f89f71382 0x31cc2b74719844e 0xc5c09d85f907ce 0x37c5aa89c18bba)) (q (w 0x18742b98a7a93ef 0x1e042e585dd0672 0x128426f89f70eda 0x141405f8ad71762) (w 0x70c10384cf044e 0x8345298a5093ef 0xc2e110830a841b 0x26fc0e3831f0a26))) (q (q (w 0x2e2410680cd0752 0x2ecc22b8b57175a 0x1a5c37286f118ca 0x12943a286ad0c9e) (w 0x1c645d884df09c2 0x133426784c913ee 0x89c05f82070866 0x2fc56b420d8386)) (q (w 0x27ec5aa464f8386 0x4c00e86fc8de3 0x27de2ba8b888e33 0x249410686f10c9d) (w 0x193e0e1820d017e 0x1e42378c1550201 0x115c68680c71996 0xd8c39e83d302be))))) (q (q (q (q (w 0x1e62492c69314de 0x24923ccc2dd051a 0x123c10682270866 0x193c10384d51762) (w 0xf4c686877c924b 0x135449286930e7a 0x2fc5d8848f0c9e 0x8340e18227040e)) (q (w 0x249600e86f48c9f 0xc8c18f82030d95 0x16ac61882c509b2 0xefc0b4816308ae) (w 0x10cc3498a6f06c6 0x193c1068227017e 0x80e0e18207091e 0x123c10183ab1401))) (q (q (w 0xefe10682071762 0x4c00e80190dfd 0x280606f89c093f7 0x29463ba87d10942) (w 0x13dc529c3db0f3d 0x29ee2ee861f0be6 0xfbc1fc8b890fd9 0x8345288a7b0406)) (q (w 0xefc5d884a1017e 0x70c10382270a0a 0x30c40148a6e8407 0x114c22b8a490d26) (w 0xc9413e89bf1766 0x193c10184d309aa 0x2fc1038433041a 0x2fa205fc2270386)))) (q (q (q (w 0x81e5e882038502 0x83600e8019130d 0x89e0ad81570569 0x185a007c339001d) (w 0x172c19c88310b7a 0x2d6c58c8146877f 0x172c38183391062 0x6742bc85308c9f)) (q (w 0x13624c3cc810d6e 0x1b7a524c3ab075a 0x84a528c013003a 0x5dc50a4a7b8676) (w 0x2d1415c88390bee 0x10cc1034b198bba 0xc8c2ab81a2840f 0x33400289bf16f6))) (q (q (w 0x1334644864b0cfe 0x1dfa5abc02b0992 0x193c40e8793040e 0x132426683c90762) (w 0x114c40e8769018e 0x2d5a5d8c0bf0866 0xb843b44bb3840e 0xec45d98c4c97b3)) (q (w 0x20743b484c9099a 0xd6405f843308a6 0x2f7605f87689767 0x1374233844b17e5) (w 0x2f745f9c81d018e 0x5245ad871c97bb 0x1da40638bb109da 0x2ec605f881d17ba)))))) (q (q (q (q (q (w 0x114a5ecc0bf17b1 0x1fbc5d884331766 0x40402e8c1e9763 0x1f8461889969767) (w 0x5fc4cf851f0a92 0x2fc3b487930c36 0xac1ab80c70536 0x2f7640e843308a6)) (q (w 0x2f725b9c54916e5 0x644924bd997b2 0x85c1a349258026 0x1ada5eec2a318f6) (w 0x1b5c34585af033a 0xb045ee83070612 0x11c430d85050aaa 0x10cc59683f307f2))) (q (q (w 0x2924319862d017e 0x68a2aac6d10502 0xb1c19185278a4e 0x161a36bc46b058a) (w 0xd3c298814b134e 0x2f7410b821f0582 0x161e14082a318f6 0x2fee18383090d1d)) (q (w 0x141435b8ae50b0e 0x16bc36b84710c36 0x1a0c2aa83af092e 0x1bcc31686330cd2) (w 0x32410382030502 0x2ec405f87930efe 0x2f6422a84530056 0xbfc3b545558866)))) (q (q (q (w 0x31c626864e8cd3 0xaec3b487ef08aa 0x155605f84330aaa 0x11c436b831f0fc9) (w 0x30c400280ad137e 0x2fc3ab87e5819a 0x1ab440e802b0536 0x19fc32584c9099a)) (q (w 0x10cc22983631912 0x13c5a6436397e6 0x16841a189bf0592 0x238c2718b5707a2) (w 0xa6c61884710ece 0x207421984530056 0x238e05f8757017e 0x1e2c5a6c3171689))) (q (q (w 0x2d365a687d696af 0xac14d8c311739 0x1aec219881d08a6 0xac14d8c3108e2) (w 0x2d5c40e843308a6 0x2074063836311c6 0x27aa1b1c5550992 0xad418785b70676)) (q (w 0x5fc1138b4511c7 0x2e765f3814696af 0x84c2e383330c32 0xcec5a04bb1911a) (w 0x2f662b485f49683 0x17745a0830f1762 0x28ac3af4bf38c3e 0x1482609c0bf0ed6))))) (q (q (q (q (w 0x2d145ab899f0bda 0xc3a5abc2e102fe 0x2c6630f8b191682 0xb841138b570f8e) (w 0x404206893896af 0x17b43f1838309ee 0x147c6a585210a92 0x1f6c0bf8b45133e)) (q (w 0x304c1708b570fa2 0x11542298357018e 0x155421983631756 0x69c19a8cd886c7) (w 0xacc113830f0cd2 0xa3405f881d018e 0x69e2aa836305ba 0x17e403c807b0add))) (q (q (w 0xcec61643638276 0x4437e46698b8e 0x1f437e49398036 0x4dc08981110426) (w 0x306249cc9390276 0x2ff43858b5780e2 0x17742198455018e 0x1e4405f875709ba)) (q (w 0x19fc10387e49827 0x322435683b10c96 0xd6426484cd0866 0x3066229802b017e) (w 0x1554609843308aa 0x10c48687189827 0x10a42b98427101a 0x19ec385859b0506)))) (q (q (q (w 0x9b413a85590ace 0x23b44f685f304d2 0x103418288f30f22 0x187c25f84f71052) (w 0x1154229876d0f12 0x15542ee8433034e 0x2d0434e44279826 0x27b630f867b9052)) (q (w 0x2eac3e3873f1a82 0x256a5d5cc130aaa 0xdec3d2850311fa 0x20a423883110632) (w 0x187c39384bf1862 0x307c13a8064985b 0x2ec260fc0bf025e 0x30b43ba4bb19682))) (q (q (w 0xac2aa80bf0eaa 0x10cc0d3845508a6 0x30b65d584271826 0x19ee30f84bf0cf5) (w 0x161c18383090d15 0x1b5c35b898708e2 0x307c59684970b5e 0x292431686f3017e)) (q (w 0x18ec14082070da2 0x18cc34186270cca 0x161e06484330406 0x2f545bb890d15a1) (w 0x1d2c2b382130676 0x13dc2f983110632 0x1f342ee84bf1052 0x141461685871916)))))))) (q (q (q (q (q (q (q (w 0x155460984271756 0x10cc22a84530056 0x115460c8794884f 0x1fb231dc4270866) (w 0x1e0431d88ed0b0e 0x114c01584270f2a 0x109e0d3843308aa 0x1d9c2c3c2df0c9d)) (q (w 0x1d54437864e8c77 0x1dc56a46658576 0x1c8c36f869d0026 0x97c4038bdb05be) (w 0xf1c00546d78812 0x45436b80430032 0xaec233844b0222 0x51c30e8409018e))) (q (q (w 0x172c2ee83390286 0x31c33284c909ba 0x1d7a332c0bf103a 0x311406380bf0b0e) (w 0x69c2aa8665103a 0x13745ed41a7884e 0x44437b466585be 0x1c0c080823100de)) (q (w 0x31c33287d1097e 0x1dac3a982df08aa 0x112c2aa8427034e 0x69e05f843308ce) (w 0x1da2213c02313c5 0x213c13045559942 0xcec0448287063e 0x9a438386910ae6)))) (q (q (q (w 0x9b42cd821304c6 0x1d9c089884d17fa 0x31cc5a287230eae 0x17e409b89c10ab2) (w 0x15542ee831701be 0x2fc233844b0e8a 0x137c26684dd0942 0x2b5a2aac1a709c2)) (q (w 0x15562aa82bb1102 0x201e2aa8cbd15ad 0x11fc22b8a1b0fc9 0x1b1c36586cd0c92) (w 0x2cb426c83cb079e 0x69c24780bf0866 0xe8a23fc555100e 0x307c3b3455588a2))) (q (q (w 0x218c1af862b0c7a 0x3cc1f780bf0aaa 0x15561f98bc501e2 0x37c2aa82e11765) (w 0x11fe40381a708fe 0x7ca2aac17f16e5 0xc4c1fd464991ea 0x11fa1fdc337110a)) (q (w 0xfec16d447f85fe 0x17a216dc0df0b96 0xc7c18543fb84ea 0x9d44a4834f0b42) (w 0x1f9613b809a8617 0x48418e88f50135 0x1c240428141028e 0x1c34035877d0616))))) (q (q (q (q (w 0x138426f80d101ba 0x1d5426687450d2e 0x201e0d3847f017e 0x119c225806f182d) (w 0x1dd440380bf0eaa 0x11fc3be484d88fe 0x1a744ac8212909f 0x1c2404281470676)) (q (w 0x2134386884f0616 0x201c11881130222 0x137c27087450d2e 0x69c2508775099a) (w 0xc2e23f877f0e4e 0x1a5e30f869d1051 0x12843bf89ed0615 0xc2e23f8727034e))) (q (q (w 0x1e92403c1af17cd 0x7ca426c37b0f36 0x1704477817b1346 0x1ac16782d5110a) (w 0x115c3868357035a 0x1c9c06380d101ba 0xb7c32782df0b96 0x1db405f87550866)) (q (w 0x1c02185c47f0616 0x140223fc0d101ba 0xb431689bf05de 0xa0410382a708ae) (w 0x81e33184330406 0xbbe395869d1271 0xcb2280c64f0ed1 0xd3c2cf82e70492)))) (q (q (q (w 0x1402327c2751292 0x1d5a280c769189a 0x84a331c0bf16ae 0x4dc03c884f8226) (w 0x1c2a431c69d0276 0x1a6c3c8864f0cc6 0x1ac410384df09c2 0xc2c2668745094a)) (q (w 0x26a331c1a7091e 0x48419d821304f2 0x2140a081470226 0x198c06880dd0dfa) (w 0x1e44327870b00e2 0x1cac34d84e109be 0x1ac410380bf0eae 0x123c2668745094a))) (q (q (w 0x1bd2331c30b034e 0x1404430829501ba 0x1da462683391062 0x45409f86d68a03) (w 0x51c30e864f0222 0x1c8c19c863b0462 0x112c2c385dd0b96 0x138426f84a108ce)) (q (w 0x81c33185010d36 0x13343a284a50d62 0x2fc0d3848f0616 0x2143278706827f) (w 0x1b7c19c81470ece 0x51c403861c8b0f 0x17742e58339105a 0x3742c3863b85be)))))) (q (q (q (q (q (w 0x137c280813f01a2 0x2fc331869b09c2 0x1d1425286b1040e 0xc2c0d3848f099a) (w 0x1d7c31d8788827f 0x4fc2c3c7cf017e 0x1b445e884568c9f 0x123c59684d9079e)) (q (w 0x1b1410386be8cc7 0x80c24786630aa6 0x4fc32786bf8866 0x5ca09fc30b034e) (w 0x124331464f8ce2 0x198e69983a90746 0x9b43718d3f0b35 0x1a4c2f486c107f2))) (q (q (w 0xf3c3c8835d094e 0x21943c646c1891e 0x1b041d183830d2e 0x1e4c30f84f7081a) (w 0x4fc26e84a10e56 0x311428046c1834e 0x140609f80bf0d82 0x2fc3b48c450ead)) (q (w 0x149e29385ae8d83 0x4fc26e86bf034d 0x84a09fc30b0a02 0x1f8a185c335065e) (w 0x1ac322432f8f36 0x37406886f70a03 0x119c22584dd0cca 0x2fc3b5879505be)))) (q (q (q (w 0x2d543f74665827e 0xf3c33146d7827e 0x10cc2478b2d0796 0x4fc36b87810cca) (w 0x28dc3f646e3834e 0x23dc228865d100f 0x154c35e86630ca2 0x11c41fc83ef0cca)) (q (w 0x1b5c3c086e307e6 0x10cc0d3813f0fde 0x81c65087808ca3 0x133425287451912) (w 0x123c233844b09ba 0x4fc05f876b034e 0xf9c04142078ca2 0x16f40bb83630bf2))) (q (q (w 0x2bd45a2813b0572 0xc5c06f83e78fea 0x198e250865d85c2 0x2fc3b587ef034e) (w 0x1afc3c04665827e 0x4fc32882070cca 0xd74663413f834e 0x10cc5ef8452834f)) (q (w 0x14246a485ae840f 0x69c4ef46518c6e 0x69e2198cc706fa 0xa9c15289710ca1) (w 0xb6c3bf465188ae 0x21bc3b4874f0f26 0x1d5c440875485b7 0x13742338ca08ccb))))) (q (q (q (q (w 0x1c340d6882c8d7f 0x1db45ed80dd01a2 0x1374233844b0d7e 0xb6e43782db0cca) (w 0x119c3b48ca10efd 0xcec4d587068ccb 0x1d9c089821317fa 0x37c2fc813718e6)) (q (w 0x17743918755062e 0x1b5e26e8ca08d7f 0x115a371c1150281 0x1b5c3be47f58d76) (w 0x2fc26e86650d7e 0x119c09f82070942 0x23c02d46658896 0x31cc2fc46bf8352))) (q (q (w 0x11442138bbe8daf 0x3c4219846d009a 0x1fdc05f820705b6 0x10cc23686650fea) (w 0x81c16d80f10946 0xb6e05f813f0fee 0x23aa213c1a31189 0x1340f146658292)) (q (w 0x10cc3fac46d03c7 0x1fdc02681a691d7 0x81c16d843308da 0x8ac2fd42db827e) (w 0x1dd45dc87c69273 0x277e0888230930f 0x56c0ac88930e55 0x112c650875e9127)))) (q (q (q (w 0x277c37c4a4988ce 0x89c080806b00de 0x1c542a2801e95a3 0x2b56035807100de) (w 0x1bc03581110e19 0x2b5e39381010462 0x147a524c0bf1491 0x2fcc3b04af58a92)) (q (w 0x2d16391876911da 0x1f825aac61f0fd5 0x5fc1c1899f15ea 0x2c624cfc3570c36) (w 0xb844cf82e1044e 0x114c23680c7168a 0x2fc2198a4908aa 0x11b257ac13f05b6))) (q (q (w 0x15a429085030f4a 0x114c1ab88ef02f6 0x1dfc05f87550866 0x2d043d285c7111a) (w 0x1dd43bf861f08da 0xb6c2198af50e4e 0x20ac5d84af5827e 0x20ae39187690c3e)) (q (w 0x1c7402e897f15a1 0xb84604899f0202 0x37c05f84a11056 0x10cc524846d1456) (w 0x20ae57a813f05b6 0x1c9c3ba89ed0efd 0xb6c57a84a11056 0x27b62b685f89057))))))) (q (q (q (q (q (q (w 0x11fa2c3c2db0b0d 0x119c2258bdb0a02 0x28ae2b98b848a03 0x1f2438985410f9a) (w 0xe0c0f8807103ba 0x112c063848b0206 0xdec05f875f08ce 0x124c31b896c83bb)) (q (w 0x194435d802d0706 0x77422a84571066 0x161c14080f10a02 0x1d7c3fb846d009a) (w 0xb6c09f80bf0866 0x1e6c3f041dd9056 0xa545d145018c36 0x219643286968b0f))) (q (q (w 0x25b6391867b0ed1 0x23f433485b912b5 0xc8c4624a498426 0x2922568c589175a) (w 0x13bc11881131252 0x1c74038810309e2 0x24a63a78b55170a 0x1c74214842b1249)) (q (w 0x8c408a87eb170a 0x2dca524c74f09ee 0x114c1ab861b02f6 0x2d044468a490942) (w 0x2b442e3874f1252 0x10cc1c1837d0fc2 0x12fc432492986f6 0x1a3c18f88c49493)))) (q (q (q (w 0x2e140a54af58346 0xc1437c831d0692 0x1d0c2e388290c2e 0x19ec00d8011002e) (w 0x12fc1c1837d15a2 0x1bcc49485dd0c3e 0x32c315866717a2 0x2fc4b680c9009a)) (q (w 0x10cc23681e3018e 0x20ac09f87f703ba 0x6452841e385b6 0x1b0636081dc85b7) (w 0x1e4a38cc0190e31 0xc1442045018a02 0xe0c28084a115e2 0x115c22a804d06f6))) (q (q (w 0x1fdc23686c10866 0x10cc0f181dd027e 0xc2462d41dd9056 0x20cc1528651005a) (w 0x115c0ee828101e2 0x11b402681e308aa 0x2fc219882b0fee 0x15e42cf41dd827e)) (q (w 0xe0c19788f683c7 0x155447b450186f6 0xe0c3f1845306ae 0x10cc23680bf0ed6) (w 0x1dac33181dd027e 0x19460ee87ef017e 0x11b402681a7040d 0x19443c087f70866))))) (q (q (q (q (w 0x146a0d3c13f03ba 0x23dc2a48503100e 0xd32331c3570736 0x2bd4360c32304d2) (w 0x124c2d786b71926 0x1941d484190762 0x201e1408b850296 0x20a634e898f0425)) (q (w 0x198c22988070fd9 0xdf43f18ad1034e 0x18cc05f876b0706 0x199c31e8bd10de6) (w 0x134065862b0cfa 0x4fc3fb843308da 0x77432887810192 0x19443c087f711d6))) (q (q (w 0x147a0d3c13f03ba 0x1524281883302be 0x140447b87e30f2a 0x69c22b83570706) (w 0x1dac328878108da 0x2fc219813f03ba 0x26fc12081a2827f 0xcac29341a796f6)) (q (w 0x77616282c70c06 0x14060d4806b03e5 0x1d5c5f480f10c59 0x149e159866b04fe) (w 0x9fc1468b810ead 0x2fc3b4813f10fe 0x1c8c42285268ca3 0x26f415587568a4f)))) (q (q (q (w 0xec43588527061e 0x1741d2835906be 0x1da4328846b0202 0x135426987230866) (w 0xaae06f80bf027e 0x1614229826d0bd1 0x18ac34386f306ca 0x68c33e86850d1a)) (q (w 0x14a41228287009e 0x11c461f82c50592 0x135426984cf0866 0x2fc09f8325137e) (w 0x115c01183a48a4f 0x12fc4ef465186be 0x201e1af8c8c8cc7 0x10cc4038a0b08a5))) (q (q (w 0x4fc26784d509a6 0x26fc293846b01e6 0x4fc155886f064a 0x173c58042ab817e) (w 0x1c8c43787570cd6 0x115c20c8a1a9057 0x18ac37983650b0a 0x68c33e86850d1a)) (q (w 0x17541fa8529048a 0x20f4078860d15d2 0x11b402680bf064a 0xd9609f87f70866) (w 0x11b41b280df1055 0xaae05f84330556 0x1822415c217069d 0x6c4ef48458afa)))))) (q (q (q (q (q (w 0xf2c17086f090ff 0x1141d248eb8d26 0x23aa494c38508e2 0x135426984cf08a2) (w 0x2d324b6c2ab027e 0x267c1cd85ff1872 0x2a405684710b5e 0x155c35b8647019a)) (q (w 0xd641ae86ad0d12 0xaac17084d509a6 0x4fc4b684530056 0xc3c5db40cd8866) (w 0x89c5dc861b137a 0x108c385455785c2 0x151430a86fc92db 0xb842ab88f31822))) (q (q (w 0x18561858cd88aaf 0x10cc066855708ad 0x115a066c0df0556 0x10cc40386511862) (w 0x3cc09f8325137e 0x334293c52708d6 0x33609f84d309aa 0x1adc2c285970a25)) (q (w 0x30f42d78d070492 0xa2c36d83ad0926 0x18d422988eb0752 0xa432986570cb6) (w 0x210c07a835f0046 0xe0c0268a790556 0x31fc3fb80a908da 0x3d6066813f0866)))) (q (q (q (w 0x3d410388710e89 0x1fdc236804d0152 0x4fc2198c7f019a 0x1bf45dc86ec81eb) (w 0xb840808c1100de 0xa2e4c38788840f 0x13442180a7040d 0x3d422b835f06ba)) (q (w 0x3343fb843308da 0x3341b280df0556 0x1d544378ad6819b 0x115c06380cd017e) (w 0x3d621984530942 0x1aec1d384230ef9 0x174037870d014e 0x2d6c08087030e12))) (q (q (w 0x1db443784d3018e 0x33405f8755027e 0x2594629420781ea 0x2072155c5cf0f36) (w 0x134c1ac82070d26 0x3d409f84cf09aa 0x15cc64c885e840f 0x3d442688ee8aaf)) (q (w 0x10cc3b6820708da 0x33605f80cd0eaa 0xd9426984d50a4d 0x1bc2066c13f019a) (w 0x115c063800b0796 0x134c06684331252 0xbba07ac2df027e 0x1e42103c1ab0362))))) (q (q (q (q (w 0xea431e806507f6 0x32406583cb0c56 0x10cc49484570016 0x133c26980cd017e) (w 0x10cc229813f01ea 0xbbe063810081eb 0x1921fdc21f0545 0xf2c31e83a915f6)) (q (w 0x2f44005862b1796 0x114c06480cb1252 0x2fc21980f508ae 0x4fc26a84d3019a) (w 0xc2c31782128017 0xf3c267869281eb 0xf2e09f84d509a6 0xc7456445278016))) (q (q (w 0x1d2c33186f88b0b 0x165e03787030fd6 0x298c38a82ab17c5 0xe9c2cb8a950846) (w 0x2d6c35d805d08e2 0x31c06482ef17a2 0x4fc2fe8433103a 0xd7c16f89bd019a)) (q (w 0xd641d8835d06b2 0x134c26a800b0a4e 0xf2c5f54597827e 0x119c22582df0b2e) (w 0x25b43c845978016 0x6041d3804100ee 0x11c437e804500de 0x201c35d88f30086)))) (q (q (q (w 0xd5c26a84d30866 0x33433180c90016 0x1e4c293881d018e 0x1cac09f84cf0f12) (w 0x15f42ce45278b2e 0xc2c34e86d68b2f 0x16e42e082d9066a 0x22434e813a8caf)) (q (w 0x108c383893300ee 0x1141d3840d0ece 0x1aec02184710dbe 0x32425f8663100e) (w 0x1da41e58455018e 0x2c29387230ebe 0x10cc26784d309aa 0x2e066813f017e))) (q (q (w 0xf2e06480cb189d 0x10cc3fb87f508ad 0x2902293c00b019a 0x2bc44218309050a) (w 0x344c67683270baa 0x29e402683cf0866 0x4fc1c1835d06be 0x2c3fb843308da)) (q (w 0x5cc1534663819a 0x210c33c8309050a 0x2fc331874515e2 0x1fdc0268451019a) (w 0x4fc63f835d06be 0x149c005843308da 0x68433f86b08a4f 0x2c3fa87f68cc7))))))))) (q (q (q (q (q (q (q (q (w 0x334293843308aa 0x149e10e81728017 0x320a35bc2a7054a 0x2f2c2d786b318fa) (w 0x90430183290d0e 0xb1c162867d0d0a 0x10cc235838303ba 0xec20eec4d50502)) (q (w 0x3c431b880711ae 0x2fc0ee84710ca2 0x33400584330406 0x2fe09f84d509a6) (w 0x2fe05f83650015 0x4fc26984d5100d 0x1154064820308a6 0x3340058433017e))) (q (q (w 0x77410088d883bb 0xa0405f845308aa 0x33409f84330406 0x303c2a1400b8016) (w 0x3364b2853e817f 0x4fe011802b13c5 0x27e20eec17b1231 0x2402100c2130c52)) (q (w 0xf6c27b42038292 0x10ce0348a3886cb 0x84a328c57512e9 0xc5c4be46bb84aa) (w 0x1b6e2b482128daf 0x2f0c4cd89190425 0x7dc0fd824d061e 0x1fd647182b88de3)))) (q (q (q (w 0x1bd23fbc06b0ded 0x1472403c06f00d6 0xc4c15c481d9802 0x89c3fa484381be) (w 0x18242b9853e8feb 0x5fc44486f0909b 0x21c646183748de3 0x147c28e803d1801)) (q (w 0x236611c82129113 0xae414781770425 0x9e421948e38566 0x26c09381448867) (w 0x14b2475c2770112 0x312a296c579033a 0x164430e4901986e 0x25d612e869c92db))) (q (q (w 0x27324bec4bf09e9 0x8324c3c58b0b8e 0x165a4c7c4ab0976 0x15cc2a0499f84d2) (w 0x27e61c1889e93bf 0xe5a505c06b0dd9 0x2f9c30e4a1b8b16 0xb44f44a39828e)) (q (w 0x258e4b183529483 0xb1a0e0c24d0381 0xccc3174a518322 0x2a5616f83be8c5f) (w 0x4d2564c33505b1 0x19fc6444ad7822a 0x277e1bd89de95e3 0x18540bd827903e5))))) (q (q (q (q (w 0x10942cf461580e2 0x9e413b821295eb 0x2c06339863c95f7 0x313a58cc40d0745) (w 0x2c425a0c31f0646 0xc7c5d44b1184ea 0x1a5e25f8696968b 0x84a5a6c3050275)) (q (w 0x1064349411f823e 0x2ea634e85f696af 0x2bf6060811115f9 0x11524ecc9d90345) (w 0x5944024bab894a 0x2ece02b8396900b 0x2ede2c784091191 0x1cba5e1c4211349))) (q (q (w 0x2422397c2a91116 0x26ec48d488b93aa 0x2a4428f490984fe 0x163429f49bb8a36) (w 0x336066854293ab 0xb2c4048b3f0425 0x23f44ea42cb8526 0x1a724eac5c70426)) (q (w 0x173c6284a91836a 0x2f1608d849e967f 0x17e25efcc1b0425 0x277a5f4c5df0966) (w 0xccc53d49df8322 0x29ee25f88408667 0x1a7211ac2350265 0x197a5f5c8cf0b1a)))) (q (q (q (w 0xc645f5465f8616 0x2fce185858297d7 0xb2e5f9830b0595 0x244a600c63317f5) (w 0x178436d4c098326 0x15a41858bde8db7 0x131c2f94bdf8bf2 0x16e45e74c0f8ace)) (q (w 0xc9c3cb4c138be6 0x306640282a2982f 0x17ea60dc3cd1411 0x1b6e34e85f70db6) (w 0x2b22529ca530be5 0x21c44dd4ac9836a 0x2462438c01102ae 0x167a49cc5691272))) (q (q (w 0x126408749bb8c0a 0x23fe02f88fe821f 0x1b6a60fc26917f5 0x16345fc4c2d897e) (w 0x310e31782129863 0x313e2f68319179d 0x2e6a628c57719d1 0xa8a5cec339173a)) (q (w 0xb2c32f4c5382c2 0xa6606e82988597 0x336a32fc5cf1591 0x8b6040822d00fa) (w 0x30e061849d0891 0x732224c5bd0cbd 0xe4c2a1449d80be 0x23c12f8ca29593)))))) (q (q (q (q (q (w 0x3845e04c5b8126 0x26b614689ac9783 0x29d2430c2df10c1 0x17345674a758436) (w 0x31962e88cd4959f 0x802007c2df001d 0x2b2c47142018626 0x19ae113866a91c7)) (q (w 0x1852565c58b176d 0x95c62d461585be 0x24160ce8904976f 0xf9a60ac5bd1829) (w 0x140d343e7862e 0x81e0d78206834f 0x217232bc5b30cad 0x34570485d862e))) (q (q (w 0x170c23185191676 0x131415985bd0bf2 0x2b8618b80ed0572 0x19723a6c74d0ea1) (w 0x121c123465d897e 0x1d46068887e848f 0x195a43fc69d17bd 0x6444b5465782ba)) (q (w 0x10640308c629677 0x306e60d859e97bf 0xb6257ec11515f9 0x167262dc5b10b7a) (w 0x26ac07a4c7d8442 0x10646204c818616 0x32362e9883c9907 0x2f7e1d18bdf0749)))) (q (q (q (w 0x1622514ca291071 0x4540a1447d88fa 0x25b619d896c9943 0x30ca651c06d0205) (w 0x12fc004813b1116 0x1ffc464488b862e 0x8b62b4822c8fff 0x1832471c30f11c5)) (q (w 0x133c45e8ae913be 0x32e61eb837493bf 0xb4a65dc4ab09e9 0x183265ec5b30b82) (w 0x17042b982d9063a 0x22f41bd85430a82 0x32f2660c4cf0b9e 0x16e42fb4cbd85be))) (q (q (w 0x33160a487149987 0x31ea155c25d0555 0x1cba63dc1ff060e 0x110443c472f82ce) (w 0xaa40b78782998f 0x11c0d2493d927a 0x904343867d1997 0x22941a683070612)) (q (w 0x10a427948a584e2 0x364220886c99a3 0x17743ce881899ab 0x56c0ac82d48f3b) (w 0x33a6585876699b7 0xd32554c2651551 0x307e69c8349183e 0x1f1a676c1b50db5))))) (q (q (q (q (w 0x336c5f94cf78db6 0x64444a4cdb8b9e 0x22560b38913054e 0x340e03b80eb0275) (w 0x51a689c1650c65 0x12ec5de4d218116 0x85c2d04d358956 0x2acc5fd4d41843e)) (q (w 0xd1c1a68845039a 0xb4c16a831d0322 0x15a42fc85bd0ba6 0x2ace13885cf17e6) (w 0x166a6a3c24f0425 0x1f446c4d498832 0x4dc09d8bfb0226 0x236601080eb0c66))) (q (q (w 0x248a6a5c26d1a71 0xb626a7c5030302 0x181c18e85731012 0x133c66085a50ffa) (w 0x57446348098b9e 0xf446204cc18b72 0x246c42285110a1e 0xa762d385ab053a)) (q (w 0xa72155c2ab1931 0xa7615482a70506 0x26a287cbfb1279 0x352c1a7493d824e) (w 0x156c6a44d4b8692 0x219a6a4cc3d0762 0x219e0b7897106c2 0x18dc3c1857d1a91)))) (q (q (q (w 0xa94154828502da 0xa144228c009aa3 0xaa415383410b4e 0x352c0fe8bfa9aa7) (w 0x43c2374c1f983e 0xc1c21d82850172 0x19841fb8d510c66 0x106469240b990ce)) (q (w 0x43e23584d30d5a 0x2e42330c0691a21 0xa92433c305068a 0x3644934b918506) (w 0x34962148bbc924f 0x20ae184882b0551 0x7426a5c3090f41 0x1ff44ef41d194f2))) (q (q (w 0x13c23949df899e 0x236a6a8c0f3058e 0x2ea2579cb8315e6 0x163c2a34ba9898a) (w 0x16e42e9884c9aab 0x16f4658484d8b62 0xa8a549c5d31526 0x73a658c167128e)) (q (w 0x741a84d5784de 0xdc41b583c50032 0x356e0d788089ab3 0x2a4c2fb831919b5) (w 0x262e1bb898a9abb 0x20d43d383f51531 0xdc41a847a788e6 0x357e08886ee9533))))))) (q (q (q (q (q (q (w 0x358609b813b00ee 0x1ff26b1c1b51525 0x1e9c41a846f0492 0x177c21f890a8f4f) (w 0xc944ef4835898a 0x59c0b080069217 0xd8c03d898a800f 0x262e262813b1a06)) (q (w 0x2ea2003c281000d 0x9824efc5dd146a 0x6ac13b80890676 0x84a51ac8630b1a) (w 0x2e6a5d4c3030ada 0x9a46254d038ae6 0x2dd446d80f304e2 0x2de42314d659706))) (q (q (w 0x2bca5bcc3d707b6 0x1e9a579c68b0cfe 0x1e9e26984391a8a 0x35163138647019d) (w 0x359e6a280290545 0xa8a65fc43b197d 0x12c4744d698b5a 0x11ce1c2805f08e6)) (q (w 0x35143b2843b08dd 0x3094267847311d3 0x64c4624d6b84e2 0x28d26b7c32b1adb) (w 0x10346864d71898a 0x35ce2f984fb0ab2 0x182c3fe85d51639 0x2c7643383410832)))) (q (q (q (w 0x305e67c8c17068d 0x40c02e8b490751 0x35d6244846506ae 0x35d26bbc0350205) (w 0x9d43834d79896e 0xb7c2c34d7b84e2 0x1c0c3fc87008b0f 0x316a6bec2df0b0e)) (q (w 0x220c2fb86db066a 0x36065db81469aff 0x35fc18c869d0616 0x33da32bc5cf0cae) (w 0x195c0c881b51226 0x119c2628d7d0ebe 0x35e431187cd0e76 0x102402d4cf781c2))) (q (q (w 0x21aa6bcc3930a8e 0x1dd425b8d750016 0x21404e4cf799ee 0x40c0f880be9aeb) (w 0x16d4233835502b2 0x1bc08140bf8b7e 0x1ac0814d7d8912 0x11046be80bf1aff)) (q (w 0xb8c07084891392 0x38408240bf99ee 0x359205fc489017e 0xa043d082a30052) (w 0x118a6b2cb8301e2 0x220c2dd884d0a2a 0x359418285f70bf6 0x188c0c880e1098a))))) (q (q (q (q (w 0x1f3429288db064a 0x90434845158fa2 0x2dec4df8cbf0bb2 0x1d04402843b01e2) (w 0x20cc3d0821d0502 0x28c60798a308bb3 0x1efa2ecc2810bb2 0x26fc0cb84690c66)) (q (w 0x280c54d8d2f058a 0x1d040b285d90652 0x1e223dfc2811066 0x33dc05f87750a2a) (w 0x122425b84f4817f 0x251e4a389da8a2b 0x1cbc3b780c713b9 0x31fc3bd8c628e5f))) (q (q (w 0xa14015835b0f4e 0x276c3b782a90b5a 0x1a4455047a782ce 0xa046b387a09543) (w 0x31fe1bb8b9e98c7 0x43c0f98b1d11e9 0xa9c287815f0172 0x1ac2ac80c7133e)) (q (w 0xc742fc80430e06 0xb3c13f85bd0dde 0xc241828ba30ff2 0x161c0d782df0016) (w 0xb3c15587ad07ee 0x1ecc3db82df035e 0x112443140b98016 0x3f444a444986c6)))) (q (q (q (w 0x18c3878449018e 0x1ccc3d68167039e 0x11263d982710b9e 0x8b41858d811051) (w 0x140c55980fd0276 0x173c39984670892 0xa72116c00b0f66 0x40c06388a50682)) (q (w 0x59c46a81cf00ba 0x310214ec2710612 0x2a4c4228bbd078e 0x112600585d30bbe) (w 0x219c58e82391905 0x1ccc1a6844910fe 0x1c1402d44498016 0x17e443f8567176e))) (q (q (w 0x119c224831d18b6 0x35e4182800b0e66 0x1edc0dc85cf0a06 0x2f0407c800b0f66) (w 0x1eb41388309060e 0x12fc05c875b053a 0x14943db82bb0f66 0x28ac2a340f98016)) (q (w 0x112603380530e1e 0x1740e681911abe 0x9c42e78103026e 0x3e4559489596b2) (w 0xa743d68503112a 0xaec3998525045a 0x2e43ad83050f6e 0x2c3d987ab097e)))))) (q (q (q (q (q (w 0x40403786ee8173 0x9fc15280c70e06 0x3e616f85871746 0xa764ed83d511a9) (w 0x119c1168d810d39 0x2c28185cf0e66 0x2fc3db831d0ee2 0x10c3cb422d8016)) (q (w 0xf560638bc119f2 0x1bbc2f680350a41 0x316c22482951ae6 0x73c0da865f02be) (w 0x40c44a805d0d3a 0x1eb4281873307aa 0x3e43ad8271053a 0x12fc116800b0b9e))) (q (q (w 0xc74193829d0f5a 0x3e43ad8271068e 0x173c3d587b30172 0x2c05f87b70ee2) (w 0x3524337814a8173 0x2fec60f857d170a 0x1eb407cc4d5021e 0x267c579410f8f66)) (q (w 0x152442685f90ab2 0x6443ad81d1021e 0xc24183830511b6 0x3cc63187ab097e) (w 0x1edc19289bf1706 0x43e00587b30a4a 0x1764116cc251a89 0xc1c3d9810f04e2)))) (q (q (q (w 0x26fc5c180f318c6 0x1e1400587b7064a 0x2c05f87710172 0x43e2ac895e8173) (w 0xf5607084c51105 0x17dc549815919d9 0x8b2224c4cf098a 0x1efc46d8cbf032e)) (q (w 0xb7c6ae422d84e2 0xb2c34e44d591fa 0x173c26a87230a9e 0x3552165c3190622) (w 0x2b1449885b10b72 0x9dc0448b7914a6 0x23f4038886312aa 0xb2c3ab870b0e56))) (q (q (w 0x13141ea83110632 0x14946b2866501c2 0xb2e26784dd0c46 0x1e441408c9315e5) (w 0xc6434e84d50472 0x149426283d50622 0x1f5c3b3874b14f2 0x137431184cf0596)) (q (w 0x17660da86568597 0xc6426a87230db6 0x133c23384490622 0x1502188c4c501c2) (w 0x2de42168ac50b1e 0x81c038886312aa 0x1d5c385872b0a92 0x199407084c50622))))) (q (q (q (q (w 0x133c26e85251aca 0x356c48587908623 0xb2c18887670a92 0x2a42165c4dd0c46) (w 0xf542a7880902b2 0x11c6a243118386 0xaa40e782850056 0x59c48989db0ede)) (q (w 0x9c46b283110f16 0x276a188c5250016 0x1f5c3d384498502 0x275a188c5250622) (w 0x10c451e44d58502 0x195e409846f054a 0x231a381c5a908d9 0x150a3d3c5dd0676))) (q (q (w 0xfc5d247bf94a2 0xa3416e818d15fe 0x14420c6c0e70912 0x318244ac16906c2) (w 0x1862257c4af0982 0x3bc1bb44c18f4e 0x39c1708aff0b86 0x3be25b84891046)) (q (w 0xdde25b8b3918fd 0x31c2bb89dd17bd 0x28c43d0869916f6 0x23d61c182810332) (w 0x257e3f885a91425 0x151a4eec48909e9 0x163e2c781b70726 0x1774529848909f1)))) (q (q (q (w 0x16d42314a2b896e 0xdde2dd8376947b 0xdda528c09f0e0d 0x54625b8a5302a2) (w 0x29941ad81eb1499 0x13fc0b3874913b6 0x17cc2b38bbc83d7 0xd5c51e891e86ef)) (q (w 0x15642f8850d0f4e 0x2a9c3bd86328be3 0x16b414182850056 0x59c4ed876f0552) (w 0x1fc416087fc8ef7 0x7aa51ec96b1006 0x297c2d684390afe 0x19c38641eb8fe2))) (q (q (w 0x1e6607387989523 0x251a549c0631aad 0x17dc40c83050ab2 0x23a24a3c5dd02ce) (w 0xca460c48e9984a 0x2ace1408a31197e 0xa8c5188a771009 0x29de1408cbf1566)) (q (w 0x25ac3f881c71ad1 0x1dac397878092d7 0x29dc6644ab38fb6 0x2ce62dd85f4963b) (w 0x9c43eb877b0ef9 0x1ab45a287568ef7 0x1e7c30b83c70b96 0x9b42ee84cd0992)))))))) (q (q (q (q (q (q (w 0x1dec3b3876b19d2 0x1d341a4831d069e 0xe0c547479f860a 0x3844ef8763083e) (w 0x2f7e39187670ed6 0x1f5c3be89470fd9 0x310607084629833 0x247c3ed8cb10f01)) (q (w 0xf842b98c410b6a 0x1564119856f0b3a 0x2aca2b7cc19060a 0x15bc40c85f30b76) (w 0xc143bd8347063a 0x1564487456f8e9a 0x20643d384e3121f 0x1c8c3b3876b17be))) (q (q (w 0x1d5a2b7c79f0ade 0x106c4fe8859063e 0x8f43b3876b04da 0x15be262856e847b) (w 0x1d5416589f90ec5 0x17f43b087670e9a 0x2c743a6877c8f3f 0x197c34e491f8fae)) (q (w 0x1c9c3b6885f1567 0x2c7418887d297bf 0x15d42ac8c7117be 0x9c45ba8b891a1a) (w 0x107c18284cf123e 0xc143cf84cf123e 0xc462b7874d098a 0x342a2b7c5db0fd9)))) (q (q (q (w 0x1e7e26285fb0ab2 0x3512188c31107a9 0xa04518819916f6 0x247e0cc87a11516) (w 0x28c64ab85a50fe1 0xa046a88d130545 0x1e42545cb45197e 0x1df43ef89fd123e)) (q (w 0x1d2c005887713be 0x21de18287ed0ece 0x34e454288f10d59 0x9ac1a484eb188e) (w 0x1d9c18284cf069e 0x29dc640879091e3 0x1c6c3a683190efa 0x21dc26788f10292))) (q (q (w 0x21de182874b0ece 0x13b42508a371031 0x132430c823d0ae6 0xd2418e8b0b099a) (w 0x21dc182876b069e 0x21dc18289ff02a6 0x20643d3890e847b 0x1314391841f0ed6)) (q (w 0xb2c518876291e3 0x1d5447885fd099e 0xa0462948f18e9a 0x2ffc2ce490f9516) (w 0x1cc24efc8190ab2 0x1b6c11c847311d2 0x9c400589df0ea6 0xd1c18e890f098a))))) (q (q (q (q (w 0x13144ef473184e2 0xd1c18e87310f02 0x26ac36d473184e2 0x18643a9871f098a) (w 0x1cc42718b890ae6 0x9c41a3831d0292 0x305a398c74d060a 0x133c13884731ad6)) (q (w 0xc443988b750016 0x21dc11e88f104e2 0x176442f48e9860a 0x21ac34e84c51476) (w 0x119c47487270eda 0xc443988b750016 0xc1411e88f104e2 0x316a11ec74d10ee))) (q (q (w 0x1f7c305831d1676 0x174c41e87911ac6 0x15a42f08213099e 0x13a425085fb0bee) (w 0x8f42b784cf0e96 0x25ac1d245d98622 0x1f7c1ab8341132a 0x642c784630c16)) (q (w 0x16c42dd85d30bbe 0x330c3be86f90ace 0x1b6c49385fb0bee 0x13143a6829901c2) (w 0x119c2ec81490e36 0x15bc26787670e96 0x1daa188c311047a 0x924557456f8bb6)))) (q (q (q (w 0x8f43cf856e8bb3 0x131442b456f8622 0x133c0a988f10682 0x17862c782da82a7) (w 0xc442b7879f02a5 0x247c3c44153847a 0x15cc65788cf0f92 0x1dd41a3859d063a)) (q (w 0x20643ce85590e9a 0x1774182873b0016 0x1d7c3e687d104e2 0x304a11ec4c502a6) (w 0x14944da85590a9a 0x32c42dd8a828623 0xc443e4456f8e5e 0x1dd42b787c7017e))) (q (q (w 0x17f4182874d0632 0x1d7c3e68271047a 0x2fc3e4423d82a6 0x8f6262823c8623) (w 0x54c11e85db0fa1 0x15644da83108adf 0x1f34138856f0bfa 0x13143a685fb0ebe)) (q (w 0x2d120a9c23d02a6 0x8f61a7834904da 0x1a72188c06d1619 0x1c8c0708363199e) (w 0x17745fe8707098a 0x1d9c26e81530c46 0x131407689c08adf 0x1cbe5378a1e8bb7)))))) (q (q (q (q (q (w 0x402398c28313b5 0xd844f1479d80ce 0x6d4614479f80c2 0x13140048a249033) (w 0x21de1428d4490af 0x3542108ccbf0421 0x32fc31b82111026 0x15dc1c486808423)) (q (w 0xc5c2628a448d03 0x59c6a1876e9027 0x176c182877d0ef6 0x1dee2ee80e110ae) (w 0x6942d785070391 0x1a1c342821105da 0xe0c2c486e90de6 0x11b4237804d0f3e))) (q (q (w 0x34341a3855d0492 0x1dec13888671712 0x287c21c849308da 0x13ac2ee85fd0016) (w 0x1df20d2c4e70942 0x3434108c7590bb6 0x139c0d283d3079e 0x11b42d689da834b)) (q (w 0x215c3bd877d060a 0x177426280e11402 0x54c31181a5083e 0x8420d2c56f09ba) (w 0x84620d83cd0792 0xbb63bd80e1151d 0x1e7c236843b0c6d 0xbb45c483f508e6)))) (q (q (q (w 0x139c25084a90d8a 0x103c1d783ab0016 0x13740a98623034a 0x2d743be41a58ade) (w 0xd8414280ce85db 0x1df43b78d1513b6 0x38442b85db060a 0x2fec39842858bba)) (q (w 0x34344898c3703b6 0xe0c457846288e7 0x92430e85890b6a 0x17744338347063a) (w 0x11cc43584c50ae6 0x1ba414282711712 0x1ab432584ed0dba 0x322450f86890d1a))) (q (q (w 0x132426684cf0016 0x13740a981a50c46 0xd6c3b744738ade 0x28043be8857060a) (w 0x124e2ee84c501c2 0x11cc249855b1a19 0x13740a9856f0c46 0x244c1208bfa88e7)) (q (w 0x124c43588568927 0x9c44ff834d060a 0x1ab432586dd050a 0x13340058c890d12) (w 0x15bc31185dd0992 0x11cc27184dd02a6 0x188c2398211034a 0x6962b784dd02a6))))) (q (q (w 0x215a108c43b08e1 0x20643e9428581c2 0x243c1bd83830f16 0x23d43e94471951e) (w 0x2e6c33485b50f16 0xd1c23884c90c3a 0x218c18285730676 0x384142841f1476)) (w 0x13142ed854f0eee 0x1c542b782710e7e 0x188c2ee87d717fa 0x6960d284dd02a6))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1764713253186938012756388855562244),(4,1067478470777864340),(5,712789),(7,1148518521837527202),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(24,846777897163235461),(58,14647097629632178044934),(80,936845491127328910),(92,9372085527155850346583),(93,10000425102),(95,76776124638478873618284631),(96,100067639189659),(97,117661972979867),(102,76775866388575340004229286),(109,7969952822025031950483),(119,76472970819349934694113449),(122,100616992293026),(124,2576145824641559787804764460720151),(134,216060074876946),(135,1031448570488528965),(140,137453719216275),(143,986383987449807003),(151,62128782958640),(159,62128916701189),(166,16913375373),(167,99515802632276),(168,77380587534781988810170577),(169,9445872499604613038167),(170,9194569796),(181,13221568582),(184,10773132750418941878276),(185,10773348923201055662084),(186,722989929860829607499663720452),(197,810742502202318980),(198,76472970819349933284827304),(199,123709488029843),(202,31131979875570177766735876),(208,10846928735012546469894),(209,10847144907794660253702),(210,9335079439121337032791),(211,10847144930335655264275),(221,819750800968704134),(222,572019281593335895),(223,1035923583082487942),(224,1035927981732978822),(232,2576145824943717307089698303565830),(235,98410451886118),(237,34156176249234388490338350),(238,9335097462319832473769),(241,508963388110798895),(242,319784162389303300),(243,279256165937225769),(245,314470623701919993870686789673),(256,1148517422460141730),(257,6510313489),(259,76473081477272187075461174),(262,981897982156111924),(264,47833453608979),(265,102266259734690),(275,101167217795220),(278,2576145822525607512531946678165545),(280,120957151953044),(282,1067456477390913684),(286,1819516375891632160),(289,30239925592079),(291,1040455223410622626),(296,1450159),(301,10256777048639016419346),(318,572013783363805225),(325,67706081564503874487107636),(332,120958896709765),(334,609123930056802017665133969449),(335,47834259185671),(341,9371986446865275478185),(342,1148557009711014078),(357,42208120887793480972963190544288620584),(359,104465954168998),(360,126457663250575),(363,1107989974287311029),(365,981897982156013608),(374,140195249176628),(375,12349145109),(383,17114259637),(384,1108009767241474203),(385,1126004373065261234),(389,105015642783906),(391,1139514621721690274),(392,756685011478978600),(393,103915996954786),(397,1135011022027194523),(407,76775239046128054444212326),(408,77078097870476401913946246),(409,140200551743650),(421,117110337773713),(424,887298196832829572),(425,896305396087570564),(426,950348591616016516),(433,76473782489603824013181073),(434,1153051811836035277),(441,125358554316997),(442,116561924366468),(443,5192923331761019356561456697557076),(444,125358554259588),(459,117661570228358),(460,126457663250566),(472,224306412503116),(474,923326993851793540),(476,9445768893167844507744),(477,932334193106534532),(479,140754602623159),(480,986377388634980484),(481,572019281995743291),(482,119860593524899),(485,25691813727839492241530886),(490,1153060608130326716),(495,8412688192243149996164),(498,130307229155533),(499,9335043394382272471188),(500,626464158473250091408106291333),(504,56631426162767),(507,69826572378191),(509,490925348289396781),(510,55531914567716),(521,3726656680788855595061),(531,727939572995847766944275300358),(537,95119098388615),(548,454896551404675113),(560,972894631594852499),(572,14497276102),(574,38085258954455229361668140),(575,123155302629472),(586,441403896880578610),(590,26391030841351),(599,9335061429123894853728),(602,8302007727800557535380),(608,9445881522748464529570),(618,463901001746030614),(640,6789194548878142374023),(645,34155881006742070077235208),(647,14905424104259827433478),(650,140754468741333),(659,10773348932546904498180),(662,508963389318815791),(672,1071984270166769830),(674,125906229469331),(680,25692736060536827769069572),(681,191321466445903),(682,1040457421158785193),(683,69217755492009348130791476),(689,123314603001751481291939888),(693,8449626711987856973988),(696,138554371571901),(705,1040435979876753580),(706,6789226038336976109631),(707,127005875314835),(711,9076838540037728886919),(713,131407076245678),(714,139654017433774),(715,572019282331172911),(748,4649079440771954163756),(749,1148557008502956213),(752,4990044759108813277451255473561640),(756,508959540827103280),(760,348491518001445591599230841541262461149282),(775,4685968447312394502206),(778,8449433037410657386641),(780,140754603065534),(781,138553766617157),(787,213856219611140),(788,1148555905367113890),(789,216055242866692),(790,218254266122244),(791,2089147),(792,213858904293420),(793,222652312633348),(794,3318039),(795,224851335888900),(796,945855437886095507),(797,140204712583337),(799,3252489),(800,3318025),(801,3350793),(802,1008923978503749768),(804,55616823449457563089223712),(806,3318037),(807,14315123785353289572356),(808,572024780225306694),(810,3252503),(811,544758907138562872529073381398),(812,1153060608666992819),(813,3350807),(814,139103321890985),(815,127005875388591),(816,891805646093164679),(817,222852783928999253625931096070),(818,62128917299217),(820,140204511649967),(821,1107986675685302420),(822,3318049),(823,3350817),(825,3219749),(826,3252517),(828,3350821),(829,140204712927394),(831,3252519),(832,508963389520404559),(834,3350823),(835,216057927548972),(836,213861052039244),(837,217707194990636),(838,216060075294796),(839,222105241501740),(840,224854020571180),(841,432396697558696012),(842,274751466596843564),(843,1148557008301310114),(844,495452588557656105),(845,3350847),(846,139100905914530),(847,3252549),(848,3318085),(850,3252551),(851,3285319),(852,3318087),(854,222657145061452),(855,218259904036963),(856,217709342736460),(857,224307217989731),(858,216060880781411),(859,88255274419400942389723140),(860,391858252256043027),(861,860289794953240738),(863,891808944829300871),(864,62126098341920),(865,3318109),(870,3318111),(871,1026939476591943827),(873,3726679202636424126496),(874,1837537925454839866),(875,139100570427556),(876,3219821),(877,9445872502353861918882),(879,756685010740740136),(880,9298203974172413624516),(881,1794190),(886,1026900988382969956),(887,954843394345042004),(888,76473118411300978417803400),(890,138548264091780),(891,1143994578694602878),(892,80273342496880),(893,963850593599782998),(894,819735405523927094),(895,1035908187637710950),(896,1008886589873487968),(897,54432134520902),(898,13691838654),(902,810728206269186100),(908,981897982156128310),(912,66498890031610684440100996),(914,9445881522747927617742),(916,9261305965378909757502),(918,54429382639636),(919,3726661187138335916068),(922,118211594469559),(924,9408974522152426143934),(926,55531042119757),(928,454893802491289620),(930,1837521980522930254),(931,25994192765705135744663556),(932,463926291520200745),(934,140754468642997),(936,1802387),(940,486444289657053225),(946,243207025671061508),(951,454900949786730537),(961,18135842856281024290144260),(967,76473265944723366846775390),(971,18135842856281025699545094),(972,1026937825311236264),(973,1040457421293019305),(974,101165003055239),(975,508962289739964421),(976,32989040254996),(977,9408668240540568223906),(978,1035926876180766772),(979,9445881522747256332450),(984,1008875592206434356),(991,609136625549358428167443202070),(997,9076766467049387384998),(1002,53330475032593),(1006,69827176546359),(1010,6457121613859492298888),(1011,34155696606864125767221296),(1012,722988116472113698553806782468),(1016,56631157776466),(1017,56630687752199),(1018,77380661434325731995058324),(1019,9371707178055021658238),(1020,12349415557),(1021,95118830026900),(1022,69825297276990),(1023,139650191990926),(1024,1148536666665402566),(1025,56631157776406),(1026,314454301432251563378183651334),(1027,138549807693961),(1028,70126220757660545743331415),(1029,572024230469492798),(1030,140754603065555),(1031,67624126308374),(1032,69825297047574),(1033,9335079439122210029716),(1034,1130524467246309524),(1035,34088551882774),(1037,1144019320726470803),(1038,70126147164364328347664516),(1039,140202229817554),(1040,103366240919692),(1041,1013430876733325493),(1042,192970331111500),(1043,977373484559269928),(1044,9335043388884110295188),(1045,29140078297108),(1046,140200082071718),(1047,55531511914532),(1048,140200082071730),(1049,30240126828564),(1050,16980336853),(1051,120960709206197),(1052,1153061709319864508),(1053,118209782120595),(1054,69827176415287),(1055,1040449722765156487),(1056,1148557008301686972),(1057,828761848916770978),(1058,572024230469156911),(1059,12349513864),(1060,30240126607365),(1061,1139548159443697773),(1062,9261310487120478986302),(1063,95669055668379),(1064,1143996227424780340),(1065,81921133150260),(1066,572019281995628561),(1067,9335178526562497036436),(1068,3320765255823988736044),(1069,77380586962747861326274601),(1070,139100570427539),(1071,1035926878865449012),(1072,104465886945415),(1073,9335043388883439091857),(1074,9408979015306290364578),(1075,76473782453516195873660961),(1076,140754468692149),(1077,9999908916),(1078,1139529467276443796),(1079,101708449873960),(1080,626467786025566783426163703971),(1081,105015844151461),(1082,69822679744544),(1083,3099291723202411151364),(1084,115460667506835),(1085,50583239294981),(1086,14295687315),(1087,76473782494107423305220258),(1088,16980041909),(1089,9445872501804106219668),(1090,1148522920622260386),(1091,56631627382820),(1092,8560320698774942154901),(1093,9335079445719279796372),(1094,9445881518895878471842),(1095,116010826260646),(1096,1139534415481462938),(1097,140200081907766),(1098,55531914207237),(1099,46733808001044),(1100,1153060607929024720),(1101,572019281996005438),(1102,1153060609606820021),(1103,572019281996062790),(1104,968375087236792486),(1105,118209849516195),(1106,18777414496321719564900671210131718153),(1107,69822679760934),(1108,45633759518740),(1109,201766424133708),(1110,33854018585810625662386222),(1111,13221101638),(1112,1153061709319946478),(1113,3136320334185749331972),(1114,255032272667680624427061526532),(1115,1026940575633998021),(1116,32989040255012),(1117,636377652609971868687901425812),(1118,572010484829143110),(1119,53332488618001),(1120,16980336855),(1121,9335097462319832735908),(1122,34088551882790),(1123,77380587633858430155210914),(1124,139650191966350),(1125,486444290798026772),(1126,486444291267928132),(1128,9224412492627606724791),(1129,9076816018191838306487),(1130,454892702644117542),(1131,51132458647620),(1132,4462657532085593931245244517597190),(1133,69822679785510),(1134,9335160511064878760114),(1135,98417364082708),(1136,454917442998018089),(1137,76471347307691621823561876),(1138,833265998501306502),(1139,9335115471767049961634),(1141,7010614024557812654216),(1142,55531511914578),(1143,1026919676791791668),(1145,1026920776303419446),(1147,1144039658134085701),(1148,81919790981188),(1149,846777897297813668),(1150,1040433780048076967),(1151,508960088904769543),(1152,279805279438555332391464910852),(1153,62128917102660),(1154,56628540219439),(1155,55531042111558),(1156,74355727132368819156926515),(1157,8560329651540653170743),(1158,140202498285778),(1160,8560320698774472466596),(1161,508962286787174438),(1162,382843355278901268),(1163,138545847730217),(1164,9335097462319832473764),(1165,69825297104947),(1166,436895898602676292),(1168,45633423851542),(1169,8560320698775009263749),(1170,138553096519884),(1171,120960574783635),(1172,47834259292167),(1173,1031445275444158597),(1174,9224480046622218576019),(1175,140204243271867),(1176,8265069183311872639112),(1177,114358941237381),(1178,120960977436820),(1179,12751888526),(1180,77380587552798587014054061),(1181,118761685950647),(1182,6973661978618510819464),(1183,4649007398023202455628),(1184,113260906021007),(1185,32988100558865),(1186,1013430876934627527),(1187,77380661434345517834739753),(1188,62126567981073),(1189,60480052420678),(1190,495452589698629654),(1191,9445872477612233072813),(1192,62127104729096),(1193,140201625510042),(1194,936844941103079560),(1195,572024230469492830),(1196,990895283725566097),(1197,631419243840446821342454792354),(1198,1108005919353659590),(1199,60480052510807),(1200,60480052568102),(1201,609126650177158998776142250116),(1202,139654017376430),(1203,990895283725705364),(1204,38387490413869084560539692),(1206,1148555360443424943),(1207,118757189099655),(1208,454892702778163205),(1209,972878686729945221),(1210,1139542110183596194),(1211,9076870067985173766183),(1212,9076838540034976899143),(1213,14497022085),(1214,140754468741336),(1215,62126970511368),(1216,62126970707985),(1217,3431499767861364768844),(1218,56631627538470),(1219,1148557008704381135),(1220,9076766473640617984038),(1221,9335079439122679627921),(1222,135255031472341),(1223,9335065932723052249140),(1224,572013783833829438),(1225,1035944471051493460),(1226,117655261208647),(1227,56630687973398),(1228,9076843046387410083975),(1229,1022420481855627428),(1230,9408884439714182512806),(1231,69826572550191),(1232,8781690634858913120422),(1233,8449626707038779580580),(1234,43985028849681),(1235,62129655119889),(1236,1040432681274720391),(1237,12752117905),(1238,125906363785349),(1239,135252212621487),(1240,34088887328785),(1241,6789226047683496304734),(1242,572019282331623472),(1243,1148555360443285615),(1244,1148555360442638399),(1245,4685981953712290521136),(1246,12349530287),(1247,47832917008403),(1248,9408979013656687059092),(1249,2324537477657939705879),(1250,138548129177641),(1251,30829748465705265861550086),(1252,9335065929974743187604),(1253,7969952822021810364549),(1254,1148557009711120609),(1255,1130533264211607716),(1256,34088417624109),(1257,1013429776952729733),(1258,631419546256495266526410383522),(1259,463901001544704022),(1260,252558206272996199300352745478),(1261,454896551270432809),(1262,140752589652181),(1264,860283745827127432),(1265,62128917086216),(1266,508960089911697440),(1267,56826302738913760392159300),(1268,382843355748802580),(1269,1153061709319946430),(1270,9335178522163913654445),(1271,69825498669118),(1272,1837530776884428881),(1273,1148555360443424958),(1274,508967237811044429),(1275,572019281995890729),(1276,572019281996062807),(1277,1035947774888738918),(1278,140754603188407),(1279,62126433837088),(1280,1148557008503013557),(1281,33539064520742),(1282,968371786755506323),(1283,14429888659),(1284,4021840617514677665836),(1285,8412476486222124974180),(1286,53332421550148),(1287,572010485097603104),(1288,1153061709319692478),(1289,60480052543575),(1290,130307430523052),(1291,45633893752854),(1292,76473782309401008938549280),(1293,9408915964910768808070),(1294,12751872135),(1295,418884249006489676),(1296,427893097528672332),(1297,71637267414776882990039188),(1298,1139548160517644476),(1299,463924642386993193),(1300,9445881522749269713084),(1301,9445881522747793481941),(1302,69822679752751),(1303,67627347927078),(1305,91816603738182),(1306,631425893117021212385293271185),(1307,130299712094288),(1308,1148555360443613374),(1309,62129789739056),(1310,572013783833829431),(1311,8412706206641659805877),(1312,3136216737647807332357),(1313,1148555359906619582),(1315,69827176046639),(1316,1148557008704381090),(1317,972895731106496695),(1318,4132561614353581309996),(1319,4132561614353581310001),(1320,515036255277526834930159779856),(1321,9445872513899271258321),(1322,1153061709319946423),(1323,463909248687333417),(1324,140202162667718),(1325,247725470584791078),(1326,454910295165706260),(1327,60480052568151),(1328,3542180232853445001236),(1329,56631425687559),(1330,59380540940324),(1331,30528771529027799841030148),(1332,56631426277455),(1333,105007051849766),(1334,59380540940356),(1335,55531578957860),(1336,968378385771675814),(1337,77380587498732848476881044),(1338,4132561606655657517102),(1340,8523595835),(1341,140204712927420),(1342,56631627014151),(1343,12684083232),(1344,12819341344),(1347,53331616120840),(1348,108312969494662),(1350,1026940575633997924),(1351,66498779058364432614293574),(1352,6641485471804822683700),(1353,2751758353),(1354,140754602614953),(1355,14497275975),(1356,8449568160792372723846),(1357,69826370846779),(1358,66800715437450194964250757),(1359,1148522370866495654),(1360,33854018585804027250196524),(1361,179776191578188),(1362,30830929201458765682499590),(1363,222105241526313),(1364,69822142816288),(1365,121510397911126),(1366,981902380337037398),(1368,50583642480708),(1369,9335092936727086907554),(1370,105011884048467),(1371,10846928735012546469897),(1372,9445881440273816805417),(1373,441397847418920998),(1374,1824027674583752780),(1375,1783495277937418316),(1376,12913288357382778961998),(1377,14942299595603071041604),(1378,123159329734855),(1379,53332622442513),(1380,74357498236005668105797767),(1381,131407143362742),(1382,135254360342599),(1383,1044962121572991142),(1384,110621361574200783258705973),(1385,508950742452011053),(1386,815244450481340432),(1387,120960977109132),(1388,1040450275608117380),(1389,990904630581035153),(1390,792713258406576263),(1391,53331616104480),(1392,139102516609205),(1393,463924644199129120),(1394,56628540227631),(1395,463901001544548359),(1396,572008833883758630),(1397,14462814868921438027822),(1398,88255311515560969450618884),(1399,131407277514886),(1400,1328615222764298316),(1401,2576118585728053008075234843394088),(1402,508967237542346769),(1403,110621361583211282659147854),(1404,7584186385),(1405,837766848812695697),(1406,619044376919488645341228990619),(1407,9335065929974743072916),(1408,2400521),(1409,55531042029576),(1410,135255031472338),(1411,74356907728502485467431047),(1412,130298906689604),(1413,62128917299232),(1415,1013428677709955220),(1416,62129655521297),(1417,118759605018759),(1418,62129319985231),(1419,108308808261712),(1420,14026326084),(1421,9335178527112722612397),(1423,140204242853999),(1424,6936804533558808641621),(1425,62128917299292),(1426,12348203017),(1427,92368977051688),(1428,1062977070912282788),(1429,12349218949),(1430,4649011904371877331020),(1431,62128916897829),(1432,572019281391935567),(1433,55531511914516),(1434,52232909922324),(1435,1297089473267761168),(1436,1153060608667181244),(1438,549493036112338997),(1439,8781695141205239062694),(1440,2324537475457372700676),(1441,13893091503),(1442,222105577119788),(1443,17114521813),(1444,123709823844433),(1445,9076870068535266394247),(1446,120956212314173),(1447,1040450275608510662),(1448,70126147096801536703266948),(1449,62129185644621),(1450,141304358772848),(1451,4169396557355917385806),(1452,120960776110213),(1453,101166412365969),(1455,118761685901447),(1456,81917643235378),(1457,1108003719927685255),(1458,139102718173394),(1459,16980304085),(1460,1153060607593439420),(1461,936844939492442248),(1462,16846094551),(1463,990910679572709523),(1464,140202431144134),(1465,1040457421158686884),(1466,69823015346224),(1467,1153061706366836926),(1468,77380587498746594251612308),(1469,47832447107091),(1470,990904630581084305),(1471,123709555343565),(1472,69822679760918),(1473,69822679785494),(1474,7584202769),(1475,135254628827351),(1476,62129789599785),(1477,62128917037073),(1478,1107986675685179539),(1479,130299711848496),(1480,32989308690452),(1481,140200014921894),(1482,140201894011046),(1483,1153061709118554327),(1484,140752589652049),(1485,140204511707319),(1486,140204511641783),(1487,9335065929974743187652),(1488,1148557009039925461),(1489,1040432681274720425),(1490,959367887847833764),(1491,118759403888788),(1492,5132068671379934140420398895186082),(1493,436895898602676244),(1494,13503584176538181550119),(1495,67623992123440),(1496,140754602524834),(1497,117661570228367),(1498,13356220551),(1499,9076838540038198648975),(1500,1031424932129874068),(1501,74357498236005667501957255),(1502,981901280825409620),(1503,234198726703366148),(1504,10000318548),(1505,53330877685777),(1506,1126020867820241083),(1507,9408911461862038323398),(1508,14647106637931078631428),(1509,1837528577726980174),(1510,38386715538020300621275180),(1511,71335183677961894102401192),(1512,1842018980395655174),(1513,9408979025753060155582),(1514,1148557008301613246),(1515,118761685328007),(1516,9445872513899338105005),(1517,1008923978503749780),(1518,247606748421128088847904817158),(1520,15101255878),(1521,1035920832222511120),(1522,1837537925454880826),(1523,16040902799),(1524,139104060399804),(1525,77380661434351571055337634),(1526,56631426146372),(1527,1783460090746355756),(1528,121502545199184),(1529,1040432681274671266),(1530,9335097462319832539309),(1531,950360688592978068),(1532,8781695141208258961583),(1533,222105442885678),(1534,1139548152262303761),(1535,140754602672239),(1536,2250741493062791380996),(1537,138005219827910),(1538,9408947493956518199486),(1539,117110136275091),(1540,4169419054460850004009),(1541,114360954724497),(1542,38085295888482371839295534),(1543,1153060609606852813),(1544,101166412365959),(1546,1130504673821712478),(1547,38385608620770492724445190),(1549,279807698360375961944183930924),(1550,13355786320),(1551,1819524076029780000),(1552,224854221955118),(1553,1139532215988297893),(1554,26391030702085),(1555,118759605313683),(1556,9408884439712303276198),(1557,9664471121),(1558,9445872502354197463202),(1559,13429734144349726933060),(1560,9408884439714383716527),(1561,1139548160517742780),(1562,140752589553869),(1563,62127776063527),(1564,34156213138218936416452684),(1565,279804977871408416812245041188),(1566,69826371084375),(1567,572017629976780822),(1569,140199410892962),(1570,140204712927415),(1571,53332622811168),(1572,126452360929359),(1573,30829305680793252013326340),(1574,138550881624118),(1575,636377653311096785366848798888),(1576,34156250045217882449068076),(1578,8412679160296561352741),(1579,6789194545579406164113),(1580,138548129570897),(1581,138001461469350),(1582,17531416839961858464342022),(1583,572017632325853246),(1584,1008926177124515936),(1585,3099323250600973582342),(1586,972895729361543334),(1587,53332153065540),(1588,463926292795285545),(1589,118761685926071),(1590,118761685704851),(1591,454892702778335252),(1592,1153060608667254963),(1593,130306893258900),(1594,118761685418119),(1595,1035946675981107334),(1596,7969961827022981349508),(1597,30225322444884697820577798),(1598,508967235126427693),(1600,100616857993361),(1602,8560329705974398263431),(1603,234199826416320516),(1604,1783478785128718412),(1605,1157565308946219104),(1606,137997232881719),(1607,25692551701197325070286852),(1608,1153060608667295932),(1609,55528894382125),(1610,55531042127892),(1611,9076870067985174806567),(1612,1071983720276615337),(1613,414377900465774601),(1614,13356277840),(1615,454892702644117512),(1616,1794238),(1617,118757189099653),(1618,463904850171043881),(1619,463901001410486280),(1620,2287666511357753499685),(1621,138550881722422),(1622,454910295165779973),(1625,31131795439656287464644612),(1626,572019281996005414),(1627,108862792409223),(1628,116562259910788),(1629,1153060607929049304),(1630,124807321936041),(1631,51682885427219),(1632,9445872501254350430382),(1633,1153060608063275196),(1634,1026899886589354017),(1635,117109934948499),(1637,10847144912193109417993),(1638,3394583758416468148230),(1639,17114194065),(1640,1013430876934627473),(1641,16510542037),(1642,139102718173331),(1643,34088820334630),(1644,104465886945446),(1645,127005942538412),(1646,572013782222954537),(1647,572019281995948094),(1648,179771359150084),(1649,1204366),(1650,463926292661051433),(1651,9335178530961348583573),(1653,62129655373895),(1655,123709353820308),(1656,3763586205431351590988),(1657,123709353820341),(1658,1013430876867567824),(1660,29140078370836),(1661,454917444138770437),(1662,53331481591816),(1663,454917444944371744),(1664,8523726907),(1665,140204511256687),(1666,549493036112338963),(1667,15053115172981817532478),(1668,143617668984422448746939432964),(1669,62129655521321),(1670,62129655382057),(1671,62126568210473),(1672,891803995416363143),(1675,572019281391763503),(1676,69825297080375),(1677,62126568210477),(1678,508967236401504301),(1679,62129789599789),(1680,13893091473),(1681,508967237274173517),(1682,68010121088617062100770900),(1683,432396697558696005),(1684,436895898468458528),(1685,34155475169369098174210092),(1686,995392284404072584),(1688,30829748429675369062522886),(1689,6375989316),(1690,9335065932723455115348),(1691,123709488275639),(1692,222109872152620),(1693,113262449713296),(1694,572019281995808830),(1695,1639370194458222636),(1696,62127776047141),(1698,378313914779222020),(1699,860289795288826018),(1701,30240126902292),(1702,382836208453361669),(1703,8560329707623531487365),(1704,423386197420032007),(1705,314470924088407722641644896260),(1708,1031444175731146949),(1712,66498742345049960996716628),(1714,38387564196340129430167605),(1718,279253417023889449),(1719,571987392802971689),(1720,631425893116989687187901677713),(1722,936828446482432135),(1723,118760477458565),(1724,74357461319989074437668999),(1725,92368641335345),(1727,118758598410375)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1532142c0e108c9 0x57c29085230a06 0x16840e783570ab2 0x9ce1398063134a) (w 0x15a42cd8b1f0425 0x177433485c70ab2 0x24cc0db86f888e3 0x82c5db811112b6)) (q (w 0x171c4318231040a 0x1fc41bd87df0a06 0x260c38d843908da 0x311c2068421081e) (w 0x2c23384e909d6 0x11ce07084c50e96 0x1c6c249cccf10c5 0x15be3a584210a0f))) (q (q (w 0xe0c43186690fbd 0xf3c03183a30e36 0x15bc2768a1f19fa 0x38423984cd0992) (w 0x17743b3874b098a 0x54c31181a50016 0x192e585847389ba 0x218c398c6690ec5)) (q (w 0x1c8c383838301c2 0xf4c1e78d0d0746 0x13b450f84a10bba 0x1334264800b083e) (w 0x188c2ee8bfd0c96 0x11ce26e815308e6 0x1cc2325c6691051 0x177420f8a8f0706)))) (q (q (q (w 0x38443186230ece 0x54c3918707098a 0x1cc6239814909ba 0x9c21d805f0c4d) (w 0x319c35e846d074e 0x189e50f84a906fa 0x15be07084c50add 0x24c4088806d0df1)) (q (w 0x25b40db824d0462 0x1f7c28185c712b6 0x15bc547837b132a 0x218c102820b0112) (w 0x1c6c2ee84c501c2 0x54c23386230e96 0x11cc0a481a509ba 0x87c4e1832c836f))) (q (q (w 0x1b6434d8d3f03fe 0x1fc42c486e90de6 0xebc21c824908de 0xf4c4338627068e) (w 0x28ec2738d0d0942 0x1774138800b083e 0x13740a986230bfa 0x14142398731036e)) (q (w 0x124c38341b7834a 0x7fe07084c50e46 0x2f3a196c74b0a0d 0x171c18c83170a9a) (w 0xc7430e8a250b66 0x219c1a385730ab2 0xcb41388b891a1a 0x177426280e103fe))))) (q (q (q (q (w 0x5240db84e30c46 0x13740a981a508e6 0x6de16e866a834b 0x218a0ffc2e111c5) (w 0x2bca196c0e11816 0xc94184860d048a 0xebe53c8c6311b6 0x1d2c3be885303fd)) (q (w 0x11be070886283ff 0x10843a5832d0e35 0x13ac20681a51616 0xd2a196c4e90942) (w 0x11ce3c8871b05be 0x8c2249cb0b0842 0x22413b809b024e 0x1c6c03888631316))) (q (q (w 0x1d2c0a484c501c2 0x4fe09f8d448a0f 0x219c2ee862307a9 0x128426e87a1060a) (w 0x323452943d589ce 0x28d44aa86230f02 0x1c243d2807110c6 0xb841f346278e4e)) (q (w 0x4fc1ea86270d37 0x13740058a8f070a 0x107c27384a1197e 0xcb40a481a50a0e) (w 0xb2c3ca43d581c2 0x1e344c58a35060a 0x70c16f872b0e16 0x1fe400f42cb834a)))) (q (q (q (w 0x2d6c38587170b0e 0x21ba2c3c1491822 0x2a3c1c185870596 0x139c25081a50386) (w 0x141c0708149083e 0xb2e19681a507aa 0x354465f8a3d075d 0xe0c3ef43d58502)) (q (w 0x3842b78a35151e 0x1d2c3f6871b098a 0x156431185fa8b0f 0xd1443385a10bba) (w 0x139c3d084a1060a 0x35442c3841f027e 0x1374005828107aa 0x5240d28cbf0386))) (q (q (w 0x131434d413f865a 0x152437843d58efa 0x1e022c3c07105c2 0x1e9451a85491216) (w 0x2a3c34d87270e12 0xf5420f84e70942 0xcb40a4813f10d6 0x4fe16581a50016)) (q (w 0x13aa196cb5b0e2d 0xcbc3ca44938926 0x150412e89aa865f 0x1c2c2a4820710c6) (w 0x81e070872b0f1a 0x81c16f879b0659 0x384547837b0706 0x11cc20f84e70942)))))) (q (q (q (q (q (w 0x69409f84930292 0x315c00f413f8596 0x4400b815702b2 0x214c5dc42078036) (w 0x2f22165c7910efa 0xc7c698432d81e2 0x11ce40b82c70646 0x13fc1d1892908d6)) (q (w 0x287c67f835b0b52 0xa0426484cd1926 0xe0c3e9449389da 0x3841e78d710746) (w 0x1f5c5fe8a1f0e2a 0x70c00584930e7e 0x4fc26484cd034a 0x15ba313c4ed0bba))) (q (q (w 0x189e313856f883e 0x1fb43ed841f0925 0x6940e1800b0c4e 0x2baa249c13f099e) (w 0x297c4c2868d048a 0x1af61708ae08c4f 0x1af43be46d98f02 0xb143208b448de7)) (q (w 0xa7c235826d00ca 0x942d583a30b42 0x33fc1ad83d316a6 0x2c3978a1f19fa) (w 0x107c27684c9099a 0x124c0e186f317fa 0x19062ee81a5027e 0x1904379c6bd0eed)))) (q (q (q (w 0x124c36c8493034a 0x124e09f84cf034a 0xe9c1d1802706d1 0xe0c5d682c68c83) (w 0x1ba461c864108d6 0x133c644868d0d3e 0x1cbe20f84c9099a 0x64428185491339)) (q (w 0x11ac1c182c70fbe 0x287c1e783a306f6 0x13b414084c9099a 0x1ba418f86868e63) (w 0x11ac1c18589102e 0x16841d1826904da 0x1cbc1e983cf0b36 0x1dee14084cd099e))) (q (q (w 0x15bc28284ed0e62 0x69409f84930016 0x107c3bd84ec8adf 0x133c005856f0fda) (w 0x15be2498505027e 0x1fd43ef8b171175 0x7fc0bf82e10cd2 0x1774005877d10a6)) (q (w 0x1c2451a87a48e63 0xf3c1d1869b0e4e 0x1284005886b143e 0x15bc3988bfd09da) (w 0x4fc26684c90926 0x2552398c5dd034a 0x1df40ff871b15aa 0x7fe206841f0842))))) (q (q (q (q (w 0x1e040bf82e10dad 0x14142b781ff0e62 0x133c0d2800b0926 0x2bc455b41ff827e) (w 0x13fc2bc83a719fe 0x107c1c18a5f130a 0x6bc52f87de8843 0xce45cd8cd90ae6)) (q (w 0x1e32249c7910fae 0x1c2a2b7c421173a 0x340c237c72b08de 0x12842ee855b0b36) (w 0x19a450f841f09da 0x6940e1800b0ade 0x7fc09f84c9099a 0x107c27685dd17fa))) (q (q (w 0x33640d78b9c8adf 0x124c2b7878b0672 0x124e2ee81ff034a 0x336410285bd118d) (w 0x12840d78bf31746 0x107c21084ed0fc6 0x1d4c16f87ed0c46 0x137424987950fb6)) (q (w 0x4fc26781a50386 0x1a7c644442183fe 0xe8c1e784938c82 0x14844968a988adf) (w 0x5ec2b48861197a 0x1e4400783390b96 0x11ba320c5dd0e96 0x18ec2ee878d0cd2)))) (q (q (q (w 0x13b4250856f0706 0x1774282800b17fa 0x108409f8641083e 0x13b2320c1a503fe) (w 0xe0c197456f8ade 0x107c3f6432f86f6 0xcbc282800b0ade 0x7fc2108641099e)) (q (w 0x8420ffc13f034a 0xd6c644862d065a 0xe0c3f983a306c2 0x15cc4fa868c8423) (w 0xc740d1861d0cfa 0xe1416382c50482 0xcec475432f88d6 0x1314070885710c6))) (q (q (w 0x17743a18be30e2e 0xcb45a288168843 0xd841ad8c890d5a 0x10842e3832f0746) (w 0x52464985070422 0x132426681a50386 0x177409f81ff09c6 0x24f44a945078502)) (q (w 0x218c546808904ee 0x38441a885700e2 0xf1c0a48715098a 0x141c39f87d70e5e) (w 0x4fc0d2800b0502 0x1442283c5dd03fe 0x16ac1b083a9004a 0x69c1c2832f0c5a))))))) (q (q (q (q (q (q (w 0x11c49041a78cfe 0xd84032832d053e 0x18fc0d383a3074e 0x32242ad8af6834f) (w 0x10842e381a70dd6 0x133c0e183d50422 0x177427184c9099a 0x21ac0a481a5027e)) (q (w 0x1bcc283800b03fe 0x1ae20d3c1a50a0e 0x1fcc6a2829f8876 0xa7c315432f8706) (w 0x1efa14fc0650c7a 0x1ada1b0c37b08d6 0x9c19780651602 0xe0c3f983a3074e))) (q (q (w 0xcec69043d58502 0x20d41e3886313f6 0x1c5c39784c501c2 0x108600587df0e86) (w 0x20cc38d80c71ae1 0x146c0ab815f08e2 0xd841d1835716e6 0x108428185490b8e)) (q (w 0x2c140814907aa 0x7fc27181a50386 0x69e0d38505027e 0xe8c1d38027053d) (w 0x1de2013c3830fe6 0x1a6c3938709146a 0x5244358027098a 0x6940e1800b034e)))) (q (q (q (w 0x69e09f81ff09c6 0x10042d885b90a8d 0x2de42168ac514a6 0x218c4aa81ab0c46) (w 0x1c7c26280e100e2 0x1f6c10887e30292 0x7fc27181a509ba 0x4fc26781a70ea6)) (q (w 0x2b1420085408423 0x6ac3118b79085a 0x1c4431854912aa 0x1c7c26280e10fc6) (w 0x844282814907aa 0x6940e184dd0016 0x69c3a981ff09c6 0x69c36c813f099e))) (q (q (w 0x69e09f84cf034a 0x8462c8825f1261 0x18ec3858ccf08dd 0x7fc0d28149098a) (w 0xd2c38f429f834e 0xa7c3ca82df0292 0x7fc09f84cf034a 0x2fec11e413f834e)) (q (w 0xf4c50f41a58d5a 0x13242668a1e834f 0xf6c1eb851a83ff 0x3842628828847b) (w 0xc7c0308006853f 0x329c5bd81c90646 0x2e721a5c199194a 0xd2c3c483618bba))))) (q (q (q (q (w 0x4fc3e487cd04e2 0x54c311875f0eea 0x340c3c4434b827e 0x1f243e38c6914be) (w 0x22c6ac43d58bba 0x136418e8147091a 0x1b2416187f10a3e 0x16a427e815f0e26)) (q (w 0x18c030862d0b56 0x2dec29781c90aee 0x66434c8ca70fe6 0x4fc3d882710706) (w 0x17f41a583d50536 0x54c3af87cd0c46 0xd2e2a6813f0f92 0xd2a0a8c15109f5))) (q (q (w 0x227c3b543d58a2a 0x2932210c7670ec2 0x134c3028a4f13a2 0x7ac532835b1892) (w 0x1fb40b3874914be 0x31ba0f5c77d0fae 0x157457f8cb3018e 0x1d2444a8a6506ae)) (q (w 0x122448984ff02ce 0x13ca1adc7db0f02 0x15d45c4840d0912 0x108425b81eb06b6) (w 0xd2c1ea861f0706 0x31a43cc879083d7 0xd6e1c184210fae 0x1f6c634818d0f29)))) (q (q (q (w 0x187c1c1842103d6 0x1e2a237c34b07aa 0x11bc13e89f9031a 0x187c1c1842106b6) (w 0x7ae0f5834b07aa 0x26d42cf83cd0d19 0x31740d0826d0cfa 0x202c1908327064a)) (q (w 0x14c461e85a30096 0xfdc2ba8a13129a 0xd6e1c187670ed6 0x2e7a210cb491711) (w 0x15641ab851b0b7e 0x2d24237cd0d0746 0x1fb41c184b70912 0x2e7c0728b5088e3))) (q (q (w 0xe8c02e83570206 0x12dc5a48489074e 0x412246c4890706 0x122424680e705ba) (w 0xd6c238827d0f22 0x88459b427d8c3e 0xf341d88a090cde 0x26d45c28c3d1712)) (q (w 0x9f413883f70aea 0x187c09f835b08e2 0x15341ea81eb0a0a 0xee43bc41eb8696) (w 0x12dc3f1861f128e 0xc14063898a84fb 0x59c470876f0e5a 0x354c452435b8fa6)))))) (q (q (q (q (q (w 0xd5c57f80c70e82 0x18402f871706b6 0x23540b381cf00c6 0x1f7c3e9827d04e2) (w 0x17e21adc489027e 0x170c5ba83051446 0x208c3c68aff0b76 0xd6c3bc818d01ce)) (q (w 0x9f413884b70912 0x7ac3b187df0fa6 0x34320c6c13f0696 0x2e8430f85591732) (w 0x11ac116427d896e 0x1d92116cb831aca 0x181432b8c17184a 0x38422f435b868e))) (q (q (w 0xd6c18285f90b76 0x11bc2ac8385045a 0x12240058d0d1712 0x9f43f184b704e2) (w 0x12dc2a687791692 0x12243b187df031a 0x9ea116c34b03d6 0x19c21480a304a2)) (q (w 0x26043908717010e 0xd5c1b88bf51ab2 0x208c57f85bf087e 0x1534244822d01ce) (w 0x1f7c3a18763096e 0x21e0c6834b03d6 0x177430f8a5309f5 0x1e9c5ea418d896e)))) (q (q (q (w 0x10fc48641eb8c3e 0x30dc2ad8662845b 0x11a42d742518b36 0x13fc52f89910bfe) (w 0x9f650b899684f7 0x261413e82bf04f5 0x17cc2f885f684f7 0x1664013427d8bba)) (q (w 0x131413e42bf84ea 0x15cc09f873b01c2 0x4fc3e384ff14be 0x18342358c3e84fb) (w 0x1f442ba889f064a 0x4fc3e387cd04fa 0x4fc54a878884fb 0xd2c4fc87d08697))) (q (q (w 0x1f1c04387cd04fa 0x2d4c1d8427d827e 0xc7c4cb86910872 0xc1442b434b8582) (w 0xafc1a5834706b7 0x14b43408a5f130a 0x324c07084ff0f9a 0x70c09f87c70502)) (q (w 0x10e45a98b2c857f 0xd2e1608803132e 0x177415f86bd0ee9 0x20b215fc13f0c46) (w 0x4fc3e389850322 0x188c15f878905be 0x9f6043813f04fa 0x1a2c319832d15cd))))) (q (q (q (q (w 0x261215fc31f168a 0xc943f686810696 0x318c2dd835a8697 0xd2c4df80e110da) (w 0x12243f9813f0016 0x2bfc0b58106870b 0x1e04428838305c2 0xd2c13d84890016)) (q (w 0x21c0c68385027e 0x14aa083c27d0912 0x182430685a308d6 0x5ae2ba8325187e) (w 0x41c0c687d70fb6 0x1fda083c27d0912 0x4144bd810901aa 0x9ee3ca82df0912))) (q (q (w 0x9f40438489031a 0x2d24128418d820e 0x1a044b08c3d0716 0x9463c88575113e) (w 0x35403589f90df1 0x1224082897b0212 0x12240e1825105be 0x3545054251896e)) (q (w 0xb7c082897b0212 0x63424482510f16 0x41e13e8087020e 0x1e841518029065d) (w 0x302c389418d8502 0x16844d38829081a 0xcfc51285590ad2 0x2c262818d060a)))) (q (q (q (w 0x94609f80e10e76 0x24b429083710e01 0x3c65e817b0ad2 0x21842e585dd0e76) (w 0xc741288789001f 0x2552128c5dd027e 0x20a40388661158a 0x159c2b480830e02)) (q (w 0x289446c89270276 0x6445ee8305098a 0x231407089bf0fe6 0x1cec28281c30502) (w 0xce40074083827e 0x177412880830f12 0x41c09f87cd0fa2 0x187c4ee400f810e))) (q (q (w 0xc140c64083896e 0x63625b800b1082 0x33544958d7f0ded 0x12dc0c6848901c2) (w 0x634041827a831b 0x3e0078087020e 0x6364a682c10a61 0x202c30a83250f11)) (q (w 0x14c438985a30322 0x1f342ba8b851426 0x21c09f873b0706 0xa12007c00f020e) (w 0x13cc20683a306ae 0x3c24484b70706 0x1a342af89b4801f 0x68462e867d04da)))))))) (q (q (q (q (q (q (q (w 0xfdc4a685310096 0xc842ba8c3d0706 0x94c28041a1864e 0x118c1b8861d0e02) (w 0x94619d896d095e 0x170c128816b0fa1 0xad447185b70b7a 0x39c17087cd0516)) (q (w 0x1cec3ba854502fe 0x21c083800f0a0a 0xb845fb416b827e 0x21443c089c902fe) (w 0x214c5d342518912 0x94e1928cdf0efa 0x94c16581a119bd 0x2c244808304a2))) (q (q (w 0x41c0b5800f0386 0xa0c63d400f810e 0xc241fd89b4820f 0x306c4cf416b84da) (w 0x28aa0d0c1fd04d2 0x1f243f181fd8c3e 0x742128c00f027e 0xc94184804b01f2)) (q (w 0x3e66b288db1706 0x25ec06a806b0dfd 0x1e3416f81050212 0x21c0e180f903a3) (w 0x94409f87c90912 0x3e600787d30fbe 0x7e43c6826316e9 0x1ac58381a9060a)))) (q (q (q (w 0x170c1b683b50566 0x1b3c57f88e30b6a 0x39c41182e101de 0x21c2a580f90ef2) (w 0x1f2424484b70e86 0x3be128800f027e 0x2bcc269857d0341 0x3c41838309075e)) (q (w 0x236c5c18d650096 0x70c00583f703a2 0x1f8c3ef85050912 0x3bc09f87c90106) (w 0x2e9207cc00f010e 0x5fc41182e10b86 0x21c07780f90ef2 0x4fc00787c9096e))) (q (q (w 0x215c2dd8a3e801f 0x3841ad82a2810f 0x4fc3e381670502 0x3bc2ed877481df) (w 0x4fc3af87d10bba 0x31bc063885681df 0xb6414e827f060a 0x1f1c48981910672)) (q (w 0x1ec43c482710bba 0x322c00785c701de 0x4fc3af81530fa2 0x4fc05c800e81df) (w 0x39c40940f98bfa 0x2e2077c0ef01f2 0x19a434e40f98bfa 0x1f442ee873b10ae))))) (q (q (q (q (w 0x3e4007813f01c2 0x3bc35e813f001e 0x3e6193834681df 0x3c09f81fd017d) (w 0x16ec42b41a181de 0x17742e38bd283a3 0xc5c25b808683fb 0x68407681a101de)) (q (w 0x1a7458d8828810f 0x21c2ee873b0cd2 0x3be262813f001e 0x21fa0d0c0a91a89) (w 0x3bc05f42518cd2 0x3be070800f027e 0x17e4129c519056d 0x28942b4864a84f7))) (q (q (w 0x1cec18b86230bba 0x3c043815301de 0x3bc07684c5027e 0x4fc39d829e81df) (w 0x1cec05f89d50416 0x140c2a481dd027e 0x1c020a9c00f010e 0xb842a286f100d6)) (q (w 0x3bc2a48d4f02a6 0x3be0078087027e 0x3c09f8083017d 0xd442c7830e817f) (w 0xb745ba872a827f 0x1d2c113875304e2 0x9ec182813f0e46 0x110421f83711ab2)))) (q (q (q (w 0x2bfc2da85bb0b86 0x122407388230106 0x3bc05f84b70a06 0x3ba041c00f010e) (w 0x6c456440bf817e 0x110421f83551ab2 0x140c4e48aff0b6a 0x39c11385491a9e)) (q (w 0x20c05f848905c2 0x3e007808701de 0x278a041c149158d 0x21e20f82710a16) (w 0x2fe3b583250ead 0x5bc34383070545 0x324c0d18c4b0cfa 0x26fc16280f301df))) (q (q (w 0x164a09fc281118a 0x120412c853b080a 0x185c30c85bb18b6 0x5244a141538b96) (w 0x120212cc305044f 0x22a422a427b8862 0xa1601281c884fb 0x1c0a145c1931a11)) (q (w 0x6ea14ec3f107de 0xa7e29f853d00b2 0x1eca165c61f0e49 0x13042ac85730b36) (w 0x32ec24487330be6 0x12ac27b840d0bbe 0x34342c38826865f 0x2e42f98a530ab2)))))) (q (q (q (q (q (w 0xef466f842f0f5e 0x137425585df076e 0x1edc20684870f52 0x1edc19287b30912) (w 0x32ec24484f7065e 0x26f4187432f8956 0x50a1a5c2dd0bee 0x17cc4638233023e)) (q (w 0x177c2fb87330bbe 0x224031870e823f 0xcd416f8147104e 0xe0c1d3811f137a) (w 0x10341a580b90f5e 0xcbc3c28c4509ee 0x122424387330f52 0x32ec25584dd0bbe))) (q (q (w 0x23bc4658776823f 0xd2e12e833c865f 0xd460ad815d0b89 0xd6e3b8800b0ee5) (w 0xe16007800b0ddd 0x18221c5c35d14d9 0x2c5de43af945e 0x17244e643b7955a)) (q (w 0xffc00c83988773 0x13442bd860c877b 0x8b6258822c879b 0xf562c5838f178d) (w 0x188a156c5c90559 0xfc62fd85f90bba 0x1e1c1fbc00b0f09 0x10fe211827287f7)))) (q (q (q (w 0x11a634886e70ac9 0x2cfa20dc41b13e9 0x8140da858304ba 0x2c00787aa88d7) (w 0x1dcc007835a88df 0x5740ac89a088e3 0x98c13a8206891b 0x12be16f88a2840f)) (q (w 0x25921a8c43d06a1 0x173429f85430412 0x443a783850df6 0x5640ae80170036) (w 0x187c24388988983 0x134e51d840d0e76 0x1c40fa82630b3e 0xe1437d815902ae))) (q (q (w 0x4400d8b85003e 0x134c5c4401f802e 0x1bec00f86df04e2 0x5c00d8011070a) (w 0x14fc2b984c10e96 0x1d3c1c286fb0b9a 0x5c008815d02b2 0x10ac5bf401f8036)) (q (w 0x134e25c84f28983 0x235a00fc01f0e85 0xe143a744d9879e 0x44280c73709f7) (w 0x1d3a283c01b002e 0x44285c6ef16ce 0xd4228ac0170036 0x148439f45198bba))))) (q (q (q (q (w 0x13cc2068cb9120e 0x168408783a28a5f 0x1b7c3a58271083e 0x5c008801b0a92) (w 0x1be2087c15d02ae 0x1bb41ae83a3083e 0x5c008801b021e 0x12ec1f2852e821f)) (q (w 0x1cec2438b87078a 0x55c008874f021e 0xe3c1bd85cd02ba 0x209426b452f8896) (w 0x123429785148abf 0x123600f85070e86 0xc7419282d90df9 0x14561928c3e8a0f))) (q (q (w 0xf1435183c70d19 0x51c0268409071a 0x82437e833d101e 0x5c008801b041e) (w 0x1a345e88baa8a5f 0x15be1c686a30d56 0x13c0e682710df1 0x1b7c386856f0092)) (q (w 0x14bc45184af05ba 0x1ccc08784810886 0x27bc1a885a509a2 0x56439486090c1a) (w 0x1d4c5f0873b08ce 0x7c57787430a66 0x4400d848d0ae6 0x6c283410f802e)))) (q (q (q (w 0x56400b801102b6 0x1d0c2998753021e 0x3ba087c48d003e 0x1e8440b804b0152) (w 0x1bb438682810586 0x12bc2a48a010dfa 0x9a41a287230942 0x28ec5858b8909ce)) (q (w 0x5c008801b083e 0xf641e240ef8e86 0x121c65d84f909ea 0x34cc49f43518c3e) (w 0x156c2fe846701de 0x166c3a185490dda 0x5c20f8b890e46 0x692077c01b0022))) (q (q (w 0x2834077834315be 0xb841ae855b0e1a 0x152410386fd0dda 0x166c1348723095e) (w 0x1cec20f8a3b1712 0x14643a5873306a2 0x443a7810f0b16 0x14cc00b85730036)) (q (w 0x14043a1801f091a 0x7e00b80110036 0x5c008801b09f5 0x4428586fa81df) (w 0x1d3a087c0170036 0x55c0ad82b7062e 0x37c393415b8e4e 0x159c290415b82b6))))))) (q (q (q (q (q (q (w 0x5742a68870840f 0xa6c22585250e9e 0x43c00f8ce50e7e 0x1bec257815d8dbe) (w 0xd4600d80170022 0x6c00b801102b9 0x149400b8c7682bb 0x314451d448d8766)) (q (w 0xc2425182630e96 0x1e8422a81f3060e 0x55c06380fd01f6 0x159c004415982b2) (w 0x1d1a257c4c70bf2 0x13ee14080c90196 0x1e8418284af0e9d 0xb0c0cf815909f6))) (q (q (w 0x1cec24085bb0862 0x149424684870732 0x1bf4140810f003e 0xc740ae83c70766) (w 0xd44107833d0b92 0x3bc37d820902b6 0x56600b80110036 0x175429583f310b1)) (q (w 0x202c2ba889b0b46 0x177430e420f864a 0x83c19ec6f70b92 0xc243a7874b0b26) (w 0x149410487a1060e 0xa0457283c70766 0x6c00b80110dfa 0x164c46d833c841f)))) (q (q (q (w 0x2fec3a78633033e 0x82400b80110036 0xb1a104c3b30a4a 0x18b40b9819f14fa) (w 0x300a19ec68b0cea 0x1bec2e48a390732 0x123600b801b0022 0x1406462819f09f5)) (q (w 0x70c10b833d063e 0x32c10488b902ba 0xa04572820f0192 0x43c37d801f02b2) (w 0x3bc0ad83510dfa 0x57600d80170022 0x5745ba848d0ded 0x32c10483b30a4a))) (q (q (w 0xa04572820f0192 0xd4437e8159021e 0x7c07786fb02b6 0x56600b80110036) (w 0x172420384091809 0xf141cc8b7082bb 0x5740a34209802e 0xc9437b820902bb)) (q (w 0x5c008801b063a 0x43c28087a08413 0xd4437e81590412 0x149407786fb02b6) (w 0x5c008801b003e 0xcf646083c4841f 0x12fc19e894508f1 0x32403a43c5890e))))) (q (q (q (q (w 0x56419e874e80eb 0x4400d80ef0df6 0x299c35b433d802e 0x67c12d84fb0006) (w 0x2fec31a8ca5118a 0x1a443a2868b0cea 0xa04572833d07d6 0xf1439d801f0dfa)) (q (w 0xc1c18483510e9e 0x1bec0ac815b041e 0x4400d80ef021e 0x1bf40ac8209002e) (w 0x3bc37d815b06a2 0x4400d801f0a4a 0x10dc22a4011802e 0x7e1ff8398802f))) (q (q (w 0x292077c3291535 0x43e1ba83e307ae 0x56634886d109ad 0x56e008835317c1) (w 0x8261aa83530901 0x13ec643420f8022 0x298c22a84530056 0x30fc27085a30b4a)) (q (w 0x2d9c377889b1016 0x1bfc37b85750dea 0x17442e685c90dfa 0xf040ad8c61041e) (w 0x119c00883b50776 0x1bf419286f682b7 0x17ea19ec5d10b92 0x83a1a8cc711566)))) (q (q (q (w 0x83a0adc15b067a 0x9b463e420f8b92 0x121c5858c608733 0xf041dd83b502b6) (w 0x226c37f43c58022 0xd4c1e284770b9a 0x83c37b801106aa 0x121c4f28c60878b)) (q (w 0x9b423c88590dde 0x14ac1a683f316ce 0x169c2d1849715ca 0x15d437a880b1536) (w 0xeec1da815b06a6 0x1bdc1e280110782 0x173437e86ff041e 0x56e00882090ba2))) (q (q (w 0xd4c0ad833d0901 0x157a0adc01106aa 0x1172104c4190822 0x1e4099433d8906) (w 0x14841158966878b 0x88c4d1445d98e6 0x14f40d7854e88ef 0x122458744838a8e)) (q (w 0x2ab41c286f4891b 0xf041dd83b502b6 0x187c65d43858022 0x34e468b868e8777) (w 0xa9406581728783 0x125e18382830546 0x140606980e30df5 0x141e03680670df5)))))) (q (q (q (q (q (w 0x142e035806f0df5 0x28ea28cc2eb0d29 0x100c04d452f84e2 0x9c40e44533814a) (w 0x160e5b287ee8adf 0x11e22c3c0e10f6d 0x86c1a74405880a 0x110406d458f8442)) (q (w 0x384244810281b7 0x4d418d813a8b23 0xda61e483688637 0x12321e4c41116ad) (w 0x85c154448d81c2 0x2f41a945938432 0xdac25a403b8076 0x10ac214820c817b))) (q (q (w 0x16662e18b04896b 0x8322edc0dd0205 0x217c29745f18966 0x17c1c6452f8efa) (w 0x17ce20f890713c6 0xb4230ac27510a9 0x85c53242d1880e 0xa2a31dc55d136a)) (q (w 0xd4052463f850e 0xdce1b9837907c6 0x23921bcc41f0b35 0x16629e853f00b2) (w 0x312320c5bb0c2d 0x12241ad464b852e 0xcc5484657890e 0x23bc23b85210136)))) (q (q (q (w 0x10c42df845306ae 0x1dc410981110252 0x24bc4b681410902 0xc745c58709168e) (w 0x17742f5861d0efa 0x100425087271162 0x151a330c40307fe 0x23bc42f85690d76)) (q (w 0x1c9c3be84530b36 0x16fc2fa85590ee2 0x4ac17d85bb0862 0x10340a081470902) (w 0x100c1ff84010942 0x11c42e486608cc7 0x17d442f8a368cc3 0x4ac33185b10b9a))) (q (q (w 0x13140a0877d0c46 0x11c426e8403081a 0x1dd2330c6610f02 0xf642f88661097e) (w 0x203440045f18efe 0x198e192876c8cc3 0x198620083ff0cc1 0x1db2337ca6315cd)) (q (w 0x169421887dd0e6a 0x187454085f88cff 0x1a062ee84ed0942 0x21ca179c28705e5) (w 0x1a6e0a081470226 0xe8a34fc3591239 0x1344207860707ea 0x1aee0338d748d73))))) (q (q (q (q (w 0xe8c1d480490719 0x134420784e68d7b 0x140c2a48c84881f 0x13e42f884f48d93) (w 0x106c07788588db3 0x15d427f863b0a5a 0x18ee1ca8b4e8a5b 0x272a375c5d11719)) (q (w 0x118438640e581ca 0xdec1d280e506ae 0x121421e847917ae 0x21ac08140e580ba) (w 0x39624280e50896 0x10cc35f884f0281 0x12c456b4461810a 0x1bbe10c834c8d7f))) (q (q (w 0x107c1e6852d1871 0x27bc3bc877d10be 0x231c12e88b08a5b 0x1f52378c5dd0c2e) (w 0xbec6a346f3864a 0xebe2ba83ae8df7 0x9742ca46ff864a 0x140c2a481dc8e03)) (q (w 0xe41f1837483bb 0xa761f6829c8073 0x89617a82251a8d 0x170c1bd8a3305b1) (w 0x1f0a17ac47b08f2 0x1c0e3da83e38016 0x1eda390c00b0f55 0x1ca63e287258016)))) (q (q (q (w 0x2eea1c2c3850df1 0x237237cc5cf072a 0xdbc103472d8886 0x1482103c1890026) (w 0x1f02397c18906de 0xc5415b47318016 0x6142b54315830a 0xa3416e89a88ad7)) (q (w 0x1cec4d683848e77 0x1d0e2e781b68e77 0x1cee3a180d30e75 0x1d6c3a1c00b0eb9) (w 0x17d427785f88e8f 0x22c214809e89df 0x1d261ae88cc813f 0x229a149c29310e5))) (q (q (w 0x17244c6474b8b4e 0x12fc30f86f08ea7 0x1dee1c78be08ecb 0x157a3ccc4f3131e) (w 0x28ec2cf812f0832 0x1e6e2ea84670c1a 0x1e643d2cb8713a5 0x1e66393865715b2)) (q (w 0x188c20f8bf10bed 0xc1438487990eea 0x32643aa8347087e 0x17f43cd85730bfe) (w 0x1dfc3bb85d30ba2 0x167c1cd87e68f37 0x217c44d8d3d1476 0x1dc42d2879b0ef2))))))))) (q (q (q (q (q (q (q (q (w 0xbdc109439b81ca 0x263c10a80890bf2 0x348450481470286 0x1dd42ac84190822) (w 0x28ec2ce859f0e12 0xe6c18e8601170a 0x1dfc2ea85d30e4e 0xe6e234859a85ef)) (q (w 0x114a300c3ab0822 0x21641ac84191a46 0x9a43aa85570c02 0x175417b827104da) (w 0x3943b885a50bae 0x11c43bf42f78eee 0x180625b8d348aaf 0x2ec201dc1570075))) (q (q (w 0x177425741578022 0x120e2e78482895f 0x10fa01ec03d1aed 0x2dd43c3443f8386) (w 0x31cc18d479b8f8a 0x12b427b414d829a 0x1ec600888848f4f 0x4443dfc0130709)) (q (w 0x33c42d747e7822a 0x15540bf881c8feb 0x292c37e47f78a06 0x1eb21a9c35306aa) (w 0x105c69448018016 0x4ec11580409007 0x8ae1ec83d70636 0x203e25f83170275)))) (q (q (q (w 0xb12409ca5b0391 0x2dba173c2e905ce 0x3c3d740d981b2 0x2f8240cc7bd0016) (w 0x230427989fb07fe 0x339a40ec819097e 0x15c0a08c7516da 0x2dfc1f28be1003e)) (q (w 0x206240ec81d1032 0x289240ec81d090e 0x8940a248258d3a 0x2ec08888278266) (w 0x1da4007875a8177 0xe9c1b483a4906b 0x2c23c87c286d3 0x38437a87b5176a))) (q (q (w 0x50c088810301ba 0x1204312864090a3 0x1f0c320c5c917c2 0x1bd43da8bb50016) (w 0x13b2429c0dd01c2 0x31640a484eb03fe 0x2c3da85910f9e 0x1c741e386410f86)) (q (w 0x2145da80910032 0x1862320cca1028e 0x22dc20488558c4a 0x5e4020837106da) (w 0x102600587b500fa 0x249403f84c30635 0x164420482130126 0x51c3a7800b0f6a))))) (q (q (q (q (w 0x1bd41708ca10226 0x50c08881010c82 0x316425088be8813 0x814044831b0e3a) (w 0x25457d80a490e3 0x1f3c03f822b10e2 0x1f0c0ae8487124a 0x1d3c32086f50812)) (q (w 0x44c4288111028e 0x4041708ca10286 0x25457d83728813 0xecc1b6822b06de) (w 0x1f40bc8041001a 0x12845a640418426 0x5242768349012b 0x2494045871d18b2))) (q (q (w 0x1d3c109807d0082 0x122424387028083 0xc9402087cf00fb 0x32840a384090fde) (w 0xb840818c4d0226 0x50c08888070202 0x12f443887ce8083 0x24c492807f0636)) (q (w 0x32840a38041040a 0x444403810105c2 0x30d43e740418286 0x1fe3f586211716) (w 0x1fc1ec8b4d0691 0x313420487ef064a 0x328404880190102 0x44c3a7808f0426)))) (q (q (q (w 0x40c03e87cf0292 0x21438e88070202 0x50c08880410dea 0xc943244041828e) (w 0xa9c0a487ef02be 0x201c42880fd10a6 0x21438e8055018e 0x21843c98281028e)) (q (w 0x50c08880dd0dea 0x15602080df0efe 0x1543e78be107c5 0x38437a87b5176a) (w 0x50c088804101ba 0x15633084f88083 0x1bfa03fc61b0751 0x12b424f408f8332))) (q (q (w 0xbc45f24091822a 0xdb607181008127 0x1b401882590e39 0x18e2018c76906da) (w 0x249437a8113088e 0x22404580850426 0x1ec03c80df0e9e 0xdb6371892484b3)) (q (w 0x1d3c09381310461 0x49c4f08146824f 0x37c3a783130112 0x184a093c3d90276) (w 0x89415b85b70b7a 0x18943ff81470d36 0x8c63a789250802 0x49c1188115104d)))))) (q (q (q (q (q (w 0xaec3a7810105c6 0x49e04e809b09ba 0x18943ff880d14b1 0x35b2118c3ff0802) (w 0x1fac68684690646 0x1f0c118836d078e 0x2c18383090e82 0x3843bf87b50f42)) (q (w 0xaec3b480c701be 0x274206809b09ba 0x60c54e409d824e 0x44c08a8213124a) (w 0x2084099813b0dea 0x102093c74f0626 0x8940a14183827a 0x4d43a783d9014a))) (q (q (w 0x2c27d41358266 0xc7440b88c50096 0x249435f87b50082 0x4cc18287a1026a) (w 0x49c3bf82e30306 0x21404580890202 0xc740a140418576 0xc4c3bf88b91952)) (q (w 0x1da40888133060a 0x10403680710dea 0x10604280890e9e 0x49e07180d30de9) (w 0x185a09acae5057d 0x33e450441838bc6 0x13b467e81fe844b 0x1c7462c814909d6)))) (q (q (q (w 0x19c60386f483ff 0x7fe02e844b03fe 0x8c603680670de9 0x260215fca3b0fd5) (w 0xb843b4848d06ae 0x61415b436d8fd6 0x18841a38333060a 0x10a469084f9063a)) (q (w 0x36c31c811d1ab2 0x8c436784410522 0x1fac138836d0e3a 0x40c17087690e9e) (w 0x337203ec0e700fa 0x1f43e740db952e 0x1f467987ce80fb 0x33f41f98a2080fb))) (q (q (w 0x52427583a709da 0x301c118871d18b2 0x39c225810300ba 0x10404e411d80fa) (w 0x28ec2b988548083 0x1fbc18e84dd0fd6 0x9c43f5409d864a 0x344204ec769013a)) (q (w 0x1bd4051825507fe 0x44437d8213124a 0x5040a382fb022a 0x1ec03b807904b2) (w 0x2743ea871d0082 0x32ac07f80e70e9e 0x474170876900fa 0x7fe0ff8100813b))))) (q (q (q (q (w 0x12143e180e70062 0xc608e807d013a 0x1f407387f903fd 0x27408e84850f86) (w 0x34c4b140318062 0x8c203ec28d01c6 0x309c403409d940e 0x1fa069c2e10216)) (q (w 0x1c44038c590a8a 0x40401887b500ba 0x34c24387cf05c2 0xc43da800b0f86) (w 0x333422c407f81be 0x1c7462c88be81a7 0x34c06381010462 0x10c00a87ef081e))) (q (q (w 0x422073c0310f6a 0x39c3e7848717ae 0xc43da800b0f86 0xfd44e282be81cf) (w 0x7fe14688a0823b 0x19e435287e90719 0xd7c08e87450d62 0x31645e183a706ba)) (q (w 0x1c7400584a3094a 0x4745f087ce823b 0x14c02881ff0f26 0x39c423805d0462) (w 0x5403f87690536 0x1ed400587c30086 0x121c56c40e78062 0x1f5465387cf0fc2)))) (q (q (q (w 0x4763a7806304de 0x2b641bd8cdd0fc1 0x7fe243874f17c2 0x9541ee8ac51a21) (w 0x23240a380a30136 0x8c416e80850ffe 0x34192811d0e3a 0x2c3e1807f0ed2)) (q (w 0x32ac00a80310f6a 0x1da40ff87ef01ce 0x32ac00587c3001a 0x1ed407387ef00fe) (w 0x108c3f5400d8062 0x17403683a70e3a 0x1f8456c80e30206 0x1d3c23c837b19ba))) (q (q (w 0x1fc3b4800b0f86 0x1f6200ac0310f6a 0x543f740e38a06 0x8c403b8040802b) (w 0x1bcc38e8a070dea 0x1f0c00a84870f9e 0x1da400681270016 0x1fbc01887b500fe)) (q (w 0x32ac2e8866a802b 0x3409380150f26 0xc43da800b0f86 0x5617f8792801b) (w 0x1e412c8333028d 0x1fc3a7804100ee 0x1f54020c71d001a 0x1da4006801501be))))))) (q (q (q (q (q (q (w 0x1f5438e809d00fe 0x1fc3b4800b0f86 0x10204ec0310f6a 0x1fc3b4805d00c6) (w 0x15ac12f82008083 0x12042dd85bf0c3a 0x107c3f540e786f6 0xd5c073861a823b)) (q (w 0x10449283a9074e 0x51c08e80df1942 0x1f0c2e4874f02ba 0x1ed400680150016) (w 0x1f3c04e831d0062 0x121c222881e802b 0x32ac1388ca68083 0x40c0828b5500ba))) (q (q (w 0xe3c09386130fc2 0x1fc3b48b5f080a 0x121c40f85bb08f2 0x1f0c00680150b92) (w 0x27601887b50016 0x1cc581872f0fb1 0x40c63a805d0462 0x207c2df804100fe)) (q (w 0x24941f2847906f6 0x342e48b87013a 0x1ed400587c3090e 0x1482039c0150062) (w 0x1f641ab8847055e 0x49c64a845700a6 0x10c423c8073018e 0x24941f2881f0b7e)))) (q (q (q (w 0x342e48b87013a 0x1ed400587c3090e 0x22ca006c0150062 0xd7422c8c9507a6) (w 0x2f3432d825a802b 0x16b421a84370762 0x16bc28c8bae8063 0x17cc27f857918a2)) (q (w 0x22cc31b86a5015a 0xfd400a83b10d62 0x1dc41ae8907141a 0x17c2ad855d01ca) (w 0x21c3cf8d0d1712 0x1dfc2388467083e 0x31c00a407384e2 0x174030805f0206))) (q (q (w 0x1dfc5f0847080ff 0x40c063832e813b 0x2c0c208805d00fe 0x195c04e837b0746) (w 0x1cc3ba850506ba 0x1cc072877080e7 0x91a039c77f08e2 0xdf4543407f8e4e)) (q (w 0x1ddc039877c813b 0x10fc3cc8708815b 0x173c05684710efa 0x5d2073c7750efe) (w 0x151c35181910ce6 0x18402f837b071a 0x107c29289e30746 0x126c05b85ae823b))))) (q (q (q (q (w 0x1ad43158abd0e8a 0x19f434186850d1a 0x72402f8ccb1166 0xd7c290815f039e) (w 0x156408e835706b2 0x34342bd85730afa 0xbdc138841f1712 0x2b428285030efa)) (q (w 0x149415d84710016 0x39c3c087710b9e 0x3942ab40ad8efe 0x241a056c0ad016f) (w 0xaac20f8777159a 0x1dc4167888f0efa 0x173c3bf847101ca 0x1d540d782bb10de))) (q (q (w 0x21bc03f40e7815a 0x39c3ba80ad0576 0x6bc416807f8aae 0x2b40e1886e815b) (w 0x18a446840ad8576 0x177431240e78426 0x15cc0a9861d024f 0x173c26e841f1712)) (q (w 0x1d542ab877d00fe 0x14ec53840ad815a 0x207c2dd85c30c3a 0x2b43ba865717c2) (w 0xce42ab807f0b9e 0x15a41f8407f80fe 0xc7417a40ad8632 0x2e743c0885f1a7a)))) (q (q (q (w 0x2c145f085bb06f6 0x174403f8779090e 0x3364297875482eb 0x217c3bc85310322) (w 0x14bc43741ff80fe 0xaec39a85c305a6 0x34aa12cc5d100fe 0xf3410a8a3b0d3e)) (q (w 0x19fc18e830b13de 0x5d43ba872704b2 0x217c680844b06b6 0xc740ff425980fe) (w 0x1dd412c837b1a7a 0x1fc3bc835b02ea 0xd8431241ff8896 0x1e0419c815304b3))) (q (q (w 0x1fc1ad817503fe 0x328a03fc77d0896 0x2dc3b8417581ba 0x1d44386407f80fe) (w 0x10c42d4898883ff 0xaae191863084bf 0x83c04580bb0141 0x17c426386bb041a)) (q (w 0xccc4338b2b00f2 0x187418e83471182 0x34342b985590d02 0x2ff420f8a3b0e12) (w 0x172413887270bba 0x1dd43be87810efe 0x4741ac8a088177 0x173428185730442)))))) (q (q (q (q (q (w 0x107c2978a3b1a1a 0xc945ba83cd13de 0x1db417182710176 0x1ddc3b8800b06b6) (w 0x1d543ba877d00e6 0x2c944f1407380fe 0x175c19482f28177 0x1ce05b8072823b)) (q (w 0x140c29e8c9d0a35 0x2de2b9885f0b9a 0x83e30485a50d3d 0x1dc428280b71872) (w 0x1df420f89ef01ca 0x23b42ae8030855f 0x1fc3b687770ab6 0x1df4207877108ce))) (q (q (w 0x83c29642bf81ca 0xafc157854910be 0x1dc4039807f0eda 0x15643ba80e5081e) (w 0xb0c13f872c841f 0x159c1c78191041a 0x1524157853d0a7e 0x217c3bb85cd0a06)) (q (w 0x107c2cd87490ae6 0x1db43bf820f0efa 0x103c3b8807300fe 0x198a107c77501ca) (w 0x2a92107c20f00fe 0x278c0248325079a 0x152c47789070a4a 0x128c25284670eee)))) (q (q (q (w 0x1fc3b6820f0ee2 0x1dd43be841f01ca 0xbce10d8468857f 0x167c077859b0656) (w 0x152417ac85f0a5a 0x1dc425282bf0a0a 0x1fc3b68073041e 0x1dd43be841f01ca)) (q (w 0x1db429282f4857f 0xbd63be841f00fe 0x11a405b821b1475 0x14143be841f0ab2) (w 0x1fc3b6832b0652 0x159c1c7820c85ef 0x166c2b980b70a7a 0x1df420f88c105ee))) (q (q (w 0x1de428185cd0efe 0x4da05bc50505ea 0x1cb408d8b730076 0xe8c106869d06ae) (w 0xdec1c781ab11fa 0x159c2b9853d0a7e 0x2dc1e682af1872 0x1734364850303ba)) (q (w 0x1c9c28282f50ef2 0x1dc43bf84a3094a 0x394039820f0942 0xafc3ba877d083e) (w 0xf342928aa48077 0x1df403f876d0a5a 0x241c4f18049064a 0x107c01d877711de))))) (q (q (q (q (w 0x83c25284a30efa 0x1db423380e50ee2 0xee2ab877500fe 0x1c3205bc4670aad) (w 0x28d441f875101ba 0x12843bf80830e12 0x1c9c3be841f09ce 0x1dd401d878100e6)) (q (w 0x7fa08dc0b70ee6 0xc6421984a10532 0x28e420f833309ce 0x1cc39385dd0efa) (w 0x20c384811b0b92 0x1dcc01d87810eea 0x4e208dc77f016e 0x26e45c24139909e))) (q (q (w 0xdec13d41dd9292 0x158a107c907192a 0x1941318643025e 0xe8c1d3893106be) (w 0x107c1bd839100ae 0x1c34230827b8086 0x46c0e1872701a2 0x1df43ba80e50ee2)) (q (w 0x1dcc039870900e2 0x118438642af816e 0x1dcc393844508ea 0xafe0398071016e) (w 0xafc240827b03fd 0x17240e182af0206 0x1df408d803b0f02 0x1dc43ba84a30942)))) (q (q (q (w 0x1c405b877301ca 0x187208dc0730e12 0x1a7413b89e10422 0x1c408d829900ee) (w 0x1dfc2ee81dd0e12 0x1c9c20f84ed0942 0xec3c085c900e6 0x1df43ba80b70ee6)) (q (w 0x1c3406e822a8237 0x17c42018751085a 0x1e421980a50136 0x2bec038862502ae) (w 0x1c2401d87810c5e 0x1c9c08d87750292 0x15b41f841dd80e6 0x131c109869d03ff))) (q (q (w 0x1c4498820d0112 0xec3c0862f15f6 0x1cc39381490e12 0x2dc3b981dd1182) (w 0xcca0eec7750236 0x22c0ae809b00f2 0x1c43178afb03ba 0x1dd439381490e12)) (q (w 0x1dcc01d878100e6 0x195c01dc11b016e 0x2de01d86d900e7 0x2b64171806f0bb5) (w 0x121c279411b848e 0x40c0f8854c83bb 0x31c1c786e1020a 0x1154106835711de)))))))) (q (q (q (q (q (w 0x1dc425084bd08a6 0x17245c384790ea6 0x1cc40f85bf0862 0x84601d87810aae) (w 0x148408481e90ea9 0x1ddc02e80630a36 0xe9c38483e507ae 0x103425a820d120e)) (q (w 0xdec10884f3128a 0x207c23c8b870b7e 0x172405b861f00e6 0x1e042ab87530ee2) (w 0x16ec58240638076 0x155c5f0803a816f 0xe3c4c78b48841b 0x1dfc2388073041a))) (q (q (w 0x152428d42118076 0x10bc21f83db0eaa 0x23bc28183570e12 0x13cc1bd82110746) (w 0x263c3be80e50ee2 0x1dfc1068471071e 0x1cb2115c0730076 0x8ac25a88910182)) (q (w 0xe8c477850309e6 0x1dc44c780730422 0x11c407285cd071e 0xdec01d807f0efe) (w 0x168c3ee403b841a 0xec3bc885f0a56 0x1db4031820d06f6 0x64c409403b80fe)))) (q (q (q (w 0x12ac25d8aac80c7 0x6643a5860880e7 0x27bc0ed407f864a 0x276c1838a3b0af6) (w 0x9c460483250502 0xe544ad40c19a16 0x60e2e3818281cb 0xbc430186910125)) (q (w 0x83600788008127 0xb8a0dbc5b5036d 0x846081810500e2 0x33c4df832317dd) (w 0x5cc33b86750c9a 0x264205422b8052 0x9ee2148b6a8133 0x28a04cc0530131))) (q (q (w 0x93c04c805b07fe 0x93e25889348133 0x46414b81310605 0x2a3410986ed0bce) (w 0x1cfc0458089010a 0x51c03b807b00f2 0xd2c12a80988233 0x1cfc199830b0426)) (q (w 0x26410588c88133 0x26639f83330616 0x1ec04c86e31519 0x1bb204cc0790232) (w 0x26603b809919c6 0xbe4062812d093d 0x84c376844705fa 0x224042813d151a))))) (q (q (q (w 0x1dc08c80990116 0x26639f807900f6 0x344099869d0fb1 0x44404c873f0112) (w 0x167a062c1110282 0x255a08cc3a312f2 0x3541c2412d8ca2 0x82e144863e8263)) (q (w 0x92a075c0eb0261 0x90c2c0819d120a 0x28b412541318656 0x3c00587b28497) (w 0x2bb2157c7eb052f 0x2c3d742bf8cee 0x1c843dc42f18f7a 0xbde23787b885eb))) (q (q (w 0x8d2106c20d0f75 0x8ce3fd851d0466 0x1ee211ac4010859 0x2af460f42f98016) (w 0x8d61ee823485f7 0x120217ec7a509e5 0xc1c4ed42ff871e 0x131c5de42838506)) (q (w 0x19c1aa43038966 0x4fa194c10302ea 0xa4319432f8476 0xa946498b4501e6) (w 0x23141638b7b0546 0x12c27d434b8502 0x2e0c46d82a706b7 0x1b6c281064a)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,1764713253186938012756388855562244),(4,1067478470777864340),(5,712789),(6,2064565),(7,16980287575),(8,163),(9,119860593524869),(10,32946955209650384962371588),(11,50583239294995),(12,119860593524871),(14,119860593524883),(15,126457864577158),(19,3800421136335905292304),(24,314462765019928638537383469100),(28,14228693133),(29,1474612),(30,14497128581),(32,140202833797267),(42,9445881507353825304783),(44,609138438975003871658649239729),(49,247725470450524196),(57,9335065932723589333078),(58,1787975784867209222),(62,74356280539203979544117397),(63,572017632728244265),(65,6510329873),(67,508962289739964424),(71,572019281995685929),(72,137454054760658),(73,553994985197125676),(74,81373256458301),(76,125354057506916),(78,53332153065480),(79,8301967175058919096456),(80,936845491127328910),(86,1139536614840303789),(91,138005219909847),(92,9372085527155850346583),(93,828724460353257493),(94,8449622214436684669076),(95,1144014372185038888),(96,38387564191842027025375273),(97,117661972979867),(98,125354191757412),(102,76775866388575340004229286),(105,414377900196921350),(108,120960776315027),(109,7969961783588311982121),(113,138553969107044),(114,5172586445541567549735895783719047),(115,631419243840500862888850063522),(117,14295408774),(119,69826370822199),(122,100616992293026),(124,69823015288879),(131,3689614556259667820550),(134,216060074876946),(135,7822306793146197016708),(140,609136323133165821067845468208),(141,69823768090473733364809890),(142,571990141984759834),(143,1153060607929049172),(147,141304358985952),(150,572019281996005446),(151,62128782958640),(152,572013781216280623),(154,255041944553902433571421962244),(156,8117414164831204032652),(159,252570296601175567708568535080),(166,1135037412990681236),(167,99515802632276),(168,77380587534781989078630613),(169,1153061706769350839),(170,9194569796),(171,17181958316),(172,237713202851810145944050450476),(173,968354193227153521),(174,140202162643134),(181,4685981958108524986413),(184,10773132750418941878276),(185,10773348923201055662084),(186,14496702597),(193,1153061707843330238),(197,810742502202318980),(198,4058747614811174461495),(199,123709488029843),(202,31131979875570177766735876),(208,378315014492176388),(209,10847144907794660253702),(210,279801652587471650594130083872),(211,490943492714561614),(219,116010759135380),(221,819750800968704134),(222,572019281593335895),(223,1035923583082487942),(224,1035927981732978822),(232,9335079439124223459476),(235,98410451886118),(237,34156176249234388490338350),(238,123709823836368),(241,508963388110798895),(242,319784162389303300),(243,279256165937225769),(245,9408979012007419863202),(254,1148557008704381118),(255,9335061428573602021549),(256,1148517422460141730),(257,6510313489),(259,76473007717344430653874309),(260,4169396558455429054545),(261,2029371555881054167044),(262,139103523487844),(263,9076766413716026163220),(264,972877587150962833),(265,102266259734690),(274,269901155030468521481029885972),(275,53330340814865),(277,247614305092953399719025221653),(278,17114554581),(280,138548264181897),(281,8560320698772324827284),(282,131406673617037),(286,1044961022799651021),(289,30239925592079),(291,1040455223410622626),(293,38387453335714109019439118),(295,120410818969748),(296,631425893818047059771398742178),(297,71637304308265030409142420),(300,1157565307403632823),(301,10256777048639016419346),(303,1108003712746020902),(313,8449365452624148897809),(317,8301967174509163298952),(318,414377898989232148),(321,55529297059881),(322,216195324652363781),(325,17531453724441157293981700),(329,860288146155643045),(331,16979460183),(332,120958896709765),(334,56630687965263),(335,609138438975003871658447847592),(341,1751934893556162604),(342,1148557008301646014),(343,917591),(351,122105234464770586342391812),(357,9408979014756534509774),(359,104465954168998),(360,15436669071),(363,1107989974287311029),(365,981897982156013608),(371,33539064520726),(374,140195249176628),(375,12349145109),(376,126458200227942),(377,4021840609816753872942),(378,123159665344608),(379,139103255052384),(380,123159664394325),(381,38387564173826530413551648),(382,74357239932043543249559685),(383,1108012516356276431),(384,1108009767241474203),(385,1139532215988371540),(389,105015642783906),(391,1139514621721690274),(392,756685011478978600),(393,103915996954786),(394,9335083925129450070164),(397,9298149904035225960588),(404,7969943788434276630673),(406,1787976884513071108),(407,2069055869756830250668593640701991),(408,77078097870476401913946246),(409,140200551743650),(414,8302025743299115630788),(421,3726634149045950914598),(424,77380587570814084632207522),(425,65289927088805083517845558),(426,950348591616016516),(429,212951378718396210411777220629),(432,140204712968375),(433,76473782489603824013181073),(434,1153051811836035277),(436,11953940565910712549380),(438,4685860351023115575332),(442,116561924366468),(443,5192923331761019356561456697557076),(444,62129789829217),(450,9798992004),(453,59380540940373),(459,117661570228358),(460,62129789444141),(461,279807698028244488926941003820),(471,572019281995743270),(472,224306412503116),(474,923326993851793540),(475,981902380739707084),(476,1148557009174143191),(477,1148557008301678808),(478,1035947775090065607),(479,140754602623159),(480,14905541230838709436460),(481,572019281995743291),(482,846771848037433489),(484,508959540692861009),(485,25691813727839492241530886),(486,572019281593229374),(490,9408884439714182652111),(495,8412688192243149996164),(498,130307229155533),(499,9335043394382272471188),(500,626464158473250091408106291333),(504,1139540463131001020),(507,116560447070262),(509,117661972742198),(510,55531914567716),(514,131406136795343),(519,69825498677327),(521,3726656680788855595061),(525,508967237811183693),(528,8302025743842159738921),(531,727939572995847766944275300358),(537,95119098388615),(543,125901665017873),(548,454896551404675113),(558,8449626720234194182292),(560,7305671850596181803143),(564,4021840609816753848364),(565,1044962119492493487),(569,252556392699817353217094893574),(571,1031448572636569773),(572,14497276102),(574,38085258954455229361668140),(575,123155302629472),(577,8781690635959162945719),(582,15101239492),(585,247617327813474943094565208134),(586,441403896880578610),(587,88255274563521079140515880),(590,26391030841351),(599,1148557006959247508),(608,123709555318929),(617,123709555384528),(618,463901001746030614),(620,6241755206),(631,9335178530961349091516),(637,25995041347460474903633926),(640,963869836059918422),(643,963850594338021462),(645,963863238788849750),(647,14905424104259827433478),(650,69826370789398),(659,10773348932546904498180),(665,932341889620869256),(672,1071984270166769830),(674,125906229469331),(680,25692736060536827769069572),(681,191321466445903),(682,1040457421158785193),(687,3542202753600629358668),(693,8449626711987857039533),(695,62125158744100),(696,138554371571901),(705,1144033066903814270),(706,6789226038336976109631),(707,139647976980564),(711,7315234848),(712,15101239432),(713,29140346839060),(714,139654017433774),(715,572019282331172911),(716,135255031472307),(748,4649079440771954163756),(752,4990044759108813277451255473561640),(756,508959540827103280),(768,1139534415615606868),(775,4685968447312394502206),(778,69826572509201),(780,140754603065534),(781,138553766617157),(787,311994743623349231121865490508),(789,216055242866692),(790,218254266122244),(791,2089147),(792,213858904293420),(793,222652312633348),(794,3318039),(795,224851335888900),(797,1040450275608510599),(802,1008923978503749768),(805,945858736420978835),(807,14315123785353289572356),(810,3252503),(812,1153060608666992819),(814,139103321890985),(815,127005875388591),(818,62128917299217),(820,140204511649967),(821,1107986675685302420),(822,3318049),(823,463924641380319239),(825,3219749),(826,3252517),(828,3350821),(829,140204712927394),(834,3350823),(835,216057927548972),(836,213861052039244),(837,217707194990636),(838,216060075294796),(839,222105241501740),(840,224854020571180),(841,432396697558696012),(842,274751466596843564),(843,1148557008301310114),(844,495452588557656105),(846,139100905914530),(847,53332018872397),(848,3318085),(850,3252551),(851,3285319),(852,3318087),(854,222657145061452),(855,218259904036963),(856,217709342736460),(857,224307217989731),(859,88255274419400942389723140),(860,572024229395554372),(861,114358941220999),(862,12027736550504988786756),(864,62126098341920),(865,3318109),(870,3318111),(873,3726679202636424126496),(874,1837537925454839866),(875,139100570427556),(877,9445872502353861918882),(879,756685010740740136),(880,9298203974172413624516),(881,1794190),(885,968375087236694163),(887,34088954470432),(888,9445881522749001400482),(889,572010482681323537),(891,1143994578694602878),(892,8560329705974398378119),(894,819735405523927094),(896,139654017433791),(897,16913187028),(898,13691838654),(908,981897982156128310),(914,139652204838999),(916,139652339761278),(918,9335160511064878801074),(919,8707894651364148945029),(920,14362214485),(922,118211594469559),(924,9408974522152426143934),(925,127008962437301),(926,55531042119757),(928,454893802491289620),(929,117659019157544),(930,1837521980522930254),(931,117661972627496),(932,59380406648917),(933,69827243204646),(934,140754468642997),(936,1802387),(940,486444289657053225),(946,1148557009711014050),(951,454900949786730537),(957,127008694264015),(961,18135842856281024290144260),(967,76473265944723366846775390),(971,18135842856281025699545094),(973,9371909859826039488560),(974,101165003055239),(975,508962289739964421),(976,32989040254996),(977,9408668240540568223906),(979,140752589643984),(984,140200551833772),(991,981897982155833478),(997,9076766467049387384998),(1002,53330475032593),(1006,69827176546359),(1010,6457121613859492298888),(1011,113263389139078),(1016,56631157776466),(1017,56630687752199),(1018,302088200883787143912926838834),(1019,70126220964851420994281604),(1022,69825297276990),(1023,139650191990926),(1025,53332018831392),(1026,314454301432251563378183651334),(1028,70126220757660545743331415),(1029,572024230469492798),(1031,1139534412930777228),(1032,69825297047574),(1034,1130524467246309524),(1035,34088551882774),(1036,139103657705574),(1037,1144019320726470803),(1038,139103657795686),(1039,140202229817554),(1041,1013430876733325493),(1042,9335178530960543432866),(1044,9335043388884110295188),(1045,29140078297108),(1046,140200082071718),(1047,55531511914532),(1048,140200082071730),(1049,30240126828564),(1050,92364815892520),(1051,120960709206197),(1052,1153061709319864508),(1053,118209782120595),(1054,69827176415287),(1055,1040449722765156487),(1056,1148557008301686972),(1057,828761848916770978),(1058,572024230469156911),(1059,12349513864),(1060,30240126607365),(1061,1139548159443697773),(1062,9261310487120478986302),(1067,9335178526562497036436),(1068,3320765255823988736044),(1069,77380586962747861326274601),(1070,139100570427539),(1073,9335043388883439091857),(1074,9408979015306290364578),(1075,76473782453516195873660961),(1076,140754468692149),(1077,9999908916),(1078,1139529467276443796),(1079,101708449873960),(1082,69822679744544),(1083,3099291723202411151364),(1084,115460667506835),(1085,50583239294981),(1086,14295687315),(1087,76473782494107423305220258),(1088,16980041909),(1089,9445872501804106219668),(1091,56631627382820),(1092,8560320698774942154901),(1093,9335079445719279796372),(1094,9445881518895878471842),(1095,116010826260646),(1097,140200081907766),(1099,46733808001044),(1101,572019281996005438),(1102,1153060609606820021),(1107,69822679760934),(1109,201766424133708),(1110,33854018585810625662386222),(1111,13221101638),(1112,1153061709319946478),(1113,3136320334185749331972),(1114,255032272667680624427061526532),(1116,32989040255012),(1118,572010484829143110),(1120,16980336855),(1121,9335097462319832735908),(1122,34088551882790),(1123,77380587633858430155210914),(1124,139650191966350),(1129,9076816018191838306487),(1130,454892702644117542),(1133,69822679785510),(1135,98417364082708),(1136,454917442998018089),(1139,9335115471767049961634),(1142,55531511914578),(1145,1026920776303419446),(1147,1144039658134085701),(1148,81919790981188),(1149,846777897297813668),(1151,508960088904769543),(1152,279805279438555332391464910852),(1153,62128917102660),(1155,55531042111558),(1156,74355727132368819156926515),(1158,140202498285778),(1160,8560320698774472466596),(1161,508962286787174438),(1162,382843355278901268),(1163,138545847730217),(1164,9335097462319832473764),(1165,69825297104947),(1169,8560320698775009263749),(1171,120960574783635),(1176,8265069183311872639112),(1177,114358941237381),(1179,12751888526),(1180,77380587552798587014054061),(1181,118761685950647),(1183,4649007398023202455628),(1184,113260906021007),(1186,1013430876934627527),(1189,60480052420678),(1191,9445872477612233072813),(1192,62127104729096),(1194,936844941103079560),(1195,572024230469492830),(1196,990895283725566097),(1198,1108005919353659590),(1199,60480052510807),(1204,38387490413869084560539692),(1206,1148555360443424943),(1207,118757189099655),(1208,454892702778163205),(1209,972878686729945221),(1210,1139542110183596194),(1211,9076870067985173766183),(1214,140754468741336),(1215,62126970511368),(1216,62126970707985),(1219,1148557008704381135),(1224,572013783833829438),(1225,1035944471051493460),(1227,56630687973398),(1228,9076843046387410083975),(1229,1022420481855627428),(1231,69826572550191),(1239,135252212621487),(1240,34088887328785),(1241,6789226047683496304734),(1242,572019282331623472),(1243,1148555360443285615),(1245,4685981953712290521136),(1246,12349530287),(1247,47832917008403),(1248,9408979013656687059092),(1251,30829748465705265861550086),(1252,9335065929974743187604),(1254,1148557009711120609),(1255,1130533264211607716),(1257,1013429776952729733),(1259,463901001544704022),(1260,252558206272996199300352745478),(1264,860283745827127432),(1265,62128917086216),(1266,508960089911697440),(1267,56826302738913760392159300),(1268,382843355748802580),(1269,1153061709319946430),(1270,9335178522163913654445),(1271,69825498669118),(1272,1837530776884428881),(1273,1148555360443424958),(1275,572019281995890729),(1276,572019281996062807),(1278,140754603188407),(1279,62126433837088),(1281,33539064520742),(1282,968371786755506323),(1283,14429888659),(1284,4021840617514677665836),(1286,53332421550148),(1287,572010485097603104),(1288,1153061709319692478),(1290,130307430523052),(1292,76473782309401008938549280),(1293,9408915964910768808070),(1294,12751872135),(1295,418884249006489676),(1298,1139548160517644476),(1299,463924642386993193),(1300,9445881522749269713084),(1303,67627347927078),(1307,130299712094288),(1308,1148555360443613374),(1309,62129789739056),(1310,572013783833829431),(1312,3136216737647807332357),(1313,1148555359906619582),(1315,69827176046639),(1316,1148557008704381090),(1318,4132561614353581309996),(1320,515036255277526834930159779856),(1322,1153061709319946423),(1323,463909248687333417),(1324,140202162667718),(1326,454910295165706260),(1327,60480052568151),(1328,3542180232853445001236),(1332,56631426277455),(1333,105007051849766),(1334,59380540940356),(1335,55531578957860),(1336,968378385771675814),(1337,77380587498732848476881044),(1338,4132561606655657517102),(1340,8523595835),(1341,140204712927420),(1343,12684083232),(1348,108312969494662),(1353,2751758353),(1355,14497275975),(1359,1148522370866495654),(1360,33854018585804027250196524),(1361,179776191578188),(1363,222105241526313),(1364,69822142816288),(1365,121510397911126),(1368,50583642480708),(1370,105011884048467),(1372,9445881440273816805417),(1373,441397847418920998),(1374,1824027674583752780),(1375,1783495277937418316),(1376,12913288357382778961998),(1377,14942299595603071041604),(1378,123159329734855),(1381,131407143362742),(1382,135254360342599),(1383,1044962121572991142),(1384,110621361574200783258705973),(1385,508950742452011053),(1386,815244450481340432),(1388,1040450275608117380),(1389,990904630581035153),(1390,792713258406576263),(1391,53331616104480),(1393,463924644199129120),(1394,56628540227631),(1396,572008833883758630),(1398,88255311515560969450618884),(1402,508967237542346769),(1404,7584186385),(1406,619044376919488645341228990619),(1408,2400521),(1409,55531042029576),(1410,135255031472338),(1412,130298906689604),(1413,62128917299232),(1416,62129655521297),(1417,118759605018759),(1418,62129319985231),(1420,14026326084),(1421,9335178527112722612397),(1424,6936804533558808641621),(1425,62128917299292),(1426,12348203017),(1427,92368977051688),(1428,1062977070912282788),(1429,12349218949),(1431,62128916897829),(1432,572019281391935567),(1433,55531511914516),(1434,52232909922324),(1436,1153060608667181244),(1438,549493036112338997),(1440,2324537475457372700676),(1441,13893091503),(1442,222105577119788),(1443,17114521813),(1445,9076870068535266394247),(1449,62129185644621),(1450,141304358772848),(1452,120960776110213),(1453,101166412365969),(1455,118761685901447),(1456,81917643235378),(1457,1108003719927685255),(1458,139102718173394),(1459,16980304085),(1460,1153060607593439420),(1462,16846094551),(1464,140202431144134),(1466,69823015346224),(1467,1153061706366836926),(1470,990904630581084305),(1472,69822679760918),(1473,69822679785494),(1474,7584202769),(1475,135254628827351),(1476,62129789599785),(1477,62128917037073),(1478,1107986675685179539),(1479,130299711848496),(1480,32989308690452),(1481,140200014921894),(1482,140201894011046),(1483,1153061709118554327),(1485,140204511707319),(1486,140204511641783),(1488,1148557009039925461),(1492,5132068671379934140420398895186082),(1497,117661570228367),(1502,981901280825409620),(1503,234198726703366148),(1504,10000318548),(1505,53330877685777),(1506,1126020867820241083),(1509,1837528577726980174),(1511,71335183677961894102401192),(1512,1842018980395655174),(1516,9445872513899338105005),(1517,1008923978503749780),(1518,247606748421128088847904817158),(1520,15101255878),(1523,16040902799),(1524,139104060399804),(1525,77380661434351571055337634),(1526,56631426146372),(1530,9335097462319832539309),(1532,8781695141208258961583),(1533,222105442885678),(1534,1139548152262303761),(1535,140754602672239),(1536,2250741493062791380996),(1537,138005219827910),(1540,4169419054460850004009),(1542,38085295888482371839295534),(1543,1153060609606852813),(1546,1130504673821712478),(1550,13355786320),(1552,224854221955118),(1553,1139532215988297893),(1554,26391030702085),(1556,9408884439712303276198),(1557,9664471121),(1558,9445872502354197463202),(1559,13429734144349726933060),(1560,9408884439714383716527),(1561,1139548160517742780),(1563,62127776063527),(1564,34156213138218936416452684),(1565,279804977871408416812245041188),(1569,140199410892962),(1570,140204712927415),(1573,30829305680793252013326340),(1575,636377653311096785366848798888),(1576,34156250045217882449068076),(1578,8412679160296561352741),(1581,138001461469350),(1582,17531416839961858464342022),(1583,572017632325853246),(1584,1008926177124515936),(1586,972895729361543334),(1588,463926292795285545),(1589,118761685926071),(1590,118761685704851),(1591,454892702778335252),(1592,1153060608667254963),(1594,118761685418119),(1596,7969961827022981349508),(1600,100616857993361),(1603,234199826416320516),(1604,1783478785128718412),(1607,25692551701197325070286852),(1608,1153060608667295932),(1609,55528894382125),(1610,55531042127892),(1611,9076870067985174806567),(1613,414377900465774601),(1615,454892702644117512),(1616,1794238),(1617,118757189099653),(1618,463904850171043881),(1619,463901001410486280),(1622,454910295165779973),(1626,572019281996005414),(1627,108862792409223),(1628,116562259910788),(1631,51682885427219),(1632,9445872501254350430382),(1633,1153060608063275196),(1634,1026899886589354017),(1635,117109934948499),(1640,1013430876934627473),(1641,16510542037),(1643,34088820334630),(1645,127005942538412),(1646,572013782222954537),(1647,572019281995948094),(1648,179771359150084),(1650,463926292661051433),(1653,62129655373895),(1655,123709353820308),(1658,1013430876867567824),(1660,29140078370836),(1661,454917444138770437),(1662,53331481591816),(1664,8523726907),(1666,549493036112338963),(1667,15053115172981817532478),(1670,62129655382057),(1671,62126568210473),(1672,891803995416363143),(1675,572019281391763503),(1676,69825297080375),(1677,62126568210477),(1678,508967236401504301),(1679,62129789599789),(1680,13893091473),(1682,68010121088617062100770900),(1683,432396697558696005),(1686,995392284404072584),(1688,30829748429675369062522886),(1689,6375989316),(1691,123709488275639),(1692,222109872152620),(1693,113262449713296),(1694,572019281995808830),(1695,1639370194458222636),(1696,62127776047141),(1698,378313914779222020),(1701,30240126902292),(1702,382836208453361669),(1712,66498742345049960996716628),(1719,571987392802971689),(1722,936828446482432135),(1724,74357461319989074437668999),(1725,92368641335345)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa04162835b0585 0xc94191847c86b7 0xb1410582c886df 0x31bc0cb83ca8417) (w 0xc1c18488d51812 0x5421b9c2710502 0x56c1db4151896e 0x12dc0098019003a)) (q (w 0x279c01d40138976 0xdf611d834682b7 0x5121e5c35d0eb5 0xf121ecc0890676) (w 0x4441ec82010626 0x1e410043c581ae 0x94a099c3d90266 0x1efa129c5c308b6))) (q (q (w 0x157a00ec01d0032 0x162c45843e38baa 0x100e50186948803 0x102625984c70039) (w 0x362205c3071a61 0x6642b740d98972 0xaae18f82aa888f 0x30e222dc4431789)) (q (w 0x107c20784e70996 0x384242810488df 0x11d61e382da88e3 0x7a24dc4450dbd) (w 0x1e4050809b00a6 0x2c41a401f85a2 0x3b6076803a893f 0xea256c0df0075)))) (q (q (q (w 0x2143f342918522 0x34840a181470982 0x15f4523859e8963 0x13064dd834c896b) (w 0x1eba28cc21f1369 0x1ea4295c0b919be 0x10ac5de88c10a5b 0xc7426e8cd109e6)) (q (w 0x14be25f87b70f66 0x1ecc26e829b0a55 0x4da295c7b70f52 0x14c601d831710d6) (w 0x23043d3861f0a56 0x14ae25f831d022a 0x1ec01d886b101d 0x1374243852c8aaf))) (q (q (w 0x1edc14d87b3063a 0x19c13d452d8c3e 0x1ccc06f88631ac2 0x2ef40458317097e) (w 0x37e296803b0aae 0x13da296c42b1a49 0x12fc50e852b01be 0x155c371852c8aaf)) (q (w 0x47c2964557810a 0x14ac0a144f189e2 0x72295c4f1022a 0x224045869d16fa) (w 0xfa400e4145828a 0x22404588630426 0x4441c2893300ee 0x14ac06f81450226))))) (q (q (q (q (w 0x12fc27b85570e66 0x45429840df89e2 0x12fc06f84f30a5a 0xa6c29784b0822b) (w 0x37c27a861f022a 0x5dc01d40df897e 0x516158803a822b 0xea0bbc2b50075)) (q (w 0xacc01d42b185ae 0xad615b803a8567 0xea15bc2b90075 0x35c01d40e981d2) (w 0xae6170803a81af 0xea0bec17d0075 0xa3401d42d785ba 0xa3e147803a851b))) (q (q (w 0xea16ec30d0075 0x61401d417f82fe 0x6260c4803a830b 0x62a170c29b05c5) (w 0xc5c01d418b8536 0xc3647d803a85c7 0xea18bc66b0075 0x253c01d43138626)) (q (w 0xc3e187803a87d3 0xea258c9730075 0x281c01d44f19336 0x14be539803a8a57) (w 0xea298c89d0075 0x53c01d45579046 0x158e41b803a829f 0xea2a2c5450075)))) (q (q (q (w 0x1d3401d456d90d2 0x15e64d7803a8adf 0xea2edc8810075 0x80401d45558aaa) (w 0x178e32e803a8403 0xea1f3c3e70075 0x2b5401d45e79382 0x17ce421803a8be3)) (q (w 0xea301c6d70075 0xa6c5e746099116 0x18a65fa803a8c27 0x2e231cc85d0075) (w 0xa6c62740b98536 0x1906423803a8c7f 0xea18dc29b0635 0x15ac01d46438e5e))) (q (q (w 0x81e103803a8ad7 0xea324c7f70075 0x1cec01d4315862a 0x53614d814c8c9b) (w 0xea328c80f0075 0xa6c57e400d801a 0x1f603e803a8caf 0x46a280c5010075)) (q (w 0x6dc01d411b8536 0x84614d8210836f 0xea14dcb210075 0x4cc01d43c5878a) (w 0xee129803a8267 0x94e1b3889712e1 0xaa21b3c487170d 0xe9a32dc0cb1482)))))) (q (q (q (q (q (w 0x2f2a32ec1cd12ee 0x49c30c46619842 0xdf2093c5c70c3a 0x17121bec34b168a) (w 0x8022e2c5e5051e 0xad2331c31312b2 0xc4a16ec28f05ba 0x18ca099c13307b2)) (q (w 0xac21ecc28b093a 0x441a942b185ae 0xc940fe87b686a7 0xae415b41fd863a) (w 0x1664538466b81d2 0x11dc05045998ba2 0x46e243811a8143 0x141a23bc1b718d5))) (q (q (w 0x19de082810901a2 0xed606e80d10769 0x115422c83d10061 0xf4621f87c08063) (w 0x41c5ee83091a61 0x19fe0cc88da820f 0x1f0a340c67b0f89 0xf7a34dc3051922)) (q (w 0xaac32746b58882 0x32c1ad88b90c9f 0xb8c25682b28d7f 0x91412488c48d93) (w 0x926133859f048b 0x1902367c291198d 0x1e722a2c5450a16 0x9c43e046d7895a)))) (q (q (q (w 0x5dc0af81cf0db3 0x40402e85070522 0x1402371c5450eba 0x1c42280c6e30dae) (w 0x15143ae850107a2 0x13414480f68a03 0x66452b88a70592 0xc943458aa10caa)) (q (w 0x151625c87ce809b 0xbda0f1c26703c5 0x252c2364655896e 0xe2626685770712) (w 0x75a36bc0490c6d 0x88c68882b50322 0x348404d83ff063a 0x22c36f80670d76))) (q (q (w 0x2cac3ce86de83af 0x88e088833905c2 0x1da21ffc4c315b5 0x127e24f875d16ce) (w 0x29c462e816b0519 0xc7405f8325009e 0x4b40c882410b4e 0x32d453c89570c1a)) (q (w 0x4b63ae85750bfa 0x9b4151821f0b39 0x107c61b416b8612 0x167411083468483) (w 0x2c09644c384da 0x3202096c49f0eb6 0x4b43b346e38632 0x28e40568332825b))))) (q (q (q (q (w 0x1c8c3b485dd015b 0x2c3ae85c909ba 0x1dac24f875b0a4a 0x172437846ed825a) (w 0x127c39187470c3e 0x8f42df881e8deb 0x1d7c24384f30a9a 0x1494096876b0dda)) (q (w 0xd9c1de84788df7 0x149437d848709e6 0x1d7c096876b0b92 0x127c3ad87430dda) (w 0xd9e1938d16825b 0x1bb603b80e90275 0x1e3c2e9857b0fe9 0x85c45c46fb8bf2))) (q (q (w 0x34c40548d4a8dff 0x29e4192804b020e 0xa0440888a706ce 0x22e46a086be8e13) (w 0x2c2c20f88670f42 0x1dac2ee86f50ebe 0x1d9c00585050e12 0x4b43b4849f0eb6)) (q (w 0x159c2f086de8e13 0x23041f8829910c6 0x1c1c17184ad0a56 0x140c39184dd0106) (w 0x1d8c24f87470b9a 0x1a322f0c769025a 0x151c33e838f08ea 0x15ec0c881a3170e)))) (q (q (q (w 0x2ba402585d50ae6 0x20441b3883d0c1a 0x1bd4243876b017e 0xaec38485e10ebe) (w 0x1d9c3a385cd0a06 0x1da40968763093e 0x21641828d1a88eb 0x246c3fe857b0df6)) (q (w 0x8f22f0c3670c1a 0xc742cc84f30a72 0x2e1c3bd82db0a06 0x178211ec5cd090e) (w 0x2f8229cc60b0baa 0xf1c2b38539047a 0x1dac5c382db14f2 0x141437a84870ef6))) (q (q (w 0x1d5c3b487670b9a 0x4b43b1874708ea 0x1b8c1f8412d893e 0x14e62b48c80847b) (w 0x1d7c0418707047a 0x1d5c3b48723025a 0x28ec2b0412d88ea 0x1a2450486dd0436)) (q (w 0x147401f8375078e 0x11d628285590a36 0x1d9a2b0c7511511 0x127c265847506f2) (w 0x15cc09684d10a06 0xfc431f830e8b33 0x1d9c20f859b0ab2 0x16643b5858d0de2))))))) (q (q (q (q (q (q (w 0x173428187230ae6 0xfc22ccc76909ba 0x84c32685690c7e 0xcc40938255053e) (w 0x2d2c391876b0de2 0x147214fc5030a7e 0x140c5a5851b0ac2 0x1d5a198c5cd0b32)) (q (w 0x84c3028bf90586 0x177c22d837904fe 0x159c16d87670e5a 0xa7c19885590ad2) (w 0x14f429f838f0322 0x1c8c26e87690b32 0xa7e2e68503025a 0xb6c396827f114d))) (q (q (w 0x1da42e685030ace 0x1dac05b86688663 0x6ec3af85cd0662 0xb6a05bc1910eae) (w 0x15a42b3821311a6 0xcc62e685030e46 0x1da222dc4110b35 0xa7c05b8bf90662)) (q (w 0x14f41c7853f1696 0x294205bc5cd0a06 0xe8c1d2842300ba 0x6ec12682570ece) (w 0x14f41bd853f1696 0xfc5448cb9031e 0x146c28e83570072 0xa7c3af849f016e)))) (q (q (q (w 0xfe2e685031696 0x184a05bc48718d5 0x1034102859b0ab2 0x1c1c66884f30b2a) (w 0x1bd43b38487170a 0xa7c3af85030ed2 0x2c6201fc03f0ae6 0x62428f84f306ae)) (q (w 0x121c23c8ad906f6 0x1c8c14f875f007e 0x274c279403f8a06 0x1c8c2438ad912ba) (w 0x32dc36f418f8b9a 0x6ee10985c5088a 0x10b41eb86430ad6 0xa7e2ac876b0e46))) (q (q (w 0x156429081850375 0x63c3af841f0b36 0x1d9c2b98b850e0e 0x14d429b876b0b1a) (w 0xfc39185030b9a 0xd5c0aa810e8377 0x28ec131841f0376 0x2e14383818f0ebe)) (q (w 0x127c01f87670a6a 0xe4052410f8ae6 0x43c0c4806d0a42 0x28ec14f855904c6) (w 0x63c3af841f0b36 0x127c2b98b850e0e 0x1dac2c6858b0ece 0x173401f85350a6e))))) (q (q (q (q (w 0x12b4331406d8a06 0x1c8c26e81270676 0x3a4651410f8ed6 0x43c3af848715b2) (w 0xc74093410f8e46 0x10ba0ddc4dd1716 0x2b64279838f0c86 0x6ec3af848717c2)) (q (w 0x35ec21185a10ab2 0x1c8c036810f0e0e 0x1b63b587670a06 0x15cc0dd82470ebd) (w 0x1dac3b38723170a 0xe545938104821f 0x6920c7c18f090e 0x1564360859b07f2))) (q (q (w 0x10c42fc88670d3e 0xc1424087690b76 0x2c9c59a87a1072a 0x127c3ad85cd018e) (w 0x126c24041bb883e 0x1e740808c1d1656 0x1d9c20f85cd0376 0x43c383818f0ebe)) (q (w 0x1d5c096806d05c2 0x43e18e835a80db 0x63e3b485dd04a1 0x63a0ddc6f50ed1) (w 0xce40a9418f8e46 0x1dac0c7806c82a7 0x2db4433876880db 0x13043028487068e)))) (q (q (q (w 0x1c1c6bd8423170a 0x121c17e8ad8831f 0x4b4391818f0b9a 0x1c1a0c7c06d0ece) (w 0x6d46408c5b17fa 0x1da436d8205066a 0x1c8c0c7875f0c46 0x63e03685fd0ece)) (q (w 0x159c24382e307e1 0xe3c10382db18f2 0x6443968547072a 0xb14164857304fe) (w 0x140c39185151706 0x63c05f87570b9a 0x14ba14fc06d0bfa 0xb8c25685fb0a2e))) (q (q (w 0x81a17ec5fd0c46 0x11e456c8b87071e 0x140c39182fd090e 0xfe036803f0b9a) (w 0x15642e98c330c45 0x8e44cf88450db6 0x14145ee8107060a 0x15944cf41078bfa)) (q (w 0xc1c69883590dce 0x1e846a584570cf2 0xc05484370d6e 0x236c140804b020e) (w 0x1c8c3b4829f007e 0x1d6c3b385250a0a 0x63c05f8757093e 0x341201fc06d0bfa)))))) (q (q (q (q (q (w 0x1a8c35e406d886e 0x25c1c38064820f 0x11644f183a30046 0x12941ac88030c7a) (w 0x28ec10d8c390d0e 0x107c26584d106f2 0x1d8c2ba849f0eb6 0x166c10d8686812f)) (q (w 0x135c20c86c70b3e 0x63e2ba84670abe 0x166a10dc40d03b9 0xeb410d859f05e6) (w 0x25c3af8575031e 0xfc3b18505025a 0x166c2ac851a812f 0x29a4208835709fa))) (q (q (w 0x4b42a680971a66 0x25e01f87630aea 0x4b619083c30ec5 0x63e25a8c37145d) (w 0xa7e3b18575083e 0x86c0c7c575031d 0x25c14f875f0ec6 0xe8a04bc03f025a)) (q (w 0xd22096c359082e 0x25c3b3421b8dde 0xa7e0c88a70812f 0xbce523823b145d) (w 0xbf61f78d1d025d 0x128c198c4a5127d 0x172405643a589da 0xfc3b485dd09ba)))) (q (q (q (w 0xfe39180970ed6 0x1dac01f81bb0ebd 0x127c3ad8743012e 0x25e25f8768807f) (w 0x12c40b40ad807e 0x2b1424041bb918a 0x75c18a89330b86 0x25b409982010252)) (q (w 0x1c1c3ab808b0a56 0x13b40a484ad0bb6 0x17242ee84a10e46 0x12cc26382db05c6) (w 0x1d6c005875d007e 0x1da43b3841f093e 0x88a099c0ad0ebe 0x22c0a38141024a))) (q (q (w 0xb6c25082030e0e 0xfc09984b3098e 0x4ce3b480ad0ebe 0x4b42d985bf1599) (w 0x15d42cd846f08ea 0x2c3ae87630a9a 0x128428284e70996 0x4cc3b5841f007e)) (q (w 0x127c3ad80ad0ebe 0x1240658ce083af 0x11644f186bd086e 0x107c1ac869f025a) (w 0x1a742b48b388447 0x6d407a87350c46 0x151c0c888c50eae 0x88c23785730c0a))))) (q (q (q (q (w 0x1494281838f0b9a 0x1c8c20f84e703ae 0x2b43af84a10a0a 0x127c3ad800b0eba) (w 0xb6c1f581330ed6 0x1da401f84b3098e 0xeb603a80d283af 0x27820ebc1d70ecd)) (q (w 0x50446481290622 0x1c1c295808b028e 0x2c3ae84a10406 0x1d6c056875f03ae) (w 0x131c16d8133093e 0x176c3b4803f0966 0xad201fc1d70ed2 0xdec58140ad91f2))) (q (q (w 0x41e34681068267 0x16840ebc41f0791 0xb6e2ae826d0e92 0x1a2c64a80750bb5) (w 0xd9c59880bf0092 0x340430683a90746 0xf2c2bd84111a66 0xfc3b087690bfa)) (q (w 0x181a05fc49f0eb6 0x76c2ea8ab1091e 0x34042cd859f04d2 0x2bb406486368623) (w 0xff42868025002a 0x1aac29e867309fa 0x1d8c35e85cd0d46 0xdec18885730aea)))) (q (q (q (w 0x1d6c1d483a30092 0xfc3b08467093e 0x1d7c04b81dc8623 0x2fc188840d083e) (w 0x1d8424f854f0796 0x21bc3014097807e 0x123c0af816d107a 0xb6c3a485130baa)) (q (w 0xf2c3b480970aba 0xfc3b0849f0eb6 0xa421b8bbe812f 0x23b441783a30092) (w 0x128420f89e31666 0xb8c61985f90ebe 0x1d8424f83cb0eb6 0x20c03240bf807e))) (q (q (w 0x18ac358863d1a66 0x167a0b6c0c900ea 0x27a41fa8adf068a 0x5b420f83a3002a) (w 0x17ea0eec55b141a 0x187c1dc82ad12ea 0x1240ee42db897e 0x94a0eec41f0746)) (q (w 0x278c0ee82538196 0x177405f82db0ebe 0xf2c39185590ed2 0xfc3b0849f0eb6) (w 0x5b205fc0970ed6 0x278c25283a30092 0x1d7a0b6c41f141a 0x1c8c3b4816d1492)))))))) (q (q (q (q (q (q (q (w 0x1d8c3a480970ed6 0x16a464a80290716 0xf2c05f85130a1a 0xfc3b0849f0eb6) (w 0xb6c2f3876885b7 0x16a42508c95018e 0x1dac05f850d0e92 0x127c1e5875b012e)) (q (w 0xfe3b3803f0ec2 0x174c2d18b090bf1 0x29342d186b8812f 0x2c0a05fc5130a22) (w 0x2bb40008025071a 0xec434686790d46 0x62d483fd086a 0xb6e1d483ed1605))) (q (q (w 0xfe24f803f0e8d 0x13da009c4ab0025 0xd942fd431196ee 0xf6434743658976) (w 0xf0e06f870e871b 0xd5c1ae848d0f51 0x12242dd886c8793 0xc143d480e1144a)) (q (w 0xf2e2ac82a5002a 0x98c285854b03e9 0x2e844e4879b0882 0xc7c1ad41f58912) (w 0x7d43d480750d16 0x31c45a82a10322 0x15640af816f0796 0xf24536888717da)))) (q (q (q (w 0x149427f8ae50cde 0x178c1408c930576 0x13c58141f5841a 0x236c340404f808e) (w 0xc8c1ad43cb8e6e 0x3241e5804f1896 0x6ec69843cb84a6 0xf660dd8c4a87af)) (q (w 0xa0400280a908e5 0x11042858102800b 0xf2c3d484891392 0x117a1e5c1c3018e) (w 0x12fc24480e103a2 0x1f041e0872883a3 0x129c30f8d330d86 0x15641e9869b0d26))) (q (q (w 0x11642d484350a1a 0xc1c0e887a9192a 0xf241e582a5060a 0x178c1408c9309ba) (w 0x265a0fac1f5041a 0x4d609a82c10876 0x1fcc09a89bf1a89 0x4fc319837c8583)) (q (w 0x206400281fd0376 0x22e41a5816f0582 0x3c1408c930f42 0xd9400e416f8016) (w 0xb0630f811f130e 0xd2e00584dd0172 0x297c42089930e51 0xc1425f834b1032))))) (q (q (q (q (w 0x7d4005800f02de 0x5be0e185e3041a 0x5bc0fac4ad0c11 0xd2c33d80b88697) (w 0x4426e8c691032 0xd2e0b7820d007e 0xc1c5378a750719 0x1d6403180c906e6)) (q (w 0x324c224841304a6 0xfc1408c5514ba 0xd2c3d481f506ba 0x742031c16f041a) (w 0x54430f879b060a 0x18c244800f0db2 0x18e0b7803f0576 0x546005843f0f65))) (q (q (w 0x37e007800b01bd 0x18c06f81510e1d 0x192206fc00b001e 0x54605c817f0cd6) (w 0x7f41a383050582 0x2c00784dd0a92 0x20e42b4815682df 0x34f40abc7290c3e)) (q (w 0xe0c1a383050f66 0x37c01f816f1032 0x746007800b00c6 0x1ca42b9861f0c31) (w 0x7d618e8325031a 0x5bc40c838303a2 0x37c01f800f00c6 0x261c300837683a3)))) (q (q (q (w 0xeda160c5dd023e 0xe401a811f013e 0x5fc2aa86491186 0x9d438782c10172) (w 0x137428185490f66 0x27e131800b001e 0x53a160c28117b9 0x2d6c29680a3010a)) (q (w 0x1ecc13a870f0be2 0x1fcc08f82c10572 0x3c282809f1032 0xd0c4df834504c6) (w 0x18c06f803f03a2 0xae40fd411f8016 0x19240bf8555006a 0x337c40c85490172))) (q (q (w 0x47c30f87b30f6e 0x13740e882630686 0x18c06f803f001e 0xc140a840358016) (w 0x5bc04f83490c3e 0x3c26e854903fa 0x3c0fa409f8016 0x1ecc66f8156823f)) (q (w 0xe0c08f8349060a 0xfc01a809f1032 0x2c031800f01be 0x17d450a85f6806b) (w 0x37e0e18272813f 0x47e0d9833514e1 0xea41d180230dad 0x8c0248bbe829f)))))) (q (q (q (q (q (w 0x28120a8c3a90746 0x12c64341578222 0x169c2d288a708ae 0x150a0b7c5150fba) (w 0x1c420e8c53f1436 0x1f920fac70f0016 0x18c3c341fd8112 0x140416b878684e7)) (q (w 0x7ee0fd803e8583 0xfa1a5c5c10565 0xa440bb417f82fe 0x2784109417781ae) (w 0xdce25683e686cb 0x1edc3d989931475 0xace2de82b286ef 0x33ba035c06b007d))) (q (q (w 0x7dc01f437d81c2 0xcbe19788c483ef 0x297422784130edd 0x2e5a1e0c85b06ba) (w 0x9ac34843c98bba 0x30841a4834f0642 0xc9c42243cb9552 0x68601481a087cf)) (q (w 0x321f6c8170376 0x177451443ef8bb6 0x1e1c00783fa8827 0xfc43783728877) (w 0xb8c1f885591a1a 0x143c24b437389ba 0x1ab442c867917a2 0xe8c0248ceb0e8a)))) (q (q (q (w 0x8fc25184a513c6 0x107c2d0826d0b36 0x216433c8496889f 0x11be25184a50e8a) (w 0x26c109822907e1 0x121c091811313c2 0x2c4c0a081470242 0x1bf403380850f3a)) (q (w 0x1cac3a882e11656 0x9541c88d1088e7 0x1ec03381470e32 0x218c09d86fd0112) (w 0x11cc17184ad0dda 0xe46460872b0ea2 0xd92239c9cf0bf1 0x51c21981130242))) (q (q (w 0x3841fd83910282 0x44e04280670e56 0x7f44aa807b0779 0x23041c8883f08c2) (w 0x1cac089886300ce 0x7f443141138876 0x1bf403880dd00ee 0x44c21d87510722)) (q (w 0x12cc38c40778e56 0x34a089c077098e 0xc0a090c35b0376 0xdec52b41fd898a) (w 0xd9600a838a8607 0x30bc1a482a108ad 0x29343728b450a26 0x28344018adf0d5a))))) (q (q (q (q (w 0xe461408c9306ba 0x1f21dec5c70801 0x4456c407d85ae 0x236046827a8803) (w 0xbca00dc01b0789 0x171c0e8423f847e 0x9ee40d887883a3 0x1e8a003c165000d)) (q (w 0xbce14682bb1126 0xfa13cc279007d 0x45401f417982f2 0xf162a4803e822b) (w 0xfa0f7c1ef007d 0x7b401f427784ee 0x7660ec803e83db 0xfa038c071007d))) (q (q (w 0x1a401f406f80de 0x5f60be803e80d3 0xfa16fc2df007d 0x7c401f41e183c2) (w 0x7a60f4803e83e3 0xfa0efc1df007d 0x6ac01f41a98352 0x6c60d8803e8357)) (q (w 0xfa0d7c1af007d 0x60401f417b82f6 0x74e0e9803e8303 0xfa0eac1d5007d) (w 0xae401f41ad835a 0x7ce0f9803e8573 0x6fa01fc1f9007d 0x70c0c541bf8386)))) (q (q (q (w 0x7e60e1854e8317 0xb82219c1c30a99 0x5fc28f41c38386 0x146c117818a85c3) (w 0xfac06944618a3e 0x119c01a82f688eb 0x1bc3758384892f 0xb7c16a449b85be)) (q (w 0x57469d449f8ba2 0x1ce2253cb930672 0x2a7c62d85c3016e 0x14ec5f044b58672) (w 0x13062e787390c3a 0x2dc39a853b024d 0xce425a84c10b76 0xcec2c68126896b))) (q (q (w 0x13ac268874489ef 0x2543b7450b89da 0x2560b3835d105e 0x3dc338800302e5) (w 0xc1c18486350c62 0x67c15282a717f6 0xa04161835b058a 0x16ec16884808a1b)) (q (w 0x14462e48a39028e 0x1ac0f08b8d0709 0xcf20f0c2df00de 0x2140df433d887a) (w 0x116e2bb845a837f 0xe120c5c0370315 0x14be084852d80d6 0xb3a29bc02902e5))))))) (q (q (q (q (q (q (w 0xc2468d453b835a 0x230c0bd88e68a93 0x45c325454b8ace 0x15364ff87cc822f) (w 0x15cc2d58a6b1485 0x153e0cc8699144e 0xf1428181811245 0x157e16881468aab)) (q (w 0x2a5c69e456188f2 0x4240e180e88ad7 0x5f415b45958206 0x6bc24d459981d2) (w 0x7ec0e081f68937 0xb54149803e8383 0x161469e403f859e 0xcbc5ee42938aea))) (q (q (w 0x6ec1a389bf15ca 0xcbe191828103ce 0xae016802b1065 0x335a016c2bd0269) (w 0x4d61358aa7168a 0x119c15ec2f70f9d 0x169e0348adc8b0b 0x7201fc03f03ed)) (q (w 0x11da255c4bb0956 0x12ac378407d80fa 0x442e483bd08ef 0x84c0bd89108957) (w 0x18642f2801d0b1a 0x140c00886170306 0x6fe04481be8307 0x98c05182350135)))) (q (q (q (w 0x8d62b98be70b3e 0x5ec03c8279046d 0x1dc19985ef0bd6 0x1e445fe870b0a22) (w 0x18942ee80110f12 0x94c0ee83a88977 0x23cc20f878b14da 0x1e243c287910976)) (q (w 0x15a40bd851c8977 0x1ac03783848b3f 0x96425d878c8b53 0xb7c0f0810884b3) (w 0x42414a85a883c3 0x122c21d82df1062 0x1e2a12cc62504b2 0xdcc0bf84a10536))) (q (q (w 0x1e4420f82e30c06 0xa6e15c87890f0a 0xbcc18781150619 0xbce15c85c90af2) (w 0x14ba06bc0d7062d 0x35c14682b90962 0xa6c17985cb0916 0x189400882590572)) (q (w 0x1c2c038823481af 0x28441e4831d1716 0x8d606b8791083e 0x8d212cc0790a65) (w 0x8d606b85c914aa 0x172411a8a550f11 0x27f421d423581ae 0xefa11ac0d7046a))))) (q (q (q (q (w 0x8d406b879305be 0x11a418387a081af 0x116c17e84ff08a2 0x6945718adf0aee) (w 0x107c58584ed091e 0x6961408ae51006 0x23142868529120d 0x107c1a283411476)) (q (w 0x5b211ac28115ca 0xc74286416d88a2 0x6941c8828d8a22 0xa6e233828115ca) (w 0x23140dd840b0691 0x1b04288831d0a92 0xd9214dc29b0fbe 0x13fc1ae825317da))) (q (q (w 0xd6c1408ae50a1a 0x1f7c1208d3085e7 0x8543d0830705e6 0xccc46281bb06b6) (w 0x119c0088a39063a 0x28e2120c5dd0b92 0xc5e1a4830d863a 0x1b4425483ab09b5)) (q (w 0x123c18b8c210d8a 0x17242338b0b09da 0x17f43d9841f0bba 0x7f45e08d60862f) (w 0x7c0c885331a22 0x9e418c88c500f2 0x1c3c18e833300e2 0x2b9418b81491472)))) (q (q (q (w 0xa0400882410f5e 0x53a120c5dd0b92 0x2b4a18bc0c908a2 0x90406b42198432) (w 0x144408787a08483 0x119c3f587e1046a 0x35c12087b50536 0xc740dd82f2821f)) (q (w 0x1eac3e484670a22 0x7d2087c0d7021e 0x52411a8b610422 0x2c3de87c1034a) (w 0xd3a0d2c2810576 0x20c57c82030cc2 0x107c013814904ea 0x1ecc3d4838915ca))) (q (q (w 0xaf414081a50f5e 0x35e06b810f0916 0x11a41f8831f14fd 0xbf41ae859b0ab2) (w 0x128449f8adf07f2 0x2c2c36084ed091e 0x43e20f800b1006 0xd0c0d2c9b71475)) (q (w 0x8d62ee85c9063a 0x90619981150c05 0x3415c80110a22 0xbf608a85f28537) (w 0x278c3568025057d 0xff42ad8b15141a 0x1eec27f838b06ba 0xa6c3de87c10a02)))))) (q (q (q (q (q (w 0x190214dc00b0572 0x17745fe870f00e2 0xa6c3d982b90f6a 0x172451c429b81ae) (w 0x90415fc5850f72 0x3415c80110bba 0x1c2a06bc0d70536 0x85c35f41138226)) (q (w 0x2c45c87a1069e 0x574650801c8483 0xd9624884948537 0x20ea1b9c281143e) (w 0x42207dc5a901f6 0x16a4243879305be 0x15416543898082 0x121c1c480558c3e))) (q (q (w 0xe2662287028597 0xb2e06b82cb07f6 0x2b9400585050519 0x121c02a428d8502) (w 0x144418e82f280ab 0x1543ec84ff0cde 0xa36140800b051a 0xcec4868311076d)) (q (w 0x12fc6168c0f03d6 0x1c0c30f85dd00c6 0x35c00882cb051a 0xa3640e87e083d7) (w 0x320f5c0d703d6 0x177429842cb80aa 0xae428043118c3e 0xc4618887028717)))) (q (q (q (w 0x7ae0f580d70596 0x1ed2165c38b0f75 0x15606b81eb00aa 0x1ea401a8c450f09) (w 0x7ac02a87b5077f 0xbf4100405581ae 0x2ffc0c640d78572 0x21244f1418d863a)) (q (w 0x9d457a41eb8056 0xff653d870285fb 0x3284205cd210039 0xfe451b83f08923) (w 0x125625084a3127e 0x442e4807d17c1 0xd5c2e080ac80fb 0x1152056c5230a3a))) (q (q (w 0x113c3a444a98542 0x94c4f181dd83ba 0x1e443c4878b11e6 0x113e068838484a7) (w 0x2cac03c81010b4e 0x125427644b180e2 0x83a24ac9e509d6 0x52438a835d0176)) (q (w 0x2ee6158467092a 0x1f5c38d81490721 0x12ec34e80ba8977 0x19a431782130962) (w 0x18942ee85c70bfa 0x25fc592820e8a03 0x84c25887130846 0x1f341ae86690c5e))))) (q (q (q (q (w 0x17742e385010f8e 0xfe41cd44b18c4a 0x1b04120846f060e 0x9064f284eb09da) (w 0x14cc11b83db0859 0x90211bc079014a 0x2d041ad4241998a 0x83c4f180490192)) (q (w 0x119c0f5835d120e 0x4bc18f836e8737 0x9061cd824088df 0x85411b8c2b0976) (w 0x140634e862f0426 0x1402291cc930735 0x14062ee85c70cd2 0xdec297c5bf14b1))) (q (q (w 0x108c13a89070232 0x1a7410982370e26 0x1f341ae86690c5e 0x77c0f885010f8e) (w 0x18942ee84b103d2 0x104a0efc3c50b8e 0x2dc43d0801d060a 0xf2418e853506b6)) (q (w 0x7c623383bd1422 0x1fac3ec841f0735 0x13dc446821503e2 0x1f3a1dec3c50b8e) (w 0x77e0ef83bd03e2 0x107c1ae81dd0751 0x9e410941dd83d6 0x17f434e862f0176)))) (q (q (q (w 0x2ee27b86250b8e 0x2ec25d82791885 0x77c0f683bd09ee 0x10d40eb40bb878a) (w 0xbbc1078c9508b2 0x2ec3e387cd06ba 0x94c0ef81ed03de 0x44a05dc5c7078a)) (q (w 0xf543c985dd17fa 0x1e443c482530a06 0x1a7c134846883bf 0x10c40b58a3b0b36) (w 0x49c17283010ae6 0x167c19982130286 0x140c28282810b8e 0x8da0f6c41f09ee))) (q (q (w 0x1c743d08071060a 0xc740bd8b8b06b6 0x171c3128183111a 0x167c621418389ee) (w 0x60e27b85030306 0x5ec0ec88890201 0x15cc446853f00b2 0x440f68a3b0c4a)) (q (w 0x15427b85030b8e 0x152c00e405984c6 0x119c02c818282f7 0x2ec28183d503be) (w 0x5ea02cc0550022 0x10242ee88c10cd2 0x16428183d50fd6 0x16602a80110176))))))))) (q (q (q (q (q (q (q (q (w 0x169c28081790709 0x90403880c50132 0x18bc10982150736 0x26620f84f70b8e) (w 0x31620f82810a45 0x9043ec82790131 0x3143178213042a 0x13dc2e38011083e)) (q (w 0x7fc00e409980aa 0x84c34e88c10812 0x14cc0bcc4f70c5e 0x1c4109827900f2) (w 0x2643f584bb0c5e 0x2ec0ef805909ee 0x14ba02cc0550022 0x5e404cc3d5071e))) (q (q (w 0x4405d80590f9e 0xf140f6405980aa 0x1cc41fd80110e06 0x1eea05dc05900aa) (w 0x2ec00587c103ba 0x16602c82bd07f6 0x6bc16f849b007d 0x2ee1e285030df2)) (q (w 0x5e60d782df1059 0x170c54f417b80aa 0x140c2cf87b101ce 0x39e0d783c51862) (w 0x16602a817900b1 0x46a0bcc61f0955 0x16402a811b8022 0x443b287028307)))) (q (q (q (w 0x60c02c80550b8e 0x121c16f8c648307 0x60c02a81d9835e 0xb7c01f41dd80b2) (w 0x140c1e281d11332 0x210201fc1af0b8e 0x187c4c3801317d6 0x60c0ee87c10e06)) (q (w 0x15400880590016 0x17e43088ba88027 0x150c2a085c11986 0x16634e85dd0b8e) (w 0x60e0f5841f1201 0x4540ea80e50709 0x180c2cc834b051e 0xb8c25686c90c72))) (q (q (w 0x4c00880550572 0x84c2c68b4a81cb 0xd2c1478115070a 0x1b2431c86030b32) (w 0xae42e382e3095a 0x154008800d01ca 0x15c415b40e58026 0x147428f888907c2)) (q (w 0x75628183c502fe 0x1920a2c28f0289 0x15745c281711602 0x241c675838107ea) (w 0xd7416d8411004a 0x9a4455858880cb 0x15642d0859b19d6 0x5c625084a507e2))))) (q (q (q (q (w 0x20bc5a980650001 0x5c2000c35d11da 0x241c506800105c6 0x292000c41f06ba) (w 0x1f02032c07904f2 0x2c38182cb0002 0x4c02a85250bfa 0x607282f901ca)) (q (w 0x3442009c61f08ed 0x1a61ca81b100d2 0x444c3807310c9 0x1c0c000800b00aa) (w 0x6041ba400181ca 0x11a428e851b078e 0x28ec2cd82690ab2 0x49c172857302d6))) (q (q (w 0x107c27b83330426 0x39c2cf87850502 0x442828503078a 0x1ed43d987ab00aa) (w 0x11bc17e40738002 0x39613a8b8b0106 0x7f4073c27904b1 0x1c431788630426)) (q (w 0x1a400080111782 0x13dc072870f00aa 0x5ec3c282811926 0x1ecc3d580550a4a) (w 0x403987ad0f6a 0xfb4155864680e7 0x14067c029019e 0x167c1998142800b)))) (q (q (q (w 0x195c00883c50a06 0x5ec2ee85c70a06 0x42a0b5c07300aa 0x310a085cb131782) (w 0x1620b8c4f70022 0x7a40e981fd072e 0x8dc2d38533085a 0x5c413c807900ca)) (q (w 0x1c400884f70d3a 0x39438780710216 0x122c0b587ad1926 0x14940bd87850502) (w 0x1cc3d587b300aa 0x163c1b740598002 0xbf4275812f063e 0x9d42128b8b1622))) (q (q (w 0x169c5e0410b8292 0x1cc02c870282d7 0x43da8c4500b3 0x5e401a87a880e7) (w 0x164039878500aa 0x16600087b50002 0x15400884f701ad 0x9dc130405980b2)) (q (w 0x16340d5833b0112 0x4452487b480e7 0x6000805500b2 0x127202cc4ad0209) (w 0x1d141d640d78336 0x78c2bb8c210d16 0x9c451d841f01ae 0x2e6c3c640d7860e)))))) (q (q (q (q (q (w 0xc74687854901ae 0x28ec2b985dd0c3a 0x1e4206bc5c904e2 0x35e2ee80d7173a) (w 0x35c3c48339057d 0x69206bc0010bba 0x172c19c817184e2 0x1f0400085dd07f6)) (q (w 0x2c06b87b90016 0x18940a9879281af 0x5c206bc0d70e06 0x54e2ee8ca5063a) (w 0x5c623483ab08f9 0x343c2a48741060e 0x15cc30e831d06b6 0x107c51d85a10492))) (q (q (w 0x2c2ee85fd02a6 0x406b85c904e2 0x329c02e864482a7 0x70c13881531032) (w 0x54e00080d70576 0x5ee65285c90619 0x40a987df0f82 0x54e00585dd01ae)) (q (w 0x54c3e4817b05ed 0x54e00080d70bba 0xc741bd8c030c2d 0x1f842e48ca51572) (w 0x40a9862501ae 0x23fa06bc1530e06 0x6fc4a04153870e 0x2e740ae814718b6)))) (q (q (q (w 0x16ec1bd854e82f7 0x6062e4847b08f2 0x1a5a0cdc0c9002d 0x17244e682ad04ba) (w 0x1e4c19c817a837f 0x4406b8001037e 0x329418e851082f7 0x35c146800102f6)) (q (w 0x343c2ac869a82f7 0x27ac2b9831d0b3a 0x6fe30f8271139a 0xfec0bd838901ad) (w 0xc141fe41d382f6 0x940b088b50f06 0x2b946538447008a 0x74c140819909aa))) (q (q (w 0x5ec17887c104e2 0x9600080d70016 0x11141aa81250f39 0xe3c0458a590282) (w 0x1c2c08980771656 0x15cc093831d1716 0x440e182711476 0x1e4c3c48001004a)) (q (w 0x35e2ac83f0808b 0x49609385730b3a 0x214204847f10c5 0x28ec5c28713028e) (w 0x49c2b9858b0b1a 0x5ee1388d0f063a 0x57434e84090249 0x44138833909ee))))) (q (q (q (q (w 0x74e0228001004a 0x49c092858b0811 0x12d20eec339024b 0x116022802503a6) (w 0xc1c12481711a19 0x5ec20f8a3b0612 0x149400885fd018a 0x9c402280250b8e)) (q (w 0x325c46241718002 0x57452c831d0b7e 0x20ca0aec58b071e 0x17c46284fb038e) (w 0x140c093865d063a 0x107c51d87d90ae6 0x942e38171018a 0x4022827108ce))) (q (q (w 0x10244f6801c818b 0x18bc182821302ba 0x440bd84f71182 0x1f3c2ee80250b8e) (w 0x11602280c50002 0x2972062c2671475 0x1f5c04ac095018e 0xa6c07a82510102)) (q (w 0x2e6c334858b0812 0x9400080110672 0x20602287eb0bba 0xa6c1f5831d0241) (w 0x119c25084c70812 0x12ec03c8094824f 0x84c0938b1b0fae 0x1e44334862f0d3a)))) (q (q (q (w 0x9400080110102 0x1143f585dd0f9a 0x2062608a70808b 0x202093c1c3048d) (w 0x2dc2dd85c30672 0x940088179024e 0x27b2022c001008a 0x102427b80f50d3a)) (q (w 0x17742e3833913e6 0xce465089f3003a 0x177401285c70022 0x7d424586768103) (w 0x70c2ee87b917fa 0x400580450102 0x6fa040c0450e06 0x1c0c000800b0b8e))) (q (q (w 0x1cc40228081004a 0x18a43c54025808a 0x2bc2d788ed09fa 0x1a545df82e905d6) (w 0x107c06981e3184a 0x10cc03b84a102a6 0x343c10a811307d6 0x1c2c51c831d0666)) (q (w 0x443c6878917fa 0x9400685dd0b92 0x343a022c00104e2 0xd040874081861a) (w 0x128405640b78bfa 0xccc0c285691636 0x10cc04083051472 0x177400085c90022))))))) (q (q (q (q (q (q (w 0x326a056c025001a 0x329c0cc854f04be 0x1e7c2a840f58b92 0x1f4c0438b3311da) (w 0x107c43384a101ea 0x2dc1a682710bba 0xfbc02285c90102 0x342ee800104e2)) (q (w 0x35a056c0ad004a 0xe7c07a8d0d0942 0x329c2a78081060a 0x172402280ad0f92) (w 0x9c41f7800d0bba 0xc52022c0250002 0x26452c81f90b86 0x57c16e4081871e))) (q (q (w 0x64412a82130392 0x804040801c8133 0xc3c25688c1095e 0x4402284f70103) (w 0x1160008025001a 0x1c2c056c05d12a1 0xdec25683290206 0x17240088be1160a)) (q (w 0x114243807d0082 0xdec05640b7804a 0x11e419481030e2e 0x2dc2e4818108f6) (w 0x9425680110002 0x2b60228041090e 0xcc15a86690625 0x207c08185bb0b86)))) (q (q (q (w 0x121c2568c75070a 0x4405680338082 0x2222020c045004a 0x94176404589e2) (w 0xe7456140ad8082 0x57c0e481cb026a 0xdfc24085c3056a 0x97c2a7869f06f6)) (q (w 0x12b40cc87cd0b92 0x1f7c3f582e30bba 0x13dc04087ea816f 0x10405680b70022) (w 0x1f2056c0250002 0x1f601280ad090e 0x2de3ef84870301 0x1e4405b80110065))) (q (q (w 0x9402080ad00fa 0x141c08140418002 0x1c44256848b0036 0x1ee401285dd17fa) (w 0x10438180410016 0x2b6612887a80fb 0x10403e80250621 0x492012c0410e62)) (q (w 0xc746408a390632 0x441138d0f0e1e 0x177413887ab0b92 0x10600080250f66) (w 0x13b4097848f034d 0x1ed203ec41f1616 0xc140ee802506c2 0x1ecc3da82710082))))) (q (q (q (q (w 0x943c28001004a 0x27fc1828a188083 0xee42028012816f 0x4424387b50b92) (w 0x1592009c0250082 0x1b9c05483ab0e82 0xc1c610828b08fa 0x79c40b88c50a92)) (q (w 0x15cc521831d194a 0x7ac51d82491a1a 0x9c43da85dd083e 0x9400980010f66) (w 0x177405b40418bfa 0x9400087b304e2 0x6640f18402816f 0x343c04082150f5e))) (q (q (w 0x107c11a833b0666 0x21ac17184af0922 0x445fe870f016e 0x177400087b30026) (w 0x943d580410f6a 0x60409387ae8083 0x10415d8011090e 0x2060098001004a)) (q (w 0x440c080330f5d 0x4c0408041090e 0x1eaa009c001004a 0x177419c85cb034a) (w 0x943d982710f6a 0xc1c2ec40338002 0x9401987848083 0x2c4c5e08bda8067)))) (q (q (q (w 0x343403e81490e1e 0x9c43d5848b083e 0x4c00087b30386 0x601280330576) (w 0x25bc00d81750709 0x2ff4435870f0916 0x1eac00087b50bba 0x601287b30026)) (q (w 0x940008013077d 0x732000c0250f6a 0x2a41634013850a 0x19c1c2401b8512) (w 0xce1f58858804b 0x1f3a03ecb470001 0x279417d408196ce 0x2c2c46087b50fde))) (q (q (w 0x23043f540b780fa 0x223c24040b7816e 0x34406e86f681af 0x119c19887b681eb) (w 0x43e03e848f07d6 0x13b408784a505f5 0xbea092cb0b083e 0x4944c9837907a6)) (q (w 0x107c58584ed021e 0x119c1d28b0a821f 0x6bc06b4125883e 0x35e1c785cd05be) (w 0x49603e81250f6d 0x2cf429e83c50f15 0x10c42df85730bfe 0x83c2408c390d5e)))))) (q (q (q (q (q (w 0x142c2528317157e 0x123c2e68525083e 0x18143428426824f 0x1241bc86ab0afa) (w 0x136467e83d30d7a 0x1e1450f841f079e 0x13b42478125024e 0x14941c780d71616)) (q (w 0x107c1f58467021e 0xd3411f8c20821f 0x4964158d390692 0xec435684ed062e) (w 0x1f7c1f58a0f1006 0x28a093c07d0fda 0x1940458c810ffe 0x49c2068c2b00e2))) (q (q (w 0x149a051c01100fa 0x20cc3d08c9506be 0x49e27683170d7a 0x1f5c0c883c5159d) (w 0x1f43f6839111b6 0x28c06b8791071e 0x2dc00e810f0f66 0x26f434e84948147)) (q (w 0x5cc419879505be 0x347c2b286e70cf2 0xd7c1ae84510b36 0x119c49f8adf07f2) (w 0x1fbc25183c709ba 0x4403e841f09da 0x28c03e87b71616 0x2dc17d8b0a816f)))) (q (q (q (w 0x1fb205bc0a3078e 0x1e42087c07d024a 0xd7409387d70176 0x1f7c35e85cd089a) (w 0x119c2768317021e 0x283c26883b1157a 0x1fb455f86a50cea 0x1e42087c3c700fa)) (q (w 0x1941318c8110ea 0x30ac038807b014a 0x1f43f6810f081a 0x1a7409c40658022) (w 0x2943f5827704f2 0x30ac250807100f6 0x19427584e9081a 0x4405180b70f66))) (q (q (w 0x28e16f810080cb 0x1ada052c3250241 0x43e31680b78152 0x168445c821f0d7d) (w 0x1e5409083430682 0x2cd447680c70146 0x138c2708467086a 0x1f40a4871f00e2)) (q (w 0x1b440a784588243 0x48449f84db06b2 0x13840cd84e308ce 0x31c05187948243) (w 0x9b4483827d0d7e 0x48409783f3068a 0x119c0a4871f00e2 0x1fb427184e100fa))))) (q (q (q (q (w 0x9e400f412180fa 0x14ec0d6805b0616 0x28c07a8069010a 0x7e008807105be) (w 0xc141a28b8f0bf5 0x16c0b687a080b7 0x107c0f584e70942 0x1e543f787ed0c46)) (q (w 0x13740a4871f003e 0xa9200fc12100fa 0x3d60b681af1212 0x1de3c980770e15) (w 0xb7c29d8335118d 0x113c05141218022 0x49616f80711656 0x26cc32d80f50e2d))) (q (q (w 0x484092871b00b6 0xb7c60a85d109ca 0x138426e862300ee 0x3d60a484a100fa) (w 0x26cc09280690fc1 0xb7c07a87eb0e3a 0x1384250814900ee 0x9144ec87a080d3)) (q (w 0x12c306835b05e6 0x2e041b688db064a 0x28a07aca790502 0xa542d4838501ba) (w 0xb7c2e8853b05a6 0x138407a80688243 0x1ffc696406988ce 0x44c03b80710116)))) (q (q (q (w 0xe1203bc7930e16 0x34406e80d30086 0x3ec08240f5818e 0x3d403b82df0146) (w 0x52403e8467014a 0x19400f8069081e 0x1a608885a8803f 0x1de19582450c19)) (q (w 0x18aa034c0690285 0xd6c32984590056 0x66c14081bb04b6 0x9e40b580a28057) (w 0x1c3c185807100f2 0x3d609080110292 0x1ecc44d85491a61 0x2e0446d83250096))) (q (q (w 0x138403b8d190502 0x60a092c07d0f6e 0xc1c08e880b0162 0x236c02583250bae) (w 0x2da058c2811702 0x15d431986710836 0x34c4347863110b2 0x7ac2a48c370162)) (q (w 0x12c4f787b3083e 0xa045c088db064a 0x1f43db8125081e 0x1acc28486bc8163) (w 0x1a142d782a70d52 0x68c05a80a90d06 0x175c07785750306 0x1e1205bcc370502)))))))) (q (q (q (q (q (q (w 0x7c03280f50162 0x72429483a2803f 0x147428d815f06ae 0x2c637185f480cb) (w 0x1fbc2ac80650b72 0x9c46868b890c46 0x107c3f1843309ba 0x1f43f6843f0e3e)) (q (w 0x1f400f87950022 0x3d620f89f680cb 0x49600889391901 0x32040c3837508c1) (w 0x2a4c38d8125098e 0x1c6a093c01102be 0xc2c00e8bc31a42 0x147c48c88c306ae))) (q (q (w 0x443c888c1024e 0x146c6118124824f 0x1c5c3c685590a3a 0x107c21f80f51a1a) (w 0x188c00f8433024e 0x2f62092c4dd00fa 0xcd4660830b0256 0x1cd416881470282)) (q (w 0x442dc85bf0f22 0x1e342ac80b0824f 0x10fc07a8d0d0e2e 0x137403e8623083e) (w 0x4942dc81270022 0x137403e8623003e 0x31c48a40b180ca 0x131c4618adb02be)))) (q (q (q (w 0x496230835706ea 0x245a093c0110a71 0x1f843f58575083e 0x196032801f0162) (w 0x2c63f18ce50fb5 0x1f4c095c6230781 0x4be03e84dd01ea 0x4d63f08ce50fb1)) (q (w 0x4bc3ef8ce50fad 0x7c03280b1026a 0x17c23a406580fa 0x8f432e84a10812) (w 0x34345c485590ae6 0x107c2e684dd04e2 0x140c008807d0fda 0x1f43f6843f0e3e))) (q (q (w 0x348416685468163 0x102402e838f0202 0x15642b9823d0cba 0x13741388d0d1712) (w 0x1f43f6841f0b9a 0x140c05880c70022 0x1f43f6843f0e3e 0x1fba058c07d0f2a)) (q (w 0x4ac3ed412f80fa 0x137403e812f0162 0x2322058c065003e 0x4ae690854704aa) (w 0x44c2b9838f0116 0x1c2c2e6807d1712 0x44e20f8065003e 0x4642bd84510449))))) (q (q (q (q (w 0x14141388d0d1712 0x129436d81b50a06 0x107c2e684a10946 0x9c432e41198022) (w 0x30e41d6857300be 0x139c11184cb157e 0x140c2828525081e 0x188c08c412f883e)) (q (w 0x119c09784dd00fa 0x140c089801f0b9a 0x2c420f80df00ca 0xc5c11240df803e) (w 0x4bc3a284a3094a 0x141448b8d0d0af6 0x119c00f80df083e 0x37e05880650b9a))) (q (q (w 0x49c18282270e35 0xcd462d8c710bee 0x4436d81b50cbe 0x16ec18c85f48227) (w 0x12040938c810233 0x1024101838f0e36 0x1f431181130942 0x7c00885cd09ba)) (q (w 0x19406f87910fd6 0x1f5430282fc81bf 0x1ae43a241138cca 0x238441783170b46) (w 0x23cc09ac16714ba 0x441a841398f16 0x18142a48a088287 0x128411184e70996)))) (q (q (q (w 0x2e242ac857b0286 0x119c31183c11a1a 0x107c29284dd00fa 0x37c058841f0272) (w 0x4d2032c01f00ca 0x107c03287d90c36 0x19606f80b1003e 0x28343b78221017d)) (q (w 0xd744178a6f0a26 0x7c03287d702ce 0x1b8a032c0df0162 0xf2c3a240b18022) (w 0xec205fc4d109c2 0x132c20b84e30796 0x11740c5847281bf 0x17e409d85b90072))) (q (q (w 0x95c16887ca826b 0x4e62e88335028e 0xe320a7c167105d 0x22e418f80c902c2) (w 0x17ec1828d0f0f42 0x9c42d082490ab2 0x35343f687ef083e 0x54e26e86230942)) (q (w 0xd3468384e5074d 0x79c0e381c51842 0xc9446d80bf06da 0x1f423381531ade) (w 0x24dc37b40bf894a 0x218c3ce831d0112 0x2cac23380c706b6 0x2fc00f41538022)))))) (q (q (q (q (w 0xcfc1c640bf80ca 0xc7c19187a119f2 0x54c263840a82bb 0xc743f788c102ba) (w 0x1f4233871f0056 0x70c101819b1a9a 0x103c05241538576 0x7c05f846702a6)) (q (w 0x6ec600406580ca 0x2966b7832503ce 0x1ebc2ac81430f69 0x188c20f80f51a1a) (w 0x12843db84dd0f66 0x2fe03e8065003e 0x1e12062c57d0189 0xe1205fc065017e))) (q (q (w 0x15aa0a9c79d1656 0x159c00e415d864a 0x10a4215801c82d7 0x2e1c2d8809082db) (w 0x197c09c41718886 0x129c31085f90d3a 0x4463585bb0b86 0x5ce2e682fe8273)) (q (w 0xcac1218c370495 0x5ee008821282f3 0xc3a0c0c0110d39 0x4444641858022) (w 0x62e008830a830f 0x21fa0cdc0110db5 0x4441441a58022 0x6d60088c80834f)))) (q (q (q (w 0x20920dfc01110c5 0x4419441c58022 0x72e00883b4838f 0x16a2008c0110131) (w 0x3442d4409981aa 0x2d7a0e9c109020a 0x6c46bc41dd890e 0x120408c81b483bf)) (q (w 0x49c0a18409071e 0xc742b041198b9a 0x117401b831a83c7 0xe140a683710a42) (w 0x101c5d9403781d6 0x16a40804147828e 0x38416f887d029b 0x6e60dc8d1083d3))) (q (w 0xdec0a38ab508d9 0x6fe26281be828f 0x422034c0690205 0x122416f81050132) (w 0x3640e3845e8133 0x165a084c0e10912 0xf6ca0904ce 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2089172),(2,252565157485810046372331954197),(3,215419098289421144135301373970),(4,1067478470777864340),(5,712789),(6,2064436),(7,16980287575),(8,57732554318742404299358249),(9,26391030841349),(10,32946955209650384962371588),(11,50583239294995),(12,119860593524871),(13,30239120072723),(14,14631420108),(15,968390474627194920),(18,80274080735364),(19,3800421136335905292304),(21,3394588265863916740661),(22,31133049872302542757879812),(24,2576135918400793430707230954848276),(25,7637357412267552260140),(26,1139534415144869943),(27,623990999141923826411936727093),(28,14228693133),(29,71637304380335269904613428),(30,14497128581),(31,9408879935014238085160),(32,38085258778805497777004588),(34,574473397053855650222317936692),(38,21103766337809831973864869245690937385),(39,55531041775623),(42,140203169316904),(44,14497022004),(45,77380587498691610012000289),(49,1139536065151549495),(50,968390474627457077),(52,118760007696424),(53,9195020328),(54,549493036313665555),(55,9195003944),(56,9731907624),(57,1148544910317723688),(58,1787975784867209222),(59,572008833413980207),(62,2089175),(63,572017632728244265),(64,123159732461664),(65,6510329873),(67,508962289739964424),(70,1013423727357075592),(71,572019281995685929),(72,137454054760658),(73,553994985197125676),(74,630559478873759785),(75,9335043396577402855492),(76,123709353812008),(78,53332153065480),(79,9445872513899270996140),(80,69219342038115323212865678),(81,100615247167528),(82,4685720721841541234692),(86,414377898183827461),(88,139100905988241),(91,11601929370461608082513961569138337825693976682502),(92,9372085527150213128245),(93,9076838541687533264936),(94,8449622214436684669076),(95,7933054768148665253941),(96,38387564191842027025375273),(97,117661972979867),(98,572019281592967209),(102,76775866388575340004229286),(103,25389471592470292709154834),(105,414377900196921350),(107,1040449725315604520),(108,123709555384467),(109,7969961783588311982121),(111,38386973869001276005982249),(113,138553969107044),(114,4169423581150355750929),(115,932340240353394728),(116,10000310324),(117,14295408774),(118,14295408692),(119,69826370822199),(122,572019281996029993),(124,69823015288879),(125,977399328921428008),(131,30830929201459865328386116),(132,123709823819921),(133,508962839495893009),(134,216060074876946),(135,8052839599857756890827115573854212),(137,572019281592918033),(138,95118829191208),(139,115461271486611),(140,77380587548294986648182929),(141,1040455223410606133),(142,571990141984759834),(143,968374537145409671),(144,118210252169256),(146,344404307581098899799243900535453000310825),(147,1139541013222056081),(149,42207978928262859780404596177988886670),(150,53332018831430),(151,334876235153568007655735211657494698303529),(152,572013781216280623),(153,109408185655304),(154,5132034006641536011944844444737577),(156,77682191764353395090448528),(159,252570296601175567708568535080),(161,9445872506202891190455),(162,846779546632224820),(163,963879730187845719),(166,101165003063336),(167,454914145603985449),(168,360325357074817042),(169,101165003063441),(170,9194569796),(171,118209446576275),(172,237713202851810145944050450476),(173,56826302378620841930293300),(174,7969961783588983463991),(181,1139541013222342862),(182,123709689569425),(183,38387453439304047811526660),(184,123709756735703),(185,127008023134415),(186,14496702597),(187,101166076813364),(188,38387564232365077822849071),(189,12483674284),(190,90718635196456),(191,125905154768936),(192,16980091054),(193,2292164854299133481697757454548998),(194,139100905914420),(195,1153061708849594540),(196,125905155432500),(197,12819292332),(198,77380660758732454125625399),(199,572019281995890735),(202,31131979875570177766735876),(205,1153060608197492910),(208,378322711207911430),(209,10847144907794660253702),(210,9335178527112722571438),(211,1139531663682142356),(212,96218475716648),(213,127005338427432),(214,100616522227752),(215,127005875298344),(216,127004801294376),(218,12282331281),(219,116010758864948),(220,8523287575395078045831),(221,34088551882759),(222,572019281593335895),(223,1139527815391248529),(224,574473698252265853157117050920),(225,101717039816745),(226,1139548160517644462),(227,972893527922065553),(229,13758537862),(232,77077581330138584218648710),(233,14497021992),(234,76170850062924567068180520),(235,62128648831057),(236,1040455223410614312),(237,34156176249234388490338350),(238,123709488226439),(239,74357461319989072424394792),(240,1108013615934791720),(241,126458334470207),(242,319784162389303300),(243,279256165937225769),(244,14295687208),(245,508960087898234885),(246,2576145824339106895404980733575209),(249,6789194543930004275240),(250,117661972430864),(251,8560118003803140194344),(252,15638233129),(253,8560118009300698333224),(254,139103053660244),(257,6510313489),(259,76473007717344430653481012),(260,4169396558455429054545),(261,2287643987311497232388),(262,139103523487844),(264,972877585003454517),(268,62127776178221),(269,4161118240),(275,53330340814865),(277,247614305092953399719025221653),(278,17114554581),(280,138548264181897),(281,8560320698772324827284),(290,61026586763311),(292,4169324478868675223593),(295,120410818969748),(301,10256777048639016419346),(313,9335079445721494503510),(316,97318390079528),(317,9371891850381238632595),(321,55529297059881),(326,15436882022),(328,12013690932),(329,6789226047683496304710),(331,16979460183),(332,120958896709765),(334,56630687965263),(335,968378385771675687),(343,917591),(344,135252682399796),(345,1130506872912248884),(346,846774597487591476),(347,846777896022474804),(348,12415565864),(350,15034138720),(352,1031441968183820340),(359,104465954168998),(363,12416639028),(366,102815344263220),(367,12416639016),(368,8560320698773867495464),(369,16980090932),(371,33539064520726),(375,12349145109),(376,126458200227942),(378,123159665344608),(382,62129789739025),(385,896272954856759337),(406,1787976884513071108),(407,391846156621488175),(414,1013430876867567812),(425,7969961794035753451574),(429,3173222820734921252885),(433,76473782489603824013181073),(434,53882311630898),(435,69826572435503),(436,11953940565910712549380),(441,29622114053301379510231093),(442,116561924366468),(443,9371981933913490227248),(446,15101239480),(450,9798992004),(453,1031441968183803944),(454,143617669058218433890434039812),(460,62129789444141),(471,572019281995743270),(472,224306412503116),(475,981902380739707084),(477,1148557008301678808),(480,9445872431976057053225),(481,1139534415010627600),(482,128108608659496),(486,572019281593229374),(488,1031441968183713809),(491,2068959301668795535373010177687591),(492,2068959300762027352157247196250116),(495,8412688192243149996164),(497,38387933104204405648506956),(498,130307229155533),(499,69827176570927),(500,9445872477611964604468),(502,3099332257800228478997),(503,1499188),(504,1139540463131001020),(507,116560447070262),(509,117661972742198),(511,959379433189441681),(512,127008090284164),(516,16980353230),(519,69825498677327),(528,8302025743842159738921),(537,15638249513),(541,139102583701558),(543,125901665017873),(548,454896551404675113),(557,62129655570511),(564,4021840609816753848364),(565,1044962119492493487),(568,14430150840),(572,14497276102),(575,123155302629472),(577,8781690635959162945719),(582,15101239492),(584,13691764881),(585,247617327813474943094565208134),(587,139094664077367),(590,26391030841351),(591,968374537145335848),(596,3394583760614954803237),(598,1220660),(599,1148557006959247508),(609,62129789452333),(617,123709555384528),(631,9335178530961349091516),(643,963850594338021462),(646,2089335803179020477182021611143208),(647,14905424104259827433478),(650,69826370789398),(652,4685981958108189401125),(661,14429610036),(662,80273543823400),(667,10773348923201055662101),(674,138553297903712),(676,62126568153133),(678,1008859097115992096),(681,191321466445903),(682,1040457422299242536),(683,1013430876733325364),(687,15436669118),(688,126458334470334),(689,120960709206068),(693,7969961783588983463998),(694,140754468692020),(695,140754468642868),(700,135252212572212),(705,1144033066903814270),(706,15033172055),(707,139647976980564),(712,15101239432),(713,29140346839060),(714,972877584198049833),(716,846777893941313576),(719,9335097462319832473640),(724,9799016488),(749,16980041780),(756,508959540827103280),(769,139100570288180),(775,4685968447312394502206),(778,69826572509201),(780,140754603065534),(787,311994743623349231121865490508),(789,216055242866692),(792,213858904293420),(793,222652312633348),(794,3318039),(796,139100570148916),(797,1040450275608510599),(807,30225470027841188217004036),(808,1139534410716119092),(810,1139532216122646624),(812,1153060608666992819),(814,609138438938087785239549386760),(822,3318049),(826,3252517),(831,572013781216305193),(835,216057927548972),(837,217707194990636),(839,222105241501740),(840,224854020571180),(841,432396697558696012),(842,274751466596843564),(847,53332018872397),(848,3318085),(851,3285319),(857,224307217989731),(858,8412688192238989238404),(861,114358941220999),(862,12027736550504988786756),(865,3318109),(870,3318111),(871,117107921674292),(873,3726679202636424126496),(874,1837537925454839866),(880,9298203974172413624516),(885,968375087236694163),(889,572010482681323537),(895,270246217769164845),(896,139654017433791),(897,16913187028),(898,13691838654),(914,139652204838999),(916,139652339761278),(926,55531042119757),(928,454893802491289620),(933,69827243204646),(936,1802387),(951,454900949786730537),(971,18135842856281025699545094),(974,101165003055239),(975,508962289739964421),(976,32989040254996),(1002,53330475032593),(1006,69827176546359),(1016,56631157776466),(1017,56630687752199),(1022,69825297276990),(1026,314454301432251563378183651334),(1028,70126220757660545743331415),(1029,572024230469492798),(1032,69825297047574),(1034,1130524467246309524),(1035,34088551882774),(1036,139103657705574),(1047,55531511914532),(1049,30240126828564),(1053,118209782120595),(1054,69827176415287),(1058,572024230469156911),(1061,1139548159443697773),(1062,9261310487120478986302),(1067,9335178526562497036436),(1068,3320765255823988736044),(1075,76473782453516195873660961),(1077,9999908916),(1083,3099291723202411151364),(1086,14295687315),(1089,9445872501804106219668),(1092,8560320698774942154901),(1101,572019281996005438),(1107,69822679760934),(1110,33854018585810625662386222),(1111,13221101638),(1113,3136320334185749331972),(1114,255032272667680624427061526532),(1116,32989040255012),(1118,572010484829143110),(1120,16980336855),(1121,9335097462319832735908),(1122,34088551882790),(1124,139650191966350),(1133,69822679785510),(1135,98417364082708),(1142,55531511914578),(1145,1026920776303419446),(1147,1144039658134085701),(1153,62128917102660),(1155,55531042111558),(1161,508962286787174438),(1171,120960574783635),(1176,8265069183311872639112),(1181,118761685950647),(1186,1013430876934627527),(1199,60480052510807),(1204,38387490413869084560539692),(1207,118757189099655),(1214,140754468741336),(1215,62126970511368),(1216,62126970707985),(1219,1148557008704381135),(1224,572013783833829438),(1240,34088887328785),(1241,6789226047683496304734),(1242,572019282331623472),(1247,47832917008403),(1251,30829748465705265861550086),(1259,463901001544704022),(1264,860283745827127432),(1271,69825498669118),(1272,1837530776884428881),(1276,572019281996062807),(1281,33539064520742),(1284,4021840617514677665836),(1286,53332421550148),(1298,1139548160517644476),(1309,62129789739056),(1310,572013783833829431),(1326,454910295165706260),(1328,3542180232853445001236),(1332,56631426277455),(1336,968378385771675814),(1340,8523595835),(1353,2751758353),(1360,33854018585804027250196524),(1361,179776191578188),(1364,69822142816288),(1365,121510397911126),(1373,441397847418920998),(1374,1824027674583752780),(1376,12913288357382778961998),(1381,131407143362742),(1384,110621361574200783258705973),(1389,990904630581035153),(1394,56628540227631),(1396,572008833883758630),(1410,135255031472338),(1413,62128917299232),(1417,118759605018759),(1425,62128917299292),(1428,1062977070912282788),(1429,12349218949),(1431,62128916897829),(1434,52232909922324),(1441,13893091503),(1442,222105577119788),(1449,62129185644621),(1450,141304358772848),(1452,120960776110213),(1455,118761685901447),(1457,1108003719927685255),(1458,139102718173394),(1459,16980304085),(1460,1153060607593439420),(1462,16846094551),(1466,69823015346224),(1472,69822679760918),(1473,69822679785494),(1474,7584202769),(1475,135254628827351),(1476,62129789599785),(1477,62128917037073),(1480,32989308690452),(1482,140201894011046),(1488,1148557009039925461),(1502,981901280825409620),(1504,10000318548),(1505,53330877685777),(1520,15101255878),(1524,139104060399804),(1533,222105442885678),(1534,1139548152262303761),(1542,38085295888482371839295534),(1552,224854221955118),(1554,26391030702085),(1556,9408884439712303276198),(1561,1139548160517742780),(1563,62127776063527),(1565,279804977871408416812245041188),(1576,34156250045217882449068076),(1583,572017632325853246),(1584,1008926177124515936),(1589,118761685926071),(1590,118761685704851),(1594,118761685418119),(1603,234199826416320516),(1604,1783478785128718412),(1607,25692551701197325070286852),(1609,55528894382125),(1610,55531042127892),(1615,454892702644117512),(1617,118757189099653),(1618,463904850171043881),(1619,463901001410486280),(1622,454910295165779973),(1627,108862792409223),(1631,51682885427219),(1641,16510542037),(1645,127005942538412),(1646,572013782222954537),(1658,1013430876867567824),(1660,29140078370836),(1661,454917444138770437),(1664,8523726907),(1667,15053115172981817532478),(1670,62129655382057),(1671,62126568210473),(1676,69825297080375),(1680,13893091473),(1683,432396697558696005),(1688,30829748429675369062522886),(1691,123709488275639),(1694,572019281995808830),(1695,1639370194458222636),(1696,62127776047141),(1698,378313914779222020),(1702,382836208453361669),(1719,571987392802971689),(1722,936828446482432135)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x18cc67c8b451949 0x329c07880611a8a 0xa044eb827101e6 0x7c626f849283df) (w 0x7fe26484cd0c4d 0x5e6140824502f1 0x1eca100c0650f6d 0x20643f0420f80ca)) (q (w 0x1dc2ea82088427 0x216203bc3e702f2 0xf8c44d41ed83da 0xc9c1f384110832) (w 0x1464154418f831e 0x8262ba83990b26 0x432020c3090081 0x19f43d080ab0932))) (q (q (w 0x68c183811d14f2 0x15240dd80771a62 0x1de14088a7064a 0x2ae3d5801f0f51) (w 0x1ef2086c05d0265 0x1f1208ec7e300fa 0x43db87d100ca 0x1e1c03e87948267)) (q (w 0x1fbc03e87c28347 0x88603287ae843f 0x1ed2111c28d0f91 0x1f43e8422580ca) (w 0xc1c5c842358f72 0x8f621d8792846f 0x2dd211fc00f0785 0x1e82120c3090dfe)))) (q (q (q (w 0x2312121c8b90a6e 0x27c42d0424587b2 0xf5c46d41db83b6 0x1f43dd4247864a) (w 0xf14594424b8fb6 0x1f0403e87ec84a3 0x9560c58a7084a7 0x1ca212bcb630709)) (q (w 0x43db42598002 0x46e0ec811a84bb 0x1f340ecc2230f82 0x98616f81d284bf) (w 0x16a4117822903e5 0xc642de82950bf2 0x173c16f8cdb05aa 0xaf43e184bf035e))) (q (q (w 0x1ef415e87c304e6 0x46e08d82228453 0x11fc051422f8452 0x16a43808483072a) (w 0x127c37582cf0b82 0x1f416f81af01ae 0x35c03b878881af 0x8d43e4822904be)) (q (w 0x16941f340d7845e 0x6bc23580cc8453 0x140c1e282df0b9e 0x8bc03b8786845f) (w 0x35c0ec87bd0bfa 0x261c1dd816a83b3 0x424487c31742 0x35c3de81d90f8a))))) (q (q (q (q (w 0x1dc3e6411b8236 0x173405d8789046a 0x46c06b82bd0f92 0x161404c879280ef) (w 0x1ecc04cc077001e 0x1a205dc0770016 0x23240708137027a 0x8e419783050a8a)) (q (w 0x17f419287d9027e 0x1614244800f0576 0x1c0a034c0bb00ee 0x1dc23380bb8172) (w 0x1a603480d78bfa 0x236c61b840d09f1 0x26419287d9027e 0x122400785fd0c42))) (q (q (w 0x35c03480770b0a 0x266233823c80d3 0x16a403780d50d69 0x97424480e10206) (w 0x1dc2c2800b00d2 0x1c741ab897e80d3 0x40c10886e100ba 0x8ba05ec0e1017a)) (q (w 0x3c3f5403f807e 0x119c01f80bd01ab 0x1a40078503078a 0xfe03b85850912) (w 0x119c01f80010175 0x1dc233821300ee 0x1a60f48786807f 0x1a405dc5cd19a5)))) (q (q (q (w 0x45c119817a80d3 0x74422081110356 0xf142818555070a 0x7a404c8068817b) (w 0x107c6a0822a80d3 0xa0415282a30fd6 0x2f40ef801c8133 0x1c741ff822d00e2)) (q (w 0x26408580e1060a 0x140c3f785c70fd6 0x1a4233844b0a0a 0x2660078525007e) (w 0x324c15180050549 0x39c0c340d78502 0x1c403983ff003a 0x18943f580e50e3a))) (q (q (w 0x171c292803f09ba 0xc14116806901c2 0x1fbc3ec8c9301ae 0x112c292800f0132) (w 0x12039c0690502 0xa94129841f1a82 0x149401f82810546 0x641c98c28800b)) (q (w 0x69c257824f0362 0x38426287c5017a 0x112c002830516ce 0x1cc10f859f00d2) (w 0x1a2002c503078a 0x266292844b01ae 0x384262800907e1 0x92c10f8099060a)))))) (q (q (q (q (q (w 0xfc26e8073000a 0x68415240058a4a 0x3840df40098546 0x52405d87c30e22) (w 0x91c11c823b069a 0x229c0dd8009060e 0x149401f88170482 0x1a419282810896)) (q (w 0x60c3f54073800a 0x133c07880f315d2 0xc94039800f1706 0x1a4292803f000a) (w 0x7ac1b38244800b 0xfc14b84cf137e 0x5e442c4069864a 0x107c1e680b7094a))) (q (q (w 0x1a405587c10056 0x2e0c45381bb13de 0x1c0c39483250482 0xfc26e82810002) (w 0x1400f80050a4a 0x332034c525007e 0xb5410285c103c2 0xb7c0d785cf19b6)) (q (w 0x4034848b047a 0x14292803f09ba 0x149401f8005003e 0xd3c10b8242800b) (w 0xec433a8c211172 0x138c20b81ff1912 0x13341408ae5083e 0x13fc1b940698992)))) (q (q (q (w 0xe8c10183cf03e2 0xe0c2668069004e 0x107c20b8c0c80d3 0x20c21c8027053a) (w 0x2b9403487f112be 0xa0422580050426 0x249c2d48102804f 0x1224034c3050a8a)) (q (w 0xa940d082c480e7 0x22d2041c8b90502 0x1034269402d805a 0x6345aa802d1a82) (w 0xa9445c80290106 0x3843f9838300e6 0x3c140844b0fde 0x9c15e8489007e))) (q (q (w 0x2c2c56084ec804f 0x156420f845b10ce 0x2fec2fc86cd04a6 0xa0457283051556) (w 0x94a016c7c50bba 0x1b5404983651646 0x2bc34884ff0b5e 0xfb4067831f0c9e)) (q (w 0x22e40148ae50896 0x1f0c0168281054a 0xa60138005023a 0xc2445c8b2f04a5) (w 0x1642014c0270052 0x1ee425c87510b52 0x8f2013c0270052 0x9e013802983d2))))) (q (q (q (q (w 0xaf424480690105 0x264446284cf033e 0x84c11e80e1064a 0x3c013844b000a) (w 0xfe2678a3c805b 0x215a016c1e90059 0x141427f85af0ba6 0x3dc00180b5021e)) (q (w 0x2e0c14080050f7a 0x38401383250376 0x18d433a802d0f86 0xc141838bfb0d16) (w 0x9045c181bb0012 0xa04098844b064a 0x1401687bd004e 0xfc24b40038052))) (q (q (w 0x1c943818213047a 0x9e002800300aa 0x1400180550e49 0xe0c14982968053) (w 0x84c014802705be 0x9e0018703000a 0x25a455e8d070c1d 0x8dc28784a51842)) (q (w 0xd6c286802b0f42 0x4c412087a913de 0xc940dd87bd0502 0xc02a80270f8a) (w 0x1d45304029800a 0x16942ea8a690d16 0x202c44d8d010b46 0x90401487c10aea)))) (q (q (q (w 0x6ec3de82810262 0x1402a87c5064a 0xa600180270f52 0xc26e848b03a5) (w 0xb6014823d05be 0xfcc59a820902b1 0x63c14989b305de 0x1f042ba8d010f52)) (q (w 0xb7c5c281f500e2 0x1f042ba8029047a 0x9c3e287bd005a 0xe002800300aa) (w 0x11ec2d485b702ad 0x10f424280e10206 0x22bc19e40278006 0x2f8467a837b081a))) (q (q (w 0x7c0014029896e 0x5743d9401f804e 0x2982016c7ab090e 0x1b42ea802b0aa6) (w 0x143c31986c3086e 0xd6c28684ff195a 0xc9409881bb005a 0x7c03b80270502)) (q (w 0x1e42016c00308ce 0x121c2b0831d0ad6 0x1dc002802d0f12 0xb60018467003e) (w 0x157c18e89070a19 0x2f841bd84f3081a 0xa042438ae5097e 0x1edc0d1821f046a))))))) (q (q (q (q (q (q (w 0x9c002807d005a 0xc233801f00ee 0x127c46f81f2800b 0x28c177847f035a) (w 0x14130848705be 0x3ec00140278006 0x1854389402d800a 0xb401382790f9a)) (q (w 0x48413084870316 0x119c00f8077000a 0x121c13040278006 0xc233801f046a) (w 0x1c3a001c027000a 0x1e12002c7850de6 0xc11080650cfe 0xc0e18470803f))) (q (q (w 0x3ac0824027803e 0xc0e1843d0c76 0x2c4c5e04027804e 0x9c0328005020a) (w 0x160a013c0030386 0x119c0138133087a 0xd94693402780fa 0x5c35984570aa6)) (q (w 0x1d40528741086e 0x1a2c3d586c51a9a 0x79c18380811842 0x35bc33f8325032e) (w 0x8d4140824111b6 0x5e00184670f12 0x29c1c28395196d 0x79c5fd863504b6)))) (q (q (q (w 0x35bc1928b2b0322 0x1e14002828111b6 0x12140328201003e 0xc0e18017004e) (w 0x24ec002c07d08ce 0x25bc41d8352802f 0x2fc101870f02ea 0xdda00fc0650576)) (q (w 0x188c1ed82630286 0x1ec2638d750136 0x214033801d044a 0x80c5e0870f16be) (w 0x1945c380bf003e 0xaec2e8807d002e 0xfac00c4017800a 0x10fc3e6401f81a6))) (q (q (w 0xbc04a80278f8e 0x11140e383530e26 0x24ec3d58c7518d6 0xc00282bb0206) (w 0x99407c402d802e 0x47c0d2403f8006 0x131c63585bb0b86 0x297400e87c70f9e)) (q (w 0x38423f87ab16be 0xc06385d1170e 0x5e0028017005a 0x103c27680df09d1) (w 0x1a440ed402d8006 0xddc08c80c50f5a 0x8944f78623041e 0x103c03e83450682))))) (q (q (q (q (w 0x2fc01682030e1e 0x119c00282bb0266 0x12140328cf9046e 0x88202ac003002e) (w 0xda431183870232 0x17c11286a10f5a 0x1e5c347816702ca 0x33e402a803f0552)) (q (w 0x80c387807d046e 0xaec2338133017e 0x12140328003000a 0x3d44e34055802e) (w 0x73c02f820f018a 0xc1c1a282a10392 0x19615d80030612 0x9c468786051475))) (q (q (w 0x154032820f1646 0x1415d80bf005a 0x5c23384850266 0x2d0c0d3402d8006) (w 0x159c2b4801d0316 0x1564608003026a 0x741ac84350065 0x1284263845908aa)) (q (w 0xc143e788c100aa 0xc3d58a5d0f8e 0x4cc554854d0067 0xc67c823708ce) (w 0x115411487cc80cb 0xcc3e780550942 0x1eac52e87c7060a 0xc7414f40338006)))) (q (q (q (w 0x52c1378347093a 0x1e5c343827f0cce 0x194019803f054a 0x119c099823719f2) (w 0x4643e440338006 0xf040e487c7032a 0x1c4c3e6862304e2 0xc1c15087cf1526)) (q (w 0xc002807d0612 0xb43d580cb0192 0xa02ac017090a 0x327c01340658a9a) (w 0x199c02f814b04de 0xc345868700ea 0x343c3e640278f56 0xc01f80270642))) (q (q (w 0x9e233813300ca 0x72413f819104a9 0x8540b0826b0546 0x140198055004e) (w 0x5c0168003090a 0x131c259801e804f 0x69200fc0430942 0xb4c16785bd0366)) (q (w 0xcd4311819a8067 0x1f1c3e7801f0066 0x31c07e847f14ba 0x121401687ab004e) (w 0xc00285d1002e 0x70c082400580fa 0x5e00284870006 0x1c743da84a91525)))))) (q (q (q (q (q (w 0xc145ac84a1097e 0x188427a401f8006 0x26c2013c48700fa 0x12f4382871d063a) (w 0xb65f08003004e 0x25f45ac85ed0271 0x71c00f802d097e 0x14c6368431070a)) (q (w 0x17445f08d37160a 0x1424380170206 0x48c6198026802f 0x640a084bd07ca) (w 0x2f840b8805716da 0x34406e838503ba 0x160028487002e 0x2a8200bc38f08f1))) (q (q (w 0x143e18c5f013a 0x1c4449385068033 0x7e002800f098a 0x1f0c00c81eb0659) (w 0x404345805d003e 0x240708305060e 0x2e0c19286f3032e 0x35bc33f824111b6)) (q (w 0x14140844b0006 0x1fac00782528013 0x1411e81c30012 0x38c32e40198006) (w 0x171c080805d193e 0x7bc51d82130ae6 0x243e187ef083e 0x384225800304e2)))) (q (q (q (w 0xeac568401f800a 0x6c23486e90332 0x584067831f0d0e 0x1e8422488b903ce) (w 0x9242ac83f1060a 0x131420f8a3b1a1a 0x2400c8271003e 0x8f40e1844b09ba)) (q (w 0xaf2004c003000a 0x70c004800506fa 0x143e040098006 0x2a841fa88bc8033) (w 0xc9468c860d0ffa 0x6426782410cfe 0x400187291ade 0x1400482bd07f6))) (q (q (w 0x206405c80188037 0xfec00187030cfe 0x400d872909ba 0x7b200dc0050012) (w 0xf340158307094a 0xc9406081e713de 0x6c1fd80030482 0x43e287a9057a)) (q (w 0x20ca00fc0050012 0x1c13880a5184a 0x35bc2678d19197e 0xaf400f800b0f6e) (w 0x241fd80010006 0x7b2003c01b000a 0x1754433841d082a 0x1acc036814b0ba6))))) (q (q (q (q (w 0x1d44198741100a 0x2fec25f868b0cda 0x79c1a683071842 0xc941388703032e) (w 0x1ea4120867f11b6 0x1ca46b784dd0036 0x241fd8001000e 0x1c0a00dc003000a)) (q (w 0x1426e801f892e 0x241fd80070036 0x15640a14007800a 0x343431182130013) (w 0xc2fe800701ea 0x1415e841f098a 0x2e5200dc0050f86 0xdac4988463049a))) (q (q (w 0x124469080890a0e 0x15640e2833710fa 0x1314070841f1a1a 0x1c2ee8bfd0e22) (w 0xc3e1801b0f8a 0x21da013c005057a 0xa8c1548023008e 0x59c4898305039e)) (q (w 0x1c44013820d06c6 0xaf407084c517fa 0x6c3e282710bba 0xc00287c30f52) (w 0x694106401b8032 0xc0e78167066a 0x14416c8007000a 0x170c1c2859100ba)))) (q (q (q (w 0x2d9440a803d0b6a 0x1c070848d01b2 0x1ea43e184b70912 0x64001800504e2) (w 0x12840a1401b8036 0x20642ac85cf025e 0x1f0420f80f51a1a 0x96400180010c46)) (q (w 0x1f0c00d844b057a 0x832011c007000a 0x1f0c31180230782 0x6c22580030002) (w 0x10fc0014023800a 0xc2ba8420804f 0x16e4277402b897e 0x26d401581250ab2))) (q (q (w 0x9c412c82f10866 0xa64002844b0006 0x1aec0e5402b897e 0x4d40b683b700f6) (w 0x14001812717d2 0x2840da402d897e 0xecc214808b06ea 0xa640158503005a)) (q (w 0x2c42258007097e 0x64003802703ea 0x143e1801b0896 0xd9c345402b8046) (w 0x1dbc2f480750612 0x11c1ae814f14ba 0x59c4898283039e 0x1f0c12c802b041a)))))))) (q (q (q (q (q (q (q (w 0x6c225800504e2 0x8c26e80190006 0xbf200dc0d50033 0x89c3ea81130082) (w 0xc00382bb0e3a 0xda011c005057a 0x84c25085030372 0x3d426781bd028e)) (q (w 0xc43e82310fde 0x8c0038005057a 0x1862011c019001e 0x644404402b8672) (w 0x1f640fc82131226 0xac3f7802301ea 0xaf43128a3b0ae6 0x640078007000a))) (q (q (w 0xa011c00304e2 0xae24683571302 0xac38e84b90211 0x64007801b0046) (w 0x6400587b30037 0x12840048d0c8047 0x9c41bb81bd083e 0x43db82bd0c46)) (q (w 0x1ed400280230006 0x1c00c800b0036 0x8fc01380228007 0x64005801b0f6a) (w 0x27e417840078006 0x137400387ad0172 0x143da80230006 0x2c00d80010f6e)))) (q (q (q (w 0x2d9c00640038032 0x4c31540058006 0x3dc026865304d6 0xb241c382870166) (w 0x66466e8581114e 0x1e192807f0afe 0x13742fe86230add 0xb8c51240098006)) (q (w 0x1f142ee80138006 0x107c68685590012 0xea004c00f0f82 0x1194001801305c6) (w 0x19542ab8489102a 0x3c1c58009057a 0xc002800d01da 0x66001838a8027))) (q (q (w 0x6e2b0831d0605 0xb02011c0030d9d 0xb5c1be40278006 0xc15c402b8006) (w 0xe1403781c0805b 0x6140a2817a8067 0x7ec0fb83e90352 0x61201bc00300d6)) (q (w 0x1bc2cc81f70356 0x5dc01b83850066 0x180c00640338006 0xde001802d02fe) (w 0x180a01dc0030019 0x18e40a9403d8006 0x5ca01fc003095a 0x15642fa84090b76))))) (q (q (q (q (w 0xddc1a6830500b6 0x107c1388d0f1a1a 0x4c19280010f66 0x2da40b9801c8083) (w 0x15b417184ad15b6 0x2b2c095401d8006 0x74204808b071e 0x1c6c3ef85030b9a)) (q (w 0x13740008623000e 0xdc00986f30076 0x2b40f28030803b 0x1a54250812d05ce) (w 0x343410c805b1412 0xc138841f018a 0x343c1e6834d0063 0x141400e82710087))) (q (q (w 0xec020832513de 0x4c00084dd0c46 0x62412b401d806e 0x102415a85b10b76) (w 0x14ac1f886590bea 0x10600184ad05c6 0x1fb420f8d0d0ab2 0x13740008623003a)) (q (w 0x7601b803b0026 0xc9413889ef0085 0x7412c87a90f82 0x188c01b85050076) (w 0x7626e80130002 0x34342ac80410019 0x740138791083e 0x137400980010c46)))) (q (q (q (w 0x1c0a006c003006e 0x5fc23380130c06 0x1a5200ec0030572 0x2dd468c841f0432) (w 0xa5c1388ae90326 0x119c00983250e06 0xfdc3928003099e 0x4c000800d003a)) (q (w 0x760018058801b 0xc0098045056d 0x10e00987b2804f 0x3a2022c0030569) (w 0xc14840478006 0x14600182e2809b 0x14aa029c00310d5 0xc0ad40558006))) (q (q (w 0x166001869480af 0x15b202dc0030ac5 0xc2b7405d8006 0x19e0018c8680cb) (w 0x18e2034c0030bb5 0xc103406b8006 0x1be001865080db 0xb5a038c003036d)) (q (w 0xc25640738006 0x1de00182dc80eb 0x5fa03dc00305c1 0xc0a8407f8006) (w 0x20e001816e8103 0x5f2042c0030565 0xc1f740898006 0x25600181148127)))))) (q (q (q (q (q (w 0x166204cc0030af1 0xc0ea409b8006 0x460018010813b 0xf2001c0030561) (w 0x1a050c07f005a 0x94c01b80430016 0x9201bc0430016 0x9603a810302ea)) (q (w 0x121c292801b17c1 0x28e00687cc8037 0xf1401985ed004d 0x9e03f802d04a2) (w 0x1442438b590801 0x1b42004033897e 0x17342438503170e 0x1f0400bc487002e))) (q (q (w 0x1f7c02180a30016 0xb404e4037806e 0xdc01d40438026 0x1754247860a806f) (w 0x16dc444804480db 0x1e4204ec0130b66 0x442a34037806e 0x31842b98d21071e)) (q (w 0x15642b485670b3a 0x9c403a805d0082 0x10fc38986230a06 0x17f404787c90b9a) (w 0x3401d80a1006e 0x46006801305ea 0x44243815d0f5d 0xec0138013006e)))) (q (q (q (w 0x166c69f84528083 0x18c420c83590dba 0x17541bf819d10b2 0x202c69e83af0b4a) (w 0x15d407783250986 0x88c02080370a0a 0x9fc022405d801a 0x6440d588a70302)) (q (w 0x8404185730a7e 0x2224461835706ea 0x140c2e683c500f6 0xec03f801300ba) (w 0x23c11140218082 0x860108037001a 0x22cc229806d03ad 0x16410c84190742))) (q (q (w 0x82020c57d0af6 0x5e01d8011002e 0x86208857b1711 0xc940c9874b1089) (w 0x1ee2f480d280bb 0x7e0068013003d 0x323a00cc0170032 0x73c03083a100ce)) (q (w 0xe420c851f02be 0x1d425f813b10ce 0x213418282710026 0x9c41a68191032e) (w 0x140c01083251a1e 0xe6009808f05e2 0x184144821d0719 0x73445381c91406))))) (q (q (q (q (w 0x73c030804080ff 0x14fc04e815f0083 0xe428a82e70ae6 0x23c1788503060a) (w 0x1fc0cb81910022 0x9c402e83251a1e 0x5c3818019006e 0x2441db40398026)) (q (w 0x16f40268507011a 0x2b6c03b804502f6 0xf44388806f00f2 0x1c0c25f81370186) (w 0xdc03a8d0f060a 0x5c00883250032 0x1ec41e40458026 0x30cc03085d300ce))) (q (q (w 0x1140af8517039e 0x65c1828021001a 0x1741928d0f00fe 0x1c0c00c803704e2) (w 0x5c3d480110072 0xb9c02040118026 0x114008815f0a2a 0xc94687807f032e)) (q (w 0x6401b827100ba 0x4600980170f52 0x460088017003d 0x7200bc0010f89) (w 0x1f1400cc487005a 0x8d400880130002 0x9740058011001a 0x8d200ec0130022)))) (q (q (q (w 0x5d4200401f8b0a 0x1c7c00d87e30073 0x4c0088001087e 0x7c00e8037090e) (w 0x4412c800d0022 0x9c02140118026 0x760f1856a8037 0xdc0d1801b0f1a)) (q (w 0x443c4848708ce 0x149400e401b801a 0x7401c878c803b 0x1e54243843f0e16) (w 0x443c480370036 0xfec0098001001a 0x3604980130022 0x23040fe8adb1779))) (q (q (w 0x14b4080401180a2 0x15403a80890027 0x1eca00dc02d007a 0x1f2200ec7c1000a) (w 0xb405d837b19ba 0x1ee4242847108f2 0x2782013c7890f56 0x3fc46481410252)) (q (w 0xfc0128d210116 0x44028888300aa 0x1c3c2fe87b500a6 0x343c283251716) (w 0x742fe8623000a 0x1ea4032803a800b 0x9c2fe8623000a 0x22b407740058126))))))) (q (q (q (q (q (w 0x7600d803a8023 0x5ca00dc01b0f25 0x128420488ed0862 0x1f7c03a80511106) (w 0xec2fe87d70c46 0x740028007001a 0x212c28940278f22 0x15c042815f0942)) (q (w 0xde03a8051007a 0x1b2c39e86a70d79 0x1f741fc84d70d26 0x12840368097107a) (w 0x19a01cc35d064a 0x5a45c082c3009e 0x114c22c882f0b5a 0xec1ae80510072))) (q (q (w 0xe600687c7064a 0x5410580a90101 0x343410c89070092 0x107c043879f06ba) (w 0x343c1a6803b0062 0x17f4311801d04e2 0xc944f78027079a 0x156c5514015800a)) (q (w 0x8407a8d0d0d7a 0x6c4798a0d083e 0x1401380150f16 0x23c01c4015801a) (w 0x1400a8789003a 0x12943694015804e 0x21404a809e8037 0x14403a802d007a)))) (q (q (q (w 0x24c00a401d801a 0x1e7413d8384802b 0x1cc03a8b2b00e2 0xe2e880990006) (w 0x144035809b0025 0x112c3818075005a 0x33ec0338c948027 0x204457485a30096)) (q (w 0x1eec192860b0ffa 0x3400a80050026 0x16400380108043 0x2aa410d801b04e2) (w 0xc944f78349069a 0x552003c00d0f76 0x138c245810306ba 0x1eec01084d1000e))) (q (q (w 0x143dc844b0026 0x16006801500ea 0x5400280930f0d 0x1e5a9869e800b) (w 0x8f2008c2af0009 0x3c01d401380d2 0x164687400f800a 0x168c61d801d02c6)) (q (w 0xf3453c883d13de 0x1c0c3d6832506ce 0x188c2678467001e 0x1400585fd0022) (w 0x24c11e400f801a 0x16140028467001e 0x3e00c8005800a 0x121c06d80330fbd))))) (q (q (q (q (w 0x1f0401d800f000a 0x3c0348790801f 0xd401d400f8076 0xec009800508ce) (w 0x23c007801188ce 0x58c2ae8512801f 0x5600680628027 0x11c2ca802f00dd)) (q (w 0x6400782230802 0x5400284dd090e 0x10ba007c03b000a 0x944a2806f07ba) (w 0x12fc03a805509e6 0x3c3c3848717c2 0xec034803b000a 0x8c0a640058022))) (q (q (w 0x11c412e400f80ea 0x46002802d0f8a 0x1f6c00888f7006d 0x1fbc0068005005a) (w 0x3c12e4011800a 0x440058005005a 0x4016800e8023 0x328c38f400f8022)) (q (w 0x16c1ef84a10406 0x34002843d090a 0x3c00f85870012 0x1f40044011800a) (w 0x7c008803b001e 0x1412e80050076 0x34031823c8013 0x2412e803b0052)))) (q (q (q (w 0xac0044011800a 0x26002801104ba 0x2aec62840118896 0x41c45984ff0332) (w 0x4c51d805f07ea 0x107c003879f1206 0x68c3f68271010e 0x1f6c47b8a0d0016)) (q (w 0x340028009001e 0x23dc5e1871f0006 0x240058017046a 0x3400780050022) (w 0x2f8408681028007 0x243ed848700ea 0x2c00b800d000a 0xc0088009000a))) (q (w 0x110002 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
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
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h14 h15 h28 h32 h33 h36 h44 h52 h53 h58 h59 h60 h62 h64 h75 h76 h78 h79 h96 h100 h111 h120 h122 h188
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
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u80 := (R u79 (R u78 (R u76 Z804 76) 78) 79)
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
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1053 21),(R u101 Z1987 101),Z3226⟩,⟨(R u78 Z293 78),(R u57 Z1239 57),(R (R Z2222 u75 75) u111 111),Z3503⟩,⟨(R (R u76 (R Z612 u75 75) 76) u80 80),(R u85 Z1493 85),(R (R Z2511 u33 33) u53 53),Z3872⟩,⟨Z925,(R u36 Z1772 36),Z2824,Z4049⟩⟩,⟨⟨Z35,(R u21 Z1085 21),(R u36 Z2029 36),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩,⟨(R Z403 u80 80),Z1305,Z2329,Z3639⟩,⟨(R u78 Z702 78),(R u32 Z1557 32),(R Z2592 u122 122),Z3981⟩,⟨Z957,(R u36 Z1831 36),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4094⟩⟩,⟨⟨Z87,(R u21 Z1140 21),(R u121 Z2100 121),Z3357⟩,⟨(R u65 Z449 65),Z1358,Z2372,Z3746⟩,⟨(R (R (R u79 (R Z772 u75 75) 79) u80 80) u111 111),(R u32 Z1609 32),Z2643,Z4003⟩,⟨Z988,(R u101 Z1898 101),(R u121 Z2943 121),(R Z4129 u120 120)⟩⟩,⟨⟨(R u36 Z157 36),Z1180,(R Z2167 u122 122),Z3447⟩,⟨(R u78 (R u76 Z498 76) 78),(R u76 Z1434 76),Z2439,Z3813⟩,⟨Z894,(R u36 Z1728 36),(R (R Z2774 u53 53) u62 62),Z4026⟩,⟨Z1025,(R u101 Z1937 101),(R u121 Z3138 121),(R Z4152 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u85 Z1065 85),(R u101 Z2000 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z334 79),(R u57 Z1251 57),(R u76 Z2262 76),Z3519⟩,⟨(R (R u76 (R Z616 u75 75) 76) u80 80),(R u32 Z1511 32),Z2551,Z3901⟩,⟨Z929,Z1782,(R Z2832 u53 53),Z4056⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1106 85),Z2046,Z3318⟩,⟨(R u1 Z408 1),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2354 u14 14) u62 62),Z3649⟩,⟨(R u78 Z706 78),Z1566,Z2613,Z3985⟩,⟨Z968,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R u57 Z2926 57),Z4114⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1144 21),Z2112,Z3413⟩,⟨Z469,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2383,Z3753⟩,⟨(R u32 Z797 32),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2677,(R Z4009 u120 120)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1906 37),(R u121 Z3037 121),Z4134⟩⟩,⟨⟨Z173,(R u32 Z1191 32),Z2183,Z3471⟩,⟨(R u78 Z502 78),(R u21 Z1452 21),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3820⟩,⟨Z899,(R Z1737 u33 33),Z2797,(R Z4032 u62 62)⟩,⟨Z1030,Z1957,Z3187,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1073 85),(R u36 Z2017 36),Z3246⟩,⟨(R u79 Z344 79),(R u121 Z1271 121),(R u37 Z2281 37),Z3525⟩,⟨(R u79 (R u78 Z645 78) 79),(R u78 Z1536 78),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3908⟩,⟨Z936,Z1809,Z2852,(R Z4061 u120 120)⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1110 85),Z2064,Z3323⟩,⟨(R u1 Z417 1),(R Z1336 u122 122),(R u78 Z2362 78),Z3665⟩,⟨(R u78 Z717 78),Z1592,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3995⟩,⟨Z972,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2935 121),Z4119⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1158 85),Z2135,Z3422⟩,⟨(R u78 (R u76 Z486 76) 78),Z1389,Z2390,Z3757⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2736 85) 101),Z4015⟩,⟨Z1016,(R u37 Z1911 37),(R u121 Z3041 121),Z4140⟩⟩,⟨⟨(R u76 Z184 76),(R u32 Z1200 32),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3488⟩,⟨Z528,(R u21 Z1462 21),Z2478,Z3824⟩,⟨Z904,Z1758,(R Z2803 u120 120),Z4039⟩,⟨Z1035,(R u37 Z1961 37),Z3204,Z1035⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1078 21),(R u36 Z2023 36),(R Z3261 u111 111)⟩,⟨Z392,Z1282,(R u37 Z2291 37),Z3610⟩,⟨(R u78 Z651 78),(R u78 Z1546 78),Z2586,Z3913⟩,⟨Z945,(R Z1814 u100 100),Z2869,Z4084⟩⟩,⟨⟨(R u65 Z68 65),Z1129,(R u57 Z2076 57),Z3328⟩,⟨(R Z429 u137 137),(R Z1340 u122 122),(R u78 Z2368 78),Z3690⟩,⟨(R (R u78 Z721 78) u80 80),(R u79 Z1598 79),Z2630,Z3999⟩,⟨Z982,(R u101 Z1892 101),(R u121 Z2939 121),Z4124⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1168 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3428⟩,⟨(R u78 Z492 78),(R Z1393 u75 75),(R Z2406 u15 15),Z3773⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1723 36),Z2753,Z4021⟩,⟨Z1021,(R u101 Z1933 101),(R u57 Z3124 57),(R Z4146 u62 62)⟩⟩,⟨⟨(R u78 Z287 78),Z1220,(R (R Z2218 u75 75) u111 111),Z3496⟩,⟨(R u76 Z605 76),(R u85 Z1484 85),(R (R Z2486 u80 80) u111 111),Z3866⟩,⟨Z921,(R Z1762 u100 100),Z2813,Z4043⟩,⟨Z1040,(R u37 Z1972 37),(R Z3209 u122 122),Z1040⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R (R u21 (R Z1059 u5 5) 21) u53 53),(R u101 Z1988 101),Z3227⟩,⟨(R Z296 u69 69),(R u57 Z1242 57),Z2250,Z3505⟩,⟨(R (R u76 (R Z613 u75 75) 76) u80 80),Z1496,(R u121 Z2516 121),Z3898⟩,⟨Z926,(R u36 Z1773 36),(R Z2827 u53 53),Z4052⟩⟩,⟨⟨(R u1 Z37 1),(R u85 Z1103 85),(R u36 Z2030 36),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩,⟨(R Z404 u80 80),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2330,Z3644⟩,⟨(R u78 Z703 78),(R u32 Z1558 32),(R Z2593 u122 122),Z3982⟩,⟨Z959,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R u57 Z2923 57),(R Z4096 u120 120)⟩⟩,⟨⟨Z88,(R u21 Z1141 21),(R u121 Z2102 121),Z3359⟩,⟨(R u65 Z450 65),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u78 Z2373 78),Z3747⟩,⟨(R (R (R u79 (R Z773 u75 75) 79) u80 80) u111 111),(R u32 Z1614 32),Z2644,Z4004⟩,⟨Z989,(R u101 Z1901 101),(R u121 Z2944 121),(R Z4131 u62 62)⟩⟩,⟨⟨(R u36 Z160 36),Z1182,(R Z2168 u122 122),Z3449⟩,⟨(R u76 Z499 76),(R (R Z1442 u96 96) u124 124),Z2444,Z3814⟩,⟨Z896,Z1729,(R (R Z2777 u53 53) u62 62),Z4027⟩,⟨Z1026,(R u101 Z1938 101),(R u121 Z3143 121),Z4153⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u85 Z1066 85),(R Z2009 u111 111),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z335 79),Z1256,(R (R Z2270 u100 100) u124 124),Z3521⟩,⟨(R (R u76 Z617 76) u80 80),(R (R Z1525 u14 14) u62 62),Z2560,Z3902⟩,⟨Z930,Z1785,Z2849,Z4057⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1107 85),Z2052,Z3319⟩,⟨(R u1 Z411 1),Z1316,Z2358,Z3651⟩,⟨(R u78 Z707 78),Z1571,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3986⟩,⟨Z969,(R u37 Z1873 37),(R u57 Z2927 57),Z4115⟩⟩,⟨⟨(R u1 Z102 1),(R Z1154 u151 151),Z2117,Z3415⟩,⟨Z479,Z1369,Z2385,Z3754⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),(R (R (R u32 Z1630 32) u64 64) u160 160),(R (R (R Z2694 u100 100) u120 120) u124 124),(R Z4010 u120 120)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1907 37),(R u121 Z3038 121),Z4136⟩⟩,⟨⟨(R u76 Z175 76),(R u32 Z1193 32),Z2188,Z3472⟩,⟨(R u78 Z503 78),(R u21 Z1456 21),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3821⟩,⟨Z900,Z1755,Z2798,Z4033⟩,⟨Z1032,Z1958,Z3198,(R (R Z4163 u62 62) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 (R Z1075 u69 69) 85),Z2019,(R Z3258 u111 111)⟩,⟨(R u79 Z346 79),(R u121 Z1274 121),(R u37 Z2284 37),Z3555⟩,⟨(R u79 (R u78 Z647 78) 79),(R u78 Z1543 78),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3909⟩,⟨Z941,Z1810,(R Z2855 u120 120),(R Z4063 u62 62)⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1111 85),(R u57 Z2067 57),Z3325⟩,⟨(R u1 Z420 1),(R Z1337 u122 122),(R u78 Z2365 78),Z3666⟩,⟨(R (R u78 Z718 78) u80 80),(R u79 Z1595 79),Z2625,Z3996⟩,⟨Z979,(R u101 Z1889 101),(R u121 Z2936 121),(R Z4120 u120 120)⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1159 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3424⟩,⟨(R u76 Z488 76),(R Z1390 u75 75),Z2394,Z3765⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2742 85) 101),Z4016⟩,⟨Z1017,(R u37 Z1913 37),Z3105,Z4141⟩⟩,⟨⟨(R Z190 u100 100),Z1201,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3489⟩,⟨Z532,(R Z1470 u157 157),(R (R Z2483 u80 80) u111 111),Z3825⟩,⟨Z906,(R Z1759 u100 100),Z2806,Z4040⟩,⟨Z1036,(R u37 Z1969 37),(R Z3205 u122 122),Z1036⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1080 21),Z2025,(R Z3262 u111 111)⟩,⟨(R Z400 u80 80),Z1288,(R Z2299 u173 173),Z3612⟩,⟨(R u78 Z654 78),(R Z1548 u96 96),(R Z2588 u122 122),(R Z3914 u120 120)⟩,⟨Z946,(R u36 Z1819 36),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4086⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1130 21),(R u57 Z2080 57),Z3351⟩,⟨(R u65 Z437 65),Z1341,Z2369,Z3694⟩,⟨(R (R u78 Z723 78) u80 80),(R u79 Z1599 79),Z2639,Z4000⟩,⟨Z983,(R u101 Z1894 101),(R u121 Z2940 121),Z4125⟩⟩,⟨⟨(R Z139 u75 75),(R u85 Z1169 85),Z2152,Z3430⟩,⟨Z495,Z1422,(R Z2408 u15 15),Z3774⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1724 36),Z2765,Z4023⟩,⟨Z1022,(R u101 Z1934 101),(R (R Z3129 u53 53) u62 62),Z4147⟩⟩,⟨⟨(R u78 Z288 78),(R (R Z1230 u96 96) u120 120),(R (R Z2219 u75 75) u111 111),Z3498⟩,⟨(R u76 Z606 76),(R u85 Z1487 85),(R Z2487 u80 80),Z3868⟩,⟨Z922,Z1765,Z2814,Z4045⟩,⟨Z1041,(R u37 Z1974 37),(R Z3210 u122 122),Z1041⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1060 85),(R u101 Z1996 101),Z3231⟩,⟨(R u79 Z331 79),(R u57 Z1245 57),(R u76 Z2253 76),Z3506⟩,⟨(R (R u76 (R Z614 u75 75) 76) u80 80),Z1500,Z2541,Z3899⟩,⟨Z927,(R u36 Z1774 36),(R Z2829 u53 53),Z4054⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1104 85),Z2031,(R (R (R Z3316 u96 96) u120 120) u124 124)⟩,⟨(R Z405 u80 80),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2340,Z3645⟩,⟨(R u78 Z704 78),(R u32 Z1560 32),Z2594,Z3983⟩,⟨Z962,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R u57 Z2924 57),(R Z4100 u62 62)⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1142 21),(R u121 Z2106 121),Z3372⟩,⟨(R Z455 u75 75),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u78 Z2374 78),Z3749⟩,⟨(R (R (R u79 Z774 79) u80 80) u111 111),(R u32 Z1620 32),Z2645,Z4006⟩,⟨Z990,(R u101 (R Z1904 u69 69) 101),(R (R u121 Z2945 121) u122 122),Z4132⟩⟩,⟨⟨(R Z162 u12 12),(R u32 Z1187 32),(R Z2169 u122 122),Z3469⟩,⟨(R u76 Z500 76),Z1447,Z2450,Z3816⟩,⟨Z897,Z1730,(R (R Z2778 u53 53) u62 62),Z4029⟩,⟨Z1027,(R u101 Z1939 101),(R u121 Z3144 121),(R Z4155 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1068 85),Z2011,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z336,(R u121 Z1265 121),Z2276,Z3522⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u78 Z1532 78),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3905⟩,⟨Z932,(R Z1791 u33 33),Z2850,Z4058⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1108 85),(R (R Z2058 u100 100) u120 120),Z3321⟩,⟨(R u1 Z414 1),Z1322,(R u78 Z2359 78),Z3661⟩,⟨(R u78 Z715 78),(R Z1579 u15 15),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3990⟩,⟨Z970,(R u37 Z1875 37),(R u57 Z2928 57),Z4116⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1156 85),Z2122,Z3418⟩,⟨(R (R Z480 u12 12) u14 14),Z1372,Z2387,Z3755⟩,⟨Z830,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R (R (R Z2698 u100 100) u120 120) u124 124),(R Z4013 u62 62)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1908 37),(R u121 Z3039 121),(R Z4137 u120 120)⟩⟩,⟨⟨(R u76 Z178 76),(R u32 Z1197 32),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3473⟩,⟨(R u78 Z504 78),(R u21 Z1458 21),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3822⟩,⟨Z901,Z1756,Z2799,Z4034⟩,⟨Z1033,(R u37 Z1959 37),Z3199,(R Z4164 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1076,Z2021,Z3259⟩,⟨(R Z349 u69 69),(R u121 Z1277 121),(R u37 Z2287 37),Z3598⟩,⟨(R u79 (R u78 Z648 78) 79),Z1544,Z2579,Z3910⟩,⟨Z943,Z1811,(R Z2856 u120 120),Z4064⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1112 85),(R u57 Z2070 57),Z3326⟩,⟨(R u1 Z421 1),(R Z1338 u122 122),Z2366,Z3668⟩,⟨(R (R u78 Z719 78) u80 80),(R u79 Z1596 79),Z2626,Z3997⟩,⟨Z980,(R u101 Z1890 101),(R u121 Z2937 121),(R Z4122 u62 62)⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1166 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3425⟩,⟨(R u76 Z489 76),(R Z1391 u75 75),Z2399,Z3767⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2745 85) 101),Z4017⟩,⟨Z1019,(R Z1931 u166 166),(R u57 Z3117 57),Z4143⟩⟩,⟨⟨(R (R Z268 u5 5) u14 14),(R u32 Z1202 32),Z2198,Z3491⟩,⟨(R (R Z533 u12 12) u15 15),(R u85 Z1475 85),(R (R Z2484 u80 80) u111 111),Z3854⟩,⟨Z908,(R Z1760 u100 100),Z2811,Z4041⟩,⟨Z1038,(R u37 Z1970 37),(R Z3206 u122 122),Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1081 21),Z2027,(R Z3263 u111 111)⟩,⟨(R Z401 u80 80),Z1293,(R u101 Z2320 101),Z3613⟩,⟨(R u79 Z657 79),Z1553,(R Z2589 u122 122),(R Z3916 u62 62)⟩,⟨Z954,(R u36 Z1822 36),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4088⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1131 21),(R u121 Z2093 121),Z3352⟩,⟨(R u65 Z440 65),Z1352,(R u78 Z2370 78),Z3742⟩,⟨(R u79 Z764 79),(R Z1601 u96 96),Z2641,Z4001⟩,⟨Z984,(R u101 Z1895 101),(R u121 Z2941 121),Z4126⟩⟩,⟨⟨Z141,(R u85 Z1170 85),(R Z2164 u122 122),Z3441⟩,⟨(R u78 (R u76 Z496 76) 78),(R u76 Z1423 76),Z2435,Z3810⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1726 36),Z2766,Z4024⟩,⟨Z1023,(R u101 Z1935 101),(R u121 Z3132 121),Z4149⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z1232 u96 96) u120 120),(R Z2220 u75 75),Z3500⟩,⟨(R u76 Z607 76),(R u85 Z1488 85),Z2488,Z3870⟩,⟨Z923,(R u36 Z1770 36),Z2815,(R Z4046 u120 120)⟩,⟨(R u21 Z1044 21),(R Z1983 u167 167),Z3211,(R u21 Z1044 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u85 Z1064 85),(R u101 Z1997 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z333,(R u57 Z1248 57),(R u76 Z2256 76),Z3517⟩,⟨(R u76 (R Z615 u75 75) 76),(R u32 Z1501 32),Z2548,Z3900⟩,⟨Z928,(R u36 Z1775 36),(R Z2830 u53 53),Z4055⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1105 85),Z2035,Z3317⟩,⟨Z406,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2353 u14 14) u62 62),Z3647⟩,⟨(R u78 Z705 78),(R u32 Z1562 32),Z2610,Z3984⟩,⟨Z967,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R u57 Z2925 57),Z4102⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1143 21),(R u121 Z2109 121),Z3412⟩,⟨Z459,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u78 Z2375 78),Z3752⟩,⟨(R (R (R u79 (R Z775 u75 75) 79) u80 80) u111 111),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2646,Z4008⟩,⟨Z992,Z1905,(R u121 Z3036 121),Z4133⟩⟩,⟨⟨(R u76 Z172 76),Z1189,Z2170,Z3470⟩,⟨(R u76 Z501 76),(R u21 Z1449 21),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3817⟩,⟨Z898,Z1732,Z2796,(R Z4030 u120 120)⟩,⟨Z1028,(R u101 Z1941 101),(R u121 Z3150 121),(R Z4159 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1069 85),(R u36 Z2016 36),(R (R Z3237 u59 59) u191 191)⟩,⟨(R u79 Z343 79),(R u121 Z1268 121),(R u37 Z2278 37),Z3524⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1533,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3907⟩,⟨Z934,Z1808,Z2851,Z4060⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1109 85),(R (R Z2060 u100 100) u120 120),Z3322⟩,⟨(R u1 Z415 1),Z1328,Z2361,Z3663⟩,⟨(R u78 Z716 78),(R u79 Z1591 79),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3992⟩,⟨Z971,(R u37 Z1879 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4117⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1157 85),Z2124,Z3420⟩,⟨(R (R Z481 u12 12) u14 14),(R Z1388 u75 75),Z2388,Z3756⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R (R (R Z2699 u100 100) u120 120) u124 124),(R Z4014 u62 62)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1910 37),(R u121 Z3040 121),(R Z4139 u62 62)⟩⟩,⟨⟨(R u76 Z181 76),(R u32 Z1199 32),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3475⟩,⟨Z505,(R u21 Z1461 21),Z2473,Z3823⟩,⟨Z903,Z1757,(R Z2802 u120 120),Z4037⟩,⟨Z1034,(R u37 Z1960 37),Z3200,(R Z4167 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1077 21),(R u36 Z2022 36),(R Z3260 u111 111)⟩,⟨Z370,(R u121 Z1280 121),(R u37 Z2290 37),Z3604⟩,⟨(R u78 Z650 78),(R u78 Z1545 78),Z2580,Z3911⟩,⟨Z944,(R Z1813 u100 100),Z2862,Z4082⟩⟩,⟨⟨(R u65 Z67 65),Z1128,(R u57 Z2074 57),Z3327⟩,⟨(R u1 Z423 1),(R Z1339 u122 122),Z2367,Z3670⟩,⟨(R (R u78 Z720 78) u80 80),Z1597,Z2627,Z3998⟩,⟨Z981,(R u101 Z1891 101),(R u121 Z2938 121),Z4123⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1167 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3427⟩,⟨(R u78 Z491 78),(R Z1392 u75 75),(R Z2404 u15 15),Z3769⟩,⟨(R u85 (R u65 Z862 65) 85),Z1712,(R u101 (R u85 Z2746 85) 101),Z4018⟩,⟨Z1020,(R u101 Z1932 101),(R u57 Z3118 57),(R Z4144 u120 120)⟩⟩,⟨⟨(R u78 Z284 78),Z1214,(R Z2217 u111 111),Z3495⟩,⟨(R (R Z534 u12 12) u15 15),(R u85 Z1481 85),(R (R Z2485 u80 80) u111 111),Z3865⟩,⟨Z920,(R Z1761 u100 100),Z2812,Z4042⟩,⟨Z1039,(R u37 Z1971 37),(R Z3207 u122 122),Z1039⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1083 21),(R u36 Z2028 36),Z3293⟩,⟨Z402,Z1296,(R Z2325 u111 111),Z3635⟩,⟨(R u79 Z660 79),(R u32 Z1554 32),(R Z2591 u122 122),Z3917⟩,⟨Z956,(R u36 Z1825 36),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4090⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1133 21),(R u121 Z2096 121),Z3353⟩,⟨(R u65 Z441 65),Z1355,(R u78 Z2371 78),Z3745⟩,⟨(R (R u79 (R Z771 u75 75) 79) u80 80),(R u32 Z1608 32),Z2642,Z4002⟩,⟨Z985,(R u101 Z1896 101),(R u121 Z2942 121),Z4128⟩⟩,⟨⟨(R u36 Z151 36),(R u85 Z1171 85),(R Z2166 u122 122),Z3443⟩,⟨(R u78 (R u76 Z497 76) 78),(R u76 Z1428 76),Z2437,Z3811⟩,⟨Z883,(R u36 Z1727 36),Z2769,Z4025⟩,⟨Z1024,(R u101 Z1936 101),(R u121 Z3137 121),(R Z4150 u120 120)⟩⟩,⟨⟨(R u78 Z291 78),Z1235,(R (R Z2221 u75 75) u111 111),Z3501⟩,⟨(R u76 Z611 76),(R u85 Z1490 85),(R u57 Z2490 57),Z3871⟩,⟨Z924,(R u36 Z1771 36),Z2823,(R Z4048 u62 62)⟩,⟨(R u21 Z1046 21),(R u101 Z1985 101),Z3225,(R u21 Z1046 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
