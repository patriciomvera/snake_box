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
private def s2749055 : Store4 := (node (node (node (node (node (lf 57349) (lf 1053944579064430754) (lf 62128917192781) (lf 16980598971)) (node (lf 13758505101) (lf 3691405331) (lf 14698569883) (lf 3195173)) (node (lf 14496727176) (lf 139100905971885) (lf 1062977070778040516) (lf 10939924496)) (node (lf 25841275035655) (lf 5436399685) (lf 140203907735783) (lf 116560447045686))) (node (node (lf 873787397950718084) (lf 15906218125) (lf 5839167571) (lf 8523825262)) (node (lf 7674638247921714299016) (lf 99517816152213) (lf 139103053717709) (lf 3309875)) (node (lf 14832328853) (lf 12819292335) (lf 8781695141208057757862) (lf 12080021539)) (node (lf 100617059360903) (lf 1695939) (lf 62129789829168) (lf 2064579))) (node (node (lf 13221798021) (lf 16040452263) (lf 51132995510293) (lf 3187075)) (node (lf 945853788618653843) (lf 105015777091751) (lf 2089179) (lf 3293521)) (node (lf 303139) (lf 1859779) (lf 1941613) (lf 1925155)) (node (lf 97318121824421) (lf 15906513101) (lf 9445818463007429755056) (lf 139652339056726))) (node (node (lf 1140924423) (lf 91882494582086001678942224) (lf 47834259308566) (lf 3162391)) (node (lf 14295408773) (lf 8254906427) (lf 1594330349893869602) (lf 3260781)) (node (lf 88253503491431971867082756) (lf 1026932878448541828) (lf 139104127393965) (lf 15771959336)) (node (lf 8560081976655523119240) (lf 16040730831) (lf 1859763) (lf 16108052592)))) (node (node (node (lf 286727) (lf 7315267629) (lf 6510223377) (lf 141304224768189)) (node (lf 918828891648401540) (lf 12148170899) (lf 1567305453124927564) (lf 3162407)) (node (lf 118759605043336) (lf 1564735) (lf 1062977070777794724) (lf 13087408144)) (node (lf 56627600613383) (lf 5369282628) (lf 140203907735727) (lf 126456051843126))) (node (node (lf 4630585349) (lf 7449485359) (lf 5839151123) (lf 69827176546366)) (node (lf 1204243) (lf 846777897163571348) (lf 9298167940976811344076) (lf 3227973)) (node (lf 120956615032972) (lf 1144019321196298414) (lf 132506789404901) (lf 1597475)) (node (lf 6715398561535624495238) (lf 1053962173398220994) (lf 141303419363537) (lf 125358553464916))) (node (node (lf 2617319431) (lf 8781505959783715618958) (lf 50583239688212) (lf 3260675)) (node (lf 1243022085866012676) (lf 1107986675685277862) (lf 2089167) (lf 3277149)) (node (lf 1351843) (lf 6778691653) (lf 1639371844329701452) (lf 2064419)) (node (lf 128104984289447) (lf 15906611405) (lf 811091) (lf 131956428636256))) (node (node (lf 9740061023700435124228) (lf 97318390276241) (lf 1108004270019068102) (lf 3293463)) (node (lf 14295670933) (lf 16845889723) (lf 59930162520101) (lf 3244399)) (node (lf 95119098552453) (lf 5302181895) (lf 69826572574823) (lf 100067638165556)) (node (lf 385069) (lf 1958095) (lf 17114783959) (lf 139654083887216)))) (node (node (node (lf 1204357) (lf 3984766962290204639244) (lf 123709085573265) (lf 139104127525053)) (node (lf 13892722831) (lf 1482805) (lf 139103053766869) (lf 3326247)) (node (lf 1269907) (lf 8523341879) (lf 60480052543526) (lf 125353990062096)) (node (lf 88859811084653856798556166) (lf 647245) (lf 131407143362735) (lf 139650191573046))) (node (node (lf 9463472261) (lf 4228243471) (lf 14295916691) (lf 9445881521099734106302)) (node (lf 1812127763) (lf 1499191) (lf 15101255887) (lf 3342663)) (node (lf 12819062927) (lf 4094042145) (lf 131957033582820) (lf 14362001443)) (node (lf 26940786663461) (lf 7315529805) (lf 141303419314353) (lf 16913170516))) (node (node (lf 4765048839) (lf 7583703087) (lf 990910679573217476) (lf 3350935)) (node (lf 14295408787) (lf 12416639157) (lf 6510313552) (lf 3162467)) (node (lf 1351717) (lf 46734412128261) (lf 139104396091621) (lf 98967321215016)) (node (lf 101716705222821) (lf 5436465223) (lf 2056439) (lf 15772450916))) (node (node (lf 9731907717) (lf 797232803100295312) (lf 15101272277) (lf 3293467)) (node (lf 1252030384766599174) (lf 1548349) (lf 59380406698020) (lf 3342703)) (node (lf 125905424130181) (lf 56630687948871) (lf 69826572574767) (lf 123157382692916)) (node (lf 1433773) (lf 6510223439) (lf 16577650871) (lf 1433773)))) (node (node (node (lf 1335431) (lf 12684992677) (lf 132505178579089) (lf 1139548160517701820)) (node (lf 1187857) (lf 32988906012708) (lf 139103322218709) (lf 3309867)) (node (lf 14698373275) (lf 11732696719070832541742) (lf 128108608413863) (lf 16912613392)) (node (lf 127005338443943) (lf 1695949) (lf 62129856946257) (lf 15302418532))) (node (node (lf 11074117765) (lf 12819243183) (lf 8043744303020015894674) (lf 141304224686305)) (node (lf 3025491222364862709779) (lf 34088551858198) (lf 1843407) (lf 3260747)) (node (lf 12751945870) (lf 4026925088) (lf 1941739) (lf 15301640227)) (node (lf 26391030841380) (lf 6241755149) (lf 9445818464107210014896) (lf 126458199326806))) (node (node (lf 13355835527) (lf 3288670225) (lf 990910679573102740) (lf 3178773)) (node (lf 1220741) (lf 4228358203) (lf 17248821465) (lf 3342691)) (node (lf 55528894308389) (lf 117111747289221) (lf 139104396091565) (lf 117659019165736)) (node (lf 128104984289417) (lf 7449731087) (lf 2056419) (lf 15772467302))) (node (node (lf 1206988890464952324) (lf 3691421747) (lf 8255152219) (lf 3244321)) (node (lf 14563844233) (lf 12685107381) (lf 130307766132933) (lf 3219847)) (node (lf 8412490009117514285188) (lf 127007486173319) (lf 13503584177088541540430) (lf 131953475846196)) (node (lf 1532079) (lf 53331750412305) (lf 8255135803) (lf 1532079))))) (node (node (node (node (lf 155653) (lf 1417261) (lf 53331750395921) (lf 17114816699)) (node (lf 112711552868493) (lf 92484965266054652776169490) (lf 1810525) (lf 3227941)) (node (lf 14497022100) (lf 16980091061) (lf 1062977070778040484) (lf 92368640737296)) (node (lf 56628003282983) (lf 4765294601) (lf 132507192058063) (lf 117659958689846))) (node (node (lf 1089541) (lf 1433647) (lf 6107603027) (lf 69827176546366)) (node (lf 936845489248256140) (lf 103916265447589) (lf 14832804045) (lf 3178813)) (node (lf 12684845197) (lf 140200551833775) (lf 9076843046387410583718) (lf 12080930868)) (node (lf 127005875364007) (lf 1925327) (lf 62129789599792) (lf 17047249022))) (node (node (lf 7231862348606289805445) (lf 12819226767) (lf 50583239802948) (lf 3195139)) (node (lf 1220629) (lf 855785096552530086) (lf 17114521807) (lf 3277139)) (node (lf 319523) (lf 1613893) (lf 62129722662989) (lf 1925283)) (node (lf 128104447402149) (lf 14832738501) (lf 1007715) (lf 125359358771296))) (node (node (lf 2751537159) (lf 97318524493969) (lf 5839044630) (lf 3211543)) (node (lf 14295670933) (lf 4501284810151336230938) (lf 15504023779) (lf 3309933)) (node (lf 88255274378863047984037892) (lf 1630279) (lf 8855504637150434525356) (lf 131952670539816)) (node (lf 8560118005452542083208) (lf 1695943) (lf 1728691) (lf 2064619)))) (node (node (node (lf 286739) (lf 4094009381) (lf 7583965201) (lf 139105067180221)) (node (lf 9731956871) (lf 12550856883) (lf 1567303803656110156) (lf 3211559)) (node (lf 155035032051730) (lf 4228341815) (lf 1892455) (lf 116557896908816)) (node (lf 56628540203047) (lf 4698177544) (lf 132507191861423) (lf 15772074038))) (node (node (lf 2483200005) (lf 4228243495) (lf 12470404365078758055954) (lf 17249067247)) (node (lf 1543675923) (lf 828761849185206420) (lf 15101288663) (lf 3211591)) (node (lf 120958896783508) (lf 4228358193) (lf 128108608659625) (lf 1597603)) (node (lf 8486322024707362447522) (lf 1679437) (lf 141303419347177) (lf 126458065109076))) (node (node (lf 4764803079) (lf 1450033) (lf 117112149942421) (lf 3293443)) (node (lf 1243039678052057092) (lf 1107989974287311014) (lf 1144037465285902542) (lf 3293533)) (node (lf 1368227) (lf 5704818693) (lf 1639371844329701420) (lf 2064547)) (node (lf 101716168335497) (lf 15906480269) (lf 811059) (lf 16913268832))) (node (node (lf 9731907719) (lf 132503030833321) (lf 123709622509781) (lf 3326231)) (node (lf 117110136283269) (lf 12550824091) (lf 55531981545509) (lf 3260783)) (node (lf 125905692598437) (lf 6912925767) (lf 62129856897103) (lf 13087703092)) (node (lf 483373) (lf 1695887) (lf 17114783927) (lf 17047715966)))) (node (node (node (lf 1335429) (lf 11879686309) (lf 132505178595473) (lf 1153060609606910172)) (node (lf 11745222791) (lf 33538661834789) (lf 14832853205) (lf 3162411)) (node (lf 1532059) (lf 8523341871) (lf 56631426072614) (lf 126453501706256)) (node (lf 88859811120685952352403462) (lf 745549) (lf 8855513644349823500462) (lf 14228676692))) (node (node (lf 10000343173) (lf 7449600047) (lf 14698602707) (lf 141304359002353)) (node (lf 3422740499) (lf 30239992635415) (lf 17114603735) (lf 3162443)) (node (lf 1269903) (lf 4161241136) (lf 128108541542568) (lf 14362632278)) (node (lf 22542605918217) (lf 6241755205) (lf 132506789224625) (lf 139652204838996))) (node (node (lf 11208302727) (lf 3288703017) (lf 990910679573217428) (lf 3211529)) (node (lf 12147925139) (lf 12416639145) (lf 6510313504) (lf 3195235)) (node (lf 29140078370853) (lf 55531042021381) (lf 132507057823949) (lf 100066832859176)) (node (lf 97318121808009) (lf 7449747535) (lf 2023651) (lf 131956697071716))) (node (node (lf 11342520453) (lf 1080961229026328744) (lf 123159866687700) (lf 3326235)) (node (lf 1252047976952643590) (lf 4094124085) (lf 55531914428452) (lf 3252619)) (node (lf 125906229502117) (lf 56630687883271) (lf 69826438291535) (lf 125356405981236)) (node (lf 1532077) (lf 7583965263) (lf 2056315) (lf 1532077)))) (node (node (node (lf 1597575) (lf 11611185293) (lf 132506252353681) (lf 1153060608667254972)) (node (lf 114910844559503) (lf 32988906012692) (lf 15101305045) (lf 3326251)) (node (lf 12550627475) (lf 12819325111) (lf 131407143297191) (lf 139647641436176)) (node (lf 100616656707719) (lf 1679555) (lf 62129856716849) (lf 15436636262))) (node (node (lf 13221601413) (lf 16040468655) (lf 1744981) (lf 141304291786976)) (node (lf 12013707411) (lf 30239925518358) (lf 2089185) (lf 3293515)) (node (lf 6509830161) (lf 1614019) (lf 1958123) (lf 15302156388)) (node (lf 22542538801160) (lf 3984911095072614285324) (lf 8892402629997261095088) (lf 15772336214))) (node (node (lf 13356032135) (lf 7583703081) (lf 1761367) (lf 3227925)) (node (lf 1482901) (lf 4094124083) (lf 1153045214430691536) (lf 3178861)) (node (lf 55528088969221) (lf 125907840311429) (lf 132507057627309) (lf 123156577386536)) (node (lf 128105521160329) (lf 495439944778039310) (lf 2056403) (lf 131956831289446))) (node (node (lf 1207006482650996740) (lf 3959857203) (lf 549489738181656602) (lf 3293473)) (node (lf 14564139157) (lf 139100906021045) (lf 130307766132901) (lf 3309947)) (node (lf 8412526040113556504708) (lf 127008023044231) (lf 13503521126143398363182) (lf 16912908340)) (node (lf 1925295) (lf 62127843434513) (lf 1702429936633724986) (lf 1925295))))) (node (node (node (node (lf 286725) (lf 3288703013) (lf 62127843418129) (lf 16846119099)) (node (lf 11610988677) (lf 12282405043) (lf 53332555817045) (lf 3309861)) (node (lf 118759605043336) (lf 16980091053) (lf 1044961022799544484) (lf 98965710602256)) (node (lf 30239321546759) (lf 5436399625) (lf 132507192058031) (lf 123157516910646))) (node (node (lf 1409359877) (lf 3288719399) (lf 5704933395) (lf 8523825214)) (node (lf 936845489248256136) (lf 101716973625493) (lf 16980353237) (lf 3326271)) (node (lf 14832607387) (lf 17114325175) (lf 9076870068535266164902) (lf 12214255651)) (node (lf 127005338427527) (lf 1794243) (lf 62129655382064) (lf 117661971955796))) (node (node (lf 1105927) (lf 16040583343) (lf 50583239802900) (lf 3227907)) (node (lf 46732801122323) (lf 9076653869361651925158) (lf 1761487) (lf 3178845)) (node (lf 417827) (lf 5704884293) (lf 62129722662957) (lf 16107044899)) (node (lf 101716705222823) (lf 15906480325) (lf 1007699) (lf 126458870415456))) (node (node (lf 2751537157) (lf 132503030849705) (lf 119311441748167) (lf 3227927)) (node (lf 12147925125) (lf 12819341499) (lf 8634112179769926238370) (lf 3342701)) (node (lf 88255274414894044026257412) (lf 5839118407) (lf 9298240007368015970476) (lf 16912810024)) (node (lf 8560118009301034123400) (lf 16040714439) (lf 1126035161941164210) (lf 17047576702)))) (node (node (node (lf 1161947396767268868) (lf 7315234853) (lf 62128917192721) (lf 141304224653501)) (node (lf 96216999387271) (lf 12282388627) (lf 123709890978005) (lf 3227943)) (node (lf 155037179535378) (lf 8523341883) (lf 61029808136231) (lf 117657408552976)) (node (lf 56628540137479) (lf 5369282568) (lf 140203773452495) (lf 131953610063926))) (node (node (lf 4630683653) (lf 3154436111) (lf 14430150867) (lf 17249067199)) (node (lf 3422724115) (lf 846776247694688404) (lf 17114603739) (lf 3227975)) (node (lf 120958896783500) (lf 4228358177) (lf 132506789404841) (lf 14227767331)) (node (lf 8486285992611741450374) (lf 5436448837) (lf 141303419347153) (lf 15772319828))) (node (node (lf 2617434119) (lf 3288719401) (lf 121510599237829) (lf 3318163)) (node (lf 1220755) (lf 1107989974220161190) (lf 1843297) (lf 3342685)) (node (lf 1466531) (lf 6778560517) (lf 1639371844329504812) (lf 17046683683)) (node (lf 128105521160359) (lf 8707854109071898083468) (lf 679987) (lf 139653010145376))) (node (node (lf 92918464454791) (lf 132503030833297) (lf 14564384981) (lf 3162395)) (node (lf 47832446984211) (lf 16845856923) (lf 59930162274341) (lf 3285391)) (node (lf 99517145063557) (lf 5839052807) (lf 62129856897071) (lf 116560312827956)) (node (lf 483363) (lf 16040714383) (lf 16577781975) (lf 483363)))) (node (node (node (lf 1597573) (lf 12685025453) (lf 132506252353741) (lf 1153060609606910140)) (node (lf 13892706439) (lf 29140480991253) (lf 16980353243) (lf 3195179)) (node (lf 1794203) (lf 69823216705591) (lf 60480052314150) (lf 15771762704)) (node (lf 100617059377319) (lf 745551) (lf 9372026984762365821102) (lf 14362894422))) (node (node (lf 11074084997) (lf 4058562945784431820814) (lf 14430134419) (lf 141304359002337)) (node (lf 5570224147) (lf 34638307581975) (lf 1843415) (lf 3195211)) (node (lf 1564827) (lf 4161241120) (lf 131957033582760) (lf 15033172003)) (node (lf 26940786663433) (lf 7315497029) (lf 141303419117745) (lf 123159664394326))) (node (node (lf 13355786375) (lf 3288702993) (lf 972894631594852500) (lf 3178765)) (node (lf 14295408787) (lf 12416622761) (lf 6510215200) (lf 3228003)) (node (lf 55528357437477) (lf 11953940565911115702276) (lf 132507057823917) (lf 13087604776)) (node (lf 101716705222793) (lf 7449731143) (lf 2023635) (lf 16913301604))) (node (node (lf 11342585993) (lf 1080961229026328720) (lf 1794139) (lf 3178785)) (node (lf 1252047979033059334) (lf 4094074925) (lf 486444291670442020) (lf 3162491)) (node (lf 125906229436549) (lf 12027736550504854511622) (lf 69826438291503) (lf 126455917625396)) (node (lf 1925293) (lf 5436465169) (lf 8523833435) (lf 1925293)))) (node (node (node (lf 1335443) (lf 15906218149) (lf 1080987069898670284) (lf 2089087)) (node (lf 792713258540826760) (lf 29140413874196) (lf 139103322218701) (lf 3211569)) (node (lf 10403094669) (lf 140200551866551) (lf 9076870068535266394310) (lf 11274616867)) (node (lf 127005875314855) (lf 1794253) (lf 62129722499121) (lf 1925315))) (node (node (lf 11074183301) (lf 12819226791) (lf 51132995625029) (lf 141304157569248)) (node (lf 14161191059) (lf 34088551759894) (lf 17114554583) (lf 3342667)) (node (lf 158336117121040) (lf 1630403) (lf 1925347) (lf 15435874339)) (node (lf 26391030841352) (lf 14027432133) (lf 9445818464107209818288) (lf 131955757547606))) (node (node (lf 891803995215036551) (lf 62125695639569) (lf 5839142982) (lf 3293461)) (node (lf 1745045) (lf 8254890043) (lf 1859683) (lf 3195245)) (node (lf 55528894341157) (lf 125908377182341) (lf 139104127590605) (lf 125355600674856)) (node (lf 6789194545579406164104) (lf 14027448519) (lf 2056371) (lf 16913317990))) (node (node (lf 9731940485) (lf 3557187603) (lf 1810651) (lf 3326241)) (node (lf 14564139145) (lf 16980091067) (lf 128108474179749) (lf 3342715)) (node (lf 1368103) (lf 963883583311200390) (lf 13503584177088541343790) (lf 139650057355316)) (node (lf 1532067) (lf 6510223437) (lf 17114833147) (lf 1532067))))) (node (node (node (node (lf 155655) (lf 4094042157) (lf 7584096337) (lf 141304224768237)) (node (lf 13758734477) (lf 12550840499) (lf 53332555767885) (lf 3326245)) (node (lf 14497022088) (lf 1135011022429913260) (lf 1062975421309026468) (lf 100065222246416)) (node (lf 56628540153895) (lf 5436383241) (lf 140203907735759) (lf 125356540198966))) (node (node (lf 2483101701) (lf 4228259887) (lf 6107619411) (lf 8523726910)) (node (lf 936845489248239752) (lf 846777897163571364) (lf 16980353229) (lf 3350935)) (node (lf 103364428988556) (lf 17114325167) (lf 9076870067985174806694) (lf 12215148598)) (node (lf 127005875298439) (lf 1925339) (lf 141303419363561) (lf 123159530176596))) (node (node (lf 1543577607) (lf 16040452239) (lf 46734747664404) (lf 3252619)) (node (lf 46732801122309) (lf 1107989974287311026) (lf 2089175) (lf 3195229)) (node (lf 811043) (lf 6778626117) (lf 62129722466349) (lf 16107462768)) (node (lf 97318121824393) (lf 13758931085) (lf 1007667) (lf 15772418144))) (node (node (lf 2751602697) (lf 132503030849681) (lf 14564384967) (lf 3277079)) (node (lf 14295408773) (lf 12685107355) (lf 1876069) (lf 3211631)) (node (lf 99517413531813) (lf 6912860231) (lf 1957999) (lf 139649252048936)) (node (lf 8560118009301034107016) (lf 13893165199) (lf 17114783975) (lf 16913399920)))) (node (node (node (lf 1106053) (lf 7315365933) (lf 101553901350691461298487312) (lf 141304224522429)) (node (lf 11745239183) (lf 12550824083) (lf 139103322218715) (lf 3309863)) (node (lf 155037179789339) (lf 4228309039) (lf 60480052543558) (lf 123154966773776)) (node (lf 88858040197222780681601030) (lf 5369266184) (lf 140203773452463) (lf 16912924726))) (node (node (lf 4630814725) (lf 7449468967) (lf 14698586323) (lf 140204578824383)) (node (lf 5570207763) (lf 846777897163456660) (lf 1843419) (lf 3293511)) (node (lf 120958896734348) (lf 4228259873) (lf 132506789388457) (lf 14228414548)) (node (lf 1384489) (lf 6241787981) (lf 141303419314385) (lf 131955623329876))) (node (node (lf 4764917767) (lf 62125695688745) (lf 119311307415701) (lf 3326211)) (node (lf 12147925139) (lf 101717107974313) (lf 53332555735073) (lf 3318163)) (node (lf 1859747) (lf 55531042086981) (lf 1639370194458083372) (lf 17046986878)) (node (lf 128104447402121) (lf 1695823) (lf 67076786634802) (lf 126459138850916))) (node (node (lf 11342520455) (lf 132503030800529) (lf 15101272279) (lf 3244315)) (node (lf 47832446984199) (lf 9224227824150620029082) (lf 59380406698052) (lf 3309935)) (node (lf 125906229469349) (lf 6912794631) (lf 69826572574799) (lf 117659824472116)) (node (lf 1342104577880981538) (lf 1712209) (lf 16577781943) (lf 1342104577880981538)))) (node (node (node (lf 1204359) (lf 15906250925) (lf 123709085556881) (lf 1153060609606779068)) (node (lf 13892968591) (lf 33538661720085) (lf 123709890928845) (lf 3244331)) (node (lf 12550627475) (lf 69823216672815) (lf 135805726957799) (lf 131951059927056)) (node (lf 96218610196615) (lf 181425459019852) (lf 1974385) (lf 15033983072))) (node (node (lf 13221568645) (lf 11879702695) (lf 14698569875) (lf 141304358904033)) (node (lf 3422773267) (lf 34088551858214) (lf 17114603727) (lf 3244363)) (node (lf 1564815) (lf 4161142816) (lf 131957033566376) (lf 15033720928)) (node (lf 26940786647049) (lf 7315628109) (lf 9445818464107210014928) (lf 125358687682646))) (node (node (lf 11208351879) (lf 7583703085) (lf 990909030104334484) (lf 3195149)) (node (lf 117110136283283) (lf 101717040857256) (lf 53332488618016) (lf 3309923)) (node (lf 29139809902597) (lf 125908377247941) (lf 139104396091597) (lf 116559507521576)) (node (lf 128105521225897) (lf 5302181903) (lf 2023603) (lf 139653278580836))) (node (node (lf 756683911430455428) (lf 1466419) (lf 6241869907) (lf 3211553)) (node (lf 12416360585) (lf 1423171021246464044) (lf 59380406452260) (lf 3187075)) (node (lf 6641602578041397330052) (lf 127008023109831) (lf 69826438094895) (lf 15772057652)) (node (lf 1433763) (lf 62128917192783) (lf 8523833403) (lf 1433763)))) (node (node (node (lf 1597587) (lf 15906349229) (lf 1728595) (lf 69827243663423)) (node (lf 936828446616682632) (lf 32988905898004) (lf 16980386013) (lf 3195187)) (node (lf 12684845205) (lf 17114325179) (lf 9076870068535266394278) (lf 11275624488)) (node (lf 127004935774343) (lf 1925325) (lf 62129789829200) (lf 16107724912))) (node (node (lf 13221666949) (lf 11745419407) (lf 51132995624981) (lf 3162371)) (node (lf 14161240211) (lf 101717107957927) (lf 1794263) (lf 3211601)) (node (lf 1335331) (lf 1728707) (lf 2056427) (lf 15436374118)) (node (lf 26391030824968) (lf 14832771277) (lf 9445818464106941382832) (lf 16913186902))) (node (node (lf 1122313) (lf 7583703057) (lf 5839142934) (lf 3326229)) (node (lf 12147925125) (lf 4228341811) (lf 6913040483) (lf 3244397)) (node (lf 55528894275589) (lf 954875284410613892) (lf 139104127590573) (lf 126455112319016)) (node (lf 8560118009301034123428) (lf 1712335) (lf 1859795) (lf 139653412798566))) (node (node (lf 11611021453) (lf 3959873587) (lf 1794203) (lf 3178789)) (node (lf 12349243528) (lf 12685058221) (lf 130307497435301) (lf 9663963152)) (node (lf 30239724216359) (lf 1035941177349128326) (lf 13503584176538181550126) (lf 13087719478)) (node (lf 1925307) (lf 7583965261) (lf 16980599003) (lf 1925307))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11723f6c36b08b9 0x175c16547ef86e2 0xa1416342c38586 0x3940b682ae8597) (w 0x1fce210845e8fe3 0x1fd606c80db02ed 0x1fde10c821b024d 0x2223fcc5c50c49)) (q (w 0xdac23147fb878e 0xc5c0bf82b68ffb 0x19fc34b816303de 0x18fc32286410c8e) (w 0x178428f47ff801a 0x15a431148018bae 0x154401f83609007 0x17fc309845108a6))) (q (q (w 0x171c15c4805885e 0x12bc1d448078c4a 0x173422f48098972 0x20362ed84529017) (w 0x9e415c480f8c26 0x204e2fe86129023 0xca6147828d0651 0x1dca40ac4210889)) (q (w 0x205e3bc877b0aa2 0x1ebc3d885510f51 0x206e2e886129033 0x114a40ec4df0a1d) (w 0x1544409481f81c6 0x1d9c3b2875d1043 0x1be435a48238ec6 0x1b8637686e0904b)))) (q (q (q (w 0xb0a413c5fd0c2d 0x17242794829864a 0x17ac19282c69057 0x20be2a88500905b) (w 0x1882418c2790539 0x20d622e88338b8a 0x80241bc5fd0c29 0x5240b3816f0fa2)) (q (w 0x20ee18886249073 0x3c241ec635104d 0x198c079483f8cc6 0x210e06d80fe9083) (w 0x211601380251061 0x8b6118822d056d 0x1862118c3cb0c31 0x212624188478a82))) (q (q (w 0x212e3b480e30f01 0x19a2426c5510c35 0x177430a464d8c9a 0x1df407187b28cd3) (w 0x1de407187ae909f 0x214e2b485a290a3 0x1aea42ac5f30c49 0x7bc1cb86990d9e)) (q (w 0x21660cd82c890af 0x35c42dc2890551 0xf5c1ec883490bb 0xf660b382ae87af) (w 0x1a6e0f786510d35 0xb1a42fc42d08a5 0x1fe422e48618bd6 0x21960cd82c290c7))))) (q (q (q (q (w 0xb1a433c421088d 0x172c2794869851a 0x21b6181861690d7 0x21be3ac82d50edd) (w 0x1db2332c6f30cc9 0x114a438c0db01ba 0xb4c3b44873894a 0xb443a948758ea2)) (q (w 0x19aa43ac87505aa 0x21de078866b8ca2 0x186a43cc2130401 0x30243dc4a70aae) (w 0x21fe146887d8222 0xc0c154488181aa 0x22160ca82c29107 0x3a4441c2851105))) (q (q (w 0xc7618e8200910f 0x78a444c4df09e5 0x186a445c1490296 0x17d4312488d8a82) (w 0x22462a885b6911f 0x224e2ea85e30591 0x111a44ac2770591 0x1a640f748978b9a)) (q (w 0x226624f84da8d33 0x21b244dc5690c4d 0x15a4287489d893e 0x1fe422f489f89be) (w 0x228e2f882c89143 0x22960a5814d0e4e 0xada453c159053d 0x11fc26548a98622)))) (q (q (q (w 0x22b609c83e31157 0x1b9a302c6050bc9 0x15ec412c397104a 0x22a42e3883a915f) (w 0x22ce37986449163 0x159245ac00d0d2e 0x22de2808505043a 0x22e617d83010401)) (q (w 0xe5c00688b30d6d 0x22ee13c82989167 0x140a45ec13b09ad 0x9e415b48bf8aba) (w 0xbf418282009183 0x193e328864e9187 0x13ba328c2890181 0x802462c4430b92))) (q (q (w 0xaac154831b0432 0x1792463c2850596 0x34c42d48c98516 0x232e0ac81b890b7) (w 0x1172466c28b0401 0xc4446048cf8842 0x234e2ff85e491a3 0x13ca46ac1510539)) (q (w 0x85c2db48d782b2 0x180c10048d98b7e 0x236e12583388c07 0x135246ec25b0379) (w 0xd2422148df881a 0x238e1f784d691c3 0x191632386450019 0x191e14e85cd0889)))))) (q (q (q (q (q (w 0x1dca302c4330c09 0x1a6c37848e58692 0x23a61a4878691cf 0xb1a475c24b066d) (w 0x23b60a581a3119a 0x1792477c0c30891 0x804476828b05d2 0x802478c1a30296)) (q (w 0xc2431148f38332 0x23de203838c91eb 0x135a45ac8b503dd 0x171c14d48f98812) (w 0x23f6203838891f7 0xada34bc69703dd 0x170c27748ff8b96 0x1ade35b83969203))) (q (q (w 0xbfe17f82f90401 0x2322481c3490711 0x71410081a90c02 0x52c2df88d9046e) (w 0x23662ee82ac838b 0xa72482c25b1195 0x8641544907912e 0x242e099809c9213)) (q (w 0x140a486c07d025d 0x171c312490f8abe 0x244e24384429223 0x18fe320863f0019) (w 0x18c2301c53f0c05 0xc3447346418bfa 0x188431282330af6 0x24561ae850491cf)))) (q (q (q (w 0x4aa48bc5cd08c1 0x1fc05149198222 0x19b637b866c9237 0x116248ec26d0145) (w 0xa342f2491f86ba 0x10c444049218862 0x294040841c9103 0x1c404f4923813a)) (q (w 0x249e03a80a4924b 0x4e2494c1150255 0xbac2f2492b8222 0x17c07f42eb85da) (w 0x249603e892485db 0xce2173c2e7060d 0x9bc493430784b2 0x202619e8808924f))) (q (q (w 0x24b628283c50a05 0x13c2497c34308b1 0x24ce14e89318b96 0x24d62df83c10b71) (w 0x18a628785c30c51 0x118449bc5c90a1d 0x24ee04780a49273 0x80249ec5690c41)) (q (w 0x10d4234493f8b1e 0xd0c28349418be2 0x251626f85109287 0x7cc1438179054d) (w 0x251e02d82c883e7 0x4ba4a4c3e50b29 0x15d442b494b8436 0x1724289494d8ae6))))) (q (q (q (q (w 0x2546271851e929f 0x41a4a9c23d0359 0x251c4a9495580a6 0x254e23482c9058e) (w 0x143a4abc5690a21 0x150430a49598b86 0x2576472844692b7 0x149a4a9c8a512a5)) (q (w 0x25862b3895f86c6 0x146623485190591 0x258e08380330205 0xe3a4b2c0db055d) (w 0x25a603389678816 0x144a4b5c08f0491 0x25be26f896d86d6 0xbba4b8c94f08c1))) (q (q (w 0xd0c27949738226 0xcc01a82ae92eb 0x25de089812a8067 0xdac4a7c94f08b9) (w 0x25ee2a8861492f3 0x1eaa4bec6150fc5 0x1ef24bfc7af0ad2 0xdac230498186d6)) (q (w 0x21e611c88789307 0x11524c2c0550a45 0x1784153498781c6 0x262e1a1838e9313) (w 0x149a4c6c5e10555 0x10b44c3498f8bda 0x26461e084da930f 0x147a327c64f0019)))) (q (q (q (w 0x17b429149938bce 0xe3a4cac4e30a52 0x102c2d2499780ce 0x266e0d382c89333) (w 0xaaa18ec3230639 0x904162499d82ea 0x17ac2fe83230c62 0xb2c11e82c8933f)) (q (w 0x102c42949a1850a 0x268e2f782ca90a7 0xb0a484c9090555 0x269e0be89a58612) (w 0xb124d4c5690b41 0xe409749ab8612 0x26be26f8512935b 0x231a4d8c5f30c31))) (q (q (w 0x267c45c48c79342 0x9743f349b3850a 0x15c04e49b58e32 0x2f42f249b780a6) (w 0x229615888a49373 0x14724ddc49908a5 0xa1441649bd89c6 0x27062ec8506937f)) (q (w 0xd243ea49c38c26 0xe410d8178938b 0x1fee01d87fa938f 0x6aa4e3c149138d) (w 0x14ec2c941ab8296 0xdfe19e837e8b27 0xdf2272c34109c9 0xcfc21c437d867a))))))) (q (q (q (q (q (q (w 0xd7e19d835e8873 0x6a21b0c33b06c1 0x52c0d641a98296 0x165629d8594835b) (w 0x15922b1c5390ac5 0x5240bc45658a72 0x5de0a4817682f3 0x26fa0bdc14902f5)) (q (w 0x11b44c349bf85a2 0x21e60a48878930f 0x63a4a4c53b1291 0x50c0c9418f8286) (w 0x6460a181908327 0x1fd2141c1450505 0x5040b047f58292 0x58e0a0816282c3))) (q (q (w 0x23b20b2c14102c9 0x7f40f948ed8bde 0x7f61d2880483e7 0x23c228cc5ed0a31) (w 0xac44a948058bde 0x1ffe0a087fe91e3 0x32325c64b0019 0x192400646438c86)) (q (w 0x192634981ee801b 0xa0a0f7c69503dd 0x1a8414146938d3e 0x1a5635983968507) (w 0xe5a34fc6b5072d 0x1aec1cb46a18d72 0xe5e35e83968d67 0x1382215c6c30855)))) (q (q (q (w 0x1b6427046b58daa 0x1aee36984e08d73 0x138235ec6d709c1 0x1bf42fd44e18da2) (w 0x1b4637d85fa8d87 0x19822fdc6f50bf5 0x1bdc34446618dee 0x192637b86488d13)) (q (w 0x138234ac6f70d29 0x1bdc2fd44e18dee 0x195e37c86568bf7 0x1b1a340c6f90d01) (w 0x1be436e46c78df2 0x190e37c86428da7 0x1a4a0f7c6f903dd 0x1be434f46938df2))) (q (q (w 0x1aee37c86ba8d3f 0x1a0a32dc6f30cb5 0x1bcc34646838de6 0x1aa637986a88d1b) (w 0x1ad2356c6f30d59 0x1bb437546b58de6 0x36376800c8dab 0x1972350c6ed0d41)) (q (w 0x1b3c338465d8d9e 0x19ee367867a8ce3 0x1b02357c6cf0d5d 0x1b3c36546c18d9e) (w 0x192e367864a8d97 0x1a92359c6cf0d65 0x1a9c34346a58d4e 0x19ce35386728d0f))))) (q (q (q (q (w 0x197a348c6a70d21 0x1a9c33e465f8d4e 0x1a9e3ce80208cfb 0x821d0c3a10041) (w 0xcec010433f867e 0x1b3e39480208677 0x8219ec33d0041 0xe6c01043418682)) (q (w 0xe961d280208737 0x8236bc7550041 0x1e4c01046d98f32 0x1bae3d080208dbb) (w 0x82376c7a30041 0x1e5401046f38f3e 0x1bde3bf80208deb 0x8237cc79b0041))) (q (q (w 0x1dac01046fb8f2e 0x8638480208dfb 0xea200fc01f0751 0x541d447098e56) (w 0x6e00d83a8802b 0x1a9a1d4c7430e11 0x53c27246a78e86 0x1b3e09f86ce89cb)) (q (w 0x1ae21a0c14f0681 0x51c35e46b9828e 0x13860a384e08d7b 0x1ad235dc1470d75) (w 0x1c7c36b46b5828e 0x1b6639d86d88daf 0x1baa36ec72f0db9 0x1d3c37646eb8e96)))) (q (q (q (w 0x1bce3a386f28ddb 0x1bda37ac7330de9 0x1cfc37c46f78e4e 0x1bee39b86fa8df3) (w 0x8237ec7230df9 0x23b416140218e02 0x7f61ce81fc8e03 0xa72384c5f111e1)) (q (w 0x56449947298b96 0x1d560ac84f68e57 0x5643b5c86b0531 0x9f413d88b48eff) (w 0xa7c14d81570f27 0x242401a81788f2b 0x17bc29147978556 0x16da3cdc19d0f33))) (q (q (w 0x185a3cec553082a 0x1e862b1879f843e 0x21823d1c2790535 0xdac3ba48ed863a) (w 0x10a41b6864491e3 0x1dd2499c45f08c6 0x1f5a4a9c7790ad2 0x97c19b49c98692)) (q (w 0x27360b682aa9397 0xcea3d0c7a10c25 0x273e22c881f0862 0x147a4e8c34309dd) (w 0x27562c089d3833a 0x186a4ebc1590531 0xd0c22b49d9894a 0x8e4121809c93b7)))))) (q (q (q (q (q (w 0xa1c01e82a693bb 0x271c09741f383e6 0x109421188b293bf 0x2786203838e9167) (w 0x1724157815109e5 0x278e22484430186 0x22d24f2c8970535 0x16824f3c1830312)) (q (w 0x1a8c17b49e98ace 0x7cc15442f78c92 0x10041cb41f3850e 0x2c408646a387ee) (w 0x4362a1859e8163 0x25124f5c5db08d1 0x21242d249ed830e 0xa1c4b9484989ae))) (q (q (w 0x27c615a81bc93df 0x6e24f9c25b0671 0x3024fac1430282 0x44414489f7886a) (w 0x12141cb49f981a6 0x1ee03d821093f7 0x27f635986e30a9d 0x110a4ffc2810571)) (q (w 0x12142694a01890a 0x2816241888c9407 0x185a503c3c90ac5 0x1b142454a098c02) (w 0x1041b04a0b8d2a 0x1862506c3c5055a 0x61c2894a0f894a 0x284e252881e9423)))) (q (q (q (w 0x169250ac3c90c2d 0xada276c1bf09da 0x121c42b4a178b8e 0x1894268856f0bee) (w 0xaea50cc88f0c4e 0x6c3764a1b830a 0x168a50ec7e5002a 0x30c2294a1f880e)) (q (w 0x288e01d83609443 0x3a40978457078e 0x271c15685e3144b 0x8a43114a27825e) (w 0x8a43134a29844e 0x17c42344a2b844e 0x1a5436d854c945b 0x28a2518c209145f))) (q (q (w 0x285e1138225142e 0x1532514c02d09ed 0xc844b54a338412 0x28d62e5851292d7) (w 0x22a251bc227056d 0x6ea51cc143028a 0x144a51dc1430282 0x137c2784a3d809e)) (q (w 0x11241a788b2947f 0x13451e4a41888a 0x290e01684f2947b 0x13ba522c4c70fd5) (w 0x56c5144a4789be 0xecc1db84f69453 0x292e2f882cc9493 0x185a526c3d50719))))) (q (q (q (q (w 0x1b92527c2ad0bba 0x1892528ca330d36 0x29561868a538bee 0x28f252bc3b709dd) (w 0x15043094a5989be 0x13541e9862094b7 0x297e263879094bb 0xcea530c3f10719)) (q (w 0x10241c74a638082 0x299e0d182cc94cb 0x1b62534c02b0375 0x29ae00a801f0036) (w 0x1892536c3f109a9 0x5245314a6f8612 0x29c60a884f694c7 0x29ce1d683b11189))) (q (q (w 0x188a53ac6e90af5 0x156441b4a778bee 0x131400d4a798602 0x24420980a294f7) (w 0x23d62b388f494fb 0xb32413c633104d 0x1bc42bd4a7f82fa 0x2a0e35686b69503)) (q (w 0x274422b4a8586ea 0x934129869893a3 0x2a261898336950f 0x2a2e2c281a30a3d) (w 0x29e2546c303104d 0x12943df4a798c66 0x5400d86f4951f 0x289a548c7bb003e)))) (q (q (q (w 0x295442b4a9381d2 0x2a5e3008618952b 0x137c4f683d50a25 0xc243fc4a99830e) (w 0x11541e183609537 0x4406b8a9d88a6 0x2a863008614953f 0x80445c85590c29)) (q (w 0x2a961a1838a9547 0xd82553c01b14c5 0x108c5004aa9802a 0x1f9400f8a1c9403) (w 0x2aae26387b2943b 0x134a556c5670c4d 0xf7420e4aaf8906 0x121c20184d69563))) (q (q (w 0x5340a482a68807 0x2ad613380a29567 0x1f8400f801b0de5 0x201e1888806956f) (w 0x6e2272c53d09c9 0x129c0974ab9830e 0x256e178895a9577 0x204a55ec081025d)) (q (w 0x28a55fc5570942 0x18c2560c267011e 0x272561c589064e 0x1f437c4ac58116) (w 0x27e405280a70116 0x2b261e28360958f 0x2b2e187818b056d 0x143a566c18d0575)))))))) (q (q (q (q (q (q (q (w 0x1354567c3d307a2 0x2b4e1b1838895a3 0x58256ac6e70af9 0x14b44ea4ad7841a) (w 0x3433380f093ab 0x2b6e077819095b3 0x18c256ec0db0551 0x17ac3204adf8b26)) (q (w 0x2b8e12f899895c3 0x184a572c49908b1 0x44436b4ae78aa2 0x2bae1b5875e95d3) (w 0xe2a4cdc5ef1335 0x1541bf4aed8692 0x2616029898495df 0x412578c5530a11))) (q (q (w 0x13ba579c2c900a6 0x215430b4af58a82 0x90428d81ac95ef 0x101c26a4af980b6) (w 0x2bf6038810895f7 0x11a257fc06b0dad 0xf8c1bf48939126 0x41a581c4691603)) (q (w 0xd9c2874b0580d6 0x13f40bc4b078ad6 0x24240bc4b098082 0x2c3603f80a69617) (w 0xf542b885f710ad 0x2c3e22e86270c4a 0xc24161817d129d 0x15540b98502929f)))) (q (q (q (w 0x2c4e20384d09623 0x2c5606680d90dad 0x3fa58bc4e30a05 0x11a258cc0d900e2) (w 0x5f44b74b1b885a 0x2c7e20385a4963b 0x28ba590c56f0c41 0xf5c1ed4b23841a)) (q (w 0x11421ebc56f06ca 0xd2427943db8686 0x11ae235885e964b 0x1122593c2370359) (w 0x51415b4b298692 0xfc2294b2b8286 0xa245314b2d88a2 0x2cbe22b82af0552))) (q (q (w 0x207a598c2790b9d 0x5bc1574b3388e2 0x17c1c54b3585aa 0x2ce62f68468966f) (w 0x115a59dc21d02ed 0x17cc2e74b3d89fe 0x2d062fe889c967f 0x36409780310201)) (q (w 0x2d162fe8ac29687 0x3fa5a3c3e308d1 0xf0c22a4b4980ea 0x16142dd4b4b88a6) (w 0x2d3e12c8336969b 0x140a5a8c49708b1 0xd7c2824b538aa2 0x2d5e061829a96ab))))) (q (q (q (q (w 0x21ca5acc0dd0201 0x10b42368b5b81ba 0x2d7e2ed861696bb 0x186a5b0c3ef09a1) (w 0x10c419f49919322 0x2d96218845296c7 0x16f2550c5511541 0x8842b24b678472)) (q (w 0x2dae271850496d3 0xcca5b6c49b08a5 0x176c3094b6f8622 0xef41e0845116e3) (w 0x2dd618882b896e7 0x102c2d14b7784f2 0x96c2d14b7984be 0x106404080a696f7))) (q (q (w 0x2dfe181884c96fb 0x2e062fe830312f5 0xf862e083e10b71 0x2d162f486331689) (w 0x16e25c1c4a508a1 0x6bc2994b858b16 0x2e260d4851e970f 0x2e2e071846d10bd)) (q (w 0x272a5c6c3090599 0xa3416449cb8276 0x141459d8500971f 0x30c46a4b3b8bbe) (w 0x2e4e2a085a49723 0xc941664b958c32 0x2e662f585e3172f 0xce25cdc3090665)))) (q (q (q (w 0x18e44264b9d8276 0x15443198612973f 0x8bc2be4ba18bfa 0x2e9614a85ce9747) (w 0x204a228c49908a1 0xb225d3c4990c6a 0x38c1554ba9833a 0x14c02a88929757)) (q (w 0x92c19948938be2 0x120c30c4bad8612 0x2ec614282aa975f 0x2ece0b780cf0555) (w 0x2ed62f585670c81 0x64a5dbc2e10665 0x86c0bb4bb98d1a 0x103c360868e9777))) (q (q (w 0x2e5e2f58b96977b 0x2efe167816f1761 0x1b725e0c80b0575 0x1eb400d8015003e) (w 0x27be18f89ee9787 0x99c100860305fe 0x37c36e4bc584da 0x36436e4bc7819e)) (q (w 0x2ac45a4bc9819a 0xadc56582bb0616 0x5bc14382a69797 0x161413285b8979b) (w 0x14725e7c61b1186 0x17b41be4bd18bce 0x23225e9c51f0a42 0x179c29248c98bde)))))) (q (q (q (q (q (w 0xc5c42b4bd58b02 0x1040bb4bd7862a 0x144c117818e97b3 0x138c3cd4bdb8a1e) (w 0x8044618a9697bb 0x314063864e97bf 0x10c406b865097c3 0x2b8618e8ae097c7)) (q (w 0x184c10f82e50401 0x5455b4be58c2e 0x1e4c14d4ab78fc2 0x2f9e23981028f27) (w 0x11745f4c38109a1 0x9f40178ad897d7 0x110414d829f04f2 0x2f762958bdc95b3))) (q (q (w 0x1a0c0778a1b02c5 0x2fb634c86970c96 0x3bc15d805108c1 0x2fc635986d097df) (w 0x2fce37f80750e39 0x118a5fac4211305 0x50c4b64bf786c6 0x1464384496d828e)) (q (w 0x1c2607589cc8a33 0x2c924e6c25b13e9 0x221a5fcc1470282 0xa9a443c749059e) (w 0x1ce25fdc16f0606 0xa145fd8bfd97f2 0x221c39682cf0e92 0x2fee2b38ae0910f)))) (q (q (q (w 0x110a5ffc1a312a1 0x292600c421175e 0x17c4214c038836 0x1c740a081430376) (w 0x1cf2443c2d1110e 0x20cc22f4c0592da 0x301e2f182aa9067 0x1d12604c05f1475)) (q (w 0x7c3674c0b939a 0x303e00a8c0d8036 0x50c45484bb0e99 0x30464438725028a) (w 0x1c92609c173121d 0x1c9459588870622 0x179c3204c15910e 0x30166028c178b02))) (q (q (w 0x1d34263896d0e61 0x305c1848b2a9833 0x1c943a68c190e7a 0x221c3928a39110e) (w 0xc0c41b48879816 0x51c0a084f10a82 0x1cb251ccc150e9a 0x30c0718483102a)) (q (w 0x1cc41818b350c2e 0x17f4443871d098e 0x28e439c8c150e9a 0x28e61788618910f) (w 0x169419c84830a82 0x97c206813b09ae 0x1c7406d8b48881b 0x1d1420686ff139a))))) (q (q (q (q (w 0x1cd444385fd0c66 0x273438e82d51822 0x221e44386330e8a 0x221e4438c150e99) (w 0x10aa605c48309a1 0xf141af442b8d42 0x12fc2628c0e9823 0x50c4ab4c158e82)) (q (w 0x4443284957828e 0x221c3a44c198862 0x306e16a8b48910f 0x10aa60ec05f0375) (w 0x20942be442b88ee 0x30861f2837c983f 0x1bc07f4c238a3e 0x1cc14686ce984b))) (q (q (w 0x67461280ff0592 0x6ec38e4c278bde 0x18e45738bfc9853 0x30ae178888c97fb) (w 0x1a542b780f11065 0x122436286610bf6 0x111c41884790766 0x5040058009088a)) (q (w 0x2ff43a284cd03da 0x5142e785f3093e 0x10844438721028e 0x8842b145fb8e92) (w 0xbc430b4c2d8796 0x1c840a081450532 0x14ac6114c2f910e 0x6742f78bdd09c6)))) (q (q (q (w 0x25b45fc873d0e72 0x273438e82d3184a 0x18d43a688d10e4a 0x1d142fd80c3185e) (w 0x116c0a1849f17fa 0x5142e785f30e92 0x10844438721028e 0x10ec22d8be68bf7)) (q (w 0x1c7460480fe97fb 0x116c23981009813 0x5040a18c1d0876 0x2fc260ec71d0bf6) (w 0x135423c848707ee 0x30120f6c1ed09a6 0x1d340f687450c66 0x2cac4688309065a))) (q (q (w 0xa6460e82d30e4a 0x1d240a0814317fa 0x1cd40a381450b9e 0x108444387210bf6) (w 0x5040a2829c83db 0x30c1fbc8870e42 0x129430b41ed83da 0x115a5f8c2f10bf7)) (q (w 0x30c4974bfd8bb6 0x30161788298925f 0x1d342fdc5fd0bf5 0x50414c82f111a2) (w 0x1c843a481ed0e5a 0x30760a28143110e 0x46e218811b0181 0x1d4617c2631275))))))) (q (q (q (q (q (q (w 0x212437f83ef1863 0x8840898201081a 0x1294507812f0256 0x1c74178832b065a) (w 0xfdc06189cd0532 0x18d431987350e8a 0x3074468874d0bfa 0x4fc0a281431656)) (q (w 0x7b439681410e82 0x307644387210e92 0x11c424c8b5f1375 0x150427a873896bf) (w 0x115c30d884d0686 0x5045f885db094a 0x7b439682f1028e 0x2bea27ac0c30e92))) (q (q (w 0x17f43a68625065a 0x1cb43a48bf10be6 0xa7427a874503da 0x1c840a081450532) (w 0xf7c26d44f5910e 0xbc406e8b5e9867 0x51427a87350532 0x7b439687490282)) (q (w 0x40a27ac8870e42 0x11c41fb8b5f8186 0x1c7416981ed0e5a 0x1d2431c8745139a) (w 0x30d627a8c1d0e4a 0x30c4b68c270e79 0x307439282d307ee 0x109c2fa85ce92db)))) (q (q (q (w 0x2282613c147028a 0x135461bc32d01e2 0x122a61cc00b0012 0x30dc2694c3b875e) (w 0x1d346138c391876 0x198436687450c66 0x1c7432c865f139a 0xfdc14c896d0196)) (q (w 0x307427a8c350e6a 0x2c0048005028a 0x1c840f687490282 0x171422e4005910e) (w 0x2ffa004ca5d07a2 0xa2c4b941ed8bde 0x197e1f784d489eb 0x25b61f1819d06fd))) (q (q (w 0x127c2558b431819 0x25ce00287310e82 0x2812606c741181d 0x26444b94a0585e2) (w 0x14398849f0962 0x1c840a0829905e2 0x10aa4b9c145110e 0x173c2b783b30882)) (q (w 0xd8c31084d10712 0x17cc2fe84690e9a 0x2c0a285d10bb6 0x101c0028731028e) (w 0x10ae60586168017 0x25cc39a84070016 0x51414e829905e2 0x2e44387210282))))) (q (q (q (q (w 0xb4c61449738e8a 0x50c080810300be 0x1c940a083f70186 0x301441b4c0f9656) (w 0x130c25e8c0d0aae 0x143988141028a 0x185260ec8870e42 0x1c840a08145180a)) (q (w 0x9c2602c557110e 0x8dc30d8c27842a 0x71449a83bf0832 0xb34169805b15f2) (w 0x176c2ee8469058e 0x17c42ab8c050bb2 0x1d341888725182a 0x143988741183a))) (q (q (w 0x716607830912e6 0x15042af8bfb0b3d 0x25ce3a0813f106e 0x129c57cc04106bd) (w 0x186c281850117f7 0x80430088c8980b 0x159c28e8bff08ca 0x30142a0855f0b3e)) (q (w 0x1d344ab873d09c6 0x1d0409f85f112e6 0x1cd42038bf90e72 0x51414c82f108de) (w 0x714236872d0282 0x221c39080050e62 0x11962ec8c04827f 0xcac2d285410c2a)))) (q (q (q (w 0xbc409f87251656 0x1ce40a081450532 0x101c236872d17f2 0x14398846f0e6a) (w 0x1d144438721038a 0xbc4232897a827f 0x1ce409f85510532 0x714236872d17f2)) (q (w 0x143988141028a 0x2b8209fc8870e42 0x17020e2c5590b02 0x1cb2232c557082a) (w 0x1ce4005846d17f2 0x4fc00287310a56 0x2c4e6871c8017 0x130c606400b8e8a))) (q (q (w 0x185c41b83c9097a 0x5040a2829905e2 0x1439888870e42 0x1cf44ab874d0bfa) (w 0x2642005c7450016 0x21ec60a413f893a 0xbc400580050e62 0x1c840a087490532)) (q (w 0x16da005c145110e 0xe3a39ec5670a82 0xcb4424474180be 0xb4c39288c10656) (w 0x103437f807501fe 0x18ec4e685fd0e3a 0xa6414e82f10186 0x5140a18745080e)))))) (q (q (q (q (q (w 0x2c44387210282 0x2cfc30c47458e6a 0x51c0a28483087e 0x2440408c0c828f) (w 0xfbc05280a7097e 0x92c19886ff09ae 0x1c7451d81b900ce 0x1c9439a82d301fa)) (q (w 0xbc40a381431152 0x15440a281410532 0x1c841fb8bf90e72 0x1d14319874d110e) (w 0x11b4396800b08de 0x3022424c0050e62 0x135c20486ff1692 0x3fc4fa8bf28dff))) (q (q (w 0x212437f83310276 0xbc40a380c30e6a 0x15440a281410532 0x1c841fb8bf90e72) (w 0x1cb42378745110e 0x1d24002873108da 0xfde0618830828f 0x2504146896d0591)) (q (w 0x41444980730d9e 0x22a439285f105a6 0x1439881450286 0x51414e80c3028e) (w 0x1644387210282 0x50e00586350e91 0x50c3a486330e89 0x16002874d0016)))) (q (q (q (w 0x28ec02f81470201 0x1438e829d0186 0x5044438721028a 0x2e1e58b68800b) (w 0x2f1a0a0c633182d 0x179c4ea414381c6 0x51e1df8b72828b 0x2162367c5f11635)) (q (w 0x18cc5c046ff8be2 0x1c8616a8bb28e3b 0x7f2392c2d31849 0x38c4e741fd8922) (w 0x1cc62968bce8e5b 0x148629085d30a49 0x2a7a292c2890e41 0xebc53947218862))) (q (q (w 0xf5e1f983d68e6b 0x110a39cc1591061 0x18c4598be113f6 0xe241c583fd07e2) (w 0xe5a3a2c005018e 0x22ca3a4c485090e 0x1d2422184d107fa 0x1d141b3836f17c2)) (q (w 0x235a3a6c005018e 0x127c5bf484989be 0x293c2ed8b3c90b3 0xc0c25286170c36) (w 0x7c553488781d2 0x115c0208ac89127 0x21b4527861b0bb6 0x250625280e90606))))) (q (q (q (q (w 0x22cc2fa8ba5088d 0x8340138049145e 0x26bc1c4838b0762 0x137c27784f3113e) (w 0x28143aa4957800a 0x4ba4b6c77f11c2 0x264630d8973985a 0xb640558a3d1169)) (q (w 0x6e414e8299044e 0x61c13c88c10576 0x81c14c48b5800a 0x61c13c88b50372) (w 0x22d4012829c916b 0x137c0c381bb04f2 0x1ae42e748b582b2 0x273e0af829c939b))) (q (q (w 0x21b24eac1870575 0x2be24fac5ff092a 0x2f843a449fb8786 0x281600288e1088e) (w 0x28ee16c82db056d 0x8a411388ff0a21 0x10427e836091ff 0xdac28744fd9696)) (q (w 0x276a539c4df0a1f 0x2a7e22e8389083e 0x1792535c7d114d5 0x186a553c5fd0bd6) (w 0x2b72180c5590602 0x66c0f14b2b85aa 0x150c2774b3d80de 0xaea59fc5c9068e)))) (q (q (q (w 0x15fa5b4c0ed0502 0x19640644b73845e 0x2f9a5c0c0050c7e 0x8140b24ba585aa) (w 0x2f1e33f81649767 0x40a57ec0df15f9 0x2c2c5d54bcf819e 0x163c2904b0b81c6)) (q (w 0x101c204871697e7 0x149c29d893e97f3 0x8342a6493f8bce 0x2ffe2e484f309de) (w 0x301607680ef1701 0x1342604c49f0c31 0x8bc2d14c0d88ee 0x17145904c0f844a))) (q (q (w 0x168c10489fc9643 0x1340794c158b3e 0x215a60bc2b9056e 0x13cc27883b50a8a) (w 0x17d43104c1d800a 0x30d62ef84569853 0x30de26a83af09a5 0x2532473c00511cd)) (q (w 0x1450c494d800a 0x1e5600287949433 0x18fa4f3c00513cd 0x14006463f800a) (w 0x190e0028642801b 0x193a459c0051165 0x14322464f800a 0x192e002864a8c8b))))))))) (q (q (q (q (q (q (q (q (w 0x1a6a34cc0050d31 0x1434b469b800a 0x192600286488d2f 0x24ca0f7c00503dd) (w 0x145204933800a 0x2a560028a949483 0x2a1a42bc00510ad 0x1417b4a87800a)) (q (w 0x29460028a5085ef 0x2f2a587c005161d 0x145eb4bcb800a 0x2b660028ad897af) (w 0x2f823c9c0050f25 0x145f64be1800a 0x192c3478190800b 0x30e635086c897db))) (q (q (w 0x192c34c4c3d9876 0x31061b78512987f 0xdb42bd86450dd1 0x310e3f6845d07aa) (w 0x147a622c8010591 0x311e271819d0a56 0x31263db81590eb1 0x1a12625c4090e31)) (q (w 0x63a626c1630c96 0x1bea627c6970d1a 0x1f1c00f80150036 0x314e327839698a3) (w 0xcd419c830b150d 0xfc41b2838898ab 0x31660c3896e98af 0x184a62dc1590539)))) (q (q (q (w 0x87c0974c5d8bba 0x52c4794c5f8442 0x2682630c52111e7 0xac6264c6385a2) (w 0x1172626c2990536 0x2f8435c4c6586ca 0x20fa633c36b06da 0x57414c483f8c86)) (q (w 0x67c1bd852298d3 0x2ac5c04c6b8bda 0x31be114857a98db 0xb0c47681951199) (w 0x37c168899c919b 0x31c61a28c52933b 0x115a5d4c5ef1751 0x5f44af40eb81d6))) (q (q (w 0x31ce24f861a92bf 0x185263ac19d0a4d 0x205263bc5390a7e 0x2be42814b5f96be) (w 0x14f429c839f0a02 0x31ee2f78c4698f3 0x14e4241861b0fc5 0x31fe02a837c98fb)) (q (w 0x2b4a640c5090fa1 0x17bc4e94ad38686 0x6cc1fb80fe93a7 0x147a1fbc05f1182) (w 0x5640df4c838a52 0x147c02d851c990b 0x322629e853b190f 0x1eb2645c37d0a4d))))) (q (q (q (q (w 0x61c15b4bf597ea 0x323e0c381bc991b 0x1f8a646c2791919 0x5444a14c9198ee) (w 0x14f429c81bf071e 0x3256162878a9927 0x14fc21685f10bc9 0x179c3184c978a7a)) (q (w 0x326e1b185209933 0x1f8a64ec5ef0599 0xfc1af4c9f941e 0x328e0ac87769943) (w 0x14a453580671909 0x32961d383a3073e 0x329e2818bd90a01 0x32a629e853903ea))) (q (q (w 0x173a655c0c50f59 0x36407f4cad8d6a 0x21a643486a6995f 0x1f8a658c0ed08bd) (w 0x1792659c4830c32 0x32d629e853f083e 0x106c2db86390fc5 0x9c4139853b0a72)) (q (w 0x320265bc1fb03ea 0x320629c83430692 0x1ddc14282d10555 0x193c22380c50186) (w 0x28041f883971166 0x1eb4640838907fa 0x18c032815108da 0x32061b181bd0372)))) (q (q (q (w 0x92c64083a306f9 0x5f465b87c70ec2 0x147c0fd8c890352 0x132a640c53b0a7a) (w 0x32042f38cb98bda 0x320665b83a70746 0x14ec28e8bd11971 0x32dc29e83a70746)) (q (w 0xe8c22d84ca9973 0x2e2265bccb7074e 0x32dc3dd85ed06f6 0x32e429e81fb0a76) (w 0x56465487d09713 0x41c65bc2d10eee 0x92c0de81b900be 0x5f465c8c810ec2))) (q (q (w 0x14f45c485ef0a3e 0x33419e4b898a76 0x17c65dc10101b2 0x147c644817d037a) (w 0x32e46408b890bce 0x92c29e87430a76 0x32143bb4b898ec2 0x10d4146851905a2)) (q (w 0x32ec02f8071067a 0x9c43b0824b0e86 0x7d413985290fa2 0x9c61bd8b8903f6) (w 0x31f43bb83030fc5 0xfc44598443140a 0xe24031806507fa 0x11b43d683490716)))))) (q (q (q (q (q (w 0xd8c138846f0f8e 0x14a43e885b10ec2 0x7ec0fa82731712 0xbc463e89e284e3) (w 0xc243d683330692 0xa1416882c71756 0x6e40a881590eee 0x149c0be87d10496)) (q (w 0x17bc29e853b04e2 0x7d413985b10a52 0x9c63b08b8903f6 0x146614282d11615) (w 0x5641a487770f5a 0x1f443b081bf0716 0x32061788c909617 0x173413e883f08c1))) (q (q (w 0x14643bb8c810532 0x1eb428c8ca30562 0x1145858065119e 0xe8c1b1837d001e) (w 0x1eec3e887610496 0x111c06182aa9617 0xb445d587ad0692 0x5643bb8285196a)) (q (w 0x149c0be81b902a2 0x14ec2f782711616 0x16c43b0824b0a7a 0x9cc5c485290fa2) (w 0x3262138c1fb03ea 0x14fc5b787e51736 0x1e2c2d8824b0a76 0x7d41398b8904e2)))) (q (q (q (w 0x2e242d88c8103f6 0x9c60fd81f504e6 0x306a585cc8906f9 0xbc45074b8981b6) (w 0x14e429f86129737 0x1f4441c85029923 0x14f429c81ff03f6 0x14f429d89d29073)) (q (w 0x328e48882b693a7 0x1f8a65ac277054d 0x3745a44cb99812 0x117421087ad1977) (w 0x7d429681d704ea 0x1eec1b1827103f6 0xc444314cbd86f6 0x147c3c585e70fca))) (q (q (w 0xdec3dd8cbd13a6 0x9c429e853b00b6 0x82c0f7486386c6 0x64460e8cbd8d16) (w 0x15bc2b885c30bea 0x2954313883b009a 0xc44651880716de 0x1f440d7850b0496)) (q (w 0x9c429687e10a56 0x330626387e4997f 0x22c43f24cc3997e 0x147c0be84c7198b) (w 0x330c2f6853b0a7a 0x7640eb81069987 0x119c661878b13a6 0x9c41d1886306fa))))) (q (q (q (q (w 0x14ec2f78c7490c7 0x32fc3f249d38a7a 0x14ec0fa8521127e 0x1e2c29e81ff0e86) (w 0x331263ac27113a6 0x31d40be81c917a2 0x14f429d89d30f16 0x31a2138c86304e2)) (q (w 0x31a6627886385ea 0x1c54137863b12f9 0x14e429f87c70276 0x31d665c897d8c3a) (w 0xc445b7833705e2 0x32fe12585390a7e 0xbc429c853f1971 0x200c2e1850e9973))) (q (q (w 0x9bc3f08cc38ad2 0x331613887d90e2a 0x1f1c4be8cb309a5 0x14e429f82f11972) (w 0xb0a4bec24b0666 0x25f41848cb985a6 0x2caa4beccbf0f16 0x25d422b4cc785e2)) (q (w 0x38c0e980fe92eb 0x1f645fa82d51756 0x17a43dd85d704e2 0x25ba0e9c97d0fca) (w 0x17a43dd81d3056a 0x25f43f285eb0f16 0x74e13887d91072 0x92c0e98cc70665)))) (q (q (q (w 0xbc464f41d38bae 0x117a41cc5390a7e 0x6343228bf58852 0x2f2a64fc6970576) (w 0x57c64f80ef056a 0xa6414d830b02ba 0x9e4565824b0666 0x191264fc2710fb2)) (q (w 0x2054221802d018a 0x1864210848317de 0x20e434b87e30f5a 0x327c17882f505e6) (w 0x9e456585390a7e 0x1eb2664c2710fb2 0xbc441c87e31802 0x14040a883430532))) (q (q (w 0x9e466487d10a06 0x1eec3c581d30eee 0x25f43f285e90bd6 0x74e29e85390a7e) (w 0xa6413b82791929 0xc24281815103a2 0x92c29e85390666 0x74441c8c7883a3)) (q (w 0x2c1c34a41d183a6 0x18e424487e10d8a 0x287a4bec7e3099a 0x92c42b8a2f0ada) (w 0xe22600c2710fb2 0x300464ac367159e 0x1f6426f897d0f8e 0x120c30d83b704e2))))))) (q (q (q (q (q (q (w 0xa5c22384490846 0x137c29c84f309de 0xbd417882710fb2 0x20e43d687e305e6) (w 0x20e43d6834912fb 0x3302600c1d10fa2 0x32e43c58cc98622 0x32e43c54ccb8612)) (q (w 0x30046658332999b 0xc446664ccb8496 0x12ec3f24ccf8612 0x3312667cccf19a3) (w 0x18e43f282750132 0x1f8c24f861b0c6a 0x7d4667833305e2 0x333e125853903f6))) (q (q (w 0x1914669c0c7139d 0x9e4565869719ab 0x117c3c58a5901da 0x108413887d91972) (w 0x1a5c0768cd499af 0x9e456582b917de 0x108466b83250f16 0x20e466287ad0fca)) (q (w 0xccc09d82f505e6 0x9c43ec824b066e 0x3332667cccf0f8e 0x333c1848c01193e) (w 0x7443e88ccb0f76 0x4ec5c4871483a3 0x12ec3e3824b0672 0xb125c4c1d10eee)))) (q (q (q (w 0x2dbc3c582cf050a 0x92c5c487e5175a 0x74e0e8877703a6 0x78a162c02b02c1) (w 0x331c16a80ff0542 0xa860e8877703a6 0x754019806f0d4d 0xbc466382890542)) (q (w 0x7460e8877703a6 0x74e105820f09e1 0x32e20eac2d51085 0xbd434d42a1864a) (w 0x9f44f34b8985e6 0x120c5b04bad84f6 0x30060ab829896c3 0x327e0c38a351151))) (q (q (w 0x1eb4663c3491091 0x1ddc65488390fa2 0xc245258ccb850a 0x1d841258339066e) (w 0x333613887d903a2 0xa6466ac1590fa1 0x9dc14287771952 0x1d84184832d1496)) (q (w 0x9c466587d899af 0x31e43e84ccb8ec2 0x1ddc41c87ad198e 0xccc66582c905a2) (w 0x92c2f88ccd19ae 0x9c43ec81d10ec2 0x21063218840999b 0x22a403180650502))))) (q (q (q (q (w 0x61c1888c8f057a 0x1d8422d8ccd0f16 0x92c0e882710fb2 0x335e0ab81be999b) (w 0x20fc16880650eee 0x1e2c18482c30f16 0x172421487f9147a 0xdac3f68463193e)) (q (w 0x1f641258ccd0f76 0x33360e8876104e2 0x32de3b08cb70585 0x9dc66582990eed) (w 0x32dc16182cd05a2 0x1f942f581d1064a 0x131c3dd4cb7999a 0x32dc3c5818712f2))) (q (q (w 0x1f9413887d90ec2 0x25c20e8c1d1199a 0x25e21b9c37301de 0x20e41994971830e) (w 0x118c46782b50f5a 0x1eec3c5836b12f2 0x14fc31885e90bd6 0x9c43ec824b0a76)) (q (w 0x332e6408332996f 0x32de1258cb70612 0x2d22666c0cd0d4d 0x18b409c4cd9819a) (w 0x22c04f80ff023a 0x337606c8b4899b7 0x107466c8cdb0d4e 0x75c26683a3073e)))) (q (q (q (w 0x16c413a827303b2 0x7d40fd81d1196e 0x32de341869683b3 0x38c66dc4710205) (w 0x332e1258cca99bf 0x28d60c38a35056d 0x1f1a670c5cd08b9 0x18520ecc1d90976)) (q (w 0x61c4584ce385e2 0xc44161878a99cb 0x32fc3f24ce78612 0x54465a4cbf83b2) (w 0x32340dc82f10eee 0xc441258b6f1152 0x1d840c381d90fca 0x32d613887d9197e))) (q (q (w 0x75c13985b11995 0x7ec0fa8311196a 0x32d60ec87e503a2 0x14fc299897b0fc5) (w 0x7d413985b104e2 0xccc17881d103f6 0x2bbc0804cbf8496 0x1d343d64aef88d2)) (q (w 0x141c577834308da 0x5440ac80c30fa2 0x1f1c64082990536 0x178c1428777096a) (w 0x32fc18482cd04ee 0x7d43b082730b62 0x14f429c83a303f6 0x17c413887d903a2)))))) (q (q (q (q (q (w 0x31d23a6ccb50f16 0x7643f285390a7e 0x339c19b833305e2 0x744125874d03ae) (w 0x2b723a6c1d90fca 0x2b76125833305e2 0x1d341d383a30995 0x12643f14c7583b2)) (q (w 0x31d663a847109b6 0x1f6265ac0c5107d 0x1eec21082710fda 0x16cc63a87ad0e9a) (w 0x33122d9c1d10b62 0x9cc04c81d7134a 0x7ec0fa85b304ea 0x1eec0ec87e503a2))) (q (q (w 0x33143dd4c758e9a 0x9d404c82730e9a 0x7643f281f503f6 0x31d43c583110133) (w 0x1dda13ac1d90fca 0x14bc3e88ccf15ba 0x1d343dd81d103ae 0x1f9463a878b0622)) (q (w 0x1d8213ac27503b2 0x31d43c5827519ca 0x7643f282710fb2 0x191405587fc84eb) (w 0xd0c1b5838b00c6 0xc4c3e886970a0e 0x55c0ac8153061a 0xa6414d833302a2)))) (q (q (q (w 0x1e2c14287771902 0x1d8413985b119ca 0x14f429c81fb03ea 0x9c43ec81d10496) (w 0x1d343dd81d90fca 0x262139c27504ee 0x7643f285b319ce 0x2660e8827303ae)) (q (w 0x71e02981c70359 0x6b40d5805b0d9d 0x75e02d846883a3 0x7060e481c10a05) (w 0x2640ecc17d12f1 0x702139c2710fb2 0x70604c853d0a72 0x9d626382730f75))) (q (q (w 0x1eea2d9c5c908b9 0x2b76139874d896a 0x102463ac13b09a9 0x1f8413787151903) (w 0x7043e889450ad2 0x2b743e3809902fa 0x9d43f282710fb2 0x70423681d08383)) (q (w 0x9c40fd82730f76 0x1a6c37841d18132 0x11bc1b587ba84e7 0x2b7656e87c684eb) (w 0x54465fc35f0a0d 0x1d840d681b9001e 0x14e41cf81fb0392 0x2640be824b0a7a))))) (q (q (q (q (w 0x74463c81d104e2 0x7244be87d08393 0x31e62b6885692fb 0xe3c329813b00d1) (w 0x25f41fe86430672 0x28140af88b3084a 0x6bc1a4836f09e6 0x137c0e887ad0496)) (q (w 0x2b744d7894507aa 0x9c43ec81c90fa2 0x232c3b0809902fa 0x1f4404c817d0496) (w 0xb4442141c98392 0x7ec1388099038e 0x7243bb81c10356 0x26604c827103f6))) (q (q (w 0x189a0d5c159147d 0x54414f41c18622 0x72603a8714838f 0x7462a2854310ad) (w 0x111a0fdc05906fd 0x2b5c27742718692 0x22cc222494589e6 0xada4bec3450696)) (q (w 0x15cc3104ad784fe 0x3316213845c95bb 0x192436d4ccb86d6 0x55412981be999f) (w 0x56c1a984f299cf 0xd1c52b84d699d3 0x325c3dd4a5787fa 0x1eb43f6878b04ee)))) (q (q (q (w 0x280c23b883b0b9e 0x29da64bc4d308f2 0x2c8422e4ceb861a 0xc0c6044ced87a2) (w 0x173a677c5390a7e 0x33bc3bb4cf18502 0x1a5c0c2864499e7 0x33de12d8b1e99eb)) (q (w 0xcca67cc25b0b49 0xbd46794cfb84b6 0x324624c8c9099e7 0xb0a167c2cf0595) (w 0x1ff43ec4cfd833a 0x340612b833299ff 0x14ec29f83250c61 0x1222681c7e50bd6))) (q (q (w 0x167a682c6a10d92 0xecc6824d07876e 0x342e24384d69a13 0x343629e85390a0d) (w 0x1f62687c1ef0d15 0x343c0c84d118bda 0x1a62689c5711a1f 0x200a68ac313061a)) (q (w 0x1f8a68bc56912b2 0x2f4c3ec4cef99de 0x14dc4658cc702fa 0x14f41d1853b0fa2) (w 0xd7a5e9c5970ec2 0x54421c8d0d0022 0x5f415f81b90bca 0x32a429a85ef0a4e)))))))) (q (q (q (q (q (q (q (w 0x11c41be87ad17a6 0xe8c1cf853b0a7e 0x1d843bb853d074e 0x4025e9c59705a6) (w 0x5f40de805f1372 0x96c29e853f059a 0x54c4f349b9851a 0x34660df81bd02ae)) (q (w 0x346402f80cd0201 0x2a44dc85ef0fb2 0x33524dcc25b0eee 0xd401b81bf1a1a) (w 0x1a9c06c810100be 0x1ddc12d8bd31372 0x26e6169876108b6 0x32941c6836b0fb1))) (q (q (w 0x106c38a825900ce 0x18e42dc85bd07de 0x2f4e04c85390a76 0x5f43ec85ef0a3d) (w 0x1f4429b88cb198e 0x11c41af87ad1a1a 0x1d8429e839f0a76 0x40408f8c08994b)) (q (w 0x149c02c80550272 0x14ec29f85ef034e 0x30e266ac53d0a72 0x1eb440a848919da) (w 0x1c5261cc0dd0186 0x30e4080806b0816 0x26a461485a30762 0x329466a87d90ad2)))) (q (q (q (w 0xc344dc800f02ee 0x1f8412d81f50612 0x33bc3bb87e317a6 0x26e616987610f8e) (w 0xccc61cc2f11811 0x2f4c3f0825b1372 0x14e429f82d30ec2 0x1f8c3e38cef0eee)) (q (w 0x96c0bb8ca49373 0x165c3bb81f5035e 0x5f44d28802994b 0x9d428785150b86) (w 0x36417642758ad2 0x1d8412d8ca5037a 0x17bc29389d302fa 0x14ec1be82750fb2))) (q (q (w 0x116c677853d0746 0x258c666810285db 0x14344ab42ed85da 0x31941a4850f12de) (w 0x1f4421087d909be 0x1d8429787ad0a5a 0x18e45e985b91922 0x1ddc04c85390a76)) (q (w 0x7724abc7e319de 0x3224295806f02f6 0x1f643b085ef034e 0x2640fa8275194a) (w 0x149a13ac00f19de 0x96442987d90bde 0x1ac03787150ec2 0x9d4083895500aa))))) (q (q (q (q (w 0x26e429e853b05da 0x9d63e389570fc2 0x4f434b840b181d 0x2dbc19b8cf305e6) (w 0x33bc3bb88d10622 0x17dc40142ed8f8e 0x94412b81910d2e 0x191433a868b05da)) (q (w 0x2344188863f0c86 0xbb63e38cef0eee 0xbb4063834b10cd 0x3b407784710f5a) (w 0x1ddc13c83110572 0x402176c7c719de 0x2dbc061825f0392 0x6bc1768c390f46))) (q (q (w 0x1f843f185390a7e 0x1f1c677877712ae 0x55c0ac87fe8393 0x2dbc0df8cf305e6) (w 0x1d8416b825b07ee 0xae407780ed0392 0x9d43c582790622 0x33bc3bb89570fc2)) (q (w 0x189a0e4c7e30f8e 0x7243a642759a26 0x32743ec41c98f8e 0xc340de8d1902fa) (w 0x1e52176c3330612 0x4021fbc29f02a6 0xf541cb474d80d6 0x247e073891e92ab)))) (q (q (q (w 0x255e161817d0a29 0x11624d2c36b1469 0xb5408149b98936 0x1f6429b8bd093a7) (w 0x1f1c0e48cd097a7 0x36c44187e28393 0x1e5c07f47c785a2 0xe8c26684ca8f2f)) (q (w 0xe9e0e4845b074e 0xc2461cc7f90fd9 0x324606d8ba49913 0x17d421387ed11cd) (w 0x33362e18510994b 0x1f62668c569127a 0x32e467e817d12f2 0x3b44994cd585a6))) (q (q (w 0x219a676c0050d2e 0x37468687ad0686 0x1fd60fa80c30fea 0x11cc03e89210d4d) (w 0x248c08080a70116 0x14fc3fa8c9300be 0x17ac22d80990a7a 0xe7c20e8761074e)) (q (w 0x219e1d181c9099a 0xa640df838319c1 0x219c3e881590efe 0x2bec09d832d0e2a) (w 0x1d842cb825b080e 0x7241d389bf0eee 0x202c1b6883e9927 0xa641a6827d19c2)))))) (q (q (q (q (q (w 0x20fa670c1590efe 0x6242e684291802 0x30063f687fd12f2 0x1f8a585cb0b0a39) (w 0x340c64987e10c66 0x1c52649c3a70c3a 0x324a66ec40d19ba 0x2f4a649c30919aa)) (q (w 0xd8c20387ed10ce 0x1eb438a842108ba 0xccc19b88390276 0x14ec31987e104b6) (w 0x340c3b08c930a7a 0x1f8c0e483a70c3a 0x66c66e886890cf 0x17ac29f83251972))) (q (q (w 0x18cc3f0886705a6 0xe9c0e4861d1a06 0x25e40be82a090d3 0x21a431e81450fb2) (w 0x1874681853d10ce 0x5160e484cd074e 0x117a150c073195d 0x2054221802d180a)) (q (w 0x18643d684830842 0x14e429f8303141e 0x20563bb81450f16 0x5f415a8bf7127d) (w 0x14f40ff874303ea 0x205640a87e290cf 0x72409d8c1b0e29 0x1fd439c87d090d3)))) (q (q (q (w 0x33b23fac7610186 0x5640a9830b061e 0x9e414c833302ae 0x2f4e40a81450f16) (w 0x724266883917cd 0xb5c22d87f517a6 0x96c0a2878b0522 0x1fd63f088150ec2)) (q (w 0x2f045fbc0ef0c89 0xc2c34b4bc196d2 0x6c45e088c1180b 0x2f4c0ab8153049a) (w 0x5143c582790532 0x11cc5af4bd3902a 0x1f8c3d6863318fa 0xb5c5e982f11072))) (q (q (w 0x1d84148845b099a 0xe9c0a281c9102a 0x6c446047f58fea 0x219c67f4b5f8666) (w 0x5143c583a7056a 0x95c1068b1e90cf 0x219c5e08697163f 0xa64015830b061e)) (q (w 0x1e2c13c81c90536 0xeea433c815028a 0x1d243518543069e 0x173c3f785f90d6e) (w 0x1e406584df0842 0x195432c86990322 0x193c32586450d16 0x3b462686430c7e))))) (q (q (q (q (w 0x95c12f825101de 0x219c19988c10572 0xa6401587f5035e 0x1e2c13c81c90536) (w 0x2c2a03cc815028a 0xe8c29d852d0bce 0x4ec130434f8a7a 0xccc19a869d040a)) (q (w 0x1ff407682b50c86 0x1f645658979031a 0xac03c87e1069e 0xe9c22d829b0532) (w 0x20540a2878b04f2 0x1e60e487f5035e 0x1d2432580c70889 0x2b2c3f7869b0d32))) (q (q (w 0x98621082790392 0x73c1a7c473020d 0x1f6449f8bd1039a 0x2fbc1b180ed04c2) (w 0x1eb421088cf0fe6 0x1e441c82f505e6 0x7fc3a1853b03ea 0xe9c22d84cd0a7a)) (q (w 0x20540a2878b04f2 0xdca03cc7f50392 0x21a43b04145831a 0xccc19a825b01b6) (w 0x27e435341cd8fc2 0x1c54029807103eb 0x72409d80db01fe 0xb2c1648309066a)))) (q (q (q (w 0x1eec2f8828505a2 0x30341cb41ff80f2 0x187c1db86b90b9e 0x13442d285690ade) (w 0xa640ac8407143e 0x18c32242618392 0xbb40be81b902ae 0x98413b827d059a)) (q (w 0x1eec2f8869b0d2e 0x295412d830900f2 0x98618981ff0eee 0x6e4176c27714fd) (w 0x98466043738532 0x17c412d837302a6 0x1ddc18480790f76 0x1cc07f426183fe))) (q (q (w 0xa6c35380c3074f 0xb0c13b828d0336 0x1d841ddc2d3058e 0x1e43dd85f104c2) (w 0x1f8418481ff0eee 0x1eb42368aee84c3 0x279c52580c50bc6 0x1f642f883a302fa)) (q (w 0x11b465543a38186 0x17c03181010c8a 0x11b443946558186 0x1f8c3a487ad085a) (w 0xcbc26984d507e2 0x30c1d18655037a 0x1a6c18480790f76 0x1ddc0e48a550d2e))))))) (q (q (q (q (q (q (w 0x31021d1c31303fe 0xa6c3ca85cb0312 0x32a429487d90746 0x55c0ac81530fa2) (w 0x1d840ff877704c2 0xe5a1d1c7e50626 0x30dc34d88e7192e 0x172c197825314ba)) (q (w 0xe8c14c83730b8e 0x17c43f28a550626 0x165c18480790f76 0x7fc3bb81c904c2) (w 0x1e43dd84c70ec2 0x1e43dd85f10776 0x98618481ff0eee 0x262a1b9c5291951))) (q (q (w 0x15cc54a8d0d07fa 0x1f640e48627111e 0x5640db87d106e6 0x1f94488829902a2) (w 0x94c03c87bb098e 0xccc12d87e1049a 0x1d840ff877704c2 0x1a9c13b86fe836f)) (q (w 0x336406180d90536 0xcd409d87151692 0xb4c03c87bb0392 0x7fc3bb8261036e) (w 0xd8c5308c6e836f 0x6d434d85270de2 0x328c52a862702fa 0x142c2f684c70fca)))) (q (q (q (w 0x1eec664853d0a76 0x93412981c900f2 0x61c6518cc0836b 0x1eec66481b50fb2) (w 0x7342cb833300f2 0x1e2c03c87bb1992 0x6c414c41b5836e 0x73613c83331182)) (q (w 0x1eec66481b50eee 0x6d60db878b00f2 0x3660b800d0ccd 0xa6402680ab0056) (w 0x9e43d188111182 0x1c5403a81d50eee 0x33240e483350276 0x6d43b080790f76))) (q (q (w 0x2a920dac1b70f16 0x14a43e841b780be 0xe2c47b83490fc2 0x17b4293851f06c6) (w 0x14ec0be81870fb2 0x1e43dd81c90a7a 0x81c12682f683ab 0x29a0ffc761066e)) (q (w 0x1a9c03e812f16c2 0x1c541bd89f904c3 0x17c03385ed0a4e 0x5f40c381d50fb2) (w 0xbc404c853d0a76 0x1e2c3b081c9036a 0x36c03c87bb0f8e 0x18c032884083ab))))) (q (q (q (q (w 0xa040ff8331037a 0x75415e82b71476 0x1e2c6648761036a 0x1e43dd87770f8e) (w 0xdc03581f483ab 0x134c09d81010e2a 0x11b44c38b8b0906 0x1e43dd81d50f5a)) (q (w 0x7563bb80db0392 0x1eb41a48cb313c5 0xe7c29f8361130e 0x1f4403c87bb0a72) (w 0x36c59a82af02da 0x75416a81b505e2 0x1ca446b41d58eee 0x29420fac1590692))) (q (q (w 0x5f40dc8905049a 0x1d1424383630a4e 0x1f642e487290886 0xd2466388d709ee) (w 0x72429e853b02b2 0x189c447894c83ff 0x18cc29487e50fb2 0xcb41fe84070fc2)) (q (w 0x186424184d309a2 0x14e429f8ca918ee 0x7fa1b9c1c905e2 0xdcc3e88cc71a22) (w 0xbd414880790f76 0x20e43d687e305e6 0x7fe3b081d5036a 0x7741b9c27711a9)))) (q (q (q (w 0x264169819b0dfe 0x303c2a643a380de 0x19141f886df0d2e 0x172421288b309de) (w 0x2ca44e78447090e 0x54468687d10692 0x332413c88c11062 0x1141af83a30f16)) (q (w 0x30c06c80cd0d4e 0xbd403c87bb073e 0x72441c87ad05e6 0xe8e21a887e873f) (w 0xb4c1d387250d4e 0xeee1a58448874f 0x4ac3218483018e 0x2a407981110cc6))) (q (q (w 0x22c233805c8a73 0x119e0e4813b0e2a 0x12141f8822510ad 0x134c26a8c37066e) (w 0x119c130453b8392 0x14e438a80750202 0x5f4026853b0276 0x1e2c66488c11022)) (q (w 0x1eec04c839f074e 0xbcc17a82f100f2 0x7240da88390f5a 0x169203cc1ff03aa) (w 0xd244154099841e 0x4ec5a741b591c2 0x172414b84f28393 0x19120eac8e11652)))))) (q (q (q (q (q (w 0x13c63641ff818e 0x10843f9845d04c3 0x940ad81be873f 0x119e077864e874f) (w 0x1f7a29cc6391139 0x14ee3e287dd1682 0x122229ec4790b9d 0x1084138453f872a)) (q (w 0x1a7625d87ea8cab 0x64a351c3250281 0x1a9e0dd81bf044a 0x188237fc0510375) (w 0x1d0e30c87158be6 0x1fa43a2c63910b1 0x2e5a3b0c7d70f9a 0x1e3c3f58777850a))) (q (q (w 0x6f40f481928f17 0x7a63538bb302ca 0x173a3d6c3110c45 0x1a140f446d18da2) (w 0x1eee321864b0d16 0x61c6478bb30375 0x6ec5d981bc8f8f 0x1f6610581be8fa3)) (q (w 0xa7a141c64b0505 0x25523f0c2f502ba 0x3454312862708f2 0xc9c32047e38c96) (w 0x11123f2c5e70b1e 0x7a23f7c4471a12 0x1a5435b867f0d1a 0x36c16888828feb)))) (q (q (q (w 0x173c15987d0902b 0x19fc34881e88fa3 0x14820f4c4e10d72 0x26fc3c244e1955a) (w 0x173c23c87f49057 0x7a63dd80b303d2 0x1ae434284790fa1 0x3b4327864b072e)) (q (w 0xd941c1836b03d2 0x7a602783b30842 0x1dcc3bc86351041 0x1f463b8877b0efa) (w 0x1a3c3fac64d01e1 0x1fcc1a581e89073 0x314a0f4c42108ba 0x111a42cc34b06ca))) (q (q (w 0x1954210844503d2 0x195632787e283d3 0x1e423f1cbb90d2d 0x26fc3c64867902a) (w 0x220e16e85ce90d3 0x227666889a71135 0xb1a467c1a70a45 0x23562e885f314de)) (q (w 0x186c527854114e1 0x25560128a6891ef 0x269e012802b037d 0x96c129827318dd) (w 0xf54117839f134e 0x339418886271946 0x26fe52a842108ba 0x2a1a51dc2d10f1d))))) (q (q (q (q (w 0x2ac4d387f58fea 0x29544df883f009e 0x117402781e90156 0x1724dfc7f30842) (w 0x23da52ec08b00d6 0x1fa43b083030c72 0x209c3e447618f9a 0x1d863b08303107a)) (q (w 0x23de3f584bb0f95 0xe7c4d3825b0ec2 0x26fc22084830186 0x2a34434476183d2) (w 0x1e2e3c5825b10ce 0x219e1e883d50b3d 0x1174434c04f107d 0x982534c7f30842))) (q (q (w 0x1fcc221845d005a 0xa7a538c1e90842 0x2442546c15305ea 0xa7414f81bf0656) (w 0x32d2552c029005e 0x2a9432a4b0b818e 0x19562238a8d0766 0x1a5c54382f516dd)) (q (w 0xe5a552c6450c96 0x189c31283d50bea 0x934195869b1683 0x17d41ea8d04969f) (w 0x6f25b0c6250c4e 0x1a341c1836b0326 0x2d3c5b083130d2e 0xc544474b4f94aa)))) (w 0x5640a987ff10b2 0x13c13c80ed1062 0x111c1d987f308ba 0x5d9c421088a)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,16617114660564635238629881849370001412),(4,4685909891720273322016),(5,138554573168781),(6,25994192765705135744663556),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,657604719426961424),(25,846777897163235461),(60,235),(61,5435953191798937713921564562554884),(76,508950742452011053),(88,155037179535383),(117,8117526774614708363397),(134,508967237811044429),(141,959369536913703059),(159,9445872500154570481852),(160,1148557009375518910),(161,99515802632276),(162,56630687752199),(163,9445872495206566863053),(176,10773132750418941878276),(177,10773348923201055662084),(178,10773348927599370608644),(187,810742502202318980),(188,1026915284316102788),(189,1026919682631049348),(199,10846928735012546469894),(200,10847144907794660253702),(201,10847144912193109417990),(212,819750800968704134),(213,486445391383273513),(214,1035923583082487942),(218,55531511914532),(219,13221568582),(224,8523726903),(226,5192928284428313661221288237523106),(227,90713736257556),(228,53330475032593),(230,279256165937225769),(232,34156176249234388490338350),(233,55531914371117),(234,3726656680788855595061),(235,9076770979996205637767),(236,11208024151),(244,391859900315410452),(246,8781695141208258961583),(247,216057927548972),(249,8412562077158187901096),(250,454910295165706260),(253,126457663250575),(254,9445872508950864920789),(255,14647097629632178044934),(278,30239925592079),(280,9335178522163913654413),(304,319784162389303300),(312,55531042127892),(313,201764276387884),(314,2576145824942536697454582382780422),(321,17531416866987303042596868),(336,12349415557),(353,104465954168998),(354,10773132750418941878293),(357,1107989974287311029),(359,1107989974220185769),(371,1135011022027194523),(373,1108009767241474203),(374,1107989974219120679),(379,274751466596843564),(383,1053946228801650850),(384,9445872508950931742893),(387,32988100558865),(398,9408893424920318804130),(404,1144019320726470803),(413,887298196832829572),(414,896305396087570564),(415,950348591616016516),(416,124804368744580),(423,1008923978503749768),(431,116561924366468),(432,125358017388676),(441,98417364082708),(446,117661570228358),(447,126457663250566),(459,224306412503116),(461,923326993851793540),(463,391859900315246596),(464,932334193106534532),(465,118209782120595),(466,986377388634980484),(467,454889953395122181),(468,119860593524899),(477,50583239294981),(491,69826572378191),(492,6936804533563641110676),(493,990910679573217349),(496,9445818463007429746864),(507,2213848004916915896326),(513,436895898266763281),(518,1139548152262303761),(533,9445872513896585896016),(540,981902380739747986),(552,9335065929974743187652),(562,77380587593332632860598448),(563,15089828495700107870212),(565,1013430876867567764),(624,8560329690577946796094),(626,15436906723),(630,34155881006742070077235208),(634,1126004373065261239),(638,70427898945374174525563028),(647,60480052543575),(652,8412674664949647474820),(656,1071984270166769830),(658,125906229469331),(668,1139548160853287093),(669,9445768893167844507744),(670,441403896880578610),(671,1567305453124837452),(689,1080994217999302828),(690,1135039063399170220),(713,1080995317645164718),(714,1144046262788145326),(729,6644490310),(765,1153061709319676092),(769,1148555905367113890),(770,9076816018191838306482),(788,572017632728367166),(799,213856219611140),(800,9445881522749001547966),(801,216055242866692),(802,218254266122244),(803,414377898519330836),(804,213858904293420),(805,222652312633348),(806,3318039),(807,224851335888900),(808,945855437886095507),(810,21103380907653271365190482595590324230),(811,3219725),(813,3252501),(814,3318037),(815,14026547232),(816,3186967),(818,3252503),(820,1153060608666992819),(821,3350807),(822,3186971),(824,3318043),(825,3350811),(829,3318049),(830,3350817),(832,3219749),(833,3252517),(835,3350821),(836,3186983),(838,3252519),(840,3350823),(841,14499402080404399087634),(842,213861052039244),(843,217707194990636),(844,222105241501740),(845,224854020571180),(846,16913277054),(847,216060075294796),(848,220458121805900),(849,1148557009375518903),(850,3350847),(851,88859811120683203371794438),(852,3252549),(854,3252551),(855,3318087),(857,222657145061452),(858,218259904036963),(859,217709342736460),(860,224307217989731),(861,216060880781411),(862,222108194734179),(864,3318097),(865,1837537925454839866),(867,3219805),(869,3318109),(871,972895731307823287),(872,122106156801986368461291570),(873,3219821),(874,3285359),(875,756685010740740136),(876,1026900988382969956),(878,954843394345042004),(880,3285357),(885,138548264091780),(886,1143994578694602878),(889,1080944183911415920),(890,963850593599782998),(891,819735405523927094),(892,1035908187637710950),(893,1008886589873487968),(894,810728206269186100),(895,319778115947659271),(896,8634116662475946909868),(900,7859141737249454235781),(906,16845365358),(910,1148557009375502517),(912,1026939476591943827),(914,100616656552071),(916,54429382639636),(917,486444288650321940),(918,66498890031610684440100996),(920,5192923329041194579903115133526178),(922,55531042119757),(924,454893802491289620),(926,9445818460806795092077),(928,9194569796),(929,9335115471767989117038),(930,1139543212245655733),(932,1837521980522930254),(934,118757189099655),(938,486444289657053225),(944,54707435531306722195308585),(949,454900949786730532),(955,140200014946470),(959,454900949786730537),(965,66497598547826098466857001),(969,18135842856281024290144260),(970,18135842856281025699545094),(971,8412544059460740776084),(972,8560329705973257527462),(973,8560329705973257527465),(974,77380144857964065217847501),(975,9445872513899875238061),(976,77380587633869427754893516),(977,32989040254996),(982,69827176546359),(989,2069053383902744670136239971680260),(995,722988116472113698553806782468),(1000,66497561474186272458932276),(1004,274745968568901640),(1008,55528894341140),(1009,30829748465705265861550086),(1010,1153061709319823535),(1014,6912925778),(1015,3542180232853445001236),(1016,846777897163497605),(1017,5839167510),(1018,17531416853471006937989126),(1019,95118830026900),(1020,8523505726),(1021,108313439240333),(1022,6912925718),(1023,21103522817663573781386730943262277636),(1024,1071984270166614182),(1025,572024230469492798),(1026,579425762190514891893446639783),(1027,8523276310),(1028,128657961615559),(1029,5838888982),(1030,1130524467246309524),(1031,77380587570808037050065044),(1032,34088551882774),(1033,1153061709319864540),(1034,16980041909),(1035,1067452075250319412),(1036,1067469667436363860),(1037,1153060609405583580),(1038,60480052568134),(1039,990910679573217461),(1040,9445881522748665929948),(1041,77379369779402713531711528),(1042,201766424133708),(1043,1148557009375428796),(1044,140200082071718),(1045,1148541062429278262),(1046,140200082071730),(1047,9335137996365948010692),(1048,30240126828564),(1049,69826371051542),(1050,69826371051590),(1051,1153061709319864508),(1052,1328591578431897606),(1053,8523825207),(1054,1148557008301686972),(1055,243207025469734916),(1056,387322213545590788),(1057,12349513864),(1058,30240126607365),(1059,1139548159443697773),(1060,463926291520200745),(1061,819737051435286580),(1062,9445872508951536042172),(1063,1143996227424780340),(1064,1080945831702069300),(1065,572019281995628561),(1066,16845365310),(1067,3320765255823988736044),(1068,222855504344233872805989597190),(1069,103366442524819),(1070,959370087072440467),(1071,990910679707459732),(1072,1148522370933645490),(1073,55528894382125),(1074,855785096552456327),(1075,62129655373895),(1076,319785261900906500),(1077,55529901023268),(1078,1153060609606779061),(1079,963872030854643752),(1080,9999908916),(1081,1139529467276443796),(1082,101708449873960),(1083,1842001935952134150),(1084,1053947328648847525),(1085,1153060609002676412),(1086,115460667506835),(1087,115461003051155),(1088,14295687315),(1089,441397847553171506),(1090,855785096552505513),(1091,1153060608197435573),(1092,56631627382820),(1093,1044936279962443912),(1094,1153060607593250925),(1095,8523571262),(1096,77380587593335931865440464),(1097,8634058124478226407589),(1098,1107986675685179443),(1099,46733808001044),(1100,1153060607929024720),(1101,69826572509246),(1102,828762945273864295),(1103,572019281996062790),(1104,69824827342870),(1105,968375087236792486),(1106,118209849516195),(1107,454896551270359060),(1108,69822679760934),(1109,1144037465017401499),(1110,9371954913422083604622),(1111,33854018585810625662386222),(1112,8523276326),(1113,3136320334185749331972),(1114,463926290647785513),(1115,623994323983129723818510745796),(1116,9335106447525834768546),(1117,32989040255012),(1118,53332488618001),(1119,9335097462319832735908),(1120,34088551882790),(1121,1139539361270186146),(1122,486444291267928132),(1123,74357571811289139212730516),(1124,9224412492627606724791),(1125,454892702644117542),(1126,631420149206582906963197501602),(1127,74357498236005667501957255),(1128,69822679785510),(1129,9335160511064878760114),(1130,1130504673822130303),(1131,454917442998018089),(1132,1130506872711053460),(1133,11878760480),(1134,62125158744072),(1135,62128916791313),(1136,55531511914578),(1137,114905475416096),(1138,1026919676791791668),(1139,4686022495456262209580),(1140,1026920776303419446),(1141,11878776864),(1142,77077654905422054654574754),(1143,81919790981188),(1144,1035926876180766772),(1145,8634116660276118233255),(1146,131404458352762),(1147,16912466016),(1148,53332488224785),(1149,67623992074260),(1150,62128917102660),(1151,463901001477644326),(1152,67627213692996),(1153,55531042111558),(1154,508962286787174438),(1155,382843355278901268),(1156,828761849185280148),(1157,792718756300292232),(1158,990895282047819909),(1159,9335097462319832473764),(1160,8523333683),(1161,436895898602676292),(1162,8560320698775009263749),(1163,47833453846550),(1164,120958896734355),(1165,936845491127328910),(1166,8892267487367984693388),(1167,1031445275444158597),(1168,9224480046622218576019),(1169,72543814246061062355009672),(1170,114358941237381),(1171,1085481870748164238),(1172,120960977436820),(1173,12751888526),(1174,1044961022799618212),(1175,990910679572062229),(1176,59380406312996),(1177,218258896764932),(1178,9445818464106941358256),(1179,60480052420678),(1180,495452589698629654),(1181,936845491261546632),(1182,69827176570983),(1183,631419243840446821342454792354),(1184,1153060608130326709),(1185,1062975421308764229),(1186,88255311515560969450618884),(1187,9076694401758298259591),(1188,1144046262788087982),(1189,990895283725705364),(1190,38387490413869084560539692),(1191,6789226034487611670591),(1192,9076870068535266418854),(1193,8855473082259450224692),(1194,22542538678277),(1195,7010591510953762545734),(1196,67627347927110),(1197,1153060609605869629),(1198,8412525992279229759508),(1199,9076870067985173766183),(1200,9076838540034976899143),(1201,14497022085),(1202,103366442524836),(1203,62126970511368),(1204,62126970707985),(1205,8781474434586324025489),(1206,633901768398830479985848262697),(1207,56631627538470),(1208,56630687752233),(1209,8855504633851362640020),(1210,66498779337617297264885796),(1211,120958897053844),(1212,6912925734),(1213,9445872513900143747260),(1214,3394583758416468148230),(1215,8855473099851636269140),(1216,1080981565830127687),(1217,56630687973398),(1218,9076843046387410083975),(1219,118211795779765),(1220,1022420481855627428),(1221,13221101576),(1222,1022418282630906004),(1223,8781690634858913120422),(1224,77380587588826833874288788),(1225,9408911461862038323366),(1226,8892371100950437871782),(1227,43985028849681),(1228,62129655119889),(1229,1040432681274720391),(1230,1031424932129947781),(1231,77380661434325732129390767),(1232,1107986675685302447),(1233,1040435979876753589),(1234,463918594536169513),(1235,26391030702085),(1236,572019282331623472),(1237,9076626847213796245567),(1238,990895283188695173),(1239,56631627399206),(1240,1139540462862303355),(1241,5192928284428055190603983178080418),(1242,1135039057156775977),(1243,792725353370058887),(1244,1013428677709955220),(1245,9335065929974743187604),(1246,9076870068535266418886),(1247,572004987136540713),(1248,1130533264211607716),(1249,77380587570812985120686244),(1250,138553766617157),(1251,125355601207437),(1252,1144039658134085701),(1253,62128917037073),(1254,15053092659383337893938),(1255,454892702778163205),(1256,66498779337617297734672482),(1257,118759403888788),(1258,463901001544704022),(1259,454896551270432809),(1260,1153060608667197628),(1261,990909030103941189),(1262,860283745827127432),(1263,8412706192894945697940),(1264,62128917086216),(1265,56826302738913760392159300),(1266,382843355748802580),(1267,31131979875570177766735876),(1268,131399223705648),(1269,1130538760897487046),(1270,495452590638030889),(1271,1148555356550946997),(1272,2324537477657939599368),(1273,62126433837088),(1274,140754468692149),(1275,968371786755506323),(1276,14429888659),(1277,121510263562405),(1278,4021840617514677665836),(1279,34088551628819),(1280,53332421550148),(1281,53332421550112),(1282,250093207523088300872695193606),(1283,1080994217999442092),(1284,1153060607593251003),(1285,418884249006489676),(1286,71637267414776882990039188),(1287,1139548160517644476),(1288,463924642386993193),(1289,1139529467276443829),(1290,9445872513899875115196),(1291,69822679752751),(1292,314470925711941903351168745516),(1293,247725470047715335),(1294,1144034165945630846),(1295,62129789739056),(1296,990910679573217301),(1297,125358017388685),(1298,8412706206641659805877),(1299,68916889244796382031970452),(1300,486444287844851717),(1301,8523227183),(1302,972895731106496695),(1303,4132561614353581309996),(1304,4132561614353581310001),(1305,1639371844329504817),(1306,463909248687333417),(1307,247725470584791078),(1308,1139548160517701693),(1309,138550881722422),(1310,56631425687559),(1311,59380540940324),(1312,30528771529027799841030148),(1313,454917440850272261),(1314,16913195134),(1315,59380540940356),(1316,55531578957860),(1317,968378385771675814),(1318,61028264697864),(1319,77380587498732848476881044),(1320,33853944681723146380099628),(1321,8523333691),(1322,1040443),(1323,454917444944371744),(1324,56631627014151),(1325,1153060609606778989),(1326,108862792409223),(1327,118209714831414),(1328,53331616120840),(1329,108312969494662),(1330,53330877489160),(1331,9076838520244908998831),(1332,391859900449439748),(1333,1026940575633997924),(1334,6510207008),(1335,12818833530),(1336,414379000178573353),(1337,60480052568151),(1338,14610325770565971460142),(1339,69826370846779),(1340,1148557009375109293),(1341,1053962174002200711),(1342,1085481321462112396),(1343,1107989974220161063),(1344,15053047628335000698926),(1345,179776191578188),(1346,30830929201458765682499590),(1347,222105241526313),(1348,69822209974304),(1349,74357830281905344559374511),(1350,29140078370836),(1351,121510397911126),(1352,981902380337037398),(1353,8412706206640183353512),(1354,4685878361574743588908),(1355,1139540462862303419),(1356,463926292258414633),(1357,12818833491),(1358,8412688192243149996164),(1359,8117526740522532208710),(1360,9445872508951535780027),(1361,5192923331761462141452026243301538),(1362,2576009637333004829714277631836164),(1363,9408979012556504359090),(1364,8634103167071704154309),(1365,118211728097364),(1366,16040058942),(1367,14831853600),(1368,1080987069898653895),(1369,103366442524835),(1370,8892267488467496321164),(1371,1080983771162443888),(1372,463901001410486308),(1373,1139523418284261516),(1374,990904630581035153),(1375,9445881522748665798861),(1376,1085481871150817420),(1377,9445881521099734130863),(1378,792713258406576263),(1379,569517405508739995734220275814),(1380,130307430326404),(1381,56628540227631),(1382,463901001544548359),(1383,56631426162767),(1384,463924644199129120),(1385,13356277840),(1386,14462814868921438027822),(1387,34088820334630),(1388,28110661563314022130049030),(1389,727939573918184966781059522583),(1390,69827176489039),(1391,5192928283521803777459651633201326),(1392,633902378470239620021729198242),(1393,7584186385),(1394,9335065929974743072916),(1395,9445872513900143747292),(1396,756689958543065128),(1397,1035920279111000104),(1398,55531042029576),(1399,74357424381469331744735380),(1400,8892375604549394137252),(1401,74356907728502485467431047),(1402,130298906689604),(1403,9445872497403911725118),(1404,116561924366501),(1405,7584096288),(1406,972878686729674885),(1407,6198763614035793444904),(1408,15436669062),(1409,9076834030941080535174),(1410,118759605018759),(1411,62129319985231),(1412,1049447026616762533),(1413,3136189716049103593478),(1414,936845491127328904),(1415,314470925453696494618941046828),(1416,8892375604550803300525),(1417,7584096348),(1418,92368977051688),(1419,1062977070912282788),(1420,12349218949),(1421,1108004270019092678),(1422,91816133959767),(1423,62128916897829),(1424,69826572345423),(1425,4132561614353581309989),(1426,55531914567716),(1427,1035925232349929606),(1428,55531511914516),(1429,103366241173673),(1430,990910679573217413),(1431,544758000333941088814342766726),(1432,549493036112338997),(1433,1013430876733325493),(1434,1031427680908943508),(1435,9194487876),(1436,1040450275608510662),(1437,70126147096801536703266948),(1438,8560118013149324804231),(1439,62129185644621),(1440,1837538472056381502),(1441,120960776110213),(1442,1148557009375387823),(1443,1108004270019068111),(1444,101166412365969),(1445,972894631594926228),(1446,72846488539946319787458735),(1447,1416228003989632418680999714597458132716560390),(1448,8302007727800557535380),(1449,9335137996365948010660),(1450,70126147164364328817426564),(1451,81917643235378),(1452,14497259656),(1453,139102718173394),(1454,16980304085),(1455,2287666511357753499685),(1456,4685905391418845225022),(1457,959382729979379844),(1458,990910679572709523),(1459,77380144857966262831538351),(1460,47832447107091),(1461,1044962122512498852),(1462,1013428677710069908),(1463,69823015346224),(1464,1153060608667254995),(1465,13503584176538181550119),(1466,69822679760918),(1467,69822679785494),(1468,7584202769),(1469,62129789599785),(1470,1085480221950484616),(1471,9445872508951536042165),(1472,234198726703366148),(1473,1139529467276443844),(1474,77380144848956864486310063),(1475,128108541542441),(1476,224854221955118),(1477,120960709206197),(1478,1107986125593821247),(1479,1107986675685179539),(1480,90719708946482),(1481,130299711848496),(1482,76473782453557429774450736),(1483,140200014921894),(1484,140201894011046),(1485,1139548160517644349),(1486,53330340872209),(1487,9335137994716412084412),(1488,1148557009375502556),(1489,13503584177088541343783),(1490,8265105231902517043348),(1491,1148557009039925461),(1492,1040432681274720425),(1493,959367887847833764),(1494,31131795439656287464644612),(1495,1139548160517439581),(1496,828762948898160788),(1497,314463067251257427658866327556),(1498,9445881522745243000943),(1499,67623992123440),(1501,810740302977540228),(1502,89162411699641512257749008),(1503,1031424932129874068),(1505,981901280825409620),(1506,77077913385017968378003601),(1507,14315123789751604518916),(1508,116558232862804),(1509,255032272667680624427061526532),(1510,8449455565305607004329),(1511,118759605313683),(1512,9408911461862038323398),(1514,9408924972660920205478),(1515,38386715538020300621275180),(1516,887308094182588581),(1517,88859848212345678522023942),(1518,1040457421293019305),(1519,76473266007791356970631330),(1520,1842018980395655174),(1521,117110136324243),(1522,633901773896631326170330546338),(1523,1008923978503749780),(1524,53332488544325),(1525,436899747228958789),(1526,30829305680793252013326340),(1528,1153060609606721597),(1529,9408884439712303276198),(1530,5838651411),(1531,14647106637931078631428),(1532,131951059804241),(1533,1139532215988297893),(1534,1130524467044843668),(1535,13429734144349726933060),(1536,3800421125340722012201),(1537,8892344050210917433480),(1538,1783460090746355756),(1539,950360688592978068),(1540,1139548160517742780),(1541,14831853648),(1543,62127776063527),(1544,130306356584580),(1545,9335097462319832539309),(1546,34156213138218936416452684),(1547,10256777048639016419346),(1548,117110136275091),(1549,99517144924305),(1550,279804977871408416812245041188),(1551,38085295888482371839295534),(1552,131406002446470),(1553,609136625549358436973200851078),(1554,101166412365959),(1555,851277648030400656),(1556,8523726939),(1557,1153060607592603709),(1558,131957302001805),(1559,936844941103079560),(1560,114360954724497),(1561,1153045214430691535),(1562,1022438075987951764),(1563,6510190624),(1564,69825901289534),(1565,1567303803656110161),(1566,3431499767861364768844),(1567,2140029502323630850052),(1569,33854018518252231057358852),(1570,74357719601440899483492518),(1571,9076870067985376010409),(1572,8412679160296561352741),(1573,138548129570897),(1574,247606143699950350403966746630),(1575,17531416839961858464342022),(1576,1008926177124515936),(1577,3320765255821304053764),(1578,1819487238497837088),(1579,53332153065540),(1580,463926292795285545),(1581,454892702778335252),(1582,1153060608667254963),(1583,130306893258900),(1584,589330189420618157237992784041),(1585,135252212621487),(1586,5839142991),(1587,30226798337552225449451541),(1588,2048666987335829961805140569939974),(1589,8560329705974398263431),(1590,234199826416320516),(1591,13503521126143398363185),(1592,27203967239140392348729348),(1593,1153060608667295932),(1594,6510215185),(1596,279808000370424894123485380652),(1597,1071983720276615337),(1599,117661570228361),(1600,794641),(1601,74357830308926942525276326),(1602,454892702644117512),(1603,9076870068535266394247),(1604,105011884122199),(1605,609138438938087858917432672390),(1606,463904850171043881),(1607,463901001410486280),(1608,1008923978503725225),(1610,56631426146372),(1612,9445881521099197178046),(1613,1071984270166507591),(1614,1040435979809603750),(1615,572013782222954537),(1616,116561924366485),(1617,69823149563942),(1618,4685977447914109780012),(1619,71335183677961894102401192),(1622,14647264289761727758386),(1624,47834259185683),(1627,161082346160172),(1628,104465886945446),(1629,117110337773713),(1630,1328595429071634469),(1631,71335072983978957992132740),(1633,572019281995948094),(1634,6107619398),(1635,463926292661051433),(1637,6912958551),(1638,67627347927078),(1639,200664764760108),(1640,69826572509222),(1641,454910295165779973),(1643,238717171281231877),(1645,123709353820308),(1647,123709353820341),(1648,3726634149045883805737),(1649,1153060609606910013),(1650,69825901027369),(1651,55528357437448),(1652,454917444138770437),(1653,8523726907),(1656,549493036112338963),(1658,143617668984422448746939432964),(1659,62129655521321),(1660,62129655382057),(1661,62126568210473),(1664,62126568210477),(1666,432396697558696012),(1667,508967237274173517),(1668,432396697558696005),(1669,436895898468458528),(1671,30829748429675369062522886),(1674,222109872152620),(1675,572019281995808830)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2954468817f1549 0x1fcc210845d009e 0x2a964df80c5018e 0x1eee01683490f75) (w 0x1cac14f820f0a99 0x55c5d94bb982b2 0x15c43134bb39062 0x25b61a4896c9783)) (q (w 0x1ffa5e9c31514a5 0x141a3ffc27902a6 0x5643ff4bef8abe 0x11740278b4e8fff) (w 0x111422383b30fe6 0x29a413e829b0842 0x19525a7c15702a6 0x2d3c32ac29d04fa))) (q (q (w 0x11143f9845d009e 0x11740278b0b0842 0x2eca5a7c7f30842 0x2a964df8b4f154a) (w 0x18925a7c08b00b9 0x189a606c5f705b2 0x6f468a8c41845e 0x1acc42b83831456)) (q (w 0xd946068487090a 0x54c534827d0536 0x1114223845d02ae 0x13c22286550842) (w 0x2c2c3f9842108ba 0x1fcc210845d009e 0x15ec2438b128cab 0x189c5a0817f07aa)))) (q (q (q (w 0x1bc41888c8d1182 0x26fc32a8bb317c2 0x1fcc210845d009e 0x20843c64655954a) (w 0x204a4dfc79111d2 0x1cec3e787d3038a 0x1f220e2c0790fae 0x1fa43a388c3107a)) (q (w 0x26fc0e289c30aa2 0x2f420e2c0790686 0x26fe294858109c6 0x29a63e184bb0fad) (w 0x2a960278157107d 0x21a401487f5037d 0x13c552829d04f6 0x1fcc210845d088e))) (q (q (w 0x1fa431a87c88feb 0xdac1c085a5038a 0x29a428385410aa2 0x173c26e83430906) (w 0x54447b842108f2 0x716126822302b2 0x122436283650d29 0xdac35a48698766)) (q (w 0x11e40e285cf0d2e 0x56421082f310d2 0x1acc35e41c582a6 0x1b4247bc36506d6) (w 0x1b461b288f70d66 0x9f414e81c50535 0x117422284470fea 0x71632a81e90842))))) (q (q (q (q (w 0x1f423fac3b70a9d 0x1d8632a84830ec2 0x1eee1b583830f75 0x71229fc3910a7d) (w 0x108422e804f1616 0xebc5de47d18fe6 0xe3c353825904b6 0xe7c012802b134e)) (q (w 0xd941b587bb0886 0x2ac41f46a78842 0x29a622e804f0f77 0x13c0e280ab0d4d) (w 0x1f443f9842108ba 0xe5c3488192838b 0x14f2353c36506d6 0x5641d988590d7a))) (q (q (w 0x9e44188445088e 0xe3a3e8c36b0842 0xebc4608aa58366 0x11e436184890616) (w 0x10840ac8c670b9e 0x2ece22086cd04f2 0x2ef60dc817f0d2d 0xc3c0bf822d0469)) (q (w 0x21642fc8005150e 0x319c22185cf068a 0xdac2bc87d11766 0x1bc4325842106ca) (w 0x54c0ac82790c9e 0x11e416e86c28af3 0x31c0ab88308bf3 0x319c32587d098cf)))) (q (q (q (w 0xccc1c189f08fa3 0xa5c5d9825b0886 0x319c32784210af2 0x15e607680ef0fa2) (w 0xbd41798a871779 0x15e43e8c2790532 0x3bc633864b0c8a 0xe0c0df457981da)) (q (w 0xadc17085ce93e3 0x15e41cf81e885c3 0x7143f9842108ba 0x96c3b04bb38caa) (w 0x2ecc0168443134e 0x1fcc22e857903d2 0x1d8621081c50caa 0x1b8c3608259081d))) (q (q (w 0xe3c2ce82090a9a 0x1d845148a4906ca 0xb401589a70886 0x15e40f48bb3004a) (w 0x10840e287f308ba 0xbcc36841c58caa 0x13442428ad90526 0xe0c1c08345037e)) (q (w 0xa4e210845d009e 0xe0e2238be10e91 0x1fcc02782930886 0xa4e210845d06ca) (w 0xe0426a833115b1 0x13c2108383009e 0x2fa4221438386ca 0xa6a1c1c4210706)))))) (q (q (q (q (q (w 0x216413e86d11106 0x2f84223842111ee 0x108424284870e92 0xe0c149457986ca) (w 0x195421087f308ba 0x2e843bc4293838a 0xe0e3be87730ef6 0x133c2e782dd18a9)) (q (w 0xe3c36888f70d66 0xe0c3c582b306ca 0x6ec22e825b02fa 0xe7c012802b037e) (w 0x120c32a84210fe6 0x11040e28487090a 0x29c2159c29303d2 0x20fa149c2b30526))) (q (q (w 0x13c32586450fa2 0x3143f9842108ba 0x5642108271018e 0xcc426a42b38526) (w 0x64c15a80b105c6 0xf4436d866d0d12 0x13c5188a3314a2 0x137c12d8209044a)) (q (w 0x28a40dd85cb0b86 0x9401583a719d2 0x7142428487073e 0x1fcc15981e90526) (w 0xe7a058c42108ba 0xa4c058844306a6 0x2c621082b303d2 0x71631a86330f91)))) (q (q (q (w 0x213417881c71385 0xdb442c41c78aa2 0x17fc50e41e9868a 0xace02586fe8527) (w 0x118402680470375 0xe45dd42b38566 0xe7e02f81bc85c7 0x11821d3ca390535)) (q (w 0x1604641459d81da 0xe2a32ac5e709c6 0x1452336c36d00c6 0x18e43bc4689830e) (w 0x176428046c18ee2 0x1bfe29485008da3 0x1f9a3b0c0ed13fd 0x941c7478b96f6))) (q (q (w 0x21662af81768fa3 0x1de437fc4e30dfd 0x220e3b98775102e 0x1c02100c0790401) (w 0x1e4402470180f2 0x231e03c88c6900b 0xbfa461c0791185 0x1e445b42ff80f2)) (q (w 0x202603c8808916f 0xc7243cc07910f1 0x1e445c431d80f2 0x23de03c89b29173) (w 0x52476c07911d9 0x1e400d401580f2 0x7e03c801e8037 0x29ea4d9c0791545))))) (q (q (q (q (w 0x1e455449c380f2 0x28a603c8be493ff 0x1cc2518c07915c1 0x1e45e2473180f2) (w 0x28e603c8bde9467 0x3182449c0791125 0x1e44794a7180f2 0x1e603c88cc91e7)) (q (w 0x1a22170c27f05c1 0x8340b2468986d6 0x20ac3e641658372 0x5437e482b8ee2) (w 0xa1416882a8919b 0xad40dc4a7b8f0a 0x2aa665686969547 0x2b8633d80670279))) (q (q (w 0x1a625d9c13d0671 0x317c2b14bbb861e 0x4bc41386190796 0x1bda5dec5fd0606) (w 0x25aa5e2c015003e 0x2f7e0d182670b0a 0x3fa5f2c56916f5 0xa143cb47418e82)) (q (w 0x7c375479785a2 0x7c00d86f897d3 0x36c5de4c55802a 0x7c00d88cc98c3) (w 0x5ac2aa8502919b 0x1841c64c778a5e 0x5340a482aa80c3 0x1e6192807898fb)))) (q (q (q (w 0x320e00a801f0dad 0x2f6a649c3270401 0x14ac5b54bdb947a 0x5400d8be896d7) (w 0x3134102833297d3 0xbd434c4c978532 0x2042b14ca985e6 0x32ae097861900fe)) (q (w 0x32b600e80130ded 0x44410080850ded 0x32b4097812b0226 0x32be01289e0995b) (w 0xf62659c16f16d5 0xb3c191831d05fe 0x272167c0db0bd6 0x2f74478432384c6))) (q (q (w 0x36437d43d986c6 0x9ac1004cb5819a 0x230c6564cc184ca 0x44c1004cad8e4e) (w 0x4bc095807f1993 0x19fc0b14cd59186 0xc8418d820099b3 0x33b65ee87de99bb)) (q (w 0x32aa1a7c06f069d 0xaa415785dd02de 0xf2c0444cef8606 0x59c29c8cab0c32) (w 0x2cd409782af0bba 0xc0c06d87f11656 0xd242bc43cb85aa 0x2cae0618be68a73))))))) (q (q (q (q (q (q (w 0x2fae2108beb0885 0x193c27585f90b9d 0xd9429c8a048bf3 0x17e229cc4210af2) (w 0x111c14e829b139e 0x1e3c167877a8af3 0xb3e43a87650e96 0x17e63a988150ea1)) (q (w 0x2816266845b1921 0x33437e819b1051 0x28143b48be701b2 0x17e4266845b0876) (w 0x1dea167c875059e 0x281622d87651922 0x1f436b84c90035 0x44408a840d0e06))) (q (q (w 0x4ac097855d0ec6 0x36c63086190c66 0x17f43a8886d0606 0x33f62668c9099e7) (w 0x1dd267fc1e9088d 0x13dc26f85410e62 0x11045c0802b09e6 0x20844ae87230906)) (q (w 0x13c3bc83830c66 0x33f4076842108ba 0xb3c2668a0519e6 0x1fcc5f584830162) (w 0x4e21c1c43b08b6 0x4ac461862d011e 0x208662f86188c5b 0x13c2208caf1701)))) (q (q (q (w 0xb3c076842108ba 0x33fc3f980b117d6 0x1214210845d0706 0x1fcc5f582cf01da) (w 0x132456f42cf8162 0x20b441485dd033a 0x237a1c1c5eb064a 0x13c58548df8276)) (q (w 0x2816210895d88ba 0x11743f9804f0a71 0xb3e5f582cf0842 0x1f0a56fc2190c35) (w 0x1d6a657c771177e 0x324622d843b1922 0x1cc38885250041 0x3142679c06f00ea))) (q (q (w 0x324267ec4c10992 0x324616784bb0162 0x1dc267fc8f108b9 0x32461678c910976) (w 0xbc462885610c31 0x17f456c84c10992 0x1e14169873700f2 0x2c2c22284470906)) (q (w 0x108422e804f0f96 0xb3c3f980b10eb6 0xd3c65a4b0b9922 0xd3e22d843b17ce) (w 0x1f24681c56716f1 0x1f143878bd50a42 0xdac0ed80750396 0x10ec06184730202))))) (q (q (q (q (w 0xd8c058875b08b6 0x11e432789cc8397 0x15e40f4802f06d6 0x72c22284471062) (w 0x2c2c13c80ed069e 0x1d6c3f9845d009e 0x324416780b10842 0x7a61468ba88397)) (q (w 0x15fc5b9830f1181 0x1a6418588c0859f 0x12ec0e5434f8322 0x15e600d8c828397) (w 0x27224e6c01b1789 0x2c2e1b1836b19da 0x110c1a18cb31391 0x2c43b3836b0fbe))) (q (q (w 0x2dce0e5842108ba 0x2dcc24183cb1749 0x2c43b3845b0876 0x2dce0e587eb0186) (w 0xdac4e48cb30fbd 0x1084223845d0686 0x2dcc05881cb0ece 0x13c29c8bea96e7)) (q (w 0x1df43f9842108ba 0x1fa229cc1cb16e6 0x14042a085510b3e 0xe044e4852b09c6) (w 0x94419b4ba58686 0x1af4431834f061e 0xffc1cb84790b9e 0x2de409e8069071e)))) (q (q (q (w 0x25dc1004bc584f2 0xd3c11189779186 0x15642a887d710c6 0x1d3c3b386390e62) (w 0xd3e24f87df04f2 0x110c1a78bc50fd1 0x14e43e687eb174a 0xdac1b287df059e)) (q (w 0x192c06180b10ece 0x19dc3298be10de2 0x13c06386430d16 0x3143f9842108ba) (w 0x28140e58b730efa 0x72c5b9877d0fe6 0x2ea42f0879a869f 0x20c40a885048a73))) (q (q (w 0x1f7c3c8852b09c6 0xd0c1b58b0b1392 0x1df422e834f088e 0x10840e5876716e6) (w 0x177411841cb8162 0xaa467781670112 0x8c63f882af025e 0x2baa1a7c34b18e1)) (q (w 0x21d43a988c70bde 0xffc3e847f18e3e 0x1bc41a8857b088e 0x1a2c348869f0c86) (w 0xf54286822f0322 0x3b43138ca30bea 0x13c05883111076 0x72c3f9842108ba)))))) (q (q (q (q (q (w 0xd4406d87f086a3 0x1f46058842108ba 0x188a3f8c2050671 0xb543a04a058ae2) (w 0xe2a1d7cd05075e 0x11861b68461008e 0x13da3a0ccdd1971 0x8cc35e857b0b32)) (q (w 0x11e461485cf1682 0xe3c34986d50726 0x19ac3268443075e 0x9401586630cce) (w 0x1f4441f80f10696 0x11741b5804f14aa 0x108463287f30156 0x21dc3a443938396))) (q (q (w 0x13c055839317d6 0x108463287f308ba 0x1bdc5df86d88727 0xb5407f8c2500e6) (w 0x16666578784875f 0x13c41f80a9075d 0xe4c223834b0692 0x1f443f9842108ba)) (q (w 0x311a1c9c35101b6 0xebe2f78bdd1292 0x1a4e2b38c7b12a5 0x13cc18485c30c49) (w 0x6743b9802b0586 0x1d4447883d918da 0x117402783930ed2 0x72c3f98421088e)))) (q (q (q (w 0x239235ec0b110ea 0x1da422e86bd07b2 0x2c41c987510842 0x67c656439386a2) (w 0x30c07f43d98332 0x1b5610682988d7b 0x20823e8c5710b41 0xb341908cdd1186)) (q (w 0x30fa410c5d90bc2 0x14e243bc0c5018e 0x257422345398a5a 0x2bae1c984210fe6) (w 0x20fc17a827d1551 0x21a418985f515b2 0x13c1d9842116c2 0xdac1a4834b14aa))) (q (q (w 0x14bc2a886d090d3 0x21a40e546d195ce 0xe4c3f9842108ba 0x9f40b1829c8397) (w 0x2b6441f868705ea 0xe4c05881cb0e92 0xd2c3f9804f0882 0x108422e8c650692)) (q (w 0x87410040b195d6 0x11144ae87f28397 0x2c61c980b10842 0xa7414d820b02c5) (w 0x2c61a880b08727 0x147a1a8cc230a45 0xb44f044219292 0x31fc0f247f3804a))))) (q (q (q (q (w 0x25760b5890e90d3 0x27ba554c5850a3d 0x23e2301c2010c06 0x18e457348f98276) (w 0x25662b4895893df 0x2b662a8852f0a05 0x8024b2c30312c9 0x243c1004aeb8abe)) (q (w 0x8dc45c8bcd1312 0x1bb24c4c1e303ce 0x1bc3754b0b80de 0x30442814b6180e6) (w 0xaba5d2c50516e7 0x147a5e2c0db05fe 0x26225e6c6230ace 0xd7a445c16f1116))) (q (q (w 0xfc6084989917e 0x8025eac5050a06 0x59c1004beb8446 0x304615482af050e) (w 0x14462b6818b0a21 0x1682611cc0f17d9 0xd0261fc5a507a6 0x222c56c807300de)) (q (w 0x311e0b785250a5e 0x180410088f31551 0x12744664c718bb2 0x33044344c7f891e) (w 0x14e4145880107ca 0x1f4229cc19d1752 0x27a428f486984a2 0x320e2b3852093d3)))) (q (q (q (w 0x1b62648c36b113d 0x16341be4cad80de 0x32be01789e48b1b 0x144e1c580490a25) (w 0xb4c03c81f10705 0x33b619082cc8707 0x4a2677c41509b5 0xd8c6414d0d822a)) (q (w 0x5ac13481dc9907 0x2572688c0750e82 0x98c1004d138bb2 0x32dc0b14d1984d2) (w 0x346e3408652996f 0x2eea68ec3ef0711 0xbc40974bbb8616 0x230c6608b849a3f))) (q (q (w 0x33041f04d2185fa 0x14bc2a88d211542 0xa2c554820087c3 0x17bc66e82cd0bc2) (w 0x34864a686289543 0x2732682c3ff1a09 0x185a691c4c10992 0x2b643a34d259186)) (q (w 0x32f40c84d278292 0x1ffe0ab87fe997b 0x265a02cc05906f9 0xfa43184d298812) (w 0x30ac3954d2b8bfa 0x271c46c472b853e 0x9dc4d5891091b3 0x271e10c81769357)))))))) (q (q (q (q (q (q (q (w 0x1412615c2471159 0x5ea42cc50110b2 0x163c28f417b8aa2 0x108621085229a5b) (w 0x20041008c2b0a45 0x34b215fc28b057e 0x30ae2f3820111e6 0x34b62c085831439)) (q (w 0x230a697c5590401 0x99c49d4d318346 0x31162f78c449277 0x28c227ac4f50401) (w 0x34ce46183050b12 0x84e65382130a05 0x34d62ff84950c31 0x324a641c17d1905))) (q (q (w 0x14a458b4c93863e 0x8861108126962f 0x34de518858f1185 0x28c2533ccdd14cd) (w 0xc1469b4d398b1e 0x164e2c986409a6f 0xafa69dccdd0e01 0xafe69d8cdd0bc2)) (q (w 0x32a21fcc3f909a9 0x5fc4824d3d8c96 0x13042648ab69a7f 0x2bae3008aea9a83) (w 0x18642af8cdd09e9 0x1574253861289eb 0x184c2ec8ca69a87 0x351e18987949a8b)))) (q (q (q (w 0x27f26a4c7ff0531 0x130462a4d4b8762 0x353e13d88569a9b 0x186a3d0c3c10f41) (w 0x2bae461861715d6 0x184a2c9cd2b0b25 0x158430d47a18f42 0x33b22b0c8c30402)) (q (w 0x262442c4ced8346 0x21624c4c0130292 0x2b7c487485986be 0x127c575490f8abe) (w 0x31e62b58c7895bf 0xa626a8c0810799 0xafc5334d5382a6 0x243606c890c857f))) (q (q (w 0x32fa533c5ef19d9 0x32fe043821b010a 0x2fe05f84810871 0xbba21cc5dd14cd) (w 0xbbe14588c9017e 0x148a240c0630379 0x181c65f4ced86f2 0x17745338adf0402)) (q (w 0x91c6454adf89c6 0x2f22049c0970126 0xa144ce409781ba 0x21961698864848f) (w 0x11924cec2d31679 0x53c69344658c72 0x2a2e2f78a8a967b 0x1e2528c20914a1))))) (q (q (q (q (w 0xbfc301407985a6 0x2f2616a8c468c07 0x34ca559cab31821 0x31f44634c118c66) (w 0x322e1698d10988f 0x23fa049c23f0125 0x177446a423f8316 0x8c6181823091ab)) (q (w 0x1a9a29cc52d0a71 0x6741ec46a786da 0x20862e9882087b3 0x2b2242dc30310b5) (w 0x115c27f8b2f001e 0xaa42ee86190bc6 0xc0c07482af094a 0x221e4438940801f))) (q (q (w 0x13d21e5c49f0795 0x53c41044f59186 0x23fe18f89b29043 0x34ba4a0c06518a5) (w 0x230c30b861b0c02 0x17442ee82cc9367 0x32fe2f9883a965f 0x17f43f288ff0281)) (q (w 0x285441b48ff8c66 0x20dc0f981ca942b 0xb444cf88f7054e 0x1c408041cb850a) (w 0x127c4ef8a4e83e7 0x2364604499f8606 0xc0c24f8973025e 0x2aca46cc99f0c72)))) (q (q (q (w 0xcb447d499f9172 0x328c641862691f7 0xef41af49df88ba 0x174c2f082c69567) (w 0x2c5c10c8ca68ba7 0xc243134c8389c6 0x14842f08567059a 0x17bc22e83630a46)) (q (w 0x349e16985389a23 0x17022e9c2d30ba5 0x238e19c824b11c6 0x802697cc110fbd) (w 0x264a504c8b91412 0x52c0a7874f0b02 0x7c00a83409327 0x176430b4d338036))) (q (q (w 0xebe12283ae9aab 0x31360f582f31899 0x1caa6abcce711cd 0x10c443e472b82b2) (w 0xa7c0af87929ab3 0x51c55b4d5b8fc2 0x357625784db1866 0x1a2c6afc0490325)) (q (w 0xbcc17a822b03de 0x229e12d88a7066e 0x14a42a88c83173d 0x124425085789ac3) (w 0x35421888729ac7 0x359e01e84589acb 0x1e7e2fe879f1025 0x35a60a6814b0591)))))) (q (q (q (q (q (w 0x2a226b5c1a30401 0x18cc3e64a89849a 0x68c5754d6d8c72 0x35c657587c29adf) (w 0x35a62f78d691a75 0x241414e817d1129 0x39c0974d7382b2 0x55c3254d7580fa)) (q (w 0x123c24e8bc29aef 0x2441ef80a49af3 0x15741ab85069af7 0x83410285a49afb) (w 0x6f45708ca89aff 0x5f41998337140a 0x17cc16382c90612 0x34ec2af86190bba))) (q (q (w 0x922570c25b0bde 0x8e41004d3b8346 0x44c0428bea8473 0x192c095812f1952) (w 0x147a011c02301ce 0x17642f98b2f11ea 0x17bc55085590c32 0x138c0b8891491eb)) (q (w 0x159c40082cc9543 0x17143fc86210612 0x28a2400c5ef1a22 0x1e6a5f5c5d9029e) (w 0x31ea3cdc341067a 0x244414e43af875e 0x36066548d5a9a23 0x356e189832d1ab5)))) (q (q (q (w 0x34f26c1c27d0171 0xcb42e3827d140a 0x2d3a6c2c29f053a 0xa2c1664d8780da) (w 0xbc41988b949b13 0x362e13d829a972b 0x2f0a48cc0d51231 0x1fc414f4d8d8822)) (q (w 0xbd43d147f185ea 0x9d652a82749b1f 0x118a4efc7f913bd 0x364607782bb00a2) (w 0x2b6e5bb8adb11a1 0x34926c9c0650c89 0x16442934d25894a 0x17642f98bcc9b2b))) (q (q (w 0x177464e4bcd8ba2 0xa62537c5f314de 0x6fa64ec1591262 0x7c19d4d9784b2) (w 0xd741ab83a90036 0x7c19f84569b33 0xea400d801513fe 0x366e0d189b293ff)) (q (w 0x35a26cec19d1001 0x367e5378617060a 0x36726cdc14b1b35 0xd845fe4da18a5a) (w 0x24cc1ea8a749b47 0x1b72499c4631066 0x4bc03e8a758222 0x178c5334da58256))))) (q (q (q (q (w 0x36a60d18a6e9b4f 0x20cc22f82330ff1 0xc444ef48339266 0x5640a980049267) (w 0x32ac0408da2800b 0x35d6252812f1aea 0x3492002c2790009 0x34926d1c5fd0fca)) (q (w 0x17f4252879f1a72 0x34e6608887a9a4b 0x98c04783270491 0x92666a858f0332) (w 0x23326d5c7371b45 0x13042648dad8942 0x18cc0a08ac31452 0x2b0e2f385fd0e46))) (q (q (w 0x27a6d6c4911b59 0x36be1b0803b006e 0x36c614c81530d2d 0x3bc12d825117d9) (w 0x36ce5bb8b6f11a2 0xef41e08b7108ad 0x4f4205806096e3 0x196c31f867906da)) (q (w 0x2b6a030c0cb0cb2 0x20ca32dc6970d1a 0x32a419c42714d2 0xa62534c63f0cb2) (w 0x32c256dca690056 0x173414c4cb18852 0x118c02688dc9b6b 0x2fd26dbc36d00c6)))) (q (q (q (w 0x36dc5faca690f76 0x23026dcc25b134e 0x36f618b8dbb82fe 0x33e26dfc4a50491) (w 0x184c26d854107de 0x1fe42fa8b0e9b83 0x2e5419683ff0c4a 0x351e6a38332961f)) (q (w 0xb4c0814dc3951a 0x150427c89e89b8b 0x351a4f4ca0f1aea 0x52c01089e905e2) (w 0xcfc12d8969151a 0x177c2ed86ed0dae 0x36626a3c3430862 0x15429b852707d2))) (q (q (w 0x17bc0d38101130a 0x4026e3c47108b2 0x12e46cc4dc9806e 0xbc44eb86d91b97) (w 0x8453489e904fa 0x96c4b4814b134e 0x371c6a386d7067e 0x176c2f780b108c2)) (q (w 0x37141a185df083e 0x114c218842f1b92 0x118624c847108b2 0x37242308dc70de5) (w 0x10c42ef84591b8a 0x11c424c8453085e 0x7a616981e888c3 0x7a439282a10df5))))))) (q (q (q (q (q (q (w 0xc8459749e985a6 0x351e4c8861715d6 0x149c08a83e90995 0x337404988ad0272) (w 0x20846a383051186 0x24146b84d478bde 0x1d6c6a3817d0346 0x1cdc22d84a513d2)) (q (w 0x374230863b0f92 0x149c1f6805c88c3 0x38437d43ed86f2 0x2c443849e981a2) (w 0x10c46e486fc9ae3 0x37162388ae51376 0x371457982d31b8d 0x26ec2f185df085e))) (q (q (w 0x11c424c85ef1ae2 0x27a230c4610ee2 0x17cc1d34d718116 0xd421d3c6251222) (w 0xcfc0a5810103b6 0x76e2ef85d508b6 0x371623880730201 0x76c6e3c06f0201)) (q (w 0x11c44dd84311b8a 0x76e23082d701ba 0x11c40ed80dd0205 0xa640158db283b7) (w 0x2ddc07682790f46 0x2f3427c84569b67 0x185c30d89910bb6 0x3742528db305e2)))) (q (q (q (w 0x2344188863b02fa 0x13e63e687c90a16 0x37164188cb10ffd 0x371450dc0ef1435) (w 0x10c422b4dc584f2 0x30366068dc49b9b 0x76c3b884f90f09 0xcec22841db88c2)) (q (w 0x5400f83a9067e 0x30cc0fe84150036 0x18e4238849909b6 0x26ca230c1db03fb) (w 0x80227cc6170872 0xec04284571b4e 0x31441e384569b4f 0x149c50783790bb6))) (q (q (w 0x23d441085ab0b4e 0x13e46d386fb034e 0x4bc0958113022a 0x1cdc17880dd1102) (w 0x24c44eb45a78bde 0x1dfc06189da91eb 0x69c44a49318e56 0x30c4f480fb0536)) (q (w 0xacc62948958bde 0xb41a3883318ca 0x1dfc14f85cd04fa 0x4ba419c15913ae) (w 0x14a4653821b1906 0x1f0c2718551162e 0x142c2d388951066 0x349c3ad82b10b2e))))) (q (q (q (q (w 0x2256252845b0e6e 0x5643bf892f053d 0x2882497c75b0f86 0x54430c829f0bb6) (w 0x15442948b171906 0x225425285a7125e 0x169e39b845b1a4e 0x32e244ac69b1501)) (q (w 0x86c0bd492f833a 0x1bc5e681e1141e 0x269a0bdc52d1982 0x29a4035870f04b2) (w 0x1d6c16b8dc501fe 0x8c08986fb02f6 0x12940958919025e 0x1cdc05882f105e6))) (q (q (w 0x3bc188876101ba 0x1e14468817d16ee 0x2b6c3d1417b8b4e 0x5ec540c27913b7) (w 0xc445bb876101de 0x1f342d387850162 0x1dc20bdc1db08c2 0x5ee0ed817b03fa)) (q (w 0x23aa0edc36108a1 0xa740a881dd161e 0xc24392806f0186 0xb0c13b85dd0dba) (w 0x2c417a8ba90542 0x1ecc0f4819d05a6 0x33522d3c0b10f5e 0x35ca21cccab0872)))) (q (q (q (w 0x1c2c21c80c301f6 0x1ea40ac81bf00ce 0x1ebc12d85ef0e5e 0x2b7c26c86168873) (w 0x3ec095812f0226 0x1e9c397843915c2 0x344221cc0b10f5e 0x40406188a7065a)) (q (w 0x56446581bf00be 0x29bc58748eb84b6 0x202402e4adb866e 0x186427a855d0126) (w 0x116c56d8309165e 0x138c17880b10e5e 0x1ebc3d981a70bde 0xbd404b80f70162))) (q (q (w 0x1d5c47587a904b6 0xac43d7849f0b4e 0x2b6e058850b0f66 0x1543858d030a4d) (w 0x5f453a8adf80d6 0x404095805f037a 0x29d65a1825b0bde 0x138c53a8adb15c1)) (q (w 0x142c21c88eb0f52 0xbc43d982b10e5e 0x1e9c24f85a70eae 0x1b722d3c0b10f5e) (w 0x30c39280ff00e6 0x7a45d482770536 0xbb4465472585a6 0x350c5e142ed93ae)))))) (q (q (q (q (q (w 0x4e408a84d90972 0x230c0d18093165e 0x17bc397845b0872 0x1db405887a709c6) (w 0x2c40bd87b30612 0x2a3402287948873 0x141a26cc0c3012e 0x370436e860d006e)) (q (w 0x5445978adf051a 0x230c0df81a314ce 0x13640808a7500be 0xbb43d484e30e5e) (w 0x17bc392875704b6 0x1ea424f84390162 0xccc184831305da 0x169c392875704b6))) (q (q (w 0x1db42f787a70f5e 0x10e6058817b0f66 0x4ac25c81151785 0x21ec3d4872b0186) (w 0x2c4178849f109a 0x127457c44d98c72 0x14a46b08b170a02 0x20cc40c87a909c6)) (q (w 0x165c693875709b2 0x142c22d82b10872 0x1ecc3b687a70e5e 0x234221cc0b102f6) (w 0x3bc54082f504ea 0x1ecc188876116ee 0x136605887af0a16 0x37142d3c9a714d1)))) (q (q (q (w 0xbcc3d784d904b6 0x1d845bb80ef1502 0x136605887b30622 0x12e443d84af1785) (w 0xbc426c87258c72 0x2ddc3b080ef1502 0x1db421c87810622 0x2c40bd87b30f4e)) (q (w 0x13662a089428873 0x4fc24f8c331785 0x12944c8413f85e2 0x52c6b7472b81ba) (w 0x23ae252861714de 0x234465881850b4d 0x367a4a1c25b181a 0x230a4c8c8f305a6))) (q (q (w 0x264438f8537057e 0xc1417e845b0bde 0x17442ec8d94857f 0x2dc43d08ab11246) (w 0x33546178263011e 0x1c1c39388f300ea 0xbf418282bf0ea6 0x237c06e84a50e56)) (q (w 0x133431d850b1b66 0x9e4431865a857f 0x230c4c882230f1a 0x129439582fd060a) (w 0x1d8c3a38a550a16 0x133431d82bf0fa6 0x29be0d18d46857f 0xc144c8871f15d6))))) (q (q (q (q (w 0x133422d88eb05fa 0x148217ec4a501ba 0x2dc420e8ab10b22 0xf6403a8cd5185e) (w 0x1d4c38387270a56 0x237c06e84a505fa 0xbf6266850b1b66 0x14ac6ce89330f19)) (q (w 0x18ec15f82fd0ec6 0x52c69842bf899a 0x6bc39585371002 0xb40248a6885fb) (w 0x1dfc14f81bf04fa 0x1e1c0ac890513ae 0x2c412d8db305fa 0x9e44eb42fd8a16))) (q (q (w 0xbf43e9883311d7 0x6b416142fd8a16 0x29d606886f29323 0x348a56dc27913a9) (w 0xf8c1be4adf8bd6 0x640a5814f0a4e 0x15442948c8295c3 0xa6c20f8a20961f)) (q (w 0x1c4a510c80b08be 0x17244ba4b438812 0x22ac09c4975883e 0x1792455c08f1af6) (w 0x5340a783a9085e 0x156410a85bc96e3 0xc9c5144c0d87be 0x256c4eb4c538bfa)))) (q (q (q (w 0x36624adc2790356 0x1b4657386d10bfe 0x1d6c3e181ab0f89 0xd0c3aa41ab8ee2) (w 0x186c2ed854108ae 0x30c0e34c838c2e 0x303451841c788ae 0x1045d545878b0e)) (q (w 0xa14168851915ca 0x13ca28cc0e308e2 0x29ca606c15b069a 0x10bc4e84ca78ace) (w 0x13243e28c5109be 0x1cdc06e8c530282 0x1f0c4098541157e 0x31424e8c7cd094a))) (q (q (w 0x124636884910942 0x25746608b850401 0x14bc2a885d90c02 0x1ba634686e88943) (w 0x2b942f1870906c1 0x11c459980e305aa 0x2cb40ed47098932 0x288c09441db8932)) (q (w 0x12843684a2388ae 0x1fb42e4850e965b 0x330619f8450970b 0x340e238842f16b5) (w 0x149a688c4711865 0x16462c881a506f2 0x1242698c5d508ad 0x76a1f0c73707c2))))))))) (q (q (q (q (q (q (q (q (w 0x12643d081470bb6 0xd1c0e98a2e83b7 0x56442489d7147e 0xc0450441d389be) (w 0x184c2ae8bc28603 0x282644387708923 0x314c1a18d310c81 0x314e2a0861109de)) (q (w 0x30c62984a51025 0x34c638f82f10f46 0x34c430b84c91ac5 0x137c4ad8a730ace) (w 0x25c43ae495b8bfa 0x17343f6495b92b6 0x150441b82f113ae 0x29ca698c159147e))) (q (q (w 0x1d4c5dac325176a 0x13045354d319a62 0x256c6988d478992 0x2fc44eb495b957e) (w 0x2b846d14d318ebe 0x17f469885e70b02 0x2afc22d82791a8e 0x31542c388369ac3)) (q (w 0x2a9c278842f0a82 0x1e240ac82770b96 0x13943af873f1a62 0x2fc2272cabf0bfa) (w 0xacc32544f18bfa 0x9ec13e802d150e 0x275c3bf829f0b9a 0x1a8c3a9458782b2)))) (q (q (q (w 0xc2427883330b0e 0x256c6b084e50282 0x1f3c692878689cb 0x256c6b084e50e76) (w 0x13c6443875089cb 0x13246a646a398b2 0x23fc561495b957e 0x256c2f3858115c2)) (q (w 0x351c22d86a3154f 0x2ed43b446a3957e 0x29e45188d2295c3 0x13245b84bb5994e) (w 0x2b845da87270bd6 0x13943518abf0bfa 0x2a9e272845b154e 0x1cec3c381cb0ee5))) (q (q (w 0x72e27286a3154e 0x1ff43f682b50ff1 0x22d43b384e592f2 0x109c2b981d28d47) (w 0x74e3f68a730b9a 0x30c17884a51905 0x9e43b3873913ae 0xf541178894954f)) (q (w 0x29543fc862708ba 0x218c553831111a2 0x4e2351c2790d46 0x106450e8cdd08fe) (w 0x1c6c209826d0136 0x16dc12581bf00ce 0x28fc2b385410b72 0x1d3c3c8815914e6))))) (q (q (q (q (w 0x1734634409b8ece 0x1ff43f6857514b2 0x16de52a896f14e6 0x142c299809b03a6) (w 0x9dc4eb409b8b2e 0x26cc27c8a6705e2 0x1d3c3ef8791094a 0x149a27cc09b0ece)) (q (w 0x24c2c28321115a 0x366c06e88211366 0x1d4c299c5ef094a 0x208622d871f0ebe) (w 0x25d42f98c6511cd 0xbd425280dd0c2e 0x5642cb883305e2 0x1a8c04d84f91042))) (q (q (w 0xa6204dc1cb0b2e 0x20fc32681571952 0x6242e6842901e2 0x25e43fe87ed0306) (w 0x9ca27cc75d12e2 0x2a04632857b05ea 0x32c450d87f90c4e 0x295413c8dbd0622)) (q (w 0x1a8c29987868d47 0x1d743eb84f90f9e 0x2c422d809b0e76 0x310a04dc1cb0b2e) (w 0x328c2e1822f181a 0x20ec65887f90c4e 0x1d443be85338622 0x2a52351c597110e)))) (q (q (q (w 0x29402f8ce7194a 0x26cc1118267011e 0xfc420484830e0a 0x13542698c3707de) (w 0x1bf2410c7230b2e 0x22ac038883380d6 0x26cc440832104ce 0x208409d8705094a)) (q (w 0x1da439187510efa 0x38c3cb482188b6 0x1a8c44388208f2f 0x365a0e5c1cb0136) (w 0x72c50446a380ce 0x221c3b941cb8136 0x23d204dc09b0396 0x185c40982f10a82))) (q (q (w 0x15f20e5c5fd02b2 0x208637389ed1532 0x352247ac9a717e9 0x9e450d8cb1062a) (w 0x286c52987fe92eb 0x9e465889750532 0x1d4c0be8b2e92eb 0x189441d89790612)) (q (w 0x208e2f988230ebe 0x25e43f681b31b69 0x1f7c1b58a538716 0xfbc12585bc954f) (w 0x1c1a570c4d50672 0x2dc611b8267059a 0x2bac0a582cd0e4d 0x4ec1ef85bd16e2)))))) (q (q (q (q (q (w 0x20ec184856715c2 0x208c55386250c42 0x2c3c0e383431b32 0x2e8427385970522) (w 0x176c2e8855118ba 0xbc457385ff0be6 0x2dfc3be4823909a 0x208c2784aa79742)) (q (w 0x99c0ec896a89e3 0x4ec3828aeb12d7 0x1da4310856715c2 0x1c8c587877519ca) (w 0xbc457385f30aa2 0x13c44118aa7109a 0x13c604d84a5110e 0x854411c2670401))) (q (q (w 0x19c3878091014a 0xe241c583ef00be 0x71c1a18d9906d6 0x1cdc1488b0f0f8a) (w 0x18042ed84f10eb6 0x282404d8ae70bfe 0x1e120e3c4a509e2 0x13c61848311059a)) (q (w 0x26c0e384a51099 0x1d9c498877c8137 0x25d467041c78fae 0x1f4c2c387789413) (w 0xdac54f458784b6 0x3746d1875f080e 0x2a9e38f87630ece 0x1f4c3bc81cb0fd1)))) (q (q (q (w 0x2dc606e845695c3 0x19043eb8c9d0ef9 0xf142b38b710baa 0x150410f85630b42) (w 0x71a1e2cae105e2 0xf1440986130bb6 0xbc42c383330612 0x129404d8aa7110e)) (q (w 0xafc648875e838f 0x1d743b188870ea2 0x221c3bc43c58c3a 0x230a570c7d31412) (w 0x1da44a98b7194ce 0xbf43e74b7f8e46 0x150462e8b7f1412 0x2dbc5bd8cf90ad2))) (q (q (w 0x101c1788ae104b6 0x129417883c515c2 0x71e04d81c7110e 0x33da17ec5fb0fd1) (w 0xf16252861b0a82 0x71e04d81c70e55 0x286c0c38b6914d1 0x61c3d1895504f2)) (q (w 0x2dfe6588a6895c3 0x1fb24c5c4071315 0xa625dac93d0b8a 0x32c413c8d911aee) (w 0x350c6a04bf19776 0x26c0e387e90bfa 0x2465286b29887 0xcd426a8c371a2a))))) (q (q (q (q (w 0xbc4634c33904a6 0x1ac3794c838ec6 0x132c1ef8925013e 0x220409c81150246) (w 0x23c4ba878d19ba 0x221c1828aeb0ef2 0x320c09d8717094a 0x1d1c3b18c430c3a)) (q (w 0xbc40e3809b08b6 0x2a9e2528aa692eb 0x187415f8bb50ebd 0x2a9e4438751154e) (w 0x2fc65f882791aa5 0x16842b38adf0c81 0x190640985410aba 0x88c6db88f507ed))) (q (q (w 0x2c4320874f15d6 0xc245f884a504b6 0x1dd21fbc25b0666 0x12946d1864112e2) (w 0xc241fb877d0e46 0x221c178825b0666 0x36dc6dc8dc287ef 0xfdc5b780b104b6)) (q (w 0x26c553825b038e 0x254a320c2f112ea 0x230c2528a1f14de 0x1904391876910e2) (w 0x2dbc30e80b108b6 0x2a9c12d81c707ee 0x221c4ba809b05e2 0xc240ec8b2e87ef)))) (q (q (q (w 0x1e346d487db0c4a 0x180410085f31076 0x120c30d86170abe 0xfdc17e874709a6) (w 0x294a0ecc09b038e 0x1f6c1a1832d1302 0x6c2c884570c4a 0x17442ed85f30bfe)) (q (w 0x35543bc86f30aba 0x2bac48c861b0c2e 0x1294443890d01ba 0x116c0ec813b0e2e) (w 0xfdc17e87630e8e 0x1d9a0e3c09b038e 0x71c1fb83c50bf6 0xcb42528af683b3))) (q (q (w 0x15e217ecafb154e 0xf1417e46418b22 0x26c1fb81c703b2 0x1f145708784838f) (w 0xc242b38c991462 0x221c3b883330b42 0x2c4409879f0a82 0x96c2fe82f10e6e)) (q (w 0x1d6c04d87c90f9a 0x35120ecc4a5038e 0x142c4d485410a6a 0x32742ed8a5a85fb) (w 0xbf43e243c59262 0x1dc41e287c302f6 0x18741788887060a 0x26c3e4825b03b2))))))) (q (q (q (q (q (q (w 0x1f120ecc1c70eb6 0x12940ec43c582f6 0x7642fd87cc83b3 0xb4446343f7838e) (w 0x26a41e245fb81c6 0x96c1fb861d0a82 0x71c148875b0f92 0x38c53d409b8136)) (q (w 0x186c04d8770878b 0x7640e384a5110e 0x57443588628137 0x16dc0e3c38111ce) (w 0x17d422e883b0bf2 0x13540048c3d084e 0x165c0588c3709a6 0x133404d86330ece))) (q (q (w 0x22ac0388afe83b3 0xccc3a983091102 0x2921fbc76716de 0x204035801b0826) (w 0x4bc48c81150dae 0x16de06e812b121a 0x2ac0af804f14d1 0x1fe41d3829908ba)) (q (w 0x1d4419789111142 0xbc4306830307ee 0x335404782670b6e 0x1c7c058813b0e06) (w 0x26c3198767094a 0x76406e845b099a 0x17c4c541d98eba 0x2f4411b8923186a)))) (q (q (q (w 0x1d7c2c78bf30992 0x1d8c266836306d6 0x101c54f808f01ba 0x37465588c30a6e) (w 0x103438184a50e3e 0x133404d863b0bfa 0x2ef20ecc1d90ec6 0x3fa1d3c4a501d2)) (q (w 0xd344f0481380d6 0x68c5f9486b80ca 0x12944b98a0e9143 0x24c613e8a68918f) (w 0x3642233ccb108cd 0x32c432784671016 0x15ac1b8881c88cf 0x2600484d49017))) (q (q (w 0x1ac22b84310dd9 0x20403e80a51b5e 0x33541338ac1011e 0x1d3c38d84a501ba) (w 0x6fc02488f492eb 0x262e0ac8bb91196 0x2204455807d1065 0x335419082671582)) (q (w 0x1c143918769094a 0xc0c2528a269067 0x262c4388833144f 0x25d452a8533150e) (w 0x134436d813b07de 0x282c34a86b309a6 0x165c0ec80b108b6 0x28c6266809b0c66))))) (q (q (q (q (w 0x25d420c841313fd 0x129426a813b0e36 0x10244ba49ff81ba 0x11d44ff8a5387de) (w 0x1a446af4a5b8c66 0x55467386f10372 0x29be41d88e70af6 0x6e4059815b0505)) (q (w 0x29bc26f850d0b9e 0x13c197832d1412 0xc4c41d845f08ba 0x1fb41c28d568507) (w 0x223c614828309aa 0x117452d8a550bea 0x133404d8a31084e 0x1df2141c59703b2))) (q (q (w 0xedc69a87550606 0xd1c2d684d113fe 0x4ec319897507fa 0x137c4734347986e) (w 0x13bc2d6c1550b86 0x28261db8a490766 0xeb427785ad09ed 0xd1c50484d10762)) (q (w 0x26c2cb81d90506 0x4545114283899a 0x12944ff839d085e 0xe761f8834781ba) (w 0x14cc54f898b10e1 0x1b84543839106ca 0x120c24586c90d96 0x165c0ec80b109a2)))) (q (q (q (w 0xe7452a83950722 0xa0c266809b0c66 0xf441e988348a67 0x18cc141839d0a66) (w 0x1dfa141c4cd0136 0x1de42c3815913e2 0x37446383a705e2 0x13a40dc439d8bfa)) (q (w 0x119c16f81930b9e 0x1b9c37881ef0d22 0x13c435836b0afe 0x1514119845d08be) (w 0x2e545bd8cf90666 0x11e422e839d04b6 0x18740588a0b084e 0x134424184d50bfa))) (q (q (w 0x1d541d3877885bf 0xb7c1db83b319f2 0x17344eb42df89a2 0xe743bc82f108ba) (w 0x129406e8c61118e 0x18ec16f84070bfa 0x76414184cd0136 0xe7406e8a9e85bf)) (q (w 0x1174214864e873b 0x2dec1ea8db710d6 0x120c24586cd073a 0xe541c880b109a2) (w 0xa0c31d82df07e2 0xa0e0ec84cd0136 0x239a16fc2671699 0x1dcc63482f509f2)))))) (q (q (q (q (q (w 0x11e441d8787102a 0x2c400484d31416 0x18cc3eb859703b2 0xe7614184cd0136) (w 0xc242b38d3b0f0d 0x223c614883b0f9e 0x2a7c505847906d6 0x373436c446789a2)) (q (w 0x294040806b06c2 0x99c06e8ac1124a 0xd9423344f9811e 0x23c27c83ef153e) (w 0x4ec3888cd504ce 0x1f5c39d80b1073a 0x1294266809b0c66 0xd821cec28301ba))) (q (q (w 0x45422b812900fa 0x13e42098a6b085e 0x4ec38880dd19aa 0xeac61b84a50e76) (w 0x231a1b0c283073a 0x22843e7439d81ba 0x2fc41b1836b0f0e 0x33541788333153e)) (q (w 0x1dcc06e839d080e 0x1cec25283a70a6e 0x103438881d904b6 0x26c31d85fd0fa6) (w 0x7661418361099a 0x84c3a185670b75 0x154429484e3161e 0x1884119857a8507)))) (q (q (q (w 0xe762e287f906c3 0x141c28484e30a69 0x6fc1a1854102a2 0x97403389970b4a) (w 0x107c1ed838a84bb 0x118a1edc7ed06d6 0x1fb41b585c917b6 0x24940d286f288cf)) (q (w 0x7e40498111127e 0x179c66a862d03e2 0x1fb41b187db09c6 0x30f438b842708ba) (w 0x30dc1f7840907e2 0x2c422d84d309aa 0x18cc06e84a50e8e 0x13e60ec84cd0136))) (q (q (w 0x20ec14182910bf1 0xb7a141c7670ebe 0x1f7c06e8cd50a52 0xb7e2a8874f0e36) (w 0x239c12987d90671 0x1fb41c2828305be 0x30f4213847908ba 0x764058840907e2)) (q (w 0x30dc266809b0c76 0x13541f784d30906 0x1d7a141cafb09f2 0xfdc587832f1872) (w 0x1d9c2db82f10606 0x26c22d863304ce 0x335404781d9099a 0x1c0c38f84a501ba))))) (q (q (q (q (w 0x2d8a1fbc2830276 0x3664491845700e2 0x132426081a5046e 0xdac3af84e3127e) (w 0x1d8c2038a9f06c6 0x7e404783f70c76 0x129406e8cd503e2 0x133404d871f0e06)) (q (w 0xfde141813b03b2 0xa421480630c7d 0x315c362845d071a 0x122e505848b06ca) (w 0x3354455823d0a41 0x1f7c2da85a90b5e 0x18cc16f874f0e36 0x99c45544f981ba))) (q (q (w 0x1c4c27a8cdd0a67 0xc0c58782d70e7e 0x161e2a88a0f060a 0x2a340a882ad1065) (w 0xcb45fa821107be 0x20ec4738d99065e 0x17fc30484570c4a 0x161c2ed85dd0be6)) (q (w 0x19406e80ff09f2 0xe3c1b1836b00be 0xee41d9866d0712 0x13442458391076e) (w 0xa0c09d80b108b6 0x26c31981d907ee 0x7043534211899a 0x2d0c66a82230af6)))) (q (q (q (w 0x6fc0a88b170e7e 0xb7c52a8a87037a 0xfbc2a8836b070a 0x37437783fd07e2) (w 0x19b46c9838a8447 0x107c21484570686 0x1adc06e822308ba 0x8441f883fd0d66)) (q (w 0x7641fb82830276 0x846266809b0c66 0x1c6c20c84131439 0x2054478422385be) (w 0x6e40a88b170f12 0x2a3437886910326 0xc4c19788f50af6 0x1894310883b11ce))) (q (q (w 0x1fb41ca85510162 0x109c22e845f009e 0x109c3f682230bea 0x4ec0ec821108ea) (w 0x26c31983f70506 0x35420c9c4a5099a 0x13046cc8ab70aba 0x84625283ef0992)) (q (w 0x248c08880710de5 0x13240d282370c5a 0x26043ed84e3127e 0x23c1088a9f06c6) (w 0x37466a81f103f2 0x18ec3a38717094a 0x133404d845b0326 0x64e141813b03b2)))))))) (q (q (q (q (q (q (w 0x7ac1068aa30631 0x1bc436986a50fea 0x117c3f6857f0dce 0xccc1ca84270466) (w 0x120c1db8b950916 0x101c50f84d119f2 0x18742fe825b0162 0x133404d85970c76)) (q (w 0x139c14183f70326 0xb44623419383b2 0x109c60f850e83b3 0x25e43f6818b0b92) (w 0x1e1c6d087ce83d7 0x185c17889da8507 0x36444ba85fd05bf 0xfbc65880b104f2))) (q (q (w 0x135420484d30906 0x2b0c4c983008633 0xe164ad852d0fca 0x1d3c38d8c310601) (w 0x7ac18c83850efa 0x165c0c983f10812 0x120c26a83ef186e 0x294c26a431989a6)) (q (w 0xb7a18cc3190c66 0x12942fe82790162 0xb7e13c8d911962 0x4ec1a383ef12e9) (w 0xd1c31982de868f 0xfc40f542df8632 0xe141b58a9f07fa 0x2c41a384a510e2)))) (q (q (q (w 0xb7c18c85970326 0xb7c319834685bf 0x30c466a42df8632 0x17d441d431981ba) (w 0x196a1c2c0b11416 0xc4417a8627045e 0xe5652a8a8111a2 0xfbc2d48c9b153d)) (q (w 0x644374857a8773 0x3bc11787ed18ca 0x201c65186270ff2 0x165c0c981af0622) (w 0x10a441c42df85be 0x1fb423387fd009a 0x1b1c61d43f792f2 0x1fb423384270d16))) (q (q (w 0x1e2439f8d2e883f 0xbc419a83090282 0x107c4ba85fd0c2e 0xb7c0c981af0162) (w 0x120c26a840907de 0x344376448b89a6 0x2d2404580e109f3 0x1e4438d82d3124e)) (q (w 0xfbc204848b0c66 0x122e16f819309aa 0x1c9a2bdc0791a45 0x15ec0a6814b172e) (w 0x18cc55f84a50f3e 0xb7c0c9848b068e 0xa0c0e3845c868f 0x30f420f84270bea))))) (q (q (q (q (w 0x2426a84d3186e 0x1ada004c597035e 0x1714213868d15ba 0x1eea0e3c7ed08ce) (w 0x1f840ae85cb1486 0x1174473804f10c6 0x119e21385f508be 0x1f843128a2f1201)) (q (w 0xe0407880ab1ab6 0xe7422f845d009e 0x1a7c33384d10dce 0x3c623386a11416) (w 0xd342148047107d 0x315c6328463071a 0xa0c07883f106ca 0x242cb81af038e))) (q (q (w 0x5742e188e68013 0xdac1418a4909de 0x13441db83b30712 0x165c004839107fa) (w 0x1c1c4258c1a8013 0x36845a140f18ed2 0x71c4388b4901e2 0x21d426a8c370812)) (q (w 0x36843894283835e 0x6bc43a8b4901e2 0xa0c09d887107ee 0x6bc05883470012) (w 0x1c5a004c2df0326 0x10243a380f18632 0xfbc004819315f6 0xa0e269848309aa)))) (q (q (q (w 0x1e3438b82d31975 0xc6657d840905bf 0x23c13183df1245 0x1c5c03a8cd5185e) (w 0x1d1c09d84a501ba 0x1fcc5344347899a 0x17f431d872a869b 0x13343d182f1172a)) (q (w 0x1e821c0c4d10906 0x30bc31d877d197e 0x23c403a8cd50492 0x8c21d9c7230e0a) (w 0xe041d9823185aa 0x2c454f836d069a 0x13442418cb1099a 0x64c0048347080e))) (q (q (w 0xe0606e82830276 0x92417882bf0f21 0x1c9c38387891aea 0xafe0c981af05a6) (w 0x1c4c0f482a10041 0x4ec6128b490e0e 0xecc15f88748767 0x64c0d78a9f06d6)) (q (w 0x4ec20384d10906 0x64c1c0834701ba 0x88a004c2830012 0x30f41c2847503d6) (w 0x2bec61b80b11742 0x135420483f10012 0x2cf407884d30906 0x2bec1f784090906)))))) (q (q (q (q (q (w 0x240c984d509a6 0x32c4272839481e3 0x1f7a0f5c2791b22 0xd8c1b585a914e2) (w 0xfbc2098a9f0da2 0x33540f881f9185e 0x2e8438d80dd00ea 0x12942cb8b3d0a5e)) (q (w 0x277c3fc8cfe8447 0x4ec111831103d6 0x6bc058852f1792 0xa0e07880090326) (w 0x92454f836b0fb5 0x1c5c25280dd0422 0x186a108cb3d0fd2 0x17f42a082bf8c76))) (q (q (w 0xbc41988b950b4a 0xd3426887a30906 0x7ac6c88211080e 0x6bc26680b104f2) (w 0x64c00482831962 0x8c20f5c0f10276 0x1df2108c779094a 0x23c4124852b1266)) (q (w 0x2a7c11887230e0a 0x84420384d10906 0xa0c09d81eb10e2 0x240c980b101e2) (w 0x1da429c877481e3 0x1f7a0f5c1af10ea 0x16ea108c7911a4e 0x239c2b382f511b6)))) (q (q (q (w 0x282c23c82111852 0x107c24181eb1742 0x134c61b83ef07e2 0x6bc058845b09aa) (w 0x2cf45e485510a5e 0xff454f41eb8b2e 0x30ba0e3c36b038e 0x335439881990772)) (q (w 0x1294383878900ea 0x2d24389421181ba 0x84416985390463 0x116c25280dd038e) (w 0x2cf42a8852f035e 0x7ac09d82230b2e 0x71e07880090326 0x22aa0f5c31909a9))) (q (q (w 0x33542908263048a 0x14ac1ec8dbf00ea 0x37439387890e0e 0xb4c5ee82308423) (w 0x2a7c1b1836b0422 0x101c268848301ba 0x71c0f5813b05be 0x64c266845b01e2)) (q (w 0x12945d040098012 0x1de44288bbe81e3 0x3b45fb41938f1a 0xc3c1858d0e838f) (w 0x2b520f5c8110576 0x29cc4b7869f045e 0x88e16a800e8423 0x25ec24182f111c5))))) (q (q (q (w 0x926214859c8463 0xa0e1b5814514d2 0x1a432982490c85 0x5141c4838d0052) (w 0xc94497402986d6 0xb7e2138a0a8493 0x17f42a882311741 0xf041de85008463)) (q (w 0x25da1a3c41d0633 0x35b21a6c0dd094a 0x1d6c3c2836b193e 0xe0600487c50136) (w 0xe021c2c639110d 0x165c0e9438183fa 0x1ff4214883e872b 0x96466b43b38fda))) (q (w 0x1afc354840f06aa 0xe341d6869f0d6e 0xac41788c0086ab 0x8040418c50875b) (w 0x29c052808f0122 0x1cdc02f80670e1e 0x773 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1764713253186938012756388855562244),(4,139102515896407),(5,138554573168781),(6,25994192765705135744663556),(7,139102516609205),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(17,4462657532085593931245244517597190),(20,3800421136335905292304),(25,846777897163235461),(44,117661570228367),(48,279803466308278482564907417604),(60,1148518521837527202),(61,5435953191798937713921564562554884),(73,9076838540038198648975),(75,10000318548),(76,508950742452011053),(77,9445872499604613038167),(88,712789),(95,117661972979867),(117,8117526774614708363397),(120,1148557009375502549),(134,508967237811044429),(141,959369536913703059),(159,633901772974222062693200330813),(160,1148557009375518910),(161,99515802632276),(162,56630687752199),(163,9445872495206566863053),(176,10773132750418941878276),(177,10773348923201055662084),(178,722989929860829607499663720452),(187,810742502202318980),(188,1026915284316102788),(189,76776124638478873618284631),(199,10846928735012546469894),(200,10847144907794660253702),(201,72543998546833424771366964),(212,819750800968704134),(213,69521647352044072953806944),(214,1035923583082487942),(218,55531511914532),(219,13221568582),(224,8523726903),(226,1157565308946219104),(227,1787976884513071108),(228,53330475032593),(229,77380661434345517834739753),(230,279256165937225769),(232,34156176249234388490338350),(233,38387527307363280031752233),(234,3726656680788855595061),(235,9076770979996205637767),(236,135252212621460),(237,633901773527669425848832401617),(244,127005875314835),(245,252556392699817353217094893574),(246,8781695141208258961583),(247,216057927548972),(249,118757189099653),(250,454910295165706260),(253,126457663250575),(254,139104395993301),(255,14647097629632178044934),(256,102266259734690),(264,311994743623349231121865490508),(265,71335183677961894102442152),(272,1067456477390913684),(273,139102516584617),(278,30239925592079),(280,633902378470253129724186075168),(284,860289795288826018),(287,56628540219439),(291,125906363785349),(292,140203236188329),(302,72543998542330374631268369),(304,319784162389303300),(312,55531042127892),(313,201764276387884),(314,314470925896305741504148987910),(321,3800421138534928392196),(329,9372085538152712339582),(336,12349415557),(345,391858250309730311),(351,76776124679023917602144444),(353,104465954168998),(354,10773132750418941878293),(357,1107989974287311029),(359,110621361574200783258705973),(367,3431486257062616875084),(368,441397847418920998),(369,98967322140813),(371,1135011022027194523),(373,1108009767241474203),(374,609123930056802017665133969449),(375,5071174397523272421231499501068471),(379,274751466596843564),(382,2854839791048728841936334587529622139683266608),(383,103915996954786),(384,77380587593326032837787810),(387,32988100558865),(396,1044961022799651021),(398,1148522920622260386),(401,6457121613859492298888),(404,1144019320726470803),(413,887298196832829572),(414,896305396087570564),(415,950348591616016516),(416,124804368744580),(419,72544109497576526230200526),(422,1139527815391445154),(423,3320796782121629925382),(424,74357498236005668575559814),(426,152463117677861919627955070138725611937800),(431,116561924366468),(432,110621398517234025747824703),(441,98417364082708),(446,117661570228358),(447,126457663250566),(448,76473450457213847802806359),(449,9445881515597947543714),(450,1139543211977121973),(457,88255274419400942389723140),(458,72842466568702422797426729),(459,224306412503116),(461,923326993851793540),(462,13503588680687564775502),(463,75319768064038),(464,932334193106534532),(465,118209782120595),(466,986377388634980484),(467,1148557008502956213),(468,119860593524899),(470,6973693475224707047465),(471,76775645023141754001875113),(473,463918593998897156),(476,554663031731702661402159554569),(477,50583239294981),(482,8265100715108749541430),(485,139103321890985),(491,69826572378191),(493,8117540287056616022024),(496,633901773564567417045921374304),(502,74357461319989074437668999),(508,53331615809553),(513,436895898266763281),(518,1139548152262303761),(528,628947897750361596845895303334),(533,9445872513896585896016),(540,9372085527155850346583),(552,9335065929974743187652),(560,628950013038472994024095219799),(562,9335137996365679403184),(565,1013430876867567764),(576,26391030841351),(584,5192923331761019356561456697557076),(592,633901773933556344464017268898),(620,1031448570488528965),(624,8560329690577946796094),(626,69825901289527),(630,34155881006742070077235208),(632,74357202849376717784219711),(634,76473782494107423305220258),(636,9371905338087692075134),(638,70427898945374174525563028),(647,60480052543575),(648,508963389318815791),(649,463924642387099655),(652,76472970819349933284827304),(658,125906229469331),(665,628946386002710180864017440904),(669,9445768893167844507744),(670,441403896880578610),(671,191321466445903),(688,77380587498742194661343394),(689,1080994217999302828),(690,1135039063399170220),(700,981897982156013608),(710,9408915964910768808070),(712,9076838540037728886919),(713,633902378470275652120437309614),(714,1144046262788145326),(716,67706081564503874487107636),(723,3099269199706716258310),(729,6644490310),(745,124807321936041),(765,1108002618603905186),(769,1148517422460141730),(770,9076816018191838306482),(788,572017632728367166),(799,213856219611140),(800,4990044759108813277451255473561640),(801,216055242866692),(802,218254266122244),(803,414377898519330836),(804,213858904293420),(805,222652312633348),(806,3318039),(807,224851335888900),(808,945855437886095507),(810,1148550411634647206),(811,3219725),(814,3318037),(815,14026547232),(816,3186967),(818,3252503),(820,1153060608666992819),(821,3350807),(824,3318043),(825,3350811),(829,3318049),(830,3350817),(832,3219749),(833,3252517),(835,3350821),(836,495452589698506793),(840,3350823),(841,594280436612474541299710418996),(842,213861052039244),(843,217707194990636),(844,222105241501740),(845,224854020571180),(846,16913277054),(847,216060075294796),(849,2751758353),(854,3252551),(855,3318087),(857,222657145061452),(858,218259904036963),(859,217709342736460),(860,224307217989731),(861,216060880781411),(862,12349145109),(864,9482765963555997745204),(865,1837537925454839866),(869,3318109),(871,972895731307823287),(874,490925348289396781),(875,756685010740740136),(876,1026900988382969956),(878,954843394345042004),(884,3006759),(885,138548264091780),(886,1143994578694602878),(889,1080944183911415920),(890,963850593599782998),(891,819735405523927094),(892,1035908187637710950),(893,1008886589873487968),(894,810728206269186100),(895,1085497268072390852),(896,1040435979876753580),(900,76472970819349934694113449),(906,16845365358),(910,1148557009375502517),(912,1026939476591943827),(914,9335137992516516151380),(916,54429382639636),(918,66498890031610684440100996),(922,55531042119757),(924,454893802491289620),(926,9445818460806795092077),(928,824253301151547554),(929,9335115471767989117038),(930,1139543212245655733),(932,1837521980522930254),(934,118757189099655),(938,486444289657053225),(944,47832917008403),(949,454900949786730532),(955,140200014946470),(959,454900949786730537),(965,1135039054875328553),(969,18135842856281024290144260),(970,18135842856281025699545094),(971,1026937825311236264),(972,8560329705973257527462),(973,574474000446768720772995268740),(974,77380144857964065217847501),(976,77380587633869427754893521),(977,32989040254996),(982,69827176546359),(989,243207025671061508),(995,722988116472113698553806782468),(1000,572019282331172911),(1009,30829748465705265861550086),(1010,1153061709319823535),(1014,6912925778),(1015,3542180232853445001236),(1016,29140078297108),(1019,95118830026900),(1020,8523505726),(1021,108313439240333),(1022,6912925718),(1023,314454301432251563378183651334),(1024,8560329682331609587799),(1025,572024230469492798),(1026,69823804956923240656502951),(1027,8523276310),(1028,15101165767),(1029,508963389520404559),(1030,1130524467246309524),(1031,77380587570808037050065044),(1032,34088551882774),(1033,101165003055239),(1034,16980041909),(1035,1067452075250319412),(1036,1067469667436363860),(1037,1153060609405583580),(1038,60480052568134),(1039,990910679573217461),(1040,970583076095590595141503926313),(1041,8892168410377017901201),(1042,201766424133708),(1043,1148557009375428796),(1044,140200082071718),(1045,1008875592206434356),(1046,140200082071730),(1047,9335137996365948010692),(1048,30240126828564),(1051,1153061709319864508),(1053,8523825207),(1054,1148557008301686972),(1056,387322213545590788),(1057,12349513864),(1058,30240126607365),(1059,1139548159443697773),(1060,463926291520200745),(1062,9445872508951536042172),(1063,1143996227424780340),(1064,1080945831702069300),(1065,572019281995628561),(1066,16845365310),(1067,3320765255823988736044),(1068,5132024103121443089840328007811204),(1069,139100570427539),(1070,959370087072440467),(1071,990910679707459732),(1072,1148522370933645490),(1073,55528894382125),(1074,104465886945415),(1075,62129655373895),(1076,69826572550191),(1077,508962289739964421),(1078,1153060609606779061),(1079,963872030854643752),(1080,9999908916),(1081,1139529467276443796),(1082,101708449873960),(1083,25691813727839492241530886),(1084,105015844151461),(1085,1153060609002676412),(1086,115460667506835),(1087,115461003051155),(1088,14295687315),(1089,7231934386406568001588),(1090,855785096552505513),(1091,140754468642997),(1092,56631627382820),(1093,76473118411300978417803400),(1094,1153060607593250925),(1095,8523571262),(1096,77380587593335931865440464),(1097,981897982156251301),(1098,33854018585804027250196524),(1099,46733808001044),(1100,1153060607929024720),(1101,69826572509246),(1102,828762945273864295),(1103,572019281996062790),(1105,968375087236792486),(1106,118209849516195),(1107,18777414496321719564900671210131718153),(1108,69822679760934),(1109,628941247698933843128195621000),(1110,9371954913422083604622),(1111,33854018585810625662386222),(1112,8523276326),(1113,3136320334185749331972),(1114,463926290647785513),(1115,76171182117838041390874820),(1116,1139514621721690274),(1117,32989040255012),(1118,53332488618001),(1119,9335097462319832735908),(1120,34088551882790),(1121,139100905914530),(1122,486444291267928132),(1123,76473782543651419266187412),(1124,9224412492627606724791),(1125,454892702644117542),(1126,981897982156111924),(1127,74357498236005667501957255),(1128,69822679785510),(1129,9335160511064878760114),(1130,138001058816127),(1131,454917442998018089),(1132,9335079445719279796372),(1134,62125158744072),(1135,7584096273),(1136,55531511914578),(1138,1026919676791791668),(1139,4686022495456262209580),(1140,1026920776303419446),(1141,454896551404675113),(1142,9408668240540568223906),(1143,81919790981188),(1145,1040433780048076967),(1147,633902378470018916152197423266),(1148,6510313489),(1149,553977392339886100),(1150,62128917102660),(1151,9408979020804250837154),(1153,55531042111558),(1154,508962286787174438),(1155,382843355278901268),(1156,828761849185280148),(1157,792718756300292232),(1158,120958896709765),(1159,77380587552798587014054061),(1160,8523333683),(1161,436895898602676292),(1162,8560320698775009263749),(1163,47833453846550),(1164,120960574783635),(1165,936845491127328910),(1166,8892267487367984693388),(1167,1031445275444158597),(1168,9224480046622218576019),(1169,72543814246061062355009672),(1170,114358941237381),(1172,120960977436820),(1173,12751888526),(1174,1044961022799618212),(1176,3099291723202411151364),(1178,9445818464106941358256),(1179,60480052420678),(1180,495452589698629654),(1181,1085481871150817416),(1182,69827176570983),(1183,631419243840446821342454792354),(1184,27203708975700767997501446),(1185,314470925343002507831520174121),(1186,88255311515560969450618884),(1187,9076694401758298259591),(1188,1144046262788087982),(1189,990895283725705364),(1190,38387490413869084560539692),(1191,6789226034487611670591),(1192,9076870068535266418854),(1193,8855473082259450224692),(1194,22542538678277),(1195,7010591510953762545734),(1196,572024780225306694),(1198,9335097462319832473769),(1199,9076870067985173766183),(1200,9076838540034976899143),(1201,14497022085),(1202,139100570427556),(1203,62126970511368),(1204,62126970707985),(1205,72846562106215442330476631),(1206,77380586962747861326274601),(1207,56631627538470),(1208,56630687752233),(1209,8855504633851362640020),(1211,9335043388884110295188),(1213,9445872513900143747260),(1214,3394583758416468148230),(1215,8855473099851636269140),(1217,56630687973398),(1218,9076843046387410083975),(1219,118211795779765),(1220,626467786025566783426163703971),(1222,1022418282630906004),(1223,8781690634858913120422),(1224,69520245219352135603650694),(1225,1085495069048594558),(1226,8892371100950437871782),(1228,62129655119889),(1229,1040432681274720391),(1230,1044935730206638215),(1231,76471347307691621823561876),(1232,1107986675685302447),(1233,1040435979876753589),(1234,463918594536169513),(1235,26391030702085),(1236,572019282331623472),(1237,9076626847212990619699),(1238,990895283188695173),(1239,56631627399206),(1240,1139540462862303355),(1241,9445872508950931685538),(1242,1135039057156775977),(1243,792725353370058887),(1244,1013428677709955220),(1245,9335065929974743187604),(1246,9076870068535266418886),(1247,1148550411634647238),(1248,1130533264211607716),(1249,119861197504647),(1250,138553766617157),(1251,851279296895164548),(1252,1144039658134085701),(1253,62128917037073),(1254,981897982156128310),(1255,454892702778163205),(1256,633901773564562913446293651552),(1257,118759403888788),(1258,463901001544704022),(1259,454896551270432809),(1260,1153060608667197628),(1262,860283745827127432),(1263,8560329651539981877303),(1264,62128917086216),(1265,56826302738913760392159300),(1266,382843355748802580),(1267,31131979875570177766735876),(1268,1008923424519667808),(1269,1130538760897487046),(1270,495452590638030889),(1271,9335178533710396661980),(1273,62126433837088),(1274,140754468692149),(1275,968371786755506323),(1276,14429888659),(1277,121510263562405),(1278,4021840617514677665836),(1280,53332421550148),(1281,53332421550112),(1282,572024230469156911),(1283,1080994217999442092),(1285,418884249006489676),(1286,71637267414776882990039188),(1287,1139548160517644476),(1288,463924642386993193),(1289,1139529467276443829),(1290,9445881522749269713084),(1291,69822679752751),(1292,314470925711941903351168745516),(1293,391843407506776071),(1295,62129789739056),(1296,66498890031559000547827734),(1298,8412706206641659805877),(1299,9335079439122210029716),(1300,77380587633858430155210914),(1301,8523227183),(1302,972895731106496695),(1303,4132561614353581309996),(1305,9408924944619749523601),(1306,463909248687333417),(1307,247725470584791078),(1308,9335115471767049961634),(1309,138550881722422),(1310,56631425687559),(1311,59380540940324),(1312,30528771529027799841030148),(1314,16913195134),(1315,59380540940356),(1316,55531578957860),(1317,968378385771675814),(1318,61028264697864),(1319,77380587498732848476881044),(1320,4132561606655657517102),(1322,1040443),(1323,454917444944371744),(1324,56631627014151),(1326,108862792409223),(1327,118209714831414),(1328,53331616120840),(1329,108312969494662),(1330,53330877489160),(1331,127005875388591),(1332,378313914779222020),(1333,1026940575633997924),(1334,6510207008),(1337,60480052568151),(1338,8855396504023824629872),(1339,69826370846779),(1340,1148557009375109293),(1342,1085481321462112396),(1343,1107989974220161063),(1344,3099323250600973582342),(1345,179776191578188),(1346,30830929201458765682499590),(1347,222105241526313),(1348,69822142816288),(1349,8892375605650314944687),(1350,29140078370836),(1351,121510397911126),(1352,981902380337037398),(1353,8412706206640183353512),(1354,4685878361574743588908),(1355,1139540462862303419),(1356,463926292258414633),(1357,12818833491),(1358,8412688192243149996164),(1359,8117526740522532208710),(1360,8560329707623531487365),(1362,360325356336767013),(1364,74357830281905344559308966),(1365,118211728097364),(1366,16040058942),(1367,14831853600),(1368,1080987069898653895),(1369,116562259910788),(1370,8892267488467496321164),(1372,463901001410486308),(1373,1139523418284261516),(1374,990904630581035153),(1375,9445881522748665798861),(1376,1085481871150817420),(1378,792713258406576263),(1379,569517405508739995734220275814),(1380,130307430326404),(1381,56628540227631),(1382,463901001544548359),(1383,56631426162767),(1384,463924644199129120),(1385,13356277840),(1387,34088820334630),(1388,9335137994716478775460),(1389,463901001746030614),(1393,7584186385),(1394,9335065929974743072916),(1395,9445872513900143747292),(1396,756689958543065128),(1397,9445872502353861918882),(1398,55531042029576),(1399,74357424381469331744735380),(1400,8892375604549394137252),(1401,74356907728502485467431047),(1402,130298906689604),(1404,116561924366501),(1405,7584096288),(1406,972878686729674885),(1408,15436669062),(1409,9076834030941080535174),(1410,118759605018759),(1411,62129319985231),(1412,1049447026616762533),(1413,9371707178055021658238),(1414,936845491127328904),(1415,76473450461726243993059496),(1416,8892375604550803300525),(1417,7584096348),(1418,92368977051688),(1419,1085497268072390820),(1420,12349218949),(1421,1108004270019092678),(1422,91816133959767),(1423,62128916897829),(1424,69826572345423),(1425,4132561614353581309989),(1426,55531914567716),(1427,1035925232349929606),(1428,55531511914516),(1429,1008923978503749653),(1430,5192923332063693573856379245240482),(1431,138001461469350),(1432,549493036112338997),(1433,1013430876733325493),(1434,1031427680908943508),(1435,9194487876),(1436,1040450275608510662),(1437,70126147096801536703266948),(1438,1139536611148849264),(1439,62129185644621),(1440,1837538472056381502),(1442,1148557009375387823),(1443,1108004270019068111),(1444,101166412365969),(1445,972894631594926228),(1447,891803995416363143),(1448,8302007727800557535380),(1449,9335137996365948010660),(1450,70126147164364328817426564),(1451,81917643235378),(1452,14497259656),(1453,139102718173394),(1454,16980304085),(1455,2287666511357753499685),(1456,138549807693961),(1458,990910679572709523),(1459,77380144857966262831538351),(1460,47832447107091),(1461,1040457421158686884),(1462,1013428677710069908),(1463,69823015346224),(1464,9335092936727086907554),(1465,70126147164364328347664516),(1466,69822679760918),(1467,69822679785494),(1468,7584202769),(1469,62129789599785),(1470,1085480221950484616),(1471,3210111801432140201988),(1472,234198726703366148),(1473,1139529467276443844),(1474,7382818903),(1475,128108541542441),(1476,224854221955118),(1477,120960709206197),(1478,1107986125593821247),(1479,1107986675685179539),(1480,90719708946482),(1481,130299711848496),(1482,76473782453516195873660961),(1483,140200014921894),(1484,140201894011046),(1485,1139548160517644349),(1486,53330340872209),(1487,9335137994716412084412),(1488,1148557009375502556),(1489,13503584177088541343783),(1490,8560320698774942154884),(1491,1148557009039925461),(1492,1040432681274720425),(1493,959367887847833764),(1494,31131795439656287464644612),(1495,1139548160517439581),(1496,828762948898160788),(1497,1297089473267761168),(1498,69826572509271),(1499,67623992123440),(1501,222105577119788),(1502,9408979013656687059092),(1504,69826572173359),(1505,981901280825409620),(1506,828761848916770978),(1507,14315123789751604518916),(1508,1139543212245295273),(1509,255032272667680624427061526532),(1510,9261310487120478986302),(1511,118759605313683),(1513,8523309111),(1514,8560320698774942154901),(1515,38386715538020300621275180),(1516,887308094182588581),(1519,1085494516071653521),(1520,1842018980395655174),(1521,117110136324243),(1522,572019281995890729),(1523,1008923978503749780),(1524,138553096519884),(1525,9445872501254350430382),(1526,30829305680793252013326340),(1527,9335083949869669654692),(1529,9408884439712303276198),(1530,3210111800882384388100),(1532,131951059804241),(1533,1139532215988297893),(1534,1130524467044843668),(1535,13429734144349726933060),(1536,3800421125340722012201),(1537,8892344050210917433480),(1538,1783460090746355756),(1539,950360688592978068),(1540,1139548160517742780),(1541,14831853648),(1542,55531914207237),(1543,62127776063527),(1544,9408979020801432281250),(1545,9335097462319832539309),(1546,34156213138218936416452684),(1547,10256777048639016419346),(1548,117110136275091),(1550,279804977871408416812245041188),(1551,38085295888482371839295534),(1552,131406002446470),(1553,279805279438555332391464910852),(1555,851277648030400656),(1556,8523726939),(1557,631419546256495266526410383522),(1558,131957302001805),(1559,936844941103079560),(1560,114360954724497),(1561,1153045214430691535),(1563,6510190624),(1564,69825901289534),(1567,62129655373872),(1568,69823149498407),(1570,8781695141205239062694),(1571,1107986675685302420),(1572,8412679160296561352741),(1573,138548129570897),(1574,30225322444884697820577798),(1575,17531416839961858464342022),(1576,1008926177124515936),(1577,348491518001445591599230841541262461149282),(1578,1035947774888738918),(1580,463926292795285545),(1581,454892702778335252),(1582,1153060608667254963),(1583,130306893258900),(1585,135252212621487),(1586,5839142991),(1587,382836208453361669),(1589,8560329705974398263431),(1590,234199826416320516),(1591,13503521126143398363185),(1592,5132071149981424160061994871103650),(1593,1153060608667295932),(1594,6510215185),(1595,1085493419445690537),(1596,34156250045217882449068076),(1597,1071983720276615337),(1598,101167217795220),(1599,9335065932723052249140),(1600,794641),(1602,454892702644117512),(1603,9076870068535266394247),(1604,105011884122199),(1605,8449433037410657386641),(1606,463904850171043881),(1607,463901001410486280),(1608,572019281996062807),(1609,140200551743650),(1610,56631426146372),(1611,247606748421128088847904817158),(1615,572013782222954537),(1616,116561924366485),(1617,69823149563942),(1620,222105442885678),(1621,626473226597592430476897976465),(1622,8412476486222124974180),(1623,3136216737647807332357),(1624,5838921747),(1625,1040457421158785193),(1626,123155302629472),(1627,30225285519868054475153412),(1628,104465886945446),(1630,252558206272996199300352745478),(1631,16845365303),(1632,5132006768031404493342332089843844),(1633,572019281995948094),(1634,6107619398),(1635,463926292661051433),(1636,95669055668379),(1637,6912958551),(1638,67627347927078),(1639,200664764760108),(1640,69826572509222),(1641,454910295165779973),(1642,9335043388883439091857),(1644,14315123785353289572356),(1645,123709353820308),(1646,105015642783906),(1647,123709353820341),(1649,1153060609606910013),(1650,69825901027369),(1651,55528357437448),(1652,454917444138770437),(1653,8523726907),(1654,74357498236005668105797767),(1655,9445818456959310561485),(1656,549493036112338963),(1657,815244450481340432),(1658,143617668984422448746939432964),(1659,62129655521321),(1660,62129655382057),(1661,62126568210473),(1662,140202766598240),(1664,62126568210477),(1665,139103322202325),(1666,4169396557355917385806),(1667,508967237274173517),(1668,432396697558696005),(1669,436895898468458528),(1670,120960977109132),(1671,30829748429675369062522886),(1672,1153045214430666959),(1673,9335183032362221281449),(1674,222109872152620),(1675,572019281995808830),(1676,837766848812695697),(1677,2400521),(1678,14026326084),(1679,120956212314173),(1680,314467903139097911852093882412),(1684,53330877685777),(1685,9445881522749001294014),(1686,8892407130847169839230),(1689,124809201172684),(1690,139104060399804),(1691,77380661434351571055337634),(1692,77380661434357069687218338),(1694,2250741493062791380996),(1695,4169419054460850004009),(1697,1153060609606852813),(1701,4021840617514879008812),(1703,27203708975707367282163756),(1704,8707854109071898083473),(1708,117109934948499),(1710,633901773527655912301171220592),(1711,10847144912193109417993),(1714,139102718173331),(1715,8117540287062857785477),(1716,127005942538412),(1717,8523233532201361793186),(1718,1157564208629399648),(1720,936828446482432135),(1722,76473413554718501531451537),(1724,9335065932723455115348),(1725,113811265822856),(1726,9335083949870810767524),(1727,62127776047141),(1728,14905424104259827433478),(1729,3025504733163744821267),(1730,314470924088407722641644896260),(1731,891805646093164679),(1732,1107989974488637606),(1733,32989308690452),(1734,68010121088617062100770900),(1735,30240126902292),(1740,1031444175731146949),(1746,66498742345049960996716628),(1749,77380661434351573404393568),(1750,9335047913926496256052),(1752,119685870012375052243550249),(1753,38387564196340129430167605),(1757,279253417023889449),(1758,571987392802971689),(1759,631425893116989687187901677713),(1760,633901773896590793775361433641),(1761,38385608620770492724445190),(1763,118758598410375),(1764,118760477458565),(1765,1031448024357445829)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x84a1aac3550715 0xe2c1f783b90b62 0x37422b83430712 0x17642ed86010bfe) (w 0x1f0c2a883ad0c32 0x35b41b5875b072a 0x1294004809b0ee2 0x2c2468e85ba8427)) (q (w 0x115c11b82410686 0x337430788b90586 0x242415485510baa 0x38c5d587970bf6) (w 0x26c142873705a2 0x1f14109836b0012 0xd52109c3810012 0x1fb42e48427159e))) (q (q (w 0x84e0fe82128483 0x30345d68b9b13ad 0x241426f85410a8a 0x1d6c3e287c30356) (w 0x19400241ab8ee2 0x2da40dc830f0616 0xd560c38c8d191e 0x4ac264847f18a1)) (q (w 0x18642ae80dd0703 0xd542fe8c0105e2 0x243e287c904b6 0x1d6c3b881ab094a) (w 0x1f2404d863b0bfa 0x20aa0d5c2130012 0x6ac148800912e2 0x26c3ad863b0c3a)))) (q (q (q (w 0x6ae10980090f8a 0x11c40edc1db09b5 0xd560d582130932 0x15746888d030af1) (w 0x1d9a1cac499174e 0xe563b18395176a 0xeb623884991ab9 0xa4a1dcc5fd1b81)) (q (w 0x30cc26d8dc1028e 0x352a0a3c4710932 0x26a45bd8c290406 0x51c2b483d705fa) (w 0x11c41d6825b0772 0x51e1ca84e70932 0xdac05882410ef1 0x6ac0a383548483))) (q (q (w 0x1d9a0a3c8870426 0xa4e3b1875d113e 0x1de43e981d30fd1 0xbf60618c5a83a7) (w 0xd0c2a28ae5175a 0x5644248c0d147e 0x1df4238890509be 0xa4c0e98bb50fae)) (q (w 0x84c0a3863506d6 0x1e5c3c641d38356 0xdac14987d318b2 0x316428c879086ab) (w 0xdac14981d30fae 0x84c0d581470c6a 0x324428c8786872b 0xa4c1aa839519ca))))) (q (q (q (q (w 0x51c31a821306d6 0x1a7a0e9c1d30356 0x1a2c4d485a30762 0xc44627818f04ae) (w 0x134401830d0626 0x24e428a8c290b86 0x1d9c1eb85690a1e 0x1142149c36b0ec6)) (q (w 0x15041a185010bbe 0x25021aaccf90712 0x17242138429147a 0xffc3f687fd07b6) (w 0x11c45c2856b06aa 0xe563f4836b0932 0x40422880e11675 0xe341c4805f0686))) (q (q (w 0x18c1d943ad88e2 0x241d6824100ca 0x40a120c36b09ce 0x11c412080e305a2) (w 0xa4c1ca8ce50f1a 0x83c5d942418c6a 0xec41cb89fd0cfa 0x26a45bc8c2916f6)) (q (w 0x90412d83d70ad2 0x18d40048293072a 0x14d40a381d309ce 0x1dd20a3c1ab0426) (w 0x1f7c31a81cb0a76 0x30c6ba41cb8932 0x235c3bf872905e2 0x229a0e9c7cf02b2)))) (q (q (q (w 0x2b9406187391b0a 0x18c38981d30686 0x5640df806700ca 0x1f3c0e5825b1196) (w 0x74e23880090fb6 0x2dbc1788a0d0c31 0x1e2457285db0bc6 0x1dd428c80e31666)) (q (w 0x96c24c847103a6 0x1d7c3ed87cf0396 0x2410981ab028e 0x74e4a18db28397) (w 0x28846e189a70f75 0x176c06e84528483 0x74c12082f10c32 0x33e41aa854106da))) (q (q (w 0x126412d84710162 0x5da0e9c4bb0fbe 0xf3404185090072 0x12bc62a8d990aba) (w 0xfbc20587130972 0x126429a877503a6 0x84c3af87db0396 0x372a041c1ab028e)) (q (w 0x38c5998ae5085e 0x6ac24c84710106 0x1e8426d40838396 0x51e24c85fd0c6a) (w 0xb220d5cc910f19 0x15645148c5d0ba2 0x5f465c87410642 0x24169873712de)))))) (q (q (q (q (q (w 0x242728785094a 0x72e00487c313a2 0x74e00484e51ad9 0x25bc0be8c891971) (w 0x72c6b681d30f0a 0x185a0e5c0090f86 0x74e2fe861318a6 0x84e12f859b0051)) (q (w 0x1cdc06e84a503a5 0x137c53985670012 0x7020e9c0090f86 0xa4e3e682418ad2) (w 0x20c0e587c903a6 0x1cdc1c141d38012 0x1f321aac0090f0a 0x1f240e983551922))) (q (q (w 0x243e180830396 0x109c59f839683a7 0xad418589830d36 0xe0e17888c686ab) (w 0x25bc10983550666 0x1f24288880b14e6 0x9e443180dd09be 0x72c0d780090f86)) (q (w 0xd5615a87fc8427 0x17f410982230ee1 0x84e00481cb0c76 0x1f0c4b7817d1051) (w 0x84c3c282d30012 0x240e581d30c76 0x71c56641cb8106 0xc2c5dd86970c96)))) (q (q (q (w 0x84e1aa896e83a7 0x21cc54085db0705 0x2c4109876101ba 0xd560fe8471028a) (w 0xb5457281b70209 0x2c43be884f06d6 0xd541098c3908e2 0x11c404181fd028e)) (q (w 0x9043eb41b78396 0x6dc0fe81470fa6 0x72a0dbc1cb08e2 0x344585421383fa) (w 0x11c40818963020e 0x51c1aac79105a6 0x6dc0e5808308e2 0x2c7465c41478426))) (q (q (w 0x1e320d5c3090356 0x324437943959136 0x258c08380d100de 0xe5416984710206) (w 0x34465641ab8356 0xb4c0818963020e 0x51c23881ab0f0e 0x72c04181b70426)) (q (w 0x126459689ee828f 0xf840d5c597167a 0xac14141b79ada 0x72e13c87a30532) (w 0x25dc1f78c310e1d 0x15042af85a51332 0x72c178832b141e 0x37439b80b1094a))))) (q (q (q (q (w 0xd7437d42138012 0x5ac2af89210a0e 0x17f439b80790ba6 0x1e14141c8650bd6) (w 0x17f400483090426 0x361c5588c2e8427 0x22437d897700ea 0x2464097855d0abe)) (q (w 0xbc42528a0f0046 0x1d840a2817d192e 0x6bc13c88c101ba 0x8e004873709ce) (w 0x8c3c283250505 0x1f243e685fd0426 0x20c0a38009036e 0x340c6cc8ae48047))) (q (q (w 0x126431a84711a22 0x20f417881ca8113 0x1bb20dbc4990162 0x3746b2891f1b8e) (w 0x6de24c81b708e2 0x6c6cc83a91981 0x344468180d101c2 0x126431a84710112)) (q (w 0xd54044cba70aba 0x8c0418147036e 0x298c145811a8047 0x2b644ae85010402) (w 0x21942e9888513d2 0xc24188878505a6 0x154429780090e6e 0xc443c240e19872)))) (q (q (q (w 0x170c0be88031916 0x2de428785150e1e 0xdac07087c90ad2 0x51c04180090e6e) (w 0x18e40d540e18046 0x6ae5da878c8237 0x11c4081896314e9 0x6dc2b48956836f)) (q (w 0xdac0d582d310ca 0x8c2728c390612 0x20c0a380e10236 0x1a7c2a389a88047) (w 0x63c627868b04ae 0xf5c49c8515009a 0xc342b48c2906d6 0x33f414940e18626))) (q (q (w 0x1f244c68d7d0b32 0x2f240b780e305aa 0x51c01184e70ee2 0x301a0d5c0090106) (w 0x1df44dd816f05aa 0x274a0dbc471109e 0xc44661877910a2 0x64c0708cc28397)) (q (w 0x11c404481b70396 0x46c01181af0162 0x8e04181470356 0x26a2070c27b1899) (w 0x46e12b82f50daa 0x243e284bb0fbd 0x7f43e241478046 0x9d20c9c0230012))))))) (q (q (q (q (q (q (w 0x2ddc18882f5009a 0x1be20d5cdb311a2 0x41c4b180d100de 0x6ac3c482d30206) (w 0x1f142388083035e 0x64c3ed81470012 0x92c5b741ab8046 0x65c17881e50f12)) (q (w 0xe6c154806f15e6 0x267c2ea85e306b2 0xb54384872115ca 0x6ac3ba80e31666) (w 0x1cfc04181930a62 0x243e284710932 0x2eaa0a3c1470046 0x5bc59982d50bc6))) (q (q (w 0x20c0a381ab0eea 0x2401187c50932 0x231c2ed8a248047 0x3741c182988107) (w 0x243e1815904f2 0x147c02d837c828f 0xe9c3b841938a3a 0x35b43e685fd028e)) (q (w 0x51e004875b0136 0xbc462d80c3118d 0xc9416682ed04ee 0x17f43e1890502fa) (w 0x51c415878504b6 0x71401185e71ada 0x243ad809b0f9a 0x2421c8022828f)))) (q (q (q (w 0x38c51341ab8c3a 0x10e20a3c1470356 0x9243c241ab8c3a 0x57c6588060836f) (w 0xbc419c87a30532 0x71438788c704be 0x9e46d58dbf1ada 0x1f0c0a387370162)) (q (w 0x3743e685fd0ee2 0x1f340db80230012 0x6ac0118009028e 0x51c11180090046) (w 0x51e189833280c3 0x8c00484bb08c1 0x1820dbc0610357 0x231a0e5c1b7070a))) (q (q (w 0x126404142138bb6 0x72c0db80610606 0x169a030c1b701d2 0x2c465882791436) (w 0x5446be83808107 0x20c3d1883105e2 0x24011806109c6 0x2ac5344083894a)) (q (w 0x178c1ab8456836f 0x1cdc27a8a6719fa 0x71412d80830f0a 0x1843ad87710136) (w 0x8c004817b0bfa 0xab2041c4a501ba 0x72e30c81c589fe 0x17bc16889a11171))))) (q (q (q (q (w 0x88e39b8785078a 0x2f3448c81a50df5 0x140c507897702ea 0x14a42a883111826) (w 0x88c39b84e31ada 0x24181802300c2 0x283c2ae8cfc834b 0xc0c0d2863b0bfa)) (q (w 0x24030809b0106 0x20e04180e9094a 0x7e400487370699 0x2439b817b1856) (w 0x184271852b12ba 0x1bc37d409b8046 0x26c16a85251116 0x24041852b1542))) (q (q (w 0x141a004c02300c2 0x164445c408386ba 0x2dbc393409b8676 0x31f43a7825b05a2) (w 0xbc404d871f0e8e 0xd746cc89ef0396 0x176c2f18431085e 0x2ccc0448ae50baa)) (q (w 0x1264271847101c6 0x20e0ba80828137 0x184004809b0355 0x6ac004409b8046) (w 0x36640cf8cec82f7 0x1754218842f067e 0x2a8427189bb15ca 0xb540718c7d0a56)))) (q (q (q (w 0x17bc2f241a588e2 0x26c0d2817a8357 0x2601180610012 0x2782011cbdf19a9) (w 0x186203825b09da 0x26e3b383110ea5 0x175401b89850e59 0xa620bdc81f0bbe)) (q (w 0x1a2c0af81ef05e6 0x3bc431819117da 0x9e446087610572 0x72e09d8306834b) (w 0x160c4de41f985e2 0x92601381b88447 0x2b3a13ac17f19e9 0x16c0d442838b66))) (q (q (w 0x1792149c51f0a3a 0x1dba176c14d029e 0x1b72183c76d0162 0x291a1a6c0090162) (w 0x333431143558692 0x149c0a58d6a8703 0x2c45e1438389c6 0x177c29343859522)) (q (w 0xe9e2e889ea872b 0x15bc31343ad8c26 0x18642fe863a8763 0x16c32a43b38c36) (w 0x14b4638405b937e 0xf165bf8bf48773 0x1bb21e6c0e908d5 0xf5e2b385810c46)))))) (q (q (q (q (q (w 0x1e0c1ecc0b10f01 0xf86205825c87b7 0xfde34d86e50a9d 0x3112086c4010219) (w 0x7c40d18701048a 0x2674039879a8803 0x7a4169819d03c6 0x2c400487a683d3)) (q (w 0x52c0a78522881f 0x1dbc0048306883b 0x159c3138992883f 0xb3418483410a3e) (w 0x11460a6814b0bde 0x6e222fc2e103dd 0x11860aa8a3f0412 0x119e0a7814b131d))) (q (q (w 0x3032235c551162d 0x29dc05582750b86 0x2ddc418886307ae 0x1bdc13c831111a2) (w 0x4c00e815908a2 0x17b428f85670032 0x2bb2228c14b029e 0x22a43978b250366)) (q (w 0xbb42e385c3085a 0x741888bcd07ae 0xd8c28f80190026 0x53c0a585ed0a46) (w 0x1bdc16888a485db 0x1b5c228872305da 0x252423586d90e9e 0x17b428f852303ee)))) (q (q (q (w 0x52c0a7834d0dea 0x64009801d0292 0xbb616988a483ef 0x7dc17681c10ded) (w 0x17b428f85670e9e 0x4c3a5834d0dea 0x52c0a78019003a 0x18d423788988383)) (q (w 0x7de50f83ef0e6e 0x1d40f0824b0b46 0xd3437a814b0292 0x4c00e8b790042) (w 0x7dc5bd43d78032 0x1bd41eb86d704b6 0x6400e8013069a 0x159c0e085810e8e))) (q (q (w 0xd3437a85ed0a3e 0x4c0a7814b0e96 0xd420e0c01d0032 0x7de0a7814b0032) (w 0x1d2a0e0c1c10e7d 0xf5e3998351869a 0x114600e80190026 0x11d636e8b5d0e95)) (q (w 0x122e00c801d0026 0xc44276c4c70dd9 0x53418482cd0dee 0x114439f85ed0296) (w 0x143e00e80190026 0x4c00e801909d9 0x13641c4451988a2 0x1d1c12d84070b4a))))) (q (q (q (q (w 0x7429585290dae 0x53c0a480190026 0x2a241038a9489b3 0x23842678335066e) (w 0x14b437186d717fe 0xfc439a86f30d66 0x1b641a48389080e 0x4c00e888f09b2)) (q (w 0x12d439b44d98032 0x122c28c836309b2 0x704228873f08ce 0xb3437b44518a1e) (w 0x53400e83090622 0x189c0a580190026 0x1cfc28b85670e9e 0xf5c26384510382))) (q (q (w 0x70600c8013003a 0x64009801d06a1 0x4c23a86f486a3 0x1d2a1ebc019003a) (w 0x5240a682ad0606 0x36c39144518e46 0x130c1d4445188a2 0x18cc4bd4467897a)) (q (w 0x154428344758bfa 0x262429a814f0292 0xd7c3a5848b829e 0x1cec148843b0a16) (w 0x1b5c1eb81c1198e 0x6400986f505da 0x4c409444d9803a 0x96406180210146)))) (q (q (q (w 0x7419989e50496 0x4c618480190026 0x18641d380fb025d 0xf1c1e1813105e2) (w 0x122c2ae8343077a 0x13641cc837f0e96 0xbb436b8cc70e76 0x5342f882cd114a)) (q (w 0x1bd40e0850b0296 0x10ec00c8013003a 0x13b2098c29107ae 0x4c37a814b91a2) (w 0x1bdc0c38019003a 0x7400c80130262 0x6400986d70382 0x15744b9414d803a))) (q (q (w 0xbb625388270c32 0x9e406280c70019 0x2d044478d20801b 0x21ec319874f0622) (w 0x90427643998756 0x1d2c34d83990e8e 0x1e8c17882f305ea 0x4c37b82791596)) (q (w 0x52a1ccc01d0032 0x74654864b031a 0xaea0a5c0190026 0x19140b1818d14b2) (w 0x1bd21e1c6970d06 0x6400e8013098e 0x23040c6800c8917 0x8141e1830b09b3)))))))) (q (q (q (q (q (q (q (w 0x52c45d814d035e 0x2b2c1cc80c5018e 0xf5c37a81c104f2 0xd4422881310dee) (w 0x53600e80190026 0x5345b7848b0dd9 0xe6406280c70296 0x1bdc1eb82791596)) (q (w 0xd4437a84510262 0x64009801d0382 0xc4423386ec8297 0x53600c8013003a) (w 0x5341eb84d90f45 0x114409886f70296 0x740e083510dea 0xea21ccc0190026))) (q (q (w 0xf0e25883a9897e 0x7fa233c425182d 0x52c1d441ff818a 0x4c00e83510dea) (w 0x29041c943a98032 0x63460b800d0006 0x32a43268c8d1182 0x1a6c3a486970d06)) (q (w 0x9e456583a9079e 0xf0c39b81c10dee 0xe6417982f50262 0xf5c37a814b08a2) (w 0x64009801d06a2 0x4c437b814b029a 0x741a886f508a2 0x111200cc0190026)))) (q (q (q (w 0xf741bf4131884a 0x53c0a4892c8297 0x53e18a8a76829b 0xf320e0c417014d) (w 0x2acc28343518936 0x1bf4654833286ff 0x286443686b304ae 0x15c42f98483090e)) (q (w 0xec4313862509a2 0x1b7420386eb111e 0x131c23686ed0c76 0x314419f833d08d2) (w 0x641d2839b0742 0x226c37643998b2e 0xe642f685e90df2 0xc443764399896a))) (q (q (w 0xea62f885e90dee 0xf0e62e8b710c35 0x15a42a086eb0df2 0x134450f85a50906) (w 0x12d4628863b080e 0x165c37683110dee 0x641cd83a1074a 0xf362638399065e)) (q (w 0xf342378afb18a1 0x641d283a10736 0xcf41cc83a908d2 0x252a1ccc019067e) (w 0x86662f85070432 0x149c28e819d0a6d 0xf3623889b88753 0xe64548834d0dd5))))) (q (q (q (q (w 0x641d283a10736 0x34545e0869887af 0xa6c063816287bb 0x1146179827b0532) (w 0x122e06780df0de9 0x1366038806b0de9 0x143e03780730de9 0x88a16ec2dd05ed)) (q (w 0x96c50f422386ee 0x13f627e84548a2f 0x140228cc0411acd 0x2d6c3f545218aa6) (w 0x14ee06e87b28a73 0x10b429d846d16d9 0x11b408045478f66 0x224a2a7c7b30a76))) (q (q (w 0xfbc2dd83e908fa 0x27841c7824b0fd2 0x114c0a88767037e 0x13fc1a184fd1696) (w 0x14ec216846d08aa 0x17c2a387cd0f66 0x299438d44fd8a9e 0x11541a184fd00ea)) (q (w 0x1ecc29d842d08da 0x153c02f85470f9a 0x128c249801489fb 0x151e44487de89ff) (w 0x11b4020842d1539 0x151e2a387d68a9f 0x17b4234837b09f1 0xd0c21681510a8e)))) (q (q (q (w 0x13f42a7844f0082 0x125c677444f8f66 0x10b45c187ea892f 0x1ecc23687b3089e) (w 0x13e600487ea889f 0xb4c07f44fd8f82 0x1ecc22784fc8a8f 0x3742388100889f)) (q (w 0x4a4173812e8a9f 0x15ee1f98d0485cf 0x2d3a1e6c0dd0799 0x22c45688ab046e) (w 0x10c406b84528b0f 0xf405d833c8b23 0x2ee4388452807b 0x2b022ccc35716a1))) (q (q (w 0x1676040859b8832 0x145e3bc89530a2d 0x240c4f0806306e9 0x33bc46645a7880e) (w 0x12c625584b118fe 0x7ea2d4c25f10a5 0x2bd42dc41fb87ce 0x26a41028a3e8b5b)) (q (w 0xdec36745b38a8a 0x16de13f82748b6b 0x3022e9c4191199 0x17b411140c1851e) (w 0x11bc23883068447 0x26fc02d837c851f 0x17ee18887688bf3 0x333a304c1871945)))))) (q (q (q (q (q (w 0x183e517854d0aee 0x183c1d8857103a1 0x183e27784f3041a 0x1dec20f828f0961) (w 0x12c651e8acc851f 0x18b625f84c51199 0x9b4100831b1b11 0x99e2f8872304ce)) (q (w 0x21ec46684951365 0x111a32dc7231186 0xd14489466797fe 0x88e29482228cdb) (w 0x18842fb83130d35 0x1b941c483d50c4e 0x165c517854d07e2 0x1a3639a84d08cfb))) (q (q (w 0x13bc106867d090e 0x189233eca01164a 0x1a7c373836186c2 0x18841ea83888d43) (w 0x19b435086a587e2 0x19f42e185c909be 0x1dcc2cb88e51402 0x1a9e0358d708cfb)) (q (w 0x10b42368dad0175 0x2ee20f867d0eda 0x2ec3b886c1051d 0x131c20f40bb8b2e) (w 0xdd205dc0bb0efa 0xa3e1c4838f0096 0x31aa354c3f109a1 0x215a35fc4e30a56)))) (q (q (q (w 0x16cc288810d029e 0x2ce2086c56909be 0x17c45c7451186f6 0x1b06251862c8b67) (w 0x10ec360887110bd 0x82c27b46c188da 0x1b162498d0c8417 0x1b1e68a8a2b066d)) (q (w 0x101c1d8810d1829 0x223c3ba877912a6 0x1b263198abe821b 0x722367c7fb0799) (w 0x9142ca46d18622 0x138c295895c8b2b 0xec1e3835e8da7 0xa0e1e88282878f))) (q (q (w 0x8e617282150471 0x1b563d880b10f7d 0x68c0f682450599 0x30843cc41ed8bde) (w 0x91621a801709c6 0xa1417282c10551 0x268c1518ba48583 0x176c00884e305de)) (q (w 0x147a008c4350862 0x2f400882c1048a 0x2f52008c4e30bde 0x194406b89a3054a) (w 0x442f282eb05d2 0x4614284e30bde 0x140c10f80d30559 0x138c0d1820102e6))))) (q (q (q (q (w 0x35e008801d050a 0x18bc28185550b29 0xb242f28201054a 0xa1405e81ed059a) (w 0x1e641f28011003a 0x17bc27180d70a3e 0x140c10f82ac817b 0x7b410040d782e6)) (q (w 0x7400880bd01ae 0x1bd2008c28509c6 0x1e9a00ec6dd0162 0x2c43d940bd8162) (w 0x35a152c7c1048b 0xa14271817317aa 0x1e6416889468583 0xa1427185ef034e))) (q (q (w 0x761238011003a 0x10bc6cc85210035 0xdf416682e90bca 0x2c4410082850a36) (w 0x740fb84e31516 0x2012172c5830bde 0x138c0ba833f05a2 0x245419d42e9834e)) (q (w 0x69c17482eb8a0a 0x2c4400882e50a46 0x17bc00e81f709c6 0xcf40ba82ea85cb) (w 0x138c28f851d034e 0x17bc00e81f70022 0xbbe1eb86f285d3 0x14121bec2eb02ea)))) (q (q (q (w 0x17940b980d70896 0xb344a4862f063a 0xdf40d3879903da 0x7dc008828509c6) (w 0xb9417485ef003a 0x298c4c3401d85d2 0x138c00e801105d6 0xdec46740d78032)) (q (w 0x160c2b241ed8bde 0xab4281801505f6 0xcec01f8a6306b6 0x1c5469641f789c6) (w 0xe6c19f86f30bca 0x7dc28281750732 0x159c16082010c0a 0x148c28e841d0346))) (q (q (w 0x35c00882850bde 0x7de271801d03da 0x68c554860b0ac9 0x181421982010bca) (w 0x2f541ad82ad002a 0xcf40ba85050a06 0x4414285ef0582 0xddc27181ed01ae)) (q (w 0x2d52008c01d03ee 0x440098149029a 0x138c00e81ed01ae 0x4e21988d28023) (w 0x1ef200ec0b10f79 0x266a06bc75911ba 0xbba0a6c28505a2 0x44294814d048e))))))) (q (q (q (q (q (q (w 0x53607282ee8023 0x420fbc5ef03b1 0x532008c1f7019e 0x2c43ac414d81a6) (w 0x5cc5f741f78eae 0x24420880a0848f 0xb061a488c48143 0x11aa172c28b10f1)) (q (w 0xba62a886ff13f6 0x2072175c5c71151 0x10aa17dc9af1746 0x12d43b8863b080e) (w 0x165c30e833305e2 0x1dc21bec77b0be6 0x187c50f83e5896a 0xfdc2cf437d86fa))) (q (q (w 0x110a20ec39107e6 0x215c1a283ff1a0e 0x9443a88693083a 0x17d41be825b04ae) (w 0x1db42cb85c50bee 0x9ca1bec7730d82 0x1dea139cc6f142e 0x12646bc441d883e)) (q (w 0xf60a4803c8857 0x12820a4c4a70ac1 0x17bc1c144338032 0xee62e883b88707) (w 0xea2176c5fd05d9 0x2d1c57743a98bde 0xfe01f8dc88943 0x1e0a1f0c1af07c1)))) (q (q (q (w 0xb9a28dc7c116de 0xb9a005c00b18be 0x8dc14945218ff6 0xc72149c5bb0a3e) (w 0x5417745618032 0x174608a81110acb 0x138c659816f16e5 0xcfc51686f68c0b)) (q (w 0x2c43d4460b867a 0x342a317c7b70c3f 0x28dc0dc469387fa 0xb6c16c82b88dc3) (w 0xb6e06a8b6485b3 0x5d40b78ab30525 0x1bfc58b84e30bda 0x106c55a42938a52))) (q (q (w 0x2c400487aa8dcb 0x802379c7b90de3 0x1c062f0828b18ee 0x1d5a384c8c3141d) (w 0x145238ac7650012 0x347a390c22b0466 0x11bc36a472b8906 0x27141c7472d88e2)) (q (w 0x1cde06f80fe8e63 0x1c401981f90e31 0x1942019c7650e6e 0x2fa43758113086e) (w 0x23c048808b0402 0x20403f80db0e96 0x3394632827283f3 0x104c5f484bf0f7e))))) (q (q (q (q (w 0x24ec5e982530b2e 0x1fe4313825b0fce 0xc2419383330fd6 0xbc409180810272) (w 0x2a7c2394273811e 0x1bac3df8b4f06c6 0x2dbc0888125148a 0x92c11b813907de)) (q (w 0x9cc04e89dd013e 0x1d2c17882ff011e 0x49606d8101099a 0x4bc09282a30085) (w 0x2fa2139c3bf077a 0x8e409c432787be 0xc9c08a81270473 0x1d2c07f82d704e6))) (q (q (w 0x27c04e82b10eca 0x4b423e84a884e7 0xc9c08a8be8864f 0xfdc1878dba864f) (w 0xeac20c87e719f2 0xbd439c83df064e 0x1dec3d182f105e6 0x1d9406180db01ba)) (q (w 0x9cc04f83ef099a 0x2dbc522847284e7 0xefc25180a70496 0x49c17881290202) (w 0xc9c23e8be8864f 0xc9e04881330252 0x141deca450f7d 0x2d7c187830b0622)))) (q (q (q (w 0x1dec3d188bb0056 0x44409382f105fe 0x1d437587650152 0x13343a5832700e2) (w 0x1baa193c08b011e 0x74a067c0df019e 0x2a344fe40df9596 0x1c646258c7483a7)) (q (w 0x1ac60c86ea87bf 0x1ac375443787be 0x287c3f344a980e2 0x1cee188869c8e6f) (w 0x164239fc1730559 0x1cb408084a90936 0x1cfc367459181c6 0x114c0978a930bc6))) (q (q (w 0x96419982f10936 0x28ec39d85910e32 0x1cb407182d50eca 0x10bc2468b328b23) (w 0x12362c887ca885f 0x12362468cdf0f95 0x40460c84a907bd 0x9ca2c8c48d01c6)) (q (w 0xf8c5a74273864e 0x124c6518be902fa 0x2f8c09587eb0dd6 0xc9e3a581351926) (w 0x1bac10084c90b0d 0x11fc088811317d2 0x7e409283270272 0x9cc040807d00fe)))))) (q (q (q (q (q (w 0x38c3a581c90e32 0x11b451d80fd099a 0x164416a8765091a 0xf7c0408272824b) (w 0x1fac26484c117d2 0xb5407e81250622 0x164424680e31476 0x7e621b80fe824b)) (q (w 0x123409280e30066 0x38c15081f88067 0xce0198125091a 0x38e1b5894f1871) (w 0xb540848bcf16c1 0x312c29287308213 0x1ec402f807516c2 0x1f2c16a80ff0066))) (q (q (w 0x2c43df810908de 0x42606d80330f62 0x22f2092c97d0891 0x3fc25487191896) (w 0x5c35481250186 0x7e601987b1008a 0x7e4150c4b50f95 0xcc3d880b10f7e)) (q (w 0x26544da873683f3 0xc9e1b383d50fba 0xdd21b3c2851145 0x1adc34386ad0f8e) (w 0xd241a583270e92 0x312c694838d138a 0x2c43df8485090e 0xd9c3c782a10e32)))) (q (q (q (w 0x17c254805500a6 0x1d9414881f91086 0x1efc02280170212 0x7e601987b10162) (w 0x2d3a0e4c1c90541 0x5f40c387dd06f6 0xc4405887bf1946 0xc440e487190952)) (q (w 0x2c43df81090eca 0x28ec00b80330f62 0x1c6200bc7eb03f2 0x2a43f384a90816) (w 0xf4c3ea834f0a52 0x17c1c68aed0716 0x7e627187d48393 0x159c0e48aed0a3e))) (q (q (w 0x17c05887bf0bda 0x149c2ef84688393 0x17b408081c906c6 0x5f40c385670fba) (w 0x328c31385f5009a 0x2c43df8625100e 0x4243b28017019e 0x1fac18880330f62)) (q (w 0x12a403e82728393 0x1b4438c89f90dd6 0x1efc0e4846f0f96 0x1d9400b80cf0162) (w 0x1fac01987b10212 0x28ec2f88c468213 0x5c06781090f1e 0xcc3d880b10f7e))))) (q (q (q (q (w 0x1ec405883bc802f 0x5e00b861d0066 0x5f40c386550fb9 0x9c41db88b28067) (w 0x305a067c3490892 0x10941cb8bd70cd6 0x2eda084c5cd0846 0x15b463c85cf05ba)) (q (w 0x1ab405685a709be 0xe5c35b88b30c9e 0x240c50083d5019e 0x1514360876d0692) (w 0x33e45bd80630a86 0x116c203806110d6 0x2b612d877b083e 0x1dc43bd84b5083d))) (q (q (w 0x2982056c0ad0393 0x245c15c427386ca 0xb761ac84588543 0x1de2136c26d1045) (w 0xbc40934327815a 0xd6603f891c824f 0xc9a1b3cceb10ad 0xc9a05dc7730176)) (q (w 0xd9a193c7730cfa 0x2f645368203115e 0x2bec3bc888308d6 0x142c54486931406) (w 0xd9e273876d035e 0x1040f680cd0df9 0x11ac17485290046 0x142c39187791106)))) (q (q (q (w 0x102e27184e7083e 0x1aac0be868102c9 0x18c1b183750a4e 0x142c4f0838900ca) (w 0x2dc2e74165880e 0x1aec321874908f6 0x22cc34586910d3e 0x6fc0dc80631abe)) (q (w 0xd141a5850702a2 0x15c42a081650686 0x2dec67c856f0ace 0x102c1be825b080e) (w 0x138c1b3813b0e0a 0x107c058832709ce 0x1db42f7850b0562 0x2de3bd81c90efa))) (q (q (w 0x2dc0e4c6c10839 0x19f42008700816f 0x1db43be87230a5a 0x21d420f8ba90d82) (w 0xc9e05b87510562 0xd8c1d483e90b29 0xebc20387731206 0xb0c2f083270ef2)) (q (w 0x107c360876d1752 0x67415888750ef6 0x10741f280b70ea2 0xc9e2f08b96816f) (w 0x2de20e84c7016d 0x17cc3bd8d430175 0x18b444e893d10ea 0x187431d82b1098a))))))))) (q (q (q (q (q (q (q (q (w 0x1dd418384b50b2e 0x1df205dc43b016e 0xc1c05d8367898e 0x3640f940bb8876) (w 0x1bf421a8b0286fb 0x2c9c13343af86fa 0x2642133c0b704de 0x29c09b80fd00ea)) (q (w 0x1a9c1d782670146 0x1c1420c80811582 0x12d431687711902 0x10ec05b83070be2) (w 0x1db2051c0bb0ef2 0x1452051c0a30392 0x1c8419b82250452 0x2ee1878648816f))) (q (q (w 0x1dd42f6852912a1 0x1eb40be81870ace 0x1da42e685c51152 0xa0445441378146) (w 0x196444180c9030e 0x110c34a83430696 0x139c09b866d088a 0x223c3b685970cfa)) (q (w 0x28c3b486a90622 0x1dd458786188193 0x120c41d86090be6 0xc4433e80c90aa2) (w 0xc1c05187690eda 0x196a064c7510ef6 0x1df431984c3168a 0x1dc4183877b0192)))) (q (q (q (w 0x5941a289fc8193 0x17b42718567041e 0x101c28b8a1f19f2 0xc445b783b1111e) (w 0xc1c3b4825b06ce 0x2b43b9876d0162 0x1d443b880c90ef2 0x173423340ad8146)) (q (w 0x2b60e480ac8193 0x138c28e8ad30a01 0x4de2b389530bda 0x59631185c50cd9) (w 0x1db42738137182a 0x1de4203888f0d82 0x23842a281088393 0x28c3b487730a86))) (q (q (w 0x1de4354876d08b6 0x59408642678d82 0x99c0e4852b12a6 0x1db405680a30ed2) (w 0x15043b886c10d52 0x1b6c33080c882cb 0x83c5b740c98a96 0x165c22d80c90412)) (q (w 0x1da40b2867d09ce 0x1dc4360876d0146 0x1a5436d85488193 0x19f427380c90cda) (w 0x1aa43b681650b2e 0x3263b886c1111e 0x5960558a3d069d 0xae40c68281069d))))) (q (q (q (q (w 0x140426e8165057a 0x205c1a1852f1106 0x238422284430ee6 0x1db405680a30ed2) (w 0x9445941658b2e 0x99e1c4838b07fa 0xd8c28689950ee9 0xb04133877302fa)) (q (w 0x188c026834f024a 0x171421282b70572 0x1aa43b681650b9a 0x1da43b886c1111e) (w 0x4a0b2c0c90146 0x5f446682b704ee 0x147428f855d06ee 0x17b4271852b0392))) (q (q (w 0xb042b389530ee6 0x5943bc84070b3e 0x28c3b4877b0192 0x1b04354876d015a) (w 0x28c2fd40c98ee2 0x154c2dd40c98192 0x1da41888aac82cb 0x104c2e942678146)) (q (w 0xc1c6408704860f 0x99413385bb097e 0x1862133c0ad0ee2 0x99c4618a391a26) (w 0x1dec24180ad0e46 0x1dc43b6867d0192 0x154433e42678d82 0x14bc33e43078ef6)))) (q (q (q (w 0x2b43b6830704ce 0x2a12133c6c10ee2 0x278402583110762 0x14c447289030a16) (w 0x1214243845b0ee6 0x28c3b480c90eda 0x99c3bc84070d82 0x8241fb43078ee2)) (q (w 0x168c0a7859f062e 0x14ac1d7c953021a 0x1db4243830709ce 0x28c3b480ad0192) (w 0x99c3bc84070d82 0x142c1d743078ee2 0x1de420380a30ed2 0x4dc1048a1e875f))) (q (q (w 0x1de4203854107ee 0x1da418b831509ce 0xddc46642098146 0x159c09b851d0aba) (w 0x101c25f82090b3e 0x138c2f6877b0ef2 0x4de27383af0eea 0x4645b5803d0255)) (q (w 0x233446183430026 0xddc0cc88f30712 0x159c28e851f06c6 0xec40e48c150aba) (w 0x1afc27186d3026e 0x139c1d787750bda 0x1dec24284870e46 0x2b406484830eda)))))) (q (q (q (q (q (w 0x99c3bc84070d82 0x2a12009c3070ee2 0x1da408683b10a16 0x12c18887790146) (w 0x1dcc472890313c2 0x99c3bc84070026 0x1db40648487090a 0x28c3b4845b0d82)) (q (w 0x1072009c41d0ee2 0x4c1b3403d88b6 0x4b2009c03d0ede 0x2c3c426403d9992) (w 0x107425a80128147 0x2b631c88908027 0x2a42064c17f0dc1 0x123c24e810d896e))) (q (q (w 0x1ee209bc5fd13de 0x12b408641c98282 0x61c1758622821b 0x223c0e842098622) (w 0x275c1798a1f0ade 0x96c69f831104f2 0xdec49f426799ee 0x138c2948b1085d7)) (q (w 0xc56004861e860f 0xb5a0ecc5d503b1 0xd9e080810300ea 0x32c3b0830f1809) (w 0x58c34286830cba 0x12fc53543af8056 0xc543ea43e5898a 0xf9604083e50f6e)))) (q (q (q (w 0x168a205c4931251 0x24f220ec38912c2 0x344177441f92b2 0x119e14085b6886f) (w 0x11fe14282d11755 0x8d221bc0e7086d 0x8b42ba818b047e 0x285c11a418b862e)) (q (w 0x2405887ae846b 0x4e2246c7e7047f 0x1a144a243eb87d6 0x1ee405887aa8a2b) (w 0x152629681e88a2f 0x1ed205ec0bd0f69 0x197c2de440f881e 0x15b618a87b68a97))) (q (q (w 0x1fdc281821f0441 0xee41748ae6843f 0xd6c00a42218da6 0xee605887b486b7) (w 0x275a26dc41709b5 0x2f0a2c3c27b05e6 0xcfa2c8c495094e 0x169e080837d00d6)) (q (w 0xb7600a84ff05b9 0xdb6077836d08c5 0x2eec077802b0c95 0x2da414c829b10c6) (w 0x13fe13c88c10576 0xa742dbc04d0019 0x9e41888b7711a2 0xae42db82b68b77))))) (q (q (q (q (w 0x119c15e45b784f2 0x61443b44678572 0xbd44658d3f18b6 0x174e12d827905e6) (w 0xe120edc49903b5 0x5400d801f0732 0xe521ccc49d0932 0x278c009439580a6)) (q (w 0x8961128332893b 0x7122fdc3490ead 0x15920e2c5e30896 0xc02225c01f0036) (w 0x15962c185850856 0x160e24a84a70895 0x2ea16dc49b05b5 0x11b408140bb8616))) (q (q (w 0xeac2bc460981ba 0x187e25585788757 0x246c04e80550295 0x1a820a5c1fb00fe) (w 0x2c438a41fb87e2 0xd461a880128c5b 0x18c2074c0e90025 0x4a2c4c58916ce)) (q (w 0x13142bc40db81b6 0xa2614480128cb7 0x89c3f88d4f0535 0x8e2113c3350672) (w 0x2b044614239823e 0x12bc5e1887b0102 0x1cbc20d86390972 0x197e20b8d8c8cbb)))) (q (q (q (w 0x12e422580810d4d 0x1986257865d0cbe 0xc0c330814d1b49 0x53632e849f0026) (w 0x1e9421c8bb50f55 0xa4425d84b50f66 0x19743d784cd029a 0x59e0b38012829b)) (q (w 0x4a153c2a70025 0xb2c00942ab8556 0xaa615480128597 0x4a156c2ad0025) (w 0x39400942af855e 0x34e069801281cb 0x4a16ac2d50025 0xb44009416d82da))) (q (q (w 0xa16142801285a3 0x4a143c2870025 0x5bc00942f985f2 0x5ce0b9801282df) (w 0xb5a0bac1750025 0xa440bb42d78522 0xa8e151801282ef 0x4a181c3030025)) (q (w 0xbfc009465d988e 0x1986484801285ff 0x4a33ec8b90025 0x2634009468591ee) (w 0x1ab650980128d43 0x4a35dc9f90025 0x289400946bf94f2 0x1b3e52780128d83))))))) (q (q (q (q (q (q (w 0x4a369cac70025 0x2ccc00946e1966a 0x50e0a180128dfb 0x4a380c71d0025) (w 0x2ec400946518ca2 0x1c565c580128e0b 0x4a292c5250025 0x1d14009471d9466)) (q (w 0x1c8e4fa80128e43 0x4a396cafd0025 0x3ac0094731910e 0x1cde631801281d7) (w 0x4a39dc8150025 0x32cc009473f8eee 0x180e30180128e83 0x4a1e5c3cb0025))) (q (q (w 0x33cc0094745977a 0x1d2e5e280128e8f 0x4a3a7c9650025 0x3c00947519792) (w 0x1da646c8012801f 0x4a3b6c85b0025 0xa4421c476f91fe 0x20e04180128873)) (q (w 0x4a180c3010025 0x210c009417b82f6 0xb9e14882e68ee3 0x4a3b9c291138d) (w 0xa44171477590ba 0x1486148852085c7 0x4a302c6050025 0x440094247848e)))) (q (q (q (w 0x2e148800a8023 0x28a217c42f0025 0xa4c00940a38522 0x5e00b80128527) (w 0x4a3bbcc070025 0x122c009447f88fe 0x7660ec80128917 0x21621b3c29106cd)) (q (w 0xc1c00942918522 0x7160e28012860f 0x4a2b2c5650025 0x225c4e74013903e) (w 0x32bc14f435386a6 0x165c1f04779818e 0x6f44af838c8ef7 0x124c251844a8efb))) (q (q (w 0x147c49a8d328f2f 0x13fc5dd82248f33 0xa1c17c82ac8f37 0x9d4240864a85f3) (w 0xb2e16882ca8f3f 0x1eca3d0c0190c15 0xaba3ddc3110976 0x21023e3c0e505aa)) (q (w 0x173421282bb0962 0x41c06684d88fb3 0x3341cd47e18206 0xed408447f381b2) (w 0x1ef2084c4450892 0xbd468743b587c2 0x4e2070c0e1192e 0x23423fac73319ba))))) (q (q (q (q (w 0x12ec3e047fb830e 0xbc463987be8ffb 0x20162188a9c9007 0x22ec405c0bb19b1) (w 0xaaa40ac0c70b6e 0x36c154481782a2 0x8cc460481d8606 0x93c2d18233845e)) (q (w 0x208e1448d58903f 0x1c32415c0e90dea 0x20ce37a88130d46 0xabc3ba815102ea) (w 0x3a4081477581d2 0x1c34409882a906b 0x20d423887b50396 0x1dd417880e902ea))) (q (q (w 0x11c45ce87b49057 0x204c38682590206 0x18443df48358dea 0x20d41ae808301d6) (w 0x1a843bb82ab0512 0x3a43ba82f11056 0x149428780fe8107 0x20e07480830eb2)) (q (w 0x20ca075c0db0dc1 0xaa40a881750512 0x184606d82f1055e 0x1d62350cc0308e5) (w 0x3ae178861101d6 0x1496292850f0ee1 0x13640dd8289102d 0x1a82308c0ff00be)))) (q (q (q (w 0x122c0458b0500d6 0x17e43dc81870c22 0xc4438687c10992 0xcd412582590f7a) (w 0x3ac041833913e6 0x204a350c5250eb2 0xba44f746e181b6 0x19543e08bcd0f7e)) (q (w 0x96c19787bd0a52 0x5f40c381bf0f72 0xa24155861102a2 0x3fc5f3805f09b2) (w 0x1dd604185250eb2 0x1a843ba86e10915 0x146c25d87b48917 0x122c38682590396))) (q (q (w 0xac4292875901d6 0x5f41cf87708917 0x96419983090586 0x90c37287bc873f) (w 0x5f40df82c304b6 0x136432882ff0246 0xaa4308815100be 0x1c1407f8be703b2)) (q (w 0x1c34142873301b6 0x1d642458783073e 0x20e04180eb0a4a 0xaf4027828101e5) (w 0x19940c38a351152 0x13e1888697112a 0x103a075c49b0f95 0xc7431842438932)))))) (q (q (q (q (q (w 0xdc449b845c873f 0x12c32743718ad6 0x149611986228917 0x2af2308c4bf0cb5) (w 0x2d743b246318946 0xa12316c62d0eb2 0x1445258c4f0236 0x171c184809b0622)) (q (w 0x189c20f817d0456 0x18746688a55127a 0x1d5c05887590ad2 0x30dc4a6411b8c5a) (w 0xbd419687431406 0x2cdc49d422b85e2 0x7fc51c870306de 0x1adc10182550882))) (q (q (w 0x1c7c1e9894d044e 0xfbc3b1862d0eae 0xa641028cb6844f 0xce411386210b8e) (w 0x280c26984d5186e 0x89e316875714aa 0x1c7c461859d0c21 0x1d5c05887590eca)) (q (w 0x3ec0eb42558c5a 0x4e20d6ccd5035a 0x6b404781a115d2 0x24342ed88d5165e) (w 0x4ec38182550c32 0x1cec1158779044e 0xc24189809b0be2 0x1d943b1861d0e3e)))) (q (q (q (w 0x142c058875914aa 0x1c0a0d6c62d0eae 0xbc419a813b04aa 0x6b431285f30c32) (w 0x1d6a0d6c7650ec6 0x15440d68227896a 0x1d5c05887650eb2 0x46c3b184e70c5a)) (q (w 0x2c426387588237 0x46c3b3862d0eae 0x18b425981f68237 0x8ae1898bc0835b) (w 0x2b4051823b0601 0x14a418c863908ca 0x88c3b2861f09c6 0x1d5c38f80b10eb2))) (q (q (w 0x28e08d875f0c5a 0x1a9c5608b1519a9 0xf1c020835f0632 0x11ac64086ff0e06) (w 0x28c3ad87650aa2 0x14a431684e30e3e 0x22ea020c11b0ebe 0x2ac6c740a3840a)) (q (w 0xc4402680e11a1e 0x201c454822b14aa 0x35fc40a40ad84f2 0x101c5ca87a31176) (w 0x17f40d6875b15f6 0x2c427380ad0ece 0x18b43ab80410ec6 0x1b5a056c11b0eca))))) (q (q (q (q (w 0x243466a855d0c82 0x36c35d84bf0766 0x133464087030606 0x7dc2f684e30e3e) (w 0x46c3af862d0082 0xeac34f40e18eca 0x12ac293868b06ee 0x159c2b7817d0322)) (q (w 0x189c651804d0bea 0x26c403822b1076 0x3843ad81ad0ece 0x17b427182b1015a) (w 0x18b4020876303ee 0x7da056c11b0ebe 0x3172070c62d096a 0x230c53384c70c76))) (q (q (w 0x157430841ad8766 0x1d9438f80e1035a 0x1040fb80ad0ea6 0x106316811b0ebe) (w 0xa3a056c42519e1 0xff41c440e18d56 0x5f4525411b868a 0x230402688108477)) (q (w 0xc060ff812484ab 0x15e405884c50eb1 0x1d940208495094e 0xab2020c62d0eae) (w 0x1a7c07043ab91de 0x1694203857a81c3 0xf4e2a282570582 0x1a5c13881ff0e75)))) (q (q (q (w 0x8ac590809b0096 0x33ac313838f0712 0x18742fd856f07e6 0x1d5c020875d0eca) (w 0x30a40e8409b8c5a 0x33ac2cf85a304a2 0x2514062864e83a3 0x2c942778027019e)) (q (w 0x1ac428e868109ba 0x1d7c14785ed0d56 0xd8c0e885670ad2 0x1d5c1c783890096) (w 0x1043ae845b0c5a 0x744203822683a3 0x165c29b85fb0136 0x26e020875d0c5a))) (q (q (w 0x57441d88750e9d 0xf4c27b85f502a2 0x17ec3b2809b0a8a 0x1043ae862d0eae) (w 0xac2128b808137 0x23840da83890096 0x120c20389e11652 0xc0c60486190eb6)) (q (w 0x1d7431685fb0eae 0x320403441d18082 0xf4e06286430ca6 0xf5453683310b45) (w 0x101c1c480cf13ca 0x101c1c4804b07a6 0xd4e0638352883f 0x12cc3ad89e1083e)))))))) (q (q (q (q (q (q (w 0x15043b285fd03a2 0x1d7431687570bf6 0x74604d87670082 0x27841c4804b07a5) (w 0x12cc3ad43d3880e 0xac04d876707a6 0x13dc27785c904e2 0x18b43ab85fb03a2)) (q (w 0x1d92232c0410eba 0x9c406184650e8a 0x13bc16085c90906 0x1d5c04d876703a2) (w 0x1043ae862d0bf6 0xe3c025863e8137 0x58439a811b0cfe 0x7460158425145e))) (q (q (w 0x1aa40da88e1041e 0x13da232ca01118a 0x1d245178687058a 0x2bd430c42c5890e) (w 0x82a2bcc5f30b86 0x1b6c333420b841e 0x15e43528695058a 0xbc45008483090e)) (q (w 0x119422442c58416 0x170c35242c5858a 0x119627b84f3145e 0x17243528a2f09dd) (w 0x119414b84470b8a 0x82c16281d5090e 0x7ec14742c59402 0xd5427786ab0b86)))) (q (q (q (w 0x16762438a2f0d3e 0xda42a681ff0dbd 0xfc42e1838909de 0x1536243859d0d4a) (w 0x2314354868d145d 0x27943b5815d0a9a 0x1043ae8a0108b6 0x23822d1c62d0eae)) (q (w 0x2314354844903a2 0x15e435241d19402 0x28040e884830b3a 0x1a940fd80e083a3) (w 0xb042e1848703f7 0x1676500835509de 0x7ea0e8c20d03a1 0x22240da8a490b86))) (q (q (w 0xc0c2ce81d109e6 0x116c50082c50b46 0x26c020875d0bf6 0x1d9c3b2862d0eae) (w 0x108c5174041898e 0x28ba0e8c4470137 0x26c22185cf08f2 0x26e10681d1052a)) (q (w 0x4013837515d9 0x1a7c34386ab128a 0x17245928423072e 0xe3c1e88aec8003) (w 0x7dc020822683a3 0x123c1cc40418c5a 0x30b40e0856283ef 0x7ee06182708383))))) (q (q (q (q (w 0x1a62113c3f51165 0x53438542958f3e 0xd241e687a486eb 0x176c43943998686) (w 0x1e9406e8a0f08e2 0x150414d80cf05e2 0x143c29881e087a3 0x146c21886390496)) (q (w 0x11c45d389bb101e 0xc2c2db43f58932 0xfd43d281ff0d2e 0x30c5e5829702fa) (w 0x15040a8815f07a2 0xe645238889192a 0x142c26f8acb0962 0xf2c13c88630562))) (q (q (w 0x14457643d18ada 0xc3c11243f58092 0x1ff2112c3f517da 0xc3c2db447991a2) (w 0x31423c83f517da 0x954687447986a6 0x13ce12a8bec891f 0x9e400380ab03d5)) (q (w 0x10c42878100800f 0x11e43d284711376 0x84a0f5c1af0186 0x11c406e845303fa) (w 0xf741524213893e 0x18e431a86cb0f7a 0x15041db88030912 0x11242e4842309de)))) (q (q (q (w 0xbcc10987a504e2 0xe640f5829b05e2 0xf2c13c8863099a 0x260a0f5c3d10ada) (w 0x37e06f82b50852 0x51406f876114d1 0x694325879a81bf 0x37c00387bb04aa)) (q (w 0x1e8c45d84ff02be 0x2c4004827910c6 0x57e25d843881bf 0x1c944bf42b5899a) (w 0x1bcc539883d054a 0x37c178849f056a 0x15b40f580b10012 0x20f206fc1af0796))) (q (q (w 0x1da20f5c4b70856 0x57c06f82b581b6 0x1042668c590de6 0xa520afc0df0ada) (w 0x174c1798a4914a2 0xd4c3aa80c9018a 0x7d443188eb03aa 0xd2402082791892)) (q (w 0x15b40af87a5056a 0x7f43de40c981be 0xbc4109415f84b6 0x7f40ed86350a36) (w 0x324238800902be 0x32606f80410562 0x106c2de85650de5 0x8fc40c89a50c72)))))) (q (q (q (q (q (w 0x1cbc125825b065e 0x2d3a06fc0b10012 0xa9c156814301ee 0xa84178827706c6) (w 0x5f43dd83330572 0x37c0df81bd02a2 0x204206fc0b10012 0x57e05880090f76)) (q (w 0x2c439083e10f5d 0x76c06f870a83b7 0x2c406484e702be 0x2c40a640df8012) (w 0xbcc13a414d8012 0x6f4540815302ae 0x1c2c12c81db037e 0x37c07680ef029a))) (q (q (w 0x37e05880090192 0x159c29486890de5 0x18e420d85bd0b82 0x96411f88190e16) (w 0x324273824b04b6 0xa920a6c0b10012 0x76e188815f8976 0x19e409e42138012)) (q (w 0x19403186450543 0x1d8419b80df00ce 0x37e266814d0426 0x10e40b787c70c09) (w 0xccc17881eb029b 0x24266852b0f76 0x10cc21541eb8162 0xa9e31c8b9f12f6)))) (q (q (q (w 0xa9c3d78d1702bd 0x1bcc1b5833305e2 0x32406f804103d6 0x240ed80090162) (w 0x12dc215849083b7 0xe1215ac5fd095a 0xf1c01b84af0142 0x5bc3a08605117e)) (q (w 0x97c38582b50872 0x138c29582210f5e 0x2c4004872f099a 0x9e464b40a18496) (w 0x29404581428443 0x1c2c3a38b490cbe 0x1d4416a87af04be 0x1bcc0a284af0442))) (q (q (w 0x92c00484e70142 0x76c19787610662 0x2c406480df0082 0xdc16a81e68287) (w 0x10e4302816f0e82 0x1ecc66186f30a56 0x50c31c86350f5e 0x13340ed824b065e)) (q (w 0x32406f80410012 0xbc40a641438162 0x7ac05083350c6a 0x24266852b0f76) (w 0x330c0af40a18162 0xcd417882a70f5e 0x50c05086f30426 0x32400480df0082))))) (w 0xa18162 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16949705682579025691499415636292304936),(2,1764713253186938012756388855562244),(3,30829637780736124196659219),(4,16980287575),(5,9298240007367075987509),(6,25995041347460474903633926),(7,139102516609076),(8,127008962437172),(9,990910679573217332),(10,119860593524869),(11,2064436),(12,163),(13,119860593524871),(14,131955757547605),(15,119860593524883),(16,657604719426961424),(17,626470506182420855094754050193),(20,3800421136335905292304),(25,77078319244939167470526503),(30,8117414164831204032652),(31,14497128581),(32,1376296),(39,21103766337809831973864869245690937385),(44,117661570228367),(45,1148550411634647175),(48,508962289739964424),(60,1148518521837527202),(61,5435953191798937713921564562554884),(65,1031441974760751156),(68,1148557008570163413),(73,9076838540038198648975),(75,10000318548),(76,508950742452011053),(77,2271899776159370178755522497781797),(80,1139534415144869943),(81,270246217769164845),(86,549493036313665555),(88,712789),(91,56629546836000),(93,213859239911468),(94,123159665344608),(95,117661972979867),(96,945858736420978835),(100,1139536065151549495),(103,32946955209650384962371588),(105,10000425012),(107,8855401018065590468616),(109,1220660),(112,30830929201459865328386116),(113,828762945273782359),(114,10000310324),(116,14295408692),(117,138553297903712),(120,1148557009375502549),(132,2576135918400793430707230954848276),(134,1148541614400569430),(141,53332018831430),(146,414377900196921350),(147,84672328597565),(152,50583239294995),(155,77078356138427326299553878),(159,633901772974222062693200330813),(160,1148557009375518910),(163,69823015288879),(164,9445872489157440684194),(165,1035937327514755217),(167,69826370822199),(176,10773132750418941878276),(177,10773348923201055662084),(178,72846562326921515114274992),(179,95119098552372),(182,92919806599220),(183,125905424130100),(185,125905692565556),(186,125905155432500),(187,774711505958502453),(188,1026915284316102788),(189,4706091022844227415662246226894900),(197,572013781216280623),(199,10846928735012546469894),(200,10847144907794660253702),(201,74357719601440902302318798),(210,252570296601175567708568535080),(212,819750800968704134),(213,9224412492627606692018),(214,5132043912277876361743058515452066),(218,55531511914532),(219,378315014492176388),(224,594282856124523403026462023816),(226,71637304380335269904613428),(227,1787976884513071108),(228,77078356138419077612617814),(229,53330340814865),(230,279256165937225769),(232,454910296910757896),(233,269901155030468521481029885972),(234,3726656680788855595061),(235,9076770979996205637767),(236,116010758864948),(244,8560329682331811217570),(246,8560329705974398378119),(247,216057927548972),(249,118757189099653),(250,454910295165706260),(251,1139534415615606897),(252,138553969107044),(253,81920394960978),(254,139104395993301),(255,1787975784867209222),(256,102266259734690),(260,572017632728244265),(261,55529901105197),(264,311994743623349231121865490508),(268,8449626720234194182292),(271,8560320698772324827284),(273,1085494519158989007),(274,2069055869152293553877836718292996),(275,25692736191160458147840004),(277,8523751471),(278,30239925592079),(280,633902378470253129724186075168),(281,61026586763311),(282,38387453335714109019439118),(284,851277647224938638),(285,968378385771675687),(287,139104327958615),(288,69826572509239),(289,1139532216122646624),(290,139652204838999),(291,9335083949869669654580),(292,216195324652363781),(298,34088551882759),(302,72543998542330374631268369),(304,319784162389303300),(307,38387564191842027025375273),(310,1085469776657268881),(312,55531042127892),(313,53332153065480),(314,17531453724441157293981700),(321,56630687965263),(322,12282388532),(323,12550823988),(324,12013690932),(327,12027736550504988786756),(328,5132024103121443089840327202209845),(329,4888650045273899197649841059971124),(330,143617669058218433890434039812),(336,217709745020944),(337,103916265316404),(338,139652339761278),(340,846777896961998900),(341,828760198978109492),(342,846774597487591476),(343,846777896022474804),(345,391858250309730311),(351,76776124679023917602144444),(352,59380406648917),(353,104465954168998),(354,5131764100347500732256882837135400),(357,135252682399796),(359,110621361574200783258705973),(360,12416639028),(362,12416524340),(363,101717040758837),(364,33539064520726),(365,123709555384467),(366,8043753310768690528389),(367,3431486257062616875084),(368,441397847418920998),(369,92370050850869),(370,860288146155643045),(371,9298149899635568771125),(372,9335137995816192155860),(373,5172586445541567549735895783719047),(374,1148557006959247508),(375,131951194325124),(379,274751466596843564),(380,102815344263220),(381,110621361578704934185582662),(382,671091873372586025),(383,103915527094324),(384,14647129172425581174790),(385,16980090932),(387,1085494519158644788),(394,139103522553943),(396,1044961022799651021),(398,1148522920622260386),(401,6457121613859492298888),(403,140202967752870),(404,1144019320726470803),(413,887298196832829572),(414,896305396087570564),(415,950348591616016516),(416,124804368744580),(419,72544109497576526230200526),(422,1139490979067232343),(423,3320796782121629925382),(424,123709488275508),(425,55531041890309),(426,59380540940373),(428,1085481871016599694),(429,1031444175261311109),(431,116561924366468),(432,13503588686185794158670),(435,972877585003454517),(438,5838921735),(440,62129319895119),(441,98417364082708),(442,1139534415010627600),(446,14496702597),(447,71335072983978958327677060),(448,572017632728301606),(449,71939609694265668510605484),(450,981902380739707084),(457,88255274419400942389723140),(458,74357719596926305678991495),(459,224306412503116),(461,923326993851793540),(462,13503588680687564775502),(463,633902378359595186575514108066),(464,932334193106534532),(465,118209782120595),(466,986377388634980484),(467,138003206561990),(468,72544330867513709645316279),(469,56826081301418733940015156),(470,77380587570808037050081478),(471,247614305092953399719025221653),(472,69826572312638),(473,9335133494965008302268),(474,8855468597348768489489),(476,123159664394325),(477,50583239294981),(478,16912466006),(481,77380587570814084632207522),(482,391859348478935044),(483,14228693133),(486,15101239492),(489,279803768465874363329716330500),(491,80273342496881),(492,116560447070262),(493,117661972742198),(495,16912613473),(498,125354057506916),(501,13893091482),(502,74357461319989074437668999),(506,55531041775623),(507,4021840609816753848364),(508,53331615809553),(512,1044962119492493487),(513,436895898266763281),(517,120410818969748),(518,1139548152262303761),(519,139103255052384),(526,609136323133165821067845468208),(527,18777556473201942259867721708987293700),(528,628947897750361596845895303334),(535,123709756710964),(539,131955690741894),(540,9372085527150213128245),(549,131956026753228),(551,139649050722388),(552,88255274563521079140515880),(559,118780577708301172588511270),(560,463926289976598566),(562,2576143348761518088008317100458020),(563,2287643987311497232388),(565,1139543212379906212),(570,1148557009375502524),(575,117110270623796),(576,26391030841351),(581,1842011281465352196),(582,16107044951),(583,2068959301668795535373010177687591),(587,9445818456959042101453),(590,56826302378620841930293300),(592,9076834030941080535188),(596,138548264181897),(600,463924641380319239),(620,963850594338021462),(621,9445746396616225038481),(624,8560329690577946796094),(626,69825901289527),(630,968354193227153534),(632,74357202849376717784219711),(633,2068959300762027352157247196250116),(634,76473782494107423305220258),(636,139652271947863),(638,139652339769470),(648,1040450275608510599),(649,463924642387099655),(650,122105234464770586342391812),(651,126458200227942),(652,990910679572848773),(653,9371909859826039488560),(656,76170444090417764734468149),(658,4686022467965317193775),(665,628946386002710180864017440904),(668,1144033066903814270),(669,139647976980564),(670,441403896880578610),(671,191321466445903),(675,100616656552072),(676,8892371075658583146658),(677,77380144857966260683284512),(678,1416249783390546220719318120823871728192421909),(679,15101239432),(688,140200551833772),(694,139103523487844),(700,9335043396577402855492),(701,508959540692861009),(705,139104328851662),(707,55529297059881),(708,633902378359595188228338614447),(710,9408915964910768808070),(712,1139532215988371540),(713,633902378470275652120437309614),(714,1144046262788145343),(716,8449622214436684669076),(717,1085480221883375756),(718,314470623886387436256982900804),(723,7969943788434276630673),(724,69826572509201),(726,633898146676441593119226216516),(729,968375087236694163),(730,8523368657785120546951),(731,3173222820734921252885),(733,4685860351023115575332),(744,1080977173958058118),(764,9408924972111030304974),(769,1148513574035144756),(772,14430150840),(773,65289927088805083517845558),(775,2576140872881476410735914721460282),(788,572017632728367166),(791,125358688600164),(792,959379433189441681),(801,216055242866692),(802,218254266122244),(803,414377898519330836),(804,213858904293420),(805,222652312633348),(806,3318039),(810,1148550411634647206),(811,3219725),(814,1107986675685031988),(816,828760199582089268),(820,1153060608666992819),(821,3350807),(822,53332018872397),(824,3318043),(825,3350811),(829,3318049),(830,1139514621251829812),(832,3219749),(833,3252517),(834,633902378470018916152197267508),(835,3350821),(840,3350823),(841,53332018831392),(843,217707194990636),(844,222105241501740),(845,224854020571180),(846,16913277054),(847,216060075294796),(849,2751758353),(850,572024229395554372),(851,114358941220999),(852,6510313551),(854,1139529467276443700),(855,3318087),(857,222657145061452),(858,218259904036963),(859,217709342736460),(860,224307217989731),(861,14429610036),(862,12349145109),(863,1148557009375043636),(864,8412706206641659805748),(865,1837537925454839866),(866,120410818642060),(867,1819524071600521248),(868,1148557009375371469),(869,3318109),(871,77380587498732847335899188),(872,572010482681323537),(873,569517405508717460693048934452),(874,16913187028),(876,1026900988382969956),(878,954843394345042004),(884,3006759),(885,138548264091780),(886,1143994578694602878),(888,139103656788055),(889,139103657705574),(890,963850593599782998),(891,819735405523927094),(892,1035908187637710950),(893,1008886589873487968),(894,1013430876733325364),(895,1085497268072390852),(896,1148557009375502388),(900,9335178530960543432866),(906,120960709206068),(910,9408924942419719495732),(912,1139543212245655604),(913,140754468692020),(916,54429382639636),(917,81373256458301),(918,972878684313657396),(920,140754468642868),(922,55531042119757),(923,135252212572212),(924,454893802491289620),(925,16980041780),(926,9445818460806795092077),(927,140200014823476),(932,1837521980522930254),(933,828757999954968628),(934,118757189099655),(935,139100570288180),(938,486444289657053225),(944,47832917008403),(949,454900949786730532),(950,139100570148916),(951,9408979020804250681396),(952,12349145140),(953,851272699623800885),(956,46733271146501),(957,125901665017873),(958,609138438938087785239549386760),(959,454900949786730537),(965,1135039054875328553),(969,18135842856281024290144260),(970,18135842856281025699545094),(971,131956228137166),(972,42540285934638844825996181465808109734),(974,77380144857964065217847501),(976,7969961794035753451574),(977,32989040254996),(982,69827176546359),(1000,572019282331172911),(1004,255045269948591727323793113092),(1008,972895179605418070),(1009,30829748465705265861550086),(1010,1153061709319823535),(1014,6912925778),(1015,3542180232853445001236),(1016,29140078297108),(1017,112710814703750),(1018,7896030716847832809558),(1019,95118830026900),(1020,8523505726),(1021,572013781216305193),(1022,123709420453974),(1023,314454301432251563378183651334),(1024,8560329682331609587799),(1025,9445795938960769990717),(1026,8412688192238989238404),(1028,15101165767),(1029,30225470027841188217004036),(1030,1130524467246309524),(1032,34088551882774),(1033,101165003055239),(1034,2028453911743811651628842403299349),(1037,1153060609405583580),(1038,139100570402868),(1039,4169324478868675223593),(1040,970583076095590595141503926313),(1041,117107921674292),(1042,201766424133708),(1043,1148557009375428796),(1044,140200082071718),(1046,140200082071730),(1047,9335137996365948010692),(1048,30240126828564),(1051,1153061709319864508),(1053,8523825207),(1054,1148557008301686972),(1056,387322213545590788),(1058,30240126607365),(1059,1139548159443697773),(1062,9445872508951536042172),(1066,16845365310),(1067,3320765255823988736044),(1072,1148522370933645490),(1073,55528894382125),(1075,62129655373895),(1076,69826572550191),(1077,508962289739964421),(1079,963872030854643752),(1080,9999908916),(1085,1153060609002676412),(1086,115460667506835),(1087,115461003051155),(1088,14295687315),(1092,56631627382820),(1094,1153060607593250925),(1095,8523571262),(1098,33854018585804027250196524),(1101,69826572509246),(1102,828762945273864295),(1108,69822679760934),(1110,9371954913422083604622),(1111,33854018585810625662386222),(1112,8523276326),(1113,3136320334185749331972),(1114,463926290647785513),(1115,76171182117838041390874820),(1117,32989040255012),(1119,9335097462319832735908),(1120,34088551882790),(1121,139100905914530),(1123,76473782543651419266187412),(1124,9224412492627606724791),(1125,454892702644117542),(1128,69822679785510),(1130,138001058816127),(1131,454917442998018089),(1135,7584096273),(1136,55531511914578),(1139,4686022495456262209580),(1140,1026920776303419446),(1141,454896551404675113),(1142,9408668240540568223906),(1148,6510313489),(1149,553977392339886100),(1150,62128917102660),(1153,55531042111558),(1154,508962286787174438),(1155,382843355278901268),(1157,792718756300292232),(1158,120958896709765),(1159,77380587552798587014054061),(1160,8523333683),(1162,8560320698775009263749),(1164,120960574783635),(1169,72543814246061062355009672),(1170,114358941237381),(1173,12751888526),(1176,3099291723202411151364),(1181,1085481871150817416),(1190,38387490413869084560539692),(1194,22542538678277),(1203,62126970511368),(1204,62126970707985),(1205,72846562106215442330476631),(1206,77380586962747861326274601),(1207,56631627538470),(1208,56630687752233),(1209,8855504633851362640020),(1211,9335043388884110295188),(1215,8855473099851636269140),(1218,9076843046387410083975),(1235,26391030702085),(1236,572019282331623472),(1237,9076626847212990619699),(1238,990895283188695173),(1240,1139540462862303355),(1243,792725353370058887),(1247,1148550411634647238),(1248,1130533264211607716),(1249,119861197504647),(1250,138553766617157),(1252,1144039658134085701),(1253,62128917037073),(1254,981897982156128310),(1258,463901001544704022),(1259,454896551270432809),(1260,1153060608667197628),(1262,860283745827127432),(1263,8560329651539981877303),(1264,62128917086216),(1266,382843355748802580),(1267,31131979875570177766735876),(1270,495452590638030889),(1273,62126433837088),(1275,968371786755506323),(1278,4021840617514677665836),(1280,53332421550148),(1281,53332421550112),(1282,572024230469156911),(1283,1080994217999442092),(1285,418884249006489676),(1287,1139548160517644476),(1288,463924642386993193),(1290,9445881522749269713084),(1293,391843407506776071),(1295,62129789739056),(1300,77380587633858430155210914),(1303,4132561614353581309996),(1308,9335115471767049961634),(1311,59380540940324),(1314,16913195134),(1316,55531578957860),(1317,968378385771675814),(1318,61028264697864),(1322,1040443),(1323,454917444944371744),(1324,56631627014151),(1326,108862792409223),(1327,118209714831414),(1331,127005875388591),(1332,378313914779222020),(1334,6510207008),(1337,60480052568151),(1342,1085481321462112396),(1343,1107989974220161063),(1345,179776191578188),(1347,222105241526313),(1348,69822142816288),(1349,8892375605650314944687),(1350,29140078370836),(1351,121510397911126),(1352,981902380337037398),(1354,4685878361574743588908),(1355,1139540462862303419),(1356,463926292258414633),(1357,12818833491),(1358,8412688192243149996164),(1362,360325356336767013),(1364,74357830281905344559308966),(1365,118211728097364),(1367,14831853600),(1372,463901001410486308),(1373,1139523418284261516),(1374,990904630581035153),(1378,792713258406576263),(1380,130307430326404),(1381,56628540227631),(1384,463924644199129120),(1387,34088820334630),(1389,463901001746030614),(1393,7584186385),(1395,9445872513900143747292),(1397,9445872502353861918882),(1398,55531042029576),(1400,8892375604549394137252),(1404,116561924366501),(1405,7584096288),(1408,15436669062),(1410,118759605018759),(1411,62129319985231),(1414,936845491127328904),(1417,7584096348),(1419,1085497268072390820),(1420,12349218949),(1421,1108004270019092678),(1423,62128916897829),(1425,4132561614353581309989),(1426,55531914567716),(1428,55531511914516),(1429,1008923978503749653),(1432,549493036112338997),(1439,62129185644621),(1440,1837538472056381502),(1443,1108004270019068111),(1445,972894631594926228),(1447,891803995416363143),(1449,9335137996365948010660),(1451,81917643235378),(1452,14497259656),(1453,139102718173394),(1454,16980304085),(1460,47832447107091),(1463,69823015346224),(1466,69822679760918),(1467,69822679785494),(1468,7584202769),(1469,62129789599785),(1470,1085480221950484616),(1472,234198726703366148),(1474,7382818903),(1475,128108541542441),(1476,224854221955118),(1478,1107986125593821247),(1479,1107986675685179539),(1480,90719708946482),(1481,130299711848496),(1482,76473782453516195873660961),(1484,140201894011046),(1487,9335137994716412084412),(1488,1148557009375502556),(1495,1139548160517439581),(1501,222105577119788),(1505,981901280825409620),(1507,14315123789751604518916),(1509,255032272667680624427061526532),(1513,8523309111),(1520,1842018980395655174),(1522,572019281995890729),(1523,1008923978503749780),(1525,9445872501254350430382),(1529,9408884439712303276198),(1532,131951059804241),(1533,1139532215988297893),(1534,1130524467044843668),(1535,13429734144349726933060),(1537,8892344050210917433480),(1538,1783460090746355756),(1541,14831853648),(1543,62127776063527),(1544,9408979020801432281250),(1547,10256777048639016419346),(1550,279804977871408416812245041188),(1551,38085295888482371839295534),(1553,279805279438555332391464910852),(1555,851277648030400656),(1558,131957302001805),(1561,1153045214430691535),(1564,69825901289534),(1567,62129655373872),(1568,69823149498407),(1570,8781695141205239062694),(1572,8412679160296561352741),(1573,138548129570897),(1576,1008926177124515936),(1580,463926292795285545),(1582,1153060608667254963),(1583,130306893258900),(1587,382836208453361669),(1590,234199826416320516),(1596,34156250045217882449068076),(1597,1071983720276615337),(1600,794641),(1602,454892702644117512),(1603,9076870068535266394247),(1606,463904850171043881),(1607,463901001410486280),(1608,572019281996062807),(1609,140200551743650),(1610,56631426146372),(1611,247606748421128088847904817158),(1615,572013782222954537),(1616,116561924366485),(1617,69823149563942),(1620,222105442885678),(1621,626473226597592430476897976465),(1624,5838921747),(1626,123155302629472),(1630,252558206272996199300352745478),(1631,16845365303),(1634,6107619398),(1635,463926292661051433),(1637,6912958551),(1638,67627347927078),(1641,454910295165779973),(1642,9335043388883439091857),(1645,123709353820308),(1646,105015642783906),(1649,1153060609606910013),(1650,69825901027369),(1651,55528357437448),(1652,454917444138770437),(1659,62129655521321),(1660,62129655382057),(1661,62126568210473),(1664,62126568210477),(1666,4169396557355917385806),(1668,432396697558696005),(1671,30829748429675369062522886),(1676,837766848812695697),(1677,2400521),(1684,53330877685777),(1685,9445881522749001294014),(1690,139104060399804),(1691,77380661434351571055337634),(1692,77380661434357069687218338),(1694,2250741493062791380996),(1697,1153060609606852813),(1704,8707854109071898083473),(1716,127005942538412),(1720,936828446482432135),(1725,113811265822856),(1727,62127776047141),(1728,14905424104259827433478),(1729,3025504733163744821267),(1733,32989308690452),(1740,1031444175731146949),(1746,66498742345049960996716628),(1752,119685870012375052243550249),(1758,571987392802971689)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37e30a8a070c2d 0x14920a1cc2d0259 0x6bc12e4145862e 0x6841908a4a829b) (w 0xe24012848a82bf 0x12c5c041db871e 0x7ae1c78389004a 0x148a109c11113ed)) (q (w 0x2bc2110c51f0b1a 0x1c3212ec01506b6 0x112a12fc70b0162 0x165c61984db095e) (w 0x1fcc2e88142854f 0x22c4618aeb19aa 0x1d46bd8923011e 0x33dc2d280410496))) (q (q (w 0x1ccc15387b5080e 0x1ea0a1c5970a82 0x1edc324877902ba 0x15c452a86571952) (w 0x19dc33a867b0aba 0x12ec09e844b0f82 0x165c2a084b9095e 0x16842d283ff099a)) (q (w 0x2b8c386814308e6 0x70203dc43b0a82 0x11445ab84e718be 0x19dc34081ef04f6) (w 0xcc40208075027a 0x92c12d825704a2 0x50c23984cd00f6 0x2b8c386843b0b2e)))) (q (q (q (w 0x5043e0407b8a82 0x89446088d10612 0x7a406282970f06 0x5442e4852d04e2) (w 0x13dc27786f30082 0xd241a983550eaa 0x1ec3de85510f6e 0x167203dc5410e66)) (q (w 0x1ed43db87c10692 0x1ef431c85510c66 0x7ec65541438a82 0x1edc1a484ef0b92) (w 0x33ec12a8c9682bb 0x3142dd8311052e 0x1d42a341c18b96 0x26a435a82a083d3))) (q (q (w 0x1e0c0f4804104b6 0x1f0431d84cd0382 0x706061870d0b2e 0x18d43da8cf707a5) (w 0x7060638ae30382 0x173c3c182770355 0x110c2bd85f51662 0x18c028838a8357)) (q (w 0x138c0d588b30902 0x18d43e089a90de6 0x33e461f840f07fe 0x325a028c25b19ee) (w 0xc442dd8255052e 0xd9a0d5c279018a 0x6ac3e0863508e6 0x14402081e90f06))))) (q (q (q (q (w 0x31c09580bf0382 0x574273843b0186 0x181c2cb8ae30e1a 0x1ec0a185410c1a) (w 0x30fc2038d0480a3 0x111c1988b950846 0x150402889e50892 0x14603d81430c0e)) (q (w 0xbd461f888f10ad 0x21a4198832d05e6 0x31ec53f80d68383 0xe1c18486f30bde) (w 0x169419989a90ace 0xa6c13b85970b42 0x244206bc7a30f06 0x70414d80d7065e))) (q (q (w 0x1e0a06bc3450f82 0x2e5402087a300f2 0x18d43da840719ee 0x5742af873301ae) (w 0x50c2cb8ae30e1a 0x150403d860d0c0e 0x1e41b340d780a2 0x1ed42398cf70082)) (q (w 0x2b8c38687330c6a 0x6ac0f4878280f3 0xe0a0d5c0c30082 0x96c28d88c91012) (w 0x159c0df829709c6 0x26a42d083870de6 0x18ec0d5825b19f2 0x4ac05f80790f82)))) (q (q (q (w 0x157c02880d70186 0x1c340ae84e70aba 0x181c0a1859715c6 0x10ec2a0807b0c1a) (w 0x1e6047832280a3 0xb3203dc0c90f05 0x14bc1368c27046e 0x2a4420a879d0b7a)) (q (w 0x188418485670972 0x17cc2ff86010c4a 0x1ccc573881b18ba 0x18e409b87c10aa2) (w 0x2fc41d8782817f 0x1f0424f8ae70be6 0x1e0a05fc639026e 0x2e7a06bc08305a2))) (q (q (w 0x1e0a05fc0bf093e 0x4de05f80c90e76 0x312416981950591 0x206c62e876b1186) (w 0x1edc39988030c36 0x5442a44143893e 0x1d5427b86f30082 0x4dc0a1854106aa)) (q (w 0x3243c186390e66 0x1edc0fe87a50692 0x79c0204137817e 0x5762f082a88287) (w 0xaaa0b7c16f0081 0x287a0d5c0d30512 0x7063d987af12fe 0x24ec38e8b0d0c05)))))) (q (q (q (q (q (w 0x7ee2ee82a883cf 0x336a037c06f0081 0x78c02041fd81ba 0x10fc0ea877e83c7) (w 0x7564b6834903ea 0x7d402042258082 0x131425f8c5084f7 0xa9e1898a048543)) (q (w 0xaa623e83c91521 0x9540dbc02b036d 0x1cb437a42b59022 0xd6e39d80168647) (w 0xaa21c1c08b0271 0x209c31988371a56 0x1afc1ccc5eb0ac2 0xf2e2fe8a148793))) (q (q (w 0xf463c1800907b5 0x1a1c5f08d8108a1 0x219c3a486b310ae 0x121c4f083890096) (w 0x95c2cf8229090a 0x1142114c4070b4a 0x121c3a488570d0e 0x1ac4ee4257890a)) (q (w 0x4b409488c30fe6 0x18621eec081026a 0x8e415f43e19382 0x1064045809d0e4e) (w 0x1ac0408d710782 0x204c16b83028473 0x44c68c8239025e 0x1ac045809d0272)))) (q (q (q (w 0xf7404084b5098e 0x1c9c25f84c5139a 0xc0c03c82d68473 0x1e658c890d00e2) (w 0x4a403c81110ded 0x1c9c11c87f319aa 0x12fc26289cd0102 0x12544e6407987a2)) (q (w 0xafe03c8239894e 0x1bb21eec11304d9 0x15445d08619197e 0x33404b81f50db2) (w 0x1ac09780c301b6 0xffe03a804100e2 0x10a62db82550249 0x25a1eec3dd014d))) (q (q (w 0x12942c8442b8116 0x8042ac8d348867 0x464136809d011a 0x6c20c8d70811b) (w 0x64096806b011a 0x21342d78290811b 0x36c06181f50db2 0xd0404b804101ba)) (q (w 0x1e8208cc0cd121a 0x33448683ff01f2 0xe1408c83dd025e 0x243404687f3074a) (w 0x6406e80cd025a 0x14bc417408d825e 0x2804105854c8233 0x9ec1a481b50efe))))) (q (q (q (q (w 0x4b602083d702b2 0xbf2105c2250db1 0x11b4305845504f2 0xd3437a820b0dba) (w 0x10436c833b067e 0x89600c833a8417 0xd5213dc5f11719 0x2d743754291819e)) (q (w 0xbf400486f485fb 0x4cc1ac42fd8dd6 0x134406183ef0fee 0x8404684830c8e) (w 0x1dcc17181770d46 0x1544283804102a2 0x8941a082ef0232 0xe8437582fd0dba))) (q (q (w 0x4b4376408d8032 0x1bac177820b0c66 0x6417e86dd0162 0x3208cc08d0db2) (w 0xe3c02586f70622 0x8439a811b03d2 0x153435488f90136 0x2794274820d0186)) (q (w 0x2804058859d0ed6 0x1b641a483d7058a 0x1b7408c81af011a 0x111a010c6eb05fa) (w 0x13dc5ff8335052e 0x1acc51786e31776 0xd24500869314da 0x13b2046c27910c6)))) (q (q (q (w 0xe9417e83850042 0x8600c83a10736 0x1b642a083550df1 0xe9c57383ad0bda) (w 0x18e4237849f08d2 0xcf417780210df6 0xbf41c286dd067e 0xe841cd86eb074a)) (q (w 0x12cc08640218032 0x46625a82a0821b 0xe7a096c0e705b9 0x179c11041338bd6) (w 0x82e194887c83d3 0x102002c1570009 0x9ac020420d84d2 0x5a60b480408443))) (q (q (w 0x1020b3c1670081 0x14ac02042698a5e 0xa86296804084d7 0x102137c26f0081) (w 0x98c020426584ca 0x1d603a804084c7 0x102039c0730081 0x5b4020406d80da)) (q (w 0xb16169804082db 0x1020e7c1cf0081 0x65c0204195832a 0x6660cc8040832f) (w 0x1020cfc19f0081 0x5ac020419d833a 0x5c60b8804082d7 0x1020e1c1c30081))))))) (q (q (q (q (q (q (w 0xb54020419b8336 0x77e0ef804085a7 0x1020eec1dd0081 0x78402041e583ca) (w 0x6a60d781a88083 0x5da0bcc1af02f1 0x6bc29b4177835e 0xb560d7853483c3)) (q (w 0xb5a03bc1af00ed 0x165c0a641af835e 0xe9425a8384829b 0xbf400c839b0742) (w 0x1bac010873a85af 0x170c336860e85bb 0x20ec3fc8a550c4e 0xb7437b83110692))) (q (q (w 0x314426386ed1402 0xe941c2834905ae 0x1b6400c839b0742 0x1bb216bc2fd0dba) (w 0xe140c384c71162 0x641cd83a1074a 0xbf437f86f904d2 0x89417785510a02)) (q (w 0xb8e16b86eb0682 0x180410085f10e6d 0x1bdc2f882850bca 0xd0416b824705c6) (w 0xe1419f8021044a 0xe6c17e83a1074a 0x5da010c6eb0032 0x8962828501043a)))) (q (q (q (w 0x1d401483ef03cd 0xb41598a6883cf 0x1dfc14f85cd04fa 0x6a2123c15913ae) (w 0xcf428e41a9847a 0xd0417785810032 0x179c17782a10dda 0x284207423d8dda)) (q (w 0x16cc010427d88b6 0xb22142c2c500e6 0x82159c5f1058a 0x99410042d78336) (w 0x1cac3bf42e38442 0xbf60ac8349036a 0xca6031822f0fc5 0x3cc33f800302c5))) (q (q (w 0xbcc17a864d0c92 0x63414d829d1952 0x9e415b85b70572 0x73c5c7802082c7) (w 0x636162807300de 0x5da0e7c6331a71 0xe40bb42b98436 0xcf603780208677)) (q (w 0x35607380d50041 0x3402073c19b0585 0x5ac51c433f85ea 0x3021a0c55d117e) (w 0x27cc3e440c1822e 0xe6e5808b1a822f 0x9ac27181711229 0x79414582e282e3))))) (q (q (q (q (w 0xaba1cfc2c50566 0x2c6a157c0e502da 0x67414243a180aa 0xb2417281e4850b) (w 0x65410041e58586 0x23b418e828b0586 0xbc01688308517 0x2a1c5dd8ad6805b)) (q (w 0x103c3e5402f84a6 0x2b1218ec45b05cb 0x7940f143a580da 0x1f2c263840e83c7) (w 0x19f41df858883cb 0x17f42ab83cb0c26 0x222464a8b22874f 0x50a1d6c4df06aa))) (q (q (w 0x65c029820102ce 0xa840cc8aa8832f 0x6c00f8020877f 0x9646474015802a) (w 0x13742d6401f80ce 0xa842c283bf04ca 0x15440088292877f 0xa4e294879c8023)) (q (w 0x16f20cbc19703bd 0x2c5a0efc4150ab6 0x140a1e5c16b0aaa 0x820b5c55f02d6) (w 0x1be03783d780e6 0x636162818d020d 0x41c1eec28d00dd 0x11cc1e882c5105a)))) (q (q (q (w 0x19721ffc63d098e 0x39416b40d381a6 0x17ac069865d0e7e 0x6542c940d385a6) (w 0x17ac16283251052 0x6561ff84c707a2 0x65416bc4c70da9 0x58c2868902832b)) (q (w 0xcc41968a1f1182 0xffe13c8acb080e 0xa421e9c44107a5 0x137c1a48353192a) (w 0x9e4565829182c6 0x25c6d2440f8b6e 0x11040ed44158866 0x81c04c41db818a))) (q (q (w 0x2d5c1b3825e8133 0x1ef457d813b07fe 0x9e415880b10f72 0x101c6408028840f) (w 0x81c3d587af0f4a 0x654263847305ca 0x1acc0138514832b 0x150c5838a0113c2)) (q (w 0x137c1aa8349164a 0x1ee43de80830f6e 0x81e05882d3098e 0x103438580750ee1) (w 0x1ebc16987b10bfa 0x1ed20cac195040e 0x6540f24207898e 0xffe50083ac832b)))))) (q (q (q (q (q (w 0x8e45d0878711d2 0x317211cc5970f12 0x10fe3198861155e 0x10fc1848ce30669) (w 0x64162828b0ab2 0x8e219ac6330bfa 0x8e626183350d26 0xd245928ad10135)) (q (w 0x11d43db84df06aa 0xf443dc86931822 0x2c400c85970472 0x28041d687d48137) (w 0x10c0a1834304d2 0x8406c808502d2 0x2184073828d00de 0xb1414582210b2e))) (q (q (w 0x1a4c3ee83250032 0xe62021c09b0f1e 0x1afc26383d10d0a 0x21616980190c66) (w 0x5a04dc075020d 0x2c40ca8043010a 0x21615f87068087 0xf4438682c50135)) (q (w 0xb5c09d84c708e6 0x52021c0b10086 0x9a4118409b96fa 0xd241ff41698c66) (w 0x131c3dc87b70d26 0x8c6058859702d2 0x1e8c19c82051029 0x95a11cc0b11176)))) (q (q (q (w 0x1d404d425794da 0x26e26084c904de 0xbd412b84d71896 0x1f740468acb0472) (w 0x8c400b859704f2 0x52046c043032a 0x2e8424a82318992 0x7fc60242398f6e)) (q (w 0x12c464a80cf081e 0xd4c43184df06aa 0x1d45be82390692 0x1ee43868acb04de) (w 0x4ec0588195098e 0x10e0218279011a 0x1c34582876d0645 0x10c16984c708e6))) (q (q (w 0x10e046813b0162 0x132411cc4c10029 0x65404d871884af 0x10e021808d0276) (w 0x282c046c4770a79 0xa2e52b84d304f2 0x9940cb83d70285 0x9a406d874b05f2)) (q (w 0x50e0b782d30356 0xbec52c86e9031d 0x29b405b831512de 0xdac2cb861d02d2) (w 0x41c03a870a816f 0xb1423180b70276 0x2de3d2836b07a2 0x29b418a84df0515))))) (q (q (q (q (w 0x22c20a418f82d2 0x24ec05288c30122 0xa4137807507de 0x2dc0c7813b0e16) (w 0x84205bc7a50e5e 0xc5426f8a57198a 0x165c30e816914da 0x79c385416986d6)) (q (w 0x34c3c081690276 0x1ec43d2872f016e 0x1eac0ca84c708e6 0x3e41d140438086) (w 0x2c410340b780de 0x432021c0430f4e 0x34e2fe86351a86 0x20a021c4bb0085))) (q (q (w 0x5a63db80f985a6 0x3220c7c0910029 0x21144f04195817e 0x17841d54197805a) (w 0x6ae28485030686 0xb020f3c4bd0029 0xd241c7841f0452 0xd02103c197080e)) (q (w 0x112c0c982118b1e 0x1b5426484c10b06 0x9ac27185e70032 0x1eda114c4c70086) (w 0x8a405887bd040e 0x81e26382e507b6 0x674162828503c5 0x8a613584e303da)))) (q (q (q (w 0x9960ce82c51051 0x99410342698086 0x52400a42078086 0x99625a82068293) (w 0x81c05880d30da9 0x32436a40d384ca 0x81c13283db01a6 0x261416281e281a7)) (q (w 0x179c271826b03d2 0x34dc41e428b833a 0x1b5431a84b703ee 0x2c406982650f7a) (w 0x34e0218019040e 0x64a0fbc2e91741 0x16e420982a917d6 0x3204386826f0b7e))) (q (q (w 0x7dc3db8349077e 0x1b543da86330282 0xa842c085e70162 0xb1462241f78086) (w 0x81e2c082a1033a 0x7de26381f701a5 0x4cc086822103bd 0x179c0ce851f0bb2)) (q (w 0x43631b82a10b02 0x12cc05881950da9 0x12cc058810d0f06 0x6402180d303ee) (w 0x65c2038c2281a7 0x70c175823c821b 0xabc0ae828702ce 0x36c40e876d0e9e)))))))) (q (q (q (q (q (q (q (w 0x10c169861d0606 0x321a099c0d30032 0x59c11e82010b1e 0x1d3c157815d050e) (w 0xc0c06d881d0eda 0x4cc16985e70c3a 0x34c0218019002e 0x18cc1d381e68267)) (q (w 0x346c034415d8986 0xf542a28b7902c2 0x9c481886706d2 0x1a61a481d107e6) (w 0x219c12888250afd 0xecc2a085a50b3e 0x20b0c483090e 0x23840da8b3f00d2))) (q (q (w 0xc0c0b040018692 0xd244818a010002 0x1b540b487bd080e 0x10c285861d0162) (w 0x4cc1dc813301a6 0x643b786d48003 0x10c000813301a6 0x67c0368b4e8003)) (q (w 0x12ec000406986f6 0x1b630e8aaa8003 0x2ec32c40d38002 0x32e01580cb056a) (w 0x8442254007800e 0x132426081930866 0x6413584e30bce 0x4ce00080d30086)))) (q (q (q (w 0x4343258bbb1181 0x1ea4431836d1962 0x1e0413c81970266 0x1ebc021850b04d2) (w 0x406987a70f4a 0x5861d280968267 0x4ce06981330da9 0x1e620b4c043040e)) (q (w 0x1304460822102fa 0x5041848c930992 0xa842c085e70c66 0x4cc02180190f62) (w 0x12ec00081690f02 0xb4c43881028267 0x4069813308e6 0x62424040018976))) (q (q (w 0x1adc0ff8a8c81a7 0x15ac242848713fa 0x287c06985a509a2 0x1ee412d8407198e) (w 0x1ed405887bd0002 0x4c2099c0b1098e 0x12ec0994169818a 0x1684461888c8267)) (q (w 0x6562b3858f0c56 0x2a920e1c1ff0f25 0x287a0e8c2990882 0x30c0fa41df849e) (w 0x47c08041e785fa 0x7c4047805f0fea 0x138c27a877d0c32 0x97c04081e70f6e))))) (q (q (q (q (w 0x101c57d8c8100a2 0x1ed412d801908e6 0x160c00a81950162 0x179c00c84c10992) (w 0x412d85fd0266 0x11cc3f04051898e 0x17f43da840d04be 0x2c42638051035e)) (q (w 0x12ec26386d50002 0xab200ec4c7003a 0x95a028c0e5135a 0x1b5406d830305da) (w 0x40200ec4c7003a 0x269c1dd40e589b2 0x1b600e806c823f 0x4ce3f6837105bd))) (q (q (w 0x17c0bb837f013d 0x13d43be81f10126 0xc9a049c01909c6 0x784482819302fa) (w 0x4cc3d580930f52 0x112c385837d0102 0x120c26084c91902 0x13442b38541076e)) (q (w 0x11cc2038a1f19f2 0x17ac03687a50f4e 0x1ebc12d87b10bfa 0x743c08001003a) (w 0x2c1404b8be68127 0x11cc57d813b0e16 0x43d781af0f4e 0x7404982b100da)))) (q (q (q (w 0x369426484328127 0x21c438584730e9a 0x1ec42fe840d0606 0x1ebc03687a70126) (w 0x6f200ec4bb003a 0x72436a406d8492 0x1b540e782568127 0x7400c84c70f06)) (q (w 0x592099c0b1013f 0xe1c26a41658632 0x70c212832d088e 0x54c34b8bcb1082) (w 0x2b6c0c380470372 0x319c187830b191e 0x31413a404784f2 0x319c39c88cb10c6))) (q (q (w 0x17a40ae419384f2 0x208405d8bc6832b 0x2ee187830b03de 0x2ec23087010f6d) (w 0x61c0dc8027008e 0x2c404986d5191e 0xc2400e85970c3a 0x9e26381330002)) (q (w 0x11e14080ab0575 0x9e25d802703c9 0x6a205dc06b0041 0x64a02dc65500b6) (w 0x1c8c118419385e6 0x11d443d87b70326 0x419982f10c66 0x1b54058801d004e)))))) (q (q (q (q (q (w 0x9e05884c7013e 0x11d43178cc70791 0x7400c86d51822 0xf6c3dc80010162) (w 0x1f5204fc0b1098e 0x1e8a0c9c7dd116a 0xbc415881af1656 0x7400084750e02)) (q (w 0x1b9c3ec845e8353 0x27b426f857d19d2 0x61c0d487b71532 0x94c26387b90daa) (w 0x742cb861d049a 0x2c4000809f004e 0x13040b28014813f 0x92c29484e30446))) (q (q (w 0x7404f8581004e 0x155c198854a82cb 0x12f41848015039a 0x18cc261814102ba) (w 0x5762c085e70496 0x23ac39c832b0b6d 0x5743ea80170353 0x9c00e801902ca)) (q (w 0x409980b1013e 0x18bc0d4876e82bb 0x57404986d500b6 0x142c013801d0032) (w 0x4cc15880b1013e 0x9e25d81e50002 0x6469581cf0471 0x9c3d886330bd6)))) (q (q (q (w 0x9c3c08325003a 0x16c4b887aa80b7 0x9c26387a50002 0x130426481488003) (w 0x18cc0a087e5063e 0x9c00e87b10032 0xa4c00a40018002 0x762c08637095a)) (q (w 0x2af2013c3cf10ad 0x3a45a5405b81ba 0x1f2a049c42d08da 0x364376409f96ba) (w 0xfa42934133819a 0x17b40ce82b30bc2 0x131400a414186ee 0xf20aec4bf0293))) (q (q (w 0x1f9c131820d1186 0x120c03a8081014e 0x135426983ef17f2 0xf600c815d15f6) (w 0x6741cf85b300dd 0x12fc00a40a78542 0x9bc5be80a50122 0xfbc204871b00ea)) (q (w 0x57601e84c709aa 0x10a20b2c2c501fd 0x1b1c54a41a98622 0xdbc28941c38d66) (w 0xa642e385cb06c2 0xce45f08441040a 0x134c0e182f50fe2 0xfc435986ef072e))))) (q (q (q (q (w 0x70e3498a0309aa 0x5760ae803d0b2e 0x72632280ab0725 0x63e5be818f0149) (w 0x10ac3d8893b19a9 0x641378075014a 0xfbc20484830e16 0xf40ae84d509a6)) (q (w 0x3374106814a807b 0x22c073819b00ba 0xb140b2813300d2 0x5202ec01900ea) (w 0x2df40c7814b8826 0x2e4c30d415d84de 0x1e8a0e7c2f10662 0x134424181cf07a6))) (q (q (w 0x1fa431d8407032e 0x1e443f584bf02ba 0x4ec38d807500ba 0xa6a02ec4c7099a) (w 0x7961e9819d1356 0x1e63c780790e0d 0xb1407383211451 0x33401041f78032)) (q (w 0xb1403a8b1902ca 0x1de40f28712840f 0x81c38b81cf113a 0x23542f884cf03ee) (w 0x133431d8079058a 0x79609d8483098e 0x227410380690fb9 0xb140f287e70e32)))) (q (q (q (w 0x1a6241813b00f2 0x103c1198cbd0f45 0xc4402686270b6e 0x9e45ba85bb11a2) (w 0x3640b241e594aa 0xb1c146806f0042 0x39e16285f101ce 0x6740cd82070e25)) (q (w 0x5945c881dc83ef 0x25340fb85b300de 0x244431382e30406 0x39c184831b19ba) (w 0x7940348079058a 0x120c242848714aa 0x1a600c813b08b6 0x36409280450041))) (q (q (w 0x21203cc0c3019a 0x3663c78085898a 0xb140b280b70205 0x116c0d4807901b2) (w 0x17403486a90276 0x8cc313405d807a 0xb43214069862e 0x305c2db86630892)) (q (w 0xb60b4827904aa 0x1fc106816102c9 0x4ec3858cdd00ea 0x343a03cc0e70032) (w 0x5743d7889b067e 0x1c2c0268075097e 0x4ec5ba88d10622 0x1ecc0348bd304f2))))))) (q (q (q (q (q (q (w 0x13ac147404d898e 0x173c14e86af0d72 0x2d4055868f0d22 0x53c2b4810d0322) (w 0x43660782790bee 0xf403c804d0f01 0x23ec313403d80ba 0x5ac51c404d8c42)) (q (w 0x6e4286838880bb 0x140c28081510686 0x53e262858280f3 0x150403c85d90c26) (w 0x33e45bd863b0fd6 0x1f7c16a84cd04b6 0xf426387e9080e 0x5862038be480f3))) (q (q (w 0x23c26283471249 0x644878aeb02ee 0x1a8c38b814f02ef 0x1314225419182a2) (w 0x12fc0c888bf03cb 0x2fec0bb4191899a 0x1c4c2a085030a02 0x101c3bd816119f2)) (q (w 0x18ec01e82d50322 0x7920bbc4cd098e 0x17646a18191897e 0x1334263863b02ee) (w 0x30c483417780f2 0x129c45f8abd02a2 0x796112834306be 0x1e2a0c8c55d0321)))) (q (q (q (w 0x1f743f38569080e 0x1e603c803d02ee 0x5de3ef8cc70fad 0x5843e7863b03a9) (w 0x1f520fbc4c7099a 0x1f4a103c7dd198e 0x81c0fb87db198e 0x131c01e807902ee)) (q (w 0x15040a781ac80f3 0x1fa420384cd19f2 0x131c3c88019098e 0x5de03c803d148a) (w 0x6b613b827b1221 0x10742b7844103a5 0x139c12d8cf916f6 0x121c57581a309c6))) (q (q (w 0x101c2f68483090a 0x1334263863b0032 0x1e4042803d1626 0xf40bb8407029a) (w 0x121c0ed81d2829b 0x15bc5898749090a 0x101c273878b19f2 0x5360bb803d029a)) (q (w 0x2bac533819118b9 0x18ec0c8c14f0032 0x1e343f384cd098e 0x1d220a6c079029a) (w 0x6d40ed85c30d4a 0x68e0ac81f511ae 0xf0a0e9c78711d2 0x150460581f78032))))) (q (q (q (q (w 0x1334263863b19f2 0x5dc20381d3080e 0x1e601e8079029a 0x1e43ea89c50345) (w 0x5340bb803d080e 0x1dfc107846480f3 0x6d452484f71402 0x1e43e981590692)) (q (w 0x1e60a68177007a 0x520a6c1db1519 0x4e426281230b36 0x12fc4618321011e) (w 0x1a9c09941778032 0x129c0408419157a 0x131425f8177002a 0x1e44640871b0fd6))) (q (q (w 0x1d220d1c079098e 0x12142b9894d029a 0x744666414d890e 0x1884026832d0b8e) (w 0x2954267814d0c4e 0xcec1f0414d8386 0x4bc2ec83c70432 0x34c18041d18c32)) (q (w 0x74e35986b7150e 0x42c06983010cdd 0x17d4447847b065e 0x13441fe81d30846) (w 0x5a435481c314aa 0x1a9c3f9410b829a 0x74e0408419157a 0xf1c46187f3025d)))) (q (q (q (w 0x14a437f8a8b03da 0x7b600c855709c6 0x1bfa103c1590369 0x11ac2a881ed15f2) (w 0x83e20c86a683db 0x12041a780f50171 0xa3c42b822f0b8e 0x2a340268361073a)) (q (w 0x1bbc54386ab021e 0x1a7c339866b03b6 0x121c24287490d66 0x2e60e184cf14aa) (w 0x191407a810f1b05 0x10f4031864d0ce2 0xe3434c86970696 0x1341ea85770712))) (q (q (w 0x7fc6d8404d951a 0xda42e38313065a 0x76c1c486a51682 0x133c05c804d0882) (w 0x121424381c314aa 0x2e617481ec809b 0x6040df81531529 0x2a1c180848100c6)) (q (w 0x3d652a86b30d6e 0xcbc1c38153037d 0x17d44478a0111ce 0x70c26883fd01ea) (w 0xf4085804d0d52 0x68c03c859708b6 0x18c0c481ba809b 0x5dc0e9801480f3)))))) (q (q (q (q (q (w 0x3d600c84bf098a 0x131407a84a70029 0x54c14a40f5897e 0x1e8c45d830b018a) (w 0x150430d82f119f6 0x101c12d85a5103e 0x120c63387e90fd6 0xe32085c4cd0c76)) (q (w 0x2e2419b8b41099e 0x16ec0e681b30362 0x42c6de831111a2 0x42e24384c708b6) (w 0x4cc65083c7041d 0x5440e886191382 0x15443d1883105e2 0x23c49586ec821f))) (q (q (w 0x16dc66a88130612 0x6458c845b0186 0x7d408787d68267 0x1fac640871b0266) (w 0xac40d78483098e 0x43e01e804d0216 0x70c45784cf1499 0x16ec0a686270366)) (q (w 0x43c6de831111a2 0xf422d810b0b2e 0x42e2438485009a 0x1e8c546832b0529) (w 0x522087c30b061e 0x12fc0878133094e 0x116c38d802d0fd6 0x23e40b48c67098e)))) (q (q (q (w 0x6a2087c2b1035e 0x42c22d810f0d52 0x34f2026c04d007a 0x36f418881cd04aa) (w 0x43e08983ea8217 0x1eac2a081f70f61 0x18ec203816119f2 0x120c3d984cd0f5e)) (q (w 0x3d4640870a8267 0xf402681330f62 0x15c40ef4133898e 0x13409987808293) (w 0x1544271805c8267 0x29a02ec0190542 0x177430c40a78032 0x204c58c8020829b))) (q (q (w 0x104420b801482d3 0x154c20c8d5082ef 0xddc1f4851c8303 0x303c11a41898bda) (w 0x520d1c317045a 0x8020d4c4a30926 0x6446141b18032 0x70e00c82fe8367)) (q (w 0x33720e9c0190cf9 0x6427a41db8032 0x7b600c897683bf 0x3352100c0191821) (w 0x64011420f8032 0x5ee00c817a8047 0x1c22108c01904d9 0x642d342238032))))) (q (q (q (q (w 0x8b600c87f2844b 0xb8a0a1c0190285 0x640ca422f8032 0x656068806e8033) (w 0x1ba053c2c5014d 0x3360838103019a 0x8d625084350449 0xb9a11cc19f07d9)) (q (w 0xd7428382190072 0x2e21b82ef0016 0x16201cc201104d 0x3fa02cc8ad07ce) (w 0x1e5c02d420180de 0xb241ee81e280b7 0xb142f782a1033a 0x86604580d483c7))) (q (q (w 0x37416288810401 0x69e0d38b4e847b 0xd8c02c8a9b08b9 0x926190853280b3) (w 0x242a128c4a5041d 0x16c09482e7042a 0x16e04080dd0946 0xe2094c08f1255)) (q (w 0x8641b34039894a 0x11c413780751806 0x40c0ca8106842b 0x114a083c471058a) (w 0x37423882db044a 0x27f412787d0832b 0x2a345dd8c8c8433 0x3b40328a690c96)))) (q (q (q (w 0x275412d80ef191e 0x201401040ed84f2 0x9e411981a281df 0x8ce02687b28347) (w 0x1f72127c04d0f5d 0x86442b42638de6 0x116c27c82a48433 0x9a62e2827084cb)) (q (w 0x9540348a551a1d 0x9e44548311067e 0x1e9c01e87a484db 0x1f7c26387b884df) (w 0x1f3402687c084e3 0x1e0a13ac0010f66 0x1343d5427b94be 0xa1e02687b08503))) (q (q (w 0xa4e3da84c70f99 0x1e3a14ac2f31b15 0x241ba429d87a2 0xbd40518b6e8553) (w 0xaee27988c08147 0xafe188848f11a1 0xb563eb84c70f6d 0x1fa216bc3f910ad)) (q (w 0x138216fc7bd098e 0xb8e18888d102fa 0x532173c1db1495 0x415242eb85e2) (w 0x60c189838085df 0x43d941838aea 0xb9409b87be85f7 0x12d417ec7bd026f))))))))) (q (q (q (q (q (q (q (q (w 0x111c113870e85ff 0x9542db84bf02ba 0xe241a9805f0e6a 0x2d7413783490716) (w 0xc4417187cb06c6 0x29c3c282930542 0xbfc3e487c30f8a 0xb1406640a785fa)) (q (w 0x87410b81dc82bb 0x1774146861900de 0xb146b482c9060a 0x1efc24f819d0bde) (w 0xb943df807b05ca 0x85e25a807b8f72 0xea41bd8cb502c9 0xb0c2f0806f0b2a))) (q (q (w 0x6740a082b30b66 0x5062638597058a 0x29c0a0826d0f09 0x85c14987c500f6) (w 0x29e2e282a680f7 0x17bc0ce84010841 0x506271826b058a 0x18740a0826d0f05)) (q (w 0x1ec17f85970f72 0x404487be842f 0x12d403d82170f82 0x2aa4174805c8113) (w 0x9b40be87c916ba 0x138c13588d10f96 0x17b411487850526 0x22403d82e50f8a)))) (q (q (q (w 0xc74083878e80bb 0xf6a03dc05d0012 0x116c03d87af03c6 0x692044c05d0162) (w 0x2418887d500d2 0x1b52034c08900ba 0x17422d80898872 0x1a603481078c3a)) (q (w 0xc443ea822b0349 0x1a402e800900f6 0x116c14e4069820e 0x1cc068880480f7) (w 0x11c406e810100de 0xc74058806905f6 0x374290406980ba 0x78c10a80eb079a))) (q (q (w 0x174004831d0796 0xd0c4b3407380d2 0xd9c45b805f0e32 0x34606e85990202) (w 0x9ac03981410fce 0x11c4034800909c6 0x1ce30e805d063a 0x7613284b70039)) (q (w 0x1f9a075c28b0281 0x3ac068801d0012 0x138c135845b003a 0xc7423880690012) (w 0x22200ec07300ba 0x17422d801d0002 0x7602e845b04c6 0x412034c23d0f05))))) (q (q (q (q (w 0x1c1a039c2c5050a 0x3540398c8106ce 0x1a4236842d0a22 0x6c2034c50b003a) (w 0x4440cc80c1043e 0x5c401081e90862 0x1a2039c26b09c6 0xeba034c23d00f6)) (q (w 0xa643f384071afe 0x17e203dc2790536 0x52044c9bf07c6 0x130403a80730472) (w 0x37417887190c62 0x2243f3807b11be 0x139c27187eb0bce 0x74034845b0876))) (q (q (w 0xa6a03ac0090a16 0x9e44318299000e 0x1c64318823080f7 0x142c00e8c810183) (w 0x1ec17884c101ba 0x2403a87eb0faa 0x1d6034843b0a16 0xb7c2038d7f000d)) (q (w 0xa6414d815108d6 0x1e285801d04f2 0x67c00d837917e5 0x1cc0f682ed0816) (w 0x2d7406e84a50f82 0x1a421d800705e2 0x9ac03a83bd02d6 0x1ec034400789c6)))) (q (q (q (w 0xeca039c50b0876 0x12943e0882712e6 0x1cc1788b5d01ba 0x1d400382d5077a) (w 0x1e285801d099a 0x1ce14c81b70535 0x1d638680dd04a1 0x1cc1798c41057d)) (q (w 0x204405188a904aa 0xc4413c843b0a16 0x1eda003c00700d2 0xafc235814504d2) (w 0x342dd829502a2 0x28c4ef825504de 0xa8436a82a50622 0x142c00e84cd0002))) (q (q (w 0x8ac15d400d800e 0x7411f8761032e 0x68c42b40698622 0x101c1d8810d090e) (w 0x1a413787bd005a 0x2ddc4548255111e 0x1b5415283110146 0x133413c8001001a)) (q (w 0xf4003850b003a 0x36285801d000e 0x7c42f0818d0841 0x17bc6b481e30592) (w 0x11cc14e82c5033a 0x742668001001a 0x1c01e80070a16 0x307a003c50b003a)))))) (q (q (q (q (q (w 0xa4141840707fa 0x1fb45c28c81084e 0x9e400382631596 0xb94004869c801b) (w 0x26c16f400d801a 0x101c5ca8afa803b 0xbc4547882705be 0x1c32014c7c10bfa)) (q (w 0x2346408b13003a 0x1a6c26f85cf0d86 0x32c185880b015e 0x2b2c3e0843b056a) (w 0x9e414d88bb0056 0x1c13887bf0052 0x2c7c16f401d801a 0xce409d870d0136))) (q (q (w 0x7417a88bb040a 0x1ed200ec00d0f82 0x36006801d0ffa 0x3400ec23d0539) (w 0x98c272829c801b 0x8f400680070053 0x8bc2d580408057 0x17cc4638617141e)) (q (w 0x139c26f81510b9e 0x1bc0e488310226 0xc05580b50256 0x1c3dc80f31232) (w 0xc4412a8b7704f2 0x37400688d102fa 0x1a0c01587bf094a 0xbcc65486970c9a)))) (q (q (q (w 0x2ddc12a807305e2 0x62c21d83110146 0xac3dc800d04f2 0x912001c01d000e) (w 0x1c00180430052 0xc0218244801b 0xb14071401d800e 0x1c131801d001a)) (q (w 0x25345a08628801b 0x1e8c14a84871712 0x1e9444785b7005a 0x1ee413c818b0146) (w 0x10c00687c10622 0x1ef200ec0070006 0x1ee400e81371136 0x1c02187c10622))) (q (q (w 0x33200ec003001a 0xb1400184cd08e6 0x1ef2014c01d053a 0xa741628137113a) (w 0x1f043dc8029003a 0x1c0018043001a 0x1bc2eb82128007 0x11b406e81010942)) (q (w 0x1e0038003085a 0x36003803d0005 0x1ebc31c84ab027d 0x1e9c237824100e6) (w 0x16dc148401d84f2 0xc12a845b0f62 0xb429f87ee8053 0x1b2c21280ad0bea))))) (q (q (q (q (w 0x137c6698d810c96 0xa400e85b702c6 0xc445bb818b04aa 0x3402e800704f2) (w 0x1e12003c00308b6 0xc0068007096a 0x1c25a8292800f 0x1e001845b001a)) (q (w 0x66c159837303b9 0xb140b286bd196a 0xc003815d08de 0x1c05b8002803b) (w 0x1f242d4870e8053 0xa400e8221041a 0x39c0ae846f03b6 0x116c006805d000e))) (q (q (w 0x11bc0ae401d8006 0xc22d800d0526 0x1c2a001c01d000e 0x1e02003c7810da2) (w 0xc140804d0ff6 0xc0d78608801b 0x354081401d801a 0xc0d7842d0a22)) (q (w 0x2c1404b401d803a 0x7402680070206 0x14e200ec003035e 0x116c00e8275085a) (w 0x234684401d898e 0x4c435c84470a7e 0x7fc0858739084a 0x1a5c3d386cd18ce)))) (q (q (q (w 0x734179809f1712 0x36f43fd8311030a 0xa4c13c80a311a2 0xa6001845b0f0a) (w 0x2a4010837b14b9 0x734654864d182e 0x36f41888b1902fa 0x1e04003827911a2)) (q (w 0x11b40268233001a 0xc0d78029003a 0x2d62006c4c708b6 0x762f8839b0742) (w 0xac4440812d0f41 0x742da84bf0053 0x342f8842d168e 0xae17a82d6803b))) (q (q (w 0xdf43a683a30f41 0xac409988f90e16 0x7dc0e0403d809a 0x27431d83c10496) (w 0x20425380f51ae2 0x22c0358015050e 0x23e404b870b098a 0x13425f8133007a)) (q (w 0x3415884c7003a 0x4941e7801a803b 0x186424184a70037 0x1e542a882f11a6a) (w 0x215444d81830f92 0x1143e581f50f86 0xa201ec003151a 0x12fc21683a1168e))))))) (q (q (q (q (q (q (w 0x49c19940298be2 0x292c2788087026a 0x11a412c85e305ce 0x15402980150e1e) (w 0x12fc00184c50e9a 0xb9a020c1010be2 0x141c3e4817d0aaa 0xdc01a877b037a)) (q (w 0x1c3c03b87c304b2 0x8d466385e30bbe 0xc2f887c50942 0x972021c10100be) (w 0x1c3c3bd87c90a52 0x2bb40f980350f86 0x11a443f83630f42 0x12fc1588003168e))) (q (q (w 0x176080805f0be2 0x1dec28285290f91 0xc401a81e70f86 0x8943d0870f006e) (w 0x10c02e85df086a 0x40401487a70082 0x74001800d0562 0xc12681468063)) (q (w 0xa6c17584f0806b 0x75c3e281ad007a 0x7d43e1855d0a22 0x5400187cb094e) (w 0xde2f884bf098a 0x176c2f1815f03bd 0x1f0c3e584a7006e 0x1e9c26281f5002a)))) (q (q (q (w 0x30c25f80dd196a 0x3400e80310006 0x4040148274803b 0xa6006801d08b6) (w 0xa426380dd0465 0x76263801d0f9a 0xa1c07a8b13049d 0x13409988f90e16)) (q (w 0x74236800d0562 0xc62ae81188053 0x9a01bc00303a2 0x111400a83450846) (w 0xdc24184a70892 0x1f0c17887cb097e 0x9e00187a703ea 0x96438780f50f95))) (q (q (w 0x9c01ec1170672 0xa5422d82751512 0x1f22020c003151a 0x120c05c8445014e) (w 0x1f2c0c180370f8a 0x7d43e182f1004e 0x8ea013c0030f4e 0x96419984810612)) (q (w 0x7bc13b8677027a 0x9c01a829b0f2a 0x9d414a8a8d0082 0x1f12013c00308b6) (w 0x6e43e189e70322 0x1f2431d825b03aa 0x1f2c351870f01ea 0x131c17a82f3052e))))) (q (q (q (q (w 0x31c0628003001a 0x7423680290f4e 0xf601e8002806f 0x1f143bd80b90f91) (w 0x96464280d30f86 0x7fc33b8063027a 0x1e9c001869703de 0x1f2407a870e8083)) (q (w 0xc341998cfb04b2 0xc01a87cb0082 0xd622d8275007a 0x6e413b817d05cd) (w 0x80c0a982530532 0x340138037006a 0x74014800308da 0x129c24a801a804f))) (q (q (w 0x77a00dc0450906 0xb1c16185dd0342 0xc8446a81de806b 0x1f0c3e5801b006a) (w 0x30c07d8cb503ea 0x9d401487a7004e 0x342f8801d08da 0x3625a845b0006)) (q (w 0x225200dc1930005 0x343df862704e6 0x1c3448c84d8803b 0x9e0068009094a) (w 0x1efc00e8197038d 0x3fc34b805f004e 0x1cc06e82f105e6 0x2ddc18886d1030a)))) (q (q (q (w 0x36f43fd80a311a2 0x3413c843b0006 0x1ca44aa8a68803b 0x2da41858a11000a) (w 0xcc6468acb06d6 0x1efc50d801b04c6 0x6e0018279001a 0x302014c00d0111)) (q (w 0x56447586a305e2 0x37426080290faa 0x3421d829d0036 0x743f587e70006) (w 0xc006829d035e 0xa636482568037 0x6c00487c105be 0x3414e81af003a))) (q (q (w 0x7e43be401b8006 0x179c07f805f190a 0x3b450f82630ace 0x743df87eb080e) (w 0x37421d800304b6 0xe441674033801a 0x11c1fb86e7030e 0x54c065830b03de)) (q (w 0x1e8c47588bb039a 0x207c2a083b305e2 0x12942038a1f19f2 0x6c2cb825b0066) (w 0x6bc21d84cd003a 0x6e001800d053a 0x6c00681fd05c9 0xa00dc003035e)))))) (q (q (q (q (q (w 0x544235401d848e 0xc3fd85bb0de6 0x343d28001054a 0x16ea019c00d0daa) (w 0x1ef4019856d02b2 0xa941ed80030f4a 0x6c00686d50002 0x22541ea845c8067)) (q (w 0xc445e986270ff2 0x36f401980a30ff6 0xf6c0008003054a 0xbf2019c00d0036) (w 0x121c10c4035801a 0x223c1d8802d05e6 0x28c1888267039a 0xb9401983db0006))) (q (q (w 0x6c00087c10f4a 0x269c418402d801a 0x32c4002825b0216 0x2c43d98dbd17a6) (w 0xf6c0008003005a 0x16019800d0036 0x2e5420283fb0431 0x2b409e85f30bea)) (q (w 0x20c439c87ff0d72 0x127c34b867b03fe 0xcdc1798b891952 0x96c36a8185039a) (w 0x28c3fd88d10622 0x36f426680330f4a 0xf6c0008005054a 0xb6001800d0036)))) (q (q (q (w 0x1334019c27d0da9 0xf6c002802d001a 0x292002c00d0036 0x16bc2d8870d004e) (w 0x2d4c16e8d29012a 0x176401d83431b32 0x283c69a812f07c2 0x3742a8800313b2)) (q (w 0x220400687bf094a 0x1364124401b800a 0xbc40d981cb0e1a 0xb600682e50006) (w 0x6c5fe803b0571 0x22040168a0f025e 0x187400280dd094a 0x1e943df85510006))) (q (q (w 0x92200dc00d05ca 0x1a8c3868075004e 0x1efc0028881005a 0x56400680030c3a) (w 0x1efc001801b0ada 0x6e00687bd0f4a 0x1ef400d80390f81 0x343d287bf000a)) (q (w 0x9e2a081f68037 0x58467c863b04c6 0xc30e8597000a 0x341728407094a) (w 0x2e6201bc00d0f7e 0xd5c4918457046e 0x95c264808f09b2 0x33e42a082231102))))) (q (q (q (q (w 0x129406e8597080e 0x142fe840d0e1a 0xc3df80370f82 0x24c201cc00d05ca) (w 0xa6414f80250092 0x56448282f1037e 0x1c3401c856d1956 0xb9406e84a5081a)) (q (w 0x1f0412d85fd0b2e 0x343df87a5006e 0x15b200dc01b0006 0x6fc0ac832103be) (w 0xb34002800d0006 0x842a7805f00a6 0x203401f85d50bc6 0x3741e682db16b6))) (q (q (w 0x1efc24c8471000a 0xc006825b0f4a 0x6e00d84cd006a 0x2a2417984030055) (w 0xc09d81cb1406 0x63a012c00d05ca 0x18040f282110b5e 0x213430c80f70bb2)) (q (w 0x10ec0018d3503a2 0x76c094402b8aa2 0xb618281b3005a 0xfac088812101c9) (w 0x244209835903b6 0x34d401584a7070a 0x11cc3f0837d005a 0xbbc000802504be)))) (q (q (q (w 0xae2a8800d0876 0x120c06180230de5 0x15b410381f5198e 0x14012802b04be) (w 0x6c21d800305de 0x7da012c00d0f7e 0x1bcc2a08b130906 0x1ef4203816119f2)) (q (w 0xbbc00180010c76 0x6c21d802505ca 0x96002800d0f7e 0xe12015c77b0005) (w 0xde2ae802d895e 0xe1404086a70459 0xdc69a81d102ee 0x12e424f800d0006))) (q (q (w 0x1a9c01040378876 0x5dc0888123124a 0x76c04784af0272 0x97c01b83050366) (w 0x133401a80050056 0x343df801b0876 0x8ac34b4037804a 0x7d43bf81ff05ea)) (q (w 0x161c0df80490692 0xdc2b68159120a 0x3412d87bf05de 0xd4001801b0876) (w 0x60200dc025099a 0x130412b81a91b32 0x43c0d840258992 0x244209835903b6)))))))) (q (q (q (q (q (w 0x102c3188014806b 0x76c1c18020806f 0x454362807f00fa 0x92401a84cb1102) (w 0x320444087190952 0x3417280dd000a 0xf7a01cc01b0012 0x6c0048039004a)) (q (w 0x1a8a012c00d05ca 0xd201cc00302b2 0x220401b84a90492 0x18c412b800d01ba) (w 0xe438c801d05e2 0x2c400280250faa 0x9606e801b0012 0x1f541b58b1704c5))) (q (q (w 0x19c0a881590716 0x1c642908c5f0d46 0x1f9c06e8003001a 0xd0c24d801b0012) (w 0x9424d8195079a 0x9600d80090fce 0x3417288df0e31 0x138c0d3800a806f)) (q (w 0x2c4c02c82630906 0x12a42cb87eb02c2 0x3417280031102 0x6c0048037000a) (w 0x95c264805a8017 0x24140be88008073 0x5843ea81e104c6 0x12a401c87eb0016)))) (q (q (q (w 0x3417280371102 0x165c00d8009000a 0x25a4001400b8006 0x65201bc3cd0686) (w 0x2c01b87190936 0x2e00d8009004a 0x12dc24b84ad0029 0x47409c40258c6e)) (q (w 0x2d3c02b89b70612 0x25c07b86250422 0x7442f9860111aa 0x43d980030c32) (w 0x1400d80b10016 0x4441a640378aa2 0x23c124813900d6 0x3418281b303b6))) (q (q (w 0x1400580010036 0xd42c5896a8073 0xdc17484330f56 0x320412f837d0072) (w 0x143d7847300b2 0x3400087b305ca 0x6c058800b0f62 0x29cc665894c806b)) (q (w 0x25c03581a6806f 0x292401b86f30046 0x43d9800d0906 0x1400d80b10016) (w 0xca2011c00302b2 0x321446586271872 0x8c2698331065a 0x7402c825f05ea))))) (q (q (q (q (w 0x295401a87a91902 0x14158800d05ca 0x1ec400087b30006 0x6c058800b0f5e) (w 0xbc41e28794803b 0x2e7c069815302ae 0xaa424f82590d46 0x426684390a2e)) (q (w 0x2c4006800b0006 0x10e428b81830036 0x43d98003001a 0x2c400587af0f62) (w 0x8e00e84cd0036 0x29cc51f841b0e79 0x1a8c28b8b8704be 0x8c3d481590872))) (q (q (w 0x1ebc00e84cd0c72 0x1ec40008003001a 0x7600d80b10016 0x101c241802719f1) (w 0x18ec12d81c11626 0x165c001800105ca 0x2c3d8800d003a 0xe002801b0162)) (q (w 0x1ec4154802b0039 0xc00d80b10016 0x10e46488516800b 0xc26680050f52) (w 0x1ecc00687b1003a 0x6c058800b0002 0xc5ae80168007 0x94c0368642800b)))) (q (q (w 0x2cc079804f0cc6 0x22a415e836f04fe 0x15cc0c38c9f0aea 0x5ea005c3110412) (w 0xc0748101094a 0x113465f8618801b 0x11ac37f82a3001a 0xa7400582630a52)) (w 0x20c16885510b2e 0x1400b800901f2 0xd8006 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2089172),(1,53),(2,1761493),(3,64079783703006348376178729),(4,16980287575),(5,4685977454511112249385),(6,132506520821887),(7,139102516609076),(8,626470506440724837014913581108),(9,990910679573217332),(10,14631420108),(11,2064436),(12,1148557009375387700),(15,56628540153873),(16,9798992004),(18,1148550411231887573),(20,140204713058517),(22,1013427578131300556),(23,1819484489316114470),(24,1139541013222318176),(25,963886874932994103),(35,30239120072723),(40,990895284060987444),(48,508962289739964424),(60,56627600588807),(66,1139528915438977040),(73,118211795853364),(76,62127776178221),(80,1139534415144869943),(88,712789),(93,80274080735364),(94,123159665344608),(95,9335137994716412035158),(100,1139536065151549495),(103,32946955209650384962371588),(107,1031441968183820340),(108,118209714241552),(109,1220660),(111,77380587633869427754631340),(112,30830929201459865328386116),(116,14295408692),(119,8412688192238989131908),(120,1148557009375502549),(124,1031441968183803944),(132,2576135918400793430707230954848276),(140,14430077024),(141,53332018831430),(143,414377898183827461),(150,981903480318443653),(152,50583239294995),(155,132505513230422),(161,132506519502888),(164,572019281592967209),(165,1085487370991141009),(166,1139540462862303411),(167,139104328851671),(176,572019281996029993),(179,95118829191208),(180,101165003063441),(182,90718635196456),(183,125905154768936),(185,125905692565556),(186,125905155432500),(188,1026915284114505769),(196,1044962122311327951),(199,8892312542607792283784),(213,584377824689692690899568074804),(216,12483674284),(217,16980091054),(218,55531511914532),(225,12685000756),(226,71637304380335269904613428),(231,77380587498691610012000289),(233,139100905914420),(236,116010758864948),(245,360325357074817042),(249,118757189099653),(253,1130506872912248884),(254,15101239480),(256,101165003063336),(261,9371891850381238632595),(263,1139531663681945745),(264,132503634845841),(277,8523751471),(282,9076834030941080027281),(287,139104327958615),(289,1139532216122646624),(290,139652204838999),(304,319784162389303300),(312,126452293746774),(317,100064014549046),(324,12013690932),(327,12027736550504988786756),(329,123153758814294),(334,14362787894),(336,132506789404712),(337,103916265316404),(341,828760198978109492),(342,846774597487591476),(343,846777893941313576),(352,59380406648917),(357,135252682399796),(360,12416639028),(361,12415565864),(364,33539064520726),(367,131949851967574),(368,441397847418920998),(370,15034138720),(372,9335137995816192155860),(375,14363033726),(379,274751466596843564),(380,102815344263220),(381,14228111444),(385,16980090932),(387,1085494519158644788),(398,15033172055),(414,80273543823400),(424,123709488275508),(429,1499188),(446,14496702597),(458,74357719596926305678991495),(472,69826572312638),(473,9335133494965008302268),(474,8855468597348768489489),(483,14228693133),(488,139102583701558),(492,116560447070262),(493,117661972742198),(498,125354057506916),(506,55531041775623),(517,120410818969748),(535,123709756710964),(537,139103053660244),(551,139649050722388),(563,2287643987311497232388),(565,1139543212379906212),(575,117110270623796),(582,16107044951),(590,56826302378620841930293300),(592,9076834030941080535188),(626,69825901289527),(638,139652339769470),(652,990910679572848773),(669,139647976980564),(679,15101239432),(700,9335043396577402855492),(772,14430150840),(791,125358688600164),(805,222652312633348),(816,828760199582089268),(820,1153060608666992819),(822,53332018872397),(849,2751758353),(852,6510313551),(854,1139529467276443700),(861,14429610036),(864,8412706206641659805748),(871,77380587498732847335899188),(872,572010482681323537),(873,569517405508717460693048934452),(874,16913187028),(888,139103656788055),(894,1013430876733325364),(895,1085497268072390852),(906,120960709206068),(912,1139543212245655604),(913,140754468692020),(920,140754468642868),(922,55531042119757),(923,135252212572212),(925,16980041780),(935,139100570288180),(950,139100570148916),(952,12349145140),(982,69827176546359),(1020,8523505726),(1030,1130524467246309524),(1033,101165003055239),(1041,117107921674292),(1053,8523825207),(1059,1139548159443697773),(1077,508962289739964421),(1079,963872030854643752),(1080,9999908916),(1095,8523571262),(1098,33854018585804027250196524),(1113,3136320334185749331972),(1136,55531511914578),(1140,1026920776303419446),(1148,6510313489),(1150,62128917102660),(1153,55531042111558),(1181,1085481871150817416),(1240,1139540462862303355),(1249,119861197504647),(1252,1144039658134085701),(1253,62128917037073),(1263,8560329651539981877303),(1278,4021840617514677665836),(1280,53332421550148),(1287,1139548160517644476),(1295,62129789739056),(1303,4132561614353581309996),(1322,1040443),(1342,1085481321462112396),(1345,179776191578188),(1355,1139540462862303419),(1358,8412688192243149996164),(1372,463901001410486308),(1373,1139523418284261516),(1374,990904630581035153),(1380,130307430326404),(1420,12349218949),(1428,55531511914516),(1439,62129185644621),(1463,69823015346224),(1466,69822679760918),(1469,62129789599785),(1495,1139548160517439581),(1505,981901280825409620),(1513,8523309111),(1550,279804977871408416812245041188),(1580,463926292795285545),(1590,234199826416320516),(1596,34156250045217882449068076),(1617,69823149563942),(1650,69825901027369),(1651,55528357437448),(1660,62129655382057),(1661,62126568210473),(1684,53330877685777),(1690,139104060399804)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x2400680f10f81 0x360018005002e 0x133430e863b0e61 0xc0c507401b8006) (w 0x1f042fe801d8006 0x101c67c85410036 0x71200dc0090f7a 0x1164001801d0606)) (q (w 0x90c37e8471101a 0x3e4006801b05ca 0x1400b80e90012 0x178c156400d8006) (w 0xc07483030d5a 0x1294406801c8047 0x3e200ec00301d2 0xc0a140278006))) (q (q (w 0xd600188228057 0x11c41a880250f81 0xc06b40258006 0xc16881fc806f) (w 0xc24d80128073 0xc5d781aa8027 0xf600182d28077 0xf40b7874f002d)) (q (w 0x2c3d5403f8006 0xc00b40418f66 0xa8c4d887ac8087 0xba4008846b0ace) (w 0x165c3d98041008b 0x106001800d0aa2 0x36c181814d0559 0x1b4a024c0030906)))) (q (q (q (w 0x19a411a85af01fa 0x6ac15682110bae 0x154406d830305f2 0x1262a880490006) (w 0x83c55e814b1275 0x136001830301b6 0x1ac02684a71385 0x1aec02481750042)) (q (w 0x2c38983031a6a 0xc36885510b2e 0xc0068551008a 0xf1c53e8014808b) (w 0x17840a68507094e 0x34d417c82ad0422 0x154400680db0606 0x12600f871b0006))) (q (q (w 0x4c42418d350099 0x17c032864b008e 0x2ae403c81bb005e 0x1c6c02481510546) (w 0xc2a88187003e 0xbe54b81b0803f 0x11ac18385850546 0x154400682e90022)) (q (w 0x7c13840478006 0x7e0238041008a 0x3f447c818f0e0d 0x12842d884830b5e) (w 0x178c334814d0076 0x34d415685d70bba 0x11c2a880db0606 0xee001800d0f02))))) (q (q (q (q (w 0xec0a886a30109 0x401f8043003e 0xc3a7401f801a 0x17c00187708077) (w 0x5a2020c1870376 0x1b4438986bb01b6 0x106001804104e2 0x442c281d3005d)) (q (w 0x5440b9804105d2 0x3402185510076 0x1db40b4402f8006 0x1a8c383800301b6) (w 0xbc3c7803b02a2 0x4ba00fc03f003e 0xba418186ff078e 0x1ee406d80430aa2))) (q (q (w 0x1e0c00087c10016 0x165c01f800d003e 0x53c0e7401f8006 0x101c12d8cfb066e) (w 0xbe00683110f5e 0x2af427d81890029 0xc0c06d83b30d9e 0x53c00184e30e46)) (q (w 0x18ec00587170fb6 0x1b4402184cd0002 0x10601f801f001a 0xb6408f82610211) (w 0x27f417b84830236 0x52467c8099039e 0x116001825b080e 0x11e67d83b1066e)))) (q (q (q (w 0x223c273804104b6 0x18ec021802f0622 0x7c0068001099a 0x53c1d9402f807e) (w 0x1504020c0030606 0xbc3f4840719f2 0x10c00684cd0002 0x11a017c03f003e)) (q (w 0x1ef4188825b111e 0x10c01782ef0f4a 0x431d803f09ce 0xbe266801f001a) (w 0x33e42a08041002d 0xbc01b878d080e 0xc00f803f099a 0x33944ef86f0803f))) (q (q (w 0x339437885290622 0xf6c22d800d0daa 0xac122845b001a 0xae00f800d0002) (w 0x116c006874f0da9 0xbe00182d302de 0x2f4c203809905ed 0x96c651817f16de)) (q (w 0x3418886d5047e 0xf64122800308b6 0x400f802b005e 0x1c8400b401f801a) (w 0x7c3d380178006 0xae00687af001a 0xab2017c0030555 0xc07440378006)))))) (q (q (q (q (q (w 0x1260018288808f 0x21c2027c0030605 0xc43740538006 0x16600181c280af) (w 0x1aea02dc0030cc1 0xc24e405d8006 0x19e00186c080cb 0x1c52034c00305ed)) (q (w 0xc398406d8006 0x1ce0018c6c80df 0x1db203ac0030e75 0xc23f40778006) (w 0x1ee00181d880f3 0x10ba007c003001d 0xc168407d8006 0x20600180da80ff))) (q (q (w 0x7ea041c00303d5 0xc0b640858006 0x226001835a810f 0x1cda045c00302cd) (w 0xc008408d8006 0x23e00182ae8023 0x14200cc0030031 0xc04940518006)) (q (w 0xe00182ca8123 0xfc01580b10015 0x6425a87cc8017 0x10c00f80b1026e) (w 0x2c16f800b0056 0x2ea005c02b0162 0x174040810106fa 0x188c0d989b08033)))) (q (q (q (w 0x4417485670b0a 0xc44021800d0aa2 0x1f24172831d0526 0x2e005801f0f8a) (w 0x10c05884b5017d 0x1ef2008c02b0016 0xac00580b1096a 0x5c3c6400b8022)) (q (w 0x2e005801f0f0a 0x2c2cb80310081 0x3405e801f0086 0x5e25a8011803e) (w 0xae1f9856f16f5 0xca018c0490041 0x9c019c01f001a 0x12e40164027802e))) (q (q (w 0x165c1da870d157a 0x33ec17886d5093e 0xc44013800b0102 0x2e00680170022) (w 0x2e00580170065 0xa4a008c0010f81 0x2c25a8027863a 0x3400582ef003e)) (q (w 0x2c00b83da8017 0x2b22005c089001a 0x8c00e84590a32 0x3600584a5008e) (w 0x12fc2198abd1785 0x131402987b1009e 0x3fa003c007002f 0x204043801d867a))))) (q (q (q (q (w 0x7e01e803b00ba 0x1e00280070f62 0x129420580fd0099 0x1c34021804f001a) (w 0x11c3de80570da2 0x3400787be801b 0x1e00387830f4a 0x1e9c3da80910231)) (q (w 0x1e0448007001b 0xc444e580170e15 0x1600380050f02 0x143d2806f0085) (w 0x1c30e85970c76 0x1892002c089001a 0x10a003c4830af2 0x7c3c7400d803e))) (q (q (w 0x131455d8014801f 0x20402784bf07ca 0x13200bc00b0e22 0x20a00ac015094e) (w 0x55451784250e6a 0xb044708b290d52 0x13c1a48007036a 0x10c00b8311111e)) (q (w 0x1e00680050da2 0x2c4748d2901b1 0x1e002800d000e 0x544241884709ed) (w 0x13c01d8065010a 0x15e441d40178102 0x1ca00fc3490906 0x56c5ba82b707ea)))) (q (q (q (w 0x110c22481b50b9a 0x10c1a4804f003e 0x2c3e1801f8622 0x1c011c785001a) (w 0x2ac0414007800a 0x240c02580cf08ce 0x21ac1a48cf90132 0x10c022840700c2)) (q (w 0x3412d8cfb066e 0xec430e85970c76 0x14188888f000e 0xa3c2a18a82801b) (w 0x101c015816119f2 0x1e1c00788e91402 0x2c0028007001a 0x37a003c0050046))) (q (q (w 0xf401d80850116 0x36005804f0102 0x82003c089000d 0x2c6403d88130416) (w 0x234001807f0102 0x23c00e40038be2 0x20401e804f00ee 0x1eda007c43b0daa)) (q (w 0x1c002800f003e 0x2243c140058016 0x19b2002c007000a 0x13940024007967e) (w 0xc4415089de801f 0x3c00480050f56 0x8fc00280b10086 0xa7200ec0050086))))))) (q (q (q (q (q (w 0x10c22d801f80ea 0x10a00ec01d000a 0x339a004c0050012 0xd94080889500be) (w 0x1fe40bf845d08e6 0x3c1888ca30c4e 0x18bc52a807507a2 0x2400e845b0daa)) (q (w 0x2c4029800b000a 0x16c0bc400f800a 0x5540348cfa803b 0x223c2e18c1d001a) (w 0x8ac1d88a551076 0x2436a87a90622 0x3c2cb863b08b6 0x2c00280b10c3a))) (q (q (w 0x24044829c8013 0x12d4002c00508b6 0x116c05080428013 0x116c021801f000a) (w 0xdc10d8178801b 0x2c023812f00a2 0xba007c0670bc6 0x13da00ec00b003a)) (q (w 0x32200fc1550a8a 0x10c00280090016 0x2425a87828013 0x340218075000a) (w 0x20401a8200800b 0x1f0430482fa8013 0x5a006c005007a 0xf43eb800d1392)))) (q (q (q (w 0x143f5800b000a 0xf400482fa801b 0x3600680b1000a 0x34000803d0011) (w 0x23e40f9871a8013 0x11b40368a9d0906 0x360058005085a 0x14ec00287cd09fa)) (q (w 0xa40214017800a 0x1ac018801c8043 0x7600480fd00e2 0x3bc54e80550729) (w 0x8400b40238016 0x24005800e802f 0x1400b82fa801f 0x123400282de802f))) (q (q (w 0x140124017802e 0x1614011854e8043 0x175425c8059025a 0x11c424d8013001e) (w 0x1f5c62c87df00fa 0x840058009000a 0x5c3d9853b0f22 0x3e00b84bb000a)) (q (w 0x143d9844f00f1 0x3e00b800f0976 0x3c00284bb0fd1 0x3400d400f802e) (w 0x9c00785970a76 0x6a006c0050012 0x165c0218009098e 0x10c0078027001a))))) (q (q (q (w 0x3600282fb000a 0x12d400580c90539 0x32007c00d0086 0x1400782fb0072) (w 0x52007c43b001b 0x10c00e84bf098a 0x2724694871b0102 0x2c004800d000a)) (q (w 0x2724694871b0032 0x24006800b000a 0x61c1708c788027 0xf5407088b309be) (w 0x23f400f8a1f00c6 0x184203800710d6 0x9ec00987e904b6 0x1f5c4e48a010162))) (q (w 0x2c002800d0012 0x2724694871b0006 0x3405880110526 0x2c0048005001e) (w 0x2c425a80108007 0xc007800d000a 0xf0002 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  intro h14 h15 h28 h32 h33 h36 h44 h52 h53 h58 h59 h60 h62 h64 h75 h76 h78 h79 h96 h100 h111 h122 h188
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
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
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
  have u47 := (R u111 Z2382 111)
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
  have u150 := (R Z3528 u207 207)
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
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 (R Z1075 u69 69) 85),Z2025,(R u121 Z3138 121)⟩,⟨(R u78 Z288 78),(R u57 Z1251 57),(R u101 Z2320 101),Z3489⟩,⟨(R (R u76 (R Z613 u75 75) 76) u80 80),Z1544,(R Z2588 u122 122),Z3899⟩,⟨Z942,(R u36 Z1819 36),Z2837,Z4054⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1112 85),(R u57 Z2067 57),(R (R (R (R Z3232 u47 47) u59 59) u64 64) u191 191)⟩,⟨Z402,Z1322,Z2372,Z3560⟩,⟨(R u78 Z704 78),(R u79 Z1596 79),Z2643,Z3983⟩,⟨Z979,(R u101 Z1894 101),(R (R (R Z2881 u52 52) u64 64) u184 184),(R Z4100 u62 62)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1168 85),Z2135,Z3318⟩,⟨(R Z455 u75 75),Z1372,(R u111 (R u79 Z2424 79) 111),Z3694⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1704 65) 101),Z2753,Z4006⟩,⟨Z1016,(R u101 Z1934 101),Z2911,Z4132⟩⟩,⟨⟨(R u36 Z148 36),Z1205,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3422⟩,⟨(R u76 Z500 76),(R u21 Z1462 21),(R (R Z2511 u33 33) u53 53),Z3814⟩,⟨Z904,(R Z1761 u100 100),Z2799,Z4029⟩,⟨Z1038,(R u101 Z1987 101),(R u121 Z2943 121),Z4155⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),(R u21 Z1080 21),(R u36 Z2029 36),Z3188⟩,⟨(R Z296 u69 69),(R u121 Z1271 121),(R (R Z2353 u14 14) u62 62),Z3498⟩,⟨(R (R u76 Z617 76) u80 80),Z1553,(R Z2593 u122 122),Z3905⟩,⟨Z946,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2841,Z4058⟩⟩,⟨⟨(R u1 Z39 1),(R u21 Z1133 21),(R u57 Z2080 57),(R (R (R Z3237 u47 47) u59 59) u191 191)⟩,⟨Z406,(R Z1337 u122 122),Z2376,Z3635⟩,⟨(R (R u78 Z719 78) u80 80),(R Z1601 u96 96),Z2674,Z3990⟩,⟨Z983,(R u101 (R Z1904 u69 69) 101),Z2893,Z4116⟩⟩,⟨⟨(R u1 Z91 1),Z1180,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3323⟩,⟨(R (R Z480 u12 12) u14 14),(R Z1391 u75 75),(R u111 (R u79 Z2428 79) 111),Z3746⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1726 36),(R (R Z2774 u53 53) u62 62),(R Z4013 u62 62)⟩,⟨Z1022,(R u101 Z1939 101),(R u57 Z2926 57),Z4137⟩⟩,⟨⟨(R Z162 u12 12),Z1220,(R Z2220 u75 75),Z3428⟩,⟨(R u78 Z504 78),(R u85 Z1488 85),Z2548,Z3821⟩,⟨Z921,(R u36 Z1772 36),Z2811,Z4034⟩,⟨(R u21 Z1044 21),(R u111 (R u101 Z1998 101) 111),(R u121 Z3037 121),Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1102 u150 150),Z2046,Z3204⟩,⟨(R u79 Z335 79),Z1288,Z2361,Z3506⟩,⟨(R u79 (R u78 Z645 78) 79),(R u32 Z1560 32),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3910⟩,⟨Z959,(R u37 Z1873 37),Z2851,Z4064⟩⟩,⟨⟨(R u65 Z62 65),(R u21 Z1143 21),(R u121 Z2100 121),Z3259⟩,⟨(R u1 Z417 1),Z1341,(R u111 Z2413 111),Z3651⟩,⟨(R u79 Z764 79),(R u32 Z1620 32),(R (R Z2694 u100 100) u124 124),Z3997⟩,⟨Z990,(R u37 Z1908 37),Z2903,(R Z4122 u62 62)⟩⟩,⟨⟨(R u1 Z104 1),(R u32 Z1191 32),(R Z2164 u122 122),Z3328⟩,⟨(R u76 Z489 76),(R u76 Z1423 76),(R (R (R (R Z2456 u44 44) u47 47) u64 64) u176 176),Z3765⟩,⟨Z883,Z1730,Z2790,Z4017⟩,⟨Z1026,(R u37 Z1959 37),(R u121 Z2935 121),Z4143⟩⟩,⟨⟨(R u76 Z178 76),(R Z1229 u96 96),(R u76 Z2262 76),Z3447⟩,⟨(R (R Z533 u12 12) u15 15),Z1500,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3825⟩,⟨Z925,Z1782,Z2815,Z4041⟩,⟨(R u85 Z1060 85),(R u36 Z2016 36),(R u121 Z3041 121),(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1107 85),Z2053,(R Z3209 u122 122)⟩,⟨Z353,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2367,Z3524⟩,⟨(R u78 Z654 78),(R Z1579 u15 15),Z2630,(R Z3916 u62 62)⟩,⟨Z969,(R u101 Z1889 101),Z2862,Z4088⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1157 85),Z2112,Z3304⟩,⟨(R Z429 u137 137),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u111 (R u79 Z2417 79) 111),Z3666⟩,⟨(R (R u79 (R Z771 u75 75) 79) u80 80),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R u101 (R u85 Z2736 85) 101),Z4001⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1914 37),Z2907,Z4126⟩⟩,⟨⟨(R u65 Z127 65),(R u32 Z1199 32),(R Z2169 u122 122),Z3412⟩,⟨(R u78 (R u76 Z496 76) 78),(R u21 Z1449 21),(R u111 Z2467 111),Z3774⟩,⟨Z898,Z1756,Z2794,Z4024⟩,⟨Z1034,(R u37 Z1974 37),(R u121 Z2939 121),Z4149⟩⟩,⟨⟨(R (R Z268 u5 5) u14 14),(R u57 Z1239 57),(R u37 Z2284 37),Z3471⟩,⟨(R u76 Z606 76),(R u78 Z1532 78),Z2579,Z3868⟩,⟨Z932,Z1810,(R Z2827 u53 53),Z4046⟩,⟨(R u85 Z1066 85),Z2020,(R u57 Z3124 57),(R u85 Z1066 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1076,Z2026,(R u121 Z3144 121)⟩,⟨Z289,Z1256,Z2329,Z3491⟩,⟨(R (R u76 (R Z614 u75 75) 76) u80 80),(R u78 Z1545 78),(R Z2589 u122 122),Z3900⟩,⟨Z943,(R u36 Z1822 36),Z2838,Z4055⟩⟩,⟨⟨Z35,Z1129,(R u57 Z2070 57),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z403 u80 80),Z1325,(R u78 Z2373 78),Z3598⟩,⟨(R u78 Z705 78),Z1597,Z2644,Z3984⟩,⟨Z980,(R u101 Z1896 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4102⟩⟩,⟨⟨Z87,(R u85 Z1169 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3319⟩,⟨Z459,(R Z1388 u75 75),(R u111 Z2425 111),Z3703⟩,⟨(R u21 (R u1 Z842 1) 21),Z1712,Z2765,Z4008⟩,⟨Z1019,(R u101 Z1936 101),(R u57 Z2923 57),Z4133⟩⟩,⟨⟨(R u36 Z151 36),Z1214,(R (R (R (R Z2195 u44 44) u47 47) u59 59) u171 171),Z3424⟩,⟨(R u76 Z501 76),(R Z1470 u157 157),(R u121 Z2516 121),Z3816⟩,⟨Z906,Z1765,Z2802,Z4030⟩,⟨Z1039,(R u111 (R u101 Z1995 101) 111),(R u121 Z2944 121),(R Z4159 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u21 Z1081 21),(R u36 Z2030 36),Z3193⟩,⟨(R u79 Z331 79),(R u121 Z1274 121),(R (R Z2354 u14 14) u62 62),Z3500⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u32 Z1554 32),Z2594,Z3907⟩,⟨Z954,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2842,Z4060⟩⟩,⟨⟨(R u1 Z43 1),(R u21 Z1140 21),(R Z2086 u33 33),(R u111 Z3245 111)⟩,⟨(R u1 Z408 1),(R Z1338 u122 122),(R u111 Z2409 111),Z3644⟩,⟨(R (R u78 Z720 78) u80 80),(R u32 Z1608 32),Z2677,Z3992⟩,⟨Z984,Z1905,Z2896,Z4117⟩⟩,⟨⟨(R u1 Z92 1),Z1182,Z2152,Z3325⟩,⟨(R (R Z481 u12 12) u14 14),(R Z1392 u75 75),(R u111 Z2429 111),Z3747⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1727 36),(R (R Z2775 u53 53) u62 62),(R Z4014 u62 62)⟩,⟨Z1023,(R u101 Z1941 101),(R u57 Z2927 57),(R Z4139 u62 62)⟩⟩,⟨⟨(R u76 Z172 76),Z1221,Z2250,Z3430⟩,⟨Z505,(R u85 Z1490 85),Z2551,Z3822⟩,⟨Z922,(R u36 Z1773 36),Z2812,Z4037⟩,⟨(R u21 Z1046 21),(R u111 (R u101 Z1999 101) 111),(R u121 Z3038 121),(R Z4167 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1103 85),Z2047,(R Z3205 u122 122)⟩,⟨(R u79 Z343 79),Z1293,(R u78 Z2362 78),Z3517⟩,⟨(R u79 (R u78 Z647 78) 79),(R u32 Z1562 32),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3911⟩,⟨Z962,(R u37 Z1875 37),Z2855,Z4082⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1144 21),(R u121 Z2102 121),Z3292⟩,⟨(R u1 Z420 1),Z1355,(R u111 Z2414 111),Z3661⟩,⟨(R u111 (R u79 Z765 79) 111),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R Z2697 u100 100) u124 124),Z3998⟩,⟨Z992,(R u37 Z1910 37),Z2904,Z4123⟩⟩,⟨⟨(R u65 Z117 65),(R u32 Z1193 32),(R Z2166 u122 122),Z3352⟩,⟨(R u78 Z491 78),(R u76 Z1428 76),(R (R (R (R Z2458 u44 44) u47 47) u64 64) u176 176),Z3767⟩,⟨Z894,Z1732,Z2791,Z4018⟩,⟨Z1027,(R u37 Z1961 37),(R u121 Z2936 121),Z4144⟩⟩,⟨⟨(R u76 Z181 76),(R Z1230 u96 96),(R (R Z2270 u100 100) u124 124),Z3449⟩,⟨(R (R Z534 u12 12) u15 15),(R u32 Z1501 32),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3854⟩,⟨Z927,Z1785,Z2823,Z4042⟩,⟨(R u85 Z1062 85),(R u36 Z2017 36),Z3105,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1108 85),Z2057,(R Z3210 u122 122)⟩,⟨Z389,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u78 Z2368 78),Z3525⟩,⟨(R u79 Z656 79),(R u79 Z1591 79),Z2639,Z3917⟩,⟨Z970,(R u101 Z1890 101),Z2869,Z4090⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1159 85),Z2117,(R (R Z3315 u96 96) u124 124)⟩,⟨(R u65 Z440 65),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u111 (R u79 Z2418 79) 111),Z3668⟩,⟨(R u32 Z797 32),(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2742 85) 101),Z4002⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R Z1931 u166 166),Z2908,Z4128⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1200 32),Z2170,Z3415⟩,⟨(R u78 (R u76 Z497 76) 78),(R u21 Z1452 21),(R Z2487 u80 80),Z3810⟩,⟨Z899,Z1757,Z2795,Z4025⟩,⟨Z1035,(R (R Z1983 u47 47) u167 167),(R u121 Z2940 121),Z4150⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),(R u57 Z1242 57),(R (R Z2299 u47 47) u173 173),Z3473⟩,⟨(R u76 Z607 76),Z1533,Z2580,Z3871⟩,⟨Z934,Z1811,(R Z2829 u53 53),(R Z4048 u62 62)⟩,⟨(R u85 Z1068 85),Z2021,(R (R Z3129 u53 53) u62 62),(R u85 Z1068 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u21 Z1077 21),Z2027,(R u121 Z3150 121)⟩,⟨(R u78 Z290 78),(R u121 Z1265 121),Z2330,Z3495⟩,⟨(R u76 (R Z615 u75 75) 76),(R u78 Z1546 78),(R Z2591 u122 122),Z3901⟩,⟨Z944,(R u36 Z1825 36),Z2839,Z4056⟩⟩,⟨⟨(R u1 Z37 1),(R u21 Z1130 21),(R u57 Z2074 57),(R (R (R (R Z3234 u47 47) u59 59) u64 64) u191 191)⟩,⟨(R Z404 u80 80),Z1328,(R u78 Z2374 78),Z3612⟩,⟨(R u78 Z707 78),(R u79 Z1598 79),Z2645,Z3985⟩,⟨Z981,(R u101 Z1898 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4114⟩⟩,⟨⟨Z88,(R u85 Z1170 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3321⟩,⟨Z469,Z1389,(R u111 (R u79 Z2426 79) 111),Z3742⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1723 36),Z2766,Z4009⟩,⟨Z1020,(R u101 Z1937 101),(R u57 Z2924 57),Z4134⟩⟩,⟨⟨(R u36 Z157 36),Z1215,Z2198,Z3425⟩,⟨(R u78 Z502 78),(R u85 Z1475 85),Z2537,Z3817⟩,⟨Z908,(R u36 Z1770 36),Z2803,(R Z4032 u62 62)⟩,⟨Z1040,(R u101 Z1996 101),(R (R u121 Z2945 121) u122 122),Z4161⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u21 Z1083 21),Z2031,Z3199⟩,⟨Z332,(R u121 Z1277 121),Z2356,Z3501⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u32 Z1557 32),Z2613,Z3908⟩,⟨Z956,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2849,Z4061⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1141 21),(R u121 Z2093 121),(R u111 Z3247 111)⟩,⟨(R u1 Z414 1),(R Z1339 u122 122),(R u111 Z2411 111),Z3645⟩,⟨(R (R u78 Z721 78) u80 80),(R u32 Z1609 32),Z2680,Z3995⟩,⟨Z985,(R u37 Z1906 37),Z2899,Z4119⟩⟩,⟨⟨(R u1 Z102 1),(R u32 Z1187 32),Z2154,Z3326⟩,⟨(R u78 (R u76 Z486 76) 78),(R Z1393 u75 75),Z2435,Z3749⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1728 36),(R (R Z2777 u53 53) u62 62),Z4015⟩,⟨Z1024,Z1957,(R u57 Z2928 57),Z4140⟩⟩,⟨⟨Z173,Z1224,(R u76 Z2253 76),Z3441⟩,⟨Z528,(R u85 Z1493 85),Z2560,Z3823⟩,⟨Z923,(R u36 Z1774 36),Z2813,Z4039⟩,⟨(R u21 Z1053 21),(R u101 Z2000 101),(R u121 Z3039 121),(R u21 Z1053 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1104 85),Z2051,(R Z3206 u122 122)⟩,⟨(R u79 Z344 79),Z1296,(R u78 Z2365 78),Z3519⟩,⟨(R u79 (R u78 Z648 78) 79),Z1566,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3913⟩,⟨Z967,(R u37 Z1879 37),Z2856,Z4084⟩⟩,⟨⟨(R u65 Z64 65),(R Z1154 u151 151),(R u121 Z2106 121),Z3293⟩,⟨(R u1 Z421 1),Z1358,(R u111 (R u79 Z2415 79) 111),Z3663⟩,⟨(R u111 (R u79 Z766 79) 111),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R (R Z2698 u100 100) u124 124),Z3999⟩,⟨Z995,(R u37 Z1911 37),Z2905,Z4124⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1196 32),(R Z2167 u122 122),Z3372⟩,⟨(R u78 Z492 78),(R u76 Z1434 76),(R (R (R (R Z2460 u44 44) u47 47) u64 64) u176 176),Z3769⟩,⟨Z896,(R Z1737 u33 33),Z2792,Z4021⟩,⟨Z1032,(R u37 Z1970 37),(R u121 Z2937 121),(R Z4146 u62 62)⟩⟩,⟨⟨(R u76 Z184 76),(R Z1232 u96 96),Z2276,Z3469⟩,⟨(R (R Z537 u12 12) u15 15),(R u32 Z1511 32),(R (R Z2566 u58 58) u178 178),Z3865⟩,⟨Z929,(R Z1791 u33 33),Z2824,Z4043⟩,⟨(R u85 Z1064 85),(R u36 Z2018 36),(R u57 Z3117 57),(R u85 Z1064 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1109 85),(R Z2058 u100 100),Z3211⟩,⟨(R Z400 u80 80),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2369,Z3546⟩,⟨(R u78 Z702 78),Z1592,Z2641,Z3981⟩,⟨Z971,(R u101 Z1891 101),Z2875,Z4094⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1166 85),Z2122,(R (R Z3316 u96 96) u124 124)⟩,⟨(R u65 Z441 65),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u111 Z2420 111),Z3670⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2745 85) 101),Z4003⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1932 101),Z2909,Z4129⟩⟩,⟨⟨(R Z139 u75 75),Z1201,(R (R (R (R Z2191 u44 44) u47 47) u59 59) u171 171),Z3418⟩,⟨(R u78 (R u76 Z498 76) 78),(R u21 Z1456 21),Z2488,Z3811⟩,⟨Z901,Z1758,Z2796,Z4026⟩,⟨Z1036,(R u101 Z1985 101),(R u121 Z2941 121),(R Z4152 u62 62)⟩⟩,⟨⟨(R u78 Z284 78),(R u57 Z1245 57),(R u111 (R u101 Z2304 101) 111),Z3475⟩,⟨(R u76 Z611 76),(R u78 Z1536 78),Z2583,Z3872⟩,⟨Z936,(R Z1813 u100 100),(R Z2830 u53 53),Z4049⟩,⟨(R u85 Z1069 85),(R u36 Z2022 36),(R u121 Z3132 121),(R u85 Z1069 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1078 21),(R u36 Z2028 36),Z3186⟩,⟨(R u78 Z293 78),(R u121 Z1268 121),Z2340,Z3496⟩,⟨(R (R u76 (R Z616 u75 75) 76) u80 80),(R Z1548 u96 96),(R Z2592 u122 122),Z3902⟩,⟨Z945,(R u36 Z1831 36),Z2840,Z4057⟩⟩,⟨⟨(R u1 Z38 1),(R u21 Z1131 21),(R u57 Z2076 57),(R (R (R (R Z3236 u47 47) u59 59) u64 64) u191 191)⟩,⟨(R Z405 u80 80),(R Z1336 u122 122),(R u78 Z2375 78),Z3613⟩,⟨(R (R u78 Z718 78) u80 80),(R u79 Z1599 79),Z2646,Z3986⟩,⟨Z982,(R u101 Z1901 101),Z2890,Z4115⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1171 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3322⟩,⟨Z479,(R Z1390 u75 75),(R u111 (R u79 Z2427 79) 111),Z3743⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1724 36),Z2769,Z4010⟩,⟨Z1021,(R u101 Z1938 101),(R u57 Z2925 57),Z4136⟩⟩,⟨⟨(R u36 Z160 36),Z1218,(R u111 Z2201 111),Z3427⟩,⟨(R u78 Z503 78),(R u85 Z1481 85),Z2541,Z3820⟩,⟨Z920,(R u36 Z1771 36),Z2806,Z4033⟩,⟨Z1041,(R u101 Z1997 101),(R u121 Z3036 121),(R Z4163 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1085 21),Z2035,Z3200⟩,⟨(R u79 Z334 79),(R u121 Z1280 121),Z2358,Z3505⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u32 Z1558 32),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3909⟩,⟨Z957,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2850,(R Z4063 u62 62)⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1142 21),(R u121 Z2096 121),Z3252⟩,⟨(R u1 Z415 1),(R Z1340 u122 122),(R u111 (R u79 Z2412 79) 111),Z3649⟩,⟨(R (R u78 Z723 78) u80 80),(R u32 Z1614 32),Z2686,Z3996⟩,⟨Z989,(R u37 Z1907 37),Z2902,Z4120⟩⟩,⟨⟨(R u1 Z103 1),Z1189,Z2158,Z3327⟩,⟨(R u76 Z488 76),Z1422,Z2450,Z3756⟩,⟨(R u85 (R u65 Z875 65) 85),Z1729,(R (R Z2778 u53 53) u62 62),Z4016⟩,⟨Z1025,Z1958,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4141⟩⟩,⟨⟨(R u76 Z175 76),Z1227,(R u76 Z2256 76),Z3445⟩,⟨Z532,Z1496,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3824⟩,⟨Z924,(R u36 Z1775 36),Z2814,Z4040⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),Z2011,(R u121 Z3040 121),(R (R u21 (R Z1059 u5 5) 21) u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1106 85),Z2052,(R Z3207 u122 122)⟩,⟨(R u79 Z346 79),Z1305,Z2366,Z3521⟩,⟨(R u78 Z650 78),Z1571,Z2625,Z3914⟩,⟨Z968,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2859,Z4086⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1156 85),(R u121 Z2109 121),Z3298⟩,⟨(R u1 Z423 1),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u111 Z2416 111),Z3665⟩,⟨(R u111 (R u79 Z770 79) 111),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R (R Z2699 u100 100) u124 124),Z4000⟩,⟨Z1001,(R u37 Z1913 37),Z2906,Z4125⟩⟩,⟨⟨(R u65 Z126 65),(R u32 Z1197 32),(R Z2168 u122 122),Z3373⟩,⟨Z495,(R (R Z1442 u96 96) u124 124),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3773⟩,⟨Z897,Z1755,Z2793,Z4023⟩,⟨Z1033,(R u37 Z1971 37),(R u121 Z2938 121),Z4147⟩⟩,⟨⟨(R Z190 u100 100),Z1235,(R u37 Z2281 37),Z3470⟩,⟨(R u76 Z605 76),(R (R Z1525 u14 14) u62 62),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3866⟩,⟨Z930,Z1808,Z2826,Z4045⟩,⟨(R u85 Z1065 85),Z2019,(R u57 Z3118 57),(R u85 Z1065 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1111 85),Z2064,Z3226⟩,⟨(R Z401 u80 80),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u78 Z2371 78),Z3555⟩,⟨(R u78 Z703 78),(R u79 Z1595 79),Z2642,Z3982⟩,⟨Z972,(R u101 Z1892 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4096⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1167 85),Z2124,Z3317⟩,⟨(R u65 Z450 65),Z1369,(R u111 (R u79 Z2421 79) 111),Z3690⟩,⟨Z830,(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2746 85) 101),Z4004⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1933 101),Z2910,(R Z4131 u62 62)⟩⟩,⟨⟨Z141,(R u32 Z1202 32),(R (R (R (R Z2193 u44 44) u47 47) u59 59) u171 171),Z3420⟩,⟨(R u76 Z499 76),(R u21 Z1458 21),(R u57 Z2490 57),Z3813⟩,⟨Z903,(R Z1760 u100 100),Z2797,Z4027⟩,⟨Z1037,(R u111 (R u101 Z1986 101) 111),(R u121 Z2942 121),Z4153⟩⟩,⟨⟨(R u78 Z287 78),(R u57 Z1248 57),(R u111 (R u101 Z2317 101) 111),Z3488⟩,⟨(R (R u76 (R Z612 u75 75) 76) u80 80),(R u78 Z1543 78),Z2586,Z3898⟩,⟨Z941,(R Z1814 u100 100),(R Z2832 u53 53),Z4052⟩,⟨(R u85 Z1073 85),(R u36 Z2023 36),(R u121 Z3137 121),(R u85 Z1073 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
