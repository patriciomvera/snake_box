import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (lf 57349) (lf 128105521225897) (lf 62128917192783) (lf 2007267)) (node (lf 95117487743109) (lf 62125695672337) (lf 999917878962176198) (lf 3293449)) (node (lf 117110136283269) (lf 101717040857256) (lf 1843297) (lf 3318163)) (node (lf 88255274378863047984037892) (lf 127008023044231) (lf 131957033566376) (lf 131952670539816))) (node (node (lf 2483101701) (lf 1925293) (lf 132505178579089) (lf 16443416757)) (node (lf 13892968591) (lf 1466419) (lf 14832853203) (lf 3326235)) (node (lf 155037179535378) (lf 1564735) (lf 1153045214564942040) (lf 3252619)) (node (lf 8412526040113556504708) (lf 1925325) (lf 132507057627309) (lf 125356540198966))) (node (node (lf 1543577607) (lf 12684992653) (lf 14698602707) (lf 8255283293)) (node (lf 1204243) (lf 3557179412) (lf 12839366271999406669900) (lf 3309863)) (node (lf 120956615032972) (lf 393248) (lf 125909316706469) (lf 17046831120)) (node (lf 100616656707719) (lf 14027432133) (lf 140203773452463) (lf 126458065109076))) (node (node (lf 1140924421) (lf 16040452263) (lf 9003002018649834406084) (lf 141304358904033)) (node (lf 10182981059645083369476) (lf 34638307581975) (lf 140202833862875) (lf 3293509)) (node (lf 417827) (lf 125907840311429) (lf 131407277777063) (lf 15435874339)) (node (lf 22542538801160) (lf 7449862223) (lf 141303419314353) (lf 15772450916)))) (node (node (node (lf 1106053) (lf 8560118009301034123428) (lf 62128917192781) (lf 2023651)) (node (lf 11610988677) (lf 7583703057) (lf 1108007568553951430) (lf 3211535)) (node (lf 1252047976952643590) (lf 12819341499) (lf 53332555735073) (lf 3309923)) (node (lf 125905692598437) (lf 4765294601) (lf 2056427) (lf 116560312827956))) (node (node (lf 4630814725) (lf 1925307) (lf 1080978823360118928) (lf 16577781975)) (node (lf 44533509398537) (lf 3959873587) (lf 14967070875) (lf 3277089)) (node (lf 12550627475) (lf 12819325111) (lf 1859683) (lf 10939924496)) (node (lf 56628003282983) (lf 1794243) (lf 1957999) (lf 17047142454))) (node (node (lf 4764917767) (lf 3288719399) (lf 1744981) (lf 8188166236)) (node (lf 1812127763) (lf 103916265447589) (lf 123709890928845) (lf 3244331)) (node (lf 12819062927) (lf 1859779) (lf 9003074085041039229092) (lf 12080930868)) (node (lf 127005338427527) (lf 14832738501) (lf 9372026984762365821102) (lf 123159664394326))) (node (node (lf 9731907719) (lf 8781505959783715618958) (lf 9003002017000365523092) (lf 3162371)) (node (lf 12147925139) (lf 34088551759894) (lf 15101321431) (lf 3162443)) (node (lf 1466531) (lf 1630279) (lf 9076870068535266394278) (lf 16107462768)) (node (lf 101716168335525) (lf 14027448463) (lf 9445818464107209818288) (lf 131956831289446)))) (node (node (node (lf 1204359) (lf 8560118009301034107016) (lf 7583965201) (lf 2056403)) (node (lf 1171471) (lf 132503030849681) (lf 15101272277) (lf 3293461)) (node (lf 14564139145) (lf 12819325083) (lf 53332488618016) (lf 3244397)) (node (lf 99517413499013) (lf 4698177544) (lf 62129722662957) (lf 126455917625396))) (node (node (lf 13221568645) (lf 7315267629) (lf 5839167571) (lf 2056315)) (node (lf 114908697043081) (lf 12550840499) (lf 1810525) (lf 3195173)) (node (lf 12684845197) (lf 140200551833775) (lf 1876069) (lf 13087408144)) (node (lf 56628540203047) (lf 5436448837) (lf 1648379043718479918) (lf 15302418532))) (node (node (lf 13355786375) (lf 7449468967) (lf 50583239802900) (lf 140204578824383)) (node (lf 14161240211) (lf 9002857885867424759956) (lf 1008927827197329612) (lf 3211569)) (node (lf 14899724442) (lf 6778691653) (lf 9003074085041038983332) (lf 1597603)) (node (lf 8486285992611741450374) (lf 15906480269) (lf 62129856716849) (lf 131955757547606))) (node (node (lf 92918464454789) (lf 3288719377) (lf 52232641470487) (lf 3252619)) (node (lf 1482901) (lf 1107989974287311026) (lf 140202699612375) (lf 3293515)) (node (lf 55528357437477) (lf 5839052807) (lf 9076870067985174806694) (lf 100066832859176)) (node (lf 128104984289447) (lf 16040845519) (lf 1007699) (lf 17047617648)))) (node (node (node (lf 1597587) (lf 483375) (lf 123709085573265) (lf 1728691)) (node (lf 11745239183) (lf 132503030800529) (lf 8255152219) (lf 3277079)) (node (lf 118759605043336) (lf 9224227824150620029082) (lf 141302345474265) (lf 3244399)) (node (lf 6641602578041397330052) (lf 745549) (lf 7315693613) (lf 13087719478))) (node (node (lf 13221666949) (lf 15906250925) (lf 5839151123) (lf 17114816731)) (node (lf 7674638247921714299016) (lf 12550824083) (lf 53332555767885) (lf 3326245)) (node (lf 14832279693) (lf 4228259873) (lf 59380406698020) (lf 125353990062096)) (node (lf 88859811120685952352403462) (lf 7315497029) (lf 132507192058031) (lf 2080963))) (node (node (lf 891803995215036551) (lf 12819243183) (lf 117112149942421) (lf 9445881521099733975230)) (node (lf 46732801122309) (lf 1499191) (lf 12913153249393756520526) (lf 3309887)) (node (lf 158336117121040) (lf 55531042021381) (lf 56631426072614) (lf 14362632278)) (node (lf 22542605918217) (lf 6376005711) (lf 62129789599792) (lf 15772418144))) (node (node (lf 1206988890464952324) (lf 26941055115281) (lf 47834259308566) (lf 3326211)) (node (lf 14295670933) (lf 101717107974313) (lf 14967038159) (lf 3293521)) (node (lf 29140078338053) (lf 12027736550504854511622) (lf 132506789388457) (lf 123156577386536)) (node (lf 128104984289445) (lf 1712209) (lf 679987) (lf 128104984289445))))) (node (node (node (node (lf 155653) (lf 128104984289417) (lf 53331750412305) (lf 2007251)) (node (lf 112709673787525) (lf 3288670225) (lf 1108007568621101266) (lf 3178765)) (node (lf 47832446984211) (lf 4228341811) (lf 53332690051153) (lf 3342687)) (node (lf 88255274414894044026257412) (lf 963883583311200390) (lf 1941739) (lf 17047027752))) (node (node (lf 4630585349) (lf 1433763) (lf 132506252353681) (lf 17114783975)) (node (lf 927837190414786694) (lf 3691421747) (lf 16846135515) (lf 3178785)) (node (lf 1269907) (lf 4228341815) (lf 1153045214564942032) (lf 3187075)) (node (lf 1368103) (lf 1695939) (lf 130307497500845) (lf 126456051843126))) (node (node (lf 2617319431) (lf 15906349229) (lf 14430134419) (lf 8188166236)) (node (lf 1543675923) (lf 29140413874196) (lf 123709890978005) (lf 3326247)) (node (lf 120958896783508) (lf 1614019) (lf 128108474179749) (lf 11274616867)) (node (lf 127005875314855) (lf 14832771277) (lf 131407143362735) (lf 15772319828))) (node (node (lf 2751537157) (lf 12819226767) (lf 8117540287063797563540) (lf 17249059056)) (node (lf 1220755) (lf 34088551858214) (lf 15101321435) (lf 3342661)) (node (lf 811043) (lf 125908377182341) (lf 128108608413863) (lf 15436374118)) (node (lf 26391030841352) (lf 14027448519) (lf 9445818464107210014928) (lf 131956697071716)))) (node (node (node (lf 1204357) (lf 8560081976655523119240) (lf 53331750395921) (lf 2023635)) (node (lf 13758472325) (lf 91882494582086001678942224) (lf 123709622509781) (lf 3178773)) (node (lf 12416360585) (lf 12685107379) (lf 53332622934096) (lf 3342691)) (node (lf 99517145063557) (lf 5436399625) (lf 1941613) (lf 117659824472116))) (node (node (lf 2508919334607006007301) (lf 1053944579064430754) (lf 1080987069898670224) (lf 16577781943)) (node (lf 2951695242168969052172) (lf 3691405331) (lf 14698569883) (lf 3293473)) (node (lf 14698111123) (lf 140200551866551) (lf 6913040483) (lf 92368640737296)) (node (lf 30239321546759) (lf 1925339) (lf 62129856897103) (lf 14228676692))) (node (node (lf 4765048839) (lf 4228259887) (lf 51132995624981) (lf 884828)) (node (lf 3422740499) (lf 101716973625493) (lf 15101305045) (lf 3260715)) (node (lf 14966546575) (lf 1613893) (lf 8707908163813707907236) (lf 12214255651)) (node (lf 127005875298439) (lf 15906480325) (lf 1974385) (lf 125358687682646))) (node (node (lf 92918464454791) (lf 1450033) (lf 9003002018649834291348) (lf 3187075)) (node (lf 14295408787) (lf 105015777091751) (lf 140202833862863) (lf 3195211)) (node (lf 1859747) (lf 5839118407) (lf 8781695141208057757862) (lf 2080803)) (node (lf 92919941079177) (lf 14966972615) (lf 9445818464106941382832) (lf 17047535718)))) (node (node (node (lf 1335431) (lf 385069) (lf 62128917192721) (lf 2056371)) (node (lf 1215997189231337478) (lf 97318390276241) (lf 123159866687700) (lf 3326229)) (node (lf 12349243528) (lf 16845889723) (lf 123710025179345) (lf 3309933)) (node (lf 125906229502117) (lf 5369282568) (lf 7584194637) (lf 15772057652))) (node (node (lf 11074117765) (lf 7315234853) (lf 6107603027) (lf 1007707)) (node (lf 114910844559501) (lf 12148170899) (lf 53332555817045) (lf 3227941)) (node (lf 14832328845) (lf 17114325175) (lf 59930162520101) (lf 116557896908816)) (node (lf 56628540137479) (lf 6241787981) (lf 1648378493358686254) (lf 15436636262))) (node (node (lf 11208351879) (lf 7449600047) (lf 46734747664404) (lf 140203773386943)) (node (lf 945853788618653843) (lf 9002839869819446395028) (lf 1826911) (lf 3227955)) (node (lf 122058542629006) (lf 5704818693) (lf 1892455) (lf 14227767331)) (node (lf 8486322024707295297670) (lf 8707854109071898083468) (lf 62129722499121) (lf 17047404630))) (node (node (lf 11342520453) (lf 7583703087) (lf 52232641372183) (lf 3260675)) (node (lf 1745045) (lf 1107986675685277862) (lf 14967070935) (lf 3342667)) (node (lf 29139809902597) (lf 6912794631) (lf 132506789404901) (lf 13087604776)) (node (lf 101716168335497) (lf 14966972559) (lf 1007667) (lf 101716168335497)))) (node (node (node (lf 873787397950718084) (lf 1342104577880981538) (lf 132505178595473) (lf 9224480056518695862450)) (node (lf 13892722831) (lf 797232803100295312) (lf 6376087635) (lf 3293463)) (node (lf 14497022088) (lf 12685107381) (lf 141302345474257) (lf 3285391)) (node (lf 8412526040113757855906) (lf 181425459019852) (lf 13429734148748914294828) (lf 116560447045686))) (node (node (lf 13221798021) (lf 12684992677) (lf 14430150867) (lf 17114816699)) (node (lf 936845489248256140) (lf 1482805) (lf 6510321749) (lf 3211559)) (node (lf 14832607381) (lf 507952) (lf 55531914428452) (lf 126453501706256)) (node (lf 100617059377319) (lf 7315628109) (lf 140203907735759) (lf 117661971955796))) (node (node (lf 1122313) (lf 16040468655) (lf 121510599237829) (lf 9445881521099197104318)) (node (lf 1243022085866012676) (lf 34638307680295) (lf 1576312652513886286) (lf 3350935)) (node (lf 1335331) (lf 11953940565911115702276) (lf 60480052314150) (lf 15033172003)) (node (lf 26940786663433) (lf 7449747535) (lf 62129655382064) (lf 131956428636256))) (node (node (lf 1207006484530069517) (lf 62125695672361) (lf 51682885550102) (lf 3350935)) (node (lf 12147925125) (lf 12416639157) (lf 17114587351) (lf 3178845)) (node (lf 55528894341157) (lf 127008023109831) (lf 131957033582820) (lf 125355600674856)) (node (lf 101716168319113) (lf 6510223439) (lf 67076786634802) (lf 101716168319113))))) (node (node (node (node (lf 155655) (lf 128105521160329) (lf 6510223437) (lf 2007219)) (node (lf 11611021453) (lf 7583703081) (lf 1108004270019068102) (lf 3293453)) (node (lf 47832446984199) (lf 8254906427) (lf 53332690051105) (lf 3162467)) (node (lf 99517413531813) (lf 1035941177349128326) (lf 1958123) (lf 100067638165556))) (node (node (lf 2483200005) (lf 1532079) (lf 1080987069898670284) (lf 17114783959)) (node (lf 1187857) (lf 3959857203) (lf 14832853147) (lf 3211553)) (node (lf 1532059) (lf 4228309039) (lf 1153045214564909264) (lf 3219847)) (node (lf 30239724216359) (lf 1794255) (lf 1080994218401956012) (lf 15772074038))) (node (node (lf 4764803079) (lf 15906218125) (lf 14698569875) (lf 999532)) (node (lf 3422724115) (lf 3557064724) (lf 15101305051) (lf 3162411)) (node (lf 120958896783500) (lf 1630403) (lf 130307497435301) (lf 11275624488)) (node (lf 127004935774343) (lf 15906513101) (lf 140203773255855) (lf 131955623329876))) (node (node (lf 2751602697) (lf 16040583343) (lf 9003002018649834406036) (lf 17249059040)) (node (lf 12147925139) (lf 34088551858198) (lf 123710025162959) (lf 3211591)) (node (lf 1351843) (lf 954875284410613892) (lf 131407143297191) (lf 1925283)) (node (lf 26391030824968) (lf 14966989007) (lf 9445818464107210014896) (lf 17047519332)))) (node (node (node (lf 1335429) (lf 8560118005452542083208) (lf 7584096337) (lf 2023603)) (node (lf 13758734477) (lf 97318524493969) (lf 14564384981) (lf 3227925)) (node (lf 14563844233) (lf 12685107355) (lf 53332622934048) (lf 3178861)) (node (lf 125906229469349) (lf 5436383241) (lf 7584194661) (lf 123157382692916))) (node (node (lf 10000343173) (lf 1417261) (lf 1080987069898653840) (lf 16577650871)) (node (lf 114908697059469) (lf 92484965266054652776169490) (lf 16846119067) (lf 3326241)) (node (lf 14698373275) (lf 17114325179) (lf 1594330349893869602) (lf 98965710602256)) (node (lf 56628540153895) (lf 1053962173398220994) (lf 62129856897071) (lf 14362894422))) (node (node (lf 9597689991) (lf 7449485359) (lf 51132995510293) (lf 141304358887615)) (node (lf 12013707411) (lf 6936804533563976614036) (lf 15101305037) (lf 3309867)) (node (lf 12751945870) (lf 5704884293) (lf 9003056068993060733092) (lf 12215148598)) (node (lf 6715398561535624495238) (lf 13758931085) (lf 62129856946257) (lf 126458199326806))) (node (node (lf 11342520455) (lf 3288719401) (lf 1761367) (lf 3195139)) (node (lf 117110136283283) (lf 855785096552530086) (lf 15101321423) (lf 3244363)) (node (lf 1351717) (lf 6912860231) (lf 9076843046387410583718) (lf 2080931)) (node (lf 101716705222823) (lf 16040714439) (lf 9445818463007429755056) (lf 16108052592)))) (node (node (node (lf 1597575) (lf 368675) (lf 101553901350691461298487312) (lf 1859795)) (node (lf 9731956871) (lf 132503030833321) (lf 1794139) (lf 3162391)) (node (lf 14496727176) (lf 12550824091) (lf 141302345490649) (lf 3342701)) (node (lf 125905692565637) (lf 5369266184) (lf 7584194605) (lf 131953475846196))) (node (node (lf 13221601413) (lf 11879686309) (lf 5704933395) (lf 1007675)) (node (lf 792713258540826760) (lf 12550856883) (lf 6510321755) (lf 3260709)) (node (lf 14832607387) (lf 17114325167) (lf 59930162274341) (lf 117657408552976)) (node (lf 88858040197222780681601030) (lf 7315529805) (lf 140203907735783) (lf 1925315))) (node (node (lf 13355835527) (lf 4058562945784431820814) (lf 50583239688212) (lf 9445881521099734106334)) (node (lf 1220629) (lf 9002857884217955877012) (lf 53332690034775) (lf 3211583)) (node (lf 14899724430) (lf 6778560517) (lf 60480052543558) (lf 14228414548)) (node (lf 1384489) (lf 1695823) (lf 62129789829200) (lf 125359358771296))) (node (node (lf 11342585993) (lf 62125695688721) (lf 51682885648454) (lf 3293443)) (node (lf 12147925125) (lf 1107989974287311014) (lf 17114587355) (lf 3178833)) (node (lf 55528894308389) (lf 56630687948871) (lf 128108608659625) (lf 116559507521576)) (node (lf 101716705222821) (lf 16040714383) (lf 811091) (lf 101716705222821)))) (node (node (node (lf 1089541) (lf 1433773) (lf 132506252353741) (lf 16443547861)) (node (lf 11745222791) (lf 1080961229026328744) (lf 8255168603) (lf 3326231)) (node (lf 118759605043336) (lf 12685058221) (lf 9445746397716005191888) (lf 3309935)) (node (lf 8412490009117514285188) (lf 1695949) (lf 132507057823949) (lf 117659958689846))) (node (node (lf 7231862348606289805445) (lf 11611185293) (lf 14698586323) (lf 16846119099)) (node (lf 936845489248256136) (lf 29140480991253) (lf 6510321741) (lf 3227943)) (node (lf 14832607373) (lf 507936) (lf 59380406452260) (lf 15771762704)) (node (lf 96218610196615) (lf 7315496973) (lf 140203907735727) (lf 123159530176596))) (node (node (lf 2751537159) (lf 12819226791) (lf 119311307415701) (lf 9445881518900173848766)) (node (lf 1243039678052057092) (lf 34638307680279) (lf 1576312102422495310) (lf 3178821)) (node (lf 303139) (lf 125908377247941) (lf 135805726957799) (lf 15033720928)) (node (lf 26940786647049) (lf 6375989319) (lf 141303419363565) (lf 17047486560))) (node (node (lf 1207006484530044932) (lf 3288702993) (lf 122610110881991) (lf 3178761)) (node (lf 14295408773) (lf 12416639145) (lf 17114587343) (lf 3211615)) (node (lf 55528894275589) (lf 118211393151111) (lf 128108541542568) (lf 126455112319016)) (node (lf 128105521160357) (lf 7583965263) (lf 2023669) (lf 128105521160357))))) (node (node (node (node (lf 1161947396767268868) (lf 6789194545579406164104) (lf 7583965261) (lf 2056439)) (node (lf 13758505101) (lf 62125695639569) (lf 1108007568621101254) (lf 3326221)) (node (lf 1252030384766599174) (lf 549473243359494170) (lf 53332689952801) (lf 3228003)) (node (lf 95119098552453) (lf 5436399685) (lf 1925347) (lf 13087703092))) (node (node (lf 4630683653) (lf 1925295) (lf 1008921229322190992) (lf 17114783927)) (node (lf 44532435656713) (lf 3557187603) (lf 16846151899) (lf 3244321)) (node (lf 1794203) (lf 1432179320012849198) (lf 1153045214430691536) (lf 9663963152)) (node (lf 25841275035655) (lf 1925327) (lf 1067481769849749676) (lf 131953610063926))) (node (node (lf 2617434119) (lf 1433647) (lf 8043744303020015894674) (lf 999516)) (node (lf 5570207763) (lf 101716973740197) (lf 14832853205) (lf 3195179)) (node (lf 120958896734348) (lf 1728707) (lf 9003074085041039229124) (lf 12080021539)) (node (lf 127005875364007) (lf 14027432077) (lf 8855513644349823500462) (lf 17047388244))) (node (node (lf 9740061023700435124228) (lf 16040452239) (lf 9002984002601856041108) (lf 17248944352)) (node (lf 14295408787) (lf 30239925518358) (lf 140202833862871) (lf 3227975)) (node (lf 1368227) (lf 1026932878448541828) (lf 9076870068535266394310) (lf 16107044899)) (node (lf 97318121824421) (lf 16040730831) (lf 8892402629997261095088) (lf 15772467302)))) (node (node (node (lf 1597573) (lf 8560118009301034123400) (lf 6510223377) (lf 2056419)) (node (lf 918828891648401540) (lf 132503030849705) (lf 15101272279) (lf 3277077)) (node (lf 14564139157) (lf 12819325107) (lf 53332622835744) (lf 3195245)) (node (lf 125905424130181) (lf 5369282628) (lf 62129722662989) (lf 125356405981236))) (node (node (lf 11074084997) (lf 3288703013) (lf 1728595) (lf 1144050110474928310)) (node (lf 114908697059465) (lf 12282405043) (lf 9224371956933029675162) (lf 3178789)) (node (lf 10403094669) (lf 12819292335) (lf 15504023779) (lf 100065222246416)) (node (lf 56627600613383) (lf 1679437) (lf 1648379043718676526) (lf 15033983072))) (node (node (lf 11208302727) (lf 4228243495) (lf 50583239802948) (lf 141304358756543)) (node (lf 14161191059) (lf 9002857885867424759972) (lf 14832804045) (lf 3326251)) (node (lf 14899429518) (lf 6778626117) (lf 9003074083391570215076) (lf 1597475)) (node (lf 8486322024707362447522) (lf 15906611405) (lf 62129856946225) (lf 15772336214))) (node (node (lf 9731907717) (lf 62125695688745) (lf 52232641470535) (lf 3227907)) (node (lf 1220741) (lf 9076653869361651925158) (lf 17114603743) (lf 3260747)) (node (lf 29140078370853) (lf 6912925767) (lf 9076870068535266164902) (lf 98967321215016)) (node (lf 97318121824393) (lf 13893165199) (lf 1007715) (lf 2081003)))) (node (node (node (lf 1335443) (lf 483373) (lf 132506252353743) (lf 1859763)) (node (lf 113809185431687) (lf 132503030833297) (lf 6376104027) (lf 3211543)) (node (lf 14497022100) (lf 16845856923) (lf 123709890961617) (lf 3211631)) (node (lf 125906229436549) (lf 647245) (lf 7315693645) (lf 17047126068))) (node (node (lf 11074183301) (lf 12685025453) (lf 6107619411) (lf 8255135803)) (node (lf 936828446616682632) (lf 12282388627) (lf 6241869909) (lf 3309861)) (node (lf 12684796045) (lf 1144019321196298414) (lf 59380406698052) (lf 123154966773776)) (node (lf 88859811084653856798556166) (lf 6241755205) (lf 132507192058063) (lf 16107724912))) (node (node (lf 13356032135) (lf 11879702695) (lf 119311307530437) (lf 9445881521099734106302)) (node (lf 46732801122323) (lf 9002857885867424645268) (lf 53332690001999) (lf 3277119)) (node (lf 6509830161) (lf 55531042086981) (lf 60480052543526) (lf 14362001443)) (node (lf 26940786663461) (lf 5436465223) (lf 62129789829168) (lf 126458870415456))) (node (node (lf 756683911430455428) (lf 3288703017) (lf 51682885648406) (lf 3318163)) (node (lf 14295408773) (lf 1107989974220161190) (lf 140202699579599) (lf 3211601)) (node (lf 55528088969221) (lf 56630687883271) (lf 132506789404841) (lf 117659019165736)) (node (lf 97318121808009) (lf 8781650092566125265038) (lf 811059) (lf 97318121808009)))) (node (node (node (lf 1409359877) (lf 1417379) (lf 123709085556881) (lf 16443547829)) (node (lf 13892706439) (lf 1080961229026328720) (lf 14967087323) (lf 3195163)) (node (lf 1269787) (lf 103916332548268) (lf 1013431976714764496) (lf 3342703)) (node (lf 8412526037914533249156) (lf 1679555) (lf 132507057823917) (lf 123157516910646))) (node (node (lf 1105927) (lf 15906218149) (lf 14295916691) (lf 1144052309766652090)) (node (lf 936845489248239752) (lf 3557179428) (lf 6241820749) (lf 3260711)) (node (lf 103364428988556) (lf 4161142816) (lf 128108474425509) (lf 131951059927056)) (node (lf 127005338443943) (lf 3984911095072614285324) (lf 140203773452495) (lf 125358553464916))) (node (node (lf 22541129293829) (lf 11745419407) (lf 134705007206597) (lf 9408965512754617893054)) (node (lf 1243039680132456466) (lf 30239992635415) (lf 123710025195735) (lf 3227973)) (node (lf 319523) (lf 117111747289221) (lf 131407277777095) (lf 15302156388)) (node (lf 26391030841380) (lf 7449731143) (lf 141303419314385) (lf 126459138850916))) (node (node (lf 9731940485) (lf 7583703085) (lf 9076798002144061571270) (lf 3211529)) (node (lf 14295670933) (lf 12416622761) (lf 9371954918371161194702) (lf 3293535)) (node (lf 88253503491431971867082756) (lf 127007486173319) (lf 131957033582760) (lf 15771959336)) (node (lf 128104447385737) (lf 5436465169) (lf 2056437) (lf 128104447385737))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11d23f9c36f08e9 0xbd23fac37509ae 0xb5a176c2ed0c1a 0xbc2166c2cd0c0a) (w 0x10c423b42d7855e 0x8ec11e813e85eb 0x190c2f8844e8fef 0x1fee1e6808e8ff3)) (q (w 0x1ff631284f708fd 0x1ffe2ac85f705cd 0x1542400c36f08f5 0x28a2a5c54b0c02) (w 0x185c2b4455184ce 0x184432a48038c1a 0x17cc17248058c16 0x20262fc8476900f))) (q (q (w 0x118e235860308c5 0xb92235c61108c9 0xadc19b480b8546 0x10c4228480d8572) (w 0x20463128482901f 0x204e09180e9027d 0x1206240860b090d 0x1552243c71b0d7d)) (q (w 0x3e423246bf8a56 0x205e2de8268902b 0x1de240cc7250dd5 0x8aa40dc7750922) (w 0xccc176481d866a 0x20862fa853a903f 0x208e313833305e1 0x120a412c2a30585)))) (q (q (q (w 0x188440a482789d2 0x6343f0822a9053 0x1a7a415c165030a 0x1a5c083469f8e4a) (w 0x20be34b8108905b 0x2092418c0f10225 0xcfa419c021003e 0x13ec24048358642)) (q (w 0x19de33b869a906f 0x1bc234dc1a305c5 0x86c1cd86cd0e02 0x20ee0e082f29073) (w 0x3b441ec2b305a1 0x21060c282cc907f 0x1b3e10d867b0d9d 0xbc2421c43b08c9))) (q (q (w 0x70417648458c4e 0x21262188452908f 0x14ea425c2b705e1 0x13ec408484d8bee) (w 0x3c40798788909f 0x1dbc17e878490a3 0xbfc17d877090a7 0x19ec34e485390a6)) (q (w 0x215611a822a8d3b 0xadc42bc12301a5 0x8aa42dc0eb10b3 0x1864234432b8656) (w 0x217e295853a90bb 0x2186305861905e5 0x114a431c62705e5 0x1b3410d48658bf2))))) (q (q (q (q (w 0x111409584ae8d9b 0x1d3431682f28257 0x2d2433c16702d2 0x12a427f4869825e) (w 0x21b631e861a90d7 0x19ba437c16d03bd 0x1c36488718e42 0x153411f85a490e7)) (q (w 0x12c423448758a8e 0x1c43886ec90ef 0x162c32248718736 0x21ee309865e90f3) (w 0xafa43ec36310e9 0x1c84376487f8546 0x220e2f785389103 0xb8a442c1570a21))) (q (q (w 0xc4419b48878546 0x19e2444c155029e 0xacc06946798cf6 0x113c2fa85368cf7) (w 0xca411d822a9117 0xabc16b82d305a2 0x223e15a861a911b 0x151a448c4410c7a)) (q (w 0x3a441e48938696 0x22560ba81de907b 0x11d244bc2b50455 0x5b416148998862) (w 0x22760ba853a9137 0x227e3d0858d0f4d 0xeb2450c40d0a21 0x17ac2f283e30b42)))) (q (q (q (w 0x8e42f148a3868a 0x178c2d388a58bd6 0x22a631d822a914f 0x113a455c5950c89) (w 0x162c32148ad86a2 0x19c43378006915f 0x19c609281508cdf 0x1e3a436c44110d9)) (q (w 0xd443d048b186a2 0x22d61dc86429167 0x59c0e3889705e1 0xb3e15782ce85e3) (w 0xbc415a83130c35 0x22de0e381670456 0xe4a45cc1bf0455 0x21cc10d48bb881a))) (q (q (w 0xb3e0c982ce90e7 0xb0245ec40f0a21 0x230632388bf8be6 0xe3a461c2b90c35) (w 0x1b2410d48c5881a 0x231e2fb82e28d93 0xe6a464c5ef0a6d 0xc6c11546ed8dda)) (q (w 0x17c432348cb863a 0xe3a467c44f119b 0x49c25748d186a2 0x1522469c63909ea) (w 0x8ec16848d58b46 0x23660a580b491af 0x1a46dc4b9089d 0x22a2334c66b0cd2)))))) (q (q (q (q (q (w 0x13d432f466b8b12 0xb9a46ec6391153 0x12c423248df8546 0x17e417348e181aa) (w 0x23961b1854c91c7 0x197a473c58d0c85 0x5d40f048e98666 0x23b6091814291d7)) (q (w 0x191a477c0850175 0xa5c05d48f18be6 0x23d61b1846291e7 0x23de21f82b70c35) (w 0x197a42dc43f10b5 0x21c21248f9865a 0x2da47dc0b5017a 0x1d405e48fd80de))) (q (q (w 0x2406093814291ff 0x120a481c05b0725 0xc5430d49058876 0x16c0894315862e) (w 0xe6c40c86fc862f 0x1fc47e44dd89ba 0x23f6186831e9033 0x28a47cc63b11f1)) (q (w 0xa0c1a0490784be 0x23fe14c88fe9213 0x242e2a683cb0a91 0x147a486c34b08c5) (w 0x17dc29c490f87c6 0xf142f249118586 0x17d42aa49138bd6 0xe4a48bc479122b)))) (q (q (q (w 0x2840a949198822 0x247604c80bc9237 0x8aa48fc085028d 0x137c23f49218b82) (w 0x110c24249238882 0xd444108452924b 0x17a42b085ec924f 0x24ae1a5854e9253)) (q (w 0xbca496c52b0aad 0xfb42e4492f80ae 0x24ce11e81469263 0x15a249ac5f50ab1) (w 0x16a42ad49378a5e 0x24ee2f785549273 0x149249ec4170a49 0x191249fc41709ca))) (q (q (w 0xda42b849418b1a 0x25162c6853c9287 0xb608d802d022d 0x1944a3c4110729) (w 0x252e1b785589293 0x16a42aa494d8a56 0x254649a8478929f 0xda42ac495386de)) (q (w 0x255e092831892ab 0x11d24acc48b1209 0x11e24adc36f126a 0x96442a495d86de) (w 0x257e028856c90ab 0x119a4b0c09d02a9 0x15c42bf496381f2 0x15c4307865692cb))))) (q (q (q (q (w 0x185c16949678c46 0x18a42b849698c02 0x188421d896292d7 0x19e633c800692db) (w 0x12024b7c6230ad1 0x8e42a7497189ce 0x25d6032839492e7 0xbca4bbc4110bb5)) (q (w 0xdbc2ad49798396 0x25f604c815492f7 0xb4a195c3310655 0xbca4bfc61f032e) (w 0x260615782d704ba 0xb4a4c1c62b05ad 0x139c40848d791ae 0x261e2d4865e930b))) (q (q (w 0x262614282830e7d 0x2fa4c5c32b05ad 0xcc0a3498d8846 0x26462958558931f) (w 0x22324c9c2350539 0x189c4c5488d9302 0x13c02980b49317 0x265e318861a932b)) (q (w 0x159a433c2d910cd 0xc423349998a5e 0x19642de866a9337 0xc8432c499d8cba) (w 0x267e2f9863105ca 0x22061cd88810dbd 0x26724d0c2af1045 0x188c2da88f9103a)))) (q (q (q (w 0x268e307854e903b 0x19ac115832d0cb1 0x196c303865c934b 0xcc11e819c8cb7) (w 0x15461fa85508cbb 0x241a3fdc0350ff5 0x59432e490780a6 0x73e0b381ce8cbb)) (q (w 0x171a31fc5890c7d 0xd141c245c78b0a 0xe0e1a28382870b 0xd92223c347088d) (w 0xd0c1b343658686 0x7360b381cc86cf 0x7420e9c16703a5 0x16142e441d182ce))) (q (q (w 0x16962c185a48b93 0x6722d3c5830b4d 0x5940cc419d82ca 0x67e0b2819e8333) (w 0x66a0d0c1650341 0xbec4d0419b82ca 0x25b6246896c934f 0x24c242ac16510a9)) (q (w 0x57c0da49318b0a 0x6e60af81b8836b 0xab20dbc15f036d 0x5740bf42ad82c2) (w 0x6060ae818082ff 0x23920c1c15d0305 0x18844b148e58c3a 0xbc631582f092c7))))))) (q (q (q (q (q (q (w 0x21f2451c2211145 0x18ac45b487d8c3a 0x19d633a8006916f 0x1a336c66d000d) (w 0x1b1410d40078ce6 0x1b16363821a8ce7 0xab210dc6cb0435 0x1ba41cd42ad8da6)) (q (w 0x1b2e375839a8d8f 0xe6a369c6ef0735 0x1bcc1cd46e98de2 0x1bae383852c8737) (w 0x14b2377c70b0a59 0x1c1429646f18e12 0x1a5639186948a5b 0x1b1a339c7230ce5))) (q (q (w 0x1c8c29646c78e46 0x1ac639286b08a5b 0x19b2379c7250e1d 0x1c94362466d8e4a) (w 0x1b2e39286ca8d8b 0x1aca346c7210d19 0x1c8435e46b38e42 0x1b7e39086de8d7b)) (q (w 0xab2373c7210dcd 0x1c8437542ad8e42 0x1ad638d86b48dd7 0x86a003c71b000d) (w 0x1c6c369421b8e36 0x1a0638086808da7 0x1a42342c7010d09 0x1c0435546918e02)))) (q (q (q (w 0x1b8638086e08d57 0x1bfa37cc7010df1 0x1c0433a46ff8e02 0x1ba638086e88ceb) (w 0x1a8235cc6db0d71 0x1b6c36146a18db6 0x1a4e36d86928d87 0x1ab2343c6db0d0d)) (q (w 0x1ed400d46ad8db6 0xe8e1d1801a8db7 0x6a1a3c3470035 0x1d3c00d43438686) (w 0xd161a2801a8e03 0x6a1a4c3490035 0xea400d439f873e 0x1c163b9801a8753))) (q (q (w 0x6a383c7b10035 0x1ee400d47098f56 0x1c3e3db801a8e17 0x6a38dc7ad0035) (w 0x1ecc00d47218f32 0x1c963d7801a8e47 0x6a3a7c7870035 0x641d6401b8e62)) (q (w 0x1cc63a883ac8033 0xeb2007c00f0759 0x1d943984015802a 0x1b6e3b286da875b) (w 0xd22380c15b0e01 0x58c377434982d6 0x1bc60b186f08ddf 0x1baa296c1630a59))))) (q (q (q (q (w 0x1d1438246eb82c6 0x1c1e3af87068e0b 0x1c2a384c7550e11 0x1da4387470b8eda) (w 0x1c6e3ac871a8e1f 0x1c8a390c74d0e41 0x1d7439247238ec6 0x1cc63a4874e8e4b)) (q (w 0xbb200dc7290035 0x5d448842f185e2 0x1d3e2c5854e8e53 0x213415f47518c96) (w 0x21ca3c3c1750ee7 0x5cc3ccc2a7054a 0x6723d5c2c50582 0x1eb616988d7005e))) (q (q (w 0x70c3d7c62b0ad9 0x167420e85e28f63 0x138427580148f67 0x1ede15182c08f6b) (w 0x1ee60c682b305a5 0x25da426c32b1089 0x1e42488c2890b1a 0xdc433749a986de)) (q (w 0x26ae23b847b0872 0xcfa4d6c3510fc9 0x105c28e49af8512 0x10fc1a1451d89d6) (w 0x15a24d8c4631052 0xafa4d9c5b50386 0xd2c23449b582ea 0x25042f989b4936f)))) (q (q (q (w 0x96413180b49373 0xb3432e81469377 0x26fe2f78642937b 0x10cc43849c18a72) (w 0x10341ca4871886a 0x271643282c09387 0x271e0d481af10e5 0x155a4e4c1a303bd)) (q (w 0x10241cd49cb835a 0x32409044098802 0x27360d6892c8193 0xd024e7c2b112ad) (w 0x5740ef49d1850a 0x110c06949d382be 0x3a409182b313ab 0x276615582e493af))) (q (q (w 0x113a090c121060d 0x17e417249db8966 0x277e27d865e93bb 0x15624f0c09502a9) (w 0x14d42ed49e3835a 0x1fc05f49e583ca 0x27a60d582e693cf 0x1fbc00780150e15)) (q (w 0x27b62c585d493d7 0x2544f7c0850169 0x27ce1f085d493e3 0x14da4fac0d510ed) (w 0x10342ec49f78b1a 0x22824fdc5a913f3 0xd41b348a18976 0x3fc0a38469079a)))))) (q (q (q (q (q (w 0xaa42fd49fd8c42 0x280627c848093ff 0x197a501c6350c8d 0x18b42424a058c4a) (w 0x28260b681e0940f 0x1bd2505c0270a79 0xab436446f58d8e 0x17dc2ac42ad8606)) (q (w 0x92c12482e8941b 0x57c0ae81e0941f 0x284e1ab888a9423 0x23243214a158b2e) (w 0x156250bc5970762 0x14ac29c4a198092 0xf741f085549437 0x28660238a18943b))) (q (q (w 0x17aa50fc32105c5 0x14ac29b4a218b6a 0x282e0bb8a0a9447 0x28961db83bb0a79) (w 0x196a513c62d05ed 0x14ac50c4a298b6a 0x28b62cc86449457 0x14ce32085330bf5)) (q (w 0x1ea2517c8c90c89 0xfec1c94a3189f6 0x28d601d83429467 0x28b251bc40f0729) (w 0x78251cc5991106 0x543834a3b804a 0xe6a51ec00f0032 0x8c43254a3f8772)))) (q (q (q (w 0x197c2da86669483 0x68c0f14a438cb2 0xfec2874a4585ee 0x292607f8468948f) (w 0x197a51ac1651469 0x106c05d4a4b8c62 0xed43fc4a4d8136 0x1c4c2cd4a4f8762)) (q (w 0x162c2f64a518dd2 0x2956319864694a7 0x1b3252bc5b50ad1 0x15a252cc26d04ee) (w 0x1c6a52dc5b9038e 0x1f3c00c800f002a 0x297e36b832694bb 0x782530c60f0cbd))) (q (q (w 0x10cc2274a638346 0x299e1aa839094cb 0x1562531c16d14c5 0x6b429589cd07be) (w 0x119c1e4836694d3 0x2c0768a6b88ca 0x26c20d80b694db 0x29c61a5839094df)) (q (w 0x28d2539c1a703c5 0x183c2b34a75802a 0x25542444a778caa 0x276e21989da92ab) (w 0x27ae3f7801913d5 0x175a53cc4fb0f8d 0x16342ed4a7b8b66 0x29fe1f6865e94fb))))) (q (q (q (q (w 0x1442540c3e30849 0x103c287440b8816 0x162432a87ee9507 0x184c1694a858b0a) (w 0x12ec2c6888a950f 0x2a2e14880ba9513 0x77a546c0ed08cd 0x9942e34a8f835a)) (q (w 0x2a4e22183469523 0x51a453c5bb114d 0x26405d4a95810e 0xcd432b4a978522) (w 0x25405a4a998b7a 0x283e507833e9537 0x2a761a785970a6d 0x287254fc3cb06cd))) (q (q (w 0x28742874aa18a56 0x2a9637087129547 0xb8a553c05b0415 0xb9a554c3250362) (w 0xf5c2aa4aab8366 0x2a8e5518aad87b6 0x16c2557c369071d 0x9f41a04ab18e2e)) (q (w 0x2ad6119817e9567 0x155a4d9c5771365 0x18c42f7865f0b52 0xfb41c24ab78c8e) (w 0x1a640834ab98abe 0x68c1764abb800e 0x2afe2e38656957b 0x25da560c58d0bad)))) (q (q (q (w 0x134c23a4ac38512 0x2b1e1a888ce958b 0x28ba4bcc62b12f1 0x2b2e1a88ac98b1a) (w 0xe42324c5970c91 0x1441c24acd86a2 0x209e2478826959f 0x257a568c58b0a95)) (q (w 0x16742a5495f809e 0x2b5620985da95a7 0x1c1256bc4130a21 0xdb42aa4ad980de) (w 0xdbc1c74adb8b56 0x2b7e2a8865e95bb 0x2b7a570c085017d 0x18841684adf8c26))) (q (q (w 0x2b96481811295c7 0x2b9e2cf81930a91 0xc5a574c40d0a15 0x3bc3824aeb81aa) (w 0x14bc2a44aed81c6 0xfec349839a95df 0x3bc037811295e3 0x26412b80b495e7)) (q (w 0x10ec2424af5839a 0x2be60d1894c95ef 0x14ea57dc40d0bb5 0x122c4214afd86a2) (w 0xb3e18e82ce8917 0x143257fc35108a9 0x2c0e25a8b0189aa 0x1142582ca410681)))))))) (q (q (q (q (q (q (q (w 0xb8a24dc4970936 0x196a583c15f02c2 0x99c0aa4b098b7a 0x12444144b0b8cb6) (w 0x2c3621185229053 0xb32587c0a102a9 0x1952588c2ff031a 0x213a589c6230b6a)) (q (w 0x2d258ac43b091a 0xfe428f4b178522 0x243e272890e9633 0x16ec58dc4eb0cb5) (w 0x2c7e1f48154963b 0x12123dcc61f0f71 0x16fc2b84b218c52 0x2c96277865a9647))) (q (q (w 0x1212593c6310bf5 0x44a594c48307d6 0xf242334b2b80ea 0xa0c19f4b2d88ca) (w 0xfe4258851e965f 0x2cce26484629663 0x153259ac37d0901 0x2a4432c4b3786ca)) (q (w 0x3541604a918caa 0x2cee27785229673 0x17a259ec43f08c9 0x139459a4b3f84b2) (w 0x2d0e12285a49683 0x147a5a2c52f0a99 0x132c2324b4789da 0x2d2e02d81149693)))) (q (q (q (w 0x2d361f283e70cb5 0x17625a7c4cd0a3d 0x16925a8c2890822 0x11042414b538486) (w 0x2d5e14285d896ab 0x10845acc087017d 0x2d760b6854a96b7 0x17aa5afc1d50af9)) (q (w 0x12ec2274b618b76 0x3e4246884296c7 0x2d9619082f69087 0x120a4d7c157135d) (w 0xbca5b3c44109e6 0xccc17b4b69856e 0x2db6190833a96d7 0x16c25b7c1570681))) (q (q (w 0x189c4744b7184a2 0x2dd60e182f296e7 0x2dde07c862105a5 0x24125bcc26b0675) (w 0x187c16949058c5a 0x3941694b7b855e 0x19525bec61f031a 0x1af40dc4b7f89ce)) (q (w 0x2e0e11e81989703 0x1b025c2c05502a9 0x2daa37cc4150df2 0x6345bd4b6b8c4e) (w 0x21ec5b54b8785f2 0x15642aa81a30b52 0xe7420b88a690f7 0x202417348a78cc2))))) (q (q (q (q (w 0x3c00c87089713 0x273a5c5c7c3002a 0x19ac46589cf865a 0x2e3614b82910456) (w 0x2e3e07280f50e11 0x120424183811525 0x3bc3844a938c52 0x30c4394b9181c6)) (q (w 0xb8c55482e70646 0x2e4e218847890e7 0xe6a5cac6230acd 0x223a5cbc3bb092e) (w 0x188c2b7488f8c56 0xec0cc4b998b6a 0x156412881b49737 0x14bc3d84b9d8aaa))) (q (q (w 0x35c06c86788f63 0x2e8625d88ce973f 0x2e8e21f80ed0cf5 0x2e5a5d2c3090455) (w 0xb0432280250cf2 0xb025d3c2bf0c8e 0x39c23347998f32 0x2eae24981169753)) (q (w 0x233c23a83870a15 0x2aea5d6c4310976 0xb1415182a70052 0x120255dc44d0582) (w 0x168c2a74baf891e 0x1ec62ba87b09763 0x1acc08289e90301 0x2ece36686c90cea)))) (q (q (q (w 0x171a5dac2330c95 0xafa5dbc26707ea 0x12c23c4bb9976a 0xafa5ddc10505ce) (w 0x1d1e3a3815d02c2 0x11ea5dec43112b9 0x3ec3804bbf86d2 0x58c0af894a9783)) (q (w 0xbec4d0876a9297 0x2f0e14289d29343 0x21125e2c4e7175d 0x3945e04bc7906a) (w 0x24de0e389369783 0xb4a5e4c94b0ec1 0x2f0408b4bcb8c32 0xd925e0c11b00da))) (q (q (w 0x18442444bcd8796 0x17ea5e8c65f179f 0x2f4e0b181610862 0x1d4c5eac4bb101d) (w 0x19ea5ebc0d501f2 0x1c043a9843f0246 0x1444039806d0976 0x1c9c0ab840f0226)) (q (w 0x197a393c2ff1656 0x5842698471164e 0x166c3224b2782c6 0x14ec38985f117b3) (w 0xe3425a86e908ea 0x14341fd84050716 0xce42da8b270a1e 0x28444e987670ec2)))))) (q (q (q (q (q (w 0x1c9c3a18bc31296 0x8540b1815d17ae 0xc843b5816105ce 0x26843a5815f160e) (w 0x85617f8b2a82c3 0x1dac0b086231791 0x1cc036870082c3 0x1962380c2ff0226)) (q (w 0x252c33087610c46 0x2f4c3188bc30ece 0x1dac2778b070642 0x5843ad89a10e96) (w 0x1d0c09187008e4f 0xc8427781510e4e 0x26843a58b070ed6 0x1c0607881610eb6))) (q (q (w 0x1d4c24882ff1781 0x1c060b0875b0e02 0x13bc3308a290ec1 0x1dac19087671296) (w 0x1c043a18b071786 0x5843ad89a10e96 0x1d5c273876a82c3 0x13ec5e8470182c2)) (q (w 0xc842d483690c4a 0x2c1c2ab85590ed6 0x1d2c0b1815f0ec2 0x58e0b087571342) (w 0x290c393c6310c8d 0x2c5427d87530976 0x1d6c583876b0642 0x58c31489a10e96)))) (q (q (q (w 0x7823a5c1610eae 0xbfc08a874300b6 0x57c549802d01ea 0x123c0b1815d02b6) (w 0x1d2c38081610eae 0x5761f6838282b7 0x1b4089415f8ad2 0x56e0ad874682c3)) (q (w 0x2eaa0b1c2b505dd 0x11a2380c44908da 0x35448647438c22 0x1d2e27785208e8f) (w 0x149a3a9c28d1239 0x35408b475787ca 0x1d8631589368eb7 0xd923b3c3691205))) (q (q (w 0x16c1ca476b8076 0x24361dc83949207 0x2e3a49bc3d11685 0x1884421494b81f2) (w 0x1476330851c9087 0xb3a4d0c6231365 0x18b441d42cf8c3e 0x26ce17f8b7c9077)) (q (w 0x29b20b0c2fd02c1 0x12fc50a49d38c42 0x229e1d388a69423 0x28e24d8c0f91361) (w 0x18b42444a15845e 0x28e63118a429453 0x10ae216839d0855 0x10b62b586090add))))) (q (q (q (q (w 0x274a2b5c2b31365 0xecc50b456f887e 0x274e25f8a4e9367 0x285e25984b90735) (w 0x29d244ec52b1139 0x5d443f4a438032 0x29b60be82c2949f 0xb9a53ac6611619)) (q (w 0x2e7c50b4b07835a 0x2c360ad88ad08a6 0x92c463c8c70aad 0x150c1b34b27849a) (w 0x15525a1cb2d0076 0x2e3e2958b7d86de 0x11d41c7842f136d 0x28f63f08a3c936f))) (q (q (w 0x8325e0c0430369 0x136a5e1c06d0382 0x14da5e4c6cb0dfa 0x2f4e2fa834f0b1e) (w 0x2f5e31284410911 0x2f6e08182ab05cd 0x2f7625f88b5089d 0x36a5efc2510b65)) (q (w 0x2f860ad86690d16 0xe4a5f1c2ff1755 0x2f961b5889907b2 0x10525f3c22f0305) (w 0x60a13cc27b04f2 0x103c39f4be98d5e 0x170432f4beb881a 0x1634441894097db)))) (q (q (q (w 0x15c42c2892097df 0x6400d49218c46 0x2fc639e8015001e 0x142a3abc7570a41) (w 0x4145f04bf38976 0x139c2444bf58206 0x13342914bf78c4a 0x9442ec4bf9883a)) (q (w 0xcd448d4bfb8492 0x98c1208ba49237 0x5440a781410286 0xb8c02381088483) (w 0x1ee42b74ba585ca 0x14424047b981da 0x107c20c800e97fb 0x180430a846897ff))) (q (q (w 0x143c1d9850c9803 0x1eae0ad87aa9807 0x19a24e3c15b138d 0x56c003466982b6) (w 0x19b60ad866c800f 0x19e2438c15b10e1 0x56c337467982b6 0x19d60ad86748cdf)) (q (w 0x1b3a366c15b0d99 0x56c36446cf82b6 0x19ce0ad86728d93 0x86a362c15b0d89) (w 0x56c4d5421b82b6 0x20e60ad88389357 0x2962156c15b0559 0x56c4394a5982b6))))))) (q (q (q (q (q (q (w 0x2aee0ad8aba90e7 0x2e9a3ccc15b0f31 0x56c5cf4ba782b6 0x56e0ad8bb2973f) (w 0x1cba5d9c3fb1071 0x1b040db4c0580ea 0x19d43664c078cea 0x19d436081b49813)) (q (w 0x1562605c0c31432 0x19bc38c4c0d86e6 0x304640182f2981f 0x8fe11f82350bcd) (w 0x1ada33ec6690cf9 0x30560c08c138cea 0x6d636486bd0369 0x6400780150e49))) (q (q (w 0x19e41cd4c178fb2 0xd041918a589833 0xdac1c74c1b867a 0x6b44a64c1d87f6) (w 0x30863168482983f 0x165c41c4c238886 0x191c32586350c66 0x9141218146984b)) (q (w 0x22e60b388b8984f 0x4524c0c2fb1301 0x1bec2604c2997fa 0xe1424044c18d8e) (w 0x9460a46fb9526 0x11d260ac2bf0582 0x2e7c3774c2b86d6 0x20b2616c36f06e2)))) (q (q (q (w 0x86c52f482d8cda 0x30be0bd82be94bf 0x21c2618c0c317c1 0x13543764c3387f6) (w 0x6ec44b4c3589ae 0x25fa44bc2ed109a 0x147a61bc0f505f6 0x2dd261cc3cf078a)) (q (w 0x4042344b758c56 0x68c4a141018c42 0x30f60e185709877 0xe842a3876b0a91) (w 0x15c23b5c5870b06 0x12ec2284c3f8346 0x310e02883829883 0x15a2622c54b0fc1))) (q (q (w 0x5d40f24c478ae6 0x15a402b85669893 0x31362c385851897 0x1f0a627c3830ae1) (w 0x6b41714bbd977a 0x314e0d681e298a3 0x1222628c2a318a1 0x5b44954c558c06)) (q (w 0x3166268814698af 0x20e262dc2ef0f49 0x18944ef4c5d8b2a 0x3186311865698bf) (w 0x2e6e2a48b9b0a8d 0x318e2c385830442 0x1eda632c0c70bf5 0x3bc0894c6781aa))))) (q (q (q (q (w 0x212e42586da98d3 0x78a635c10308ed 0x3d436d4c6d80ca 0x14c0aa4c6f81ca) (w 0x31ce1a887e098e3 0x1fba63ac05b0235 0x160c21185e30cc2 0x88414d829d0b0a)) (q (w 0xd44622429b844e 0xe0a622c5830696 0x5b46224c77874e 0x12340ef838f0f86) (w 0x31dc33285e307f2 0xa6c3bf826b0b06 0x68c1b48221053a 0x161c2b48227189a))) (q (q (w 0x11f44744c798b0a 0xe9c2c285890706 0x162426988e888fb 0x11f463c48e98b0a) (w 0x16142b48c4d039a 0x31da23ec2270b0e 0x18a419b84ff170a 0x8a423e86230c56)) (q (w 0xa6c11383ab074e 0x73427f8c7088fb 0x2e543158629066e 0x8a42c28567085a) (w 0xa6c2c383ab074e 0x38c1a2429b844e 0x78c02d811501de 0x188c2b48c4d0346)))) (q (q (q (w 0x161414d847d0fde 0x1dfc13585870eca 0x11f62748bae8537 0x306263bc82d08f1) (w 0x30c1d9849707b2 0x113c23a8479071e 0x31e6218835108a6 0x16243f78b6d18c1)) (q (w 0xa6c2f0826b0b0a 0xa6e1138221053a 0x85263dcc4d0705 0x20ac2a44c7d81e2) (w 0x160c11482270fc2 0x2db432f482b8b0e 0x9ac2c285890c46 0x188c32f4c7f8fde))) (q (q (w 0x16142c483210fde 0x320e43084829903 0x10c43e180f31655 0x15dc100829f08ea) (w 0x134c14d82270442 0xe043e78c7f06d2 0x15a431187ee990b 0x161c2c28057190a)) (q (w 0x31fc27d87ee990b 0x31fe1d38c850706 0x161c2c2862b1879 0x88449087ee987b) (w 0x32162c382290eca 0x32140f88b950fdd 0x31fc14d85870b0a 0x31fe2f78b7c8537)))))) (q (q (q (q (q (w 0x44a642c2fd05d9 0xbfc5bb80f903ee 0x183414d87e7177a 0x7de3f786250f9e) (w 0x1f3c0fb82e11299 0x1fbc31387a50c4a 0xa6c3f385fd1056 0x30920fbc26b0676)) (q (w 0xdd424e84db0a0a 0x10e423c84770bf6 0x14ac17381b30cde 0x20ae36286fd0d92) (w 0x20ac08282e110e5 0xb04191817b02fa 0x9ac19d8341057e 0xa6c3f382a31552))) (q (q (w 0x2ef60b682be9057 0xa8c41587e10a92 0x1f3c3d281f70f26 0x17f43f786250c4e) (w 0x316a0fbc5870b06 0x7d415f82a10546 0x1fc1b24c5b82da 0x35425881470ff6)) (q (w 0x1f0c18f8849119e 0x15242a5861d0696 0x88419d832118b6 0x161c2c183a10452) (w 0x321e15d81f704d6 0xa64644c4e70cc5 0x1fec059851f0a4e 0x3543ec8147091e)))) (q (q (q (w 0x233c4e28ba10962 0x18741a587c3063e 0xc8462d85490a96 0x160c11482210676) (w 0x1f3c15d826b0b0e 0x1f0a059c1f7190e 0x2ab41c74c5b988a 0xc9441c4c8786da)) (q (w 0x16244ef87ee9917 0x323619089df8b0a 0x16142c484e70cbd 0x324664287a4991f) (w 0x7dc1358c8d0675 0x3256277865e9927 0x2de4190882b1921 0x2cc3f08c930f9e))) (q (q (w 0x55c63e873c8167 0x13bc3ec826b0682 0x7dc2c285890cbe 0x9ac5b680b30f26) (w 0xbfc41840b38fde 0x323431287ee83ef 0x16243128b7e9057 0xccc6424b7f8b0a)) (q (w 0x321630282ee98fb 0x271e15282a7138d 0xafa646c61d0a91 0x48c0a74c9182e6) (w 0x325e0ba87e09927 0x325a64cc66d105d 0xbec302879318c6 0x325e3bf82ed05ee))))) (q (q (q (q (w 0xbec15082bf0f25 0xccc64b82ed05ee 0x325e3f786270166 0x15243e7894d0fc1) (w 0x161c2c185fd0c4a 0x19b41b7882e9937 0xb8c2fb82ab0ab2 0xa6c3f3832105d2)) (q (w 0x13ec3e7482f8f4a 0x20bc32f84d312b6 0x5b402e80631936 0x1e940d681df03c6) (w 0x9ac2c28589192e 0x1fbc14d87e70efe 0x4144a840b38166 0x6b44ad482f86ee))) (q (q (w 0x134c3e787a512a3 0x195c32d86250c4e 0xcea64bc5850b12 0xdbc4ad847b05c2) (w 0x189c26987cf0f4a 0x162432b865b0c4a 0xa6c3f3826b0b0a 0x1b6a64dc26b16da)) (q (w 0x38c5954c9d81c6 0x534327814e993f 0x25405b8113025e 0x1b6c0778b2a825f) (w 0xe842128c9f025e 0x80c1008501074e 0x326c2f0829f053a 0x4be11082270166)))) (q (q (q (w 0x190a14fc6b30d91 0x45a327c633096e 0xc8464a4c9b8922 0x3286169860d0676) (w 0x9ac2c285890072 0x161c2c1861f0a9e 0x16142c48ca09947 0xd9407f861f04d6)) (q (w 0xe8430f854f1946 0xbba650c5870b06 0xb043d282a10c4e 0xc8408980d50f6e) (w 0x15ec65087930676 0xa7410181f90402 0x9ac11382210bc2 0x4bc3ec80b30536))) (q (q (w 0x16141908b248167 0x6b450682e28407 0x32862fc8474941b 0x2cc651c20316f1) (w 0x452059c12f0fb2 0x20b2097c485159e 0x2cc3f74acf81ae 0x13c0f781d08167)) (q (w 0x329e02b8484994b 0x74c1c284fb1451 0x2cc1d38227194e 0x123421d86250536) (w 0x197c50f87a483a7 0x68c2c2858911d2 0x1522653c4d30166 0x73c654c1f103ce))))))))) (q (q (q (q (q (q (q (q (w 0x17dc30e8ca70c4e 0x256c4a685590fc2 0x68c2c38583044e 0xa6c3f3836f0166) (w 0x161c2c18ca8994f 0x329c3e74ca98166 0x1c7a0e9c7ef03a6 0x79c2a54ca78d9e)) (q (w 0xdbc3e74cab83e2 0x19846514cad891e 0x89c11081d5053a 0x145432f4ca38fde) (w 0x3541908203023a 0x162421884530676 0x89c652826b0b0a 0x74c3e1829b0fde))) (q (q (w 0xd2c65485fd03da 0x2cc651877f1956 0xc846474cab8b06 0x17f465587cf0676) (w 0x9ac651877f1952 0x1f3a651c7e10fde 0x26441b4836f178a 0x1f9c05981a31946)) (q (w 0x328e3ec87ef0536 0x2de41908c970fdd 0x7c43bf829d0bc2 0x1f9c05982270442) (w 0x2ef4622429d8536 0x12ec3238ba10be6 0xa743b5861f0f26 0xa7665181d30f86)))) (q (q (q (w 0x19a2f0c5ad1071 0xd041ca867f02ae 0x21c421a84050cda 0xdcc29d8b0d02fa) (w 0x1f0c13581d506a2 0x24b41ef852b03a6 0xa743f08ca31322 0x2cc0d1829b0fce)) (q (w 0x68c13588950efe 0xa7614e87e10166 0x7c40f381d318b5 0x74c3e18ba10166) (w 0xbec41841d39946 0x89c14d80b3194a 0xa743c981d3039e 0x2ce059829b044e))) (q (q (w 0xb8a0e7c6331071 0xb454941d38542 0x7c602a838483cf 0x142a14dc35108a5) (w 0x12ec563429d896a 0x14ec55a8536961b 0xd4c4388450956b 0xa9415f4c45869a)) (q (w 0x325e15482e298b7 0xd44532c4b714c9 0x3296339870c9947 0x792654c67514b1) (w 0x1052655c17104ee 0xd6429d46f58dea 0xddc4c84caf82ee 0x19b43684cb1835e))))) (q (q (q (q (w 0x1b240d5866e9967 0x32de14285da996b 0xc8465cc2850675 0x32561998c949977) (w 0x190a647c625191d 0x102265ec633092e 0x32fe286850f096a 0xb5a660c6350c89)) (q (w 0x162464a4cc385f2 0x1f9a64ac6270b0a 0x32543f74cc59002 0x14ac1a889f6998f) (w 0x332613f833a93ef 0x195a665c6670cad 0x189c2c285890666 0x317c3f74ccd8fde))) (q (q (w 0x1fbc31388e898bf 0x333e139883891d3 0x1f9a668c133029d 0x1b1435d4c3d987a) (w 0xf641ee838e99a7 0x6da66bc34b19ab 0x241c0aa4cd399a6 0x31bc5c387e099b3)) (q (w 0x31be0d181c11322 0x78c08280210cdd 0x1b6a66dcbdb03be 0x337608d802d17fa) (w 0x45266fc603104d 0xa0c19d4ce180d2 0x23d607e88f499c7 0xd43fd8ce10db5)))) (q (q (q (w 0x118c0a181470246 0x339611084cb01e6 0x30f61b48cad1879 0x1cf433084231251) (w 0x74414282830fda 0x89c02d804f03c6 0x1dfc0d180b30b06 0x2dd463787e69253)) (q (w 0xbcc0898929187a 0x3c431382af05f6 0x187c3b54c3d8fde 0x1f9c2bf89f70fc2) (w 0xcea3b5c7ed0f86 0x1fb4142876b1902 0x1dfc24886610a2a 0x339e1b78a0c98df))) (q (q (w 0x13bc32a86230fce 0x1e942c285890406 0x31be3bf8c6f19d3 0x1fb41fc86610bd1) (w 0x1f841a88911072a 0x1cc39e86db0ad6 0x161402d806d00ea 0xbfc08980b30b06)) (q (w 0x1f0c61e80f118de 0x248261ec7ef0922 0x33a4330876b1886 0xe9c11487650442) (w 0x11243bf846d0b0e 0x314c3f3476b9252 0x3c43b5811498df 0x315c3f0476b934e)))))) (q (q (q (q (q (w 0xdbc4a681e10722 0x310c2b887e7035a 0x161c2c183a70b0a 0x2d22621c05b08da) (w 0x3c44948c430c16 0x18843bf89a70f4a 0x3c43b581150f86 0x24a626584628ed7)) (q (w 0x1f643f78c3d0ed5 0x1dac17f81168ed7 0x1dae3ec8c3d01e2 0x14543f68cbb0cbd) (w 0x30f62c285890cc2 0x144c14285e90fd9 0x30f41018a850676 0x1fbc05985830b0a))) (q (q (w 0x1f842bf8c628407 0x5d433085fd0c46 0xafc3bf8ce90406 0x1fbc66387a50546) (w 0xa240ac42038f26 0x198419d833d0fda 0x162432f86550642 0x144e3ec84ef0b0a)) (q (w 0xd942588035028d 0x1f8460a854f1772 0x188c3f38cad18f2 0x80c0ea85130bfa) (w 0x3640b6866f0d4e 0x2eec15f80d501ae 0x331c3d282a30f6e 0xe841148221063e)))) (q (q (q (w 0x1e4c3f785870b06 0x12443e184310ed6 0x108c2f442038fb2 0xa0c3f6873d0cc2) (w 0x2cc2c18585050a 0x16c6408c6e950b 0xc04542811d0676 0x1e943db80d50efe)) (q (w 0x2cc42ed4c3d8f26 0x2cc61198bb9045e 0x305436486351281 0x1f82598c2bf1662) (w 0x14842bc84b1115a 0x2cc43f686610bca 0x144c31187e71552 0x35c5dd866f0d4e))) (q (q (w 0x2cc2c185850862 0x7543db82bf004a 0x1e9415184ef187a 0x1dac1018c950f26) (w 0x2cc2289c7d90fde 0xb9412480470cde 0xafc012833b110e 0x1f0a2f2c7b70546)) (q (w 0x88418f851319ca 0x80c3b587d90452 0x144e542833a8407 0x110c66e82ff0efe) (w 0xc84273848f109e 0xbf466e476b991e 0x144c3bf84e71846 0x213e6478321091e))))) (q (q (q (q (w 0x1e943db80d70bc9 0x1dac3c98513109e 0x1fb4647832109ce 0x2dfc58a87c30cc2) (w 0x1fbc10187cf091e 0x3c45f142038fb2 0x17962f785568a27 0x1f9c0ad81ad17b5)) (q (w 0x1b2408189aa8ed7 0x1941c947d982b6 0x26ae2fe8570909f 0x328440483711059) (w 0x1e1c15f8355054e 0x202647482d902ea 0x17e421c8c911059 0x1fcc400895b035e))) (q (q (w 0x159a542c8e905b2 0x15cc6314b3198f6 0x1f0c3f087e70c3a 0x199c5d68809150a) (w 0x33344d3879311d2 0x1fbc3bf82030a02 0x256c0d18c7c9013 0x202433389a10fce)) (q (w 0x1fbc66688e90b0e 0x31a2404c2030a02 0x134c4a848e980e6 0x318432d87e71343) (w 0x1e943f785850b12 0x199c1428b6d1012 0x2a1610185010fda 0x68c1708bbf1241)))) (q (q (q (w 0x161c11487650442 0x1f842b9854896db 0x8433a86cd02e2 0x77c0f1810502da) (w 0x160c5b68bdb1712 0xc9419187ef0b0e 0x1f9a5bfc8090f4a 0x18845bf8bbf92a2)) (q (w 0x1e9419c8bad0f86 0x1ba25bfc2031012 0x143c60184b507f6 0x1e945bf8c1b0a1a) (w 0x30225bfc2031012 0x77c32580210466 0x80c19c850518a6 0x1f9c0d683250646))) (q (q (w 0x192a61ec4d31902 0x315e25e8511076a 0x2f6c61e8c1b0dd2 0x32043f381ad105e) (w 0x2dfc26984d709aa 0x2dfe10188090f4a 0x15461ec5df0179 0x24842b48c430706)) (q (w 0x8a43b285850442 0x11b40598587074e 0x1fbc31188090f4a 0x31340298c3c8ecb) (w 0x188c3b281cd009e 0x20243f780b3044e 0x1f0c3108bbf0efe 0xcec141873d175a))))))) (q (q (q (q (q (q (w 0x20243d2820316fe 0xac33a47658efe 0x2e8406f81d703b6 0x1a441718bbb0206) (w 0x17cc40383b9077a 0x191c3258a591072 0x13542828a03119a 0xcec136827709ae)) (q (w 0x80c40487a5067a 0x15c4154869a877b 0xdac3f388390c46 0x12d44db836906de) (w 0xfe428584b1097a 0x1d943e185e90c42 0x9dc13683bd175a 0x160c2c28b7f0676))) (q (q (w 0x1e943f780b30b0e 0x80c3bf80f11012 0x12d45d943bd8f26 0x1a6e25d88ac8b07) (w 0x55c3b2c2150e79 0xa243b24b7f8406 0x1dfc5bf80f10682 0x1e4c3f68a8501e2)) (q (w 0x2a1654182028ecb 0x20e2205c4bd0815 0xcf4125827d0646 0x9f640487a50682) (w 0x2ece1388325067d 0x135c26a840b04f9 0x2dfc10a873d150a 0x80c3b283bd01e2)))) (q (q (q (w 0xc943ec427d8f26 0x5cc0ba816f0646 0x1e9415182bf0676 0x19ba1dec27d1012) (w 0x2f6c5c48765820a 0x2a1619186c88fb3 0x9b40eb87d9110e 0xafc1de817302de)) (q (w 0x9f440487a50546 0x32043b543bd8efe 0x221a3b5c323064a 0x1dac5bfc33b03ae) (w 0xafc0b9817502de 0x1dfc1de84d30546 0xef613e88090f4a 0x1fbc1708b6d1989))) (q (q (w 0x2bea3b5c8090f4a 0x1f64364827f0466 0x9419183250ed6 0xa8c10182c1057e) (w 0x1dae13e88090f4a 0x10242c78357077d 0x1fd431b86ed142e 0x37429584310bf6)) (q (w 0x1a2c36681b700f2 0x19d433786bb0d06 0x305433686690cf2 0xa2413981050206) (w 0xcec44382e504fe 0x941de81d50ed6 0xa8c10182c1057e 0x1e613e88090f4a))))) (q (q (q (q (w 0x16142bb86231661 0xa2a1dfc587074e 0xcf4368822f02ae 0x40c170866d0676) (w 0x2aa44ad81b31002 0x1e43f683bf0fce 0x11b416082bf004a 0x20243d282a30fde)) (q (w 0x80c1de81d504fa 0xd0428385da80f3 0x20ba1dfc27f0466 0x199c32d46378366) (w 0x1614368c3210d07 0x1e426987ef0a02 0x284c06e476b8406 0x305461a868b0b1e))) (q (q (w 0x414081866f0cd2 0x1dac19e82e50a0a 0xef40ea87ed077e 0xb0415f802500f2) (w 0x20243d282a30406 0x30940c043bf84fa 0x20e436484bd0d66 0x14141a0476b8406)) (q (w 0xc943b5822f1772 0x1dae10182a30646 0x4140818cb30515 0xb94124822f02ae) (w 0x1dac19d833d110e 0xafc01283bf0b96 0x20243d282a30582 0x135c1de81d504fa)))) (q (q (q (w 0x1e6101807909aa 0x9f612782530aad 0x13c03789d70db5 0x55c07881130e7a) (w 0xbcc190833d0406 0x18b415782fb05ae 0x277a145c0790f9e 0xef603c87cf0c5a)) (q (w 0x28e21dfc1af1819 0xccc3f7476b89f6 0x20ea1dec3bd0fb3 0x3bc16086db0542) (w 0x1cf45958c9f01aa 0x1f3c101833d02ae 0x317a3fac2fd00f2 0x1e43e785850b12))) (q (q (w 0x191c1a681ce8b13 0x80c25d8ba11406 0x1f0c25d850b07f6 0x9b42c48337162a) (w 0x8a4113833b04ee 0x1e43e7882b0406 0x75c15f41cf877a 0x1626151833b110e)) (q (w 0x20265d280070d31 0xafc02380c3004a 0xa8c3db880b110e 0x1cf403a81f70f26) (w 0x20ac101833d02ae 0x1dfc0fbc0790f9e 0x73e1de87a5039e 0x1f821dec05b14e1)))))) (q (q (q (q (q (w 0x22ec1a887ed0ae6 0x15c42b483690722 0x68c0d687e70c52 0x1f3c10185870b0a) (w 0x31cc1ca47e180f2 0x1cf436d840f0ad6 0x16c039807500da 0xa8444d47ed8406)) (q (w 0xbf40e0883b040e 0x2162059c06d0166 0xd4c22a482f8886 0x22b41a888209077) (w 0x2f8461889d89043 0x226e228844f06a6 0x201c44d804705c5 0x141432388cd0be6))) (q (q (w 0x20ac10181cf067a 0x1f8244dc0790f9e 0x18c6544317862e 0x226c3d247e180ba) (w 0x3162145c7930516 0x28c077889b80fe 0xe9c1d082270db6 0x48c22485010756)) (q (w 0x134c190815502a2 0x12224efc203039e 0x2e145138a138c32 0x1f3c31684d318e2) (w 0x277a538c1cf00f2 0x8841908a71063e 0x32724efc2bb0452 0x55c5974afb81de)))) (q (q (q (w 0x20bc44d86da965f 0x14041d583a115f6 0xe8603c87cf0406 0x11241d087d914e1) (w 0xa2c4ef8b2f0e7a 0x88418f82030efe 0x80e14582bb0452 0x2bec31483810ae1)) (q (w 0x31440d183170fce 0x1e94180882b110e 0x161414582bb0406 0x1dfc03c87cf0b0e) (w 0x123440887ee8407 0x134c10187c30876 0x80e0e780790f9e 0xbfc07887ed0225))) (q (q (w 0x2cc57d42218406 0x58442540b381aa 0x44c03987f50642 0x1f3c31682fd0166) (w 0x1e92059c20300f2 0x8843c980b303ee 0xe9c1c240b38406 0x7dc19b8b8483ef)) (q (w 0x120424188110c52 0x1f0c21d848d120a 0x1f3c11482270166 0x1e60e784d300f2) (w 0x1b32059c0d90cdd 0x17620e7c6e902e2 0x30c20fbc3e107b2 0xbd423a82038092))))) (q (q (q (q (w 0x5dc0f242218862 0xa40f24227803e 0xa2e1ee84788453 0x2e4a18bc1050cf1) (w 0x6bc1bb81e30082 0xdde218829a835f 0xe6a1d0c4b714a9 0xeae33c83a79946)) (q (w 0x7840f282490371 0x161e02581e08b0b 0x1c3436dc63517b1 0x12dc39ec6c71072) (w 0x78c10981b88eff 0x6e62c28be70306 0x113a064c0c9060d 0x1adc0dc47938772))) (q (q (w 0x1e9633686750d76 0x1f0e0f08be703c5 0x260a3e7c17b0589 0xc744de47d985f6) (w 0x1abc35e81b88fcf 0x1f0a3f6c6c70dda 0x6e23f7c5fb05be 0x14b437786af0d86)) (q (w 0x1b0e4d3879e8a5b 0x14b42fd84990fd9 0x1fba3f6c7a50196 0xe6c37786b70932) (w 0x1fb408186790cea 0x10c41b5838906de 0x218a24cc049076e 0x19dc08347ed85f6)))) (q (q (q (w 0xbd41a984988fdf 0x1b1224cc43108ea 0x1aec36dc6f30db6 0xa143bf83750b0a) (w 0x7940f0824904ee 0x1bce1db80230052 0x30623fac02903c1 0x114a408c35306d6)) (q (w 0xddc21884510932 0x12665c086c886ef 0x8a2415c9a70f4d 0x72c2b642298046) (w 0x226e00f8a3a9097 0x26f600f802503c9 0xe523f7c7ef14b1 0x1a402c49df87f2))) (q (q (w 0xf7c2ea4a3b812a 0x1244164a7187ae 0x11d4013820295f7 0x80e21882f5089e) (w 0x2b3a598c16f0589 0xd443d24acf81b2 0xdbc2c247a5804e 0x25402c4b6d8712)) (q (w 0x16d42978b949703 0x5cc4164b858ae6 0x1fbc0f24bbf8092 0xb0c1528afb0046) (w 0x11d42298049177e 0x1bc23f7c2f50862 0x1bc61b5836f0dd2 0x1fbc57dc2a70581)))))))) (q (q (q (q (q (q (q (w 0x189c17b47ef86ee 0x12fc25b86ec977f 0xdbc1c487a497b3 0x12456787ee8f4b) (w 0x303617a843108ea 0xa0c14283b30df1 0x944de83950b0a 0x1e942278221003e)) (q (w 0x1be6218836b06de 0x1be2612c0c31059 0x11d402487ef0186 0x1be660682f50862) (w 0x20923f7c1a503bd 0xe6a606c0d902e6 0xe845ec864b0f26 0x303433786790862))) (q (q (w 0x1e4e1b58103020a 0x1b2261ec3b90c95 0xaa416e82df04aa 0xb8c18285fa84ab) (w 0xc162f9864285bb 0x11d43c9822106ed 0x88637c82f50862 0x1bdc31a82790d9d)) (q (w 0x1bac1cd86cb0bf6 0xe541d98bd9096e 0x9c22789bd06d6 0x78416f81ad034a) (w 0xddc1108025003e 0x1be417a84750f26 0x1a8406442798862 0xdac65183a71072)))) (q (q (q (w 0x282c51285ef0462 0xb8416f8279195e 0x26f40f0844f034a 0x88400f8027004a) (w 0xbd423a879306ee 0x3265d684310df2 0xe4a110c05303a1 0xdc440842798082)) (q (w 0xfd432f4377869a 0x1142c343a782aa 0x1a8604681468b0f 0x11e4023804103c1) (w 0xa0c0ac45878b0e 0x2e0a37cc33b067a 0x16c0f147938066 0x2e5c15386789417))) (q (q (w 0x114c39482c306b2 0x31da394c17508a2 0xd641538a2587ba 0x10c422982c30e52) (w 0x40c23c472982ea 0x2e5e2da8c609707 0x166a621c34d089d 0x1c34626c39b03ee)) (q (w 0x1eac334867904da 0xa9c16281731662 0x29645394c598582 0x29ce374883900ba) (w 0x78c386826d0ce5 0x2d5c02080470b36 0xf741ec83e108f2 0xa943228c5914e6))))) (q (q (q (q (w 0x29ce59882c10be6 0xf741ec827908f1 0x126c25f8a7298b3 0x11e2539c43108a2) (w 0x19b435d882d16da 0x36421882bd0b0e 0x28945ec4b6d81ae 0x36421885870cde)) (q (w 0x2db42278a2581ae 0x2db65398431057a 0x2ee432583b91899 0x1c545018a590742) (w 0x30b424e85fa989b 0x364416847906ee 0x311a616c43101ae 0x311e311852f0b6a))) (q (q (w 0x2db65398b6d1859 0x10c4616cc591791 0x11345b683a1187a 0x166a62fc0c914e6) (w 0xdc402e87131176 0x135432583b90dd2 0x161c0b78c5f09ae 0x324539844d16da)) (q (w 0x41c23c48bb8862 0x1c1cd869907ba 0x35c06c8431173e 0xdc402e839096db) (w 0x564193833c98bf 0x1b3410d86ab0dae 0x166c37587108437 0x2db236bc5fb0c8a)))) (q (q (q (w 0x113c24b84bf18be 0x10c40648a731176 0x1ca451288ac9177 0x10c445d81750b0e) (w 0x6b42ad47298192 0x113466a8bd89177 0x2eec3db80d70cde 0x289660684310546)) (q (w 0x19d45128c4d089d 0x3243db80d7173e 0x10c41518bbb181a 0x1ca415189b50e52) (w 0x25741c481b88e53 0x121c2c241b988f2 0x1f0c0238478890f 0x1adc1b88a2580ba))) (q (q (w 0x29ce0008c590dd2 0x30c35b86c10371 0x20b43d284788373 0x6e43d2c0270862) (w 0x9c1a68a730dd2 0x15cc2a341b98862 0x276608189d8989b 0x1e5c3c88c470f29)) (q (w 0x1143e14c638f1e 0x19b408281ab08f2 0x287c32d4c698d62 0x22ec2ac85a90bee) (w 0x2fd423c4c6f835a 0x31362978c4c98e7 0x21f2115c0790455 0x1e4178487d80f2)))))) (q (q (q (q (q (w 0x22de03c88b685e3 0x232a446c0791119 0x1e443a48cb80f2 0x207603c881c90eb) (w 0xcaa42ac07910a9 0x1e44d2432b80f2 0x262e03c898a934b 0x3a426c0791099)) (q (w 0x1e400a400f80f2 0x6603c8018802b 0x2e323dac0790f69 0x1e45ff4b8d80f2) (w 0x90603c824097ff 0x22e2521c0791485 0x1e444b48b980f2 0x225e1d9838e80f3))) (q (q (w 0x60a16ec2a905b9 0xe840dc4c778466 0x10c4064872918b2 0x17ec1c4852c98b3) (w 0x1e9406180c508f2 0x127401387290862 0x316439480c90372 0x314612828a818b)) (q (w 0x10c401380c918b2 0x1da46238762818b 0xa2e0b3875f0eda 0x1b1c35a83dd1449) (w 0x406d868b0d1e 0xdc423c452d800a 0x18d44ff47a5820a 0x257406180da93ff)))) (q (q (q (w 0x2896013839b0d26 0x161c0d786b517cd 0x10c406d8be10d1e 0x9ac0ef41af8e52) (w 0x2af655e81e08d6b 0x1b0e3c686c30fb9 0x6e25f3c00f0e61 0x32426a84d70e52)) (q (w 0x192a0dcc43116c6 0x29641c481e518ee 0x135c61a86e90d66 0x11e461e8a0309aa) (w 0x2d8c01381b917ea 0x1ca406484310976 0x6bc061895c8373 0x10c42278027018a))) (q (q (w 0x11e41ee8bc8818b 0x1ca42188c31035f 0x12fc06484970372 0x41c36d869696c7) (w 0x1dfc1ee84790db7 0x26f41368277050a 0x12fc2968b630006 0x32421880c5092e)) (q (w 0xee45e440c58e52 0xf740dc83a10c96 0x113c0138bf508f2 0x32421880c50e52) (w 0x10c45fa81ae8a5b 0x125c06281b90e52 0x2d8e29684bf0192 0x18d40ac86ab14b1))))) (q (q (q (q (w 0xb7c17086d7067a 0x1dfc1ee847905bf 0x9dc1418285035a 0x2d8c4de889b04da) (w 0x324218852d097e 0x86a062c0c50372 0x5620dcc26d0506 0x1adc355821b80ca)) (q (w 0x14b60ef81e30306 0xd04296824f0931 0x1b5c31a81b90676 0x12660ac83408373) (w 0x1ab41c9806503b6 0x17bc322859b0e2a 0x6e60dc85550ab6 0x1b64355884f02b1))) (q (q (w 0x9dc19d8341064e 0x32c0dc82170426 0xf8423c8b57105a 0x29cc5e483dd07b2) (w 0x2f54064849b0e52 0x10c40628451097e 0x9dc14286da8197 0x1bcc0f2847904da)) (q (w 0x29cc00180290046 0x126c22884bf08a6 0x10c40648729018a 0xc9436640cb8196) (w 0x1940ac8c1a8373 0x31a433a8be50d4a 0x11e4081872914e6 0x2f5424d8bc907ba)))) (q (q (q (w 0x3240628451097e 0xb7a296c0cb0862 0x7940f082770506 0x2d5c29680290046) (w 0xf641f084791176 0x126c2298bc907ba 0x10c422884bf17aa 0x31606480c50196)) (q (w 0x11e2065c5b51729 0x192a16fc1e30082 0x10c434d452d8b1a 0x10c4456469b818a) (w 0x6ba36dc0c50daf 0x14ac2c246f38186 0x400f8025195e 0x69c16f458581b6))) (q (q (w 0x1b1c3398a5907ba 0x36c5f0868b0d22 0xb7e1a880c4834f 0x1612379c4970de5) (w 0x1a622c2c68d0d7a 0x2f84083801f090e 0xab419e44878b0e 0x28bc141853302b2)) (q (w 0x11c020821903c6 0x940b88be1034e 0xf8423c86bf090e 0x16143538bd907ba) (w 0x10c416f84530de6 0x1a6c0628a110e52 0x86606486db092e 0x28442188103035d))))))) (q (q (q (q (q (q (w 0x125c25d80c50432 0x2f2406442ad8192 0x1b12243c0c51422 0x564352869f0242) (w 0xf7423c82e1067a 0x226c1368283090e 0x161c2fb8be1044e 0x125c25d87290a76)) (q (w 0xb7c22982ad0192 0x166432082190862 0x69a090c6db018a 0x48401285330552) (w 0x125c50887290b32 0x114c36d82ad0192 0x31410c843105be 0x31606282df145e))) (q (q (w 0x32600780190e41 0x2eea090c1670fd9 0xf644f941a78546 0x163465e8bc90433) (w 0xab60d38b9e844f 0x6416fc01517cd 0x7d456885d6890f 0x15222c2c26b0402)) (q (w 0x1a662bc81890b3e 0x15e40c4859f0a95 0x187c4b487508d37 0xccc03c469f831a) (w 0x208c309865880f3 0x552353c6270666 0xccc4118b2b15be 0x136a36dc62702c2)))) (q (q (q (w 0x1c121ccc3970732 0x2c22379c00f0032 0xcd41154729866a 0xab621882ac8ea3) (w 0x1dfe5018b050d99 0x6da3f6ca191739 0x27645ed8325144a 0x1a3435e80db000a)) (q (w 0x9c26a84d7186a 0x289603f803c93e7 0x140440780d50e01 0x1acc29a81808e03) (w 0x17cc61a82bf1772 0x1dbc32586470772 0xd04125833c94e7 0x141c374877f8efe))) (q (q (w 0x113c26a84d70762 0x124c08e4adf8862 0x354224872f00ea 0x2d8e15689f29613) (w 0x1404236839b1612 0x10c422784d509ae 0x10c46214b0982ae 0x2f5661e89f2973b)) (q (w 0x10c422782bb10a6 0xafc29a859a97eb 0x192c32385f31772 0x1ba43898b6310a6) (w 0x203c26a84d70736 0x306e0628431089e 0x199c2e58701069a 0x310e218844f0a02))))) (q (q (q (q (w 0x3143538bd50ee1 0x203c218844f09a6 0x11245f14bd59886 0x203c06a850108da) (w 0x1e825eac2bb17aa 0x17cc15f4c598d3e 0x1654323818118d3 0x1e1432587a70b1a)) (q (w 0x2c245394b6396c6 0x30f4218844f004e 0x203c5ea8adf0a22 0x1a9c0628431089e) (w 0x2fd256fcc4309a6 0x2d8a584c80f018a 0xe6c60d86b30b96 0x135426b80c5186a))) (q (q (w 0x203c218844f004e 0x10c4227834d1612 0x1a7c3f24b0995be 0xaec5fa89f306ae) (w 0x10c4227834b01aa 0x28fc32543578f06 0x1ea41ab8797055a 0x113c40780c51612)) (q (w 0xab626b84d50862 0xbec56f8be30f05 0x1404062846d0892 0xd5e156880f01aa) (w 0x1dfc59581570e81 0xd5c53980d515be 0x10c4227880f004e 0x30f4374469f818a)))) (q (q (q (w 0xd5c53982fd0d3e 0x203c2278027055a 0x31421884d709aa 0x1dc41a88c58855b) (w 0xd2c40780d5018a 0x2f921abc431089e 0x1dfe089869f80b6 0xaec4f9c3dd18e5)) (q (w 0x203c218844f004e 0x127624e8646947f 0xd5c51f8a739792 0x27ca1abcb9d055a) (w 0x203c218844f004e 0x31442989f394e6 0xd341ab82bb055a 0x2d121abc431089e))) (q (q (w 0x15d43d14a3f8aea 0xf741f0854b0aaa 0x5b429a8bc90f42 0xe842f985ef057e) (w 0x1e14325858b0c8e 0xd2c15680c50ee2 0xd5e2188357089e 0x2ee415f85351829)) (q (w 0x35c0d382a30c96 0x29ce218844f08a2 0xab4062835713e6 0xd5e218844f187a) (w 0xafc60a822f0675 0x3144d3878293e7 0x269c3f24adf86ae 0x35456f8b870dae)))))) (q (q (q (q (q (w 0x191a36bc357101e 0x30b45b64adf98d2 0x2c2632583b90742 0x113c36b82d90ede) (w 0xab41ab880f0862 0x1b6c3cb4b2b818a 0x203c06a86d709a6 0x2c241ab8b2b05fa)) (q (w 0xab4218880f089e 0xb4a156c35705b2 0x5521abc16902ca 0xcb432d86d7976e) (w 0x203e4d2822b0c46 0x2fb2584c3351615 0x19a585c623066a 0x3140fb8be50512))) (q (q (w 0x203e584880e9657 0xab25a2c2fd0db5 0xcd44b04b638976 0xf645724b6d8456) (w 0x3c425f8bc907ba 0x31442982ad092e 0x12fc5e44b8796c6 0x2e765b182ad092e)) (q (w 0xe3a5eacbe30ef1 0x3c3824be3889a 0x1e043308bf9002a 0xd4c336867f1656) (w 0x48c0938be31092 0x134c06287450482 0x4141ec83d50962 0x2f8e1ee8b930206)))) (q (q (q (w 0x2f545f182ff0efd 0x314236844901e2 0x2e1c5b182ad173a 0x187c0c68a3e96c7) (w 0x1f9e16787e6947f 0x2e1e5e483dd1725 0xcc419588cb1081 0x48407886271986)) (q (w 0x2e1a090c2fb055e 0xab425f84bb092e 0x44c34f8bc88663 0x12ec25f84970d3f) (w 0x182c4694841855a 0x2fe458489a5002a 0x2cac3ca86610d36 0x19b45e4867f07aa))) (q (q (w 0x22c419883530206 0x114c398834b007e 0x210406a80e301de 0x125c25884d30862) (w 0x12fc3a480c50ede 0x2d8c15684bb0f1a 0x1a6c584822a9083 0x19fc59587950cc2)) (q (w 0xd2c01188b10cda 0x9045f28cd5024a 0xcc43d281031792 0x125c25884d30862) (w 0x1e3425f87490ede 0x2d8c06282ad0976 0x254434814e8663 0x1e3c2c282890e5a))))) (q (q (q (q (w 0x2f2411383e103ee 0xd2c330879509a6 0x42c22987310a42 0x35407180ef021e) (w 0x12fc3c688410662 0x12c426984310976 0x2d8c3b782ad092e 0x26405a410b818a)) (q (w 0x6244b98206844f 0xcac30286171162 0x70403682ed05e6 0x3bc22987310696) (w 0x189c3a480d501c6 0xbf436d833185fa 0x3143b784d30862 0x42e5b1810b0f0a))) (q (q (w 0x161607180ef0e49 0x1b6e14782950455 0x11e40d38abb19a9 0x1612420c43107ba) (w 0xbf45a28333108e 0x1de45ce88410f3e 0xab426980c50976 0x2e7c22948418216)) (q (w 0x2f2426d83b70e06 0x1abc0c044db892e 0x211e2268cd48e07 0x211c22982791575) (w 0x2f241ee83d908f2 0x140424b843104f3 0x42c15684bf1082 0xe3c02284da8217)))) (q (q (q (w 0x8aa26dccd5072a 0xb3c194c32f0652 0x1afc0d187e505da 0xf845ba87eb0ab6) (w 0x2f24157876d07ba 0x1e0c24b879705f6 0xab425d84bf018a 0x10c413c810b0f52)) (q (w 0xab425d84bf092e 0xbfc078869e84f3 0x12fc0628783092e 0xb3e08582ad0976) (w 0x1edc1ec844d09b5 0x9e416787971792 0x125c21884bb097e 0x1142085c10b055a))) (q (q (w 0x53a101c4310406 0x42c5d64279824e 0xb3e27e8abe855b 0x1d32197c1230481) (w 0x136e0b4816710c6 0x1de234fc81108a5 0x144e23684490a26 0x16d45cc81ef0bd5)) (q (w 0x1e8c1fc81130aee 0x19841b4836f072a 0x44c2088c0483df 0x4840f783950f4e) (w 0x1dc43f3898a83df 0x1134618801f03de 0x136c258804901aa 0x1f9a0f7c0c510a6)))))))))) (q (w 0x136c3b8898b01e2 0x17042ba85668e9b 0x1e8c4b488cb0c46 0x22cc1b7818d1622) (w 0x1d3426d83690242 0x7bc22980f1018a 0x12c4062843110a6 0x243)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(22,14497022085),(60,9408668240540165546146),(89,14647097629632178044934),(98,5839167529),(100,8043708269823003770934),(101,9408924972660920434886),(128,8117526774614708363397),(133,6376054869),(144,42373706355967420031384251649845788695),(149,1126021967399051411),(151,74357424381469331744735380),(173,16617114660564635238629881849370001412),(174,131406002446470),(175,609136625549358436973200851078),(176,100616656552071),(177,9076653871010986516646),(191,10773132750418941878276),(192,10773348923201055662084),(193,10773348927599370608644),(204,810742502202318980),(205,1026919682631073957),(206,1026915284316102788),(207,1026919682362613892),(208,1026919682631049348),(211,391858251249393671),(215,29017724957496905730457622),(218,17531416839961858464342022),(219,10847144907794660253702),(220,1819488887966720044),(230,819750800968704134),(231,250091091644622525645348741157),(232,1035923583082487942),(233,98410451886118),(243,8523395679932774809762),(248,126457663250575),(251,62128782958640),(257,423388948346871860),(266,99517144924305),(268,62129655504975),(269,1297089471992569865),(272,1035923583082487951),(275,792729751416569992),(276,37936372719621),(277,102266259734690),(287,8892402627796626940069),(288,999920074428203156),(298,980481758603432138102689423374),(316,14899961998),(318,56631426015279),(325,89617714692196),(333,55531042127892),(334,53332622925904),(335,161082346160172),(342,6510272597),(358,846777897163456660),(359,5192928283521803777459652774052014),(363,1107989974287311029),(366,441397847418920998),(367,8043708269822869651508),(374,104465954168998),(376,1040435979876753580),(378,51682885672982),(386,7248511027),(394,9076897086833086128283),(395,15089828495700107870212),(404,105015642783906),(405,1148522920622260386),(407,999920074428154003),(408,631404735033380366275081551924),(417,887298196832829572),(418,896305396087570564),(419,950348591616016516),(420,124804368744580),(427,1098979476296196244),(434,116561924366468),(435,125358017388676),(443,3320805793169309999122),(449,117661570228358),(450,126457663250566),(460,192420978090061),(461,224306412503116),(463,923326993851793540),(464,745557),(465,932334193106534532),(467,9408965512753544028350),(468,986377388634980484),(469,30528513243084470869868548),(470,119860593524899),(478,13221568582),(479,56631425835015),(516,1837530776884428881),(517,53331481591825),(533,131956429430928),(534,1071984270166769830),(547,981902380739747986),(561,990910679573102740),(565,9261364524272049627284),(574,15101255878),(576,122060287959238),(579,981897982156111924),(581,9003024538847128756372),(588,158336117243920),(589,52232909922324),(590,6376095835),(608,3542193746401240399948),(621,140200081907766),(622,427891448395448396),(649,8264956549336830484520),(654,9408924968811891458255),(662,7584129116),(665,4021845122763840700453),(677,1062977070777794724),(680,131401304367238),(693,125906229469331),(695,1026939476591943827),(705,29319882584885822614781996),(706,123155302629472),(707,391858250309730311),(708,34088551882793),(722,131957301805228),(723,130307430383788),(739,1080995317645164718),(740,1144046262788145326),(752,279808000370424894123485380652),(754,67627347927078),(795,56630687752199),(799,139654822838458),(804,67076988043341),(807,7248502869),(813,1153061708313116862),(814,125355601207437),(820,213856219611140),(821,1148555905367113890),(822,216055242866692),(823,218254266122244),(824,14899724475),(825,213858904293420),(826,222652312633348),(827,3318039),(828,224851335888900),(829,945855437886095507),(830,145686498689028),(832,3318025),(833,9408920472359358152894),(834,3318029),(835,3350797),(838,3252501),(840,3318037),(841,3350805),(842,3186967),(844,9003096601389706879145),(845,1085493417432424617),(846,3350807),(847,1825632291588185269474649077596166),(848,990904630581239956),(851,1153061707239063735),(853,3318049),(854,3350817),(856,3219749),(857,3252517),(858,97309530832932),(860,3350821),(862,3252519),(863,60480052568134),(865,123151745204276),(866,216057927548972),(867,213861052039244),(868,217707194990636),(869,216060075294796),(870,222105241501740),(871,224854020571180),(872,9408920472359358152767),(873,220458121805900),(875,1080995317645295806),(877,1085469776657326242),(879,3252549),(880,3318085),(883,3252551),(884,222657145061452),(885,218259904036963),(886,217709342736460),(887,224307217989731),(888,3689794720588882346055),(889,8043708269822064246824),(890,33853465129440271045066768),(892,158336117358633),(893,67103352950438942177542276),(895,3318111),(896,828715663924846677),(897,14315123785353289572356),(898,756685010740740136),(899,1026900988382969956),(900,954843394345042004),(901,139647775719556),(903,1080944183911415920),(909,963850593599782998),(912,819735405523927094),(913,1035908187637710950),(914,1008886589873487968),(915,2056284),(916,1153061708514443439),(920,810728206269186100),(926,33853612703391211319574572),(929,9261364524271848161428),(931,990910679572062229),(933,1153061707440685272),(935,9003042556542897651821),(936,1148522920823586978),(937,936844941103079560),(939,1153045214430691535),(941,14497021973),(944,8781695141208258961583),(946,14647106637931078631428),(947,13355786320),(949,9408965504507341103294),(953,55529901039652),(959,828743701135794255),(963,55529901039657),(969,98967322140813),(972,1955562061586669551620),(978,47834259185671),(981,1955562061588078952454),(982,604183654732200676539210301577),(983,8560329705973257527462),(984,1040457421293019305),(985,77380144857964065217847501),(986,1148541615004549255),(987,3691421716),(988,7969952807730374058131),(993,88255274414892394825711620),(999,55528894341140),(1004,127006345191605),(1008,261235719173980169),(1014,88859848212345678522023959),(1015,247724370938896420),(1017,56631157776466),(1018,310770916827136005),(1019,95118830026900),(1020,59379802611780),(1021,108313439240333),(1022,9408812373322977894598),(1023,463909248217432086),(1024,56631157776406),(1025,1071984270166614182),(1026,1153061708313116883),(1027,67624126308374),(1028,25994192765705135744663556),(1029,34088551882774),(1030,1144019320726470803),(1031,9445881515600564813986),(1033,103366240919692),(1034,9003002018649834406069),(1035,77077913186856835860447374),(1036,114358941237381),(1037,977373484559269928),(1038,77380661380308377741394082),(1039,140200082071718),(1040,55531511914532),(1041,140200082071730),(1042,30240126828564),(1043,135255031472338),(1044,1013430876733325493),(1045,1148549858522431542),(1046,243207025469734916),(1047,118209782120595),(1048,12349513864),(1049,30240126607365),(1050,12818186272),(1051,140202229817542),(1052,3320765255823988736044),(1053,50583239294981),(1054,1098981675520925843),(1055,9002970478057333629075),(1057,120960709206197),(1058,1148522370933645490),(1060,47834460618772),(1061,74357498236005667501957255),(1062,9408668240540568223906),(1063,43985163067409),(1064,9999908916),(1065,101708449873960),(1066,105015844151461),(1067,115460667506835),(1068,115461003051155),(1069,14295687315),(1070,9003002016999425859732),(1071,56631627382820),(1072,116010826260646),(1074,46733808001044),(1075,118209849516195),(1077,9371954918370892693659),(1078,74357940935341591244529842),(1079,90712930852902),(1080,3136320334185749331972),(1081,255032272667680624427061526532),(1082,73753330478608783041462468),(1083,9002970490152766570589),(1084,1941626),(1085,631423777164660393161266053190),(1086,72544109497576525491961989),(1087,3691421732),(1088,178676679950412),(1089,67627213692964),(1090,53332488618001),(1091,34088551882790),(1092,1144036363358027918),(1093,486444291267928132),(1094,74357940746170613403762836),(1095,75566866777478066511241399),(1096,74357940935341591244529847),(1097,9003074085041039228997),(1098,454892702644117542),(1099,51132458647620),(1100,51682885673030),(1101,22542538678277),(1102,463926291520200745),(1103,1080989267109191734),(1104,62128917225504),(1105,633898146676441616215547707565),(1106,9445818464106941382829),(1107,9408924972660719100111),(1108,9408965512754617868478),(1109,8188207149),(1110,55531511914578),(1111,15905800284),(1112,1026919676791791668),(1113,1026920776303419446),(1114,67076383940677),(1115,604184562976222497391429124263),(1116,1040433780048076967),(1117,495452588557656105),(1118,53332488224785),(1119,8254824468),(1120,6174449684),(1121,75566940623001156505264275),(1122,62128917102660),(1123,495452588020785190),(1124,67627213692996),(1125,103915996954786),(1126,753747),(1127,6174711876),(1128,55531042111558),(1129,140202498285778),(1130,73753035317191154129543332),(1131,9002839869819446468756),(1132,8228040575630760312968),(1133,436895898602676292),(1134,1148553160883396798),(1135,30240126844950),(1136,9002984002601855197205),(1137,45633423851542),(1138,8560320698775009263749),(1139,67077793423452),(1140,12349415557),(1141,454892702174330888),(1142,120958896734355),(1143,936845491127328910),(1144,753715),(1145,8892267487367984693388),(1146,1031445275444158597),(1147,75566940623001156706558099),(1148,1148553160883421371),(1149,72543814246061062355009672),(1150,103915929829531),(1151,1085481870748164238),(1152,120960977436820),(1153,9194569796),(1154,999917878962200759),(1155,113260906021007),(1156,2751725585),(1157,9003056068993060806820),(1158,59928753053704),(1159,8302025743849005637831),(1160,7584129041),(1161,9445818464106941358256),(1162,60480052420678),(1163,495452589698629654),(1164,62127104729096),(1165,1148539964663128218),(1166,936845491261546632),(1167,990895283725566097),(1168,631419243840446821342454792354),(1169,9076811514592278274246),(1170,1108004270018969747),(1171,55531041751060),(1172,1013428677709955220),(1173,9003074083391569952837),(1174,60480052568102),(1175,9076694401758298259591),(1176,1144046262788087982),(1177,990895283725705364),(1178,56630419439654),(1179,16108069005),(1180,131398552305702),(1181,67627347927110),(1182,9445818456959444779215),(1183,9445818456959042117839),(1184,8188207205),(1185,9076870067985174544455),(1186,62129185521700),(1187,62126970511368),(1188,62126970707985),(1189,99515802632276),(1190,56631627538470),(1191,131398552535110),(1192,463922444504588329),(1193,56630687612950),(1194,74357129229057796803936294),(1195,1126004373065261234),(1196,1108009218291196117),(1197,56631157776422),(1198,56630687973398),(1199,9076843046387410083975),(1200,122058542801031),(1201,972894631594852533),(1202,609139043659283615057878253734),(1203,77380661366797577248817318),(1204,1022418282630906004),(1205,8781690634858913120422),(1206,118211795779765),(1207,9408911461862038323366),(1208,1148541614534877382),(1210,43985028849681),(1211,62129655119889),(1212,1040432681274720391),(1213,60480052453414),(1214,122058542801041),(1215,8449437547608159715461),(1216,135252212621487),(1217,1040435979876753589),(1218,1148541614534877394),(1219,9408965512753543889007),(1220,131951059410985),(1221,9408668240540769550498),(1222,8892344050210917417096),(1223,990895283188695173),(1224,56631627399206),(1225,1080961229026295973),(1226,792725353370058887),(1227,9076897086833086054523),(1228,9076870068535266418886),(1229,73752444949314401467441285),(1230,633902378211998707192077582498),(1231,77380661402821421431185430),(1232,1004359347591372841),(1233,9261364533069014925476),(1234,77380661402821424854696098),(1235,17114259637),(1236,1035926876180766772),(1237,9039976579837755703462),(1238,139653278244933),(1239,62128917037073),(1240,66498890031610684440100996),(1241,6778658893),(1242,55528894382121),(1243,604181237950323938583386914886),(1244,62129185398825),(1245,860283745827127432),(1246,26391030702085),(1247,7248568412),(1248,59380406648868),(1249,62128917086216),(1250,46733808017428),(1251,31131795439656287464644612),(1252,91812442480676),(1253,495452590436704297),(1254,495452590638030889),(1255,1148555356550946997),(1256,7583637536),(1257,5704917069),(1258,968371786755506323),(1259,14429888659),(1260,47832917008403),(1261,53332421550148),(1262,45633893752854),(1263,14026309640),(1264,122058542555271),(1265,463924642386993193),(1266,34155881006742070077235208),(1267,936845489248206981),(1268,247725470047715335),(1269,139652608147660),(1270,130299712094288),(1271,792728651904958600),(1272,792728651904909447),(1273,30225433125349140077887494),(1274,9002970490152766119957),(1275,62129320009813),(1276,62129789739056),(1277,131399223615536),(1278,8412706206641659805877),(1279,53881573171255),(1280,118761685901510),(1281,753723),(1282,9408965508355497582782),(1283,972895731106496695),(1284,90712461066248),(1285,75319768064038),(1286,463909248687333417),(1287,279253416621113366),(1288,6778691661),(1289,1108007568553853107),(1290,6778396717),(1291,1837521980522930254),(1292,56631425687559),(1293,59380540940324),(1294,56631426277455),(1295,105007051849766),(1296,77380661380308928101482672),(1297,59380540940356),(1298,7231862348606625349765),(1299,968378385771675814),(1300,999917328870719671),(1301,56631627014151),(1302,8188108845),(1303,7248584772),(1304,122609976393782),(1305,53331616120840),(1306,108312969494662),(1307,53330877489160),(1308,9408965504507341160638),(1309,108862792409223),(1310,1026940575633997924),(1311,1040457421158785193),(1312,6174416941),(1313,981897982156251301),(1314,74355948493304295439278088),(1315,53332622827552),(1316,9003002017000365523125),(1317,9408947493956987895931),(1318,1085481321462112396),(1319,55529028624425),(1320,33853944789827131569438764),(1321,9445818460806795624557),(1322,753755),(1323,77078097884011944036024486),(1324,222105241526313),(1325,74357830281905344559374511),(1326,981902380337037398),(1327,283758665985802284),(1328,9408947493957323702462),(1329,91820294217736),(1330,6107603012),(1331,55530034888709),(1332,463926292258414633),(1333,73752887684684622807072900),(1334,454892702778163205),(1335,1085481319381696648),(1336,62129655373895),(1337,3394592769463074332712),(1338,9408924968812025708689),(1339,633902378211985201893505482950),(1340,122609976639572),(1341,110620881945344067928195118),(1342,62129185620016),(1343,77078245480477032680317118),(1344,1080987069898653895),(1345,53332622442513),(1346,1783460090746355756),(1347,9261364504478491115668),(1348,508962289740324932),(1349,8892267488467496321164),(1350,73752444949314404689027219),(1351,463901001410486308),(1352,633902378359595187678180262094),(1353,8523395679932774629508),(1354,990904630581035153),(1355,1085481871150817420),(1356,9445881521099734130863),(1357,792713258406576263),(1358,6778798157),(1359,130307430326404),(1360,56631627604047),(1361,463924644199129120),(1362,2990405),(1363,8560081976655523119113),(1364,56628540227631),(1365,463901001544548359),(1366,56631426162767),(1367,13355319364),(1368,1765472634030112814),(1369,3020161041),(1370,88255311515560969450618884),(1371,77078097798420452780769318),(1372,131407277514886),(1374,7010591510949131485192),(1376,62129789771824),(1377,7584186385),(1378,122601385640006),(1379,6778749013),(1380,7584129092),(1381,7584129109),(1382,55531042029576),(1383,3136189716049103593478),(1384,1044961020786016365),(1385,8892375604549394137252),(1386,508966138030718993),(1387,508960090381090833),(1388,6198763614035793461288),(1389,62129319985231),(1390,56630687957060),(1391,6174449700),(1392,936845491127328904),(1393,7859159753297432559764),(1394,101165002522694),(1395,73753367372096930460377261),(1396,62128917299292),(1397,12348203017),(1398,92368977051688),(1399,9003074085041173471396),(1400,1247550429136035916),(1401,12349218949),(1402,55012323650655255618715782),(1403,1108004270019092678),(1404,91816133959767),(1405,3556933651),(1406,55531914567716),(1407,55531511914516),(1408,436899747497435168),(1409,53332421566496),(1410,6174384160),(1411,463901001544704022),(1412,140754602934447),(1413,1148555359436914863),(1414,6778789973),(1415,122059683774639),(1417,9445881521099398504670),(1418,17114521813),(1419,8892118853186917335176),(1420,1013431976714764369),(1421,9445881514501254799550),(1422,9445881516150522241214),(1423,122059818131646),(1424,1040450275608510662),(1425,77078097838972647616594086),(1426,1153061708313141438),(1427,463901001477644326),(1428,1108004270019068111),(1430,9002984002601856114836),(1431,53330475032593),(1432,29140078370836),(1433,8302007727800557535380),(1434,999917878962151559),(1435,604184865318429938479590047876),(1436,9999654962),(1437,1153061707440685264),(1438,9003002018649833898131),(1439,77380144857966262831538351),(1440,1013428677844263047),(1441,604185167070210948325298184340),(1443,1013430876934635727),(1444,9003024536647971258516),(1445,14496727049),(1446,1153061706366836926),(1447,1013431976446263501),(1448,7584202769),(1449,131957301805245),(1450,1108007568822436055),(1451,62129789599785),(1452,936861434247258248),(1453,1085480221950484616),(1454,1062977070777794597),(1455,128108541542441),(1456,77380661380308926557970608),(1458,1107986125593821247),(1459,135254628827351),(1460,1107986675685179539),(1461,140200014921894),(1462,9408839378975273009287),(1463,6509953041),(1464,1648379043718479911),(1465,1148555359906676919),(1466,1040432681274720425),(1467,959367887847833764),(1468,1450046),(1469,8449437548707872800916),(1470,60480052543575),(1471,279253417023840293),(1472,891803995416363143),(1473,391858252256043027),(1474,1148550411634647238),(1476,423386197419933718),(1477,981901280825409620),(1478,9408924944619749523601),(1479,60480052568151),(1480,116558232862804),(1482,9408911461862038323398),(1483,9445881521099398504638),(1484,9408924972660920205478),(1485,604186074354943536044875022504),(1487,1842018980395655174),(1488,6510256196),(1489,117110136324243),(1490,10256777048639016419346),(1491,36875742730930105991970822),(1492,9002984002601856041107),(1493,1008923978503749780),(1495,123709958054086),(1496,73752924623204367514050724),(1497,30239724142609),(1498,6174384165),(1499,131957436235919),(1500,50581092057133),(1501,391858251249369095),(1502,11073396786),(1503,1148522370866495654),(1504,10846928735012546469897),(1505,8560118013149324804231),(1506,140202833797318),(1507,9408668240540567207968),(1508,432397797070323788),(1509,9002961468658854166676),(1510,130306356584580),(1511,1130538761300140230),(1512,77078097870495646521802942),(1513,62129185644621),(1515,1148539965468762310),(1516,217709544120398),(1517,47832447107091),(1518,67075914219597),(1519,1648378493358686247),(1520,234198726703366148),(1523,65894058146388948185825332),(1524,14315123789751604518916),(1525,131951059804241),(1527,7584129060),(1528,981897982155816976),(1529,53332622876752),(1531,1148541614467727558),(1532,1153054010859307213),(1533,62127776063527),(1534,999917878961578119),(1535,1013429776952729733),(1536,1022438075987951764),(1537,53332622811168),(1539,30829305680793252013326340),(1540,2140029502323630850052),(1541,2089330841746017833618149363326980),(1542,382836208453361669),(1543,201761591705604),(1544,74357719601440899483492518),(1545,161079661477892),(1546,30225101070441715888963590),(1547,1008926177124515936),(1548,3320765255821304053764),(1550,53332153065540),(1551,463926292795285545),(1552,999917878962176183),(1553,999917878961954963),(1554,243207025671061508),(1555,130306893258900),(1556,999917878961668231),(1557,51682885648463),(1559,55528894382125),(1560,234199826416320516),(1561,29319587445990592503398404),(1562,1783478785128718412),(1563,1031424932129947781),(1564,1067476821644869837),(1565,9076870067985173766183),(1566,6174646341),(1567,9076870067985174806567),(1568,53332018872340),(1570,3394583758416468148230),(1571,1148550411634647206),(1572,454892702644117512),(1573,9076870068535266394247),(1574,9003096605238333579460),(1575,609138438938087858917432672390),(1576,463904850171043881),(1577,463901001410486280),(1578,1108020213407473862),(1579,6510190624),(1581,3959857188),(1582,34156176199688195385278510),(1583,47833319546887),(1584,9445881521099197178046),(1585,6641575525653079162932),(1586,549493033964576787),(1587,9999671349),(1588,8254824484),(1589,423386199232012307),(1590,26391030841361),(1591,77380661294669605875671081),(1592,122058542735495),(1594,14497021961),(1595,10773389486384832880644),(1599,67627347927127),(1601,74357129233564150646890662),(1602,9076901570639759335590),(1603,56631426146372),(1604,1157557060730872023),(1605,27203708975712865310138412),(1606,8707908163813708046500),(1609,14899372174),(1611,34088820334630),(1612,387322213545590788),(1613,123709353820308),(1617,6778740821),(1618,200664764760108),(1619,201764276387884),(1620,2140043011473245519876),(1621,55528357437448),(1624,463926292795170823),(1626,143617668984422448746939432964),(1627,62129655382057),(1628,7583809577),(1629,12818718761),(1630,7248535643),(1631,1837530776884461600),(1632,884795),(1636,7583809581),(1637,77078245480486930365546686),(1639,34155475169369098174210092),(1640,122060622905485),(1641,30829748429675369062522886),(1642,6375989316),(1643,13221224527),(1644,999912379725963408),(1645,119989097577945141587787799),(1647,135256373731543),(1648,118757189099655),(1649,4161085457),(1651,463918594536169513)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x198439584110f01 0xfe4382852300d2 0x19bc1bb8395003a 0x1dfc091805b17b2) (w 0x3c427782410226 0x12dc25880c50e8a 0x1c3c277832e83df 0xe541fc8b3a8e9b)) (q (w 0x1cc02d874d0cc2 0x1d8a3a6c11300da 0x1984277836f1626 0x1d341ab87690bfe) (w 0x1ce42b5801a8e9b 0x251c036807500e6 0x30c4012874d128a 0x16c2588049089a))) (q (q (w 0x124218869f0226 0x48408184b7097e 0x40c02481ef01e2 0x9ac41a41ef8242) (w 0x1cac04a80bd02aa 0x19843c0894702b2 0xfe428f85230222 0x7400f8705072a)) (q (w 0xe6c424866f0d5a 0x48c1b5837717b2 0x1d1407884ef0482 0x48408181ef05fe) (w 0x11d402480c50a26 0x12fc25882f50862 0x1cc2090c203096e 0x26a40398b75056e)))) (q (q (q (w 0x1e1419881610226 0x7be3b7843110a6 0x1a7a198c1230e61 0x251c3ca451381aa) (w 0x148c04a86610e5a 0x1b40e283f900b2 0x7400f8731072a 0xddc5ec88490cde)) (q (w 0x9044d4812306d6 0x1dbc25b84b106d2 0x144c2778749018a 0x4843c681ef0206) (w 0x12410184bf096e 0x31421882f508ea 0x13d427e8c168243 0xab4085812083df))) (q (q (w 0x114c15383768243 0x80e1d084310582 0x2b3c539836b17b1 0x80c06180d90cde) (w 0x2482101c049018a 0x8ac45c8b0b0c1e 0xdde00a86f2855b 0x11d2064c0150191)) (q (w 0x48417a82038406 0x1c02090c10b0862 0x16b42ec45138976 0xc6c36d85ec8d3f) (w 0x162c12081430a2a 0xfe429e81230aee 0xe5425880250fe2 0x284445683ab1222))))) (q (q (q (q (w 0x1c2c2b587e5135a 0x44c02d807300da 0x1fac10a8741022e 0x11d4024836f06d6) (w 0x144c17a87dd0186 0xbfc3b6810b0862 0x35406281210f06 0x26b451f87ea842b)) (q (w 0x114c23a834b06de 0x4843c1810b0862 0x80a062c215018a 0x1e5c08582f50862) (w 0x6da062c121018a 0x2f6c4ec810b849e 0x80e00b832e8243 0x148a10ac233057d))) (q (q (w 0x19c41154241882e 0x57c2b642f58652 0xcbe498856882bf 0x15a21d5c4d3130d) (w 0x9740aa44538b72 0x8ac33589ce8a27 0x1b6e0ab88bc8d5b 0x27c2379c34b119d)) (q (w 0x2324473470180d6 0x1dfe036870a8e9b 0x1f9e2a68bcd0a91 0x204607888cb0599) (w 0x15342a480391799 0x1c061498700906b 0x3172420c1b10aad 0x133400c48478b26)))) (q (q (q (w 0xf6c2eb4849898a 0x22401e48638bb6 0x22e62e2865e90d3 0xb7a45ec3f9155d) (w 0x2b4216fc4c51092 0x16fc1c148c98696 0x5545db865e928b 0x261e01489c492e7)) (q (w 0x322a4e7c92f0689 0x68c17349f18646 0x12fc25b8838947f 0x2aee652859a94e7) (w 0x19c255fc4ef0d4d 0x10742934671865a 0x2b460938140959f 0x15c235ec6bd1869))) (q (q (w 0x104c2ec4b118c2e 0xa4c146822a9657 0x2d1614f81809677 0x30225b1c3f9071d) (w 0x2b525bac323064a 0xc8c0dc4ad58512 0x13d427e80c88373 0xfac1f185228193)) (q (w 0xfc41fa8888970f 0x103c4ba4b938b86 0x2eb611d8198973b 0x1ad2197c32f0ad9) (w 0xa4448e46b58346 0x2f363158c10923b 0x1d42096c12d095d 0x26458b432d865a)))))) (q (q (q (q (q (w 0x2bbe2b98aee8ea3 0xdda58bc245027d 0x17043b04bd589ea 0x17862d585e097c7) (w 0x1b5e19986d716e5 0xafa5f2c08707a5 0x12ac2234bed82de 0xad4447831901a2)) (q (w 0xc6602e81e281a3 0x28404e8267189d 0x12ae0798b9084cf 0x24125c8c4f117ad) (w 0xabc61b4905891a 0x2f0e17e8bc297af 0x296a48dc4fd1235 0x18b46414a5b8c56))) (q (q (w 0x1e617e807897eb 0x2232356c8cb0d59 0x13a40f3435786ae 0x2e4e2df8b9283cf) (w 0x2c9a133c25f04cd 0x140904b278362 0x79e24781e68243 0x159a101c0e30405)) (q (w 0x18c60c4c0587c6 0x184c17b4c11880e 0x25f417a4c198c0e 0x30441c8497d8652) (w 0x329c2d94c11871e 0x30b609381509837 0x22e627e83351171 0x50261bc06f0229)))) (q (q (q (w 0x13f424344a98952 0x1ed400c8be69887 0x1b3a5f3c4eb09c2 0xd92627c27f04e6) (w 0x16d44b74c598782 0x25be0b3816b0eda 0x215a62ec6e10371 0x5f43cc4c73887e)) (q (w 0x118a3e7c7cf058a 0xd8c4728037806e 0x31ee04d815498f3 0xf9405e4c7d89da) (w 0x176a640c09b02aa 0x562641c233045e 0x96411546ab8d56 0x14bc0c788e49917))) (q (q (w 0x32461e08366991f 0x1aa636986a902b1 0x1b4e19582b505ed 0x23b264ac2a50581) (w 0x10645c548ed81d6 0x327e1d78838993b 0x414173804b08f5 0x32961b483909943)) (q (w 0xd0a653c28303c9 0xd741d680150032 0xd2c6004cad86c6 0x32ce36e835a995f) (w 0xa8c0ba816f02b5 0xd401880b682b7 0x10dc23b4cc386ce 0x19a434580dc998b))))) (q (q (q (q (w 0x331c01282be998f 0x31ae21c8c6a999b 0x331c612843908ed 0x3396018811499bb) (w 0x33a614282890e55 0xdfc2b883f500b1 0x39c07b872499d7 0x33be04a80b699db)) (q (w 0xb124f4c10513d1 0x1d1e0ba87870e8e 0x1eda602cc050bcd 0x331a666c2a3199a) (w 0x162c4954cf1937a 0x205e04c88169257 0x11d2583c2a3160d 0x21ac0aa4cf38bea))) (q (q (w 0x21ae04c8c81029a 0x186a427c40f109d 0x5a40b583ad087a 0x33de2fc87f299eb) (w 0x14ea67cc4e11625 0x1fca67dc17706aa 0x16a45c74cfd886e 0x34061bf857099ff)) (q (w 0x1caa2e1c5c30392 0xeb41a340b98172 0x29642c386749a07 0x17e415282a7004e) (w 0x5d44da8787058a 0x341e0328ca69a0b 0x2d8a684c89b10e5 0x68c60c4d0b86de)))) (q (q (q (w 0xa46148822a9a1b 0x331a2e2c5c50cb5 0x17c43f94d0f98d6 0x344e1518bec9a23) (w 0x60a68ac25314bd 0x1b240ef86b30042 0x345e2d681ad18a6 0x223607c82fb1119)) (q (w 0xd0419e827f0371 0x346e03481129a33 0x270a68ec32113b1 0xc5a68fc06306aa) (w 0xdd435f431798d6 0x20ac3ca4d218b56 0x348e21c84789057 0x15fa692c0f308c5))) (q (q (w 0x5b42a7854b0a5e 0x176c0f2834b0b16 0x25d6143806512ea 0x1b72693c06303c1) (w 0xbec1ab4d298cd2 0x34b6073870a9a57 0x334a3b2c1030ec9 0x202c17383250646)) (q (w 0x1b2c1288ab09a5f 0x34ce5c7894d1a63 0xe4c1c7802306b5 0x34d436f8c349a6b) (w 0x19bc3b28d229a6f 0xe3c1aa834f186a 0x238a69cc36f0c6e 0x2e0a471c7a50086))))))) (q (q (q (q (q (q (w 0x18dc6638b838872 0x2e0c3364d3b86de 0xe4c01180670cfe 0x2e0e1b78637071e) (w 0x151a054c0a90681 0xf042a349ed93da 0x30042a343c5878a 0x34fe21c882c9a7b)) (q (w 0x234a6a0c4910a3d 0x13c17b4d43887a 0x27764ee895c9a8b 0x351e4a681a3103d) (w 0x1b2433a87651555 0x1dfa6a4c3230372 0xb842ad477f81ce 0x15c1c14d4b922e))) (q (q (w 0xaa6a6c5670ad2 0x72c17b402b82ee 0x2a6e0348a9a9a9f 0xe426a8c0c3198d) (w 0xd8c2a74d539286 0xd8c42e897e9aab 0x35560cb8d549aaf 0x270a541c1571505)) (q (w 0x2796206828513ca 0x414603817d057d 0xa8c44389d905ca 0x15941f685c69ab3) (w 0x184460c848904c2 0x171e31386590cb6 0x1342544c3511511 0xf0c28b8d5b894a)))) (q (q (q (w 0x357605f8147027e 0x24226afc4bb0c8d 0x16dc4cc490982ae 0x32d60d28cb49333) (w 0x35863378bd9198d 0x2c7e2768b1f0a3d 0x166a6b1c0251689 0xf646794d658772)) (q (w 0x13e41c24cf3955a 0x1340514d67890a 0x35a60a8814d07e6 0x15a42b380570399) (w 0x35b613283369ad7 0x1e2a6b7c05705ed 0x32126b8c789018a 0xd445114c858bfa))) (q (q (w 0x152411e8b9a9ae7 0xda42d489649737 0x29740628b8a92cb 0x35d630a85709717) (w 0x35de1f180150709 0x350a6bcc63909a1 0xdec5ca4d43898e 0x163460a4d7b8b7e)) (q (w 0x15c6234d7d8b2a 0x13242304057970a 0x343c66e4d7f995a 0x343e2c5864a99bb) (w 0x355c4b4854f0962 0x355e310819706c6 0x122a6c0c4b50735 0x34a245c62101fe))))) (q (q (q (q (w 0x1e6a6c1c443056e 0x25d26c2c79d018a 0x9945e649758822 0xbc610e81c705e2) (w 0x361e31a8633108d 0x152a6c4ca9d1071 0xb040b685f310f2 0x5ac2b64d8b858a)) (q (w 0x13141d64d8d82ce 0x5ac0b3896a9b1f 0x219e17d886692d7 0x363a5a7c41f169d) (w 0x152c3af4d8f899a 0x107c62c88d10b4a 0x123c6c7851f07f2 0xda40b2821f09ce))) (q (q (w 0x15b4111893106f6 0x1da43aa8b510036 0x5ac31485690b52 0x4c006801702ce) (w 0xe3c464875e9b23 0x5942068a890baa 0x15b41b48d910eba 0x16a43aa896f0ed2)) (q (w 0x59c0b586290ad2 0x256627389589193 0xe4c1358aa70e89 0x59420689f916ae) (w 0x25643ae4aa782ce 0x1c2c4b78769154e 0x15a41b485a91192 0x5ac0b386290ada)))) (q (q (q (w 0x1d8c00b8013001a 0x59c009815e9193 0x132c28f415f82d6 0x2a9e311876c92df) (w 0x23263b188c902be 0xa2a230c4cb08c1 0x92441c8847153a 0x8c45b9872105c6)) (q (w 0x18cc32f83210676 0x192c2f986310bde 0x1c2c3118a030c8e 0x1d8c0068013002e) (w 0x10dc24b84749b23 0x225e1db88969b27 0x1c1c3b48a15199d 0x29643a285750aee))) (q (q (w 0x1ba4009800d002e 0x16342e98d34942b 0x214431089b68ba7 0x341428285090e92) (w 0x17a433087050eba 0x174c387828b0aee 0x9ac50a8cc10b16 0x314384833b067a)) (q (w 0x225c37686df0962 0x188c2b883691b26 0x59c0b587630e16 0x333e00680170026) (w 0x5c1918b6b0e41 0x59c009800d02d2 0x333c19081549a0b 0xfac1f183ef1b22)))))) (q (q (q (q (q (w 0x59c38586230ae2 0x5c009876302d6 0x333e46483d5001a 0x333c1c18aa70ae1) (w 0x1d8c0b581670eb2 0x2c543854aa78026 0x5c0068ccf8e12 0x1746194d918026)) (q (w 0x2b34456838f00c6 0xa2c38283511422 0x195433385cb0aee 0xda428084bb0e4e) (w 0x18a44b58d910e16 0x4c0068aa70ec6 0x1d7a145c8c9002e 0xfe462c88d10a9e))) (q (q (w 0xeb461c8d8f0a3e 0x123c4138b550c06 0x5ac0b2828b0eba 0x1c2c27d844906d2) (w 0x18a44b5837b1b22 0x4c0068aa70ec6 0x15d43af428b802e 0x2d5c2ea87450b1a)) (q (w 0x1da43ae840d0e4f 0x5c38585b5178a 0x2ae42d48013001a 0x1d8c464828b0026) (w 0xd7431c8cf492d7 0x175c2c5854f195a 0x15d430e8705050a 0x594009800d002e)))) (q (q (q (w 0x18cc50a4aa782d6 0x16344a085d71982 0x101c1fe8aa70e0e 0x16d42df87690e4e) (w 0x16a4009800d002e 0x314384876d0aba 0x2324145896b0eb2 0x1d8c009800d002e)) (q (w 0x15761428ac08517 0x3438d88370e15 0x192a393c013002e 0x32323b1c4630962) (w 0x1d12464c16b02ca 0xe4c02d81db0416 0x59413585e707f2 0xb84400496b82ce))) (q (q (w 0x1b542d88327143a 0x341436786c50e3e 0x1664387896b0676 0x1c2c1b7858b0b1a) (w 0x253412885a90a56 0x3400b8013171e 0x5c43b287ec8dab 0x1ba441c86ed0d82)) (q (w 0x18cc4ae847507c2 0x330429c83550be2 0x94436a8a230c8a 0x14ac5c7894d153a) (w 0x34c42ac46d586de 0x225c55685cb16fa 0xe3c2d285ef0c66 0xd2c1ae86450c96))))) (q (q (q (q (w 0x1874464854d0b16 0x59410f86d50ebe 0x314384836f02d6 0x87e00680170026) (w 0x16c469a840d1791 0x1ba4363871d0dba 0x156423a825107c2 0x17c4319889716fa)) (q (w 0xdbc322864b0bde 0x2dac38546d5818a 0x15e438281ad0e42 0x59c0b485cd0e1e) (w 0x153c1a5838f043e 0x5ac0b286d50b16 0x314384875f0c3a 0x4c006828b06de))) (q (q (w 0x35043ae48c9802e 0x11d4258850309a6 0x15542f785f50c8e 0x153c1a5838f07f2) (w 0x5ac0b286d50b16 0x314384875f0c3a 0xdbc00680170026 0x364c28186f492d7)) (q (w 0x1c14323847500ca 0x15642bc85ef0bea 0x25ac2e688c90e1e 0xe3c1c883b519e6) (w 0x1b542c5854f0696 0x5ac0b2875f0c3a 0x87c062870906de 0x4c00680170516)))) (q (q (q (w 0x1bd63198d328dab 0x1bd43238d931a65 0x14ac54e836f19e6 0x5a417f8b768deb) (w 0x8c69d48c982ca 0x232439887cf071e 0x1bd41c980430afa 0x154c298857b0b96)) (q (w 0x314384836f043e 0x1b545c7894d04a2 0x4c00680170516 0x11e421c866c92d7) (w 0x25ac5e08c0b0d76 0x10c46487310f9e 0x1bd41c9838f0046 0x15ec12881d50b96))) (q (q (w 0x14ac5c7894d0afa 0x1c2410f86d50a62 0x3400b836f018a 0x87e14585530026) (w 0x10ec3168d671209 0x14d43b1457d891a 0x333c38d46d58696 0x1bd60098017001a)) (q (w 0x9c1738a191861 0x2e8422885f30bde 0x1d8e25d88cd0c8e 0x2d5c68b83230675) (w 0x1da42c688ab050a 0x148428f866107f2 0x1da632286470962 0x17bc2ac83690e4d)))))))) (q (q (q (q (q (q (q (w 0x123c0d684e70ed2 0x4c00b800d0e36 0x1da615488388e4f 0x1d8c3ae87270ed9) (w 0xb4c17f8705035a 0x1bd4145816502d2 0x343908749043e 0x1d22393c0170026)) (q (w 0x209c3ae476381e2 0x180c30f8707161a 0x1c6c3b187270bfa 0x1bd4009800d002e) (w 0x1d244338749043e 0x5c006821f0e36 0x13dc1d647278026 0x2dac3b6476389e2))) (q (q (w 0x16c20b4c16902ce 0x22ec142839307b6 0x16c024871f18a6 0x5bc08988730d9e) (w 0x2aa4173887f0646 0x1edc06a80d918a2 0x1c1418081ad0546 0x1c8415d86f50516)) (q (w 0x5c009800d02d2 0x35c06c880890cf 0x6cc3db88098546 0xa8c37a828b05c6) (w 0x1c9c0b483210e42 0x4c0068017043e 0x343db87209193 0xb9a482c0170026)))) (q (q (q (w 0x19bc0c081b31456 0x2f3a4b5c6c90d66 0x189427d8973070a 0x4c00b800d0e36) (w 0x221c0d98808942b 0x8bc4b583230367 0x36443f886703aa 0xa8c554890501ae)) (q (w 0x5a439086f50516 0x4c006821f0e4e 0x28543854a2b802e 0x87c464839d0aa6) (w 0x4c00680170516 0xa6403a820a942b 0x5543af80a30af2 0xc8c4b58c2f09f6))) (q (q (w 0x28543858a2b0676 0x241406b80d910fe 0x219c0ea88c91552 0x88c0b38165073a) (w 0xa8c37a871b0516 0x3410f81690e42 0x28e39380170026 0x18941f783f517a1)) (q (w 0xeb41c28b9082cf 0x59c0aa42238026 0x1c2c3b1822302cf 0x4c00680170642) (w 0x1bd40d987b68447 0x5a439080a30446 0x154c10f871b0e4e 0x4c00680170516))))) (q (q (q (q (w 0x2ce06b80b28147 0xe120b4c43508a1 0x233422841b387c6 0x5ac0b2890a843f) (w 0x162c656854e82d7 0xd342c987f88447 0xeb63a786428517 0xd941e683c1017d)) (q (w 0x1bd6261852087eb 0xe0a245c4cb0915 0x13ec3854727970e 0x28c1a383450912) (w 0x1d3c312870a8e9f 0x1d8e2068bf28e9f 0xa2a433c4fb0911 0x21409f428b897e))) (q (q (w 0x12d426b88389193 0x143c1268905897a 0x242e2ea85db0a22 0x25ae455817b18d1) (w 0x285631084b11491 0x309c2a7823b1265 0x159c0e185809267 0x32f423a45818ae2)) (q (w 0x12ac2314a2b886e 0x12c425a8c170922 0x11862488460954f 0x2e1e20684d50a15) (w 0x28f430e8461182e 0xd0c3198aa711ce 0x29740628709068e 0xea41cf83a30e9e)))) (q (q (q (w 0x1d9439044618146 0x30742c0847b06aa 0x20e4391850506d6 0x9342f0890b0d92) (w 0x17542ed8cc10b52 0x17f430e87070b1a 0x12f445584ab08d2 0x172c20686470962)) (q (w 0xd1c1a283430692 0x1d3c52e80c50e12 0x28c1d4839f0746 0x1244692458188c2) (w 0x3143848581182e 0xe7c1d1874f14ba 0x132c05183430752 0x3143848581182e))) (q (q (w 0xe7c1d1874f14ba 0x153a2c0c0a30752 0x163451e861d177a 0xd0c1a4864b0b16) (w 0x16042f980c50e12 0xe7c1d1874f14ba 0x24a2553c0a30752 0x64c35649298922)) (q (w 0x361c51e82470a9e 0x135c325858b0b1a 0x124460b840d0a16 0x2a9c398862112c6) (w 0x1c241a383430692 0x29742c0870b018a 0xea41cf83a30e9e 0x188452449638146)))))) (q (q (q (q (q (w 0x20e42828c2a9493 0x176c0bd824d1216 0x103425e85390baa 0x124430e8c170e0e) (w 0x17bc230846308d2 0x160432086350be2 0x258c2588a490e62 0x1d3c52e80c50e12)) (q (w 0xd1c1d4839f0746 0x1cc459c80a30686 0x17cc4b184b11492 0x297406287090b02) (w 0xe8c1cf83470e9e 0x118605183a90686 0xcfa2c0c5f108f1 0x3640c046418372))) (q (q (w 0x242e15282bf0582 0x258e07280f50e35 0x1c6a07cc0f915c5 0x1c6a553c06f00d2) (w 0x1d2a571c06d00e6 0x1d2e33084910996 0x27aa478c8f11369 0x24125dec419083e)) (q (w 0x1444287824b0646 0x31aa482c341067a 0x1442090c1210d7a 0xdec4cc46bd897a) (w 0x2fce14289f89783 0xda5a1cb4308cd 0x16742a340378076 0x30ce14281de9817)))) (q (q (q (w 0x1dfe08d877f022d 0x1dfc07b802f0239 0x32362f989408eff 0x32f63f88bef0fc9) (w 0x238656f88e10589 0x1f1a667c0ff0f2d 0x12345a44cf581e6 0x1f1c21d861d19ea)) (q (w 0x33d424681149693 0x127c5214d058f8e 0xda42f3848107e2 0xe4413587f107f2) (w 0x1e0c0f289c3072a 0x2d0c596846502da 0x123423385450696 0x1f1c67a861d0876))) (q (q (w 0x341402d8b490fba 0x1d451b874087e3 0x1234233834b07e2 0x1f1c67a861d0876) (w 0x341402d8b490fba 0x127c1f58cac87e3 0x18a421d8a93090a 0x133c263800e946f)) (q (w 0x2d2626580369487 0x51a682c85f0fd5 0xf340d08d258476 0x29ac1b3862108be) (w 0x686246803b0876 0x34b222fcd050fc9 0x117c31484850702 0xec1a5843b02da))))) (q (q (q (q (w 0x1f1c1f881a108ba 0xfc63108a8c8343 0x5b466780d50589 0x2b7c3cb445d8f8e) (w 0x119c258862108bf 0x10ec0b6845d08c6 0x2b3a0d0c7c70342 0x12340d0445d8992)) (q (w 0x8c41a041a18f8e 0x2b3e29787ae951b 0x1dfa607cc0f0b61 0x67a3bfc7dd0922) (w 0x67e4d884650c3a 0x133c2638a4d13d5 0x34160918140999f 0x1a438580f3199e))) (q (q (w 0xa143f8826b005e 0x1e0c02d816d03ca 0x4c40694ccf80ea 0x20f61598111107a) (w 0x151433280b10bd9 0x67c1f88b430996 0x19743c9861d107a 0x9ac14287f1199e)) (q (w 0x1e0c385843f03ca 0x5b43b6807500d2 0x67e017805b01e6 0xfc602d8ca70f05) (w 0xcf43d483211909 0x1ee43cb887f11c2 0x134c1014545887e 0x103c288850f0962)))) (q (q (q (w 0x1c2c2a284910fba 0xfc40fd81eb00da 0x5b4017819f0e82 0x1ea417e8112833f) (w 0x1e5c17f81128a8b 0x3cc0b6854510fe 0x1ee63e3819f0a8b 0x20f607984910229)) (q (w 0xdfc0e48b930859 0x1504656861b0c5e 0x247222bc61d08ae 0x27ac04785418836) (w 0x34f2317c9370b3a 0x15fa22bc61d08ae 0xe742e1808f0a82 0xc845978740811f))) (q (q (w 0x13fc4f58155010e 0x150c524860b011e 0x27431784570a7e 0x454385863f0456) (w 0xb1c0918127024a 0x1f743c1876d05f6 0x3cc32e8793047a 0x44c3c982c90286)) (q (w 0xb2418f408f81e6 0x5040a3830d0476 0x23e0798113011e 0x1fc404d8cd114dd) (w 0x134c207840d0e82 0x131c286851113d6 0x1f7404784b1099e 0x89c3a0409d907a))))))) (q (q (q (q (q (q (w 0xd04484822b04d6 0x5040a3830d0476 0x102c3a042278eda 0x91c0508839016e) (w 0x1e5c47887e488af 0x117a29fc191032a 0x8ac092813f0636 0x135c1fc84570a7e)) (q (w 0x280c28889eb09aa 0x133c263850d160a 0x5b43b682270962 0x12445a442278066) (w 0x1e0c04e82270fba 0x1f4c079819f0f72 0x32f204ec7c70342 0xb246ab87410ea2))) (q (q (w 0x1f7418f89090456 0x51c248830d0476 0x5b43b680370282 0xde019802f01e6) (w 0x32dc5fd84d5108d 0xa141fc81df0a16 0x29bc04d87f1016e 0x27ac0ab83d50e82)) (q (w 0x133c2638a030fba 0xcc01b84b10996 0xde3c1816d005e 0xf944c989bb02a9) (w 0x26c53780b7016a 0x16435a80bc816f 0x53c38583eb07ca 0x2dc3c981331746)))) (q (q (q (w 0x131c3a089eb0136 0x1f740478157099e 0xdc3c1816d107a 0x2e8c0cc408f8fa6) (w 0x1a438581230fee 0xdc04783f10e82 0x6843e9816d01e6 0x51a01bc09d0f8e)) (q (w 0x1dfa047c14111fa 0x7ec03a874102ae 0x1f1c04e80370a8a 0x1bb46b08a54806f) (w 0x27633783fd080e 0x2d5205bc3b106b5 0x131c232419f89be 0x7ee1b18a248343))) (q (q (w 0x1bea113c0f31251 0x1984510435b89d2 0x12ec4e985108763 0xf941e1848687e3) (w 0xd745994457893e 0x107c20c848688bf 0x14fe30c882689bf 0x121a2a0c0ef0229)) (q (w 0x108454b45438836 0xf042434545810e 0x105c20e84868c5f 0x2fe416f85208c7f) (w 0xfbc0f842df927e 0x19761548cb483e3 0x121a35ac40d0ba9 0x108424346fb824e))))) (q (q (q (q (w 0x9ee13d85da8ea3 0x121a3b6c2b901a5 0x186a3bfc61d1afe 0x3360668483094e) (w 0x3342328a3708cd 0x14bc314861d0876 0x129e3148bc0819b 0x32b43dcc59d1899)) (q (w 0x23f6263848691c3 0x35c2066c00b0199 0xd9a494c48f0922 0x118c23283c10c3a) (w 0xe4c21689a8927f 0xf8c03b820503e6 0xfe426f848707ce 0x130c02d80110016))) (q (q (w 0x45c08a893f0786 0x1e24073843f0016 0x324c39841f3818a 0x115c057806f00d2) (w 0x106c0ab872c815f 0x10ec246847e927f 0x264e2fc8a3e88ff 0x27ae5c280570705)) (q (w 0x1e22510c4c50c7d 0x28de3c580c50996 0x3143c58629104d 0x121c26184a10f12) (w 0x26ac4ba44a18786 0x68c29a878f0a5e 0x78c0f289470bb6 0x1e543b7828700ca)))) (q (q (q (w 0x9d41408d889357 0x176c2f786330c6a 0xe8a13ac58d11ce 0x3143c481f3191e) (w 0x159c0e286290f16 0x1e3c2978575085a 0xf541fc874904ea 0x106439683e307ce)) (q (w 0xf8c20c872d1356 0xfe428b84a107ce 0xab20f9c7950962 0x2bd213acb3b13de) (w 0x153c2b8845b19c2 0x17fc307833310aa 0x163432a8b4d0f1e 0x9ac2ed86670b16))) (q (q (w 0x23e413a8cd1016a 0xfe43a487970c46 0x10ac05783e907ce 0x10941d284d101e6) (w 0x115c1e181f31502 0x9d651081f38f2a 0x22c4631869b15e9 0x2b41c7834b06a2)) (q (w 0x53c11583690702 0x23e45b98b0b1722 0x18a42e585530e92 0xfe43c480af094a) (w 0x1e5c2da83a5084e 0xf0c13a84d10946 0x11fa056c45703e6 0x2b4314845707c6)))))) (q (q (q (q (q (w 0x2b61e180ad11fa 0x1444263893f090d 0x2b43c580c50f12 0x7cc1e184b107f2) (w 0x53a056c2750f1a 0x1e5a0f9c1b3012a 0x121c25281f31722 0x2b41e184570836)) (q (w 0x1344246848083e7 0x7cc21383a507c6 0x7ce1e184570a02 0x1e3428d851705bd) (w 0x1ff20f9c45703e6 0xf9c3cb8275900a 0x146c26284871aee 0xa0605683c308ae))) (q (q (w 0x134421d87fd0f2d 0xa042128a81074a 0x1342140c1f30786 0x145c21283a5091a) (w 0x7ce1e181f30502 0x2d5a140cb4d090d 0x2e0c69c826b1a2e 0x334419080b51992)) (q (w 0x2bc24383e9169a 0x2214333872d1a86 0x115c1fc85010a16 0x1e2c06287890786) (w 0x1e4450185cb03e6 0x2b63c284b1015a 0x1e2405684cb0f19 0x2b60f9878b018a)))) (q (q (q (w 0xa02057c1f3146d 0x2bc33384c70666 0x1e241e185cb015a 0x2b60f9878b018a) (w 0x55c3968d430a85 0xf0c25883f90a22 0x7cc3c580c50f12 0x18fa057c0ad0f2a)) (q (w 0x2bc3c642818986 0x1e2405687950502 0x1e5c0f9878b018a 0xf9c1f18274815b) (w 0x7ce1a58226815f 0x19a13accc10bc1 0xe3c1c980230cfa 0xab650c8aaa8503))) (q (q (w 0xb7e27984f9090d 0x1202183c2a9060d 0x26c24343e785be 0x115e1a688da884f) (w 0x33ba23fc573094d 0x1141bc44a180d2 0x142a251c38f072a 0x1c44f344a787f6)) (q (w 0x149405685208a2f 0x150e1c08b208a37 0x266a31fc62d16d1 0x2ea4398467d81ee) (w 0x17f41c8867d0696 0xf9c5fe848306d2 0x16c246843b05be 0x329424242df899e))))) (q (q (q (q (w 0x119423185fd0696 0x112416f88510876 0x45216fc05b091a 0xb7c22483e790a2) (w 0x61c01e42df891a 0x1a6e2638ad0890b 0x5540a8809b0df5 0x1cc4242822a8df7)) (q (w 0x2d41e080950132 0x5040928b3b017e 0x2ea242c0870e92 0x10ac1e947fd812a) (w 0x172613285c8910b 0x236e01a83cd06c9 0x322a473c3d719e5 0x304247ec309046e))) (q (q (w 0x20b249fc4370872 0x24fc23c8c2515f6 0x174031838d0716 0x17f43cd8a4507fa) (w 0x1aac0dc438b8c0a 0xc844e88b510716 0x175c2ca85d90676 0x17cc5f6438b850a)) (q (w 0xce417446ab9156 0x2da4cdcc53035a 0x8cc29a8d65154a 0xfac53f49ab8052) (w 0x44401e49e78706 0xd7c04183d29443 0x1d8413282f6946f 0x1eba51fc62b038e)))) (q (q (q (w 0x110c008852f02ba 0xc2417582d082bb 0xb243f342eb855e 0x187c29780d11306) (w 0x110c21f86110016 0xbac0ae85688017 0x14bc31580cf0016 0xb2c41a400b8c3e)) (q (w 0xc4c33d80ed1306 0x18ac005861b062a 0x2e30f82af0a5e 0x152412180e905a9) (w 0x14bc0e3822b0326 0x2c00b861f055e 0x15242cf85c881a3 0x186c11582cb0ca2))) (q (q (w 0x33c51f82f705e6 0x2c00b861f055e 0x3442b487af07da 0xb52067c62b0a5e) (w 0x187c0c985490486 0x34451f822a81a3 0x14bc00b800b019e 0x31438d400b855e)) (q (w 0x1ef2076c709019f 0x3143e3415d818a 0x342175c7d30597 0xabc2978193106a) (w 0xbec49743158c3e 0x14bc31581cb0f5e 0x2f5c00580ed055e 0xfb630f8ae681db))))))))) (q (q (q (q (q (q (q (q (w 0x10f46568c0b0029 0xe0c17b83130c36 0x8ac30f82af0aca 0x57c2978a5b07da) (w 0x17262db862b01da 0x65c1a382fb116d 0x1f9e0e5861f0a5e 0x22de2a688e50685)) (q (w 0x17242b681cb0fce 0x14bc1f6861f0016 0x172631580ed02be 0x72c1a28197116d) (w 0x187c29785690ace 0x18ac076815f0016 0x1186230870e8fcf 0x1c3e30f88b7032e))) (q (q (w 0x64c06884590a99 0x24c4328832b0c36 0x72c3d78a3f05ee 0x187c157852f0e1e) (w 0x18ac076815f0016 0x3463f385c90fce 0x2c45b8a3512d9 0x28c30f852f01a2)) (q (w 0x18ac1c0884a81db 0x3c2db85a482bf 0xd0c51a83610a92 0x1d3a22cc61f0a5e) (w 0x21b422c854d032e 0x36340e383150456 0xabc315856d0ace 0x57c076800b0c3e)))) (q (q (q (w 0x169222cc52f01a2 0x21b411581c708a6 0x15342a48361001e 0x18ac18a8345032e) (w 0x3b4005861f055e 0x11641bd852f02be 0x5ac59b400b81a2 0x3b4005800d02ca)) (q (w 0x187c29780d102be 0x34607d803c8017 0x187c0cb83610a9d 0x5ae06287d081db) (w 0x2ec218ac62b1a9d 0x25e222cc61f0326 0x11822e4c2af05f6 0x2c2b985c917ae))) (q (q (w 0x172607d84608017 0x1c3e30f862b1a55 0x2e38780e50015 0x1dda2e4c0e90b91) (w 0x1ebe3ba870f818a 0x194630d865105ed 0x10aa3f3c4cf0029 0x12443f383d31476)) (q (w 0x1874656854f0f26 0x14bc3d880150016 0x1dda215c4610396 0x12243f3c7d11972) (w 0xbb443083210ca6 0x1cd2425c62b0396 0x2f143e88b511702 0x2745ab4861818a))))) (q (q (q (q (w 0x9406b82bd1afa 0x27610f8adf0c96 0x27425d8b810e6d 0x359204ec03f16a2) (w 0x2e7c0b7886d8e2a 0x2e8410f8adf0c96 0x2743c087db0976 0x2fcc3c6409d807e)) (q (w 0x218404e87950ede 0x14c4062884b0222 0x14bc31585710b52 0x2c23081cb0f62) (w 0x2d4451d8732813b 0x16a4215809d0f8a 0x72c297862b0ae2 0xad418a409d88c2))) (q (q (w 0x2742d1822b0656 0x14bc31585710b82 0x28c23080150396 0x87e6568546813b) (w 0x2212215c6d30455 0x8d42d184cf11f6 0x5400587930332 0x118404e805500a2)) (q (w 0x332a369c491195a 0x168c2af832b1832 0x1244369854f0a9a 0x14bc315861d195a) (w 0x27405180150396 0xf2429146d388c2 0x19342d1854718b2 0xbb4302832b0ca6)))) (q (q (q (w 0xe0424980a3125e 0x18ac29781cb0ad2 0xf245d681468c9b 0x168c2a385491736) (w 0x14bc30282b50456 0xe2c3e246538016 0x24a43f380c50eea 0xbdc32883210a02)) (q (w 0x16a4326810f0ca6 0x14bc3158be30ad2 0x28c00a81cb0016 0xe043698493088e) (w 0x1f12087c461013a 0x195a1c5c7751972 0x111e60c865f0a2a 0xc841c580c50fcd))) (q (q (w 0x43c2af84470717 0x72c31586d30926 0x276230809d0702 0x15d403c81891785) (w 0x1184051809d00f3 0xccc2778154813b 0x87e30e821e821f 0xb0a1c5c38b05ed)) (q (w 0x2dac150811501aa 0xe046b881cb00a2 0x14bc10f800b02da 0x118400a809d0b46) (w 0x1524302838a813b 0x542d1821f013a 0x72c05180790702 0x10ac315852f08c2)))))) (q (q (q (q (q (w 0x72c051862b17c6 0x43c333407988c2 0x1543158c190cae 0x118403c855f0396) (w 0xdfc59140558666 0x222a03cc1cb0c56 0x3dc1d1409d86a2 0x13241bb410f81ce)) (q (w 0xad442a42c38986 0x10ae310888c8717 0x192c12583b51071 0x2c145018341067a) (w 0x14562fc87a4888f 0x19364c88b710d7d 0x2562328c4e714e9 0x160c28746538c4a))) (q (q (w 0xb9a2c1cc030a1a 0x197a085c2e50216 0x1b4e31885ef129e 0x11f23d8c4430e61) (w 0x8c432247e786f6 0xd541c7484b8676 0x7be27781ee90ab 0x355241fc621107d)) (q (w 0x15cc4cc48618c3e 0x2be27b80ae910b 0x7ea0b3c4fd02cd 0x28c40741fb81fa) (w 0x203e1928a0e89ef 0x3392097cb29025d 0x7544ba40398072 0x2b7c2c58b5c9117)))) (q (q (q (w 0x22361a5844d0c96 0x22de3c98d25011d 0x24be49b8c27011d 0x35aa498c7fb011d) (w 0x24de2f3856904ae 0x253e330863919f1 0x15a20b1c32b02c5 0x188c307866b04ae)) (q (w 0x25d6007846092b3 0x1c824bcc1270246 0x260e1a28347140e 0x26663ea889d0fad) (w 0x125e31984970c8d 0x1f2c503c0c50f7d 0x51c11d803c941f 0x8ee1e183c1011e))) (q (q (w 0x2cf251fc22f0a71 0x316449b4a4581d6 0x14bc3148197031a 0x187c2b98c4d15de) (w 0xb6c4258cb494b7 0x212e15582a90be6 0xb408d805106b5 0x2a2a016c47d091e)) (q (w 0x139428f435b8846 0x1a641154a6f8832 0x156a53fc617056a 0xe42540c24f04a6) (w 0x2dca545c393016e 0x17d42d485591a1a 0x20044ae891709a6 0x30b248bc36f0666))))) (q (q (q (q (w 0x138c37a4aa589ea 0x2be05785248deb 0x2aae29083c30a49 0x208a177c9c905dd) (w 0x132c29349c98c26 0x1ffe0d687fe95a3 0x2b9e09384c5095d 0x2f6a57ac8fd0299)) (q (w 0x2aa46a44afb8346 0x2c8e042822a9643 0x2cbe31c84f50cb1 0x2522471c04111c5) (w 0x20a24a4c2270696 0x273a599c43d0986 0x39615780f501ca 0x2f2a07ac5ff150d))) (q (q (w 0x311422a49cf8c06 0x123c2218984950f 0x2cf625e8642966f 0xd02015c07b0055) (w 0x102435e407b84ee 0x32fc26b84d50736 0x1af64c8878e8813 0x91612283d10b4d)) (q (w 0x1ba438e864d14a1 0x142c1d585d887a3 0x264642889b68757 0x1014374871d0b61) (w 0x9444c888e7081a 0x256c2fa843716fa 0x2d0e1b787890fe6 0x190c3c2863116e5)))) (q (q (q (w 0xe3c01183b90eca 0x1b2c25e84050726 0x135c26987170e32 0x88238cc79709aa) (w 0x19ac60c81550d32 0x2cf2110c33316e6 0x1d943888c351aca 0xe3c01182210f0a)) (q (w 0x1e441b787490726 0x1e3c3ca879709a6 0x140c1e886428443 0x14a4110c221080a) (w 0x84c12885590bde 0x1c6432685b1048e 0x135426b836f0b52 0x135c11043d18f22))) (q (q (w 0x91c1b7855309aa 0x14ac29485ef0426 0x84c1e88b7c8427 0x187435e42138aa6) (w 0x2dcc3c281b11ae2 0x134c23682130bfe 0x6c64ae836f0f2e 0xbdc3b7861d14fd)) (q (w 0x2e3c0d181a90f1e 0x91c0d885a90ab6 0x35c41b787950e92 0x6a63cb862708da) (w 0x198422e8be70a35 0x94c0e785388363 0x250419d85ef0c66 0xa1456083db1982))))))) (q (q (q (q (q (q (w 0x73e2c68cb71366 0x16a42da8b8f0f21 0xd3c4d983948427 0xd3e1b58a328443) (w 0x5dc2948c3f03c1 0xd7c231464d99f6 0xa4614b82908d33 0x120a35ec5ff0ca9)) (q (w 0xe9426847198c06 0x1b3c43643a5873a 0x21b630e8aee89a3 0x1cc2479c08511e5) (w 0x207c3cb4a338396 0x185c5b54a7f8386 0x29fc0ea88529583 0x18c5334a7f85b2))) (q (q (w 0x10bc562865e94cf 0xda43264ac58c22 0x15c2326ca6700c6 0xf2533c62b1582) (w 0x1fc64080bf0c5e 0x216c6a1873100de 0x2b445b462f90a2 0x29fc3cb862f017e)) (q (w 0x1cc403f806f10a2 0x116c01e462f90b6 0x18bc14b819b011e 0x29fc037807f07ce) (w 0x66e42d873110a2 0x66c396828318d9 0x29fc3b781a30396 0x11ec69f84748337)))) (q (q (q (w 0x279c1b484d3007e 0x66c60c8a670cbe 0x14c431582d90c9a 0x1e542da878b018a) (w 0x29fc3b78d71039e 0x2ec4243419b8f2e 0x223a14bc61d195a 0x15221f3c22b0cd6)) (q (w 0xf8c335859f047e 0x2e144f581c713ce 0x18ac62380570ae6 0x18c416423f8a5e) (w 0x317c49f839108f2 0x21d4398834b0182 0xe0c1ce83d510fa 0x2e542b483690396))) (q (q (w 0x14bc3b787970c56 0x29fc16c8d710c3a 0x279a317c78b0f2a 0x158c29780791832) (w 0x35c430e823f0c5e 0x1e5c3a4819b0f1e 0x138433340798c56 0x15460c865f18c2)) (q (w 0x1e41c180110012 0x8fc317862b0ac6 0x1d243cb8d710c3a 0x21ba004c19b0f1e) (w 0xf9c31c8297050a 0x1dbc398843f11ee 0x35c430e823f0f2a 0x68c3a4879714fe))))) (q (q (q (q (w 0x242b881cb038e 0x66c3c7852f0c56 0x19ac0ca82968023 0x117a02ac7490c72) (w 0x8fc24386671252 0x318407b87490c3a 0x15c40e3801100aa 0x14bc6b8862b0012)) (q (w 0x1e63cb819b0f1e 0x1e421e849f08d1 0x3dc1b180550cbe 0x35c430e87970022) (w 0x18ac0048571038e 0x460cd878f0a5e 0x11a40ca84b10759 0x197c30886310cd6))) (q (q (w 0x18743a4836309fa 0x174609818280ab 0xa140ef81e300c6 0x30421f83e7045a) (w 0x4408780550e62 0x15c40d181c70396 0x1d2411f87950012 0x14bc3b787970c56)) (q (w 0x1e3c53f8d710c3a 0x168c10f40098336 0x1cc447b8639090e 0x14bc31581cb0ac2) (w 0x463cb85bf0c3a 0x1cb4034883d0f19 0xa145a8873113f2 0xf9c0088c1911ee)))) (q (q (q (w 0x14bc3b7862b0e92 0x1e3c53f8d710c3a 0x1e542e085a90336 0x463cb80090b6a) (w 0x186421f8a3305ed 0x466b8862b0022 0x31e420689290f19 0x151c2c583cf0baa)) (q (w 0x2efa02ac3630c3a 0x10f424380550ac2 0x1e542d4852f0c32 0x66c3c78d710b6a) (w 0x1e5c00485bf0022 0x1e342c586b480ab 0x119c0ca89290a9e 0x3dc1b1805507ce))) (q (q (w 0x17042da87950022 0x35c430e80090b52 0x1d240cd878f0a5e 0x159432f40098f2e) (w 0x199c2e340118912 0x1e5c280805589f6 0x159451340798012 0x261430886190cbe)) (q (w 0x1e3449484e7178a 0x243cb862b00f2 0x19846af878c80f3 0x2416f87890cb6) (w 0x18ac2da865f0c62 0x1e5c27d879700f2 0x21440a340098012 0x1e5c199800880f3)))))) (q (q (q (q (q (w 0x43e17e81d08013 0x13a430886d70f2d 0x18b400485cb104e 0x15619980548307) (w 0x172c6b881830f2e 0x43c5b541838892 0xe1451486191046 0x43e27d85bb0b7a)) (q (w 0xe1432f86111451 0x1cb404a810f02ce 0x1e5425d81550db6 0x13ec199862d0306) (w 0x146a087c0090f2e 0x13ec330819b891e 0x71c087878c838f 0x35c40c187950f2e))) (q (q (w 0x3bc61b410f8892 0x2448b87908307 0x1e2416f878b0f2e 0x6a441c41c7821e) (w 0x1434582840508e2 0x243c885111602 0x10e408341cb9406 0x256c3f9869d008e)) (q (w 0x41e20285070736 0xd2c37d84cf08d1 0x8fe285838f09a6 0x72c2838cfd020d) (w 0x1e2c004879105b2 0xfec087878905be 0x1e3c5168c9e820f 0x187436986fb0352)))) (q (q (q (w 0x134c26b84d508e2 0x189c3c8850b047e 0x1e2c4d48333038e 0x214436d872d1406) (w 0x43c3c482df0f2e 0xccc0e381070012 0x2be43c741078f2e 0x1e44302861d16d6)) (q (w 0x103411f41a98012 0xccc36d81070e5a 0x2442881a91352 0x1e243cb82df0f16) (w 0x140c1c74107821e 0x12c42348b430696 0x21444d481a9020e 0x1e2c3cb80090f22))) (q (q (w 0x41e087878905be 0x14420d4c8e70735 0x41c3c641c7888e 0xfe40f9838e820f) (w 0x12443c5851f06de 0x41c087878905be 0x132c004879109a6 0x72e083810f0f12)) (q (w 0xcfc124824d0ab5 0x189c43d41f39502 0x1e2c00489a8847f 0xa5e087878905be) (w 0x9d20d8c4910361 0x28b40d887950b1a 0x11d435f85f1086e 0x1dfc1d7878f052e))))) (q (q (q (q (w 0x1e4427084eb090e 0x12440e587970012 0x1e2416f878b020e 0xccc11f4107821e) (w 0x1e5c1b787f30bea 0x1e44083878b0396 0x43c3c482df0012 0x2dcc0d18938820f)) (q (w 0x1fcc3cb84d316d6 0x1844004879106de 0x10ec3c5842f0c32 0x260878789020e) (w 0x2552083c89b1861 0x266a087c42f0bea 0xe1c1c485111862 0x12ec004878506e6))) (q (q (w 0x9d62f786468397 0x113c44d81cb0ab2 0x12ec0d6810f08a2 0x72e00487850f12) (w 0x17fc31888af1899 0x14bc6b5825d0cbe 0x1e3c631834b0ae6 0x172c3c488ad089e)) (q (w 0x1e5c3c885b50012 0xe0e1928672852f 0x359465a870d05c6 0xa5a1a9c35306a2) (w 0x189427d81cb119a 0x1e2425d8d710f2e 0x2b920e5c78d0ede 0x126c24480d506d2)))) (q (q (q (w 0x16a41f0880509ba 0x103414589f90a16 0x12ec3128285018a 0x1e54333879709f6) (w 0x1e246b883010f1a 0x72e004876f0396 0x19bc0d5805d0f85 0xa5e00487850d66)) (q (w 0x16ca13dc59504f5 0x1b7c38e8d3506de 0x135c26a8c350dd2 0xe266608838870f) (w 0x12d41c4836b1321 0x9341c3850b0962 0x187422485db0baa 0xe1e206827b0f1e))) (q (q (w 0x238c0318c6b1a51 0xdac1a784d71a6a 0x1e4c5d680788713 0x270c297834b0a9e) (w 0x34d400e80631352 0x12d437686df052e 0x1e3c635850b0962 0x1e143b7840d0712)) (q (w 0x94c17440798012 0x211c13781a513f2 0x11bc378847313fe 0x135461a86df1a6a) (w 0xe1c2c5838900f2 0x243b787850892 0x1e6206878f0c3a 0x1e425e85930c95)))))))) (q (q (q (q (q (q (w 0xda45c289a880f3 0xe1e25a8a02852f 0xd3c1108cb50dda 0x19bc089805b1956) (w 0x8821c4c1ab18d6 0x1d940898c3500b6 0xda46918cb4875b 0x183c3188571145a)) (q (w 0xb9419083231472 0x212c1c484d3075a 0xe26311864d0346 0x17cc2fb8a2d1b11) (w 0xba41738323064a 0xeb626b84d5075a 0x78c1cd838714b1 0x19d402d834f0442))) (q (q (w 0x2e2408283170226 0x21441c48bdb075a 0x84c3c886230c9a 0xc043cb8449183e) (w 0x1e340e582df0f16 0x84e00487850ede 0xe1e1f785131ad5 0x15cc2978b8509fa)) (q (w 0x318c2da89eb0c46 0x11d42fa89e30f22 0x243c2876f0b96 0x1e5c3c5878f052e) (w 0x2e141c38c468713 0x27ac31185730a5e 0x1e441e888ba870f 0xe1a1d6c0090f0a)))) (q (q (q (w 0x1dbc2e583ad0b6a 0x134c3c582970012 0x11e44c98c62870f 0xa5c1c483870ffe) (w 0x1e2c109878f0c3a 0x1e340e585cb05be 0x1e5c004876f0f0a 0x1e416f878a8427)) (q (w 0x1e341098795039e 0x1d4203cc1cb0ede 0xf5c28541cb8836 0x100426b850a839f) (w 0xa5e3c687950427 0x1d40438d050909 0x55c6a1872d090e 0x12ec287878910a2))) (q (q (w 0x1e5414b84010962 0x135c1ea879700f2 0x72c5ac42978f1a 0x55c396829900ea) (w 0x350c1fd84870a1e 0x1e5c03c878d0f12 0x12ec0e7438787aa 0x135c14b83871132)) (q (w 0x257409041cf8f1a 0x4863b286790872 0x1e141b78d4b13b9 0x28b40dc42978012) (w 0x15c17485f30f1e 0xa5c3c881b70216 0x1e40ea880f0b62 0x1c7436081cf0f2e))))) (q (q (q (q (w 0x42e00487850b96 0x42c23988551a69 0x1ba4090801d0e62 0x1b1c36e86ed0736) (w 0x140c0e784b5097a 0x1e1425d807903aa 0xe4a085c78d0012 0x80c085837111c6)) (q (w 0x243c284d30a06 0x109a085c78d0962 0x1d405f80bd010e 0x103c39681b78532) (w 0x143c03c878d07f2 0x1e243cb8d430216 0x3462085c78d0976 0x1e5425a84bd0dd2))) (q (q (w 0x1e3400487850216 0x21c621410b839e 0x50214bc08f09ee 0xa5c04287010662) (w 0x350c0ab86670e5a 0x1e24258879700f2 0x42c3c684bb10a2 0xe6c1b88679003a)) (q (w 0x31ac0e784b5097a 0x42c28280090f0a 0x8c18b42978f1a 0xa5c23d838f0726) (w 0x12f41cd80090f0a 0x142428281cf096a 0x6da0e7c78d0216 0x72e6a181b78396)))) (q (q (q (w 0x42c0e781570e5a 0x1e43c684bb0f12 0x72c03c410b8f2e 0x1e3436d872d0f2e) (w 0x72e2368d710216 0xa020e7c99f0c8d 0x73c082810308e6 0x142c3c884d30c46)) (q (w 0x199c20686db1706 0x1e40ea80090f0a 0x1e54085878d0f2e 0x1d4c59140098396) (w 0x12ec28583f9017e 0x1d2427d86711676 0x1cb403c80750f2e 0x1e2c16f87891506))) (q (q (w 0x1e22085c78d0012 0x243c582df1142 0x12220e5c7950f1a 0x18941f780970f62) (w 0x1e2c08584d30f2e 0x125426e40978012 0x2fc0438097090e 0x1d414c88ff0a2e)) (q (w 0xfe41ec840f0e5a 0x72c25d83f10a22 0x1e2408580790f1a 0x25e004878b05be) (w 0x109439880ef0475 0x2d405683e90406 0x13dc0428701017e 0x19c459d80750cce)))))) (q (q (q (q (q (w 0x1cb43cb810b09a6 0x1d2404b878d02ae 0x2b4570410b80f2 0x110455288d3065a) (w 0x1cb403a8299036e 0x1e2c04b810b02ae 0x1e3403c87970012 0x1e60d880098e92)) (q (w 0x3143c584e70335 0x2433080790f12 0x25e494800880f3 0x20f203cc0790f2d) (w 0xd2c1ca810b80b6 0x1e2c062878908c6 0x214405683f90012 0x147a056c78b018a))) (q (q (w 0x3143c484cb09de 0x124405680090f16 0x243c580c50f12 0x1cc2a040ad8f2e) (w 0x66e0f38a930602 0x45c08a82050afd 0x22c406a837b10ea 0x113c22884870696)) (q (w 0x1e2403c84b1099a 0x139c5aa89710ca6 0x185421786030c4a 0x1e5c0568097130a) (w 0x7f43b740798012 0x1942a3854f0236 0x30e41e0878f00b6 0x121c46883930e5a)))) (q (q (q (w 0x147c48783f909be 0x180c30a836900f2 0x25c4c2897116aa 0x194c3c4862509ce) (w 0x260048797015a 0xb9c2fd81ad0ddd 0x24f203cc0c3018e 0x13ac120409789d6)) (q (w 0x6c61db88b4815b 0x6de27084eb14b9 0x72e297857307d9 0x73e31186390cb1) (w 0x34aa0fec51513d1 0xc02102c6030c16 0x90608a811700ea 0xd9c383808d1a09))) (q (q (w 0xc0403a806d1262 0x132c08a81170062 0x1efc0798491044e 0xa0615d82d9018a) (w 0x53c03981230745 0x30a40f88301070a 0x66c6338115022e 0x1f2c274847d091e)) (q (w 0xaec16c875f0502 0x172c51c89728503 0xa8c5bf83530642 0x19cc1928ba4852f) (w 0xa5c0c086af0d2a 0x21fc236862509f6 0x17c422786350c62 0xa8c5dc8d5f0fca))))) (q (q (w 0xa5e3ea84bb0c96 0x36414b80c50f95 0x28e43ef429781ae 0x134c03c81ad0c62) (w 0x331c66e86cf17b6 0x27a419083250646 0x941518b7f17da 0x1e63f287b710fe)) (w 0x3744ec83251509 0x60435b86b30d22 0x2df804a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(4,1474612),(5,127008962437301),(7,119860593524869),(8,5172633493308279950223075567976615),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(21,44531186570352089894799742739761135621),(22,1013428127484280994),(27,17047003220),(28,14497128581),(42,1148549861408956599),(43,1148550411634647175),(60,564568361449772498680455536681),(61,3020234784),(71,990890885611946124),(75,9445881516150522314959),(78,59380406648917),(81,163),(84,44532368547849),(86,9445881516150522347727),(87,77380661308245835498840271),(89,1787975784867209222),(91,11953940565911451246596),(92,515036255277526834930159779856),(98,712789),(100,1148540514217672758),(101,9408924972660920434886),(102,571997517233665424539738456211),(103,963850593599782997),(104,7231938918596048126085),(114,74356280539203979544117397),(118,8707894651364148945029),(122,1130504673687797908),(124,959370087072440498),(128,8117526774614708363397),(131,1918646052142780162054),(133,15101239305),(135,9076798001586788524070),(144,8296488481604386996760089563545604),(149,1126021967399051411),(150,9224371956933029675195),(151,9076834030941080535188),(173,1764713253186938012756388855562244),(174,123159530176599),(175,8560329705974398378119),(176,100616656552071),(177,631423775873361286408464285858),(179,140202162643134),(180,50583239294995),(181,131955757547605),(191,10773132750418941878276),(192,10773348923201055662084),(193,14496702597),(204,810742502202318980),(205,571996308418526274350740832418),(206,1026915284316102788),(207,1108009218089877719),(208,9002997515050207035540),(211,391858251249393671),(212,15053007084392475664460),(215,29017724957496905730457622),(216,8187912261),(217,126457864577158),(218,17531416839961858464342022),(219,9408852910117939150934),(220,222105577119788),(227,436899747430252576),(229,1085494519158710445),(230,819750800968704134),(231,9445881510652762874046),(232,1035923583082487942),(233,98410451886118),(243,1040455223410622626),(247,140202699489376),(248,15436669071),(249,56629546836000),(251,62128782958640),(253,8449568142649289932933),(254,47832447131655),(257,14899970195),(258,116010759135380),(265,508960090381541455),(266,59926940893229),(268,62129655504975),(269,1297089471992569865),(271,71335183677961896652873934),(272,6778626056),(273,604183958513348734818322776173),(275,15101239492),(276,37936372719621),(277,102266259734690),(285,63173938050663901478060165),(287,77077212210585878355787846),(288,972877587150962833),(290,15906668685),(298,980481758603432138102689423374),(307,9076838540038198648975),(314,811100),(316,14899961998),(317,62127776047145),(318,56631426015279),(320,1026944416809934901),(325,7583998029),(328,1085469776657268881),(331,68917036309785580510027797),(333,55531042127892),(334,53332622925904),(335,161082346160172),(342,463924641380319239),(353,8302030245798761267240),(357,17047388247),(358,846777897163456660),(359,5192928283521803777459652774052014),(363,1107989974287311029),(366,441397847418920998),(367,247614305092953399719025221653),(373,17047404756),(374,104465954168998),(375,609123930094064865852847890468),(376,1044962119492493487),(378,999899734268543138),(386,7248511027),(387,549473243359535130),(394,1040435979809603719),(396,26391030841351),(404,105015642783906),(405,1148522920622260386),(406,140200551743650),(407,628947897750361596845895303334),(417,887298196832829572),(418,896305396087570564),(419,950348591616016516),(420,124804368744580),(423,53332153065480),(427,9076897063741529956500),(429,8892344049661161619596),(434,116561924366468),(435,125358017388676),(443,981897982156013608),(449,1751934893556162604),(453,860288146155643045),(460,192420978090061),(461,224306412503116),(463,923326993851793540),(464,745557),(465,932334193106534532),(466,123160135106767),(467,9408965512753544028350),(468,986377388634980484),(469,5172633493306766826251792895574064),(472,77077913376038260135559344),(478,13221568582),(479,56631425835015),(482,9003056068993060839629),(504,53332018831392),(506,7822306793146197016708),(516,1837530776884404256),(517,53331481591825),(533,1108002618603905186),(534,1071984270166769830),(553,74357830281905344559308966),(555,53332018872397),(556,8449626711987857039533),(558,9445818456959042101453),(559,8449622214436684669076),(560,131951194325124),(561,990910679573102740),(565,9261364524272049627284),(574,15101255878),(575,1085494519158989007),(576,122060287959238),(581,123709488275637),(587,778331),(588,158336117243920),(589,52232909922324),(590,6376095835),(592,114358941220999),(593,12027736550504988786756),(595,53332622934095),(596,1004423677880729740),(597,10000318548),(608,3542193746401240399948),(616,33853944789815585354924076),(621,140200081907766),(622,427891448395448396),(635,1153061708447334572),(654,9408924968811891458255),(662,7584129116),(665,4021845122763840700453),(671,135255031472307),(673,1040450275608510599),(674,132504909897873),(677,1062977070777794724),(680,131401304367238),(686,62129789771817),(693,125906229469331),(695,1026939476591943827),(702,1035946126090887302),(704,67625804152854),(705,3579091720553550413856),(706,123155302629472),(707,391858250309730311),(708,34088551882793),(722,131957301805228),(723,130307430383788),(737,9076838540037728886919),(738,9445881505703953678511),(739,77380661375799829842084023),(740,131953543258246),(745,97927160843884165482463281),(752,34156250045217882449068076),(754,67627347927078),(795,56630687752199),(799,968375087236694163),(800,1819484489249030176),(804,67076988043341),(807,7248502869),(808,9408924968811891450001),(813,1153061708313116862),(814,16624611785777595736539140),(820,213856219611140),(821,1148555905367113890),(822,216055242866692),(823,218254266122244),(824,17114579131),(825,213858904293420),(826,222652312633348),(827,3318039),(828,224851335888900),(829,945855437886095507),(830,9002984002601855557765),(832,3318025),(833,9408920472359358152894),(834,3318029),(835,3350797),(838,3252501),(840,3318037),(841,3350805),(844,8117540287063461625989),(845,120410818642060),(846,3350807),(847,508963388110798895),(848,990904630581239956),(851,1153061707239063735),(852,3542180229004751282192),(853,62125964107817),(854,1148517422460141730),(856,3219749),(857,3252517),(860,3350821),(862,9445881518900643741918),(865,123151745204276),(866,216057927548972),(867,213861052039244),(868,217707194990636),(869,216060075294796),(870,222105241501740),(871,224854020571180),(872,9408920472359358152767),(873,77078097798420454123036742),(874,7969952787933795229733),(875,9408965509455546138807),(877,6510313489),(880,3318085),(883,3252551),(884,222657145061452),(885,218259904036963),(886,217709342736460),(887,224307217989731),(889,13221199957),(890,1153045214363582677),(892,158336117358633),(895,3318111),(897,14315123785353289572356),(898,756685010740740136),(899,1026900988382969956),(900,954843394345042004),(901,139647775719556),(903,117659019157544),(908,1108020213407482071),(909,963850593599782998),(912,819735405523927094),(913,1035908187637710950),(914,1008886589873487968),(915,9445746396616090771590),(916,1153061708514443439),(926,33853612703391211319574572),(929,9261364524271848161428),(931,8117540287056481525801),(933,140203907621077),(934,508966138299514948),(935,118207298977924),(939,1153045214430691535),(941,14497021973),(944,8781695141208258961583),(945,62128917299285),(946,1787976884513071108),(947,13355786320),(948,27203708975708466793791532),(949,9408965504507341103294),(950,945858736420978835),(953,55529901039652),(963,55529901039657),(972,1955562061586669551620),(978,47834259185671),(981,1955562061588078952454),(982,604183654732200676539210301577),(983,117661972627496),(985,77380144857964065217847501),(986,1148541615004549255),(987,3691421716),(988,9003096602489420095684),(993,88255274414892394825711620),(999,454892702509727750),(1004,127006345191605),(1008,261235719173980169),(1011,127008694264015),(1014,88859848212345678522023959),(1015,247724370938896420),(1017,56631157776466),(1018,310770916827136005),(1019,95118830026900),(1020,59379802611780),(1021,108313439240333),(1022,936845489248239751),(1024,56631157776406),(1025,1071984270166614182),(1026,1153061708313116883),(1027,67624126308374),(1028,25995041347460474903633926),(1029,34088551882774),(1030,1144019320726470803),(1032,828761848916770978),(1033,103366240919692),(1034,9003002018649834406069),(1035,77077913186856835860447377),(1036,114358941237381),(1037,977373484559269928),(1038,77380661380308377741394082),(1039,140200082071718),(1040,55531511914532),(1041,140200082071730),(1042,30240126828564),(1043,135255031472338),(1044,1013430876733325493),(1045,1148549853891444788),(1047,118209782120595),(1048,12349513864),(1049,30240126607365),(1050,73753035317191154599231637),(1051,140202229817542),(1052,3320765255823988736044),(1053,50583239294981),(1054,15101239432),(1055,959370087072440467),(1056,495452590436704303),(1057,120960709206197),(1058,1148522370933645490),(1059,4169455102501000265774),(1060,123709890871443),(1062,9408668240540568223906),(1063,53331011903505),(1064,9999908916),(1065,101708449873960),(1067,115460667506835),(1068,115461003051155),(1069,14295687315),(1070,9003002016999425859732),(1071,56631627382820),(1072,8707894651364685815941),(1073,62129655373872),(1074,46733808001044),(1075,1148553159339819206),(1076,7231902889799566033029),(1077,628941247698933843128195621000),(1078,8892393620049025999012),(1079,90712930852902),(1080,3136320334185749331972),(1081,255032272667680624427061526532),(1082,73753330478608783041462468),(1083,9002970490152766570589),(1084,1941626),(1087,3691421732),(1088,178676679950412),(1089,67627213692964),(1090,9076883578784258318534),(1091,34088551882790),(1092,1144036363358027918),(1093,9003092097782495125521),(1094,8560320621249774919701),(1096,74357940935341591244529847),(1097,9003074085041039228997),(1098,454892702644117542),(1099,6241755206),(1100,51682885673030),(1101,22542538678277),(1102,463926291520200745),(1103,1080989267109191734),(1105,633898146676441616215547707565),(1106,9445818464106941382829),(1107,9408924972660719100111),(1108,9408965512754617868478),(1109,8188207149),(1110,55531511914578),(1111,15905800284),(1113,1026920776303419446),(1115,990890885343649940),(1116,1148555360443424943),(1117,495452588557656105),(1118,14027382852),(1119,8254824468),(1120,6174449684),(1121,75566940623001156505264275),(1122,62128917102660),(1123,495452588020785190),(1124,846771848037433489),(1125,103915996954786),(1126,753747),(1127,6174711876),(1130,73753035317191154129543332),(1131,9002839869819446468756),(1132,8228040575630760312968),(1133,14228693133),(1134,1148553160883396798),(1135,30240126844950),(1136,604187585475324561788092661965),(1137,47832446869511),(1138,8560320698775009263749),(1139,56630687965263),(1140,12349415557),(1141,454892702174330888),(1142,120960574783635),(1143,936845491127328910),(1144,55531511652393),(1145,1085481871016599694),(1146,1031445275444158597),(1148,1148553160883421371),(1149,72543814246061062355009672),(1150,105016045478050),(1152,120960977436820),(1153,9194569796),(1154,3579060207451390705696),(1155,113260906021007),(1156,6509895697),(1157,88255274563521079140515880),(1158,59928753053704),(1159,8302025743849005637831),(1160,7584129041),(1161,9445818464106941358256),(1162,60480052420678),(1164,62127104729096),(1165,140201625510042),(1166,1085481871150817416),(1167,990895283725566097),(1168,631419243840446821342454792354),(1169,9076811514592278274246),(1170,1108004270018969747),(1171,55531041751060),(1173,9003042556540749717573),(1174,60480052568102),(1175,1080994217462235284),(1176,8117454700526385135760),(1177,73752924623212613851259028),(1178,56630419439654),(1179,40878649520431437027892218338399928488),(1181,67627347927110),(1182,9445818456959444779215),(1184,8188207205),(1185,9076870067985174544455),(1186,9408915964910768808070),(1187,62126970511368),(1188,1013427021730357265),(1189,99515802632276),(1190,56631627538470),(1191,1148550411634614491),(1192,463922444504588329),(1193,56630687612950),(1195,1126004373065261234),(1196,631425288912419899384035377314),(1198,56630687973398),(1199,9076843046387410083975),(1200,122058542801031),(1201,963869836059918422),(1202,609139043474784617235405987911),(1203,77380661366797577248817318),(1204,1022418282630906004),(1205,62129185398829),(1206,118211795779765),(1207,1013431976446304464),(1208,1148541614534877382),(1209,77078245480486929828659390),(1210,8855419053362740609158),(1211,62129655119889),(1212,1080977173958058118),(1213,60480052453414),(1214,999899734134243473),(1215,8449437547608159715461),(1216,135252212621487),(1217,65289927088805083517845558),(1218,1148541614534877394),(1219,382835107867820037),(1220,131951059410985),(1221,9408668240540769550498),(1222,8892344050210917417096),(1223,990895283188695173),(1224,4949452701287061424988298316136500),(1226,792725353370058887),(1227,9076897086833086054523),(1228,69521647351997886754103337),(1230,633902378211998707192077582498),(1232,1004359347591372841),(1233,9261364533069014925476),(1234,77380661402821424854696098),(1235,17114259637),(1237,4132561611055247695909),(1238,139653278244933),(1239,62128917037073),(1240,66498890031610684440100996),(1241,6778658893),(1242,55528894382121),(1243,604181237950323938583386914886),(1244,62129185398825),(1245,860283745827127432),(1246,26391030702085),(1247,7248568412),(1248,59380406648868),(1249,62128917086216),(1250,46733808017428),(1251,31131795439656287464644612),(1252,140204578373815),(1253,495452590436704297),(1254,495452590638030889),(1255,950360688592978068),(1256,7583637536),(1257,5704917069),(1258,968371786755506323),(1259,14429888659),(1260,47832917008403),(1261,53332421550148),(1263,14026309640),(1264,122058542555271),(1265,463924642386993193),(1266,508962289739964424),(1267,77078245480472634096861318),(1268,391843407506776071),(1269,9408924972111030304974),(1270,604184865318429929677389676624),(1271,792728651904958600),(1272,3320765255824324354092),(1273,30225433125349140077887494),(1274,9002970490152766119957),(1275,62129320009813),(1276,62129789739056),(1277,131399223615536),(1278,8412706206641659805877),(1279,53881573171255),(1280,118761685901510),(1281,753723),(1282,9408965508355497582782),(1283,125358553464919),(1284,90712461066248),(1285,75319768064038),(1286,463909248687333417),(1287,125358688600164),(1288,6778691661),(1289,1108007568553853107),(1290,959382182505652317),(1291,1837521980522930254),(1292,56631425687559),(1293,59380540940324),(1294,56631426277455),(1295,105007051849766),(1296,65591457671026627822321797),(1297,59380540940356),(1298,7231862348606625349765),(1299,968378385771675814),(1301,59379735519302),(1302,8188108845),(1303,7248584772),(1304,122609976393782),(1306,108312969494662),(1307,71334740884036637108084869),(1308,9408965504507341160638),(1309,108862792409223),(1310,1026940575633997924),(1311,486444291670286381),(1312,6174416941),(1313,121510330744965),(1314,1098999269854716051),(1315,53332622827552),(1316,990909030104334517),(1317,9408947493956987895931),(1318,1085481321462112396),(1319,55529028624425),(1320,33853944789827131569438764),(1321,9445818460806795624557),(1322,753755),(1323,77078097884011944036024486),(1324,222105241526313),(1325,4888650045273899197649841059971253),(1327,283758665985802284),(1328,9408947493957323702462),(1329,91820294217736),(1330,6107603012),(1332,463926292258414633),(1333,73752887684684622807072900),(1334,454892702778163205),(1335,8302025743849005637777),(1336,62129655373895),(1337,3431477246563149266988),(1338,9408924968812025708689),(1339,633902378211985201893505482950),(1340,122609976639572),(1341,110620881945344067928195118),(1342,62129185620016),(1344,56629546967087),(1345,6510329873),(1347,414377900196921350),(1348,62129185759317),(1349,11953940565910712549380),(1350,7315234848),(1351,463901001410486308),(1352,633902378359595187678180262094),(1353,8523395679932774629508),(1354,990904630581035153),(1355,1085481871150817420),(1356,9445881521099734130863),(1357,96766755176583),(1358,6778798157),(1359,130307430326404),(1360,56631627604047),(1361,463924644199129120),(1362,17114554558),(1363,963850594338021462),(1364,56628540227631),(1365,1153045214564909261),(1366,56631426162767),(1367,13355319364),(1368,1765472634030112814),(1369,3020161041),(1370,88255311515560969450618884),(1371,77078097798420452780769318),(1372,131407277514886),(1373,33853944789819433645621292),(1374,7010591510949131485192),(1375,1153061707440390327),(1377,7584186385),(1378,77078097870489597529219142),(1379,6778749013),(1380,7584129092),(1381,7584129109),(1382,55531042029576),(1383,8560329707622524969126),(1384,1153045214162231504),(1385,8892375604549394137252),(1386,62129655521297),(1387,508960090381090833),(1388,6198763614035793461288),(1389,62129319985231),(1390,56630687957060),(1391,6174449700),(1392,936845491127328904),(1393,963863238788849750),(1395,1126023616800710866),(1396,62128917299292),(1397,12348203017),(1398,92368977051688),(1400,1247550429136035916),(1401,12349218949),(1402,851277647224979598),(1403,1108004270019092678),(1405,91815059841043),(1406,55531914567716),(1407,55531511914516),(1409,53332421566496),(1410,6174384160),(1411,463901001746030614),(1412,140754602934447),(1413,1148555359436914863),(1414,6778789973),(1415,122059683774639),(1416,9076870067983295602854),(1417,9445881521099398504670),(1418,17114521813),(1419,1067456477390913684),(1420,1013431976714764369),(1421,9445881514501254799550),(1422,9445881516150522241214),(1423,1013430876934627518),(1424,255041944553902433571421962244),(1426,1153061708313141438),(1427,56628540219439),(1428,1108004270019068111),(1429,508967237542346769),(1430,9002984002601856114836),(1431,1153061708849963198),(1432,29140078370836),(1433,123709756711093),(1434,999917878962151559),(1435,140202833797267),(1436,9999654962),(1439,77380144857966262831538351),(1440,1013428677844263047),(1442,30225285519868054475153412),(1443,1013430876934635727),(1445,14496727049),(1446,1153061706366836926),(1447,1013431976446238865),(1448,7584202769),(1449,131957301805245),(1450,1108007568822436055),(1451,62129789599785),(1453,1085480221950484616),(1455,128108541542441),(1456,77380661380308926557970608),(1457,14026326084),(1458,1107986125593821247),(1459,135254628827351),(1461,140200014921894),(1462,9408839378975273009287),(1463,6509953041),(1465,1148555359906676919),(1466,2324537475457372700676),(1467,959367887847833764),(1468,1450046),(1469,8449437548707872800916),(1470,60480052543575),(1471,279253417023840293),(1472,891803995416363143),(1473,3800421136335905292304),(1474,1148550411634647238),(1475,508960090381574231),(1477,981902380739707084),(1478,9408924944619749523601),(1479,60480052568151),(1480,140202431144134),(1481,131407143362742),(1482,9408911461862038323398),(1483,9445881521099398504638),(1484,9408924972660920205478),(1486,53330877685777),(1487,1842018980395655174),(1488,6510256196),(1490,10256777048639016419346),(1491,36875742730930105991970822),(1493,1008923978503749780),(1495,123709958054086),(1497,30239724142609),(1498,6174384165),(1499,131957436235919),(1500,50581092057133),(1501,391858251249369095),(1502,1144038015041675409),(1503,1148522370866495654),(1506,140202833797318),(1507,9408668240540567207968),(1508,432397797070323788),(1510,8781695141205239062694),(1511,1130538761300140230),(1512,77078097870495646521802942),(1513,62129185644621),(1514,9408843893572164190248),(1516,217709544120398),(1517,47832447107091),(1518,67075914219597),(1519,1648378493358686247),(1520,234198726703366148),(1521,9408884439714383716527),(1522,8707854109071898083473),(1524,14315123789751604518916),(1525,131951059804241),(1526,29140413947945),(1527,7584129060),(1528,981897982155816976),(1530,8191327264456402460838),(1531,1148541614467727558),(1532,1153054010859307213),(1535,1013429776952729733),(1536,1022438075987951764),(1538,4990069521537040652818874308878512),(1539,30829305680793252013326340),(1540,2140029502323630850052),(1542,382836208453361669),(1543,33854018477700041322577924),(1546,30225101070441715888963590),(1547,1008926177124515936),(1548,138001461469350),(1549,4095636594410358423596),(1550,53332153065540),(1551,463926292795285545),(1552,999917878962176183),(1553,999917878961954963),(1554,243207025671061508),(1555,130306893258900),(1556,999917878961668231),(1557,51682885648463),(1558,14899962046),(1559,55528894382125),(1560,234199826416320516),(1561,62125158744100),(1562,1783478785128718412),(1563,118757189099653),(1565,9076870067985173766183),(1566,6174646341),(1568,53332018872340),(1571,1148550411634647206),(1572,454892702644117512),(1573,9076870068535266394247),(1574,9003096605238333579460),(1575,224857711657009),(1576,463904850171043881),(1577,463901001410486280),(1578,1108020213407473862),(1579,6510190624),(1580,116562259910788),(1581,3959857188),(1582,178674867822636),(1583,47833319546887),(1584,9445881521099197178046),(1586,549493033964576787),(1587,9999671349),(1588,8254824484),(1589,51682885427219),(1591,77380661294669605875671081),(1592,122058542735495),(1593,117109934948499),(1594,14497021961),(1595,10773389486384832880644),(1597,122059683774609),(1598,123708951216273),(1599,67627347927127),(1600,932349588282679432),(1601,62127776047141),(1603,56631426146372),(1604,1157557060730872023),(1606,7584129075),(1608,125358352932996),(1609,14899372174),(1610,3959857172),(1611,34088820334630),(1612,387322213545590788),(1613,123709353820308),(1614,68010121088617062100770900),(1616,423386197420032007),(1617,6778740821),(1620,2140043011473245519876),(1621,55528357437448),(1622,1031444175731146949),(1623,1022438075987558469),(1624,463926292795170823),(1625,14315123807345938309124),(1626,17531453724441157293981700),(1627,62129655382057),(1628,7583809577),(1629,12818718761),(1632,884795),(1633,8412652158497456267406),(1634,51683154124822),(1635,378313914779222020),(1636,7583809581),(1638,378332608825802758),(1640,122060622905485),(1641,30829748429675369062522886),(1642,6375989316),(1643,13221224527),(1644,999912379725963408),(1645,119989097577945141587787799),(1646,3468379745205874638852),(1647,135256373731543),(1648,118757189099655),(1649,4161085457),(1651,463918594536169513),(1652,92368641335345),(1653,74357461319989074437668999),(1654,1008923424519667808),(1656,3099269199706716258310),(1658,17046872148),(1659,56631157776435),(1661,55531914207237),(1663,131398552559703),(1664,74357719596934552620417159),(1665,65894242622850078675615876),(1667,2751758353),(1668,255032272667680626077469941766),(1669,114905878028356),(1671,1941596),(1672,67626878091351),(1673,30240126902313),(1674,499934197147156524),(1677,101165003055239),(1678,105009199374355),(1679,508962289739964421),(1680,508963389520404559),(1683,22542538801157),(1687,252556392699817353217094893574),(1689,33853723433401847286186060),(1690,11953940565911384195142),(1691,247617327813474943094565208134),(1697,17114554581),(1698,9076653868811560231047),(1699,9408668240535534477399),(1701,4058747614811174461495),(1702,74357719601440902302318798),(1704,378315014492176388),(1705,74357719596934549868150792),(1708,252570296601175567708568535080),(1709,1008927826794610843),(1710,537330057055063101275280343176),(1711,8188076117),(1712,3431445690026991599620),(1713,30225285519868054475153429),(1714,13429734148748914237484),(1716,855779597047955593),(1717,609138438975003871658447847592),(1718,1144045709810942134),(1719,9076694405056833142919),(1721,59380540940373),(1722,9076870067984168173734),(1723,1035947775090065607),(1724,9408970004258476425420),(1725,9408884439714182652111),(1728,1837521980522872908),(1729,968374535534575763),(1730,117661972742198),(1731,554004883889045550),(1733,1044961020785106964),(1737,51133398310982)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x141418bcca119b9 0xb7c5dc822f0682 0xa8c14b80790663 0x1f543db887f004a) (w 0x1f921a9c28100f3 0x1edc14b87bf162a 0xc2c06942818502 0x28f41158707087a)) (q (w 0x53404d8099012a 0x13f451e42978ebe 0x4dc14b430b9a86 0x21c098808500fe) (w 0x13e42798a3c826f 0x4dc19687e4852f 0xfda09bc0850ebe 0x2f2058c0510162))) (q (q (w 0x964058805907c6 0x55412e82650163 0x50c3838127002a 0x1fc0438cd111da) (w 0x24020a1c099026e 0xc2c3f24259898e 0x54a0a1c0870286 0x4943f2832d09fa)) (q (w 0x2143af81430456 0x4dc12c8a3d0136 0x1f2c50380f3010e 0x255a09bc087052e) (w 0x18f409582b9027a 0x25451e822b0e0e 0x2143af809b0132 0x55409b807f010e)))) (q (q (q (w 0x974058412b826e 0xcb4194822b1ada 0x89444440b18ebe 0x1d7c19683290162) (w 0x2c413c8a3c8163 0x2140958137010e 0x2c464987068163 0x12ba058c13700fe)) (q (w 0xc4c18780d30272 0x28f41158707088a 0x26c04c80950292 0x1fc09b812b0162) (w 0x2c63af8085010e 0x4ae41c827314a1 0x1e8414083530f95 0x232c00487e50666))) (q (q (w 0x1d7c04c80e3027e 0x28f209bc1230162 0x127c05d83c307ca 0x1d7c09f814111fa) (w 0x2c409b814f01c6 0x13ec3f241378246 0x283a03cc0790f96 0x133c03c87a11b06)) (q (w 0x4ec24f8849147a 0x232c004809b02a2 0x1d7c091814d0132 0x1e4071814080f3) (w 0x1e609b81230162 0x48c03c80e3027d 0x132434c40798162 0x4e6155865c826f))))) (q (q (q (q (w 0x4ee15782fb16ed 0x337209ec4e315cd 0x12c44784143804a 0x8962788b54829f) (w 0x9960a883f30299 0x169a140c6b71569 0x13c1764297879e 0x1f3406287c08573)) (q (w 0xc3e21580088617 0x2c5a189c2330589 0xd4e3fb85490486 0x19121c2c361001d) (w 0x13840e743878be6 0xeb606287c88713 0xb021e8c41f0a4d 0x53c3a34387870e))) (q (q (w 0xf9e465814687cb 0x4540c18069068d 0xfb626a8cc487d3 0x1a62200c58d0e99) (w 0x1a82213c00f1486 0x1b3c204442b899e 0x1116191833c8813 0x11ea223cd5905bd)) (q (w 0x3562228c10506e2 0x13ec54944718492 0x414012867488e7 0xafc1608c2f0372) (w 0xa8c44382e717b6 0xb8c023880888f7 0x306a242c2a305ca 0x4e41744487864a)))) (q (q (q (w 0x16fc58d413985ca 0x12be0278d74892b 0x2fba0d0c43d0341 0x13262c68a2f0daa) (w 0x2dd226fc07908c1 0x138e151858913d2 0x1912289c16d10fd 0x185453545159106)) (q (w 0x146e0e489208a2f 0x54a2a0c3510ee9 0x23222acc099066a 0x48c2ac86ad1196) (w 0x214356455b81d2 0x340a2b1c559027e 0xc6c28d45a7801e 0x4e00988cb063a))) (q (q (w 0x131428dc01512e9 0x146a2d9c4cd1092 0x107c28f451b8032 0x193626a829c8c5f) (w 0xc12329c0150b4d 0x197617281390b2a 0x32ca324c4bd0c91 0x85432246958d8e)) (q (w 0xb04226864a842b 0xecc2f04699945e 0x2912350c5d70bb6 0x323434c46b58996) (w 0x6b461946b78b1a 0xe0e19183828d7f 0x4b622084f30259 0x13ce2c685931a69)))))) (q (q (q (q (q (w 0x19542f48631115d 0x1b7e50a80088d83 0x1bc6079848d022d 0xe9a37dc4fd17a9) (w 0x13f463d43a789fa 0x17fc30884668e03 0x1cc62ff87428e5b 0x1c123a1c0c50ee9)) (q (w 0x1440d947478886 0x7c404288ef016a 0x1006200877a8367 0x1e0a3a4cc690c89) (w 0x112440d85210cc2 0x1e0a3a6c7790586 0x1d363bc874d09de 0x22245c48b0011))) (q (q (w 0x29341bb475181fe 0x16f459f86568ea7 0x1dbe26b8a468ebf 0x22078c0f10011) (w 0x12d428642b38566 0x2d3c04a89788eff 0x1e1663e815102aa 0x1c1207fc0ff07cd)) (q (w 0x90c4778a37012a 0x48c092831f046e 0xc7e0438141028e 0xa440928af50289) (w 0x3ac38280950176 0x21c3a2831f01fa 0x1e262ff89a287cf 0x4da3c5c61d11c1)))) (q (q (q (w 0x2cba07bc49101ee 0x8bc63441378666 0x1e3654683410c8a 0x223c7c41f1939) (w 0x644004431d863a 0x6160c280088323 0x22169c2d30011 0xb4400442d785ae)) (q (w 0xb5616a800885a3 0x22166c2cd0011 0x3ec00447919026 0x3a6074800881f7) (w 0x22310c6210011 0xbfc004461f8c3e 0x62e0c5800885ff 0x2217cc2f90011))) (q (q (w 0xabc00442fb85f6 0xb1e1638008855f 0x22158c2b10011 0x634004431b8636) (w 0x64e0c98008831b 0xc020cbc1970011 0xaec0cc43018576 0xb2616480088333)) (q (w 0x221abc3570011 0x269c00447939196 0x1e5e4b680088f2b 0x223d8c8d70011) (w 0x25fc00447f79316 0x20264b480088fff 0x22407c9d70011 0x1eb400448139362))))) (q (q (q (q (w 0x20b64fe80088f5b 0x222b7c56f0011 0x252c00448299052 0x212e5bb80089093) (w 0x2233dc67b0011 0x210c004485596f6 0x15ae2b580089087 0x2243dcb8d0011)) (q (w 0x260400441018202 0x1ab6356800890fb 0x22408c8110011 0x1f64004486190c2) (w 0x20c641880088fb3 0x23a07cc0f90011 0x2924004408f8576 0x20fe41f80089107))) (q (q (w 0x22444c2bb116d 0x3b400440d181a2 0x116622c800881db 0x8ea447c2bb1261) (w 0x1724004423b8576 0x2e00580088b93 0x22450c2bb125d 0x296c00448af9666)) (q (w 0x3d607a80089163 0x2245ac9cf0011 0x4ec00440e581ca 0x22de4b180088277) (w 0x220cdc2bb0335 0xaec1204205840a 0x72e0e580088483 0x222adc55b0011)))) (q (q (q (w 0x4c00445638ac6 0x205640a80088027 0xc7a004c0ff0011 0xaec1f340ff8576) (w 0xd644328a6c8577 0xd662478224863f 0xb121f3c28703c9 0x152a432c0d9130e)) (q (w 0xe4c30081a312ca 0xd2c0b6858b0bb2 0x25dc208888b03c6 0xa1c032894707ce) (w 0xe4a1f3c1d50b96 0x2892464c1e31876 0x133c28d48cb81de 0xf042a548d1898e))) (q (q (w 0x186a2f6c59d0bda 0x20e2469c63b0562 0x32dc12983db1366 0x1ab21edc58d0aba) (w 0xb5246bc793123e 0x153218dc2b10636 0x15643c948e19012 0xc6433a45598ac6)) (q (w 0xa7c63b4563996a 0xb5a14fc58d0b2a 0x28c4c148ed85f6 0x23f61188a3e91ef) (w 0x289a47fc849022d 0x4f229fc62d0a7e 0x13a40cd49018882 0x814610419b891e))))))) (q (q (q (q (q (q (w 0x17f430682d2922f 0x2be27380ae9243 0x136636586fd09b1 0x166a37ec88b0fa1) (w 0x191c32289298776 0x24c621f8a6a925f 0x21fc381c3830e05 0x2e8249cc0d9090a)) (q (w 0x24fe25d88c1111a 0x221a4a5c16d05a5 0x2d124aac25104a6 0x2ee432586350b1a) (w 0xacc63949578c8e 0x258e3a8871b12b7 0x1c6c68d8d070e69 0xb3441f816d032e))) (q (q (w 0x1d4408b49658ea2 0x1cd468d896292d3 0x25a424887c91212 0x1f224b1c751032e) (w 0xa0c08b849116de 0x25a638d8d1b0e6a 0x4d43e9891b1485 0x218408082430456)) (q (w 0xac4159896906c6 0x258c40488b505a6 0x1d4430f875912ca 0x15ac57181128203) (w 0x4063a881010eee 0x15ae2b58ae31061 0x2a9c0f082b31295 0x346a48dc11300b6)))) (q (q (q (w 0x311c3e9494b81e2 0x7943e682850fa2 0x246c0b681a3035a 0x16c55382b305a6) (w 0x15ac3bb861f0226 0x258c4a588b692c7 0x196c33086fc916f 0x20c40aa804d0aa2)) (q (w 0x1f4c3e4832109de 0x1cd414189090676 0x15ac3bb861f116e 0x68c5058830809b) (w 0xa0c19d832105da 0x98c1ad87d08aa3 0x68c0f282ed050a 0x2a9c33d87930262))) (q (q (w 0xb4448d816d00b6 0x21540898bab040a 0xabc30f875901e2 0x1343ce85510e6a) (w 0x136080856b0eee 0x316c66081751251 0x9bc34f4101842e 0x10fc21e86528263)) (q (w 0x2cbc2ee88a8842f 0x9be3048a6084c7 0x195a1adcd0f0a95 0x173449d443d8656) (w 0x11d22a8c64b0c8e 0x135c2d58375122a 0x15ae302885c88eb 0x147c01c8cad1921))))) (q (q (q (q (w 0x350c40d8227163e 0xccc28084ef0996 0x33fc3be40398892 0x316a2eeca390cbe) (w 0xc9c23783030a66 0xcf4287838f04e2 0x1cac0ab840f0156 0x1a1c1bb807d0e02)) (q (w 0x1ba41cd835f0db2 0x12d46a1834b183a 0x14c3828877003a 0x28b432386450c92) (w 0x17fc30886311832 0xb640aa80910bba 0x216c3a28627061e 0x1ddc199877b01e6))) (q (q (w 0xe658a80390ef2 0xf4088856b1089 0x3cc1af808b084e 0x68c4a6877c807b) (w 0x189c19982f7062a 0xb040a182be80fb 0x1c1401f807d0542 0x1bec27e8889007a)) (q (w 0xc3c01c80f309a6 0x1dec31383330e8a 0xe66a1885b0892 0xf620c84ed12dd) (w 0x251a03ec6611639 0x1e04113834b0216 0x1cac26587830a3a 0x14043a6403d807a)))) (q (q (q (w 0x18743bd4091807a 0xf0410b84651592 0xb0c07984630696 0x2ae048803d0f02) (w 0x138465684c90ef5 0x89c293851f0cc6 0x1e0401e82c301e6 0xf624880ab0122)) (q (w 0x24618e819105a9 0x1e0a055c19305a9 0x1d4431087b1109a 0x1dc442982af0e8a) (w 0x21426787528217 0x1ab46a1887b11ae 0x2a0c3bc41438e8a 0x15141bb42c3807a))) (q (q (w 0x350c0a183350e02 0x1c1412b89948607 0x19bc2e0801d12ce 0xda41b586ed0efa) (w 0x10344c8829d1706 0x21c0a0812308a2 0x188422483af099e 0xc0c333878118d6)) (q (w 0xcd43a882c30e56 0xf43bc810b0f06 0x146c37d85c4853b 0x199c6a18335053a) (w 0x1e0c161872b0606 0x1c1214ec03d0ea2 0x26c1fc88190942 0x1e4425888d10a16)))))) (q (q (q (q (q (w 0x1ab43c988d7010a 0xb0c3958303053a 0x1de43c187510e8a 0x68c0e9429d807a) (w 0xc8411a8b8105aa 0x128438080b507c6 0x2d604d870500d2 0x232c0fd834b0801)) (q (w 0x12c405a806f0322 0x18842ad88d7010a 0x1e0414e84d30ea2 0x1e4c08587830d5a) (w 0xc8c20440b58e8a 0x74e4d78157064a 0x1cac46b80b511a1 0x1d14356822d03a6))) (q (q (w 0x1de408587830ea2 0x199c5848781007a 0xa74269803d0f06 0x220c21787a4816b) (w 0xebc00e835f0242 0x4844b087048243 0x133c61a839b0406 0x135426b84d3075e)) (q (w 0x21ec03f8a4c8243 0x484587837683a7 0x4862698d43066a 0x102c37481b90679) (w 0x50c116872b02ae 0x135405a81210d5a 0x42c3c1829d09ae 0xf43bc87450ea2)))) (q (q (q (w 0x1ba43b283ec816b 0x6e401284030d92 0x21fc3db89050646 0xcf41a0824b0816) (w 0x14c4528410b82ae 0x12c425a876f0072 0x1dc452f8a031982 0xd0419e824b0216)) (q (w 0x1de40ab840b0f1a 0xaea01cc0b5007a 0x23ba085c4cf0842 0x1c04338832d0522) (w 0xddc37d809b0836 0x172c01c872b0216 0xe66a180b50e8a 0x13dc1908b7911dd))) (q (q (w 0x21fa085c09b0e02 0x2e0c3db8273088e 0xccc664833b0ee2 0x42c1fc8b4d0642) (w 0x1cac3c0851b0df6 0x21c037823a8217 0x48454d87048243 0x23c11b812301fe)) (q (w 0x133c04381470282 0x2d4224872b0216 0xe43338d4301e6 0xa245b740b5807a) (w 0xe43c080b501ff 0xe63c1803d0ef2 0x1e0c01c8b150eed 0xf631287828073))))) (q (q (q (q (w 0x27ca05ac4cf1529 0x8cc2eb410b93b2 0x2fa090c27f057e 0x1c120a1c4a115b2) (w 0x50c03f808516da 0x13ec10186710522 0x1cac3d782358e8a 0x142c28683f902ae)) (q (w 0xe43ba87830976 0x8ec3b187808477 0x148211dc0390eea 0xdda14ec4e7091e) (w 0x1894247822514de 0xf1430a8984844b 0x139c247851f0afe 0x20e45398a548577))) (q (q (w 0xa7433082ba8587 0x154c3c1823b0ef2 0x10a46bb8a008577 0x123c112851f06b2) (w 0x154c14e86610576 0x1de43c184e70c4a 0x123c38c42258476 0x1de411284e70c4a)) (q (w 0x1dd438787830476 0x18e448042258072 0x19843d983768477 0x11fc2b985b5129e) (w 0xe43ba80c50eee 0x1ddc1fc82348577 0x1dd425d88990a16 0x1de4541872b0072)))) (q (q (q (w 0x1e0c5c282bb06d2 0x18ba11ac2250efa 0x67c1bb83d11912 0xaee2478a6f0c52) (w 0x1dd43c087630ef2 0x8943be82350f5e 0x3b42d343038072 0x66c1c0837b0882)) (q (w 0x2cdc23e882708e6 0x14bc3a282d90f06 0xe43d7848f0c52 0x13a466c853e861f) (w 0x1dc43f3833b0642 0x10442ed858b061e 0x1ebc181872b19d2 0x8d43c087630ef2))) (q (q (w 0xe43ba82250efa 0x162c4498ba0844b 0x16d43c0840d0baa 0x14bc49f861f0f06) (w 0x8d62d480390eea 0xe43ba893f0015 0x190c52587828607 0xd2c4628780861f)) (q (w 0xc3c2c585471162 0x35ac12e893f0c3e 0x159c2b483690606 0x14bc11284d3046a) (w 0xe43ba84bb0c52 0xa2c10c84d8846b 0x11b411287810c9e 0x162c11a80390eea)))))))) (q (q (q (q (q (q (q (w 0x1d84448822a8433 0x4f2181c6290a5e 0x12b40a9430f8c26 0x97412f830f0c36) (w 0xddc2208303039a 0x1d1410c859f0b3a 0x8d43bc822509a6 0x15a42b3837b1896)) (q (w 0x2e20a9c6290a5e 0xe3c1c8841100b6 0x24dc12b825f0f02 0xda42b48c4b039a) (w 0x123c61140b98ace 0xec51a8c590172 0x151c2a4834b11b6 0xe411284d302a6))) (q (q (w 0x14bc62582350ef2 0x123c610403b8c52 0x1de411284d30173 0x54e01d8603046a) (w 0x73412e865f0f05 0x15a401d85ff02a6 0x14bc11284d31896 0x18a466f403b8c52)) (q (w 0x15220a9c2350ef2 0x2a4c07788a11112 0x1d143c185b5091e 0x1de4297822509a6) (w 0xee0a9803b046a 0x153428f834b16c5 0x12045498369032e 0x1de40a9803b091e)))) (q (q (q (w 0x8942698745046a 0x2ffc28f403b8a5e 0x1d142478a931246 0x54e314822509a6) (w 0x234c2218a3b0e09 0x3b422c82198456 0x1e0c3a284250782 0x64c10c42358b16)) (q (w 0x10342ea858b0a9e 0x2d4439581530ef2 0x1e0c2e087810b52 0x14bc314855f0ac2) (w 0x86601d85730e8a 0x8641a5890307e9 0x1de44fc826b081a 0x157c5a8872b02a6))) (q (q (w 0xe401d85730f02 0x236c05f42198b52 0x8640cb806f0a9e 0x27e411a858b04d6) (w 0x54c3bc840d0baa 0xe42d48b510e56 0x1e0c2e085bf0f02 0xec2b9855f0ac2)) (q (w 0x235a10cc52f0c52 0x1404341833501e2 0x15cc3c184d30e8a 0x30da11ac2250076) (w 0x1de42478a9301f6 0x8942698745046a 0x140436889ae846b 0xdec076842884af))))) (q (q (q (q (w 0x123c23e8a930a3e 0x176c2c582570ef2 0x8d43958ce90822 0x89426987450432) (w 0xec2b987810a5e 0x79c3bc40ed8f06 0x1d145a885a904ae 0x45a10cc7830f02)) (q (w 0x54c247838115da 0x2bcc3a3848882a7 0x319c68d81130ece 0x1e04206862909a6) (w 0x86439581530ef2 0x89426980ed0602 0x3b63b8803b0ae6 0x54c51c83210909))) (q (q (w 0xc0410c872b0f6e 0x1dc407685ff0c3e 0x15cc236822509a6 0x1e0c01c87750076) (w 0xec2b982ba81db 0x86619985c682a7 0x89426981530cce 0xec3c180ed0ae6)) (q (w 0x2e43088b7282a7 0x2d442d482570ef2 0x1e0c07681530e56 0x15cc3c0822509a6) (w 0x1b94251403b8076 0xd34202838e81db 0x115c2e58a5082a7 0x2b7c24b857f0466)))) (q (q (q (w 0x14c449f864b119a 0x8d601c87750976 0x1dd425d849d09b9 0x7c5f042578072) (w 0xe5422a843506e6 0xd3422b840502a6 0x89411a82570976 0x1dd401d877d08da)) (q (w 0x9d42aa41538072 0x54c1f083dd0976 0x1df411280390eea 0x15fc4f641538076) (w 0x1e0c14e86610f02 0x14a41ec81530ef2 0xd2c1ee83e10aaa 0xec3be822519aa))) (q (q (w 0x8d4160861e846b 0x17dc2f78647089a 0xec3be855519aa 0xf741f080390eea) (w 0xa743bc403b844a 0x136211ac78302a6 0x19843c0828b092e 0x54c3bc803b046a)) (q (w 0xe43ba846d0f06 0xe43ba870f044a 0x54e01c87428077 0x25dc2d685950585) (w 0x280c3958ce916a2 0x1dd4145803b0962 0xf543be81830072 0x139459a8b370e0a)))))) (q (q (q (q (q (w 0xddc05786610f02 0x123c01d84cd098a 0x1f9c0a987770f06 0x13141bb81530eee) (w 0x202a057c03b099a 0x24e2023c887008e 0x54e46082a31772 0x166c285827303ed)) (q (w 0x19cc363871507f6 0x192c0c086af0d72 0x18cc31a8adf08ae 0x3642988d5f0be2) (w 0x17cc5dc42259182 0x8966af8225046b 0xec25880390eea 0x13da12bc0af0ef2))) (q (q (w 0x199c0c9876309a6 0x162c626854f0f02 0x2e8432587830696 0x1de425887750c3e) (w 0x14bc01c80af0076 0xf43d7429d84ae 0x4cc0a1403d8072 0x21ec40784fb0ab2)) (q (w 0x142c3b183f90f02 0x1b6c39580f10e8a 0xaee25880390eea 0xf0c407887b0285) (w 0x1d14252813306ee 0x15643c080390f5e 0x1b6c39580f10e8a 0x1ebc15d84d30962)))) (q (q (q (w 0xf242a341338072 0x2a443078d79079e 0x4cc2e586670afe 0xf43c182bb09a6) (w 0xec1d2829d0f5e 0x1de401c82570c3e 0x14d456f403b815e 0xf625d864b1742)) (q (w 0x3b2057c3691599 0x2a0c03340ed8d96 0x1bb433f8cd500cf 0x271406b80b30cda) (w 0xe3c022858f13b6 0x36418f4133881a 0xec2c6877a8287 0xfe4557848084af))) (q (q (w 0x1e0c273848f0a3e 0x150412b809d0962 0xec3bd80390eea 0x95c544877884af) (w 0xec3bd80390eea 0xa7666a84a684af 0xec3bd85411741 0x1dd215dc0390eea)) (q (w 0xec3bd80391422 0xc3e22588cc8607 0xc3e1878533089d 0x11f215ec9c5057a) (w 0x2ad40108acd06d2 0xaf4532839b0d72 0x14ac511885f190e 0x1dec01c85410eea))))) (q (q (q (q (w 0xc0c15d87790076 0x841bc8acc863f 0x1ae43728ab50002 0x2bf4219839b0d96) (w 0xf5c56643278bea 0x214c08e4359872a 0x10c24780f105ce 0x5fc35786690082)) (q (w 0xc9c1ac805b0042 0x10d457e85370466 0x11b43ba85f90bea 0xec3bd80390a82) (w 0xc7c18182bb0ef2 0xde400280da82ff 0xdde5ec868d0dce 0xde2053c0a70151))) (q (q (w 0x29c56683770002 0x1b9c37b84a3082a 0x2a65328bd90d96 0x16d41bbc80517ed) (w 0xda43c184e70cc2 0x1cac328878286f3 0x2a41bc838f07fe 0x5fc14d844f0962)) (q (w 0xe42a0846d0eea 0x95c3c0803b0ef6 0x1df418182bb0ef2 0xaf43b9417f863e) (w 0xe42a08775145e 0x1ebc0bf803b0ef6 0x158c36640398072 0x140618d2e8077)))) (q (q (q (w 0x10e44ae417f8546 0x331a12bcb2105c2 0xa6e31b825713b2 0xee19283230075) (w 0x325215dc21708d1 0x1552181ca03089a 0x17bc2f280b30096 0x280c32388c10d92)) (q (w 0x23046b18ade8097 0x12c4360431f9406 0x7c0228be086f3 0x27521d2c395071e) (w 0x12ec3cd43c18246 0x221c192831e8787 0x15b218fc2a31772 0x2b4a1e2c569128a))) (q (q (w 0x265a1e4c00f070a 0x241c0a643cf8882 0x65c51043d184ca 0x31439a43d78ffe) (w 0xbec3ce43f58e66 0x84401c43ff809a 0x180430b82d08423 0x6360c6803885a3)) (q (w 0x3a607482b305a5 0x247443d8ae10d59 0x25dc2c687d48803 0xe2143c28707ce) (w 0x3cc64d406d80da 0x83610680388807 0x75c2fd8d8714f5 0x1b3c5ed86eb0e3e))))))) (q (q (q (q (q (q (w 0x5cc151815b0d92 0x2e143ee440982ea 0x1f541b4836f0fae 0xec443441582ea) (w 0x1b7454581d903ba 0x11e40818669084b 0x27a40b98175082a 0x1092214c2a317da)) (q (w 0x10a421c8669082a 0x2fb443f817302ea 0x105615180c513d2 0x1452212c471110d) (w 0xbec3fb442982ea 0x10ce0128d50885f 0x1722223c80b008e 0x2af2225c14714ea))) (q (q (w 0x21543d8816d0652 0x2042228c2af0c3e 0x17f443e82f314c6 0x3c417d82af0f5a) (w 0xe4228803900b6 0x20c402d80f10146 0x584384445185f6 0x114457188e9018a)) (q (w 0x45c24784911062 0x3c4102885905f6 0xbcc2fe87b082c3 0xabc15c804f0652) (w 0x248443e88108573 0xbec07d8113005e 0x216439244518146 0x3c408982050572)))) (q (q (q (w 0x11440b080a305f6 0x1a442b870a82c3 0xbec1028113055e 0xae442c801a88df) (w 0x3c4089820508de 0xbec3ca816102ae 0x53200dc4510146 0x1f3c4854161812a)) (q (w 0x285c41c86b9173e 0x270c1c7804514e2 0x175412684b30972 0x9fe20685db04fe) (w 0x2832083c10705d1 0x28c1a142b986d2 0x114624b877e8687 0x219a237c62d16c9))) (q (q (w 0x139c0db44718c4a 0x4b631e812c836f 0x4da239c4f91669 0x183450941378c4e) (w 0x2b633080ac893b 0x1e2a213c0fd084d 0x188440a44a3873a 0x129e03788ca894b)) (q (w 0x2a4a072c2fb01c9 0x189c21e44ad8146 0x12ce30f88e0887b 0x156a131c63904c5) (w 0x188c1e24017802e 0x463118010878b 0x215a25cc60b1589 0x340e944c5901a))))) (q (q (q (q (w 0x56e0b9815a801b 0x4aa0e9c5930ba5 0x136c426412b8462 0xa4c01c423185b2) (w 0xa5614a80388527 0xe20c3c1870071 0x15e401c4185830a 0x136e2ba803889b3)) (q (w 0xe2272c5770071 0xa3c01c42998532 0xa361468038851f 0xe2100c2010071) (w 0x7e401c41ed83da 0x1d603a803883f3 0xe2039c0730071 0x1ac01c407180e2))) (q (q (w 0x62e0c5803880d7 0xe217ec2fd0071 0x6ec01c42f985f2 0x6f60de80388377) (w 0xe20dfc1bf0071 0x70c01c41c5838a 0x6260c480388387 0xe20c7c18f0071)) (q (w 0x7a401c41f583ea 0x7fe0ff803883d3 0xe20f5c1eb0071 0xbfc01c41c18382) (w 0x826104803885ff 0xe2103c2070071 0x82c01c420f841e 0x7360ea81cc8073)))) (q (q (q (w 0x6720e8c1d503a1 0x7540cc419d83aa 0x82e0ea857e8333 0xc0203bc1d500ed) (w 0x172c44541d583aa 0xd14238870a8603 0x6342a644f9868e 0x5b43a445158c3e)) (q (w 0x18742a6451d8b16 0xfe4200452789b2 0x278a299c0751706 0x1e54390853304ea) (w 0x11841b786db17e2 0x5941d183a9073e 0x25344e382be82cb 0x1c842cc857d0e36))) (q (q (w 0x5d467d8a4f1436 0x1c6a13ac52b0aa6 0x154c2be82fd1a8e 0x10cc3db427584ea) (w 0x1b54643453590fe 0x1c6c319848d1072 0x2a744ae85fb13fe 0x31c66345378a56)) (q (w 0x5ec29a85368a7f 0x21fc0be853f01aa 0x14ac15182ad0f6e 0x2554420417d8892) (w 0x14ac13a872102fa 0x1c8460f853282fb 0x1b6c0b28bf10276 0x5f436f87970e36)))))) (q (q (q (q (q (w 0xe7c1a3834308c2 0x5f639283a30752 0x153c4f1858b137d 0x118436f81650a4e) (w 0x18741a383490686 0x1c1c27c871b06de 0x2e9a0b2c72502fa 0x25442f78bdb09ae)) (q (w 0x18dc1b789e3035a 0x144c29342758546 0xd0c230816504ea 0x13e438d87250692) (w 0xb120b2c17d0e0e 0x151a13acadf13ea 0x187426c85270a3a 0x144e1a4834308c2))) (q (q (w 0x11840be80cb0e45 0x1c2c065c3450692 0x147628085130e0e 0x1404391817d0e15) (w 0x14720bec5130e0e 0x5f6230817d09ca 0x28c0be82270e49 0x1d3c38d417d8686)) (q (w 0x9c2c38cc68a27 0x1e1c16285f9054e 0x112428ec175136a 0x192c4fa83868a4f) (w 0x9d40b6854f0b16 0xd1c29387070c3a 0x5f41a483430146 0x9740e6417d8a26)))) (q (q (q (w 0x9d602e8ca884bb 0x2f6c0f087e103bd 0x188c2da85710346 0x118460f870b0e46) (w 0xbec07c45138692 0x177c54c40f9855e 0x44430981cd0802 0x16d416682d50ae2)) (q (w 0x1c8c0b680cb0c46 0xd242308c1f0a26 0x1b6c5f88a03068a 0x1c8438588830962) (w 0xea41d1839f01f2 0x124439287970e36 0x1884051834708ce 0x32e1a1817d0ea2))) (q (q (w 0x59438389eb0e45 0x3e4390870b0196 0x1e5c1d1849108c2 0x1884051834708ce) (w 0x32e0be83430ea2 0x26438583350299 0x2fc40658793026a 0x1c9425883a30db6)) (q (w 0x12441d4839f1106 0x1884051834708ce 0x32e1a1817d0ea2 0x2fc40a6c0750225) (w 0x1c9406582ff0db6 0x119c44184910962 0xd1c1cf83a90746 0x5f431087510146))))) (q (q (q (q (w 0x2bc41d240cb8686 0x22b40bb80c701b6 0xd444108ca315fe 0x33a06dca110976) (w 0x32c38480a309f2 0x70c2728a568197 0x28c1a28566819f 0x1c2c1a484610b6a)) (q (w 0x153a0b2c46109ca 0x188c0b2417d8c3a 0xf6424b81c682cb 0x1c2a0e3c50d0a22) (w 0x1e439c416582ca 0x1cc31f80ca80f3 0xbf417941cd85fa 0x1c405f43438c5a))) (q (q (w 0xb52038c0810526 0x15945d740818c42 0xd263158a390cbe 0x184c2ff80fb0121) (w 0xcd42e086828123 0xa54147822a874b 0x119e1a887868753 0x9d647582751129)) (q (w 0x13e615184850581 0x55430881f10911 0x122631284fb12e6 0x152a289c4bb0c95) (w 0x662293c59d06ba 0x153c1e9823d0066 0x14d645a84688333 0x60229bcc0102f9)))) (q (q (q (w 0xa9462d82c1004a 0x32a2a0c6b10d8a 0xbb2075c0fd01d6 0x2b243ed40fd8382) (w 0x13ec27b45458faa 0x4a6094876c8a8f 0x16a42fb8a1f1409 0x153e0d688bb13c6)) (q (w 0x250406a88bf0ea1 0x35426445558992 0x63c472455b8f6e 0x5522afc4db0a5e) (w 0x1e5a2b1c48103e2 0x62c166456586c6 0x14457b418b81f6 0x7360e181cc8acf))) (q (q (w 0x45c08d806d0b09 0xbcc1c5820e8ad7 0x6ec115438b85da 0x213419582b505da) (w 0x15b61d98bc88377 0x5722bac18d10a9 0x69417182a10102 0x1fba2bbc2cd05fe)) (q (w 0x15e60b6818504da 0x1d7419285770d5a 0x5722bbc2470fba 0x15dc3cf40f981f2) (w 0x1d74078879301f2 0x10944f940f9848e 0x11c19d89d91552 0x109619282a30b12))))))))) (q (q (q (q (q (q (q (q (w 0x15de0e184e5041d 0x136410881890375 0x15dc3eb892d0faa 0x9c43ed873700ea) (w 0x9ac126824904e6 0x44a124c2fd0eba 0xadc2c280cb00e6 0xc8417688230382)) (q (w 0x92617e82490676 0x98c0aa8a39176d 0x32b40f7863911ba 0x18742a6854906ba) (w 0x14bc2ab87d6849b 0x1cdc380824d0a52 0x1f7406287bd00ca 0xc840f187d510de))) (q (q (w 0x4dc11142638676 0x14bc3ed86670bae 0x1c044bd87d70ae6 0x5b430e80650e6e) (w 0x98c06281df0f7a 0x94c0f188950faa 0x9b419d8321049e 0x10943cf86270492)) (q (w 0x209207cc7dd01f2 0x1f5a111c029004e 0xf84558426392a6 0x25ec4a687f30a82) (w 0x33c3eb427181f2 0x172c30b82af04e2 0x1f52067c7dd0c4e 0x33b44a682710aea)))) (q (q (q (w 0xbcc0e181c10fae 0x1ef431385cb019e 0xbf40dd822d018a 0x2f32067c75d0fba) (w 0x9c627285b50386 0x33a139c81f0fb9 0xdbc13981a3126a 0xbf43ee82710fae)) (q (w 0x68c0e18262819f 0xf143008a6a84c7 0x9c6065843f188e 0xe4437186d5016d) (w 0x18dc1b786790726 0x32c06082710fae 0x16c03680730222 0x1ef407987dd0072))) (q (q (w 0x1edc012816d018a 0x33c3cf82ff10fe 0x30bc14d40b788da 0x13943ea87d708f6) (w 0x1edc01280b709b2 0x1e7c17f82a310fe 0x34ca05bc0c5019e 0xe4447389ab1456)) (q (w 0x5b4103805b0726 0x3a4065427186de 0x7fe036807303fe 0x44a12bc2db04ad) (w 0x21fc078862103fe 0x1f5c2958a9d04e2 0x172c26c84e50faa 0x3143de80cf0f3e))))) (q (q (q (q (w 0x16f42f34271816e 0x220c1158a9f1922 0x6140698135061a 0x10fc159883f031a) (w 0x5b467680cb10fe 0x83c104806d00e6 0x3143de80b704e2 0x33c3cf87dd0eba)) (q (w 0x3a4310815c816f 0x1b403981eb0196 0x1f544a687d681a7 0x20c209ac4d909ca) (w 0x576108816d10fe 0x221c190812307a1 0x1cc03a80d30196 0x34e0d1815d00da))) (q (q (w 0x152c1ea859d182d 0x2944478aa517b2 0x12c435281590866 0x19b43b2822d0f1a) (w 0x4143ea8c15063e 0x11ec06a80250642 0x21fc3db888711be 0x34c17f81e90546)) (q (w 0x2dc0d18bdb026a 0x2963ee80cf0f3e 0x1d74092832d07a1 0x189c0b140b78fba) (w 0x1f5c0bd829a819f 0x139409a80c50faa 0x1edc01282a309b2 0x1f743ae86ad10fe)))) (q (q (q (w 0x34e052828f052a 0x34c1968d690419 0x1ab4092887f02da 0x2dc3ee80cf0f3e) (w 0x1d741d48299051e 0x6ba05bc0a5052a 0x31ac21c84970732 0x69a067c1b90dfe)) (q (w 0x33c06e86750862 0x11ec0dc82e10d22 0x33e43f802502f6 0x1ef429381ef02a1) (w 0x49406787d5018a 0xa8c19682c10676 0xbf40fa82010f3e 0xa541d480b705fe))) (q (q (w 0x1f743ae80a504d6 0x305c60c83a6814b 0xa0c0f18d430346 0x2daa05bc62700ca) (w 0x26404a861703a2 0x1c040aa824d13d6 0x1cdc293862703de 0x2943ee846d016e)) (q (w 0xccc3ee40b78a4e 0x5f466b8bc8819f 0x191c294858b0776 0x125c369823f0c8a) (w 0x1f5c1b787f309a6 0x1f7431380b70ae6 0x2aec13b8cf0816f 0x2b7c62d82a70776)))))) (q (q (q (q (q (w 0x5b42c382bf0e92 0x3e429880cf016e 0x2940ea87bd0b96 0xd542cc8c08819f) (w 0x10a42c38c5b054e 0x3e40ba89b50f0e 0x9dc19582ee81a7 0xa841dd8abb045a)) (q (w 0x189c15f8adf18b6 0x5b419980b6826b 0x1f743ae8135016f 0x10543cf85cb01f2) (w 0x1d2209ac0a50faa 0x10543cf8135016e 0x1f7406987d5019e 0x34d205bc7bd014a))) (q (q (w 0x1b843eb8aad06ea 0xeec389886d0dd2 0x24bc0b687d50b16 0x2fb44da86450c8e) (w 0x17c42fa8437057e 0x172c3de80b70bf2 0x1a3a05bc0c5014a 0x7f4003c0e1000e)) (q (w 0x1e7c067cbdb1136 0x1f74623800b0346 0x34e05b80c5014a 0xd5a067c1ad019d) (w 0x33c3cf862705f6 0x2943ee80d30fae 0x3143de862101aa 0x226c60740cf816e)))) (q (q (q (w 0x6b44e68a6917b6 0x172c07c8cb10d86 0x33c3ea80b7014a 0xba465581b881a7) (w 0x1a44334810511c6 0x3865ed80e10d16 0x11e4190826f1285 0x10e408189d909a6)) (q (w 0x68c0d5800718d6 0x354a003c62301c2 0x68c29d80e18a52 0x5dc44d8027003e) (w 0x7c00386c2803f 0x34c3eb86230b6a 0x2dc06280cf0faa 0x32d2003c0a50fba))) (q (q (w 0x28b419180b799f6 0x17d421c82e705ca 0x19d2067c5f90be2 0xba42fb81b919f6) (w 0x68c0fe8bdb05ce 0x183c3188571145a 0x1f742da8623014a 0xaa451680b681a7)) (q (w 0xb9417488070bee 0x34c51c832113b2 0x11e423b836909a6 0x1b0c05287dd019e) (w 0xd5403180e0816f 0x33e2da862319f6 0x5dc06781a31a4d 0xec12a82e2819f))))) (q (q (q (q (w 0x325a069c1df02e2 0x38613b8a590372 0x78c06980650125 0x1a24337867501c2) (w 0xb8437c40938cda 0x1c7c35185af0126 0x41406786790cd2 0x1f743eb80b70206)) (q (w 0x1b0c05285cb01f2 0x24e36180a5183e 0x3843e180650931 0x19a433a86a30d5e) (w 0x1f5a05bcbdb03fa 0x33e1b4836f170a 0x15cc0d18a090a99 0x2da069cc470a5e))) (q (q (w 0x34c3eb81ad0fea 0x188405283910696 0x3143de80cf0d86 0x33e3ee80930faa) (w 0x68c0d68c470fad 0x33c03180b701a7 0x1f7436180930faa 0xeec55d4093814a)) (q (w 0xe1c4608c9502ea 0x1c04982c51662 0x1e07c85cb014a 0x3e436286a502b1) (w 0x187418089d10d56 0x1f6c3ea80c50f7a 0x32b429b4093800e 0x1e7c07981370e02)))) (q (q (q (w 0x1f742c580930646 0x1cdc65c83210cce 0x3143de861d0602 0x5b43ea80070fb6) (w 0x18cc26040a58962 0x32dc3228863080e 0x1f6c0628285014a 0x7dc61540a5800e)) (q (w 0x233432586471b0e 0x29462d8092816f 0x1f6c07c8285016e 0x297c19d4093800e) (w 0x1d242ca8c5b10fe 0x70c26d8ace814b 0x74c5be83690fae 0x1c3ed85cf018a))) (q (q (w 0x165436786e3014a 0x1d2462d879f0bee 0x1f6c07c887f057e 0x17bc32240b7800e) (w 0xdbc4bd87ed0b9e 0x136c0d187d704c6 0x1e7c17e8211040e 0xa2439b807504d6)) (q (w 0x42a067c0070fb6 0x6043578383008e 0x33c15187b7004a 0x3e411785410d76) (w 0x1f5404980b702da 0x21c0f784f6819f 0x165404789770e6e 0x255c2588703045a))))))) (q (q (q (q (q (q (w 0xa8c3db80d5004a 0x2dc33380f90fba 0x1f6c19d87d50126 0x196205bc0cf000e) (w 0x87430981c3059e 0xbf40dd884505da 0xc8405b879f0c4e 0x1d7404980cf0676)) (q (w 0x24e00386670fba 0x63417f831d0599 0x81c0ff8208816f 0x8ac32b825b04c2) (w 0x202446980b7065a 0xbfc45a892101ea 0x199c3ee875d031a 0x24c30f80f1000e))) (q (q (w 0x101c26040b78faa 0x9ec319864b10c6 0x1a9436288ab0b2a 0xd0419d832302b2) (w 0x31418080f9050a 0x1c3ed80930c3e 0x2742067c7d5016e 0x33c3cf41058036)) (q (w 0x1f6c04980b7020a 0x5c41ed4093800e 0x12c429a82ff1972 0x192c319816d0696) (w 0x14c44a08bef0a8a 0x18843ed858d1982 0x24c06287bd01e2 0xa6c66940b7800e)))) (q (q (q (w 0x26e43e7847b12d6 0x17c40148bbb016e 0x25045f785450be6 0x3304062853101f2) (w 0x1c3ed80930b1a 0x1f5c0e182728053 0xedc31988391a42 0x192c322896b05fa)) (q (w 0x3e405b89b91592 0x1f6c049858d1982 0xa6014879f000e 0x14e2049c38b0419) (w 0x84205bc59902f6 0x6f4027822b030a 0xdbc4d08c6e819f 0x13940df845281f3))) (q (q (w 0x4d60d688c68217 0x3c00a80190195 0x1941418c52801f 0x39607289168033) (w 0x1eca09bc5fd0d79 0x22944ac415d8ae6 0x23520b1c5b50762 0x146c2e0822b0312)) (q (w 0x73c32d85ff0c76 0x5de29780a30cb2 0x168c0ca83610f11 0x12541c4851a832b) (w 0xda42d483768357 0x6be2738c6f026a 0x148a067c0cf0411 0x3a0dec4c309c2))))) (q (q (q (q (w 0x16842f441cf882e 0x13b400741d3883a 0x167c43641e98dea 0x13ec36b41898312) (w 0x1ce03980ca83d7 0x2ae424e406d80da 0xccc4118b7301fa 0xadc03641ef89f6)) (q (w 0x2a2411287a083eb 0x7f63cd87a70786 0x7fe17e84fb0d4d 0x1e7a100c66703fa) (w 0x7fe333820103fe 0x12ec01e82250f95 0x31d41c94201818a 0x1f143dd836f081a))) (q (q (w 0x7f417e82010f82 0x82601487c883fb 0x7f60ff849303fa 0x28c40ffcb091021) (w 0x1e9c54487a1031a 0xbfc33380a30f36 0x7f43ca879f03fa 0x8be3ca8d84841b)) (q (w 0x8620fec1fd041a 0x313c1cd420d89f6 0xf425d81528433 0x122211fc46d02a7) (w 0x1edc223824d8642 0x9560fe823f10fe 0x122412dc32109f1 0x7f412a87bd08da)))) (q (q (q (w 0x3fe07f8b8284ab 0x1f043e287bb081a 0x7f412a82090402 0x83c0c6857a8403) (w 0x6144084207840e 0x95627b8b09041f 0xbfc051876309a6 0x13ec0c681fe84c7)) (q (w 0x2c3433382630fc6 0xa020ffc2ff0146 0x276c4e186e90042 0xd4457e858f15b6) (w 0x1343e5852b1ae6 0xbfc0ff87cd0fa2 0x1d441841ff818a 0x199c12a42638e66))) (q (q (w 0x95617f80a314f2 0x1782138c20103fe 0x3fc3dd42738646 0x1f043e2840d04e2) (w 0x3fe10081fd03fe 0x7f601484890f91 0x6340fe83351021 0x1ef43ed8acb0faa)) (q (w 0x28c10082ff01fe 0x19643188d5e81ff 0x1d410841fd8642 0x1cbc26c818d0532) (w 0xf43d041ff8f42 0x71a100c3c3044a 0x21f410741c78976 0x1d408d4225885e)))))) (q (q (q (q (q (w 0x7fe58681fe84e3 0x208a138c2fd04e1 0x1c42140c1b3093a 0x2e846b281810d66) (w 0xf425d886515be 0x172c0dd822d0a26 0x60610082fd0146 0x60417f879503fd)) (q (w 0x60607f81c702ae 0x1d40ffcb5b001d 0xc8455281670532 0x59c552800e8403) (w 0x3140a9818082cf 0xa6e1a58ba08303 0xb3e26c818d0966 0xb3c16dc14d0e71))) (q (q (w 0xb3e58680f105fe 0xb3a176cac70f95 0x3fc0e381570302 0x61c0f782108303) (w 0x184c15b80cb00da 0xcf4190884501fa 0x61e3aa82fd0376 0x55c3998a790501)) (q (w 0xbf40dd8295030e 0x2a8441c41878eaa 0x114419187030b06 0x2aa419e878d18ae) (w 0x1edc43f80250546 0x1ccc100844683df 0x21fc3db81ef02ae 0x61e3e081870f36)))) (q (q (q (w 0xbfc31287550449 0x33c039821083df 0x3c4408831b051e 0xbfc30f80e909b2) (w 0x23f40dc40cf831a 0x11443748341067a 0x33c3df852b1546 0x98a074c75518ae)) (q (w 0x7bc3cd80e902ae 0x1f0407f818705fe 0x14cc39941878302 0x34cc39e41ef82ae) (w 0x315c3b781f31606 0x33720f9c36f0f1a 0x18dc5c180250a0e 0x9c43cd887f0f6e))) (q (q (w 0x7ce0f981570e66 0x1e543cd81ef01d1 0x61c24987bb03e6 0x1f043aa80ff0b96) (w 0x43441740e98302 0xfc3cc410d80da 0x43408980d50b0a 0x9240dd822d0ad6)) (q (w 0x3143e4875d05fa 0x97c01c403f90ca 0x1b411683a90456 0xc84381867102aa) (w 0x12c424284fb0406 0x14c426c888d119e 0x21fc0b687c90eba 0xaf46b9410d8f6e))))) (q (q (q (q (w 0x21fc08687d506a2 0x314432803f0f3e 0x18943ae8224807f 0xd3455d410d85fe) (w 0x61e3ae80ce8303 0x1b3c00182a91749 0x1a740dc8247156a 0xe6c37488110d72)) (q (w 0x2bf4643859902da 0x2844651852b1ae6 0x1e7c0c387d506a2 0x1d7401f82ff021a) (w 0x1ef43eb80c50f92 0x46a001c0ff01d2 0x1bcc253403f85fa 0x29bc06584b1031e))) (q (q (w 0x123c5a7851b166a 0xa24126833a81d3 0x3a401f87a70e5e 0x1b411d848f09ce) (w 0x1adc3d040e9966e 0x123c01f80e90f4e 0x452074cb3700da 0x3a407fc7b701aa)) (q (w 0x3a659b848f00da 0x43627789c90dad 0xab46b0418785fa 0x22ac09085ef0b56) (w 0x255c06b84f90e06 0xa8c43f87b71552 0xc2c35b81871b0a 0x31443280e90fa2)))) (q (q (q (w 0x164c2f040e98006 0xbfc026404b8096 0x30a4039811c8243 0x2cdc17f848f01e2) (w 0xc27380e900e7 0xcec2ca8272823b 0x63e1448ac316a2 0x32c2d9841900e1)) (q (w 0x1c604284e70896 0x1f2a0ddc64f0d41 0x1f4418589f70242 0x3a607480c5023a) (w 0xfa039c4e700e5 0x3fc3cd403f891e 0x2cdc247806d007e 0xb41be88fe807f))) (q (q (w 0x28c24782ff08fa 0xb600180e9007e 0x239c5e48c6b1ac1 0x364c44b818f1706) (w 0x21fc212802512ae 0x1e6c15186370f6e 0x1eec1b78501030e 0xb5a07fc7c50f82)) (q (w 0xbe400d833d0642 0x165462e411d8c4e 0x61e2088ac309e6 0x364c3228bc91a21) (w 0x2e0c20385510b9a 0xdbc6a585ab030e 0x81c0d1897a831f 0x1ccc5c180750ba2)))))))) (q (q (q (q (q (q (w 0x63c19d826b0512 0x140408e879b05fe 0xc07f87c10f8a 0xb6074802d0f76) (w 0x8ec49e8aab001d 0xc2738661091e 0x2a945c540e9805a 0x13bc03e866117f2)) (q (w 0x1edc242832101ff 0xbf455f411d818a 0xe1a0f7c661031f 0x7bc6c241f38626) (w 0xc01680e9023a 0x1f4597800e823b 0x26c00741ef8cc2 0x3c20b8b608403))) (q (q (w 0x198426c818d0bda 0x16ec1bc80ac840f 0x2fe411d800f082e 0x2b631284e70cc2) (w 0x2ad43af802113bd 0x1acc408892101ea 0x162c5ec816d01e2 0x35cc563885f190e)) (q (w 0x4843e583510a56 0x3143ac866105fe 0xc08e80e90616 0x63c3cd411d805a) (w 0x3474663418f8cc2 0x1edc01287bb01fe 0x3fe3dd863710fe 0x83e17f820f0d59)))) (q (q (q (w 0x63c277872901fe 0x1f0407487550cc2 0xe001802d023a 0xb611188331385) (w 0x3a601e893f0f41 0xe1a07fc2891655 0x3a08ecc951576 0x192a0c7caa50e02)) (q (w 0x26c5c542118b2e 0x89605f80bd010e 0x21fc01282a30661 0x55c56b423b8f6e) (w 0x18940728bc48493 0xd6a072c0a309ce 0x272131c8cf0696 0x270c04ec13304fe))) (q (q (w 0x1e7c3d088b30286 0x185423841338f4e 0x1f5456587da8287 0xe52138c4db047e) (w 0xb42068351013a 0x136c1388132805b 0x4ce074879e813b 0x8fe001809d047e)) (q (w 0x13ec333825b02ed 0x11b4311852f1af6 0x35ec1bd814282ef 0x96e56587d48287) (w 0x4cc11f87db02ee 0x24fa04ec003013a 0x1f2a099c00309b6 0x4cc06287d1005a))))) (q (q (q (q (w 0xb604e82091b0a 0x70c17e81cd0125 0x27626d852f02be 0x4ce0e182fd103d) (w 0x4cc016415f8006 0x11c60a402d8006 0x5de1878a2e8267 0xc0cdc0a30335)) (q (w 0x1c0c099423f805a 0x236c047822d0267 0x35c25888a10a96 0x5b44328b3904c6) (w 0x14c426d887f0f6e 0x8fc6c282a30006 0x9ce56587ca84e3 0x31411f87d104e2))) (q (q (w 0x123c17e8bf4847f 0xc0e1827189ce 0x24a016c02d047e 0x136c1e2895f05fa) (w 0x9fe0e186230a5e 0xb43e882730006 0x1e7a016c0c5047e 0xf241cf423f927e)) (q (w 0x2a940b384fb0406 0x98c44384b10642 0x28c11f887f02da 0x68c23f805709ca) (w 0xc0168c470386 0x70c4018342847f 0x22cc1e188ce8503 0xd440bb428f8f3e)))) (q (q (q (w 0x21fc3db81530faa 0xa0414741778546 0x13942da823f02ee 0x8fe2368003005a) (w 0x2f32140c4e5127d 0x16d427281c305fa 0xc140828f055b 0xa3c0628176851f)) (q (w 0xb400183ad0502 0x10740074177847e 0x2c4c30781631af6 0x8fe4a7866109ce) (w 0x10f40db829503a5 0x70c2b4860f0caa 0x198427285b50c46 0x98c258872683a7))) (q (q (w 0x98e3308057170a 0x1f2c1a8830f0d31 0x21fc3db816d04c6 0xa8c051823f018a) (w 0x8fc06281d30f3a 0xc01684e502ee 0x2d4c166402d8146 0x15242a688350796)) (q (w 0x14bc26d818d0c3e 0x162c1a587f882ef 0x63430f85490a9a 0xac416941d38a5e) (w 0x187c08588350456 0x28c29781cb031a 0x136c0e9423f89ca 0x3c429682da83a7)))))) (q (q (q (q (q (w 0x92625d824905fe 0x22b41a8829d064d 0x11b412487e31422 0xc2a981d30976) (w 0x235a124c4bb005a 0x2b0c2d28737043a 0x14542c583cb0962 0x187c2a4883503a6)) (q (w 0x28c29784db031a 0x9243ed802d0006 0x92612487db04b6 0x2c2a12dc62314ed) (w 0x98e311810b0c1e 0xb405184fb041e 0xb42124c0030492 0x2e645ca81bf0f26))) (q (q (w 0xbb2140c4e50b6a 0xb425d81d3018a 0x92410480030492 0x7140358b808493) (w 0xb4039406b8702 0xc8400840738492 0x184c30c81a305c6 0xc416a80390542)) (q (w 0x169411c824306ca 0x15242a688350796 0x14bc26d818d0c3e 0x20d461340118006) (w 0xf2c2d281d30962 0x63430f85490a9a 0xb4001852f09b6 0x31403987d104e6)))) (q (q (q (w 0x81c0f6823e8073 0x1ce4a78623188e 0x91418883090289 0x178c1d48297172e) (w 0x107448988a502c6 0x198403988a7001e 0xe42da84e5129e 0x92401680030146)) (q (w 0x111c1c1868a805b 0x5fc01cc02501ba 0xe944d2822d00e7 0x188c2a980a314f2) (w 0x1e6c43f87b70006 0x5160168667041a 0x7dc1918a8d090d 0x26bc56a80ff0a1e))) (q (q (w 0x3fe0ab82890826 0x1edc11d817b00e5 0x57c3cd817b90fe 0xc2a981450f76) (w 0xab40a2c02d0f7a 0x1d45ad41c58006 0x5541d48569120e 0x50c47c826f02ce)) (q (w 0x28c223832114f2 0x13942da87b710fe 0xb40e2879b0c46 0x5ea0a1c003028a) (w 0x1eec3de80030aa6 0xb40e2879b0286 0xf1402880928287 0x188c29784db159e))))) (q (q (q (w 0x3540a641458386 0x163448883870e66 0xbf413881450f7e 0x70c01687c50286) (w 0xb401f41458006 0x69c669403f8286 0x250423d8cc10be2 0x23a0a6c58d12d6)) (q (w 0xb7c2a5822d11b6 0x1efc06a816d1142 0x1edc01289570962 0xafc3dd84250f8a) (w 0x5343df84db0546 0x1eec3e28553084a 0x5143cd8003007e 0x534381403f805a))) (w 0xa2c2a3057e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,140203169316904),(3,132506184319063),(4,8117526754821217026100),(5,127008962437172),(6,9408924958911252963380),(7,14631420108),(8,5172608729369227436335219759022120),(9,77077544414117043821928500),(10,119860593524871),(11,1148539960636350516),(12,56628540153873),(13,12281348129),(15,74357719596865822002421765),(20,15033172055),(21,44531186570352089894799742739761135621),(22,140201960316968),(27,17047003220),(28,25389471592470292709154834),(29,19042611016975491673505796),(30,55531847458869),(31,1148549860602322984),(35,34088551882759),(37,18777556478152191444278729202528010284),(38,1031441974760751156),(42,1148549861408956599),(43,1148550411634647175),(51,79792683186276180993032196),(53,1040449721154461736),(54,9799016488),(56,347127895663305312073244525640894046961704),(57,252565157485810046372331954197),(58,9731907624),(59,648593671881523241),(60,125354191388688),(61,3020234784),(62,1148550411231813822),(64,7859159749997756579892),(71,990886485954756661),(72,138000320208948),(73,74357498024312843367677992),(75,9445881516150522314959),(78,9076838541687533264936),(81,163),(82,508935898172604452),(83,5435957257),(84,1248980583106869427208449084379664223985631253),(85,73752924452052736723288116),(86,1148550411231879344),(87,109408185655304),(88,125354057506916),(89,1787975784867209222),(90,959379433189441681),(91,55531914305581),(92,1013431976379170999),(98,712789),(100,1148540514217672758),(101,9798992004),(102,571997517233665424539738456211),(103,1085493415149731880),(104,7231862344207974834228),(105,631422266265793366462084489255),(109,454916894383046697),(112,1819484489316114470),(114,9408852906269715390516),(116,8560108958665432023093),(117,14295408774),(118,30830929201459865328386116),(120,1220660),(122,1130504672546816052),(123,123709353992325),(124,9445881440274957656105),(125,10000310324),(126,855785096552177704),(127,508962839495893009),(128,13429734139950069620777),(130,100612897669161),(131,18740379580084583420567558),(133,9076883578784056729640),(134,9408920467961378439351),(135,9076798001586788524070),(142,33853612640327070627758100),(144,1031441968183803944),(148,115461271486611),(149,32946918338680239438643249),(150,120960977658043),(151,9076834030941080535188),(152,508963388110790697),(153,2028377149789600416706547872317444),(154,495452588020785193),(155,1153061708783010014),(156,2287643987311497232388),(157,117110270623796),(158,137454054760658),(161,1148541064509300776),(162,18777414461662118621845179768062148612),(167,121502813298729),(169,3579055706600542478376),(173,215419098289421144135301373970),(174,77380144857963515462033613),(175,140201961119784),(176,104463940591751),(177,5192928283823850728894325843427490),(178,1040411787265081384),(179,140202162618558),(180,50583239294995),(181,131955757547605),(187,72544072604080679544061992),(189,30831187460382694369042472),(190,8707894651364685938852),(191,30829637780736124196659219),(192,277331515718241338869695234092),(193,14496702597),(194,95118829191208),(195,4169342501514193068049),(196,8892371100950303449128),(197,846777893941313576),(198,125905154768936),(199,140201424306321),(200,95118829854772),(201,125905692565556),(202,1130529414310109317),(203,125905155432500),(204,40546241087151246336802813209815195689),(205,1040455223410606133),(206,1026915284114505769),(207,1108009218089877719),(208,1098998720098902164),(212,15053007084392475664460),(213,77380661375804778315612350),(215,633902377437118297076432035881),(216,8187912261),(217,1035937327514755217),(218,17531416839961858464342022),(219,1148541615004549206),(220,222105577119788),(221,279807093676073697797569118252),(222,9445881507354026614992),(223,127005338427432),(224,100616522227752),(225,127005875298344),(227,6510256160),(229,1085494519158644788),(230,8523364136588206456872),(231,1085491219885859020),(232,1035923583015108649),(234,101717039816745),(243,1040455223410622626),(244,9445746398265492545740),(245,9408965509455546081463),(247,9408947495606456778942),(248,15436669071),(249,3557138452),(250,100617327550504),(251,62128782958640),(252,128104984256552),(253,8449568142649289932933),(254,77380661402821419686600767),(255,8892312541508280656008),(256,119860458823823),(257,14899970195),(258,116010758864948),(260,15034138720),(261,131957033582633),(262,1153061708447277239),(263,1148513573363154984),(264,6778749005),(265,508960090381541455),(266,67073766473773),(267,117112150016204),(268,4169369527510876241969),(269,1297089471992569865),(271,71335183677961896652873934),(272,6778626056),(273,37936842579973),(274,65894353330338319733760136),(275,15101239492),(276,37936372719621),(277,102266259734690),(279,1148535566951170100),(280,1148519072331612332),(282,67626139557933),(285,30226724550575379781689384),(288,972877585003454517),(290,15906668685),(294,1148549861811609663),(298,631421963849830553444669620264),(299,31133049872302542757879812),(300,120410818969748),(301,77380661366798129219485894),(302,860287595594170409),(305,9408924972110560223272),(306,13893091482),(307,9076838540038198648975),(311,1148548762098712766),(314,30527517006295259758608388),(316,14899961998),(317,62127776047145),(318,56631426015279),(319,9408879935014238085160),(320,5172611205852883333548476088090664),(323,9076806952710480142353),(325,7583998029),(326,97318524297256),(328,1085469776657268881),(329,97318390079528),(332,132503030603816),(333,13221240917),(335,34156176055558711644823556),(343,12282388532),(345,12013690932),(348,896272954856759337),(349,73752592523264795879178388),(353,3136297815086893219884),(355,101716839407668),(356,103916265316404),(357,17047388247),(358,846777896022474804),(360,1022420481855356980),(361,9002839868169239298100),(362,9002857882567748780084),(366,441397847418920998),(373,17047404756),(376,1044962119492493487),(378,999899734268543138),(381,12416639028),(382,12416639016),(383,12415565864),(384,1099004210743418897),(385,46733875175477),(386,7248511027),(387,549473243359535130),(389,126458200227942),(394,1040435979809603719),(395,28412966872745219692077060),(396,26391030841351),(397,1098981124422664244),(398,12684992564),(404,105015642783906),(406,140200551743650),(407,628947897750361596845895303334),(418,896305396087570564),(419,950348591616016516),(420,631424986422665533903313756327),(423,53332153065480),(425,73753035317191151981904020),(427,9076897063741529686068),(428,454910296910757896),(435,125358017388676),(449,213859239911468),(450,1031444175261311109),(451,7248191508),(460,192420978090061),(464,745557),(465,932334193106534532),(466,9408920468511067455663),(467,1148555360443424958),(468,1085469776657268776),(469,5172633493306766826251792895574064),(470,123159664394325),(472,77077913376038260135559344),(478,13221568582),(479,56631425835015),(480,118209446576275),(482,77077581330138584218648710),(484,72846340952475784269037701),(487,74357940935341591244456059),(491,567042129450343658537599672372),(498,972894624278814761),(499,1108011409998159889),(500,7969943788434276630673),(502,53332421566486),(504,53332018831392),(506,117661972430864),(511,1031441968183820340),(512,77077913267913930558210100),(513,15101239480),(516,1260130953379701755274498276332429228990865445),(517,53331481591825),(530,47832447229999),(531,981903480318443653),(533,959379433189646484),(534,1071984270166769830),(535,1148518521837469748),(537,378322711207911430),(546,3959873568),(547,3099332257800228478997),(555,53332018872397),(556,8449626711987856973876),(558,9445818456959042101453),(559,8449622214436684669076),(560,131951194325124),(561,990910679573102740),(563,55531041890345),(565,9261364524272049627284),(567,968374537145335871),(568,140202162667718),(569,118761685901447),(570,508963389251969103),(573,454911394811650086),(574,15101255878),(575,1085494519158989007),(576,122060287959238),(578,3173222820734921252885),(579,33551454981412405790564396),(580,1148549861811609790),(581,123709488275508),(587,778331),(589,52232909922324),(592,114358941220999),(593,8892371100950639321293),(594,990910679573217332),(595,107763146563717),(596,1004423677880729740),(597,10000318548),(598,1040453574210543748),(599,74357719596926305678991495),(604,9408911450314413629510),(610,9371891850381238632595),(612,972894627433422949),(616,33853944789815585354924076),(621,128108608659496),(622,427891448395448396),(623,8855464055819211931748),(625,26296165957181264858595332),(626,132506789404712),(633,11953999126450703827014),(635,1153061708447334572),(649,7248552021),(651,73752887734225868176916612),(654,454911396757807145),(667,71335072956957909446852756),(671,378347999841009668),(673,1040450275608510599),(675,1153061708447277228),(679,631424986090592553798444965929),(682,118761550913637),(684,77077212084469148891095092),(685,7969952768692341628981),(686,62129789771817),(687,1040457422299242536),(689,1035949974583173310),(690,1031442526463107124),(691,9076770979996406718599),(694,3542202755250165260366),(695,1026939476591665204),(700,779213448935800879),(704,67625804152854),(707,391858250309730311),(708,34088551882793),(722,131957301805228),(729,131956496638158),(737,9076838540037728886919),(752,34156250045217882449068076),(783,16443547700),(784,16443416628),(795,56630687752199),(800,1819484489249030176),(806,53332421566544),(807,7248502869),(813,1153061708313116862),(814,34155548884276252961325060),(820,213856219611140),(821,1148555905367113890),(822,216055242866692),(823,218254266122244),(824,17114579131),(826,222652312633348),(827,3318039),(830,9002984002601855557765),(832,3318025),(833,9408920472359358152894),(834,3318029),(838,3252501),(840,3318037),(841,3350805),(842,30226466282644251840389124),(845,120410818642060),(852,3542180229004751282192),(853,62125964107817),(854,1148513574035144756),(858,1099002018633785491),(863,508963386433019940),(865,123151745204276),(866,216057927548972),(868,217707194990636),(869,216060075294796),(870,222105241501740),(871,224854020571180),(874,7969952787933795229733),(875,9408965509455546138807),(877,6510313489),(880,3318085),(884,222657145061452),(886,217709342736460),(887,224307217989731),(888,14430150840),(894,73753330465089728425566225),(895,3318111),(896,140201625632913),(897,30225470027841188217004036),(901,139647775719556),(909,963850593599782998),(912,819735405523927094),(916,1153061708514443439),(918,1130522268021588116),(920,1130524467044843668),(932,7248191524),(933,140203907621077),(936,14295408692),(939,1153045214430691535),(941,14497021973),(945,62128917299285),(946,1787976884513071108),(948,27203708975708466793791532),(949,9408965504507341103294),(962,8855450587357030891665),(963,55529901039657),(964,1130533264211607716),(966,3557138464),(967,8302016734450324480084),(969,103915527094324),(970,17114259508),(971,118211795779636),(972,1955562061586669551620),(981,1955562061588078952454),(984,9002839868169843277876),(986,1148541615004549255),(987,3691421716),(988,9003096602489420095684),(1004,127006345191476),(1017,56631157776466),(1020,59379802611780),(1021,108313439240333),(1022,936845489248239751),(1024,56631157776406),(1028,1022418281489924148),(1031,14429610036),(1032,828757999954968628),(1033,66498890031600237200572468),(1035,77077913186856835860447377),(1036,114358941237381),(1038,77380661380308377741394082),(1039,140200082071718),(1043,135255031472338),(1044,1013430876733325364),(1045,1148549853891444788),(1046,8412706206641659805748),(1048,12349145140),(1051,140202229817542),(1052,3320765255823988736044),(1053,50583239294981),(1054,15101239432),(1057,120960709206068),(1059,4169455102501000265774),(1060,81922609545268),(1061,959367887646392372),(1063,53331011903505),(1064,9999908916),(1065,101708449873960),(1069,14295687315),(1072,8707894651364685422644),(1073,62129655373872),(1074,5704687621),(1076,7231902889799566033029),(1077,628941247698933843128195621000),(1080,3136320334185749331972),(1081,255032272667680624427061526532),(1082,73753330478608783041462468),(1084,1941626),(1085,9408924942419719495732),(1086,135252212572212),(1087,3691421732),(1088,178676679950412),(1089,990909030104334388),(1090,9076883578784258318534),(1091,34088551882790),(1094,8560320621249774919701),(1095,8117454696126727979061),(1098,454892702644117542),(1099,6241755206),(1101,22542538678277),(1102,463926291520200745),(1103,1080989267109191734),(1105,633898146676441616215547707565),(1107,9408924972660719100111),(1109,8188207149),(1110,55531511914578),(1111,123709756710964),(1112,4888650045273899197649841059971124),(1114,950360687451996212),(1116,1148555360443424943),(1118,14027382852),(1120,6174449684),(1121,75566940623001156505264275),(1122,62128917102660),(1124,609138438938087785239549386760),(1126,753747),(1127,6174711876),(1128,131956228137166),(1131,77077138351540447627845684),(1132,8228040575630760312968),(1135,30240126844950),(1138,8560320698775009263749),(1139,56630687965263),(1142,135252682399796),(1144,55531511652393),(1145,1085481871016599694),(1146,1031445275444158597),(1147,7969961794035753451574),(1148,1148553160883421371),(1149,72543814246061062355009672),(1156,6509895697),(1158,59928753053704),(1159,8302025743849005637831),(1160,7584129041),(1164,62127104729096),(1166,1085481871150817416),(1167,990895283725566097),(1168,1112490274037334068),(1170,1108004270018969747),(1171,55531041751060),(1173,9003042556540749717573),(1175,1639377342089166892),(1176,73752887684684618646315140),(1177,73752924623212613851259028),(1184,8188207205),(1187,62126970511368),(1188,1013427021730357265),(1190,56631627538470),(1191,1148550411634614491),(1192,463922444504588329),(1195,279802256127927155684253409284),(1196,631425288912419899384035377314),(1197,117107921674292),(1198,56630687973398),(1207,1013431976446304464),(1208,1148541614534877382),(1211,62129655119889),(1213,60480052453414),(1214,999899734134243473),(1218,1148541614534877394),(1220,131951059410985),(1222,8892344050210917417096),(1223,990895283188695173),(1228,69521647351997886754103337),(1230,633902378211998707192077582498),(1232,1004359347591372841),(1234,77380661402821424854696098),(1238,139653278244933),(1242,55528894382121),(1243,604181237950323938583386914886),(1244,62129185398825),(1245,860283745827127432),(1246,26391030702085),(1248,59380406648868),(1249,62128917086216),(1250,46733808017428),(1251,31131795439656287464644612),(1253,495452590436704297),(1254,495452590638030889),(1256,7583637536),(1257,5704917069),(1260,47832917008403),(1261,53332421550148),(1264,122058542555271),(1265,463924642386993193),(1266,508962289739964424),(1267,77078245480472634096861318),(1268,391843407506776071),(1269,9408924972111030304974),(1271,792728651904958600),(1272,3320765255824324354092),(1273,30225433125349140077887494),(1276,62129789739056),(1277,131399223615536),(1281,753723),(1286,463909248687333417),(1288,6778691661),(1292,56631425687559),(1294,56631426277455),(1299,968378385771675814),(1301,59379735519302),(1302,8188108845),(1303,7248584772),(1304,122609976393782),(1308,9408965504507341160638),(1312,6174416941),(1319,55529028624425),(1320,33853944789827131569438764),(1321,9445818460806795624557),(1327,283758665985802284),(1330,6107603012),(1332,463926292258414633),(1333,73752887684684622807072900),(1337,3431477246563149266988),(1340,122609976639572),(1342,62129185620016),(1344,56629546967087),(1345,6510329873),(1347,414377900196921350),(1349,11953940565910712549380),(1351,463901001410486308),(1354,990904630581035153),(1355,1085481871150817420),(1358,6778798157),(1362,17114554558),(1363,963850594338021462),(1364,56628540227631),(1369,3020161041),(1371,77078097798420452780769318),(1373,33853944789819433645621292),(1377,7584186385),(1379,6778749013),(1381,7584129109),(1384,1153045214162231504),(1390,56630687957060),(1391,6174449700),(1396,62128917299292),(1397,12348203017),(1401,12349218949),(1405,91815059841043),(1410,6174384160),(1411,463901001746030614),(1413,1148555359436914863),(1414,6778789973),(1415,122059683774639),(1416,9076870067983295602854),(1417,9445881521099398504670),(1418,17114521813),(1420,1013431976714764369),(1426,1153061708313141438),(1427,56628540219439),(1428,1108004270019068111),(1430,9002984002601856114836),(1435,140202833797267),(1440,1013428677844263047),(1443,1013430876934635727),(1445,14496727049),(1448,7584202769),(1449,131957301805245),(1450,1108007568822436055),(1451,62129789599785),(1453,1085480221950484616),(1455,128108541542441),(1459,135254628827351),(1461,140200014921894),(1465,1148555359906676919),(1470,60480052543575),(1471,279253417023840293),(1473,3800421136335905292304),(1474,1148550411634647238),(1475,508960090381574231),(1477,981902380739707084),(1479,60480052568151),(1480,140202431144134),(1481,131407143362742),(1486,53330877685777),(1488,6510256196),(1490,10256777048639016419346),(1497,30239724142609),(1498,6174384165),(1500,50581092057133),(1502,1144038015041675409),(1503,1148522370866495654),(1506,140202833797318),(1507,9408668240540567207968),(1508,432397797070323788),(1511,1130538761300140230),(1512,77078097870495646521802942),(1513,62129185644621),(1517,47832447107091),(1518,67075914219597),(1519,1648378493358686247),(1521,9408884439714383716527),(1522,8707854109071898083473),(1524,14315123789751604518916),(1525,131951059804241),(1526,29140413947945),(1528,981897982155816976),(1532,1153054010859307213),(1536,1022438075987951764),(1538,4990069521537040652818874308878512),(1539,30829305680793252013326340),(1542,382836208453361669),(1546,30225101070441715888963590),(1548,138001461469350),(1549,4095636594410358423596),(1550,53332153065540),(1551,463926292795285545),(1553,999917878961954963),(1554,243207025671061508),(1555,130306893258900),(1556,999917878961668231),(1558,14899962046),(1559,55528894382125),(1560,234199826416320516),(1562,1783478785128718412),(1563,118757189099653),(1566,6174646341),(1568,53332018872340),(1571,1148550411634647206),(1572,454892702644117512),(1573,9076870068535266394247),(1574,9003096605238333579460),(1576,463904850171043881),(1577,463901001410486280),(1578,1108020213407473862),(1581,3959857188),(1583,47833319546887),(1584,9445881521099197178046),(1586,549493033964576787),(1589,51682885427219),(1591,77380661294669605875671081),(1592,122058542735495),(1597,122059683774609),(1598,123708951216273),(1599,67627347927127),(1600,932349588282679432),(1601,62127776047141),(1608,125358352932996),(1610,3959857172),(1611,34088820334630),(1612,387322213545590788),(1617,6778740821),(1620,2140043011473245519876),(1621,55528357437448),(1622,1031444175731146949),(1623,1022438075987558469),(1626,17531453724441157293981700),(1627,62129655382057),(1628,7583809577),(1629,12818718761),(1632,884795),(1633,8412652158497456267406),(1635,378313914779222020),(1638,378332608825802758),(1645,119989097577945141587787799),(1646,3468379745205874638852),(1648,118757189099655),(1649,4161085457),(1651,463918594536169513),(1653,74357461319989074437668999),(1658,17046872148),(1659,56631157776435),(1664,74357719596934552620417159),(1668,255032272667680626077469941766),(1669,114905878028356),(1673,30240126902313),(1674,499934197147156524),(1677,101165003055239),(1679,508962289739964421),(1689,33853723433401847286186060),(1690,11953940565911384195142),(1691,247617327813474943094565208134),(1697,17114554581),(1698,9076653868811560231047),(1702,74357719601440902302318798),(1709,1008927826794610843),(1710,537330057055063101275280343176),(1711,8188076117),(1712,3431445690026991599620),(1714,13429734148748914237484),(1719,9076694405056833142919),(1721,59380540940373),(1728,1837521980522872908),(1730,117661972742198),(1733,1044961020785106964),(1737,51133398310982)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x207412d83a91145 0x16d431184ef11f2 0x536330894f09ca 0x28c0018143007e) (w 0x50e0168255007f 0x124c17f8851022d 0x2641468268834f 0x7162e081bf066a)) (q (w 0xb40a1803f034d 0x1ab43c980708287 0x1ccc03581c5101e 0x443df87c51222) (w 0x139c051815f0f36 0xb4001803f0286 0x99c0fc82688023 0x2c2c137856901ea))) (q (q (w 0x3c42e081bf066a 0x1c617f8623041e 0x1c20afc3cb16a5 0xfc00180a309de) (w 0x8aa008c0110286 0x61408584430252 0x62c16682d102ca 0x98a038c0f105fe)) (q (w 0xe04038879314f2 0x4417f80f10502 0x28c0018623007e 0x3c408b402d805a) (w 0xb424982ff00e3 0xc008814d007e 0x7ac3d340118146 0x82c10680e8805b)))) (q (q (q (w 0x9f452f403f8cce 0x5ac0628cb90f9a 0x191c0b785ef0c6a 0x4401f84bb15be) (w 0x1e7c10683ac807f 0x196201fc667007e 0x31bc1908369179e 0x32e2074c62518a2)) (q (w 0x199c31284fb03fa 0x280c02541438022 0x2fb41d085131552 0x3140a187cd0976) (w 0x12e008803f0546 0x144c1918181119d 0x2aa462884bb17da 0xa8c02587e9149e))) (q (q (w 0x314a025c011007e 0x1f6c14287b715d6 0xb640ea804b0fae 0x153a01fc011007e) (w 0x120c240861106d2 0x35c0b4404b8c4a 0x2efc13081d082cb 0x32e20b4cd6f0cbe)) (q (w 0xb20c0c011049a 0x139c3d380b90c22 0x604273848f0096 0x5a2016c03f0022) (w 0x2e430886191976 0x6062738625178a 0x123c0ea875b0f6d 0xb43f481810f46))))) (q (q (q (q (w 0x742016c03f0022 0x30640aa8c7104be 0x4419081818dae 0x3143e88cb909de) (w 0x3614008802d007e 0x21cc3db403f805a 0x1afc020802102de 0xa8c0d68b0718a6)) (q (w 0xc2c3e88285007e 0xb600880c5005a 0x199c65c8a3103f9 0x4401686230f3e) (w 0x2ce0598798807f 0xea01fc055007d 0x2fb465c80d701b2 0xa140c2c2a30f6e))) (q (q (w 0x357a01fc011007e 0x199c0fe418b8c6a 0x62c5dc8cb5110e 0x1543d382a3181a) (w 0x188c00884fb02ca 0xfc3ed84bb005a 0x69e1a48a26807f 0x69a0e2c1d503cd)) (q (w 0x2e430886190666 0xb405181c509ce 0xeaa01fc011007e 0x191c1908631081a) (w 0x12ec31182851972 0xb400880c50f92 0x15845b941d3807e 0xd2c17b8d8b0f12)))) (q (q (q (w 0xb144e282a102da 0x7ae19986230582 0xfe41fa8aa70449 0x32a0f6cb5716a2) (w 0x2dcc3098195062a 0x51c11b81ed0b52 0x2342d181eb01aa 0x48c61685b31716)) (q (w 0x188c13382f502a2 0x5544dc87cb0a5e 0x13bc051802d0666 0xfc00880c503a6) (w 0xfd42ff86fc83d7 0x188c0f58c7d074e 0x74c01689b90f96 0x4401f80c50666))) (q (q (w 0xb40c28d84805b 0x5ac008803f050a 0x6c5e3402d807e 0xb8a01fc2af05f6) (w 0x1046184185996a 0x126c44d81e305d2 0x306c2c984dd034a 0x2d5c65b850b07c2)) (q (w 0x193a0e9c2850976 0x2ada0f5ca651256 0x151c14f822d0376 0x32e41908323064a) (w 0x6b435f8c530042 0x199c142803f0f3e 0x263c16a403f8c4a 0xfc3eb41bb81f6)))))) (q (q (q (q (q (w 0xfe0a18011005a 0x15720f6c9d10021 0x187c09b87d50b52 0x184c65d8a38826f) (w 0x15e450186c483f3 0x56416a84b10d4a 0x8b4078879311ae 0x13dc14381f90e6e)) (q (w 0x199c0f68137074a 0xfc312802d0146 0x440a180550f3e 0x4de62a82d4807f) (w 0x246201fc4fb007d 0x454397814380b6 0x209c1b480f107d2 0x2cdc31280a308fa))) (q (q (w 0xb401f848f01ca 0x1cec1b4814283f3 0x4bc24083e9022a 0x440fc86250096) (w 0x123c01680f10146 0x50e01f8b3709ce 0xbc16a8b0b0f25 0x45430886030c32)) (q (w 0x3c46148461130a 0x7e659b84e7091e 0xfc01680a30286 0x187c18e80aa807f) (w 0x25c430881688157 0x50e2738625130a 0x5a601f802d1055 0xc846208373020d)))) (q (q (q (w 0x13ec244810f18de 0x1fa40d687db0c4a 0x11646ad41078cce 0x1cfc297855911ae) (w 0x36c14d86db0fc6 0xe94338822b0976 0x41c3ed80a309f6 0x3c4008803f02d2)) (q (w 0x123c0724107805a 0x12a072c02d020e 0x43e3f484e7091e 0x1e9c08780a303f1) (w 0xb401f810701ca 0x1e543ce403f8022 0x39601f802d018a 0x280c192829f0c95))) (q (q (w 0x314c01084bb1972 0x1f2401686bf050a 0x4407280c5007e 0x41e062803f0f9a) (w 0x9ec26981fd03a5 0x280c062840d0ec6 0x154c01686670976 0x3943e481070c46)) (q (w 0x39600880c5007e 0xa1419f832111d9 0x3143ce801b0c4e 0x41e01f802d0022) (w 0xec087c9bd1075 0x274c05386a882d3 0xa7c1d08cb710c6 0x32e40108323064a))))) (q (q (q (q (w 0x29e14286bf18a6 0x1b1436583fd04f5 0x1f2c1f381590d4a 0xe845658323064a) (w 0x188c14580c51972 0xb40f680a70f9a 0x31407281070a02 0xfc0b58011007e)) (q (w 0xb402a879a805b 0xc840d38142807f 0x2e430886191972 0xfc27387c5091e) (w 0xfe01680110f36 0x37431886ef18c9 0x26f434886590d9e 0x6e41908323064a))) (q (q (w 0x1aac65c87b701d2 0xa1431289b90546 0x29e30980aa80ab 0x29f42d487bf0caa) (w 0x3c427b840d13f2 0x29e402a86250f8a 0xb43e2803f050a 0xb43de86670022)) (q (w 0x12c0e287c080ab 0x139c16c80a3091e 0xfc008802d00aa 0x12c0fc87c08173) (w 0x15424784e70146 0x44016803f0172 0x68c18c8cdc807f 0x134c60c8173192a)))) (q (q (q (w 0x196c32b80a514be 0x189c4fc85a904a6 0x199c65c86ab050a 0x1eec00887bd0f8a) (w 0xb43cd8333007e 0x135c58384088097 0x14fc21984250646 0x21fc65c802519ba)) (q (w 0xa8c5f689e90f6e 0xfc3dd87bd0096 0x12e008802d0f8a 0xee461a40558f2a) (w 0x10344a88add196e 0x314c5ed80210cde 0xa140d686370d7e 0x14bc5a588c8814b))) (q (q (w 0x1f042d487bf0c46 0x3e44fc849314fa 0x3c433387bb081a 0x1f1414280550f36) (w 0xb43de80110096 0x49c2ac404b807e 0xe141e9405589ea 0x25428c85a308c2)) (q (w 0x1e1463e818f0f1e 0xf9c17a8733010a 0xfc3e280a304ce 0x5545528627005a) (w 0x60429781510246 0x2e6008804b09de 0x1ccc0ca80950195 0xf9c4d286590356))))))) (q (q (q (q (q (q (w 0x60429782670172 0x13bc0a881550246 0x26e43df86270146 0xfc0258cb90642) (w 0x1e6c008802d0f8a 0x7dc5e440b9805a 0x1bfc6358399092e 0x109419181b902b6)) (q (w 0xa8c5f68cb910fe 0x1eec02585010172 0x4401687c5007e 0x4401687c5050a) (w 0xf7c24340b98f2a 0x2d440c380190b2a 0x2e43cd83231586 0x39601680110f8a))) (q (q (w 0x218c325856d08ed 0x16542f88633196e 0xcea074c2851156 0x443e2828501ca) (w 0xb8466d40e5805a 0x41e4f080ca81f3 0x14043e2815913a1 0x12c00883830d46)) (q (w 0xb405c879b01ca 0x3e41d986ec81cb 0x18cc65b88630c96 0x394455859501d2) (w 0x2e43cd82850a02 0x1f1401f87bb0096 0xa1419d8011005a 0xb6008802d0f8a)))) (q (q (q (w 0x12e00089bd0f55 0x2dac2de805303a1 0x189430886190cbe 0x14c0f8847080a7) (w 0x93c18c866880a7 0x5bc6b28a5f0e1a 0x2b7c01e83030a26 0x36406b88cd089e)) (q (w 0x172c05cc4bb1182 0x32a06cc011005a 0x15cc5f1866b032a 0x14a072ca3900ae) (w 0x68c44a405389f6 0x28e40728c190faa 0x5440b3812300a6 0xc8401680a302aa))) (q (q (w 0x3643cf84fb0022 0xf5a06cc0d9075a 0x3c07d8083070a 0x2e4430c8443068e) (w 0x7c404a8471106e 0x1b6c3978c7b02aa 0x297c2cc864a8107 0x20c3d0852b04fa)) (q (w 0x28c419080a30f46 0x1e842c588b08107 0x28e431880db0c86 0xc8401680830b6a) (w 0x28c425d80111406 0x78c1c689da8107 0x297c1ec824f09ba 0x144458283f10a1a))))) (q (q (q (q (w 0x4450180830036 0x8bc06c846d0976 0x6e06c86c301b2 0x144c5d08bed09a1) (w 0x2fa2041c2a3007a 0x845da80d98706 0x39662981ad03be 0x12ec5d08d650c95)) (q (w 0x63a074c3830e1a 0x1dac39d887b16b6 0x18c411981e500b6 0x3a432389090c96) (w 0x12ec19080a301ca 0x6c19183250106 0x36c008802d0b96 0x6c19183250106))) (q (q (w 0x396008802d0b96 0xc9404180db01d1 0x68c40b40e98646 0x8cc43d81df0d5a) (w 0x8b4484864b0e6a 0xc8405180c501d2 0xc9404184bb01ca 0xb42e5801b0646)) (q (w 0x30c17340e58022 0x272c3eb40e98556 0x17bc32f8a390b52 0x12fc55d40f98c62) (w 0x24ba07dc6470c8a 0xe0c386802d0b96 0xd4410d83588287 0xc9419183410586)))) (q (q (q (w 0x50c50883830d46 0x39431284fb01f2 0x1f2400d80110642 0x77a0a1c0c501ca) (w 0x19143ea823301a6 0x189427d80f9145a 0x4401680c50f92 0xc8400d80e50286)) (q (w 0x18e45fc800e8037 0x198431284e70cb2 0xb400d807d80fa 0x2fe40f740d38642) (w 0x198419084ef01cb 0x50e313801b005a 0x34e06280d30f3a 0x36203ec07d0059))) (q (q (w 0x17dc01088730f6e 0x155c4e681df008a 0xc2c62981ad18de 0x13bc59285a90b6a) (w 0xb4330832100fa 0x11600d80d30022 0x198431284e71339 0x77c0b786ac81a7)) (q (w 0x1ca440e830b035a 0x34c0a18d8509de 0x6c3308045045a 0xb400880a30642) (w 0x11603780ca8037 0x32a00dc01b0675 0x1bc5ad40d380d2 0x16a41b48bd08287)))))) (q (q (q (q (q (w 0x5663128135141a 0x221c0c581651969 0x15c12e415b8976 0x5b409b416b988e) (w 0xb8c0ef83690542 0x2aea09bc1ad141a 0x2e820c0c30517ba 0x61e0c5851309a2)) (q (w 0x14e27d805302a9 0x29440ee836d0721 0x280c1818c5b0776 0x6561d082771982) (w 0x3ec05985ef077d 0x9dc13681950d92 0x12fc08e40b390ca 0x61c05987d6832b))) (q (q (w 0x9dc13685310b96 0x69e008801b005a 0x69c0c387950f3d 0x172c008826d04ee) (w 0x69e298801b005a 0x9b40c3803d01b5 0x113416241ab84ee 0x1f544cc817511e2)) (q (w 0xccc31288ec838b 0x440d5879f038a 0x69c00d802d0b96 0x69c0d587c8834f) (w 0xb42e58011018a 0x92c04141a78036 0x2904606818b02b6 0x36c0c3415b8976)))) (q (q (q (w 0x36e25d8a4104da 0xb42e5801b02b6 0xaa40c0415b8022 0x3e20c0c5f30bf2) (w 0xc8419180fb09f6 0x60207cc2770c4a 0xb8c1ef82a914e6 0x6b407c8135141a)) (q (w 0x1ba207dc277164e 0x3ec5088a691946 0x1f5c3e481ad01c2 0xb42e580c502b6) (w 0x3ee00881a70036 0x12ec520826d030d 0x172c0d58010826b 0x32a20adc01b005a))) (q (q (w 0xe440ee805d18b6 0x230206bc0d7111a 0xda443280d7032a 0x14c42b98b850016) (w 0x2e2e5827704da 0x10bc0788793123d 0x188c05184b110fa 0x1f5423382830e6e)) (q (w 0xb4008801b0016 0x1f54563815b01f6 0x3ec016801b0016 0x2dfa005c01102b6) (w 0x9b443f8a4f01f2 0x1f2401685cb0036 0x2c3cf8011018a 0x13c451c40d782b6))))) (q (q (q (q (w 0x22c42ce800f0c72 0x3e62da847f02d6 0x77407083590dd1 0xb9a0c3c35103ae) (w 0x76c02e80e91932 0x17dc00f80a906b2 0xd440c3853b124e 0x284406285530b96)) (q (w 0x6c2da8623096e 0x35c07c87d50f3e 0x3ec06287c90016 0x2b1c0ad8011005a) (w 0x2c06b80f90faa 0x44062815b0f92 0x294a005c02d01f6 0x7e2988d7316be))) (q (q (w 0xb400d826b0159 0xbec02640a98016 0x172c00f87cb0166 0x108c33080c504d6) (w 0x6c008828307ea 0x2c054830b005a 0x6046848a86815b 0x31bc258837306da)) (q (w 0x7c27781ad0a46 0x9b4330826b0b96 0xa0c1fa842304ee 0xc2c008802d0036) (w 0x2a400580ad1b0a 0x20e402d8358803f 0x33044c68a1106a2 0x162c12287cb0c9e)))) (q (q (q (w 0x16d41d885e90ae6 0x9b4330826b003e 0xfd421180c504ee 0x6c00882830152) (w 0xb2005c02d0016 0x1e6c199801100a6 0x50c083401b8016 0x48c00c87330522)) (q (w 0xc84338815102ce 0x44005802d0146 0x1e4c0708136803f 0xaac08483350cee) (w 0xba417180f10092 0x7c0ac8887141a 0x6b4312846d0146 0x6c0058a790022))) (q (q (w 0x2fa00dc00b0f82 0xa4404a8123008a 0x25f40a8808d0842 0x7e0c7867102aa) (w 0xb405189090e66 0xccc00580110f7a 0x126005879b008b 0xad406582910285)) (q (w 0x12840e88b6b056e 0x3c2108087152e 0x242427a84fd0e66 0x1e6c024802d0146) (w 0x12600580110f7a 0x21fc68980390f6d 0xa0c02f8c5280a7 0x54409181070e66)))))))) (q (q (q (q (q (q (q (w 0x384320401d803a 0x741908ce680bf 0x2f6c03d805f0cea 0x2c0088637035a) (w 0x3403781fe803b 0x52403489ee801b 0x3408380cb065a 0x5c078855900aa)) (q (w 0x740ab873310f6 0x2f6c01680a300a6 0x1ef402487c1035a 0x2c00d87bb0022) (w 0x6c3dd80491342 0x6e00580110f82 0x4543df805b1891 0x1e200ec49313d6))) (q (q (w 0x32c4f58141029e 0x2d6c05d806f0296 0x1284255801d04d6 0x13f40c78421010e) (w 0x242439984fb0666 0x443de802d0036 0x76005879b008a 0x6c00e83330fb1)) (q (w 0x24ba00ec00b0f36 0xe0c51c870d0c62 0x344c0ba8b7f0642 0xb42e584fb10fe) (w 0x116008801d0036 0x1efc2718afb188d 0x21fc689817502e6 0x2c01680450f76)))) (q (q (q (w 0x6e008801d0036 0x1a43c980851ab9 0x32c19a832d19c2 0x21ec00b800d020e) (w 0x5e07880a300aa 0x1e4c424814b027d 0x21c54b87fd0176 0x13d427e800f0842)) (q (w 0x2424399887b002e 0x4401680a30036 0x39200dc00b0f7a 0x6c31386610666) (w 0x1e6c00d84ef005a 0xc8403e401d8016 0xb400d8661035e 0x1eea022c011003a))) (q (q (w 0x13bc637804506de 0xb400d86610016 0x1cca022c01d0022 0xc842778ce3002e) (w 0xc842c48661164a 0x1143e085b5164a 0x1984008800b003a 0x3a005c02d0036)) (q (w 0x16d4330894f02ba 0x5e223887e8023 0x196a00dcb150015 0x76190833913f6) (w 0x34d200bc0170f6d 0x28bc3d0402d8dc2 0x3541c34045913e 0x21fc03987b68093))))) (q (q (q (q (w 0x9bc085866a80a7 0x15605185b51472 0x2a5202fc6930dc5 0x1d44596407381e6) (w 0x1e6310843b091a 0x1ee00d81c70f8d 0x1f607180ef0e15 0x44a046c01b0fe1)) (q (w 0x10c1c840a985fa 0x2d6c10080bc8087 0x2ce0a987a8815b 0x16419482930365) (w 0x1ac04a80fd0382 0x1d417e80a900fa 0x106c007406b8146 0xa645ad80ad00fb))) (q (q (w 0x1d0403580b28153 0x1ec00d846d02ae 0x544091806c80d7 0x1154111866c80f7) (w 0x11c5d284850d2e 0x1f1a023c1650546 0x32e2035c06b0036 0x280c056cb571a2a)) (q (w 0x103403584bb04f6 0xcea059c01b0fe2 0x172c01e81350172 0xea01ec0b300d6) (w 0x11c3f882851a26 0x594606801b08da 0xc9419180828077 0xec2e5846d008e)))) (q (q (q (w 0xee01e806b0976 0x207a01ec12504c9 0x136c2a440478386 0x346c57980ca8107) (w 0x106420f800e8167 0x67c303813c8173 0x12ec3e340bb8882 0x16742108be4817f)) (q (w 0x133c263800e81af 0x396051822a81c3 0x1e4a074c0a30cd5 0x28c1a240f98146) (w 0x3f605183a281f7 0x79a083c0a310f5 0x28c19441098146 0x4d605186ac824b))) (q (q (w 0x25f209bc0a31021 0x28c066413d8146 0x4fe051832c819b 0xa420a1c0a312b1) (w 0x28c1f441498146 0x260518008829f 0x10020a8c0a31025 0x28c06741538146)) (q (w 0x566051820e819f 0x5320adc0a302c5 0x28c00f414d8146 0x28e073806c803f) (w 0x46c08b80e300d9 0x5762478b4081cf 0x149207ec47301f9 0x17fc23541638172)))))) (q (q (q (q (q (w 0x14bc30e808282cb 0x13cc2d588808107 0x44a0b3c5db0bb2 0x2344039411380da) (w 0xbcc0fa809280e7 0xbf431584e50386 0xbf442d81128127 0x8dc46c417381e6)) (q (w 0x133c0398141011e 0x4e2039c08701e6 0x1d405441398eca 0x1ee03d81148153) (w 0xbf408b80a30235 0x43208dc4910147 0x1192023c2fd008e 0x330c30e86b5029e))) (q (q (w 0x12444b7839d07e6 0x23ca086c0f3044e 0x10340b3414b8296 0x140c69b416786de) (w 0xb941f689f08303 0x62e49880ca830f 0x65626a84d71a65 0x2e1a0cfc03b0f8d)) (q (w 0xdac69a41a7896a 0x1e8c04187a0835f 0xb142c5858d02da 0x16c05741b3870e) (w 0x1fac00d87cc815f 0x1f7401d87d28383 0x1ea201dc00b0f8e 0x71e3ce81c58036)))) (q (q (q (w 0x39409684a3001d 0x14bc0c4810b01c2 0x1f72096c62908fe 0x75e3e481d38036) (w 0x1fca0e7c41d039d 0x17c46b08b7d07c2 0x2ee410a81790bde 0x18dc3db887f0206)) (q (w 0x276466641798546 0x21fc012887304ae 0x31415186370f6e 0x233444b818083b7) (w 0x3141b7880112ba 0x6060c08cf683bb 0x3141b788c10582 0x30540c08ade83bf))) (q (q (w 0x30c062836f0866 0xe3a0f2c1dd03be 0x79e20284bd187a 0xa8c0bc85810429) (w 0x28ac0d4417986de 0xdbc0628abb1a6a 0xb20d4c6cf0dc6 0x404528871311ce)) (q (w 0x280c66088971b26 0xcea016c36f018a 0x31fa080c26d1502 0x225c38f86470b62) (w 0xb40d486cf072e 0xd544e3402d86de 0xb444e894d136a 0x1f9400d87ca805b))))) (q (q (q (q (w 0x23604687d08353 0x1f1a0f6c00b05d5 0x12f46c041ef8016 0x7d611a864683e3) (w 0x12c40b6858b0a6d 0x7de5018c5b1982 0x132208ec1f30239 0x1f42024c58d0092)) (q (w 0x276315809d0126 0x1f320adc15b1625 0x145a0f9c7d10126 0x3c6a680f70c02) (w 0x188c2da88a70922 0x3543e9800b129e 0x13940f9879d0f6e 0x3de10487d10f9a))) (q (q (w 0x4260cd82fd0211 0x3de0eb81c101ee 0x122073c2fd01cd 0x1f4c00587cb0922) (w 0x70207bc0f70412 0x75c07b81098212 0x105c275815a81ef 0x1f4c4f5866102b7)) (q (w 0x3dc3e687d109b6 0x3dc04e819a83e7 0xcba04ec1c103e6 0xbf431581c305e2) (w 0x4ca0cdc52f09b6 0x20c2d2822d02fe 0x117c43f816d004a 0x124429887b701aa)))) (q (q (q (w 0x9fc3ce81338546 0x3dc3e687d30016 0x75c084809d0b96 0x229c22e800e813b) (w 0x24c3d4894f0cc2 0x3de0f7849109ca 0x3dc3f880470f4d 0x301c1b88042808f)) (q (w 0x3540bf80250daa 0x1edc212847b10fe 0x5343f28043985e 0x7bc02382a30922) (w 0x3de04e8029018a 0xa8c07b80430fc5 0x3140f78491008e 0x1e82023c09d0052))) (q (q (w 0x46c0f740498092 0x5144f940f7818a 0xe3c641837102fe 0x118c28f834b07f2) (w 0x9427789570962 0x109443f87e501aa 0xa8c248855b0f6e 0x27401480c503de)) (q (w 0x124402380f70092 0x27401480c503de 0x45435a806c808f 0x19840ad80108093) (w 0x45421f806c8023 0x192c06a84b108ca 0xdc041858b070e 0x187426d80c50022))))))) (q (q (q (q (q (q (w 0x9fc0cd40118922 0x16c4a3872e81ef 0x21d41a581150482 0x1e9c0d980d508be) (w 0x124430e852f09b6 0x11c014801101ee 0x4ca084c09d08da 0xa402381090022)) (q (w 0x24c07b4011813a 0x31400881ee808f 0x46c1854011813a 0x27423680110052) (w 0xc2c08d87a28127 0x4404e846d0052 0x3dc151804281ef 0xa418584910fbe))) (q (q (w 0x10e04e846d0022 0x1e8c3db80d50091 0x1244021861d0126 0xa423680110616) (w 0x5cc3ce4011813a 0xbf40e681188087 0x2a0c120872e8093 0x3ac024848309a6)) (q (w 0x18a4246843b0a86 0x1262a980110086 0x6fc094835301c9 0x32c1e2843f0246) (w 0x136c297855f0c3a 0x17542c5821e8127 0x24c62585a91726 0x14bc3d3840d1a86)))) (q (q (q (w 0x3cc3d4862309b6 0x11b402385530022 0x10fc46140938092 0x62407d80e501d2) (w 0x24c5c280570216 0x11b402387a90c46 0x14bc2af861d0092 0xf5403980c8808f)) (q (w 0x8642d480750caa 0x17541db872f0c62 0x2504660864b0bb6 0x1142068911034e) (w 0x14043d3889f0cce 0x309c60240458f42 0xc8413780551a9a 0xcf425884d304d6))) (q (q (w 0x55c36d8a830682 0x16d427280a90e5e 0x11c2808d43008a 0x12423680f30c46) (w 0x5cc3d485530022 0xfac09f8054808b 0x188c5c289eb0312 0x1260bd8010808f)) (q (w 0x15602284490aa6 0x169409680470fa5 0x20c381835d045a 0x5b401280170a9a) (w 0x1124280887f0f6e 0x1142a9801100aa 0x136c297861d0a62 0x6a46178052808f))))) (q (q (q (q (w 0x11242a98055008e 0xb02022c0450546 0xc5a023c2bf0866 0xa8c16082bf004a) (w 0x1566a180a880a7 0x114035804503d9 0x842022c5530022 0x135436786e903e2)) (q (w 0x14c19181b909ae 0x2aa411d8c2f002e 0x12622480490546 0x124008817903b5) (w 0x287403383928023 0x18cc41c836d07f6 0x31c2958a9d0bf6 0xe43818681000a))) (q (q (w 0x941518aa90d9a 0x5c19187b710fe 0x320c02a808c800b 0x1e340ab85090e6a) (w 0x112443f80051772 0x440e087d30546 0x1b441e4005808a 0x1f4c27784cb0406)) (q (w 0x1600880050f92 0x4602281730f45 0x20042c089410329 0xa940da401786de) (w 0x94400b8a19008e 0x2dc5c7894d153a 0x37200bc4490a56 0x40208a8b00be)))) (q (q (q (w 0x6040fa40018186 0x77c00081e5008e 0x5c1b781dd03ce 0x5e00280110892) (w 0x28c3d4874b0f4d 0x2c62012c4910aaa 0xd741c787210f6a 0x132c35a834b06c6)) (q (w 0x1e8430e8491044e 0x46c012836f0f52 0x1400880170412 0x4400280428023) (w 0x1400182ca800b 0xc3e94011808a 0xe0088045000a 0x4bc036860d0781))) (q (q (w 0x10ec24680f3022a 0xa002c0450006 0x1ea008c00500d6 0x35424284e90642) (w 0x71c0eb87b7091e 0x11b400280110f8e 0x39a002c0030036 0x11b400881d7091e)) (q (w 0x1d02001c0050006 0x1edc48480d50482 0xc00d846d038e 0x14246819e800b) (w 0x23da002c01b03a6 0x2ca416c885b084e 0x18b45b3843b0ace 0x1423681150076)))))) (q (q (q (q (q (w 0x6c079819e800b 0x1600d87dd000a 0x14246846d0075 0xc0ea8116800b) (w 0x198a008c005091e 0x148428f800f083a 0x11f4247801b121e 0x11bc19d401789d2)) (q (w 0x1d0414181e30346 0x209c6118619029e 0x18b408a805b09d2 0x123c00d80030022) (w 0x133400b4011800a 0x32c0ae80bb002a 0x123c00880e301de 0x7ec38d4005800a))) (q (q (w 0x346c01c80c1154e 0x21fc39a87cb02da 0x3cc3db8909149e 0xc6898449000a) (w 0x192c1da890c8023 0x237c0f8818703b2 0x14c21986cf09ae 0x1edc15f83250646)) (q (w 0xa8c4f48d130b12 0xc0ea80110006 0x1c044f540118892 0x56002800302d6) (w 0x1e8c1b781010059 0x1e74001816f002a 0x4aa00ac7a7000a 0x331c01389bd183a)))) (q (q (q (w 0xa9c25e84b50b0e 0xafc56f82c50bf2 0x1e8400a874918b6 0x1ea4484872f0892) (w 0x5600180050f3a 0x32200bc51d0005 0x2b400e81f706ba 0x1aac4e8840d0cce)) (q (w 0x1e8400a85cb1972 0x1e7407987a9002e 0x1422485010022 0x75420140118006) (w 0x1400882090006 0x5667080ca8023 0x44012c00b0fa5 0x4400582cb000a))) (q (q (w 0x9e48480028023 0x63c0708cad01ad 0xe619987011a86 0x1f4401387350fa6) (w 0x1f4a013c011000a 0xa9c13a81a316d6 0x26d462d83550542 0x9c3e581750f0e)) (q (w 0x9400280110006 0x9e0028209000a 0x1c0400e8073031d 0x1f4c5538cb90666) (w 0x274437e873510b6 0x26e433387cb0c3a 0x1410480110006 0x1401280270b96))))) (q (q (q (q (w 0x85c20b8b46804f 0x3cc30e845f08ca 0xa01dc4910996 0x2dac331404187ca) (w 0x1c6c41e8757009e 0x119435a8619042e 0x187422f83630076 0x132c24880410f96)) (q (w 0x4401380f3044e 0x9e00281ed000a 0x23cc092803d01c9 0x3a01dc09b0836) (w 0x32a01ec259016a 0x21403f812502c2 0x10642d81270d36 0x32b409e8c011265))) (q (q (w 0x684656404389fe 0x106408640458c3a 0xf1c04740478996 0x3004499859d0332) (w 0xc0708cad17e2 0x742024c61d01e6 0x27c05083ef170a 0x13f41d381551832)) (q (w 0x350c31380030092 0x13f465640498666 0x32e44e881f7003a 0x199c39f827b015a) (w 0x1ce46a1804917d6 0x3143a080f3002e 0xb6400282091212 0x12600180270022)))) (q (q (q (w 0x10430e80e10085 0x247440c80d28083 0x10420d803b0136 0xee079800510b6) (w 0x9dc4de80011849 0x4040f3802d023a 0x4416c836f03ba 0x60018027018a)) (q (w 0x23a01cc0390075 0x133c1ae80871266 0x1fc42978333031e 0x187400080390fd2) (w 0x4400282090a62 0x502000c04901e6 0x133c210808f0296 0xccc058818f003e))) (q (q (w 0x400b87e50fc6 0x9c00880c501e6 0x31400b40018092 0x317c66e4017804e) (w 0x7dc02585050696 0x2b41298c951406 0x314079840d13f2 0x1aac142801105b2)) (q (w 0x82400089d11972 0x7e0018027000a 0x16c30788c90fbd 0xebc039865702ce) (w 0x74380818f0b52 0x10340d389f90c4e 0x199c190801f0fca 0x172c1428cb913a2))))))))) (q (q (q (q (q (q (q (w 0x82402480170002 0xc0628011000a 0x221439d4001804e 0xa0c1368989005a) (w 0x8b417b83210676 0x20f44478051009e 0x32c023860b0c32 0x6841b18cad08ca)) (q (w 0x3cc11384cb0d6a 0x124401380030022 0x3a002c61d0002 0x198404b845d037a) (w 0x1f8c3a587e4802f 0xc24883e5000a 0x351441e40058002 0x1194065860b0c32))) (q (q (w 0x124430e83630d6a 0x76265822701e6 0x400189490009 0x33840c184de803f) (w 0x3cc00e801f0e72 0x424883e50022 0x1465c83210b96 0x9c06281ef0006)) (q (w 0xbfc4908b288003 0x10ec2468751031a 0x249406540038002 0x16314854306f6) (w 0x2d52008c0ab0269 0x210c490800f093e 0x1d4417f8003091a 0x7600081208007)))) (q (q (q (w 0x1e4000818d0005 0x406740038002 0x417f8402803f 0xb619082b8804f) (w 0x32c06680051959 0x1e5c246843b0a86 0x158a002c0010aca 0x44ad402d805a)) (q (w 0xee45e842c8073 0x20a40a8860b1895 0x14bc24884cb11ea 0x57c2a640418002) (w 0x63430f84db0106 0x38444140438002 0x5646a188b9195a 0x3d445a89210fe2))) (q (q (w 0xbfc3a8818d003e 0x18434a40478002 0x2b745c181e70726 0x126206836f08ea) (w 0x26414688b911f5 0x3fc39d815900ea 0x11c0d380490fd6 0x3d449084490a62)) (q (w 0xc01382090242 0x2024166801f0086 0x417f8751031a 0x203c00a8740808f) (w 0x1d4400d848d0aca 0x2d6c03e40158002 0xe4553804982a6 0x1f4c39a8d43020e))))) (q (q (q (q (w 0x24240008751002a 0x122c00b87d28097 0x3c20b80010922 0x117c027c001115e) (w 0x1d4402581d70922 0x36464b404b8002 0x4c46298021053e 0x414281ad0d7e)) (q (w 0x32b4164817c8043 0x13da029c001007a 0x15627e8655014e 0x704297862300a6) (w 0x1f4c39a8d430042 0x32dc2c58015009a 0x199c18085a904f6 0x14c428089f9081a))) (q (q (w 0x23414287510c3e 0x314a00ac0010096 0x13604682851696 0x68c4308d0102a1) (w 0x2b0c0f1858b0996 0x16fc297828500ca 0x1d44248845f001e 0x143e98623115e)) (q (w 0x2e44b740538002 0x6dc029873500bf 0x1340e080050fa6 0x75c24888af08be) (w 0x1d44025808d002a 0x1a402440058002 0x41c00680390196 0x360008d430ea2)))) (q (q (q (w 0x1cc42e0833518c1 0xf465680e101f2 0x4fa00ac0011a86 0x16fc3418655014e) (w 0x126311801509fa 0x16c438b81e70d95 0x135c26a8a0d064a 0x6b44a8836f12f6)) (q (w 0x2424006873a8097 0x72401d404d8fd6 0xe42dc80cb0bd6 0x15340a480e50696) (w 0x19943a088e50636 0x1d44224861f006e 0x42b981cb0a5e 0x50c43c85e68077))) (q (q (w 0x16d41f189e70c62 0x2e1402b816b0c46 0x42b981cb13d6 0x134484803b00a7) (w 0x140423682d90096 0x12a01dc5cb000a 0x300410f4057814a 0x2aa030ccad01c2)) (q (w 0x4fc5ef82e30542 0x1ba432d871d0372 0x164c03083d509fa 0x9ec65b85a90b16) (w 0x10340d38d4313f2 0x82c3f487eb050a 0x12439f40618002 0x12600087510fe2)))))) (q (q (q (q (q (w 0x1ba403181b90271 0x19e60e89c30dda 0x84c1b584b1136d 0x19c114869509ae) (w 0x69c13d8cb70b26 0x1840248285081a 0x187c298890900ae 0x140433387510892)) (q (w 0x402380050076 0x18642e180108077 0x132c41488f502a2 0x1d44248845f001e) (w 0x4311852f115e 0xc8463e87408023 0x641b78a0d002e 0x10200bc4170922))) (q (q (w 0x3c3f585730b6e 0x22bc3a8849108be 0x3c00b874b0002 0x22bc3a8849108be) (w 0xef408a40178002 0x82c4f1852910ea 0x430f855306de 0xc0402f873a8033)) (q (w 0x187c3f587e909d6 0x58c3a040418002 0x1fc4331830103d2 0x124422f88af0c3e) (w 0xa2024c0010ea2 0x6402080490022 0x1d44248845f001e 0xec0148017115e)))) (q (q (q (w 0x160008047000a 0x278c69b85ef0361 0x10341b7895115ba 0x164c37081ae8023) (w 0x2d5c65b81b9090e 0x1a5200bc32304f6 0xe4c56e81e70046 0x103423a81a706de)) (q (w 0x7c02187a70f46 0x4ec16688090412 0x14c43a88853004e 0x74000818d0892) (w 0x41ff40038006 0x11440780fc8033 0x1d443cb8565091a 0x8e00280010032))) (q (q (w 0x1e8c31180550029 0x1cbc2c985a902ce 0xa141808cb716ae 0x1e9c333840d034e) (w 0x400284490c3e 0x1cbc1b7884e802b 0x54029800d0f46 0x11b410487510f52)) (q (w 0x400280230006 0xdbc2e187a28007 0x16c3fd83910012 0xd2c3a88115029e) (w 0x2ac00086150c16 0xd8c41481510c32 0x187c11384cb0d6a 0x12443a8845f001e))))) (q (q (q (q (w 0x140018001115e 0x8c401b40038046 0x112409d82fb0326 0xe0018001055e) (w 0x1600082fb0805 0x5600084cb0949 0x2872011c00105fd 0x192c57488470bde)) (q (w 0x1fc40f58a030c8e 0x91c3e380bf0382 0x187c07881371012 0xc0bb80010006) (w 0x400f8023031a 0x7400f8003007e 0x3c2698278803b 0x2f41fc841b0a16))) (q (q (w 0x2d6c25380cb012a 0x1d0418d829b0292 0x5b436d80f1101e 0x187c6298a8f00b6) (w 0x172c3e380db0976 0x9e0e080010006 0x3c16383cf0c85 0x31343dc854d0b16)) (q (w 0x15cc3e380bf0536 0x9c297862908fe 0x71c00080030c3e 0x9e001800b003a) (w 0x3c43a0880f0165 0xc00580bf0db6 0x4418403b8002 0x94013803a807f)))) (q (q (q (w 0xc6461840278006 0x306c24381a50cba 0x9ec26e80210936 0xa2c08783e1196e) (w 0x27e4501840d0ec6 0x1f1c3f880bf050a 0x4001800b0a62 0x760e38027003a)) (q (w 0x86001800b0595 0x4038401d803a 0xee00181ee804f 0xb4a020c0010321) (w 0x416a40438002 0x11e0008750808b 0x37a024c0010565 0x431040538002))) (q (q (w 0x15e000861e80ab 0xb2202fc001032d 0x41ab40618002 0x1ae00080f880cf) (w 0x1ec2036c0010f29 0x441640718002 0x1d6000856e80e7 0x210a03dc0011095)) (q (w 0x4415407d8002 0x21600081348107 0x220a043c001026d 0x4068408f8002) (w 0x25600080f48127 0x4ea04bc0011169 0x410240998002 0x27600088ae8137))))))) (q (q (q (q (q (q (w 0x4a004c0010011 0x417d40138002 0x28e00080f08143 0x21f2052c0010635) (w 0x408240a78002 0x20600080808153 0x6ea048c0010121 0x403c40ab8002)) (q (w 0x600088ec80f3 0x74003c00703ad 0x4540c180d2815b 0x13a401640b18146) (w 0xb6247855308fa 0x2b4016800303d9 0x2c3f8401f803e 0x1f6a00fc01f0006))) (q (q (w 0xf22003c01d000e 0x13a45b384ad00be 0x18a423f8573091e 0xec062801f0382) (w 0xc00582eb000e 0x1c062808c800f 0x2c3d440078076 0x32a003c003000e)) (q (w 0x8c013401f8092 0xc00587d3091e 0x7bc062801d03ae 0xa40eb403b8006) (w 0x1fac0c184ac8053 0xc043a084e9005a 0x123c00180570016 0x74014803b000e)))) (q (q (q (w 0x714003c00303da 0xe00180071b0a 0x15c05080a300cd 0xb6400c80030c5a) (w 0x32a001c0210006 0x2bcc04d8d1b098a 0x29c00080a10146 0x2f4c22b40018c5a)) (q (w 0x18c1aa802a800f 0x1a343b2868500a6 0x6608186c90d9a 0x1e8200ec0710339) (w 0x672010c0030152 0x51c0558081047a 0xae001804700aa 0xaa016c0630ec9))) (q (q (w 0x10a015c0730c32 0x14f200ec003003a 0x9a01dc1710b22 0xbc0224027891e) (w 0x12604580928087 0x14e25a8ab31071 0x15e05180390225 0x7bc586802703ad)) (q (w 0x8c3e987e50de2 0x15c0f740278006 0x9e01380c50046 0x9c005802300ad) (w 0x11145d980528047 0x118c45c80e0804f 0x30dc3a040538e5a 0x1f453584b10db6))))) (q (q (q (q (w 0xc02a843b091a 0xc03a80b080af 0xf6035803c80bf 0xaea031c86b1902) (w 0x1fc20d8c9101c2 0x18c19b89bb123a 0xe4059811116b6 0xc0a4805f00aa)) (q (w 0x15c4848741014a 0x33d401187dd00aa 0x15e01b8099006e 0x55c20583dd004d) (w 0x1cd442786db1506 0x8c00d81c7001a 0xd42548a38804f 0x85c047863906ce))) (q (q (w 0xc02380e1001e 0x1a400f801c806b 0x7e011811100de 0x2e742588caf1191) (w 0x19436d840f0506 0x144257405f8046 0xc02a818b14d6 0x14c035804280c7)) (q (w 0x18c33e80310c32 0x188c0238055022a 0x18d419183068063 0x91c2cc811f0032) (w 0xf340358a2f0282 0x15423480730696 0xc01183af008e 0x1141b480128033)))) (q (q (q (w 0x4e30c86150972 0x660708019001d 0x10e27e809f02a9 0x91c2cc8769030d) (w 0xd2c0358a2f183a 0x11a403983af07da 0x10c070800f0032 0x188c02f8d430026)) (q (w 0x11c01c80cb00aa 0x68c67540138006 0xa8430b800f05c6 0x4fc03580450856) (w 0x32c0098321066a 0x350c02380550072 0xd7c024400f8c46 0x55413380848027))) (q (q (w 0x13f451c826f0122 0x2201ac623006a 0x4fc044886908b6 0x3c0098035066a) (w 0xa401880470036 0xba401686ec801f 0xfe40d1864d03c2 0x165c1fb80590642)) (q (w 0x13f41bf809f0086 0x12c407089c107aa 0x87411e80cb0012 0x5b4023819d0072) (w 0xfa004c0030046 0xcc023814700c2 0x38427e8b0e8027 0x104042813f0026)))))) (q (q (q (q (q (w 0x26014800f0012 0xa8445c8019030d 0x1ec04a8097010e 0x2c42007cd43008e) (w 0x1dc00e81a300a2 0x3c0b6802f03c2 0x4441a782211956 0x1ce4018800900b6)) (q (w 0x13431185b500be 0x8c023802900aa 0x9c025800d0006 0x3e01180570052) (w 0x3c00689090e5d 0x3601180570052 0x3e01180030055 0x7bc02b806d0019))) (q (q (w 0x62c2df8426801b 0x11c02a8ce10062 0xf2009c0031a86 0x2200cc5bf0b82) (w 0x1cfc0098019003e 0x1fc402589090fd2 0x23402380550fc6 0x8c00687db0f8a)) (q (w 0x20c3f840098006 0x13a004c00d0012 0x20f2006c7d300f2 0x1ac21385b900c6) (w 0x147c007860b09da 0x73c24884cb002a 0x1f9460f87eb013a 0x1ea400680030046)))) (q (q (q (w 0x3600487c719ea 0x34009c74b03dd 0xdc04c400d8012 0x2400680130f8e) (w 0x594585806a801b 0x3e27784cb001e 0x11c2488c1f0fd2 0x8c3f187f1011a)) (q (w 0x1f1400287a70006 0x6a2002c009001a 0xa1453e80098006 0x360118029081a) (w 0x1e8400880171971 0x14206828514fa 0xa400680030046 0x29f4010400d800a))) (q (q (w 0x8c002840d050a 0x36014800d05b2 0x4602384910991 0x1400681ef0012) (w 0x1d045de8ad08013 0x163404e849112ee 0xa142e587e50cc6 0x8c002800d03de)) (q (w 0x342c3ef40138006 0x89c007851f0696 0x13bc24880470996 0x2400681ef0006) (w 0x3400280110026 0x26224800583de 0x17e421a81690309 0x22b40878a030b32))))) (q (q (q (w 0x8c25d81ab0ff2 0x3140e385cb000a 0x1400187e5135a 0x6b416e85e0801b) (w 0xf7c07688710a56 0x231401d89f900ba 0x279420680071a3e 0x71c00687f1050a)) (q (w 0x1f944d689db018a 0x400180050046 0x75c4d68b9d0e82 0x2400280c5004a) (w 0x452000c0030046 0x123c051847d015e 0x9400180050fca 0x40048005018a))) (w 0x90016 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h14 h15 h28 h30 h32 h33 h36 h44 h52 h53 h58 h59 h60 h62 h63 h64 h75 h76 h78 h79 h96 h100 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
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
  have u126 := (R u62 Z3158 62)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1033,Z2019,(R u121 Z2932 121)⟩,⟨Z285,Z1198,(R Z2218 u75 75),Z3357⟩,⟨Z505,(R (R Z1442 u96 96) u124 124),Z2435,Z3756⟩,⟨Z906,Z1811,(R (R Z2699 u100 100) u124 124),Z4030⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1064 85),Z2053,(R u121 Z2982 121)⟩,⟨(R u79 Z346 79),Z1235,(R u101 Z2307 101),Z3449⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1553,(R Z2484 u80 80),Z3854⟩,⟨Z934,(R u101 Z1892 101),Z2795,Z4057⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1110 85),(R u121 Z2102 121),(R u62 Z3166 62)⟩,⟨Z406,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z2351 u14 14),Z3505⟩,⟨(R (R u78 Z719 78) u80 80),(R (R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64) u160 160),Z2577,(R Z3917 u63 63)⟩,⟨Z970,(R u101 Z1932 101),Z2850,Z4117⟩⟩,⟨⟨(R u36 Z154 36),(R u85 Z1168 85),Z2164,Z3298⟩,⟨(R Z483 u12 12),Z1358,Z2411,Z3639⟩,⟨(R u21 (R u1 Z847 1) 21),Z1757,Z2627,Z4003⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1972 37),Z2903,Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1037,Z2025,(R u121 Z2936 121)⟩,⟨(R u78 Z290 78),(R u32 Z1202 32),(R Z2222 u75 75),Z3384⟩,⟨(R (R Z534 u12 12) u15 15),(R u85 Z1475 85),Z2450,Z3773⟩,⟨Z922,(R u36 Z1822 36),(R u101 (R u85 Z2746 85) 101),Z4039⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1073 85),(R Z2060 u100 100),(R u121 Z3039 121)⟩,⟨Z372,(R u57 Z1248 57),(R u101 Z2317 101),Z3472⟩,⟨(R u78 Z650 78),(R u79 Z1591 79),Z2488,Z3899⟩,⟨Z943,(R u101 Z1898 101),Z2806,(R Z4064 u63 63)⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1130 21),Z2117,(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190)⟩,⟨(R u1 Z417 1),Z1325,Z2366,Z3521⟩,⟨(R u79 Z764 79),(R u101 (R u65 Z1704 65) 101),Z2589,Z3984⟩,⟨Z981,(R u101 Z1936 101),Z2856,Z4124⟩⟩,⟨⟨(R u76 Z172 76),Z1180,Z2168,Z3317⟩,⟨(R u78 Z491 78),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u79 Z2415 79),Z3661⟩,⟨(R u85 (R u65 Z873 65) 85),Z1765,Z2642,Z4010⟩,⟨Z1017,(R u101 Z1988 101),Z2909,Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1041,(R u36 Z2030 36),(R u121 Z2940 121)⟩,⟨Z300,Z1218,(R u76 Z2262 76),Z3418⟩,⟨(R u76 Z611 76),(R u85 Z1487 85),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3813⟩,⟨Z926,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2766,Z4043⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1080 21),(R u57 Z2067 57),Z3105⟩,⟨Z392,(R u121 Z1268 121),Z2329,Z3489⟩,⟨(R u78 Z705 78),Z1597,Z2541,Z3905⟩,⟨Z954,(R u37 Z1906 37),(R (R Z2830 u53 53) u63 63),Z4088⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1142 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3252⟩,⟨(R u65 Z450 65),Z1337,(R Z2376 u126 126),Z3546⟩,⟨(R (R u79 (R Z773 u75 75) 79) u80 80),(R u36 Z1726 36),Z2593,Z3992⟩,⟨Z985,(R u101 Z1941 101),Z2869,Z4129⟩⟩,⟨⟨Z179,(R u32 Z1190 32),Z2183,Z3322⟩,⟨(R u78 (R u76 Z497 76) 78),(R Z1390 u75 75),Z2420,Z3668⟩,⟨Z896,(R u36 Z1774 36),Z2646,Z4018⟩,⟨Z1022,(R u101 Z1998 101),(R u57 Z2924 57),(R Z4164 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1050 21),Z2046,(R u121 Z2944 121)⟩,⟨(R u79 Z334 79),Z1227,(R u37 Z2284 37),Z3427⟩,⟨(R u76 (R Z615 u75 75) 76),Z1496,Z2473,Z3821⟩,⟨Z930,(R u37 Z1875 37),(R u62 Z2771 62),Z4052⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1106 85),(R u57 Z2080 57),(R u121 Z3143 121)⟩,⟨Z402,(R u121 Z1280 121),Z2340,Z3496⟩,⟨(R u78 Z715 78),(R u32 Z1614 32),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3910⟩,⟨Z962,(R u37 Z1911 37),Z2839,(R Z4102 u63 63)⟩⟩,⟨⟨(R Z139 u75 75),(R u85 Z1157 85),Z2152,Z3260⟩,⟨Z479,Z1341,(R Z2403 u63 63),Z3611⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),Z1732,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3998⟩,⟨Z992,(R u37 Z1960 37),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4136⟩⟩,⟨⟨(R (R Z268 u5 5) u14 14),Z1194,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3327⟩,⟨(R u76 Z501 76),Z1422,(R u79 Z2426 79),Z3694⟩,⟨Z900,(R Z1791 u33 33),Z2686,Z4025⟩,⟨Z1028,Z2011,(R u57 Z2928 57),Z1028⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1034,Z2020,(R u121 Z2933 121)⟩,⟨Z286,(R u32 Z1199 32),(R Z2219 u75 75),Z3372⟩,⟨Z528,(R u21 Z1458 21),Z2437,Z3757⟩,⟨Z908,(R Z1813 u100 100),(R u101 (R u85 Z2736 85) 101),(R Z4033 u63 63)⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1065 85),Z2057,(R u121 Z3036 121)⟩,⟨(R Z349 u69 69),(R u57 Z1239 57),(R u101 Z2310 101),Z3469⟩,⟨(R u79 (R u78 Z645 78) 79),(R u32 Z1554 32),(R Z2485 u80 80),Z3866⟩,⟨Z936,(R u101 Z1894 101),Z2798,Z4058⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1111 85),(R u121 Z2106 121),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R u1 Z408 1),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2356,Z3506⟩,⟨(R (R u78 Z720 78) u80 80),(R u101 (R u65 Z1692 65) 101),Z2583,Z3981⟩,⟨Z971,(R u101 Z1933 101),Z2851,Z4119⟩⟩,⟨⟨(R u36 Z157 36),(R u85 Z1169 85),Z2165,(R (R (R Z3312 u96 96) u124 124) u126 126)⟩,⟨(R u78 (R u76 Z486 76) 78),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u79 Z2412 79),Z3641⟩,⟨(R u21 (R u1 Z849 1) 21),Z1758,Z2630,Z4004⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1985 101),Z2906,Z4144⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1038,Z2026,(R u121 Z2937 121)⟩,⟨(R u78 Z291 78),Z1205,Z2250,Z3412⟩,⟨(R u76 Z605 76),(R u85 Z1478 85),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3774⟩,⟨Z923,(R u36 Z1825 36),Z2753,Z4040⟩⟩,⟨⟨(R Z61 u130 130),(R u85 (R Z1075 u69 69) 85),(R Z2062 u100 100),(R u121 Z3040 121)⟩,⟨(R Z377 u136 136),(R u57 Z1251 57),(R u101 Z2320 101),Z3473⟩,⟨(R u78 Z651 78),Z1592,(R u57 Z2490 57),Z3900⟩,⟨Z944,(R u101 Z1901 101),Z2812,Z4082⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1131 21),Z2124,(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨(R u1 Z420 1),Z1328,(R u78 Z2368 78),Z3522⟩,⟨(R u79 Z765 79),Z1712,Z2590,Z3985⟩,⟨Z982,(R u101 Z1937 101),Z2859,Z4125⟩⟩,⟨⟨Z173,Z1182,Z2169,Z3318⟩,⟨(R u78 Z492 78),Z1372,Z2416,Z3663⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1770 36),Z2643,(R Z4015 u63 63)⟩,⟨Z1018,(R u101 Z1995 101),Z2910,(R Z4153 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1044 21),Z2031,(R u121 Z2941 121)⟩,⟨(R (R Z321 u5 5) u15 15),Z1220,(R (R Z2270 u100 100) u124 124),Z3420⟩,⟨(R (R u76 (R Z612 u75 75) 76) u80 80),(R u85 Z1488 85),Z2466,Z3816⟩,⟨Z927,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R u62 Z2767 62),Z4045⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1083 21),(R u57 Z2070 57),(R u62 (R u57 Z3111 57) 62)⟩,⟨Z395,(R u121 Z1271 121),Z2330,Z3491⟩,⟨(R u78 Z706 78),(R u79 Z1598 79),Z2548,Z3907⟩,⟨Z956,(R u37 Z1907 37),(R (R Z2832 u53 53) u63 63),Z4090⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1144 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3257⟩,⟨(R Z455 u75 75),Z1338,Z2382,Z3557⟩,⟨(R (R u79 Z774 79) u80 80),(R u36 Z1727 36),Z2594,Z3995⟩,⟨Z988,Z1957,Z2875,(R Z4132 u63 63)⟩⟩,⟨⟨(R u76 Z181 76),(R u32 Z1191 32),Z2188,Z3323⟩,⟨(R u78 (R u76 Z498 76) 78),(R Z1391 u75 75),(R u79 Z2421 79),Z3670⟩,⟨Z897,(R u36 Z1775 36),Z2674,Z4021⟩,⟨Z1023,(R u101 Z1999 101),(R u57 Z2925 57),Z1023⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R u21 (R Z1059 u5 5) 21) u53 53),Z2047,(R u121 Z2945 121)⟩,⟨(R u79 Z335 79),(R Z1229 u96 96),(R u37 Z2287 37),Z3428⟩,⟨(R (R u76 (R Z616 u75 75) 76) u80 80),(R u78 Z1532 78),Z2475,Z3823⟩,⟨Z931,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2776 u53 53),Z4054⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1107 85),(R u121 Z2093 121),(R u121 Z3144 121)⟩,⟨(R Z403 u80 80),Z1288,(R u62 Z2341 62),Z3500⟩,⟨(R u78 Z716 78),(R (R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64) u160 160),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3911⟩,⟨Z967,(R u37 Z1913 37),Z2840,Z4114⟩⟩,⟨⟨Z141,(R u85 Z1159 85),Z2154,Z3261⟩,⟨(R (R Z480 u12 12) u14 14),Z1352,(R (R Z2406 u15 15) u63 63),Z3613⟩,⟨Z830,(R Z1737 u33 33),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3999⟩,⟨Z995,(R u37 Z1961 37),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4137⟩⟩,⟨⟨(R (R Z271 u5 5) u14 14),Z1195,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3328⟩,⟨(R u78 Z502 78),(R u76 Z1423 76),(R u79 Z2427 79),Z3742⟩,⟨Z901,Z1808,(R (R Z2694 u100 100) u124 124),Z4026⟩,⟨Z1029,(R u36 Z2016 36),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z1029⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1035,(R u36 Z2022 36),(R u121 Z2934 121)⟩,⟨(R u78 Z287 78),(R u32 Z1200 32),(R Z2220 u75 75),Z3378⟩,⟨Z532,(R u21 Z1462 21),Z2439,Z3765⟩,⟨Z920,(R Z1814 u100 100),(R u101 (R u85 Z2742 85) 101),Z4034⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1066 85),(R Z2058 u100 100),(R u121 Z3037 121)⟩,⟨Z353,(R u57 Z1242 57),(R u101 Z2311 101),Z3470⟩,⟨(R u79 (R u78 Z647 78) 79),(R u32 Z1558 32),(R Z2486 u80 80),Z3868⟩,⟨Z941,(R u101 Z1895 101),(R Z2803 u126 126),Z4060⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1112 85),(R u121 Z2109 121),(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨(R u1 Z414 1),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u78 Z2359 78),Z3517⟩,⟨(R (R u78 Z721 78) u80 80),(R u101 (R u65 Z1698 65) 101),Z2586,Z3982⟩,⟨Z972,(R u101 Z1934 101),Z2852,Z4120⟩⟩,⟨⟨(R u36 Z160 36),(R u85 Z1170 85),Z2166,(R (R (R Z3313 u96 96) u124 124) u126 126)⟩,⟨(R u76 Z488 76),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2413,Z3644⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1760 u100 100),Z2639,Z4008⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1986 101),Z2907,(R Z4147 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1039,(R u36 Z2028 36),(R u121 Z2938 121)⟩,⟨(R u78 Z293 78),Z1214,(R u76 Z2253 76),Z3415⟩,⟨(R u76 Z606 76),(R u85 Z1481 85),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3810⟩,⟨Z924,(R u36 Z1831 36),(R u62 Z2764 62),Z4041⟩⟩,⟨⟨(R u65 Z63 65),Z1076,(R Z2063 u100 100),(R u121 Z3041 121)⟩,⟨Z383,Z1256,(R u101 Z2322 101),Z3475⟩,⟨(R u78 Z654 78),(R u79 Z1595 79),(R (R Z2511 u33 33) u53 53),Z3901⟩,⟨Z945,(R u101 (R Z1904 u69 69) 101),Z2813,Z4084⟩⟩,⟨⟨(R u65 Z115 65),(R u21 Z1133 21),Z2135,Z3246⟩,⟨(R u65 Z440 65),Z1335,(R u78 Z2370 78),Z3524⟩,⟨(R (R u79 (R Z771 u75 75) 79) u80 80),(R u36 Z1723 36),Z2591,Z3986⟩,⟨Z983,(R u101 Z1938 101),Z2862,Z4126⟩⟩,⟨⟨(R u76 Z175 76),(R u32 Z1187 32),Z2170,Z3319⟩,⟨Z495,(R Z1388 u75 75),(R u79 Z2417 79),Z3665⟩,⟨Z883,(R u36 Z1771 36),Z2644,(R Z4016 u63 63)⟩,⟨Z1020,(R u101 Z1996 101),Z2911,Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1045 21),Z2035,(R u121 Z2942 121)⟩,⟨(R u79 Z331 79),Z1221,Z2276,Z3422⟩,⟨(R (R u76 (R Z613 u75 75) 76) u80 80),(R u85 Z1490 85),Z2467,Z3817⟩,⟨Z928,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R u62 Z2768 62),Z4046⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1103 85),(R u57 Z2074 57),(R u62 (R u57 Z3112 57) 62)⟩,⟨(R Z400 u80 80),(R u121 Z1274 121),(R u62 Z2332 62),Z3493⟩,⟨(R u78 Z707 78),(R u79 Z1599 79),Z2560,Z3908⟩,⟨Z957,(R u37 Z1908 37),Z2837,Z4094⟩⟩,⟨⟨(R u65 Z127 65),(R Z1154 u151 151),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3258⟩,⟨Z459,Z1339,Z2383,Z3608⟩,⟨(R (R u79 (R Z775 u75 75) 79) u80 80),(R u36 Z1728 36),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3996⟩,⟨Z989,Z1958,(R (R (R Z2880 u52 52) u64 64) u184 184),Z4133⟩⟩,⟨⟨(R u76 Z184 76),Z1192,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3325⟩,⟨(R u76 Z499 76),(R Z1392 u75 75),(R u79 Z2424 79),Z3689⟩,⟨Z898,Z1782,Z2677,Z4023⟩,⟨Z1026,(R u101 Z2000 101),(R u57 Z2926 57),Z1026⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1060 85),Z2051,(R u121 Z2980 121)⟩,⟨(R u79 Z343 79),(R Z1230 u96 96),(R u37 Z2290 37),Z3430⟩,⟨(R (R u76 Z617 76) u80 80),(R u78 Z1543 78),Z2482,Z3824⟩,⟨Z932,(R u101 Z1889 101),Z2791,Z4055⟩⟩,⟨⟨Z87,(R u85 Z1108 85),(R u121 Z2096 121),(R u121 Z3150 121)⟩,⟨(R Z404 u80 80),Z1296,(R u62 Z2343 62),Z3501⟩,⟨(R u78 Z717 78),(R (R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64) u160 160),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3913⟩,⟨Z968,(R u37 Z1915 37),Z2841,Z4115⟩⟩,⟨⟨(R u36 Z151 36),(R u85 Z1166 85),Z2158,Z3262⟩,⟨(R (R Z481 u12 12) u14 14),Z1353,(R (R Z2408 u15 15) u63 63),Z3632⟩,⟨(R u21 (R u1 Z836 1) 21),Z1755,Z2625,Z4000⟩,⟨Z1001,(R u37 Z1969 37),Z2887,(R Z4140 u63 63)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R u32 Z1196 32),Z2201,Z3351⟩,⟨(R u78 Z503 78),(R u76 Z1428 76),(R u79 Z2428 79),Z3752⟩,⟨Z903,Z1809,(R (R Z2697 u100 100) u124 124),Z4027⟩,⟨Z1030,(R u36 Z2017 36),(R u121 Z2930 121),Z1030⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z1036,(R u36 Z2023 36),(R u121 Z2935 121)⟩,⟨(R u78 Z288 78),Z1201,(R Z2221 u75 75),Z3380⟩,⟨(R (R Z533 u12 12) u15 15),(R (R Z1470 u30 30) u157 157),Z2444,Z3769⟩,⟨Z921,(R u36 Z1819 36),(R u101 (R u85 Z2745 85) 101),Z4037⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1068 85),(R Z2059 u100 100),(R u121 Z3038 121)⟩,⟨Z371,(R u57 Z1245 57),(R u101 Z2316 101),Z3471⟩,⟨(R u79 (R u78 Z648 78) 79),(R (R Z1579 u15 15) u63 63),(R Z2487 u80 80),Z3898⟩,⟨Z942,(R u101 Z1896 101),(R Z2804 u126 126),Z4061⟩⟩,⟨⟨(R u1 Z102 1),Z1129,Z2112,(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨(R u1 Z415 1),Z1316,(R u78 Z2362 78),Z3519⟩,⟨(R (R u78 Z723 78) u80 80),(R u101 (R u65 Z1703 65) 101),Z2588,Z3983⟩,⟨Z980,(R u101 Z1935 101),Z2855,(R Z4123 u63 63)⟩⟩,⟨⟨(R Z162 u12 12),(R u85 Z1171 85),Z2167,(R (R (R Z3316 u96 96) u124 124) u126 126)⟩,⟨(R u76 Z489 76),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2414,Z3645⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1761 u100 100),Z2641,Z4009⟩,⟨Z1016,(R u101 Z1987 101),Z2908,Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1040,(R u36 Z2029 36),(R u121 Z2939 121)⟩,⟨(R Z296 u69 69),Z1215,(R u76 Z2256 76),Z3417⟩,⟨(R u76 Z607 76),(R u85 Z1484 85),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3811⟩,⟨Z925,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2765,Z4042⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1077 21),Z2064,(R Z3050 u124 124)⟩,⟨Z386,(R u121 Z1265 121),Z2325,Z3488⟩,⟨(R u78 Z702 78),(R u79 Z1596 79),(R u121 Z2516 121),Z3902⟩,⟨Z946,Z1905,(R (R Z2828 u53 53) u63 63),Z4086⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1140 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3247⟩,⟨(R u65 Z441 65),Z1336,(R u78 Z2373 78),Z3525⟩,⟨(R (R u79 (R Z772 u75 75) 79) u80 80),(R u36 Z1724 36),Z2592,Z3990⟩,⟨Z984,(R u101 Z1939 101),Z2863,Z4128⟩⟩,⟨⟨(R u76 Z178 76),Z1189,Z2181,Z3321⟩,⟨(R u78 (R u76 Z496 76) 78),Z1389,(R u79 Z2418 79),Z3666⟩,⟨Z894,(R u36 Z1773 36),Z2645,Z4017⟩,⟨Z1021,(R u101 Z1997 101),(R u57 Z2923 57),(R Z4161 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1046 21),Z2045,(R u121 Z2943 121)⟩,⟨Z333,Z1224,(R u37 Z2278 37),Z3424⟩,⟨(R (R u76 (R Z614 u75 75) 76) u80 80),(R u85 Z1493 85),Z2472,Z3820⟩,⟨Z929,(R u37 Z1873 37),(R u62 Z2770 62),(R Z4049 u63 63)⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1104 85),(R u57 Z2076 57),(R u57 Z3124 57)⟩,⟨(R Z401 u80 80),(R u121 Z1277 121),(R u62 Z2335 62),Z3495⟩,⟨(R u78 Z714 78),(R Z1601 u96 96),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3909⟩,⟨Z959,(R u37 Z1910 37),Z2838,Z4096⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1156 85),Z2145,Z3259⟩,⟨Z469,Z1340,Z2387,Z3610⟩,⟨(R u32 Z797 32),Z1729,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3997⟩,⟨Z990,(R u37 Z1959 37),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4134⟩⟩,⟨⟨(R Z190 u100 100),(R u32 Z1193 32),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3326⟩,⟨(R u76 Z500 76),(R Z1393 u75 75),Z2425,Z3690⟩,⟨Z899,Z1785,Z2680,Z4024⟩,⟨Z1027,Z2009,(R u57 Z2927 57),Z1027⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1061 85),Z2052,(R u121 Z2981 121)⟩,⟨(R u79 Z344 79),(R Z1232 u96 96),(R u101 Z2304 101),Z3443⟩,⟨Z618,(R (R Z1548 u96 96) u126 126),(R Z2483 u80 80),Z3825⟩,⟨Z933,(R u101 Z1890 101),Z2792,Z4056⟩⟩,⟨⟨Z88,(R u85 Z1109 85),(R u121 Z2100 121),(R Z3155 u126 126)⟩,⟨(R Z405 u80 80),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u62 Z2346 62),Z3503⟩,⟨(R (R u78 Z718 78) u80 80),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2571,Z3914⟩,⟨Z969,(R Z1931 u166 166),Z2849,Z4116⟩⟩,⟨⟨Z153,(R u85 Z1167 85),Z2160,Z3263⟩,⟨(R (R Z482 u12 12) u14 14),Z1355,Z2409,Z3635⟩,⟨(R u21 (R u1 Z842 1) 21),Z1756,Z2626,Z4002⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1970 37),Z2902,Z4141⟩⟩,⟨⟨(R u78 Z284 78),(R u32 Z1197 32),Z2217,Z3352⟩,⟨(R u78 Z504 78),(R u76 Z1434 76),Z2429,Z3755⟩,⟨Z904,Z1810,(R (R Z2698 u100 100) u124 124),Z4029⟩,⟨Z1031,(R u36 Z2018 36),(R u121 Z2931 121),Z1031⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
