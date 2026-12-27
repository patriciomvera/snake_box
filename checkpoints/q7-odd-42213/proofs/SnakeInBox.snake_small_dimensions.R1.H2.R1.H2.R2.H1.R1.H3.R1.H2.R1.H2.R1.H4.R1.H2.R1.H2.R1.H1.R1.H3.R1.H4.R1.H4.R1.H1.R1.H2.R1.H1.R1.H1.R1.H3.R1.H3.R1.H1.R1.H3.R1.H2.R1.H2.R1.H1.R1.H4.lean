import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (lf 57349) (lf 11879702695) (lf 123709622509781) (lf 3187075)) (node (lf 13758505101) (lf 12416639145) (lf 9371954918371161194702) (lf 3244383)) (node (lf 118759605043336) (lf 5436399685) (lf 132506789404841) (lf 125355600674856)) (node (lf 100617059377319) (lf 7583965261) (lf 1007667) (lf 100617059377319))) (node (node (lf 1089541) (lf 7583703081) (lf 14698569883) (lf 3211543)) (node (lf 114908697059469) (lf 140200551866551) (lf 1013431976714764496) (lf 3309935)) (node (lf 14966546575) (lf 1794255) (lf 132507057823949) (lf 116560447045686)) (node (lf 26391030841380) (lf 1008921229322190992) (lf 2056371) (lf 26391030841380))) (node (node (lf 1105927) (lf 12282405043) (lf 15101305037) (lf 3211559)) (node (lf 12013707411) (lf 1613893) (lf 59380406452260) (lf 15771762704)) (node (lf 1368227) (lf 15906480325) (lf 13503584177088541343790) (lf 117661971955796)) (node (lf 101716705222793) (lf 8043744303020015894674) (lf 1040507) (lf 101716705222793))) (node (node (lf 22541129293829) (lf 30239992635415) (lf 123710025195735) (lf 3293509)) (node (lf 14295408773) (lf 1026932878448541828) (lf 56631426072614) (lf 15033720928)) (node (lf 125906229436549) (lf 14966989007) (lf 62129856946225) (lf 131956428636256)) (node (lf 1925295) (lf 9003002017000365523092) (lf 69827176546366) (lf 1925295)))) (node (node (node (lf 286739) (lf 16040452263) (lf 123159866687700) (lf 3293443)) (node (lf 13758734477) (lf 12819325083) (lf 53332689952801) (lf 3342687)) (node (lf 1794203) (lf 5369282628) (lf 131957033582760) (lf 139649252048936)) (node (lf 127004935774343) (lf 6510223377) (lf 67076786634802) (lf 127004935774343))) (node (node (lf 2483200005) (lf 132503030849705) (lf 6510321755) (lf 3326231)) (node (lf 114908697043081) (lf 17114325175) (lf 1153045214430691536) (lf 3219847)) (node (lf 14899429518) (lf 1053962173398220994) (lf 1080994218401956012) (lf 126456051843126)) (node (lf 97318121824421) (lf 1728595) (lf 9224480056518695862450) (lf 97318121824421))) (node (node (lf 2617434119) (lf 12282388627) (lf 53332690034775) (lf 3326247)) (node (lf 1220629) (lf 6778691653) (lf 130307497435301) (lf 11275624488)) (node (lf 55528088969221) (lf 15906480269) (lf 132507192058031) (lf 15772319828)) (node (lf 6789194545579406164104) (lf 50583239802900) (lf 17114816699) (lf 6789194545579406164104))) (node (node (lf 9731907719) (lf 30239925518358) (lf 140202833862871) (lf 3162443)) (node (lf 14295670933) (lf 6912925767) (lf 131407277777063) (lf 15436374118)) (node (lf 8412526037914533249156) (lf 16040714439) (lf 62129655382064) (lf 131956697071716)) (node (lf 15906250925) (lf 52232641372183) (lf 140204578824383) (lf 15906250925)))) (node (node (node (lf 1335429) (lf 8781505959783715618958) (lf 6376087635) (lf 3178761)) (node (lf 113809185431687) (lf 1126004372998078618) (lf 53332622835744) (lf 3342691)) (node (lf 14832328845) (lf 5369266184) (lf 1925347) (lf 14362771542)) (node (lf 6715398561535624495238) (lf 132506252353743) (lf 2007251) (lf 6715398561535624495238))) (node (node (lf 11074084997) (lf 132503030833297) (lf 6510321741) (lf 3293473)) (node (lf 936845489248256136) (lf 516129) (lf 15504023779) (lf 12080775184)) (node (lf 6509830161) (lf 7315529805) (lf 62129856897103) (lf 14228676692)) (node (lf 128104984289447) (lf 6107619411) (lf 17114783975) (lf 128104984289447))) (node (node (lf 11208302727) (lf 828761849185206420) (lf 69825498701903) (lf 3260715)) (node (lf 14295408787) (lf 46734412128261) (lf 9003056068993060733092) (lf 12215148598)) (node (lf 95119098552453) (lf 7449747535) (lf 140203773452463) (lf 125358687682646)) (node (lf 8560118009301034107016) (lf 117112149942421) (lf 1007725) (lf 8560118009301034107016))) (node (node (lf 92918464454789) (lf 855785096552530086) (lf 17114603743) (lf 3293515)) (node (lf 1252047976952643590) (lf 56630687883271) (lf 9076870068535266394310) (lf 17046683683)) (node (lf 56628003282983) (lf 16040714383) (lf 9445818464107210014928) (lf 139653412798566)) (node (lf 1433647) (lf 51682885550102) (lf 9445881521099197104318) (lf 1433647)))) (node (node (node (lf 1597575) (lf 3288719377) (lf 14832853203) (lf 3227925)) (node (lf 13892706439) (lf 8523341871) (lf 141302345474265) (lf 3342701)) (node (lf 14765211796) (lf 1695949) (lf 62129722662989) (lf 1925300)) (node (lf 26940786663461) (lf 123709085556881) (lf 2023635) (lf 26940786663461))) (node (node (lf 11074183301) (lf 1080961229026328720) (lf 15101305051) (lf 3227941)) (node (lf 1812111379) (lf 1614019) (lf 59930162274341) (lf 117657408552976)) (node (lf 319523) (lf 14027432133) (lf 69826438291535) (lf 15436636262)) (node (lf 128104984289445) (lf 14295916691) (lf 16577781943) (lf 128104984289445))) (node (node (lf 13356032135) (lf 1098977826827436180) (lf 12913153249393756520526) (lf 3277119)) (node (lf 1220741) (lf 117111747289221) (lf 56631493189671) (lf 14228414548)) (node (lf 125905424130181) (lf 7449862223) (lf 9372026984762365821102) (lf 139652339056726)) (node (lf 1532077) (lf 9003002018649834406084) (lf 2089087) (lf 1532077))) (node (node (lf 9731940485) (lf 1107989974287311014) (lf 140202699579599) (lf 3293521)) (node (lf 12349243528) (lf 127007486173319) (lf 9076870068535266164902) (lf 13087604776)) (node (lf 56628540137479) (lf 7583965263) (lf 9445818464106941382832) (lf 56628540137479)) (node (lf 4228243495) (lf 1108007568621101266) (lf 17249059056) (lf 4228243495))))) (node (node (node (node (lf 155653) (lf 12819243183) (lf 14564384981) (lf 3195139)) (node (lf 11610988677) (lf 12416622761) (lf 1843297) (lf 3277151)) (node (lf 18924920850) (lf 4765294601) (lf 132506789388457) (lf 126455112319016)) (node (lf 127005338443943) (lf 62128917192781) (lf 811091) (lf 127005338443943))) (node (node (lf 1409359877) (lf 62125695639569) (lf 9224371956933029675162) (lf 3227927)) (node (lf 97316511015049) (lf 17114325179) (lf 1153045214564942040) (lf 3342703)) (node (lf 14966841499) (lf 1925327) (lf 132507057823917) (lf 117659958689846)) (node (lf 22542538801160) (lf 1080978823360118928) (lf 1859795) (lf 22542538801160))) (node (node (lf 1543577607) (lf 12550840499) (lf 14832804045) (lf 3227943)) (node (lf 14161191059) (lf 5704884293) (lf 128108474425509) (lf 131951059927056)) (node (lf 1466531) (lf 13758931085) (lf 13503584176538181550126) (lf 123159530176596)) (node (lf 128105521225897) (lf 1744981) (lf 1007707) (lf 128105521225897))) (node (node (lf 2751537157) (lf 34638307581975) (lf 140202833862875) (lf 3211591)) (node (lf 14295670933) (lf 1630279) (lf 60480052314150) (lf 15301640227)) (node (lf 6641602578041397330052) (lf 16040730831) (lf 62129789829200) (lf 139653010145376)) (node (lf 1925307) (lf 9003002018649834291348) (lf 69827176415294) (lf 1925307)))) (node (node (node (lf 1161947396767268868) (lf 12819226767) (lf 1794139) (lf 3318163)) (node (lf 918828891648401540) (lf 16845889723) (lf 53332555735073) (lf 3162467)) (node (lf 12550627475) (lf 43985163288584) (lf 131957033566376) (lf 12215287862)) (node (lf 127005875364007) (lf 7583965201) (lf 2023669) (lf 127005875364007))) (node (node (lf 4630683653) (lf 132503030849681) (lf 6241869909) (lf 3293467)) (node (lf 792713258540826760) (lf 17114325167) (lf 1859683) (lf 9663963152)) (node (lf 14899724442) (lf 1679437) (lf 1067481769849749676) (lf 15772074038)) (node (lf 92919941079177) (lf 5839167571) (lf 16443547861) (lf 92919941079177))) (node (node (lf 4764917767) (lf 12550824083) (lf 69825498701915) (lf 3162411)) (node (lf 151734014066692) (lf 5704818693) (lf 9003074085041039229124) (lf 1474595)) (node (lf 1315073083908046852) (lf 1695823) (lf 140203907735759) (lf 131955623329876)) (node (lf 8560081976655523119240) (lf 46734747664404) (lf 16846119099) (lf 8560081976655523119240))) (node (node (lf 92918464454791) (lf 34088551759894) (lf 15101321431) (lf 3195211)) (node (lf 47832446984211) (lf 5839052807) (lf 135805324288199) (lf 1925283)) (node (lf 1368103) (lf 13893165199) (lf 141303419314385) (lf 139653278580836)) (node (lf 11611185293) (lf 51682885648454) (lf 9445881521099734106334) (lf 11611185293)))) (node (node (node (lf 1597573) (lf 1450033) (lf 8255168603) (lf 3211529)) (node (lf 11745239183) (lf 1564735) (lf 53332488618016) (lf 3178861)) (node (lf 14832279693) (lf 647245) (lf 2056427) (lf 15033860192)) (node (lf 8486322024707362447522) (lf 123709085573265) (lf 2007219) (lf 8486322024707362447522))) (node (node (lf 13221568645) (lf 132503030800529) (lf 6241820749) (lf 3326241)) (node (lf 936845489248239752) (lf 4228259873) (lf 1876069) (lf 100065222246416)) (node (lf 158336117121040) (lf 6241755205) (lf 62129856897071) (lf 14362894422)) (node (lf 101716168335497) (lf 5839151123) (lf 17114783959) (lf 101716168335497))) (node (node (lf 13355786375) (lf 1098979476296319140) (lf 69825364451415) (lf 3309867)) (node (lf 12147925139) (lf 55531042021381) (lf 9003074083391570215076) (lf 1597475)) (node (lf 125905692598437) (lf 6375989319) (lf 131407143362735) (lf 126458199326806)) (node (lf 19998818338) (lf 121510599237829) (lf 1007709) (lf 19998818338))) (node (node (lf 11342520453) (lf 9076653869361651925158) (lf 140202699612375) (lf 3342667)) (node (lf 12416360585) (lf 12027736550504854511622) (lf 9076870068535266394278) (lf 17046986878)) (node (lf 30239321546759) (lf 8781650092566125265038) (lf 9445818464107210014896) (lf 16108052592)) (node (lf 3288719399) (lf 122610110881991) (lf 9445881518900173848766) (lf 3288719399)))) (node (node (node (lf 1335443) (lf 7583703087) (lf 14832853147) (lf 3277077)) (node (lf 13892968591) (lf 69823216672815) (lf 141302345474257) (lf 3211631)) (node (lf 14765211788) (lf 1679555) (lf 7584194637) (lf 16107602032)) (node (lf 22542605918217) (lf 132505178579089) (lf 2023603) (lf 22542605918217))) (node (node (lf 13221666949) (lf 1466419) (lf 14832853205) (lf 3260709)) (node (lf 3422724115) (lf 1630403) (lf 59380406698052) (lf 123154966773776)) (node (lf 417827) (lf 14832771277) (lf 69826438291503) (lf 1925315)) (node (lf 101716168319113) (lf 14698602707) (lf 16577650871) (lf 101716168319113))) (node (node (lf 891803995215036551) (lf 1098979476296204436) (lf 12913288357932669026382) (lf 3350935)) (node (lf 1482901) (lf 125907840311429) (lf 61029808136231) (lf 14362001443)) (node (lf 99517413499013) (lf 7449731087) (lf 9372022478413690945710) (lf 125359358771296)) (node (lf 1925293) (lf 8117540287063797563540) (lf 69827243532351) (lf 1925293))) (node (node (lf 95117487743109) (lf 1107989974220161190) (lf 14967038159) (lf 3178845)) (node (lf 14496727176) (lf 127008023044231) (lf 9076870067985174806694) (lf 116559507521576)) (node (lf 88858040197222780681601030) (lf 62128917192783) (lf 9445818463007429755056) (lf 88858040197222780681601030)) (node (lf 7449468967) (lf 1108004270019068102) (lf 17249059040) (lf 7449468967))))) (node (node (node (node (lf 155655) (lf 12819226791) (lf 15101272279) (lf 3227907)) (node (lf 13758472325) (lf 101717040857256) (lf 53332690051153) (lf 3293535)) (node (lf 1269907) (lf 5436399625) (lf 131957033582820) (lf 15771959336)) (node (lf 100616656707719) (lf 53331750395921) (lf 811059) (lf 100616656707719))) (node (node (lf 2483101701) (lf 7583703057) (lf 1810525) (lf 3277079)) (node (lf 114908697059465) (lf 12819292335) (lf 1153045214564942032) (lf 3252619)) (node (lf 14966841487) (lf 1794243) (lf 132507057627309) (lf 123157516910646)) (node (lf 26391030841352) (lf 1080987069898670224) (lf 1859763) (lf 26391030841352))) (node (node (lf 2617319431) (lf 12148170899) (lf 1008927827197329612) (lf 3260711)) (node (lf 14161240211) (lf 6778626117) (lf 125909316706469) (lf 139647641436176)) (node (lf 1859747) (lf 15906611405) (lf 140203907735783) (lf 125358553464916)) (node (lf 128104984289417) (lf 51132995510293) (lf 8523833435) (lf 128104984289417))) (node (node (lf 2751602697) (lf 34088551858214) (lf 15101321435) (lf 3227975)) (node (lf 12147925125) (lf 5839118407) (lf 135805726957799) (lf 15302156388)) (node (lf 8412526040113757855906) (lf 14027448463) (lf 62129789829168) (lf 126459138850916)) (node (lf 1053944579064430754) (lf 1761367) (lf 69826371108926) (lf 1053944579064430754)))) (node (node (node (lf 1106053) (lf 16040583343) (lf 6376104027) (lf 3326211)) (node (lf 1215997189231337478) (lf 12550824091) (lf 53332622934096) (lf 3228003)) (node (lf 10403094669) (lf 4698177544) (lf 1941739) (lf 1597620)) (node (lf 127005338427527) (lf 62128917192721) (lf 2056437) (lf 127005338427527))) (node (node (lf 4630814725) (lf 97318390276241) (lf 53332555767885) (lf 3211553)) (node (lf 936828446616682632) (lf 1144019321196298414) (lf 6913040483) (lf 10939924496)) (node (lf 122058542629006) (lf 5436448837) (lf 1957999) (lf 131953610063926)) (node (lf 101716705222823) (lf 6107603027) (lf 16443547829) (lf 101716705222823))) (node (node (lf 4765048839) (lf 101716973740197) (lf 53332690001999) (lf 3195179)) (node (lf 1220755) (lf 6778560517) (lf 9003074085041039229092) (lf 1474723)) (node (lf 1315106069256880132) (lf 5436465223) (lf 140203907735727) (lf 139652204838996)) (node (lf 8560118005452542083208) (lf 50583239688212) (lf 1144052309766652090) (lf 8560118005452542083208))) (node (node (lf 11342520455) (lf 105015777091763) (lf 140202833862863) (lf 3244363)) (node (lf 47832446984199) (lf 6912794631) (lf 128108608413863) (lf 16107044899)) (node (lf 30239724216359) (lf 16040845519) (lf 141303419314353) (lf 15772467302)) (node (lf 15906218149) (lf 51682885648406) (lf 9445881521099734106302) (lf 15906218149)))) (node (node (node (lf 1204359) (lf 3288719401) (lf 4501428942933745877018) (lf 3211535)) (node (lf 13892722831) (lf 4228309039) (lf 141302345490649) (lf 3244397)) (node (lf 10335977612) (lf 745549) (lf 1941613) (lf 15302295652)) (node (lf 8486285992611741450374) (lf 132505178595473) (lf 2056439) (lf 8486285992611741450374))) (node (node (lf 11074117765) (lf 797232803100295312) (lf 12839366271999406669900) (lf 3178789)) (node (lf 1204243) (lf 401441) (lf 59930162520133) (lf 13087408144)) (node (lf 1335331) (lf 7315497029) (lf 69826572574799) (lf 15033983072)) (node (lf 101716705222821) (lf 14430150867) (lf 17114783927) (lf 101716705222821))) (node (node (lf 11208351879) (lf 1098979476296319124) (lf 69825364418639) (lf 3326251)) (node (lf 14295408787) (lf 11953940565911115702276) (lf 9003074085041038983332) (lf 1597603)) (node (lf 99517145063557) (lf 7449731143) (lf 140203773255855) (lf 15772336214)) (node (lf 1433773) (lf 119311307415701) (lf 893021) (lf 1433773))) (node (node (lf 11342585993) (lf 1107989974287311026) (lf 14967070935) (lf 3178833)) (node (lf 14564139157) (lf 127008023109831) (lf 8781695141208057757862) (lf 12080971816)) (node (lf 56628540153895) (lf 1712209) (lf 8892402629997261095088) (lf 17047576702)) (node (lf 4228259887) (lf 9076798002144061571270) (lf 9408965512754617893054) (lf 4228259887)))) (node (node (node (lf 1597587) (lf 62125695688721) (lf 16846151899) (lf 3293461)) (node (lf 927837190414786694) (lf 1432213954964668462) (lf 141302345441489) (lf 3244399)) (node (lf 14765162636) (lf 1925325) (lf 7315693645) (lf 17047126142)) (node (lf 26940786663433) (lf 132506252353681) (lf 2056419) (lf 26940786663433))) (node (node (lf 13221798021) (lf 3691405331) (lf 123709890928845) (lf 3309861)) (node (lf 5570207763) (lf 1728707) (lf 59380406698020) (lf 125353990062096)) (node (lf 811043) (lf 15906513101) (lf 13503584177088541540398) (lf 16107724912)) (node (lf 128105521160357) (lf 14430134419) (lf 1144050110474928310) (lf 128105521160357))) (node (node (lf 1122313) (lf 1499191) (lf 12913288357932668993614) (lf 3178821)) (node (lf 1745045) (lf 125908377182341) (lf 60480052543558) (lf 14362632278)) (node (lf 125906229502117) (lf 4058707078566841466894) (lf 1974385) (lf 126458870415456)) (node (lf 1433763) (lf 9003002018649834406036) (lf 69826438225983) (lf 1433763))) (node (node (lf 112709673787525) (lf 101717107974313) (lf 17114587351) (lf 3342685)) (node (lf 14497022100) (lf 963883583311200390) (lf 132506789404901) (lf 117659019165736)) (node (lf 88859811084653856798556166) (lf 53331750412305) (lf 1007715) (lf 88859811084653856798556166)) (node (lf 7449600047) (lf 1108007568621101254) (lf 17248944352) (lf 7449600047))))) (node (node (node (node (lf 286727) (lf 11745419407) (lf 15101272277) (lf 3252619)) (node (lf 112711552835717) (lf 12819325107) (lf 53332690051105) (lf 3318163)) (node (lf 1532059) (lf 5436383241) (lf 128108541542568) (lf 131952670539816)) (node (lf 127005875314855) (lf 7584096337) (lf 679987) (lf 127005875314855))) (node (node (lf 4630585349) (lf 97318524493969) (lf 53332555817045) (lf 3293463)) (node (lf 97316510998665) (lf 140200551833775) (lf 1153045214564909264) (lf 3187075)) (node (lf 12751945870) (lf 1925339) (lf 130307497500845) (lf 125356540198966)) (node (lf 26391030824968) (lf 1080987069898653840) (lf 1728691) (lf 26391030824968))) (node (node (lf 4764803079) (lf 12550856883) (lf 1826911) (lf 3309863)) (node (lf 945853788618653843) (lf 5167947781) (lf 128108474179749) (lf 11274616867)) (node (lf 1351717) (lf 14832738445) (lf 132507192058063) (lf 126458065109076)) (node (lf 128105521160329) (lf 50583239802948) (lf 17114816731) (lf 128105521160329))) (node (node (lf 9740061023700435124228) (lf 34088551858198) (lf 123710025162959) (lf 3342663)) (node (lf 14295408773) (lf 6912860231) (lf 131407277777095) (lf 15435874339)) (node (lf 8412490009117514285188) (lf 14966972615) (lf 62129789599792) (lf 15772450916)) (node (lf 11879686309) (lf 52232641470487) (lf 141304358756543) (lf 11879686309)))) (node (node (node (lf 1204357) (lf 16040452239) (lf 8255152219) (lf 3350935)) (node (lf 9731956871) (lf 16845856923) (lf 53332622934048) (lf 3309923)) (node (lf 14832328853) (lf 5369282568) (lf 1958123) (lf 14228553812)) (node (lf 127005875298439) (lf 101553901350691461298487312) (lf 2007267) (lf 127005875298439))) (node (node (lf 10000343173) (lf 132503030833321) (lf 6510321749) (lf 3244321)) (node (lf 936845489248256140) (lf 516145) (lf 1594330349893869602) (lf 92368640737296)) (node (lf 14899724430) (lf 6241787981) (lf 69826572574823) (lf 139650191573046)) (node (lf 97318121824393) (lf 5704933395) (lf 16443416757) (lf 97318121824393))) (node (node (lf 9597689991) (lf 101716973625493) (lf 69825498701911) (lf 3244331)) (node (lf 12147925139) (lf 55531042086981) (lf 8707908163813707907236) (lf 12214255651)) (node (lf 99517413531813) (lf 6376005711) (lf 140203773452495) (lf 123159664394326)) (node (lf 8560118009301034123400) (lf 119311307530437) (lf 8255283293) (lf 8560118009301034123400))) (node (node (lf 9731907717) (lf 105015777091751) (lf 15101321423) (lf 3260747)) (node (lf 1252030384766599174) (lf 56630687948871) (lf 131407143297191) (lf 16107462768)) (node (lf 25841275035655) (lf 14966972559) (lf 132506789224625) (lf 131956831289446)) (node (lf 15906218125) (lf 47834259308566) (lf 9445881521099733975230) (lf 15906218125)))) (node (node (node (lf 1335431) (lf 62125695688745) (lf 14967087323) (lf 3178773)) (node (lf 11745222791) (lf 8523341879) (lf 123709890961617) (lf 3309933)) (node (lf 120956615032972) (lf 181425459019852) (lf 7584194661) (lf 15436513382)) (node (lf 1384489) (lf 132506252353741) (lf 2023651) (lf 1384489))) (node (node (lf 13221601413) (lf 1080961229026328744) (lf 123709890978005) (lf 3195173)) (node (lf 1543675923) (lf 4161142816) (lf 59930162520101) (lf 116557896908816)) (node (lf 303139) (lf 7315628109) (lf 69826572574767) (lf 15302418532)) (node (lf 97318121808009) (lf 14698586323) (lf 16577781975) (lf 97318121808009))) (node (node (lf 13355835527) (lf 9002839869819446395028) (lf 105785658228184424664186958) (lf 3277107)) (node (lf 117110136283283) (lf 125908377247941) (lf 1892455) (lf 14227767331)) (node (lf 125906229469349) (lf 5302181903) (lf 8855513644349823500462) (lf 131955757547606)) (node (lf 1417379) (lf 134705007206597) (lf 8188166236) (lf 1417379))) (node (node (lf 756683911430455428) (lf 1107986675685277862) (lf 17114587355) (lf 3211601)) (node (lf 14564139145) (lf 118211393151111) (lf 9076843046387410583718) (lf 100066832859176)) (node (lf 56628540203047) (lf 6510223439) (lf 9445818464107209818288) (lf 139654083887216)) (node (lf 7449485359) (lf 999917878962176198) (lf 141304358904033) (lf 7449485359)))) (node (node (node (lf 873787397950718084) (lf 3288670225) (lf 14967070875) (lf 3326229)) (node (lf 1187857) (lf 12819325111) (lf 9445746397716005191888) (lf 3285391)) (node (lf 12819062927) (lf 1695939) (lf 1639371844329701452) (lf 13087719478)) (node (lf 26940786647049) (lf 1080987069898670284) (lf 2056403) (lf 26940786647049))) (node (node (lf 7231862348606289805445) (lf 1378131176212152338) (lf 15101305045) (lf 3326245)) (node (lf 3422740499) (lf 1859779) (lf 55531914428452) (lf 126453501706256)) (node (lf 1351843) (lf 14832738501) (lf 13503521126143398363182) (lf 17047249022)) (node (lf 128104447385737) (lf 14698569875) (lf 2056315) (lf 128104447385737))) (node (node (lf 2751537159) (lf 34638307680279) (lf 12913288357382577635406) (lf 3227973)) (node (lf 12147925125) (lf 954875284410613892) (lf 60480052543526) (lf 15033172003)) (node (lf 125905692565637) (lf 14027448519) (lf 62129856946257) (lf 15772418144)) (node (lf 1532079) (lf 9002984002601856041108) (lf 69827176546398) (lf 1532079))) (node (node (lf 11611021453) (lf 12416639157) (lf 17114587343) (lf 3211615)) (node (lf 14497022088) (lf 1035941177349128326) (lf 128108608659625) (lf 123156577386536)) (node (lf 88859811120685952352403462) (lf 6510223437) (lf 1007699) (lf 88859811120685952352403462)) (node (lf 4058562945784431820814) (lf 1108007568553951430) (lf 3162371) (lf 4058562945784431820814))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9e23bcc2e907d5 0x96a138c2710b36 0x56c128c2510b26 0x90413a425b81ca) (w 0x3940aa825084f3 0x1df62e085e28ef7 0x4523bfc3ab07d9 0x15fc1e3478183d6)) (q (w 0x15fc2f147838bae 0x1e1e1a1808a8f0b 0x1e262d9847907e9 0x1e2e270858504d1) (w 0x13523c6c2e907e1 0x272267c4cf0b1e 0x169427944d5841e 0x14bc2f0478f8b36))) (q (q (w 0x16642cf85ea8f23 0x1e562c082668f27 0x119419447978bc6 0x161c1f6479988de) (w 0xf8c2c883da8f37 0x92c12482ac87b7 0x1e761d583c887c7 0xff23cfc5b307f1)) (q (w 0x19121fbc3f70b32 0x12b426e43fd8d3e 0x1e8607183dc8c8b 0x1bfa3d1c6a90cd5) (w 0x7923d2c6fb080e 0xaa413847a78556 0x1eae2c184be8f53 0x1eb62da82a904e9)))) (q (q (q (w 0xfe23d7c5c10bbd 0x15fc2ef47b188d6 0x17042f047b387d6 0x1ede2d787a08f6b) (w 0x53c0ab876703c9 0xa5c2f147b9827e 0x1ef631080ee8f77 0x3c23dfc59b04a9)) (q (w 0x36c07c47c18c42 0x1f1614982b68f87 0x189a3e3c47d07ed 0x1a1c338460b8c16) (w 0x189e0e983170ca6 0x35c3e4c24504a9 0xd5c1ad87b28f97 0xd6e0a7825086af))) (q (q (w 0x19560e9860f0ca9 0x9d23d9c3b507b9 0x1e141f547cd8b6a 0x1f460c282708f9f) (w 0x1e7a3e9c3ab0795 0xa0c38847d588fa 0x1a9431147d78dfa 0x36c06e870e8c47)) (q (w 0x1bd4140870a8fb3 0xa0c13f86f68fb7 0x183c31447db8fb6 0x1f760f381e48c53) (w 0x31a3efc297056d 0x1f8e12487e1820a 0xa840f247e581aa 0x1f9e25684be8543))))) (q (q (q (q (w 0x9da3f4c5c50bc5 0x9da3f5c5990b4e 0x194c0e947ed8b6a 0x1fbe29785e48ca7) (w 0xca23f8c3690ab5 0x12a41b38417067e 0x16ec13b47f3894e 0x5040a186d10feb)) (q (w 0x1fe614b82648fef 0x12023fdc10d0155 0x49c1b387fd883e 0x172c2d447ff825e) (w 0xc5c3d1869a9003 0x682402c53f1007 0x16043dd4807828e 0x202e22788098ff2))) (q (q (w 0x193c406c6a50c09 0x7b4294480f8016 0x19b2408c4cb09a2 0x203618b800b101a) (w 0x2042409c5a10be9 0x1a94336481585ba 0x206622783ea902f 0xab240dc1310925)) (q (w 0x207609781290512 0x31a306c60f0c19 0x160c25d460f848a 0x90412a481f878e) (w 0x208e12385a89043 0x7923e4c0d30f91 0xeac1f54825848e 0xf2405c8102904f)))) (q (q (q (w 0x40e2e085d68173 0x1cb2414c5830795 0x124a415c7270a2e 0x1494194482d870e) (w 0xaec2bc857306be 0x15e40f485708a4b 0x20c62b8852b105f 0x20ce10081ad0321)) (q (w 0xf1a41ac5c903c9 0x14542eb48378592 0x181c302800a9073 0x15e419e852a8c0b) (w 0x41c09546078ae6 0x20061dd88009077 0x1a8a41ec2c90e29 0xb24393483f8caa))) (q (q (w 0x210e19a85d69083 0x9d2422c213056d 0x20960a0818b104a 0x16a2423c24104a5) (w 0x79441282470516 0x792424c18b0282 0xa4c2f0484b8306 0x213e1c3830e909b)) (q (w 0x211a407c80f03a5 0xe24249484782ba 0x214e1c3830890a3 0x992327c64f03a5) (w 0x15f425d48558b0a 0x19b6336831690af 0x108a42cc2c90611 0x216e2e384770212)))))) (q (q (q (q (q (w 0x96242ec0790239 0x16042f1485f8476 0x218e21683c690c3 0x17fe30085ff0015) (w 0x1342300c5131069 0x5044194835900e 0x7f441f853e9067 0x9a241fc5df0bc6)) (q (w 0xb7426848658b0e 0x21a628b85d690cf 0x462435c2a90be9 0x1fc057486d820a) (w 0x21c611880ae90df 0x16a2439c2dd07b5 0x1f9243ac3b90492 0xa8c2fa47e58772))) (q (q (w 0x2c4040839e90ef 0x1bc05648798156 0x21f603a80b090f7 0xc3a43fc1090231) (w 0xed41fc488180ba 0xa3c14685a89107 0xc5c3d1867e851b 0x21ea3d1c45f051f)) (q (w 0x172443b488580f2 0x221e103809c90ef 0x133243ec23310f9 0xf6a444c4d10682) (w 0xd7c250488b8582 0x223e1da83de911b 0x22462bc833d0ae5 0x224e1f7858309b9)))) (q (q (q (w 0x177a44ac0930161 0x1fc08e48978a5e 0x226e2a881e49133 0xfd244ec46707e9) (w 0xfea44fc3bb08c2 0x13a42bd48a1877a 0xb0426948a38aee 0x229e25684de914b)) (q (w 0x942454c05904ed 0xda42ac48ab828e 0x22be0f5811c915b 0x22c629c853b0c4d) (w 0x13ca459c58309c1 0x8140ca48b58962 0xfec13b82751152 0x22e629684e2916f))) (q (q (w 0x1e6245dc57d09b9 0x129a3ccc70d0e32 0x11ac25348bd8722 0x22de3fb88b6917f) (w 0x23061c88467094d 0x1df2461c2e309f5 0x145c26048c58526 0xfec2768276918f)) (q (w 0x3fc01780fc9193 0x233606d82509197 0x194467c38b0621 0x234e049821091a3) (w 0x12b446ac2e909c1 0x236645983ee91af 0xa4246dc2e309c1 0x100444148dd820e))))) (q (q (q (q (w 0xbc018825091bf 0x238e06488aa91c3 0x22ce17488b307d5 0x1f72472c2e907dd) (w 0x14c27b47dd8406 0x23a604b812e91cf 0x1eba475c0e307bd 0x13ec28448ed8a5e)) (q (w 0x13ec2ce85ec91df 0x16dc27d48f18b62 0x16bc1da88ea91e7 0x1836306800a91eb) (w 0xfda47bc5b109e5 0x7a426948f988d2 0x23f6032831091f7 0x9da47fc38b0ad1))) (q (q (w 0xba42714901831e 0x2416049812e9207 0x95a150c2a70541 0x17b2153c5ad02c2) (w 0x9da483c2930a5a 0x24261208279040a 0x1e7a485c5b904f1 0x81c097490d88d2)) (q (w 0x9e2487c2a504e2 0xe7405949118542 0x245601a811c9227 0x8da48bc4ad09c1) (w 0x16d4488491983ce 0x14402a80aa9223 0x24762df85a89237 0x247e174852f09c5)))) (q (q (q (w 0x13c23fbc25d0fed 0xcc1ef49218962 0x17bc2a686009247 0xa4c2f749258be6) (w 0x249e2c085bf04ce 0x205e18b88170cbd 0x2492494c2410f59 0x16c42a288770f4e)) (q (w 0x24962ce84d28f4f 0x18040f282a30bdd 0x17c42ca85f29257 0xd40f581668be3) (w 0x13561b884d48be7 0x221a3c3c0370f0d 0x4fc2f9488780aa 0x64e0a081928be7))) (q (q (w 0x156a2e6c5130b99 0x143c2ab455b8a1e 0xbfe15d82fe8aaf 0xf0217ec2bb05f9) (w 0xae416f43c1857a 0xb8615c82e085bf 0x6520c8c1410321 0x143c2ac41958282)) (q (w 0x14a628685288ab3 0x59a295c50d0a55 0x4fc0b14167827e 0x5a609f816882c7) (w 0x1fc20b2c13f02c9 0x9fc49447f18a1e 0x23d620188f49253 0x22b23eec13f0fb9))))))) (q (q (q (q (q (q (w 0x4e40bd48ad8a1e 0x5fe09c817e82f7 0x8fa0bec13902f9 0x4dc0a5423f8276) (w 0x53609b814c8297 0x23aa433c5ab10cd 0xae43f948eb8b5e 0x20962dc88248fe7)) (q (w 0xd5a292c1db0a49 0x16ac40a435788aa 0x23262db88c8902b 0x22da424c5b91091) (w 0x182400548b784ba 0x2e301800a8c13 0x74a301c64b03a5 0x19440e9464b8c9a))) (q (q (w 0x8fe32b823e83a7 0xc5a326c669062d 0x19bc18b46518cd6 0x19a633883168caf) (w 0x12ba18bc673062d 0x1a44257466b8d1a 0x19c634784ae8cdf 0x180a257c68b095d)) (q (w 0x1a9c32646038d4e 0x12be35384ae8c9b 0x2a31bc6a90c6d 0x1aa4325400b8d52) (w 0x194635486508c97 0x18e230cc6a50c31 0x1a9432146398d4a 0x197e352865e8c87)))) (q (q (q (w 0x19aa332c6a50cc9 0x1a7c31d466b8d4a 0x74e34f81d28c77 0x187232bc69f0cad) (w 0x1a1c315461d8d0e 0x18c634386308c57 0x19e2330c6870cc1 0x1a1c34246738d0e)) (q (w 0x182634386088cf3 0x18fa334c6870cd1 0x196c324463f8cb6 0x187e32d861e8c93) (w 0x7a319c65b0c65 0xc7c00f465b8e76 0xaf615e801e863f 0x7a15cc2b9003d))) (q (q (w 0xaec00f46858da6 0xafe15f801e8577 0x7a18dc31b003d 0x1be400f4325864a) (w 0x1a2e39b801e8d0f 0x7a346c731003d 0x1cf400f468f8e7e 0x1a7e399801e8d23)) (q (w 0x7a352c71f003d 0x1cd400f46a78e72 0x1b4e386801e8d53 0xca200fc6b5003d) (w 0x1b54194401d803a 0x4e00983288d6b 0x1ad200cc0190651 0x1bac32d43298dd6))))) (q (q (q (q (w 0x1a1609a86848cb7 0x19ba15fc145057d 0x4f4338466f827a 0x12be09e84ae8ce3) (w 0x1a1a335c13d0cd5 0x1b9434546878d92 0x1a3636c868c8d17 0x1a42347c6f30d1d)) (q (w 0x1b7434f46918dde 0x1a9636886a48d3f 0x1aa2353c6e90d4d 0x1b3436946a98dc2) (w 0x7e356801e8d6b 0x22da356c82504e1 0x145426946d38b76 0x1be62dc84f68dab))) (q (q (w 0xe5c2b8470d830e 0x11b400c471f8a42 0x91412b473188c6 0x384343473382ae) (w 0x145c47f473581a2 0xba438b4737844a 0xecc17586048e73 0x1c5a39dc3ed07e2)) (q (w 0x1daa39ec71b0a5e 0x89415b473f8592 0x1fac0c282bc904b 0x11b41c8849e916f) (w 0x1edc1dc82b8893f 0x61c279492d87b6 0x24c616083e0925f 0x24ce101820b0155)))) (q (q (q (w 0x47249ac03904a5 0x175a49bc2510be6 0x24ee25e89398afa 0x20361d783ad1019) (w 0x12fa49ec3870621 0x3242c18251028e 0x137a49fc3cd078e 0x112c3f4494182ea)) (q (w 0xdec1c183168fd3 0x250e0ba88a68707 0x10524a2c24311b9 0x4dc0d040b98172) (w 0xef406344158272 0x34c0828947848a 0x252e02082be9293 0xf1a4a6c23d04cd))) (q (q (w 0x112c247494f884e 0x161c1334427884e 0x254e23e85f492a3 0x178a4aac08f025d) (w 0x5d42704957888e 0x256e03c80b292b3 0x9a24aec58104c9 0x64347495f82e6)) (q (w 0xf224b0c7750026 0x14542b14963884a 0x259e03f80aa92cb 0xd642b14969811e) (w 0x25b628b84ba92d7 0x25be28b842f1275 0x20b24b8c3870acd 0xdc170482d885e)))))) (q (q (q (q (q (w 0xf844bac34312e7 0x25de2d780e9023a 0x17824bcc47b07ed 0x68a4bdc1f503ee) (w 0x25744bd497d828e 0x13024aec1f503e6 0x193433a497f8056 0x234e15288d28ceb)) (q (w 0x138242fc14710bd 0x7cc13549818b0a 0x4ec3fc498383ea 0xb3c40f49858272) (w 0x215c2eb42cf8a3a 0x13824c3c51d065a 0x7cc45349898096 0x12b425e498b83ee))) (q (q (w 0xd4c1ac84dc931b 0x26260248988931f 0x15e24c8c29304c9 0x12b425d49938a8a) (w 0x25fe0a4897e932b 0xcde19983370981 0x17c24cbc5bb04f5 0xd442ef49998a8a)) (q (w 0x16224cdc4510922 0x1cba25bc5cf096e 0xddc18745cf88fa 0x267e01e82b8933b) (w 0xc424d0c5d50981 0xa40d149a38712 0x7400c868a934b 0x15142fe49a78026)))) (q (q (q (w 0x6924d4c5ef0bea 0x3a41f049ab82d6 0x267e09f899e935b 0xfe24d7c44707ed) (w 0xcc440f49b18b4e 0xb8c4d749b3865a 0x26d62df85f4935f 0x2ba4dbc4510bc5)) (q (w 0x21324dcc095072a 0xbd41b9484d8a5a 0x11ec04a83950a8e 0xcb419887829377) (w 0x19a434b851e937b 0x2706351853e937f 0x15ea332c6650cd9 0x10bc24749c38a2a))) (q (q (w 0x271e10a8652938b 0x13ca4e4c299056d 0x1a7a4e5c5490316 0x1d5400e80130032) (w 0x273e32c829c939b 0x68a4e8c59d0be9 0xeb41e349d382d6 0x275e166830c93ab)) (q (w 0x13824e9c14713a5 0x5d4256894306aa 0x276e17183f693b3 0xf741ef833f05c1) (w 0x277e00780d713bb 0x278604a83950159 0x267a4f1c2c10619 0x167427849e58032))))) (q (q (q (q (w 0x236c1ff49e78bd6 0x1144225866891b7 0x1144225866c93d3 0x253e1d6894e93d7) (w 0x25863ba801d12c1 0x15a24f6c47d0e99 0xda42fa49ef8a2e 0x27ce1af839e93e3)) (q (w 0x12421c2c3850925 0x17ac3ba49f58712 0x4fc12949f78a26 0x143c4fb49f98286) (w 0x27ee2d0825693ef 0x27f62178517103d 0x27fe12c85f30229 0x1e5a500c5c30bad))) (q (q (w 0x35c1ef4797852e 0x24d649a82549407 0x51c502c1750341 0x28261068556940f) (w 0x20c2505c3bd0579 0x20408e48318a96 0x8ac04980ae941b 0x153415585ec941f)) (q (w 0x284e07482549423 0xddc18483530921 0x285e4c182b6942b 0x12ea4c5c98b056d) (w 0x124250cc2c50a3a 0x1740e54a1b931e 0xa540bb8264943b 0x28860bc8268943f)))) (q (q (q (w 0x288e1a8834d09b9 0xb8c1844a1b9436 0x139c1b482fe944b 0x28a606d8254944f) (w 0x4ac094820b0139 0x28ae28b85648417 0x24fa516c22511fd 0xba43814a2f8592)) (q (w 0x24062dc89009463 0x1ec2519c2c90619 0x145426747b1880a 0x239e02888e6946b) (w 0x124a51bc521099d 0xd9c17f438d871a 0x1a1a51cc3fb07f2 0xba41844a3b80de))) (q (q (w 0x135626a85f4947b 0xf8251fc07f0165 0x168426a4a41876e 0x220644080f889ab) (w 0x290e291815d0999 0x1a1a522c3870919 0x1332523c0cd01b2 0x187c18b4a498962)) (q (w 0x3e2526c3771497 0x2aa527c0d900de 0x29460c880930402 0x15da529c16b11ad) (w 0xd7252ac51506ea 0x14d4172835786ae 0x295e16484be86bb 0x65252cc4010f65)))))))) (q (q (q (q (q (q (q (w 0xb241e64a5b8402 0x297e224848e94bb 0x298620684110791 0x298e09c813b04c9) (w 0x17c2532c5c10b11 0x83c0974a678a9a 0x101c3db4a698be2 0x29ae1ce84a48f6f)) (q (w 0x942536c09b025d 0x29c61418a6f82ae 0x29ce2d885450bd5 0x29d61da84030fa9) (w 0x29de1ee858b0f61 0x13ca446c4671119 0x11b42f84a798352 0xd940974a7b8a96))) (q (q (w 0x1cce2d6873294fb 0x13ea53fc5b707f5 0x11c42f84a818a9e 0xfe41b383fa9507) (w 0x2a1e03a80f8950b 0x2a261ee833f07bd 0x1eea545c21f056d 0x10f41ed4a8d8b82)) (q (w 0x2a4617b83f6951f 0x1342549c5d10975 0x28242f74a9585be 0x113c5464a098bd6) (w 0x2a6606e80fa952f 0x1ed254dc3750919 0x11c42524a9d8a5e 0x251e0678946953f)))) (q (q (q (w 0x14a2550c3b907b9 0x12c42684aa383de 0x2a9e21f83dc954b 0x17c2554c05d01f5) (w 0x1282555c36106c6 0xe2c2b34aad8882 0xeec1fc4aaf844a 0x2ace11085669563)) (q (w 0xe6c55ac0810165 0x2ae60cb8506956f 0x13ca55dc54b0af1 0x10bc1e34abd8322) (w 0x38c20187b2957f 0x209609888248f67 0x2b061dd847507f1 0x17d2561c0dd07bd))) (q (q (w 0xaa413d4ac58f8a 0x2b260fd8540958f 0x9da565c5b510d5 0x16bc12b4acd830e) (w 0x16ec4414acf81c6 0x9042d682569107 0x55c067825695a3 0x11a42f54ad38b5a)) (q (w 0x2b5e0f5816295ab 0x191a56cc057025d 0x2b1a339c38f0ce6 0x55c5684ac78b6a) (w 0x204c5634ad184fa 0x138426e816b0a5a 0xc641c888309027 0x1e6c13448318bee))))) (q (q (q (q (w 0x4c00e868c8f37 0x251256dc7490032 0x7944a2c6010546 0x282a56ec2310456) (w 0x16dc1fb83f905f6 0x33406c868c9417 0x9a405b880e95bf 0xeac1f74ae1943e)) (q (w 0x2b962d884f095c7 0x13cc27a85b705f9 0x208e2dc882295cf 0x2ba62a285b109f1) (w 0x58a575c29b0c4d 0x7ec0bd4aed807a 0x1c32577c4dd09c2 0x35c3074af18962))) (q (q (w 0x3441ef4af38772 0x2bde20480fc95eb 0xfda57cc3010919 0x149c2694afb880a) (w 0x2bc627f8af095fb 0x2bfe10783710aad 0x3b4134804d07dd 0x2c0e07286849603)) (q (w 0x235609e813911a9 0x2c1613f80db1041 0x2c12369c8c90da5 0x16bc50948c98b5a) (w 0x284c16486d69427 0x9fc46486e3097e 0x1b8e120813d026e 0x2bea464c2210829)))) (q (q (q (w 0x1f143e64b0588d2 0x2c262c880c6960f 0x9c2581c0cf1605 0x22d20c0c181054a) (w 0x2c0c07e48b58316 0xc22581c0ff00da 0xa5c3c84b0b866a 0x2c3e1a082de961b)) (q (w 0x2c462fa859f07fd 0x4f409d83ab0b11 0x170422785de9627 0x2c5e217879c962b) (w 0x2c6606480e30dae 0x1b5c1dc81050c1d 0x1cc036842f0d0a 0x4c41c480f90926))) (q (q (w 0x1aae1418a870d56 0x1aac36382af0829 0x1b8c3678a631632 0x1aae1418a86882b) (w 0x3e4039806d0d09 0x16c42f746858506 0x1bb446a85f70dce 0xa4c58985bf1192)) (q (w 0x2614378847114c6 0x105436f86e30d9e 0x1b1c08286849627 0xa4c238812b1626) (w 0x1b3c4c28a630de2 0x36c20a86df0dc6 0x101c1418b028d0b 0x105436f86850dae)))))) (q (q (q (q (q (w 0x17dc4cc86e68d0b 0xa4c37688d508e2 0x261453188c90de2 0x1b8c36786850d8e) (w 0x1bc220ac4150dbe 0x1b3c2238469151a 0x1a1620a86db0dc6 0xb8c2d9847d1621)) (q (w 0x138437882930a5a 0x1b9c4c28a6309be 0x1b8c367813d0272 0x117a373c4150db6) (w 0xac42478493069e 0x26a42df8589075a 0x18a436b8689085e 0xa4c0788a7508fa))) (q (q (w 0x26141348a630de2 0x1c09d81390dbe 0x1b8c367813d0012 0x105436d86e70b6e) (w 0x1b1c02e81a2800f 0x232c06f828301f6 0x4dc09a81391416 0x105436d84050dce)) (q (w 0x2b9a003c0070d0a 0xbf2004c4f506be 0x4de279813586d2 0x1b2a09cc06d01f1) (w 0xf9457b4007800e 0x11c4251413b8786 0x10561138894827b 0x22d2342c3610951)))) (q (q (q (w 0xcbc2b446898b72 0x1b2e01e82de8d8f 0x25d2367c39d094d 0xf7408e83db0b56) (w 0x1b6e02e83108daf 0x1eca36fc3491545 0x17dc24f46e38b5e 0x1b9e2d68846893f)) (q (w 0x4e2376c28315a5 0x16bc4ef46f18502 0xb3e21982ce8f67 0x24b2418c3231061) (w 0x16ec1ff484781c6 0xd7622a835c916b 0xe92464c5b11351 0x13e21d2c3a70632))) (q (q (w 0x1bb21d3c4f50b2e 0xee43d944f5848a 0x1bb619789b289f3 0x26f23d9c32f130d) (w 0xde41ae48d58866 0x24b600e89e486bb 0x137a4bac5f714d5 0x7dc0fa885590aa)) (q (w 0xf426382e083eb 0xba426e49859512 0x24c24ccc4ad130f 0x24c61f583090752) (w 0x1b3a4d3c767134d 0xf22367c469080a 0x1140bd49a98b06 0x26ce1418a2882f7))))) (q (q (q (q (w 0x26f6328867f08b5 0x160c16285190975 0x16cc1dd83fe93bf 0x3ac11e826893cb) (w 0x10cc42183c694c7 0xf1c015880e94d7 0x150a407c0070792 0x185c0654aa383f6)) (q (w 0x2bda569c0070bfe 0xd3c1874b038506 0x532589c2e5104e 0x33c07e4b198c6a) (w 0x2c762a885f49637 0x16c427d850f1135 0x162c1408acc9137 0x7400f4b1f8b26))) (q (q (w 0x2c8636080190026 0x1232342c6850945 0x3b45694b23885e 0x11a41ff4b2581d6) (w 0x11042524b278b66 0x7ec2b34b29872e 0x1240784b2b83e6 0x13e2596c26704ca)) (q (w 0xfda399c0d70e66 0x14c1fb4b2f80b2 0x171422985de9663 0x2cd63ca85e09667) (w 0x189a4b1c9630941 0x2cde003845308aa 0x2ce61cc83930025 0x2cee2c785a307c1)))) (q (q (q (w 0x2cf6248832f091d 0x22c241fc007107d 0x1c2ff48b1800e 0x2e003800a8bff) (w 0x1832406c0071019 0x1c302460d800e 0x182600386088c0b 0x1952329c0070ca5)) (q (w 0x1c3274655800e 0x180e00386028c9f 0x74a325c0070c95 0x1c39d41d3800e) (w 0x189e00386268e77 0x2b824e3c007138d 0x1c5754ae1800e 0x2bae1bb8626800f))) (q (q (w 0x2cfe31382c50975 0x1dba5a0c0750d65 0x9da5a1c5350a72 0x13fc2794b458f1e) (w 0x15d25a3c4b1030e 0x79c2ba455b8ab6 0x17fc30841ed83da 0x2d26304863c8c23)) (q (w 0x7400980190d51 0x183418b4b4b8ebe 0xddc1728308969b 0x2d460ba88d6969f) (w 0xef45a9c5bb07f1 0x2d5e0f7811c96ab 0x2422425c1411095 0x2cc407d490984fe))))))) (q (q (q (q (q (q (w 0x193433d843496b3 0x282c17f83f696b7 0x177c1a7856296bb 0xb941f54b5f8a6a) (w 0x2c3de4b6188aa 0x273e0e989ce8f7b 0x20325b1c0b715a5 0x11243364b6586ee)) (q (w 0x7dc29f4b67889a 0x37c13f82a696d3 0xd1419e84a096d7 0x2dbe1618b4c96db) (w 0x230a566c5b91599 0x61c27d4b7182d6 0x132c36584cc96e7 0x1b2e288850d063a))) (q (q (w 0x2d1a5bac16b09f5 0x10bc1e44b778b72 0x2dee227877c96f3 0x13ec5bec05305f9) (w 0x2e06267876696ff 0x13ca497c5b9125d 0x6e453c4b8389fa 0x13c253cc5110a1e)) (q (w 0x143c5c2c4f300b2 0x22a427d4b878a22 0x2e26288850f031e 0x9542d480c30cb5) (w 0x24d62888513126a 0x9925c5c2fd09f5 0x5d40d24b8d82ea 0x111c2d985ea971f)))) (q (q (q (w 0x25c4297848d0eea 0xffa5c8c50f0a26 0x51c4524b938b22 0x2e562878a82914b) (w 0x144c1da85bb0b51 0x2e5e2d782410a22 0xb7a5ccc5b10bd9 0x16b412884d30076)) (q (w 0x2e6e288850d063a 0x2bb62668aed0995 0x16225cec66b0b11 0x36407c45db8bb6) (w 0x2e8607583ec973f 0x196a5d1c0650349 0x4ba5d2c0cf01be 0xb243b34ba780aa))) (q (q (w 0x16a42d787489753 0x144428983a90756 0xc8c1f282fc9757 0x2ebe13f8718975b) (w 0x13cc0f08b870322 0x3fa5d8c50f0a22 0x5ac5d881a500ba 0x1c14109851109e6)) (q (w 0xac5924bb18a1e 0xeac5718963078e 0x1284212843f0e92 0x1cac3aa8a8d088e) (w 0xb8c5d885b90b6e 0xe742b885f70eea 0x8d411b850f0a1a 0x20724b1c1e103b6))))) (q (q (q (q (w 0x6445468055088e 0x13c41d385b90e56 0x15c42fb87750a22 0x8dc287850d073a) (w 0x2ec60f081db046a 0xbf45d9c0571039 0xc8c0f085b90b6e 0x2ede2028754976b)) (q (w 0x12545da8b87175a 0x15c42fb8bb112c6 0x8dc286850f073a 0x258e0f081db046a) (w 0x143416082c91701 0x2eb619182fc9703 0xc243a481471701 0x15c41ba84030342))) (q (q (w 0x84c2868bad0bf6 0x76c11b89630e0a 0x7845c3816b05c6 0x2e06287851109e6) (w 0x144c17e83f310d5 0x6445c083230a1e 0x144428784f3170e 0x2b645d6486b83c2)) (q (w 0x16e42db82ad0902 0xc8c0f1886b0b62 0x21ae4b181e1064e 0xab40c88481174d) (w 0xe9c57285b90b6e 0xc8c0f1850f09e2 0x7844b18511064e 0x2eb60f08bb29703)))) (q (q (q (w 0x12040b58bb195ce 0xc8c28783e51016 0x258c3af8511064e 0x202e39587751702) (w 0x1d542db82fb1579 0x14440f0850f1016 0x2ebc07f480b9702 0x1c1410981a500ba)) (q (w 0x13cc0b58b8110d6 0x143c288880b0b72 0x36406682ba9017 0x69402e896381f6) (w 0x16c42798b8702d6 0x143c5c0886b1016 0x1c1410985110dd6 0x9245d786d29017))) (q (q (w 0x258c03782bb077a 0x7840ed82350dd6 0x2afa369c2fb1016 0x18c1bf8377101a) (w 0xb24186830900be 0x10143af84030e92 0x1d9c38282e30da6 0x76c11b880b09fa)) (q (w 0x10bc49f46d383c2 0x24fe3a4886b8592 0x1c64120827f159e 0x1d9c10981a1028e) (w 0x2af62358afa92c7 0x13ec0b589630ebe 0x16e4288850f0da6 0x7840ed823709fa)))))) (q (q (q (q (q (w 0x284a369c7051016 0x1d244b1c24104fe 0xc341648afb8e32 0xd3c5a64b818ece) (w 0xc2405b832f081a 0xf2c1e383eb07de 0x2bec5dac3ab0592 0xbf40208b8100c6)) (q (w 0x1d9c382832305c6 0x2ec25b4afb8eaa 0xf2c0648250896f 0x9fc56787490592) (w 0x51c38c82411756 0x2bec27d816b0342 0x143c2dc86d30eaa 0x1d9c38282130a22))) (q (q (w 0x76c11b880b09fa 0xa5c3ba46d383c2 0x8f40b582671136 0x1bac0ed8a6301d6) (w 0xf2c569851103c6 0x18c02f82c90756 0x1014217875e95f7 0x2e625c0c0db01f6)) (q (w 0x1fe413287750526 0x1c645c088370b0e 0x1d542db84fb02d6 0x143c289805d15f6) (w 0x1b4c395856d0a22 0x8dc40584fd0ece 0x2bee38281e103b6 0x166c1e580c904b1)))) (q (q (q (w 0x13ec38c880d0b16 0x51c0a4834d0dda 0xc34188816b02e6 0x143c57d81a5034e) (w 0x1b4c39582130a22 0x13f43b382c90e0a 0x7840ed82371016 0x1745c083c695f7)) (q (w 0x17c0318bb50eaa 0xb8c38282c9061a 0x8dc27e876715f6 0x1c6440581e103b6) (w 0x1fe436787749703 0x12fc1bb819b0ebe 0xb242c38583101a 0x1d545c0806300be))) (q (q (w 0x17c03186ed176a 0x2bec171830d0612 0x1cac2b682350592 0x202c27e87670da6) (w 0x1c140f081db046e 0x111c2f58bac8d9f 0xb8c27582fd07d6 0x1d54191850f0a26)) (q (w 0x5b402d86270762 0x196c3d9837702d6 0x29c03c848d04ca 0x1d543af823b084a) (w 0x27fc5798119022a 0x48c092847d08e2 0x2e642f58293088e 0x8d428785130b62))))) (q (q (q (q (w 0x1d2438c80e90b5e 0x1d9c369872b0d9e 0x8dc405856d09fa 0x13ae38281e103b6) (w 0x1d541da840307f1 0x12924ffc447089e 0x16dc4ff4afb887e 0x1d7c4ffc44f0eaa)) (q (w 0xa5c3be844715f6 0x1b3c3a484eb0eea 0x15b42b786d30e56 0x7840ed82371016) (w 0x13ac0e180f889d7 0x29d45c382fc8adf 0x27fc3ba85b115ca 0x1b0403a80dd0ade))) (q (q (w 0x1444191850f0262 0x16c4562456f89d6 0x84c28785130d9f 0x27ba369c75f0ade) (w 0x14043b38773070e 0x1d7c275821309fe 0x61c3ef872a9017 0x16dc40587df89e6)) (q (w 0x1b4c3ba844f0eaa 0x84c288850f0ade 0x1f7a2b7c75f09d6 0x84c22787550b6e) (w 0x1b4e288850f09d6 0x144c36986cf0ee9 0x1aaa367c50f0426 0x4c4360871901b6)))) (q (q (q (w 0x2162367c4eb0d9e 0x1d542db84fb05c6 0xe1c288850f089e 0x1dd4512889a8da7) (w 0x1dcc16483870da6 0x13fc28081b10ece 0x76c2b787490d9e 0x13ac28881e30dd6)) (q (w 0x143c497456f8ebe 0x2ec41d346cf8a22 0x143c40586cf0646 0x992369c4eb0a22) (w 0x1b4c0b587df90c2 0x1cac2b78775052e 0x15be40584eb0d9e 0x6b4369c8cd0e31))) (q (q (w 0x15bc2d88a7909e6 0x13ac288850f1016 0x6245d282508adf 0x6a627581a9035a) (w 0xe9c2d88bb315cd 0x78428781a909e6 0x1c6412e85110646 0x70c53c86d28353)) (q (w 0x1c62405c4eb0352 0x162c2cd892f84a6 0x6a40e1880b0372 0x1fac1fc41a989d6) (w 0x70c0c3856f080a 0x6a439586cf0b72 0x90438c456f89d6 0x15bc17e8b890fd7))))))))) (q (q (q (q (q (q (q (q (w 0x61c36784fb0386 0x143c0d4872b0b72 0x6a627585110646 0xeac3a480dd150d) (w 0x14040e1823907d6 0x111c27581e103b6 0xbec3aa81a905c6 0x1dd414b87ce8adf)) (q (w 0x1b3c279872b0b62 0x16417d87550ade 0x111c27585110a1e 0x19022b7c2e30352) (w 0x202e0be87cf8c96 0x1e5c2f280490a6e 0x65c26b82970fbe 0x14043b981a9088e))) (q (q (w 0x11f43ba479789d6 0x6a24ffc1a90f2e 0x20243ba4a7988fa 0x6a42238a791013) (w 0x143c28884f302d6 0x3fa4ffc9ff0b6e 0x1cac36781c50386 0x15bc17e83f313fe)) (q (w 0xfce0d484eb0646 0x144428785b916e5 0x226c3cb87748adf 0x1bac28781db074e) (w 0x15bc395851103c6 0x2b9440446cf89d6 0x1cac367816b0362 0x13ac288850f0ade)))) (q (q (q (w 0x6a61f981a9088e 0x166c2c589b30e31 0x1e442be89868363 0x8cc3b983f38a5e) (w 0x13ae0d4876d0d82 0x17e2367c28104e1 0x288c184479788d2 0x254c3ba480985ce)) (q (w 0x9f413b4953852e 0x1ed429d8b3693ff 0x27fc39582970f76 0x29e60d4876d0b82) (w 0x245c562c3e904d5 0x10bc215845a95cf 0x9841f7880f05de 0x5e40bb8589047a))) (q (q (w 0x52a57dc1a90eda 0x174c40f84bd05a6 0x18e433f8afb0ba2 0x2b9c0bb864f0c96) (w 0x1de40d4876d095a 0x2b9e0d4876d032e 0x111c23889c50ebd 0x2b9c14982b10bea)) (q (w 0x1cac3ba850f0a26 0x1d241678a7913fe 0x1c642c985af1756 0x11c4248875e93ff) (w 0xac43ba85f5088e 0x143c2898293052e 0x144c149895294f3 0xa0c3e149538a1e))))) (q (q (q (q (w 0x6dc4664ae78e32 0x70638c8ae70382 0x196a573c5b30ee9 0x2b9a57dc06d1636) (w 0x2b524a9c953052e 0x2b5628785130b66 0x1c6254dc4251535 0xb243b384cb0b5a)) (q (w 0x19dc1c783090582 0xfac53584530ca2 0x101c3a483ab16c2 0x1d7c288850d05d2) (w 0x2edc0d4876d0b82 0x2ebc13846778ebe 0x2a34573c2930e56 0x28c40e4b738efa))) (q (q (w 0x36c07e80fb04fe 0x17645b984470e32 0x19dc0f081db046a 0x8d404f82370aba) (w 0x28e0e081e103b6 0x19de0ba89810ff1 0x9da5b9c1050251 0x2e062dd87eb175e)) (q (w 0x8f45d6c00b0f81 0x1fe402f8063175f 0x5d414b8b8f04d6 0x1c141f28b810e56) (w 0x84c0e081a90eda 0x19dc57387849763 0x1d5422782e90ef2 0x6a43b680a31762)))) (q (q (q (w 0x9ea051c1c10e0a 0x1dd42da82a90fd6 0x235c3b34ae78146 0x162c2d984cd0eaa) (w 0x1f025d8c5110a1a 0x8f4270800b05d2 0xa4c13582650b0a 0x1f0639581a90eda)) (q (w 0x111c459847d0ea9 0x18c5d887c10bea 0x6840d2814700be 0x144c573872b02ea) (w 0x1db438282130a1e 0x70405187750352 0xbc407688d88147 0x17c03187c085e3))) (q (q (w 0xaa43958175171e 0x1f060d4876d0426 0x1cac46cc1751165 0x16cc2da84470eaa) (w 0x143c28985ed0be2 0x1f060d4876d0f82 0x209c3a48acf0e31 0x16cc223875505d2)) (q (w 0x144c2f685f10b36 0x2b9e0d4876d0a1e 0x12345c884490ea9 0x14cc28d85d50c4e) (w 0xe1c4b885310ad2 0x4c436082330ee6 0x84c5738293056e 0x70c0dc81a90eda)))))) (q (q (q (q (q (w 0x1f0605187c10e0a 0x4a2573c0cd150d 0x3e408681270bce 0x2a1a086c08f015a) (w 0x2b9c086865b01b2 0x120c191831d073e 0x8e411b81c50386 0x78405187c10ada)) (q (w 0x18e4327410d83b6 0x170c21585d68bcf 0x2b9e20380fc8f83 0x2e4618e82df01c6) (w 0x16b426982dd1735 0x9425cdc5110a1a 0x134c5cd82df01d2 0x1444286831d0b5a))) (q (q (w 0x6e40e185050e32 0x7840ed856d046e 0x134a282c0a30352 0x14342d680df1722) (w 0x70c07c87190a22 0x1d7c05181c50372 0x2e3439541c5821a 0x94412c827f0476)) (q (w 0x1db438c85ad01b6 0xa4c541456d8352 0x26041324b8d8a1e 0x1db4395898182ea) (w 0x196a5c8cb8d0352 0x9b446580ff00d2 0x16ac20388750b52 0xfac1d483ab0e92)))) (q (q (q (w 0x17ac22385110a26 0x143c2898b910b6a 0x2b543aa8b9505d2 0x1c1411a81a90eda) (w 0x14140f081db038a 0x141a086c10d0ebe 0x6e436941c58352 0x43405181c50386)) (q (w 0xa5c138872a821b 0x169c49741c58526 0x28c0dc83ff0b22 0x7845d982fe846b) (w 0x43412e81a90646 0xa5c4224235846a 0x1dca136c10d0eea 0x4c436082330fde))) (q (q (w 0x111c235875f04da 0x1dd414b81a90eda 0x6c411a426d821a 0xb8c33b41b184da) (w 0x4343ba81a90eda 0x166c12942358e0a 0x1644129426d8b16 0x51c13683ff0476)) (q (w 0x8d43fc81a10e32 0x5d408687750426 0x6a43b681b10e0a 0x8d422387de846b) (w 0x1db40d8870502ea 0x4343ba82970352 0x51c2b685068363 0x70c38281750342))))) (q (q (q (q (w 0x28c10982970362 0x4343ba81a90eda 0x6c45c0872a8363 0x9dc2c58a288363) (w 0x94e38c827f046b 0x8dc0d884eb0ea9 0x76c0f08239013e 0xa5c11bc10d0eea)) (q (w 0x4343ba82530e56 0x1c644ff8a288473 0x28c0e185030ece 0x6a40d885bd0eaa) (w 0x8e611c810d04a6 0xa5c33b8ac50fbd 0x8e4382826d82ea 0x6a43b682530e56))) (q (q (w 0x6c43aa810d0eea 0x9b43f5872a8473 0x1dd40d4876d0e0a 0x8e40d88755021a) (w 0x1cac59b8a8c84a7 0x14ec38c82411432 0x140c3b384ad1332 0x6c43aa81a90eda)) (q (w 0x1dd405182530472 0x71411b41b1821a 0x70c08687750362 0x652051c0a304a6) (w 0x1a8a086c051035e 0x16417f41b18caa 0x10141748754838b 0x8e62998626846f)))) (q (q (q (w 0x28c086827f0f85 0x7040c981e10352 0x28c0d481e10e32 0x43614b8a9c8147) (w 0xe1c0d4c44f0919 0x94e11d82648383 0xbfa275c8cb1415 0xb241e5450580ae)) (q (w 0x1b4e214848c8adb 0xf223f5c14b097d 0x211616182cb101a 0x24be22885390bbd) (w 0xb244ffc42b13a9 0xec422983ea9453 0x180c3494ac585d2 0x2e0630489c695ab))) (q (q (w 0x12fa1c7c675071d 0x1df2169c14905a6 0x14dc3d98627081a 0x15a45af85d70562) (w 0x19d62e085170aca 0x26325c8c55f0f69 0x16220ccc8a70332 0x5cc3024b95847a)) (q (w 0x8842b44b9b8c9e 0x2ed6595826a9763 0x175a5dbc1750ed9 0xe0a5dcc5c3081a) (w 0x2eee24784910852 0x9e25dec5370c9d 0x8c302427d84fa 0x12b4164896c977f))))))) (q (q (q (q (q (q (w 0x2f0e2d684d29783 0x4a25e2c21b0c4d 0x15bc3b64bc78222 0x175c19785628adf) (w 0xd4c1844bc98a36 0x2f362db876c9797 0x194a5e5c34f1795 0x2e2449a4bcf8532)) (q (w 0x1db249ac24104fe 0x5ac49a891f923e 0x24d6120827f04ee 0x1e4629788bb0f21) (w 0x24d42dc83f30ed9 0x16e40b5891e87e7 0x22ee13f827904e2 0x1d9c1108675056d))) (q (q (w 0x1db458f85ad0e0a 0x22ec1498a9d07e6 0x160c2ee83ea87e7 0x1db417484e109c6) (w 0x9e413885b902d6 0x65233ac27f0526 0x2e9c4438ba50d56 0x9e4138812f0b72)) (q (w 0x221e13f832303c2 0x694535880316d1 0x3e4203805d0e92 0x9dc5d2816b01fa) (w 0x135c2dc8b891756 0x1f0a401c24104fe 0x22ee0f0819500a2 0x9fc3828803046a)))) (q (q (q (w 0x2b443b342358482 0x5ac0c28917174a 0x9dc2c589b29007 0x2b343b682e91006) (w 0xfcc120827f046a 0x114c22a85c10bc2 0x22ea11ac6750efa 0x13ac07f88cb15f6)) (q (w 0x10142dd827708d6 0x9fc12082350eaa 0x1b1c2eb42358dd6 0x178429b8b370a36) (w 0x101c3a443f38b82 0x109459b84a30866 0x17e41f985610bae 0x17842ec855d0a6e))) (q (q (w 0x18121f9c4470b82 0x6840d280ed004a 0x19d6135856194c6 0x1a6c29f8b6903f6) (w 0x29aa363c66d0ca2 0x13f427c48bb8756 0xe7403785750cb6 0x38c07d804f013a)) (q (w 0xc8c0f0850f080e 0x78440e80a30a1a 0x1db436388bb0e92 0xd6422385d904da) (w 0x1dcc22985c10bc2 0x1cac14b8a8d07e6 0x1b404e40e3846a 0xc8c0f086ab01f2))))) (q (q (q (q (w 0x78440e80db0506 0x1764071870507e7 0x8d43958a8d088e 0x3ec0378a0a81c7) (w 0x19dc5d2809d0eda 0xfdc38282e31766 0x784375881d07e6 0x2a3422385d90646)) (q (w 0x1d5420282350e56 0xb2c30640e381c6 0xfce2c887b0846b 0x1c62363c06901f5) (w 0x21ca071c75f01c6 0x8dc2b7487381ce 0x5ac271423785c6 0x17dc1ce88a28adf))) (q (q (w 0x88410f87730d82 0x17402881a5032a 0x5ac051850d03c2 0x200c3b648a38e0a) (w 0x3e44518237159a 0x16d4120827f04ee 0x1b2a11bc77501b6 0x14245e087670b5a)) (q (w 0x1b2e3b987490eda 0x1cdc01a8bc30ecd 0x2c4360808b0f0e 0x17d408c811d023e) (w 0x12643b986cb0b62 0x76c2fb849d092a 0x143418e850f0a26 0x3dc20380a30a22)))) (q (q (q (w 0x12661748980892b 0x11c42f585b10eda 0x1cac2878513171a 0x16c44518b7e9007) (w 0x17dc24a86cb01f2 0xc8c28787051006 0x36c20383e50a22 0xdd42fb8576892b)) (q (w 0xb2439b83110ee6 0x1b0432d84f50ece 0x174036807500e6 0x3e4051850d0a1e) (w 0x8dc06d84950506 0x8de3ba84070e92 0x17dc3658b7d1135 0x78c37581db1006))) (q (q (w 0x1c141f285110646 0x36c07d88a30786 0x22943b344959252 0xba446b81a3061a) (w 0x2df427d876d02ea 0x144428683230a1e 0x2a9a401c05d07ca 0x36c45188030b32)) (q (w 0x16bc38289290e56 0x36c24a80fb0e92 0x228e21f83da892b 0x38c3ba82370929) (w 0xa0c07e44958ebe 0x1d7c11b80db092a 0x196a11bc71901c6 0x2d6407d82590062)))))) (q (q (q (q (q (w 0x16442d383bd01b6 0x1c6423484050faa 0x38c3ba82370eaa 0x231444340e38ebe) (w 0x12043ba8a8d0e56 0xf9419383230906 0x8de0718775089e 0x2c0a24ac7850ef1)) (q (w 0x15f426f475f81b6 0x8de11b87188fab 0xc3a443c17514c5 0x162c27d48a580ca) (w 0x8dc494871891af 0x24d60398b9e923f 0x16c412c8a070ed9 0x111c46c4a078b36))) (q (q (w 0x2e642f8876d15f7 0x1cac11b850f0a26 0x10945224b1f923e 0x291607181230232) (w 0x1cac11b858b140d 0x111c5224a07923e 0x88458f8a0713ee 0x176424187730bfa)) (q (w 0x291607180db046e 0x2c258fc8d90ed9 0xbf402b8b698ad6 0x76c44d84f31006) (w 0xc8c0f186eb0a1e 0x1cac1f280a30a22 0x76e11b85b1123e 0x1445c3805516d1)))) (q (q (q (w 0x16c40edc1db0322 0x247c11b80a303c2 0x10a457546eb8e0a 0x111c2478b3d1007) (w 0xac45038a790bea 0x144c1498295055e 0x247c39582370a1e 0x20da53cc0e301b6)) (q (w 0x1d243b38aeb885e 0x164c2d785ad1756 0x109408c4b6981c6 0x27dc1ba8123091a) (w 0x2da437585771732 0x28c286850f0a26 0x38c06d82370bb2 0xad43608a07163e))) (q (q (w 0x36c48f872b0262 0x286a091c70501c6 0x1bac1f5876d0b06 0x1b042d78577069a) (w 0x1d241ba84290c4e 0x123c59e821f042a 0x48c15b89c50922 0x38c051850d0a1e)) (q (w 0x76a091c70514f2 0x1c1448f80a303c2 0x99442f81a083b7 0x2da40ed876d02ea) (w 0xad43608a070bd6 0x8dc28785130262 0x38c06d891f0e56 0x48c223870514f2))))) (q (q (q (q (w 0x10c41bf849283b7 0xadc10a8627046f 0x48c226844903b6 0x1c14071871914f2) (w 0x4c435586c08247 0x169c4d941db81c6 0x1d2421285af12ee 0x51c28b896f1276)) (q (w 0xa0c53882510ece 0x1dcc52280db0e0a 0x38a375c0e30e32 0x10c41c2485f93ea) (w 0x86414a82b6870b 0xe1418b86550433 0x217c226844912df 0x36c0ed86ab0d82))) (q (q (w 0x1cac07186eb0246 0x1812091c719123e 0x5e417841db81da 0xbc62fe85f082f3) (w 0x7f426f46ab8526 0x252432d44df83f2 0x1b04028806f0dd7 0x38c09880db01f2)) (q (w 0x247e02e89e290bf 0xb243b984fd0ecd 0x13cc171830d109e 0x5d43b685b709f6) (w 0x38c288850f02d6 0xc423b9c1230eaa 0x196c1c484f51752 0x1cc03a806d0d82)))) (q (q (q (w 0x2712427c0e300ba 0x9fc3a4827710be 0x38c2dd8b970482 0x26ce4e280e290bf) (w 0x1e408e8a9b0165 0x1b0417d89490cb6 0x17403285b709f6 0x5ac0ba87730eda)) (q (w 0x38c05185110a1e 0x1d5442f872b0e0a 0x2eb24e2c0db0246 0xad40d2805f00c6) (w 0x9ac132823d1366 0x1cac4a98705138a 0x48c3aa871910be 0xcc03486ea90bf))) (q (q (w 0x123c09880fb0d82 0x100c47a86e3084a 0x48c3aa885f0e92 0x1bae38c80db01c6) (w 0xc7417088f5127d 0x1d9c091875501c6 0x36c538825102aa 0x1bae38c86eb0506)) (q (w 0xf3242fc3bd0fc5 0x21ac3b3493f8596 0x9fc06d82550b5a 0x1d524d9c0e30482) (w 0x1eaa4e2c1231292 0x9923d5c8370592 0xffc11d82fb176e 0x1d5428885130b52)))))))) (q (q (q (q (q (q (q (w 0x278e37584470246 0xb2c5698b631299 0x17c56949f7878e 0x20dc52e830d075e) (w 0xffc3b382e30592 0x1d542c585910b5a 0x1c6437584470246 0x1dcc03286c0940f)) (q (w 0x8ec08e826500f2 0x144628885130b52 0x96441b81610ecd 0x15ca289c5a70752) (w 0x17ec36581610a0e 0x166c2d985b704b2 0x8450385130a22 0x36c051850d0a1e))) (q (q (w 0x1114091875512a6 0x120c18e83c3064e 0x1c644d9872b085e 0x68a051c0e30e0a) (w 0x1d9c03181490ee6 0xc7638c85ad140e 0x2f32193c9f70791 0xea413289e302ea)) (q (w 0x10418e83270b0e 0x254c4e280a30cb6 0x1cac21781230eaa 0x38c38287191366) (w 0x17c0318b808147 0xc760988a8a81c7 0x111c44186770e55 0xb8c09187550806)))) (q (q (q (w 0x16dc37587750eda 0x1e7c38283f707f2 0x28c3a483b50806 0x1bac0918755088e) (w 0x36c42780f88147 0x28e38c80a30506 0x2b62191c32305fd 0x1e7c2db8323055a)) (q (w 0x100c44183f707f2 0x7840518749076a 0x111c091875503c6 0xd3c2b340a38dd6) (w 0x12c5b1412386b2 0xeac3bf83eb03c3 0xc8e0a481a683c7 0xfba193c02d034d))) (q (q (w 0x3b4306450786a6 0x143e1aa87ae8a1b 0x124a288c3ab0ad9 0x7cc0bf45138dda) (w 0x68a32dc1a3034e 0x53432d46c1809a 0x1bae14b85e08d97 0x1824320863d0d95)) (q (w 0xb0c18b46ed8016 0xeac1f7835308a6 0x1c660a681a28e0b 0x11542e088bb062d) (w 0x9fc485472b88a6 0x18d432186ca8e93 0x1c623aac64d0cda 0x1b2a3b3c58904c2))))) (q (q (q (q (w 0x12bc33786350c92 0x1dce49487248edb 0x1db42c4840f0ea9 0x1d9a3aac6ed017e) (w 0xc5c337863d081e 0x1d54075860d0c12 0xeac172830305d2 0x1fb2207c04b0666)) (q (w 0x188c077475584fe 0xb2c20747678cda 0x103e1d583eb0efe 0x196a3bac42b0c4d) (w 0x7cc3ba82ef0f9e 0x9c01681a70346 0xb40d147cf8666 0xb2c1728b4c909f))) (q (q (w 0xf2420783ca9107 0x1cb2207c5110756 0x9c19345119252 0x254e0c784f6864f) (w 0x69a4d2c0231349 0x16a4d9c0230052 0xc424e2c08f00d2 0x7824f1c2e5071e)) (q (w 0x1dfc1e383eb0056 0xb2437649f78756 0x23c02d46ed8056 0x15142588ae4940f) (w 0x19a43384a4589fa 0x2a2e17282e914f3 0x193a54dc5b504f5 0x10ac3364ad9842e)))) (q (q (q (w 0xc0c3764b1f8866 0xcbc33946ed85d2 0xc4432d821f0442 0x78c01180291366) (w 0xb9417486ed078e 0x2dc3de46738756 0x103c05b867296d3 0x1dfc1d583eb0096)) (q (w 0x2dfe0b681a08ce7 0x97c13081ff0c9d 0x97e2c085d683ff 0x1dd20f1c1e3081d) (w 0xf1c1728311065e 0x8c0d1816d0056 0xfac20781e30052 0xf1a0f1c3ab0ce6))) (q (q (w 0xeac1f5842f15f2 0x6520f1c1e3081f 0x10c187467380aa 0xb0c175888295f3) (w 0x1b0602386c09703 0x68a5c3c0890239 0x1b041f780490086 0x2b5e01a8ad68d83)) (q (w 0x2e625c4c0eb07dd 0xb0c1e34b8d8a8a 0x116c45884e2972f 0x189c335867f02e2) (w 0xfba5cfc66d0ca2 0x2be61a9834f15f2 0x2e0a5d2c4130b11 0x2e0e2d884b10a8a)))))) (q (q (q (q (q (w 0x2e9e1a980ef07dd 0x2ea6175805f0619 0x1b2a5d5c17509c5 0x1b2e1f788e50606) (w 0x196a5d6c60d017e 0x1241f743fd87fa 0xbac5d9c05f0e32 0x457c86690c7a)) (q (w 0x18f432386ca976f 0x1bb41f746cb816e 0x1bb601583ab0f7a 0xb0c5db86690d96) (w 0x132a365c3ab0056 0x3ac4a64bc389fa 0x8d411e85db129b 0x68a11ac3ab0ce2))) (q (q (w 0x298c306802d004e 0x176c0ba82348bb7 0x1c5c5c1871a846b 0xc422edc7150e3a) (w 0x11c38c46718046 0x2c076817307de 0x26442f84bcd8c6e 0x2eac270852d0b0a)) (q (w 0x2c941f7499182ea 0x9ac0b9860c97a3 0x2c9414b894d0e0a 0x12c45e147058056) (w 0x79605181e49787 0x20523f9c0a30fe5 0x28c35648158146 0x212605188488d5b)))) (q (q (q (w 0x2042303c0a30c0d 0x28c3d348118146 0x1f7605187dc8f4f 0x24aa150c0a30541) (w 0x28c488492b8146 0x4e05180129223 0x7200cc0a30031 0x28c398401d8146)) (q (w 0x2b760518adc8e63 0x24b259cc0a31671 0x28c425492d8146 0xcbe19783088147) (w 0x32a425c02b15a5 0x5325e9ca63134a 0x2f5e30d8bd58c76 0x18ec257823f0b11))) (q (q (w 0x1b2c209814d0c6a 0x2be436080050056 0x1db211fc3ab03c6 0x2ec1f785890606) (w 0xac1d586ed016e 0x8fc0f186cb0826 0x12bc5b48506895f 0xeac01581e3047e)) (q (w 0x1bbc5c186e8847f 0x12be0a086e50de6 0x193431d83531765 0x406586170c36) (w 0x29944de4507800a 0xfbc05d83531516 0x2e9a31dcb6915a6 0x190432386510c16))))) (q (q (q (q (w 0xc01180290cb6 0xfba31dc5070c76 0x682376c0ed05d6 0x5b459b4a65829a) (w 0x1cac219861f17a6 0x2dc0654af983c6 0xac18b861f11ca 0x186c5ea86c096d3)) (q (w 0x186e1d580cb15a6 0x1d8a5d3c2130341 0x1ad23b9c7130ee6 0x2edc11a4bb38026) (w 0x114c1d5872b0cd2 0x8d621981e308aa 0x78c224844d0d95 0x186a5e9c3ab157e))) (q (q (w 0x5cc4254887910e 0x189a425c94d04d6 0x11343134bd59176 0xac42494bd98892) (w 0x212c14a8bd9065a 0x2afc0158bd3164a 0xcb60f183ab085e 0x143608bd70195)) (q (w 0x186c05b88e49097 0xeac1e3802b047e 0xfbc1a989bc847f 0xcb41d58b630c37) (w 0x2afe21981e3081a 0x1886077864b0c41 0x8543ba835307de 0x141c55f80031366)))) (q (q (q (w 0xeac11f840d0866 0x2e9422d423f83c6 0x74c32786830cd6 0x2b4c05d8a6302da) (w 0x2c941f783531096 0xf1c0158887065a 0x1a0e0f183ab047e 0xcb41d58b250c35)) (q (w 0x10cc0f1840d047e 0x2e74327484b8d06 0x98613088878ba6 0x5d43ba835307de) (w 0x212c4d989a5042a 0x78c1d586830866 0x2d8c472423f847e 0x170445d863b0a0e))) (q (q (w 0x8fc1d58453065a 0x8543ba432d83c6 0x1b2c1e3832d1366 0x78c22a84530756) (w 0xcb611f85c11176 0xcb43828af9078d 0x8fe0f183ab047e 0x7e4196c133056d)) (q (w 0x18cc0a681a100ca 0x221c33782150c7e 0x141e2e985890eda 0xc3c032819d0659) (w 0x74c3188659053a 0x141c27181710ca6 0xd641f787bd017e 0x2edc4de8353069e))))))) (q (q (q (q (q (q (w 0x74e0328132833b 0x2c5c0f18a610339 0xeac11f83c90866 0xfbc10a8620833b) (w 0xb401387cf034e 0x10cc1e58bb70006 0x78c11f8a610792 0x2a2c5cf40038756)) (q (w 0x18fc3248bad0b12 0x67422a85c10e56 0x29841e58bb70006 0xf242198b1703c6) (w 0x194a001c3ab047e 0x271c15b819d852a 0x18b40328133053b 0x2edc5e686091626))) (q (q (w 0x26f41a983ef01d6 0x2c5c53083cb046a 0x78c11f83c90866 0x982196c0030756) (w 0x9c0d381a3042a 0xfbc5d5832d005a 0x8d44de835306b2 0x10cc58b8a610796)) (q (w 0x8fc00183ab0792 0x1514572400383c6 0x69402183ee846b 0x145c455893a847f) (w 0xc1d58aea84c3 0x141e1d58836865b 0x2dc30d46218006 0xb4c256865a8c37)))) (q (q (q (w 0x32c00080230052 0xd4c0b7823e8c63 0x18743268603138e 0x5be0658ad30c2e) (w 0x186a11fc2c90005 0x190c318461b881a 0xff431246318c32 0x1b0456980ef0046)) (q (w 0xff4014816e87fb 0xd4c1ac83ef0c8a 0xf2c30d8631163e 0xc16783ab047e) (w 0x78c310840d065a 0x6940e982b687fb 0x178431389c703f6 0x19a42e0832d179e))) (q (q (w 0x103400182cf08aa 0xff439586330c42 0x1c4de41d383c6 0x3ac4a683ef06a6) (w 0xc0e982cf0756 0x74e0f1840d085e 0x5ba196c5d50c41 0x8fc1e5832d12fe)) (q (w 0xeac310840d03a6 0xe00182cf03c6 0x1d520b7c52f1565 0xd3c4b541d38282) (w 0x78e28b8bb9137a 0x7411fc0191765 0x6d451a8564865b 0x13320dac2130386))))) (q (q (q (q (w 0x70e28181530a46 0x140c0a98523099d 0xb7c03981d087fb 0x2a1c26a812e8c37) (w 0x16d437882a90f5a 0x4c00e868689ab 0x18c61558a668c43 0x1efa31dc2ab03c9)) (q (w 0x3b44c146598b16 0xa544a682b70c0a 0x2624577465b8ca6 0xa545b4817c8d07) (w 0x32c002894d14c6 0x11345b386190c86 0xfa360c02b0892 0x32409d46cb80f2))) (q (q (w 0x1e5209dc4830f3a 0x1f6a382c8bb0562 0xeac1e3879d0d82 0xf1c09d82c30006) (w 0x29bc393413b8756 0xc37b86c18592 0xeac1e3879d0192 0x1db602e8b128eab)) (q (w 0xd4c5e8479581f2 0x1e741d583c70056 0x180c14a826a8f7f 0x32c5698617009a) (w 0x136432a866e8c2f 0x298c2c48295096a 0xfbc30b80bb129a 0x26f42098bb9164a)))) (q (q (q (w 0x4ec3aa84b58f7e 0x1e741d583c70056 0x1a0433c865a89b3 0xac592845b0e0a) (w 0xeac1e383150626 0x13641d58b968627 0xc25a87da862b 0xeac1e3802b0276)) (q (w 0xf1c16183150f3a 0x13fc55243158756 0x12d418a870a88b7 0xf241e3802b0276) (w 0xc4c385402b8756 0xc541e4813b0056 0x24a4384402b8756 0x1daa09dc02b0006))) (q (q (w 0x4ec56885071252 0x4ee015879d0192 0x1c72189c0030dea 0x32409d844709aa) (w 0xac18982810f3a 0x4ee57f812e8057 0x7942d882a30be2 0xaac53443139256)) (q (w 0x16c41558b1c862b 0x2c4c1128066896b 0xc4a26cc0030246 0x10bc0154313862a) (w 0x79415588e88a0f 0xd4c1a788808c2f 0x103406d8433137a 0x141c00187db0056)))))) (q (q (q (q (q (w 0x103421989bc8cb7 0x1bfa340c5070056 0xf1418447059606 0x6400986868eab) (w 0x136438385f71652 0x1f4c165800b0c26 0x46408281090eaa 0xd2c21284470006)) (q (w 0x2b8c07580ed069e 0xa0c3ca475586a6 0xf0c06d87050eaa 0xac340800307ca) (w 0x116a283c65b0a0e 0x24da22dc5ad02ae 0xd4c571465b8dce 0xd6c1504681937a))) (q (q (w 0x74c06d85b504fa 0x1a020e9c27f0482 0xac219842f081a 0x3e43b689bc84fb) (w 0x10bc219840d06b7 0x166442d46818056 0x2ca418a892b0032 0x136438d85f707fa)) (q (w 0x2c4de86130696 0x20f413e82cb01d6 0xf2c35a82c10082 0x1a0406480cd01b2) (w 0x103421284470756 0x10cc36680030dea 0x141c015842f0e26 0xff418a81e48d03)))) (q (q (q (w 0x184c26c871b0bee 0xb04013883d0016 0x4645898bcb020e 0x9f437680eb137a) (w 0x103421284470756 0x1c4c21986cd0dea 0x141c001802b085e 0x23c3fd812884fb)) (q (w 0x1c540da82250d62 0x26f40f183590246 0xb042fb871b088e 0x3cc1e586b50946) (w 0x32406680d901ea 0x10cc389868104fa 0x109422383ab085e 0x141c37a802b081a))) (q (q (w 0x2bc439c40f38006 0x23ec0e441b585c6 0x164c2d2883d02a6 0x1b413882770542) (w 0xf2c35a82c1030a 0x1b3406480cd01b2 0x13540e4c2810b6a 0x1bd422383ab0502)) (q (w 0x141c079870b0006 0x8a411781e481e7 0xa9414f81e483c7 0xa0c06d835a84fb) (w 0x10cc0018709081a 0x1c74079802b085e 0x27dc1e4402b81e6 0x42409440f38756))))) (q (q (q (q (w 0xd6e015840e854b 0x50c0a087ed0da1 0x135644183ca881f 0xf941e1875f0dfd) (w 0x2ba40d7857889b3 0xdd407c85010a8a 0xb8c17483110e52 0xe2c5a041af8bee)) (q (w 0x6bc188872d01f2 0x196c48841af83a6 0x2d8c01181af0dee 0x109402580c9078a) (w 0x6be00187db081e 0x1bdc48880db0cb5 0x29c4420440f881e 0x36c001840f03a6))) (q (q (w 0xeac3ed81af0796 0x1c1a0d7c4250006 0x1a42fb86af0716 0x841ba8687094a) (w 0x2c7c3028b810622 0x3e43ca810500ba 0xc06d84710232 0x1a420e9c42b084a)) (q (w 0xdd454f440f90da 0x17420785f70622 0x103e07c806d00e6 0x1cc35e84f5003d) (w 0x231c467806d00ea 0xf145b18029081e 0x3e402e84250096 0x10cc02583ab09aa)))) (w 0x36c0d780eb0856 0x6bc075804b03a6 0x3a7 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,5839167529),(3,4685878361574743728183),(4,71939646596776409890603142),(5,216055242866692),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(21,69275608604757),(81,1040433780048076967),(92,85233771711774290562687058),(113,26940786491401),(121,51683221233749),(129,8523710556),(134,69826572509239),(145,62128782958640),(154,131406002446470),(155,609136625549358436973200851078),(156,101166412365959),(157,1080995317645295806),(158,1153061707440685272),(165,160531382312964),(166,160535408844804),(177,810742502202318980),(178,1026919682631073957),(179,1026915284316102788),(180,1026919682362613892),(183,572019281995890729),(188,56630687752199),(189,10846928735012546469897),(190,10847144907794660253702),(191,10847144912193109417990),(192,101167352111273),(200,819750800968704134),(201,1035927981531660455),(202,1035923583082487942),(204,4058770141607484596265),(206,27112497207),(212,572010485164728400),(215,5172571576656179203049835406475287),(216,3006510),(218,8449433043458172051527),(224,572019281593335895),(225,9003096601389706879145),(226,126457663250599),(228,77075773319504439242563666),(233,5172571577566120221740478384103447),(237,14647106637931078631428),(240,39034206461956),(241,1085469776657326242),(242,102266259734690),(246,8892402627796626940069),(250,463901001477644326),(255,119687714673270524670566414),(261,999912377309855878),(268,30239724142609),(282,9408924972660920434886),(283,6510190624),(284,4169464116847886057548),(287,981897982156112018),(296,101167217803412),(297,98410451886118),(301,101167217877125),(303,7248511027),(304,6789217052029113639004),(310,572013783363805225),(312,104465954168998),(316,1107989974287311029),(318,105015642783906),(326,9076897086833086128283),(327,192970331111500),(334,222105040134176),(336,1148522920622260386),(338,14899961998),(339,8449437547608159715461),(348,887298196832829572),(349,896305396087570564),(350,950348591616016516),(351,124804368744580),(359,6778691661),(361,454917444138770437),(367,116561924366468),(368,125358017388676),(376,9408920472359358152894),(382,117661570228358),(383,126457663250566),(393,9445881515600564813986),(394,140754602934447),(395,224306412503116),(397,923326993851793540),(398,53330475032593),(399,932334193106534532),(401,454889953395015685),(402,986377388634980484),(403,37936372719621),(404,119860593524899),(406,119860593524916),(407,51132458647620),(411,55531578957860),(427,38387453479846891496267846),(429,69275742822485),(430,69826572378191),(449,1837530776884428881),(450,53331481591825),(454,508960090381090833),(455,33853465129440271045066768),(466,131956429430928),(467,1071984270166769830),(480,981902380739747986),(493,990910679573102740),(497,1144019320726470803),(505,135256373731543),(507,122060287959238),(510,1085493417432424617),(522,936844941103079560),(531,572010485097603104),(557,1040457421158785193),(586,572013783833829438),(588,463918594536169513),(591,9408924968811891458255),(599,734156016010969188),(602,1148555359436914863),(603,32946955245681382145564691),(615,1062977070777794724),(618,1825632291588185269474649077596166),(620,8264956549336830484520),(623,56631426015279),(629,8523395679932774809762),(634,125906229469331),(636,1026939476591943827),(642,126457663250575),(646,15089828495700107870212),(647,69825297244231),(648,1148549858522431542),(649,3726679202636424126496),(658,633898146676441616215547707565),(660,131957301805228),(661,130307430383788),(683,1080995317645164718),(684,1144046262788145326),(685,5152328797761643523430703074508974),(688,119989097577945141587787799),(694,55531042127892),(695,91816603738182),(742,139654822838458),(743,1004420926618452022),(749,6641575533350331662436),(755,2400302),(760,1153061708313116862),(761,125355601207437),(767,213856219611140),(768,1148555905367113890),(769,3186734),(770,218254266122244),(771,77380144857964065150337196),(772,222652312633348),(773,3318039),(774,224851335888900),(775,945855437886095507),(776,145686498689028),(779,9408839378975273009287),(780,3252501),(781,574468258824014915266424414372),(782,3318037),(783,3350805),(784,8043708269822064246824),(785,3252503),(787,49483258363950),(788,3350807),(789,3318043),(792,1153061708514443439),(793,3350817),(795,3219749),(796,3252517),(797,1148522920823586978),(799,3350821),(801,3252519),(802,60480052568134),(804,3350823),(805,3219502),(806,213861052039244),(807,3244078),(808,216060075294796),(809,3309614),(810,3350574),(811,220458121805900),(812,135802035544212),(815,3252549),(816,3318085),(818,179776191578188),(820,222657145061452),(821,218259904036963),(822,217709342736460),(823,224307217989731),(824,43985028685829),(825,1035923583082487951),(826,119989097609474187739865126),(827,572013782222954537),(828,3318111),(833,88859848212345678522023959),(834,1153045214430691535),(835,756685010740740136),(836,8781695141208258961583),(837,1026900988382969956),(838,954843394345042004),(839,1143994578694602878),(840,1080944183911415920),(847,963850593599782998),(850,819735405523927094),(851,1035908187637710950),(852,1008886589873487968),(853,9408920472359358152767),(854,1040435979876753580),(858,98965845491844),(864,455616947260294951179775418422),(867,118757189099655),(869,7231862348606625349765),(871,104465886945446),(873,53332622925904),(874,9003042556542897651821),(875,990910679573217428),(877,9194569796),(879,16108069005),(881,120960709206197),(885,69827176546359),(886,47834259185671),(888,100616656552071),(892,8560329705973257527462),(902,8560329705973257527465),(908,10773348921551653765124),(911,77380144857964065217847501),(917,1837538473331581013),(920,1148541615004549255),(921,7969952807730374058131),(922,959359089606967336),(923,7584129041),(924,126455917502535),(925,1787980734951243780),(926,1080990366486749295),(927,1144039658134085701),(932,127006345191605),(947,27203708975707915158700038),(953,123153758814262),(954,418881499824750638),(956,56631157776466),(957,101167217844357),(958,8523595838),(959,51682885672982),(960,95118830026900),(961,59379802611780),(962,69825297276990),(963,108313439240333),(964,9408812373322977894598),(965,463909248217432086),(966,56631157776406),(967,1071984270166614182),(968,572019281995808830),(969,1153061708313116883),(971,1157557060730872023),(972,123710025072820),(973,423386197419933718),(974,50583374045204),(975,1148539965267435730),(976,9003002018649834406069),(977,4649007398023202455628),(978,977373484559269928),(979,77380661380308377741394082),(980,140200082071718),(981,55531511914532),(982,140200082071730),(983,8523726942),(984,135255031472338),(985,6778658893),(986,8523726910),(987,1013430876733325493),(988,6863004042621361627236),(989,69827176415287),(990,243207025469734916),(992,7248502869),(993,12349513864),(994,12818186272),(995,140202229817542),(996,134152768102547),(997,1098995419416273043),(998,1148522370933645490),(1000,855785096552456327),(1001,47834460618772),(1002,67627347927078),(1003,117660160016424),(1004,1220692),(1005,12415582248),(1006,105015844151461),(1007,572008833883758630),(1008,115460667506835),(1009,115461003051155),(1010,14295687315),(1011,56631627382820),(1012,69825498669118),(1013,10773353456489376055300),(1015,572019281996005438),(1016,1144045712428294318),(1017,9445746394416664862917),(1018,968375087236792486),(1019,118209849516195),(1020,69822679760934),(1022,9371954918370892693659),(1023,9371954913422083604622),(1024,74357940935341591244529842),(1025,436900296582070318),(1026,33854018585810625662386222),(1027,90712930852902),(1028,56631426146372),(1029,459392453443903494),(1030,3136320334185749331972),(1031,3394583760613947883526),(1032,73753330478608783041462468),(1033,631423777164660393161266053190),(1034,72544109497576525491961989),(1035,178676679950412),(1036,572010484829143110),(1037,53332488618001),(1038,1144036363358027918),(1039,486444291267928132),(1040,1098979476430561428),(1041,75566866777478066511241399),(1042,62128917037073),(1043,51682885673030),(1044,54431530385428),(1045,1080989267109191734),(1046,62128917225504),(1047,9445818464106941382829),(1048,9408924972660719100111),(1049,833265998501306502),(1050,604184865318429929673027035174),(1051,55531511914578),(1052,15905800284),(1053,14899724475),(1054,125356405858373),(1055,4686022495456262340686),(1056,1026920776303419446),(1057,67076383940677),(1058,3394583758416468148230),(1059,66498890031610684440100996),(1060,604184562976222497391429124263),(1062,131404458352762),(1063,310770916827136005),(1064,53332488224785),(1065,62128917102660),(1066,495452588020785190),(1067,67627213692996),(1068,55531042111558),(1069,140202498285778),(1070,120956212355205),(1071,118209782120595),(1072,69825297104947),(1073,436895898602676292),(1074,45633423851542),(1075,8560320698775009263749),(1076,67077793423452),(1077,828761844017274965),(1078,14765162643),(1079,936845491127328910),(1080,8892267487367984693388),(1081,1031445275444158597),(1082,75566940623001156706558099),(1083,1148553160883421371),(1084,72543814246061062355009672),(1085,936828446616682629),(1086,1085481870748164238),(1087,14765744276),(1088,101165002522694),(1090,114358941237381),(1092,9003056068993060806820),(1093,990910679572709445),(1094,8302025743849005637831),(1095,9002984003701568995476),(1096,9445818464106941358256),(1097,495452589698629654),(1098,936845491261546632),(1099,572024230469492830),(1100,120957890101393),(1101,631419243840446821342454792354),(1102,74357239914028594649227462),(1103,9076811514592278274246),(1104,1108004270018969747),(1105,1013428677709955220),(1106,43985163067409),(1107,60480052568102),(1108,9076694401758298259591),(1110,1144046262788087982),(1111,120957890240660),(1112,572018182484344908),(1113,56631157776422),(1114,999917328870719671),(1115,63777626210742465494925444),(1116,131398552305702),(1117,67076048461901),(1118,9445818456959444779215),(1119,1153045214162247888),(1120,9445818456959042117839),(1121,9076870067985174544455),(1122,12818833502),(1123,62129185521700),(1124,9408965504507341160638),(1125,14497022085),(1126,12349513892),(1127,62126970511368),(1128,62126970707985),(1129,8781474434586324025489),(1130,5704917069),(1131,9039976579837755703462),(1132,463922444504588329),(1133,74357129229057796803936294),(1134,137451705688242),(1135,1108009218291196117),(1136,101167217582213),(1137,101167216762901),(1138,56630687973398),(1139,9076843046387410083975),(1140,122058542801031),(1141,972894631594852533),(1142,69826572509278),(1143,609139043659283615057878253734),(1144,77380661366797577248817318),(1145,8781690634858913120422),(1146,118211795779765),(1147,9408911461862038323366),(1148,1148541614534877382),(1150,43985028849681),(1151,62129655119889),(1152,1040432681274720391),(1153,60480052453414),(1154,122058542801041),(1155,9445881521099733065791),(1156,135252212621487),(1157,1040435979876753589),(1158,1148541614534877394),(1159,122058140213423),(1160,9408668240540769550498),(1161,8892344050210917417096),(1162,120957353230469),(1163,56631627399206),(1164,1080961229026295973),(1165,792725353370058887),(1166,9076897086833086054523),(1167,13221568582),(1168,9076870068535266418886),(1169,73752444949314401467441285),(1170,9261364533069014925476),(1171,77380661402821421431185430),(1172,17114259637),(1174,981897982156251301),(1175,572024229798355023),(1176,604181237950323938583386914886),(1177,860283745827127432),(1178,12349415557),(1180,7248568412),(1181,59380406648868),(1182,62128917086216),(1183,50583239294981),(1184,495452590436704297),(1185,495452590638030889),(1186,9408681750239670272162),(1187,118209647952019),(1188,14429888659),(1189,124804368728071),(1190,47832917008403),(1191,53332421550148),(1192,45633893752854),(1193,74357498236005667501957255),(1194,122058542555271),(1195,122604070322238),(1196,463924642386993193),(1197,936845489248206981),(1198,69822679752751),(1199,247725470047715335),(1200,1144034165945630846),(1201,14295687349),(1202,130299712094288),(1203,792728651904958600),(1204,792728651904909447),(1206,62129185767492),(1207,3579073717150761091089),(1208,62129789739056),(1209,125358017388685),(1210,9408924968812025708689),(1211,1026941675615436981),(1212,118761685901510),(1213,69827176046639),(1214,90712461066248),(1216,463909248687333417),(1218,604185167070210948325298184340),(1219,60480052543575),(1220,56631425687559),(1221,463926291117498400),(1222,59380540940324),(1223,56631426277455),(1224,77380661294669605875671081),(1225,77380661380308928101482672),(1226,59380540940356),(1227,968378385771675814),(1228,60480052568151),(1229,572024229395554336),(1230,53331616120840),(1231,108312969494662),(1232,55531578884132),(1233,53330877489160),(1234,22542538678277),(1235,1026940575633997924),(1236,54432000286740),(1237,91812442480648),(1238,9003002017000365523125),(1239,118761684983879),(1240,1108007568621101235),(1241,26391030702085),(1242,9408947493956987895931),(1243,572024229395554366),(1244,1085481321462112396),(1245,1085494518219399313),(1247,4132561619851944771660),(1248,15053047628335000698926),(1249,9445818460806795624557),(1250,108862792409223),(1251,27112382505),(1252,69822209974304),(1253,74357830281905344559374511),(1254,981902380337037398),(1255,69273460850734),(1256,9408947493957323702462),(1257,91820294217736),(1258,50583642480708),(1259,55530034888709),(1260,463926292258414633),(1261,122060287959111),(1262,73752887684684622807072900),(1263,62129185644621),(1264,1085481319381696648),(1265,2271867587300570897605463575232520),(1266,1148539965468762310),(1267,633902378211985201893505482950),(1268,1824027674583752780),(1269,1783495277937418316),(1270,1004420928631717972),(1271,62129185620016),(1272,77078245480477032680317118),(1273,1080987069898653895),(1274,53332622442513),(1276,134152768102563),(1277,9261364504478491115668),(1278,508962289740324932),(1279,6107603012),(1280,7248511067),(1281,73752444949314404689027219),(1282,463901001410486308),(1283,891803995416363143),(1284,633902378359595187678180262094),(1285,8523395679932774629508),(1286,120960037585041),(1287,1085481871150817420),(1288,9445881521099734130863),(1289,117110337872050),(1290,53331616104480),(1291,279253416621113366),(1292,6778798157),(1293,463924644199129120),(1294,8560081976655523119113),(1295,56628540227631),(1296,463901001544548359),(1297,56631426162767),(1298,13355319364),(1299,131407277514886),(1300,6778740821),(1301,62129789771824),(1302,7584186385),(1303,828761844017234005),(1304,1035920279111000104),(1305,55531042029576),(1306,1044961020786016365),(1307,8892375604549394137252),(1308,9076834030941080535174),(1309,6198763614035793461288),(1310,56630687957060),(1311,936845491127328904),(1312,9003002020299101733012),(1313,73753367372096930460377261),(1314,1148550411634647238),(1315,92368977051688),(1316,9003074085041173471396),(1317,152288400883788),(1318,1247550429136035916),(1319,12349218949),(1320,55012323650655255618715782),(1321,91816133959767),(1322,9445818464103182475345),(1323,55531914567716),(1324,9003024538847128756372),(1325,1035925232349929606),(1326,55531511914516),(1327,436899747497435168),(1328,52232909922324),(1329,47832447107091),(1330,10773348925400146034692),(1333,67075914219597),(1334,122059683774639),(1336,125906229469332),(1337,9445881521099398504670),(1338,17114521813),(1339,68010194893611054587854996),(1340,3763586205431351590988),(1341,9445881516150522241214),(1342,122059818131646),(1343,1040450275608510662),(1344,77078097838972647616594086),(1345,1153061708313141438),(1346,1108004270019068111),(1348,9002984002601856114836),(1350,8523595831),(1351,8302007727800557535380),(1352,999917878962151559),(1353,67626743906372),(1354,604184865318429938479590047876),(1355,69825498636343),(1356,14497259656),(1357,1148522370866495654),(1358,69826572509246),(1360,9003002018649833898131),(1361,13503584176538181550119),(1363,9003024536647971258516),(1364,14496727049),(1365,1153061706366836926),(1366,1013431976446263501),(1367,7584202769),(1368,1108007568822436055),(1369,62129789599785),(1370,936861434247258248),(1371,1085480221950484616),(1372,128108541542441),(1373,77380661380308926557970608),(1374,15101255878),(1376,135254628827351),(1377,1098997070630109380),(1378,69825901322327),(1379,140200014921894),(1380,13503584177088541343783),(1381,1148555359906676919),(1382,1040432681274720425),(1383,959367887847833764),(1384,1031424932129874068),(1385,11546080100356),(1386,2990126),(1387,98967322140813),(1388,217710886002729),(1389,981901280825409620),(1390,9408924944619749523601),(1391,116558232862804),(1392,31131869222125682798149636),(1394,9408911461862038323398),(1395,123709353820308),(1397,55531847458898),(1398,604186074354943536044875022504),(1400,1040457421293019305),(1401,117110136324243),(1402,9002984002601856041107),(1403,1008923978503749780),(1405,1004359347591372841),(1406,73752924623204367514050724),(1407,131957436235919),(1408,391858251249369095),(1410,140202833797318),(1411,9408668240540567207968),(1412,1103479775576621203),(1413,59928753053766),(1414,572024230469492791),(1415,130306356584580),(1416,77078097870495646521802942),(1418,69826371133527),(1420,213311966978052),(1421,118759605313683),(1423,217709544120398),(1424,981897982155816976),(1425,53332622876752),(1426,391843405694672900),(1427,1148541614467727558),(1428,1153054010859307213),(1429,62127776063527),(1430,10256777048639016419346),(1431,999917878961823879),(1432,999917878961578119),(1433,69826371084375),(1434,572017629976780822),(1435,572009385317466158),(1436,1013429776952729733),(1437,1022438075987951764),(1438,53332622811168),(1439,3984951637365737766958),(1441,1080990362929848399),(1442,74357719601440899483492518),(1443,9076870067985376010409),(1444,161079661477892),(1445,1008926177124515936),(1446,3320765255821304053764),(1447,53332153065540),(1448,463926292795285545),(1449,999917878962176183),(1450,999917878961954963),(1451,130306893258900),(1452,999917878961668231),(1453,3542193746401240399948),(1454,67103352950438942177542276),(1455,572024230469533775),(1456,69824827506767),(1457,12645793054724),(1458,29319587445990592503398404),(1459,1783478785128718412),(1461,1031424932129947781),(1462,1067476821644869837),(1463,27203967239140392348729348),(1464,9076870067985173766183),(1465,14899372174),(1466,9076870067985174806567),(1467,1071983720276615337),(1468,53332018872340),(1469,69825498636350),(1470,117661570228361),(1471,247724370938896420),(1472,3320805793169309999122),(1473,1148550411634647206),(1474,9076870068535266394247),(1475,120960037789844),(1476,391858252256043027),(1477,609138438938087858917432672390),(1478,9445881521099398504638),(1479,463901001410486280),(1480,572019282398552126),(1481,1108020213407473862),(1482,549493036112338963),(1484,9445881521099197178046),(1485,2029349036233515483140),(1488,423386199232012307),(1489,26391030841361),(1491,97309530832932),(1492,47833319546887),(1493,495452588557656105),(1495,3173087706696638316548),(1496,62129655382057),(1497,8043708269822869651590),(1498,4169324482717100138518),(1500,7248535643),(1501,1837530776884461600),(1502,217711826051183),(1503,1787940598146211846),(1504,62129320009813),(1505,9003096605238333579460),(1506,508956241151230001),(1507,122060622905485),(1508,67077793497165),(1509,6375989316),(1511,27113021503),(1514,4501410925786054639662)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c409782130f89 0x233c09986af011e 0x129407b85f70e0e 0x1a1c18883750942) (w 0x181431980210046 0x2e0458f83170fa6 0x11c408c810505ca 0x3ac0e9828301b6)) (q (w 0x12c00184d9035e 0x10943bf83ab07d6 0x6be079842b0866 0x1cc56682490d69) (w 0x72437880f90e72 0x1bd41d587db0e16 0x74e08286b48393 0x3e408c807300da))) (q (q (w 0x103e06484d48493 0x17dc35888cf0e35 0xdd402d84a5011e 0x1ad4188806d0312) (w 0x1f4c30280210046 0x4141728b81163e 0x109417181190e72 0x11c400186f50856)) (q (w 0x1c4c0e480eb081e 0x3cc219842b035e 0xeac3bf83eb0096 0x11fc5a540f38006) (w 0xac07941af88ee 0x167444d40f386b6 0x28e0f280a3096a 0x159a0e4c0190c41)))) (q (q (q (w 0x904566435b8a66 0x20dc212886c881f 0x1b434784f50ed6 0xa0c1d580f900e6) (w 0x32400180f30e12 0x1cfc22d877089ab 0xf2c1f582c105d2 0x3cc384802b0756)) (q (w 0xada015c4d50006 0x1c7210dc2950436 0x1c32015c0f30056 0x5f2079cacd0b4a) (w 0x116e531894d03f2 0xb2404f88c713c5 0x16b40c7870100ee 0x114c120882104ee))) (q (q (w 0x51c32c85c11176 0x238402e870304a2 0xeac47283ef01f2 0x1356001802b089e) (w 0x2cd413581fb02f9 0xbac26a86f7052e 0x19241d583ef11ca 0x135601580030e56)) (q (w 0x1bdc58080eb0c09 0x16b412a88210476 0xc3416482cb0e02 0x13541f480f900ba) (w 0x170445d866d0756 0xc015845308aa 0x192439544d581b6 0x136c0fd804d02fa))))) (q (q (q (q (w 0xeac1f78b3504d6 0x136001802b052e 0xb2c1e580230619 0xeac395860d09b3) (w 0xb2c5b744f58056 0xfa407684f48a0f 0x13d614b894d009a 0xc01584d50fb6)) (q (w 0xa4c4858a3089ab 0x18863ed86f70efa 0x14fc1e583810ce1 0x194400586a305a2) (w 0x7ec0be86410c92 0x1f7c2e2835509b6 0xa5c3dd80eb0bca 0xeac1f5804b0006))) (q (q (w 0x1884168c02b0efe 0xc1d584d507d6 0x41c3dc44d58056 0x1716487811904a2) (w 0x147c310c5370bc1 0x2f5408182c9179e 0x22ec3348697078a 0x1dec35243c58b82)) (q (w 0x1926141813910da 0x13ea32dc77b0d4d 0x16e40c38273109a 0x2ec2c484ab0cb6) (w 0x1a9a139c241016a 0x32c010840f10da 0x239432486f104e6 0x170414183ef05c6)))) (q (q (q (w 0x3bc00080ca84e7 0xf1c2128273016e 0x114c26a83ab078a 0x1cac314861f08aa) (w 0xa0c2e242738056 0x109414182c90d82 0xeac139879d0796 0x732139c4d5088e)) (q (w 0x9ca0e6c18909fe 0x2c941e5427381b6 0x25341d5850709b2 0xfa4076802b052e) (w 0x114c22a8273009a 0x2c7c407404d8056 0x1df407782990c46 0x1dfc1d583eb0096))) (q (q (w 0x2d843bf80b70056 0x9ce026802b0756 0x1cc3528ad10d15 0x2d414180f90272) (w 0xb2c164804b0f7a 0xeac1f582730796 0x36c26a804d0efe 0x922026c04d05a2)) (q (w 0x13400186f50fb6 0xf1c21283cb0192 0x114c1e241398756 0x9ce09c802b08aa) (w 0x54c1fe81cd0e79 0x1f44149827d0bc2 0x36406686b500da 0x109436685c10492)))))) (q (q (q (q (q (w 0x2bc44568b46839b 0x7343ce42498b72 0x1bd43ed883d04e6 0x134015870b0006) (w 0x20f20e6c1390582 0x7341f58139036a 0x13437a83ab0e16 0x13d416840038006)) (q (w 0x1292001c02b0006 0x20ec0f2402b8722 0x14dc2b2404d84fa 0x3ce28080f28273) (w 0x73a09bc13709ed 0x152427941b596fa 0x9ce102812e839b 0x2142168c94503c9))) (q (q (w 0x2c2412a43ab8262 0xf1612280d3020a 0x25a2207c3310611 0x80c09744d580d6) (w 0x13d642b886889b3 0x4e2283c06d0d1d 0xec58745c592f6 0x135201dc4d1099a)) (q (w 0x146c31344d5845a 0x10e4220801c8c3f 0x15a41a885648c93 0x19c6041803e8cb7) (w 0x8fa340c3751449 0x6d211fc4390c92 0x91c3c7836903c6 0x3ce0c38acd01e6)))) (q (q (q (w 0x28d20dac52d074d 0x2bfc2fa46c18582 0x5ac13446d1825e 0x1c1621987748dcf) (w 0x20ea386cad50a3d 0xe5c254472b8546 0x1d7e08481168eab 0x13ea3b6c64316cd)) (q (w 0xb8c0da47758b4a 0x8b411381e4836b 0x1dfe1ba83088ef7 0xbf23c7c2b50ad1) (w 0xdc440e479580ae 0x23f23cec55306da 0x5ac5d347b98712 0x15142a389608f7f))) (q (q (w 0x1f3e11588948f8b 0x6d23e8c5b91689 0x22c42ef41b582d6 0xa8e151863a8fa7) (w 0x1ab231dc4fd1491 0xdf424846ad84fa 0x1fb623b81c886fb 0x8e23fdc5510d11)) (q (w 0x4ec56542398a62 0x36442e413b8552 0x20ee158848e901f 0xa4406284210781) (w 0x692062c2471046 0x83c5c5429180be 0x2b7a107c09b012e 0x11cc4f243c181ba))))) (q (q (q (q (w 0x212e1208b6a8843 0x13aa426c5b91395 0x153c3ce44eb88d6 0x81e103820e8f3b) (w 0x116a0fac17703e9 0x14040794005800a 0x83e20284ea81e7 0x2d3222dc0cd10d9)) (q (w 0x9ea275c38100c6 0x132428c5950b42 0xc32026c27d120a 0x150a275c30909d6) (w 0x42409548578362 0x220e03780fa90bb 0x45a443c3930949 0x136440e441f883e))) (q (q (w 0x225623f832c89b3 0x118c398801d1765 0x6d42f2473188da 0x6d622788190fbe) (w 0x23da3efc33905bd 0x5040a286f30a8a 0x92610682489137 0x1f82330c6610339)) (q (w 0x1140bf48ab8772 0xe601c83da82ff 0x9da45dc2dd10ce 0x2722470c1430282) (w 0x238435648f7842a 0x39c08e46ad8b72 0x25409748e180f2 0x2c2482c46f11f7)))) (q (q (q (w 0x254097890f86c2 0x12c40ac88669257 0x9261248b76926f 0x281a4a2c33905c1) (w 0x91c13d496980d6 0x1c6a4bfc2a112d7 0x35443649838a02 0x26f61c98ada90db)) (q (w 0x6d24e5c32b0c4d 0xc320dac44f0f0a 0x87c0d3478585c6 0x6400e82b893c7) (w 0x279616e82d70652 0xdd424e888b0621 0x222e1608b3a893b 0x19b24fbc65d05a9))) (q (q (w 0x1cec1d889df05ca 0xfb239dc3ed07e2 0x2ef42b34a258762 0x28c63368ad90702) (w 0x1aba51ac3b31741 0x16a112c221044a 0x292617c84fb06e2 0x3ea533c08f0159)) (q (w 0x3b44af4a6980e6 0x7660ec808a92bf 0x9c24e0c6551381 0x160c1f54a6f832a) (w 0x49c3fe812e950f 0x22923fec0931256 0x118c53948a58712 0x52416684be9517))))))) (q (q (q (q (q (q (w 0x2a7e1d88778897f 0x634552c2f909f5 0xca415e45538aa6 0x2b3603289e2957f) (w 0x2142568c9a515c1 0x8ac0f24ad582d6 0x69c0bf81a095b3 0x15562aa85f082ff)) (q (w 0x225e44b857f0ef1 0x5324fcc9f90d99 0x68431c8adf804a 0x14cc0ba8b8f0c9e) (w 0x2b8e13f882095c3 0x1432574c06901f1 0xbbc322450d946a 0x144438d4aef8a62))) (q (q (w 0x2bc61d983ee8a23 0x14fe2ef81fd0a7d 0x142257cc0dd07b5 0x51c26984cf0962) (w 0x15a40d382c10a2a 0x2bfe111806511fa 0x1972580c0630345 0x1a0c1f84b038bfe)) (q (w 0x1a0e3bc82e90b06 0x76a584c0d10d1d 0x9c16a41db81d6 0x2bc216ac30f0612) (w 0xb145b3860503b6 0xba40bc8309059a 0x1bb40228864961f 0x2c1d98b8890cb)))) (q (q (q (w 0xc3c01380670c26 0x184e17481790612 0x132a4b2c9650995 0x132a19ec33d0672) (w 0xecc3de4b139676 0x2c761db885a962f 0x28824a8c95111c9 0x674327860903b6)) (q (w 0x141e06885069443 0x2c7e449826309c5 0x13c4279805905f9 0x2cd60c7827a964b) (w 0x134a461c8c30619 0x27d25a0c16105ba 0xa5c37b49f58262 0xda42ab4b458e12))) (q (q (w 0x21441ff820909de 0x16d42f785f10b3e 0x27f616489fc8aaf 0x125c5a3c41b0889) (w 0x2cc08e81150676 0x24862a38920969b 0x12825b0c16d1735 0x147a53ec46f14fa)) (q (w 0xd3c5434b69866a 0x1640c84a239446 0x2372543c4f309e2 0xab25b5c5950b36) (w 0xc3884b6f841a 0xc36c4b7d8e1e 0x2e2616489949703 0x23ba5c5c7d50bc1))))) (q (q (q (q (w 0x2b6a477c2e30a5a 0x13ea56dc9cd0006 0x6417f4b978b46 0x14d42f24b9b86be) (w 0x171c22245e588a2 0x2c7621d8b1c973b 0x2e7e52280591705 0x2e864f2843d07b1)) (q (w 0x167c2df895707f1 0x10a418b45958b2a 0x16bc0748a5892af 0x1c8c001872094b3) (w 0x2e9e1c58afe974b 0x189a5d6c7d904a9 0xce42ad4bb39432 0x51427b455b8632))) (q (q (w 0x10e41944bb78282 0x5140a088f2977b 0x1fde13f87f691e7 0x25c421782b30925) (w 0xe645564bcd870e 0x1b842028ab10652 0x1b64557801f179a 0x226c3778a7508fa)) (q (w 0x9ec35282970d1e 0x440a1801b0526 0x14b427b82f5002e 0x5040a285b709e6) (w 0x2ef62208bbc979b 0x216429484cf0dc9 0x12841ba83990fbe 0x75c2348405177a)))) (q (q (q (w 0x22b417a82e3027e 0x2abc00f84f703ba 0x13cc29686ef0db2 0x6c0a081450b6e) (w 0x1b920ebc0170022 0x27f42b183090d82 0x75c370813f070e 0x226c37784f705c6)) (q (w 0x14b436c8bcd0f6a 0x5040a285b709e6 0x77623488de83af 0xc3c1098a1d0d91) (w 0x4fc1c389711566 0x77437046c18282 0x1a3c44d86ef0d82 0x14b45e681d70f6a))) (q (q (w 0x16dc27b84f305c6 0x5c00881450282 0x4da0ebc6e90036 0x4de0a28141002e) (w 0x101c360c43f0941 0x14b422386e10012 0x5043da877d036a 0xa5c5c08017028a)) (q (w 0x16c42dc86f30d4a 0x1ba40eb86dd026e 0x2600d80170022 0x9620dac43f07b1) (w 0x50c36687d90b5e 0x6c008868d027e 0xccc19741d7802e 0xf6600181d6865f)))))) (q (q (q (q (q (w 0x111c1fc46dd8dba 0x1a3420183b50efa 0x226e00b801b0022 0x226c46fca750d1d) (w 0x5c00d80110d1a 0x1a9414b88de9137 0x1a3444d829304f6 0x4400d81410286)) (q (w 0x285422f489b802e 0xb24514848f0cf2 0x157425782b1033a 0x1ec437085fd085e) (w 0x11f42fa85f10b3e 0x9ec35282970d1e 0xf940a081430526 0x1b7437485b71136))) (q (q (w 0x117e00d80170022 0x27e436680f504b1 0x50c2c6859f0f3e 0x17c5b248df827e) (w 0x28cc41b830900c6 0x12bc34382c9059e 0x17ac2fe855d0a02 0xb8c241842f11be)) (q (w 0x16dc479889b0d1e 0x5c00886dd0dd2 0x1b92257c0090036 0xdd43ef885909a6) (w 0xca45b68bbd0942 0x10143d88ab10b22 0x51409f84af0dc2 0x1a3c23e83c305c6)))) (q (q (q (w 0x16dc47982f51136 0x5c00886dd0dd2 0x1f7c3f944af8036 0x4427e84d30bf2) (w 0x11623f9c145027e 0x1a2c514828f851e 0xca45358b6d0fe6 0x1ec455885910752)) (q (w 0x5c00d86e1080a 0x441e182f50b6e 0x2032194c44707ca 0x28cc41b806300be) (w 0x1a1c2d6868b059e 0x36c128828304b2 0xd64194842f0d9a 0x17642e087b50efa))) (q (q (w 0xb8c09f8143095e 0x1ba42db88f31136 0x5c00880090dba 0x1a92194c45f0036) (w 0x1ed4149829704f6 0x5c00881430036 0x13fc37241418282 0x2acc2b186c90a2e)) (q (w 0x2c1437786e1070e 0x6c0a0868f0a8a 0x139429680170022 0x241948017144e) (w 0x28aa004c6dd0dd2 0x50c12c41418442 0x1b320a1c6cd027e 0x1ec4370432981b6))))) (q (q (q (q (w 0x2ec132445f90d6 0x2034302819d0ada 0x2864176866d0cd2 0x276448b84ad1452) (w 0xa0c343817505a6 0x16b434584ad08be 0xca40a1858b0b22 0x4400d869f0d4a)) (q (w 0x1b341ec81d7002e 0x1a7c36687f70012 0x5c00d801107b2 0xdac1b88b108013) (w 0x4a200bc12f0b66 0x50e1fb820b06d6 0x22220ebc35f05fd 0x1e0a0a2c145027e))) (q (q (w 0x2802105c2c30a36 0x1b542eb43298852 0xd0c19c80b286e3 0x10dc25143d985be) (w 0x12be28a810288bf 0xb242b6858312d9 0x1b7621f8a5889cb 0x1a3a374c2bb1579)) (q (w 0xffc223847d0efa 0x1bbe00482bd0576 0x16cc3538a9d0d1d 0x1a3a377c6ef0b6e) (w 0x16ec2d986a5052e 0x1fde1c38b228fe7 0x11ac5a584030d1a 0xc941ff83fb088e)))) (q (q (q (w 0xaf418d831f0576 0x1bbe37787f30012 0x82a3f9c47d07fd 0xaec1ff420b8866) (w 0x111c3d74889857a 0x237e2e088689137 0x26b2479c07f0229 0x134a4b6c5af084a)) (q (w 0xfaa457cb57115e 0xf6a4fcc3b11772 0x10a45a584070782 0x101c0da4a01884a) (w 0xe1c224848c836b 0x16ac0da8b4b143b 0x170c5008869134e 0xc34682bd0572))) (q (q (w 0xc6c18f86ef139a 0x6820dac009064a 0x1a1c30f82171656 0xb5417486a709fe) (w 0x2044269865f028e 0x146c2268b670b56 0x175c24689a70a2a 0xae415f855d10d2)) (q (w 0x1bbc4e680030d1a 0x24192831b063e 0x1ad20dac387036a 0xaf415c81b512da) (w 0x1bbc4e680030d1a 0x24192831b063e 0x2d2c2038af8836b 0x2734001868d036a)))))))) (q (q (q (q (q (q (q (w 0xc9418d831f0dde 0x2d2c21f80090572 0x2734001868d036a 0xc9418d831f0dde) (w 0x101c45141b58012 0x1e3e2e8878e9147 0x101c5a583870926 0xaf415c86b511d6)) (q (w 0x27340da80030d1a 0xc9418d831f0dde 0x16bc4d64a018012 0x6d42e98a00935b) (w 0x174e2d78a40836b 0x280609185350f5d 0x37e06780df0d3d 0x289e03780690d3d))) (q (q (w 0x290603680730d3d 0x4f252cc0b704cd 0x4f62fb8407087e 0x262e25684df1315) (w 0x16002876d1469 0x24823b6c4310925 0x8844b8492185ea 0x26164c283de95f3)) (q (w 0x132a01cc03d0071 0x8840d04b238a42 0x3fc28380fc96cb 0x38401881008a0f) (w 0x3743a645078a0e 0x2e042018aa69703 0x2a9e3a683b50b56 0x1d345c0840301f5)))) (q (q (q (w 0xdb420b892c977b 0xdd4171857507ee 0xc4418682130eee 0x51c38481a7127a) (w 0xb044c28a8907ba 0xed420183df0992 0x1d8c3a68b810b56 0x24b65de805d154e)) (q (w 0x24b403a89a30d89 0xed420183df0582 0x1d8c3a68b810b56 0x24b65de805d154e) (w 0xfec20b836713c9 0x268e2db83b51416 0x2a9e18489af0919 0x2ef6221843b0025))) (q (q (w 0x22762db82f51139 0x1dc201cc43f0071 0xd0c08e4bcd8fce 0x277417083d717a3) (w 0xf5e201803d076a 0x2c225e6cbcd0ed5 0x2f342db83fb05f6 0xf416083b5028e)) (q (w 0x1d3449683d707aa 0xf562d78a02807b 0x2e041ef85af0e39 0xf63a6803d076a) (w 0xf21ebc43d0ea9 0x273a01ec74d0806 0x101c283475583f2 0x16ac0b445078ec6))))) (q (q (q (q (w 0x25820b4c84707ba 0x24b6221843b1372 0x24b4501c105022d 0xc4034868f01ba) (w 0x69c11087770426 0x1d4384805d028e 0x1f2607b87c8925b 0x13242fd80a90af5)) (q (w 0x5a41ea8985087e 0x17cc56b85ab0f92 0x84c1108777125a 0x1c2434783b9034e) (w 0x51c379807500d2 0x5a6018805d01ba 0xf5602e89e30e11 0x116a264c7330e39))) (q (q (w 0x1d8c1c48493084a 0x1b434784c9080e 0x5a436283d50376 0x3e20b4c1470062) (w 0x132606e871d0506 0x3ea399c74d02d2 0xe9a3e4c0dd080e 0x16f417c818d0f3a)) (q (w 0xf3c26289e50b52 0xe543e743cf8b56 0x14844b0808b098b 0xf3c58945bd8dbe) (w 0x131428443cf8b56 0x22e18c85530116 0x204149831d0d89 0x22c2408961025e)))) (q (q (q (w 0x130c26389ad0b32 0x79404b85bd079e 0x41c07d868f0b9a 0x9fc12681050212) (w 0x7ac3b187090de6 0x46406e85f315ae 0x37408e80dd01f2 0x2545e389e08117)) (q (w 0xe241c386c50eee 0x123c2498961088e 0x22c21284430876 0x1b1204bc7c90ec6) (w 0x26c31380ad070a 0x56c38e409b83e2 0x7940838114879f 0x11341ba809b079e))) (q (q (w 0x123c24989610892 0x47421284430876 0xe204dc0350de6 0x25c04d8763080e) (w 0x1d6406e81690e66 0x47201cc74d007a 0x26e01a809781ba 0x2ec459584490c3d)) (q (w 0x8841ba81a1091a 0x278404a8777015a 0x2584098834b0d8a 0x10fc221843b0ec6) (w 0xc401a809b084a 0x4ba01ac709028e 0x2ac1b089191266 0x5a604a89e1015a)))))) (q (q (q (q (q (w 0xd8402d87bf0161 0x2bcc094868f06ce 0x2540b48ad70222 0x110c21d86c512c2) (w 0x1f243b1808b0262 0x1d6401a8709028e 0x1e0457981628117 0x1b14034868f020a)) (q (w 0x37401a808b07aa 0x1d3401e8759028e 0x4c428340358072 0x13240dd80750d8a) (w 0xd63a68039006a 0xf7201cc4611561 0x15f4549403d8876 0x58e16e86ca8117))) (q (q (w 0x281a0b4c0dd1145 0x23c3ff87fd0402 0xf3e2358b5c8377 0x124a1eac5f71325) (w 0x194a240c42f11aa 0xcb2261c8f713d2 0x131620b83610676 0xf0c21287d907b9)) (q (w 0xb5e16b8a8e898f 0x13261cc83930659 0x1ec2283c1d707ed 0x14d438245bd8b4e) (w 0x17ce1ca832c8b9b 0x1b7e040839b141d 0x2be2379c3390659 0xcb2399c71b0e7a)))) (q (q (q (w 0x128a3c0c391072e 0x8fe4608b29047e 0x1822282c36b0a09 0xe1c2b1402d805a) (w 0x1ff6084832c8f7f 0x1c52451c39b0659 0x16441948c190d2 0x31a02cc4f109e6)) (q (w 0x2e8419648338496 0x10742d449198b56 0xf7a060c0c107f2 0xed406083dd1346) (w 0x30625885b70b56 0x2f0a20ec5b71241 0x10ec19649218a42 0x30600780c0925b))) (q (q (w 0x2586202840716f9 0xf7419c85ab05c1 0xe9c39c499387b6 0x1dc0e381b3061e) (w 0x1324196836306be 0x17400a800f06ea 0x3ec4c9833b086e 0x3441dc800f01fa)) (q (w 0x1ad2007c0030e1e 0x294037806916e6 0x4c435840a5898a 0x100c1fa41b3872a) (w 0x161c3734993876a 0x29145cf82fc8dcf 0x278621c87809347 0x1c44001843f0e1d))))) (q (q (q (q (w 0x1c442db87b093c7 0x10dc20c870f0006 0x2e9a547c33b065a 0x12e438a84b111ae) (w 0x69c467856902d6 0x1bd41118065034a 0x8745d944b98e36 0x21a42b4857d0b86)) (q (w 0x24dc18f421d8a2e 0x1c44001870f001e 0xe9c27881890b6e 0x87438a84b109fe) (w 0xd8c1a583750d9a 0x12e41c986b106be 0xd8c1af83930d62 0x10941ba8497151e))) (q (q (w 0x259c051400f8e36 0x1b1c52840a38ef6 0x1f7426984fb07a6 0x1c542c6859d0552) (w 0x145428b85eb1556 0x2ac10985690bfa 0x16c443b80a3178e 0xdd436681c10e3a)) (q (w 0xd941b18713084a 0x111406e83a5014a 0x3c4f9839f0642 0x28e38d84c50676) (w 0x28c38885b71325 0xe7c4f98321088a 0x3e19d84c5001e 0x36419240a393c2)))) (q (q (q (w 0xbec0508115019a 0x16dc36683ff0252 0xe8426284190836 0x28c19d84450642) (w 0x13141af89928383 0x70449681c10b6e 0x6cc19641c18676 0xc38784930876)) (q (w 0x10941ba81c10e22 0x28c389800f0676 0x75c0478128801f 0x32416183cc8147) (w 0x114429d81150c4e 0x284149871d0f6a 0x28c094812b0842 0x102c20d843b0e1e))) (q (q (w 0xcec2628395065a 0xdd40078717091a 0x100c1fb40a1884a 0xe84190835f088a) (w 0xcec26284830142 0x126c24b823e8143 0x28626280a10e26 0x2aba051c7930f11)) (q (w 0x1ac4051871d0e7a 0xcb42648b9b06c6 0xcec262849b0872 0x6ce00780a10e36) (w 0x2a740e0c2970e15 0x1e241fa871d0b76 0x27cc1908445076a 0xcec26281b3073e))))))) (q (q (q (q (q (q (w 0x3c38b80a10e36 0xc8420184448367 0x2840d98497073e 0x2aac19640a18676) (w 0x84c5708ab28367 0x2f1c0558613161e 0x2c74052832d06ca 0xdd4246881b0d62)) (q (w 0xc387833b098a 0x3c38b80a10e22 0x1c4a007c70b084a 0x1c3c00780a5887e) (w 0x3e05087110006 0x6ca0ebc0a113c5 0x75c2fe843b0552 0x1c3c19d855d001e))) (q (q (w 0x3e05087110006 0x4c43588b1d0be5 0xcec21283750926 0x28438880030e1e) (w 0x1e020d9c00f0e36 0x6cc38941d7886e 0x1c3c007871b03ae 0x3e05087110006)) (q (w 0x3c38e81a90149 0x28438880030e1e 0x28a007c42506ea 0x2ec2050c36306be) (w 0xb040b440a38a2e 0x9c3088066814b 0xcb2033c309061e 0x1c2a0d4c47508f6)))) (q (q (q (w 0x15fc1d486eb116a 0x75e0d483f68367 0x25aa10ec0950659 0x8ac11881e5053e) (w 0x218a115c5bb0d9a 0x13f420e423f8586 0xe8629f85e286c7 0xddc2ef83550611)) (q (w 0x1a453343a588a2 0xc4402382f287eb 0xddc24644198612 0x256a24bc451083b) (w 0x3c251449b80e2 0xbec53f44b9894e 0x14fe0708922898b 0x14fc1608af50d69))) (q (q (w 0xfe4171858b061a 0xed40d481d71662 0x75e221805d0806 0x162c160878507f5) (w 0x1f641da83dd07b6 0x17420183c303ae 0xf763ec80fa83af 0x75e20181d71531)) (q (w 0x189a1fdc5b707f1 0x17042f187af03fa 0x1184233832c8b87 0x5460a8803e88c3) (w 0x1ff22f9c43b0ebd 0x1846097812b012a 0x24c35a815103c9 0x2cc0558339011e))))) (q (q (q (q (w 0x1b3408b81070ef6 0x23c05741518102 0x1e162e38a088ebf 0x2e2a3c4c2970639) (w 0x8342ac47dd8a5e 0xdc1a182de8ab3 0x1ff61a68a228687 0x13ae1d883b309d5)) (q (w 0x2e3c0ba82b304d5 0x40c4fc8b5a8567 0xb8c2b7827a9037 0x15be1fc83f70b4e) (w 0xd9e17e836713e1 0x9ea431c0f7007d 0x16e40c58689041a 0x12c409a86f88d13))) (q (q (w 0x95209ac3bd002a 0x312137c24104de 0xee42cf85ad0962 0x4d427940c5877a) (w 0x16e406180c504de 0xea062c5ad0962 0x183c06b890b049e 0x3142d4828d0516)) (q (w 0x16b412084b10b72 0x5740698258818b 0x16b4120818b03ca 0x156209ac0c50036) (w 0x93c2f484cd0a46 0x9ec13b85a903ca 0x16b412080c30d12 0x1be41b480c50036)))) (q (q (q (w 0x16e4258813509e6 0x16b40ae82588187 0x4d434481e4826b 0x90400d80c50186) (w 0x316001869e8187 0xc3a1424f8d1a 0xa36240862684df 0x1d641b4c0030e99)) (q (w 0x57401d81348ab3 0x183e2d682410962 0x63c37c827f1151 0x93c12084b10b72) (w 0x290a127c84b0186 0x2c8c00c48a98b5a 0xa2c2d483b713ca 0x90427782fd04f6))) (q (q (w 0x213445481e50b5a 0x16e412781370962 0x9fc42448d78a8e 0x16b42588161057a) (w 0x219c15c4849831e 0x63c424890b89a2 0x16b406188d709ee 0x93c09b84b11152)) (q (w 0x58448548498b72 0x13cc278818f0576 0x4dc06185ad0962 0x1a4246bc5b9049e) (w 0x242c0b08923836a 0xf44268492d8b5a 0xa842d4815d026a 0x1a2413d88ad0bd2)))))) (q (q (q (q (q (w 0x12c4496818f0df2 0x4dc06185ad0482 0x212446b85b9049e 0x267c47a413591ae) (w 0x12c409a80c31216 0x254a09bc0090b5a 0x14a2127c5b905f6 0xb6c26680130a8e)) (q (w 0x16b425882b9133e 0xf4622388888543 0x16a43e285bf0bbe 0x1bbc18d82bd0d22) (w 0x200415084d102c2 0x62c296860f03ca 0x16e427b84f1176e 0x4dc06185ad0482))) (q (q (w 0xa862588135049e 0x7940c581cd0a51 0x133416d80131002 0x183c15d816109a2) (w 0x30c2d682410b72 0xbd4258824f026e 0x2a52061c1350542 0x30c008813f028a)) (q (w 0x12c409a824f026e 0x39401f40c38b5a 0x58416d84d2826b 0xc3ab41378b5a) (w 0xa862dc8b34828b 0x177e2d6815d15f9 0x17a6120827f1201 0x13f42f4884b1245)))) (q (q (q (w 0x39449140c38186 0x183e2d68ae28bd3 0x30e30780cf0185 0x1bf2067c0d30bd1) (w 0x183e37d85e98006 0x132a344c69916d1 0x25fc0f2469193ca 0xaa4238812e8ddf)) (q (w 0x1a462d586908df3 0x64061852716fa 0x1bbc258892305f6 0x63c00485b90ff6) (w 0x1be42fe46ef9246 0x15c2dc88510bda 0x248c37784e7031e 0xbe454046ef8552))) (q (q (w 0x207a37cc18f0b72 0x38418f47c58592 0x10f40e447fb81a2 0x1ecc59b481f886e) (w 0x1fe2051c0a30a6e 0x9140da48498b02 0x9442d6816104aa 0x212e2c386ec836b)) (q (w 0x222648b8ac90c89 0x12420eec5b303b9 0x200e59e848f1006 0x2af2456c3bd0d69) (w 0xe459c48d785ea 0x128402e849c9203 0x258454c80dd0972 0x1eec2238b7d087e))))) (q (q (q (q (w 0x1c2c54b87130b82 0xb1c207449d8e22 0x194c19786090206 0x114c163c53b1162) (w 0x5e4174877d129a 0x1de41d882c6881f 0x5e420785dd146a 0xb3418442c785d2)) (q (w 0x40c1988b0a881f 0x7f43d7432f865e 0x6ba496c77d1217 0x16bc3e541af88e2) (w 0x24de2d68b408f97 0x5a050c4790141 0x39c0b1401788fe 0xc4e004831282c7))) (q (q (w 0x285a23cc3410ab5 0x65c5d3455b852a 0x54c30d83fc92a7 0x186e310865282a7) (w 0x2f0a4adcad70239 0x804543496b8a2a 0x2a2a4bfc57509e6 0x13ca4c9c5f70b8e)) (q (w 0x16c42ce86010402 0x278e009892293c3 0x40a4f8ca790b11 0x193433d861f086a) (w 0x27ce00187448cf7 0x17e250bc33b0239 0x1a1634284a10722 0x25fa06ac0d51541)))) (q (q (q (w 0x16dc0b081570fbe 0x13f45e1863b0962 0x8f45b047df8b5a 0x290e16d8bc29447) (w 0x232c07f8053079d 0x12821e7cabd080a 0x143a465c39308ce 0xd3c3d7450f86a6)) (q (w 0x70c0f24a5186a2 0x138a123c5a5048e 0x2b2a533c1f903fa 0x160c29684e115aa) (w 0x1e344728893088e 0x2172449c2e90552 0x119422f485d88ee 0x28605084a688bf))) (q (q (w 0x29e6251833b094d 0x108a3c5c1750f15 0x288253fc1090872 0x1fc0f24a21943e) (w 0x171c23b85ee9503 0x219602188649517 0xeec2db847507fd 0xedc21b87b6951f)) (q (w 0x276e4ed86769527 0x27ea54ac47f0375 0x21141e649fb8b1a 0x1fd612087f4908b) (w 0x2a6620283bd1219 0x2032550c4310bad 0x20362c18a1905a6 0xc5c00386291659))))))))) (q (q (q (q (q (q (q (q (w 0x1e2c383ad075e 0x112418b83830ed9 0x1c521c1cbbb089a 0xd24295476d922e) (w 0x113c49641ef83de 0x1a8444489be8693 0x1f6449849178cd2 0x125413180ee9433)) (q (w 0x19a431286a10a82 0x1ff41c3837f0cae 0x26244c381fb1432 0x22cc2c183b10766) (w 0xba4387877907e2 0x1c2c2df8aca892b 0x9c19a81db0bae 0x10c41bf830f0612))) (q (q (w 0x111c34d869d0ca2 0x113c38e8449089a 0x4bc0e186728c4b 0xaa4565860110a2) (w 0x2d9c5b48aa08387 0x70c38581db0d2a 0x1b341878309004e 0x1c74223871705d2)) (q (w 0x70e38a871b089e 0xdfc24289170bad 0x15f425581c38386 0x15040f881fb09c2) (w 0xba429686251112 0x1c5c224844d089e 0x113422781c28c4b 0x7c417484d70892)))) (q (q (q (w 0x70e25684ab0afa 0x135c0e18625130d 0x2df42d5876c8387 0x1634565870b02ee) (w 0x1c7422383e50386 0x5de47282e9089e 0x9ec37a85ab048d 0x26640b581710e2a)) (q (w 0x7c40bb852d09c6 0x2df4174871b0d9a 0x113c38e85b507ca 0x14e43dd876682e3) (w 0xec42bf82e9065e 0x1cc425c41778766 0xcb20e1c5f707ae 0x83a32bc0391522))) (q (q (w 0x26ac1d346738d9a 0x69234ac2e3060a 0x21a40fd808b060e 0x1a544fc8b5b0c4e) (w 0xd443d983870a16 0x1c445158bb10a5a 0x65c259870f03ae 0x88438b85170aba)) (q (w 0x11a44b08a0a8117 0x10bc3588713101e 0xb243e288d1084a 0xf0c5be85170d9a) (w 0x1a52045c7170116 0x75c38889f90a16 0x1ecc31387050e1e 0x28ac5d881390a5a))))) (q (q (q (q (w 0x1c742e08b5f11be 0x15740cb84b30116 0x22e11087170a2e 0x28aa09cc30107d5) (w 0x1c4a0ccc5170332 0x1f04194870f02d2 0x2ec40cc87b30472 0x22c28b89950582)) (q (w 0x15144cc87168117 0x1ecc18841998a5a 0xb944ce42c5858a 0x12ac5ba81a28653) (w 0xf6a1a8c4bf0292 0x8c456c450b85b2 0x1a6e2c685ea8d2b 0x23021fcc59107f1))) (q (q (w 0x136443c47318b82 0x130e24484c289b3 0x1d9e18c83210889 0x1f02344c6550d11) (w 0x1ece34c83170a3e 0x206a3e2c07f10e1 0x1ad44b482e3065e 0x109435887e511c2)) (q (w 0x1c3c46f85170e6e 0x18ea3fec35d0006 0x148435a8aed02be 0x22d41968591077a) (w 0x13f41278363151e 0x1644521481b8962 0x21a62908b531416 0x235c19686cd08d6)))) (q (q (q (w 0x21c62dc84050072 0x21c423585f90971 0x1ad2438c713080a 0x10fc22d887311ce) (w 0x1c3c20384b107ba 0x16e425c85f909fa 0x1ad243cc70f080e 0x38406885a70542)) (q (w 0x1df416b89190526 0x111c3cc846f08ca 0x1c3c203871d10f2 0x63c35a40d18006) (w 0x21c406887108543 0xcc0b440d18e26 0x20fa3ccc0e101f6 0xe5c17284a1088e))) (q (q (w 0xb04170830d087a 0x170407d805d02d2 0x75c38887990fb2 0x1c6c4b084d70786) (w 0x1c4c06887150116 0x29441c7443d8e3a 0x28cc1848a2900ca 0xcb4171832b107a)) (q (w 0x235c235803907ee 0x258421e870f16fa 0x1c4c06887150116 0x20fa068c71d0b72) (w 0x20f41d28aa70986 0x1c5416787150116 0x3442e0842f09ae 0xa64301438f8e3a)))))) (q (q (q (q (q (w 0x147c22386930efa 0xd8c196832b10d2 0x12cc38e86cd0e36 0x10f641d877c874b) (w 0x10f44f48bcf0c35 0x2b041c783a50a36 0x10bc08185b916fa 0x34438e85c10e1e)) (q (w 0xe9631b8a64871f 0xbcc27d866302d6 0xc24031805f05c6 0x130e1c384d7127a) (w 0x2acc30dc5370c3d 0xb8c1974637870e 0x18dc38d89bf1036 0x125c21e84470896))) (q (q (w 0x40c24181970812 0x1c74259870f085e 0x32a1c7c38f01a2 0x20dc0148637875e) (w 0x27ac30c8a5d0f56 0xe3c38a82cf087a 0x1c3c068871d085e 0xd241588802871f)) (q (w 0x1c4421ec44f0efa 0x3441c781d70c33 0x231413840d18e3a 0x1cc44c1438f889e) (w 0x17842968b770fa2 0x1c3c138842f0526 0x17041c7871103ae 0x1bd40c3825d0fb6)))) (q (q (q (w 0x19ca1c7c71d01a2 0x1c4c068825d0fb6 0x1ff438a4673871e 0x9c4079871b0492) (w 0x61c12e87db0d9a 0x1c441c780d10dea 0x1ea4068c71d0ce6 0x169456340f3830e)) (q (w 0x3cc0cb87da8493 0x18c4eb40f384ba 0x18c1718350871f 0x92427d4351871e) (w 0x1bcc01f42498b72 0x1bc03c892b0166 0x1f643f28b1d0d6a 0x2cc007895a871f))) (q (q (w 0x1f6407980d1071e 0x1f9435a807900de 0x4741e9803e871f 0xf741c7823102ca) (w 0x1f64079806f00f2 0x2e8a0b2c7e50d6a 0x63c0b286b1043e 0x59607986f502d6)) (q (w 0x1041f88b1707d5 0x17d41b382e3088e 0xd440b288510492 0xc25985b904ba) (w 0x22c38d85450e22 0x34407986f516fa 0x279457e832c82cb 0x180441142498b56))))) (q (q (q (q (w 0x7b4266438f83ca 0xd9c1af86010a46 0x13f452289a30316 0x12c42dc8b83173e) (w 0xfbc03187bc8ce7 0x2d45d484eb061a 0x205440886b50582 0x63c17e83190696)) (q (w 0x16e457284f305c6 0x16ac25886f501a2 0x1c6c079825d16fa 0x21441b343198e22) (w 0xc6427684b10df2 0x1c545be85ab0ce6 0x16e406886cd02ca 0x2e6423185fc8de7))) (q (q (w 0x3437788510bea 0x13b437982fd002a 0x16ac33983190b72 0x1c5436680d116fa) (w 0x884403400d82ca 0x21d41c785c70492 0x1c6c37a86b50772 0x3cc5be85ab0ce6)) (q (w 0x62c0b586cd01a2 0x16e400684fb031e 0x560b287150962 0x171c300815f0491) (w 0x258416b42498d9a 0x16ac339832d0bfa 0x9245cc80e10d9a 0x3427d818b002a)))) (q (q (q (w 0x1c542588b7d0b72 0xf8217ec0d102ca 0x17d417e83b7082e 0x5407082dd0492) (w 0x62c5be85ab01a2 0x12c42dc800d09f6 0xdc200ac1650e2a 0x18041f0815f084a)) (q (w 0x11fc2fa859f0b7e 0x9262d586cd05ba 0x18c02f8b490299 0x2d411081a1034a) (w 0x543fd82490d6a 0x13ec0b5818b031e 0x1b34339871b001a 0x12c437a80d10b72))) (q (q (w 0x1c540798b7d0b56 0x149c348400d82ca 0x1ad443a85c7065a 0x12c42dc818f09d2) (w 0x56068854f0b56 0x1ac403487c90e25 0x88455786b512e2 0xe3c00a885110ea)) (q (w 0x12c437a85b90d9a 0x1c540798b7d0b56 0x1c6c2a8852d02ca 0x56068800d0a8a) (w 0x169c1dc82a104f5 0x565be85b9002a 0xe1c05ac9610e25 0x14541a285631176))))))) (q (q (q (q (q (q (w 0x3ce16e85ab0996 0xcb407984e91535 0x14b425885a7076e 0x1c545be85450e36) (w 0x342a7801502ca 0x14543df40f381a2 0x57c4b084d30e26 0xb74079838f07be)) (q (w 0x151438d801501c2 0x16ac006852d0aa2 0x59438a84b116fa 0x17d2006c0d10d9a) (w 0x155a00ac3ff09de 0x120c070c47d0bfa 0x265a079c00d01a2 0x167c2d385f509de))) (q (q (w 0x25842348b05121a 0x3442dc80f30e26 0x7b401f40f3801a 0x21c08e8a17067e) (w 0x3dc07a8601065a 0x1f340c584ed05ea 0x1b34428879f07fe 0x342e385a10b3e)) (q (w 0x3cc2dc85450bea 0x34068847d01a2 0x3d442f86b4810f 0x168442887cd031e) (w 0x151423e8a0b0bea 0x21c06885b90d9a 0x120c2fe40f3801a 0x1b345058557016a)))) (q (q (q (w 0x3cc006808701a2 0x3600680d108fa 0x32043c7d90239 0x652006c0d10552) (w 0xa4c2b740b58502 0x4ec38e873d0f22 0x11ac55e859f05c6 0x1c5c2ae84050f62)) (q (w 0x1bd2068c5bb001a 0x138c0b586cf0e66 0x342ae873d0e2e 0x9d439987da81e7) (w 0x3412e88b50b4e 0x111c47640f58b76 0x2f1209dc00d0e2e 0x1fa42f28971047e))) (q (q (w 0x1c4c07a81b30526 0x1cf41e18b7d01a2 0x3d609d800d0aba 0xb8c3c8829301e5) (w 0x2df4068871301ea 0x3ce1e1800d0e2e 0x1c74070c2a901c1 0x15745be80d101e6)) (q (w 0x2d456340d18786 0xbfc45a85a70f5a 0x2d623e854b0a9a 0xbfc2fa859f1169) (w 0x1ac404780b5002e 0x1c6c217812f0756 0x11f415485bb01a2 0x12e205ac00d0e3a))))) (q (q (q (q (w 0x11f42fb80f3880a 0x3d405a871281eb 0x2d6068871b0e3a 0x2e2418485fb14a9) (w 0x3d62ec8715107a 0x140c1fe847902a5 0xa7c13e81e301ea 0xb8c1e187170d9a)) (q (w 0xa040c085d90fe2 0x91c3b640f5801a 0x9d4367859302d6 0x1c5c36682e301ea) (w 0xf0c5be85bb001a 0x22da07ac2810302 0x3d445a83bd126a 0xf0c5be86cd0502))) (q (q (w 0x4ee575871481eb 0x21bc0af808f0d69 0x22bc291800f09a6 0xb04064804d0462) (w 0xeac1e383c90d62 0x168c1de813b085e 0x1c6c36685910752 0x15c055413b81a2)) (q (w 0x8c44dc82ff00d2 0x1ac2026c04d00fe 0xffc171804d114a 0x1c4c07a86f50276) (w 0x34438d800d0d9a 0xf0c5be80b50b76 0xcc36a8714809b 0x3ec41b81030062)))) (q (q (q (w 0x2ab432b86b501b2 0x1ec42d183a90b22 0x1e0420284a1084a 0x134202803916aa) (w 0x2d42dd80d10e36 0x220a026c3c316fa 0xef451c405781b2 0x8aa05ac0570d6a)) (q (w 0x3d6006823314b6 0x49407b807514dd 0x2d407a80af0166 0xe6c0408a0f07ea) (w 0x6a438989f50d62 0x16ec026844708d6 0x1c6c1e1800d16fa 0xcbc59b404d81a2))) (q (q (w 0x1ebc2f082990e72 0x1c3c0eb85c10e22 0x5da05ac00d009a 0x1e343bc85831312) (w 0x1c4439c832f166e 0x14ec026870f03ae 0x2d605a800d0e2e 0x22cc40c804902ed)) (q (w 0x3438b87390f1a 0x1c3c0eb8711089e 0x1c4422787af009a 0x346026870f03ae) (w 0x1c7400688930e2d 0x1c3c0eb8711016a 0x5c431340f5809a 0x297c247837f07ce)))))) (q (q (q (q (q (w 0x49600687170926 0x18a402483b301dd 0x122418b88b30ef2 0x110c1f0404986fe) (w 0xc2422382c10c22 0x2a7c02440ef891a 0x1c5c12e81250912 0x1c3c0eb8711001a)) (q (w 0x272a024c377009a 0x11241f3861102e2 0x1c5c2468447089a 0x1ac438882a901ea) (w 0x75c05a871d0756 0x124006804d0e1e 0x2d438e82a901ea 0x2b1c52987148093))) (q (q (w 0x3438b85930b56 0x1ac41c380ee81eb 0x1ce415483ab0092 0x1c4400687d901ea) (w 0x1c3c05a871d03ae 0x12141844049809a 0x10941f084950582 0x1f6439c80f50092)) (q (w 0x2d438e800d0e2e 0x13438781d70e22 0x29418440498e26 0x1c4425082e906ea) (w 0x13438781d7080e 0x3438b84470092 0x124026870f087e 0x7cc0fb84e281df)))) (q (q (q (w 0x204a07aca67056e 0x3439c41258b6a 0x13438781d70e22 0x54e20381c28277) (w 0xec40a982390e35 0x1c5409d83eb0c8a 0x11b419689190656 0x1c74006871708c6)) (q (w 0x12420380ef016a 0x13438781d70e22 0x160c15481248093 0x2d438e82e90ef2) (w 0x1c5c024871101de 0x13438781d7001a 0x174052830c8093 0x4ec026870f0f92))) (q (q (w 0x2b2c0b588b8814b 0x1de438e8447158e 0x3438b82e901a2 0x1c441d485a70b3e) (w 0x1343878049076a 0x175a006c0a50e26 0x126218848d0662 0x2d8a026c6550f65)) (q (w 0x1c41b40a5934a 0x2b4c1e640b5937e 0xebc188804700c6 0x8fc1bf82c3065e) (w 0xa5c4db87e9016a 0x1704387842f0bae 0x236a05ac00d0e16 0xaca068c3a90b06))))) (q (q (q (q (w 0xc04181849316c6 0x10bc006870b05da 0x287c34485d681df 0x3bc27085850afa) (w 0xf2441b83c7134a 0x1c3c217817501a2 0x2f0a077c00d0e16 0x17d42c685bf1072)) (q (w 0x13f42588a87040a 0xf1c38a85db0582 0x342ae870f106e 0x49638e87170a8a) (w 0x99409dc2950c05 0xb245b48b610d26 0x1a044bf415f8596 0x151427e84b1148a))) (q (q (w 0xac450a862682cb 0xd445b08265052a 0x57c0b28715059e 0xeb41d785d70a2a) (w 0x151409285870afe 0x16cc23e80ef0e2e 0x10bc5be855d0e3a 0x3437a870b0e1e)) (q (w 0xf9437a855d016a 0x220205ac71316fa 0x29841ff80c905c6 0x14b41ac87930f46) (w 0xe1c1058971091a 0x10bc2d982210006 0x1c6c2fe871d08fa 0xb0c31340ef8e26)))) (q (q (q (w 0x12c429685370986 0x1fa439989710b6e 0x88407782970bca 0xc5be870b050a) (w 0x1c6c04587150e1e 0x3437a8713016a 0x5cc02f8718816b 0x3438586390c0a)) (q (w 0x4963c785d681df 0x1a8416a82e90a85 0x11245b386690cbe 0xb9450c415f889a) (w 0x123421284290c4e 0x15a42b181f702be 0xe1c38a85ab0786 0x18c51a8b0282bf))) (q (q (w 0xca422682d510ca 0x2b5c043416585ca 0x24f425882c109a6 0x3bc16a80630e72) (w 0x1094214866d0cbe 0x59438a8a35091a 0x3438586f5070e 0x25c40fe826a810f)) (q (w 0xfa430f821702da 0x11245b3865f05aa 0x57c28a8165010e 0x3437a870b0786) (w 0x21e1c387150b56 0x10c428d81250925 0x1ce2043c387010e 0x2d82077c2e3148a)))))))) (q (q (q (q (q (q (w 0x1741624125946a 0x57e0ed80f916ce 0x13ec1718af116c1 0x99c14988c90b3a) (w 0x288c092844702be 0x4962d8835102d6 0x9a414a85851765 0x1134224815f04d6)) (q (w 0x1744e381a482bf 0x1e6c07680f90c12 0x1f640928a6302be 0x66438b85b106a2) (w 0xa1438e83c316a2 0x1c4c05a81d70e22 0x496006870b0dea 0x57e1b58273150d))) (q (q (w 0x13f42588a4508fe 0x176c2a289a30b62 0xfac2c189590e2e 0x3438586f50aba) (w 0x1c74388871501de 0x29140af8b8282cb 0x268c2d884fd0962 0x1c5c3128baa82bf)) (q (w 0x57a0b8c00d0e16 0x1bd42ae81710a8a 0x111c38880ef001a 0xfbc37385da82bf) (w 0x3bc0b2815f0f16 0x1c4409287150b56 0x1c4c05a855d03ae 0x1c7400686f50e16)))) (q (q (q (w 0x21c0eb871081df 0x1c4c077871b0116 0x1c42043c0b50dea 0x1c2c04381d7152e) (w 0x21e05a800d0e26 0x1c5c38a82cf1161 0x8cc2b985010a06 0x21c1d585fb0d62)) (q (w 0x145438787130bb2 0x22e0eb852d0206 0x1ed4045861b0e35 0x1c4c3f484970206) (w 0x22c00681c08117 0x2d61ca88a28117 0x1c4c045842f0e1d 0x22e389861903ae))) (q (q (w 0x1232077c34d0919 0x1c6c092c37b089a 0x280c0a8415f8e26 0x1ac419680750102) (w 0x1c3c3ec8131163a 0xdec212842f0922 0x1c74043871b02be 0x1c4c226834b0116)) (q (w 0x1d405a8ab482a3 0x124409886b10466 0x1c3c58e8377065a 0x22c38e80870e26) (w 0x10bc077415f8696 0x11340a8815f104e 0x239400240ef8e26 0x160ed860d0766))))) (q (q (q (q (w 0x1c2c1748b1f12a1 0x6741354151801a 0x156c2a0815102fa 0x3bc0458087032e) (w 0x1c2c2ae86a10c8e 0x103c16a4151801a 0x19a4002815107d2 0x193432e866d062e)) (q (w 0x121407784290862 0x1c2c2178087032e 0xc3a0a8c713001a 0x12140a882eb10ca) (w 0x546389800d0e16 0x2cc05880810439 0x1ac40afc23300ea 0x21c38983750712))) (q (q (w 0x1c7458e81510922 0x1c4c217870f0116 0x10c410d862682a3 0x1c2c0a8871b0852) (w 0x5460778713001a 0x47418980811129 0x13540e9811682cb 0x17f4358816500fe)) (q (w 0x1c740438b1d0262 0x1f6438784250116 0x840a88713085e 0x10c418b82eb0c1a) (w 0x1c2c51a80ef0852 0x1c4c0a88487001a 0xc3c013850c82cb 0x1c2c0b283f10612)))) (q (q (q (w 0x10a42188317001a 0x544245848701de 0x2d40af40278e26 0x1ac40afcb1d016b) (w 0x1c3c0a880270262 0x1c740438713085e 0x57c04340278116 0xeac358808b0e3a)) (q (w 0xf945be80270e26 0xac45da861e82a3 0x19a0afc9270bae 0x57c07680eb07d2) (w 0x1c5c22384490b62 0xeac309848d0926 0x3438585fd070e 0x22c38e8087032e))) (q (q (w 0x1c6c01380ef0e26 0x1054540402782a2 0x10bc24683750166 0x1b3423e872b0ef6) (w 0x21c03a808b0e3a 0x75c38789f50d62 0x19e38980270e22 0x1c440eb882d0e1d)) (q (w 0x3be38d8713004e 0xdac04888ad07fd 0x111c045871d0b66 0x246013871100ce) (w 0x244196840b0f45 0x21f424d80b30102 0xe2435880750466 0x12042498375069e)))))) (q (q (q (q (w 0x21c38980ef085e 0x75c38780670116 0x285a048c0270e22 0x116c1cf86b501b2) (w 0x2cc055800f06ca 0x17f4189807f09aa 0x111c395877b00ea 0x1ac4045871d00ce)) (q (w 0x1b3404887130262 0x3c51f4067810e 0xeec42e885b0546 0x1ac403a8233016a) (w 0x1c4404880670262 0x21c045871d004e 0x54c013c6cd0e26 0x1c4423480f280cf))) (q (q (w 0x17dc033870f0006 0x29a435a4067804e 0x2d40a18105021e 0x118421c832d1522) (w 0x29fa043c0270882 0x12843c083bb0b2a 0x1c2c14b802708d6 0x21c033871d001a)) (q (w 0x1e041db86d6810f 0x10fc3be84470942 0x1c44001870f0fb2 0x1c2c14b8027010e) (w 0x21e033871d001a 0x1c5a045c961004d 0x2af410782e30cee 0x9c006870b0d9a)))) (q (q (q (w 0xc38880670e3a 0x1272048c6f50e1e 0x21c142809103ae 0x34033871d0116) (w 0x21e02e87c880cf 0x1c3c1ed82c10622 0xdd401387110006 0x1c4400187d9001e)) (q (w 0x10fc23884a0801f 0x9c38880030e1e 0xc3878407001e 0x3e38e80270e22) (w 0x1282048c3210f09 0x71c28440b5880a 0xbd440880fd01f6 0xcb4160883d0192))) (q (q (w 0x109422083c70792 0x23e40ee870f00ce 0x16442d984691562 0x22c48685a30752) (w 0x3be013871d001e 0x134c07f81bd0de9 0x1c5402e80650996 0xc3c3588b6d0672)) (q (w 0xdd4264832d10b2 0xb8c07784a1111a 0x23e455885910b46 0x16cc234808b121a) (w 0x1c7400781dd0e1e 0xf804e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,712789),(2,8296488481604386996760089563545604),(3,38386567995596757633957943),(4,163),(5,216055242866692),(6,1499316),(7,1474686),(9,119860593524869),(10,5172633493308279950223075567976615),(11,140202162643134),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(19,1835188),(21,9445818456959444811983),(22,1823995784719384582),(26,139649050722388),(28,1108009218089877719),(29,73753035317191154599231637),(30,9002997515050207035540),(36,67076719624269),(38,4132521079208155906094),(43,14496702597),(44,609138438975003871658649239729),(51,1974452),(67,15101239305),(69,1777844),(72,77380661402831324217852123),(75,14765695116),(77,120960574595205),(80,77380661308245835498840271),(81,38387564236880225006968873),(82,184668476986793990),(90,1013431976714756304),(92,85233771711774290562687058),(96,571997517233665424539738456211),(97,127008962437301),(98,963850593599782997),(103,131953543258246),(104,9076798001586788524070),(106,1098999269854716051),(111,963869836059918422),(112,1148549861408956599),(113,26940786491401),(122,56629546836000),(129,8523710556),(134,69826572509239),(145,62128782958640),(146,508960090381541455),(154,7231938918596048126085),(155,8707894651364148945029),(156,423386199232225349),(157,26105864247),(158,140203907621077),(160,62129789771817),(162,131955757547605),(165,160531382312964),(166,160535408844804),(177,8449568142649289932933),(179,1026915284316102788),(180,15101239492),(183,572019281995890729),(188,56630687752199),(189,10846928735012546469897),(191,88859811120687052333850660),(200,819750800968704134),(201,1035927981531660455),(202,1035923583082487942),(206,27112497207),(215,140202699489376),(216,3006510),(218,8449437547606146334833),(221,628941247698933842576426467463),(226,126457663250599),(228,981897982156013608),(230,74357830281905344559308966),(235,14430150836),(236,918837137985609860),(237,1787976884513071108),(240,39034206461956),(242,102266259734690),(247,15906668685),(250,56628540219439),(255,119687714673270524670566414),(259,9076838540038198648975),(261,7583998029),(268,30239724142609),(269,62126098341920),(274,92368641335345),(282,9408924972660920434886),(283,6510190624),(284,508967787701157964),(287,53332018872397),(295,8560329705974398378119),(296,101167217803412),(297,98410451886118),(301,101167217877125),(303,7248511027),(304,6789217052029113639004),(310,572013783363805225),(311,123159530176599),(312,104465954168998),(316,1107989974287311029),(318,105015642783906),(326,3579073721000595406880),(327,3542202753600629358668),(328,26391030841351),(334,222105040134176),(337,140200551743650),(338,14899961998),(339,8449437547608159715461),(348,887298196832829572),(349,896305396087570564),(350,950348591616016516),(351,124804368744580),(354,6778626056),(355,572018182484320311),(359,6778691661),(360,1148517422460141730),(361,454917444138770437),(362,11953940565911384195142),(363,8449622214436684669076),(367,116561924366468),(368,125358017388676),(376,9408920472359358152894),(393,1153061708447334572),(394,140754602934447),(395,224306412503116),(397,923326993851793540),(398,53330475032593),(399,932334193106534532),(401,454889953395015685),(402,986377388634980484),(403,37936372719621),(404,53332153065480),(407,8523456582),(411,55531578957860),(414,9003056068993060839629),(417,14228693133),(420,69825498636335),(427,38387453479846891496267846),(429,508963388110798895),(430,69826572378191),(433,1085494519158989007),(435,77078245480472634096861318),(436,139652204838999),(446,436900846203306001),(449,1837530776884404256),(450,53331481591825),(454,508960090381090833),(464,110621398517234025747955790),(466,14499591228289475461124),(467,1071984270166769830),(469,6510313489),(480,10000318548),(482,12349513875),(487,1013428127484280994),(488,74356870735914802328141919),(490,77077913376038260135559344),(491,9445818456959042101453),(492,7822306793146197016708),(493,990910679573102740),(494,14496628820),(497,1144019320726470803),(505,135256373731543),(506,114358941220999),(507,122060287959238),(508,1108020213407482071),(509,1040453574210543826),(524,12027736550504988786756),(526,53332622934095),(527,1004423677880729740),(528,140202431144134),(531,572010485097603104),(542,8523620439),(557,1802387),(559,1153045214363582677),(576,53332018831392),(587,69825498677327),(588,463918594536169513),(590,117659959459967),(591,9408924968811891458255),(599,15905841244),(602,1148555359436914863),(603,32946955245681382145564691),(607,55531914207237),(610,1040450275608510599),(611,1098997070630109277),(615,1062977070777794724),(620,5152326318254418450844102759137416),(623,56631426015279),(626,62129185660948),(629,279800746077583395805943111686),(634,508966138299514948),(636,1026939476591943827),(642,15436669071),(643,8486502191785355911302),(645,8117540287063461625989),(647,8523472967),(648,140203839586358),(649,3726679202636424126496),(658,633898146676441616215547707565),(660,131957301805228),(661,130307430383788),(671,9002984002601855557765),(681,9076838540037728886919),(682,9445881505703953678511),(684,139652339761278),(688,119989097577945141587787799),(694,55531042127892),(734,135255031472307),(737,572008835762995276),(738,572024230469533743),(742,4685981962509256138798),(743,1004420926618452022),(745,8117553797861740028052),(751,8449626711987857039533),(755,2400302),(756,117659019157544),(760,1153061708313116862),(761,120410818642060),(767,213856219611140),(768,1148555905367113890),(769,3186734),(770,218254266122244),(771,77380144857964065150337196),(772,222652312633348),(773,3318039),(774,224851335888900),(775,117661972627496),(777,3800421136335905292304),(779,9408839378975273009287),(782,3318037),(783,508966687317016622),(784,572024230469156911),(785,3252503),(787,49483258363950),(789,3318043),(792,1153061708514443439),(793,3350817),(795,1243040231968645124),(796,3252517),(797,9003096605238333579428),(799,3350821),(801,3252519),(804,123709890871443),(805,3219502),(806,213861052039244),(807,3244078),(808,216060075294796),(809,3309614),(810,3350574),(812,135802035544212),(813,62129655373872),(816,21810896951),(818,179776191578188),(820,222657145061452),(821,218259904036963),(822,217709342736460),(823,224307217989731),(824,7231902889799566033029),(826,119989097609474187739865126),(827,572013782222954537),(828,3318111),(829,314470925675070935401983737902),(832,14027382852),(833,10847149437785720930344),(834,9371959421421166985423),(835,756685010740740136),(837,1026900988382969956),(838,954843394345042004),(839,1143994578694602878),(840,71335183677961896652873934),(842,1085469776657268881),(845,9445881518900643741918),(847,963850593599782998),(850,819735405523927094),(851,1035908187637710950),(852,1008886589873487968),(853,9408920472359358152767),(854,127005942538412),(864,1013431976446304464),(867,118757189099655),(869,7231862348606625349765),(872,77078245480486929828659390),(873,53332622925904),(877,9194569796),(878,123709488275637),(879,132504909897873),(881,120960709206197),(884,8302003196159423725700),(885,69827176546359),(886,47834259185671),(888,100616656552071),(898,51132995584046),(902,504463088360718382),(911,77380144857964065217847501),(917,17114579131),(922,959359089606967336),(923,7584129041),(925,4169419075903608242180),(927,1144039658134085701),(932,127006345191605),(938,69273460850727),(943,936845489248239751),(947,123160135106767),(953,123153758814262),(954,9076870067983295602854),(956,56631157776466),(958,8523595838),(959,14026326084),(961,59379802611780),(963,108313439240333),(964,572010482681323537),(965,463909248217456662),(968,572019281995808830),(969,1153061708313116883),(970,117661570228367),(971,1157557060730872023),(974,131407143362742),(976,9003002018649834406069),(977,4649007398023202455628),(978,977373484559269928),(979,77380661380308377741394082),(980,140200082071718),(981,55531511914532),(983,8523726942),(984,135255031472338),(985,15053047622286545895500),(986,8523726910),(987,1013430876733325493),(988,53330877685777),(989,69827176415287),(991,62129789829217),(992,7248502869),(993,12349513864),(994,1085481871016599694),(995,140202229817542),(997,117110337872019),(999,1085481871150817416),(1001,4686022490507923112012),(1002,67627347927078),(1003,117660160016424),(1004,1220692),(1005,12415582248),(1006,572019281995743270),(1007,4888650045273899197649841059971253),(1008,115460667506835),(1009,115461003051155),(1010,14295687315),(1011,56631627382820),(1012,69825498669118),(1013,10773353456489376055300),(1014,9408843893572164190248),(1015,572019281996005438),(1017,1148553159339819206),(1018,968375087236817062),(1019,62128917299285),(1020,69822679760934),(1023,9371954913422083604622),(1024,74357940935341591244529842),(1025,53332622557216),(1026,33854018585810625662386222),(1028,56631426146372),(1029,459392453443903494),(1030,3726625154492623298566),(1031,14765138053),(1032,73753330478608783041462468),(1035,178676679950412),(1038,1144036363358027918),(1039,8302030245798761267240),(1040,1098979476430561428),(1042,62128917037073),(1043,51682885673030),(1044,54431530385428),(1045,1080989267109191734),(1046,62128917225504),(1047,9445818464106941382829),(1048,9408924972660719100111),(1049,945858736420978835),(1050,604184865318429929673027035174),(1051,55531511914578),(1052,15905800284),(1053,53332622934079),(1055,4686022495456262340686),(1056,1026920776303419446),(1057,67076383940677),(1058,414377900196921350),(1059,66498890031610684440100996),(1060,69827243204646),(1061,47832447213575),(1062,8892375605650314944687),(1063,310770916827136005),(1065,62128917102660),(1066,495452588020785190),(1067,567514582789767214),(1070,17114554558),(1072,69825297104947),(1073,65591457671026627822321797),(1075,8560320698775009263749),(1077,828761844017274965),(1078,14765695123),(1081,1031445275444158597),(1083,1148553160883421371),(1085,936828446616682629),(1087,14765744276),(1089,118757189099653),(1090,114358941237381),(1091,9445746397716005118097),(1093,1022438075987558469),(1095,9002984003701568995476),(1096,9445818464106941358256),(1099,572019281996005463),(1100,120957890101393),(1101,14966317166),(1102,8523409190731657134287),(1103,9076811514592278274246),(1104,1108004270018969747),(1106,53331011903505),(1107,60480052568102),(1108,8892375604550803300525),(1109,117109934948499),(1112,572018182484344908),(1114,999917328870719671),(1118,9445818456959444779215),(1119,1153045214162247888),(1121,74357719596934549868150792),(1122,12818833502),(1123,62129185521700),(1124,9408965504507341160638),(1125,8302025743849005637777),(1126,12349513892),(1127,62126970511368),(1128,62126970707985),(1129,8781474434586324025489),(1130,5704917069),(1131,127008694264015),(1132,463922444504588329),(1134,137451705688242),(1135,69826572492892),(1137,101167216762901),(1140,122058542801031),(1141,972894631594852533),(1142,69826572509278),(1143,609139043474784617235405987911),(1144,77380661366797577248817318),(1145,95118091780241),(1146,118211795779765),(1147,69822142816288),(1149,122059683774609),(1150,43985028849681),(1151,62129655119889),(1152,74357239914028594581610629),(1153,60480052453414),(1154,123708951216273),(1155,9445881521099733065791),(1156,135252212621487),(1157,69825297113135),(1158,1148541614534877394),(1159,8228180198764080906376),(1160,9408668240540769550498),(1161,8892344050210917417096),(1162,120957353230469),(1165,792725353370058887),(1166,9076897086833086054523),(1167,13221568582),(1168,9003096602489420095684),(1169,131951194325124),(1170,9261364533069014925476),(1172,17114259637),(1173,932349588282679432),(1174,8523595823),(1175,572024229798355023),(1176,604181237950323938583386914886),(1177,860283745827127432),(1178,12349415557),(1179,8707894651364685815941),(1180,7248568412),(1181,59380406648868),(1182,62128917086216),(1183,50583239294981),(1184,495452590436704297),(1185,495452590638030889),(1186,125358352932996),(1187,118209647952019),(1188,14429888659),(1189,124804368728071),(1190,47832917008403),(1191,53332421550148),(1193,9003092097782495125521),(1194,122058542555271),(1195,1837521980522872908),(1196,463924642386993193),(1198,69822679752751),(1199,391843407506776071),(1201,14295687349),(1202,604184865318429929677389676624),(1203,792728651904958600),(1205,9003096602489420021869),(1206,959382182505652317),(1207,3579073717150761091089),(1208,62129789739056),(1209,125358017388685),(1210,9408924968812025708689),(1211,1026941675615436981),(1212,118761685901510),(1213,69827176046639),(1214,90712461066248),(1216,463909248687333417),(1218,73753072152125359902728340),(1221,56631627210784),(1222,59380540940324),(1223,56631426277455),(1224,77380661294669605875671081),(1225,1148550411634614491),(1226,59380540940356),(1227,968378385771675814),(1228,60480052568151),(1229,572024229395554336),(1231,108312969494662),(1232,55531578884132),(1233,9408924972111030304974),(1234,22542538678277),(1235,1026940575633997924),(1236,54432000286740),(1238,990909030104334517),(1239,118761684983879),(1240,1108007568621101235),(1241,26391030702085),(1242,9408947493956987895931),(1243,572024229395554366),(1244,1085481321462112396),(1245,1085494518219399313),(1246,68010121088617062100770900),(1247,4132561619851944771660),(1248,504464188006580270),(1249,9445818460806795624557),(1250,108862792409223),(1251,27112382505),(1252,69822209974304),(1254,981902380337037398),(1255,69273460850734),(1256,9408947493957323702462),(1257,91820294217736),(1258,50583642480708),(1260,463926292258414633),(1261,67103352950395507508174889),(1262,73752887684684622807072900),(1263,62129185644621),(1264,631425288912419899384035377314),(1265,8855419053362740609158),(1266,1031444175731146949),(1267,633902378211985201893505482950),(1268,1824027674583752780),(1269,1783495277937418316),(1270,1004420928631717972),(1271,62129185620016),(1272,302088200883787143912926838834),(1273,125358553464919),(1274,6510329873),(1275,14315123807345938309124),(1276,59379735519302),(1277,1130504673687797908),(1278,62129185759317),(1279,6107603012),(1280,69826572312624),(1282,463901001410486308),(1283,891803995416363143),(1284,633902378359595187678180262094),(1285,8523395679932774629508),(1286,120960037585041),(1288,9445881521099734130863),(1289,117110337872050),(1292,604181237950080740355016884294),(1293,463924644199129120),(1294,508960090381574231),(1296,31133049872302543160360964),(1297,247726019803668484),(1298,51683154124822),(1299,963850594338021462),(1300,6778740821),(1301,62129789771824),(1302,7584186385),(1303,828761844017234005),(1304,14610393325659088338985),(1305,55531042029576),(1306,51682885427219),(1307,8892375604549394137252),(1309,6198763614035793461288),(1310,56630687957060),(1311,936845491127328904),(1312,963863238788849750),(1314,1148550411634647238),(1315,92368977051688),(1316,74357461319989074437668999),(1317,152288400883788),(1318,1247550429136035916),(1319,12349218949),(1320,8523489359),(1323,55531914567716),(1324,279253416822349843),(1326,55531511914516),(1328,52232909922324),(1329,47832447107091),(1330,10773348925400146034692),(1331,56629546967087),(1333,67075914219597),(1334,122059683774639),(1336,125906229469332),(1337,9445881521099398504670),(1338,17114521813),(1339,68010194893611054587854996),(1340,1153045214564909261),(1341,9445881516150522241214),(1342,1013430876934627518),(1343,1126023616800710866),(1345,1153061708313141438),(1346,1108004270019068111),(1347,609138438975003871658447847592),(1348,9002984002601856114836),(1349,1153061708849963198),(1350,8523595831),(1352,999917878962151559),(1353,123709756711093),(1354,4543811937160664611776112098345095),(1355,69825498636343),(1356,140202833797267),(1358,69826572509246),(1361,13503584176538181550119),(1362,74357719596934552620417159),(1364,14496727049),(1367,7584202769),(1368,1108007568822436055),(1369,62129789599785),(1371,1085480221950484616),(1372,128108541542441),(1373,77380661380308926557970608),(1374,15101255878),(1375,65894242622850078675615876),(1376,135254628827351),(1377,1098997070630109380),(1378,69825901322327),(1379,140200014921894),(1382,2751758353),(1383,959367887847833764),(1384,31131869222127333206564870),(1385,11546080100356),(1389,981902380739707084),(1390,9408924944619749523601),(1391,160535408844809),(1393,134152700993684),(1394,9408911461862038323398),(1395,123709353820308),(1396,101165003055239),(1399,508963389520404559),(1403,1008923978503749780),(1405,1004359347591372841),(1407,604187283169807904525403889681),(1408,22542538801157),(1411,9408668240540567207968),(1414,572024230469492791),(1416,77078097870495646521802942),(1418,69826371133527),(1420,213311966978052),(1421,118759605313683),(1422,17114554581),(1424,981897982155816976),(1426,74357719601440902302318798),(1427,1148541614467727558),(1428,1153054010859307213),(1429,62127776063527),(1431,999917878961823879),(1433,69826371084375),(1435,572009385317466158),(1436,1013429776952729733),(1437,1022438075987951764),(1439,3984951637365737766958),(1441,1080990362929848399),(1442,1144014372185038888),(1443,1008927826794610843),(1445,1008926177124515936),(1446,65592047926295793587290248),(1447,53332153065540),(1448,463926292795285545),(1449,999917878962176183),(1451,130306893258900),(1452,999917878961668231),(1453,3542193746401240399948),(1455,572024230469533775),(1456,247720522111139844),(1457,12645793054724),(1458,62125158744100),(1459,1783478785128718412),(1460,1639371844329701445),(1461,16577446075),(1463,1144045709810942134),(1464,9076870067985173766183),(1465,14899372174),(1468,53332018872340),(1469,69825498636350),(1471,247724370938896420),(1472,139647976980564),(1473,1148550411634647206),(1474,9076870068535266394247),(1475,120960037789844),(1476,59380540940373),(1478,9445881521099398504638),(1479,463901001410486280),(1480,572019282398552126),(1481,1108020213407473862),(1482,549493036112338963),(1483,9076870067984168173734),(1485,1035947775090065607),(1486,9408970004258476425420),(1487,1148550411634647175),(1489,26391030841361),(1490,117661972742198),(1494,1098979476296319060),(1495,3173087706696638316548),(1496,62129655382057),(1500,7248535643),(1502,121510330744965),(1503,1787940598146211846),(1504,62129320009813),(1505,9003096605238333579460),(1507,122060622905485),(1508,67077793497165),(1509,6375989316),(1511,27113021503),(1512,120960037986452)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3424e8abd004d 0x3424e40ef801e 0x22c07d40f3801e 0x157c064830f00ba) (w 0x120c14787c114c2 0x19c38d8535004e 0x1c3c19783e50efa 0x3bc171800f03ae)) (q (w 0x34385829701e6 0xa5c3da4027801e 0x9c007800d0e16 0x3e23688bc801b) (w 0x210a013c46d0055 0x11b44e6402b8666 0x21242f0406788c6 0x22a2045c29702ea))) (q (q (w 0x257a077c4b109fa 0x164457140f39096 0x269c54a868a81ff 0x41c084810503ca) (w 0x1fc3728127025e 0x11fc4d3410f8102 0x11bc4d34143963a 0x11d44d3415188ca)) (q (w 0x2a41b9415388f6 0x814106805b0153 0x42400c812f05ee 0x1e443681190d16) (w 0x2f1c04081530126 0x57e049808102a6 0x2a20b2ca970e4d 0xd7c05840a980a6)))) (q (q (q (w 0x2a610180a900b6 0x640978205041a 0x21b408c868b0212 0x24c03c8081178e) (w 0x1e4101810e82e3 0x10ec43f410f8126 0x144469816482e7 0x43c05840a7814e)) (q (w 0x57c3a88093014e 0x5443ad81430ed6 0x5cc4d3836106da 0x592053c1710102) (w 0x1d6c053868b0fca 0x5c40a181510ed6 0x1e4040815f0ea2 0xa8c23f812c814f))) (q (q (w 0x4a60838128821f 0x49c372827d02c9 0x1dac09481530ea2 0x46421f875b021e) (w 0x1b9405381e5020e 0x5cc4d3809500fe 0x1d444f980dd0102 0x2372053c08102a6)) (q (w 0x79434585cb0496 0x254049808f134e 0x1e4040807f0dca 0x2a2087c0a7025e) (w 0x9f40f28b6f040a 0x2072054c6e50546 0xa8c13e80a903be 0xa944d340a98dca))))) (q (q (q (q (w 0x43c05380810152 0x2dcc34540a980fe 0x2a605380790152 0xa1c06381130845) (w 0x79434583bf0516 0x24c047811f134e 0x29c08780a9012a 0x1b9403f808100f2)) (q (w 0x189c31089be814f 0x2a63be85e106b2 0x31e08280cd0229 0x9fc56740a7814e) (w 0x11cc04840cd8482 0x43e2328a7e8123 0x14aa089c4731561 0xc3a34127868a))) (q (q (w 0x258c00641298ea6 0x546137874e8287 0x4a02cc0590af1 0xe64254415385b6) (w 0x11ac48084a082bf 0xc4402f880c82cb 0x235431341718592 0x5f65a3811482ef)) (q (w 0x35e12280d704b1 0x3ec02b80690579 0x62e2248a248303 0x142a0c7c51709e9) (w 0x2e1a0ccc013177a 0x19541c141a98886 0x3b417583f08367 0x70623e8a0a837b)))) (q (q (q (w 0x70e14b829510ad 0x71e1338a2304d5 0x2e5a0e9c2f30615 0xedc01e41d780a2) (w 0x77616486fa807b 0x4b604982ab0259 0x4b609688f305a1 0x2afa0f1c0d3020a)) (q (w 0x644f141ed8026 0x1104324843903e7 0x7ce00e81f283fb 0x231a101c3990941) (w 0x83616484e511c6 0x1b4a107c16d1381 0x640f6421d8892 0x8c629a861e8457))) (q (q (w 0x352123c64d13ed 0x5d45b240d5887e 0x145c28d82d48493 0x15dc2df88388497) (w 0x25b400642738bd6 0x37420180fc84f7 0xa1e23f87ec850b 0x1bea145c47f11f5)) (q (w 0xa6c33d429f8006 0x1ebc3da8bc908aa 0x40a14dc5c11666 0x112c217832f137e) (w 0x63c38042a188a2 0xace549800c831f 0x1e9425083970392 0xb5637f881f0786)))))) (q (q (q (q (q (w 0x194440286410d05 0xec43bc89c085b7 0xb6e195855d05b6 0x2944187805d07b9) (w 0xa5c16d83c30a1e 0x7243d7877d0532 0x111c23884650e12 0x1bfc1e187a505aa)) (q (w 0x100c1da8a7685ab 0x3216dc735087e 0x3a400642eb8dba 0xbf64dc81c881d3) (w 0x3206dc0db0019 0x10a42474245848a 0xc062c6892485ff 0xc0e29b897b0acd))) (q (q (w 0xc42185c3991379 0xfba18cc02b0702 0x299c27589f1017e 0x28ac18283070c0a) (w 0x18841818a311792 0xd742e0853712f6 0x2ec2190c06300be 0xc8430f86270702)) (q (w 0x145c335432186ba 0x182405f85891762 0xfb418286530c9e 0x114c1f58897125a) (w 0x17c2e083210762 0x10fc342405f80c6 0x56e0ad800c817f 0x320a7c14f0019)))) (q (q (q (w 0x96c006425784ae 0x9e613c800c84b7 0x3212ac2550019 0x944006425984b2) (w 0x396072800c84a3 0x32069c0d30019 0x16b400643058b5e 0xa0e141800c8643)) (q (w 0x320aac1550019 0x904006427f84fe 0x936126800c8483 0x32121c2430019) (w 0x574006415782ae 0x5860b0800c82bb 0x32196c8210019 0x23ac00643319252))) (q (q (w 0xd8647a800c86a3 0x321b2c9110019 0x252400642a7854e 0xdc6423800c86db) (w 0x321bdc9770019 0x284c006438189f2 0xe3e538800c8707 0x321d8c7b70019)) (q (w 0x1b8c00643bf928e 0xf9e56e800c87bb 0x321f5cb1b0019 0x242400643f1945e) (w 0x102e435800c87fb 0x32130c2610019 0xf1400642d185a2 0x103e32c800c878b))))) (q (q (q (q (w 0x3220ac8cd0019 0x2eb40064423926e 0x11963a4800c88c3 0x3223cc7c30019) (w 0x1f2c006448b935a 0x12562e9800c8923 0x3209ac1350019 0x177c0064137826e)) (q (w 0x33e067800c8937 0x320dac1b50019 0x1f7c00640c38186 0x12e63fa800c893b) (w 0x32261c9fb0019 0x37c00640cd819a 0x3fe07f800c81bf 0x3206bc0d70019))) (q (q (w 0x78c00640ef81de 0x4b6096800c83c7 0x32106c20d0019 0xe6c059400d8f42) (w 0x135620281128993 0xa3a0d3c223034d 0x17042f0877d06b2 0x2944287830e851f)) (q (w 0x5ac47784ce89c3 0x14542b3830f0b1e 0x254c0d282c1028e 0x233c0d388ff0716) (w 0x65c2ae822300ca 0x6945b8830e834f 0x36606c86ca89d7 0x13b621d844303e5)))) (q (q (q (w 0x14842bd8339099d 0x13d64f488ec89df 0x15945dc897b0c4d 0x17045e487af16be) (w 0x172412185a889f3 0x143644c82d08a17 0x1822291c24304b1 0x532293cb610522)) (q (w 0x9e20a6c5170bce 0x2c5414d452b84fe 0x150e59b877c8537 0x265a2abc3c101f9) (w 0x43a2adc5bb0b7a 0x3fc5a9410f8776 0x162c2cd82568abf 0x28623480a08adf))) (q (q (w 0x115e328867f08ad 0x1eaa2b9c35f117d 0x18c191457b9342 0x15ee164857a8647) (w 0xf241e68335000d 0x15fe4a98756800f 0x189a2c9c9e91005 0xee44ee45959336)) (q (w 0x16b612288aa8b53 0x16be0b0806f02c5 0x1a7c5748acd0d71 0x16f606d81008b73) (w 0x16e21c7c0db071d 0x9540a38161048a 0x16e606d832104a2 0x16e41c7c38f0df9))))))) (q (q (q (q (q (q (w 0x12c11e80f08b73 0x5d44c087f904d6 0xa5c32789c10c46 0x85e10b835a8b93) (w 0x8ae1dc83b70455 0x14321adc59713a1 0x3a45ac43b7862a 0xb6e200846b05b6)) (q (w 0xee61c9846f0d81 0x1a12200c5f714f5 0x233a2cbc5d908de 0x1c1c0b482c1010e) (w 0x10fc2cb8709093e 0xb52043c3b90d5e 0x21c16d86fd0906 0xce415981f285ab))) (q (q (w 0x21c40f80dd07b6 0x2f440f942db85aa 0x12a425085f908c6 0x21c40f80dd02d2) (w 0x21e20382db05aa 0x96216ac15b04b1 0x9041c142db82ba 0xbf21c1c6f70fb6)) (q (w 0xf9c286807f0886 0xbf636482d1163a 0xee604389f50dfd 0xaac14586df0391) (w 0x246a1edcb1d05fa 0x8447886870402 0x19b438186050aa2 0x1b4c30982e305ca)))) (q (q (q (w 0x4140de83871432 0xcac2218081022e 0x1c1c51a83050786 0xee435783db0bfa) (w 0x2a5c38482ab01d2 0x45e04386ff0706 0x45c0f982870aa9 0xf6c2fe8b1d0556)) (q (w 0x2a5c38483b90d5e 0x21c37f80e90706 0x22141fa8686822f 0x13b4246809506ea) (w 0x143403f80c7084a 0x1abc1ed811705a2 0x1c2407486c90772 0x21c37f8383152e))) (q (q (w 0x9640b58252822f 0xd7c14981e7140e 0x1a41fa828b0156 0x63a055c0950d0e) (w 0x56c06c81630582 0x1fc21280ab00de 0x3a418281e30a1a 0xb443838117088e)) (q (w 0x1b241c18a970e12 0x6ca055c0870dfe 0x58e4128131052a 0x1abc28680ab09d9) (w 0x1c2407486c902c6 0x21c37f8383152e 0x1c242fe83150e0e 0x21c37f8383152e))))) (q (q (q (q (w 0x1bb2055c117088e 0xb64002848b0752 0x1a1a002c32b0042 0xc5c22d800511d2) (w 0x111c195844316ce 0x26e2002c449089a 0x7220b1c3e700f2 0x2c74155800514da)) (q (w 0x4c44b74005888e 0x2ac00282fd0d5e 0x1c2408b844d0892 0x1bfc0748383152e) (w 0x112c17f4005810e 0x27a448587e8810f 0x1a4c34b89bf0c06 0x2ae2ea851f092e))) (q (q (w 0x111c5ac836d133d 0x1c242e082590f76 0x1bdc542859b0b66 0xd8401e81c90286) (w 0xed407484031512 0x1618280050dfa 0x71208bc4431419 0x2d1455e855b14fa)) (q (w 0x1bf4202877d0526 0x176400286fb0006 0x10bc41d85e2831f 0x1bec2e0818f0dfe) (w 0x2aa0c7c4d7000a 0x170421781030092 0xfd451d80b28093 0x1fc30b86868367)))) (q (q (q (w 0x1cac34a81b300f2 0x6f6364847d08b6 0xdd409886af0c1e 0x1c24217848d091e) (w 0x71600286fb031e 0x1bec0e287f70e0d 0x101425141c5800a 0x7220f9c46903cf)) (q (w 0x16cc20281131196 0xcf42d1890c8227 0x11a420284a10a12 0x71437f81f30bee) (w 0x80626b818f0e12 0x13541d18b9b12f1 0x80420281130942 0x16cc26b81f30bee))) (q (q (w 0x1bfc0c7870908d2 0x10141fc4113838a 0x1bfc08984690b66 0x17a40c78709038a) (w 0x43a089c0050df6 0x11ac37e410f8b8e 0x63e00286fb0006 0x264c2fb871f0391)) (q (w 0x1bf41b184fd0a8a 0x71600286fb0006 0x282c09781650139 0xa4c5a2884d049e) (w 0x12c4364877d031e 0xd8c2db85d909fa 0x1bec00186fd080a 0x2760898703000a)))))) (q (q (q (q (q (w 0x12cc04e80490dfd 0x2762ae80050df6 0x123437e83750379 0x1437d842f104e) (w 0xb8c37f89f50d5e 0x2743848a45038a 0x80a04ec1130e06 0xe40e4815f0f2e)) (q (w 0x1bfc20288cb0b6e 0x183c37d87070fee 0x140898703013a 0xeec09b81ec8073) (w 0x1ec40e082fb05ea 0x2a343848a99157a 0x10142db84b10d92 0x1bda0afc0050c1e))) (q (q (w 0x15a428a815f0186 0xe435782250716 0x27438387f70dfe 0x1437d81130e06) (w 0x276002860e8073 0x1ed2089c34f0f65 0x124a0afc709168a 0x1c1c1c38971056a)) (q (w 0x1bec217815f0a8a 0x596061852d000a 0x40c2eb89b50e11 0xb044298706831f) (w 0x63c28a84cb093a 0x30c54382050642 0x59427884f305c6 0x16dc2588039088e)))) (q (q (q (w 0x63e00286fb085e 0x63c37f85b707e5 0x1284160877e837b 0x282c171816109a2) (w 0x1bfc0de840507ee 0xe422386c9031e 0x2ce4250418f8962 0x1b242028a0b113e)) (q (w 0x6f62db8039088e 0x142c1de89c50d0d 0x4dc24d81c183ca 0x1c24364839f0672) (w 0x5740e041c58a2a 0xe1c2b1851509a6 0x2abc35781bd0dfe 0x1c242a887070a5a))) (q (q (w 0x12c42db84e709d2 0x7060c784fd0d92 0x70416086db07b1 0x1bfc4b88213070e) (w 0x139c55786af037a 0x140c784fd0e0e 0xd0c05941c18a5a 0x7040b0806f09a6)) (q (w 0x25c40e285150426 0x6f437f83870ac6 0x142968aaf0d5e 0x1c242a8854f0e0e) (w 0x63c27e84e709d2 0x14320dec4b10b6e 0x120c17882ab01b6 0x13f438484470d92))))) (q (q (q (q (w 0x282a0e0c039031e 0x70437f840500ae 0x70601c84470d92 0x71624186ab1049) (w 0x128417a81370745 0x1bfc2028abd1416 0xe2c2b48515038a 0x6f40e086af044a)) (q (w 0x12c401c84470d92 0x1c240c784fd0e0e 0x79c37f41378642 0x17e4310865313d2) (w 0x111c5a2820b0b82 0x63c27e87070072 0x4dc2ec80050df6 0xebc5ca41378186))) (q (q (w 0x6f63318418831f 0x112c228861f0f7d 0x19fa0e0c7030a5e 0x7161f284590c96) (w 0xe422383750169 0x2d41578566816b 0x14bc0e284130bc2 0x1c0c01c81c10dfe)) (q (w 0xc8426541c1826e 0xb0425585630a2a 0x7045e5898f06f2 0x14bc2ae80390a12) (w 0x1f520e0c1370e06 0xe1c0e2c3031656 0x7120f3c7030a5e 0x1bfc38180b50a5e)))) (q (q (q (w 0x2d609b81c103ce 0x70629d82990f69 0xc220e2c1370e06 0x2b4a0f3c2c306fe) (w 0xbb45df41ed8046 0x235419783af0622 0x2da428f83cd078e 0x5ec18742018206)) (q (w 0xd4c1a786eb09c6 0x10cc20687051162 0x193c34c86410402 0x5ee2e086550c96) (w 0x1437d80b5038a 0x4dc38180390966 0x1c340f8850c816b 0x1e8c53087c10192))) (q (q (w 0x1437d87090d92 0xebc17681ec838b 0xdfc0f38311079a 0x79e21782c3047e) (w 0x15742fe80db076d 0xeac35781e7038a 0x111c25986c9085e 0x4dc38183e50072)) (q (w 0x1bec24180b50e12 0x2d8c13341c5800a 0x32407c82b10fb6 0x26a4165805d008a) (w 0x13745e5830f0b0a 0xddc217849309c6 0x1bec0e2835906a6 0x4dc3818039000a)))))))) (q (q (q (q (q (q (q (w 0x7cc2fb8508838b 0x175c28a83210996 0x2d438481c50dfe 0x14244b241ed826e) (w 0x1c240f985f70e0e 0xd3c0e286ff016a 0xd4c1ac84dd0956 0x1c0c01c8bcb0582)) (q (w 0x1bfa100c321026e 0x2d438481c503e6 0x2b4c54c894a83e7 0x12ac0b085890176) (w 0xb2c28a81ed099e 0x29844ea87c10582 0x115c1d6840d0826 0x17dc38385090416))) (q (q (w 0x71437f820103e6 0xf9409b80b50e12 0x17a401c80050df6 0x5ea01cc0050df6) (w 0x207438181f10a5e 0x2a3455e82f506d6 0x1bec2af86f702be 0x119c2ec84b3000a)) (q (w 0x10145488a47080a 0x110421c81c908ce 0x1414f40b58072 0xb040b084ce8177) (w 0x14cc28a861f13aa 0x1abc1128aaf11fe 0x1437d8039084a 0xd2c381850900ae)))) (q (q (q (w 0x119c5488a990d0e 0x72405085f70e0e 0x101401c84410872 0x2ec37e80b50e12) (w 0x72405d86fd11ae 0x28601c84410872 0x2f3c329853b0f69 0x1a404784d8816b)) (q (w 0x5840ae86870626 0x15a41b6851509a6 0x183c2498447056a 0x1c1c2fe83870fee) (w 0xeac35783210ece 0xe437f84250df6 0x30c25880050142 0x106c1df86868177))) (q (q (w 0x11140b08b25170a 0x13f449084d102ca 0xe43b386ff0176 0x12c419080a1000a) (w 0xd0c19f817c8177 0x2ec2db809c826f 0x28401c80db026e 0x79c4df409d800a)) (q (w 0x125c3dd844b153a 0x2d1437b85c10206 0x12cc2d985bb0e12 0x183c37d8039084a) (w 0x2ee00280a10dfe 0x79c05a84f50155 0x4440d940ab8206 0xf9c1b6847d025a))))) (q (q (q (q (w 0x12343fb83750e0e 0xeac35780db0d92 0x2d621280050df6 0xcec1b683e70365) (w 0x1b2420d81110392 0x4b438380050c1e 0xeac35780db0d92 0x183c05a8447084a)) (q (w 0xcfc2654111800a 0x28242ce8b9d068a 0x4442ae85fd0a12 0x2ac38480b5088e) (w 0x274381860f0176 0xe43b384250966 0x1bfc00286fb0642 0xb8c51940398142))) (q (q (w 0x28632881bc813b 0x193405acbcb0839 0x1eac014814b0c6a 0x253c21782cf079a) (w 0x1bec01c870103ba 0xb3c37d40bb800a 0x44601c8701000a 0x9451982e31579)) (q (w 0x27fc18b863f0fd6 0x1bec25687e71012 0xe4380800503ba 0x57e08880bb0dfe) (w 0x401282f31465 0x194431f86630fd6 0x160c52b83ad062e 0xc441a68a3282cb)))) (q (q (q (w 0x9a43ed810082f7 0x10c022840501b6 0x940a586350bfe 0x295c0b2817b00ba) (w 0x1bec2c38583075e 0x1c0400281dd07ca 0x44405d86ff0072 0x12dc065404582be)) (q (w 0x12ec3f5863d0c3a 0x15b401481dd078e 0x1437d80390e02 0xa5452c80ca8177) (w 0x944301861d0fb6 0x16140a586350c7a 0x3240a380290176 0xe438080450ada))) (q (q (w 0x2c9a014c0050df6 0xa42bd40458f26 0xe438080050df6 0x221a002c0050c1e) (w 0x58416f402988de 0x2ee29386528073 0x8ac1f04111852a 0x2bfc2c581a682bf)) (q (w 0xa6459b417d832e 0x14bc54e88ed1792 0x11541ab41b38b82 0x223a0deca510a72) (w 0x1094139402f805e 0x8c0238ad2838b 0x1c82011c3110612 0x40c3974047885e)))))) (q (q (q (q (q (w 0x4de09b811c8393 0x7760098153146d 0x218a0f3c3bb1239 0x1ae20f6c2a702c2) (w 0x1c8a0f9c6b70006 0x2722100c5b904fe 0x21c18b865512f6 0x21e2e08131070a)) (q (w 0x1320e8c1d10009 0x169412a420394d6 0x55c00242258b1e 0x34c122825682af) (w 0xf9c51f82d0849f 0x294449842538f9e 0x145c3ad427388aa 0x88e11181a711fe))) (q (q (w 0x2b9a036c06d0009 0x9fc1b240dd81ba 0x11ec23a8b4a850f 0xa9e1ac89c0853f) (w 0x160443082cb8dd6 0x4744ba80ce85e7 0x4c19c803e819f 0xfe0ad887b00de)) (q (w 0x162c13b89d30829 0x36c13f824104aa 0x9fc23c800500ba 0xc378868c85fb) (w 0x11e417e8a41126a 0x9fc07e8405080e 0xbf606d80ff0fc6 0x14413b858b04a9)))) (q (q (q (w 0xc420a40518482 0xbfe13f80e501f2 0x3fc02887e30d51 0xbf413f80db01f2) (w 0xf443be430f85fe 0x9e414987e10d1e 0x9040348af70b76 0x9fc07f80f90012)) (q (w 0x1443f1801e8623 0x3e407f81430622 0xcc4187813101b6 0x7e17f82fd04fe) (w 0x14628e802b1329 0x40a139c2e504e5 0x129421282b11722 0x29413542fd86ea))) (q (q (w 0xbfe1718980814b 0x1fca15cc0090571 0xc1406b430f8b66 0x19e234806681af) (w 0xa7a188c47b1521 0x16cc048429f88d6 0x9e2fb80268123 0x32073c0e70331)) (q (w 0x1bc06c400d860a 0x6660048a0a81b3 0x78a195c305098d 0x14dc118401b8036) (w 0x562d8801483c7 0x58a118c3e30fc1 0xbbc0de40118022 0x6f6116800482c7))))) (q (q (q (q (w 0x12116c22f0009 0x140c002414f829e 0xbbe27f8004845f 0x1219cc5010009) (w 0x8a400242338466 0x89e11380048453 0x120d6c1ad0009 0x6dc00241b98372)) (q (w 0x1d603a8004836f 0x12039c0730009 0x1ac002407180e2 0x5560aa800480d7) (w 0x12140c2810009 0x62400241838306 0x61e0c380048313 0x120acc1590009))) (q (q (w 0x6ac00241bf837e 0x6160c280048357 0x12141c2830009 0x72c00241cf839e) (w 0x64e0cb8192800b 0x6520c8c1970321 0x65c0b34195832e 0x72e0cb850882cf)) (q (w 0xa6a03bc19700ed 0x15744a941978006 0x5f62ae817c8537 0xc7c19286e915b5) (w 0x2aa19ec0090636 0xc3c5a5868f085e 0xc6c15e82bb157a 0x12cc055c31f064a)))) (q (q (q (w 0x248c27e86a70d1a 0xae42018ac2867f 0xcfc1a6c5ab057a 0x2ac1a6868c867f) (w 0x226c45a40ab8966 0x1a3c29682090322 0x29142db84f709e2 0xaf415d8923057e)) (q (w 0x2ac3534209867e 0x55c26840ab8412 0xae419f82098642 0x1342055c0ab057e) (w 0x94a19fc22f0b56 0xd3603a861306ea 0x3ac0d180631441 0x26043c581750b0a))) (q (q (w 0xcc4352834d12b2 0x248c17483ab1642 0xc7c192831b028e 0x2d441a6413f827e) (w 0x4fc59080cd0d4a 0x9ec1b0869f0756 0xc6c15e82b91246 0xd36354831f064a)) (q (w 0x134c4ac85151271 0x248c13d813f067e 0x16ac15e82bf0572 0x1a2c055869f05d2) (w 0x1a9a09fc6a9069a 0xafc491834d046a 0x8140c842358576 0x68c07181a084f7))))))) (q (q (q (q (q (q (w 0x151427d816b14c6 0x2d4434786a70b62 0x38e15f8923152e 0x644129856b1421) (w 0x96427d80f70b42 0x8d42d8854504a2 0x2d4407186a7028e 0x2c8415d82bf1246)) (q (w 0x1a3c24584250756 0xc6c0a186a5152e 0xd8434f8325063e 0xaf41ef84070d52) (w 0xae407483050012 0x1a2c4d186a681c7 0x2a5c34780e3027e 0x1aa449181430d4a))) (q (q (w 0xd8434f831f080e 0xc1400482bd07be 0x3e2071c2b901d2 0xeac590813f80ea) (w 0x109435480e30506 0xc7c1ef848b080e 0x2415e831b064a 0x38e15c830501d2)) (q (w 0x1a3211ac22f0411 0x1a2c14180e307e2 0x248c15c82bf046a 0x1aa455e8ada846b) (w 0x38c3468235085e 0xc7c192831b0576 0x38c19e42358012 0x32c52680228637)))) (q (q (q (w 0x297441b8149017a 0x10bc16487ab1452 0xc6c35480bd859e 0x32e11a80e30d1a) (w 0x32c34580ab0189 0x2ae071868d0012 0x151400482bb09e1 0xce434782bf1246)) (q (w 0xbca062c5b11246 0x32e133826b03f6 0x1baa062c0c50d1d 0x32e2e082970196) (w 0x9da053c0a70d79 0x2ca071c5bb0502 0x1c603d81bd00e2 0x132203dc30504b1))) (q (q (w 0x39416a40b38466 0xbc20dec5a10b1a 0x189a11ac2ab0aa2 0x10c422884850606) (w 0x8a40f242bb8b82 0x14141ff42bf845a 0x11f4368812f0b3e 0x61413842d58b66)) (q (w 0x42e085883285e7 0x652071c18701c5 0x5644334303965e 0x4ba0acc2ef0962) (w 0x1e4218dc3f70a0a 0xd82192c7ef135e 0xa0c12842dd85ba 0x3940aa8250867b))))) (q (q (q (q (w 0xbe019802e82ab 0x40c4df88b11331 0xba4562832f16b6 0xcfe0d981630006) (w 0xc1a6c1430e85 0x15bc5c282b886af 0xa0c0ab8209049e 0x16ac25882ef02b2)) (q (w 0x83c0d2415981d2 0x83e032821f0536 0x12c427e839500b1 0x17c18c854280b3) (w 0x207215cc5c10a6e 0xae44e0836583e2 0x1aec08b8b4b012a 0x14b40ac8173041e))) (q (q (w 0x1eec375844708aa 0x1d0c2d580e9052e 0xcfc3ae85c10bb2 0x56600183570e4a) (w 0x145c107cb370741 0x195435185c10a3a 0x28c0a3833c8573 0x270415c802b0982)) (q (w 0x28e22a85c10a86 0x22405580991695 0x42408381e50106 0x1b8422d811d0232) (w 0x3ec2218408820f 0x2ac04c804f1696 0x13e40e81050212 0x454156834703b1)))) (q (q (q (w 0x8404f804f0256 0xc5c319860d0266 0x41c21281030a3a 0x32c15b80ed103a) (w 0x28c0f8853712ba 0x111c229845501b6 0xa5c3dd86eb129a 0xd5c39281590eb6)) (q (w 0xf942ec85c1067e 0x8ec03d826e809f 0x944141816d04ca 0x53c10a8b7e8147) (w 0x28c1688159828e 0x13c3b186e1052a 0x36c1ab872503e2 0x6fc12780aa8147))) (q (q (w 0xc1407c806d00e6 0xa0c001874301b6 0x1cc24880aa83b3 0xa0c0ec81cf00da) (w 0x9ba0e7c0030e86 0x6ac055824f060a 0xa0c23c806d00e6 0xb443b141cf839e)) (q (w 0x8b43708229009e 0x13c3b941cf839e 0x8a625588c283b3 0x9a4116c4bf16c1) (w 0x93e2c385830766 0x16140ce84bf0c11 0x3cc531826904d6 0x73c2ce84fb02d6)))))) (q (q (q (q (q (w 0x13c3b185450b62 0x9ac2c2822c84df 0x2324149894d04ce 0xfb4171844704de) (w 0x13c3b1824f07de 0x8a2116c1d9039e 0x16c425f82cd00c6 0x5ac58042298a8a)) (q (w 0x992114c1490452 0x2320ffc11103fe 0x271c0d281ff00ca 0x2c30a86050c12) (w 0x1834351853d16c2 0x8b407580ed0452 0x28c02787630eba 0x2d440ec81cf0aba))) (q (q (w 0x2992005c1d9039e 0x17fc3048635138e 0x1d72046ca6301e6 0x3ae17182e9148a) (w 0x13f40b5897d09a1 0x232076cb830962 0x3b43ae8175109e 0xc140e7830d0582)) (q (w 0xc3a180eb03b2 0x13c3b1800b0eb6 0x5d45c1875c81d7 0x18c04680ed82d6) (w 0x764005875b01d6 0x2e0e7804f0ec6 0x236325862d0265 0x3ae06d81570679)))) (q (q (q (w 0x2ba40da40f38eb6 0xc8414d80db0d76 0x1d6c079800b0ec2 0x1b840ef82d0836b) (w 0x2b20e7c04f0ec6 0xd4419d834701ee 0x15443ae40ad87c2 0x167c1d485ed0ef2)) (q (w 0x11dc4f280ad0b32 0xc4c1458447035e 0x1b8415180db0bfa 0x1aec049804f0ec6) (w 0xc8400187430536 0x1d6c079800b0ec2 0x6d437081cf03ca 0x9fc1208460815b))) (q (q (w 0x45c0d785ee836b 0xa4c03d859b0b42 0x2320d7c221056e 0x2b40ae81af0146) (w 0x1d6c190829b0d76 0x36c07980030e86 0x1d8c00587610bfa 0xb44c640ad809e)) (q (w 0x196c42b8179132a 0xad4329894d0aca 0xada016c5170562 0x16841108141120e) (w 0x94403d82830b36 0xb340ed873a81e7 0x24ec19984351772 0x19f40798147118e))))) (q (q (q (q (w 0x195401680db0c9e 0x17f4051804f0ec6 0x2b428b80030e86 0xb60ec800b0ec2) (w 0x28e1748afb1321 0x2b619c81830399 0x2aa079c17510a9 0x4e0098019003a)) (q (w 0x66032821f171d 0x278200ec58b0d35 0x5762a283d5105e 0x3cc171852d0089) (w 0x1292022c4691322 0x4a0d7c43708c6 0x2aa0e6c45f08de 0x1b6036807380e6))) (q (q (w 0x61614081850971 0x10520e7c02d0e9d 0x27f439381d982ae 0x1c9414187210e5a) (w 0xcc45d241df8662 0x8a60a7841483ff 0x1fdc223822d8626 0x7643b4424f8506)) (q (w 0xa0c20585fd049e 0x1adc03a8478849f 0x27b42fe822c84cf 0x93c116c2830bb2) (w 0xcd4224823884df 0x28f44fa8a2d155e 0xe1c13787410c26 0x77c12787470e96)))) (q (q (q (w 0x8340ec875a83bf 0xa0c0ef87430ec2 0x93e18085ea83bf 0x55c119807503a1) (w 0x74639386b3045e 0x240e88229050d 0xa0c1d5840b0506 0x4a0e8c1df085e)) (q (w 0x7643b2426f956e 0x195414a82b703ea 0xd3c20582830f66 0x10bc2408493091e) (w 0x7440ef855d0506 0x5c42e801283a3 0x7660ab8250802f 0x76409fc13f0d79))) (q (q (w 0xa0c20580db0506 0xae61f8875083bf 0x7460e8813103bd 0xd0c1e680c9026d) (w 0x2aa09bc42f0582 0x111c0aa8ae90036 0x10a41d5848f0d6e 0x12b44c58a1b0c4e)) (q (w 0x8dc06d80eb0e8a 0x4c413341df8506 0x7443a3828303be 0x295c0a3841483a3) (w 0x3ac3ad81df895a 0x7443a1875d0506 0x2d64039810083a3 0x2a64141840501b6))))))))) (q (q (q (q (q (q (q (q (w 0x99e0e8810188d2 0x2ac0fe839300e1 0x1c603f8469019e 0x4a45e0838f0ea1) (w 0x33e00182670eae 0x2af41e782f70aad 0x33c00484050506 0x198412542cd83a2)) (q (w 0x2cfa17bc38b145a 0x12b428b853313f2 0xc06174899915de 0xa0c186c7d904a1) (w 0x1d04180874502ae 0x33c3a3874b059a 0x22f453c8012819f 0xb362fb8405021e))) (q (q (w 0x17dc2008a8b0025 0xcce04a80128603 0x13bc00983911575 0x8be2fb822f02ae) (w 0xe442a581c5004d 0x17dc594810f0026 0x1d42087c5b308d2 0xc141838f03be)) (q (w 0xb420e2c2670252 0x18c40efc2830452 0x71436c85f708e2 0x4a067c1d1019e) (w 0xe320e2c85d0516 0x5dc2b441d18262 0x1ea20bbc7c10cb6 0x61e06781870502)))) (q (q (q (w 0x942071c24101c5 0xbbc0ab83210076 0xb043c142678962 0xc8426684d10a2a) (w 0x95a145c4b102ae 0x2b401d81e50486 0x12c407781570642 0xa2a12bc3390012)) (q (w 0x98409f428b85de 0x10bc0e8828301b6 0xb2405a8164827f 0x4fc3b482cf106e) (w 0x135c145842f07ca 0x143205ac42f019e 0x28b429486bb03aa 0x82428a8341084a))) (q (q (w 0xc84266803b0516 0x2425882ef02ae 0x4fe05a8761019e 0x4fc3ad82830419) (w 0x279a05ac0b50ec2 0x167425a413f8b62 0x11f40ef85b1015a 0x2d606780b50012)) (q (w 0xce42a2822515c9 0xc3eb82b882cb 0x33c05a842f0516 0x281a05ac0b5039e) (w 0x1ae17d818900d6 0x52080c1010169 0x169c0b582650526 0x964002823b0b42))))) (q (q (q (q (w 0x14a40f482df0066 0x1334268803b0682 0x12c417781570642 0xec5ab4005819e) (w 0xd04294828b084a 0x55c19084cd09a2 0x5606784b105de 0x543a887d70419)) (q (w 0x5600181010eae 0x2e0c11781ad04ad 0x46a019c9930b62 0x49c5c681ef0512) (w 0x20bc0ae8571057e 0x20c400983971122 0xce44c985f70066 0x33c00480150a8a))) (q (q (w 0xafc2924015816a 0x11c443b87a7027e 0x264c19c85450b62 0x5411640338bee) (w 0xa0c3ec80fc8077 0x89c10840b58812 0x15440c182ab0126 0x5401d80b48203)) (q (w 0xdb403882d08077 0x1cdc35b806b0202 0x1c8400287450e96 0xec2348009030e) (w 0x842002c015019e 0x13cc26182070372 0x60c15584b506b6 0x16c40ef80db0aa2)))) (q (q (q (w 0x33c00484710506 0x792002c0050076 0x53c05683bd0216 0x5541288225018a) (w 0x59417d80db0506 0x16c4002828301b6 0x562ec8009019e 0xa0c01dc0db01f9)) (q (w 0xcc00a840900d7 0x1600480cf000a 0x48c0d081fb10ad 0x7c583401592e2) (w 0x148a019c24104fe 0x8140f281a1028e 0x2d84132407182d6 0x2d65b18b78815b))) (q (q (w 0xfc19d83f51245 0xb5408f8767088a 0xdb403f812d0a1a 0xfe00486b301b6) (w 0xb8c26589810ec9 0x1e4c2f5830f0b3a 0x2ec42968515003a 0x16cc4fe838712e2)) (q (w 0x5340bb40c58442 0x2e3c2998025019f 0x40611080f30492 0xfc0e581370189) (w 0x24409883150626 0x17f4416801f0562 0x93a01fc47d000a 0x14b40a38445068a)))))) (q (q (q (q (q (w 0x25c400a850d0e4e 0x8d408489fd0fee 0x1acc06d8137025a 0x1764110801f0262) (w 0x5626b85b30012 0x694135804316c5 0x2984062c9a50123 0x215c28d87a302da)) (q (w 0x2acc5d8848d06b2 0xac41c38221085e 0x135c1f2810b8bb2 0xfc00285fd002a) (w 0x7c2e74015905a 0x5623e8014807f 0x33e110821b019d 0x33c080c2b10201))) (q (q (w 0x92408dcb8f004a 0xce11080330e4a 0x962067c0cf0491 0x1d72091c0e5122a) (w 0xce00a80050066 0x168430082db0eb5 0x145c06d85510b1a 0xa4c0bb82f11192)) (q (w 0x884004821b056e 0x14b40a04127800a 0x4fe190801d0eb6 0xa4c132816d0119) (w 0x50611d85a11192 0x96431681590c95 0x88c0a080db0266 0x17f4093813f0626)))) (q (q (q (w 0x38439280330b66 0x96200ac005002a 0x11f400a40339726 0x171c44e8012802b) (w 0xc412c40e18b3e 0x3ec2c881278b4e 0x36c5ac8923121a 0x4fe54c8469080a)) (q (w 0xc8416d4015802a 0x56612188008283 0x2920aec0150a21 0x26441498b7905da) (w 0x16cc23e82d501a2 0x17f43b781750ec2 0x143424d8b46814b 0x1da436184b1025a))) (q (q (w 0x10bc05e81370756 0x11f411a872b03ca 0x57405287610012 0x4fc06d8005002a) (w 0xc1988722802b 0x88408d40a5802a 0x1d4c00280a50492 0x42a08dc003002a)) (q (w 0x46c26b882d0006 0xc00a80a50e9e 0xa4c29540a5800a 0x7c2da8221056e) (w 0x5400280030e46 0x2e3c01280ce8217 0x24fa067c2210492 0x576088811b9366))))) (q (q (q (q (w 0x1744067866f031e 0x19540bb85170baa 0x42c110821b056e 0x2b7c0d040cf800a) (w 0x19b40b68639034a 0x5963e0865b02ee 0x5b4191809109c9 0x596105817702ca)) (q (w 0x4cc0b683a50c59 0x1d4408d81a7011a 0xac40b285170baa 0x1d4c2d882210006) (w 0x42c24180cf0202 0x1400a8003014a 0x50200ac015028a 0x1d142f580a58b42))) (q (q (w 0xe1c4b889ef0a5a 0x16cc3a580db0626 0x1d2c2ec822113da 0x1d0c2fe8005002a) (w 0x2d9a067c13f002a 0x236451e8bb1066a 0x298c0128605070e 0x5d40bc8249171e)) (q (w 0x2aa427541018442 0x14b43a285b10962 0x25c420489ef0e8e 0x17f43a083870146) (w 0x884198872101b6 0x543a180050e96 0x42409640a3819e 0xd540e1410b88ee)))) (q (q (q (w 0x1c8455782f70032 0x54002874b0662 0x51619388d0827f 0x25340a28b611745) (w 0x8841988721027e 0x143a580cf0e82 0x98c2b0413f802a 0x5964aa80aa828b)) (q (w 0x2214407809503f9 0x6c085830b02ca 0x1adc23880090fb2 0x54149813f0146) (w 0x5b433a862e82ef 0x5dc15b808d0266 0x8841988721027e 0x33c3a080a30906))) (q (q (w 0x5600280150e96 0x692051c01f056d 0x1540ca40cf9552 0x169c2fa8ac70a9a) (w 0xc3a02ac5b30b3e 0x15623e80550a0a 0x39403e815303d9 0x169c1de82bd0026)) (q (w 0x23c18787c70842 0x1acc47d812f0a0a 0x137c4e7407d8756 0x1ca403e8727095a) (w 0x17642e782930012 0x1c9c28a849c80fb 0x23242df80bd0bae 0xa4c00a807d0a8a))))))) (q (q (q (q (q (q (w 0x17642e7842f000a 0x694183894e80fb 0x273c1a781f90f46 0x7c2498481091e) (w 0x10bc00285d900fa 0x17643b981ff07ca 0x4ce09d8b1880fb 0x124a09dc1a1004a)) (q (w 0x44e240848f0226 0x10bc14a86550562 0xf9c55b81c4827f 0x4fc03e41538d7e) (w 0x1405e80150aba 0x8f405b8268827f 0x14b44a0875c816f 0x16fc2be85f51192))) (q (q (w 0x3b409d81a482ef 0x60e00280150eb6 0xf2c0bd819b016d 0x444164857b075e) (w 0x1f4002813f0306 0x189c1d680b8816f 0x176405b845d0e0a 0x67433c862b052a)) (q (w 0x11f40bb8183059e 0xa4c09f874f0b66 0x20a205bc07d000a 0x2dc19382d31366) (w 0x4fc03e80050306 0x18dc1e6407d8006 0x4a05bc2c9106e 0x11a42f785c71652)))) (q (q (q (w 0x2e620085f70b66 0x446149801500fa 0xa4c2388b290601 0x16d403e80150bee) (w 0x44600181110e46 0x4ea05cc0b90029 0x4a45c781751286 0x2e4541852d0a8a)) (q (w 0x1400a85f70526 0x2aa03ec07d0222 0x71455b808f00de 0x1acc1f3801b025e) (w 0x7c392831d007e 0x1400485d9056e 0x2d2088c07d002a 0x2e3c0ba804301a2))) (q (q (w 0x2aa05ac42f0236 0xdb4037813b80d2 0x2ada09fc6bf02a6 0x2ac1f3815380de) (w 0x127405e80a70d7a 0xbec17a85150026 0x16fc2e383ff0bae 0x4fc2a288c90b3e)) (q (w 0x10bc08d81c7016a 0x16cc00a8009063a 0x44403e800504ba 0x14b41718b10814f) (w 0x4fe2d980f31302 0x6842bd80ed0eb5 0x51c06d825881db 0x16342d080ed02ef))))) (q (q (q (q (w 0x29c09f875d1192 0x44403e8005002a 0xcec3e240a788fa 0x1434076c445023e) (w 0x36c085812d03aa 0xc7401f86b30546 0x176415b801f0e4a 0x1f400a80050012)) (q (w 0x42c076403f814e 0x36c08e811501db 0x2435f82a300fe 0x2e0c5cf827a8223) (w 0x4b4076850c827f 0xa8c15586bd01b6 0x44409f80bd0012 0x9742d98015016a))) (q (q (w 0x11f403e8005063a 0x29c217811b038e 0x2d601f807d000a 0xb8c11d81470065) (w 0x5d44c082650342 0xdca076c0db0067 0x2ac009837505f6 0x224041810911fa)) (q (w 0x47408c81070d76 0x2b2044c36d0a1a 0x10941e38587075e 0x36c16483230112) (w 0x151400482a30556 0x3b43ae813f0eb6 0xfc12e807d0b66 0x2d40028015014e)))) (q (q (q (w 0x31c513403f88fa 0x1432044cab70102 0x22422281c50556 0x1ae41f380db0216) (w 0x2401f874f063a 0xc03e8015000a 0x11a41668014807f 0x28c5d24089807e)) (q (w 0x382051c07d0112 0x29cc202846914f2 0x4a2053c4690bee 0x54296854501e6) (w 0x8ec0bb40b5800a 0x31e0ba82650342 0x46c05b8a291495 0xd2c01382cf084a))) (q (q (w 0x264c09f8adb0ea2 0x17c400e80c70252 0x97400a85f71652 0x1404480b50006) (w 0x11c403e803f0146 0x29ac386401d807e 0x154097402784be 0xad4089403f88fa)) (q (w 0x2f402ac42f0caa 0x16cc295407d842a 0x1403e87250552 0x22600e80150aba) (w 0xc044807d0e9d 0x7400a855d000a 0x157403e801c8113 0x9a051c005002a)))))) (q (q (q (q (q (w 0x1c14013c5810b0e 0x3cc4c0826506aa 0x2d60fa8175055e 0xb3c4ec8a290cd1) (w 0x28c3ae89c7016a 0x22400e80150aba 0x85402a4089800a 0xa1c06d889880ab)) (q (w 0x87c35d8009084a 0x2d60518005003a 0x28a4313819f02f5 0xb3c10a82c90f56) (w 0x30c3ad80b5016f 0x140518089003a 0x171c23988c8816b 0x4fc24e85210026))) (q (q (w 0x19a205ec54506c6 0xb240cf89c702f6 0x7421582cf0af6 0x1d3c05a80bd0eb6) (w 0x1400a80890006 0x2f43ad80b70146 0xc051874f016a 0x54044801d000a)) (q (w 0x2e2455c89c28113 0x84c08740a38966 0x2d60448015003a 0x28c3a8827f0b71) (w 0xe742fb80030426 0x74002821f03e6 0x22405a8129002a 0x9c5688844816f)))) (q (q (q (w 0x264421282ed05ce 0x28c2388175094a 0x8542fb82130aba 0x7410f81f3073a) (w 0x2e940948005002a 0x9e05a8089016e 0xb24313805d02f5 0x1d443e08913059e)) (q (w 0x15dc27e851503de 0x84c013854507aa 0xe7400182150bee 0x1410f80b503e6) (w 0x7600a8089003a 0xaa4002803f0029 0x592013c01d0e42 0x6435b869502a6))) (q (q (w 0x1cac0958017020a 0x7400a80090526 0x271c0194017800a 0x12c11e80f10c16) (w 0x2604135826501b6 0x5d42d983e5002e 0x742ec89ed000a 0x5e00e8747004e)) (q (w 0x9e00e83310e41 0x1adc10f8061171d 0x84095810502ca 0x8414984988043) (w 0x5d4531829d0c12 0x8600e800502f2 0x46008806f04dd 0xa8c08f806912cd))))) (q (q (q (q (w 0x42c00881650156 0xf9c00d80db025a 0x2401081310d6e 0x1d0c0138747002a) (w 0x2bec00e80170e82 0x1d1c00b8741004e 0x119200bc01d000a 0x7439080170552)) (q (w 0x24c45286b68043 0xbec05581bd0c02 0x4bc2cf83ff05c6 0x243a180051192) (w 0xce2d8836d003a 0x47c19d83e7015d 0x4b4286807f0026 0xc7435b810b1376))) (q (q (w 0xcc14982ab0546 0x5c00a874101b6 0x7400287430012 0x742ec874113da) (w 0x19a4226837c802f 0x67432781450316 0x87c18e8385052a 0x1a403f8b4c8067)) (q (w 0x59405582a30d8e 0x42c1f3801b0022 0xca00dc0db0012 0x48408a40338262) (w 0x2043af80af0782 0x11dc23f80130736 0xcc35b83e70036 0x1400a8009002e)))) (q (q (q (w 0x5e010801d0e86 0x17dc02282930171 0x140138015002e 0x8417487408043) (w 0x17dc00e84711322 0x9c0028015002e 0x5245b081a48043 0xfe10f8acd00ca)) (q (w 0x11c401f801b0d6d 0x1d140538741129a 0x15145418293027e 0x9c12e80210e8e) (w 0x5c2fb8005003a 0x5e53a8005802a 0x2ca00dc4030331 0x3a4544401d8102))) (q (q (w 0x8618283b50806 0x9e55b83330161 0x9c01fc3950025 0x5ba013c233156e) (w 0x7dc4e04045870e 0x2ba452780aa8097 0xe4c1cc801280c3 0x7603a801c80ff)) (q (w 0x1d32040c42f0e95 0xdbc4874089885e 0x28e29b85cc8127 0x29e221843b0025) (w 0x175c1d682c3137d 0x792057c3c9079a 0x2418f40b38012 0x2de00483e6816b)))))))) (q (q (q (q (q (q (w 0xb4205cc00904f9 0x2406040bd8012 0x30e00482a28183 0xf3a063c00913c1) (w 0x2434a40e18012 0x3c6004818081db 0x94a079c00906e1 0x2403841058012)) (q (w 0x1c618880b48013 0xc6a05ac07f094d 0x6ac07c41078526 0x1ffc1b587948213) (w 0x92c29888168217 0x3e2087c5690ace 0x76c0e3406d80da 0x9e03a80268223))) (q (q (w 0x1d61748387021d 0x2aa020c0410155 0xe2c0be410f8b52 0x4562148a1c8227) (w 0x27208cc32f0cd9 0x5c3a9409d80ba 0x5c397411f8ee2 0x27ac1d041218e46)) (q (w 0x5c3b1412b8d3a 0x2e14055412d8e9e 0x1dac00b8750828b 0x1d5c00b877682a7) (w 0x5be002855882cb 0x1fa40f182bb0205 0x1d320bbc7b50efa 0x10c44ab4179800a)))) (q (q (q (w 0x143c528830882f7 0x100c1da83fa82fb 0x60e23581068303 0x2aa0c3c2f512f1) (w 0x45c00941898d8e 0xf44f2411782e6 0x6bc009403d8b56 0x3e2fb800f07ae)) (q (w 0x2a120b9c44713b5 0x3a40ab82830ade 0x2aa0c5c3b50806 0x16dc26282f51142) (w 0x14e429d85c8831f 0x50405e41958116 0x4c20b8ab08337 0x62c20183dd0ade))) (q (q (w 0x840ab80e90506 0x67e54b818b871e 0x73c0d5c28301b9 0x62e0c583e5033e) (w 0x111c5ac80d70155 0x35e20180e90efa 0x2d642b881810a0d 0x111c2968515130a)) (q (w 0x1df43da810301ae 0xcac16e80e90642 0x35e14b83b50806 0x6c4ed81e30edd) (w 0x1ed408184470896 0xcac16e82970efa 0x6e06b83b50806 0x45c2e4809506c9))))) (q (q (q (q (w 0x3a42ec825d0aba 0x2540bb8756812b 0xc7422384510d72 0xa5c00d87b50efa) (w 0x176424185fb0316 0x35e14982fe8037 0x111c4ed82eb0eb9 0x27920cfc2970efa)) (q (w 0x131405580c1031e 0xb741b08403076a 0x63e201819f0183 0x4c3be8447017d) (w 0x1d3c20382b305ae 0x62c2ec8297031e 0xc6a00dc01b01d2 0x245b540bf81ae))) (q (q (w 0xbe410980ed074e 0x45c3ce80590126 0x2627e80ef0642 0x1ea02cc681074d) (w 0x1fe40d0823b028e 0x9b402589c102da 0x2e12049c2970f6a 0x157404940d78b32)) (q (w 0xb5c15980130696 0x15a20c7c40701d2 0x88415b82fd0c3e 0x24c22384530a6e) (w 0x63c2fc877d0f6a 0xacc009834b0bb2 0x13c20380e905ae 0x3ca027c297152e)))) (q (q (q (w 0x10fc43983b101ae 0x6a06bc4b1080e 0x65a00dc18b009e 0x114c33d404f8a5e) (w 0x62c02f83188317 0x14dc1ae85c10efa 0x3a40ec405f832e 0x624362418b8506)) (q (w 0x5c20182dd06da 0x2adc01f418981d2 0x16b4513803f820a 0x1d6435c8b1d016e) (w 0x4ca082c0e90312 0x1ee410f8acd064e 0x4162598105063a 0x101c175800f0eb1))) (q (q (w 0xb5c15980130722 0x3a4082812d080e 0x2e3c012814c820b 0x4ce1108249042e) (w 0x11fc2f580a50625 0x47c0a6c5b1022e 0x6243ac86b90266 0x17f414d852d1762)) (q (w 0xc842418971070e 0x4140b2822101d2 0x8845548b8e8313 0x2a94079418f82ca) (w 0x145421f816b0846 0x8840328a2d034a 0xb5c009854f0962 0x16c415980e9080e)))))) (q (q (q (q (q (w 0x1b020cfc0c10eb2 0x67c35c807f80fe 0x47c060875900ce 0x101c15982d7031e) (w 0x4140b28189025a 0x1a401f406781d2 0x2dc00885ad0156 0x30a008cb1d01d2)) (q (w 0x153c17885eb014a 0xfe2d8811708fe 0x260414a81b10a81 0x23641748903089a) (w 0x4435f40a582ea 0x16205bc7710066 0x15240558579031a 0x3b405982c10b5a))) (q (q (w 0x1b14433852309a2 0xf0c19080350bf6 0x13f407784b101d2 0x175c32a817a80b3) (w 0x31c0f885750a2a 0xd7c1b381910b7e 0x4fc2d885450696 0x268c5228b83173e)) (q (w 0x164060c4fd01de 0x97405280b70066 0x1574033848307ca 0x31e08080a480b3) (w 0x27940538b3b0d21 0x99411d81408203 0x1a840ce80c31546 0xd2c23f86690be2)))) (q (q (q (w 0x14b428a851b0202 0x45458e89711762 0x1dbc3b88221070e 0xfc36141018396) (w 0x44201fc0e90eee 0x19b43348063033a 0x24c2082cb4f127a 0x113409282e5084a)) (q (w 0x146c0828327048e 0x8841c381151762 0xcc0638101007e 0x3a41e183210966) (w 0x19c02c84830bfa 0x66a01fc01b0316 0x21cc07985a70aa6 0xb5c009843f0762))) (q (q (w 0x12c415980e9080e 0x241436240598b62 0xba44c0800f0526 0x3e1c884070032) (w 0x1dc427e854701ad 0x3a420382d70026 0x4c007813d0566 0xacc074840705ae)) (q (w 0x204448f80fa801f 0xba40e589590956 0x1afa00cc32109ae 0x1dbc236829b00fe) (w 0x1b1203fc3210ee2 0x17e414d81cd016a 0xb5c15983210eee 0xb205ac0e9080e))))) (w 0x6403f80b500b2 0x3a420382d70026 0xfc016800f0566 0x3e00d818b00ce)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,712789),(2,2089172),(3,314469716601659354334378778644),(4,23386713751549830341178755825124906355352985985065),(5,132506184319063),(6,120960776315090),(7,15369674807),(8,140203907522705),(9,14631420108),(10,17114726612),(11,2089175),(14,132504909652008),(15,1499169),(16,14430150861),(17,43985028685842),(19,132505782067240),(20,1153045214430617745),(21,8187912261),(22,15033172055),(23,9002984003701568512133),(25,436896996302069777),(26,139649050722388),(28,1031440876592210085),(29,1769656),(30,8449581680390301065364),(32,9798975495),(34,572019281996029993),(35,954863183070994486),(36,4685977452862583324757),(37,504464188006580273),(38,4132521079208155906094),(39,572019281995948087),(40,67077122334797),(42,4132521085805695213609),(43,14496702597),(47,314470925675057424602027712553),(48,101165003063441),(53,1769512),(54,101165003063336),(56,972895730904744068),(57,80273543839784),(58,279805582297424740928960692272),(59,648593671881523241),(61,117109935079572),(62,504456490284097577),(64,1080980466318450781),(67,69825498562577),(68,1144030862041161821),(69,572017632728244265),(70,52779645411344),(72,18740379562070184911085572),(73,527407191676875184100973404201),(74,40047496595358886324567272960440066089),(75,14765695116),(77,120960574595205),(78,109410601705557),(80,30830929201459865328386116),(81,572019282532868181),(82,38085295852457423714836521),(83,14832804046),(84,38387896269265802432708670),(85,9798992004),(86,2287643990610032082948),(87,36876370019329246744920084),(89,12483674284),(91,4888630231278072780503813661843497),(92,12819292332),(93,2029358046181683511300),(94,17114185900),(95,569519521424225361543523917865),(96,631422266339602925634768871465),(97,17114325164),(98,2287643989510520619029),(101,572018732172763158),(102,14295687332),(103,972858886594043942),(104,9076798001586788524070),(105,1220755),(106,1099002018633785491),(108,107763146563717),(109,149),(110,15101239480),(111,117657744490582),(112,123709488218296),(113,127008022913064),(114,1220741),(115,981903480318443653),(116,1745045),(117,1876008),(118,132503634845841),(119,132506655170733),(120,972893527922065553),(122,56629546836000),(127,14161469588),(129,8523710556),(130,279803768650427385105994932265),(131,1035949974583173183),(132,828754151731265576),(133,1144037465017344190),(134,69826572509239),(135,73752887684684618646208644),(137,125901665017873),(138,62128917274711),(139,117111813996689),(140,1783495277467516998),(141,414377898183827461),(143,126452293746774),(144,100064014549046),(145,134155183997061),(146,508960090381541455),(147,1098994317488365701),(148,126458200227942),(149,980486899010303955421402611788),(150,123153758814294),(153,4169455109647960039465),(154,882795696314450053),(155,1008922877984776277),(156,423386199232225349),(157,80274080735364),(158,140203907621077),(160,125906028175508),(161,1745079),(162,74357719601440902301761668),(165,160531382312964),(166,5192928280499194039984953410879633),(167,11611185192),(168,123159665344608),(169,125352782102614),(170,12349120552),(171,15369281576),(172,9076897086833690337467),(173,11611185285),(174,27808430081386017957683218),(175,73752592523264795879178388),(176,15369281669),(177,69825901289551),(178,131949851967574),(179,1026915284114505769),(180,15101239492),(183,14363033726),(184,3726625154492757819433),(185,65289926931155454442004521),(187,69826572460094),(188,14228111444),(190,8523472964),(191,88859811120687052333850660),(192,127008492937429),(193,1035951623850614847),(194,118209782013992),(195,127008090284239),(200,819750800901324841),(201,1035927981531652137),(202,4685977454511112249385),(203,572019282465710135),(204,1040453574210543748),(211,1108011409998159889),(212,117111747092628),(213,15101239336),(217,69826572509271),(218,16376062036),(219,97317853143080),(221,628941247698933842576426467463),(222,16845742213),(223,128104178720808),(224,8523669551),(225,499955638966149175),(227,279253416218378244),(228,1144014368158744630),(231,15034138720),(233,807167736395668423811933470726),(235,74357719596926305678991495),(237,1787976884513071108),(238,72846340952475784269037701),(240,39034206461956),(241,572019282532999258),(243,74357940935341591244456059),(256,125908443381814),(257,36876370019325398252896302),(259,9076838540038198648975),(261,7583998029),(263,7423676388582859890088215099047982),(268,30239724142609),(270,53332421566544),(274,15235219604),(276,12349448232),(277,117112150016204),(280,9371891850381238632595),(283,6510190624),(284,508967787701157964),(287,53332018872397),(288,1499315),(290,1466515),(291,30226466282644251840389124),(294,12416606373),(296,12349374612),(298,134152768077972),(300,134152365310100),(301,12349448325),(307,1040457422232551464),(310,572013783363805225),(312,104465954168998),(313,73752592523232904873697359),(316,135252682408119),(319,1515703),(320,12416639016),(321,1515560),(322,14430150840),(326,3579073721000595406880),(327,4685905389770248912958),(328,26391030841351),(333,1099004210743418897),(335,122609976574048),(336,38387527293850282663518278),(338,14899961998),(339,504464188006719534),(354,6778626056),(355,572018182484320311),(357,38387896282777701161820206),(359,6778691661),(366,125908511531141),(368,125358017388676),(373,15101255893),(377,855785096552177704),(382,77379554490038380328001569),(385,69521425955105633276846121),(386,2007253),(390,12349374548),(395,224306412503116),(398,53330475032593),(400,2007269),(402,7969961783588983463998),(403,37936372719621),(404,53332153065480),(406,134152768118932),(407,8523456582),(408,2089143),(411,55531578957860),(412,132506789404712),(417,14228693133),(420,69825498636335),(422,123157584019540),(429,1148548762098712766),(432,14430150852),(433,1085494519158989007),(436,139652204838999),(438,1761427),(445,125359091261650),(448,125358822826131),(450,53331481591825),(455,125908443381800),(469,6510313489),(472,123709823819986),(482,1507475),(494,14765711573),(501,14497022099),(504,101161848504405),(507,122060287959238),(510,16510279855),(517,101161848545365),(519,16577396884),(522,1507492),(524,12027736550504988786756),(527,1004423677880729740),(531,572010485097603104),(542,8523620439),(562,15503704247),(572,1507464),(581,120960574963908),(586,990912328840544404),(587,69825498677327),(590,596759038729724023150615363766),(599,15905841244),(624,8523472904),(629,609138438938087785239549386760),(636,69826572566636),(647,8523472967),(648,140203839586358),(649,3726679202636424126496),(657,134152969289876),(661,16510337207),(671,9002984002601855557765),(684,139652339761278),(687,999917878961954964),(695,135802035404948),(697,9445746394417134690503),(703,73753330465089728425566225),(713,14942434710188827459616),(714,38387896215217108406353952),(726,14295400595),(727,125908376756357),(734,14497022088),(737,572008835762995276),(738,572024230469533743),(740,314470623997000336257388494889),(761,120410818642060),(769,3186734),(770,218254266122244),(771,77380144857964065150337196),(783,508966687317016622),(784,572024230469156911),(787,49483258363950),(797,9003096605238333579428),(801,3252519),(807,3244078),(809,3309614),(810,3350574),(818,179776191578188),(822,217709342736460),(823,224307217989731),(824,7231902889799566033029),(827,572013782222954537),(854,127005942538412),(867,118757189099655),(885,69827176546359),(898,51132995584046),(923,7584129041),(927,1144039658134085701),(938,69273460850727),(954,9076870067983295602854),(958,8523595838),(963,108313439240333),(964,572010482681323537),(977,4649007398023202455628),(986,8523726910),(988,53330877685777),(989,69827176415287),(999,1085481871150817416),(1001,4686022490507923112012),(1004,1220692),(1005,12415582248),(1006,572019281995743270),(1012,69825498669118),(1019,62128917299285),(1020,69822679760934),(1029,459392453443903494),(1038,1144036363358027918),(1045,1080989267109191734),(1050,604184865318429929673027035174),(1051,55531511914578),(1055,4686022495456262340686),(1056,1026920776303419446),(1058,414377900196921350),(1060,69827243204646),(1065,62128917102660),(1067,567514582789767214),(1089,118757189099653),(1093,1022438075987558469),(1106,53331011903505),(1107,60480052568102),(1112,572018182484344908),(1122,12818833502),(1123,62129185521700),(1124,9408965504507341160638),(1130,5704917069),(1135,69826572492892),(1147,69822142816288),(1150,43985028849681),(1168,9003096602489420095684),(1173,932349588282679432),(1175,572024229798355023),(1177,860283745827127432),(1181,59380406648868),(1186,125358352932996),(1191,53332421550148),(1205,9003096602489420021869),(1208,62129789739056),(1209,125358017388685),(1240,1108007568621101235),(1243,572024229395554366),(1247,4132561619851944771660),(1248,504464188006580270),(1262,73752887684684622807072900),(1263,62129185644621),(1271,62129185620016),(1274,6510329873),(1279,6107603012),(1280,69826572312624),(1282,463901001410486308),(1283,891803995416363143),(1300,6778740821),(1316,74357461319989074437668999),(1319,12349218949),(1328,52232909922324),(1333,67075914219597),(1334,122059683774639),(1340,1153045214564909261),(1350,8523595831),(1355,69825498636343),(1358,69826572509246),(1369,62129789599785),(1371,1085480221950484616),(1374,15101255878),(1376,135254628827351),(1378,69825901322327),(1396,101165003055239),(1414,572024230469492791),(1418,69826371133527),(1422,17114554581),(1435,572009385317466158),(1441,1080990362929848399),(1452,999917878961668231),(1469,69825498636350),(1472,139647976980564),(1474,9076870068535266394247),(1479,463901001410486280),(1490,117661972742198),(1495,3173087706696638316548),(1496,62129655382057),(1505,9003096605238333579460)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x170447b82cb1519 0x3a43ed82508033 0xdb4038401b82ae 0xd8416e8403007a) (w 0xf6007820101d2 0x281c40e80090325 0x3a4034808f0376 0x187c5d840098216)) (q (w 0xe1c08a8535007f 0x16bc05580090e5a 0xa4c4fa85ad0d66 0xd245bd844f0bf6) (w 0x73c07485d9162a 0x3c01e801b07ca 0x1d40a687288013 0x2acc359851b0a5a))) (q (q (w 0x454110829b1762 0xc8439685fd070e 0x229202cc00f0786 0x4439486b305d2) (w 0x2439780590182 0x6c1f281cf01d2 0x91a004c00f007a 0x23f41c2821d064e)) (q (w 0x1acc1c4821f0262 0x3e402e832900c2 0x2407483c30b5a 0x3c00d83e5039e) (w 0x25a004c03d0966 0x50407480f10f0e 0x10fc06a83b10b4e 0x101c074832102d2)))) (q (q (q (w 0x189a004c1430012 0x3d40b18ac5065e 0xbac391400f85d2 0xdb403880a68037) (w 0x3201ec3b5001a 0x5cc3be400d887e 0x6543a34059852e 0x24bc2e440678e9a)) (q (w 0x1c62e0808b0382 0x123400984470549 0x23c0588375072a 0x3b455b80d90156) (w 0xdb43628523026e 0x51c03883ab01b6 0xc845c78a0500ba 0x19c03e842f0906))) (q (q (w 0x71a038c0090aba 0xa84003807583c2 0x2a3408184970236 0x1f4038811f052e) (w 0x15742598067085e 0x121c25740678012 0x1bac2968019093a 0x157400485c1151a)) (q (w 0x79c2eb407189ae 0x134428a8013049a 0x22409b8bc31242 0xd8c27e80710e9a) (w 0xc8403384b10b6e 0x8a03fc0090906 0x29ac1618023875e 0x112c05789bf11aa))))) (q (q (q (q (w 0x72424b85c10092 0x1fc39080470242 0x3ac2ae80090966 0x182024c009000a) (w 0xeac06d86c506da 0x1403380710112 0x36c03040678012 0x11c1d586b306da)) (q (w 0x124004806700e3 0x25ac081404981d6 0x241908137085e 0x1d640ca87530906) (w 0x1243918741000a 0x1262ae80eb0012 0x10bc08181e30f69 0xa8403a80ae80cf))) (q (q (w 0x1d2c04080550236 0x170454689b702ee 0x15600484b3052e 0x215c0e1816d0121) (w 0x2ec43d1813314c2 0x1fdc105811b06b2 0x2241108971070e 0x1402a874d0eee)) (q (w 0x15602480eb0012 0x124c158844b0151 0x11c2e087f70416 0x48439683871762) (w 0x2425980550e42 0x2112024c04901d6 0x32407280d30082 0x2454b8ba48083)))) (q (q (q (w 0x24002836907ca 0x101402c40498092 0x5e4075826d0e82 0x2402487430012) (w 0x5b41a1883480ab 0xd6402589c1023a 0xa5c19087b50efa 0x1d1c27e84b102f2)) (q (w 0x1d606d80090e96 0x145431d80391785 0x1d421284410206 0x5e402487430642) (w 0x3ac004874b0e8e 0x654096403980aa 0x15607580490016 0x36c07d80570275))) (q (q (w 0x2af423580be80eb 0x156203fc40509ae 0x240028003032a 0xe4075805500fe) (w 0x143c2c3820280ab 0x5d433b87f90382 0x15bc06840898b82 0xcbc535804109b6)) (q (w 0x14ec5a1804d0866 0xa5c3be87b5088e 0x12cc1f281650b82 0xe3c141815709ae) (w 0x10602a80390006 0x12cc00280890eed 0xe402a80410012 0x5640f880b28083)))))) (q (q (q (q (q (w 0x127429080131382 0x1ed4546852d06b2 0xd8c2db812d052e 0x73c00584b101de) (w 0x24190875d0ec2 0x1ed2005c0410092 0x33a02ac77d054e 0x15410a816d01b6)) (q (w 0x642045c2970113 0x13cc5c2805503e2 0x772047c7b50a5a 0x11ac560819902c2) (w 0x16dc1b184fd080a 0x3ac202808a8123 0x47a045c0410016 0xc020808b0122))) (q (q (w 0x962045c00b0072 0x8540b681a1028e 0x36c054c29700aa 0x13f414b808f0b36) (w 0xe3c3a985590962 0xc8400280030116 0x22e01c80410012 0x23e004828304cd)) (q (w 0x39404789b10151 0x16dc54684470332 0xc0b28757080a 0x104005808b0ede) (w 0x2ba005c3210072 0x29ac01588d50046 0x1ed429c804d0866 0x7040c180238b82)))) (q (q (q (w 0x2439084050966 0x135c00580490e4a 0xe404887288073 0x2c02487250e5a) (w 0xe60058009174a 0x2c01c80050e5d 0x23415b400b8012 0x16dc04781a70442)) (q (w 0x2a743da875d0a6e 0x544024800b052e 0x38201cc0490012 0xa0c2fc8abd0ae6) (w 0x157401c85d9080a 0x14d455940418016 0x2124310404d86f2 0x74a045c29702da))) (q (q (w 0x2ec0008063064e 0x78c2088589047a 0xbf4333866f1762 0x14dc22382b70caa) (w 0x1ed42fc877d1402 0xf942ec855d0966 0x2c3411082970072 0xe600585c10082)) (q (w 0x4a2020c2450155 0x2c004804f011e 0x232027c039071e 0x8842bf82b70116) (w 0x15740248321052e 0xe6005804f0072 0x65c02f85dd0f75 0x13c02480030b82))))) (q (q (q (q (w 0x1d6201cc0390016 0x1014035404f800a 0x24002875900bf 0xe4024812d0072) (w 0x2401c81790006 0x22e016812c80d7 0x1dc402bc0570331 0xa6c362846b00fe)) (q (w 0x2401c8321000a 0x22c035800b080a 0xe40b780490072 0x60c19240398012) (w 0x2c090808f0e52 0xe4392840507ca 0x41c192406b8092 0x15c394407f89ae))) (q (q (w 0x101408986b300fe 0x2c035846b0e5e 0x5402480390e4a 0x2e94005855d0012) (w 0xcb2004c0090072 0x24190827f01b6 0xf401780fa8013 0x2e18280e90806)) (q (w 0x8f428e86050255 0xa443fc810300c6 0x8540fd8487034a 0x1ed402a89b70032) (w 0x1d140ca85c1151a 0x560048721052e 0x1adc02e84e1010d 0x1f641b6806101f2)))) (q (q (q (w 0x5600580150506 0x1ed44db84470129 0x1ae414b85c1151a 0x25cc24a402f8f12) (w 0x9c00e843b0be6 0x17044db80870d72 0xbc00480e9052e 0x5439187410eae)) (q (w 0x8dc2c98652802b 0xb8c33b875c803b 0xa7c1fb82830302 0x1d3c0108403050a) (w 0x54010c7250e86 0x9e0aa80aa802b 0x72017c27f0451 0x14ac05c802f11ee))) (q (q (w 0x7600a85bb003e 0x74017c1430e81 0x5600a834d002a 0x1c8400ec29702ed) (w 0x1c8a005c0150016 0x8400a800b003a 0x38a00ec1430017 0x1f7415b87470442)) (q (w 0x5ac2958293003e 0x16ec120827f04ee 0xbc0058015003a 0x6fc303400b8016) (w 0x94407c814f036e 0x26dc003852d0192 0x10bc2eb87b50bf6 0x2c14b85d90b82))))))) (q (q (q (q (q (q (w 0xfc200ac0090506 0xa0c00a87690102 0x56004800b0786 0x5400ec28300e1) (w 0x31200ac00b0786 0x1544db800702da 0x170421785d700fa 0x2c003c195052e)) (q (w 0x12240b84021802a 0x189c41b85c311ee 0x253c02382cf02fa 0x2439383c31082) (w 0x5600580150042 0x8651482cf051d 0x1c94004875b052e 0x560058015005f))) (q (q (w 0x5414b87e900cd 0x146433240398016 0x1340228bb10832 0x74420894f070e) (w 0x541e180390e4e 0x2c01780090016 0x762168512802b 0x36c07f8231004d)) (q (w 0x16ec2ec852b07fa 0x9d2013c1850502 0x9fc2dd8241118a 0xbc228828c805f) (w 0x9c00f842711ee 0x2ac12d80b8804f 0x16ec120836d04ea 0x2a017c1850502)))) (q (q (q (w 0x2aa013c015004e 0x293c07f8ae90462 0xff4295827f01b6 0x87c35d80398b76) (w 0x14ac149802f056e 0x54013801f0b76 0x102c3a840158bb2 0x1d3c013c0090506)) (q (w 0x10bc46f8006805f 0x1d3c0058751005e 0x1652003c009002a 0x23dc00e84270b82) (w 0x1d3c00f8751004e 0x5400387230012 0x277c11f40078016 0x5614082f28017))) (q (q (w 0x1c9a00ec43d000d 0xb2013c009036a 0x1d12003c007003a 0x1ed429d82850046) (w 0x101414b80590506 0x7600480070ea2 0x224011c05f000d 0x1c14b8405003a)) (q (w 0x157a00ec0090ea2 0x10143be844701b6 0x16ec2958293000e 0x1d4400e8727005b) (w 0xa0c07e401d8012 0xbe0748007080e 0xa5c04984550ef9 0x1d1401780e9007b))))) (q (q (q (q (w 0x116004801d0006 0x114393827f01f9 0xc3a280e9080e 0x76004801d000e) (w 0x51c074823b00f5 0xad40b681a10ff2 0xbc0ca801900aa 0x6d400d4019852e)) (q (w 0x1c1e183050032 0x2d641f580728033 0x101414180db0b7a 0x1c2418020808b) (w 0xa5c3a0801d0043 0x37c084856e808f 0xa4c00a827904e2 0x1d04141801d0042))) (q (q (w 0x640118047174a 0x940218bae802b 0x5b40d281a10ff2 0x16402a80cb042a) (w 0x27fc18b4023852e 0x195442082cf02fa 0x2439080210532 0x111c26b8302804b)) (q (w 0x9dc149877d00aa 0x9fc47b852b07fa 0x1014120801f0b76 0x10140118025000e) (w 0x7400a8019000e 0x8e00c8047002b 0x5ac4538a291161 0xa4c23282710ea6)))) (q (q (q (w 0x2e9413f82cf0042 0x7400a87410046 0xf140a240158032 0xce40aa840f044a) (w 0x1ed4163852d0252 0x37406d83e5052e 0x6600a80070506 0x4a420a814f0d59)) (q (w 0x645d2801f001e 0xa0c00383e501ba 0x2cdc3e94019802a 0x5402881c1158a) (w 0x52010c01d0b82 0x48c4a24023807a 0x8441f84470942 0x10fc00682730b4e))) (q (q (w 0x101c18285c102d2 0x2400a80e9000e 0x5240ed8118801b 0x12c1f4816d0342) (w 0x32c02a845508a6 0x9b414b8a8d0dd6 0x8600e80150b82 0xb14270800f041d)) (q (w 0x1954351847900ba 0x23dc00a801d0b82 0x845d2827f003e 0x5400c83e5001a) (w 0x1ec0f58166801b 0x3a4182811d0246 0x18c0ed400f8012 0xdec2d3800e8033)))))) (q (q (q (q (q (w 0x3a401181aa801f 0x5400380030e96 0x6d4396401d801a 0xc3a58305003a) (w 0x1a006c00d002a 0x61c1d14015808a 0x23428b809f0eca 0xbf42538a791762)) (q (w 0x111c00a8221056e 0x4343da877d0a6e 0xa5c006855d0906 0x17e40048007080a) (w 0x562ec800d0aba 0x1c143a084070945 0x14dc29a8447084a 0x145c3da877d0206))) (q (q (w 0x1c14b80150ea2 0x1764006855d0bf2 0x1c1439040158012 0x13e400d85370a6a) (w 0x1574003882b0206 0x5600a8009001a 0x13e200dc4050075 0x145c3a081030146)) (q (w 0x5400687510286 0x5600a802d0012 0x7630186350295 0x54001802f0e89) (w 0x202c3fc40218012 0x12ec00e85850002 0x14dc59b802b066e 0x145c08187b50efa)))) (q (q (q (w 0x3408685c1002a 0xfa000c021052e 0x111c22982b705fa 0x1ed43be8a010a6e) (w 0x1c14b80010442 0x342ae85f9002a 0xa408b40018bb2 0x109407487370d66)) (q (w 0x1c9c4158ba50206 0x541f280070002 0x1764006855d0bf2 0x4e42b440018012) (w 0x160c59b877d055e 0x171446384bd066e 0x3400a85170b82 0x1c0a3830c800f))) (q (q (w 0xa0401085170206 0x400a8003001a 0x51c13f830c800f 0x6cc327864302fe) (w 0x7c003822111ee 0xc006800104ba 0x21409a4001802a 0x362148626800f)) (q (w 0x5606d85ad00d9 0x5e4205801b0259 0xa0c3ac876b050a 0x5e200dc0090002) (w 0xc0008283002a 0xa0c00a401b8036 0x3200ac01b000a 0x40bc400d8432))))) (q (q (q (q (w 0xeac44186c48037 0x100c1ee89dd084a 0x240008305076a 0x241c08074803b) (w 0x864958116803f 0xe544a280a702bd 0xab449987cf00f2 0x18407b8ab70042)) (q (w 0x3b400f83050b5a 0xcc36285230012 0x1d8c182801d0eb2 0x2e0400a80010e5e) (w 0xd40668001006a 0xd4c006401d8002 0xeac4fa8131070a 0x48400886b9114a))) (q (q (w 0x360008015002e 0xb8401b841f1191 0x4c115848b0b8e 0x7e00480e9014e) (w 0x1bc034804104a9 0x222c275402181ee 0xe2410f87b9084a 0x8e00a80650756)) (q (w 0x43c4ee805303ad 0x14fa012c009060a 0xc1407d8025024e 0x962012c5b101d2) (w 0x26409740298b4e 0x29c1bd402b88fe 0x2ac18280290056 0xa600480e90b5a)))) (q (q (q (w 0x4c132816b1491 0x9640d4823b0b4a 0x2ac01482930186 0x2c7407483050b5a) (w 0xb6400340138b62 0x4bc10380bc800f 0x11fc464835b037a 0x25a00fc5b1003e)) (q (w 0x30c041867107a6 0x5c0098007003e 0x19b2003c02501d2 0x8740d1826b0032) (w 0x16c149837502d6 0x264015851d06e6 0x24ec1a5847f05f2 0x2ac04b8425014e))) (q (q (w 0x3a40b385ad03d6 0x4e0048015028e 0x26c053847f14d9 0x4c0ad80bd0186) (w 0x1e000808b000e 0x9540b580530ee9 0x51c01881a300ee 0x1c02e80f7082a)) (q (w 0x151401186bd004a 0x22c18280b70b62 0x4004801501d2 0x22c00680a50022) (w 0x360008015003a 0x87c18e87550349 0x3400886b300ca 0x54000801d0116)))))))) (q (q (q (q (w 0x54004800e801b 0x74198800c801f 0x592006c00102f2 0x153c07340118002) (w 0xc143638025021e 0x4e0048b1d01d2 0x1a00bc54f022d 0x1b0c00980170042)) (q (w 0x1ddc05280330ede 0x4407483050ed2 0x5400687610e96 0x1dda003c0090002) (w 0x3400380010a22 0x3621f800e800f 0x3e00080070e9a 0x1c007813d0035))) (q (q (w 0x3c006874a801f 0x240a94007800e 0xe1c11089ef0002 0x3e00080150116) (w 0xc9c2ea8125048d 0x15a4393851b020a 0xe1c110821d13de 0x3c0048015000e)) (q (w 0x3e00080070116 0xe1c11089ef004d 0x3c12e8015000e 0x5e400083050116) (w 0x340bc40078002 0xf0c003c001000e 0xebc0ae80ac801b 0x1f441b811b0b0e)))) (q (q (q (w 0x15740038015085e 0x43b580030242 0x282007c0070012 0x214c4b883550472) (w 0x1ddc11083870016 0x1cfc4a78003001e 0x400380150ed6 0x1ee436280390012)) (q (w 0xc027812d0e7e 0x54000800d000e 0x27407d400b8012 0x1dac20280db157a) (w 0x13c0048001000e 0x3400380010006 0x680050016 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  intro h14 h15 h28 h30 h32 h33 h36 h44 h52 h53 h58 h59 h60 h62 h64 h75 h76 h78 h79 h96 h100 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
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
  have u94 := (R u30 Z1500 30)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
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
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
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
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1156 85),Z2250,Z3318⟩,⟨(R u78 Z288 78),(R u76 Z1428 76),Z2429,Z3753⟩,⟨(R (R u76 Z617 76) u80 80),(R u36 Z1819 36),Z2680,Z4026⟩,⟨Z967,(R u36 Z2023 36),(R u57 Z2925 57),Z967⟩⟩,⟨⟨Z35,(R u32 Z1200 32),(R u101 Z2320 101),Z3424⟩,⟨Z383,Z1592,(R Z2483 u80 80),Z3824⟩,⟨(R u79 Z765 79),(R u101 Z1895 101),Z2791,Z4054⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R Z2059 u100 100),(R u121 Z2941 121),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z88,(R u121 Z1265 121),(R u78 Z2370 78),Z3500⟩,⟨(R u65 Z440 65),Z1712,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3913⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1937 101),(R Z2830 u53 53),Z4114⟩,⟨Z1032,Z2112,(R u62 (R u57 Z3106 57) 62),Z1032⟩⟩,⟨⟨Z153,Z1355,Z2409,Z3639⟩,⟨(R u76 Z500 76),(R Z1761 u100 100),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4000⟩,⟨Z929,(R u101 Z1986 101),Z2863,Z4137⟩,⟨(R u85 Z1068 85),Z2168,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u85 Z1068 85)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u85 Z1168 85),(R (R Z2270 u100 100) u124 124),Z3325⟩,⟨(R u78 Z293 78),(R u85 Z1487 85),Z2444,Z3757⟩,⟨(R u79 (R u78 Z648 78) 79),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R (R Z2698 u100 100) u124 124),Z4033⟩,⟨Z972,(R u36 Z2029 36),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z972⟩⟩,⟨⟨(R u1 Z43 1),Z1215,(R u62 Z2332 62),Z3430⟩,⟨Z392,(R u79 Z1598 79),(R Z2487 u80 80),Z3868⟩,⟨(R (R u79 (R Z772 u75 75) 79) u80 80),(R u101 (R Z1904 u69 69) 101),(R Z2803 u126 126),Z4058⟩,⟨Z1016,Z2064,(R u121 Z2945 121),Z1016⟩⟩,⟨⟨(R u1 Z102 1),(R u121 Z1277 121),Z2383,Z3506⟩,⟨Z459,(R u36 Z1726 36),Z2586,Z3982⟩,⟨Z899,(R u101 Z1941 101),Z2839,Z4119⟩,⟨Z1036,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3144 121),Z1036⟩⟩,⟨⟨(R u76 Z172 76),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2414,Z3661⟩,⟨(R u78 Z504 78),(R u36 Z1773 36),Z2627,Z4004⟩,⟨Z933,(R u101 Z1996 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4144⟩,⟨(R u85 Z1106 85),Z2188,Z3252,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1180,(R u37 Z2287 37),Z3351⟩,⟨Z333,(R Z1496 u94 94),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3774⟩,⟨(R u78 Z706 78),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R u101 (R u85 Z2745 85) 101),(R Z4040 u26 26)⟩,⟨Z983,Z2045,(R u121 Z2933 121),Z983⟩⟩,⟨⟨(R u65 Z64 65),Z1224,(R u62 Z2343 62),Z3473⟩,⟨(R Z404 u80 80),(R u32 (R u30 Z1609 30) 32),(R u121 Z2516 121),(R Z3901 u26 26)⟩,⟨(R u32 Z797 32),(R u37 Z1908 37),Z2812,Z4082⟩,⟨Z1022,(R u57 Z2076 57),(R u121 Z3036 121),Z1022⟩⟩,⟨⟨(R u65 Z117 65),(R Z1335 u94 94),Z2390,Z3522⟩,⟨(R u76 Z489 76),Z1730,Z2591,Z3986⟩,⟨Z921,(R u37 Z1961 37),Z2850,Z4125⟩,⟨Z1041,Z2152,(R u62 (R u30 Z3167 30) 62),Z1041⟩⟩,⟨⟨Z179,(R Z1388 u75 75),(R u79 Z2418 79),Z3668⟩,⟨(R (R Z534 u12 12) u15 15),Z1785,Z2641,Z4015⟩,⟨Z943,(R u101 Z2000 101),Z2906,Z4153⟩,⟨Z1129,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3261,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u32 Z1190 32),(R u101 Z2307 101),Z3415⟩,⟨(R u79 Z344 79),(R u32 Z1562 32),Z2473,Z3817⟩,⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R u101 Z1889 101),Z2765,(R Z4045 u26 26)⟩,⟨Z990,Z2052,(R u121 Z2937 121),Z990⟩⟩,⟨⟨(R u65 Z69 65),(R Z1232 u96 96),(R u78 Z2359 78),Z3491⟩,⟨(R u1 Z411 1),(R u101 (R u65 Z1692 65) 101),Z2560,Z3908⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1932 101),Z2823,Z4090⟩,⟨Z1028,(R u121 Z2100 121),(R u121 Z3040 121),Z1028⟩⟩,⟨⟨(R u65 Z130 65),(R Z1339 u94 94),(R Z2404 u15 15),Z3610⟩,⟨(R u78 (R u76 Z496 76) 78),Z1756,Z2610,Z3996⟩,⟨Z925,(R u37 Z1972 37),Z2856,Z4132⟩,⟨(R u85 Z1062 85),Z2164,Z3211,(R u85 Z1062 85)⟩⟩,⟨⟨(R u78 Z284 78),(R Z1392 u75 75),Z2425,Z3694⟩,⟨(R (R u76 (R Z612 u75 75) 76) u80 80),Z1810,Z2645,Z4021⟩,⟨Z956,(R u36 Z2017 36),Z2910,Z956⟩,⟨(R u21 Z1140 21),(R Z2219 u75 75),(R (R (R Z3312 u96 96) u124 124) u126 126),(R u21 Z1140 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1157 85),(R u76 Z2253 76),Z3319⟩,⟨(R u78 Z290 78),(R u76 Z1434 76),Z2435,Z3754⟩,⟨(R (R (R (R Z639 u5 5) u14 14) u15 15) u29 29),(R u36 Z1822 36),Z2686,Z4027⟩,⟨Z969,Z2025,(R u57 Z2926 57),Z969⟩⟩,⟨⟨(R u1 Z37 1),Z1201,Z2325,Z3425⟩,⟨Z385,(R u79 Z1595 79),(R Z2484 u80 80),Z3825⟩,⟨(R u79 Z766 79),(R u101 Z1896 101),Z2792,Z4055⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R Z2060 u100 100),(R u121 Z2942 121),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z90 1),(R u121 Z1268 121),(R u78 Z2373 78),Z3501⟩,⟨(R u65 Z441 65),(R u36 Z1723 36),Z2571,Z3914⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1938 101),(R Z2832 u53 53),Z4115⟩,⟨Z1033,Z2117,(R u62 (R u57 Z3111 57) 62),Z1033⟩⟩,⟨⟨(R u36 Z157 36),Z1358,Z2411,Z3644⟩,⟨(R u76 Z501 76),Z1765,(R (R (R Z2619 u52 52) u59 59) u179 179),Z4001⟩,⟨Z930,(R u101 Z1987 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4140⟩,⟨(R u85 Z1073 85),Z2169,(R (R (R Z3234 u59 59) u64 64) u191 191),(R u85 Z1073 85)⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u85 Z1169 85),Z2276,Z3326⟩,⟨(R Z296 u69 69),(R u85 Z1488 85),Z2450,Z3765⟩,⟨(R u78 Z650 78),(R (R (R u36 Z1841 36) u52 52) u164 164),(R (R Z2699 u100 100) u124 124),(R Z4034 u26 26)⟩,⟨Z980,(R u36 Z2030 36),(R u121 Z2930 121),Z980⟩⟩,⟨⟨(R u1 Z44 1),Z1218,(R u62 Z2335 62),Z3447⟩,⟨(R Z400 u80 80),(R u79 Z1599 79),Z2488,Z3898⟩,⟨(R (R u79 (R Z773 u75 75) 79) u80 80),Z1905,(R Z2804 u126 126),Z4060⟩,⟨Z1018,(R u57 Z2067 57),(R u121 Z2980 121),Z1018⟩⟩,⟨⟨(R u1 Z103 1),(R u121 Z1280 121),Z2385,Z3517⟩,⟨(R (R (R Z480 u12 12) u14 14) u26 26),(R u36 Z1727 36),Z2588,(R Z3983 u26 26)⟩,⟨(R (R Z904 u22 22) u26 26),Z1958,Z2840,Z4120⟩,⟨Z1038,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3150 121),Z1038⟩⟩,⟨⟨Z173,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u79 Z2415 79),Z3663⟩,⟨Z528,(R u36 Z1774 36),Z2628,Z4008⟩,⟨Z936,(R u101 Z1997 101),Z2902,Z4147⟩,⟨(R u85 Z1108 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3258,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1182,(R u37 Z2290 37),Z3352⟩,⟨(R u79 Z334 79),Z1553,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3810⟩,⟨(R u78 Z715 78),(R u37 Z1873 37),(R u101 (R u85 Z2746 85) 101),(R Z4041 u26 26)⟩,⟨Z984,Z2046,(R u121 Z2934 121),Z984⟩⟩,⟨⟨(R u65 Z65 65),Z1227,(R u62 Z2346 62),Z3475⟩,⟨(R Z405 u80 80),(R u32 Z1614 32),Z2541,Z3902⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),(R u37 Z1910 37),Z2813,Z4084⟩,⟨Z1023,(R u57 Z2080 57),(R u121 Z3037 121),Z1023⟩⟩,⟨⟨(R u65 Z118 65),(R Z1336 u94 94),Z2394,Z3524⟩,⟨(R u78 Z491 78),Z1732,Z2592,Z3990⟩,⟨Z922,(R u37 Z1969 37),Z2851,Z4126⟩,⟨(R (R (R (R u21 (R Z1059 u5 5) 21) u22 22) u29 29) u53 53),Z2154,(R u62 (R u30 Z3168 30) 62),(R (R (R (R u21 (R Z1059 u5 5) 21) u22 22) u29 29) u53 53)⟩⟩,⟨⟨(R u76 Z181 76),Z1389,Z2420,Z3670⟩,⟨(R u76 Z605 76),(R Z1791 u33 33),Z2642,Z4016⟩,⟨Z944,Z2009,Z2907,Z4155⟩,⟨(R u21 Z1130 21),Z2201,Z3262,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 Z1191 32),(R u101 Z2311 101),Z3417⟩,⟨(R u79 Z346 79),Z1571,Z2475,Z3820⟩,⟨(R (R (R u78 Z721 78) u80 80) u94 94),(R u101 Z1890 101),(R u62 Z2767 62),(R Z4046 u26 26)⟩,⟨Z992,Z2053,(R u121 Z2938 121),Z992⟩⟩,⟨⟨(R u65 Z70 65),Z1235,(R u78 Z2362 78),Z3493⟩,⟨(R u1 Z414 1),(R u101 (R u65 Z1698 65) 101),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3909⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1933 101),Z2824,Z4094⟩,⟨Z1029,(R u121 Z2102 121),(R u121 Z3041 121),Z1029⟩⟩,⟨⟨(R Z139 u75 75),(R Z1340 u94 94),(R Z2406 u15 15),Z3613⟩,⟨(R u78 (R u76 Z497 76) 78),Z1757,Z2613,Z3997⟩,⟨Z926,(R u37 Z1974 37),Z2858,Z4133⟩,⟨(R u85 Z1064 85),Z2165,Z3227,(R u85 Z1064 85)⟩⟩,⟨⟨Z285,(R Z1393 u75 75),(R u79 Z2426 79),Z3742⟩,⟨(R (R u76 (R Z613 u75 75) 76) u80 80),Z1811,Z2646,Z4023⟩,⟨Z957,Z2019,Z2911,Z957⟩,⟨(R u21 Z1142 21),(R Z2220 u75 75),(R (R (R Z3313 u96 96) u124 124) u126 126),(R u21 Z1142 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1166 85),(R u76 Z2256 76),Z3321⟩,⟨(R u78 Z291 78),(R (R Z1442 u96 96) u124 124),Z2437,Z3755⟩,⟨(R u79 (R u78 Z645 78) 79),(R u36 Z1825 36),(R (R Z2694 u100 100) u124 124),Z4029⟩,⟨Z970,Z2026,(R u57 Z2927 57),Z970⟩⟩,⟨⟨(R u1 Z38 1),(R u32 Z1202 32),Z2329,Z3427⟩,⟨Z386,(R u79 Z1596 79),(R Z2485 u80 80),Z3854⟩,⟨(R u79 Z770 79),(R u101 Z1898 101),Z2795,Z4056⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R Z2062 u100 100),(R u121 Z2943 121),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z91 1),(R u121 Z1271 121),(R Z2376 u126 126),Z3503⟩,⟨(R u65 Z450 65),(R u36 Z1724 36),Z2577,Z3917⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1939 101),Z2837,Z4116⟩,⟨Z1034,Z2135,(R u57 Z3117 57),Z1034⟩⟩,⟨⟨(R u36 Z160 36),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u79 Z2412 79),Z3645⟩,⟨(R u78 Z502 78),(R u36 Z1770 36),Z2625,Z4002⟩,⟨Z931,(R u101 Z1988 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4141⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2170,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u85 (R Z1075 u69 69) 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1170 85),(R u37 Z2278 37),Z3327⟩,⟨(R (R Z321 u5 5) u15 15),(R u85 Z1490 85),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3769⟩,⟨(R u78 Z702 78),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R u101 (R u85 Z2736 85) 101),(R Z4037 u26 26)⟩,⟨Z981,Z2031,(R u121 Z2931 121),Z981⟩⟩,⟨⟨(R u1 Z45 1),Z1220,Z2340,Z3470⟩,⟨(R Z401 u80 80),(R Z1601 u96 96),(R u57 Z2490 57),Z3899⟩,⟨(R (R u79 Z774 79) u80 80),(R u37 Z1906 37),Z2806,Z4061⟩,⟨Z1020,(R u57 Z2070 57),(R u121 Z2981 121),Z1020⟩⟩,⟨⟨(R u1 Z104 1),Z1316,Z2387,Z3519⟩,⟨(R u78 (R u76 Z486 76) 78),(R u36 Z1728 36),Z2589,(R Z3984 u26 26)⟩,⟨(R (R Z908 u22 22) u26 26),(R u37 Z1959 37),Z2841,Z4123⟩,⟨Z1039,(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z3155 u126 126),Z1039⟩⟩,⟨⟨(R u76 Z175 76),Z1368,Z2416,Z3665⟩,⟨Z532,(R u36 Z1775 36),Z2630,Z4009⟩,⟨Z941,(R u101 Z1998 101),Z2903,Z4149⟩,⟨(R u85 Z1109 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3259,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u32 Z1187 32),(R Z2299 u173 173),Z3384⟩,⟨(R u79 Z335 79),(R u32 Z1558 32),Z2467,Z3813⟩,⟨(R (R (R u78 Z718 78) u80 80) u94 94),(R u37 Z1875 37),Z2753,(R Z4042 u26 26)⟩,⟨Z985,Z2047,(R u121 Z2935 121),Z985⟩⟩,⟨⟨(R u65 Z67 65),(R Z1229 u96 96),(R Z2351 u14 14),Z3488⟩,⟨Z406,(R u32 (R u30 Z1620 30) 32),Z2547,Z3905⟩,⟨Z830,(R u37 Z1911 37),Z2814,Z4086⟩,⟨Z1026,(R u121 Z2093 121),(R u121 Z3038 121),Z1026⟩⟩,⟨⟨(R u65 Z126 65),(R Z1337 u94 94),Z2399,Z3525⟩,⟨(R u78 Z492 78),(R Z1737 u33 33),Z2593,Z3992⟩,⟨Z923,(R u37 Z1970 37),Z2852,Z4128⟩,⟨(R u85 Z1060 85),Z2158,(R u62 (R u30 Z3178 30) 62),(R u85 Z1060 85)⟩⟩,⟨⟨(R u76 Z184 76),(R Z1390 u75 75),(R u79 Z2421 79),Z3689⟩,⟨(R u76 Z607 76),Z1808,Z2643,(R Z4017 u26 26)⟩,⟨Z945,Z2011,Z2908,Z4161⟩,⟨(R u21 Z1131 21),Z2217,Z3263,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1192,(R u101 Z2316 101),Z3418⟩,⟨(R Z349 u69 69),(R (R Z1579 u15 15) u29 29),Z2478,Z3821⟩,⟨(R (R (R u78 Z723 78) u80 80) u94 94),(R u101 Z1892 101),(R u62 Z2770 62),(R Z4049 u26 26)⟩,⟨Z995,Z2057,(R u121 Z2939 121),Z995⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1251 57),Z2366,Z3495⟩,⟨(R u1 Z415 1),(R u101 (R u65 Z1703 65) 101),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3910⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1934 101),(R Z2828 u53 53),Z4096⟩,⟨Z1030,(R u121 Z2106 121),(R Z3050 u124 124),Z1030⟩⟩,⟨⟨Z141,Z1341,(R Z2407 u15 15),Z3632⟩,⟨(R u78 (R u76 Z498 76) 78),Z1758,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3998⟩,⟨Z927,(R Z1983 u167 167),Z2859,Z4134⟩,⟨(R u85 Z1065 85),Z2166,Z3231,(R u85 Z1065 85)⟩⟩,⟨⟨Z286,Z1422,(R u79 Z2427 79),Z3749⟩,⟨(R (R u76 (R Z614 u75 75) 76) u80 80),(R Z1813 u100 100),Z2674,Z4024⟩,⟨Z959,Z2020,(R u57 Z2923 57),Z959⟩,⟨(R u21 Z1144 21),(R Z2221 u75 75),(R (R (R Z3316 u96 96) u124 124) u126 126),(R u21 Z1144 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u85 Z1167 85),(R u76 Z2262 76),Z3322⟩,⟨Z292,(R u85 Z1484 85),Z2439,Z3756⟩,⟨(R u79 (R u78 Z647 78) 79),(R u36 Z1831 36),(R (R Z2697 u100 100) u124 124),Z4030⟩,⟨Z971,(R u36 Z2028 36),(R u57 Z2928 57),Z971⟩⟩,⟨⟨(R u1 Z39 1),Z1214,Z2330,Z3428⟩,⟨Z391,Z1597,(R Z2486 u80 80),Z3866⟩,⟨(R (R u79 (R Z771 u75 75) 79) u80 80),(R u101 Z1901 101),Z2798,Z4057⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R Z2063 u100 100),(R u121 Z2944 121),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z92 1),(R u121 Z1274 121),Z2382,Z3505⟩,⟨(R Z455 u75 75),(R u36 Z1725 36),Z2583,Z3981⟩,⟨Z883,(R u101 Z1940 101),Z2838,Z4117⟩,⟨Z1035,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3143 121),Z1035⟩⟩,⟨⟨(R Z162 u12 12),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2413,Z3651⟩,⟨(R u78 Z503 78),(R u36 Z1771 36),Z2626,Z4003⟩,⟨Z932,(R u101 Z1995 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4143⟩,⟨(R u85 Z1103 85),Z2183,Z3247,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1171 85),(R u37 Z2284 37),Z3328⟩,⟨(R u79 Z331 79),(R u85 Z1493 85),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3773⟩,⟨(R u78 Z704 78),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R u101 (R u85 Z2742 85) 101),(R Z4039 u26 26)⟩,⟨Z982,Z2035,(R u121 Z2932 121),Z982⟩⟩,⟨⟨(R u65 Z63 65),Z1221,(R u62 Z2341 62),Z3471⟩,⟨(R Z403 u80 80),(R u32 (R u30 Z1608 30) 32),(R (R Z2511 u33 33) u53 53),Z3900⟩,⟨(R (R u79 (R Z775 u75 75) 79) u80 80),(R u37 Z1907 37),Z2811,Z4064⟩,⟨Z1021,(R u57 Z2074 57),(R u121 Z2982 121),Z1021⟩⟩,⟨⟨(R u65 Z115 65),Z1328,Z2388,Z3521⟩,⟨(R u76 Z488 76),Z1729,Z2590,Z3985⟩,⟨Z920,(R u37 Z1960 37),Z2849,Z4124⟩,⟨Z1040,Z2145,(R u62 Z3166 62),Z1040⟩⟩,⟨⟨(R u76 Z178 76),Z1372,(R u79 Z2417 79),Z3666⟩,⟨(R (R Z533 u12 12) u15 15),Z1782,Z2639,Z4010⟩,⟨Z942,(R u101 Z1999 101),Z2904,Z4150⟩,⟨(R u85 Z1112 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3260,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1189,(R u101 Z2304 101),Z3412⟩,⟨(R u79 Z343 79),(R u32 Z1560 32),Z2472,Z3816⟩,⟨(R (R u78 Z719 78) u80 80),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u62 Z2764 62),(R Z4043 u26 26)⟩,⟨Z989,Z2051,(R u121 Z2936 121),Z989⟩⟩,⟨⟨(R u65 Z68 65),(R Z1230 u96 96),Z2356,Z3489⟩,⟨(R u1 Z408 1),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2548,Z3907⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1913 37),Z2815,Z4088⟩,⟨Z1027,(R u121 Z2096 121),(R u121 Z3039 121),Z1027⟩⟩,⟨⟨(R u65 Z127 65),Z1338,Z2403,Z3559⟩,⟨Z495,Z1755,Z2594,Z3995⟩,⟨Z924,(R u37 Z1971 37),Z2855,Z4129⟩,⟨(R u85 Z1061 85),Z2160,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),(R u85 Z1061 85)⟩⟩,⟨⟨(R Z190 u100 100),(R Z1391 u75 75),(R u79 Z2424 79),Z3690⟩,⟨(R u76 Z611 76),Z1809,Z2644,Z4018⟩,⟨Z954,(R u36 Z2016 36),Z2909,Z4164⟩,⟨(R u21 Z1133 21),(R Z2218 u75 75),Z3298,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u32 Z1199 32),(R u101 Z2317 101),Z3420⟩,⟨Z353,(R u79 Z1591 79),Z2482,Z3823⟩,⟨(R u79 Z764 79),(R u101 Z1894 101),(R (R Z2776 u22 22) u53 53),Z4052⟩,⟨Z1001,(R Z2058 u100 100),(R u121 Z2940 121),Z1001⟩⟩,⟨⟨Z87,(R (R Z1256 u26 26) u29 29),(R u78 Z2368 78),Z3496⟩,⟨(R u1 Z420 1),(R u101 (R u65 Z1704 65) 101),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3911⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1936 101),(R Z2829 u53 53),Z4102⟩,⟨Z1031,(R u121 Z2109 121),Z3105,Z1031⟩⟩,⟨⟨(R u36 Z151 36),Z1353,(R Z2408 u15 15),Z3635⟩,⟨(R u76 Z499 76),(R Z1760 u100 100),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3999⟩,⟨Z928,(R u101 Z1985 101),Z2862,Z4136⟩,⟨(R u85 Z1066 85),Z2167,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u85 Z1066 85)⟩⟩,⟨⟨(R u78 Z287 78),(R u76 Z1423 76),(R u79 Z2428 79),Z3752⟩,⟨(R (R u76 (R Z616 u75 75) 76) u80 80),(R Z1814 u100 100),Z2677,Z4025⟩,⟨Z962,(R u36 Z2022 36),(R u57 Z2924 57),Z962⟩,⟨(R Z1154 u151 151),(R Z2222 u75 75),Z3317,(R Z1154 u151 151)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
