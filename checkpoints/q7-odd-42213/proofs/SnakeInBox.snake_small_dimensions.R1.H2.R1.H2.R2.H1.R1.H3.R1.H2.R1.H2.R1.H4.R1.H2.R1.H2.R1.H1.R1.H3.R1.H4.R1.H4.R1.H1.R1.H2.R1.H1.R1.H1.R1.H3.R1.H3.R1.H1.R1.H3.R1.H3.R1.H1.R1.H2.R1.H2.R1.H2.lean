import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2755655 : Store4 := (node (node (node (node (node (lf 286727) (lf 34088551858214) (lf 53332690051105) (lf 3326269)) (node (lf 2951695242168969035784) (lf 1728707) (lf 68727060930637) (lf 1597475)) (node (lf 1315106069726666786) (lf 7449747535) (lf 679987) (lf 15772418144)) (node (lf 4094009381) (lf 9076770979996205891734) (lf 9445881521099734106334) (lf 4094009381))) (node (node (lf 4764803079) (lf 101717040857256) (lf 6913040483) (lf 3342667)) (node (lf 1252047979033059334) (lf 56630687948871) (lf 8855504637150434525356) (lf 17046986878)) (node (lf 56628540153895) (lf 6510223439) (lf 1728691) (lf 138554572243056)) (node (lf 7449600047) (lf 9224371956933029675162) (lf 1157564759124345056) (lf 7449600047))) (node (node (lf 1140924423) (lf 1564735) (lf 9003056068993060733092) (lf 3195245)) (node (lf 18925436955) (lf 745551) (lf 140203907735727) (lf 15302295652)) (node (lf 6715398561535624495238) (lf 132505178595473) (lf 8523833403) (lf 6715398561535624495238)) (node (lf 11215841098488869093392) (lf 16980353229) (lf 3326235) (lf 11215841098488869093392))) (node (node (lf 13758505101) (lf 12819325111) (lf 132506789404901) (lf 12080775184)) (node (lf 122058542629006) (lf 7315497029) (lf 62129655382064) (lf 15033983072)) (node (lf 8560118009301034123428) (lf 761925) (lf 68726725247036) (lf 8560118009301034123428)) (node (lf 1378133375436873762) (lf 15101321435) (lf 3195179) (lf 1378133375436873762)))) (node (node (node (lf 1597573) (lf 100617327796375) (lf 53332622934048) (lf 3309887)) (node (lf 7674638247921714299016) (lf 6778626117) (lf 13429788193594314358860) (lf 15033720928)) (node (lf 125906229469349) (lf 7449862223) (lf 2007267) (lf 126459138850916)) (node (lf 11879686309) (lf 1835225) (lf 9445881518900173848766) (lf 11879686309))) (node (node (lf 4765048839) (lf 4094124059) (lf 59930162520133) (lf 3293533)) (node (lf 12282159239) (lf 118211393151111) (lf 62129856897103) (lf 117659019165736)) (node (lf 56628540137479) (lf 62127843434513) (lf 16443547829) (lf 56628540137479)) (node (lf 16040468655) (lf 8389369947) (lf 3227907) (lf 16040468655))) (node (node (lf 2751537159) (lf 1432213954964701238) (lf 61029808136231) (lf 3162479)) (node (lf 12550627475) (lf 1925325) (lf 140203773255855) (lf 16912908412)) (node (lf 26940786663433) (lf 132506252353681) (lf 17114816731) (lf 26940786663433)) (node (lf 16174686383) (lf 69825498701915) (lf 3293473) (lf 16174686383))) (node (node (lf 918828891648401540) (lf 17114325167) (lf 131957033582820) (lf 123154966773776)) (node (lf 1335331) (lf 14832771277) (lf 141303419314353) (lf 16107724912)) (node (lf 385059) (lf 51682885648454) (lf 1153060609606910172) (lf 385059)) (node (lf 12550856883) (lf 140202833862863) (lf 3326251) (lf 12550856883)))) (node (node (node (lf 1597587) (lf 9076653869361651925142) (lf 141302345474257) (lf 3227975)) (node (lf 10403111059) (lf 112163408068740) (lf 139104396091621) (lf 15436374118)) (node (lf 125905692565637) (lf 14966989007) (lf 2023651) (lf 139653278580836)) (node (lf 15906218125) (lf 8255168603) (lf 17249067261) (lf 15906218125))) (node (node (lf 13355786375) (lf 8254906427) (lf 59380406698052) (lf 3277151)) (node (lf 963870385950048390) (lf 5436399685) (lf 69826438291535) (lf 15771959336)) (node (lf 100617059377319) (lf 53331750395921) (lf 16577781975) (lf 100617059377319)) (node (lf 16040583343) (lf 8389369933) (lf 3326211) (lf 16040583343))) (node (node (lf 335881) (lf 1564859) (lf 60480052314150) (lf 3285391)) (node (lf 1261708) (lf 1794243) (lf 62129856946257) (lf 123157516910646)) (node (lf 26391030841352) (lf 1728595) (lf 2072701) (lf 26391030841352)) (node (lf 16174686381) (lf 69825364451415) (lf 3227941) (lf 16174686381))) (node (node (lf 11745239183) (lf 12752191664) (lf 1941739) (lf 138548129792016)) (node (lf 811043) (lf 13758931085) (lf 8892402629997261095088) (lf 125358687682646)) (node (lf 1925293) (lf 119311441748167) (lf 69827243663455) (lf 1925293)) (node (lf 134152768102578) (lf 14967070935) (lf 3326257) (lf 134152768102578)))) (node (node (node (lf 13221601413) (lf 12416639157) (lf 1153045214564942032) (lf 3195211)) (node (lf 3691175943) (lf 6912860231) (lf 139104396091565) (lf 16107462768)) (node (lf 1368103) (lf 13893165199) (lf 2056403) (lf 139653412798566)) (node (lf 4228259887) (lf 16846135515) (lf 141304224686305) (lf 4228259887))) (node (node (lf 13355901063) (lf 16845856923) (lf 130307766132901) (lf 3228003)) (node (lf 270345) (lf 5369282568) (lf 140203907735783) (lf 12215287862)) (node (lf 127004935774343) (lf 62128917192721) (lf 8523849851) (lf 127004935774343)) (node (lf 62125695688745) (lf 16980353243) (lf 3277079) (lf 62125695688745))) (node (node (lf 1155085) (lf 17114325175) (lf 8781695141208057757862) (lf 3187075)) (node (lf 10403111055) (lf 5436448837) (lf 62129789829200) (lf 131953610063926)) (node (lf 128105521160359) (lf 14698602707) (lf 68727664902236) (lf 128105521160359)) (node (lf 16174686353) (lf 12913288357932668993614) (lf 3227943) (lf 16174686353))) (node (node (lf 26940249612297) (lf 140750240546992) (lf 1941613) (lf 1474595)) (node (lf 1859747) (lf 8707854109071898083468) (lf 1007699) (lf 138552827412566)) (node (lf 1417261) (lf 135804250415255) (lf 69827176546398) (lf 1417261)) (node (lf 34638307680295) (lf 17114587351) (lf 3178813) (lf 34638307680295))))) (node (node (node (node (lf 17314365446) (lf 34088551858198) (lf 53332689952801) (lf 3211583)) (node (lf 97316511015053) (lf 1859779) (lf 68727060930605) (lf 1597603)) (node (lf 99517413531813) (lf 6375989319) (lf 67076786634802) (lf 131956428636256)) (node (lf 3020201997) (lf 9076798002144061472918) (lf 9445881521099734106302) (lf 3020201997))) (node (node (lf 1543626759) (lf 1531963) (lf 1594330349893869602) (lf 3178833)) (node (lf 12282159251) (lf 56630687883271) (lf 9298240007368015970476) (lf 12080971816)) (node (lf 56627600613383) (lf 7583965263) (lf 9224480056518695862450) (lf 139654083887216)) (node (lf 11879702695) (lf 1810525) (lf 3162371) (lf 11879702695))) (node (node (lf 1140924423) (lf 69823216705591) (lf 9003074083391570215076) (lf 3244397)) (node (lf 1269907) (lf 181425459019852) (lf 140203773452495) (lf 15436513382)) (node (lf 8486285992611741450374) (lf 132506252353741) (lf 17114833147) (lf 8486285992611741450374)) (node (lf 11216124826914795126800) (lf 1135030266232520908) (lf 3211553) (lf 11216124826914795126800))) (node (node (lf 11610988677) (lf 17114325179) (lf 128108608659625) (lf 100065222246416)) (node (lf 122058542596238) (lf 7315628109) (lf 132507191877809) (lf 15302418532)) (node (lf 8560118009301034123400) (lf 6174687300) (lf 9445872513900345131228) (lf 8560118009301034123400)) (node (lf 12282405043) (lf 123710025162959) (lf 3244331) (lf 12282405043)))) (node (node (node (lf 1335431) (lf 105015642742935) (lf 53332622835744) (lf 3326271)) (node (lf 936845489248256140) (lf 827461) (lf 13429734148748914294828) (lf 15301640227)) (node (lf 125905424130181) (lf 6375989263) (lf 2007251) (lf 15772450916)) (node (lf 15906250925) (lf 1794139) (lf 9408965512754617893054) (lf 15906250925))) (node (node (lf 2582715319200744800263) (lf 8254890043) (lf 59930162520101) (lf 3342685)) (node (lf 14429642887) (lf 127008023044231) (lf 62129856897071) (lf 123156577386536)) (node (lf 88858040197222780681601030) (lf 6510223437) (lf 17114783975) (lf 88858040197222780681601030)) (node (lf 12819226791) (lf 6510321741) (lf 3252619) (lf 12819226791))) (node (node (lf 2751602697) (lf 1432213954964701230) (lf 60480052543558) (lf 3211631)) (node (lf 14698373275) (lf 1695939) (lf 8855513644349823500462) (lf 17047126142)) (node (lf 26940786647049) (lf 1080987069898670284) (lf 17114816699) (lf 26940786647049)) (node (lf 132503030849681) (lf 53332690001999) (lf 3326241) (lf 132503030849681))) (node (node (lf 1216014783430647814) (lf 12819308721) (lf 128108541542568) (lf 125353990062096)) (node (lf 303139) (lf 15906513101) (lf 132506789224625) (lf 16913031292)) (node (lf 483375) (lf 51682885648406) (lf 1139548161054703836) (lf 483375)) (node (lf 12550824083) (lf 15101321423) (lf 3178801) (lf 12550824083)))) (node (node (node (lf 873787397950718084) (lf 9076626847213796245654) (lf 141302345441489) (lf 3293511)) (node (lf 14161240211) (lf 125357547602052) (lf 132507057823949) (lf 1925155)) (node (lf 125906229436549) (lf 16040730831) (lf 2023635) (lf 15772467302)) (node (lf 1062946280693858444) (lf 4501428942933745877018) (lf 141304358904033) (lf 1062946280693858444))) (node (node (lf 11208351879) (lf 4501284810151336230938) (lf 59380406698020) (lf 3318163)) (node (lf 270359) (lf 4765294601) (lf 69826438291503) (lf 131952670539816)) (node (lf 127005338443943) (lf 7584096337) (lf 16577781943) (lf 127005338443943)) (node (lf 16040452239) (lf 12839492374438441861196) (lf 3350935) (lf 16040452239))) (node (node (lf 92918464454791) (lf 17114325179) (lf 131407143297191) (lf 3309935)) (node (lf 1802394) (lf 1925339) (lf 62129856946225) (lf 125356540198966)) (node (lf 26391030824968) (lf 712787) (lf 68727732019293) (lf 26391030824968)) (node (lf 11879653521) (lf 69825364418639) (lf 3309861) (lf 11879653521))) (node (node (lf 13892722831) (lf 140750240546992) (lf 1958123) (lf 139647641436176)) (node (lf 1351843) (lf 15906611405) (lf 9445818464107209818288) (lf 126458199326806)) (node (lf 1925295) (lf 119311441748119) (lf 69827243663423) (lf 1925295)) (node (lf 134152566751396) (lf 17114587355) (lf 3162419) (lf 134152566751396)))) (node (node (node (lf 13221798021) (lf 101717107974313) (lf 1153045214564909264) (lf 3244363)) (node (lf 5838659591) (lf 6912925767) (lf 139104127590605) (lf 16912449571)) (node (lf 30239724216359) (lf 16040845519) (lf 2056371) (lf 16108052592)) (node (lf 7449485359) (lf 14832853147) (lf 17249050865) (lf 7449485359))) (node (node (lf 13356032135) (lf 1126004372998078618) (lf 9003074085041039229124) (lf 3309923)) (node (lf 2147663880) (lf 5369266184) (lf 132507192058063) (lf 1597620)) (node (lf 127005875364007) (lf 101553901350691461298487312) (lf 8389615707) (lf 127005875364007)) (node (lf 26941055115281) (lf 139103322218701) (lf 3244315) (lf 26941055115281))) (node (node (lf 147339658756109) (lf 1564847) (lf 9076843046387410583718) (lf 3219847)) (node (lf 104463940632718) (lf 6241787981) (lf 62129789829168) (lf 138550679928886)) (node (lf 101716705222821) (lf 14430134419) (lf 68727664902204) (lf 101716705222821)) (node (lf 8855234388183685070992) (lf 12913288357382577635406) (lf 3309863) (lf 8855234388183685070992))) (node (node (lf 44533509529617) (lf 17181376688) (lf 68727060930661) (lf 1474723)) (node (lf 1351717) (lf 1695823) (lf 1007667) (lf 139652339056726)) (node (lf 3288703013) (lf 9076798002144061571270) (lf 69827176546366) (lf 3288703013)) (node (lf 34638307680279) (lf 17114587343) (lf 3244349) (lf 34638307680279))))) (node (node (node (node (lf 1106053) (lf 30239925518358) (lf 53332555735073) (lf 3244351)) (node (lf 792713258540826760) (lf 1613893) (lf 68726792429645) (lf 14362001443)) (node (lf 125905692598437) (lf 7449731143) (lf 2023669) (lf 138553498501216)) (node (lf 7315234853) (lf 9076798001593970114710) (lf 9445881521099733975230) (lf 7315234853))) (node (node (lf 2617434119) (lf 4228358203) (lf 15504023779) (lf 3178845)) (node (lf 14429642899) (lf 12027736550504854511622) (lf 1957999) (lf 100066832859176)) (node (lf 30239724199943) (lf 62128917192783) (lf 16980549861) (lf 139654889193596)) (node (lf 12819243183) (lf 6510321755) (lf 3187075) (lf 12819243183))) (node (node (lf 2751537159) (lf 69823216672815) (lf 9003074085041038983332) (lf 3309933)) (node (lf 1532059) (lf 1695949) (lf 140203773452463) (lf 1925300)) (node (lf 1384489) (lf 123709085556881) (lf 16980599003) (lf 1384489)) (node (lf 11879702697) (lf 1826911) (lf 3244321) (lf 11879702697))) (node (node (lf 13758472325) (lf 12819292335) (lf 132506789404841) (lf 13087408144)) (node (lf 6509830161) (lf 6241755149) (lf 141303419347177) (lf 15436636262)) (node (lf 385069) (lf 1761367) (lf 1153060609606975724) (lf 385069)) (node (lf 12550840499) (lf 140202833862871) (lf 3260715) (lf 12550840499)))) (node (node (node (lf 1597575) (lf 7010591510958326464662) (lf 53332488618016) (lf 3350935)) (node (lf 936845489248256136) (lf 6778626117) (lf 13429788193594314162220) (lf 15302156388)) (node (lf 99517413499013) (lf 7449731087) (lf 2007219) (lf 131956697071716)) (node (lf 11611185293) (lf 6376104027) (lf 141304359002353) (lf 11611185293))) (node (node (lf 10134560903) (lf 4228341811) (lf 55531981545509) (lf 3211615)) (node (lf 14429905047) (lf 963883583311200390) (lf 69826572574799) (lf 125355600674856)) (node (lf 88859811084653856798556166) (lf 7583965261) (lf 17114783959) (lf 88859811084653856798556166)) (node (lf 11745419407) (lf 8389402717) (lf 3260675) (lf 11745419407))) (node (node (lf 139273) (lf 1432213954964668462) (lf 60480052543526) (lf 3244399)) (node (lf 14698111123) (lf 1794255) (lf 9372026984762365821102) (lf 13087719478)) (node (lf 26391030841380) (lf 1008921229322190992) (lf 16846119099) (lf 26391030841380)) (node (lf 11879686313) (lf 69825498701911) (lf 3178789) (lf 11879686313))) (node (node (lf 9731956871) (lf 17248542897) (lf 131957033582760) (lf 15771762704)) (node (lf 319523) (lf 14832738501) (lf 9445818464107210014928) (lf 17047249022)) (node (lf 1342104577880981538) (lf 47834259308566) (lf 1153060609204256988) (lf 1342104577880981538)) (node (lf 101167217918116) (lf 17114603743) (lf 3211569) (lf 101167217918116)))) (node (node (node (lf 11074084997) (lf 9076653869361651826838) (lf 1013431976714764496) (lf 3342663)) (node (lf 945853788618670227) (lf 1630279) (lf 132507057823917) (lf 1925283)) (node (lf 6641602578041397330052) (lf 14027448463) (lf 2023603) (lf 131956831289446)) (node (lf 1433647) (lf 14967087323) (lf 17249067249) (lf 1433647))) (node (node (lf 13355835527) (lf 12819325083) (lf 55531914428452) (lf 3342687)) (node (lf 188425) (lf 5369282628) (lf 13503521126143398363182) (lf 138549740404776)) (node (lf 100616656707719) (lf 6510223377) (lf 16577650871) (lf 100616656707719)) (node (lf 8781505959783715618958) (lf 139103322218715) (lf 3178765) (lf 8781505959783715618958))) (node (node (lf 92918464454789) (lf 12819292335) (lf 9076870068535266394310) (lf 3342703)) (node (lf 14765211788) (lf 1053962173398220994) (lf 62129856716849) (lf 126456051843126)) (node (lf 97318121824421) (lf 745555) (lf 68727731888189) (lf 97318121824421)) (node (lf 16174686377) (lf 12913153249393756520526) (lf 3326245) (lf 16174686377))) (node (node (lf 927837190414786694) (lf 17181425848) (lf 1925347) (lf 11274616867)) (node (lf 1368227) (lf 14832738445) (lf 9445818463007429755056) (lf 15772336214)) (node (lf 1925307) (lf 122610110881991) (lf 69827243532351) (lf 1925307)) (node (lf 134152768102564) (lf 140202699579599) (lf 3227955) (lf 134152768102564)))) (node (node (node (lf 1105927) (lf 12416639145) (lf 1153045214430691536) (lf 3260747)) (node (lf 5838921751) (lf 5839052807) (lf 139104127590573) (lf 16912769148)) (node (lf 56628003282983) (lf 16040714383) (lf 1859795) (lf 16913358972)) (node (lf 4228243495) (lf 14967070875) (lf 17249050849) (lf 4228243495))) (node (node (lf 7305658333200028598407) (lf 173726931304492) (lf 9003074085041039229092) (lf 3342691)) (node (lf 1269787) (lf 647245) (lf 132507192058031) (lf 14362771542)) (node (lf 127005338427527) (lf 132506252353743) (lf 8389615675) (lf 127005338427527)) (node (lf 62125695672361) (lf 15101305037) (lf 3277083) (lf 62125695672361))) (node (node (lf 9731940485) (lf 17114325167) (lf 9076870068535266164902) (lf 10939924496)) (node (lf 122056126677134) (lf 7315529805) (lf 508967238280806448) (lf 139650191573046)) (node (lf 128104984289445) (lf 6241804357) (lf 68727664771132) (lf 128104984289445)) (node (lf 1466419) (lf 123710025195735) (lf 3326247) (lf 1466419))) (node (node (lf 2951623176328392572936) (lf 1614019) (lf 62129722662989) (lf 12214255651)) (node (lf 55528357437477) (lf 5436465223) (lf 811091) (lf 125359358771296)) (node (lf 4094042157) (lf 8191327264458147414166) (lf 69827176415294) (lf 4094042157)) (node (lf 30239992635415) (lf 1843297) (lf 3277117) (lf 30239992635415))))) (node (node (node (node (lf 1335429) (lf 34088551759894) (lf 53332622934096) (lf 3277119)) (node (lf 936828446616682632) (lf 630853) (lf 68726792429613) (lf 14362632278)) (node (lf 99517145063557) (lf 5302181903) (lf 2056437) (lf 139653010145376)) (node (lf 7315365933) (lf 1777878) (lf 9445881521099197104318) (lf 7315365933))) (node (node (lf 4764917767) (lf 4094124083) (lf 1876069) (lf 3277149)) (node (lf 118209782145171) (lf 127008023109831) (lf 69826572574823) (lf 13087604776)) (node (lf 56628540203047) (lf 53331750412305) (lf 16980549813) (lf 56628540203047)) (node (lf 11879702671) (lf 68725987057755) (lf 3195139) (lf 11879702671))) (node (node (lf 73735) (lf 1432179320012849198) (lf 1892455) (lf 3342701)) (node (lf 1794203) (lf 1679555) (lf 131407143362735) (lf 16107602032)) (node (lf 26940786663461) (lf 132505178579089) (lf 16980598971) (lf 26940786663461)) (node (lf 11879702673) (lf 53332690034775) (lf 3277089) (lf 11879702673))) (node (node (lf 13758734477) (lf 17114325175) (lf 132506789388457) (lf 117657408552976)) (node (lf 158336117121040) (lf 14027432133) (lf 132507057856721) (lf 1925315)) (node (lf 483373) (lf 52232641372183) (lf 1153060609606975708) (lf 483373)) (node (lf 12148170899) (lf 15101321431) (lf 3309867) (lf 12148170899)))) (node (node (node (lf 1335443) (lf 9076653869361651925158) (lf 123709890961617) (lf 3211591)) (node (lf 936845489248239752) (lf 125907840311429) (lf 13429788191944442740780) (lf 15435874339)) (node (lf 125906229502117) (lf 14027448519) (lf 2056439) (lf 138553766936676)) (node (lf 15906218149) (lf 6376087635) (lf 141304359002337) (lf 15906218149))) (node (node (lf 11208302727) (lf 4228341787) (lf 59930162274341) (lf 3244383)) (node (lf 118209782145159) (lf 1035941177349128326) (lf 69826572574767) (lf 126455112319016)) (node (lf 88859811120685952352403462) (lf 62128917192781) (lf 17114783927) (lf 88859811120685952352403462)) (node (lf 16040452263) (lf 68725987057741) (lf 3293443) (lf 16040452263))) (node (node (lf 2751602697) (lf 12819325111) (lf 56631426072614) (lf 3260783)) (node (lf 14832328845) (lf 1925327) (lf 1974385) (lf 117659958689846)) (node (lf 22542538801160) (lf 1080978823360118928) (lf 9372081034554964132026) (lf 22542538801160)) (node (lf 11879686289) (lf 69825498701903) (lf 3195173) (lf 11879686289))) (node (node (lf 96216999387271) (lf 17248493745) (lf 131957033566376) (lf 131951059927056)) (node (lf 417827) (lf 15906480325) (lf 9445818464107210014896) (lf 123159664394326)) (node (lf 1433773) (lf 51682885550102) (lf 2089087) (lf 1433773)) (node (lf 1098979476296319140) (lf 140202699612375) (lf 3309873) (lf 1098979476296319140)))) (node (node (node (lf 11074117765) (lf 9076653868811560468630) (lf 1153045214564942040) (lf 3162443)) (node (lf 1237015) (lf 5839118407) (lf 139104396091597) (lf 16107044899)) (node (lf 8412490009117514285188) (lf 16040714439) (lf 2056419) (lf 138553901154406)) (node (lf 3288719399) (lf 14832853203) (lf 17249067233) (lf 3288719399))) (node (node (lf 11208417415) (lf 12550824091) (lf 59380406452260) (lf 3195235)) (node (lf 2214780937) (lf 4698177544) (lf 13503584176538181550126) (lf 139649252048936)) (node (lf 127005875314855) (lf 7583965201) (lf 2056315) (lf 127005875314855)) (node (lf 1450033) (lf 15101305051) (lf 3211535) (lf 1450033))) (node (node (lf 92368171745412) (lf 1564855) (lf 9076870068535266394278) (lf 3252619)) (node (lf 1802380) (lf 1679437) (lf 62129722499121) (lf 15772074038)) (node (lf 128104984289447) (lf 6107619411) (lf 68726792364093) (lf 128104984289447)) (node (lf 132503030800529) (lf 12913288357932669026382) (lf 3211559) (lf 132503030800529))) (node (node (lf 1187857) (lf 17181425840) (lf 2056427) (lf 11275624488)) (node (lf 1466531) (lf 15906480269) (lf 1007715) (lf 131955757547606)) (node (lf 1053944579064430754) (lf 119311441649815) (lf 69826438225983) (lf 1053944579064430754)) (node (lf 1499191) (lf 14967038159) (lf 3309875) (lf 1499191)))) (node (node (node (lf 2617319431) (lf 12416622761) (lf 1859683) (lf 3293515)) (node (lf 47832446984199) (lf 6912794631) (lf 139104127393965) (lf 17046683683)) (node (lf 30239321546759) (lf 1712209) (lf 1859763) (lf 17047576702)) (node (lf 7449468967) (lf 16846119067) (lf 17248952545) (lf 7449468967))) (node (node (lf 1122313) (lf 173731159187500) (lf 8707908163813707907236) (lf 3178861)) (node (lf 18925174811) (lf 745549) (lf 140203907735759) (lf 15033860192)) (node (lf 127005875298439) (lf 123709085573265) (lf 8523833435) (lf 127005875298439)) (node (lf 62125695639569) (lf 16980386013) (lf 3293467) (lf 62125695639569))) (node (node (lf 11611021453) (lf 2089151) (lf 9076870067985174806694) (lf 92368640737296)) (node (lf 122058542629014) (lf 6241755205) (lf 62129789599792) (lf 14362894422)) (node (lf 128105521225897) (lf 761939) (lf 563017030879117372) (lf 128105521225897)) (node (lf 3959873587) (lf 140202833862875) (lf 3162411) (lf 3959873587))) (node (node (lf 2951695233922430500872) (lf 1630403) (lf 62129722662957) (lf 12215148598)) (node (lf 1315075283132653602) (lf 6376005711) (lf 811059) (lf 126458870415456)) (node (lf 7315267629) (lf 9076798002144061571222) (lf 69826371108926) (lf 7315267629)) (node (lf 34638307581975) (lf 53332690051153) (lf 3309885) (lf 34638307581975))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x852393c29b06d1 0x7d2106c20d0a2a 0x4340f6c1ed0a1a 0x1ca60f18210842b) (w 0x15f2395c10703d9 0xd4c1b5472d8a72 0x156427c83628e5f 0x94c12e81768e63)) (q (w 0x15b4283856884a7 0x14b41fa837a8ad3 0x113c27f82048adb 0x1cd614d836e8e67) (w 0x10fe21f85090889 0x115a222c1b300e9 0x15ea39bc5150a3e 0x14642c04739894e))) (q (q (w 0x13ec101473b8a26 0xfac1f082d48e7b 0x1d06280836a8e7f 0xe0a3a1c5390ab9) (w 0x1b021bec37d0a26 0xe0e36386c90922 0x144e128825b02ed 0x159a3a2c4210895)) (q (w 0x18623a3c5430b22 0x150c2b347498cb6 0x1d3629387468e97 0x1d3e1f68597082d) (w 0x10d23a5c58f0e95 0x99c108475189fa 0x14d410847538a5e 0x1d5e29c85788eab)))) (q (q (q (w 0x15ea3acc4f90af1 0x150c2b2475b8a72 0x42438581768ebb 0x7c23afc0f30206) (w 0x7340bb47618a2a 0x1d960ea827a8ec7 0xe8c3b3c4790ad5 0x1dae24885688ed3)) (q (w 0xb0c2f386330c3d 0x4d4109476d82da 0x1dc60f381f08edf 0x159a3b9c10303d9) (w 0x97c13c47758a4e 0x5b42d985e88eef 0x1de628583808bd3 0x4d612b81350419))) (q (q (w 0x5da3bdc54702ed 0x125c2b4477d8312 0x4c4106477f8782 0x1e0e12b82108f03) (w 0x10d23c2c5210701 0x11e42b447878842 0x1e2e29f857c8f13 0x5b23c6c5450741)) (q (w 0x129c2bf45e78bce 0x1e461df87748f1f 0x7c23c9c5350425 0x148a3cac1e30a4e) (w 0x1d2432547978a9a 0x1e6e25a87998586 0x16023cec2850569 0x195c2d4479f8a86))))) (q (q (q (q (w 0x1e8e00185e30f43 0x10ec220818f0945 0xc3d0861a8f4b 0xf341b447a18586) (w 0x31c1dc83a08f4f 0x16c62d985b08f53 0xb0c2da86590c2d 0x13f421845b380b6)) (q (w 0x7a429147ab86c6 0x2c23d6c3590a9a 0xd4c1b440918122 0x1ebe29c85588163) (w 0x9d23d8c5450a45 0x14041b147b3849e 0x1b4c23d86d88f6b 0x1ee6199840c8f6f))) (q (q (w 0xdba3ddc54b02ed 0x25c05d47bd813a 0x1f0619c840a8f7f 0xa3e1c28b06c5) (w 0x9ca2d4c5ab0b52 0x9da2d5c1ab0346 0x37a3e2c1ab0346 0x12c05d47c7818a)) (q (w 0x1e5e1ac87968f93 0x1b023e5c051056d 0x17a432a47cd8516 0x1f4623c84f08f9f) (w 0x15623e9c28b0da5 0x78c0f747d585c2 0x1f660f186c48faf 0x1aca3edc13302ed)))) (q (q (q (w 0x9042bd47dd88f6 0x6dc26982710fbf 0x1f8e19982b88fc3 0x31406a47e580a2) (w 0x1e8e3d1816c8fcf 0x8022f1c5e302d9 0x13dc21847e989fe 0x186e30d82c28fd7)) (q (w 0xccc3f6c28b0569 0x1fc600a80568fdf 0x197a3f9c05f0325 0x10f23fac051009a) (w 0x13ec2be47f7893a 0x1fee1d583628ff3 0x168e2d285a30005 0x9c22d2c0c301bd))) (q (q (w 0x6dc13847fd84ae 0x200612c85828fff 0x10223ddc4770f75 0x12c3334803878a) (w 0x201e04c80ba900b 0x81a404c5430b05 0x11ec2ac480b8482 0x203e133858a901b)) (q (w 0x1ada408c05f0115 0x38a409c6a9079a 0x162a048c0e10122 0xe8c2ac481584c6) (w 0x8e411b8522902f 0xb0c3a4862c846f 0x20521edc3db0473 0x6b403a47498a96)))))) (q (q (q (q (q (w 0x1104177843c902b 0x206627f843285df 0x7ba40dc05102a1 0x62c2b2851b0312) (w 0x207e19b82b8903b 0x5da410c4a70af1 0xf8c1bd4823898a 0x29c1ad8380904b)) (q (w 0xf942c248278a6a 0x1612414c53504b2 0xa14221482b87da 0x20be210844c905b) (w 0x20c601c803b0425 0x1332419c0fb03d9 0x12cc3b64835862e 0x13f422748378962))) (q (q (w 0x20ee21284569073 0x113241ec4a7105d 0x1ecc0bb483f894e 0x1ece13d81d10392) (w 0x1cfa420c4f70895 0x144a39fc6bb0d8a 0x210e13a827b03a2 0x211619e83e30835)) (q (w 0x156a423c3bd0839 0xa5422f484988f6 0x213618f841c9097 0xaea427c47b086d) (w 0x214e0278851866e 0x9d413d81cf0a25 0x215e14d844e90ab 0x83a11dc0c50475)))) (q (q (q (w 0x115242cc52f04b2 0x165c414485b894a 0x20e641c83689053 0x6ac10580370281) (w 0x217624885648417 0x1df242fc59d0f21 0x7d40f2877d834a 0xae20fac27b03e2)) (q (w 0xf143964861852a 0x2196253875690c7 0x7ba433c45f08d9 0x117a434c5090a3e) (w 0xbac20e486b8a62 0x16c62d8800290db 0x1094230853108b5 0x21c602782ba90df))) (q (q (w 0x84a439c33709c1 0x21d60f187290356 0x38a43bc4a709b5 0x5c06b4879835a) (w 0x21f6210844e90f7 0x21fe23c85370ad5 0x220612c852f0e51 0x212441c7bb0b05)) (q (w 0x1152017c02f0066 0x13043dd4885884a 0x1612260c5890b0a 0x13ec29b82030482) (w 0x222628b8442910f 0x1eec0bb82630b09 0x146c23885649117 0x7d613a81f103ea))))) (q (q (q (q (w 0x161e2c3850f0b11 0x45a2c4c28b0e1d 0x1112446c017031a 0xcc40a4445863a) (w 0x82e07a820a902b 0x153a446c0f31119 0x11cc265454f88ee 0xabe13f82ae8997)) (q (w 0xa42156c27f0559 0x9f4149429184fa 0x50607a81408527 0x13320a1c0f50285) (w 0x11c425044cd88e6 0x128e23884a28943 0x45208bc0f3022d 0x864440411581e6))) (q (q (w 0x1df6079877c9103 0x4aa41ac4731069 0x3b4097412b81da 0x4b6076812c825f) (w 0x3fa0f0c0ef03c1 0x3ac08040ff81d6 0x1d2e293874a8203 0x1fda09ac0a90269)) (q (w 0x16bc00147f78a4a 0x169e2d380028b5f 0x5b2001c5ad0005 0x17840b645ad8bbe) (w 0x5b62f2816c8bbf 0x7822f0c5f503c1 0x17cc0f045e58bee 0x17ce30b82c283c3)))) (q (q (q (w 0xb0a2fac6190585 0x187c16145f78c3a 0xb0e31082c28c2f 0x108a30cc6390845) (w 0x18dc211461d8c7a 0x108e31d84228c3f 0x16b2310c6590c91 0x19640f045ad8cb2)) (q (w 0x17ce32c85f283c3 0x19022e7c65b0b9d 0x196c2d346378cb6 0x177e32d85de8b4f) (w 0x187a2fac65b0be9 0x195c2e8461f8cb6 0x176632b85d88ba3 0x1782308c6570c21))) (q (q (w 0x195c30c45e18cae 0x18e6328864e8c33 0x5b2001c6510005 0x19442fb416d8ca2) (w 0x16fe31985be8bef 0x184a2e4c6330b91 0x18cc31446138c66 0x16be31985ae8c53)) (q (w 0x182a30bc6330c2d 0x18342ea460b8c1a 0x170630685c08bab 0x18022eec60d0bb9) (w 0x18342e546018c1a 0x17c630685f08b97 0x4a306c6e70025 0xa0400942cb8596))))))) (q (q (q (q (q (q (w 0x9f613e80128503 0x4a319c6810025 0xa0c009427f84fe 0xb1e16380128507) (w 0x4a168c2d10025 0x1b8c009463b8d4e 0x190637580128c7b 0x4a324c6ed0025)) (q (w 0x1b7c009464f8dd2 0x195e36680128ca3 0x4a32cc6e50025 0x1aec009465b8dc2) (w 0x4e33280128d03 0xb52008c01105a9 0x2416a46658d06 0x3600682d48013))) (q (q (w 0x183216ac6950cc9 0x3a4319460d8d2a 0xa0e07c82828c67 0x187209ac21d0269) (w 0x3c4211461d81e2 0x187e078861e8847 0x18ea30cc0f10c31 0x1a3431e463b8cee)) (q (w 0x190634e86408c7b 0x193a324c6a10c91 0x1a1c328464f8d32 0x195e33f86568ca3) (w 0x196a32cc6910cb1 0x19ec340465b8d12 0x4e32e80128ccb 0x116a32ec5271039)))) (q (q (q (w 0x1a0e09b86818a66 0x1db2353c47b10e5 0x10cc21a817f05c2 0xdbc14e85a88d77) (w 0x1b1c25386c28d9b 0x1b8614587108dbf 0x54a371c13708ad 0x97c13a46e58096)) (q (w 0x1ba60df86e48dcf 0x35a375c1dd0405 0x1562376c1ed111a 0x1e8240ec43309ee) (w 0x2064101488f86aa 0x224619982ba9033 0x22562c4889380a2 0x10d244bc32f0819))) (q (q (w 0xd8c27e81ed01f6 0x159c0c5877a9133 0x150c2c2477b8ad2 0x227625284da9137) (w 0x227e3ae880908f2 0x7c20fac52703e9 0x532450c5670a36 0x1f5c10780fb0232)) (q (w 0x7940f848a383c6 0x73c0e38176914b 0x54c01f808e914f 0x22a60a280fb111a) (w 0x1132455c24104e1 0x22b621084a70242 0xb0a3c5c3c90f15 0xe4a457c325065e))))) (q (q (q (q (w 0x90c3d148b18a7e 0x46c0f981dd0406 0x54407d80fd023e 0x22ce05c80b302a6) (w 0x1354457853f0af1 0x146c2b548b58806 0x17c03081f30942 0x22de29380d7111a)) (q (w 0x185c45cc47d09b1 0x101c1e783c90aee 0x90c2f485e7116a 0x15f41e786ba916b) (w 0x13ec27f81df028e 0x22d43c58203040e 0x51405988b70746 0x22ee0de81b9099e))) (q (q (w 0x15fa45ec5190701 0x20ba45fc40309aa 0x16e405048c18242 0x1da427048c38006) (w 0x79411d4769881a 0x229c463c547118b 0x7fc0a848c984ee 0x14b444f48cb8176)) (q (w 0xe8c29b8566913f 0x1e8a466c4070afa 0x15dc20548cf83be 0x2fc1c948d189be) (w 0x22bc1aa853f11a7 0x23560b685e90b7a 0x15cc46bc4230a05 0x7e426d888f0b5e)))) (q (q (q (w 0x5440c28121023e 0xcbc46a80b902a6 0x9142028403064a 0xe8c45b45738486) (w 0x137c2bb8407116f 0x22cc335857311b3 0x39429384cf028a 0x3b4075814c91b7)) (q (w 0x1e8a46dc8db11bb 0x54407e87a3823e 0xd643d448df82a6 0x2523d4c54507e2) (w 0x30c0f3835b014a 0x198c19988d891c3 0x133c0a2821911b6 0x19fc45348d981ca))) (q (q (w 0x228a471c6630dae 0x236c472c8e30a6a 0x39446c88a504e2 0x22c246cc2410a4e) (w 0x186c05f83a50792 0x11444785a90b76 0x2374121824511be 0x2fe468832f064a)) (q (w 0x16ee02e88e10c79 0x19ac047808d00da 0x234419c831f017e 0x229a458c8cb007e) (w 0x19ac473c26f114a 0x2fc458868d0e16 0x236446883390a4e 0x54401288c29163)))))) (q (q (q (q (q (w 0x195a474c8dd0176 0x23c046805d00da 0xc7c47088e9007e 0x904138821911a2) (w 0x9bc45288e491d7 0x23ac10c8662914b 0x234419c824104e2 0x149c4688339114a)) (q (w 0x229646c88b10482 0x22bc11782310725 0x46c44785b111be 0xcbc05c8151023e) (w 0x8be2028403064a 0x1440a9842f0575 0x1a7c388822f09c2 0x1bc32448b18b22))) (q (q (w 0x1a840f281e702ee 0x17402f81f30e3e 0x149c454808f011a 0x22dc206406f863e) (w 0x239c267814500de 0x232c01f804b0ce6 0x1c7c35085271162 0x864451406f8b22)) (q (w 0x1bc36e88a38a6a 0x16442938241114a 0x2296059820280df 0x100c2be88b189f6) (w 0x2cc37581f2916f 0x185c322848e8dd7 0x54c07d86ea91b3 0x239605c88df8a4e)))) (q (q (q (w 0x10bc08f888f06c5 0x16c2475c15302a2 0x16c2476c0bb0132 0x23b647688ef808a) (w 0x102c1d583cf0585 0x23b4478c8af081a 0x23d646e878b11e7 0x23bc0a8811f0b61)) (q (w 0x23d647288f491ef 0x30420087b50465 0x17a411f85410afa 0x10bc16185c10c02) (w 0x17060c2878b08fa 0x1b4c3dac2571145 0x2e42e081529147 0x137c25684af1146))) (q (q (w 0x149c2a8833309c2 0x86405687828b83 0x17023c1c53503c6 0x23bc47445c191ba) (w 0x23d42e0878b11e2 0x228e46e806f0b83 0x23a618f88a90dd5 0x81c0ef811b0bc5)) (q (w 0x11405b85a90406 0x23a4270847f11be 0x149c072867311ce 0x1644388871f0d42) (w 0xe9418482c291bf 0x103420584df0756 0x237e47b88df0666 0x228c46f87b50db9))))) (q (q (q (q (w 0x23742c8852700de 0x2fe45980be80df 0x1ed60f1821903e1 0x1bc405f88a38d9e) (w 0x2fc47a88a2817f 0x149c46e806f0df6 0xe941b1406f8b22 0x236c02888ca9147)) (q (w 0x86446388e29167 0x236e072827504ee 0x237e1d283c90811 0x22cc46d833311a1) (w 0x237403785c10482 0x1b3c10c81f48b83 0x170434380bf11ea 0x2fe46e806f0a4e))) (q (q (w 0x1c4429683f91135 0x1c7c46486728b83 0x11e43ae88b38d42 0x3942e0822f09c2) (w 0x226a468c2410a4e 0xf1445988e78a5a 0x23a645783a50812 0x103427083a30f11)) (q (w 0x23be47688e88f13 0x234612088d111b5 0x182c124816b0499 0x1e2419c88e911de) (w 0x22ca124c24111a2 0x1e22126c527113e 0x1b7244fc8e50666 0x236c459c25704be)))) (q (q (q (w 0x1e2419c824c91a3 0x92444f88b311a2 0x8bc40185868493 0x159c1d1889f0482) (w 0x136c25284e10a86 0x8be293875d08f2 0x1b3c126c2190fad 0xbcc250818f045e)) (q (w 0x1bec2a1875d0ace 0x237405f82490de2 0x1be0378527099e 0x162a05fc5010405) (w 0x3ec0f9422f87f2 0x1e261d284088493 0x23c2401c5470acd 0x1b4071489f91be))) (q (q (w 0x225e1d5889691a3 0xfe4472c25f11cd 0x97c2c348e98b22 0x23c6028815291df) (w 0xbcc2b348f581f6 0x54c21784e091f3 0x23ee02883330576 0x22d620288b5117d)) (q (w 0x21fe26c887f0af1 0x80247ec05d011d 0xeac3b648ff89f6 0x15f420384ad0a82) (w 0x53a480c78b0afe 0x3bc0758205016e 0xa2c15d490381da 0x6e445a890580a2)))))))) (q (q (q (q (q (q (q (w 0x235245ac903037a 0x101445f84030486 0x123c25684d8917f 0x191c1d583a50586) (w 0x241e08f820491ab 0xd8c05985010b52 0x15dc30b84d905c2 0x235420383c9079e)) (q (w 0x90c2f485e70bc6 0x47c46748d59206 0xdfa467c2070406 0x2cc46749098712) (w 0x22d445f88d51217 0x240c0de81b90aa2 0x22fe2c88276916b 0x241246ac5911135))) (q (q (w 0x97c13b490d8666 0x1702488c591121f 0x2434388859104be 0x2ac46845c1916a) (w 0x244e3c186d2916b 0x1ff22e0c5c1121a 0x244437d49158432 0x199c48a86cf1176)) (q (w 0x6dc2e086850de2 0x224a2e0c06f037e 0x224e0db89150fa6 0x245445988bf0db9) (w 0x22fe1c4837c9177 0x10d42ba835d0a05 0x3ac078868b0402 0x102c47980ed01de)))) (q (q (q (w 0x1a2a1aec8df081a 0x244607580f10866 0x237c1ae84d711e6 0x1d1c482871086bb) (w 0xccc293840d0746 0x1704037889306ba 0x170604c85a880df 0x1eba449c0510175)) (q (w 0x23ce36d87b7075a 0x242e0de81b91215 0x242a48bc47b0861 0x86412088f31206) (w 0x16840db827b04ee 0x242e1fe84cf0ade 0x133c479821904f5 0x1684485835d036e))) (q (q (w 0xd761fe84cf0ade 0x8f213cc25704f1 0x242e2d688f38bf2 0x24662b085590456) (w 0x19f423d891b875a 0x9c410c86db0da6 0xeb440e491d9166 0x1a2c34d891f88f6)) (q (w 0x6f448e492181d6 0xd7403781b70372 0x2cc102491d80de 0x11ec0a3855909f6) (w 0x812491c3ad123e 0x1e8e27d853d0f46 0x1e8c2ae82251215 0xbcc0c947a3919e))))) (q (q (q (q (w 0x2406b810d124b 0x31431e85bb02ee 0x1b40398071018e 0x1c2c34680e301be) (w 0x25c3d1492791c2 0x1c441fc825f124e 0x22541d689230cd6 0x6f40dc81bf036e)) (q (w 0x14ec45749239242 0xeb420684d70ab2 0x248449188ed112a 0xd76037835d123a) (w 0x14ec11585f311e5 0x15842ac8325065e 0x247c23d80fd09c2 0x25c484422b875a))) (q (q (w 0x77c281820306a2 0x185c29885e70846 0xf141e485770e12 0x101c25384af095a) (w 0x247648983fd09be 0x120c48e8573116d 0x237429c85590902 0x15ce1158913075a)) (q (w 0x7cc06c80150109 0x2ac31e85bb01a2 0x229c283851b124e 0x1c2c34687490b16) (w 0x97c1fc852d11c2 0x92c0b6860681b3 0xccc26f416d844a 0x1c4406c84a50b77)))) (q (q (q (w 0x2254115866b0ae6 0x1e0c36d40d981ca 0x46c0ef85e68457 0x10bc214814d0a06) (w 0xe4402283630b5e 0xc9445788eb06aa 0x225c46e8409081a 0xc24205457388fe)) (q (w 0x225645782c309be 0x141c28d88a903e5 0x12943a4858b114e 0xce426d825f0ce2) (w 0x10342b983c5063e 0x14b444a83a50812 0x8ac476889f0e4a 0x1a74387871d112e))) (q (q (w 0xeb43dc422b91ba 0x1bc06c822b0ae7 0xa543f240d986ba 0xd7612082768457) (w 0xf6c2f382250af5 0x77c28147498c2e 0x4042d785d2912b 0x23ae296858a913f)) (q (w 0x1a140dc81bd1235 0x1be447d86f108f6 0x1be03780d90de2 0x233c2f682430bbd) (w 0x15ea06cc17f0386 0x19f2467c1990336 0x15fa47dc9030f06 0x1d7248dc1990336)))))) (q (q (q (q (q (w 0x1294279491d8b22 0x126412988e69243 0x24762cd88e7923a 0x11405d8025029d) (w 0x249e2ca890e9247 0x70c24686370bd9 0x24a60bf82dd0c6f 0x24a4495c28b0f55)) (q (w 0x24b620180e51236 0x6640cb80b3040d 0x23a4370492f9252 0x24b445d892f0f56) (w 0x22ee07281b7120a 0x24b629a80ad0701 0x140444789070db5 0xc841b187830166))) (q (q (w 0x1a6c2c489050656 0x18fc24648bb9176 0x5fc16e89078be6 0x24c61aa87c2925f) (w 0x103420482ff125e 0x22ee03788bb1256 0x1264497c51304ed 0x24d60bf89069267)) (q (w 0x6640cb88ff119d 0x70c2d685ea91ff 0x24e62f98622926f 0x123249dc2430401) (w 0x77c49d493d82fe 0x24fe133889a9277 0x250605d81490409 0x1b5c33f891d0db1)))) (q (q (q (w 0x17842f1491d8dba 0x96413945e1845a 0xb0a4a1c5950432 0x12140e189458be2) (w 0xf3c2ac88cf02fa 0x251e29c87430792 0x86436e89270db1 0x81a4a4c8b304e2)) (q (w 0x1e8c4a5c199032e 0x253620189048f47 0x5b449b82271149 0x16a42fd494f82fe) (w 0x26427d855d047a 0x6640cb82070402 0x113c25a495182d6 0x9401387490856))) (q (q (w 0x2ec05080011246 0x5f446789470096 0x194c2fb85b90e86 0x156424283c90c2e) (w 0x620682ff0a72 0x3ac0a7804b128d 0xb0c00088ed01da 0x12141e4840d05fe)) (q (w 0x140a000c5390ab2 0x53a050c4b50842 0x22dcc0ed01d6 0x5f42b0400180de) (w 0xf6a4a9c4870e93 0x255620682ff1262 0x255e242828d0f55 0x1442dc495592aa))))) (q (q (q (q (w 0xb643f5855892b3 0x44aa495b890a 0x24da000c8bb129a 0x1cb448d822511f6) (w 0x254c4a8494d8e86 0x14f44a7855c92a3 0x254c4a88919126e 0x25344a4890301ca)) (q (w 0x254c000840901ca 0x60db806f1176 0x2502227c027089d 0x17b40ef85a70132) (w 0x10ca45dc1c3126e 0x8640f649418842 0x239e29388e69293 0xae24a6c3090895))) (q (q (w 0x1440a7494f854a 0x254e29387b492a3 0x1c92227c025089d 0x1c7c497495587f2) (w 0x24a4488495d8d42 0x1084218416982d2 0x2586097895092bf 0x258e10c85270fad)) (q (w 0x25964b188810e49 0x2400680110cad 0x24741ca82f307ea 0x1b5c29387470eba) (w 0x1b6248ec6db0dba 0x25224b3c6db0b36 0xb8c483496981f6 0x1aee35d843302ce)))) (q (q (q (w 0x25ae16f82e3086d 0x12d40b382470af5 0x17c432988cf0386 0xb0c30b84f70c0e) (w 0x24d44a084330bee 0xf3c1c6896912d6 0x1f417285b28be3 0x2ec2dc88c30046)) (q (w 0xf3c2f8804b0376 0x8e20083ff071a 0xc34182802b0b45 0xd7c2818421096a) (w 0x864394402b8c42 0x8b40158097061b 0x15042be85790482 0x51c0e189370bd6))) (q (q (w 0x14d4075817b0296 0x5fc31b402b9236 0x17c605682168b67 0x2542303c1e30a6a) (w 0x15f412086070232 0x25ac2d9843309ee 0x246c03780e50056 0x178418080a08057)) (q (w 0x18841af857d0af2 0x70c49b85eb0a82 0x2582050c91b02f6 0xc0425a86550bba) (w 0x250421984f70af2 0x24a40b480a11246 0x1aea050c40b1236 0x9043c5857d09ee))))))) (q (q (q (q (q (q (w 0x3ec0a78119042e 0x2ec2dc80971292 0x102c050804b064e 0x78c011891b0056) (w 0x1bc00089670a6a 0x178604c85a68b73 0x52c0e180bb0bda 0x1e822f5c0eb02f6)) (q (w 0x248c4b589351222 0x1f4172805a8c0f 0x168c2db85b500d6 0x17ac05d80990b4e) (w 0x181c075817b0296 0x10041ff838d079e 0xd8406c843085cb 0x17840a3820509fe))) (q (q (w 0x3660bd81c30bda 0x12d43298613129d 0x178418282b88bc3 0x5261028149023e) (w 0x52405b81ff029d 0x13fc27b857d0af2 0x25ac2d989410866 0x394202890301b2)) (q (w 0xc0425a40d991fe 0x13dc2d485790c9a 0x17ac4a084331246 0x52647f892902d2) (w 0xb9406c840b066a 0x403785b911fe 0x233412088da82d3 0x36401586db0a4e)))) (q (q (q (w 0x1004202816900de 0x1264289402b8002 0x1b64499856881b3 0x8c36d86d70cfe) (w 0xb92011c3a3036e 0x282011c02311fe 0x159a050c40b0292 0x149c0f981498a36)) (q (w 0x102c19a80a085cb 0x5a4000806f0046 0x15042be40238056 0x16442cd87228057) (w 0x5a627f84308143 0x28439085950e49 0x16ce20289048143 0x259448e45b98002))) (q (q (w 0xb8c21845e18142 0xe941d582c28bd7 0x2ec04c85b10c0f 0x17863df85e08c27) (w 0x2554310c4b90b0d 0x18de39087250e2e 0x18dc2c384a51181 0xb94392895504be)) (q (w 0xe8c07d814b0bc2 0xd8421b40a18142 0x248c2d48643127a 0x8c2dc80a112d6) (w 0x1a7a050c06f0002 0xe8c050869b0e9a 0xae2011c0230002 0xc042bc40a180a2))))) (q (q (q (q (w 0x140a2dcc3cf0816 0x156a2f0c5530856 0x6c13e46378fd6 0x1efe19a82ba8d77) (w 0x600083ad0045 0x230a011c2491245 0x149c01188930d16 0x8e36981e30e1e)) (q (w 0x16e2124c045100d 0x1d1c3ba87110a6e 0x8c47682c30b36 0xe8c34583ab074a) (w 0x2322011c70f0a4e 0x3662cd856901b2 0x1c3c01180e50cd6 0x1c2c34683a3075a))) (q (q (w 0x8e03780010e1a 0x16bc2e881011245 0x18f23f5c5e70bc6 0x201e0048011001a) (w 0xcc429e848b0ab1 0x1d223f5c1c30fd6 0x249c388474982fe 0x1faa449c1b711fe)) (q (w 0x5e428947eb8e92 0xb0c19888bb04ee 0x166c472871111be 0x1a3444987eb0e1e) (w 0x103417f83c50e16 0x169c2f688ed0c8e 0x102448982490d16 0x1e8a3f5c1b70e1a)))) (q (q (q (w 0x25123d1c7490166 0xaec18481c3050e 0x15ec3c5857d02f2 0x90428988b71162) (w 0x1c3c2cd827700a2 0x249c38888930f46 0x8c3f580e51226 0x1a34385868b0e1a)) (q (w 0x603781b70002 0x542011c19d1035 0x3ec0a947a38232 0x259c17286da8fd7) (w 0xe8c02887eb1292 0x1fae1d6800100de 0x10c427b82330bc5 0x7f4060823f091a))) (q (q (w 0x5441b080fd0236 0x14446580bb02a6 0x16a42de85fd0c86 0x1fac12488dd0006) (w 0x1bc1d683ab074a 0x1aea001c5b30002 0xb743d540c181e6 0x9444745b385b2)) (q (w 0xc8405d815106c6 0x54c07582bb0b66 0xc00080510516 0x1b640ec86628b7b) (w 0x12d411287ce8bfb 0xc8401487a08c87 0x241415b83550b66 0xa2c028815106c6)))))) (q (q (q (q (q (w 0x1f3e1e7857c8d77 0x1fae33981d90e45 0x1aea449c5410af5 0x400185bd11f6) (w 0xb6416e87308007 0x13040e882768b7b 0xf1435dc59504be 0x22c634683ad0812)) (q (w 0x22ee296874d0e1e 0x1c3a458c52d1161 0x10241e288b111ce 0x1a342ca88bb0746) (w 0x191424548b18e16 0x232e0c388bb8c2e 0x10343a185590b7a 0x16e429c88df075a))) (q (q (w 0x1c3445887110a72 0x5dc0e4892e919b 0x15a42b384990a8e 0x1c342cd870b0d1a) (w 0x12640c948db8a4e 0x9dc454851300be 0xb0c198866b03b2 0xc7c17f83c911da)) (q (w 0x236c1d1840d0812 0x149c2cd87b50da6 0x22c438888cd0e1e 0x1c34345870b0d1a) (w 0xa94308861a8663 0xaec15c82871153 0x22c620183cf0792 0x15f420383010c85)))) (q (q (q (w 0x46c08f88b10af2 0x60402881510242 0x54c29c83ad0e86 0x364387464380a2) (w 0x1a2c385868d0c86 0x76449387111226 0x1c3419880e50cd6 0x22dc12088c881b3)) (q (w 0x22c438784070b36 0x47c06c83a30c86 0x1c4402881510242 0x19ac48981d9124e) (w 0x1a2c386833101ca 0x4001868d0e16 0x82c1c2400180de 0x3661d684088007))) (q (q (w 0xd8a198c53b0ab9 0x9c461888f0c26 0xa2c190832b056e 0x184e02880bb120a) (w 0x9644a181d10981 0x184a321c5950a5e 0x1942309c6f10d0a 0x1bd40088009001a)) (q (w 0x184e00086129163 0xf244a388f70585 0x14e42ac8485079e 0x90c122890a916f) (w 0x156424388b70e5a 0x1a1429c83ad0e86 0x245436789270df6 0x1bdc072866703b2))))) (q (q (q (q (w 0xd0449048b78de2 0xee429b88b10af6 0x12642b485650782 0x166c46482410a26) (w 0x1bec45b86f90a4e 0x39433381d9124e 0x1bdc37a86870c26 0x53a000c06f0002)) (q (w 0xd541b1406f8232 0x72412988828c27 0x1ba441c59503a2 0x76413b406f81f6) (w 0x233614a837c916f 0x159246dc05d0115 0x12642b248e58a8e 0x9a426048e782ee))) (q (q (w 0xf3c1e486168983 0xf3c1e4861a91db 0x228e1aa88a291ef 0x5da47dc0ad0ea5) (w 0x102a0e4c1d10392 0x160438f4903866a 0x3cc0f7490b88ee 0x11cc485491381ee)) (q (w 0x247630782a49217 0x1b6a490c2950709 0x11ec3d54923875a 0x31c0684929875a) (w 0x3dc3d882d4925f 0x502499c28304fe 0x24d622d8455035e 0xa0249ec1b10995)))) (q (q (q (w 0x1c4045494386b6 0x1b404241cb8396 0x251e18984cc928b 0x1efa30ac6150549) (w 0xc0c20547bf809a 0x175407f494f856a 0x253e190894e92c3 0x259614484850861)) (q (w 0x8124b3c5d101fd 0x178c2d785c10252 0xbf422549698bce 0xa5415a496d8602) (w 0x25c60c280fe92df 0x13dc2c584a50899 0x240a4b9c55d0a6e 0x11ec26d490381ca))) (q (q (w 0x7d62ce81f492eb 0x22624bbc4910ac5 0x11ec31b48998516 0x12e444149798516) (w 0xa2c15b48838a56 0x10fa4bec29b12f7 0x11e4218497f88f2 0x260e04b836a9303)) (q (w 0x102a404c5911011 0xeb435a49858666 0x12a414c844a930f 0x76e0d481da9313) (w 0x20e24c5c8690881 0x90404b820d0232 0x20e614d872d0e6a 0x263624a810f0879))))))))) (q (q (q (q (q (q (q (q (w 0x10f24c7c333080d 0xccc2704991884a 0x26560db84da9327 0x12b42bc4997894a) (w 0x266e0c289069333 0xb0c366809b0b61 0x174430d46cd8c36 0x267e1458434933b)) (q (w 0x21424d0c8a704e1 0x13440f49a3809a 0x3b40778200903f 0x269e04e836c934b) (w 0x1df23b2c21f0ec9 0x1df613d8275046a 0x38a4d4c5390a05 0x115a4d5c5870366))) (q (q (w 0xd2420c49ad8a62 0x14ac25c8580935f 0xfa61f485869363 0x7b24d9c5310701) (w 0x87c0f6477d8efa 0xfb42c349b58212 0x1274292875c936f 0x26ee24d856a9373)) (q (w 0x26f61bd803906fd 0x26fe05582a906f9 0x115409e831b0999 0x2ac1c2413d88b6) (w 0x270e02680ba9383 0x24f62c0893d0b09 0xe123e0c0e50f81 0x144c13849c58552)))) (q (q (q (w 0x25de2928976938f 0x272628785191379 0x1d6a436c86d0ad1 0x138c13b49cb894e) (w 0x273e0ea84f4939b 0x128a472c49111c9 0x109422044a38322 0x1e361ee878c93a3)) (q (w 0x21724e9c59d0acd 0xc4c2c3485d8a4a 0x4040a949d58622 0x276619b84de93af) (w 0x23a4edc3591379 0x150c42e49dd80c2 0x27860a0845693bf 0x8124f1c3ad06c5))) (q (q (w 0xfc41bf49e5812e 0x99c10b49e786b2 0x27ae18f841893d3 0x84a4f6c5990ed5) (w 0xf942c049ef826e 0x6360c6811493e3 0x8124f4c52f13d1 0x98c46249f38e82)) (q (w 0xdfc1558942918b 0x7ba4a1c53106fa 0x1d8a4fac10903ca 0x14cc1074763838a) (w 0x27e61a9836c93ef 0xb0a4fdc52b08a9 0x1db24fec2e3071a 0x4524ffc243048a))))) (q (q (q (q (w 0x109434141158036 0xae405b840a8d07 0x280e2cb86e69403 0x1e32502c59b0ad1) (w 0x80a3c6c3b506b2 0x1a0a3a0c09d0e82 0x145c2b2468388c6 0xc742654a078a12)) (q (w 0x165c13a4a098366 0xdb2506c2591417 0x27e04f82050052 0x215e07880ed10ad) (w 0x2446345847b1221 0x119c34b883f0d1d 0x3b44ac867508c6 0x267c34540ed81e2))) (q (q (w 0x3b607880eb01da 0x19d23b7c0af0edd 0x283e10d883f92b2 0x3ae07880eb133d) (w 0x1a3c42b88fb0d09 0x78c075868b08c6 0x20fc50780ed0d3e 0x1a6c1a989a881d7)) (q (w 0x7c407880ef0a4e 0x18ca076c21b03c6 0x1d4c05180a90e56 0x86c0f180ed0d3e) (w 0x18cc083816081db 0x21d410780a7034a 0x86c3b780eb0262 0x1a12075c1e30a6a)))) (q (q (q (w 0x1caa077c0ed015a 0x1dcc0bb40f18436 0x18cc1ad8095046a 0x3ac077872901e2) (w 0x3b434285350ede 0x86c0f1869301d2 0x3ae09d883a812b 0xdaa076c0ad0709)) (q (w 0x25441f40ef8eb2 0xeec2508564812b 0x4c608787f681e3 0x13320b0c1b704ed) (w 0x69607181b3063a 0xad211ac21f107d 0x231c3b1463385c2 0x1a1634980e904e2))) (q (q (w 0x1a1433a87ff11b9 0x19f411a89a50482 0x14641c24235812a 0xf342bc46858b16) (w 0x14ac2c2468b8a72 0x1a7e0ea82708d1f 0x8d611a89110d35 0x27d234dc8ab1349)) (q (w 0x19f2394c21f0a52 0x1d8c10f80950d36 0x20fc34980e90e52 0x19d410f869e81d3) (w 0x1a5c4d289590482 0x3a404a867d046a 0x3a61aa8502812b 0x10fa11ac1e9041d)))))) (q (q (q (q (q (w 0x25433c46758216 0xbdc0c884a0812b 0x1076188841c8323 0x1382075c53301d5) (w 0xa4233cc2e305b6 0x9040b0467d8036 0x1a5e1dd886c8d27 0x153e063854f0a45)) (q (w 0x1ee234dc21d04e1 0xbdc251469f81ca 0x1d662c889b88947 0x249a3b7c59b0efd) (w 0x1494472477f83b2 0x20fe29389d29077 0x255a42bc58d13bd 0x8643d9486d8762))) (q (q (w 0x21d629388a08f67 0x1172450c52711cd 0x16ca22cc4590a22 0xb6c4ad445d85b6) (w 0x16ce1d885bc8a23 0x6462b4819101ad 0x1dd22dec58f0f3d 0x19f2463c5450772)) (q (w 0xe1c20b48dd85da 0x239e297893e91cb 0x23ee11282270401 0x66c0cc87e90899) (w 0x244612b830c8fd3 0x1a3e2a185910d1d 0x15a2403c70b100d 0xa843d044998932)))) (q (q (q (w 0xf5a49fc09506d2 0x10c24abc5f50c5a 0xa2627e828908fa 0x25661d887d506c5) (w 0x227a4adc17b0201 0x1440a8814f02f6 0x2744f9489f812a 0x1a9e353871a933f)) (q (w 0x14ac22f84731045 0xdbc14b86cc9047 0x1232366c095013a 0x13f421a8431030a) (w 0x240088012891b 0x105a4d2c66d001a 0xeb4203441d883a 0x14b41f283849353))) (q (q (w 0xd0c1de84189373 0x95c10e820c93bf 0x65c0cf84de93eb 0x266627c8998941f) (w 0x2162508c25f1055 0x2362509c21d026e 0x236626c84df02fe 0x285601b803b06f9)) (q (w 0x2250bc73d0af5 0x239a50cc345067e 0xb6c2044a1b8b1e 0x25441b4a1d8816) (w 0x240604a8900906f 0x169a2d1c0950b45 0x25444745a7812a 0x16c604a85b0911f))))) (q (q (q (q (w 0x16ba2d4c0950b51 0x2542f345af812a 0x17a604a85e88bcf 0x16b22f1c0950bc5) (w 0x2542ef45ad812a 0x246604a89188bbf 0x1db2461c0951185 0x25449b476d812a)) (q (w 0x1e8604a87a0926f 0x17020b6c09502d9 0x2544b445c1812a 0x25604a89fe92d3) (w 0x27fe2d785db0259 0x109409b846308ad 0x178c2ec812a943f 0x24006865a8bb3))) (q (q (w 0x1132510c7010022 0x288e090820509fe 0x1f6a4cac4791329 0x62c13b47db81ea) (w 0x15e417f84d88317 0x86c3eb4a25895a 0xf2c1e3861a8faf 0x28a614387a0944f)) (q (w 0x212a4f7c53313dd 0x274101484b8232 0x28b61df85689457 0x117a517c13708bd) (w 0x19f421e4a318282 0x11c4164867d8876 0x96438f4a3388ea 0x28de2998a1e946b)))) (q (q (q (w 0x28e633681d90e35 0xdfa51dc3350666 0x1b5a431c71f10c6 0xa144b74a3d84ae) (w 0x1b8e29986e292df 0xf141ba80b10de9 0x1062058c2951216 0x1d6c1e284d1102e)) (q (w 0xc7c05885390e5a 0x11cc22f82950572 0x115a058c24108ea 0x28ac36b481788c2) (w 0x80c0ee81f09217 0x115251fc6f5013a 0x11cc520c4570076 0x20c422f4a4388ea))) (q (q (w 0x20c623a8473027e 0x1bd4522c353134d 0x7ba523c2950556 0x27407d88b10ef2) (w 0x82c3588207029a 0x291c22f811902ae 0xb3c1648473036e 0x290c120847505a6)) (q (w 0x532105c8310dae 0x4640ab86b11066 0xe1a3bcc6c5036e 0x82c3bc845f0556) (w 0x1b1423a84731486 0x1c044f582b48417 0xa2c44c83a3075a 0x14a429388070e3a))))))) (q (q (q (q (q (q (w 0xab41ba83710a46 0xb4c16782c908ee 0xad21b8c29508ea 0xe8c1d68701109a) (w 0xa2c293871d1132 0xb241698529100e 0x5021bac295059e 0xdd422f877982ae)) (q (w 0x7dc23a817308e6 0x20c41ba84549063 0x9b4135847508e6 0x1a9c4d243758d8a) (w 0xb240db81d303aa 0x117a353c2d3059e 0xdc623a847306e2 0xdd41b886a70281))) (q (q (w 0x149c38e817303ee 0x82c0f88529100e 0xb4c362826b04da 0x82e51e82cf0592) (w 0x14cc2988a3f0dad 0x9ac120820b0a0a 0xaac4e0420b8d8a 0x12d402880b084d7)) (q (w 0xe24184819f025a 0x176c38f872d0eb6 0x17042d7825f0c9a 0x8041018119004a) (w 0x77428a84470482 0x11dc28685650e3a 0x78c36b847104da 0x218a058c6c50416)))) (q (q (q (w 0x904101809704be 0x14840ee85150162 0x159438e81e30dae 0x11c413684770a1a) (w 0x1bd2058c6c50416 0x78c36b80b11456 0x904362820b03ba 0x82e28287608163)) (q (w 0x11c423b85270ac9 0xdd6090815086e3 0x544253804b1471 0x1b5c38f81210eb6) (w 0x9040db825704be 0x75435880b10e26 0x1b122edc9cb0e36 0x1d86136864d86e2))) (q (q (w 0x90412f85db0e3d 0x1d8438e80b10e26 0xaec07d882c8163 0x176e23a847102a6) (w 0x48436b87b50d89 0x2694358804f02a2 0x6dc16482d3059e 0x83c36b476183b2)) (q (w 0x1b12418c1190242 0x1d863b0884d8a52 0x28ca431c0510d61 0x1c2c223846d109a) (w 0x1bd41a987269383 0x160c2c3852d078a 0x1c2c3b089c08e4f 0x2706241876c8ec3))))) (q (q (q (q (w 0x1b5c4f5c121133d 0x14b429783c50dea 0x2c435885830b0e 0x83a515c47708e6) (w 0x264a519c0a90286 0x1c6c2c8871d08f6 0xb3c2cb8a210b2a 0x1d8451582d30592)) (q (w 0x78c4184a2b836e 0xdd436b48318a6a 0x218c0a886c51062 0x22c435880b1036e) (w 0x20c616482cf05a6 0x1b5c51ec2190d89 0x1ac40db886306ea 0x12c0a848319062))) (q (q (w 0xc3251fc12110c7 0x82c519c1e31466 0x290e22380b102e6 0x2744608577040d) (w 0x290c36b812113d6 0x20c4515871f0d62 0x28e2418c6c50ec2 0x1b5c51f8121107a)) (q (w 0x1c7c41886c50432 0x6dc35887611456 0x20c62cb89b68ec3 0x20f638e859106e1) (w 0x1c9a460c09d0e69 0x8ba393c47708e6 0x11cc23b89b78a5a 0x1b5c04e89c293d7)))) (q (q (q (w 0x162c296852f0dea 0xce4072840b078a 0x269439385971442 0xb2416982cf03a6) (w 0x2c43b081d50e36 0x2762393c47708e6 0xb3c0e989a5036e 0x1c6c25382c905a6)) (q (w 0x1c9c38f876103aa 0x4643ec89f68e4f 0x14ac2c1476182a2 0x74c03a80908fb3) (w 0x2c416781730282 0xcc01b80e28123 0x2461e2809113ef 0x14c437a83cd133d))) (q (q (w 0x11cc22c84550232 0x74c336499f88ea 0x28415c86b1009a 0x28e640d86b09457) (w 0xa1421f828b100d 0x1440a982b701f6 0xcdc33681d30d62 0x28ac18f84ed0e36)) (q (w 0xb4c16782c9036e 0x13b614a847308e2 0x1bd404e809113e5 0x46429985310dae) (w 0x11d4276845908aa 0x11cc05887270e26 0x5041e289f68123 0x5cc08c815713e6)))))) (q (q (q (q (q (w 0x13b636b809d0162 0xe1a4fbc09d0e5d 0x55c51c4a4386ca 0x14c422f8a398232) (w 0x11d40db8a431162 0x24423987270e26 0x290e16482cf05a6 0x1f2a51cc1b71471)) (q (w 0x118435888070516 0xb3c1648a4783aa 0x2926393871305a6 0x110c294822104e9) (w 0x54c15b80fb050a 0x74c358846f00a2 0x292e38d83370cda 0x290c14a8a2b1492))) (q (q (w 0x2c423a8471036e 0x6dc5254a438122 0x2c4515847508e2 0x1c9c3898a470122) (w 0xb2416782d30122 0xf143974a47852a 0x176a524c41b013a 0x1ac423785db80a2)) (q (w 0xc7c275834f03a6 0x13b422f85051492 0x11d416782c9036e 0x1b5c23987270e26) (w 0x117c50a877889d7 0x13ac458853107ce 0x1c4c23a8173148e 0xb4c04884730e4e)))) (q (q (q (w 0x13ae52182c9059e 0x117c14a8a3b1455 0x1c4c23a84730a62 0x158c38e44ed8e4e) (w 0x101c36683a3075e 0xdac1ab84711476 0x1f6438f83cd013a 0x11cc05887270e26)) (q (w 0xa5422f850508ee 0x1bd404e83cd06de 0x13ac5108a3909da 0x1f6438f84750dae) (w 0x11cc05887270e26 0xb2416782d308ee 0x28f43b044eb8122 0x2c40db86b100a2))) (q (q (w 0x2c627587270e26 0x1c6c276c3371455 0x2c40e981d5134a 0x24451c845f052a) (w 0x11cc16482cf05a6 0x1c4c275853308ea 0x13b44d240918e4e 0xb4c16782c903a6)) (q (w 0x9bc0f686c48163 0x244028815301f6 0x240a275c6b1036e 0x167437a8a21079a) (w 0x208c38e85310e3e 0x201c14a86a708be 0x118c0ab80b1134a 0x13a438d84eb03a6))))) (q (q (q (q (w 0x5d434a847302e2 0xb3c169809108ea 0x2c639387130592 0x1454274c1ef0d89) (w 0x116422a81550a0a 0x1c6c19b8a2b052a 0x11cc0e981d5134a 0x244058826f08ea)) (q (w 0xb3c16987270e26 0x141427441558592 0x46407d84570e6e 0x1ac4028815102a6) (w 0x11d423981b702aa 0x1c9c389809104de 0x14044d340918162 0xdc438e40b1840a))) (q (q (w 0x10f408a843a82ab 0xb4e01b8140822b 0x203a1b8c88f06c5 0x13a62398477078a) (w 0x10f2275c2ab13c1 0x5d40b9870b0ebe 0x1b8a276c47508e2 0x8022b1c47508e6)) (q (w 0x2fc4d346a78ff2 0x14cc51740bf813a 0xad2366c47508e6 0x162a371c29912da) (w 0x14a4276472787da 0x61c21944ed8e16 0x14b44f844338302 0x83239bc47308ee)))) (q (q (q (w 0x2b41be4761815a 0x3fc2e885e28ef3 0x14ec1d485588ff3 0x141428a81ee901f) (w 0x269629c855a92db 0xccc14d8a0106dd 0x8ae115837a93c3 0x1db24f8c2250ed9)) (q (w 0xaba50ac47f08fa 0x97c3ec4a2b806a 0x28be239859508ee 0x200251cc09104f5) (w 0x200623984770a5e 0x14b41e288c10de9 0x11dc12f85830b0e 0x1b5c517871308e6))) (q (q (w 0x1ac2517c5951002 0x1184232870b120a 0x11cc279831f09de 0x119604884710e36) (w 0x1b1451cc21f1471 0x70c2d385ec9477 0x53c14f817b0fd2 0x48402880a102a2)) (q (w 0xd3403b8a3b0d62 0x13cc18f82cf0592 0x11c423980910e26 0x87413c41c38e36) (w 0x1b5c12b827684f3 0x70e04881c30593 0x14a40a780fb0885 0x28e4358846b0242)))))))) (q (q (q (q (q (q (q (w 0xaec142871308ea 0xd24336804d063e 0x11c423984f309de 0x70c16486c50122) (w 0x70e38d809108ca 0xa5418f87ed09d9 0xd361e687bc8593 0x14c427582c90d89)) (q (w 0x267c14a834d0dea 0x244278847502e6 0x1c7c0fb847108e6 0xf3446042c9945e) (w 0x186c1d3840688cb 0xa7c14c85a911ee 0x58a1d3c42112ca 0x21f415c8119007e))) (q (q (w 0xc7c10f84ed074e 0x11c4239809109e2 0xb243898a2f0e3e 0x436241638d8a) (w 0xa1407d843f074f 0x119402882bb029e 0x1c4c0b186b10242 0xc7c517871f0592)) (q (w 0x11c4239809109e2 0x1154028886082c7 0x11cc2b185330d62 0xeb444c42c988ea) (w 0x13ae1e6883888cb 0x13b612b80910d35 0x14d436282191465 0x1ac4050829b0dea)))) (q (q (q (w 0xb24389825709da 0x13c418f81630dae 0x244238817308e6 0x166c38e859f0e02) (w 0x24413841638e36 0x10d44b884308593 0x1b1410f846489db 0x166c38e84670e16)) (q (w 0x1bd22b1c59f0e02 0x86451984eb0a6a 0x13ae223817304ae 0x1efc34dc93b126d) (w 0x3ec0bd8443050a 0x4841ba87e9029e 0x11ac29484eb0dae 0x1c7c23a8471088e))) (q (q (w 0x1ac4028871b145e 0x8441a9898288d7 0x13ae10c81e30a66 0xd5c25a89650f31) (w 0xd341b5829709fa 0x68427586d7013a 0xf34345872d0482 0x1c4c230870b0002)) (q (w 0x158c35886c508d6 0x1c7c2cd871d02c6 0x1c6c2cf8701145e 0xea430941638386) (w 0x18fa1a6c28b0387 0x24e419d446b8b5a 0x48c151887c89d7 0x158e2ce864c89fb))))) (q (q (q (q (w 0x3f40a9804b01cd 0xea4161876d0b96 0x2124512872d044a 0x136c25785390ab2) (w 0x1c7423d84e10a22 0x58c35887010ac6 0x11bc4d683868a23 0x105402881510232)) (q (w 0x138418f8511078a 0x109c267847508e6 0x14e423d85590746 0x58c38085630e3a) (w 0x172407344158d62 0x193611285118bce 0x1c7429c88490e5a 0x6e40df87010ac6))) (q (q (w 0x58c3588415037a 0x1c6e2e580e68d17 0x28941d887998586 0x11ec2ac838d037e) (w 0x1c042b1871d0a72 0x8943ad47bd82c6 0x1ef434548398eda 0x250220ac6b1082a)) (q (w 0x129c43b882f028e 0x11ec20a8713028f 0x58c38085630e3a 0x245436244158d62) (w 0x2441d480950dae 0x1ef629c855d0d17 0x234a430c163095a 0x179c3b685bf06aa)))) (q (q (q (w 0x21842dfc2250aae 0x1cb427084830902 0x14e42bc84ad095e 0x604478487d82c6) (w 0xb6c1d4876d1183 0x54c0c0851091a7 0x156c112805110e6 0x15e4257887d09a2)) (q (w 0x158c38e85390e5a 0x144635881630e02 0x176a43ec0b902a5 0x1a2c3ad484d909a) (w 0x1d0c2ad848309a2 0x1c742d982ff0a72 0x1a2e0b187010ac6 0x16b42e680b913ad))) (q (q (w 0x24e605c8150926f 0x136c2418937033a 0x24de0b18577044a 0x18b4281835307a9) (w 0x17d4113893b8846 0x15641c688d30c2e 0x24dc3ad84af09a2 0xbfc29c85b30d16)) (q (w 0x158c38e870b109a 0x1ac428881630e02 0x24dc3454511882a 0x272c38085630e3a) (w 0x1444253882109be 0x1c042b1871d0a72 0x105620a86b102c6 0x156c1d483b113e1)))))) (q (q (q (q (q (w 0x15e425684d30ab2 0x27f2288c5390e5a 0x14e43a1855b0e36 0xe343cc45b38a22) (w 0x19343ad84d30ab2 0x14440df85390b66 0x158c38e81b9037a 0x2822d9c1630e02)) (q (w 0xec42ac468b8606 0x16cc3ccc4810e37 0x1c7429c85110d16 0x6f40dc87010ac6) (w 0x1e0c36245b382c6 0x4844a849378dae 0x1ac42d9841492a3 0x1d6c326855a8b67))) (q (q (w 0x6f42d984d509ae 0x14e420a81bf0372 0x58c38085630e3a 0x218439644158d62) (w 0x158c38e85390af2 0x12bc39684830b7e 0x1c7429c8579095a 0x234a2d9c1630ac6)) (q (w 0x15642ad84e1044a 0x12042d945bf82c6 0x15e425784ad0b7e 0x158c38e85390e5a) (w 0x77c36b45b382c6 0x1b141a989150a06 0x1db4211862d07aa 0x1d0c1c686170bea)))) (q (q (q (w 0x158c38e85390122 0x16b447945bf8e02 0x16bc12486d68c9b 0xe3c28189150846) (w 0x17d449d48618122 0x89c36288610c2e 0x16fc430c5390c9a 0x11ec24184a7095e)) (q (w 0x158c38e84e109be 0x16fe38085b302c6 0x13443ad84830f79 0x58c38085630e3a) (w 0x894011864c9277 0x120c268875b1276 0x58c38085630e3a 0x1b1448a890a8047))) (q (q (w 0x234c316822707aa 0xe3425785770bea 0x8c2ac855b09b6 0x1c7429c80910b7e) (w 0x1c042d981630ac6 0x16fe25684de8047 0x1e6401148d385fe 0x1c7429c85b311a6)) (q (w 0x10540b187010ac6 0x89432640238d62 0x1d6c34585b38f7a 0x144426984d70902) (w 0x158c38e81bd0372 0x1354482468b82c6 0x16cc4e5875b10c2 0x28942ac855b0762))))) (q (q (q (q (w 0x1c7429c85110d16 0x58c0de81b90ac6 0x7dc12345118e02 0x14415d45638442) (w 0x105428880228b67 0x149c36240238d62 0x134420383a30ad6 0x10560b1847108ee)) (q (w 0x13e41b1842f10f9 0x105426f8579080a 0xf341d3441582c6 0x105621384150a23) (w 0x176a345c98f02c5 0x15ac1d1868b0806 0x11dc20a870b0a4a 0x6740a8441588e2))) (q (q (w 0x14444c281628bb7 0x11dc3b447bd884e 0x1ef438585250666 0x105638e8163082a) (w 0x15ac30185270ac5 0x15041d182710bbe 0x24042bc84070482 0x58c048847108ee)) (q (w 0x109c28845638046 0x178c08f85a88a23 0x1b5c12182050ed3 0x13e4362857b12a6) (w 0x10041b180b30a02 0x1ef4171840c8f7b 0xf3c28888d905c2 0x134c26b85630792)))) (q (q (q (w 0x8c20a81b9037a 0x105638e81630d62 0x4288c0b30e5d 0x58a2b1c4270d8a) (w 0x15043b647bd9326 0xc9426a85790a7e 0x14942b54325865e 0x101c2b183a30e16)) (q (w 0x11c423b83250816 0x1ef40de81b90e3a 0x109c1d3432582c6 0x117c0378442874f) (w 0x2842d98295050a 0x129c389853100a2 0x11d4238847309b2 0x90c49b406f82c6))) (q (q (w 0xcbc26a876d1126 0xe9c385852500de 0xf241e783cd0dea 0x1ef40dc81bd064a) (w 0x8c20a871d02c6 0xd743ad406f8d62 0x24442684d1064b 0xff42b785510b42)) (q (w 0x58c23d870b099e 0x6e4269883886bb 0x1a2c1e483cf06ba 0x120424183ad0e86) (w 0xeb42ac435d82c6 0x8c037853906ba 0x99c39340238d62 0xd762cb873680df))))))) (q (q (q (q (q (q (w 0x90409087d90e25 0x2741d3c74113e6 0x1cdc40086f50dae 0x1ac423984770b2e) (w 0xe9a20ac0230e3e 0xe9e04e847308ee 0x158e10381210e25 0xe9e37a83a70dad)) (q (w 0x161a20ac4150e01 0x1c7c23982410b2e 0x1c0420a83c50046 0x14ec1c685588d17) (w 0x14ac04e85628e4f 0x160437a85638dae 0x1a2c2cb87371002 0x8c38f847308ee))) (q (q (w 0x1c043588415078a 0x200429683a6882b 0x1c7c23985911012 0xe9e12086b10046) (w 0x36428889b70de9 0x1c742c0c47308ee 0x1c7c20a8241074e 0x8843bb43a78046)) (q (w 0x1c7441e85911002 0x1a2e011871f0122 0x1d0436b82590b01 0x1c7c20a83a70d16) (w 0x26c2d843a78046 0x8be12c822e8b03 0x1bd439bc25f13d5 0xe9e011871f074e)))) (q (q (q (w 0x13840d081850bcd 0x13fc0ef88af089a 0x53410285af0b62 0x2741ba8121008a) (w 0x1bd436b8713078e 0x162c296852f0a56 0x1c7c23984770482 0x58c20a86b10046)) (q (w 0x158a3bbc3a7078a 0x11dc12f858b0a5e 0x162a2b1c3c508e6 0x1ef637a852d04be) (w 0xe9c1e287770ac6 0x8c38f847308ee 0xebc3b647778d62 0x81427d81df0aba))) (q (q (w 0x1b5c389809d0242 0x9042c5852f0a56 0xf2c1e3856302da 0xf1438f847308ee) (w 0xe9c1e2868b0f7a 0x10543bb81b9037a 0x11dc35880230e3e 0x1b12011c16308e6)) (q (w 0x1c74380859d02aa 0xe9e2ce827682ab 0x1db220ac3a30ad1 0x11dc037456382fa) (w 0xab2037c52f08e6 0x4dc366820d0072 0x1bc38f42cf859e 0x874167871310ca))))) (q (q (q (q (w 0x58c0aa87010046 0xa24385406f86ca 0x11642eb84630bea 0x20844cc8713025a) (w 0x8c0a2816308e6 0x1c4a345c4f90232 0x1a2c38f88230e6a 0x674014829506ae)) (q (w 0x27cc1b7836b0232 0x90403786d7013a 0x11d40ba869502e2 0x1bc3968a3482e3) (w 0x1b5a037c17102aa 0x1be0b8806f0e82 0x244138821f0d89 0x245a0b8c2410046))) (q (q (w 0x110a1abc4210516 0xdae385875f0a52 0x1cb41aec35d0e3d 0x1bc37a81550e02) (w 0xccc500406f82e2 0x1b3414a836f0d17 0xdbe0b1806f0046 0x113404b811913e9)) (q (w 0x208425384f701de 0x58c011836f0e26 0xa543f7870a81df 0x8c23986cd143e) (w 0x1ac60b1806f0d2b 0x22bc26f817f09b1 0xa42ec812b0bba 0x1504226844b033a)))) (q (q (q (w 0x208425384f70a7e 0x1bd429a86b10e26 0x7dc011814501de 0x160a077c16300de) (w 0x11cc23b852d0b22 0x17662c888008257 0xdbc389878f0e3e 0x1c7437a89f70dae)) (q (w 0x1c4a366c16302e2 0x5c40b1878f0d62 0x1a5634a81628d63 0x14d42ec86b10e3d) (w 0x1a2a358c6cd0e3a 0x1c4c298845f052a 0x1a9c3c7873d0232 0x1bc23a84730afa))) (q (q (w 0x97c095468b82c6 0x1ac436b868b0e3e 0x4ae0b8871d0d9a 0xb3c0b8c9e10e25) (w 0x58c120821d0dea 0x162c1fc802300de 0x904077871f0a5e 0x5c2077c47308ee)) (q (w 0x58c03786f506de 0x1cb438f852f045e 0x4ac239847701de 0x3bc4fb86d681df) (w 0x15bc2d0827681df 0x15441fe84cf0122 0x9040b1806f0256 0x1bc4db871e80df)))))) (q (q (q (w 0x1bd423984770482 0x1cdc38f406f81de 0x3bc37a806f0e5a 0x189c1d9406f8256) (w 0xa742d440ef8bee 0x1c7c29784e88257 0xeac2064171879a 0x2ec01085a8845f)) (q (w 0xd4c513809d134e 0x248422842cf80de 0x129c10881190a42 0x1c4c056825713ea) (w 0x1bd438f85350d2a 0x8c0b8821d0bb2 0x5c60b1806f078a 0xf3438f883d0d89))) (q (q (w 0x33c06e436f80de 0x1b402980ab010a 0x23842b5872b0c1a 0x11c423b8527043e) (w 0x1bc1e280230122 0x11ce2e08202819f 0xdbc37a80cf0d89 0x1c740aa80e50cda)) (q (w 0xce4067866c86df 0x149c2b583a3081a 0x58c38e847108ee 0x225c16786f50d8a) (w 0x1c740b886d706de 0x67c16302aa 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1026920227353051177),(1,609133602644441523650890629287),(4,1053962173398220933),(6,1053962173398220935),(8,1053962173398220947),(9,657604719426961424),(17,1925288),(21,69825297104955),(23,792725353370058887),(55,1925214),(72,1925297),(74,38386715538020300621275180),(79,391858251249369095),(80,5369282601),(88,391851654179504150),(95,47833453936695),(96,108312969494662),(103,1925244),(108,68725987065888),(116,67076786708530),(117,8781695141208258961583),(118,9076798001593970114743),(119,4575224926977527496780),(120,5192923331761572848961158962192556),(127,160531650773029),(128,160535408902181),(138,604186074354943536044875022504),(139,1026915284316102788),(149,26642931783),(150,10847144907794660253702),(151,10847144912193109417990),(152,9335097462319832539309),(154,12282306695),(158,5152341178370962201361577613508743),(160,819750800968704134),(161,1035923583082487942),(163,4685981960860659916841),(164,1153060609204125875),(176,17181425713),(177,1925232),(180,59380406452275),(182,567488191758975020),(197,140753394712749),(198,810740302977540228),(200,1153060608935755996),(210,9372026984761560383638),(225,8389353540),(228,1085496165540438178),(229,1085481871150817420),(237,8855513613009849483408),(240,213858904358963),(246,12349513892),(250,1139534413132374178),(261,16577396917),(262,855785096552431766),(266,101167217877125),(277,609133602681357536388281278505),(279,53331683287072),(282,9076653871010986516646),(283,9076897086833086128283),(284,192970331111500),(285,137451705688242),(292,30239321489415),(294,134152700993700),(297,1148546560659128482),(309,9076838537839242788999),(316,140749770719401),(318,887298196832829572),(319,896305396087570564),(320,950348591616016516),(321,124804368744580),(324,62129185644621),(328,13691822212),(329,15302434948),(342,117661570228358),(343,126457663250566),(353,224306412503116),(355,923326993851793540),(356,15772139704),(357,932334193106534532),(360,986377388634980484),(361,819750800968704151),(362,119860593524899),(370,1153060607593193636),(375,9003056068993060806820),(390,1107989974220185750),(402,1153018270153941102),(408,68725651497020),(422,8389435483),(427,68727060881509),(430,129207717519486),(437,4787230566591799118453244578570340),(440,414374051772399622),(442,463901001410486280),(446,999917878962077846),(449,1067452076055724132),(467,139103321964720),(493,4649007398023202455628),(500,9445881514501254799550),(522,140754468831325),(526,1153045214430691535),(529,222108194734179),(537,55531914371117),(543,1062977070777794724),(546,131401304367238),(551,56631425687559),(556,1071984270166769830),(558,6778658893),(562,828761845627920481),(565,200664764760108),(569,218257219313714),(582,110016824881920224040419396),(588,1153060609002799277),(592,1080994217999302828),(593,138554573168781),(608,633902378211998707191070949538),(613,1080995317645164718),(614,1144046262788145326),(629,33853465129440271045066768),(630,1315106623106613288),(638,463926292795170823),(648,6308945953),(649,128655679652002),(679,5152356035465265054677792481231003),(689,27203708975711765798461486),(692,140754468831452),(694,9408812373322977894598),(697,68727060832288),(704,27448238103),(707,1153061708313116862),(708,138553766936645),(721,3186694),(722,122058542596243),(723,3219462),(724,3252230),(725,140749837820071),(726,213858904293420),(727,3317766),(728,3350534),(729,5369266217),(732,572024229395554336),(733,62129789739056),(734,9408979023553500029150),(735,572019280452378672),(736,26642669591),(740,3318049),(741,3350817),(743,3219749),(744,3252517),(746,3350821),(749,283753167957860360),(750,3350823),(751,216057927548972),(752,37782953708079925550268453),(753,217707194990636),(754,222105241567283),(755,222105241501740),(756,224854020571180),(757,454917444675936324),(760,9076766462650871070886),(761,213861052039244),(762,216060075294796),(763,220458121805900),(766,819752446477123600),(768,3350845),(771,224306882388046),(773,3350847),(776,3252551),(777,6174761028),(778,15053002578593220976646),(779,222657145061452),(780,218259904036963),(781,217709342736460),(782,224307217989731),(783,216060880781411),(784,9445881516150925017278),(788,3318109),(793,59928753053766),(795,563009333827764284),(796,3285359),(797,756685010740740136),(798,1026900988382969956),(800,1134987379439861884),(801,9408924967160140701858),(804,1143994578694602878),(806,33538997338156),(807,1080944183911415920),(808,963850593599782998),(811,819735405523927094),(812,1035908187637710950),(813,1008886589873487968),(814,9445872477612233072813),(818,98965845491844),(826,8707908163811694420101),(828,62128648724528),(830,9003074085041039229132),(832,8560329705973257527462),(833,1040457421293019305),(834,631423777755100336306609701014),(839,1148557008704356542),(841,17180385329),(843,1153060607929024717),(845,314470621930798349222781698064),(847,62128917282833),(851,572008833883758630),(861,1148553161084747938),(879,1080990366486749295),(880,139653278580805),(881,56631426146372),(882,26391030824977),(883,17181958328),(884,62125158727697),(885,9002826349666929926177),(886,1026941673669042344),(909,68727664902221),(915,68726725271643),(916,125906632220841),(917,101167217844357),(918,69827377741886),(919,6308945942),(920,68726725247044),(921,463909248217432086),(924,572024230469492798),(925,1153061708313116883),(926,67624126308374),(927,123710025072820),(929,69827377725500),(930,60480052568134),(931,140204713083100),(932,68725651152941),(933,1148557008301686965),(934,140204712886453),(935,140202833838296),(936,55530907795492),(937,1148519072331612310),(938,7932955736791659724950),(939,69827377872990),(940,140204712960173),(941,69827377872958),(942,1153061709319930092),(943,6863004042621361627236),(944,968378385838825638),(945,1053944579265732770),(946,140753663074473),(947,1139548161054572653),(948,2140070035821533929511),(949,1153060609002873052),(950,3320765255823988736044),(951,16980517069),(952,134152768102547),(953,101167217877161),(954,1153060609606779061),(956,999917878962077879),(957,633901773675270397284876402850),(958,1153050159816810651),(959,17114734737),(960,7010591510958125162646),(961,14429905077),(962,9076770979995400429718),(963,56631627382820),(964,53332622925856),(965,69825498669118),(966,1139534415481462938),(967,572019281996005438),(968,1153060609606820021),(969,7932928714643804045462),(970,139100570443957),(971,74357940935341591244529842),(972,68727664943181),(973,33854018585810625662386222),(974,13221101638),(975,9445881522749001547998),(976,49483258363910),(977,91812442480648),(978,5111771407403575510474127448834244),(979,572010484829143110),(980,16980336855),(981,59380406648900),(982,74357940935341591244529847),(983,69827377856604),(984,76473634987712128990462130),(985,9445818461904629571746),(986,16376062133),(987,8855464076159572877366),(988,62128917282848),(989,1148555905367113890),(991,6510116881),(992,62128917299217),(993,6778749010),(994,17181302951),(995,122058542899350),(996,22542136033297),(997,4698177577),(998,15302295621),(999,572024229395554366),(1000,8892402627796626964589),(1001,125356539945014),(1002,563017029805252677),(1003,1098978926540431524),(1004,9445881521099197178046),(1005,8634116660276118233255),(1006,8855193828844775448616),(1007,105011884277870),(1008,6788973843355584536625),(1009,62128917102600),(1010,62128917102633),(1011,14765482124),(1012,463901001477644326),(1013,1144011620587798544),(1014,6778650694),(1016,92370050818182),(1017,1062946280693858449),(1018,11275468809),(1019,9335097462319832473764),(1020,261234070108045349),(1021,53331817504836),(1022,12349530288),(1023,12752191537),(1025,1153060609204125883),(1026,963849490866184201),(1027,1026940575633997924),(1028,1148557009711120574),(1029,105007051751446),(1030,563017031214735452),(1031,8389492827),(1032,936845491127328910),(1033,9371909852130196578344),(1034,113260906021007),(1035,74357830308926942525276326),(1036,3984951617572179312662),(1037,3221561382),(1038,563009333827960868),(1039,7583875089),(1040,572024230469492830),(1042,74357239914028594649227462),(1043,972895730301067411),(1044,1148555359034204343),(1045,9445881521099733999806),(1046,9003074083391569952837),(1047,60480052568102),(1048,140203706294462),(1049,12349513765),(1050,1144046262788087982),(1051,38387490413869084560539692),(1053,1153060609002873019),(1055,1139548159779504309),(1056,67627347927110),(1057,1153054011462975650),(1058,9445818456959042117839),(1059,1153045214162190541),(1060,563017031214735420),(1061,9076870067985173766183),(1063,563012082606833700),(1064,62126970511368),(1065,62126970707985),(1066,1153050159816654993),(1067,140204713058533),(1068,1148519072331612326),(1069,9076843046387410583663),(1070,1153060609606951141),(1071,139104999973045),(1073,26391030841361),(1074,572025879736934494),(1075,609139043659283615057878253734),(1076,124806919266468),(1077,8781690634858913120422),(1078,8389435469),(1079,8892371100950437871782),(1080,43985028849681),(1081,62129655119889),(1082,1153060607593218229),(1083,572019282331623472),(1084,999903582626308246),(1085,14765301893),(1087,626471412470538323193282412624),(1088,140200014946454),(1089,9408924973760431661218),(1090,9076870068535266418886),(1091,77380661402821421431185430),(1092,9261364533069014925476),(1093,633902378211967181993612247202),(1094,125355601207437),(1095,45634967666694),(1096,62128917086216),(1097,69826370846779),(1098,549493036112371767),(1099,62128917159968),(1100,101167217287260),(1101,9445881522749001416894),(1102,131399223705648),(1103,54978333163526),(1104,5192923331761462141452026243301538),(1105,6510305348),(1106,34088551858209),(1107,1053944579265675409),(1108,30830929201458765682499590),(1109,12349472831),(1110,4685981958111746252841),(1111,1837530776884428881),(1112,981902380337037398),(1113,12818825270),(1114,999917327528108167),(1115,140753663148177),(1116,508967237811044429),(1117,33853944789827131569438764),(1118,9261373529272213880982),(1119,1008928376751702166),(1120,33538326241321),(1121,47282624061446),(1122,140204511289525),(1123,140754468692149),(1124,77380587561784342771679377),(1125,33853944789827131569438781),(1126,999917878961684551),(1127,69827176046639),(1128,999903580948406407),(1130,1148557009710989502),(1131,14905518706793661481010),(1132,307043285955912527111399260236),(1133,936845489248256133),(1134,14832672933),(1135,69825498669088),(1136,14429888659),(1137,837769598127751184),(1138,1153045214564942038),(1139,1153061709319749815),(1140,17114833111),(1141,9408965508355497582782),(1142,1824027674583752780),(1143,140754603065566),(1144,3221561380),(1145,213309349904428),(1146,11073355817),(1147,1783495277937418316),(1148,9445872513900345139405),(1149,33539064520742),(1150,936845489248206981),(1151,69822679752751),(1153,6510329873),(1154,6778650665),(1155,37480832969667857997201452),(1156,9076807012641851195542),(1158,62129185759273),(1159,17181958320),(1160,135252212621462),(1161,134152768102563),(1162,12282405040),(1163,563012082607079492),(1164,563009333223604268),(1165,69825296998447),(1166,14462706768234515324934),(1167,563012082607071268),(1169,1135007168165814326),(1170,8154384215271867187340),(1171,17114734768),(1172,563012082607071300),(1173,7248584796),(1174,972895731106496695),(1175,1794188),(1176,6778749019),(1177,42041825443638678169279933591151755396),(1178,609136625549358428175966994566),(1180,26391030841377),(1182,633902378359595187678180262094),(1183,31133308248334359367090182),(1184,59380540940324),(1185,69823657410009289765077124),(1186,792713258406576263),(1187,1144046262788169902),(1188,12282405028),(1189,30239858483222),(1190,463924644064911430),(1191,53331616104480),(1192,56628540153892),(1193,16980041909),(1194,1135029716073300092),(1195,4649011904371877331020),(1196,68727664689229),(1197,160535408943141),(1198,1153061154396143742),(1199,59380540940356),(1200,224853080997925),(1201,139100503318692),(1203,218256011231269),(1204,3800290518202480705580),(1205,55531578957860),(1206,135802035544228),(1207,13356277840),(1209,5172623582532897679568312717508646),(1210,563012083211083824),(1211,9445872513900143747292),(1212,68727060865084),(1213,6778568712),(1214,56631627538440),(1215,1044961020786016365),(1216,130298906689604),(1218,62128917299232),(1219,1134999471584419880),(1220,62129319985231),(1221,73753035317174660045906084),(1222,73753367372096930460377261),(1223,62128917299292),(1224,9003074085041173471396),(1226,130304007086190),(1227,131403518713964),(1229,37480832969667857997201445),(1230,161084493905996),(1232,8633932012692201291921),(1233,7583858705),(1234,69827377856572),(1235,47834259308599),(1236,68725987065936),(1237,9445881505702812704918),(1239,9445818456959444811921),(1240,9445881521099398504670),(1241,8523368657784919343254),(1242,15369412777),(1244,9408852905719624155286),(1245,9335178535359664062669),(1246,9076798002144061571207),(1247,999917878962151559),(1248,309519165997544756920166334510),(1249,2147663889),(1250,74357129229057803783684231),(1251,1053943479687020706),(1252,1130525566757953671),(1253,572025879736934462),(1254,1153054011798724798),(1255,9445818463007429755049),(1256,9003056070092773687460),(1257,1139548161054613724),(1258,1153061706366836926),(1260,62129789337617),(1261,9076798003793396162695),(1262,936861434247258248),(1263,1153054010859307213),(1264,508963389252026455),(1265,68725986967620),(1266,83016819294246),(1267,1108005919353659542),(1268,1148518522240155798),(1270,1139543212245655772),(1271,8523224525002509721750),(1274,100616656699542),(1275,6308945975),(1276,5839044630),(1277,9408911461862038323398),(1278,1837528577726980174),(1279,459392453443903494),(1281,17114603704),(1282,139104396083420),(1283,140754468831459),(1284,131957436235919),(1285,140202833592504),(1286,140202833543351),(1287,62127776063527),(1288,1153061709118619873),(1289,1148544910854865065),(1290,34156176249234388490338350),(1291,572017629976780822),(1292,8634089656273022886021),(1293,1148557008301703351),(1294,53332622811168),(1295,9076870067985376010409),(1296,1008926177124515936),(1297,495452587550908438),(1298,572024230469533775),(1299,1783478785128718412),(1300,49483258306566),(1301,126457663250575),(1302,140754468831457),(1304,4990062091780815668180820811907206),(1307,1071983720276615337),(1311,463901001410486289),(1312,9076870068535266394247),(1314,5839044663)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755655,get4 s2755655 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755655 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x274010801f0161 0x55604889148163 0x184c23d828506d5 0x5d40b9838d0e4e) (w 0x1bc011847508e2 0x20620b8c163019e 0x3ec3af824108f6 0x5cc10f81ed04e2)) (q (w 0x33c011809102ea 0x55436b809d02c6 0x13620aac6c50dea 0x5ce240855905b6) (w 0xf5431687990be9 0x9c4120857b095a 0x58c037809102e2 0x33c29c8023043e))) (q (q (w 0x5c618182b480df 0xd740aa836500dd 0x5c2037c1550e02 0x1bc362415585fe) (w 0x168410f827a80df 0x8c26780910ade 0x33c03783fd0aa2 0x87c164406f82c6)) (q (w 0x1bc38f825f0046 0x205407140238d8a 0x2461a9895880df 0x35a067c5410e71) (w 0x1674516416380d2 0x5d608c845082e3 0x2084164c4f70899 0x141422f42cf894e)))) (q (q (q (w 0xebc195840c86bb 0xdbe0d084de86d7 0x11c60ce81a10899 0x138223ac3ad0ab9) (w 0xa2c3a84477830e 0x1766014815089d3 0x183618482ff09bd 0x226a313c3ed1435)) (q (w 0xa8c1b6466d8b1e 0x184a345c5810b62 0x17ac1b14695871a 0xa844a645eb851a) (w 0xc143ab42a1927e 0x16a4150861a8d63 0x1444be42a186a6 0xdb402285d88d8b))) (q (q (w 0xcc22ecc5810b62 0xe343d046cd8752 0x24143e1829d08ba 0xb0a36bc30306a6) (w 0x156a37ac5b1069a 0x6dc3d14701890e 0x86448a8257041a 0x14cc186470b8db6)) (q (w 0x22cc3a387190dba 0x246c2ed47138a4e 0x102c2a08247016e 0xecc38985790afe) (w 0x2de2a883a3012e 0x2442116c22d0bc9 0x14cc38c47138a66 0x1b6a38ec881061a))))) (q (q (q (q (w 0x4ba389c7170e26 0x1c7e0a78153032e 0xe9417e8305016d 0xd4c1b486070756) (w 0x1b443e1862b0e5e 0x7cc4b1851b10be 0xd4c30185810a4e 0x169c2eb871f01f6)) (q (w 0x1cbc04d86c5016a 0x1edc26c86d8816f 0x1c7433186dd0efe 0xc1c03e87571166) (w 0x1bd402d82fd060a 0x3f405b871310da 0x168c2eb85b50e3e 0x1b1405980b50b4e))) (q (q (w 0x1cbc1b480970136 0x217a05bc42706a6 0x1b74183c6d10a86 0x1c92362c5270f6a) (w 0x8642ae87051416 0x6dc37288e28e27 0x157c2cb8277085e 0x1c4c36d86dd0da2)) (q (w 0x89c11186c51166 0xf441b185030bca 0x16bc1e3838d0722 0x108427e85eb0542) (w 0x1b12150c0b706a6 0x53a27ec3c707a2 0x26c022836d0052 0x175c05a871e8bcb)))) (q (q (q (w 0x179436b85a706da 0x78447946c586a6 0x10b42af8503044e 0xe341c88363085e) (w 0x8942f0855a83c3 0x179c25a8893045a 0x14e407388cf037e 0xbfc050422d81fa)) (q (w 0x16442c2442d8606 0x1b441e688b30dba 0x7cc28a851b10be 0x17861e2852712a6) (w 0x52c1d9822d0175 0x16042ec86250c96 0x17cc2fa86170b96 0x52e1e883d30586))) (q (q (w 0x52a116c9490db5 0x1eba0a5c6c506a6 0xd4c0a58363085e 0x238a0a5c86d0d8a) (w 0x16c062827700fa 0x1b742da80df0b2e 0x2d438e85a30da2 0x22cc04b809b0166)) (q (w 0xc0c17f830b06da 0x21b41e2814b12ae 0x3ec2f0822d03c2 0x16e1a986c501fa) (w 0x15842ac853d0479 0xb0c217860100fb 0x16c1d683cb06c6 0x1784116886d03c2)))))) (q (q (q (q (q (w 0xa8436280fb01fa 0x269a02dc353016e 0x27439783530dae 0x1ed202dc05b016f) (w 0x25c12b830d0a0a 0x78602d86a50e5e 0x2072116c59d10e9 0xe8c3be859f0fba)) (q (w 0x223407d86ed01a2 0xa86011842703da 0x204c48f86430d65 0x7b407d82a10d56) (w 0x7841e289530d6a 0x19dc1b286a50432 0x8ec0bb41e180b6 0x49c2f381790f76))) (q (q (w 0x161c0d484a5105e 0x77c12f859704ee 0x1aac28186b703ba 0x16bc1e3839107a2) (w 0x1a2c15185eb0586 0x269c18186770842 0x27439783c506a6 0xefc47242a18046)) (q (w 0x97c34742a38b3a 0xa8c35588130617 0x25d2186c3c506ca 0x9dc35984a5036e) (w 0x14ac2cb86bb0b0e 0x10cc38045b58cee 0x20322f5c3d1012a 0x1aac3598601875a)))) (q (q (q (w 0x1adc29585b50d76 0x13fc10382410bd6 0x1bd404f802909f6 0xd4c4d383030cee) (w 0x1abc18686b5078a 0x21b404e872f0542 0xa84357830d0d6a 0x16c0f0809d0e5e)) (q (w 0x5440b2812e80b7 0x4be38f895b0202 0x175c2e981e18536 0x16c05a85a70b5e) (w 0xda4397809b013a 0x245436e42a186a6 0x165c10c86d0861b 0x22cc13b8271061a))) (q (q (w 0x28417f82c2861b 0x17f21b3c3670b02 0x6140f684dd0432 0x54c04080fb0202) (w 0xc3406b81b700b2 0xb0c17f830907a6 0x157a02cc3a3071a 0x54c08081850302)) (q (w 0x13f4385830d036e 0x1641b3839107a2 0x16604e8097144e 0x16740a9851302c1) (w 0x1b4407980fb021e 0x1c2c4a985e10da6 0xb841b140818046 0xf5c04083b10f5e))))) (q (q (q (q (w 0x20615f82bd06a6 0x181c1b182d90819 0x174c02c82bd0102 0x16bc2d885a90c5a) (w 0xa8402d83530b4e 0x2cc04d809d012e 0x256c2f24059816a 0x2062ea85d90b62)) (q (w 0xb0a186c2870585 0xd841c685b305b6 0xd4c040836d0606 0x13761e882c286cf) (w 0x6ec0a9818300fd 0xe4428181df0bce 0x46c03584dd07ae 0x175c2e980e7025e))) (q (q (w 0x16bc44f85b70b86 0xa7405d861d0b4e 0x14414d82870562 0xdb4181836706c6) (w 0x1ae1a980810c6a 0x1fe36d874d0db9 0x60e0a7895b02a1 0x13840dc87491231)) (q (w 0x13f60c0815286cf 0xf1c303830d06c5 0xdb4181808100d6 0x16c1a982a100b2) (w 0x1ae06280da80b3 0x14a404e87b50d49 0xa8602c805b0d5a 0xc36161829d0b61)))) (q (q (q (w 0x1aec1de89d5069d 0x14ac03b84170836 0x1adc073825f0b2e 0x169c2d885c309ba) (w 0xa741c386af0176 0x19dc1b2829b0566 0xd4c1b68303078a 0x16435582a10e5e)) (q (w 0x30c089863a8567 0x7404f81dd03e6 0xe3406982c30b62 0xc0c15983630746) (w 0xa84397835306da 0x1ab429487b50d4a 0xa1c159c05900b6 0x1ad42ce88e4869f))) (q (q (w 0xd3c1b183a30762 0xd4c1b286ab0566 0x164150872f078a 0x4ae0958a268567) (w 0x23242c381db04ed 0x97c2c888570eb2 0x59412541db8046 0x16bc30185ff047a)) (q (w 0x14f439e809f0b4e 0x1ad4048856109f6 0xeac1b182e103b6 0xacc40983cd0256) (w 0xdb41e287b50d4a 0x1ab429482a10e5e 0xd9402d80590cee 0x189c365405986a6))))))) (q (q (q (q (q (q (w 0x16e35c86c90d7e 0xe0a04fc0110cc9 0x4ae23c812f10ee 0x7640e4800700d1) (w 0xbdc09584270322 0x34c06b81b7018a 0xefc0b8818b04ee 0x1afc364805b0b3a)) (q (w 0x16e01186b904ae 0x4ae1d482970585 0x1cb411281a1048d 0x92e3a1818b8eae) (w 0x21b409587cd06c5 0x27a2095c353084e 0x165c2978a110a36 0x46422487570d96))) (q (q (w 0x16c0958183025e 0x174c05a86b90d7e 0x16042d385af0bae 0x1cbc04d809d012e) (w 0x16e02c835306d2 0xd3416182ff1209 0x52c1eb412b8b02 0xb0c2fb868b0c62)) (q (w 0x4ac1b68303069a 0x2dc15186c910da 0x1afc1e2835306ca 0x1afc1e288e48257) (w 0x14e404882c2825f 0x27a0a5c3d107a6 0xba44ea8009001a 0x165c1c3841b025e)))) (q (q (q (w 0xd941c583d10d96 0x27e01186bf078a 0xf5a097c42d0585 0x18d404f812f057a) (w 0x1b240a586cb04be 0x1afc09580810546 0xf1402c835306ca 0xbf4205405b80b6)) (q (w 0xda405985810586 0x1fea04fc72f06a6 0x1e2404f812b851a 0x7841a9872f0166) (w 0x169c2d785d70ba6 0x1cbc04d809d016a 0x1b2204dc35306d2 0x10bc45988d500fa))) (q (q (w 0x14ac2008363016e 0x1794361817b0176 0x160434585d9008a 0x17cc16185a90bf2) (w 0xf2c1e28353144e 0x26c1e686cb078e 0x88203ec3530256 0x97c2c8827511ce)) (q (w 0x3943bf8660813f 0x1b241b3840d0d8e 0xd8c16c82e1013e 0x1f404082c30c0e) (w 0xf2c1e283530d96 0x16404d83c7079a 0x1f1410b405b80b6 0x159c13b850f0ef6))))) (q (q (q (q (w 0x1f601185250b3a 0x16602c805b0d45 0x239202dc1df0bcd 0x1e82040c59707da) (w 0x166c3b5409b852e 0x2de2ce827a813f 0x5da095c13f08b5 0x84c127825501ea)) (q (w 0x1ed2097c0230422 0x14940a4413f8a52 0x90c015407d80fa 0xf6036803c8057) (w 0x118425c842513f5 0xec41d4861a8293 0x8461df86fc83c3 0x84e2cb852b1421))) (q (q (w 0x1b1a12ac4fb0ab1 0x1634381429790ba 0xcc0a142a18b1e 0xa1c14e809a8067) (w 0x110a0a1c36d0137 0x19e4077429d940e 0x110c00b818c8567 0x18341c682b2802f)) (q (w 0x14bc12c88d4831b 0xaf645982748567 0x14ac21284b9102d 0x14bc12c858485b3) (w 0xd3e090845085c3 0x235a03fc07f0d71 0x1ae21b3c571094e 0x10ea159c6cb0566)))) (q (q (q (w 0x47c2d8442d88c2 0x10b6212842c89bb 0x1b0c1c186c70a4a 0x8c129455f8d82) (w 0x5de011817684a7 0x1e92289c0230a25 0x8c42145718046 0x16d601187b28b1b)) (q (w 0x222a2dbc02310a9 0x8c00445d98046 0x178601188c88013 0x229a2f2c0230ef5) (w 0x8c00645eb8046 0x460118010801b 0x7222fcc0231141 0x8c44141c98046))) (q (q (w 0x189601189a08bfb 0x2862313c0230ec5 0x8c4e346438046 0x8e01187da8cf3) (w 0x1b0a347c2db0569 0x402185c6cb0616 0x61c24546c5830a 0x1b16362814c8daf)) (q (w 0x16d2372c53d1129 0x167c2c645b58b3e 0x1bd600486648ddb 0x1f0a380c14500b1) (w 0x2544ab470b86a6 0xace15986c88e27 0xb0a38ec0110c81 0xd4c1b1828d0d16)))))) (q (q (q (q (q (w 0x1cde10f8a028e6b 0x1c1213cc1d504f1 0x165438147398e6e 0x87450147418b2e) (w 0x94c13a47518d7e 0x1c323afc27b039a 0x26c15c4763936a 0x26e3dc84030172)) (q (w 0x1dde1a989e3078e 0x42423385291315 0x1dec346875e8ef7 0xa143bb87630b2a) (w 0x16410f835313c6 0x1d8c4da870e8ec7 0x1dec391476380b2 0x1c444f18777050a))) (q (q (w 0x1c2c1a987630e4a 0x1bf23b1c059043e 0x14a44894777936a 0x1ddc2cb875f0d1a) (w 0x1c423bbc059043e 0x1c2c3bb877b936a 0x249a3b1c76300b2 0x26c363477783aa)) (q (w 0xf1c36489e30eee 0x1bd204dc05906a6 0x1df600886f5801a 0x57c0ad897f09b5) (w 0x161c13b84a5036e 0x1ddc363875f04be 0x19ec2cb8363050a 0xf1404d86bf0d82)))) (q (q (q (w 0x1d8c36580590e16 0x10c15c409b86a6 0x56e2cb875e8087 0xaf404e814306c5) (w 0xc2a0a1c59106a6 0x1640a1821f0e6a 0xf1404d83cb078e 0xaf62c886e68287)) (q (w 0xaf2185c2a30d7d 0xd9418582bd843e 0x26c0a18059078a 0x144c31382708287) (w 0x7c408181e5078f 0x149c10f86a103da 0x16404d81430d96 0x9dc23c89968287))) (q (q (w 0xa5c12f85650b0e 0xf1415e86c10a4a 0x50c2c8854300b2 0x1dec365409b8136) (w 0x26e02c81430136 0x50e00480110c75 0x1794394854701e1 0x1d940e2865d0c4e)) (q (w 0x189a05bc527016e 0x3c613d8275049e 0x110210dc21b00b1 0x118c4e842978a3e) (w 0x24006871c857b 0x28c39586408acb 0x19760f187530152 0x98c2c38a0901c5))))) (q (q (q (q (w 0x1c2e2ec81770a56 0x1c2c38ec2691355 0x2ec05887a08e17 0x1d3436d809d0163) (w 0x10041d6838d0746 0xf2e04d83cb0756 0x164394c7950cb9 0xf2c10d809b075a)) (q (w 0x291439b86d08797 0xe344ab830300b2 0x16439c809b0762 0x12da183c3070e6b) (w 0x63431c819b0d16 0xb6c318863509b2 0x11e418180ef07ae 0x1dd42b582a1148a))) (q (q (w 0x26c1c683a306a6 0x149c2a185510796 0x6361e58735060e 0xa8629481090579) (w 0x46409b84510dfd 0x99c1818309041e 0xe341d8852f12ae 0x63410d81e30136)) (q (w 0x83e1e587010d56 0x86c10787950e09 0x27e2107c3cb031a 0x1d4c04b89570606) (w 0x86c04d83b1071a 0xb6e0c683cb03c6 0xc1e380874b0d69 0xb6c183821b0e51)))) (q (q (q (w 0x63404d83a3041e 0xeb41d88956831b 0xc0c04d820f871a 0xeac058421b948a) (w 0xc0c04e838d0802 0x163c472409d948a 0x86c364809d0d7e 0x26c1d183c506ca)) (q (w 0xeb415940b1831a 0x634058809b078a 0x1a8c10e815a85b7 0x2c435c867b0e02) (w 0x2c60c682db0d7e 0x19020c6c0c502ed 0x1a9216dc6b5026a 0x1f5a0adc67f02b6))) (q (q (w 0x5da183c5290212 0x1c62130c26504c2 0x83408c813708a2 0xc241b688b3012e) (w 0x26c1a9820f0606 0x2c435b86dd043a 0x1e52106c21b0e02 0x1b7439286cb043a)) (q (w 0x3c610e80f0841f 0x834380820f0d6d 0xa8c383420f8162 0x26c1e28365013a) (w 0x83c058820d0e4a 0x27632e86da8137 0x272058c5110811 0xeb41d180590e9a)))))))) (q (q (q (q (q (q (q (w 0x75450984ca813b 0x9cc18d850d038a 0x9642c888090e8e 0xacc35c86c90a5e) (w 0xeb41d18059013a 0x87435c409d8162 0x16404e80b1843e 0x734138409d8136)) (q (w 0x26c4fb809c841b 0x83e04b8880813b 0x1b4210dc06d0cc1 0x26c397415b82b6) (w 0x56c107875084e7 0x2c404e870104e6 0x27604d89f700b2 0x9da058c53b0725))) (q (q (w 0x50a0adc0c50c4e 0xa6c38c4143801a 0x1cbc04b89ef06d2 0x1b7410e835303c6) (w 0x1b2c38086b713ee 0xb0a04dc09d0136 0x237c50e858105fa 0x1cbc1e680b30816)) (q (w 0xd4c04d87a7079a 0xf4c1e8830c813b 0x24604d85390122 0x2441b685810295) (w 0xf1a048c09b06a6 0x83e069814b818a 0x9c417a81d300d1 0x52c289820f01a2)))) (q (q (q (w 0x3cc081810700d3 0x167405b414b83da 0x1b444a98704816f 0x4bc05182da841f) (w 0x41c0fa86db03c6 0x7b410580f30206 0x52e0a5805883eb 0x52c105c30b0d91)) (q (w 0x2441e2809d06ca 0x52c10f820a8297 0x1641b283c50122 0x7841254091813a) (w 0x1cbc01385a90c0a 0xda429c8579060a 0x27dc1a9809b0297 0x83c10f81f48417))) (q (q (w 0x27410589f70e02 0x52a0fac0590122 0x3c20a5c9f706a6 0x19ec0a586c90b3a) (w 0x7d435f89f70d72 0x16404d809d0122 0x149c48980b680b3 0xe0c23384ee8123)) (q (w 0x15ea04dc6c70d82 0x20d450f409d895e 0x106205bc5330d06 0x9e20a5c599067a) (w 0x180c12341f58b3e 0x72413b420b8bbe 0x92e0c3864c841f 0x4143fb42738342))))) (q (q (q (q (w 0x1cac3b98068820b 0x9e625e845680d3 0xa6e0bb87bb1189 0x1062064c0c902ed) (w 0x16644bb42a385d6 0xbd6253884085b7 0x115a185c49d02ed 0x5a4101430d894a)) (q (w 0x794081817682d3 0x11321a9c1f103da 0x27021b4c4ab024e 0xef4008436d8902) (w 0x133422a4393876e 0xa410343c78266 0xf4614885708797 0x25b21e9c4c10bb1))) (q (q (w 0xe4c37a43d78212 0xeec3be44ab876e 0x129422c44b7876a 0x38c504858a8983) (w 0xec41d4876c8a23 0x8140ce816c8b03 0x123c2a0846a8bb3 0x189c136823488d7)) (q (w 0x98e13187c6846b 0x382136c265042d 0xa54260415b82b6 0x7a413c81768983) (w 0x14cc13082170a3e 0x1ddc504815a8c0b 0x97c46a852b0b0e 0x18c619a82b882b7)))) (q (q (q (w 0x94a31cc51301bd 0xc6c44d42538eb2 0x1f2218dc5430b06 0x17ac13b458381ca) (w 0x1a0e01b845a8cbb 0x1a2e06980c70285 0xe8237ac83b0391 0x46426047018196)) (q (w 0x1ca62a281428983 0x102a395c4611321 0x151c1854327864e 0x9b2185c5670ad2) (w 0xefc185413b8276 0xc2e08e815084db 0x284209dc5330275 0x15442af472f8b2e))) (q (q (w 0x1cd610f875e8abf 0xd4a048c21f0121 0x149413643539226 0x1a610f806884db) (w 0x56a11ac26f0469 0x49c3f4415b8b22 0x56e0ad81da8e6f 0x241a0edc5270ee1)) (q (w 0x146c10b47398656 0x23e43ae474b8a1e 0x1d4e06380de8ea3 0x28b2173c2e70521) (w 0x5da3acc5990922 0x159a3aec5271006 0x17923afc5170a12 0x38a0e3c277038e)))))) (q (q (q (q (q (w 0x5ec270476380e6 0x8d43fe4765830a 0x85a078c21d01e2 0x634070423583d2) (w 0x6d61898311036a 0x19923b8c0b90575 0xcdc02140cd819a 0x1dce2d783668087)) (q (w 0x1caa3bdc4791059 0x9741f4477f8a4a 0x3dc10f81ee84bb 0x87c1eb43e981e6) (w 0x976264825c87af 0x197a116c2190459 0xe7407140898112 0x67c3b640db81b6))) (q (q (w 0x20841188246833f 0x484167439d8f1e 0x1e26489867a8993 0x12d23ccc4a71445) (w 0x11b23d1c5790342 0x3ec221843f084a 0x13840a9828508f2 0x1e960df804f10e2)) (q (w 0x202a3d3c59b0d65 0x166c4e747b38232 0xfa61f4867a8f6f 0x6bc22983170995) (w 0x161c28c874b070a 0x24a2265c52f0b0a 0xe6c1e1474b8516 0x1f1e18c80e28f7b)))) (q (q (q (w 0x106225dc4bb1109 0x142c1bd47c98b3e 0x1f6e15783848faf 0x5023b4c11b0ed1) (w 0x1f7622b84550076 0x23923f4c9bd055d 0x1cba3f7c3b50f52 0x21e410b47f78a5a)) (q (w 0xf743f7426584ca 0x16435e47fd8b3a 0xb861ef82e09003 0x15141da87751001) (w 0x5c21dac59d0ffa 0xf8c0a543df88f2 0x200e145895e8ffb 0x202602c89530d79))) (q (q (w 0x202e14a84a510cd 0x1df2409c3e70831 0x35c0c882f70ffa 0x16741df822d02e2) (w 0x1f2116c809076a 0xed416a8261015a 0x5c424e849b1012 0xc3c076407d8b3a)) (q (w 0x146403e83e30832 0x202429a859d0ace 0x1f61df822d0a4a 0x117a076c0591161) (w 0x8b6298837b0a3a 0xaba17bc52d0b79 0x1f5a1dac30f001a 0x143c45e45678a0a))))) (q (q (q (q (w 0xf3c256857e8b7b 0x14b41f2866c8faf 0x1d5612b87548cdb 0xee0a4803b05b1) (w 0xdea16cc1810ed9 0xdea28ac5150a42 0x1b3a3fec27f0502 0xcdc3d2480980b2)) (q (w 0x17a4323848e902b 0x205e19788b8891f 0x1a8a1a9c21f06a5 0xb5240cc7cd0b66) (w 0x5fc0a6481d876e 0x21aa411c0fd1282 0x1dfa416c0f901ea 0xef440e477f8922))) (q (q (w 0x1a3e16f868e903b 0xbda11cc23907a9 0xd6416a42f787ca 0x1494248844285ab) (w 0x1db2417c0f901e6 0xc7434248358606 0x1a16071852d0632 0x20e6094829f08a1)) (q (w 0x20f61be8319055d 0x210620383c506f5 0x161c28c84bf0fb5 0xaba25fc52d0b0a) (w 0x3cc17747db861e 0xb5449942ef81f2 0x1c007845f054e 0xb5607c80f50016)))) (q (q (q (w 0x110a421c0590d0d 0x1e7624d82950f3a 0x1a4429882d5105a 0x1a8443f84a7094a) (w 0xeb434e85250e8e 0x3e407984070746 0x1c02c86510666 0x1a42426c00b001e)) (q (w 0x21fc25384a5105a 0x199242ac7470d42 0x1a7414a88550a4e 0x164328874b0fda) (w 0x213431e84070746 0xccc0058007001e 0x21561218892909b 0x136412182451429))) (q (q (w 0xa243d048578af6 0x21340aa88a30f86 0xa2c15d87ed0042 0x2c003800f0c7a) (w 0xeac3d042898666 0x55415d80210512 0x18f414588a30fda 0xccc0058007001e)) (q (w 0x1e7416a4289909a 0x129c348853108be 0x1a841e788d9094a 0x16429286510e8e) (w 0xe341d583ad0d3a 0x2c003800f0746 0xccc07c80f501e6 0xb561448427109a))))))) (q (q (q (q (q (q (w 0xccc16a80b90819 0xf2447486a085ab 0xa1c24087308d23 0x1e761c4837a8e63) (w 0x21863d7872707b5 0x11e422183890acd 0x3e407983ad10c2 0x194414483c507fa)) (q (w 0xaec143828500b2 0xb5415c8303052a 0xccc005800f000e 0xfa42364861909a) (w 0x110446c84a5105a 0x218434e85250d22 0xa1414382950606 0x3cc26782bb0572))) (q (q (w 0x109c426833301f2 0x16432882d50512 0x3e6005800f000e 0x3cc07b81f30cf5) (w 0xa24293867a8513 0xb560c080948513 0x1ebc29b87f70d41 0x3e4344847b101a)) (q (w 0x1a4629481f287d3 0x3cc07b89790d1a 0x12c0df8374905b 0x3cc07b81f2909b) (w 0x3cc0f648618a52 0x1ba416a872c90cf 0x170c31680e707aa 0xb5607c8a250bea)))) (q (q (q (w 0xb540f082490b51 0x15541d486a1144a 0x7cc28383e90fee 0x87c10c863b0cae) (w 0x3cc07b886d10ce 0x11ec1b280f90d12 0x2c003800f0c7a 0x1a7207cc82d10c2)) (q (w 0x199442180f90512 0x3e600780070016 0x85a16ac4a301ad 0xfa629a80ad04ae) (w 0x129c08c845f0cb1 0x195c50b8207094a 0xa0c1c28097015a 0x128e07c828104fe))) (q (q (w 0x128c4e585310cb1 0x1a861d887308aab 0x8c40bf89890ed9 0x208426c819d09ee) (w 0x20b625382cf09be 0x27f40a2869f0381 0x177c2f4846d0bda 0x201c23c817f0876)) (q (w 0xccc2dd885709b2 0x9f41688283099e 0x129c07c82c70596 0x14141e783c90cb2) (w 0x195c2ba82450486 0x702421c5310a6a 0x28415c8857809a 0x1c4c2ef83030bda))))) (q (q (q (q (w 0x136426f82e302fe 0xe3425382450486 0xcb419182388e27 0x18ea389c38d0e26) (w 0xac4332834f06a6 0x4c03882390c26 0xd9419683370646 0x21862d785e686a7)) (q (w 0xd4c26c84df02fe 0x210c07188390e26 0x1414120836506f2 0x196425382450486) (w 0xf1429a86570a62 0x18ec034866486a7 0x14c432c83798f32 0xdf404b85350cae))) (q (q (w 0xf1407c827f06a6 0x1c4e048866486a7 0xb1c16582d11442 0xb8c20348438c82) (w 0x210c19984d9105a 0x2194410863b0a7e 0x196425383530992 0x3e429a85310cae)) (q (w 0x1a7c1e789fc85c7 0x17043cc43539206 0x17a42f683530382 0x13640bf85e30bbe) (w 0x20b625383330b76 0xf9c1c2809706f1 0xa0413f882d1442 0x3e416382d10596)))) (q (q (q (w 0xde6122824305c6 0x10da1e3c3c708b5 0xa2c4368a2505b2 0x18f423d8979069a) (w 0x19041e3853908c6 0x9fc14184cf0e26 0xb662b780f90596 0x169c1e3c11f0305)) (q (w 0x205407385c30b9e 0x109c05d86650a52 0x18ec49a846f00a2 0xf9c1c2809705b2) (w 0x9fc14184cf1442 0xb1c16882cb0502 0x90c0fb82e301f2 0xe2442042d9848a))) (q (q (w 0xccc44883fd06c2 0xb8c07c828104fe 0x4fc33245c380a2 0x18ec2e182d90cae) (w 0x6bc26645c388c6 0x11ba2e7c45b08aa 0xb8c2e785c30266 0x3e413f82cb0ade)) (q (w 0x9c2099c4cf0506 0x9040a0815902ae 0xb2c2b782e30b9e 0x133c14180f904fe) (w 0x170c23741338266 0xb2c2b782e30b9e 0x133c14180f904fe 0x4ce099813702af)))))) (q (q (q (q (q (w 0x55c10e80ad0f01 0x4cc22f84cd0482 0x15bc14182e304fe 0x55e26780f90596) (w 0x17a42f683530381 0x16ec26c817f0bbe 0x12940a282d90666 0x4cc22f84cd032a)) (q (w 0xb2c2b782e30486 0x133c14180f904fe 0x170c23781570cae 0x9fc14184cf0b9e) (w 0xb8c2b780f90596 0x55e1e287568267 0x203216cc3790cad 0x2b432b43538a72))) (q (q (w 0x1d5c1e2838506f2 0xb8c07c828104fe 0xde60998659094e 0x4cc32c807d05b1) (w 0x19621bcc3790c82 0xe14056813305b2 0x3e4171828104fe 0x22bc0de84de85c7)) (q (w 0x180c305863b0bbe 0x7dc056839d13ea 0xb64410853f094e 0x208408c819d0462) (w 0x288417183c5059e 0xb1c16582d106f2 0x4ce099865901f2 0x8c632c85310945)))) (q (q (q (w 0x190439683c50aa9 0xf1425142cf8266 0x4cc28785370afa 0x8c216cc2cf10be) (w 0x15f42bd83c5094e 0x28544a042318266 0xf5c4b6863d01f6 0x49c090863b043e)) (q (w 0x195c29882010cb2 0x1f5c1e287830946 0x150427d81330f16 0xb1c16c8a210462) (w 0x49e07c82d10596 0x4640f186a70cad 0x1294298845f0a46 0x49c3c7857f0cb2))) (q (q (w 0x9fc14182310a6e 0xb3c29381330502 0x1922093c66501f2 0x1e74099c12707f2) (w 0x14b407c828104fe 0x8c61fe81270c92 0x57e2cb815f04ed 0x18ec40a865d0025)) (q (w 0x152c28384cf02be 0x165c373825f0e5e 0xb2c16382311442 0x192429680f905a2) (w 0x23a42b8415f824e 0x2884397850702be 0x9f414184cf0462 0x3e416382d10596))))) (q (q (q (q (w 0x57e09386490a5a 0x16cc33287350c75 0x1eac1d18419063e 0x1902118c28b0b2e) (w 0x4cc118847b11d2 0x8c6093864901f2 0x97c2c585370c01 0x288419984d9094a)) (q (w 0x23a4320847b0462 0x49c32481330a5a 0x3e416382d10596 0x342093c15f0c7a) (w 0x4dc237413380be 0x3b20afc45f08aa 0xb4416382cb024e 0x66c48c40ed81f2))) (q (q (w 0x49e26c84e10e92 0x8c630684ad0ead 0x864440803710b1 0xeb439242cf83c6) (w 0xb8e274836285b3 0x2121bcc2a70975 0x19221cec08f062a 0x5da1ebc0a50156)) (q (w 0x24d2097c12f03d2 0xa9c41244a38d06 0x109434044bb8a62 0x15562ec820289d3) (w 0xe5418882e90ef9 0xd1419f877c8623 0x15c61dc877c868b 0x46414a8785042d)))) (q (q (q (w 0x1ff22bfc44d0896 0x170e4a180ab014a 0x176619e83430ef9 0x29e05780a70cc9) (w 0x21144ef84ab082d 0x106e18f841a815f 0xc92300c47b028d 0x120c4b44325894a)) (q (w 0xc0c27f82390e4e 0xd3c1228243089a 0x5cc3ad83fd0242 0xd3e35188650a72) (w 0xca18cc3191455 0xe14290821704ca 0x14d405680e30632 0x90435e834f0d72))) (q (q (w 0x21941e286df0eb6 0xce02c86c70d86 0x19ec42685b70cc1 0x167435c82210d46) (w 0x1b1c01986c900fa 0x6dc18540338d86 0x8940c382770c9a 0x85e120855d0ab2)) (q (w 0xc7c05083030471 0xe8c1d483b10832 0x1d6c3ab83c5042e 0x14429c859f07fa) (w 0xa7c15b42178d46 0xec416183610b62 0x99635180510752 0x13bc32682230391))))))))) (q (q (q (q (q (q (q (q (w 0x15742ac8479030e 0x129425984b104ca 0x14e42cf867b042e 0x85e36180590066) (w 0xcf4132c6f509e9 0x1b241c1876b096e 0xcc267859f042e 0x1982019c67b084e)) (q (w 0x1ae40db81d9147e 0x88413d86a300fa 0x200a10bc59f00fa 0x1d6c25284ef08f2) (w 0x1b042cf82770482 0x1b0c01982170d92 0x48c07e8860842f 0x12c0a88153023a))) (q (q (w 0x198411186c30d46 0x85c0db81d90392 0x12e01986c10cf6 0x1b24456807d0d71) (w 0x1b0402586c70c02 0xce36186a30066 0x11fc43b817b1281 0x85e0ef87688097)) (q (w 0x218a185c3f90d75 0x914326434f837e 0x1f343e5444d8486 0xccc26c44ef852a) (w 0x1806072866089eb 0x6f4270460b916e 0x8de11b854e8cbb 0x1b2c296867b0615)))) (q (q (q (w 0x8d22a7c0590d7a 0xde211ac535049e 0x14d41c2424f8a62 0x11c2d44379815a) (w 0xc442c8879e8d07 0x15dc1e546e78626 0x2e446c8a290572 0x1ae41b187c3050e)) (q (w 0xdec04b80ad06a2 0x166c363838906fa 0xc3c17d85510622 0x103437386cb0792) (w 0x1afc1d1831f080e 0x1540e980848797 0x2b4165822100ba 0xe241be80a50156))) (q (q (w 0x19ec07286610b6e 0xc5418786bf0622 0x200429686e68e27 0x20041fe87128dcf) (w 0x137c47f882c8e6b 0x166c36386df10aa 0x14d436186b90e6a 0x1cd6400831f0a62)) (q (w 0x1b2c39a83cb0e25 0xe8c18f840d0dce 0x1afa1e5c80107fa 0xba42b883cb077e) (w 0x15c605680de8797 0xee0a4803b0559 0xf0a156c3b70bb1 0x1c4e1a586e7859a))))) (q (q (q (q (w 0x12aa39ac3cb05d2 0x8842d544ab8976 0x1b0423180ad05a6 0x1f0c116845506fa) (w 0xd643be8313061e 0x103c25583510a3a 0xe8c29887350822 0x8b640082e90622)) (q (w 0x1b04212835d1029 0x21442708119085e 0x6fc027815102a6 0x8b2169c6c70d46) (w 0x16544d842ad855a 0x1a8c2308674861f 0x170c23c82850f9a 0x1b2c3d782b50142))) (q (q (w 0x19ec1bd8295061e 0xe641cb83890a62 0xe8c18886c9045a 0xf2c17483c3063e) (w 0x14ac35d430f855a 0x1af420383cd0d96 0xe8c18f867b061e 0xab435f822d0622)) (q (w 0xe403680dc845b 0x17406840dd8fb6 0x29405582d1055b 0xe6c1c480dd06fa) (w 0x39433083410efa 0xff417483110cf6 0xe8c18f822d081a 0x104420780ae81bb)))) (q (q (q (w 0x2be18880dd0d7e 0x137a06ec73b0ad9 0x1b2c36f89cb0d26 0x1df41da831301ba) (w 0xc4418f8411076e 0x1b0c05786c705d2 0x3761e586c9045a 0x1c4a116c1870899)) (q (w 0xf2c05782e901ba 0x374207871281bb 0x20041e582e9015e 0x37624a842c815f) (w 0xb461f883f70ef9 0x1bd2187c0a50cc9 0x94c18d43118b36 0x23a436542538a5a))) (q (q (w 0xd061e287788637 0xe12129c59104a5 0x8ca104c5210412 0x1dbc363423383be) (w 0xe5e14387fa86bb 0x2812127c461049d 0xf3c19084070746 0x11e42a884cf120e)) (q (w 0xe6e3d1857c8733 0xc842bc83050569 0x101405d4305879e 0xadc15d83cb804e) (w 0x13dc18287a1008e 0x1b0445183990862 0x15e21ccc3ab0f9a 0x11c25a82bb07fe)))))) (q (q (q (q (q (w 0xc142fa87a10c96 0x228c401843109ee 0xf361d587cd0d82 0xad415d80210549) (w 0xf3c1908406880b 0x15641398756881f 0x14e43968743044a 0x104602a88fc84e7)) (q (w 0xda440b88550ed9 0x12e25384210096 0xfe4055825f11a1 0x1b1a1b4c0e50cc2) (w 0x16141d685950f72 0x1b2412f852d1392 0xff41c4442f91d2 0xd8a217c369085e))) (q (q (w 0x35c1d1840f1452 0x904289878b00ce 0xdfc3be835101c6 0x10bc365801d13b6) (w 0xdf401a82a90cf6 0xaa615589b280cf 0x10da187c0ab061d 0x77c0cf442f8302)) (q (w 0x2543ad8203040e 0x62a0cfc2730792 0xaba0c5c6170c12 0x95c09a81370f8e) (w 0x3944e1413593ea 0x12ee06286248957 0x272c3eb804b11b1 0x1b0c36386df0666)))) (q (q (q (w 0x1b4045404b8f16 0x16ae3b786c88adb 0x1f9c2f5460984e6 0x1bd62a4893c8ceb) (w 0x27122cac5950c41 0x118c08246218156 0xbc41484105884a 0x94403540198032)) (q (w 0x1094237406b8bd6 0x54408c845908be 0x16cc15b84d5052a 0xc32178c051028a) (w 0xc360a884db0232 0x11663ab846b0af1 0x17c200bc01705f1 0xdf4290829502ea))) (q (q (w 0x1be20bac0ad06fe 0x16432842f980b2 0x11ae02c86fa86ff 0x193a2f8c5291319) (w 0xaac095464f81da 0x3e434c412b8a66 0x1a661ac87b081f3 0x14a4089828f0885)) (q (w 0x1c4e02c86f6851f 0x14a4130810f0499 0x98600c8442849b 0x2c239ac0590d51) (w 0x92a058c3550752 0x1e062ae8769844a 0x124421688dd0efd 0x7c40f380ec8f0b))))) (q (q (q (q (w 0x79e0f685290226 0x3cc07b86910cf5 0x1a462d185cc83e3 0x206c351478f808e) (w 0xae436084d5146e 0x230c012802712f6 0x1e7625281f700b2 0xa1c268818b0ab5)) (q (w 0x62e25682b70572 0x1a8c40784d31035 0x117c05b82390232 0x147409d895902be) (w 0x2b41bc852106a2 0x129429a83fd099e 0x1e7405d40b7878a 0x78209dc4cf0dbe))) (q (q (w 0xcb415883710b52 0x2c20afc299053e 0x89411489cb07b2 0x1641998229847a) (w 0x8a214cc80f0906 0xa6415c80b90f72 0x203c29d84830aba 0x16c431a80590582)) (q (w 0x702114c5af0bfe 0x11440268749141e 0x12a415c80a109be 0x1cc411482c30646) (w 0x8a62d785ef0b62 0x1a3c3d782dd0c65 0xb060d087568533 0x3e21ecc0c501c1)))) (q (q (q (w 0x165c12e44a9905e 0xb862a482e084bb 0x1a122f7c0ad0ea9 0x14c42e1463387f6) (w 0x15c612b85708b87 0xb8a342c0f90e15 0xc540da42e38516 0xc5629a857e836b)) (q (w 0x1f722bfc1451029 0x13c627884570346 0x1062347c3b70f91 0x1ecc22b470b8b2e) (w 0x193a398c52b0b0e 0xe342ae47498012 0x2642d8453b8a76 0xcac11747558176))) (q (q (w 0x1d5402385b0845f 0x1e8e3f881f28f3b 0x1ec611382250405 0x13c23d9c05f01a9) (w 0x14c4089810905ce 0x1184216872b084a 0x14d436a47c78a52 0x1ac618186b08fcf)) (q (w 0xc0618082ff0ead 0x159a1f9c3f30ea5 0x13143dd47538fd2 0x108434884ec898b) (w 0x31c1db83a08d23 0x1eee07286708743 0x24d4162800507a1 0x128a1e8c4250b9e))))))) (q (q (q (q (q (q (w 0x14c41f8838506f2 0x1ce420644a386b2 0x78c3c947399256 0x18562d886148f27) (w 0x10ce24384331349 0x6423f4c5eb11b5 0x133c21387ab0746 0xf7c364859d0516)) (q (w 0x243435f41918d92 0x6bc06441918322 0x1a0402e805f0cca 0x34c00e8455126a) (w 0x198430a841f01ae 0x1f2c21883230746 0x1f3440c892b1346 0x133c0a2867b08de))) (q (q (w 0x13bc298805908f6 0x1b0c40084270322 0x3241ab81908193 0x13be28587528323) (w 0x1b9a340c2f30785 0x122c40746e7858a 0x1eba3a9c6470586 0x3c23c0c5390f02)) (q (w 0x3c609b85330cf6 0x28940f0818112cd 0x11ec1a98849109e 0x37209bc28b0a72) (w 0x2b41f486050a1a 0xa5402882b7050a 0x1184351867b09d2 0x44439540dd8d82)))) (q (q (q (w 0xd6c2498665022a 0x128c1bc877d0a16 0x1094230812b049e 0x209a088c757078a) (w 0x1e1406089ed0712 0x111c292855f0efe 0x1094230812b099e 0x44436441158d82)) (q (w 0x1b0406e8453022a 0xd0422c40dd894a 0xa5414381b9037a 0x1f9444885bb09b2) (w 0x14435f83890666 0xf1405681a48223 0x1b243ad87570482 0x374363811100fa))) (q (q (w 0x1b2c02c86bd094a 0x5a06ec0f10d46 0x203c3be8479077a 0xc7c19182390716) (w 0x14343e580a1050a 0x117c1f48295054e 0x1af435184250a66 0x203c11c401787fa)) (q (w 0x4ae19184d7022b 0x11e41bc850b0885 0x16cc26c8295050a 0x53c07d812b0572) (w 0xf1400b81191036 0x1094088875707fa 0x1b0435086a300a2 0x134405040178d7a))))) (q (q (q (q (w 0x8e405b880f052a 0x1af435085390d46 0x3c406e8017095a 0x2de1fe86cb00b2) (w 0x39a095c36104e5 0xa5415885cb05a6 0x2f4058818b0586 0x90405683e701be)) (q (w 0xff409d80b70e5a 0x12b4350853900a2 0x1b1c351801705e2 0x1af406e853303ee) (w 0x5e07886cb00b2 0x1f9413982950681 0x5c35f8389075a 0x1b2c02c86bd0d46))) (q (q (w 0x181a00bc6c701e2 0x46420381830baa 0x12b414a845f0682 0xe2408883330fca) (w 0x5c364807d0d7e 0x14421285330d8e 0x1af436080dd0d46 0x5e07886cb00b2)) (q (w 0x1b242ea83010ea5 0x5ec143877f0202 0x54405082b701f6 0x115408c8295029e) (w 0x5c267846108ae 0x1b0421280dd00a2 0x3c435186cb0a66 0x100c03d833a802f)))) (q (q (q (w 0x9c01480bb02a2 0x1844311839b054a 0x185c30d85f30ca6 0x24141a687cb05fa) (w 0x21b429c828b00a2 0x1f0a058c191088e 0x184424682a50796 0x228c30b861b0c8a)) (q (w 0x1afa05bc45d05fa 0x1443e580b700fa 0x2c436487cd1032 0x1a8c00b84270322) (w 0x1b2c223805901e2 0x132c1bb841a802f 0x28435f83e50b2e 0x200436382950fca))) (q (q (w 0x2c607886a3002e 0xf942cb80ad0995 0x1de205bc0171002 0x2c405b838907f2) (w 0x5c2ca80171002 0x2de2b7854e8163 0x200400b83f90161 0x156200bc01704ce)) (q (w 0x2c61d7840705ba 0x5d206ec59b041d 0xacc06e86df0712 0x15c406283ad0d92) (w 0xff40fb867b0a6a 0x3c600b86c304ae 0xeb44c2835d0d91 0x200407883c505a2)))))) (q (q (q (q (q (w 0x1b415788be81e3 0x1af405680e300e6 0xf1419a866100b2 0x5c0788409081a) (w 0x20f2078c25707fa 0x5c071838900ce 0x2b429a825707fa 0xccc30486c680cf)) (q (w 0xfe416884070d96 0x4064008067078a 0x100400b89e10d85 0xc52088c0f10202) (w 0x208425384f70712 0x2b403383f90d96 0x95c1fe81110d7a 0x40420080170d86))) (q (q (w 0xeb42d540f181e2 0x1b1c400806705a2 0x19d2033c10101e2 0x19ec0428087015e) (w 0x3c614385b2810f 0x7240a881190469 0x1a8c0288277036e 0x19ec12b81f5015a)) (q (w 0x16435e86bf0b3e 0x964418410180ce 0x1afc25286df0d96 0x44600b810100ce) (w 0x1b2c4e582410ec1 0x1b242288119141a 0x1b1c03386bf00fa 0x5c36181011002)))) (q (q (q (w 0x1ffc26f413b8222 0x1f4364813b02be 0x44436180670d7e 0x4ee00b81010d8e) (w 0x90412c875b0d95 0x1afc03e86c90276 0x1fa2088c11100ce 0x15fc330813b8c86)) (q (w 0x141c2a58a09014e 0xfb441485870996 0x1b2c12c859705c2 0x874351846d0066) (w 0x20041ab86c10222 0x1f436486c30cf6 0x40436380670d7e 0x8842c64017802e))) (q (q (w 0xce2cd80170cf6 0x1ae430d85c1033d 0x19e13983c9002e 0x19a053c32b01e1) (w 0x19e1d68273079e 0x2564280844d1149 0x14e400b86b906d6 0x15640c38067030e)) (q (w 0xeb4033c5390aba 0x2dc36580330d92 0x16dc30040338d7e 0x15bc33d85510b42) (w 0xf1c15240b78d7e 0x129c3f2805101e3 0x23dc46c85d10c22 0x103c02c81910d72))))) (q (q (q (q (w 0x5c19984070792 0x6144784101814e 0x12b43b681bd0cba 0x1004015887f095e) (w 0x4041d183ab074a 0x1ae405b86c90a4a 0xccc00b81910d82 0x1afc35180330d8e)) (q (w 0x47c0248182816f 0x5c35c85d10b52 0x150412182328093 0x5c11080b68203) (w 0xf3c3ce8606816f 0xccc05b8985081a 0x1afc01986c70d72 0x6e440d40b7802e))) (q (q (w 0x5c35c88fb0c9a 0x193405987b08223 0x1ae429d81110236 0xccc1d68407081a) (w 0xf6c2034111802e 0x57c18187e482bf 0xeb420380590222 0x120c32e41118666)) (q (w 0x1a84199811102bf 0x2dc36588e90d92 0x1afc01986c71002 0x48441140338d46) (w 0x44604a879b016f 0x1ae41d682450f01 0x19c35f4175802e 0x11544b7843a80cf)))) (q (q (q (w 0x129436f8531084a 0x15ec27c83968317 0x14940c588d9033f 0xccc364878b084e) (w 0x2e444841a58d8e 0xccc20687cd03c3 0x67c02541f58d8e 0x7d40d284630dbe)) (q (w 0x103c01980170d72 0x67e23c80670d7e 0x61428088a50e71 0x1ae436082e30f86) (w 0x26a0fac4cf002e 0x15ec252859b03aa 0x133c364803309f2 0x19c0cf81f5084e))) (q (q (w 0x26e35f840f0f16 0xe5c2f9863f0911 0x133c0fa84270136 0x1afc3c5840f033e) (w 0x113c514409b80ce 0x81c0948a28833f 0x157c21d841f033e 0xe0c14284670a4a)) (q (w 0x1ae43e183630d82 0x133c3648033002e 0xad4195888e833f 0x112443786c283eb) (w 0x7d43608119052a 0x15ec0128a291256 0x140427c82010406 0x1afc3c5840f033e)))))))) (q (q (q (q (q (q (w 0x26c03380170d72 0x8040ee8698833f 0x126c15381190efa 0x14940d2845508ae) (w 0x1b04298842508c6 0x136449584a50dbe 0x26c0cf86c70666 0x5c35c80670d92)) (q (w 0x19e35f840f0066 0x17b444880790381 0x285424785df050e 0x15dc2dd84d902fe) (w 0xccc20684070792 0x182c2064079881e 0xe0c23387b7063e 0x1b1c2cd86bf0d82))) (q (q (w 0x1fe204dc0330d92 0x26c49582e3030a 0x904019814500f2 0x5c35c82450486) (w 0x19e03386bf02ea 0x12441e681650731 0x133c1d686c908f2 0xe8c1d686c9140a)) (q (w 0x185203cc6bf00ce 0x13b404dc4f7060a 0x841b281450f1e 0x1b1c19987ed1122) (w 0x5d635f803300f2 0x1b0423487cd088e 0x5fc247419f80f2 0x137c42a84d9048a)))) (q (q (q (w 0x118c0fac6df0096 0xeb41d5819f084e 0x5c35c803300ce 0x1afc03c86c70666) (w 0x1ae422381f4833f 0x7d63638333002e 0x123c0c5817f0b75 0x109c363833308f2)) (q (w 0x91412186c90a4a 0x1df2107c0170d72 0x62c22a849b054e 0x1ea410784d9094a) (w 0x1b2429286c70666 0x7d436184250a62 0x32c069418b884e 0x115c15380230efa))) (q (q (w 0x236424d84a508aa 0x4140c587d7034a 0x7d43618531084a 0x1b241d283ab084e) (w 0xcc03383a3075a 0x1afc03c86c70666 0x111c4544023833e 0x5c35c804b0fae)) (q (w 0x20b40ba404b8d8e 0x840258243048a 0x1b043e687ed1122 0x1e436383330046) (w 0xd9403383ab074a 0x200435f80170d72 0x1b2c3bb80328047 0x1992025c6c70046))))) (q (q (q (q (w 0x8c18d40678b4a 0x19a03cc0590d7a 0x74c2088067861e 0xda418f866104be) (w 0x3641fc840701ca 0x1afc03c86c9075a 0x1af401186cb0066 0x15cc36440cb80b2)) (q (w 0x49a082c6bf00f2 0x100c03c86c9075a 0x49e35f80cb020a 0xf1402c80670d79) (w 0x63406a40678196 0x2bc04380710326 0x154085841100ba 0x11e423d86c100ce))) (q (q (w 0x4141b4825f024e 0x19ec34f866103a6 0xeb401186cb0066 0x16435e80790d92) (w 0x2002011c04b0d7e 0x8a019c02305ee 0x200401183e70f92 0x19e39f80228097)) (q (w 0x1e6011859f0fdd 0x17d431683d50255 0x8c1fe8059050e 0xae403c86c90d62) (w 0xe2c02680670576 0xd241a185d90cc2 0x153c011804b063e 0x12c1df80228097)))) (q (q (q (w 0x75419284f280cf 0x16343d7822108f2 0x167c33d80670d92 0xe8c2a780170046) (w 0x8a025c04b015e 0x189c11040678e9e 0x1cbc13b82750a96 0x1ec411e407984be)) (q (w 0xd84024855d0bf6 0x1ae4064815f0b66 0x21e02586c7002e 0x19e05780670d95) (w 0x19c209867b00f1 0x1b2c400852d0046 0xb3437a4067802e 0x16bc2ff823c815f))) (q (q (w 0x8a2065c29f0193 0x5c35c87330252 0x120c065804b0d8e 0xe8c2ae85590f62) (w 0x221c36180670832 0x14b400b86b90d8e 0x1b2c011880107ca 0x118c00140cb8096)) (q (w 0x1cc422f85870e76 0x109429684c3054e 0xf94033870a8007 0x19e01186cb1002) (w 0xedc3be80030195 0x221c40686c1077a 0x20042cb852d07ca 0x5c35c86cb0046)))))) (q (q (q (q (q (w 0x12c36380670746 0x11e414581688007 0xefc13685690d82 0x163c01982410362) (w 0x19ec00186c90cda 0x1b2c01180170d72 0x97c36540039002 0xd1401a80748067)) (q (w 0xef438e841901c6 0x15241c283170efa 0xcc2c285870a32 0x2004296802307ca) (w 0x165c00180970d96 0xe9a001c0230d96 0x285c1208171132a 0x1ae400186c70046))) (q (q (w 0x9ea019c04b002e 0x14c422a845f02b2 0x129436f81b705a6 0xd1426c84e10cc2) (w 0xf9c3d48419063e 0x16740b8875f08f2 0x8c3648801077e 0x19e02586c70006)) (q (w 0x51423181370d81 0x1d6001804b0d8e 0x206c51484d3101d 0x46403a86a305e2) (w 0xe1428e845508be 0x12b425280970132 0x1b1c00b86b90a62 0x32e00180670096)))) (q (q (q (w 0x21c26883610f5d 0x1294223853905e2 0xc02586c70a62 0x1d444286c081ab) (w 0x32c06a86a3026e 0x1294033804b0d8e 0x8c1f380030a62 0x64409b40759002)) (q (w 0x32e001804b0d8e 0x173c23c82fb0229 0x356231810b087a 0x12607380490b89) (w 0x1a8c028857f0176 0xdec04b851d01aa 0x19ec1be85670b86 0x14e40b9856f07fa))) (q (q (w 0x32c360853100b2 0x12c3638757078a 0xc03a80231002 0x133451840d580ce) (w 0x38c330807300e2 0x15bc28583730afe 0x12c3638003002e 0x4160a284250a62)) (q (w 0x21c05d83370091 0x140828385012e 0x904223853907fa 0x35406586c10a62) (w 0x1d5c1e2880100a2 0x1d6c011804b0d8e 0x126001806700ea 0x142c082857f0435))))) (q (q (w 0x124187838501c6 0x32c36085310482 0x12c3638757078a 0xc03a875b1002) (w 0x1e02024c0d500ce 0xbec11c80878752 0x12435184630b9e 0x14c406586c1084a)) (q (w 0x15bc1fe80591002 0x1d6c122853902e6 0x12c36387570046 0x1ae403a80670006) (w 0x49802e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1026920227353051177),(1,1474686),(4,119860593524869),(6,119860593524871),(8,119860593524883),(9,657604719426961424),(11,1499316),(12,1613965),(17,1835188),(21,69825297080375),(23,792725353370058887),(25,139100301410326),(29,9408924972111030304974),(30,7305658333200229924999),(33,62127104729095),(36,15503769780),(37,1974452),(44,87),(45,1819484489450373164),(51,13289029756),(52,12148088994),(53,797226204553945230),(55,8191282214715092287632),(60,77380661402823074659074210),(62,16980385975),(63,990891982036369462),(64,140202833838294),(67,572025878260211758),(68,515036255277526834930159779856),(72,139103321890985),(74,38386715538020300621275180),(77,314467601239778985910443999238),(78,572024230469156911),(79,139104396026076),(80,5369282601),(83,6510190633),(87,77380661402831324217852123),(88,563017030140936269),(91,463926290647719977),(95,47833453936695),(96,108312969494662),(100,33538997321734),(102,986387284843610244),(103,572019281995743291),(108,68725987065888),(109,120409275154574),(110,1139543209628090530),(116,67076786708530),(117,8781695141208258961583),(118,80273342496881),(119,4575224926977527496780),(120,54171963544409582441493172597920440328),(124,1966243),(127,160531650773029),(128,571990141984759834),(136,172882053839375285358594993460721800822825),(139,1026915284316102788),(150,10847144907794660253702),(151,74355727132373220223893654),(152,9335097462319832539309),(153,11611095185),(154,999908530965520534),(157,68010120971497629306437765),(158,5152341178370962201361577613508743),(159,15369429173),(160,819750800968704134),(161,981897982156013608),(163,4685981960860659916841),(164,1148550411634647238),(165,9335137992517187502287),(170,6375989316),(171,122604070346862),(173,9408979014206577090722),(176,17181425713),(177,990904079751446660),(182,567488191758975020),(184,16980476129),(185,563017031214809165),(187,102266259734690),(193,1315106069525348360),(218,63174011882691587900489890),(225,8389353540),(227,77380587606836832323780753),(228,132503634845858),(229,1085481871150817420),(237,139100570427539),(240,62128917086241),(243,1031425481885401201),(246,12349513892),(248,1876131),(260,74357129229051205103542439),(261,283758665985802284),(262,104465954087081),(264,1139536064882180192),(265,140204511650017),(266,101167217877125),(267,247726020005011495),(277,609133602681357536388281278505),(278,572017080288124983),(279,6510190624),(280,572025879736737840),(283,628949711360505988119847649435),(284,3542202753600629358668),(285,137451705688242),(292,30239321489415),(293,59927477829678),(294,1031429330310701218),(295,1085494519158989007),(297,9408979014206107541666),(298,68726725247027),(302,140202833731759),(304,9003074083391569952909),(305,140202632241302),(306,633901773564598946642433540258),(309,9076838537839242788999),(310,9445872502354197463202),(313,69827377741916),(316,74357830281905344559308966),(318,887298196832829572),(319,896305396087570564),(320,950348591616016516),(321,124804368744580),(324,2072739),(327,8707894651364148945029),(328,13691822212),(329,15302434948),(331,9003056068991047327908),(332,69827377602630),(333,1148517422460141730),(334,77380587606845631034327204),(336,1040457421158785193),(337,9445800442560935329997),(340,8523368657784918950023),(342,10335953029),(350,9003051565391419875492),(352,572025878461538351),(353,224306412503116),(355,923326993851793540),(356,67627347927078),(357,932334193106534532),(359,140200014946439),(362,138554573168860),(364,1144052852273717341),(365,9335178533710396661980),(369,6778748964),(370,1153060607593193636),(371,14027366532),(375,1099005867796832419),(378,572024780225306694),(380,16913186940),(384,69827377635407),(386,572024229395554372),(387,125906363785385),(389,1148553161084690594),(390,4990047236500343860770863308939272),(392,1139543212245262498),(396,15436669071),(403,436900846203306001),(408,68725651497020),(418,1013429776953016465),(422,8389435483),(423,62125158744081),(425,572025879736918108),(435,1000293939306824141793743487026),(437,68725986926624),(438,37783101318059662709833774),(439,508950742586228783),(440,414374051772399622),(442,463901001410486280),(444,999917328870719671),(446,999917878962077846),(447,117657543164036),(457,123709890871443),(459,6510231629),(461,110621398517234025747955790),(462,932341889620869256),(464,1126023616800710866),(467,139103321964720),(474,1035947775090065607),(488,345768760463617653510376767523622930006184),(489,77380661402831873436385442),(491,1144032512986611838),(492,122058542899342),(493,4649007398023202455628),(495,16980385901),(500,118209782366374),(505,140202430939286),(514,12027736550504988786756),(519,69825498677327),(522,140754468831325),(526,1153045214430691535),(529,222108194734179),(534,9003096605238333579460),(535,486444289657118765),(537,572025878931587117),(543,1062977070777794724),(546,131401304367238),(550,571991791386419244),(558,6778658893),(562,828761845627920481),(565,17047404670),(568,56631426015279),(569,218257219313714),(570,68727664812092),(571,508950742452011053),(588,1153060609002799277),(592,1080994217999302828),(596,139103590449315),(597,6509740049),(603,1139534415615606964),(605,855785095143055505),(607,5192928280801130306443336580513926),(608,1044962114592628775),(610,9408970012505484394658),(612,4685981958111276490793),(614,1144046262788145326),(622,224853819203623),(629,33853465129440271045066768),(630,1315106623106613288),(631,74357977846845786507894990),(632,40878649520431437027892218338399928488),(634,62129789829217),(638,274745968568901640),(648,631424986976148929156377723030),(649,12819202210),(650,999917878962077875),(669,68725852823612),(682,4648854256392002174998),(689,27203708975711765798461486),(690,1135026966690889852),(692,140754468831452),(694,936845489248239751),(697,68727060832288),(703,9003092097782495125521),(704,4612104896077579534380),(705,53329065590801),(707,1153061708313116862),(708,138553766936645),(710,140753663099042),(714,1148550411634589886),(721,3186694),(722,122058542596243),(723,3219462),(724,3252230),(726,213858904293420),(727,3317766),(728,3350534),(729,5369266217),(730,1085491217536819362),(732,572024229395554336),(733,62129789739056),(734,1130522268155822230),(735,572019280452378672),(736,26642669591),(737,8523395679932774629508),(740,3318049),(741,3350817),(744,3252517),(746,3350821),(749,283753167957860360),(750,3350823),(751,216057927548972),(752,9445872480910767833233),(753,217707194990636),(754,77380587606836831451463842),(755,222105241501740),(756,224854020571180),(757,102266460979345),(759,118209849516210),(760,8892375604550803300525),(762,216060075294796),(763,220458121805900),(764,633901773896662832675353378978),(766,1148550411634221218),(771,224306882388046),(774,62128782958640),(776,3252551),(777,6174761028),(778,459414446226857990),(780,218259904036963),(781,217709342736460),(782,224307217989731),(783,216060880781411),(784,9076798001593970188423),(786,855786196131135633),(788,3318109),(792,53331011706888),(793,1148536116372553878),(795,563009333827764284),(796,999893686149136534),(797,756685010740740136),(798,1026900988382969956),(800,1134987379439861884),(804,1143994578694602878),(806,33538997338156),(807,131951194325124),(808,963850593599782998),(811,819735405523927094),(812,1035908187637710950),(813,1008886589873487968),(828,101166882324642),(830,9003074085041039229132),(832,1135037413259452634),(833,3252233),(834,9445881515600564813974),(837,990905181410754600),(839,1085491220154376400),(840,463926291520094214),(841,17180385329),(842,6376087620),(843,1153060607929024717),(844,76473634987712128990503090),(845,314470621930798349222781698064),(847,62128917282833),(848,8389533773),(851,572008833883758630),(856,69827377619015),(861,1148553161084747938),(866,10773389486384564477990),(870,8389353532),(875,13429734148748914294845),(879,1080990366486749295),(880,139653278580805),(881,56631426146372),(882,563003834994483255),(883,138553499295951),(884,62125158727697),(885,9002826349666929926177),(886,132506252148898),(896,9224371956933029675195),(905,16107880560),(909,68727664902221),(911,88859811120683203371794438),(915,68726725271643),(916,9335183018066892357672),(918,69827377741886),(919,140204511772897),(922,14362673192),(923,56628540219439),(926,67624126308374),(928,141304357847136),(929,69827377725500),(930,60480052568134),(931,140204713083100),(932,8855419053362740609158),(933,68727060865121),(934,140204712886453),(936,9445881522749270032589),(937,123315045791168742289932332),(938,224853819129864),(939,69827377872990),(940,139104396026081),(941,69827377872958),(942,77380587498728999716487330),(945,999912929481638033),(946,62127776047141),(947,1139548161054572653),(948,59927612071982),(949,1153060609002873052),(950,3320765255823988736044),(951,16980517069),(952,5369266209),(953,314470926228518299657126166534),(954,1153060609606779061),(955,17114734761),(957,9003042556540749717573),(960,572025878327320622),(961,14429905077),(962,9335151512112766689501),(963,56631627382820),(964,16376070307),(965,69825498669118),(966,1139534415481462938),(967,2400265),(968,1153060609606820021),(969,7932928714644005372054),(970,139100570443957),(971,74357940935341591244529842),(972,4685981958108659130390),(973,33854018585810625662386222),(974,27447975968),(975,9445881522749001547998),(976,49483258363910),(977,9002826357370625532038),(978,604187283169807904525403889681),(979,1157564203730337832),(980,16980336855),(981,59380406648900),(982,74357940935341591244529847),(983,69827377856604),(984,33539064520726),(985,120957890150545),(986,16376062133),(988,62128917282848),(989,1134986279256858657),(990,1135030266232406171),(991,6510116881),(992,62128917299217),(994,17181302951),(995,596759038729724023150615118005),(996,1085491220154384592),(997,4698177577),(998,15302295621),(999,572024229395554366),(1000,8892402627796626964589),(1001,125356539945014),(1002,563017029805252677),(1004,9445881521099197178046),(1005,126457864577158),(1006,609138438975003871658447847592),(1007,105011884277870),(1008,6788973843355584536625),(1009,62128917102600),(1010,62128917102633),(1011,1112515566226948150),(1013,1144011620587798544),(1017,1062946280693858449),(1018,11275468809),(1019,140204511600855),(1022,609133602681357510002217107588),(1023,12752191537),(1024,1753268),(1025,7248601189),(1026,963849490866184201),(1027,1026940575633997924),(1028,14362787894),(1029,609139043474784617235405987911),(1030,563017031214735452),(1031,8389492827),(1032,936845491127328910),(1033,1153045214430683344),(1037,3221561382),(1038,123709890871459),(1039,7583875089),(1040,572024230469492830),(1045,9445881521099733999806),(1049,12349513765),(1050,28715308972093318854197292),(1051,38387490413869084560539692),(1052,60480052191239),(1053,1153060609002873019),(1055,1139548159779504309),(1059,1153045214162190541),(1060,563017031214735420),(1061,9076870067985173766183),(1063,563012082606833700),(1064,62126970511368),(1065,62126970707985),(1066,69826370822199),(1067,11215841098488869093385),(1069,9076843046387410583663),(1070,1153060609606951141),(1071,139104999973045),(1072,31888924573702),(1074,572025879736934494),(1076,124806919266468),(1078,8389435469),(1079,8892371100950437871782),(1081,62129655119889),(1083,572019282331623472),(1085,14765301893),(1092,9261364533069014925476),(1095,45634967666694),(1096,62128917086216),(1099,62128917159968),(1100,101167217287260),(1102,131399223705648),(1105,6510305348),(1106,34088551858209),(1109,12349472831),(1110,4685981958111746252841),(1112,981902380337037398),(1114,999917327528108167),(1115,140753663148177),(1117,33853944789827131569438764),(1119,1008928376751702166),(1120,33538326241321),(1123,140754468692149),(1125,33853944789827131569438781),(1126,999917878961684551),(1127,69827176046639),(1132,307043285955912527111399260236),(1133,936845489248256133),(1135,69825498669088),(1136,14429888659),(1138,1153045214564942038),(1140,17114833111),(1141,9408965508355497582782),(1142,1824027674583752780),(1143,140754603065566),(1144,3221561380),(1146,11073355817),(1147,1783495277937418316),(1149,33539064520742),(1153,6510329873),(1154,6778650665),(1155,37480832969667857997201452),(1156,9076807012641851195542),(1159,17181958320),(1163,563012082607079492),(1164,563009333223604268),(1166,14462706768234515324934),(1169,1135007168165814326),(1170,8154384215271867187340),(1171,17114734768),(1173,7248584796),(1174,972895731106496695),(1175,1794188),(1176,6778749019),(1180,26391030841377),(1185,69823657410009289765077124),(1186,792713258406576263),(1187,1144046262788169902),(1189,30239858483222),(1191,53331616104480),(1192,56628540153892),(1194,1135029716073300092),(1196,68727664689229),(1197,160535408943141),(1198,1153061154396143742),(1199,59380540940356),(1200,224853080997925),(1204,3800290518202480705580),(1205,55531578957860),(1209,5172623582532897679568312717508646),(1213,6778568712),(1216,130298906689604),(1219,1134999471584419880),(1223,62128917299292),(1229,37480832969667857997201445),(1230,161084493905996),(1233,7583858705),(1234,69827377856572),(1236,68725987065936),(1239,9445818456959444811921),(1244,9408852905719624155286),(1245,9335178535359664062669),(1246,9076798002144061571207),(1247,999917878962151559),(1253,572025879736934462),(1254,1153054011798724798),(1257,1139548161054613724),(1260,62129789337617),(1262,936861434247258248),(1263,1153054010859307213),(1266,83016819294246),(1267,1108005919353659542),(1270,1139543212245655772),(1274,100616656699542),(1279,459392453443903494),(1282,139104396083420),(1287,62127776063527),(1296,1008926177124515936),(1297,495452587550908438),(1298,572024230469533775),(1300,49483258306566),(1312,9076870068535266394247)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755655 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ae403ac245010d 0x2182043c003002e 0x289422884830252 0x16404382390d62) (w 0x5cc12182450eae 0x12436186df0eb6 0x8c1fe80170d72 0x19c29c804b0d8e)) (q (w 0x2fc35e40498006 0x5c35c8049052a 0x2d43d885e280cf 0x120c26882b90d06) (w 0xff411c880f0a76 0x1ae425684af0046 0x1cb402586c7002e 0xa54001829906ca))) (q (q (w 0x9ca033c0670092 0x12b425784830b02 0x21e02586c70006 0x21cc05fc0e70f39) (w 0x1db4065c5cb02fa 0x21c4d2880f0586 0x1ae425684af07fa 0x8c02586c7002e)) (q (w 0x12414a80030532 0x1ae403385770486 0x1d6a033c003002e 0xc00b86b900ea) (w 0x14442b407580ce 0xae424185df0bda 0x8e41808a250c1a 0x9143ab805900ea)))) (q (q (q (w 0x19c3ad81730486 0xff400b86b90a72 0x12c36380030046 0x1e32033c049052a) (w 0xaf41a2810b019a 0x1f3435186610a4a 0xad4050804d050a 0xf9c20c831f0572)) (q (w 0xa9c25b82ab052a 0x8c2ce88010092 0x1b22011c0670d92 0x15ec0ff80670066) (w 0x1b7c228844b09ee 0x12414a80230d86 0x5c35c804b0006 0x5e25d80d08007))) (q (q (w 0xdd2011c2130de5 0xce0db81d9100a 0x17c2024c2df0fa9 0x9da025c42508c2) (w 0x1643784067839e 0xfdc1f8880680eb 0xdc0da808c810f 0x1d2016c63d005a)) (q (w 0x201a01bc061010e 0x31c06185eb005a 0x18407083d901c6 0x17c289803700ba) (w 0x7ac11d402d8d1a 0x201c0bb863d0a9a 0xb4039807100da 0x18402f868d0a26))))) (q (q (q (q (w 0xccc4d4402d80ba 0x73c28983d8806f 0xbd441040758bd6 0x2be1f780ae810f) (w 0xe82066c5c111ed 0xfc407140d587c2 0x42e10c8002820b 0xa08ac2190f25)) (q (w 0x17e400141278f06 0x118424882648257 0x2b409a41378b36 0x56602c86ee826b) (w 0x251c266831d1021 0xc0c1ed415f82de 0x5be05582a882d3 0xfdc1c241758cae))) (q (q (w 0x4001418b854e 0xef41db80088003 0x6463de80d0831b 0x13820cfc3f90b85) (w 0x85c10341a58d26 0x9a407041b18406 0x4cc14d41b580e2 0xe4c13f4133836a)) (q (w 0x343a4418d831a 0xef41c983b7036b 0x6d600881b4839f 0x7ae1458833109d) (w 0x7d626183f50f3d 0x80c0d8848304a9 0x84e256836c841f 0x6d210bc2490b61)))) (q (q (q (w 0x18c210cc3b90782 0x1c0210dc65f0fea 0xaea114c35907e2 0x94411d42338fea) (w 0x23a439a423583ca 0x14b433b86ba84a3 0x2772132c6b304af 0xfe4132426783b2)) (q (w 0xfe405285a484cb 0x147c147426984be 0x14a408981f305e6 0x1ab406b80170442) (w 0x1940fb86770e96 0x1ad4134863b04be 0x5e35b826504a2 0xeb400b869f0cbd))) (q (q (w 0x1adc13282510d6a 0x38c01a88be802f 0x5c12f83f90156 0x88200bc6b707fa) (w 0x141c28d86250f46 0xe7404583130b16 0x1cc02e83d900ea 0x14b433b84ab0cbe)) (q (w 0x9a431d809707ea 0x7dc12f86330156 0xab422240358286 0x9a405580e10c76) (w 0x97c1f980c70b16 0x5c01a854907de 0xdba00bc6b70a5a 0x5c39a40359296)))))) (q (q (q (q (q (w 0x1960e48926802f 0x1cd4045c1270d49 0xde43544017802e 0x10640e78059062e) (w 0x5860b084de83ef 0x161c25281f7063e 0x165c41583ed0a32 0x133c35b852f04b2)) (q (w 0x5820fbc0170d56 0x165c12f8587094a 0x1adc00b86ab07da 0x146c0c481f282c3) (w 0x243c03c81770a0e 0x1aa41ec87f70a5a 0x73c02c825d063a 0x161c0b0831f0832))) (q (q (w 0x19dc0fb83ed04be 0x1adc00b86ab0b2e 0xf9412b4079899e 0x5c35580590d52) (w 0x5e03c86b30d6e 0x105424b87a90285 0x193203cc4cf0f4e 0x236c02b416191f6)) (q (w 0xc43ed41f7811a 0xc6402f8811010a 0xc643ed81f6810b 0xed428980da83ef) (w 0xc401c808d068e 0x86c0ec808503ee 0xc614a86770632 0x6dc071803903ed)))) (q (q (q (w 0xf1410d85bb0632 0x13dc2bd8241010e 0x1acc25382950896 0xc600b86af0062) (w 0x1ea40a1806101ad 0x101c1d183ad0d6a 0xf3c3d040398666 0xa1c02380390792)) (q (w 0x86c19982b50572 0xe600b80590d52 0xa6423a88cb0f5d 0xf3c1e48539075a) (w 0x14943c2809e810b 0x5c35680850d6a 0xffc1b840858d66 0x25ec15a80470656))) (q (q (w 0x5c1e780850516 0x21e19587a0810b 0x228c15a80470642 0x261a046c28b12f6) (w 0x12943e8407980f2 0x4dc35a87570f5e 0x118403c8407063e 0x764042808d0d5a)) (q (w 0x1aa415380390d66 0xc410d867700b2 0xe6a018c295002e 0xc841ff85f50c96) (w 0xcf41df87c88073 0x2674276407987c6 0xfe41e94085869a 0x36e1fb8142811b))))) (q (q (q (q (w 0x141c4444137872a 0x12bc46784de83ef 0x8862cd84988437 0x946024832d0575) (w 0xa086c10d0005 0x7bc00141038206 0x85610a800283df 0xa0f9c1f30005)) (q (w 0x149c00141ed83da 0x976294800284af 0xa10fc21f0005 0x78c0014107820e) (w 0x7960f2800283c7 0xa084c1090005 0x44c001410f821e 0x9963ca80028227))) (q (q (w 0xa134c85f0005 0x2384001428f90d2 0xaa62f08002854b 0xa156c6eb0005) (w 0x1d3400142af8f6a 0xaf617280028567 0xa166c7910005 0x20fc00142d18eea)) (q (w 0xb7e463800285a7 0xa170c8990005 0x56c00142e588ca 0xa86150800282b7) (w 0xa14dc29b0005 0x24400142f1860e 0xbce2da80028123 0xa034c0690005)))) (q (q (q (w 0x76c00141318262 0xbd63ae800283b7 0xa167c2cf0005 0x17c4001424d849a) (w 0x79e0f3800285ef 0xa09fc13f0005 0x12c00143078f8e 0x45608a80028097)) (q (w 0xa099c1330005 0x8d400141eb83d6 0x54e0df81528007 0x107420b83e11161) (w 0x8d61c383bf0b3a 0x167411a83870d2d 0x25c1f68684846b 0xc4e1848238861f))) (q (q (w 0xc5629c857b0e5a 0x39a034c68700d1 0x156c0c082170dd2 0x17dc1b682c30b8e) (w 0xec41d48539012a 0x28218bc243048a 0xc5c18dc3010d62 0xd0c1c38846862f)) (q (w 0x23941f583e11162 0xff418b86f70b3e 0xbe41d180690d52 0xec418a86cf046a) (w 0x8d417c83fd0752 0x1404239862e862f 0xc8615f895907aa 0x1d4c11e84290dc9))))))) (q (q (q (q (q (q (w 0x2642e085b10bf6 0xc541aa86130362 0x1aa436783fd0642 0x15743d7818700d2) (w 0x15ec3968309062e 0x113411a82f90a72 0x15743d781870d9e 0x8d417c8539062e)) (q (w 0x157411687ae864b 0x8d417c8539062e 0x1ac415c422d8d9e 0x223c3b943358602) (w 0x89c47d811f095a 0x15ec396809d0496 0xc941a98481045a 0x14e418b855d0f5e))) (q (q (w 0x1aa4367823505f2 0x6240f9422780d2 0x19434285070a36 0x14ac1f6872f121e) (w 0x23ec04b81210de6 0x1b3c34382230f62 0x11ac2cb80690d52 0x61c3268189844e)) (q (w 0x1a435486cf0236 0x92e08d864c845b 0x8b410380990191 0x6260c486cf030e) (w 0x14dc10081210045 0xbe40c4855904aa 0x1a435486cf046a 0x11aa011c22708d6)))) (q (q (q (w 0x8c1d182270102 0xc7403281ce8047 0x38c2c382630102 0x165c34383ed04be) (w 0x19604b822708d6 0x1bdc37882fb0075 0x16c424184870586 0xea41d886f30362)) (q (w 0x15742ad811f0242 0x8c032873d040e 0x1aa4367823505f2 0x8e113846b00d2) (w 0xd7c28185b10c39 0x22743ec403b9092 0x1bdc01d85370aa6 0x4840fc86f30bfa))) (q (q (w 0x6dc1208687023e 0x19642486c48077 0x724040c54b0475 0x173402285a28313) (w 0x62437b806502a2 0x8140ee84fb0ab6 0x1a1c13b81b70076 0x1aa4367823505f2)) (q (w 0x89c235859700d2 0x179a01dc0230482 0x12e437b85af0906 0x4840ce86f30fb2) (w 0x14dc29e8205023e 0xec2ae856109f6 0x1aa4367823505f2 0x89c235859700d2))))) (q (q (q (q (w 0x193201dc0230482 0x9dc0db82251182 0x8c12080690d52 0x674113846b0b2e) (w 0x322032c0230076 0x5440a680450302 0x89413b81b700ca 0x165c03486a90076)) (q (w 0x8c120822708d6 0x54403388048077 0x1a435484cf061e 0x6dc367803b03fe) (w 0x165c011824104ee 0x1bca01dc22708d6 0x1bdc019c5fd0066 0x1b3c34382770076))) (q (q (w 0x11ac2cb80690d52 0x8e0118241044e 0x142408c880b087d 0x3ec23c84df0572) (w 0xcdc2bf8151050a 0x13c428815310e6 0xee0a284cf037e 0x1160a8884b0571)) (q (w 0x78c12e88f503dd 0x9343ff80230216 0x1a1c08581eb0de2 0x13e011823505f2) (w 0xbe40f582f10de1 0x13c354821d046a 0x28c328404f8046 0xbcc37b40658152)))) (q (q (q (w 0x8e3438023009e 0x1c9c11288cf0ac5 0x1d6c4d28a2509b6 0x13e29c81730eae) (w 0x7ca033c1e503e5 0x9742cd885d0a36 0x17bc09a820880d3 0x2b429a821d13ea)) (q (w 0x206c35a40a387ce 0xbe438286db0146 0x1f440d86a48147 0x2a440d86aa8153) (w 0x874106812e8153 0x1bbc3688535015a 0x276433140c98d12 0x9dc0ea81d30db2))) (q (q (w 0x2a4064807d0b3a 0x6740d080a300b2 0x9040ca82450332 0x28e2cd858c80fb) (w 0xca054c7770ded 0x249c35486cf0d0e 0x202019c6f70152 0x1a1c49381c903d2)) (q (w 0xce01986f704b2 0x16c2040c50509dd 0x4340f940a98042 0x4be2b780168193) (w 0x16b447682c10f15 0x103c31f86451176 0x36a09ac5570916 0x129c27a40db87e2)))))) (q (q (q (q (q (w 0x14dc4e986ab0ece 0x219435a85251042 0x1dbc03c8728829b 0xcf43e4407985b6) (w 0x28a20a9c73507c6 0xe2c15d82b9053e 0xd0c1a481430fea 0xf9c3e44173863e)) (q (w 0x1d5c258815302e6 0x1acc39a80790d6a 0x27c3594079829a 0x8940c3813482e7) (w 0x11d41d687af0162 0x1ad2058c5390e5a 0x1e435580b1013e 0x5c213814d0d66))) (q (q (w 0x4d624d814280f3 0x5363b685810661 0x15f423c831f0349 0x167429b85690832) (w 0x5f42c0418993a6 0x2fa0ccc7af09c2 0x66416183370b96 0x9142568769101e)) (q (w 0x1ad439687570d42 0xf9c01583fd0312 0x14dc4e940bf8e6a 0x666396857d0d6a) (w 0x14dc29c89d30d69 0x2694241814c833b 0x62435a86a1029b 0x9140ce8579095a)))) (q (q (q (w 0xf9c12e80bf0332 0x1adc09f86a50056 0x2fe3598735025e 0x26ea0c4c05d01ad) (w 0x170c05580db0b7a 0x19dc15281890c76 0xeb435a80db8a4a 0x1f0401884070cbe)) (q (w 0x2fc35583890666 0x1e435786b30e6a 0x5a0ccc09f017f 0x1aa20cec4270162) (w 0x1ba0d2c05907ce 0x129422a845706ee 0xd2439687570482 0x5c2cf84170832))) (q (q (w 0x93c0d28531084a 0x67435580590d52 0x11840cc86b5099e 0x1be03c86af017e) (w 0xe5c28089e501c5 0x6b435288fb0eda 0x61c0ca80eb04b6 0xeb43d7853908ea)) (q (w 0x115c3ee8119002e 0x1a2a03cc13f084a 0xdb416b86b3049e 0x1d6c42a8245012a) (w 0x4fc3528079094a 0xf3c3d78475030e 0xeb400b85390792 0x14c403783c50d6a))))) (q (q (q (q (w 0x11e416b867c80f3 0x1acc19984d911b2 0x5c04f83c9079e 0x14942a8806f084e) (w 0x2fe03c8425094a 0x10f400d83890b85 0x14941e286770876 0xff403c806f084a)) (q (w 0x3ac10086a48333 0x13d40ee81770aee 0x1acc34c85450452 0x127424d84910286) (w 0x46400b819908f2 0x2fc22a8457054e 0x1bc33b80790a4a 0x274a03cc531084a))) (q (q (w 0x2fe24d81430a8a 0xa64027880f0625 0xd9403780bf0d6a 0x5c35984790d56) (w 0x1154153829500f2 0x5da05fc531084a 0x14c421280eb0f5a 0x35628d80d481d7)) (q (w 0x354291839f01c1 0x3ac0a081ab035a 0x1254249814306b2 0x1bc1e28677017e) (w 0xa9c52080790d56 0x14c4212845708aa 0xcdc01f8088817f 0x6b435982b5056e)))) (q (q (q (w 0x29040a084f10346 0x4fc22a829508ae 0xa1400c801b05ce 0x109405f843b087a) (w 0x4d200dc25d0a62 0xbd42b48545098e 0x19dc098859d13a6 0x6c03c86ab084a)) (q (w 0xa9c1e8403f84ba 0x302044c531049e 0x38c21d843d014a 0x13c15581b308f2) (w 0x109435983d1099a 0x12943ad82410a62 0x2262b780890d6a 0x2242cf89cd0831))) (q (q (w 0x1bc1e2875b0482 0x6c25280790d56 0xfc35a813f04ba 0x44c15e401b802e) (w 0x36c32f403f8b3a 0x1aac1c480310956 0xb54130403f807e 0x1e6089825d01ae)) (q (w 0x294055863b007e 0x25c00d8461084a 0x1ebc1d68314807f 0xd943268483101e) (w 0x77c29c809d0d42 0x4fc35281df029a 0x274037875b0612 0x1acc00b86a10a72)))))))) (q (q (q (q (q (q (q (w 0x17d2044c01b08c2 0x4b42eb861f01d2 0x2241008203004a 0x14e43ad809d0612) (w 0x111c03784270d42 0x5c00d84610d66 0xe22012c13f0d4a 0x44c2b489430b3a)) (q (w 0x19dc29281f30872 0x1ad401f806f078a 0x2422044c01b004a 0x22428d852105a6) (w 0xfc298806f078a 0x702012c0250d6a 0xdb414a82310086 0x120c1a88355070a))) (q (q (w 0xd6c03c82808087 0x10c28181dd046e 0x15bc2128677003a 0x97401f83c501be) (w 0x17b429882410aea 0x120c2f186190bbe 0x1ad40378577009e 0x91400d84610d66)) (q (w 0x4fc35280250486 0x16a42238427002e 0x1ad402784830bc6 0x15dc00d84610d66) (w 0x94121824500de 0x10e00b813f0d4a 0x167413b81a70bc9 0x19dc071825d0086)))) (q (q (q (w 0x1bc120803f078a 0x183c202403f804a 0x23642ef82870087 0x13d42dd836d02fe) (w 0x1aac19983c9079e 0x15dc1228243007e 0x5c09f86a5004a 0x111c00d84610d66)) (q (w 0x6e1b2806f084e 0x236414381e1045d 0xf241e784f506da 0x9635784a70666) (w 0x137c26c817f0bbd 0x8e41ea832d0c5a 0x1ad201fc4a706ca 0x21dc40781b7074e))) (q (q (w 0x107c12e843b08f2 0x133c23682b10896 0x9041c68613050a 0x129c03783910af6) (w 0x16ba03cc01b0d5e 0x179c30182471072 0x137c26c817f0bbe 0xfc1c8857b00f2)) (q (w 0x1bc01286ab094e 0x9600d86af084e 0x13640bf801f10c1 0xc8c30684510572) (w 0x129c03780250606 0x1aba012c01b0d5e 0x90c045403f819e 0x283c164403f807e))))) (q (q (q (q (w 0x129c19980898436 0x129c044408b8d5e 0xcb403c82388113 0x1abc1b2808905fe) (w 0xfc012808b0d56 0xad200dc06f0036 0x5ca012c2870656 0xa1c11c403f8036)) (q (w 0xe2c15c82bb0606 0xd0c1a481430fea 0xf140a987c9063e 0x6c359836500de) (w 0x1dc4117407987fa 0x61c45d82870656 0xf3c1d684750f5e 0x1aaa044c5390792))) (q (q (w 0xfc35a808900f2 0x6e03784270036 0xfe46781970591 0x6e39a801b002d) (w 0x1932037c11303e5 0x2643d88207024a 0xc844e5875280f3 0x8f40b588fb13fe)) (q (w 0x1e42d785b10bfe 0x4fc352844d0afa 0x14e42ae8187084e 0x5c00d83a30f5e) (w 0x1ad40a182fb00b2 0xff41df83bd076e 0xbb40c840898036 0x22941b5408b8032)))) (q (q (q (w 0x28a41b183710a02 0x1a9422680790f16 0x1ebc3a18187055e 0x6c1d1825d081e) (w 0x29600b80890d56 0x44c0f980310a29 0xa9409b89bf0c76 0x149402c86a90712)) (q (w 0xf040a180890d56 0x29435a801b0772 0xc62a380028037 0x1aaa021c5f50085) (w 0xccc35a82bd0b3a 0x5ec0c084e1134a 0x24ac21b83a301f6 0x6c356828b08fe))) (q (q (w 0xa401382048113 0x42c2d7897b0d4a 0x3fc0f685d30f1e 0x13fc07d801b0d5a) (w 0x1ab41458431086e 0x26a013c0890036 0xa2c1b284350f0e 0x13b2044c01b0d5a)) (q (w 0x84044842b0f1e 0x1aac1998891056a 0x11e423d86b502e2 0x6c356828b004e) (w 0x25841614017802e 0x121424382e31146 0x1ad41d687af081e 0x9e00d86ad0516)))))) (q (q (q (q (q (w 0x173415d80210b45 0x241c07f845d004a 0x13dc4c0856a8043 0x61c21740258a6e) (w 0x13dc01c84048113 0x17d440184310c1e 0x8204dc3ab120e 0x8645187ab081e)) (q (w 0xe8c04d80250609 0x95c45185510042 0xc1401c80428043 0x24ac27b83ab004b) (w 0xe645188030862 0x92010c1850041 0x1e1c171896b09ee 0x228c01c8021086a))) (q (q (w 0x6c356828b06ca 0x4bc35b8027002e 0xaec17e897a8043 0x167c1f389de804b) (w 0x8435580170d66 0x26bc18f8232804f 0x54c0a183dd0d1e 0x167c00d86ad0516)) (q (w 0x8435580170d66 0xbec0424017804e 0x1ad40a184850856 0xefc1db892b05c6) (w 0xa2c01380170746 0x84355801b0d5a 0x43c14e40178e6a 0x12a42898257093a)))) (q (q (q (w 0x8a00dc31104ee 0xa44254402180b2 0xa8c2b44027800e 0xa4201cc3e70776) (w 0x6e034801b0226 0x125c00481170579 0xb442a289ed0442 0x6d2021c59d0ad2)) (q (w 0xb442a280430072 0xe6048859d077e 0xf8c162814b0941 0xcfc0b14043831e) (w 0x63c02181130832 0x16741df8569057a 0x8401c83e3058a 0x7c014897a8073))) (q (q (w 0x1e94282803a803f 0x2a415a4043828a 0x2642d140858576 0x22e04580d68123) (w 0x1bf204dc109002d 0x6fc01d887308f6 0xfdc1f88a20814b 0x2fe0e881928153)) (q (w 0x257a03ec07d0139 0x34a060c4850092 0x150c3a840c38186 0x2ac0898656819f) (w 0xa5428a837d03e6 0x35612e80b90572 0x2e406a87d30575 0x103420383c5054a))))) (q (q (q (q (w 0x35602c86cf0666 0x1f9438f80290305 0xa844ad801700a2 0x101414287d30516) (w 0x1b542ea85dd0c22 0x12b425386070c36 0x16419984f509c2 0x11b2014c3a50756)) (q (w 0x10ec084811302ea 0x145c14287d303ee 0x36e12b856b0a32 0x133c06d84790051) (w 0xa61d180590d9e 0x11c05c894f0f41 0x1fc15280291122 0xeb41d583a51246))) (q (q (w 0xff41c480d50746 0x1e72014c0590d9e 0xb5c16184eb00f6 0x19641ba82910386) (w 0xbf414a829310de 0x193c02885b3056e 0x3d4142801701da 0xa42023c3fd04fa)) (q (w 0x1fe12e827d05de 0x190402383e90cfd 0x193c03f84670072 0xa4c13e80f501ee) (w 0xbb4502404786fe 0x193c34e8491004e 0x22a03fc27d0526 0x1fc2a880198032)))) (q (q (q (w 0x87c00b4047808e 0x22e144864080ff 0x35629683f90ff9 0x26fa045c00f0115) (w 0x2b403240db87ee 0x2a61f380a880cb 0x7d2056c52d015d 0x20740c640af8a56)) (q (w 0x3a61a3826681bf 0x232075c5250f09 0x66c01f408d8a5a 0x3de2578212807f) (w 0x5a07fc1cd002d 0x71400b41038206 0x45e0e980168213 0x5a092c1d5002d))) (q (q (w 0x87400b412d88ce 0x4c60eb8016825f 0x5a09ac15d002d 0x14c00b405580aa) (w 0x41e083801680a7 0x50200bc139002d 0x5142374137828a 0x15e0a280568273)) (q (w 0x15fa00dc0270035 0x133c0214027899e 0x1fc092827a8087 0x193c0a1c59b0283) (w 0x51632080590002 0x19040a280390cb5 0xb1c2cd801a828b 0x51432786410116))))))) (q (q (q (q (q (q (w 0xf1405880a88037 0x254407d81f28117 0x192404580810a2a 0xb1c13f80ed01aa) (w 0x20632c801b0596 0x9fc040892d0cad 0x1ebc32440818502 0x125420c808d0746)) (q (w 0x3ec221847909ce 0xe244a883e70b3e 0x11c141865704ba 0x1964213812d0102) (w 0x206327801b08c2 0xde41fc808b0c91 0xa0413f80ed0102 0x20600d8427058e))) (q (q (w 0x254407d825d0881 0xe22045c0470506 0x1941bc838107ce 0x9fc04586570a6a) (w 0x19604083650502 0x6bc09b815706f1 0x116c22a8649094a 0x193c14181490a62)) (q (w 0x204140827f0036 0x22c03286588117 0x97404d844080cb 0x11c14180650117) (w 0x4b404540658102 0x277c1d181628103 0x1e04045c8b702f2 0x1924122824312d2)))) (q (q (q (w 0x167c00d8447097e 0x23612083e70c9e 0x16bc3c0808b0bcd 0x165432482450486) (w 0x193c2cf808d0cb2 0x7ec04c80970036 0x22e12080bb07ce 0x23612f8595097d)) (q (w 0xc5440781870d99 0x12cc2d789590bce 0x77c28083fd06ca 0x6c10084fb0af6) (w 0x12d40b287528153 0x256430a865512f6 0x1a9c18480a90b62 0x140404686490af6))) (q (q (w 0xf9c2cf820109f6 0x3b405d80970132 0x22c1b2801b0c9e 0x2664bd863c811b) (w 0x117c22b829508c2 0x2a6141864f0a62 0x48422480810131 0x1d6c25280a90cb2)) (q (w 0x6c14180470c9e 0x22e04681190116 0x20431e828b0d21 0x11c32781210252) (w 0x23ba023c08d0506 0xf9402386590972 0x193c04586490b26 0xa0407a8114808f))))) (q (q (q (q (w 0x195c29a83e7070a 0x7c431e4047808e 0x11c14a827f12f6 0x9ea023c0bb012e) (w 0x4c098859f00fe 0x193c0238051009a 0x1bb407981ec8027 0xdc2040c64f008f)) (q (w 0x1ec1d18151023e 0x9418f84eb0f92 0xa2c436834d120a 0x192045c05107fa) (w 0x22c31e808d83e2 0x4c00d864f01da 0x204085865700fe 0x234000401387ce))) (q (q (w 0x1fc009865b06ca 0xeb4170863c8103 0x20400d80130cb6 0x9743c480648027) (w 0x4e1bf80810026 0x6e28d85070191 0x1612032c07101c1 0x18e2040c587098a)) (q (w 0xfdc3b1408b87ce 0x2660298944811b 0x11c441a40a980be 0x20dc2bd87450eae) (w 0x562058c5390842 0x14b418540c991d2 0x1e1c371899a81ab 0x1daa070c4211006)))) (q (q (q (w 0x2400940eb81d6 0x1b62004c011001a 0x11da006c6d10052 0x228c070401182fa) (w 0x233431840298516 0x12ac02683c5012e 0xc644dc404d9206 0xf9428880e30a32)) (q (w 0xa6a070c0ab0a5a 0x97c13880ff0212 0x129447540ed80fe 0x3d604b851081e7) (w 0x10f408ac51f03e5 0x2c009412984ba 0x22003c00f000e 0x94c29280ad019e))) (q (q (w 0xd2a005c0f90b22 0x23c1ce819305d6 0x8643a3400f80be 0x23e2c880af0a4a) (w 0x3b2056c09b03d9 0x1fc05640af800e 0x14c055803c815b 0x5b200bc2ab002e)) (q (w 0x6e42dd40118022 0x288c12080f2807b 0x2067c121040e 0x32405783650016) (w 0x14b407a80ce8017 0x3b6090881a819f 0x3ce38283890455 0x97c36d80cf0a32)))))) (q (q (q (q (q (w 0x1c5c057852d024e 0x15bc00589550016 0x2bc04780008017 0x23e064800b06ca) (w 0x3cc0cf852100dd 0x97429680070712 0x23c382800107f2 0x2e05783650016)) (q (w 0x5a2047c1270019 0x4435087e50d9a 0x101c059820f006a 0x23c1b283ad0ade) (w 0xccc057800b0ae6 0x70c3bd880e8023 0x23e09386d0806b 0x26f2064c87b03e5))) (q (q (w 0x1bf2079c64f0712 0x7cc1d18113101a 0x146c29b80f30192 0x33c15285070a32) (w 0x1bfc047852d04be 0x33e008800b015e 0x35c13789250369 0x4340318215125e)) (q (w 0x18c038829a80c7 0xba42f5890f11b6 0x31c06286e70786 0x29433481330312) (w 0x2bc0038389033e 0x4406785510a5a 0x1f4a005c3f90016 0x202008c8530076)))) (q (q (q (w 0x3b438b406384be 0x4c00d829a8103 0x243c07085870352 0x165c15287f704be) (w 0x29600583e5000e 0x1302067c1e50f2d 0x206c05084df0272 0x2860df83370076)) (q (w 0x193c15580ab1371 0xa943fb85190036 0x14b42cb806380c6 0x1c00580a507ca) (w 0x43c24e87f28017 0x1cdc0bd8160814b 0x4841ba895112e6 0x24bc34040d780a2))) (q (q (w 0x44c02e81890886 0x35c38a8425033e 0xeb4026866f0032 0x97c47486d90e42) (w 0xe2412e83f9024e 0x2bc00387030002 0x136005852d06ca 0x243a06bc2490b5d)) (q (w 0x3860288375036e 0x1d0407080630e29 0xff41f281270db2 0x1c296800b009a) (w 0x79c000400b815e 0x164377810b059e 0x2bc02c800b0d9e 0x56c1fd8218809b))))) (q (q (q (q (w 0x2cc51140638566 0x6e40de891909a6 0xbe41d6857301da 0x1c379800100c6) (w 0x13402c800b0dde 0x47c0a740e1815e 0xf6c01a861501f6 0x1f9435080370606)) (q (w 0x109403182f900a2 0x384223800104ba 0x1c2b786ef009a 0x8400580af00b2) (w 0x2e00587130016 0x24405a85cd0305 0xcc00380d4806f 0xce00584cf00b2))) (q (q (w 0x1362ae81870ab1 0x14e02980550c9d 0x2201ec4af0079 0x16641f389df0296) (w 0x18e1d6872080ab 0x9da048c3ad0e2d 0x2fc0bb40af84b6 0x15c0688015018a)) (q (w 0x184249856d0396 0x1c0ec80e9068e 0x15e0038176802b 0xaa205ac0070a25) (w 0x1c2f540bf800e 0x386003812a81ab 0x9b2074c0070cf1 0x1c0e340ed800e)))) (q (q (q (w 0x3d600385c281e7 0xc42035c00700d5 0x1c06e40f9800e 0x1d6003807481bb) (w 0x22a051c0070145 0x1c09d408b800e 0x3fc05a8274800f 0xfc0a8410b84f6)) (q (w 0x19402b403f823a 0x3fe07f805680cb 0x43625683cf0af1 0x272021c3370085) (w 0x188204ec1b90bb6 0x14c43f3411d87ee 0x4c611a86f88257 0x18d207fc10901fd))) (q (q (w 0x8e41ea832d010a 0x152042c1550d2a 0xcc38c40558f52 0x4ce01986dc8213) (w 0x1c8a09dc0330e49 0xcc23541458066 0x1ac418082b48293 0x1e6406684c88297)) (q (w 0x54e298818a819b 0x81c101811b00b5 0x55603f810a80b7 0x1a6a0abc2dd1175) (w 0x25441ba803f02f6 0x16ca0adc0510242 0x13445d82dd0092 0xf24024c5390f5e))))))))) (q (q (q (q (q (q (q (w 0x576028833504e6 0x2362094c4910251 0x129c26483cf07fe 0x4b404d812882c3) (w 0x10341e481568253 0x15a0abc5b90812 0x166c41d810f015e 0x2d2057c06901f2)) (q (w 0x494138828f05ee 0x3e6096809b00fe 0x17043d088f7064d 0x253a096c2490b06) (w 0x58e3ce860706c2 0x24048853113cd 0x5405580db02b6 0x1eec0c480130712))) (q (q (w 0xbe4152816301ca 0xeb41d184cf07fa 0x58e07c83a3013e 0x103412483cf010d) (w 0x192043c8df0812 0x2d41f880c7019e 0x14c4127804b0012 0x540ad8717084a)) (q (w 0xbe404380e50f76 0x3e40b184cf04ba 0x256428088a480cb 0x55c3c587cf1176) (w 0x11d402687af089a 0x133c21380650a72 0xb62032c0af02c6 0x132043c3a3013e)))) (q (q (q (w 0x16c416187530722 0x1034124836b05fe 0xa5c0f9409f81b2 0x97424a895d09ca) (w 0x31e01984cf0fd6 0x6406381150885 0x2200cc3fd04ba 0x23400a806d020a)) (q (w 0x11ac15283d70026 0x640878113016a 0x2b404f80e50ce6 0x21c26784270e4a) (w 0x254408440158066 0x1a42cd80fb01d6 0x5603280150252 0x1b6c491815d01f1))) (q (q (w 0xcc36e84cf084e 0x2200ac0af002a 0xe2404685bd1376 0xaac03580a5016a) (w 0x1b412e87a90156 0x6606181890026 0xff4032c5a102a9 0x4b2043c033002a)) (q (w 0xeac1d286710f76 0xbc22f408d875a 0x9dc05a815f00be 0x1b405582ab00d6) (w 0x14c404681890026 0xa940b08091084a 0xe941d5806305f2 0xcc21383a3075a))))) (q (q (q (q (w 0x17e08782ac805f 0x97413b8241016a 0x18e01787210f72 0x1d4062808301a1) (w 0x101c1e2806301aa 0x1c8434f8671065e 0x1d943b6406b805e 0x263c01e88f10792)) (q (w 0xc29b810d0666 0x18c0db80d50446 0x1c8434f867100d6 0x21c1fe85a1005e) (w 0x1e8201ec033002a 0x1f3c03c815d0902 0x1ebc026844d0f16 0xbc01e85390e86))) (q (q (w 0x541fe85a1084e 0x17a017c0870066 0x97413b895d0482 0x134125403d8066) (w 0xc29b89390aba 0xf40db80d50446 0xb6434f85730ce6 0x21c01787230e4a)) (q (w 0xcc00a83fd0b42 0x19bc072812c8007 0x1c52017c3ab074a 0xbc03b801902b6) (w 0xff41d180590dee 0xccc1b085b2805f 0xb0a017c02f007b 0x1ba02fc8df0f3a)))) (q (q (q (w 0xfdc15380f50a2a 0x1c5400cc0190432 0x17c072866f02b6 0x1bdc2078389014e) (w 0x18e02c83fd04ba 0x3c2035c0a70159 0x33447b85d10c22 0x1444c787e3081e)) (q (w 0x18c02c842700d6 0x5400180ad005e 0xcc01e8722805f 0x145403783d6807b) (w 0x1c41e2829501c6 0x15c028898f0fc6 0x3540528389016a 0xc401e869f0ce6))) (q (q (w 0x2b401787230292 0xcc1fe825d0006 0x540064003802a 0x1572001c00307fa) (w 0x54200ac5590dae 0x167c13b8051036e 0x15a01ec241005f 0x18e0258307097a)) (q (w 0x34c0098093046d 0xaac02b81e50192 0x109412e886f04f2 0x1ae29884610096) (w 0x115c52087c5026d 0x3ec4a8809a80db 0xdc103406980d2 0x90c2c0878080df)))))) (q (q (q (q (q (w 0xdd401f81bb00de 0x484028833502b6 0x1a438280f900e3 0xcc3838703084e) (w 0xbb400440698006 0x18c2a380cf0ad6 0x12441278531085a 0x97402c87050dde)) (q (w 0x1932031c4250006 0x53c0ca88fb0302 0x11e408c8137134a 0x10941838a4108ae) (w 0x3d203ac53108c2 0xf140f283a30192 0x1d5c02b82450f02 0x1d425284bd0eb6))) (q (q (w 0x1441c4804b04ba 0xcc383806301f2 0x1c0c03486ff0006 0x15e00181590006) (w 0x1e82023c07f008d 0x9040374063866a 0xe404081b704ee 0x167c21384470242)) (q (w 0x138c347406980ae 0x9dc036856500eb 0x93c29880b513be 0x1c5c212804b08c2) (w 0x167c03483e70072 0x1c2034c0f900ae 0x1de03480f9084e 0x46c25a85b10ca9)))) (q (q (q (w 0xcd43ad806f023e 0x47c031408180a2 0x1e0401783b10752 0x204122824100a2) (w 0x1a402b842700ee 0x484037406381f2 0xf6090803d00d3 0x1b413b80750011)) (q (w 0xf9c05a859f13be 0x12c230824f0a62 0x18c01e8719084a 0x3e402b84270066) (w 0x1d5a010c0570042 0xec41d482390f36 0x2041228781007b 0x2b40288071066a))) (q (q (w 0xc21380390e42 0x5141b2802100ae 0x8601087130042 0x12615f83b10091) (w 0x12e01080f90db1 0x1b4436c87590db5 0x60a02bc0030042 0x18e2ea85b10246)) (q (w 0x191c16183a90029 0x21bc06f806a802b 0x7436a8119049e 0x15442d880630306) (w 0xcd402480150baa 0x15bc02b853900a2 0xc36886d90096 0x8440484270042))))) (q (q (q (q (w 0x1e62010c0210266 0x62025c121006e 0x19a402586ff04ba 0x9742138389004e) (w 0x1c140568021099e 0x133c03240198006 0x8400c85510ade 0xd408980f480af)) (q (w 0x9742be8315078a 0xc212853906ca 0x16040db84fc806b 0x534120878104ee) (w 0x27419a80350486 0x1bfc1c480510d42 0x133c21385a10096 0x14e400185510ade))) (q (q (w 0x56402b80210032 0x8c42c040198006 0x120c29c87810fc2 0xb0c065814c806b) (w 0x90c25680f7012a 0xe438b4057848a 0x2b401084270096 0xc8c2df40638032)) (q (w 0x172407380d680cb 0x6f40dc85e680d7 0x140c0fe80ba80db 0x186c2e2853f01ce) (w 0x1d9419685a9111e 0x206c08f811b0bce 0x144036806511e2 0x1ecc045406580d6)))) (q (q (q (w 0x2f4135815301be 0x40408c835108be 0x80428184a5012e 0x150442a805b047e) (w 0x14c4032816703be 0x19c403585ff07ce 0x108c03282430072 0x1094223842700d6)) (q (w 0x8403185310076 0xee00c80ad0006 0x83c1b381fd006d 0xc541d4838f00d6) (w 0xde350875b0e5a 0x90c035842300c9 0x9c0258037806e 0xd94001825d084e))) (q (q (w 0x9e056803b0042 0x11201dc8b50025 0x129439384d109a6 0x9443ad872d062a) (w 0x62400940458a72 0x22d43c082a50746 0x9c011801880b7 0xcc37d401980b2)) (q (w 0x2e0058706804f 0x43c08980b50075 0x54c0e781888077 0x80c13580970026) (w 0xa941f381dd0a42 0x1a438c81f30a62 0xf9c152803b084e 0x97400184cf0016))))))) (q (q (q (q (q (q (w 0x8405680430ce6 0x1a031c0330032 0x19c49781cf00e6 0x22d4009805d0312) (w 0xa9401d80630482 0x2c1f380430ce6 0x840568003099e 0x524019801904ba)) (q (w 0x14dc3ef40078032 0x16741df82cd01e6 0x1c368825d0017 0x89436640198006) (w 0x120c19a82390416 0x272c43286a1009e 0xfc33180190db6 0x14400183650086))) (q (q (w 0x842538007015a 0x3b200cc0070266 0x198c2ce80bf04b6 0x84267812b0142) (w 0x1b4405680190daa 0x16a01dc003000e 0x14e4022809d0482 0x198c1f3803b0db6)) (q (w 0x4ac21281330142 0x2b402880190daa 0x1b4401084cf06ca 0x1c4048003000e) (w 0x21b418a4003827e 0xf3c1934007869a 0x23dc03c85a88033 0x1d0c436804d089a)))) (q (q (q (w 0x100402f40218a72 0xbe201dc3cf0756 0x4bc132403f85ca 0x4c08381ec8087) (w 0x16e08b8098808b 0x1134396405d80c2 0xeb423a8021009a 0x6446c40218a72)) (q (w 0xce425388df112e 0xc335870901ca 0x1d5402085b080bf 0x39434f80190c0e) (w 0x3a408181ec8033 0x42c2d081250083 0x16a030c07f0ade 0xc386805f005a))) (q (q (w 0xa60148714805b 0x224401d80b90815 0xa414582e10666 0x1fc0518551005a) (w 0x127c09a80e88053 0x14742b581ef027a 0x3d40b785bd0a42 0xb5c01485310556)) (q (w 0x2ac06d82190012 0x1ea40518045000a 0x95c03f856f054a 0x1b6a002c38900c2) (w 0x49c369807f05ca 0x50c00640298006 0x1600281270052 0x168409288ab000d))))) (q (q (q (q (w 0x1fc37e856f0216 0x3600180050e0a 0x268c004805d0cd1 0x1141c4828b01b6) (w 0x1c0c37e82a50f52 0x1403f800d0286 0x11f43d540058006 0xc000400d851a)) (q (w 0x160405b803c8053 0xc5412182450636 0x1bf4382886d0752 0x1b9411e402d8006) (w 0x1a542e084290bf6 0x1cb418a81b1071e 0x1d0c2ac804d089a 0x13a01dc86d0a72))) (q (q (w 0xb418a847b00ae 0x1c14436803b0752 0xb600180290dfa 0x146400d811d0025) (w 0x96c05a80e10a1e 0x24152803101ba 0x1c0c2cd876f05be 0x1bf422e89048013)) (q (w 0xca426f40138006 0x85c42a80e700da 0x18ac31484ad0b96 0xc3200dc3b301de) (w 0x1344032803b883e 0x14448280a109aa 0xe3401585790272 0x1544009801b0a7e)))) (q (q (q (w 0x22b437f8531099e 0x4e00186fd0012 0x85c07384dd069d 0x9200dc2c30b96) (w 0xc37e80510516 0x15c498801a80af 0x1bf40048013001a 0x14014802d0006)) (q (w 0x160028029011e 0x3a400c80a90ccd 0xc437b804501fe 0x42c17c859b03b6) (w 0x403f86f10042 0x2600180050dde 0x403f803f0de1 0x10c00180050dde))) (q (q (w 0x1bbc00080090d9e 0x3a002c003000a 0xa9407480530206 0x6840884009822e) (w 0x1602c8004801b 0x152007c07f0081 0x1400183fd0422 0x1c3c001870d0de2)) (q (w 0x11a009c0590006 0x14009870d00e2 0x1342f440198006 0x9141218015007a) (w 0x14419a80810092 0xff400c859f0282 0x4c29c870d000a 0x49c36940138006)))))) (q (q (q (q (q (w 0x16400186f10026 0x5602380048027 0x24ac17186131335 0xc7c22e88130746) (w 0x11c0288905004a 0x4c002859f0516 0xc5412180b08033 0x14e4060800507fa)) (q (w 0x1d5a010c4210866 0xba006c00d0472 0x9043ab839b0892 0x17d432580070472) (w 0xa2c1a6814b0f96 0x6429c886d002a 0x56009800507fa 0x5400cc0230009))) (q (q (w 0x840a5803c802b 0xd3414582e1048a 0x4c1fe807f000e 0x5400280390e42) (w 0xd34436800c8043 0x840288335000e 0xe4390801307fa 0x1b62003c015000a)) (q (w 0x5437b8007024e 0x169c090891c800f 0x121438d400d82a2 0x1e02c80068027) (w 0x5607e847f086d 0x8600180390e1d 0x268c3388117001d 0x1400380390b12)))) (q (q (q (w 0xf7c36d400f8006 0x1c00788ad028e 0x1f2011c0050042 0x1ac03285e709ee) (w 0xa600283fd000e 0x5401480850055 0x1c5c29885890142 0x3c09884cf0072)) (q (w 0x141fe8021000e 0x216a00ac0030046 0x14134800b0a2e 0x1f2c331829504ae) (w 0x1b5409c87d30022 0x8c00a86db0256 0x1c0078131099e 0x4c40938003000a))) (q (q (w 0x91401a400b800a 0x272c369804f10aa 0x2c03f8007094e 0x1ffc43b400f8006) (w 0x90403f800f08f6 0x3e00580071396 0x19ac40f86b10c29 0x1c24003801d002e)) (q (w 0x112008c0030016 0x3c008807f054a 0x3c0f58006801f 0x1a007c00b00fe) (w 0x28401b40118096 0x1b4c00887090a62 0x1c267800507fa 0x46001800f0016))))) (q (q (q (q (w 0xff4009880f0035 0x14e423d8a25000a 0x3c00880070016 0x10c426a803a800b) (w 0x4e43e98051120a 0x13c002812b0daa 0x2c23d8147099e 0xc0078011000e)) (q (w 0x1602c8019024e 0x1c8c17281430275 0xc002871100fe 0x1efc0048672800f) (w 0x133c02c80270dc2 0x1403f83fd000e 0x7ac39140078006 0x1c1c01c8725008e))) (q (q (w 0x1403f8711000e 0x49c01340078006 0x22427f85548013 0x1423d8637122e) (w 0x1e01980068017 0x1400180330e21 0x1c1c02c8000801f 0xcc0018007000a)) (q (w 0x54400f800c8003 0x1b8401280590f96 0x140038051001e 0x2cc005400d8006) (w 0x1e74006807b09d6 0xd342d980250586 0x1b84392805110da 0x3c000803907fa)))) (q (w 0xcc0018005000e 0x1b7402c80088003 0x198001000a 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  intro h10 h12 h14 h15 h28 h33 h36 h42 h44 h52 h53 h58 h59 h60 h64 h76 h78 h79 h94 h96 h100 h106 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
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
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u9 := (R u42 (R u12 (R u10 Z463 10) 12) 42)
  have u2 := (R u42 (R u12 (R u10 Z474 10) 12) 42)
  have u26 := (R u42 (R u12 (R u10 Z475 10) 12) 42)
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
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
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2755655 := ⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2439,Z3604⟩,⟨(R Z379 u136 136),(R u101 (R u65 Z1703 65) 101),Z2767,Z3990⟩,⟨(R (R Z908 u2 2) u26 26),(R u37 Z1961 37),(R u57 Z2928 57),Z4136⟩,⟨(R u21 Z1081 21),Z2220,Z3258,(R u21 Z1081 21)⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1444 u76 76) u124 124),(R u57 Z2490 57),Z3670⟩,⟨(R (R Z538 u9 9) u15 15),Z1782,Z2802,Z4016⟩,⟨Z945,(R u36 Z2016 36),(R u121 Z2944 121),Z4163⟩,⟨(R u21 Z1144 21),Z2325,(R Z3311 u124 124),(R u21 Z1144 21)⟩⟩,⟨⟨(R u12 Z146 12),Z1553,Z2591,Z3811⟩,⟨(R (R (R (R Z640 u5 5) u9 9) u14 14) u15 15),(R u37 Z1879 37),Z2841,(R Z4042 u26 26)⟩,⟨Z983,Z2047,(R u57 Z3118 57),Z983⟩,⟨(R Z1203 u32 32),(R u78 Z2375 78),Z3449,(R Z1203 u32 32)⟩⟩,⟨⟨(R u78 Z288 78),(R u79 Z1591 79),Z2674,(R Z3901 u26 26)⟩,⟨(R (R u79 Z774 79) u80 80),(R u37 Z1911 37),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4086⟩,⟨Z1037,(R u42 (R u10 Z2135 10) 42),(R (R (R Z3184 u58 58) u64 64) u190 190),Z1037⟩,⟨(R (R Z1256 u9 9) u26 26),(R u79 Z2412 79),Z3519,(R (R Z1256 u9 9) u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1381,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3611⟩,⟨Z402,(R u36 Z1724 36),(R Z2774 u53 53),Z4000⟩,⟨Z924,(R u37 Z1972 37),(R u121 Z2932 121),Z4141⟩,⟨(R u85 Z1103 85),(R (R (R (R Z2275 u76 76) u100 100) u106 106) u124 124),Z3262,(R u85 Z1103 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1455 21),Z2547,Z3747⟩,⟨(R u79 Z555 79),Z1809,Z2812,Z4024⟩,⟨Z956,Z2021,(R u121 Z2981 121),Z956⟩,⟨(R u85 Z1159 85),(R u42 Z2335 42),Z3321,(R u85 Z1159 85)⟩⟩,⟨⟨(R u36 Z151 36),(R (R Z1576 u15 15) u32 32),Z2613,Z3818⟩,⟨(R u78 Z650 78),(R u101 Z1892 101),Z2852,(R Z4048 u26 26)⟩,⟨Z995,Z2057,(R u121 Z3143 121),Z995⟩,⟨(R u96 Z1217 96),Z2385,Z3473,(R u96 Z1217 96)⟩⟩,⟨⟨(R Z296 u69 69),(R u79 Z1599 79),(R (R Z2694 u100 100) u124 124),Z3909⟩,⟨Z830,(R u101 Z1933 101),Z2903,Z4096⟩,⟨(R u21 Z1049 21),(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3208 u94 94),(R u21 Z1049 21)⟩,⟨(R u121 Z1274 121),Z2416,Z3525,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1390,Z2475,Z3645⟩,⟨(R u65 Z443 65),(R (R Z1760 u100 100) u106 106),Z2790,Z4004⟩,⟨Z928,(R u101 Z1986 101),(R u121 Z2936 121),Z4147⟩,⟨(R u85 Z1112 85),(R u37 Z2290 37),(R u96 Z3294 96),(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1462 21),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3754⟩,⟨(R Z562 u76 76),(R u36 Z1819 36),Z2823,Z4029⟩,⟨Z967,Z2026,(R u121 Z3039 121),Z967⟩,⟨(R u85 Z1170 85),(R u42 Z2346 42),Z3327,(R u85 Z1170 85)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u96 (R u79 Z1582 79) 96),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3823⟩,⟨(R (R (R u78 (R Z718 u74 74) 78) u80 80) u94 94),(R u101 Z1898 101),Z2862,Z4056⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2064,Z3158,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R u96 Z1223 96),Z2394,Z3491,(R u96 Z1223 96)⟩⟩,⟨⟨(R u79 Z334 79),(R u96 (R (R Z1653 u80 80) u94 94) 96),(R u101 (R u85 Z2736 85) 101),Z3916⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1938 101),Z2908,Z4125⟩,⟨(R u85 Z1064 85),Z2198,Z3225,(R u85 Z1064 85)⟩,⟨(R (R Z1337 u74 74) u94 94),(R u79 Z2421 79),Z3551,(R (R Z1337 u74 74) u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u96 Z1421 96),(R Z2485 u80 80),Z3663⟩,⟨(R u12 Z520 12),(R u36 Z1771 36),Z2794,Z4010⟩,⟨Z936,(R u101 Z1997 101),(R u121 Z2940 121),Z4153⟩,⟨(R u21 Z1131 21),(R u101 Z2310 101),Z3304,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1493 85),Z2580,Z3769⟩,⟨(R u12 (R u10 Z576 10) 12),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2837,(R Z4034 u26 26)⟩,⟨Z972,Z2031,(R u57 Z3106 57),Z972⟩,⟨Z1189,(R u78 Z2365 78),Z3427,Z1189⟩⟩,⟨⟨Z247,(R u96 Z1586 96),Z2643,Z3866⟩,⟨(R u79 Z761 79),(R u37 Z1906 37),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4061⟩,⟨Z1024,(R u121 Z2102 121),(R (R (R Z3179 u58 58) u64 64) u190 190),Z1024⟩,⟨(R u96 Z1228 96),(R Z2407 u15 15),Z3501,(R u96 Z1228 96)⟩⟩,⟨⟨Z370,(R u96 (R Z1657 u80 80) 96),Z2753,(R Z3983 u26 26)⟩,⟨(R u85 (R u65 Z875 65) 85),Z1957,(R u57 Z2924 57),Z4131⟩,⟨Z1076,Z2206,(R (R (R Z3232 u59 59) u64 64) u191 191),Z1076⟩,⟨Z1352,(R u79 Z2427 79),Z3598,Z1352⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u33 33),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2444,Z3608⟩,⟨Z382,(R u101 (R u65 Z1704 65) 101),Z2768,Z3992⟩,⟨Z920,(R u37 Z1969 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4137⟩,⟨(R u21 Z1082 21),Z2221,Z3259,(R u21 Z1082 21)⟩⟩,⟨⟨(R u1 Z99 1),Z1447,(R (R Z2511 u33 33) u53 53),Z3689⟩,⟨(R u79 Z550 79),Z1785,Z2803,(R Z4017 u26 26)⟩,⟨Z946,(R u36 Z2017 36),(R u121 Z2945 121),Z4164⟩,⟨(R u85 Z1156 85),Z2329,Z3317,(R u85 Z1156 85)⟩⟩,⟨⟨(R u36 Z148 36),Z1566,Z2592,Z3813⟩,⟨(R u79 (R u78 Z645 78) 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2849,(R Z4043 u26 26)⟩,⟨Z985,Z2051,(R u121 Z3132 121),Z985⟩,⟨(R Z1206 u32 32),(R Z2376 u106 106),Z3470,(R Z1206 u32 32)⟩⟩,⟨⟨(R u78 Z290 78),(R u79 Z1595 79),Z2677,Z3902⟩,⟨(R (R u79 Z775 79) u80 80),(R u37 Z1913 37),Z2895,Z4088⟩,⟨Z1040,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3205,Z1040⟩,⟨(R u121 Z1265 121),Z2413,Z3521,(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1384,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3612⟩,⟨(R Z403 u80 80),(R u42 (R u36 Z1726 36) 42),(R Z2776 u53 53),Z4001⟩,⟨Z925,(R u37 Z1973 37),(R u121 Z2933 121),Z4143⟩,⟨(R u85 Z1106 85),Z2276,Z3263,(R u85 Z1106 85)⟩⟩,⟨⟨(R Z113 u131 131),(R u21 Z1456 21),Z2548,Z3749⟩,⟨(R u79 Z556 79),Z1811,Z2813,Z4025⟩,⟨Z957,(R u36 Z2022 36),(R u121 Z3036 121),Z957⟩,⟨(R u85 Z1166 85),(R u42 Z2340 42),Z3322,(R u85 Z1166 85)⟩⟩,⟨⟨(R u12 Z158 12),(R (R Z1577 u15 15) u32 32),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3820⟩,⟨(R u78 Z654 78),(R u101 Z1894 101),Z2855,(R Z4049 u26 26)⟩,⟨Z1001,(R Z2058 u100 100),(R u121 Z3144 121),Z1001⟩,⟨Z1218,Z2387,Z3475,Z1218⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u96 Z1637 96),(R (R Z2697 u100 100) u124 124),Z3910⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1934 101),Z2904,Z4100⟩,⟨(R u21 Z1050 21),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3209 u94 94),(R u21 Z1050 21)⟩,⟨(R u121 Z1280 121),(R u79 Z2417 79),Z3545,(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1391,Z2478,Z3649⟩,⟨(R u65 Z450 65),(R (R Z1762 u100 100) u106 106),Z2791,Z4006⟩,⟨Z929,(R u101 Z1987 101),(R u121 Z2937 121),Z4149⟩,⟨(R Z1128 u94 94),(R Z2299 u173 173),Z3298,(R Z1128 u94 94)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1470 u157 157),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3756⟩,⟨(R u12 (R u10 Z566 10) 12),(R u36 Z1822 36),Z2824,Z4030⟩,⟨Z969,(R u36 Z2028 36),(R u121 Z3040 121),Z969⟩,⟨(R u85 Z1171 85),(R Z2353 u14 14),Z3328,(R u85 Z1171 85)⟩⟩,⟨⟨Z173,(R u96 Z1583 96),Z2639,Z3824⟩,⟨(R (R (R u78 (R Z720 u74 74) 78) u80 80) u94 94),(R u101 Z1901 101),Z2863,Z4057⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u57 (R u42 Z2067 42) 57),Z3166,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨(R u96 Z1225 96),Z2399,Z3495,(R u96 Z1225 96)⟩⟩,⟨⟨(R u79 Z335 79),(R u96 (R Z1654 u94 94) 96),(R u101 (R u85 Z2742 85) 101),Z3917⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1939 101),Z2909,Z4126⟩,⟨(R u85 Z1068 85),Z2200,Z3226,(R u85 Z1068 85)⟩,⟨(R (R Z1339 u74 74) u94 94),(R u79 Z2424 79),Z3553,(R (R Z1339 u74 74) u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1422,(R Z2486 u80 80),Z3665⟩,⟨(R u12 Z521 12),(R u36 Z1773 36),Z2796,Z4013⟩,⟨Z941,(R u101 Z1998 101),(R u121 Z2941 121),Z4155⟩,⟨(R u21 Z1133 21),(R u101 Z2311 101),(R u96 Z3305 96),(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1496 u94 94),Z2588,Z3773⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2838,(R Z4037 u26 26)⟩,⟨Z980,Z2035,(R u57 Z3111 57),Z980⟩,⟨Z1194,Z2369,Z3445,Z1194⟩⟩,⟨⟨(R (R (R Z272 u2 2) u5 5) u14 14),(R u96 (R u79 Z1587 79) 96),Z2644,Z3868⟩,⟨(R (R u79 Z771 79) u80 80),(R u37 Z1907 37),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4063⟩,⟨Z1026,(R u121 Z2106 121),(R (R (R Z3180 u58 58) u64 64) u190 190),Z1026⟩,⟨Z1231,(R Z2408 u15 15),Z3505,Z1231⟩⟩,⟨⟨Z373,(R u96 (R (R Z1658 u80 80) u94 94) 96),Z2764,(R Z3984 u26 26)⟩,⟨Z883,Z1958,(R u57 Z2925 57),Z4132⟩,⟨(R u21 Z1077 21),Z2217,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u21 Z1077 21)⟩,⟨Z1353,(R u79 Z2428 79),Z3601,Z1353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2450,Z3609⟩,⟨(R Z400 u80 80),Z1712,Z2770,Z3997⟩,⟨Z922,(R u37 Z1970 37),(R u121 Z2930 121),Z4139⟩,⟨(R u21 Z1083 21),Z2222,Z3260,(R u21 Z1083 21)⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1449 21),(R u121 Z2516 121),Z3742⟩,⟨(R u79 Z551 79),(R Z1791 u33 33),Z2806,Z4018⟩,⟨Z953,Z2019,(R u121 Z2977 121),Z4167⟩,⟨(R u85 Z1157 85),(R u42 Z2330 42),Z3318,(R u85 Z1157 85)⟩⟩,⟨⟨(R u12 Z149 12),Z1571,Z2593,Z3816⟩,⟨(R u79 (R u78 Z647 78) 79),(R u101 Z1889 101),Z2850,(R Z4045 u26 26)⟩,⟨Z989,Z2052,(R u121 Z3137 121),Z989⟩,⟨(R u96 Z1213 96),Z2382,Z3471,(R u96 Z1213 96)⟩⟩,⟨⟨(R u78 Z291 78),(R u79 Z1596 79),Z2680,Z3905⟩,⟨(R u12 Z795 12),(R u37 Z1914 37),Z2896,Z4090⟩,⟨(R u21 Z1044 21),Z2170,(R Z3206 u94 94),(R u21 Z1044 21)⟩,⟨(R u121 Z1268 121),Z2414,Z3522,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1388,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3613⟩,⟨(R Z404 u80 80),(R u42 Z1729 42),(R Z2777 u53 53),Z4002⟩,⟨Z926,(R u37 Z1974 37),(R u121 Z2934 121),Z4144⟩,⟨(R u85 Z1108 85),(R u37 Z2278 37),Z3292,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1458 21),Z2551,Z3752⟩,⟨(R u79 Z557 79),(R Z1813 u100 100),Z2814,Z4026⟩,⟨Z959,(R u36 Z2023 36),(R u121 Z3037 121),Z959⟩,⟨(R u85 Z1167 85),(R u42 Z2341 42),Z3323,(R u85 Z1167 85)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R (R Z1578 u15 15) u32 32),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3821⟩,⟨(R u79 Z657 79),(R u101 Z1895 101),Z2856,Z4052⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R Z2059 u100 100),(R u121 Z3150 121),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R u96 Z1219 96),Z2388,Z3488,(R u96 Z1219 96)⟩⟩,⟨⟨(R u79 Z331 79),(R u96 Z1641 96),(R (R Z2698 u100 100) u124 124),Z3913⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1936 101),Z2906,Z4102⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3210 u94 94),(R (R u21 (R Z1059 u5 5) 21) u53 53)⟩,⟨(R (R Z1335 u74 74) u94 94),(R u79 Z2418 79),Z3546,(R (R Z1335 u74 74) u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1392,(R Z2483 u80 80),Z3651⟩,⟨(R Z455 u74 74),Z1765,Z2792,Z4008⟩,⟨Z930,(R u101 Z1988 101),(R u121 Z2938 121),Z4150⟩,⟨Z1129,(R u101 Z2304 101),(R u96 Z3299 96),Z1129⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1487 85),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3757⟩,⟨(R u12 (R u10 Z567 10) 12),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R Z2829 u53 53),Z4032⟩,⟨Z970,(R u36 Z2029 36),(R u121 Z3041 121),Z970⟩,⟨Z1180,Z2358,Z3372,Z1180⟩⟩,⟨⟨Z179,(R u96 Z1584 96),Z2641,Z3825⟩,⟨(R (R (R u78 Z721 78) u80 80) u94 94),(R u101 (R Z1904 u69 69) 101),Z2869,Z4058⟩,⟨Z1016,(R u57 (R u42 Z2070 42) 57),Z3168,Z1016⟩,⟨(R u96 Z1226 96),(R Z2404 u15 15),Z3496,(R u96 Z1226 96)⟩⟩,⟨⟨(R Z349 u69 69),(R u96 (R (R Z1655 u80 80) u94 94) 96),(R u101 (R u85 Z2745 85) 101),Z3981⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1940 101),Z2911,Z4128⟩,⟨(R u85 Z1073 85),Z2201,Z3227,(R u85 Z1073 85)⟩,⟨(R (R Z1340 u74 74) u94 94),Z2425,Z3557,(R (R Z1340 u74 74) u94 94)⟩⟩⟩,⟨⟨⟨Z88,(R u96 Z1425 96),(R Z2487 u80 80),Z3666⟩,⟨(R u12 Z522 12),(R u36 Z1774 36),Z2797,Z4014⟩,⟨Z943,(R u101 Z2000 101),(R u121 Z2942 121),Z4159⟩,⟨(R u21 Z1140 21),(R u101 Z2317 101),(R u96 Z3306 96),(R u21 Z1140 21)⟩⟩,⟨⟨Z139,(R (R (R Z1521 u14 14) u26 26) u32 32),Z2589,Z3774⟩,⟨Z618,(R u37 Z1873 37),Z2839,(R Z4040 u26 26)⟩,⟨Z981,Z2045,(R u57 Z3112 57),Z981⟩,⟨Z1195,(R u78 Z2370 78),Z3446,Z1195⟩⟩,⟨⟨(R u78 Z284 78),(R u96 Z1588 96),Z2645,Z3899⟩,⟨(R (R u79 Z772 79) u80 80),(R u37 Z1908 37),(R (R Z2882 u52 52) u184 184),Z4064⟩,⟨Z1028,(R u42 Z2122 42),(R (R (R Z3181 u58 58) u64 64) u190 190),Z1028⟩,⟨Z1235,Z2409,Z3506,Z1235⟩⟩,⟨⟨(R Z375 u136 136),(R u101 (R u65 Z1692 65) 101),Z2765,Z3985⟩,⟨Z896,(R u37 Z1959 37),(R u57 Z2926 57),Z4133⟩,⟨(R u21 Z1078 21),Z2218,(R (R (R Z3234 u59 59) u64 64) u191 191),(R u21 Z1078 21)⟩,⟨Z1355,Z2435,Z3602,Z1355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3610⟩,⟨(R Z401 u80 80),(R u42 (R u36 Z1723 36) 42),Z2771,Z3998⟩,⟨Z923,(R u37 Z1971 37),(R u121 Z2931 121),Z4140⟩,⟨(R u21 Z1085 21),(R (R (R (R Z2273 u76 76) u100 100) u106 106) u124 124),Z3261,(R u21 Z1085 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1452 21),Z2541,Z3746⟩,⟨Z554,Z1808,Z2811,Z4021⟩,⟨Z954,Z2020,(R u121 Z2979 121),Z954⟩,⟨(R u85 Z1158 85),Z2332,Z3319,(R u85 Z1158 85)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R (R Z1574 u15 15) u32 32),Z2594,Z3817⟩,⟨(R u79 (R u78 Z648 78) 79),(R u101 Z1890 101),Z2851,(R Z4046 u26 26)⟩,⟨Z990,Z2053,(R u121 Z3138 121),Z990⟩,⟨(R u96 Z1216 96),Z2383,Z3472,(R u96 Z1216 96)⟩⟩,⟨⟨(R u78 Z293 78),(R u79 Z1598 79),Z2686,Z3908⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u101 Z1932 101),Z2897,Z4094⟩,⟨(R u21 Z1046 21),Z2188,(R Z3207 u94 94),(R u21 Z1046 21)⟩,⟨(R u121 Z1271 121),(R u79 Z2415 79),Z3524,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1389,Z2472,Z3644⟩,⟨(R Z405 u80 80),Z1757,(R Z2778 u53 53),Z4003⟩,⟨Z927,(R u101 Z1985 101),(R u121 Z2935 121),Z4146⟩,⟨(R u85 Z1109 85),(R u37 Z2287 37),Z3293,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1461 21),Z2560,Z3753⟩,⟨Z558,(R Z1814 u100 100),Z2815,Z4027⟩,⟨Z962,Z2025,(R u121 Z3038 121),Z962⟩,⟨(R u85 Z1168 85),Z2343,Z3325,(R u85 Z1168 85)⟩⟩,⟨⟨(R u36 Z160 36),(R u96 Z1580 96),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3822⟩,⟨(R u78 Z706 78),(R u101 Z1896 101),Z2859,Z4055⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R Z2060 u100 100),Z3155,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨(R u96 Z1222 96),Z2390,Z3489,(R u96 Z1222 96)⟩⟩,⟨⟨Z332,(R u96 Z1650 96),(R (R Z2699 u100 100) u124 124),Z3914⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1937 101),Z2907,Z4124⟩,⟨(R u85 Z1060 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3211,(R u85 Z1060 85)⟩,⟨(R Z1336 u94 94),Z2420,Z3550,(R Z1336 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1393,(R Z2484 u80 80),Z3661⟩,⟨Z512,(R u36 Z1770 36),Z2793,Z4009⟩,⟨Z932,(R u101 Z1996 101),(R u121 Z2939 121),Z4152⟩,⟨(R u21 Z1130 21),(R u101 Z2307 101),(R u96 Z3300 96),(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1490 85),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3767⟩,⟨(R u12 Z570 12),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R Z2832 u53 53),Z4033⟩,⟨Z971,(R u36 Z2030 36),Z3105,Z971⟩,⟨Z1182,(R u78 Z2359 78),Z3384,Z1182⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u96 (R u79 Z1585 79) 96),Z2642,Z3854⟩,⟨(R (R (R u78 (R Z723 u74 74) 78) u80 80) u94 94),Z1905,Z2875,Z4060⟩,⟨Z1022,(R u57 Z2076 57),Z3178,Z1022⟩,⟨Z1227,(R Z2406 u15 15),Z3500,Z1227⟩⟩,⟨⟨Z353,(R u96 (R (R Z1656 u80 80) u94 94) 96),(R u101 (R u85 Z2746 85) 101),Z3982⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1941 101),(R u57 Z2923 57),Z4129⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2205,Z3231,(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1341,(R u79 Z2426 79),Z3560,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u96 Z1431 96),Z2488,Z3668⟩,⟨Z532,(R u36 Z1775 36),Z2799,Z4015⟩,⟨Z944,Z2011,(R u121 Z2943 121),Z4161⟩,⟨(R u21 Z1142 21),(R u101 Z2322 101),(R u96 Z3310 96),(R u21 Z1142 21)⟩⟩,⟨⟨Z141,(R (R (R Z1526 u14 14) u26 26) u32 32),Z2590,Z3810⟩,⟨(R (R (R (R Z639 u5 5) u9 9) u14 14) u15 15),(R u37 Z1875 37),Z2840,(R Z4041 u26 26)⟩,⟨Z982,Z2046,(R u57 Z3117 57),Z982⟩,⟨Z1201,(R u78 Z2371 78),Z3447,Z1201⟩⟩,⟨⟨(R u78 Z287 78),(R u96 (R u79 Z1589 79) 96),Z2646,Z3900⟩,⟨(R (R u79 Z773 79) u80 80),(R u37 Z1910 37),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4084⟩,⟨Z1033,(R u42 (R u10 Z2124 10) 42),(R (R Z3183 u58 58) u190 190),Z1033⟩,⟨(R u57 Z1248 57),Z2411,Z3517,(R u57 Z1248 57)⟩⟩,⟨⟨(R Z376 u136 136),(R u101 (R u65 Z1698 65) 101),Z2766,Z3986⟩,⟨(R (R Z904 u2 2) u26 26),(R u37 Z1960 37),(R u57 Z2927 57),Z4134⟩,⟨(R u21 Z1080 21),Z2219,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u21 Z1080 21)⟩,⟨Z1358,Z2437,Z3603,Z1358⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
