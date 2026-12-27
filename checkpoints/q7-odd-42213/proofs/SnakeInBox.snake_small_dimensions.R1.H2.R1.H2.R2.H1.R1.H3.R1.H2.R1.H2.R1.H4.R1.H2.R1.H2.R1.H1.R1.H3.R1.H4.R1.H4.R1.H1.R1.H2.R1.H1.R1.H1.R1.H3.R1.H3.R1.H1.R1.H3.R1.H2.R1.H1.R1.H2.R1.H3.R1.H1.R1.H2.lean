import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2739389 : Store4 := (node (node (node (node (node (lf 57349) (lf 1532079) (lf 123709085573265) (lf 3195139)) (node (lf 11611021453) (lf 3557187603) (lf 15101321435) (lf 3277151)) (node (lf 1543675913) (lf 8389107771) (lf 1071983720075411622) (lf 138549740404776)) (node (lf 99517145063557) (lf 5436383241) (lf 141303419363561) (lf 99517145063557))) (node (node (lf 4630585349) (lf 12684992677) (lf 1794259) (lf 3195173)) (node (lf 44533509398537) (lf 32988905898004) (lf 53332622934096) (lf 3252619)) (node (lf 846764701211852940) (lf 4228341815) (lf 62129722662957) (lf 131953610063926)) (node (lf 56628540203047) (lf 1794243) (lf 67076786634802) (lf 56628540203047))) (node (node (lf 2617434119) (lf 12819226791) (lf 52232641372183) (lf 3178801)) (node (lf 10403094675) (lf 30239925518358) (lf 1876069) (lf 138548129792016)) (node (lf 999887088542466190) (lf 1614019) (lf 130307497500845) (lf 15772418144)) (node (lf 1384489) (lf 1695823) (lf 2056379) (lf 1384489))) (node (node (lf 2751537159) (lf 62125695639569) (lf 6376087635) (lf 3293511)) (node (lf 3691175955) (lf 4228358203) (lf 1892455) (lf 15436374118)) (node (lf 1466531) (lf 6912860231) (lf 16040911055) (lf 1466531)) (node (lf 128105521160357) (lf 8781650092566125265038) (lf 17249034479) (lf 128105521160357)))) (node (node (node (lf 1106053) (lf 1053944579064430754) (lf 132505178579089) (lf 3293443)) (node (lf 13758472325) (lf 12282405043) (lf 15101321423) (lf 3342691)) (node (lf 163848) (lf 8389107757) (lf 132506789388457) (lf 123157382692916)) (node (lf 125906229502117) (lf 5369266184) (lf 132506789224625) (lf 125906229502117))) (node (node (lf 10000343173) (lf 15906218125) (lf 14698569875) (lf 3162407)) (node (lf 6493974569610265067656) (lf 99517816152213) (lf 123710025179297) (lf 9663963152)) (node (lf 103364831641740) (lf 12819325111) (lf 68726792429613) (lf 15302418532)) (node (lf 88859811120685952352403462) (lf 6241787981) (lf 1859795) (lf 88859811120685952352403462))) (node (node (lf 11208302727) (lf 16040452239) (lf 51682885550102) (lf 3178813)) (node (lf 1220629) (lf 105015642841239) (lf 59930162274341) (lf 12080930868)) (node (lf 999903581216882830) (lf 1613893) (lf 9298226494919463764140) (lf 15772450916)) (node (lf 26391030841380) (lf 6375989319) (lf 68727732019261) (lf 26391030841380))) (node (node (lf 2751602697) (lf 132503030849705) (lf 16846119067) (lf 3260747)) (node (lf 5838921751) (lf 4228341811) (lf 60480052543526) (lf 16107462768)) (node (lf 55528357437477) (lf 56630687948871) (lf 1974385) (lf 55528357437477)) (node (lf 8560118009301034123428) (lf 5436465169) (lf 140754267521246) (lf 8560118009301034123428)))) (node (node (node (lf 1335431) (lf 7315267629) (lf 1080978823360118928) (lf 3178773)) (node (lf 113809185431687) (lf 12282388627) (lf 14967070935) (lf 3309933)) (node (lf 14698111123) (lf 139100906021045) (lf 131957033566376) (lf 131953475846196)) (node (lf 8412490009117514285188) (lf 181425459019852) (lf 9445818464107209818288) (lf 8412490009117514285188))) (node (node (lf 11074183301) (lf 4228259887) (lf 14497235140) (lf 3309863)) (node (lf 7674638256168252850312) (lf 828761849185206420) (lf 1153045214564843680) (lf 100065222246416)) (node (lf 14966841505) (lf 1564855) (lf 139104396091621) (lf 123159664394326)) (node (lf 127005875314855) (lf 7315628109) (lf 2056315) (lf 127005875314855))) (node (node (lf 11208417415) (lf 62125695688745) (lf 999917878962176198) (lf 3350935)) (node (lf 12147925139) (lf 828762948696850582) (lf 59380406452260) (lf 1597603)) (node (lf 15100813457) (lf 55530505150469) (lf 1648379043718479918) (lf 131956831289446)) (node (lf 128104447402149) (lf 14966989007) (lf 68727664771132) (lf 128104447402149))) (node (node (lf 92918464454791) (lf 132503030833297) (lf 1567305453124927564) (lf 3178845)) (node (lf 12282159251) (lf 12685107355) (lf 131407277777063) (lf 100066832859176)) (node (lf 55528894341157) (lf 118211393151111) (lf 62129722499121) (lf 55528894341157)) (node (lf 8560118009301034107016) (lf 7583965261) (lf 137454927200446) (lf 8560118009301034107016)))) (node (node (node (lf 873787397950718084) (lf 7315365933) (lf 6107619411) (lf 3162391)) (node (lf 11745222791) (lf 33538661720085) (lf 1827031) (lf 3244399)) (node (lf 10403094669) (lf 16980091061) (lf 2056427) (lf 123157516910646)) (node (lf 56628003282983) (lf 1925325) (lf 1007667) (lf 56628003282983))) (node (node (lf 1105927) (lf 7449600047) (lf 14497120404) (lf 3244331)) (node (lf 3422724115) (lf 30239992635415) (lf 6913040483) (lf 125353990062096)) (node (lf 12819030159) (lf 507964) (lf 139104396091565) (lf 131955757547606)) (node (lf 127005875298439) (lf 15906480325) (lf 2072827) (lf 127005875298439))) (node (node (lf 1122313) (lf 3288702993) (lf 15101272279) (lf 3342661)) (node (lf 1220741) (lf 12416630964) (lf 1062977070778040484) (lf 15033720928)) (node (lf 417827) (lf 15369543813) (lf 132507192058031) (lf 138554572243056)) (node (lf 128105521160359) (lf 16040714439) (lf 1153060609606910140) (lf 128105521160359))) (node (node (lf 1155085) (lf 1080961229026328720) (lf 53332690001999) (lf 3293533)) (node (lf 14429642887) (lf 16845856923) (lf 1071984270166999238) (lf 125355600674856)) (node (lf 88255274414894044026257412) (lf 1035941177349128326) (lf 62129789599792) (lf 88255274414894044026257412)) (node (lf 1433773) (lf 6510223377) (lf 141304224686305) (lf 1433773))))) (node (node (node (node (lf 155653) (lf 1925295) (lf 132505178595473) (lf 3227907)) (node (lf 13758505101) (lf 3959873587) (lf 123710025162959) (lf 3318163)) (node (lf 180244) (lf 68723570860085) (lf 132506789404901) (lf 100067638165556)) (node (lf 125906229469349) (lf 5369282628) (lf 141303419363505) (lf 125906229469349))) (node (node (lf 2483200005) (lf 11611185293) (lf 1728659) (lf 3227941)) (node (lf 360314359609655304) (lf 103916265447603) (lf 6510329948) (lf 3187075)) (node (lf 87971266199692) (lf 4228309039) (lf 68727060930637) (lf 138550679928886)) (node (lf 56628540137479) (lf 1053962173398220994) (lf 2056419) (lf 56628540137479))) (node (node (lf 4764917767) (lf 11745419407) (lf 51682885648454) (lf 3211569)) (node (lf 12013707411) (lf 34088551759894) (lf 59930162520133) (lf 11274616867)) (node (lf 999903581619568790) (lf 1630403) (lf 139104127393965) (lf 131956428636256)) (node (lf 26940786663461) (lf 5436465223) (lf 16846119099) (lf 26940786663461))) (node (node (lf 2751537157) (lf 7583703057) (lf 8255168603) (lf 3162443)) (node (lf 5838659603) (lf 4094124083) (lf 56631493189671) (lf 1925155)) (node (lf 1859747) (lf 6912925767) (lf 16040911023) (lf 1859747)) (node (lf 128105521225897) (lf 1712209) (lf 17248936159) (lf 128105521225897)))) (node (node (node (lf 1335429) (lf 1417261) (lf 132506252353681) (lf 3318163)) (node (lf 13758734477) (lf 12550840499) (lf 15101321423) (lf 3178861)) (node (lf 1269907) (lf 68723570810925) (lf 131957033582820) (lf 125356405981236)) (node (lf 125905692565637) (lf 647245) (lf 9445818464107210014928) (lf 125905692565637))) (node (node (lf 13221568645) (lf 8707709976289488437388) (lf 14564352197) (lf 3211559)) (node (lf 7674566190327676371080) (lf 103916265447589) (lf 1153045214564909264) (lf 10939924496)) (node (lf 12819112091) (lf 1564859) (lf 13429734148748914294828) (lf 15436636262)) (node (lf 100617059377319) (lf 7315529805) (lf 1859763) (lf 100617059377319))) (node (node (lf 13355786375) (lf 8781505959783715618958) (lf 122610110881991) (lf 3211583)) (node (lf 3556941843) (lf 105015642742935) (lf 59380406698052) (lf 12214255651)) (node (lf 1319057) (lf 6778626117) (lf 1957999) (lf 131956697071716)) (node (lf 22542538801160) (lf 7449731143) (lf 68726792364093) (lf 22542538801160))) (node (node (lf 139273) (lf 132503030849681) (lf 1126021967331868826) (lf 3293515)) (node (lf 47832446984211) (lf 8254906427) (lf 56631426072614) (lf 16912449571)) (node (lf 29139809902597) (lf 56630687883271) (lf 62129856946257) (lf 29139809902597)) (node (lf 8560081976655523119240) (lf 62128917192783) (lf 140754267521214) (lf 8560081976655523119240)))) (node (node (node (lf 1597575) (lf 4094009381) (lf 1080987069898670224) (lf 3227925)) (node (lf 11745239183) (lf 12550824083) (lf 1827035) (lf 3342701)) (node (lf 12550627475) (lf 16980091067) (lf 1941739) (lf 138550545711156)) (node (lf 8412526040113556504708) (lf 1695949) (lf 9445818464106941382832) (lf 8412526040113556504708))) (node (node (lf 13221666949) (lf 7449485359) (lf 14497235092) (lf 3326247)) (node (lf 7674638256168252833928) (lf 846776247694688404) (lf 9445746397715736690848) (lf 13087408144)) (node (lf 10403111055) (lf 1564847) (lf 132507057823949) (lf 125358687682646)) (node (lf 127004935774343) (lf 14027432133) (lf 8389615707) (lf 127004935774343))) (node (node (lf 13355901063) (lf 7583703087) (lf 999917878962176150) (lf 3178821)) (node (lf 1220755) (lf 855785096552431766) (lf 130307766132933) (lf 14362001443)) (node (lf 1335331) (lf 1459221259950268420) (lf 1648378493358686254) (lf 138553901154406)) (node (lf 101716705222823) (lf 16040730831) (lf 563017030879117372) (lf 101716705222823))) (node (node (lf 92918464454789) (lf 132503030800529) (lf 1567320846287716428) (lf 3195229)) (node (lf 14429642899) (lf 16845873339) (lf 128108608413863) (lf 13087604776)) (node (lf 55528894275589) (lf 127007486173319) (lf 62129789829200) (lf 55528894275589)) (node (lf 483373) (lf 62128917192781) (lf 17249050865) (lf 483373)))) (node (node (node (lf 1089541) (lf 11879686309) (lf 5839151123) (lf 3277079)) (node (lf 13892706439) (lf 32988906012708) (lf 1827023) (lf 3285391)) (node (lf 12684845205) (lf 16980091053) (lf 1941613) (lf 125356540198966)) (node (lf 30239321546759) (lf 1695939) (lf 811091) (lf 30239321546759))) (node (node (lf 1543577607) (lf 11879702695) (lf 1761367) (lf 3260715)) (node (lf 3422740499) (lf 34638307581975) (lf 1594330349893869602) (lf 126453501706256)) (node (lf 14966513807) (lf 4161241136) (lf 132507057627309) (lf 138552827412566)) (node (lf 6715398561535624495238) (lf 13758931085) (lf 16980599003) (lf 6715398561535624495238))) (node (node (lf 1140924423) (lf 7583703085) (lf 15034163414) (lf 3162439)) (node (lf 1482901) (lf 12416630952) (lf 1044961022799544484) (lf 15301640227)) (node (lf 811043) (lf 1026932878448541828) (lf 16175194319) (lf 811043)) (node (lf 128104447402121) (lf 13893165199) (lf 140754468946108) (lf 128104447402121))) (node (node (lf 9731940485) (lf 1466419) (lf 1576312652513886286) (lf 3342685)) (node (lf 14429905047) (lf 9224227824150620029082) (lf 1071984270166999206) (lf 126455112319016)) (node (lf 99517413531813) (lf 5436399685) (lf 62129655382064) (lf 99517413531813)) (node (lf 1417379) (lf 7583965201) (lf 141304157569248) (lf 1417379))))) (node (node (node (node (lf 155655) (lf 1532067) (lf 132506252353741) (lf 3252619)) (node (lf 112711552868493) (lf 3691405331) (lf 15101321431) (lf 3342687)) (node (lf 1476558856) (lf 4094074925) (lf 128108608659625) (lf 13087703092)) (node (lf 125905424130181) (lf 4698177544) (lf 141303419314385) (lf 125905424130181))) (node (node (lf 4630683653) (lf 15906218149) (lf 14698602707) (lf 3309861)) (node (lf 114908697043081) (lf 101716973740197) (lf 6510329936) (lf 3219847)) (node (lf 103364831690900) (lf 1432179320012849198) (lf 68727060930605) (lf 14362894422)) (node (lf 88858040197222780681601030) (lf 1679437) (lf 2056403) (lf 88858040197222780681601030))) (node (node (lf 4765048839) (lf 16040452263) (lf 51682885648406) (lf 3326257)) (node (lf 14161191059) (lf 105015777091735) (lf 59930162520101) (lf 11275624488)) (node (lf 999903581619568782) (lf 1728707) (lf 8855504637150434525356) (lf 138553498501216)) (node (lf 22542605918217) (lf 6376005711) (lf 2072701) (lf 22542605918217))) (node (node (lf 73733) (lf 91882494582086001678942224) (lf 6376087579) (lf 3195211)) (node (lf 3691175943) (lf 4094124059) (lf 61029808136231) (lf 1925283)) (node (lf 1351717) (lf 5839052807) (lf 16040714415) (lf 1351717)) (node (lf 128105521160329) (lf 6510223439) (lf 17248805055) (lf 128105521160329)))) (node (node (node (lf 1597573) (lf 3288703013) (lf 1080987069898670284) (lf 3326211)) (node (lf 9731956871) (lf 12148170899) (lf 1843423) (lf 3244397)) (node (lf 1532059) (lf 11658900734477227950124) (lf 128108541542568) (lf 126455917625396)) (node (lf 125906229436549) (lf 745549) (lf 9445818464107210014896) (lf 125906229436549))) (node (node (lf 11074117765) (lf 1433647) (lf 14161584277) (lf 3227943)) (node (lf 7674638247921714299016) (lf 846777897163571364) (lf 1013431976446263456) (lf 92368640737296)) (node (lf 14966595739) (lf 12819292335) (lf 13429788193594314162220) (lf 16107724912)) (node (lf 127005338443943) (lf 6241755205) (lf 1728691) (lf 127005338443943))) (node (node (lf 11208351879) (lf 1450033) (lf 119311441649815) (lf 3277119)) (node (lf 3556941829) (lf 855785096552530086) (lf 59380406698020) (lf 12215148598)) (node (lf 1843361) (lf 5167947781) (lf 62129856897103) (lf 138553766936676)) (node (lf 26391030841352) (lf 7449862223) (lf 68727664902236) (lf 26391030841352))) (node (node (lf 2751602697) (lf 97318390276241) (lf 68725987057755) (lf 3342667)) (node (lf 47832446984199) (lf 12819341499) (lf 60480052314150) (lf 16912769148)) (node (lf 55528894308389) (lf 12027736550504854511622) (lf 62129856946225) (lf 55528894308389)) (node (lf 8560118005452542083208) (lf 53331750412305) (lf 140754267390142) (lf 8560118005452542083208)))) (node (node (node (lf 1335443) (lf 7315234853) (lf 1080987069898653840) (lf 3293461)) (node (lf 13892722831) (lf 1482805) (lf 14967038159) (lf 3162479)) (node (lf 10805797013) (lf 12685058221) (lf 1958123) (lf 13087719478)) (node (lf 1368103) (lf 1679555) (lf 1007715) (lf 1368103))) (node (node (lf 13221798021) (lf 4228243495) (lf 118761350267028) (lf 3162411)) (node (lf 1204243) (lf 846777897163456660) (lf 1153045214162190496) (lf 117657408552976)) (node (lf 12819062935) (lf 4228358193) (lf 132507057823917) (lf 126458199326806)) (node (lf 100617059360903) (lf 15906513101) (lf 8389615675) (lf 100617059360903))) (node (node (lf 13356032135) (lf 3288703017) (lf 999917878962077846) (lf 3227973)) (node (lf 12147925139) (lf 855784546461073558) (lf 130307497435301) (lf 14362632278)) (node (lf 303139) (lf 15369609413) (lf 16175194343) (lf 16108052592)) (node (lf 128104984289447) (lf 14027448463) (lf 68726725247036) (lf 128104984289447))) (node (node (lf 79174032212100) (lf 797232803100295312) (lf 1826911) (lf 3244381)) (node (lf 118209782145171) (lf 16845889723) (lf 131407143526599) (lf 117659019165736)) (node (lf 88253503491431971867082756) (lf 127008023044231) (lf 62129789829168) (lf 88253503491431971867082756)) (node (lf 483375) (lf 53331750395921) (lf 17249050849) (lf 483375)))) (node (node (node (lf 1409359877) (lf 12685025453) (lf 1522266157846519826) (lf 3293463)) (node (lf 13892968591) (lf 32988906012692) (lf 1843297) (lf 3309935)) (node (lf 12684845197) (lf 1135011022429913260) (lf 68727060930661) (lf 126456051843126)) (node (lf 56628540153895) (lf 1794255) (lf 811059) (lf 56628540153895))) (node (node (lf 2617319431) (lf 12819243183) (lf 52232641470535) (lf 3309867)) (node (lf 3025491222364862709779) (lf 34088551858214) (lf 15504023779) (lf 15771762704)) (node (lf 14966841495) (lf 507952) (lf 139104127590605) (lf 125359358771296)) (node (lf 8486285992611741450374) (lf 15906480269) (lf 16980598971) (lf 8486285992611741450374))) (node (node (lf 2751537159) (lf 3288670225) (lf 1794139) (lf 3211591)) (node (lf 12147925125) (lf 12416614568) (lf 1062975421309026468) (lf 15302156388)) (node (lf 1351843) (lf 1630279) (lf 16175194287) (lf 1351843)) (node (lf 101716705222821) (lf 16040845519) (lf 139105000063164) (lf 101716705222821))) (node (node (lf 95117487743109) (lf 3691421747) (lf 1576312102422495310) (lf 3211615)) (node (lf 118209782145159) (lf 1548349) (lf 1044962122311188646) (lf 15771959336)) (node (lf 95119098552453) (lf 4765294601) (lf 141303419363565) (lf 95119098552453)) (node (lf 1925293) (lf 62128917192721) (lf 3162371) (lf 1925293))))) (node (node (node (node (lf 1161947396767268868) (lf 1925307) (lf 123709085556881) (lf 3260675)) (node (lf 11610988677) (lf 92484965266054652776169490) (lf 15101321431) (lf 3309923)) (node (lf 180232) (lf 8389107765) (lf 132506789404841) (lf 117659824472116)) (node (lf 99517413499013) (lf 5369282568) (lf 141303419314353) (lf 99517413499013))) (node (node (lf 4630814725) (lf 15906349229) (lf 14430134419) (lf 3326245)) (node (lf 114910844559501) (lf 101716973740181) (lf 6510313552) (lf 3277179)) (node (lf 103364428988556) (lf 12819325111) (lf 68726792429645) (lf 15033983072)) (node (lf 88859811084653856798556166) (lf 5436448837) (lf 2056371) (lf 88859811084653856798556166))) (node (node (lf 10134560903) (lf 16040583343) (lf 47834259308566) (lf 3227955)) (node (lf 7748434236364146507923) (lf 101717107859607) (lf 55531981545509) (lf 12080021539)) (node (lf 999903581619536014) (lf 1859779) (lf 9298240007368015970476) (lf 126459138850916)) (node (lf 26940786647049) (lf 7449747535) (lf 68727732019293) (lf 26940786647049))) (node (node (lf 2751537157) (lf 97318524493969) (lf 16846151899) (lf 3244363)) (node (lf 5838659591) (lf 8254890043) (lf 60480052543558) (lf 16107044899)) (node (lf 29140078370853) (lf 6912794631) (lf 8855513644349823500462) (lf 29140078370853)) (node (lf 6789194545579406164104) (lf 7583965263) (lf 16846282943) (lf 6789194545579406164104)))) (node (node (node (lf 1204359) (lf 4094042157) (lf 1008921229322190992) (lf 3350935)) (node (lf 96216999387271) (lf 12550856883) (lf 14967070935) (lf 3260781)) (node (lf 1794203) (lf 12685107381) (lf 131957033582760) (lf 15772057652)) (node (lf 6641602578041397330052) (lf 745551) (lf 8892402629997261095088) (lf 6641602578041397330052))) (node (node (lf 13221601413) (lf 3288719399) (lf 14564237461) (lf 3260711)) (node (lf 7674638256168252850316) (lf 846777897163571348) (lf 1153045214564909216) (lf 98965710602256)) (node (lf 12819112087) (lf 12819292335) (lf 13429788191944442740780) (lf 16913031292)) (node (lf 100616656707719) (lf 7315497029) (lf 137454121795762) (lf 100616656707719))) (node (node (lf 13355835527) (lf 3288719401) (lf 122609976533143) (lf 3326271)) (node (lf 1243022085866012676) (lf 855785096552530070) (lf 55531914428452) (lf 1597475)) (node (lf 15100813457) (lf 6778560517) (lf 62129856897071) (lf 15772467302)) (node (lf 26391030824968) (lf 14027448519) (lf 68727664902204) (lf 26391030824968))) (node (node (lf 335881) (lf 132503030833321) (lf 68725987057741) (lf 3277139)) (node (lf 10256777044238822162438) (lf 12685107379) (lf 131407277777095) (lf 98967321215016)) (node (lf 55528088969221) (lf 127008023109831) (lf 62129856716849) (lf 55528088969221)) (node (lf 8560118009301034123400) (lf 6510223437) (lf 140753462083774) (lf 8560118009301034123400)))) (node (node (node (lf 1597587) (lf 4094009357) (lf 1728595) (lf 3326229)) (node (lf 113811198713999) (lf 29140480991253) (lf 14967038159) (lf 3211631)) (node (lf 12684894363) (lf 139100905971885) (lf 1925347) (lf 117659958689846)) (node (lf 30239724216359) (lf 1794253) (lf 1007699) (lf 30239724216359))) (node (node (lf 7231862348606289805445) (lf 7449468967) (lf 14094467220) (lf 3195179)) (node (lf 1543675923) (lf 1499191) (lf 1859683) (lf 123154966773776)) (node (lf 14966841499) (lf 4161241136) (lf 139104396091597) (lf 15772336214)) (node (lf 127005875364007) (lf 14027432077) (lf 1702428837122097210) (lf 127005875364007))) (node (node (lf 7305658333200028598407) (lf 62125695672361) (lf 999917328870719638) (lf 3293509)) (node (lf 12147925125) (lf 101717107974313) (lf 1062977070778040516) (lf 15033172003)) (node (lf 319523) (lf 13758931077) (lf 132507192058063) (lf 16913358972)) (node (lf 101716168335497) (lf 14966972615) (lf 140754468946156) (lf 101716168335497))) (node (node (lf 92368171745412) (lf 1080961229026328744) (lf 53332690034775) (lf 3277149)) (node (lf 12282159239) (lf 12550824091) (lf 131407143297191) (lf 123156577386536)) (node (lf 88255274378863047984037892) (lf 963883583311200390) (lf 508967238280806448) (lf 88255274378863047984037892)) (node (lf 1342104577880981538) (lf 7584096337) (lf 17248952545) (lf 1342104577880981538)))) (node (node (node (lf 2483101701) (lf 15906250925) (lf 1761491) (lf 3178789)) (node (lf 1187857) (lf 29140413874196) (lf 53332690051153) (lf 3342703)) (node (lf 12684796045) (lf 1564735) (lf 62129722662989) (lf 15772074038)) (node (lf 56627600613383) (lf 1925327) (lf 679987) (lf 56627600613383))) (node (node (lf 4764803079) (lf 16040468655) (lf 47834326425623) (lf 3326251)) (node (lf 10134659219) (lf 34088551858198) (lf 8634112179769926238370) (lf 131951059927056)) (node (lf 855771900466610318) (lf 491568) (lf 139104127590573) (lf 126458870415456)) (node (lf 8486322024707295297670) (lf 1062963875027648652) (lf 2056411) (lf 8486322024707295297670))) (node (node (lf 73735) (lf 7583703081) (lf 6376104027) (lf 3227975)) (node (lf 1237015) (lf 1531963) (lf 1062977070777794724) (lf 15435874339)) (node (lf 1368227) (lf 5839118407) (lf 132507191861423) (lf 1368227)) (node (lf 128104984289445) (lf 16040714383) (lf 140754468831420) (lf 128104984289445))) (node (node (lf 112709673787525) (lf 3959857203) (lf 123710025195735) (lf 3244383)) (node (lf 963870385950048390) (lf 4094124085) (lf 1071984270166769830) (lf 131952670539816)) (node (lf 125905692598437) (lf 5436399625) (lf 132507192107185) (lf 125905692598437)) (node (lf 1433763) (lf 132506252353743) (lf 3187075) (lf 1433763))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xad23adc3630885 0x1d7606b8187062a 0xad23afc289059d 0xb023b0c0d70302) (w 0x11223b1c4eb0b3a 0x16ac27d476586c6 0x1da607481028ecf 0xacc0c1817b0a89)) (q (w 0x1dae2d6842d0772 0xd6a3b6c5a50bd1 0x10c421985310066 0x1dbe21085bb0bae) (w 0x10ca3b8c59f0889 0x1dd62eb87738b4a 0x175a3bbc27d057d 0x1a6c31747798b72))) (q (q (w 0x1dee25c84e68c5f 0x1a3a3bec6a50cc9 0x16e42ed468f8d36 0x1e0619882d28eff) (w 0x135a3c1c331059d 0x9f414f47858a62 0x1e262dc85d88f0f 0x5ec0c187490411)) (q (w 0x6cc02b478b82ba 0x1e3e2fa877e8f1b 0x1e4600f801d0f0d 0x17723c9c31f0679) (w 0x9fc19247958a36 0x1e6629885de8f2f 0x19aa305c60b0c39 0x7dc1c8863d0d06)))) (q (q (q (w 0x14542ae82088c3b 0x7dc307863e8f37 0x1e7620f84328c7f 0x176a3cfc59d099d) (w 0x11d425247a18632 0x1e9610d82088f47 0x31a3d3c5b90f41 0xc6415747a98216)) (q (w 0x1eb60d582d28f57 0x1eae06d82890f55 0x10da3d7c3290411 0x1ece15987b18b5a) (w 0x177a3dac4b9099d 0x16b416847b78a36 0x18f631e81f68f73 0x11aa3ddc3b90b15))) (q (q (w 0x1b32214c4290222 0x1ef60af816105a2 0x16ba3dfc263067d 0xd241c145c38b86) (w 0x1f0e2dc85e88f83 0x1c31c86a10c05 0xc4418b82088f8b 0x1f262d385f08f8f)) (q (w 0x13323e5c27d0535 0x43c23547cd8b2a 0x1f4614582088f9f 0x16ba3e9c53d09b1) (w 0xaba3eac2930b7a 0x9f415e47d785fa 0xc4c18d82088fb3 0x1836307860c8fb7))))) (q (q (q (q (w 0x822307c28d018d 0xac415783270442 0x16ba3eec2890ebe 0x5b40e447df851e) (w 0x1f8e14782088fc3 0x133a3f2c0d70251 0xfdc25347e782da 0xf3c29d83a28fd3)) (q (w 0x1fae1a185930b1a 0x1fb62c9821f0b15 0x8222a4c58b0a92 0xc1c19f47ef8b82) (w 0x1fce29285ce8fe3 0xb3c3fac0df020d 0x181430180068fef 0x181608681428c07))) (q (q (w 0x41a3fcc2fd0ba1 0x10942e1406980d2 0x1fee03783848b87 0x163a3fec3070ba1) (w 0x37c08147ff8a36 0x200e1d785cc9003 0x57c0db87e3059d 0x201614482ac8fc7)) (q (w 0xe1a403c1ad0411 0x7da404c06f07ee 0xfe425347c58f8a 0x5941a484da9017) (w 0x203e2cc829c901b 0x7da3fec7fd060e 0x167415e46398c72 0x204e2ca84ca9023)))) (q (q (q (w 0x822333c6670721 0x174240ac315061e 0x124c3e748178b2e 0x97c3f048198b7e) (w 0x206e0a580b28fc3 0x8aa40ec221055d 0x1ac356481f8102 0x14fc26c482180de)) (q (w 0x17fc2fe80069047 0x17fe06f84488bfb 0x17c23f7c5190fdd 0x39408348258926) (w 0x20a62dc85ea904f 0xb02415c31f0585 0x324219482d84fa 0x20c61ac84da905f))) (q (q (w 0x17c2419c51d0b99 0x33408448358662 0x20e60b681ca906f 0x2ba41dc10b0249) (w 0x9ec167483d8102 0x21061ac8438907f 0xa74421c0c9086d 0x211e0378838908b)) (q (w 0x212621182910b5d 0x17c23d4c0d30f51 0x1fbc104884b8656 0x213e0878124909b) (w 0x16ba428c41f08a5 0x19f217bc2f905ee 0xbe623e83910efa 0x212a3bec2f10639)))))) (q (q (q (q (q (w 0x97419f484b8b82 0x21561a4843890a7 0x133242bc3cf0959 0x216e14f88598b3a) (w 0x139a42ec06f0399 0x2186223885f8b36 0x2c2431c3fb070d 0x20409448658126)) (q (w 0x21a62b1820890cf 0x17b2435c48308a1 0x12e4274486d891a 0x21c6111812890df) (w 0x13ea439c59b09d5 0x9040de4875897a 0x1ee62d687b9059e 0x173a43bc51b0bb1))) (q (q (w 0xd7428048798a3a 0x12d61f184b490f7 0xe2243ec38109a1 0xd8c275487f87f6) (w 0x139a441c4b91103 0x21cc22348858a96 0x22261ae84ea910f 0x2142445c10d05f5)) (q (w 0x434092485188b2 0xd8c4398442911b 0x223e29885d890e7 0x1e92448c363088d) (w 0x12c27e47a5847a 0x225623a81469127 0x1a44bc35d070d 0x140c27e460d8c1a)))) (q (q (q (w 0x1b41c44899897a 0x22761fd857a9137 0x2c244fc093028d 0xcbc3d748a1811a) (w 0x228e0c682b08f5f 0xb42452c54b0bd5 0x229e144875f0482 0x114a40ec81d0561)) (q (w 0x97435f48a9890a 0x12e427548ab84be 0x1f7645387dc915b 0x1fba453c2230159) (w 0x12f427c48af847e 0x17b42ae87ee9163 0xcac2f648b38bde 0x64245ac7ef0412))) (q (q (w 0x22de0ae802d0446 0xde22b3c5150acd 0xd1c25f43798686 0xdde1a18376897f) (w 0x6ea1adc34106b5 0x57c0df41bb82be 0x6f60af81bc837f 0x151a2a2c5130a89)) (q (w 0x5740c845478a26 0x63e0ae818e8323 0x1e920c9c15d0325 0x55c0d247a582ba) (w 0x6a60ab81a8834b 0xa1a0d3c157034d 0x5540ba428782b2 0x5de0aa817682eb))))) (q (q (q (q (w 0x1faa0bcc15502f1 0xe843b747eb83fa 0x1dae289876a8edf 0x1a3cbc27d0f2d) (w 0x180400346098c12 0x1e30380068c03 0x7da303c63503ed 0x18ec0fb46358c6e)) (q (w 0xa1e323828683ef 0xe4231bc6630721 0x19a41c8463b8cca 0x198e33583908c8f) (w 0x10721c8c66d0721 0x1a2425d441d8cde 0x12ee34384ba8ccb 0x18622dbc6a70b6d))) (q (q (w 0x1a8c31446198d46 0x196e351865a8c53 0x181a334c6a30d29 0x1a8c31b46078d46) (w 0x188635286208c6f 0x1802335c6a50ce5 0x1a9431a46018d4a 0x18ee352863a8c6b)) (q (w 0x188a309c6a10c25 0x1a8431646238d42 0x195635086548c5b 0xa1a32fc6a10cbd) (w 0x1a6c00342878d42 0x7de34d81f6800f 0x1852323c69b0c8d 0x1a0c32b46158d06)))) (q (q (q (w 0x198634186608caf 0x1822336c6830cf1 0x1a0c33146098d06 0x193e328864e8cc7) (w 0x18ca313c6510c4d 0x194430b46338ca2 0x191632886448c2f 0x621cdc39b0031)) (q (w 0xd0400c4345868a 0x194636780188683 0x621a1c3430031 0xe5400c4347868e) (w 0xe861d08018872b 0x62337c6f30031 0x1cbc00c46738e52 0x1a0e39680188cf3))) (q (q (w 0x62343c7250031 0x1cac00c46898e2a 0x1a6e39380188d2b 0x62350c7050031) (w 0x5c1d140198d66 0x1a8e36883a2802f 0xe8a006c00d0745 0x1b9435140138026)) (q (w 0x12fe0b184be8747 0xd1a328c1530ca1 0x56c332434782c6 0x12ee0ad84ba8ccb) (w 0x19ca337c6c50cdd 0x1bb433c46738dba 0x1a0e37486828cf3 0x1a22343c6d50d0d))))))) (q (q (q (q (q (q (w 0x1b8434a46898d9a 0x1a6e36c869a8d2b 0x62350c6c90d41 0x1f8c16940198d56) (w 0x1a961cb876e8d47 0x216a353c59d053d 0x146c26e46b382da 0x1b460b684d08d9f)) (q (w 0x1bce0b6879f0535 0x1c16140827f0f89 0x1c56150829d02d6 0x162a392c1b109f9) (w 0x176a2c5c533080a 0x1ca62a28727844e 0x10cc21c83b90b4a 0x9f414e472b8eea))) (q (q (w 0x98c28e889c8e5b 0x8441d7861c8e5f 0x1c323b7c4cd099e 0xd94301477586c6) (w 0x1f8e22284490836 0xac242dc2630679 0x1ca42eb48b98302 0x12241ff84aa8e53)) (q (w 0x10c41dc87289177 0x1e9245ec7790b72 0x7bc0f682cd0652 0x6c42aa85070ece) (w 0x1e960d884fa8653 0x142425e88bf8aaa 0x22be10e88ae9183 0x10da461c16d0535)))) (q (q (q (w 0x166446148c58692 0x16542e648c790f2 0xfdc1c448c9899a 0x23361f984a69197) (w 0x1742467c47508ad 0x67c3e2480f901e 0x16e42f648d18332 0x181c324830c91a7)) (q (w 0x19260708602861b 0xe4246ac06f0211 0x177246bc3eb07e6 0x20c15985450b4e) (w 0x236609488b70102 0x21ba46dc51f0ae5 0x186c07748dd833a 0x1e542bd48df800e))) (q (q (w 0x238e145888a91c3 0x239608382bb0399 0xaf40b782830f89 0x97c19f48e78396) (w 0x55c0aa81c891d3 0x124421287ce91d7 0x3cc06348ed8b76 0x42c14688ef884e)) (q (w 0x1ec33988f181a2 0x23d6003861a91e7 0xafa47bc4c90711 0x23ee07088f9850a) (w 0x234a472c06f11c9 0x131c2d048fd8932 0x24062cf82be91ff 0xaca481c4990be1))))) (q (q (q (q (w 0x11ca482c0c902ca 0x117c483c6370ce2 0x242e0ce84ea9213 0x594486c06f039d) (w 0x244606d8432921f 0x15ea489c0dd0865 0xe2448ac1cf0992 0x2ca48bc06f07ee)) (q (w 0x66c160491980f6 0x247628d85729237 0x247e04680810151 0x5540ad84cd0db5) (w 0x248e1e685729243 0x41a324c0e50c91 0xd24421492580de 0xfdc1c48109124f))) (q (q (w 0x1474265492980de 0x19cc47987e49257 0x1f964788147011a 0x6a2479c3f70af1) (w 0xd6a496c4cd0972 0x4a421b83bb005e 0x24c620f892f81b6 0x24ce2e885b305f1)) (q (w 0x174249ac2830b41 0x107c49449378b6a 0xacc2d6892e9253 0x245a45bc129116e) (w 0x24a4399891784be 0x153c0cc84e89253 0xacc14482da9273 0x1040e5493b856a)))) (q (q (q (w 0x14b249ec05d020e 0x84449fc6370d16 0x250e108852c9283 0x25162fe8611019d) (w 0x234a4a3c5f30f85 0x9408449498662 0x25361a789449297 0x24f402184c90ff5)) (q (w 0x14b4345861901de 0x41c08480b70422 0x17cc469461980de 0x3bc1a788f4929f) (w 0x42405b893d09a2 0x18e247ac06f020e 0x1f1a143c2e9050e 0x25460af8515048a))) (q (q (w 0x237c02188ff0ff5 0x24ec17e8339050e 0x118c47a816502de 0x93c12a82f908c2) (w 0x32405b86191242 0x1bc1f78109020e 0xf1449481c1052a 0x17f40ac85a08c33)) (q (w 0xdb43fd834f0986 0x19a4127855111ba 0x1a2c23084630cb6 0xf14108852d127e) (w 0x41c0728109016e 0x253426844c380de 0xc8431e452d816e 0x70c0b788e70c12)))))) (q (q (q (q (q (w 0x248412782550a5a 0x41c05b80e50986 0x186403783ef0212 0x129c2518929052a) (w 0x3f407a86788987 0x186632283908a5b 0x239e118822f0585 0x72a47ac16f0395)) (q (w 0x175247fc15702aa 0x2536294893f841e 0x24da47fc06f11fd 0x23741b649538602) (w 0x41a780ef0ff6 0x42408380b7019e 0x1fea4aac55100de 0x204c2e6495786da))) (q (q (w 0x25524acc527074e 0x185430586610d3e 0x129c1e2863d0c7e 0xa5412788ff12a6) (w 0x130e2618929129a 0x128a330c1651275 0x10c27544c38986 0x8cc117886e929b)) (q (w 0x256e25c84cc92ab 0x25761e483cd09cd 0x23524afc06f0395 0x18c4a54961928a) (w 0x2536020894c9297 0x164a4b1c31f0579 0x12e426545938aaa 0xeb41d884d092cb)))) (q (q (q (w 0x25a607d82d492cf 0x24ea4b5c19512bd 0x117c17c496d8632 0x25c61d884ca92df) (w 0x10da4b9c4b91299 0x1fec1a48975883e 0x32446f804312ef 0x41c084816f016e)) (q (w 0x250c4964979838e 0x183430086930c56 0x24b60e58109016e 0xce24bdc3190bb9) (w 0x24b24bec31f05fa 0x24944b3893d00de 0x18a40d4492d849e 0x133c4a184b90d16))) (q (q (w 0x18c4a581cb09a2 0x25e449e8967125a 0x18a612784c31252 0xbf419c83210c71) (w 0x3940648603056a 0x5bc083810901c2 0x9541278165038e 0x11cc1c78956925b)) (q (w 0x1a2c348865b0cda 0x72c268819d1286 0x3844b080631296 0x24b449e8967124a) (w 0xa5431482b705b6 0xe3e26189290382 0x17cc2dc851b0bad 0xe3c37586e71242))))) (q (q (q (q (w 0x1bc1c3438f9252 0x18c430580ee8c53 0x182e26784b90352 0x196e294820f0b9d) (w 0x231620f80db1189 0x24b60aa815b099e 0x171e2e384c50b41 0xe1a409c8130b9d)) (q (w 0xf9431b494387ca 0x25143088043070e 0x41c08480b7019e 0x11bc14a81c702de) (w 0x2512308c92d08da 0xd41a04957816e 0x252c30581ca92f3 0x2352305c00300c6))) (q (q (w 0x24b414a860b12ae 0x2582305c925127a 0x172c19c496181c2 0x252c0e584d10576) (w 0x182c492896100c6 0x24b414a824f127a 0xe3e261838f0c22 0x196a261c3f90711)) (q (w 0x3ba305c5290f9a 0x8c1b681cb033a 0x2dc4ab861b0cbe 0x42432386670086) (w 0xe241c283e5020e 0x36c4ba834900de 0x1b6c14a846f08da 0x52c49740ef871e)))) (q (q (q (w 0x1ae420f83190c23 0x324159461b84ba 0x197e02e88268cb7 0xe3c077861b0e99) (w 0xe144a5835281df 0x115c1ae806f07de 0x37c492461b883e 0x5e449e860c92c3)) (q (w 0x41c084894b016e 0x196403783850c4e 0x258422b861b06ba 0x186e20f86db052a) (w 0x67449ec0230395 0x11d412a861a9297 0xe4230dc4a3094e 0x4c339496187de))) (q (q (w 0x17324bfc00d002e 0x84449f49818a56 0xe3c077861a927f 0x17c42aa85fa81df) (w 0x18c0e7438f8bda 0x32446a461b82de 0x261606e86789307 0xb524c3c1950399)) (q (w 0x32433049898372 0x1292330c109039e 0x36c21b498b87ca 0x5744bc498d883e) (w 0x19860e0866092f3 0x1f0a4c7c5b10be1 0x14e43c449918ab6 0x100c0574993862e)))))))) (q (q (q (q (q (q (q (w 0x17cc3bf4995812a 0xbf40378660932f 0x14aa077c0ef067e 0x1802330c6630d22) (w 0x140432e819511ea 0xd74270855506da 0x133c0b7895686db 0xf0c1b687350972)) (q (w 0x16a41c283890086 0xa5421c84330692 0x2dc06486d30e72 0x116c03781070212) (w 0x3bc3998929093a 0xdb611c833c81df 0x197612782550c79 0x13ea494c0db12d9))) (q (q (w 0x264a4b6c559036e 0x4c34349938be6 0x266639b8017001a 0x36c45b499b8936) (w 0x267e05b80ce933b 0xc924d0c9530c39 0x52c4ce49a38c9a 0x269e2d185f0934b)) (q (w 0xe124d4c41f08ad 0xd2c1c849ab869e 0x26be03d80ae935b 0x17624d8c3c50945) (w 0x26ce10487c70a72 0xd6a4dac3490709 0xccc45949b7801a 0x222644484569373)))) (q (q (q (w 0x1e0a23ec45f08f9 0xf642f849bb81f6 0xfd61fa84a6937b 0x17a24dfc3f90949) (w 0x57415649c18a32 0x14544e049c382c2 0x27162d382b09383 0x271e06f835d08ad)) (q (w 0x1d5400b80130d05 0x272e06a83429393 0x12fa4e6c49708a1 0xbf443b44bf8a2e) (w 0x273e213834490ef 0x4a24e8c55b0a91 0x14dc3bc49d38106 0x9ac04980ae93ab))) (q (q (w 0x157419985ea93af 0x36c40a82ae93b3 0x277604680a893b7 0x163a4efc19d0aa5) (w 0x86c1d985af0bc2 0x6441ad84b70a36 0x59401a84cf09a2 0x1864132421b8692)) (q (w 0xe0c252806b0792 0x14a42c783e30712 0x8b42ae824d0a36 0xbf440a833f1026) (w 0x36c1a4821b1276 0xb5c36286fd131a 0x11b423785690512 0x1ac2614619883e))))) (q (q (q (q (w 0x184620f86108987 0x27861c183c90949 0x163c32183e30c76 0x157428d852904ca) (w 0x205419f8813045a 0x1ac4139861105fa 0x1c7c4c683490986 0x15a430c86f10d9a)) (q (w 0x1c6a30cc46d08de 0x18644f1c6f905ae 0x1ebc2ae898e8c33 0xbf418a88150ba2) (w 0x24ec10d8974931f 0x1b1414480db131e 0x128c20f84750dfa 0x82210dc0ef05ae))) (q (q (w 0x16bc14582a5103e 0x15542f08815097e 0x5d2152c58f0aba 0xe441a7881f8c4e) (w 0x16542d982130996 0x27962e688c90baa 0x133c08485ad1209 0x20541bd837f054a)) (q (w 0x155438e84b909ce 0x146c2c7854b0aba 0xfbc358827313ca 0x129c1f183f907ca) (w 0x86c37886cd0e3e 0x12742fd82950c32 0x278210dc0ef13c6 0x8c4132461987ca)))) (q (q (q (w 0x14a42e5833f0672 0x59417e893a920b 0x191448284d11026 0xd2426186190722) (w 0x11bc23680db131a 0x4244cf810693c3 0x1ab24cfc34f0702 0x184607783f90c22)) (q (w 0x18424f3c05f020d 0x11d437e86c5131e 0x15a44f084a3094e 0x2682308c2d701de) (w 0x17244aa85a108c2 0x17c418f8339067a 0x11d425c827b0b4e 0x16c43fc498f8a52))) (q (q (w 0x36c4c785af0566 0xf941f789e5083e 0x1b2c14a84a70946 0xe4432289048ff3) (w 0xd2426186190996 0x1fe4237846d131a 0x78425f871d0972 0x160430886f10a0e)) (q (w 0x12742fd85690436 0xcf210dc0ef13c6 0x1ec34a458191ce 0x23c405880b3011a) (w 0x1fe635d86118296 0x263e0ab81590581 0x9ec4d0c0db0565 0x118449985a105fa)))))) (q (q (q (q (q (w 0x129c1e282f90b66 0x25643fc84b90946 0x278e25383f9094e 0xcf24f4c37f020d) (w 0x149c26549eb92aa 0x188c0ba49ed8696 0x7844f149ef8046 0x16142c381e50a0e)) (q (w 0xadc16d849d0bf6 0x1aac42641e18436 0x9bc13982690d7a 0x23c41a245858b1e) (w 0x1aec0388073054a 0x155428a87f90dc2 0x128c23a85850b06 0x27a22c1c4a707c6))) (q (q (w 0x12e42d084e70572 0x16142a5858310de 0xbe428d85b308c2 0xf8c077829513ca) (w 0x128c1e2847512b2 0x12742fd84a707f2 0x78410d82b705b6 0x4243c5865a83c3)) (q (w 0x1f94032827b0656 0x8bc06f8649057a 0x8b4191833d11ce 0x1a2c346814b0c0e) (w 0x174410c82fd0a56 0xbe435c85b30b9a 0xfbc1fc83e508ea 0x1b6c4a984a70946)))) (q (q (q (w 0x12742fd856903c2 0x78610d82b705b6 0x184c482899f0995 0x11bc31d86670c86) (w 0x1fe215cc3f908da 0x160e2c381e50a0e 0xe14184806502e9 0x267c1ae881309a2)) (q (w 0x184c31184f9120a 0x18ec33384b70c86 0xfe4236846f0572 0xd6a32dc5690aaa) (w 0xa9401586ab8772 0x2634139841f0ff2 0x196c35d874f0dc2 0xfe41f182950b06))) (q (q (w 0xa9425c82b8854b 0x1292152c569052a 0x11bc07782a505f2 0xc8c31a42a588da) (w 0x241419c86430642 0x25722c1c5290b96 0x231430c46db8972 0x12742fd82a50fcb)) (q (w 0x78410d82b705b6 0x1fe64ae84a4854b 0xccc12581d70161 0x24bc40a855d0126) (w 0xfe435c82730296 0x75e3a486dd07c6 0x75c252861905f1 0xa9420f898d0692))))) (q (q (q (q (w 0x17ec0f0846f08da 0x86c15b82db093a 0x78632b869083af 0x7aa10dc9b1094d) (w 0x68415e42a580b2 0x68c16046918646 0x18e43048649109b 0xf0c27349b18c7a)) (q (w 0x1fe63fc89e3878e 0x1ab449982fd1349 0x129c25183ef07f2 0x1be42b489e10436) (w 0x2696077849d0bf6 0xfe42c2851b13c9 0x141c2aa895907c6 0x1c434a458588ea))) (q (q (w 0x1aec13988f10c22 0x133c1c0810893c3 0xabc15680c902ca 0x278425c85a104f6) (w 0x16cc23082fd0ec2 0x25641f182f91266 0x24ce25184a707f2 0x24ca4f2c6970aa1)) (q (w 0x128c25382950b0a 0x22822c2c0ef0436 0xbf43b0867300e2 0x16cc139814b0ba2) (w 0xfe417c88f10d72 0x129c25183e307de 0x196a10dc5850436 0x1f5c40945858a0e)))) (q (q (q (w 0x267c482828901b6 0x12e430b86450e3a 0x11bc14a82b90722 0xf942c283f908da) (w 0xbe230bc569052a 0x185c32dc4a50fca 0x185e236846f01de 0x173c4f082fd0ec1)) (q (w 0x160c15c85950972 0x15a414a83f90b0a 0x185c07783e3125a 0x11bc32d83e50436) (w 0x2ba15cc21b08da 0xccc0498145023a 0x52c1f1892f102a 0x9cc17c84a50932))) (q (q (w 0x1b7426186190d72 0x26341a4841f0e92 0x86c237846d0572 0x141c2aa858e8437) (w 0x96612c833e8573 0x17ec0eb821b1349 0x141c45f41d7893a 0x160e2a584e88437)) (q (w 0xdda2c2c3070b9d 0x113e02983d7089e 0x15d230bc0df05a5 0x17e42eb465b8a3a) (w 0x1f5e131889c8ec3 0x175a3f2c4750885 0x1474409489d8a62 0x174e29385d29143))))))) (q (q (q (q (q (q (w 0x2282449c0491125 0x13dc0de48a1860e 0x129245fc055048a 0xd84273490587ee) (w 0x20740c8492d8a9a 0x20405949338562 0x269629f85dc933f 0x13624f0c421086d)) (q (w 0x13624f4c5350312 0x3dc33749f1897a 0x39c30649f381e2 0x199c1c887e301c6) (w 0x27de1a4843093eb 0x21fa4fcc4590f39 0x1ac431487f80d6 0x228e06b88a290c7))) (q (q (w 0x27ee23684770945 0x24fe184893f067d 0x27f60ab81590579 0x231a4ffc0e9088d) (w 0xcc21948c7860e 0xa344bc40338862 0x280621b82b5055e 0x51a501c55d0bdd)) (q (w 0x12b2502c5ef0492 0x102c2584a07829e 0x282e2aa85e89413 0x17ba241c48310ad) (w 0x28362ad88578912 0x17ba507c5610a01 0x126c2f74a11891a 0x16e44ec4a138ab6)))) (q (q (q (w 0x285e24d85ec942b 0x114a259c14f0965 0x132a50cc45100a6 0x9cc0f54a1b8b92) (w 0x3e422b4a1d80b2 0x288629884d8943f 0x115a511c06b020d 0x26c0a34a2586e2)) (q (w 0x289e21184328137 0x136a514c2290a8d 0x16fc2354a2b897a 0xc243f9446b8902) (w 0x98c1fd85788fe7 0x28be1138546945b 0xa6a518c25f0af1 0x20c0594a33860e))) (q (q (w 0x17cc50a4a358812 0x157e2af858c942b 0x114251bc1c10a19 0xc7c16a4a3986f2) (w 0x28f60d881ec9477 0xb5251fc7930be1 0xc7c19b4a418662 0x1e662fc87989487)) (q (w 0x16e429885f30bad 0x291e11b8550948b 0xb42524c5f50ef1 0xa241584a4b8362) (w 0x293e2a58828949b 0x2642528c4850bd1 0x18b40d449918912 0x295616b82ae94a7))))) (q (q (q (q (w 0x295e16b81831499 0x152c3e4c7c91481 0x296627584e7032a 0x274252dc3070671) (w 0x27462fb839307fe 0x238a52ec7710581 0x1fbc40a88e38656 0x297e138826b0412)) (q (w 0x11542298375139d 0xdd4046878c88ab 0xec422f83908f1b 0x29862aa84fe939f) (w 0x139c27582370349 0x299625e872494c7 0x299e21180d50c1d 0x29a62d285f510d9))) (q (q (w 0xafa535c7af1051 0x822536c0e90ee2 0x176c2eb822705da 0x1d5400689c885db) (w 0x1c16382829c9393 0x7aa537c30b0ba1 0x29c6039817d04da 0x2992539c54109b9)) (q (w 0x246c0bb4a658a0a 0x18e4304862301da 0x8542ea4a758c7a 0x9241ef856694ef) (w 0xc2c53b829a8493 0x5540ac8a3287bf 0x35c3284a778d8e 0x56c0ab888094f3)))) (q (q (q (w 0x22e606e88b89103 0x20740e887af0599 0xa2437181530562 0x3dc16841d185ae) (w 0x74406a8651035e 0x154253dc28905ae 0x23fc36146698cd2 0x29f253dca7b14fb)) (q (w 0x74653d80dd03a2 0x1eaa475c25f11d5 0x34453c47ab85ae 0xb5c14482d1035e) (w 0x60401481ec94f7 0x7b607b86508053 0xb5c0e882cb0052 0x14453c41d1817e))) (q (q (w 0x29ec05f81d1059a 0x20520e8c2d70512 0xb4a165c6e302a6 0x3c40f64a7b865a) (w 0xb2c0d5832d05a6 0xa2415782b10302 0x11120e8c1d105ae 0xb2e2f881ed88ea)) (q (w 0x1b7a43ac1b710e9 0x74453e48819102 0xc7c24288d283a3 0x16b41584a7f93fa) (w 0xb0407486d29503 0x17d40ac815714fe 0x263a53fc1d10d96 0xc7c47e4a8381d2)))))) (q (q (q (q (q (w 0x155441448fd93fa 0x3a447e86d2950b 0x1b2c0ac81570582 0xbf42ee48fd83a2) (w 0x15ec19f851b150f 0x1f421fec26307fa 0x54c15a82af02f6 0x30417d47d18dc6)) (q (w 0x5ec15486510412 0x30637181530302 0x194427784f70051 0xab42d6828d08ae) (w 0x1e32014c7d10182 0x1f1c01440c180e2 0x13a436f85630182 0x1b4c24c85f10a96))) (q (q (w 0x1b8c0a9815701d2 0xc7c4c780df02b6 0x1aa44fe88eb0d86 0x1b9c0e886cb07fa) (w 0x1b5c47e85b90be6 0x13d422b402994fe 0x109c53c42a98b5e 0x1942153c2a70552)) (q (w 0xacc1548181084e 0x13bc27b8a708553 0xa2c22b86510412 0xa9c15485ad051a) (w 0x1b7c2b180c10f8e 0x12642f8854b09d2 0x1aa401480e90da6 0x23ac18f86c307fa)))) (q (q (q (w 0x1b9c4c780df13fa 0x54c0ab85f30b72 0x744365815b0dc6 0xa647e8a7f0dae) (w 0x17ba153c6470839 0x1b2a154c54b08ea 0x214220ec1d11506 0x107436984278932)) (q (w 0x136429a87ee89eb 0x140c2d18183035a 0x75c28184fb14fa 0x15542f885ef0b46) (w 0x126401486eb02a6 0x13d436b841d0da6 0xb0406f89fd063e 0x744365815902ae))) (q (q (w 0xfdc46283828ca3 0x17b42d2845706ba 0xa432886e70bf6 0x1b5c20e86d30932) (w 0x37c4fe831f09ea 0x1b2c0ac81570582 0x55c2c1402983a2 0x169444444f582b6)) (q (w 0x12640ad84f50be2 0x27f418f841d0da6 0x5640ab82c101be 0x1b7a0abc1d10d96) (w 0xdda014c1570052 0x29da0abc4fb07b2 0x152c2b9415b8052 0x10760ab872483a3))))) (q (q (q (q (w 0x151227ac2fd0f6d 0x176a2c1c3bd0452 0x169421b465185fa 0x1b7e06488548d53) (w 0x11ca3c6c2fd0535 0x3dc0a347b78752 0x2226147888a8fa3 0x141427d85630412)) (q (w 0x54c3d784bd0362 0xf8c25241538dc6 0x54c44046e388ea 0x1b0c36589210a7e) (w 0x17cc37388eb1506 0xbf42ee851b0bb6 0x5540ac85b90536 0xa4363815b0dd6))) (q (q (w 0x16e43c685da82a7 0xa4363815502b2 0x1f023c6c15b0dd6 0x1baa440c97507ee) (w 0x56e3c685f302b6 0x1b2a375c5fb0f19 0x1ddc0f885f1058a 0x134c26a854b08ae)) (q (w 0xcd41ae80590202 0x24842b98475049a 0x129447083830712 0x25d42ee83490a36) (w 0xa6c17e86eb0b72 0x54c369841f0192 0x56447f86c3053e 0xfdc01486c702aa)))) (q (q (q (w 0x11640ad86d70dce 0x1e720adc1530da6 0x56c0a986d30192 0x1b1c0aa8159053e) (w 0xef451440298052 0x5562f98a8482a7 0x3020acc5f71175 0xe7c4e840c181f2)) (q (w 0xb162fa88bc82b7 0x104a305c20d0c15 0x2562209c4150726 0x12e43f344158752) (w 0x160e2c181288d87 0x25343e246c78bbe 0xa6c11882e1016e 0x1f6416081c9053e))) (q (q (w 0x1b2e014819d04fa 0x1b2c0e4820f0535 0xa7a365c19d04fa 0x72c13e86cb003a) (w 0x1b2e0b684b9033a 0x1f0a369c173053d 0x17dc50446d78bea 0x1bae0ce82c08dcf)) (q (w 0x1e3620d80e3088d 0xb8c15e479d86c6 0x204427442e385c2 0x139a3e2c2330462) (w 0x204625c87e786c6 0x25fa445c0e90209 0x16e42d748bb8e92 0x231601e81a4917b))))))))) (q (q (q (q (q (q (q (q (w 0x11ea475c0e30889 0x10e247ec63b0cfa 0x147c26548ff8f82 0x272a490c59b0696) (w 0xa14160495981ba 0x8340bc497f81d6 0x272e0748a5c931f 0x16ba4e8c56309fd)) (q (w 0xfe435f45e18bc2 0x158c2f849fd87ee 0x14743e688789413 0x21a628a88688f9b) (w 0x121422b4a298a02 0x29de20284b094bb 0x29e611782370af1 0x3252ac28914a9))) (q (q (w 0x252253ec4070802 0x16a421b4a7f8bea 0x12941d484a29507 0x1c560148714950b) (w 0x1dba468c02911a1 0xa42fe476f8052 0x1e01480068bfb 0x1832300c0290c01)) (q (w 0xa4301460d8052 0x182601486088c07 0x18fa31ec0290c79 0xa431c463f8052) (w 0x181e01486068c73 0x7da31ac0290c69 0xa43f141f78052 0x237e01488de8fc7)))) (q (q (q (w 0xa1a30ec0290c39 0xa432e42878052 0xc36014830c8cbb 0x255a4a2c0291289) (w 0xa432449578052 0x26c601489b08c93 0x1c124fac02913e9 0xa453a47058052)) (q (w 0x29d61f2861c8053 0x69a544c0d30cdd 0x19da545c6090c62 0x18f2323c7b70c8e) (w 0x18c40d24a8d8c12 0xd9c2754a8f8c12 0x6c428284fa9523 0x18243124a93897a))) (q (q (w 0x18b40d24a9582ee 0x4c34d4a978c72 0x2a663a08017001a 0xe0a54dc60d0721) (w 0x220a54ec3e506be 0x16742744a9f833a 0x4b40944aa18582 0x5b414f412d824e)) (q (w 0x16cc293861c9547 0x2a962e885d50b6a 0x8a611482270251 0x11c2403c15f100d) (w 0x2a52553c6370ce2 0x2a5614d829d0046 0x268a0c5c18b09bd 0x5c414d49a383ee))))) (q (q (q (q (w 0x2aae16b88049553 0x2ab60d9837509f9 0x2abe23c84770ccd 0x22e2558c7af0be1) (w 0x37421b48b985ae 0x168c2d582fa9567 0x2ad607482be85f7 0x6542804ab784fa)) (q (w 0x144c28c85d89573 0x2aee02583768bb3 0x73a55ec50309f5 0x2ad438f4abf82da) (w 0xab6156880504f6 0x145427d805509f1 0x1bc44548058a2e 0x12d625a83829583))) (q (q (w 0xaf2561c375143d 0x6740e64ac5833a 0x2b1613e8ac4958f 0x2842564c5d90ead) (w 0x149430e4acb8a2a 0x2b3e0ce89ca959b 0x145c28c841f0b5d 0x217437e4ad18512)) (q (w 0x145427d81950362 0x106c4a24ad38a2e 0xb541ae85fe95ab 0x17743ab45ff8a02) (w 0xb042cf89fe95af 0x111256dc0e915b3 0x105c2d74add81d6 0x2b4a56fc5170a32)))) (q (q (q (w 0x80c40281bb049a 0x2b4e28a851709f6 0x145428c84751069 0x3bc55f870e95c3) (w 0x12ca571c749049a 0x1bc5718741090e 0x16242c382750dfa 0x7f413b8ad30a06)) (q (w 0x2b8a13ac43b0406 0x9d422c874100de 0x9dc56985030dfa 0x9d621d820303fa) (w 0xddc14480531481 0x6540b685010e1e 0x145403781cd039e 0x1bf41268517073e))) (q (q (w 0x2b4c281874904ea 0x9d610181fd04ee 0x12ce17e83071591 0x162613e816d0536) (w 0x145428c8a430bd5 0x9dc5698587049a 0x492521c20303fa 0x17ac2f48131026e)) (q (w 0xbf406d85150a32 0x1c7c2c4870f1486 0x161c281874904ea 0x80c0fe827715a6) (w 0xbf42ec41318dfa 0x144c28c85d6826f 0x1d243c584d884eb 0x145c28982070406)))))) (q (q (q (q (q (w 0x145c28a87a48b13 0x145428c8a3e8f17 0x24044ff47a5849a 0xc7c2f8490181d2) (w 0x290e28a8519147f 0x144c28c830715ad 0x17942594ac985fa 0xa2418f870f066e)) (q (w 0x4c41268a4b05a6 0x3a438f44b38f4a 0x4c40f184490966 0x1e94227835d08ea) (w 0x13ec1ba873700aa 0x12ce28b851500aa 0xddc2f2c4990f49 0x28a2259c39f0966))) (q (q (w 0x145c10386e503fa 0x81c0ea84f8840f 0x12cc09885170a2a 0x7561828aa88263) (w 0x32415781dd0565 0x81e17e80e90206 0x12ce1b089e30705 0x145428c84850be1)) (q (w 0x934564833e8dcb 0x292e24685f08f4b 0x2242554c24d067d 0xb4456f8ad381be) (w 0x4c43a782d70512 0x27bc0814ad78e6e 0x3a415f83210c72 0x1d024f7c1c10426)))) (q (q (q (w 0x17c423a848d094a 0x2b8e28a8519063e 0x1c7c103827b1569 0x1c3c39b8aa915ae) (w 0x278c4f24ab58f4a 0x2b8c10c856b0c6a 0x27bc55a84cd0642 0x81c13d86910fce)) (q (w 0x1cdc5548ad70e3e 0x1e9438785890972 0x240a103c1310e9e 0x15ae28a8519063e) (w 0x1e9610982190999 0x2942103c5e5040d 0x2342481c5150a32 0x1c3a4f7c27f0502))) (q (q (w 0xb52528c2891592 0x41c528831f01be 0x934037833f067a 0x2172528c2070dfa) (w 0x934528871f033a 0x81c098874f0dfa 0xdac0768886840f 0x145428c85ea910f)) (q (w 0xcfa3c9c24d0f26 0x14642fd8a51950e 0x161c24e824d0a26 0x18e23c9c2070f26) (w 0x292a554c1750c46 0x2ad617e8337063e 0xad256bc35909b9 0x93428a8519156a))))) (q (q (q (q (w 0x292a571c0db156b 0x2b9618f85150a32 0x2b9e3878307066e 0x1d5c0ef81e315c6) (w 0x7f42c385f504ee 0x1d04103824d0406 0x10bc25a42778f26 0x145c28984dd0692)) (q (w 0x1cdc098874f06c6 0x2ad457344b59206 0x1d5c0a8824d096a 0x78c284827904ea) (w 0x81c10181fd03be 0x7f63c9874104ee 0x2b1c38f833110d9 0x1d3c126851900de))) (q (q (w 0xc7c50842038262 0x1bf225ac51504f3 0x1d0413b81fd0406 0x4c428641fd8f26) (w 0xc1c156870e8407 0x12d4126833705fa 0x81c10181e303be 0x1d0413b89030e6e)) (q (w 0xcda0efc1fd0f26 0x9dc25a824d026e 0x77c3ab87930e82 0x77e14482dc826f) (w 0x1c7a0fec31f0c2d 0x146457085f112c6 0x11d409b81950a2a 0x65443984eb0b3a)))) (q (q (q (w 0x4c43a78363026e 0x1a7a098c5e50e6e 0x80e2a881378c7e 0x1872103c3630e6d) (w 0xa6419f42778a9e 0x17960b6895a855b 0x182431846178a3a 0x36c47f479394c6)) (q (w 0x258e027837891ff 0xe1a55ac0251289 0x103c0358903040e 0xf8c1cf83990d7a) (w 0x240e18f8ab6840f 0x63a571c0cb1361 0xbf414e4ae78062 0x225e037889695d3))) (q (q (w 0x2bae4d880cd0da5 0xa6a576c0cb1535 0x28fc19c4aef84fe 0x145428c8307147f) (w 0x17140eb873695e3 0xd8c22d88fe83af 0x162426081d70876 0x129423a8af10e1e)) (q (w 0x944ab48ff893a 0x2bd61c4836715e7 0x1bc31481070212 0x11d457888ff0dfa) (w 0x14542c783e3094a 0x23fe3aa81310a26 0x11d432189bf04c9 0x2a942368af10c76))))))) (q (q (q (q (q (q (w 0x12e430589ed0ff2 0x1d540e085090e92 0xc1c19f83390462 0x129423a8af0954b) (w 0x183432c835295e3 0xd8c073838515ef 0x2bc41f7856b0e6e 0x20dc0838109016e)) (q (w 0x1bf4286806f0982 0x13841838339154a 0x1a5c4fd863a954b 0x220c40882370aa2) (w 0x12e44f687f903ae 0x1c3c3aa85090e92 0x1bc57a862883af 0x33c4a5871e95e3))) (q (q (w 0x11b4333861315a2 0x1a4c4c0494b8e1e 0x93c30e863f0b66 0x11d42f8831f067a) (w 0x252c251893f12a6 0x1d6a4a5c5150a32 0x1c7c1448ae115be 0xf944a5873701d2)) (q (w 0x42405b8af107de 0x143403784c1020e 0x2a9438781d70dfa 0x24c20ebc4e111fe) (w 0x1c3c2c4814b0982 0x15ac19c87d905fa 0x103c38f8377032a 0x1e2c27c880509f6)))) (q (q (q (w 0xe6428a85070572 0x4c428b8513073e 0xf8c44b42b9893a 0x144c28a858f09f2) (w 0x268a1ccc1310a2e 0xaec14d825504fe 0x5b419f8339045e 0x1bc08383071072)) (q (w 0x65447a8944873f 0xa241988ae10bfe 0x3bc07480e70e3e 0x140c3a4839f0e1e) (w 0x41c08480b70732 0x1d3c15c86fd00de 0x1d5428b851503ae 0x121c22c84ac83af))) (q (q (w 0xe664b986088573 0x1a2a1cfc60b1519 0xa0446f440f8c0e 0x5a412a81ce895b) (w 0x75c2fb87408ad7 0x19740e641d78eaa 0x3c43d4458991a2 0x22b22ffc4230522)) (q (w 0xcf2345c19f06d6 0x102c35e825d096a 0x4c428985150b22 0x11bc1e48666896b) (w 0x1d0425384a508da 0x2dc0128603096a 0xe2408381090086 0x16441f1862900de))))) (q (q (q (q (w 0x12d609885130a2a 0x141c3a7840b040d 0x16342c884b50dfa 0x1d5428985150262) (w 0x129423a89c0840f 0x16441f182070e82 0x4c4289851503ae 0xeb425341318eaa)) (q (w 0x1d520ebc3ef0712 0x9d409887570be6 0x129a098c1310eae 0x81e1f7834b12e2) (w 0x19402f86010c85 0x14644bd427584ca 0x1bc1c444b58a26 0x18e40cd86028b1b))) (q (q (w 0x1d3e1d884a68d7b 0xcda3aac25f0af5 0x2b2c18f878b84be 0x4c42fa85d905fa) (w 0xcc452545d98dfa 0x36c487893a8f53 0x225e5728740900b 0xc1c38788050df9)) (q (w 0x1d5c44b833705fa 0x1bf412f87410bb2 0x117c2e645d98262 0x146452848058b66) (w 0x17ec2f545138a26 0x12742b485150a32 0x144c18f81310bb2 0x129423688d68a27)))) (q (q (q (w 0x39c30645d98946 0x144c19e48f581c6 0x23fe22d84328a27 0x24c62da83030b9d) (w 0x4c437e825f0a25 0x1bf616b875e8a27 0x1ea23afc0fb084d 0x1c7c3d4c5150a32)) (q (w 0x225e3a0889714da 0x1cdc3a0831f0dc9 0x1ea43a0494b912e 0xafc13d85ae92e3) (w 0x146420f885101be 0x1c7c28bc4850a2e 0xc2412d833690a3 0x1cdc28b874092f7))) (q (q (w 0x252c4b8871f112e 0x15ca28bc131120a 0x180a44bc5790422 0x39c4f3494b86ca) (w 0x279e1a583829383 0x2b62525c2530c39 0x2946074803f007a 0x28fa25ac4b50ead)) (q (w 0x11d428a85191592 0x12d625a870f0a2e 0xbf43a481650f99 0xa2452a8a570562) (w 0x4c425a851305ae 0x1d2631a862a8a27 0x290a289c0db0a25 0x23ec4a2475788ea)))))) (q (q (q (q (q (w 0x41c00e8a510eae 0x144c38f80e90206 0x144e39b870f0a2e 0x25c438f8757156d) (w 0x144e28987370a2e 0x148c2e683a90ae5 0xf141e483828e1f 0x1cde30e83490e3f)) (q (w 0x21423a4c749034d 0x144c372831f0f52 0x17ec2f445138e82 0x11d42b485150a32) (w 0x144c24e85c50a2e 0x2102098c131096a 0x65427644b581b2 0x1456106829a8a27))) (q (q (w 0x29d228bc59509d1 0xfbc253451988da 0x11bc1fa46e588de 0x1d0611c857887eb) (w 0x221a3abc0ed0c05 0x8e427447a98346 0x70c14d47cd846a 0x70e13e83370fb2)) (q (w 0x21460ca816503cd 0x221e33181690c79 0x25c602e80e70209 0x28fe1e683c50af1) (w 0x111a521c48d14fd 0x295647a860d06d6 0x1b9a174c2e90b41 0x17dc2f74a75891a)))) (q (q (q (w 0x15542468a7f8662 0x2b261988154954b 0x173a45bc319116d 0x8bc0d445298a52) (w 0x72a565c1cb039e 0x39c02e8447008a 0x1c8c1448a4095a3 0x2b862da85ce95bf)) (q (w 0x732572c1d10be1 0x1c0a4c7c1cb131e 0x290c3844af18f06 0xa8257ac7030e26) (w 0x14a257cc30502e2 0xccc41445298612 0x5e40e44afb8ac6 0x2bf61808ae082f3))) (q (q (w 0x13f2529ca530c71 0x7449e4aff8372 0x7401181ce927b 0x1c642fa87a09603) (w 0x54453a47a18b72 0x2c0e3158aca94eb 0x2c161e183cb0ae5 0x2c1e0b383050541)) (q (w 0x15da584c08d00ad 0x15de12881cd046e 0x2c2e28185551161 0x2c3638d8a430e79) (w 0xd7c1b186630975 0x95c12886388977 0x2c461d8852e961f 0x6a2577c30315dd))))) (q (q (q (q (w 0xd7c1b183910c66 0x17d42f987428353 0x5840af82cc9627 0x12f42aa8abc962b) (w 0xd940308384957b 0x2c660ce84ec962f 0x1b5a58dc5a309ad 0x140c26b4b1d8ac6)) (q (w 0x23e607588f8963f 0x1c2c3868abd0e21 0x2c7e25e8b1e9643 0x1a8a104c1310411) (w 0x4c43ee46a38262 0x1f6e09887da8fbb 0x152240ac1311029 0x4c43d745498262))) (q (q (w 0x1f1e09887c68f5f 0xca245ac1311169 0x4c400643298262 0x4e0988012801b) (w 0x26ca00bc131002d 0x4c44db49b38262 0x276e09889da936f 0x29aa176c13105d9)) (q (w 0x4c452f4a6b8262 0x29f60988a7c94bf 0x201a558c1311561 0xea41c141318262) (w 0x15ec1198552900f 0x2af43704b238ae6 0x2c960af86dd0dd2 0x2c9e0768365088d)))) (q (q (q (w 0x1a8249ac5b51269 0x3dc1694b29801a 0x2cb61e488fc9657 0x23f2597c3230c79) (w 0x8a42a24b3188be 0x4a44cb85dd077a 0x3400b8688877b 0x2cd600b86789667)) (q (w 0xef618c85b90779 0x3400b80130d29 0x2ce62838a60966f 0x2ca259dc35d088d) (w 0x1362594c0170026 0x2cf6284817f0a6a 0xe361c5838d08f5 0x2cfe00680170cdd))) (q (q (w 0x1f1c501c3331405 0x2d0e19982089683 0xda5a2c94d14c5 0xc1c2ea403780f6) (w 0x2d262cc829a968f 0x2cd2515c5051455 0x2a5259ac00d0026 0x83419b4b4b8992)) (q (w 0x18f25a6c29b152a 0xe325a7c2ff060a 0x5741584b518d0a 0xccc5024b5382c2) (w 0x28261998a08940b 0x22d25aac54b0bdd 0x2d044cb4b57940a 0xc0419c4b418be6)))))))) (q (q (q (q (q (q (q (w 0x2d6e0c18a2a96b3 0x4cc3ed82670151 0x2d7603d81230252 0x1dfa5afc0930151) (w 0x41a5b0c5f50fb6 0x9bc104405b80b6 0x4341044b6384d2 0x4a4092808116cb)) (q (w 0x187c0bb4b678fb6 0xa7413d878296d3 0x1c0452186f096d7 0x2dbe0c18aaa96db) (w 0x18ac531c4b914c5 0xcee4aa833a96e3 0x2a625b9c2910d41 0x2a625bac4930936))) (q (q (w 0x2c4c44e4b778926 0x2cd2589c5b90e86 0x2cfa59ac401080e 0x4c5994b3f8026) (w 0xc8c129833c9667 0x2236446820896f3 0x8d40d34b7b8fb6 0x2dfe4bf88f916fb)) (q (w 0xb325c0c51b0999 0x16ac1664b838362 0x2e1e0d78b2a970b 0x2e2607880f70d35) (w 0xe125c5c20d067d 0x2e361b284470076 0x1f1c555817b0f5d 0x2e3e10a829a9557)))) (q (q (q (w 0x17e45c8c3ff0961 0x1ebc30282089727 0x14242988b1a8c0b 0x84c0bb4b1b913a) (w 0x29025cac29f053a 0x2e660818b9781be 0x18220abc15709f9 0x5fc4114b9b81ce)) (q (w 0x15662ac84fa9047 0x238e10487ef11c5 0x12c25c9c48b1725 0x123439485d7076a) (w 0x247a5cec5b90bea 0x17e444e491f80e2 0x14c428484d8973f 0x2e8e19985f09743))) (q (q (w 0x8225d2c603155d 0xabc15a828b02f6 0x247e136891e974f 0x2ea62a781a109d1) (w 0x2a2a566c5231599 0xf1c2ba4a7994f2 0x78c0584bab8af6 0xc541594bad83ca)) (q (w 0x2ec62b285f0975f 0x1b5a4dcc9b91169 0x12f45d04bb38ac2 0x41c03586ae976b) (w 0x4125dcc151176f 0x13fa5ddc0e700be 0x9242f84bbd8a96 0x180c33f4bbf828e))))) (q (q (q (q (w 0x6541604bc188f6 0x3c407b86789787 0x28f62828a3c978b 0x14aa5e3c1530251) (w 0xcb416a440f881e 0x2f2e08781229793 0x2a325e6c62d155d 0xd745de41a38346)) (q (w 0x9b41338208977b 0xc841918a8c979f 0x2cbe1908b2e97a3 0x16ac14785590411) (w 0xe1a5e9c7af05aa 0xdac4304bd587f2 0x126c5994bd781ce 0x1f6c2ed4bd98926))) (q (q (w 0x5745d086e897b7 0x17ac1ee88d29743 0x13d435943dd8b72 0x8840c744f58542) (w 0x2f7e2b184fa97bb 0x2f7a5dac1831769 0x8225efc2090262 0x9ac4324be18a72)) (q (w 0x2226444820897c7 0x1f6c18d855d14d5 0x2ef60ca8bbc97cb 0x27c25a1c32b1685) (w 0x158c53549f18a06 0x1a8e3d786a297cf 0x27225f4c3ed0949 0x2fae4a484930936)))) (q (q (q (w 0x177429f87af1111 0x2fb629e85d69113 0x21b25f7c493167d 0x174083486d863e) (w 0x2fc62498b3680bb 0x1ca25f9c27f0c39 0x2f222ebc5d7076a 0xd2458b4729836e)) (q (w 0x2f2611084dc962f 0x21d25fac253169d 0x153413b4bf78ac6 0x2fe60b3829a84ef) (w 0x264245cc2891171 0x53415c49918bea 0x2e860b18ba097f7 0x2e9a471c81511c5))) (q (q (w 0x17cc5f249c39386 0x1f765a987dc974f 0x2dfa3e2c1a10f89 0xd940d44b53800a) (w 0x2d760058b5c8353 0x135450080090d55 0x169c2ee85ad086e 0xc6406d82b5055e)) (q (w 0x247e0a5891e9403 0x2d72444c7db1111 0x2c741764b5d8296 0xcac4d94b1d91a6) (w 0x16e436e83331367 0x177c2de8be096ff 0x4225f0c7db0bb6 0x169c16a4be580d6)))))) (q (q (q (q (q (w 0x2ffe5018be097fb 0x227e3d7889f0c09 0x16e457d89b302a9 0x4dc2a94c018be6) (w 0x30160b5829e9807 0x2ec246cc31911b1 0x12c25d8c49b0666 0x1f1c4e14c078802)) (q (w 0x2d8c3f58bde9387 0xcac27c84930fd7 0x17cc0aa85551416 0x1b34600432b8b72) (w 0x58c2aa84fa9813 0xa3c5ef4c0b82be 0x1ebc1668c0d8b56 0xbfc54a4c0f8362))) (q (q (w 0x5b427a4c1183e6 0x304e140829e89eb 0x2be415081730e09 0x305607886a095f3) (w 0x10e2513c0d3144d 0x1c9c3bc40318062 0xbfc32e47278b72 0x1f6c29c85dc982f)) (q (w 0x57c1684c198d46 0xdb42ba4c1b82c2 0x146c304863d04a6 0x177400f82ff0dfe) (w 0x169c14f829d1832 0xc6c10581f904f6 0x38c3c186c50d46 0x424081803b01be)))) (q (q (q (w 0xdb616e88d50dde 0x1bc260cc9050dfd 0x8221b6c36d11aa 0x2fd419e4c1d836e) (w 0x5ac5654bf58672 0x1a8e60d86a29597 0x306e03d80d90251 0x43c0998a7d0155)) (q (w 0x2540a34c1f8246 0x1372611c48b1843 0x1072612c53d06aa 0x934152441d8362) (w 0xa840b2833f0212 0x6c43bf82a585fa 0x8241478b98984f 0x309c3648afb0e4e))) (q (q (w 0x87c2ee4b998362 0xa7c5ef816503d6 0x9ec0b085ab051e 0x6c452085b90362) (w 0x42406f8059054a 0x20c2152c1b10206 0x1a82613c4bd030a 0xff43578a71123e)) (q (w 0x16ac147829117be 0x1c2438888011482 0x17cc2dc82a50d92 0xa961b68b990362) (w 0x247e2d1816305d9 0x17d45b0872717cd 0xa9652182a49733 0x180c1c1834b155d))))) (q (q (q (q (w 0x38c073844100ca 0xfdc48281030212 0xcc35585dc9853 0x16b414e82fd0862) (w 0x20042dc8a4104f6 0x26b41c146ab8362 0x110422f847911ea 0x1c44614870a9003)) (q (w 0x10ec22d86ab0e12 0x40c0718b9a8d57 0x290c35549ad8da6 0xa941b685050a0e) (w 0x1b4c1a7879e854b 0xecc1ad46ab82e6 0x141c0a78b9c8da7 0x1e7e5f286b10a0a))) (q (q (w 0xfdc08188011209 0x1c843cf87190fd2 0x141438d86ab0a0e 0x200601084ce8f3f) (w 0x16e42fa848d1639 0xe425cdc6cd163b 0x11e447a8383075a 0x2414032845f0882)) (q (w 0x30a639087e907ee 0xcac0aa89d9123d 0x4242dc8c290be6 0x1b345cd87190206) (w 0xdb415287030f3e 0x1ebc14782d4854b 0xdb613f829c8657 0x1a82152c7690549)))) (q (q (q (w 0x34c41d479f81a6 0xc145c582a09077 0x2d965b28144923f 0xf3c2088a7d06b5) (w 0xf4c28044118766 0xecc2088131136e 0x10dc36384b10636 0xc4c2d185a50b76)) (q (w 0xc4e25886c70bae 0x13ec1ec801306ed 0x10dc098835509fa 0x12f42d285bd0b76) (w 0x2cec392431b8a0a 0x97612e81ce8823 0xe8c00980170681 0x10da2ebc35906aa))) (q (q (w 0x26dc00b86c7868a 0x26de1d18013001a 0xd4a53ec6011605 0x116c42a4b038ca6) (w 0xe1259dc06f1196 0x39c02e4b8b874e 0x1f3e21087ce80bb 0x59c0144b9b8b76)) (q (w 0xab40e7402982da 0x24841af8666855b 0x11243f189218832 0x24842244c29888a) (w 0x11d45868603088a 0x248628283138626 0x12a4469897d0f1d 0x141439589210953))))))) (q (q (q (q (q (q (w 0x10740088b989243 0x12a41894c2b897a 0x17c4908c2b0e56 0x1b145cc43138876) (w 0xc4e083806f0626 0x10e439584210bad 0x1c9c3d783dd0866 0x10ec18986d908b6)) (q (w 0x15cc3ed87948627 0x6c4280854b0ac6 0xd741bf806f0dee 0x105c2d48447020e) (w 0x1b6422d85b90866 0x32421d83130bea 0xc4e15280cb019a 0x12a63668b1d0e31))) (q (q (w 0x2e6439043138626 0xb72395c6e90e86 0x16b41678a410362 0x290c22d84330662) (w 0x12a415280c90876 0xc4e395831301be 0x2a2a014c27d0051 0xc8c083806f00be)) (q (w 0x32c0668ab70582 0x12a6270827d01d2 0x41c191806f1515 0x1cae5938ab70582) (w 0xc4e18984a90549 0x12a62dc8afb17b5 0x16e43938be717b5 0x2bee21480169243)))) (q (q (q (w 0x26da5ccc0e9020d 0x264452285370902 0x3242dc8a491416 0x2f9e15283130be6) (w 0x17cc5f386d90951 0x273c59143138626 0x183422287e90d2e 0x2a745c681010c02)) (q (w 0x10e420b83491196 0x10ec1fb845b0866 0x127406580cd0192 0x1ac5ae86be953b) (w 0x3dc083868300b2 0x2c8e0d88a4101be 0x1bfc16e806f0fed 0x138454e83311646))) (q (q (w 0x116c21985ad144e 0xc4c064849d0876 0x9f439547f7854a 0x33454e872101d2) (w 0x116c21984170196 0x1cae21d80c9093a 0x99c04983330495 0x52c5b38563035a)) (q (w 0x13843fb872a9647 0x2b24189c2a50626 0xb643de84a88e57 0x282c18f813d156e) (w 0xc4c2dc85f302aa 0x152c41a413d8e56 0x5544ec82ec8627 0x1cae2dc86c90be6))))) (q (q (q (q (w 0xff43778b230d5d 0x2c7438485b91676 0x10ec39587110d92 0xa9609e82a50192) (w 0x168c28081d909f1 0x1fde20c84448f7b 0x2d9a4ecc41b15b9 0x98c3564add8296)) (q (w 0x2340554b2384be 0x246e076891a9677 0x1bca42cc8591185 0xa82493c4f5124e) (w 0x1b7e0b686f30dbe 0x1baa0fbc1f70b6d 0xf5c1bb45b784fa 0x440af81630a02))) (q (q (w 0x2d9e2cd84428dd7 0x1a22dbc0e90b6d 0x10842d7406981d2 0x5840b183a317cf) (w 0x14e410e85909857 0xccc17643d187a2 0x21dc46145398b72 0x175a43bc27d0bca)) (q (w 0x2c6e44e8b1b0b76 0x2f52616cbc309f9 0x179439f4c2f80d6 0x179638486f70e7a) (w 0x10dc368c3490da1 0x176c2ef85a50a36 0x2eec38245df85fa 0x16745c087609777)))) (q (q (q (w 0x5b449388c30b4a 0x13d627a80c90bbe 0x177e26e8ae7086d 0x156c53583d10f85) (w 0x1d862408b9a87a3 0x249e38d85b70e8d 0x2cfa573c4811415 0x1d844c888bb09ea)) (q (w 0x1fea29bc7790a6e 0xd3c2674b818692 0x152c4084c3182de 0x1b6450a8be09867) (w 0x2d8c2af820897c3 0x14c42d185bd1046 0x1aac5dd455f8a12 0x8225ddc2a102e2))) (q (q (w 0x120423582f11406 0x240c2f74c358842 0x11ac17882090aba 0x1822178c4210902) (w 0x11ae06580cd14a2 0x240e3938c350f1d 0x1e3c4818ba71665 0x14e42f7490393aa)) (q (w 0xc84235863c986b 0x75408181070646 0x11ae13e80e9156e 0x2b6a2afc55f1635) (w 0x234a56dc19d06c6 0x32421b841703da 0x3a455b872d063e 0x218418f8b5483db)))))) (q (q (q (q (q (w 0x243258dc0e91202 0xe8c1a24b559156 0x2ece2448bb2986f 0x112261cc0cd0d55) (w 0x2c6e0748b1b08ea 0x152c36285391051 0x21de2dc88771022 0x21cc154c31f0551)) (q (w 0xd8c0ce8ac51632 0x154243bc8770df2 0x1d6c34b819912ba 0x9430088831022) (w 0x230c150859f0172 0x256c28d878905fa 0x12e40b6868b0d86 0xcc452788108d17))) (q (q (w 0x15a434586f1149f 0x126c24988ba8d17 0x1a2c38d89491633 0x230a345c9d510ee) (w 0x12a243bc6fb0ca2 0x21dc50585550dd6 0x2c645054c3b8b72 0x10ec13e8c3b0e8e)) (q (w 0x1e2261dc9d50b72 0x108428d8b3707a2 0x9ec2ce88bd099a 0x1b8443b871d02da) (w 0x27542dc84bf0df6 0x19462dc865087a3 0x9432e8ad10c11 0xa842cf827f0502)))) (q (q (q (w 0x1e260b688c30de6 0xcdc3c48ac90de1 0xf440aa831f0ca2 0x1c6a1e8c68b1876) (w 0xf4436e87471242 0x1bba1e8c68b1876 0x280c4d946518f4e 0x2a7c328468b8bde)) (q (w 0x2d0424d8bf08ca3 0x21de4ea86e10e1a 0x15543758c010e55 0x1944395c8771416) (w 0x2d02328c5b90876 0x2dfc50988bb0926 0x275432886dd0e16 0x21de52787028ca3))) (q (q (w 0x16e45358bd90d15 0x30aa345cc331326 0x1a2c36689490936 0x19444ea85b910ee) (w 0x16e421d872b07a2 0xf7445d472b87a2 0x264c22d87af0d4a 0x1cac36e871b0e16)) (q (w 0x10ec4ea83d10ca2 0x976036825c87a3 0x2162328c7a70e15 0x176c3bc82fd0a36) (w 0x1fe2352c5b902da 0x6545fe472b8972 0x21de1b187fa90b3 0x8221e8ca4507a1))))) (q (q (q (q (w 0x1e24388426b84d6 0x17b23c4c25f0e96 0x1e2460c85b908ea 0x1e9c19c831f067e) (w 0x1c423c4c3d105fa 0x1bc2352c74b0d4a 0xfcc4a4861d0642 0x264e11886ff04b6)) (q (w 0x1dfa4d9c7a70e21 0x16dc39047898f12 0x2fb4388875117d6 0x1bfc37487a70952) (w 0x12a61e887890b72 0x264c2a5891d0ef1 0x11d423c84770bde 0xcfc19c831f120a))) (q (q (w 0x23a425482fd07a2 0x268a254c4a905fa 0x12a43bf45b78472 0x15d418f88a48953) (w 0xbf43bc851b066e 0xf443a1825f0b72 0xf463bf84a90dee 0x2cba254c3b30819)) (q (w 0x1de619f833904b6 0x12743bfc5f307a1 0x2a7461988348f13 0x16e42358bbb0de2) (w 0x229619f83390462 0x1bfa48ec0db0779 0x2efa452c6ef114a 0x1bc460d833113e6)))) (q (q (q (w 0xa94452846b05fa 0x11d40a5891d0dde 0x16e41fe86ad1832 0x229637c87890dfe) (w 0x17724c9c1b713a1 0x18c47a45838b06 0x293e031883693a3 0x2a762a683690ef5)) (q (w 0x134246cc0db11b1 0xd3c0b7861b1282 0x1f42564c9f51283 0x147c3aa47d1811a) (w 0xe4447a89249683 0x2eee20d844696ff 0x2dfa45bc0db116d 0xe9c26849419282))) (q (q (w 0x2b725bfc4a70756 0x1afc06487511326 0x26fc46a875b0a22 0x1c84221835d0dd2) (w 0x2b2420c844501d2 0x24143c488a50b8a 0x52c46c82a49327 0xfb43bd86bf0ea2)) (q (w 0xfb625283c3078e 0xfb61f683eb0949 0x264a46cc3f31681 0xfb63c483ed150a) (w 0x11e44a089070fd1 0x17141f68477114a 0x5b4494871087db 0x259c5bf494182ca)))))))))) (q (q (q (q (q (w 0x1e241f688d91282 0xc1431a43ed914a 0xc9448e864b0e16 0x106422280e90296) (w 0xb842e284a3120e 0x52c48e870a8c97 0x192c23b8663169e 0xfac28d85750472)) (q (w 0xcf417e88e10bba 0xff435c825f11d2 0x1e2445285b90e96 0x1d3c3aa43eb87da) (w 0x1e243a583eb07e6 0x143a1f5c8a507da 0x59426e84df097a 0x15ec0e783490a36))) (q (q (w 0x1b6130806d1136 0x11221f6c5fd0ca5 0x1d6c1b1859b168a 0xf442f986fe8c97) (w 0x22ac19f474f893a 0xefc2ee808305fa 0x2ec44e485d70a7a 0x111407487211112)) (q (w 0xf94323845d0832 0x1d3c2f986e90b72 0xfac24e83d10b8a 0x12941f184a3150a) (w 0x28245bd4647920a 0x40c37d80810192 0x93422083630152 0xeb402c857b0706)))) (q (q (q (w 0x241c04681d70762 0x12d43f483f70cde 0x1ab40a5845b144e 0x16e42f986ff07fa) (w 0xf4421d85c50d8a 0x11e423a83eb093a 0x10e21e8c64708ee 0x41c0648441136a)) (q (w 0x10ec22d806f11aa 0xf4632383d1093a 0xd121f5c1951055 0x19ac3db46478026) (w 0x1d6c32584190c56 0x9943cb85148c97 0x3ae07587568a2b 0x220c31d823713c9))) (q (q (w 0x841a9466b9022 0x23123a7c3870706 0x153c1c38207179a 0xd8c40888830972) (w 0x1954557475787ee 0x1e261c183ad0e9e 0x279c3354797894e 0x3ac5dd482b86c6)) (q (w 0xd3c1a58aaf0c06 0x226e1b187a90706 0x30b203cc0790251 0x1402452c35d0882) (w 0xd8c58d48ab8b46 0x15cc1d8890691b3 0x334065860c923b 0x24443b584389283))))) (q (q (w 0x1e5a4b3c45b01b6 0x2ffa44dc3631136 0x10643db49938be6 0x1ede25284a3088a) (w 0x21842a883f71135 0x19c43db847906c6 0x2a2c30085fd0d2e 0x334065832314a2)) (w 0x40c55b81070582 0xf440e085c501d2 0x7b784fa 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(20,1764713253186938012756388855562244),(24,118760410488965),(25,14497235077),(27,7231862348606625349765),(45,1476534279),(46,5838807047),(52,47832447131665),(54,72543998542330374631268369),(60,103364831641613),(77,8191286718314249896071),(96,1040449722765156487),(117,1787976884513071108),(119,1026920227353051177),(150,122608164176012),(152,1040433780048076967),(155,201764276387884),(158,1139537711398051893),(169,138554573168781),(170,139104396042430),(171,8560329705974331129990),(172,132506252411087),(173,9298244508218461790415),(186,10773132750418941878276),(187,10773348923201055662084),(188,722987208006830026910370938884),(197,8707908163811694452869),(199,810742502202318980),(200,1026915284316102788),(201,1026919682631049348),(209,255033179546521786635035754500),(210,10846928735012546469894),(211,10847144907794660253702),(212,27204041017110589860069415),(221,819750800968704134),(222,1035923583082487942),(223,1035927981531652230),(225,279256165937225769),(232,131399223705680),(234,55528894382125),(235,6510190600),(239,101717107957928),(240,2990405),(246,77380587390590923961720885),(251,4575346522516051312684),(254,828762947890700311),(257,4132570614954423861292),(259,55531914666061),(260,102266259734690),(269,1085494518957400233),(276,130303739035796),(292,131957436235919),(300,4026900497),(302,2751758353),(309,8892168410377017901201),(314,277313379838514095941117673481),(315,34156250045217882449068076),(316,140753462108223),(323,19042574141505591390339090),(338,139103724535895),(339,3320801288470640820242),(340,140744938217535),(342,238717171281338376),(348,123709488234656),(354,9335133490567028867282),(357,9224443998025533767702),(369,33539064520742),(372,549493036112404539),(374,9445872513896787853474),(376,42540184482971001326182989932851028021),(379,124258908332187),(380,427891448395448396),(381,1022421581635739802),(390,4575067281746565644332),(393,137453853139055),(397,626473528497010441107438641300),(404,8892371076209278525576),(405,6899906536868322492566),(413,463926291117604911),(416,887298196832829572),(417,896305396087570564),(418,950348591616016516),(419,124804368744580),(429,125358017388676),(438,32989308690452),(443,117661570228358),(444,126457663250566),(454,192420978090061),(455,9298285040065083850942),(456,224306412503116),(458,923326993851793540),(460,14942326625993236824068),(461,932334193106534532),(463,309515537338333352333466976260),(464,986377388634980484),(465,119860593524899),(478,1139536062198317204),(488,139099495997527),(494,140754468593854),(495,563000534513369133),(501,105014568083478),(502,178671847522308),(506,68725986926609),(510,1139548152262303761),(519,33853944789819433645621292),(520,574474002033251765351130742806),(521,131956429430928),(522,68726255394893),(526,70126220951341721758015622),(531,15101255830),(532,137453853434003),(551,14966907031),(554,69823657410009289765077124),(565,55531176124469),(574,1576312102623821902),(577,8302007728900203405472),(596,1080987069898670277),(598,25993897608793307228454916),(601,56631426146372),(602,15369699461),(605,3689794720588882346055),(607,15436906723),(609,6510116881),(634,77380587593328776247156777),(649,91816603738182),(650,52842978962287527651167329163959140368),(651,67627347927078),(652,309514329703929954547395837996),(660,68727664844845),(662,9298127387684947132540),(667,77380587593330433837039669),(668,140754468462754),(674,1080994217999302828),(675,1135039063399170220),(676,633901471333153050184327495884),(684,8892375605650314879142),(687,77380587638373577204768930),(691,1080995317645164718),(693,55528357437448),(699,4169450593401734242312),(704,34088551833622),(705,76473782543651417588236436),(706,68727664902197),(708,1000286683722462832294849740804),(709,77380144857964065217847501),(710,5369266217),(713,9445818460808339390640),(731,499934197147156524),(737,1017933926738911410),(739,37782953708079925550268453),(745,4612235513113438953532),(747,125908712800453),(748,1837537375027994718),(751,584376917884746612275324223656),(752,1157556511042060466),(754,69521647352044072953806944),(766,213856219611140),(767,1499283),(768,216055242866692),(769,218254266122244),(770,67102135280663800927486102),(771,213858904293420),(772,222652312633348),(773,68726255132717),(774,224851335888900),(775,7748447747163028619411),(776,569517405508739995734220275814),(777,3252501),(778,3318037),(779,4612194981816908029993),(780,6510207044),(781,55528558764037),(782,3320765255823988736044),(784,3219749),(785,3252517),(787,3350821),(788,5369282601),(790,3252519),(791,3285287),(793,3350823),(794,216057927548972),(795,213861052039244),(796,217707194990636),(797,216060075294796),(798,222105241501740),(799,224854020571180),(802,3350833),(803,65894242622850079749456004),(804,218256749289476),(805,307040263051036153333164720168),(807,3350847),(808,1153060608129400884),(810,3252549),(811,3318085),(813,563012083211083824),(814,222105241526313),(815,3691323399),(816,33853944789827131569438764),(817,222657145061452),(818,224307217989731),(819,217709342736460),(820,1751961835148001326),(821,33853723433401847286186060),(822,3318109),(823,756685010740740136),(825,1026900988382969956),(828,1134987379439861884),(833,1080944183911415920),(835,963850593599782998),(836,819735405523927094),(837,42540427911495792636343717626953523254),(839,3285357),(840,56628540227631),(842,1035908187637710950),(845,1008886589873487968),(848,810728206269186100),(849,1040432681274671254),(850,77380587588826831189311529),(851,54429382639636),(852,16845930644),(853,55528894136325),(857,486444288650321940),(862,143617668984422448746939432964),(865,463926291520200745),(867,7231853341407437701252),(869,463926290647785513),(871,1031448572636463213),(872,887268506998317097),(873,125358352932996),(875,139104194666718),(877,56631627604047),(879,972833048876195881),(881,14966988897),(882,8389402701),(883,1085491220153893009),(885,1071983719874216099),(889,454900949786730537),(894,855784546662424726),(898,18135842856281024290144260),(903,563017031214809165),(906,18135842856281025699545094),(911,6375989316),(914,8560329705973257527465),(915,17181941933),(916,1040432131183337622),(917,56631627620431),(918,32989040254996),(919,68727060865041),(923,59543101902760243466977324),(928,508950742586228783),(932,30829748429675369062522886),(935,1459221260218761286),(938,62129655382057),(939,279805582445030223114276356136),(941,56631157776466),(942,101167217877125),(943,15101255863),(944,16980386011),(945,463909248217432086),(946,56631157776406),(947,1071984270166614182),(948,5838921748),(949,72544293883936524698296489),(950,140753462083795),(951,250093509938992619872183500836),(952,51682885394454),(953,16846094484),(954,1035926876180766772),(955,34088551882774),(956,222108932603959),(957,60480052568134),(958,1135011022027194523),(959,1139543211909644375),(960,101167352037526),(961,101167352135830),(962,9335137996365948010692),(963,30240126828564),(964,30226724586609126750683206),(965,62126568210473),(966,5839044627),(967,16980385980),(968,30240126607365),(969,255045269358156281734655688708),(970,139104999669869),(971,3689785716138406707270),(972,1139543212245655740),(973,1085498914319466658),(974,6912925715),(975,810729855536627764),(976,1139510773430353974),(977,14966071376),(978,55531914371117),(979,17181941941),(980,56630687752199),(981,139100503318697),(982,7010591510958125162646),(983,105015642783906),(984,13154803860),(985,882808893205676180),(986,56631627382820),(987,1139464037877604405),(988,569516195697485668369336287366),(989,77380144857964063808397509),(990,9261337508720391168169),(991,7583793169),(992,13221101638),(993,140754468847838),(994,56628540219439),(995,1139514621721690274),(996,8781650082668909740182),(997,32989040255012),(998,56631426015279),(999,16779034843),(1000,8191210153272293859463),(1001,9335097462319832735908),(1002,1139534964633067667),(1003,7584186385),(1004,34088551882790),(1005,139100905914530),(1006,828762948898046100),(1007,1126024165750956215),(1008,508962286787174438),(1009,1787980734951243780),(1010,122601385640006),(1011,60480052543575),(1012,7584096348),(1013,348489191548201966848297795505104807600290),(1014,9445818464106941382829),(1015,138000387637410),(1016,8389042224),(1017,68727664943149),(1018,1237000),(1019,51683154124822),(1020,56631426293839),(1021,4698177577),(1022,68725651185684),(1023,8892402627796626964589),(1024,454917440850173957),(1025,563017029805252677),(1026,68726725271643),(1027,51132458647620),(1028,62128917102633),(1029,6510313489),(1030,1044961022798503973),(1031,563000534983155732),(1032,60480052568151),(1033,563009333827764284),(1034,103915996954786),(1035,68725651431484),(1036,1794258),(1037,936845489248239752),(1038,828761849185280148),(1039,15089670863666976956420),(1040,11275468809),(1041,9335097462319832473769),(1042,137454927175870),(1043,3691053063),(1044,140754468847806),(1045,33853723433401847286202446),(1046,30240126844950),(1047,14497234965),(1048,1044961022799282309),(1049,563017031214735452),(1050,137454927200439),(1051,3556835333),(1052,454892702174330888),(1053,12617777299),(1054,7674638263316085088398),(1055,855785096552300595),(1056,125908578107525),(1057,14094467093),(1058,945863677914292274),(1059,55528894308390),(1060,137454121574547),(1061,15973728443),(1062,463901001544548359),(1063,120409141018772),(1064,6789194545577391874085),(1065,4026867729),(1066,14496727109),(1067,1153052361591742654),(1068,1130507972356784167),(1069,7583809553),(1070,3221561382),(1071,60480052420678),(1072,495452589698629654),(1073,7583875089),(1074,7674638264415596716168),(1075,846771848440086673),(1076,1076487317018214562),(1077,8302007728900404797638),(1078,140754267414591),(1079,60480052568102),(1080,846771848775729300),(1081,56631157776422),(1082,8781695141208258961583),(1083,56630687858729),(1084,563017031214735420),(1085,1071983720075149383),(1086,486444290529329161),(1087,7583858705),(1088,968355291329208390),(1089,56631627538470),(1090,131398552535110),(1091,250091091644622525645348741157),(1092,9335178527110239469730),(1093,47832446959624),(1094,6936759492618826809492),(1095,9445872513900143747260),(1096,56630687973398),(1097,1044962122310688903),(1098,855771900198109279),(1099,62129789599789),(1100,1085494519158849702),(1102,1153060609606951141),(1103,67102135271651103980306577),(1104,563012082606833717),(1105,1031425481885761669),(1106,574474002032855403502871437362),(1107,62870636653088117823225992),(1108,1013428677844287638),(1109,1130534363857469606),(1110,56631627399206),(1111,1130534910794539170),(1112,1071984270167023814),(1113,9445818455308029493410),(1114,1153043562075881634),(1115,1139536062198382752),(1116,100617462030469),(1117,1026940575633997924),(1118,139103389237426),(1119,131404995559591),(1120,1085494519158726825),(1121,454896551270432809),(1122,10846928735012546469897),(1123,563012082606710825),(1124,563009333827960868),(1125,62128917086216),(1126,62128917282893),(1127,968389381894357087),(1128,31131979875570177766735876),(1129,140754468716734),(1130,335892),(1131,1837530776884428881),(1132,140744401281079),(1133,508967237811044429),(1134,495452590638030889),(1135,3173083187703512612868),(1136,9335178504565552709680),(1137,99517480665250),(1138,34638307655721),(1139,30239858483222),(1140,7583793193),(1141,51682885648403),(1142,16980336855),(1143,968371786755506323),(1144,14429888659),(1145,62129789739056),(1146,224855966539780),(1147,490947890089598984),(1148,47832917008403),(1149,4161200147),(1150,432397797070323788),(1151,123159665328276),(1152,47833453936695),(1153,77380587593328783294480438),(1154,7584096350),(1155,558497487125069900),(1156,558498586838024268),(1157,463924642386993193),(1158,3221561380),(1159,11073355817),(1160,14497235125),(1161,118761350144133),(1162,34155881006742070077235208),(1163,62129185759273),(1164,7674638256168252801157),(1165,391843407506776071),(1166,37480869867661255116456014),(1167,3557138452),(1168,1153060608331407522),(1169,508966137896763471),(1170,335894),(1171,69521647162848902702866473),(1172,139100368994468),(1173,563012082607079492),(1174,62129319985231),(1175,1026936176379338912),(1176,68726724976693),(1177,68915560935102388437680260),(1178,563003834994483255),(1179,68725651243067),(1180,508963389318750249),(1181,846776247023599764),(1182,22542538678277),(1183,8389361709),(1184,224853684822022),(1185,53331616120840),(1186,234198726703366148),(1187,139104396099806),(1188,140754468716727),(1189,1787976885586771972),(1190,56631425687559),(1191,139104395968702),(1192,1139542110049312935),(1193,8389361723),(1194,56631627227183),(1195,234199826416320516),(1196,896315842521899142),(1197,59380540940324),(1198,56631426277455),(1199,2751774756),(1200,1837521980321570894),(1201,126457663250575),(1202,59380540940356),(1203,72544293942492665702949033),(1204,968378385771675814),(1205,11207516196),(1206,8892375605650314944687),(1207,427893097662890060),(1208,47831507435527),(1209,56631627014151),(1210,14430011540),(1211,118207432671273),(1212,108312969494662),(1213,68727060545581),(1214,1564861),(1215,47832447107091),(1216,901258132033129809413424119852),(1217,1220649),(1218,9297974246605583335548),(1219,91812442480648),(1220,8523251546600273789063),(1221,6510329935),(1222,14430011573),(1223,88255274414892394825711620),(1224,139104395993295),(1225,139104395968674),(1226,8892262985418631422092),(1227,16980517052),(1228,981902380337037398),(1229,1004422578034016342),(1230,1026924081281564832),(1231,7674638263316085088392),(1232,103366241173668),(1233,283758665985802284),(1234,1139548160047677613),(1235,130857119236286),(1236,122060220711062),(1237,55530034888709),(1238,14942317611099414216724),(1239,7674638256168252850309),(1240,255033179546539802133392408580),(1241,1153060608934805556),(1243,1026940575633997972),(1244,1153054010657570978),(1245,118209849516210),(1246,1126021966526472382),(1247,6510329873),(1248,712711),(1249,76471347307691621823561876),(1250,1130504673687797908),(1251,999917328869679127),(1253,51682885427238),(1254,972895731106570438),(1255,1837528577726980174),(1256,1842020079101992969),(1257,923341288442593425),(1258,140754468872397),(1259,8892267488468502978700),(1260,51682885427219),(1261,828761849185288354),(1262,6493974569610130817159),(1263,110620808023233943598080039),(1264,14698446996),(1265,56631426162767),(1268,8892375604550803300525),(1269,56631627333679),(1270,68726255534157),(1271,31131795439656287464644612),(1272,1085497268072390820),(1273,824251100920053800),(1274,3468393257657849970692),(1275,14497235013),(1276,15101255828),(1277,68725987041367),(1278,131951059804241),(1279,47834259308599),(1280,16980050101),(1281,140753663410351),(1282,1153043562142892182),(1283,1013431976446263441),(1284,137454457438383),(1285,1153058959735447774),(1286,1153054010859184318),(1287,1040455772629680294),(1288,140753462108350),(1289,140753663287486),(1290,16980517039),(1291,140754267267262),(1292,999917878962176135),(1293,4612240016713468903485),(1294,72846340682231216505757705),(1295,999917328870719623),(1296,9335137996365948010660),(1297,180241),(1298,8191322758109539254407),(1299,1769619),(1300,69823804902881143901438114),(1301,1040457421158686884),(1302,7584202769),(1303,1135039063399170237),(1304,62129789599785),(1305,68723033915428),(1306,8892253978219376681096),(1307,128108541542441),(1308,69521425955105635693084806),(1309,824256599484973119),(1310,69823915520293541906776200),(1311,62128782958640),(1312,100617260679318),(1313,16980385975),(1314,16980517093),(1315,1648379043718479911),(1316,16980476129),(1317,34155475169369098174210092),(1318,828762948898160788),(1319,3557105669),(1320,47832446869511),(1321,30829748465705265861550086),(1322,15089900570890291265540),(1323,1031424932129874068),(1324,67102393575601130919706694),(1325,8389115957),(1326,1013428127752831126),(1327,1085467027878199441),(1328,1085495069048881318),(1329,88859848225856477404135430),(1330,1040457421293019305),(1331,99516138307731),(1332,139103322136766),(1333,9445872507299181199522),(1334,51682885484599),(1335,563017029805056045),(1336,8560068465856640852101),(1337,8449626711987856973988),(1338,16175079569),(1339,9445818456959444689056),(1340,279805279438555332391464910852),(1341,828762948495523990),(1342,252556090025577527100190015492),(1343,1085498367181308087),(1344,950360688592978068),(1345,15235317908),(1346,6510329933),(1347,139105000063037),(1348,756686660008181800),(1349,30829305680793252013326340),(1350,2140029502323630850052),(1351,16322195845417701916852228),(1352,56631425810439),(1353,1071983720276615337),(1354,247606143699950350403966746630),(1355,17531416839961858464342022),(1356,1008926177124515936),(1357,3320765255821304053764),(1358,508963389520404559),(1359,463926292795285545),(1360,495452587550883862),(1361,454892702778335252),(1362,132506655137975),(1363,432396697558696012),(1364,17531343052985563626119172),(1365,76471605571119701638324386),(1366,8560329705974398263431),(1367,1783478785128718412),(1368,9224444015624163000482),(1369,115461875736709),(1370,310776963000320006),(1371,47832917008437),(1372,1071983720075411495),(1373,117661570228361),(1374,132506655170726),(1375,454892702644117512),(1376,47832447131668),(1377,1040453574143393927),(1378,463904850171043881),(1379,463901001410486280),(1381,727939572700690847966047551493),(1382,37783101318059662709833774),(1383,463922444504588329),(1384,391858250309730311),(1385,83020040822866),(1386,3210107296183245389828),(1387,1062975421308764293),(1388,391851654179504150),(1389,56630687752233),(1390,1139506374109200529),(1391,9297974255951700525110),(1392,68726724984891),(1393,2089231806845364757556692634476548),(1394,9224371940433240883280),(1395,9445858998152788189403),(1396,103907406004244),(1397,2089338270595511465460598718169106),(1398,27203708975707365268570116),(1399,68723436593188),(1400,6789212564924643328052),(1401,310776963134562310),(1402,810716109090504756),(1403,3689691126247949647876),(1404,3726512548007116963846),(1405,1126021966459404435),(1406,8389492795),(1407,8560329705973257527431),(1408,26391030702085),(1409,1747451636101980164),(1410,62129655373895),(1411,29140078370836),(1412,7305658333200229924999),(1413,132506655170758),(1414,1139536056761974838),(1415,1783487578738401321),(1416,13429788191944442880044),(1417,1139536614839418976),(1418,104465954168995),(1419,108307734142983),(1420,125359292514404),(1421,1152978135294722103),(1422,139103724904610),(1423,1085497268072390852),(1424,6641575525653079162932),(1425,92368641335345),(1426,89617714692196),(1427,47834259185671),(1428,981897982156111924),(1429,855785096552431751),(1430,432397797070307399),(1431,222105577119788),(1432,432397797271650380),(1433,981897982156128310),(1434,9298172442926566744188),(1435,1035947774888738918),(1436,1085494517078237350),(1437,7674566190327542120583),(1438,1085493419445690537),(1439,981897982156013608),(1441,12819202210),(1442,88859848212345678522023959),(1443,68726725247029),(1444,67623992074276),(1445,18112131077400955559801738128393388038),(1446,247606748421128088847904817158),(1447,222105442885678),(1448,224306815295565),(1449,10847144930335655264275),(1450,131951059345444),(1451,9445732859425439613078),(1452,8389115963),(1453,1040457421158785193),(1454,76470793770247126453911685),(1455,6494042131851214160008),(1456,139103321833634),(1457,1085469776657326242),(1458,67102393535080832861208718),(1459,54432134520902),(1460,14315123785353289572356),(1461,6789226060324322844692),(1462,1013402283457036328),(1463,1031427681043259561),(1464,118478530806414892184436742),(1465,6752319077325906935860),(1466,123160269258848),(1467,1008928925903585376),(1468,7583752239),(1470,10847144917140509089798),(1472,13221019689),(1473,8523251547150365376681),(1474,1022421581367271590),(1475,855785096552456327),(1476,1008906931979452512),(1477,44535388880904),(1478,47834259292167),(1479,490925348289396781),(1480,9445818456959444705440),(1481,1139543211977072800),(1482,88255274419400942389723140),(1483,100617260679191),(1484,5838921736),(1485,16980361435),(1486,1139542662422732960),(1487,1139548160853319905),(1488,1139536611148849264),(1489,137454927200431),(1490,29319956398883712532529156),(1491,1139543209560957090),(1492,508963389318815791),(1493,62129655373872),(1494,70427603671345663134802062),(1495,815249400700108948),(1496,16778911919),(1497,139103724904655),(1498,9335137995816191828137),(1499,98965710602262),(1500,1013408883009814550),(1502,1044962114592628775),(1503,75566719199019676841803926),(1504,29017724957491953632591876),(1505,91812912316438),(1506,1135007721545826428),(1507,9298240007364928602260),(1508,8707894651363545030829),(1509,120407261872268),(1510,1328615222764298316),(1511,837766848812695697),(1512,2324537475457372700676),(1513,596757225156310956348273868950),(1514,53331011706888),(1515,60480052453383),(1517,1153060609606402210),(1518,851279296895164548),(1519,70126220951326327857029282),(1520,1153060609002831968),(1521,8892267488468502978696),(1522,163857),(1523,137454121869490),(1524,53332622827537),(1527,1004415980292866088),(1529,27203708975707367282163756),(1530,222108932620341),(1531,1044962122512392367),(1532,270245118056177705),(1533,15101255888),(1534,1130507972356915350),(1537,4095636594410358423596),(1538,238718270792957957),(1539,9445746397715132317841),(1540,9335137995813037711414),(1541,132506722295971),(1542,70126220757667695589400738),(1543,70126220762173494240026786),(1544,30225322444884697820577798),(1545,29139474219027),(1546,6752319061932744146996),(1547,1819487788119498793),(1549,103364831617157),(1550,8523233532201361793186),(1551,557121380282789031600718938245),(1552,8191286718314249896081),(1553,8301967182756507205777),(1554,1139536614974398628),(1555,1044962122512277637),(1556,4169419075903608242180),(1557,137452779569315),(1559,6510133265),(1560,55531914207237),(1562,1153060608801489058),(1563,65894242622850078675615876),(1564,6778429445)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2739389,get4 s2739389 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2739389 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc6444dc9670bb9 0x744ec894492cf 0x1e9c3648bda936b 0x27262dc85f31406) (w 0x10ec4e489670e21 0x26d423a85b9093a 0x3a4081810714a2 0x1dd24dac3d10f6e)) (q (w 0x129a4e4c447054a 0x259c4e4491d923a 0x26d42b489450836 0x40c0838a51003a) (w 0xf4424e843b01d2 0x1e5a3dbc7b70b72 0x1d5e1fb83630eae 0x259e2cd843d09cd))) (q (q (w 0x191a4dac9050ea1 0xbbc24985af001a 0xf742ae8c2b0412 0x212418f88d30bd6) (w 0x1c9c17e84bf0672 0x17cc4ea8997148a 0x192a1eec5b9054a 0x1edc1e881c10b8a)) (q (w 0x2b52323c4a3094a 0x1114224801d007e 0x2002325c1070206 0x26d2400c83702e6) (w 0x191c3db871d07ba 0x1a9c5a243dd854a 0x42422088f5003e 0x11e448e401f8206)))) (q (q (q (w 0x18cc00f46a788ee 0x3340658a54803f 0x291c275401f803e 0x166c21e863392ce) (w 0x18ec1c88697003e 0xd8c4158796803f 0xfbc1ee847708f2 0x1edc1e881c1003e)) (q (w 0x1d5c1ee847708f2 0xf440e087b707ba 0x1c441fb86a6803f 0x16e42f885f30a96) (w 0x7c38183311292 0xf7423a87b70b8a 0x1d441fb891c803f 0x16e42f885f30a96))) (q (q (w 0x7c38e83311292 0xf7423a847908ee 0x7e3db85c5054a 0xf7600f85f30f4d) (w 0xf7439083310df9 0x7c14a864b01be 0xf7648283d10f6e 0x2754522868b0e35)) (q (w 0x1edc366801f0be6 0x1a2e18c801e8c97 0x132c0b283490f65 0x12e42ee851b12b6) (w 0x1a2c08180c90d4f 0x147c4b2468b803e 0x18ac300863b06a2 0x110407380e3168a))))) (q (q (q (q (w 0x11e40e084b90d16 0x1edc1e8864708ee 0xd8c3c487e886a3 0x192c390835107ee) (w 0x1eac2dc87b70c8e 0x2b721a8c3d1003e 0x1c841fe86b101b6 0x11d460485b91412)) (q (w 0x1edc366871d07ba 0x7c3d58351003e 0x1dac2d7401f87a2 0x16e45ef83110516) (w 0x1cf4365870886a3 0xf4639f86f70e32 0x1c0c3868a9f0e15 0x236437843dd8dde))) (q (q (w 0x13d4493451f8df6 0xf442fc83dd0a3e 0x17e43d343d1803e 0xf461e8877f07bb) (w 0xf4227acb930bad 0x36c21c43d1948a 0x116c03783850692 0x17e429b464786c6)) (q (w 0xadc00f85c515ea 0x1ab21e8c77f07a2 0x2f242ef4537829e 0x177c4c885d68bbf) (w 0x2e7c2d185a50b76 0x1dfc1e885310f32 0xf463bf85f90f4e 0x30c44f78a871185)))) (q (q (q (w 0x1f8425c851b0a42 0x1bdc39f873d0bca 0x19c01445df8e12 0x25fc0e483230642) (w 0xa60ce8ac5158e 0x5941988b8509b5 0xb740e781950692 0x1c64037885d10ee)) (q (w 0x97c38485df0052 0x1cfc3a185b90dee 0x191c1e8850f003e 0x7c21d873f0dee) (w 0x171458d8b6c8053 0x1c9c535851e8bbf 0x1b1437c88110a96 0xd4c0b68af48a3f))) (q (q (w 0x67c013860d0cb2 0x1a9412f81cd039e 0x1e7443b8629074e 0x17141b18adb00de) (w 0x1e9c1e8851f003e 0x177e1b185de8a3f 0x2bda2f2ca430e41 0x73c57a819f02d6)) (q (w 0xe9c2f2825f10ba 0x2b6c03788770c52 0x17141b1879d0bbe 0xa428f84c1003e) (w 0x23d432c451f87a2 0x17d43d3851e8bbf 0xbf419f451f8052 0x1bec3a8825f0f1e)))))) (q (q (q (q (q (w 0xa61e880290a3e 0xf462fa853914d1 0x206228fc59d0f99 0x2ec45bb45e58842) (w 0x191e2dc86d91112 0x2c6a325c0f705a9 0x5345ce468b8eea 0x16e44ea8c2a8d4b)) (q (w 0x7c2f98be08d97 0x1eb406a89c28dfb 0x22e45c38b890d36 0x2aaa3b5c6d905ae) (w 0x1dae36c876b065a 0x9f40ea879d15d5 0x1a2e1ee868a8eff 0x1bf42fc83210efe))) (q (q (w 0x1b323bfc4b90f9a 0x264448147899486 0x1dfc3c487978bf2 0x2adc345477f8dfa) (w 0x1a2e3bf86fd0bf2 0x264434586cb0f2d 0x1e5a345c6fd0bf2 0x1c9c38588bb05e2)) (q (w 0x1b741ee89d50f1e 0x1bf42fc89910d16 0x1a2e03289aa85e3 0xb2a365c0250709) (w 0x2a3a165c41b01c6 0x1bf6437877b06d6 0xc9420c82eb05d1 0x1c301864d0cce)))) (q (q (q (w 0x39c1b5844885d3 0x2a641d282e8864b 0x178c24d84930596 0x106c47542cb863e) (w 0x178e18986fc85d3 0x1c6425c87cd0596 0x2a7419282e91002 0x26b2165c46b0972)) (q (w 0x1bf2326c2810196 0x694318864d1002 0x1f34437877b06d6 0x11d4165436b8972) (w 0xdac2a588290be2 0xb2e18f85b908d6 0x1c2418c80db0d4d 0x16e40e082cb06d7))) (q (q (w 0x2adc1b542cb803e 0x2d3c19c436b803e 0x1936174846b8c12 0x1a9e1b1879d0f25) (w 0x7da2f1c5e30e31 0x168414e82e508ca 0xa0406580bd03aa 0x11d42f1841b01c6)) (q (w 0x12e40e085c50c9a 0xc4a05ecc390b72 0x419286fd08ea 0x16e40e080bd000a) (w 0x1e542ba40bd8e32 0x8b4129854f0fb6 0x16e41b586d9017a 0x1c2205ec01f0e86))))) (q (q (q (q (w 0xdac38c80bd0ed6 0x7c3a185b90596 0x2f617880290d4a 0xbf42fa81ed1619) (w 0x194400f873d0f1e 0x1e3c11385450772 0x2f439e8a490bea 0x2e7a05ec2f1003e)) (q (w 0x7b62b48ba10abe 0x7de43082bb09d9 0x1f020f6c5f903d9 0xf3447e843107e2) (w 0x116c43084170832 0x10ec1b188910eca 0xb2e00f80e91626 0x2340a583311129))) (q (q (w 0x37c2cd86b70eb6 0xd8c43087e7145a 0x78c0ee87d285cb 0xb5412586470b56) (w 0x2e2404c8781106a 0xb942a583311112 0x289c25a869b035e 0x1c6436c843b08b6)) (q (w 0x7c58985b90596 0x10641e68bc083bb 0x27fc3b28861019a 0xd8c07487690f52) (w 0x159459942cb8f3a 0xf442468c351032 0x290c2fa86cd16c2 0x3042172ca490a7a)))) (q (q (q (w 0x18bc46242f184fe 0x11ec1f88681070e 0x166c20c84eb11fa 0xc4e1b187651122) (w 0x77400f82cb05c9 0xe1205ec0bd0052 0x19f4300834d00ca 0x10641e6847b11fa)) (q (w 0x1ea44ff88610892 0x7763ce836301d2 0x21842a7854d0625 0x1eac3d042cb86c6) (w 0x7c2e281dd15ea 0x264a014c029017a 0x1cfc37086a5091a 0x24ba05ec01f0052))) (q (q (w 0xb960a685830b4a 0x17bc25883d3166d 0x123429c814d1032 0x14f42fa86e107a2) (w 0xa439f80bd1492 0x1541bb4029803e 0x2f654184f909f6 0xc4e15b82db1401)) (q (w 0x52c0b2825d0d6d 0x1bdc15288b71252 0xa212ec01f0052 0x16e444d42a5854a) (w 0x1e9c18c843b0be6 0xf7412ec25d054a 0x27cc3944325854a 0xdae0dc864a869b))))))) (q (q (q (q (q (q (w 0xb921e8c15d1251 0xc94152825d0632 0xaca12ec2a501b6 0xc962ee82e589aa) (w 0x24a42ee84d50871 0x116c21985a50632 0x36c152825d0876 0xd4426c43dd854a)) (q (w 0xa945da818316b6 0x1b641ee85051046 0xa412e84bd003e 0xc4e18982a4803f) (w 0xd321a8c18d15ad 0xa921a6c6f10512 0x26241a243dd8632 0xc9c3ef89f31092))) (q (q (w 0xd3414482090b7a 0xa412e84bd0de2 0x20ec07b8682864f 0xa243d7814f05aa) (w 0x72c12f81950e42 0xc9c5aa806f039e 0x24ec0b28189031a 0xa9418983dd0f32)) (q (w 0xa9406d825d003e 0x7aa189c2a507a2 0x8244498767047e 0xc64192423f8262) (w 0xa2c11f8340864b 0xc6c192423f851a 0x60c5ad823f0876 0x14146138823054a)))) (q (q (q (w 0xa412e84bd0626 0x30aa11fc2a501b6 0x309411f85b91766 0xc4c15284bd0306) (w 0x7e014825d003e 0xa613286070c81 0x232a11fc4c9039d 0x9761fb825f122a)) (q (w 0x5cc31a82ff0535 0x7540d38a8b0c56 0x1f6447c82bf01da 0xf642b340ed84fa) (w 0x2ff422b824509ee 0x5ce2f685ef0b4a 0x11420d3c2d703d1 0x22c2152c41f08b2))) (q (q (w 0x65c35e43138aae 0xc961d7852a8637 0xc9e4f183c516cd 0x33418d86490581) (w 0xe1a1a6c27d0196 0x12b21e8c107138e 0xa7401d806504fa 0x16ba1eec1030212)) (q (w 0xb52232c16102c6 0x8bc0e744ad80aa 0x13560b6806f1072 0x12f4280815f1839) (w 0x12be24384ae8a73 0x15162b0836f09f1 0x153e292851d1529 0x76083801d0205))))) (q (q (q (q (w 0x157e49f89530c71 0x3ec16a81d3059d 0x16e42ee41d38f5e 0x2c2c02a8abc8b07) (w 0x16f61858bf880ab 0x13aa2f1c46d0721 0x25cc083803d007e 0x191e06d89f88c5f)) (q (w 0x41c141803d1519 0x160415f82c3003a 0xd14228403d91f6 0xfec03644518686) (w 0x18fc349852e80db 0xfce1f988da8a5f 0x192e2da85b31599 0x19360af816309f9))) (q (q (w 0x194624a848f1651 0xcda340c01f0e0d 0x107c23246a5860e 0x57c008815688cb) (w 0x117c22146bd82c6 0xeb440346fd8832 0x1ba43058a4a8e4f 0x1b1428285070ce6)) (q (w 0x4400580150cba 0x15c43a7460b8cc6 0x16e423247298a3a 0x1b5e24286d688cb) (w 0x1b1428e85050db9 0x30aa3b5ca310ae6 0x175c1aa877f8b7e 0x97c2ba851b09ba)))) (q (q (q (w 0x2c00a85050cde 0x1e260b1815d0022 0x15d457085b30c15 0x1e24339851d10f2) (w 0x1ba43b583f107ce 0x2c00a85550ac2 0x196a305c54b0022 0x57426c476b84be)) (q (w 0xd841c1478982c6 0x16e42f9888e8f27 0x1e5e1bc82a48f2b 0x11f23ccc3cf06f1) (w 0xf0431d867d0eae 0xec428286950ace 0x117c51885730d8a 0x2c00a87e9120a))) (q (q (w 0xfdc2a581ff0022 0x16e42f841ff8dd2 0x152c2b3c5ef0bf6 0x1a1a33ec31f08ea) (w 0x1e8600f875788ca 0x1eae00880150016 0x7fc26e83210e6d 0x14742f786dd0f12)) (q (w 0xec43d586ed0bf6 0x15cc12d82530a36 0x15a418f867d11e6 0xfdc24e816302ba) (w 0x1fa4482845f08ea 0x19f6491861c83ff 0xce45ac846f0b96 0xcf4129825b08be)))))) (q (q (q (q (q (w 0x1e863d086ec8e6f 0x5448287e90e6e 0x1cde1fb80110016 0x5740b080db0561) (w 0x7fe0ff87368f5b 0x1b2239bc35f0891 0xe5c3bf47b39342 0x32c546477f873a)) (q (w 0x16f40cd8303019a 0x135441c87cb1546 0x1ede13e806f02da 0x1eca3e0c7ad0d91) (w 0x5740b082fd060e 0xe7423f87968f67 0x1e5e07d8a4088ff 0x1b623e9c15f02c2))) (q (q (w 0x14023f0c1ff0c8e 0xd7437086bd0c16 0x57c4ff88910c17 0x1b5434480e902c6) (w 0x1b8600a80110016 0x2cbc291866d08e1 0x205c15f87f30b9e 0x1b842cf85970832)) (q (w 0xacc17e868901d2 0x1bb40ae816101b6 0x543f086d5003e 0x19b60ff80110016) (w 0x106c21b8b171289 0x182c22346e1882e 0x41458086e11122 0xc7c16a80df00de)))) (q (q (q (w 0xb5c337825f066e 0xa540b1815f0cda 0x36c15982fd0f5a 0x7c376815d02c2) (w 0x2c00a87e10daa 0x20c1d141638022 0x17940a68c230252 0x2adc396831f0192)) (q (w 0xc1c21d868901fe 0x54008801f0dda 0xb2c34a40ff8016 0xe8c2008bad0d7a) (w 0x37c09981c10bca 0x58458a82d505ba 0x20c09282b70876 0x3fc0af81510252))) (q (q (w 0xc7418387bf0032 0x7fc36c820503f6 0x7c37681630d42 0x4ce00880150016) (w 0x111c22f85231659 0x167c3b885d10b9e 0xcc416a80df0b32 0x1efc00c80ff02c2)) (q (w 0x8140fd831d060e 0x58c350801f0dda 0x57c0ff86d90016 0x4ca165c011002a) (w 0xcc4165829d0192 0xc1c3df801901fe 0x1bb410281fb063a 0x2c0b186a1003e))))) (q (q (q (q (w 0x7fc36c8011002a 0x1cb43e9868881ff 0x20bc008800b002a 0x107c0ff86d908b2) (w 0x1a1c23286ed060e 0x440b186a101fe 0xa9207fc0150016 0xc245974133890a)) (q (w 0xd0c09941638ef2 0x37c467413381fe 0x25d40648103120a 0x3fc1a283430682) (w 0xe541cd81331532 0x25d20fdc0ff0742 0x1b3c45d41ff8192 0x4860408120840b))) (q (q (w 0x21c2165c0c90871 0x88611484dd0442 0x161218ec45b0861 0x16640b28879040a) (w 0x816183829d0542 0x1a82232c49d03b9 0x10dc06480db040a 0x19e41a28341068e)) (q (w 0xe6c0fd8999003e 0x81607f83a1072a 0x140427c81b10a21 0x106440284428c17) (w 0x17043f584f88cdb 0x155428385a30b7e 0x111a367c5f71416 0x11a400b46d98b2e)))) (q (q (q (w 0x11a625e836f0b5e 0x24ec26d8503145d 0x295c1ac818d06a2 0x108c17b46e1897a) (w 0x16fc5f347ad94ce 0x1f8625e84fc8fa7 0xcea3f5c0cb0c01 0x251219dc4b90f9a)) (q (w 0x2aa2403c8f9156e 0xbac3b781c7041a 0xc19d833f0672 0x154443741c78972) (w 0x10540ba81c50eaa 0x18742e4869f0c3e 0xc186863f0c0e 0x1f344f5400385ce))) (q (q (w 0x172426641758972 0x1e940ba830d0006 0x168423181c705ce 0x41c08180cb0172) (w 0x2f344ec40038972 0x17c35340b996a6 0x11bc25341c580ca 0xb9e1b78312838f)) (q (w 0xc2175c08d0159 0xf540544031806a 0x14cc26b40358166 0xcee12f86a48627) (w 0x28ca1eac4790891 0x169c063446384fa 0x41a088c4290222 0xf42214c05f0082)))))))) (q (q (q (q (q (q (q (w 0xdbc43546a780de 0x1dec11b82028edf 0xf42101c4b909d6 0xdf61be837b0f46) (w 0x86610c8211067d 0x24923d1c05f104d 0x2d4c067482381d2 0x2df40008a511116)) (q (w 0x2cbc31a86150c56 0xafc19183210582 0x16c132400181d2 0x18d4304864301ce) (w 0xcfc19c82310c7a 0x1856071810680b7 0x4a2413c2551219 0xd4a3bec1230efa))) (q (q (w 0x12442eb4829874e 0x20e62ca8a1a9057 0x164a01bc359006d 0x100459445938bee) (w 0x7442804849880e 0x3e4079845090d7 0x2a2c171445188aa 0xffc2028b2888ab)) (q (w 0x3f407a86a090e3 0x22561ed8962911f 0x15ea44dc2830635 0x119c2d7425784ae) (w 0x10cc05f80c308a6 0x442061c4bd083e 0x107c21785d70922 0x10be06984368223)))) (q (q (q (w 0xe5c20f86511431 0x119c01986a088cf 0x10c2233c41f0186 0x119e20f84670bae) (w 0x107c233836f1399 0x1bc1be88ca88cf 0x1c4420f86ef1012 0xdf623384590e12)) (q (w 0xa4c1d285c31651 0x13ec32981310e9e 0x19402f854b0bfa 0xfdc26083870ae6) (w 0x5fc1ae80b50e22 0x44426b851b1456 0x3cc20f845706de 0x1a8422c87090932))) (q (q (w 0x12f42338aad184e 0x442098c37d0a0a 0x107c173842f01e6 0x140c5568c270d42) (w 0x10ba088c4bd0262 0xb9c08880c30bae 0x2ab461386a1083e 0x30e25e81310a06)) (q (w 0x1bc0e5880d0709 0x2c84585819506ba 0x15a425e84e10982 0x4c406186ef0a06) (w 0x44607d84568187 0x4c6032805f0c05 0xdda173c59f1785 0x1c221becb0b00aa))))) (q (q (q (q (w 0x2340a0442f8fd2 0x3a419887028283 0x170e28e875488cf 0x9c1c8825b103d) (w 0x27b449685c30af6 0x12e428e895b12ca 0x20364a6884c8b87 0x176a328c6511415)) (q (w 0x20622edc5dd0afa 0x12544a34425884a 0x21c425544958ab6 0x21360398918903f) (w 0x22c625e85051559 0x22de14880f505a1 0x1e7a3d2c7a51551 0x44c477479f81b2))) (q (q (w 0x141c5388bd28227 0x25435083790362 0xcf21bcc6c9011a 0x23405748b9841e) (w 0x233e1ac8974918b 0xf2469c131020d 0x83e19c833d041e 0x1f0a46dc5f313a9)) (q (w 0x16e42f682ed048e 0x15cc1e6890685db 0xce417e85dd0a36 0xfdc2dc83a5063e) (w 0x1f0e389890508be 0x37c0a5811b0285 0xd244ba80c90206 0x146c2c1896f0e3e)))) (q (q (q (w 0x1f0c2f8854b0ae6 0xfdc1fe89050d5e 0x16e41d284990876 0x1c2438988db0e22) (w 0x1b2438982ed0bea 0x52c054411b8932 0x147438580c30492 0x17042a58bcf0ae6)) (q (w 0x16436485ed0bde 0x1abc041806f0dde 0x12641fb83d100d6 0x50e08d841f0e22) (w 0x25ec2e582530cf9 0xc7c19c833d16b2 0x11b41fb89050286 0x17141d287090bf6))) (q (q (w 0x4ca0a1c11b0e22 0x28640198433017e 0xce20f84591152 0x4ce24c87110286) (w 0x126422c85f7103d 0x20c02780ac8287 0x1abc13984570812 0x2f9437780df00b2)) (q (w 0x1e7c46a81030212 0x19f624c841f0192 0x1fec05682730ddd 0x287c1ae804b009e) (w 0x126426186af083e 0x41c4e383848f87 0x1a8405a881f8262 0xecc30c86670f86)))))) (q (q (q (q (q (w 0x25d41a483570776 0x50c384846d0cfa 0xe5c1d2841f0266 0x17a208dc11b0932) (w 0x1c242fd83f703a2 0x1714388851d0e22 0xdc42f28b288267 0x107c50f811b03a3)) (q (w 0x52c42643718932 0xe0c37783e304e6 0x2ca233ec35d0ff6 0x9cc2f2814b132a) (w 0x115c06f89250dde 0xbc26186af0cfa 0x107c4ba834906b6 0x1e7c26084990236))) (q (q (w 0x199a017c70906e2 0xd2405a8619103e 0x1e7c46789750d42 0x2ac21adc499083e) (w 0x74422b43718f36 0xbc385835b01f2 0x107c384846f08da 0x12644c987130236)) (q (w 0x194423f402f8d92 0x50c2fb8a190b7e 0x46c20f802f08b2 0x3e4512402f8932) (w 0x74624c841f0287 0x1c2c0998b5d0e25 0x251405a81fb119e 0x19402c80df0206)))) (q (q (q (w 0x1bbc03586af00be 0x1c441fb83d100de 0x7443cf841f005e 0x46c2f28b290e12) (w 0x17142fd40b58932 0xf6439385e9120e 0x117c05a845706ba 0x1c4420f8709120a)) (q (w 0x2ca41e08499005e 0x2ee205ac11b0bca 0x22a4152848301be 0x179459480b508b2) (w 0x2d624c811b083e 0x4ce23682f91209 0x1c4c38483c108de 0x16fc2dc80331652))) (q (q (w 0x10ec0178711016a 0x133a017c11b0932 0x1c3425c88ad10a2 0x1bbc28485070e16) (w 0x249402c83810067 0x1bc01940b5820e 0x157a019c38500b2 0x1c344b981750c06)) (q (w 0x46e28485070e16 0x37c32487810e05 0x2014127823e83a3 0x13cc0e886670abe) (w 0x746377870b0a1a 0x20a438686570b11 0x1bbc0e884c10186 0x42405b80250236))))) (q (q (q (q (w 0xd7405a80330702 0x128c25383e507de 0x1c4c4a9893f0b0e 0xbc3f487110be6) (w 0x41c1bf80b48067 0x161c019845701be 0x1fa438884a7083e 0x112c2f84033805e)) (q (w 0x25543178a8c816b 0x3343f5411b8972 0x8fe1e1832683a3 0xb52193c791106d) (w 0x6c43b384ff089e 0x784414435b8a0e 0x9c10a84c9064a 0x110c2cd8b4483c3))) (q (q (w 0xf5c4de43c38892 0x1fc1df444b86ee 0xb1c307407f86ae 0xb52163c289055e) (w 0x6dc43a847f848e 0xf6407a83768907 0x3c27e84fb05aa 0xa2421185af05ea)) (q (w 0x35416344cf897a 0x16bc17b82f3099e 0xb1e14484bd0846 0x89c267c0d10565) (w 0x6dc104818909b2 0xb1c00a8289097a 0xb542f385ae8a1b 0x13ec14480bf018a)))) (q (q (q (w 0xaca05fc4bd0a1a 0x3160c484d9044e 0x31410480f10905 0x12f400a82c7017e) (w 0xc4c00940bf8512 0xbd42d784210bae 0x13dc1bb805305aa 0x25b44f482090512)) (q (w 0xb1e2ab86bd097a 0x5940c6895f0cdd 0xd0217ac1b9032a 0xbd2189c4db1062) (w 0x13f40dc831314ca 0x1af425e80bf058e 0xd0c0c68312858f 0x12f427d84f90372))) (q (q (w 0x1a0a17ac6bd017e 0x13de0c68483840a 0x10b426d450d8626 0x1ebc2d78189018a) (w 0x13f402982d50bce 0xa2425e850d0372 0xb1c17a86bd017e 0x25ac44c40c585ea)) (q (w 0x60c0c6866f0686 0x2fc189850d02ca 0x69c33742c7897a 0x15fc1ae83490ff6) (w 0x1e2432684db09f6 0x5740af80ff0dd2 0x12f405f82c70016 0x2fc1ba8afe817f))))))) (q (q (q (q (q (q (w 0x1ba205fc4bd018a 0x15043d740c581fe 0xb1e0c48bae834f 0x111a17aca2f09b9) (w 0x196431b88f50832 0x20a41f883e70ca6 0x1fec4868629004e 0xc6417a431384be)) (q (w 0x3c41a142ab8556 0x6243d782d500a6 0xaaa17ac289031a 0xe4c078834306b2) (w 0xb3416a805306ee 0x13cc14484bd065a 0x205405f8503018a 0xaae05f8503018a))) (q (q (w 0x13cc14482f51341 0xaac05f8503018a 0x69c17a84dc8557 0x299c16a846906aa) (w 0x2564467834301ea 0x13cc1558375083e 0x140c0628289097a 0xc5c15941a7817e)) (q (w 0x6dc23f42ab8312 0x31414482090a72 0xb1c0d380bf0a06 0x12f406a82890f5a) (w 0xcb6410810685eb 0x28a217ac0f105e9 0xa2416344698b82 0x140c0628468858f)))) (q (q (q (w 0xa242d781a7017e 0x13dc159447f897a 0x13c40dc853905e6 0x2fc28182c708fe) (w 0xa242d782f5034e 0x21a429c42c7897a 0x69c05f8503018a 0x13c60c48a7288ff)) (q (w 0x31414487af06d5 0x13c405f850309e7 0xaca27bc4bd06aa 0x13dc1a2818d061e) (w 0x31414482c708fe 0x13c417a80bf0a06 0xe52163c4bd06aa 0x31416380dd09e6))) (q (q (w 0x13c417a80bf0a06 0x4a163c4bd06aa 0xa24187c5610fa6 0x12f40dc8501058e) (w 0xc4423f41a7834e 0xd4437082b30a7e 0x69c24180dd031a 0x140c14484bd058e)) (q (w 0x135a05fc2f5017e 0xcac10441a78bae 0x14145158bf702fe 0x1e0405f82dc858f) (w 0xbd624180530372 0xb1a188c5ad0861 0x31402982f50bae 0x283a163c4830372))))) (q (q (q (q (w 0x187217ac1b906e6 0x77c169432b900a 0xeac30e41df85aa 0xcfc19c85d50462) (w 0x129a1a8c93f12a6 0x24ac389437386fe 0x2f7a1cac70b0e22 0x2c9a1d5c5a30b82)) (q (w 0xdec43544318b3e 0x166c25b844706ba 0xce21bdc4d1099a 0x291c3bd447f8f66) (w 0x54437344d1915a 0x1eac23f86ec89e3 0x11440344f3863e 0x24043b482c3003a))) (q (q (w 0x8f43f744f781d2 0x129229cc5931416 0x146654284a30a32 0x14fe15f8b7d0581) (w 0x17c2176c5f505d9 0x15062d88595110a 0x5122abc4b710f5 0x3fc592457f821a)) (q (w 0x161e60580c481ff 0x1e7a2c4c48d16e9 0xa4c08945e781b6 0xa4e0a78c228227) (w 0x11a201bc0d9006d 0x3145ab44698b46 0x19360a5889e8c1f 0x304a1eac35f07a9)))) (q (q (q (w 0xc8c2c046518196 0x71603781c48b03 0x1df2036c1c100d9 0x2c2a114c1530452) (w 0x16fc573467d86ba 0x1ebc45946838bee 0x96618482588dc3 0x1b3a373c4f30f5d)) (q (w 0x1eec2a446cf891a 0x1fbc11d84fa8a93 0x24163423b8b46 0x12f4532841d001e) (w 0x13ea374c3970726 0x120a1f5c5ef07d6 0x117c2e8479b801a 0x834266479f8b66))) (q (q (w 0x1eee2428a188f5b 0x8223e1c01f0e69 0x1f4e2d5828f167a 0x2d923f5c7db0bb9) (w 0x2bc4eb82711686 0x207e00f8700900f 0x213611a823909d9 0x20a61c388290709)) (q (w 0x152c27588591069 0x1ec06c8c1e90a3 0x21a603586c090b3 0x22923b1c19d0ec5) (w 0xf2435c505097a 0x28a243dc1f30642 0x124c2f648858896 0xf2448444938b7e)))))) (q (q (q (q (q (w 0xb4614482d09133 0xc6e32e831b10b9 0xcaa05ac8bf0169 0x78438985d50602) (w 0x72c12a824f128e 0x1bc42e81d70e22 0xd7445f88090ff6 0x128c23a83c508ae)) (q (w 0x65420f802f094e 0x70416e87810382 0x182418d41e181be 0x2dc0f0870301ca) (w 0xd743fd88d5004a 0x254c251847508ae 0xbc20f80df127e 0x40c4e8810883c3))) (q (q (w 0xe4446b81c68637 0xcae2ec847908ee 0x25c22ecc8ad0e15 0x166c319489f819e) (w 0x1c0c2d888348c67 0x841d780eb0b9a 0x11bc1f783870706 0x11d434b86990c76)) (q (w 0x17621d7c47708f2 0x1e0c0ca82dd167a 0x168c2d387ef17fa 0x27fc3818331106a) (w 0xd8c38884750d92 0x176644880df045a 0x1c2c16a87d30ddd 0x13b440881950332)))) (q (q (q (w 0x1b2411685d90a96 0xb720ccc3630e22 0x1c2c16a87810fa6 0x15742768811032a) (w 0x224406f86c90a96 0xd8c4ff87030662 0x15442898bfc8bb3 0x6642ec83af106a)) (q (w 0x224438180df0662 0x1a04389871113fe 0x11e423a83630876 0x4c41f783868333) (w 0x18cc34b86990c76 0xd8c23c84770332 0x23541e141998f3a 0x27d41c2862d004a))) (q (q (w 0x8fc1f781c50cce 0x166c20c84a501d2 0xd8c0cc875b0892 0x4c45c583868333) (w 0x154434b86990c76 0x21c43f68538875f 0x1b242aa86830bde 0x116416243c38bee)) (q (w 0x130448b8709083e 0xb1638986810ad2 0x179c1ae8b810871 0x116424287bb054a) (w 0x10be017842f083e 0x16cc11c88870999 0x2b8443c83370b2a 0x105412f865b078e))))) (q (q (q (q (w 0x13fa289c51d0eaa 0x13fe1ae837f130e 0x8dc41c83810399 0x19b4553861d1066) (w 0xc04184851109fe 0xf1c20a83f70a26 0x1c1c32d87550a96 0x15a40e084c1085e)) (q (w 0x97c162870d0a3a 0x1c1c07187648703 0x23444028833005e 0x27b413b85b310ba) (w 0xe0412f84b90c36 0xb121c0c2c50a3a 0xe0432d442f8a26 0x1bc2b5842f0602))) (q (q (w 0x22a2162c2c504be 0xe0620f84590fea 0x152c2aa88110e19 0x17bc2338106885f) (w 0x1c1c21785f7091a 0x1c44217c06f0702 0x10541c444ff858a 0x29d435744158696)) (q (w 0x14e61af89428a27 0x5bc25b8ab90395 0x144c384416f9862 0x106433383e507d2) (w 0x13fc38443e98886 0xb1438883e9155e 0x1fec1a5806f070e 0x184c44f860287d3)))) (q (q (q (w 0xfa63c6868b07d2 0x9aa27fc3570871 0x11bc331426b84e2 0x18320b1c1630fd2) (w 0x3a457842719382 0x1ffc265456b81be 0x1e02265c38307c6 0xac0c545d98362)) (q (w 0x28f4136821f00ea 0x14c607817f03d2 0xae0d88a650a0a 0x176406f8073176d) (w 0x79c1368bb680eb 0x62e2ec80df0362 0x62c02380751829 0x11c60a40758bb2))) (q (q (w 0xdec28e8712808f 0x7ea0c5c7070d02 0x37c0c588b701fa 0x5f402383290e22) (w 0x1c2c0d8807502ca 0xae36485d90056 0x28a42b1844f0be1 0x169c2d5828f0412)) (q (w 0x1b2401587af1706 0x2902015c5d90362 0x30344b4404781e2 0x1d60d886c90f5e) (w 0xcf411c82e11345 0x1abc1318a2d0f7e 0x6c403a820b14e2 0x85c4d14075856e))))))))) (q (q (q (q (q (q (q (q (w 0x28c19e823905c2 0x1ac1318a2d0f7e 0x12643e4417d87f6 0x13bc22b41fb8662) (w 0x126452081fb0b5a 0x1d638880750362 0xcfc2bd821310f9 0x1d20fdc25b0a42)) (q (w 0x2dcc520407581f6 0x1abc03a888f0182 0xadc0d8871102fa 0xd242f38a8280eb) (w 0x1c2c373826f0996 0xd6c2f840c1896e 0xd741ba80c1042f 0x155459c85070b46))) (q (q (w 0x1d60d880750436 0x223c350829105a9 0x7ac60681d28183 0x3040c28a7100e6) (w 0x1abc45885050d92 0x2c84549854b145a 0x13840d880750982 0x5fc0f540758662)) (q (w 0xa3c60686af179e 0x152c449830f145a 0x14143748b21083a 0x130425e88c11526) (w 0x6c403a84e10d92 0x7ac1f188a68183 0x152c449804f0ae6 0x16ac3b3841d0e4a)))) (q (q (q (w 0x62a027c26d0362 0xb540f5846702ca 0x107439280531126 0x1abc027826d0e0e) (w 0x304385851d02fa 0x1d43408713056e 0x11c35041d38362 0x13340b281eb00e2)) (q (w 0x9b402781d3096e 0x1a04389851d14e2 0x5f435781b100ea 0x11e15b80c10e16) (w 0x2b9424e83e711f9 0x30a423a8805071e 0x14744f68395069e 0x13e389870b0e22))) (q (q (w 0x13c2cd84b70821 0x1ebc60682d501be 0x1a0436480470756 0x3040d880750e0e) (w 0x127455340478e22 0x11a42a5838f0e1e 0x11d438f835d0c16 0x20cc222844708be)) (q (w 0x1ebc2ca859b098e 0x92c04b837683a7 0x11a43f784ef00a6 0x13c25b81d2812f) (w 0xb5406f818b012e 0x1d434087130e0e 0x1c440be86af0362 0x78c15b80c10e16))))) (q (q (q (q (w 0x1b243d7802b008e 0x23c2b1824a809f 0x16ac14788850412 0x1b243d7804f0b4e) (w 0x5f435781b100ea 0x11c0f182b70e22 0x21440d404f8056 0x94c30e845d1652)) (q (w 0x15d41f183e707e2 0x82c2a585610ae6 0x17ac24685fa810b 0x79402780850be2) (w 0x1abc57e804703c6 0x304385851d02fa 0x1d434087130e22 0x2b2047c2b70056))) (q (q (w 0xddc04083cf07b6 0x23c5fe87bd00a6 0x78c0f2804f010a 0x5f43578afd008e) (w 0x1c44060870b0a3a 0x6c403a86810e26 0xae19882b70056 0x15542d18331042d)) (q (w 0x2352015c02b0436 0xd940b78615128a 0x155403783e906ba 0x11e38382c50e22) (w 0x17c2027c02b0dde 0x1d62d284170fca 0x2162eb8a731651 0x23e10487ef0fbd)))) (q (q (q (w 0x23c29a8b81163d 0x2c2c43a835d00ea 0x1bbc36485550a06 0x1c2c0158707097a) (w 0x2140474075809e 0x17942b185610b5a 0x6540b28501059a 0xc4c42e890d06ba)) (q (w 0x1c2c16e84bd0d92 0x1d4388825f009e 0x13e01587070dde 0xe0438481e11249) (w 0x554389807580de 0x30c38582c50e22 0xae015804f0dde 0xaa027c0fb02e5))) (q (q (w 0x234350402b8662 0x25e24f8382810b 0x1c1a056c351094d 0x128c482802f0332) (w 0x52c1bc81468183 0x1c4c03a86ef0bfe 0xcc407d8111129e 0x1fa438880c108ea)) (q (w 0x1c1c017880b0d5e 0x30e384802b0e1a 0x11bc1c38131155d 0x1c4c0aac7e907ee) (w 0x7c1b181990f3a 0x1c3438480c10186 0xfb43a740c18056 0xe1c2e1806500be)))))) (q (q (q (q (q (w 0x1ac28987108187 0x2cc411f83870186 0x117c060849d0f3a 0xd8c39386810e26) (w 0xac386802f0e0e 0x1654496864a8187 0xcfc2e885d504a6 0x187431f8b5082df)) (q (w 0xfc413b417384a6 0x24b40b9857b0aea 0x5ce2ca85b30b92 0x21343ba875f0e0d) (w 0x24fc4a982b71346 0x30423a82ed0e26 0x30c015870d0d92 0x1dd4152870682fb))) (q (q (w 0x19542af418b86ba 0x5f419e82530e52 0x5bc0b985cd0a46 0x1c4c49f8953093a) (w 0x30c38686c905da 0xac06084750316 0x8bc11984ec82df 0x12e44ae84d082e7)) (q (w 0x20141e288fc82fb 0x5f4349852b0e9e 0x254c49f863f0d3e 0x1a141c6855f0caa) (w 0x24fc4a9849d0c7e 0x21340b9833c82fb 0x1c4c0b7817d02e7 0x30c38686c905da)))) (q (q (q (w 0xac06084750316 0x5be3af80c08187 0x37c23388510fcd 0xd8c3ad87650b36) (w 0x1c1c061802b0e1a 0x306060848d02de 0x105c20f8ad30e0d 0x30e015870d0182)) (q (w 0x1aba0b7c2dd0f71 0x20a40c2806b006e 0xadc0e08a630e16 0x194c300862b0eea) (w 0x39c3ce801b0bfa 0xac38684171122 0x5bc060841f0e0e 0x30401586c90012))) (q (q (w 0xb742b540098186 0x1c1c20b88910b5a 0x30420f802b0e1a 0x30c2d68a4082df) (w 0x76c26d40c38182 0x1c2c004818506b2 0x6540d788830d42 0xac386816f0186)) (q (w 0x107c38384230b52 0x169c05a40098182 0x2d619186068057 0x180c0cd8061131d) (w 0x18600487030c46 0x154a060c52504ad 0x195434e874f06c6 0x11e423b8aaf0cc6))))) (q (q (q (q (w 0x1a744ef82e28187 0x5be30e866315c2 0x11b40b7835f1011 0x15cc11980c30942) (w 0x1c0c1fb80c10af6 0x27641f640c38012 0x11e43a78a5100ce 0x222a0b7c35f0a72)) (q (w 0x18403388cb004a 0x2764250846d0cce 0x1c0c37783f702de 0x8e416140618012) (w 0x2b34128819711e6 0x10f425d8441126a 0x11dc55786550e9e 0x1c0c061816f00c2))) (q (q (w 0x71c1fb80090dde 0x2c2c3ba406187ee 0x11c386406786ba 0x1bbc03a8707153e) (w 0x1c0a023c0090e06 0x30e383800901d2 0x1d8c22382e71641 0x11c38580670186)) (q (w 0x1c0c2b480750e0e 0x1fa2023c0090dde 0xb140308707005e 0x1bbc38480470e22) (w 0x1864c98710808f 0x1a0401787e90932 0x11c38940678d92 0x1cda023c70900ce)))) (q (q (q (w 0x24381847901d2 0xdcc3c640678e12 0x41c528801d0c1a 0x27ec033896101d2) (w 0x1c4c00487030e12 0x1c24253843b0d02 0x25143ce80b880cf 0x41c081801d14a2)) (q (w 0x1c0c074806708de 0x1c4c02381c10012 0x19e384843b0d02 0x183420d88910171) (w 0x267c104407581d6 0x1c2401784a28173 0x182061c0670e0e 0x11d438486c90fd2))) (q (q (w 0x19c383802f0186 0x201c41d808480c3 0x1b24594808300fe 0x201428d845d08ea) (w 0x30c3cf814b05fa 0x1644019858e810b 0x201428d80850ab6 0x1c44357827305f2)) (q (w 0x11c3f483ef07f2 0xf141f182d908ea 0x18438980c3094e 0x1c240338707005e) (w 0x29b438340338012 0x243818475090a 0x10bc38540478066 0xcc02383c30a06))))))) (q (q (q (q (q (q (w 0x1b5c34040478dde 0x9e401940618066 0x17dc2aa804700cf 0xd7452e40478066) (w 0x37c074890b0e0e 0x1db415e82c30b3a 0x1c0c0ce848d00ce 0x21b2033c0330012)) (q (w 0x1c1c15e8a5d0b4a 0x37c074835d0b3a 0x152c55084ed09d2 0x1c0c0ce803300ce) (w 0x17dc023870d0012 0x1dea023c0330dde 0x1c3401984850316 0x17dc36488b480cf))) (q (q (w 0x6fa042c033090a 0x5fc0f481f10092 0x1c2a024c26f0a12 0xb64042804900ce) (w 0x15742a580470012 0x1c3423280328093 0x19e00487070e06 0xbc2e640498092)) (q (w 0x2d8c43885910a36 0x17a42d885c10b7e 0x1843898067090a 0xcc36485f70092) (w 0x1b2402386cf008e 0x7ec385402f8066 0xa143c6800110d6 0x1bc377894513b2)))) (q (q (q (w 0x40c083801d0f46 0x1c0c074802f0e22 0xfc447e402f8012 0x1b642bd8b05088a) (w 0x149412d85970b66 0x77401740478fe6 0x1c1c019849d00ce 0x2122004c0090e06)) (q (w 0x2451186af084a 0x53c15c402f8066 0x2edc01780330012 0xbc06f8426805f) (w 0x14fa004c0330012 0x12245c8402f850a 0x1261d688028067 0x26c2030c0d51309))) (q (q (w 0x24f44a2406781c2 0x12f428189e8810b 0x356218891a8187 0x1e2075c55514fd) (w 0x3243df80a305fa 0x1e6131806b0212 0x19cc21082ef018d 0x24c04688bb0412)) (q (w 0x28e36e813f012a 0x22ec3e782f30411 0x1b7404a813b0126 0x512063c0830102) (w 0x28c063813b9632 0x52c040807b023e 0x28e4be8083023a 0xf82052c0a507c1))))) (q (q (q (q (w 0x1442b2824b014e 0x19cc009813500a6 0x28c0a580931076 0x146087808300f6) (w 0x2c2052c04b0149 0x8f40528057079e 0x1440a38241048e 0x494339810f0026)) (q (w 0x1ec041814b1076 0x20c58c80930146 0x2d0c24d814480a3 0x1b74028888c80af) (w 0x1460a580a30102 0x464041814b0275 0x1440698673011a 0x20436e8b4300f6))) (q (q (w 0x1874129866080a3 0x52c06981228147 0x226a052c10b00a2 0x34c24140a7850a) (w 0xc9c32440c781b2 0x172c368843881a7 0x47645585f08233 0x1ddc16082350345)) (q (w 0x7c3ac411f84fa 0xe445578be88247 0x3f407a8482824b 0x4ee00f8730826b) (w 0x2bb209fc01f0e65 0x32c54a416f819a 0xf4c206417d853a 0x6662cc85848317)))) (q (q (q (w 0x8120cdc14d0ef9 0x9c20d1cc1b1076 0x4620dfc0cd0196 0x5b446486b30192) (w 0x62e1db818a8233 0xa720e3c3090c7d 0x6fc18d41998332 0x11b41f28391037f)) (q (w 0x74e25184a5150a 0x220edc31b0655 0x231c39d40ef81de 0x78e40a812883c3) (w 0x1bca0f2c42914f9 0xa3426741f1860e 0x85e23b87f683f7 0x49a10dc4ff0019))) (q (q (w 0x22e04581290256 0x3b2093c32116b1 0x126422840ed845e 0xafc05382c28257) (w 0x8ce2b08856814f 0x10ca11ec3070385 0x215440942478842 0x246c5e842518a3a)) (q (w 0x129212bc27d0386 0xccc0a242639212 0x205409041458126 0x344085814511c6) (w 0x42e0068c3681a3 0xb92090c5870685 0x2a020a2c5ad085a 0xc648980dd0062)))))) (q (q (q (q (q (w 0x37600b80130f35 0x1d22085c0130215 0x19441b4271845e 0x9e623785d284ef) (w 0x2982146c3070e59 0xd3456042b9832a 0x3a416081970c72 0xd7c55342bd84fa)) (q (w 0xb3631b8b02858b 0xb961858b8f0b9d 0xaf613e85bd0579 0x16f4396834d0c71) (w 0xc8405a42e784fa 0x1ab44108bd4816b 0xbbe2478b3e85db 0x1d2179c8e70e81))) (q (q (w 0x3a400e810714a2 0xc3e24d8bee80eb 0x10d2189c49b1841 0x334082431b8b4a) (w 0x26bc03b432980ca 0x12c3cc434d8162 0x2254040883d0152 0x306c41d866e86a3)) (q (w 0x193c322851486b7 0x1c04004846d0722 0xd3404987db102a 0x241425283e307ca) (w 0xbf40a5809f0d8a 0x1c121b2c231049a 0x102437f825b1086 0x179459f80830166)))) (q (q (q (w 0x19402f898d0012 0xe0c1c3834900b2 0x9341188365093e 0xd6c17e833f0672) (w 0xd7439382ed0296 0xd6e20f837506de 0x14c05886e3028d 0xd32025c08d0096)) (q (w 0x12c1bb83cf07b6 0x296c3f8831f049a 0xd2404b84428097 0x36c4888439082e) (w 0x207c0a5804b0012 0x12741ad86f508b6 0x33a04bc35d05da 0x4c41c28109004a))) (q (q (w 0x33e3c68aaf0c26 0x233c1ab8bcb136d 0x19bc03d8ab3069b 0xdbc1ba88f1083e) (w 0x128c06d80cf0dea 0x52c04b84a707de 0x33e004835d05da 0x52c03d834d12e9)) (q (w 0x2f8c13580b8869b 0x1b1433780770226 0xdbc1ba834d0296 0x12c40f407787c6) (w 0x364544404b8dea 0x12c1ba80770173 0xd74176814b019e 0x25c25387e90dfe))))) (q (q (q (q (w 0x264c46d82ee8097 0x193203bc6c5092a 0x113456e82db03f2 0x107c48880db1402) (w 0x7e45a18146812f 0x52c2198add089a 0x2e52067c6c5083e 0x18ac32480bb14c6)) (q (w 0x18d431c86090c3e 0x17c17f8b4f0c0e 0x247c1ee817300ca 0x2406481090206) (w 0x22543628097019e 0xd74176804b0df6 0x11d440f86f50e02 0xc7c1eb857e812f))) (q (q (w 0x9ac041833d167e 0x23b405880ab049a 0x225436280590296 0x1c041ae82ed0096) (w 0x241437f881f0dea 0x25e04b84a507c6 0xe14084834903fd 0xd7440f86f5012e)) (q (w 0x194c4b98352812f 0x11b41c886370c1a 0x25cc19240ab8946 0x18fc30188050d26) (w 0x254c49f855f0c3a 0x9405b80ab093e 0x41c0eb83f707ca 0x5cc1c283870212)))) (q (q (q (w 0x1a4c001852a8157 0x18fc0988461100a 0x157c1f283ef0c3a 0x1fa42538953127e) (w 0x296c00440038202 0x11340a3898d063e 0xd2421c814b08b6 0x324001849f0706)) (q (w 0x5cc1768895093a 0x12c37d80970156 0xd42001c47506ba 0xc7c5a1833d049a) (w 0x2254362814b028e 0x11d41ae82ed0096 0xe001810301be 0xb7c1848b2f1345))) (q (q (w 0x934135833f067a 0xf94331814b0162 0x2a1437f846d07c6 0xc48284a3094a) (w 0x25c0b980ab00b2 0x1bec1ae86c505da 0x234a001c04b112a 0x11c31c862d16a6)) (q (w 0x1bfc270845b093a 0xc8c19086f501d2 0x11940b186f68097 0x11242cd841912ba) (w 0x12c37d83631122 0x12e37a80e90dfe 0x25e1838b490b09 0x22055c6470011)))))))) (q (q (q (q (q (q (w 0x33e18380bb81b6 0x262a089c4991371 0x52c59d416388f2 0xf8c05086ad0106) (w 0xe940988aaf094a 0x51a050c05901c6 0x2cfa08ac149022a 0x2cfa0fcca130926)) (q (w 0x2fcc14e41ff892e 0xce419f8231123e 0xbb623684a284d7 0x2d2206dc0db03c5) (w 0x86419f8585041a 0xfc41c441e3860a 0xc5400440498092 0x61e0c3800885df))) (q (q (w 0x220bdc17b0011 0x1d7400442b18562 0xabe1578008862b 0x22159c2b30011) (w 0x35c00442b5856a 0x6060c0800881af 0x2216bc2d70011 0xa8c00442898512)) (q (w 0xa2e14580088547 0x220c1c1830011 0x63400441898312 0xb7614a82dc831b) (w 0x63a16cc29505b1 0xa540c9418f852a 0xc6618c80088327 0x2218bc3170011)))) (q (q (q (w 0x205400443258fba 0xd6e40e800886a3 0x221b2c7c70011 0x23c400443739222) (w 0xdee4c6800886f3 0x221c0c93b0011 0x25440044389925e 0xe564ed8008871b)) (q (w 0x221d2c6110011 0x295c00443ab9146 0xede5268008875b 0x221e1ca5f0011) (w 0x256400443c58f4e 0xf6e56f800887a7 0x221f4c8e30011 0xef400443ed96de))) (q (q (w 0x10465008008877b 0x2209ec2950279 0xa543be441d933a 0x10b614a8bdc884b) (w 0x22217c9330011 0x143400440bf817e 0xaae15580088863 0x22114c2950451)) (q (w 0x271400442d185a2 0x11465408008889f 0x220fdc1fb0011 0xa540cd406180c2) (w 0x30e06180088337 0x22068c0d10011 0xc40044145828a 0x2606d80088063))))) (q (q (q (q (w 0xa82036c56900d9 0x3c434340db82ce 0x33460240f181ee 0x170414585ae852b) (w 0xd4443383e88517 0x71e18081c688bb 0x29da230c48109e1 0x8443d64467829a)) (q (w 0x12061d8852a88d3 0x123e18385d10b0a 0x1f6224ac0b516d1 0x120224fc2370472) (w 0x7cc577893102da 0x167449c87048903 0xa8414e816702d6 0x108c210810a8943))) (q (q (w 0x212c04e82088217 0x12ee2ad849b07c2 0x137a029c0530959 0x110a256c5350312) (w 0x11e42a6836910be 0x224405f86fa86d3 0x1ec11084170336 0x3643568a83086e)) (q (w 0x37c4f98a2306b2 0x105e3af86f5029a 0xd6406c84bd0441 0x1343028483037a) (w 0x105c0ef81470486 0x123452183310d8a 0x1ec220bc14d0bfe 0xb7445082cf0692)))) (q (q (q (w 0x120c04380d90012 0x51c121804d0c0a 0x21e2ff833103be 0x17541a582c50db1) (w 0x306c17e881310f2 0x1bfc28e8c29100a 0x127451186ad14ea 0x1d7c37a8a430e02)) (q (w 0x27cc00d80df0df2 0xb145118536858b 0x21c37f42c581be 0x90c02681bd01d6) (w 0x1be416281df028e 0x53424683310d8a 0x7e2026ca430e02 0x53424685f714ee))) (q (q (w 0x21c20b804c810f 0x61c1c0404d8662 0x3643c182dd06a2 0xe3c3f7866f0b4e) (w 0x17fc36281b70372 0x77c02686f5003e 0x11b431d40878662 0x18d40e3895304f2)) (q (w 0x15a42a886970d3e 0x17bc2d885fb0a52 0x5d43fc854b0be2 0x21c37d84b910de) (w 0x1bdc37a801f103e 0xcc40ef8195009a 0x1fc4050866e810f 0x2ec06c81090206)))))) (q (q (q (q (q (w 0x1bea050c81f0192 0xcc40ef819510e6 0x3ae24c86f508ea 0xd4411382dd0d45) (w 0x2241ab812d077e 0x3ac0db81b90cde 0x17fc25283e30142 0x11d424c830f0dea)) (q (w 0x1bdc19881df0d8a 0x20fc0be4089809a 0x28616e830703c6 0x2b842b881630cc1) (w 0x1ab2075c2311346 0x1b1410582590c9a 0x52c502845c825b 0x19842b48b230bf6))) (q (q (w 0x11b407584a508f2 0x268c4a98ae108de 0xcfc19c82310176 0x127440f801f0d8a) (w 0x13437840eb856e 0x107c50c80b8836f 0x107c219848708b2 0x122c50340b988b2)) (q (w 0x17dc50641bd8802 0x10e41a4887e83f3 0x1bfc40f87bf019e 0x1bd40de86ad02b2) (w 0x27dc1c141598172 0x42c34186fb06c6 0x5641f18405167e 0x12aa0dec0b90dea)))) (q (q (q (w 0x6f62fb81bd091a 0x10e41d9810b0865 0x3740858818844f 0x2f9435684070487) (w 0x6f40ac82270192 0x1ab42468a0682b3 0x5640648be5044f 0xd2443f822684f3)) (q (w 0x6f437f82790872 0x28d459f415982b2 0x164410846102a2 0x41c07481b6837b) (w 0x1bd412681f9037a 0xce419f831f0172 0x1bec0ee81b6837b 0x12742fb803306fa))) (q (q (w 0xc1c17e814d083a 0x2e437a881f037a 0xa0c0228270836f 0xb0c02383371202) (w 0x3a4232804b057e 0x1bd424e804d0de2 0x2e437a881f0dfe 0x1d22023c159036e)) (q (w 0x119402582c30072 0x1bc4337822d01d2 0x624026883b07d2 0xc241c0841d031a) (w 0xbf418080cf060e 0x1b140a681b7008e 0x2e437a881f02b2 0x11c0b186f6808f))))) (q (q (w 0xacc0c483e88097 0xa2405d8351009b 0x77c05086f9036a 0x17fc04480870cde) (w 0x23d4378801b0662 0x1b1406f80e701d2 0xfc30640898876 0x224224801d020e)) (w 0x128c542846d0722 0x11c37b881f05d2 0x3f8096 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,30830818381368439580491816),(1,109412682047528),(3,220453289377796),(4,783715406342881332),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(14,180229),(15,2072663),(20,33852062992223840661471248),(21,65592158710366119300235431),(23,88859811125186252303917062),(24,118759604920372),(25,1153054010859184288),(26,7637744768020833730696),(27,1031414484353220741),(30,34088551809046),(31,92365285679144),(35,15100870696),(36,563017031214538760),(37,92364815851560),(38,69217939950445637099749428),(39,9445813951710079991991),(40,125354057506916),(41,896320791733747847),(42,132506655170695),(43,7637726754722842624142),(45,277324865150372321577427681284),(46,5838807047),(48,1134989028707237940),(51,255033179546539802133392449540),(52,47832447131665),(54,125901665017873),(58,123627312207287356209160232),(59,1139543211305664552),(60,87968514179089),(63,1062963875027230853),(66,1918646052142645919750),(67,67103279019326567736975400),(68,15090193325757127000087),(69,923342939589288084),(71,8338874177855457427618),(75,68726724927524),(77,8191286718314249896071),(81,269901155030468521481365495852),(82,125354191757412),(83,2287643987311497232388),(85,15101255732),(86,4612122918174818156604),(90,213859239911468),(93,1220660),(94,71939646596769812619755668),(95,127008962437172),(96,563012081197359145),(97,1085494519158644788),(98,1966243),(99,16107348102),(104,8191084039837471350836),(105,218256749535255),(106,47832447131655),(107,10000310324),(109,270245117720600596),(110,131956026753228),(117,302201151324013161158060121853707478728744),(118,2069055869756830250668593640701991),(119,1026874047126208553),(120,963870935705747542),(127,10939580516),(133,14161658060),(136,999917328870719671),(137,1153054010187808930),(138,999903580948439182),(140,65286606431652692009328681),(141,31133566358615309953417220),(142,8781690632658748948646),(143,255033179546553311831286497284),(144,8560329691126360490116),(145,131949717749847),(146,123325043858897201502191633),(147,8389091383),(149,1040450275608117380),(150,67102135253630106051387432),(152,26642366473),(153,37783101264018116985864268),(154,1080982120351064196),(155,201764276387884),(157,139103255052384),(158,139103723774005),(159,139103523487844),(160,8191075029339883053191),(161,999917328870793351),(162,8744788131264694026292),(169,138554573168781),(170,37783101264019216564535314),(171,8560329705974331129990),(173,9298244508218461790415),(177,6510272591),(183,3320765255823652986886),(185,6912786479),(186,6913040431),(187,10773348923201055662084),(188,722987208006830026910370938884),(189,95119098552372),(190,30225359338372845508296710),(192,92919806599220),(193,125905424130100),(195,95118829854772),(196,125905692565556),(197,1080995317242536077),(198,125905155432500),(199,774711505958502453),(200,1026915284316102788),(201,1026915284114505781),(204,563009331076177940),(205,9298172417633705623605),(209,846764700607758449),(210,10846928735012546469894),(211,8707908163813708087502),(212,27204041017110589860069415),(221,819750800968704134),(223,224855966785577),(225,279256165937225769),(226,463924643527835657),(227,224858516987950),(232,216057591799814),(233,4612122919274128252969),(234,55528894382125),(235,6510190600),(237,4612194978517433524244),(238,56631291994167),(239,855784545789984918),(240,76170222351147474696445993),(241,8389042221),(242,252556090025591047795347881988),(246,1139543212245655721),(248,563005483322351657),(251,4058747614811174461495),(252,132506252337342),(253,103365100068916),(254,828762947890700311),(255,8228229759804418359336),(257,33853723433395249075404844),(258,80273342496881),(259,55531914666061),(260,102266259734690),(263,4161200150),(267,53332421566486),(268,892973),(269,981903479848206469),(272,8449626707038511038612),(276,9298240007363049455669),(281,1153048513301045438),(285,75868876875959185482023074),(286,562984041973194793),(287,56630687965263),(289,16107815116),(291,14698610836),(292,131957436235919),(296,7969660041314437996604),(299,215419702752330950350376943620),(300,8388976657),(302,508962289739964424),(305,4575229430576483778636),(309,3320765255824123011092),(314,277313379838514095941117673481),(315,434181),(323,19042574141505591390339090),(324,12282388532),(325,124258908332084),(326,68723168157716),(329,1013423728363749521),(330,29140413915141),(337,103916265431092),(338,123709958054086),(339,3320801288470640820242),(340,140744938217535),(341,9335083923479846879284),(342,238717171281338376),(343,846777896961998900),(344,828760198978109492),(345,846774597487591476),(346,846777896022474804),(348,1085495069048881191),(350,4612077863484497764393),(355,4868350302393597628638938247872644),(357,14497120277),(358,3689754181594427990020),(360,828762947891413044),(363,101717107875892),(364,12416630837),(366,12416516149),(369,33539064520742),(370,563017027187785773),(371,37781145733485025370161193),(373,7674638247921580048519),(374,68725987065947),(375,12684992564),(376,3689614556259667820550),(377,4169324483266855952406),(378,1040455772629557383),(379,124258908332187),(380,427891448395448396),(381,1022421581635739802),(390,4575067281746565644332),(392,14497120435),(393,932349587208978577),(394,101166680678452),(395,139100905906228),(396,16980090932),(397,138003206406292),(398,123159665328324),(402,828762946817654836),(403,3691421701),(404,3556950021),(405,1837537375027994711),(406,11275468822),(413,563012079989465129),(416,887298196832829572),(417,896305396087570564),(418,950348591616016516),(419,124804368744580),(422,968387179515617413),(424,103915527094324),(429,828760199582089268),(434,1139514621251829812),(436,508963389251969103),(437,1040435979809603719),(438,32989308690452),(440,75566756056459235562979490),(441,14497234996),(443,117661570228358),(444,14429610036),(445,14430011444),(446,1085494519158980814),(448,846769099929452596),(452,1026936176379166772),(454,1139542110049198132),(455,9298285040065083850942),(456,224306412503116),(458,828760199649312820),(460,14942326625993236824068),(461,932334193106534532),(463,309515537338333352333466976260),(464,986377388634980484),(465,119860593524899),(466,569517405508717460693048934452),(469,1031425481684066356),(470,1031424931324395572),(471,33854018531760832527056914),(475,828762947757178932),(478,1139536060788932660),(481,1085464827848171572),(482,17181941812),(488,999917328869752840),(489,896305396288897076),(490,53332153065494),(493,9297906693159451541556),(494,47283026960404),(495,563000534513369133),(500,95669055668276),(501,633897239760711477159113711638),(502,1031427681043161140),(505,508967237811183693),(506,68725986926609),(510,1139548152262303761),(519,33853944789819433645621292),(520,16980049972),(521,131956429430928),(522,68726255362056),(530,9297933720256385220661),(531,15101255830),(532,319495),(534,851272699623800885),(535,68915560921586090655121460),(536,594281345004146868788713799732),(549,1126017567943016582),(551,1130504672546816052),(552,950360687451996212),(554,2068956826090948387987620001529860),(558,6420196608761421504564),(561,68723168157732),(563,1153054010859307213),(564,55531914272813),(565,2287634981210210484228),(574,1576312102623821902),(575,10939768894),(576,110016861775403971802210345),(577,131951194325124),(583,110016861820450416187842604),(585,17181663422),(586,30225470027841188217004036),(591,61026586763311),(592,34155954703637575805075462),(596,1080987069898670277),(598,8892375604548789968948),(599,1153045214162247840),(601,56631426146372),(602,15369699461),(605,8892267506063239381154),(607,15436906723),(609,6510116881),(616,13503521121745284743238),(618,55528894357545),(633,1564835),(634,76473450452716847661359264),(635,5838979127),(651,67627347927078),(652,4612122919272182038572),(655,56629077106735),(662,9298127387684947132540),(663,37480722248663321169739820),(672,999903579136122950),(674,1044962122311327951),(675,1135039063399170220),(676,633901471333153050184327495877),(679,2535581007850779731441294495596550),(683,1071983716048068679),(684,8892375605650314879142),(687,217711691661358),(691,1080994767486828734),(699,4169450593401734242312),(703,999903583431557262),(704,3691372566),(705,16980476092),(706,68727664902197),(707,15571148963),(708,14966947936),(709,77380144857964065217847501),(710,5369266217),(713,8892375605650248040624),(731,499934197147156524),(739,37782953708079925550268453),(747,125908712800453),(749,1139548160853401788),(751,178676478173188),(752,1157556511042060466),(753,15053106167432971141196),(754,219),(766,213856219611140),(767,1499283),(769,218254266122244),(770,67102135280663800927486102),(771,213858904293420),(772,222652312633348),(774,224851335888900),(775,9445813951707194065046),(779,4612194981816908029993),(780,6510207044),(782,3320765255823988736044),(784,3219749),(785,3252517),(787,3350821),(788,5369282601),(790,3252519),(791,56631627628551),(794,216057927548972),(795,213861052039244),(796,217707194990636),(797,216060075294796),(798,222105241501740),(799,224854020571180),(804,218256749289476),(806,8191178622027722571921),(808,3557064723),(810,3252549),(811,3318085),(814,222105241526313),(815,3691323399),(816,33853944789827131569438764),(817,222657145061452),(818,224307217989731),(819,217709342736460),(820,1751961835148001326),(821,33853723433401847286186060),(823,756685010740740136),(825,1026900988382969956),(828,1134987379439861884),(830,132506655170631),(833,132506655138011),(835,963850593599782998),(836,819735405523927094),(837,6778568709),(839,3285357),(840,56628540227631),(842,1035908187637710950),(845,1008886589873487968),(850,68723637919792),(851,999917328869752873),(852,16845930644),(853,55528894136325),(862,127558852722851),(865,463926291520200745),(867,7231853341407437701252),(869,38484316323845),(873,125358352932996),(876,67625804152854),(877,56631627604047),(879,972833048876195881),(880,9445818455307559731362),(882,8389402701),(883,12819292332),(885,1071983719874216099),(894,51133398310982),(898,18135842856281024290144260),(906,18135842856281025699545094),(911,6375989316),(915,6241755206),(916,97927603583770076916531249),(917,56631627620431),(918,32989040254996),(919,68727060865041),(932,30829748429675369062522886),(935,1459221260218761286),(938,62129655382057),(939,9334786668309637005398),(941,56631157776466),(943,15101255863),(944,16980386011),(946,56631157776406),(947,1071984270166614182),(948,5838921748),(949,563012083211083817),(951,8523409190731657134287),(952,51682885394454),(953,16846094484),(955,34088551882774),(956,222108932603959),(957,60480052568134),(959,1794211),(961,101167352135830),(962,9335137996365948010692),(963,30240126828564),(964,129757943210147),(965,62126568210473),(966,5839044627),(967,16980385980),(968,30240126607365),(969,56630218186820),(970,139104396026044),(971,118209782366374),(974,6912925715),(975,68725852823612),(976,734167012603887740),(977,450567),(978,2048766024654777453000669905854468),(980,56630687752199),(981,2072739),(983,105015642783906),(985,10939768893),(986,56631627382820),(987,563005482449936425),(989,1013428677844287623),(991,7583793169),(992,12349366324),(993,139103657705574),(994,56628540219439),(997,32989040255012),(998,56631426015279),(1000,8191210153272293859463),(1002,1139534964633067667),(1003,7584186385),(1004,34088551882790),(1005,139100905914530),(1008,1044962122512515238),(1009,1787980734951243780),(1012,7584096348),(1013,1139548160517324962),(1014,9445818464106941382829),(1015,138000387637410),(1016,8389042224),(1017,68727664943149),(1018,1237000),(1020,56631426293839),(1021,4698177577),(1022,68725651185684),(1024,55531914305541),(1026,68726725271643),(1028,62128917102633),(1030,463924641380319239),(1031,563000534983155732),(1033,563009333827764284),(1035,68725651431484),(1039,92367298945064),(1041,5838921769),(1042,137454927175870),(1043,3020234788),(1044,1459221259547115524),(1045,1031446924644434117),(1046,30240126844950),(1047,14497234965),(1048,1044961022799282309),(1050,137454927200439),(1051,3556835333),(1054,7674638263316085088398),(1056,125908578107525),(1057,14094467093),(1058,945863677914292274),(1059,55528894308390),(1061,15973728443),(1062,56629546967087),(1063,120409141018772),(1065,4026867729),(1066,14496727109),(1068,8301755492132537303173),(1069,7583809553),(1070,3221561382),(1072,495452589698629654),(1073,7583875089),(1074,7674638264415596716168),(1076,138548129792009),(1079,60480052568102),(1083,56630687858729),(1084,563017031214735420),(1085,3959873558),(1088,968355291329208390),(1092,9335178527110239469730),(1093,47832446959624),(1096,56630687973398),(1097,1044962122310688903),(1098,15436669071),(1099,62129789599789),(1100,558498586838007879),(1102,1153060609606951141),(1104,563012082606833717),(1111,1130534910794539170),(1114,1153043562075881634),(1116,4161249325),(1118,139103389237426),(1121,454896551270432809),(1122,7674638256168252833927),(1125,62128917086216),(1126,62128917282893),(1127,125908510998661),(1128,31131979875570177766735876),(1129,26642399250),(1130,335892),(1132,140744401281079),(1133,16980517069),(1134,495452590638030889),(1135,3173083187703512612868),(1136,9335178504565552709680),(1138,34638307655721),(1140,7583793193),(1142,16980336855),(1145,62129789739056),(1146,224855966539780),(1147,490947890089598984),(1148,47832917008403),(1149,4161200147),(1150,432397797070323788),(1151,123159665328276),(1152,47833453936695),(1154,7584096350),(1155,558497487125069900),(1158,3221561380),(1159,11073355817),(1167,3557138452),(1168,1153060608331407522),(1170,335894),(1173,563012082607079492),(1174,62129319985231),(1176,68726724976693),(1179,68725651243067),(1182,22542538678277),(1183,8389361709),(1184,224853684822022),(1186,234198726703366148),(1189,1787976885586771972),(1190,56631425687559),(1193,8389361723),(1195,234199826416320516),(1197,59380540940324),(1198,56631426277455),(1202,59380540940356),(1207,427893097662890060),(1208,47831507435527),(1210,14430011540),(1211,118207432671273),(1212,108312969494662),(1216,901258132033129809413424119852),(1217,1220649),(1223,88255274414892394825711620),(1225,139104395968674),(1226,8892262985418631422092),(1227,16980517052),(1228,981902380337037398),(1229,1004422578034016342),(1231,7674638263316085088392),(1233,283758665985802284),(1234,1139548160047677613),(1235,130857119236286),(1236,122060220711062),(1240,255033179546539802133392408580),(1241,1153060608934805556),(1245,118209849516210),(1247,6510329873),(1248,712711),(1253,51682885427238),(1255,1837528577726980174),(1257,923341288442593425),(1262,6493974569610130817159),(1264,14698446996),(1265,56631426162767),(1270,68726255534157),(1271,31131795439656287464644612),(1272,1085497268072390820),(1273,824251100920053800),(1274,3468393257657849970692),(1277,68725987041367),(1278,131951059804241),(1279,47834259308599),(1283,1013431976446263441),(1284,137454457438383),(1285,1153058959735447774),(1288,140753462108350),(1290,16980517039),(1291,140754267267262),(1294,72846340682231216505757705),(1296,9335137996365948010660),(1297,180241),(1299,1769619),(1302,7584202769),(1303,1135039063399170237),(1304,62129789599785),(1305,68723033915428),(1306,8892253978219376681096),(1307,128108541542441),(1308,69521425955105635693084806),(1309,824256599484973119),(1311,62128782958640),(1312,100617260679318),(1313,16980385975),(1314,16980517093),(1316,16980476129),(1319,3557105669),(1320,47832446869511),(1321,30829748465705265861550086),(1322,15089900570890291265540),(1324,67102393575601130919706694),(1325,8389115957),(1328,1085495069048881318),(1329,88859848225856477404135430),(1335,563017029805056045),(1338,16175079569),(1340,279805279438555332391464910852),(1341,828762948495523990),(1342,252556090025577527100190015492),(1349,30829305680793252013326340),(1352,56631425810439),(1355,17531416839961858464342022),(1357,3320765255821304053764),(1361,454892702778335252),(1362,132506655137975),(1363,432396697558696012),(1367,1783478785128718412),(1370,310776963000320006),(1371,47832917008437),(1372,1071983720075411495),(1373,117661570228361),(1374,132506655170726),(1375,454892702644117512),(1376,47832447131668),(1377,1040453574143393927),(1381,727939572700690847966047551493),(1383,463922444504588329),(1384,391858250309730311),(1388,391851654179504150),(1389,56630687752233),(1390,1139506374109200529),(1392,68726724984891),(1393,2089231806845364757556692634476548),(1396,103907406004244),(1399,68723436593188),(1401,310776963134562310),(1404,3726512548007116963846),(1405,1126021966459404435),(1406,8389492795),(1408,26391030702085),(1411,29140078370836),(1412,7305658333200229924999),(1413,132506655170758),(1415,1783487578738401321),(1416,13429788191944442880044),(1422,139103724904610),(1429,855785096552431751),(1431,222105577119788),(1434,9298172442926566744188),(1436,1085494517078237350),(1439,981897982156013608),(1441,12819202210),(1443,68726725247029),(1445,18112131077400955559801738128393388038),(1446,247606748421128088847904817158),(1447,222105442885678),(1449,10847144930335655264275),(1452,8389115963),(1455,6494042131851214160008),(1461,6789226060324322844692),(1464,118478530806414892184436742),(1468,7583752239),(1474,1022421581367271590),(1476,1008906931979452512),(1478,47834259292167),(1482,88255274419400942389723140),(1483,100617260679191),(1484,5838921736),(1485,16980361435),(1489,137454927200431),(1490,29319956398883712532529156),(1491,1139543209560957090),(1492,508963389318815791),(1493,62129655373872),(1496,16778911919),(1502,1044962114592628775),(1503,75566719199019676841803926),(1506,1135007721545826428),(1507,9298240007364928602260),(1515,60480052453383),(1517,1153060609606402210),(1521,8892267488468502978696),(1522,163857),(1530,222108932620341),(1531,1044962122512392367),(1533,15101255888),(1534,1130507972356915350),(1537,4095636594410358423596),(1539,9445746397715132317841),(1547,1819487788119498793),(1549,103364831617157),(1556,4169419075903608242180),(1559,6510133265),(1560,55531914207237)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2739389 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17ea050c5a511fd 0x80405085ed06e2 0x7c21d86c507d2 0x11c01f833108ea) (w 0xbbc0c382b28143 0x28614480a10173 0x132067c1890565 0x1be407581b505fa)) (q (w 0x19bc096808703be 0x1b1414480a113e6 0x40c0648475103e 0x10ec01f85ff0662) (w 0x2b82026c0470dee 0x18344d1855f139e 0x1fc406582310c06 0x13452d830703c6))) (q (q (w 0xfc025881f0de2 0x41c02f801d0206 0x32c4d88748809b 0x21ec13e882d03c6) (w 0xd8c00040878b02 0x2abc03a83908003 0x1e34000893f08de 0x1340438945050a)) (q (w 0x40c00e810700be 0xfc23b804b103e 0xe42000c0470dee 0x11dc00080890dca) (w 0x1bdc40f804b007e 0x1ec4ca4001808e 0x1924511403f8786 0x268c394832704ca)))) (q (q (q (w 0x174423789cf0792 0x18fc28c83070b0a 0x181c32086390caa 0x46c0bb404b8462) (w 0xe3c06680cb0df6 0x16642d88a33053a 0x18e423a86230096 0x8c418f85c50a32)) (q (w 0x78c52d8307067e 0xac0ef404b8dee 0x3ec4dd811108a6 0xc7c19086f10932) (w 0x11c16e8a5b0096 0xae00086f5083e 0x26a025c49103fd 0x88c4bc8b4301f2))) (q (q (w 0x1b141c0812906f6 0x12c01583790176 0x13659f80010dea 0x17ec25d84030659) (w 0x17bc21980df089a 0x1b145a18565028e 0x12c05d8047083e 0x2cfc04e80010dea)) (q (w 0x1b1402682ef06a2 0x1ab2025c02b0b8a 0x934057804d8986 0x2417e833f0132) (w 0xeec1d983890cde 0xdec1a4835506ae 0x1bdc20f86c50096 0x1bd40158379008e))))) (q (q (q (q (w 0xd2426140098002 0x1bd402386f706f6 0x240a586ad0002 0x13437b40098056) (w 0x3e40a0404b808e 0x12c0a5834d0cde 0x124408789e10692 0x1bd41bc8009073a)) (q (w 0x2601580bb0002 0x22f437c84b7040d 0x1bc409a82c9119e 0x152c2f8831f007a) (w 0xec42bd857304b6 0x10dc1a4871f120e 0x115c06f81030192 0x1fa4001847508be))) (q (q (w 0x16e437f890507ee 0x11c37b841f00ee 0x437a80090e02 0xa6c10a85748003) (w 0x2a5a001c30504b6 0xfec03c4009808a 0x11e1f385728057 0x1dda025c8b90671)) (q (w 0x2be2026c7d90082 0x1d619c833f0462 0x37203bc48b180d 0x17d41e240798a7a) (w 0x259428d8a48810f 0x26647d846a8113 0x26c43c780cb15d1 0x2241a780990642)))) (q (q (q (w 0x12e4406869103aa 0x21e09f808704fa 0x1b540438b1d0f85 0x3641a64087803e) (w 0x2663f887588113 0x2a4204dc3ed0001 0xa040b584a111a2 0xa74150859d04fe)) (q (w 0x38407285fc8143 0x10e02188de815f 0x3ae412899b0be1 0x43e38b8a45010d) (w 0x235406484f50d51 0x7b444e80010b76 0x208dc14d0bf2 0x267c1f441298306))) (q (q (w 0xaba096cbe30786 0x65456c41418b4e 0x3a427c84fb06ba 0x5ae1ae82b882b3) (w 0x269c18f89010586 0x60e2aa80e902b2 0x1daa076c0ed0fb1 0x7c38b41878b6e)) (q (w 0x6de28487848313 0x10ba07fc4c101fd 0x3fc33987b705b6 0x456d8ac10192) (w 0x1a1c15b834102c2 0x175c27981f881ff 0x6f624183410efe 0x6f60de86d317f5)))))) (q (q (q (q (q (w 0x288c0efca750031 0x58427982d501be 0x7b61a0848302be 0x3fc59c88d90d29) (w 0xddc0af81ed0d12 0x1a1c00f86790726 0x120c1a085f7037a 0x7e43bf83a281ff)) (q (w 0xd0424180ff09e6 0x6f636180ee81ff 0x7b61a087570dd9 0x1fec0008a1d0709) (w 0x13f4261835d0032 0x25e41a483470906 0x3fc34d834102be 0x40f880ee83ff))) (q (q (w 0xd2424181ff0a0e 0x3fc34d81ed0ce6 0x89e3cf82ec8447 0xcfc13286430c76) (w 0xd0410281750f66 0x259429387b5042a 0xd2426184b90966 0x3fc34d86730d2a)) (q (w 0x7b41118695037a 0x19cc07f869b0692 0x37c16a82da837b 0x11fc49287c1063e) (w 0x7040af816103e2 0xd041a4801f0cf2 0x1b320f6c1bd0ce6 0x58406f80e905aa)))) (q (q (q (w 0x12cc33541f182be 0x7ac28386950972 0x7c410b810700b2 0x204c18f824d0a4e) (w 0x19e43d9847f067e 0xd241028483003e 0x19cc1a0815f12f2 0x40de80ff0d36)) (q (w 0x140c0ff41bd83da 0xd020f6c1bd0906 0x253408341f18f66 0xe44333860d0262) (w 0x1754259846f08da 0x3340f885cf0b2a 0x7b434a851b0196 0x7c61a480ff0d36))) (q (q (w 0x1a2402c82bb020d 0x427483ad03d6 0x1f34126865d0aa2 0x198c34e847f067e) (w 0x11bc23685950966 0xbf42ea8ae10b9e 0x146c26981f10566 0x1a54064815f02c2)) (q (w 0x3fc34d81bd03da 0x8141a489790682 0xb6c51d847e83e3 0x57c0b0892501be) (w 0x25e415880010682 0x26020b0c34102c2 0xe4423685b314de 0x32c066860d0d26))))) (q (q (q (q (w 0xd841b383ef02c2 0x142400087fb0b1a 0x7b434a81f10f12 0xd2410284830192) (w 0x6f426080ff0d36 0x16408441618682 0x4284827303d6 0x57c4bc848311aa)) (q (w 0x6f41a084c30032 0x58407f869b0692 0x3fc3d586ec81ff 0x260c4ba40ff8682) (w 0x7c33c415f81fe 0x6f607f837a82c3 0x1e520b0c1610d0e 0x6dc29884dd085a))) (q (q (w 0x6de07f83470906 0x1d40f6c2fd132d 0x19cc08481030076 0x5844218483036e) (w 0x3fc33c87a1068a 0x1d607d80f08077 0x86a019c5f70065 0x53c03b40f181b2)) (q (w 0x586062843080ef 0x3420d1c14b0345 0xc1c0cc40d1802a 0xfe005803e836f) (w 0x28a0f8c14b08b9 0x12e431740a38422 0x46608c86de83ff 0x2108c26d0001)))) (q (q (q (w 0x5ec000421584de 0x86e284800082f7 0x2111c5050001 0x9cc000426d8a0e) (w 0x9a6134800084df 0x2133c2670001 0x1c4000407380e6 0x6060c0800080e3)) (q (w 0x2138c2d70001 0x6ac00041d983b2 0x6b60d680008357 0x20d9c1b30001) (w 0x5fc00041b18362 0x6160c2800082ff 0x20d7c1af0001 0x79c00041e983d2))) (q (q (w 0x7be0f7800083cf 0x6ea000c1eb0001 0x7040c841bb8382 0x63e0e0818e8323) (w 0x14420f5c1c105b5 0x70428742738382 0x7060e082dc84f3 0x57e241815f0435)) (q (w 0x136c112818f06f5 0xe8407f8347034e 0x136a141c15f0736 0x59404b42858252) (w 0xe840d384db0a36 0x57c142803b0736 0x25e141834701fe 0x136c26b8225031d))))))) (q (q (q (q (q (q (w 0x63e0d884fc82bf 0x10d2112c21b09b5 0x3fc1a280bb08b6 0x2bbc4d142838876) (w 0x82c19c833f0462 0xec23183070326 0x25c18e419382ca 0x5741a280ff0326)) (q (w 0x64e42182a0812f 0x146c2e785991089 0x64e0c9816509ba 0xa12120c2410375) (w 0xd0c27c429b8436 0xd1c24185550b0e 0x2bbc020839e855f 0x5b442384d5157e))) (q (q (w 0x234434a42b980de 0xc0c14c85030396 0x19cc0c9815f0616 0x235449280cb0572) (w 0xd1c07f848300de 0x57e01d8a4f083e 0xae6241826d055d 0x2b4065846f1535)) (q (w 0x7fc3fc880115f2 0x89c15c86950972 0x19cc19f83390462 0xc1c0af8097044a) (w 0xd1c07f8483093a 0x1d7c34440ad8076 0x3fc21c80c90e5a 0xc1c056869b08b2)))) (q (q (q (w 0x2f940ef40ad8076 0x1234258415f8906 0x24c447b8aee83bf 0x964429867300b6) (w 0x42c00c819300d6 0xf8c1ff84050816 0xd1c07f8483040a 0xc1c0af80cb019a)) (q (w 0x6605686870076 0x53400c85f703bd 0x12042af40198906 0x32c30486030cba) (w 0x17452786930e2a 0x492085c307037e 0x190c2af826508de 0x32c0e886030c1a))) (q (q (w 0xc1c1138af9019a 0x1a52092ca5b0462 0x19cc09281ff0572 0x78c118810b044a) (w 0x8143f8809714b6 0xd1c07f84830076 0x2b434380190d36 0xd0a04bc1bd0033)) (q (w 0x25c1a3818f0d7a 0x19aa056c48304da 0x27fc224841912ba 0x42e25c836301d2) (w 0x134420c8a550d3d 0x57e3ce83630cd6 0x7141c3818f93c6 0xd8c4f6868b0216))))) (q (q (q (q (w 0xae434a84b9040a 0x42e04b86870076 0x27b4618818f0c51 0xabc34a84b906c6) (w 0x25c343803b040a 0x20d201dc6730216 0x10d418d83450dd6 0x1554552845b0176)) (q (w 0x6407f8483146e 0xec339810b012e 0xaa4161403b8d12 0x3a40ce88dd159e) (w 0x120c3548a0a831f 0x2ae20c9c0c901fe 0x11d437589cb0686 0x1a542aa8ac10326))) (q (q (w 0x42c1a38483031e 0xa0a0c7c0970d0e 0x63c2fb81eb0f82 0x25c34380190906) (w 0x19cc01d82b70216 0x235457981068077 0x21dc085c06f00ba 0xec14d80bf0d2a)) (q (w 0x120c07f83470032 0x1b1a0c7c0970d0e 0x32428184db02ba 0x1a2456d8ac10d2a) (w 0x1a1c01d829b031e 0x3fc1a38019012e 0x29435c403b8906 0x296437874c812f)))) (q (q (q (w 0x1141b183291515 0x3fe0bf8000808b 0x2e20aecad114f9 0x159a05cc5a701ae) (w 0xfa20c7c3330ac6 0x35c18a844f1762 0x85413482088327 0x14cc1aa84de837b)) (q (w 0x11e2a68046837f 0x20b20efc451086d 0x166c07489ff09c6 0x10ec09e87c2840b) (w 0x8560118176827b 0xc0c13f8aef053a 0x462112c6210c6a 0x10453e41198a3a))) (q (q (w 0x1aac082828113de 0x211c037816d1546 0x9a618386de8083 0x20c2141c3550871) (w 0x88c25e829b830a 0xabe00f87448553 0xeda15fc3a911f9 0x3b45a642c38252)) (q (w 0x13419b88f90d22 0x3b6191827d0386 0x70e01380250f0d 0x1112162c30306d9) (w 0x15ca164c4470792 0x1732060c0c11806 0x1f82167c5230e4e 0x277216bc1b10446)))))) (q (q (q (q (q (w 0x84404082db80e2 0x14065870485bb 0xba63ce8130800b 0xc3e13681ad0ab1) (w 0xc5610d812909bd 0xc7624287bb1471 0x1a2c1c3823f02bd 0x12e41b181c513da)) (q (w 0x175c29983148653 0xcde281858a865b 0x15542c987ed0475 0x1d4c56d87228683) (w 0x17bc1ec831c8687 0x121420f8459054a 0xd1e1e98432868b 0x5c009800d0075))) (q (q (w 0x62009c3ff001b 0x5e00a800b0022 0x27c200cc459095d 0x2a21a6c17f0a6a) (w 0x15e412680b10316 0x13621a7c54b0492 0x604158435582fe 0xdde3048bf486db)) (q (w 0xd8c23b8727120d 0xda61b489050fd2 0x9c40d780fd05a1 0xb46040803481fb) (w 0x13e24c8331009d 0xd8c482879d02a9 0x7bc094850a82ab 0x28b435b41e783ce)))) (q (q (q (w 0xe0647d837683df 0x14bc30e83c90ef5 0x152c2b988970762 0xc7c19083230be2) (w 0x1a321c1c45f08ea 0x19a0bbc1770c46 0x15f42f84067923e 0x12b42d181131686)) (q (w 0x86c24c8285062a 0x146436d861c8227 0x1b941138321092a 0x1a441838a5b03c6) (w 0xa34231802304fa 0xce42348b2e862b 0xe4433181c7067e 0x18ec39582248713))) (q (q (w 0x89c11882650c86 0xc1c52d87f103c6 0x12541cc811e8737 0x78c19c8321165e) (w 0x3721ccc463060e 0x231405880830122 0x5de0bb848e8123 0x17dc0fc84930019)) (q (w 0xe7e04a800c873b 0x70e0e187911195 0x1e21d0c14b0d75 0x45c44485830aca) (w 0x16e424c883511da 0x34e069810280f3 0x2b8a027c5fb009d 0xcfc396832104b6))))) (q (q (q (q (w 0xc9c5bc827d0672 0x18e406580d2822f 0x103c0db40d39362 0x5dc57743a3858a) (w 0x3344d185b50753 0x190c13283f50746 0xcfc19c8231044a 0x2f5a112c30703c6)) (q (w 0x147c4d143a38ada 0x11ea1d6c2c5053a 0x190413243b78592 0x9c5d487a484cb) (w 0x14744ad84b91256 0xf0e23788cc877f 0xd411583b50819 0x84401ac0810166))) (q (q (w 0x6c43b387968457 0x1514202800c876b 0x121450585a30682 0x29e21e2c6830bee) (w 0x2ca1ecc1c307ee 0x2060a580810422 0x2ce18785a31411 0x6cc03880f91611)) (q (w 0x152c2ab40f986ea 0xfb61f98727040e 0x1de2168c21105a1 0x8521f7c7a30c12) (w 0x2bf457782c50a3a 0x78c12986270c7e 0x856183833f0656 0xfce3168b530c05)))) (q (q (q (w 0x102e3728aaf1209 0xed613685550769 0xccc04982670495 0x28ba049c563035a) (w 0x305c19c43338772 0x14f4524440d867a 0x105e1458208881f 0x2ef2067c2ef019d)) (q (w 0x2174314857904e6 0x98613083fb00da 0xf9c1c383cb1461 0x187c4c7427380de) (w 0xbbe49e80af0202 0x3021e5c2ff0b6d 0x1dac0bc40c18aee 0x71c5808239046a))) (q (q (w 0xcac0ed83090c4e 0x5e612f833d067e 0x2eac2ea82bf0889 0x14942cb85b30eaa) (w 0x76e12f83090fe6 0x18e0318b011115 0x18c053825f11c9 0x18e074825f03b6)) (q (w 0x32053c30911d1 0x119c1ce41db88ce 0xafe19887228473 0x90655e80550481) (w 0xc0c49b43098e36 0xc8418382e6873b 0xcc411c42e78646 0xcdc00642398bee)))))))) (q (q (q (q (q (q (q (w 0xcde2aa85f70d06 0x40c18f80cb06ed 0x26a42a580df0be2 0x1c9c1d8835d0ae6) (w 0x107c1e8806500be 0x8643478b1086ef 0x24b402386770972 0x117c1bb890708e6)) (q (w 0xfdc3f4890508ea 0x171439087190e3a 0x96c05a42198b72 0x241c2398a3f0ce2) (w 0x117c3d183770702 0x16e42e28905094e 0x1afa05ac3f70386 0x40c51180c915ba))) (q (q (w 0x404414425b818a 0x194c1ae84d1172a 0x2bc22b86990c3e 0x2ec412d80df0c92) (w 0xc9c2f280dd0782 0x16e420f80b50ea2 0x19c08140af84fa 0x1d2a033c27d0d22)) (q (w 0x210c4d885d703aa 0x9f434880670196 0xc8417f833883ab 0x2d43a8832703aa) (w 0x107c0578393072e 0x152c00180d2815f 0xe0418f83210be2 0x9f434883270f46)))) (q (q (q (w 0x1f6c0a181a2816b 0x34e2dc841f1762 0x2bc3a180b50e7d 0x2be10c84990b72) (w 0x79c25b82a30b5d 0x160c17c838d125a 0x15cc126851b0762 0x117c1fb854b11e6)) (q (w 0x11c10382f8816b 0x160c38d851b0972 0x17c45a18317134a 0x11d41e88059016a) (w 0xfdc3f4890508be 0x10ec39087190e3a 0x2bc2dc80c5083e 0x1c9c27282e2816b))) (q (q (w 0x11c2b98907061a 0xbf412985830a36 0xe0c19c804b067a 0x171448284a708be) (w 0x175a0eac3f70b72 0x79e1bd85e501a6 0x18243168649005d 0x152c44b8b2f0c72)) (q (w 0xc7c19083230be2 0x94c22a863c805f 0xce419e804b0c12 0x17c032802f11f6) (w 0x107c1fb81d507a2 0x159406e41d58b72 0x7c42f285dd0772 0x3141bd80bb0632))))) (q (q (q (q (w 0x1ac35f82198b72 0x26a2151c41f07a2 0xb8e1ae837f0fea 0x17c4151821913f9) (w 0x9d2151c5b9063e 0x2ad41c2427580d6 0x115c1ae82750212 0x1f1401e80df01ca)) (q (w 0xa8c47d833d0096 0x2bc20f81d50ea2 0x17c201ec5fb016a 0xf2072c31f0432) (w 0x16e4072403d8932 0x175c1de40e58932 0x2ec2f2814b01a6 0xf4403586b706f6))) (q (q (w 0x12643a180c5083e 0x1dec0f3873c81a7 0x1adc072833d0ade 0x31406983fb05c6) (w 0x1cfc069c4990e86 0xf62fd80af007a 0xbe430c834906f5 0x79e372846d01cb)) (q (w 0x86603880730905 0xc7c0a5834f0bdd 0x1b9407283f714b6 0x10ec05a86b10e46) (w 0x1643f4845f007a 0x241423a83d100d6 0x182205ac3f7083e 0xc19a8b2f000a)))) (q (q (q (w 0xc7c2f7854b11e6 0x11d413e838116f2 0x12e43a74003920a 0xbe432b892d06c2) (w 0x15cc44b83b1165e 0x117c18f85ef0a96 0xe2c23942a388ea 0x19fc31c847d0602)) (q (w 0x12c09882530cea 0x117c47d8339067a 0x195c3a7430d920a 0xbe4597851d0792) (w 0x152c37287f30ae6 0x17b42f787530b62 0x754186831f0546 0x17c03280b50006))) (q (q (w 0x241422f847507a2 0x107c21d87e907ee 0xc543ac40b5807a 0x2d43908751015e) (w 0x129422f80e483ab 0x396372843b094e 0xcfc11380a30b9d 0x40c06482b305fa)) (q (w 0x13b43a582bb0252 0x169c2d8854b0ef6 0xc7c19085ed0bde 0x12c5ac80288147) (w 0xb8c0518173067a 0x1b9407283f907ca 0x12640ea89b30eb2 0xf405a87510e42)))))) (q (q (q (q (q (w 0x28e05d82b28053 0xc1c1cc81e30009 0x2bc1938b790e8a 0xa438c873f0e86) (w 0x2d60a5834e815f 0x28b435b83d100b2 0x2c2072c7430a96 0x324159814b115e)) (q (w 0x4a4083810300b2 0x1dec276873d0576 0x1adc07283e305c6 0x169c2a58249145a) (w 0x107c18f85ed0bde 0x1cfc3a18499018a 0xd430740e58e32 0xde40a581290432))) (q (q (w 0x93435b80df0e7a 0x2d6410782fd077e 0x39419c833d10b6 0xf405780d30e8a) (w 0x1c6424c873f0e86 0x45444040298052 0x3ec088835d112a 0x1d2a01ac41f0662)) (q (w 0x152c0a4877b00f2 0x20d45df835d112a 0x1d4419880fb0222 0x31420f85b9006a) (w 0x1264014804f0052 0x152c0a581ee806b 0xcc407d8835177e 0xa402785b90e86)))) (q (q (q (w 0xb6a014c499006a 0x224006803b0106 0x840028274806b 0x861f2861907a2) (w 0xc9c39682ff00cd 0x1f2c1068b2e807b 0x18245a78339067e 0x1a4401e80cb00cf)) (q (w 0x1c8c3d1827d064e 0x130c1cd403d8ea6 0x1b9457789310992 0x78c38e89a3044a) (w 0x1e63f88a5b0462 0x2cbc06587a30c11 0x78c03c828d064e 0xf62b4803d14b6))) (q (q (w 0x1e606580cd0731 0x1cfc38c8745051a 0xa400b8993007a 0xf63d58992802f) (w 0x1b04038814b0259 0xecc1ab84c30076 0x20e1bc837b0692 0x12e42a88469026d)) (q (w 0x764418874d014a 0x274125833f032a 0x2e415983e905fa 0xc842f889a70b4e) (w 0xf0405d831f0646 0x422044c1810326 0xcf44a287c504ea 0x6c04488fb0096))))) (q (q (q (q (w 0x212c0de81430076 0xde4041800d0ab6 0x1e8c2b4841f0bca 0x12e1ac81128037) (w 0xf43a9801b0e45 0xf61bc803a8037 0x6e01480170035 0x129c49f82e30405)) (q (w 0x1fe41c4846d12a6 0x20e37281750972 0xf444ab82e30d95 0x22620f81070212) (w 0xec02c82eb0d61 0xd5c0de80890986 0x7fc1a483b30776 0x12fc38d837b0516))) (q (q (w 0x1c7420f800d065a 0xfa04ec3790bca 0x1ac35880a58296 0x12c38d81ff0112) (w 0xde404e81430076 0xd204ec41f0e3a 0x1ae401ac26f0296 0x17941bc800d065a)) (q (w 0x12c05286b8815f 0x2bc0a183790076 0x1e8c044806b0106 0x12e04e8569083e) (w 0x130c02c83a50d75 0xd241d981bd0112 0x12fc1bd828b0f46 0x179420f800d065a)))) (q (q (q (w 0x1aec20183a48107 0x1e8c044805900d6 0x20c2ad884b037a 0xa400d809d0096) (w 0xd435b401b802e 0x17941bc808900d6 0x1ada01ac7190f46 0x22401d806b014a)) (q (w 0x1e8c20f814306f2 0x5c00d8719006a 0x4401d40178052 0x2fea005c0150016) (w 0x107c18e82a5079e 0xda008c02908b2 0x107c5614015830a 0x1ac43ed81a28037))) (q (q (w 0x2c2dc83fd1412 0x1e8c01783808053 0x138401481c307ee 0x120a01ac01b0b72) (w 0x43417d87d501b2 0x2d0c104897506ea 0x37c2a183b908ae 0x96c3ed87eb01ba)) (q (w 0x107c01a8a090bca 0xd600580110b72 0x1ddc390801b0051 0x159c22b831f01be) (w 0x107c01a856106de 0x3e40d1401b8022 0x1fac28d87d70d6e 0x6c3a18a090fb6))))))) (q (q (q (q (q (q (w 0x6e00580110b72 0x268c002887905e1 0x94c02f80650b62 0xcfc0f183d1071e) (w 0xfdc52d8307063e 0x4420f87210e46 0x1e8c00140058036 0x1341ec40038386)) (q (w 0xa014c8fb0fb2 0x8430e40038bf6 0x83411386e50642 0x118c52d83070462) (w 0x107c00187590132 0x12542d88878806b 0xd40024037871e 0xc7c01b40058036))) (q (q (w 0x63c45a820b14b6 0x118c183828d019a 0x143a187190e8a 0x2c00d85fb0022) (w 0xc7c0ca811c800b 0x115c06f8777105a 0x6e20f856106de 0x2c09585e501e1)) (q (w 0x4420f84590ede 0xa440564005800a 0x4d422b82d506ea 0xd5c12140358362) (w 0x2bea01bc0d912ea 0xdd43f580ad0a86 0xd422b832f0f5e 0x2c2dc841f026a)))) (q (q (q (w 0x13c0028011006e 0x98c2534035800a 0xd41b78110806f 0x1d7c0028011083e) (w 0xd5c06e4005800a 0xde42f2837b0572 0x14008841f1586 0x1f410880a8806b)) (q (w 0xf8415c841300e6 0x4bc09c8b4301e6 0xdbc22b85610286 0xd42b085670016) (w 0xa92008c011083e 0x107c22c87bb068e 0x1600280110016 0xf42008c00b002d))) (q (q (w 0x163c1f1840910d2 0x6c2f2800d0a76 0x15544c9841f0e46 0x26fc13240178016) (w 0x8c401082f90c6e 0x296c19f82270dca 0x15a420f843b060e 0x6f41368017000a)) (q (w 0x155442582090416 0x2c00880050166 0x6e324882c802f 0xc8c19081950c72) (w 0x5940118a5b03d2 0x1d1418384630e5a 0x82410580170e32 0x2cc42582d9037a))))) (q (q (q (q (w 0x264c008855504da 0x1fba00bc00b000a 0x15541c789a7061e 0x22c00640218016) (w 0x2e42d5838f0a8a 0x17941a8803b0566 0x2c20f8ac306f2 0x212c104817b0176)) (q (w 0x442aa826d0166 0x2c0028993002e 0x30c0d684168023 0x5e0058abd097a) (w 0x269c5fe829b0a59 0x8042ae81ab06e2 0xd6005821b1326 0x152c2f084b709cd))) (q (q (w 0x1fbc10485f1051e 0x107c37386e1006a 0x24c201ac00b000a 0xd52025c1f30cc2) (w 0x1d3410d80350a6a 0x1d4c52c84b70972 0xd7419880051326 0x2c20f80fb0222)) (q (w 0x296426183a0806b 0x8c0bb84c50992 0x2bbc16285b51262 0xce411881e31346) (w 0xcc415b8307067e 0x51c1ae80050ad2 0xcc420f8111112a 0xea2011c03501f6)))) (q (q (q (w 0x150452c89a30972 0xce41ee80cd03c6 0x8c39f830702e6 0x3ec088835d006a) (w 0x142b4841f0662 0xed421d8011056e 0x115a011c011000a 0x2c20f832507a6)) (q (w 0xec06b836c806b 0x9c407e803501ea 0x4600880230512 0xf12011c12f0689) (w 0x64011800b04da 0x1400885f7084e 0x46173823c800b 0x1a9c06482e312ed))) (q (q (w 0x16002841f11aa 0x6603782ad11a9 0x3843048b2f0819 0x64492865f04aa) (w 0x1c8c011c27d052a 0x1360f58410806b 0x294a002c4990009 0xb84109823511a2)) (q (w 0x2174486833d1602 0x13e46a825f11d2 0x2c203ec1b114c1 0x20e0a58a35073e) (w 0x28d404184030019 0x1362041c14b04de 0x125c41540898446 0x1004203800c8117)))))) (q (q (q (q (q (w 0x1c6038803a813b 0x53401985f703b5 0x2961338b5e8067 0x5ba054c30b01b5) (w 0xd4a056c36106ce 0x33414f4027804e 0x822013c353004e 0x2c1a840af8016)) (q (w 0x2ce00583648163 0xfa205cc00b0729 0x2c30240c58016 0x366005864c81a7) (w 0x2c7206dc00b174d 0x2c49040dd8016 0x3960058bda81c3 0x2d0a079c00b15b9))) (q (q (w 0x2c11d40f58016 0x23e005808e81f3 0x7c202bc00b00ad 0x2c1a040fb8016) (w 0x3f61f287928017 0x1374110802d0849 0x31c241822906b2 0x4364698aae805b)) (q (w 0x2902089c2e9070d 0x12f404441158622 0x47610e883c8113 0x12f40d8822309f5) (w 0x14c2d1844a8257 0x2984096c4fb0ece 0xc6a097c1b10662 0x1794019413586b2)))) (q (q (q (w 0x4de24682388067 0x294048818b0495 0x3d42bf80af04ce 0x52c16e808d0296) (w 0x24607b803a811b 0x1c2052c0810335 0x8dc275407380e6 0x156c3f686e681ef)) (q (w 0x1d2400d413983f2 0xe1a00dc7a30c72 0x51e1b3814380be 0x24143f481d71131) (w 0xba0a4c80900de 0xfdc48287a308ea 0x62401481c30b72 0x1140a1402f800a))) (q (q (w 0x32c16082f307b2 0x9f4014876901d2 0x1401787230e76 0x31c079402987ee) (w 0x8642f28093011a 0x241435a8475144e 0x7c3e181b107fa 0xbe01480050b72)) (q (w 0xfb41ae82d70e99 0x1fa40b180370e4e 0x1d4c39d81b107ee 0x1422d8029005e) (w 0x1400187168053 0x110461740038b8a 0x854001402f9446 0x1d408a40038052))))) (q (q (q (q (w 0xf0438f80f10692 0x1cd417c81b10bca 0x1422d8215000a 0x11b448286e50006) (w 0x2a2a001c0290fd2 0x33406582350852 0x1da40748ab70582 0x2704092402984fa)) (q (w 0x1ce404c81e3044a 0x4f40148759000a 0xe00280030e72 0x235201bc7c30ea5) (w 0xb2c162408d8596 0x232c1a4808c8133 0x1bc002845b011b 0x32c5d240f18006))) (q (q (w 0x2354372805d03a6 0x4f43ac80f3949e 0x1400180f10e72 0xbf419a88e08007) (w 0x70c2dc81170702 0x51c00287170e76 0x2d441a40f187ee 0x1ad4513821909c2)) (q (w 0x1cec07885b907fa 0x116c482847506d2 0x2d600183f7000a 0x1405a81230e71) (w 0x16742e5817c816b 0x24b402388970ef6 0x11b417c83610a9a 0x51c37289050fd2)))) (q (q (q (w 0x20a2023c73907ee 0x19ac32a82e9106e 0x1b940b189fb0cce 0x2d4023815506c6) (w 0x1ce2023c003000a 0x1d6205ac0050292 0x2d400f83631012 0x1bc0468738816b)) (q (w 0xc02380b501e6 0x12a2001c00508b6 0x264057808105a2 0x17fc0a5821905be) (w 0x8c435b89a30126 0x1fc40f187bf0672 0x1cc40148719060e 0x1d0c002813b0e8a))) (q (q (w 0xc002845b0e7e 0x32c074804e808f 0x1cc446a805d020e 0x18a2046c00500de) (w 0x2e2204cc35f07ce 0xc7c0ca82d3096a 0xcec0e0871910ba 0x46439e801104be)) (q (w 0x4ec3a2845b008e 0x11e0018743000a 0x24b420c82cf0721 0x8144ff89410db2) (w 0xd8c3d180e90ed2 0x2bf41d1854e816b 0x5cc19c89a304fe 0x2d418387f103c6))))))))) (q (q (q (q (q (q (q (q (w 0xd8c3ce813b0e8a 0x11c3a180050e62 0xc3a1808d0006 0x6612f80188007) (w 0x26273800909d1 0x13b2023c8df020d 0x282046c367033e 0x1cea050c0a9060e)) (q (w 0x1d205ac00501ba 0x9ec3998a410552 0xc1c0db829d0a3a 0x1414687170362) (w 0x7041838b6a81bb 0x41406f80110e2e 0x2d400280dd00de 0x3341f740dd8006))) (q (q (w 0x1d2078c3070196 0x20406c842500f6 0x3c438b85ff0432 0x1401586b5013a) (w 0x32424685c500eb 0x175a078c5e5029a 0x59426e802d05ea 0x97c399890d097a)) (q (w 0x1c5c2ff81e10452 0x5342f280f10022 0x171400280dd0192 0x1439a8003016a) (w 0x1cb45218716805b 0x1439d878f05fa 0x94c2b68008816b 0x14942ce83ad0d4a)))) (q (q (q (w 0xc1c14681b7053a 0x2d405080b5058a 0x12c2004c02d0006 0x17d42468b9b013a) (w 0x146c3eb86b502a2 0x286002873b1492 0x2842e280c900e9 0x1d60a685e5091a)) (q (w 0x5940ca8b8509b1 0x70412f890d10ba 0x1ccc38b83310452 0x1d413c86170022) (w 0x171406484e1029a 0xb400480050142 0x2b2c30140098006 0x8d4352402d8c5a))) (q (q (w 0xb431c8b0f10ba 0x2b044b8810501c6 0x23f43ad40758152 0x1bf42ce859f125a) (w 0x6dc3fe829d0a46 0xe12050c363060e 0x2a616686671296 0xf9c1c340498092)) (q (w 0x2d620a8aa706be 0x16d41f885230181 0x26403780490152 0x2d409886748093) (w 0xd2c5a385b308e2 0xc1c450851d10f2 0x2a62ef88288133 0x20406c88591789))))) (q (q (q (q (w 0x12342ff809d0432 0x2f94360814d0bca 0x7c00187690e46 0xf2a05ac8d50012) (w 0x1efc516885b060a 0x109403d8bc48183 0x27410c808101b2 0x54424685e50bfe)) (q (w 0x1c8c06086c101bb 0x3c6064801f0052 0xc7c3918bc50525 0x1e2c12b83590bae) (w 0xa640b385e509ba 0x8a412f890d02ca 0x334064874d097a 0x98436081510196))) (q (q (w 0x2d400f803701e2 0x45600180090876 0x1bc08a825f157d 0x2405a800301e2) (w 0x77406e872281e3 0x1b0400c801f093a 0x324078836310c6 0x2400f8003016a)) (q (w 0x1c74044871a8033 0x3765f286ba816b 0x146c35c81650111 0xc1c0db8be50542) (w 0x3c428e81b681e3 0x24406c40dd81ba 0x27410c8081002a 0x1d1c24685e50bfe)))) (q (q (q (w 0x1c740db851d002b 0x59405a40d98ed2 0x6dc150851b0a3a 0x84407f40f1860e) (w 0x3c1638421011e 0x55c5fb85611576 0xaa4111812b05ae 0x66a007c1b1097a)) (q (w 0x2741b58081018e 0x179419880510432 0xc1c14e809704f6 0x68a047c09f003e) (w 0x54424683310fa2 0x23c28e819905fa 0x37406c80f1001e 0x2421d80030ed2))) (q (q (w 0x304358408f8032 0x36606086ba818f 0x88c01d82f5034d 0x17942ff84bd0552) (w 0x2640a686b90452 0x7c06380d90182 0x2ba060c49d0052 0x10ac04a805705ee)) (q (w 0x135c0d3817f140e 0x12f411180b5013a 0x8a424680930bca 0x1c7404c81510e36) (w 0x15e24e8029003e 0x5624e80990029 0x14410c809d0149 0x3c04c80970bca)))))) (q (q (q (q (q (w 0x30404f8057002a 0x127404780c90196 0x2400f843b0006 0xb1403a40158032) (w 0x23d4332405180de 0x10643cf84450b42 0xa6414b80490b66 0x334037890d157e)) (q (w 0x54028825f0196 0x2a9a00ac0190012 0x1e7c40b854d059e 0x1d9444888610db2) (w 0x404054404986c6 0x284066804900a3 0xd8c3ce83070132 0x640048003093a))) (q (q (w 0x1e7c3b84009802a 0x290433b80df08e2 0x1aac2648b8d000e 0x5940d880890e96) (w 0xec413d859f0502 0xa7415087210a36 0x1d443b487fd036e 0x1e00f8759060e)) (q (w 0x16143a584c90709 0x8a436c805f0112 0x5940a680451516 0x3a4231882d01da) (w 0x7c3ac83070ea2 0x1c06580cd0192 0x127400480050e72 0xbc402d40158006)))) (q (q (q (w 0x55c35f803904b2 0x1d2c25e8223001e 0x1ce400f8759060e 0x1064238400f8362) (w 0x24c41ce867b0b8e 0x105447a827f15de 0xc1c0358a2300b6 0x34c03d80908033)) (q (w 0x86404e8081084a 0xe6246814d0126 0xe435f82590031 0x1c8400785ff0bca) (w 0x32406680cb002a 0x1d643a8849d000e 0x1439c8003003e 0x1a4c24040078012))) (q (q (w 0x35415e8941073a 0xb4346400f9582 0x1041d8852b01c6 0x1ff458381b7020a) (w 0x56007806f12e2 0x47200cc1b91655 0x1ec006819b012a 0x6401d807f1836)) (q (w 0x8a42f28331013a 0x17fc35f80150192 0x7041838853029a 0x1d64003800f0e42) (w 0x1d440028739003e 0x1ce2003c0090006 0xe6004802d800a 0x2a9c33a823f0225))))) (q (q (q (q (w 0x17441d886fd08e2 0xcc424685410b0a 0x1d640ee83070e42 0x127401c801f06c6) (w 0xe00380090006 0x392003c0050e69 0x262f985b9142a 0x1c5a01cc0050e76)) (q (w 0xe40014041800a 0x41c02183848073 0x116002873a8087 0x168c15f80530895) (w 0x6c403e84fb0ece 0x9b42aa80290e46 0xe409e843b006e 0x293c0f240298006))) (q (q (w 0x5b4328884700de 0x8c07087168073 0xa400180050be6 0x572011c045000e) (w 0x19f43a640498b3e 0x293c492803900a2 0xc01a82b711aa 0x4f421d80370052)) (q (w 0xc9c00d40238046 0xa615385c68037 0x296c19083230035 0xc1c231833f041a) (w 0x1f4198812c8037 0x1040d880050aaa 0xd6003826d0036 0xc4a01cc0050e61)))) (q (q (q (w 0x24941be814b01be 0xcc422d86df0e66 0x1c00286b5154a 0x44020830710a6) (w 0x460118003006a 0x56406485a90865 0xd62aa826d0ed2 0x32c47a810d0fc5)) (q (w 0x9ac1c88667019a 0x1cfc4fd81630dca 0x10f41c24057860e 0x21542e389f504ea) (w 0xe7413b80c90196 0x9fc1628aef1262 0x1b9411282311346 0xcfc4fd816303c6))) (q (q (w 0x6e183801b14b6 0x6c01a812f0e31 0x116c02b826d0aaa 0x10ec01180030ad2) (w 0x1234019401b8022 0x6e001801b0067 0xea01ac03300ad 0x9a400c873d1082)) (q (w 0x116c38c83310bfe 0x12446140198382 0xc24508404982da 0x1242fb8555154a) (w 0x32c01a80f30032 0x3c00a80c9019a 0x10ec00d806f060e 0xc2b480230022))))))) (q (q (q (q (q (q (w 0x11b4014804a801f 0x9fc5778931073a 0x4e20280128023 0x2b4295846d0b99) (w 0x13b443786e50d1a 0x68424f86490a2e 0x32c06689b1023e 0x51c5a5401584fa)) (q (w 0xec400883e501fa 0xc0c5778931073a 0x4613e80cb002a 0x19641c883c70e9d) (w 0x2034056894109ce 0x16542d9846f02e2 0xc2c17283df0f96 0x20a2008c27d0022))) (q (q (w 0x5632b860906ce 0xf7200cc62d14c5 0x6e001804503da 0x14011c1370e61) (w 0x1041d8839b0053 0xc1c14681b7101e 0x2f9400185690036 0x1e8c033401b801e)) (q (w 0x3aa01ac27d0d22 0x236c19880db0bb6 0xd402080050b72 0x12602280cd0196) (w 0x5d40ff8275008d 0x44112833f03c6 0x4618380cb019a 0x4403c80290081)))) (q (q (q (w 0xc2b4801b0092 0x6243914011801e 0x12e43128b948037 0x1940e286090b3a) (w 0x1da4081810901ce 0x25741d740478f3a 0x1d94430884d0832 0x3a455b820513fe)) (q (w 0xeba024c79d06c6 0x166c20c83cd01ee 0xd8c3b2889110c2 0x7445b8404b8f3a) (w 0x12402580e700a2 0xd8c2b48047019a 0x4600780030022 0x211c00a404791aa))) (q (q (w 0x33403788d10c7a 0x59c41340158196 0x234412781cc8093 0x32c066806f002a) (w 0x194c1f28668802b 0x237c0138147011a 0x1bc49281d70086 0xbfc13f88c30052)) (q (w 0xd4020801503ea 0x12406580cd0ad2 0x440078003008e 0x3340af8050802b) (w 0x8fc1d3804b11aa 0x541b188770c52 0xc2b4800f0022 0x8cc09c82408007))))) (q (q (q (q (w 0x17dc1be850307fe 0x460028732801f 0x1ce200ac26710c9 0x11bc2f140278236) (w 0x12240058a0a8053 0x2e2fb833707fe 0xd341eb80f50041 0x32010cb0b06fa)) (q (w 0x175a01ac84f13a6 0xc642ee4043848e 0x85c1d740478006 0x240419181f70f3a) (w 0x12607483d506c6 0xaa400b84230241 0xc02a8b0b0436 0xf5c2818182802f))) (q (q (w 0x12401b837d1616 0x12e2b480450876 0xa243c183ab1789 0x42c3fd40578006) (w 0xdc1b1805704e2 0x10ec025801b017e 0x2362025c003008a 0x11424e804b0bf6)) (q (w 0x40c0a2882e80b7 0xa141dc845b145e 0xdc25e82230112 0x10ec24e812900b6) (w 0xc02280e90096 0xf6a02dc0451046 0x6340e48bc5032a 0xbf4051800302ca)))) (q (q (q (w 0x15c13888e904be 0x1d6402d801b0512 0xc022843b0096 0x1d14055873a8097) (w 0xda02bc0030096 0x86c2fb800b11b2 0x15c21d804b0e8a 0x6cc44980008017)) (q (w 0x28bc10f81fb02c2 0x22414283b90a8e 0x77401b84bd0446 0x10ec02581290016) (w 0xd0a000c00300ae 0x10ec0258745001e 0x2e00082b700ae 0x113c15a8a090161))) (q (q (w 0x243456081650192 0x97c0ee848d006e 0x40f5800b0eb2 0x10ec0258745056e) (w 0x7f2000c00300ae 0x18419c8103035e 0x26c16182fd0192 0x10ec000801b04e2)) (q (w 0x142005c00300ae 0x23541b18107004a 0x2c007c06f10ee 0x400d80bf006e) (w 0xc26080570876 0x116c2d483728003 0x4a4087821b1442 0xadc000801f000a)))))) (q (q (q (q (q (w 0x16b4159400b8006 0xc05d831906e6 0x1ad2012c49d08b6 0x1d843df800d00ee) (w 0x1e3c2fa840f05fa 0x1ce409480250e62 0x40058003003e 0x7f4081400b800a)) (q (w 0x2cc06481ab0672 0x9c404d82c305fa 0x4002800b0036 0xadc026400b8006) (w 0xf2025c003004b 0xd64045811100a6 0xc14486e7083e 0xf614482ab06f6))) (q (q (w 0x32401e80030099 0xc000800b11aa 0x3243b98046807b 0x4298800b11aa) (w 0x11e24e803d08b6 0x232c1a480bb0871 0x1ce424e845b00de 0x7c01e800b008e)) (q (w 0x2023c0030002 0x96001800b004a 0x2ec18c890f0565 0x9400d82890006) (w 0x11c398802704be 0x400f800b007a 0xccc26d40018006 0x42e282230112)))) (q (q (q (w 0xa2005c0030252 0x146c2e785cd038e 0x16c407c822d0b1e 0xf041e7844b0376) (w 0x2af402a82410aaa 0x140c061837d1616 0x86400a40258006 0x123405d80d101f6)) (q (w 0x2f9200ac003029e 0xc2618a2315e6 0xfc0688070804f 0x9c35a814b0106) (w 0x1e8c2f289990936 0x86c0df8039000a 0xa60018129005a 0xc3f481e71209))) (q (q (w 0xbe41e08042807b 0x1b94236845b0872 0x2ec3f4803d120a 0xc00080290072) (w 0x17c1f986668053 0x1b940b18107003a 0xf607482170092 0x1cfa01fc0290002)) (q (w 0xfc3a1801703ba 0x71c3bc40178052 0x106c164832b0cc6 0x41c00e8a51128a) (w 0x85c0818b790786 0xfaa01fc00301d2 0x10e25e82230ac2 0x5c014803f0001))))) (q (q (q (q (w 0x1624021873e808f 0x91c141800d03ba 0x17ec00180e90176 0x10ec22d85690b8a) (w 0x5c02380010052 0xa616d803a802f 0xc01980ab0e71 0xa2023c0170087)) (q (w 0x54c2a381fb043e 0xaa400582850772 0x1d4425e82230112 0x288c35f81dd029e) (w 0x3a424e81290b8a 0x11c00180330002 0x27400a4029802e 0xac2f286b5008f))) (q (q (w 0xc2b480ab029a 0x2240058bc68057 0x4a400085c5097a 0x11a005c0030176) (w 0x2c35d804d8bca 0x7740748a23029a 0xa424e802b0ad2 0x6740034017802e)) (q (w 0x1bc46a810705de 0x65455e40298006 0x1bc46a810705de 0xb400184c10052) (w 0x2ec48782b48053 0xa412f833f05fa 0x5c15b81eb0006 0x21200bc0171046)))) (q (q (q (w 0x5c02040298006 0x13b45eb81a480a3 0x27ec33183af0c62 0x1c741b1879d02e6) (w 0x10ec2e287210042 0x8600087190dca 0x1dcc3588bb101f5 0xf040108905005e)) (q (w 0x2ec1418247001a 0x10ec22d80030e32 0x1c72006c01700a2 0x10ec2608025001e) (w 0x5e439040218002 0x144000800d0042 0x3600180170e32 0x1ac2010c0330e41))) (q (q (w 0x15a41b18863009a 0x5443eb86b0804b 0x1c7405a800b0a36 0x13040108569004a) (w 0x5c02880030252 0x2ec42eb400b801a 0x3ec0b2844f03be 0x97c0f5890d0bca)) (q (w 0x1ac400180bb0016 0x5c019872100da 0xb0a005c00b001a 0x3600182710176) (w 0x91401d813501d5 0x3145208283036a 0x17fc373800508b6 0x37c05d8289019e)))))))) (q (q (q (q (q (w 0x2c006806f020e 0x65401440218006 0x127405580228077 0x86001800b0042) (w 0x2c0418080b711a1 0x2354474810710ba 0x1c016825f014e 0x2fc000806f0042)) (q (w 0x86001800b001a 0x8bc22082ed0351 0x251401487fb1602 0x17446a86e50216) (w 0xc037810701c6 0x8c09b873e8047 0x3c071804f0ea2 0x2fc037805d020e))) (q (q (w 0x5c00680210982 0x600180010016 0xac2005c2590c39 0xc159400d8006) (w 0x5e00180ba801f 0xa22010c00301ad 0xc05840238006 0x13e001835a809b)) (q (w 0x2512028c003050d 0xc07740538006 0x15e00180b880ab 0x113a02dc0030189) (w 0xc018405f8006 0x18600180fa8063 0x602032c0030281 0xc13840678006)))) (q (q (q (w 0x1b6001817a80d7 0x3a001c00302f1 0x19c006407182ca 0x1cc04140218042) (w 0x1ac0d58a7a80cf 0x13e027819080eb 0x1d3203bc5ad0865 0x1d203cc001027e)) (q (w 0x8402b85ff0122 0x32010c06b0046 0x21a006c001009e 0xfd4005404f8002) (w 0x20c20d86b90592 0x16452880530bca 0x16040838127003a 0x4407489fb0206))) (q (q (w 0x400881dd0002 0x1d2c01f81dc8017 0x4400280790016 0x1fa2005c0010e36) (w 0x1fe4103890512de 0x2401684b90276 0x104002804f000a 0x14c081404f808a)) (q (w 0x3a41b1879d0d16 0x13c21d801b0f52 0x4cc3f4404f8016 0x289c0398083005a) (w 0x1422d86b50bca 0x7fc3fc89ed004e 0x2c02784b9093a 0xae015804280af))))) (q (q (q (q (w 0x122021c0570072 0x102a024c1dd007e 0x7fc19483630032 0x9419440198092) (w 0x13c02480190e32 0x11a005c0430016 0x8400540198066 0x9601f803c8017)) (q (w 0x8aa01ec09300c1 0x20c02d804d00da 0x1ad40a580730126 0x116c51387a3004e) (w 0x1c01585e50e62 0x1438b80050016 0x1cfc00c86ba800f 0xdc2f280251446))) (q (q (w 0x112200cc0e9000a 0x60c23a89cb02d6 0x225a013c0e904da 0x1a6431c83f70aa6) (w 0x9419083f30eb2 0x58c27b8581003a 0x16a012c0e90f46 0x1cc049803505a2)) (q (w 0x94435b82fd0296 0x1d0c5118a27002e 0x1422d82af0e7a 0x52015c001000e) (w 0x179451186c1166a 0x19fc40283b6802b 0x14c1f98c290836 0x3a43d18769003a)))) (q (q (q (w 0xf435f86b90a3a 0x3a400b80151446 0x7c00c8027004a 0x9c012802b0002) (w 0x3a400f800b0032 0xbc4df4015800e 0x289c12380670d62 0x6600b849d08b6)) (q (w 0x4c0ad85490179 0x6438c85f70d06 0x7c002826d0aaa 0x1ac2009c001002e) (w 0x4c390872f007a 0x1c7438d8007002e 0x54002801b0016 0x152003c0210002))) (q (q (w 0x1dc006400b9046 0x7ac00b8031000e 0x36003800508b6 0x2dc02a805d0051) (w 0x1c46a806f020e 0x10fc2e340138002 0x215457e89530ff6 0x4c39e80390e8a)) (q (w 0xbf419c89a300a2 0x9541278165001e 0x29040ca885d0396 0x41c06f80b70012) (w 0x1422d88d50192 0x3401182b700de 0x4c001000e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,229),(1,563012082338553897),(2,215),(3,40),(4,1974496),(5,125350835576873),(8,15301640278),(9,794662),(11,149),(13,117659959001142),(17,1499315),(22,16107044950),(25,1974497),(26,927844888069963921),(28,15033172054),(29,752123679168675846),(32,12214517814),(34,16912449622),(37,16978993193),(42,125350835830825),(46,5838807047),(47,138001058660500),(48,11678154897),(49,4612194977967677825065),(50,138001327259796),(52,47832447131665),(56,103366039601189),(60,14362312804),(67,1139536065151549495),(83,68727060406313),(157,139103255052384),(195,309519165702275243554281717801),(245,12416630825),(302,508962289739964424),(313,7583948841),(343,123153624596567),(919,68727060865041),(949,563012083211083817),(1130,335892),(1140,7583793193),(1291,140754267267262),(1312,100617260679318),(1406,8389492795),(1483,100617260679191),(1484,5838921736),(1489,137454927200431),(1537,4095636594410358423596)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2739389 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (w 0x1c004800b0e85 0x6545cb400b8002 0x1c840118013020e 0x243a1800b00de) (w 0xb2004c033000e 0x1c390806f1732 0x37c01d8a408017 0x424083805d016e)) (q (w 0xb4005802300de 0x285a004c0070012 0x3240a5803500ca 0x17ec17e831f0d82) (w 0xcf407480690206 0x1540258003067e 0x40f5825f0ad2 0x18c157400b800e))) (q (q (w 0x2e003800b0072 0x1c6400d80030081 0x2e00380050016 0x1c00080550071) (w 0x29c0c3873c801b 0xcf417082b70006 0x1c00688e904be 0x400840038002)) (q (w 0x1bc12e8008801f 0x4ec3a24011800e 0x3421d80790022 0x34001800a801b) (w 0x21c02240038012 0x1600080050036 0x1421d8b990035 0x1daa002c00700de)))) (q (q (q (w 0x65c57e82731806 0x73c0e68169033a 0x1474037825f0082 0x2e002800f000e) (w 0x1ac402f8ba300c1 0x1cbc00b848d0a96 0x594031871b0ed6 0x1bc24e825f039e)) (q (w 0x140058001000e 0x1c001800903d6 0x32417e80708003 0x1bc46a833f039e) (w 0x1c011825f000e 0x90002 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h12 h14 h15 h16 h28 h32 h33 h36 h44 h52 h53 h58 h59 h60 h64 h76 h78 h79 h96 h100 h106 h110 h122 h123 h127 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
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
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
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
  have u124 := (R u60 Z3052 60)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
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
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2739389 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1066 85),Z2046,Z3319⟩,⟨(R u78 Z287 78),(R u57 Z1245 57),(R u127 Z2411 127),Z3754⟩,⟨(R u12 Z567 12),(R u32 Z1504 32),(R Z2646 u123 123),Z4032⟩,⟨Z923,(R u36 Z1831 36),Z2890,Z923⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1107 85),(R u121 (R u106 Z2096 106) 121),Z3489⟩,⟨Z372,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3854⟩,⟨(R u78 Z718 78),(R u32 Z1554 32),Z2766,Z4061⟩,⟨Z954,(R u101 Z1898 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z954⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1166 85),Z2188,Z3545⟩,⟨(R u65 Z437 65),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2541,Z3916⟩,⟨(R u79 Z772 79),(R u101 (R u65 Z1692 65) 101),Z2798,Z4136⟩,⟨Z989,Z1958,(R u127 (R u121 Z3144 121) 127),Z989⟩⟩,⟨⟨(R u36 Z151 36),Z1201,(R u37 Z2287 37),Z3649⟩,⟨(R u12 Z515 12),(R u21 Z1449 21),Z2594,Z4004⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1771 36),(R u127 Z2849 127),(R u85 (R u65 Z873 65) 85)⟩,⟨Z1030,Z2009,(R u127 Z3239 127),Z1030⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 (R Z1075 u69 69) 85),Z2053,Z3325⟩,⟨(R u78 Z291 78),(R u121 Z1265 121),(R u127 Z2416 127),Z3774⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),(R u32 Z1515 32),Z2686,Z4041⟩,⟨Z927,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2904,Z927⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1112 85),(R u121 Z2109 121),Z3498⟩,⟨Z400,Z1322,Z2468,Z3898⟩,⟨(R (R u78 Z723 78) u110 110),(R u127 Z1592 127),Z2771,Z4088⟩,⟨Z962,(R u37 Z1907 37),(R u121 Z2942 121),Z962⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1171 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3598⟩,⟨Z459,Z1379,Z2560,Z3984⟩,⟨(R u79 Z776 79),Z1712,Z2804,Z4143⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1969 37),Z3167,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u12 Z158 12),Z1215,(R u101 Z2322 101),Z3666⟩,⟨(R u12 Z522 12),(R u21 Z1458 21),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4010⟩,⟨Z896,Z1782,Z2859,Z896⟩,⟨Z1037,(R u36 Z2018 36),(R u127 (R Z3258 u123 123) 127),Z1037⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1080 21),(R Z2060 u100 100),Z3412⟩,⟨Z333,(R u121 Z1277 121),(R u79 Z2421 79),Z3816⟩,⟨(R u78 Z651 78),Z1533,(R (R Z2699 u100 100) u124 124),Z4046⟩,⟨Z932,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2909,Z932⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1131 21),(R (R (R u106 Z2164 106) u110 110) u122 122),Z3505⟩,⟨Z404,(R Z1338 u122 122),(R Z2485 u110 110),Z3902⟩,⟨(R u79 Z760 79),(R u127 (R u79 Z1598 79) 127),Z2790,Z4124⟩,⟨Z971,(R u37 Z1913 37),Z3105,Z971⟩⟩,⟨⟨(R u65 Z128 65),Z1189,(R Z2217 u123 123),Z3613⟩,⟨(R u78 Z491 78),(R Z1391 u123 123),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3992⟩,⟨(R u78 Z818 78),Z1731,(R (R Z2830 u53 53) u63 63),Z4150⟩,⟨Z1019,(R u101 Z1986 101),(R (R (R Z3181 u58 58) u64 64) u190 190),Z1019⟩⟩,⟨⟨Z173,Z1224,(R (R Z2351 u14 14) u42 42),Z3742⟩,⟨(R u79 Z550 79),(R u85 Z1481 85),Z2627,Z4018⟩,⟨Z901,Z1809,Z2875,Z901⟩,⟨Z1041,(R u36 Z2023 36),(R u127 (R Z3263 u123 123) 127),Z1041⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1085 21),(R u57 Z2076 57),Z3422⟩,⟨(R u79 Z343 79),Z1305,(R u127 (R u79 Z2427 79) 127),Z3821⟩,⟨(R u78 Z702 78),(R u78 Z1545 78),(R u101 (R u85 Z2746 85) 101),Z4056⟩,⟨Z943,(R u101 Z1892 101),(R u57 Z2925 57),Z943⟩⟩,⟨⟨Z88,(R u21 Z1144 21),(R (R (R u106 Z2169 106) u110 110) u122 122),Z3521⟩,⟨(R u1 Z414 1),Z1355,(R u57 Z2490 57),Z3910⟩,⟨(R u79 Z767 79),(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),Z2794,Z4129⟩,⟨Z982,(R u101 Z1937 101),(R u127 (R u121 Z3132 121) 127),Z982⟩⟩,⟨⟨Z141,(R u32 Z1196 32),(R u106 Z2250 106),Z3641⟩,⟨(R u106 (R u78 Z503 78) 106),(R (R (R Z1443 u76 76) u96 96) u124 124),(R Z2589 u122 122),Z4000⟩,⟨(R u21 (R u1 Z847 1) 21),(R u106 Z1758 106),Z2839,Z4163⟩,⟨Z1024,(R u101 Z1996 101),(R Z3206 u122 122),Z1024⟩⟩,⟨⟨Z247,(R Z1232 u96 96),Z2387,Z3747⟩,⟨(R u79 Z556 79),(R u85 Z1493 85),(R Z2641 u123 123),Z4026⟩,⟨Z908,(R Z1814 u100 100),(R (R (R Z2884 u52 52) u64 64) u184 184),Z908⟩,⟨(R u85 Z1060 85),(R u36 Z2029 36),Z3304,(R u85 Z1060 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1068 85),Z2047,Z3321⟩,⟨(R u78 Z288 78),(R u57 Z1248 57),Z2413,Z3756⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),Z1507,Z2674,Z4034⟩,⟨Z924,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2894,Z924⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1108 85),(R u121 (R u106 Z2100 106) 121),Z3491⟩,⟨(R (R Z379 u16 16) u136 136),Z1315,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3866⟩,⟨(R (R u78 Z719 78) u110 110),(R u32 Z1558 32),Z2767,Z4063⟩,⟨Z956,(R u101 (R Z1904 u69 69) 101),(R u121 Z2939 121),Z956⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1167 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3546⟩,⟨(R u65 Z440 65),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2547,Z3981⟩,⟨(R u79 Z773 79),(R u101 (R u65 Z1698 65) 101),Z2799,Z4137⟩,⟨Z990,(R u37 Z1959 37),(R u121 Z3150 121),Z990⟩⟩,⟨⟨(R u12 Z155 12),(R u32 Z1202 32),(R u37 Z2290 37),Z3661⟩,⟨(R u12 Z516 12),(R u21 Z1452 21),Z2610,Z4006⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1773 36),(R u127 Z2850 127),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1033,Z2011,(R u127 Z3245 127),Z1033⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1076,Z2057,Z3326⟩,⟨(R u78 Z293 78),(R u121 Z1268 121),(R u79 Z2417 79),Z3810⟩,⟨(R u79 (R u78 Z645 78) 79),Z1518,(R (R Z2694 u100 100) u124 124),Z4042⟩,⟨Z928,(R u37 Z1873 37),Z2906,Z928⟩⟩,⟨⟨(R u65 Z65 65),Z1128,(R u106 Z2145 106),Z3500⟩,⟨Z401,Z1325,(R Z2482 u110 110),Z3899⟩,⟨(R u79 Z753 79),(R u127 (R u79 Z1595 79) 127),(R Z2776 u53 53),Z4090⟩,⟨Z967,(R u37 Z1908 37),(R u121 Z2943 121),Z967⟩⟩,⟨⟨(R u65 Z118 65),Z1180,Z2201,Z3608⟩,⟨(R u12 Z462 12),Z1384,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3985⟩,⟨(R u79 (R u78 Z805 78) 79),(R u36 Z1724 36),Z2806,Z4144⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1970 37),Z3178,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1218,(R Z2325 u110 110),Z3668⟩,⟨Z528,(R u21 Z1462 21),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4013⟩,⟨Z897,Z1785,Z2862,Z897⟩,⟨Z1038,Z2019,(R u127 (R Z3259 u123 123) 127),Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1081 21),(R Z2062 u100 100),Z3415⟩,⟨(R u79 Z334 79),(R u121 Z1280 121),(R u127 (R u79 Z2424 79) 127),Z3817⟩,⟨(R u79 Z656 79),(R u78 Z1536 78),(R u101 (R u85 Z2736 85) 101),Z4048⟩,⟨Z934,(R u101 Z1889 101),Z2910,Z934⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1133 21),(R (R (R u106 Z2166 106) u110 110) u122 122),Z3506⟩,⟨Z405,(R Z1339 u122 122),Z2486,Z3905⟩,⟨(R u79 Z761 79),(R u127 (R u79 Z1599 79) 127),Z2791,Z4125⟩,⟨Z972,(R u101 Z1932 101),(R u57 Z3111 57),Z972⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1191 32),(R Z2219 u123 123),Z3632⟩,⟨(R u106 (R u78 Z492 78) 106),(R Z1392 u123 123),Z2579,Z3997⟩,⟨Z830,(R (R Z1737 u33 33) u42 42),(R (R Z2832 u53 53) u63 63),Z4152⟩,⟨Z1020,(R u101 Z1987 101),(R (R Z3183 u58 58) u190 190),Z1020⟩⟩,⟨⟨Z179,Z1227,(R (R Z2354 u14 14) u42 42),Z3743⟩,⟨(R u79 Z551 79),(R u85 Z1482 85),Z2630,Z4021⟩,⟨Z903,Z1810,(R (R (R Z2880 u52 52) u64 64) u184 184),Z903⟩,⟨(R u21 Z1046 21),Z2025,(R u127 Z3292 127),(R u21 Z1046 21)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1103 85),(R u57 Z2080 57),Z3427⟩,⟨(R u79 Z344 79),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u127 (R u79 Z2428 79) 127),Z3823⟩,⟨(R u78 Z703 78),(R u78 Z1546 78),Z2753,Z4057⟩,⟨Z944,(R u101 Z1894 101),(R u57 Z2926 57),Z944⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1156 85),Z2170,Z3522⟩,⟨(R u1 Z420 1),Z1358,(R (R Z2511 u33 33) u53 53),Z3911⟩,⟨(R u79 Z768 79),(R (R (R u32 (R Z1630 u16 16) 32) u64 64) u160 160),Z2795,Z4131⟩,⟨Z983,(R u101 Z1938 101),(R u121 Z3137 121),Z983⟩⟩,⟨⟨(R u12 Z146 12),(R u32 Z1197 32),(R (R (R Z2274 u76 76) u100 100) u124 124),Z3642⟩,⟨(R u106 (R u78 Z504 78) 106),(R (R (R Z1445 u76 76) u96 96) u124 124),(R Z2591 u122 122),Z4001⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1761 u100 100),(R u127 Z2840 127),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1025,(R u101 Z1997 101),(R (R Z3207 u110 110) u122 122),Z1025⟩⟩,⟨⟨(R u78 Z284 78),Z1235,(R (R Z2406 u15 15) u63 63),Z3749⟩,⟨(R u79 Z557 79),Z1496,(R Z2642 u123 123),Z4027⟩,⟨Z920,(R u36 Z1819 36),(R (R (R Z2885 u52 52) u64 64) u184 184),Z920⟩,⟨(R u85 Z1061 85),(R u36 Z2030 36),(R (R Z3316 u96 96) u124 124),(R u85 Z1061 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1069 85),Z2051,Z3322⟩,⟨Z289,(R u57 Z1251 57),(R u127 Z2414 127),Z3757⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u32 Z1511 32),Z2677,Z4037⟩,⟨Z925,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2902,Z925⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1109 85),(R u121 Z2102 121),Z3495⟩,⟨Z392,Z1316,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3868⟩,⟨(R (R u78 Z720 78) u110 110),(R (R Z1579 u15 15) u63 63),Z2768,Z4084⟩,⟨Z957,Z1905,(R u121 Z2940 121),Z957⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1168 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3551⟩,⟨(R u65 Z441 65),Z1373,Z2548,Z3982⟩,⟨(R u79 Z774 79),(R u101 (R u65 Z1703 65) 101),Z2802,Z4139⟩,⟨Z992,(R u37 Z1960 37),Z3158,Z992⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1205,(R u37 Z2291 37),Z3663⟩,⟨(R u12 Z520 12),(R u21 Z1455 21),Z2613,Z4008⟩,⟨Z883,(R u36 Z1774 36),(R u127 Z2852 127),Z883⟩,⟨Z1035,(R u36 Z2016 36),(R u127 Z3247 127),Z1035⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1077 21),(R Z2058 u100 100),Z3327⟩,⟨(R u79 Z331 79),(R u121 Z1271 121),(R u127 (R u79 Z2418 79) 127),Z3813⟩,⟨(R u79 (R u78 Z647 78) 79),(R Z1525 u14 14),(R (R Z2697 u100 100) u124 124),Z4043⟩,⟨Z929,(R u37 Z1875 37),Z2907,Z929⟩⟩,⟨⟨(R u65 Z67 65),Z1129,(R u106 Z2152 106),Z3501⟩,⟨Z402,(R Z1336 u122 122),(R Z2483 u110 110),Z3900⟩,⟨(R u79 Z754 79),(R u79 Z1596 79),(R Z2777 u53 53),Z4096⟩,⟨Z969,(R u37 Z1910 37),(R u121 Z2944 121),Z969⟩⟩,⟨⟨(R u65 Z126 65),Z1182,Z2205,Z3610⟩,⟨(R u12 Z473 12),(R Z1389 u123 123),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3986⟩,⟨(R u79 (R u78 Z807 78) 79),(R u36 Z1725 36),Z2812,Z4146⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1972 37),(R (R (R Z3179 u58 58) u64 64) u190 190),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u36 Z160 36),Z1220,Z2332,Z3670⟩,⟨Z532,(R u85 Z1475 85),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4014⟩,⟨Z898,(R Z1791 u33 33),Z2863,Z898⟩,⟨Z1039,Z2020,(R u127 (R Z3260 u123 123) 127),Z1039⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1083 21),(R Z2063 u100 100),Z3418⟩,⟨(R u79 Z335 79),Z1288,(R u127 Z2425 127),Z3818⟩,⟨(R u78 Z698 78),(R u78 Z1543 78),(R u101 (R u85 Z2742 85) 101),Z4052⟩,⟨Z936,(R u101 Z1890 101),(R u57 Z2923 57),Z936⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1140 21),(R (R u106 Z2167 106) u122 122),Z3517⟩,⟨Z406,(R Z1340 u122 122),(R Z2487 u110 110),Z3908⟩,⟨(R u79 Z762 79),(R u32 Z1608 32),Z2792,Z4126⟩,⟨Z979,(R u101 Z1934 101),(R u57 Z3112 57),Z979⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1193 32),(R Z2221 u123 123),Z3635⟩,⟨(R u106 Z495 106),(R Z1393 u123 123),Z2586,Z3998⟩,⟨(R u21 (R u1 Z836 1) 21),(R u106 Z1755 106),(R u127 Z2837 127),Z4155⟩,⟨Z1022,(R u101 Z1988 101),(R (R (R Z3184 u58 58) u64 64) u190 190),Z1022⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R Z1229 u96 96),Z2382,Z3745⟩,⟨Z554,(R u85 Z1488 85),Z2632,Z4024⟩,⟨Z904,Z1811,(R (R (R Z2881 u52 52) u64 64) u184 184),Z904⟩,⟨(R u21 Z1050 21),Z2026,(R u127 Z3293 127),(R u21 Z1050 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1104 85),(R (R Z2086 u33 33) u42 42),Z3428⟩,⟨(R u79 Z346 79),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2435,Z3824⟩,⟨(R u78 Z705 78),(R Z1548 u96 96),Z2764,Z4058⟩,⟨Z945,(R u101 Z1895 101),(R u57 Z2927 57),Z945⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1157 85),Z2181,Z3524⟩,⟨(R Z429 u137 137),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u121 Z2516 121),Z3913⟩,⟨(R u79 Z769 79),(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),Z2796,Z4133⟩,⟨Z985,(R u101 Z1941 101),(R u121 Z3138 121),Z985⟩⟩,⟨⟨(R u12 Z149 12),(R u32 Z1199 32),Z2276,Z3644⟩,⟨(R u106 Z505 106),(R (R (R Z1446 u76 76) u96 96) u124 124),(R Z2592 u122 122),Z4002⟩,⟨(R u85 (R u65 Z862 65) 85),Z1765,(R u127 Z2841 127),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1026,(R u101 Z1998 101),(R (R Z3209 u110 110) u122 122),Z1026⟩⟩,⟨⟨Z285,(R u57 Z1239 57),(R (R Z2408 u15 15) u63 63),Z3752⟩,⟨Z558,Z1500,(R Z2644 u123 123),Z4029⟩,⟨Z921,(R u36 Z1822 36),Z2887,Z921⟩,⟨(R u85 Z1064 85),Z2031,Z3317,(R u85 Z1064 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u85 Z1073 85),Z2052,Z3323⟩,⟨(R u78 Z290 78),Z1256,(R u79 Z2415 79),Z3773⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),(R u32 Z1513 32),Z2680,Z4040⟩,⟨Z926,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2903,Z926⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1111 85),(R u121 Z2106 121),Z3496⟩,⟨Z395,Z1317,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3870⟩,⟨(R (R u78 Z722 78) u110 110),(R u79 Z1591 79),Z2770,Z4086⟩,⟨Z959,(R u37 Z1906 37),(R u121 Z2941 121),Z959⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1170 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3557⟩,⟨Z455,Z1375,Z2551,Z3983⟩,⟨(R u79 Z775 79),(R u101 (R u65 Z1704 65) 101),Z2803,Z4141⟩,⟨Z1001,(R u37 Z1961 37),Z3166,Z1001⟩⟩,⟨⟨(R u36 Z157 36),Z1214,(R u101 Z2316 101),Z3665⟩,⟨(R u12 Z521 12),(R u21 Z1456 21),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4009⟩,⟨Z894,(R u36 Z1775 36),Z2855,Z894⟩,⟨Z1036,(R u36 Z2017 36),(R u127 Z3252 127),Z1036⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1078 21),(R Z2059 u100 100),Z3328⟩,⟨Z332,(R u121 Z1274 121),(R u127 Z2420 127),Z3814⟩,⟨(R u79 (R u78 Z648 78) 79),(R u78 Z1532 78),(R (R Z2698 u100 100) u124 124),Z4045⟩,⟨Z930,(R u37 Z1879 37),Z2908,Z930⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1130 21),(R u106 Z2158 106),Z3503⟩,⟨Z403,(R Z1337 u122 122),(R Z2484 u110 110),Z3901⟩,⟨(R u79 Z756 79),(R u127 Z1597 127),(R Z2778 u53 53),Z4100⟩,⟨Z970,(R u37 Z1911 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z970⟩⟩,⟨⟨(R u65 Z127 65),(R u32 Z1187 32),Z2214,Z3612⟩,⟨(R (R Z484 u14 14) u42 42),(R Z1390 u123 123),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3990⟩,⟨(R u79 Z812 79),(R u36 Z1728 36),Z2813,Z4149⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1985 101),(R (R (R Z3180 u58 58) u64 64) u190 190),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),Z1221,Z2343,Z3703⟩,⟨(R Z538 u15 15),(R u85 Z1478 85),Z2626,Z4017⟩,⟨Z899,Z1808,Z2869,Z899⟩,⟨Z1040,(R u36 Z2022 36),(R u127 (R Z3262 u123 123) 127),Z1040⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1084 21),Z2064,Z3420⟩,⟨Z336,Z1296,(R u79 Z2426 79),Z3820⟩,⟨(R u78 Z700 78),Z1544,(R u101 (R u85 Z2745 85) 101),Z4055⟩,⟨Z941,(R u101 Z1891 101),(R u57 Z2924 57),Z941⟩⟩,⟨⟨Z87,(R u21 Z1142 21),(R (R (R u106 Z2168 106) u110 110) u122 122),Z3519⟩,⟨(R u1 Z408 1),Z1341,Z2488,Z3909⟩,⟨(R u79 Z766 79),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2793,Z4128⟩,⟨Z980,(R u101 Z1935 101),(R (R Z3129 u53 53) u63 63),Z980⟩⟩,⟨⟨Z139,Z1195,(R Z2222 u123 123),Z3639⟩,⟨(R u78 Z502 78),Z1422,(R Z2588 u122 122),Z3999⟩,⟨(R u21 (R u1 Z842 1) 21),(R u106 Z1756 106),Z2838,Z4159⟩,⟨Z1023,(R u101 Z1995 101),(R (R Z3205 u110 110) u122 122),Z1023⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z1230 u96 96),Z2383,Z3746⟩,⟨(R u79 Z555 79),(R u85 Z1490 85),Z2639,Z4025⟩,⟨Z906,(R Z1813 u100 100),(R (R Z2882 u52 52) u184 184),Z906⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),(R u36 Z2028 36),(R u127 Z3298 127),(R (R u21 (R Z1059 u5 5) 21) u53 53)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1106 85),(R u121 (R u106 Z2093 106) 121),Z3488⟩,⟨Z353,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2437,Z3825⟩,⟨(R u78 Z714 78),Z1553,Z2765,Z4060⟩,⟨Z946,(R u101 Z1896 101),(R u57 Z2928 57),Z946⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1159 85),Z2185,Z3525⟩,⟨(R u65 Z434 65),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2537,Z3914⟩,⟨(R u79 Z771 79),(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),Z2797,Z4134⟩,⟨Z988,(R Z1957 u110 110),(R u127 (R u121 Z3143 121) 127),Z988⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u32 Z1200 32),(R u37 Z2278 37),Z3645⟩,⟨Z512,Z1447,(R Z2593 u122 122),Z4003⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1770 36),Z2842,(R u85 (R u65 Z868 65) 85)⟩,⟨Z1028,(R u101 Z2000 101),(R (R Z3210 u110 110) u122 122),Z1028⟩⟩,⟨⟨Z286,(R u57 Z1242 57),Z2409,Z3753⟩,⟨(R Z562 u76 76),(R u32 Z1501 32),(R Z2645 u123 123),Z4030⟩,⟨Z922,(R u36 Z1825 36),Z2889,Z922⟩,⟨(R u85 Z1065 85),Z2045,Z3318,(R u85 Z1065 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
