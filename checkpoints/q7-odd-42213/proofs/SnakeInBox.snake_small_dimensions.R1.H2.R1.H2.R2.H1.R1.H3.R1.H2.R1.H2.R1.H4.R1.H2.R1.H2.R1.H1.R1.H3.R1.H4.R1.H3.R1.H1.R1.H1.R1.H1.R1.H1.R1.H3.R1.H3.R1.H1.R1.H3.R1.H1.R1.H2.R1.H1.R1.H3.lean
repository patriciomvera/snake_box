import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2692195 : Store4 := (node (node (node (node (node (lf 155653) (lf 62125695672361) (lf 139103322218709) (lf 3342667)) (node (lf 13892722831) (lf 8389107741) (lf 128108608659625) (lf 116558702215196)) (node (lf 121508719730829) (lf 1695949) (lf 2056439) (lf 15772074038)) (node (lf 8486322024707295297670) (lf 712789) (lf 3178765) (lf 8486322024707295297670))) (node (node (lf 4630683653) (lf 12148170899) (lf 12913153249393756520526) (lf 3391845)) (node (lf 1812127763) (lf 516151) (lf 1941613) (lf 14362001443)) (node (lf 6509830173) (lf 15906513101) (lf 136905708339416) (lf 14227955796)) (node (lf 368675) (lf 119311441649815) (lf 3227943) (lf 368675))) (node (node (lf 13355786375) (lf 1499191) (lf 1585320401457250336) (lf 3252619)) (node (lf 1252047976952643590) (lf 1614019) (lf 139104127590605) (lf 16912769148)) (node (lf 88253503491431971867082756) (lf 14027448519) (lf 1153060609606910140) (lf 15772418144)) (node (lf 11879686285) (lf 1117015867454570708) (lf 3424565) (lf 11879686285))) (node (node (lf 9731907717) (lf 12819325107) (lf 130307497435301) (lf 9663963152)) (node (lf 14563860617) (lf 1630279) (lf 62129856946257) (lf 116560312827956)) (node (lf 30239724216359) (lf 62128917192781) (lf 141303889133792) (lf 16108052592)) (node (lf 11879702695) (lf 53332555767885) (lf 3506497) (lf 11879702695)))) (node (node (node (lf 1335429) (lf 62125695639569) (lf 139103322218653) (lf 3408215)) (node (lf 18143082831881) (lf 139100906021045) (lf 136905372803301) (lf 15436316700)) (node (lf 120958896808076) (lf 1794255) (lf 2056371) (lf 14228676692)) (node (lf 1333091880732508196) (lf 712723) (lf 3522833) (lf 1333091880732508196))) (node (node (lf 11074117765) (lf 6863008549520194945170) (lf 15101321431) (lf 3178861)) (node (lf 29139004465171) (lf 12819325111) (lf 68727060930637) (lf 15301640227)) (node (lf 319523) (lf 13758931085) (lf 16846119099) (lf 138552693194836)) (node (lf 1433773) (lf 1108007568621101206) (lf 3424553) (lf 1433773))) (node (node (lf 13355901063) (lf 1396149973036613654) (lf 1013431976714764496) (lf 3375485)) (node (lf 1237127) (lf 6778626117) (lf 9298226494919463764140) (lf 116559507521576)) (node (lf 125905692598437) (lf 14966972615) (lf 7449862207) (lf 15436906596)) (node (lf 15906218149) (lf 6376087579) (lf 3408183) (lf 15906218149))) (node (node (lf 1155085) (lf 16845856923) (lf 1062975421309026468) (lf 116557896908816)) (node (lf 14496743560) (lf 127008023109831) (lf 1657386792661942320) (lf 15436513332)) (node (lf 10846928735012479320070) (lf 62128917192721) (lf 3227907) (lf 16913358972)) (node (lf 11745419407) (lf 53332555702301) (lf 3293511) (lf 11745419407)))) (node (node (node (lf 1597575) (lf 132503030849681) (lf 139103053652125) (lf 3375457)) (node (lf 792713258540826760) (lf 139100905971869) (lf 1080992019110461608) (lf 11275624488)) (node (lf 12819030159) (lf 1679437) (lf 16712130775) (lf 1925315)) (node (lf 128104447402121) (lf 121510599237829) (lf 3227927) (lf 128104447402121))) (node (node (lf 1543577607) (lf 169328817643540) (lf 1008928926708973774) (lf 3285391)) (node (lf 46732801187861) (lf 4228358177) (lf 110016382146554406048989228) (lf 876579)) (node (lf 1859747) (lf 1695823) (lf 208915598770236) (lf 14362173526)) (node (lf 1532079) (lf 14564384981) (lf 3162411) (lf 1532079))) (node (node (lf 2751537159) (lf 1107989974220161174) (lf 15504023779) (lf 3473789)) (node (lf 14429642887) (lf 55531042086981) (lf 7449731119) (lf 15436415016)) (node (lf 99517413499013) (lf 14966972559) (lf 210014103650366) (lf 16644866148)) (node (lf 8707709976289488437388) (lf 14967070875) (lf 3522871) (lf 8707709976289488437388))) (node (node (lf 112710479126669) (lf 4094124061) (lf 9076870068535266394310) (lf 15771762704)) (node (lf 10537361555) (lf 963883583311200390) (lf 132507192107185) (lf 16644472884)) (node (lf 127005875314855) (lf 132506252353741) (lf 3318163) (lf 127005875314855)) (node (lf 16040452239) (lf 68725718491165) (lf 3424585) (lf 16040452239)))) (node (node (node (lf 1089541) (lf 132503030800529) (lf 53332690001999) (lf 3490145)) (node (lf 936845489248256136) (lf 1564735) (lf 1941739) (lf 1597475)) (node (lf 122058542629014) (lf 7315497029) (lf 16577650871) (lf 117661971955796)) (node (lf 1044928033423917192) (lf 14765695172) (lf 3391773) (lf 1044928033423917192))) (node (node (lf 4764917767) (lf 12617949362) (lf 53332689952801) (lf 3441009)) (node (lf 1237015) (lf 175926021685280) (lf 132507057823949) (lf 16107462768)) (node (lf 55528894308389) (lf 7449731143) (lf 141304224768237) (lf 138552827412566)) (node (lf 3288703013) (lf 136904298930389) (lf 3326251) (lf 3288703013))) (node (node (lf 9740061023700435124228) (lf 1414164371881811994) (lf 195719848296484) (lf 3408255)) (node (lf 118209782145171) (lf 125908377182341) (lf 131407143362735) (lf 16644374568)) (node (lf 6641602578041397330052) (lf 6510223439) (lf 141303956250849) (lf 16108011632)) (node (lf 7449485359) (lf 68725987057755) (lf 3375425) (lf 7449485359))) (node (node (lf 1216014783430647814) (lf 4094074909) (lf 9076870068535266164902) (lf 10940022812)) (node (lf 14698111123) (lf 180325276237832) (lf 9445818464107210014928) (lf 123157516910646)) (node (lf 127005338427527) (lf 1080987069898670284) (lf 3449251) (lf 127005338427527)) (node (lf 62125695688745) (lf 139103053766869) (lf 3162443) (lf 62125695688745))))) (node (node (node (node (lf 1161947396767268868) (lf 7583703085) (lf 123709890928797) (lf 3359055)) (node (lf 11745222791) (lf 68723570810909) (lf 136905372803303) (lf 117658213859356)) (node (lf 103364630364300) (lf 1679555) (lf 2023651) (lf 131953610063926)) (node (lf 1384489) (lf 745557) (lf 3211535) (lf 1384489))) (node (node (lf 9463472261) (lf 12550856883) (lf 123710025195735) (lf 3424613)) (node (lf 12013723795) (lf 516143) (lf 68727060930661) (lf 14362632278)) (node (lf 6509830161) (lf 14027432077) (lf 140754200363224) (lf 15772319828)) (node (lf 483373) (lf 122609976533143) (lf 3309863) (lf 483373))) (node (node (lf 11208351879) (lf 170428463505446) (lf 1585320401323032608) (lf 3449251)) (node (lf 1237139) (lf 1630403) (lf 139104127590573) (lf 98967321215016)) (node (lf 88255274378863047984037892) (lf 14966989007) (lf 1153060609606779068) (lf 131956428636256)) (node (lf 15906250925) (lf 1794139) (lf 3473717) (lf 15906250925))) (node (node (lf 92918464454789) (lf 12819325083) (lf 1062977070778040516) (lf 92368640737296)) (node (lf 1228936) (lf 5839118407) (lf 62129856946225) (lf 117659824472116)) (node (lf 30239321546759) (lf 7584096337) (lf 3162371) (lf 2031723)) (node (lf 12819243183) (lf 68725987057749) (lf 3522881) (lf 12819243183)))) (node (node (node (lf 1597573) (lf 7583703057) (lf 139103053717709) (lf 3473751)) (node (lf 82209907429036952849072140) (lf 139100906021021) (lf 132506789388457) (lf 16644276252)) (node (lf 10403111055) (lf 1925327) (lf 1859763) (lf 14362894422)) (node (lf 1333088032240467976) (lf 1744981) (lf 3178773) (lf 1333088032240467976))) (node (node (lf 13221601413) (lf 1482805) (lf 15101321423) (lf 3309933)) (node (lf 46731190509587) (lf 12819292335) (lf 68727060930605) (lf 15302156388)) (node (lf 1351843) (lf 15906611405) (lf 1135045110511911098) (lf 123159664394326)) (node (lf 1417379) (lf 1108004270018969750) (lf 3457321) (lf 1417379))) (node (node (lf 13356032135) (lf 105015642841255) (lf 1153045214564942040) (lf 3391869)) (node (lf 1499287) (lf 6778691653) (lf 1957999) (lf 117659019165736)) (node (lf 99517145063557) (lf 16040714439) (lf 25636487262) (lf 15301697636)) (node (lf 12684992653) (lf 14967087323) (lf 3424567) (lf 12684992653))) (node (node (lf 9887797121271134789636) (lf 9224227824150620029082) (lf 128108608413863) (lf 117657408552976)) (node (lf 14496743560) (lf 118211393151111) (lf 1657386792527724592) (lf 12080472116)) (node (lf 100617059377319) (lf 132506252353743) (lf 3252619) (lf 16644964464)) (node (lf 16040452263) (lf 68725987057693) (lf 3342663) (lf 16040452263)))) (node (node (node (lf 1335443) (lf 97318390276241) (lf 9298167940976811344076) (lf 3408225)) (node (lf 936828446616682632) (lf 139100905906333) (lf 1117020816129425576) (lf 12080021539)) (node (lf 14966513807) (lf 5436448837) (lf 16712130743) (lf 16107724912)) (node (lf 792726454291169416) (lf 120960776315076) (lf 3277079) (lf 792726454291169416))) (node (node (lf 2617319431) (lf 169328347742228) (lf 1843297) (lf 3342703)) (node (lf 46732801122309) (lf 4094042145) (lf 110016824881924623630434348) (lf 1925155)) (node (lf 1351717) (lf 6376005711) (lf 208915598639164) (lf 15772336214)) (node (lf 1925295) (lf 136904298930391) (lf 3195179) (lf 1925295))) (node (node (lf 1140924421) (lf 1107986125593821334) (lf 1876069) (lf 3539325)) (node (lf 14429905047) (lf 55531042021381) (lf 13503521126143666798638) (lf 11275165736)) (node (lf 125906229502117) (lf 16040714383) (lf 141304224751857) (lf 138553766936676)) (node (lf 1433647) (lf 1126021967399051418) (lf 3391803) (lf 1433647))) (node (node (lf 95118293049477) (lf 8389107771) (lf 9076870068535266394278) (lf 131951059927056)) (node (lf 12550643867) (lf 1035941177349128326) (lf 141303419363537) (lf 138550545711156)) (node (lf 127004935774343) (lf 123709085556881) (lf 3326211) (lf 127004935774343)) (node (lf 8781505959783715618958) (lf 123709890978005) (lf 3457353) (lf 8781505959783715618958)))) (node (node (node (lf 1409359877) (lf 1080961229026328744) (lf 6510338135) (lf 3514795)) (node (lf 936845489248239752) (lf 4228341815) (lf 1958123) (lf 1597603)) (node (lf 122058542629006) (lf 7315628109) (lf 1153058410315186392) (lf 123159530176596)) (node (lf 1044931881915957384) (lf 120960776315076) (lf 3178789) (lf 1044931881915957384))) (node (node (lf 4765048839) (lf 12148162724) (lf 1585320401457348688) (lf 3457393)) (node (lf 47832446984211) (lf 1441185969645944864) (lf 132507057823917) (lf 2031651)) (node (lf 55528088969221) (lf 7449862223) (lf 141304224653501) (lf 125359358771296)) (node (lf 7315234853) (lf 15101272277) (lf 3457327) (lf 7315234853))) (node (node (lf 9731907719) (lf 12819341499) (lf 1603340847750348836) (lf 3441023)) (node (lf 12282159239) (lf 1026937276964839618) (lf 1080995317913600174) (lf 138549740404776)) (node (lf 8412490009117514285188) (lf 7583965263) (lf 141304157634800) (lf 2031846)) (node (lf 7449468967) (lf 53332555816989) (lf 3408193) (lf 7449468967))) (node (node (lf 9731956871) (lf 8389107765) (lf 9076870067985174806694) (lf 92369446043676)) (node (lf 14698373275) (lf 180325276221448) (lf 8892402629997261095088) (lf 125356540198966)) (node (lf 127005875298439) (lf 1080978823360118928) (lf 3514795) (lf 127005875298439)) (node (lf 3288719377) (lf 121510733455517) (lf 3195211) (lf 3288719377))))) (node (node (node (node (lf 1106053) (lf 3288670225) (lf 139103322218701) (lf 3391829)) (node (lf 13892968591) (lf 95509714816837451367415836) (lf 132506789404841) (lf 123155772080156)) (node (lf 120956816408716) (lf 1794253) (lf 2023603) (lf 16644489270)) (node (lf 26940786663461) (lf 696339) (lf 3244303) (lf 26940786663461))) (node (node (lf 11074084997) (lf 12282388627) (lf 15101321435) (lf 3457381)) (node (lf 12013756563) (lf 4228341815) (lf 62129722662989) (lf 15033172003)) (node (lf 1335331) (lf 14832738501) (lf 16980599003) (lf 131955623329876)) (node (lf 483363) (lf 1108007568621101254) (lf 3375401) (lf 483363))) (node (node (lf 13355835527) (lf 170428463505430) (lf 123709890961617) (lf 3187075)) (node (lf 12282159251) (lf 1613893) (lf 8855504637150434525356) (lf 100066832859176)) (node (lf 99517413531813) (lf 16040730831) (lf 1139548160517701820) (lf 16644833376)) (node (lf 12684992677) (lf 6376104027) (lf 3522869) (lf 12684992677))) (node (node (lf 11342520453) (lf 16845889723) (lf 1062977070778040484) (lf 98965710602256)) (node (lf 14496743560) (lf 5839052807) (lf 1657386792662171728) (lf 123157382692916)) (node (lf 30239724199943) (lf 6510223377) (lf 3187075) (lf 2031851)) (node (lf 16040468655) (lf 53332555767837) (lf 3547567) (lf 16040468655)))) (node (node (node (lf 1204359) (lf 97318524493969) (lf 121510330736797) (lf 3211615)) (node (lf 82209907429036952849055752) (lf 103915996946589) (lf 136904835899561) (lf 138548935098396)) (node (lf 12819062927) (lf 1794243) (lf 137455464104114) (lf 15302418532)) (node (lf 1333091880732508168) (lf 51132995510293) (lf 3162391) (lf 1333091880732508168))) (node (node (lf 13221798021) (lf 33538661720085) (lf 14967070935) (lf 3211631)) (node (lf 46732801122323) (lf 105015844192430) (lf 68726792429645) (lf 1884195)) (node (lf 1368227) (lf 15906480269) (lf 2072701) (lf 125358687682646)) (node (lf 1532077) (lf 1108007568553853078) (lf 3506473) (lf 1532077))) (node (node (lf 7305658333200028598407) (lf 855784546461073558) (lf 1153045214564909264) (lf 3416479)) (node (lf 1761431) (lf 5704818693) (lf 7584211023) (lf 123156577386536)) (node (lf 125906229469349) (lf 13893165199) (lf 25636487230) (lf 15772450916)) (node (lf 15906349229) (lf 16846135515) (lf 3473719) (lf 15906349229))) (node (node (lf 86321394720901) (lf 1548349) (lf 127008828350631) (lf 125353990062096)) (node (lf 1769608) (lf 127007486173319) (lf 141303419363565) (lf 15772057652)) (node (lf 96218610196615) (lf 123709085573265) (lf 3260675) (lf 138554572243056)) (node (lf 12819226767) (lf 68725718556749) (lf 3375433) (lf 12819226767)))) (node (node (node (lf 1597587) (lf 132503030833321) (lf 1826911) (lf 3440993)) (node (lf 7674638247921714299016) (lf 1135011022429913260) (lf 893035) (lf 12080930868)) (node (lf 104463940632718) (lf 6241787981) (lf 16577781975) (lf 2031811)) (node (lf 1044931881915957412) (lf 14765719765) (lf 3293463) (lf 1044931881915957412))) (node (node (lf 4764803079) (lf 1387141674136010772) (lf 53332690051153) (lf 3375473)) (node (lf 10182836931262867980292) (lf 1441185969645944864) (lf 110016824868412175078228012) (lf 1925283)) (node (lf 29140078370853) (lf 7449747535) (lf 1711436585126035516) (lf 131955757547606)) (node (lf 1053944579064430754) (lf 15101272279) (lf 3244331) (lf 1053944579064430754))) (node (node (lf 2751537157) (lf 1107989974220062870) (lf 195720318328900) (lf 3359103)) (node (lf 12282159251) (lf 125908377247941) (lf 132507192058063) (lf 15771959336)) (node (lf 125905692565637) (lf 8781650092566125265038) (lf 141304224751841) (lf 1884267)) (node (lf 3288719399) (lf 1810525) (lf 3522875) (lf 3288719399))) (node (node (lf 918828892453707908) (lf 68723570860085) (lf 8781695141208057757862) (lf 16644177936)) (node (lf 14698127515) (lf 180325276237892) (lf 141303419363505) (lf 116560447045686)) (node (lf 100617059360903) (lf 132505178579089) (lf 3350935) (lf 100617059360903)) (node (lf 1450033) (lf 139103322218715) (lf 3490121) (lf 1450033)))) (node (node (node (lf 2483134469) (lf 12282405043) (lf 6510338127) (lf 3539297)) (node (lf 1204243) (lf 516155) (lf 1925347) (lf 14227767331)) (node (lf 122058542596238) (lf 14027432133) (lf 140754200477928) (lf 125358553464916)) (node (lf 1044931881915941000) (lf 1761367) (lf 3309861) (lf 1044931881915941000))) (node (node (lf 10134560903) (lf 103366241173668) (lf 1585320401457348640) (lf 3482023)) (node (lf 47832446984199) (lf 175926021586976) (lf 139104396091597) (lf 2031779)) (node (lf 55528894341157) (lf 7449731087) (lf 141304224522429) (lf 15436873824)) (node (lf 11879686309) (lf 16711885013) (lf 3375413) (lf 11879686309))) (node (node (lf 92918464454791) (lf 12685107355) (lf 130307766132933) (lf 3506559)) (node (lf 14429642887) (lf 954875284410613892) (lf 1076488969238724782) (lf 100067638165556)) (node (lf 8412526040113556504708) (lf 62128917192783) (lf 141304157634784) (lf 16913318012)) (node (lf 7449600047) (lf 68725718605909) (lf 3440961) (lf 7449600047))) (node (node (lf 96216999387271) (lf 4094009373) (lf 132506789404901) (lf 98966515908636)) (node (lf 51129505521685) (lf 647245) (lf 9445818464106941382832) (lf 15436529718)) (node (lf 6715398561535624495238) (lf 1080987069898670224) (lf 3547567) (lf 6715398561535624495238)) (node (lf 7583703087) (lf 139103053766813) (lf 3244363) (lf 7583703087))))) (node (node (node (node (lf 1204357) (lf 7583703081) (lf 123709890863261) (lf 3359063)) (node (lf 927837190414786694) (lf 103916399665309) (lf 136904835915945) (lf 125354795368476)) (node (lf 120958896808090) (lf 1695939) (lf 2056419) (lf 138550679928886)) (node (lf 10920688686960707141640) (lf 745559) (lf 3457297) (lf 10920688686960707141640))) (node (node (lf 13221568645) (lf 12550824083) (lf 123710025162959) (lf 3539301)) (node (lf 97866870866067) (lf 4228309039) (lf 62129722662957) (lf 15033720928)) (node (lf 303139) (lf 15906480325) (lf 16980598971) (lf 16644735060)) (node (lf 10994736881380318609442) (lf 999917878962077846) (lf 3408169) (lf 10994736881380318609442))) (node (node (lf 11208417415) (lf 170427993604118) (lf 9445746397716005191888) (lf 3219847)) (node (lf 14429642899) (lf 5704884293) (lf 9298240007368015970476) (lf 13087604776)) (node (lf 95119098552453) (lf 14027448463) (lf 1153060608667254972) (lf 138553498501216)) (node (lf 11611185293) (lf 778331) (lf 3359031) (lf 11611185293))) (node (node (lf 11342585993) (lf 12550824091) (lf 1044961022799544484) (lf 100065222246416)) (node (lf 1769622) (lf 1468220762757849094) (lf 1657386792662171696) (lf 125356405981236)) (node (lf 10846892702916925472774) (lf 7583965201) (lf 3195139) (lf 16912449643)) (node (lf 12819226791) (lf 68725987057741) (lf 3211591) (lf 12819226791)))) (node (node (node (lf 1335431) (lf 132503030849705) (lf 139103053717661) (lf 3318163)) (node (lf 114908697043081) (lf 139100905971885) (lf 136905372803241) (lf 11274616867)) (node (lf 14966546575) (lf 1053962173398220994) (lf 16712130791) (lf 1884355)) (node (lf 1333091880732491784) (lf 1531274456545656852) (lf 3211543) (lf 1333091880732491784))) (node (node (lf 882795696314450053) (lf 169328817643556) (lf 14967038159) (lf 3244399)) (node (lf 29139004465157) (lf 4228358193) (lf 68726792429613) (lf 1884323)) (node (lf 1466531) (lf 8707854109071898083468) (lf 208915598770268) (lf 15436791894)) (node (lf 1433763) (lf 136903762043093) (lf 3522857) (lf 1433763))) (node (node (lf 1122313) (lf 1107989974220161190) (lf 1153045214430691536) (lf 3441021)) (node (lf 12282159239) (lf 6778560517) (lf 7584210991) (lf 125355600674856)) (node (lf 125905424130181) (lf 16040845519) (lf 25636356158) (lf 131956697071716)) (node (lf 15906218125) (lf 14832853147) (lf 3506487) (lf 15906218125))) (node (node (lf 95118293082253) (lf 4094124085) (lf 131407143297191) (lf 15436218384)) (node (lf 1269787) (lf 127008023044231) (lf 132507192107217) (lf 131953475846196)) (node (lf 127005338443943) (lf 132505178595473) (lf 3293443) (lf 16913465468)) (node (lf 16040583343) (lf 68725718556701) (lf 3408201) (lf 16040583343)))) (node (node (node (lf 873787397950718084) (lf 132503030833297) (lf 6510338139) (lf 3473761)) (node (lf 936845489248256140) (lf 1135011022429847708) (lf 909419) (lf 12214255651)) (node (lf 122056126677134) (lf 7315529805) (lf 16577781943) (lf 16913031292)) (node (lf 8560081976655523119240) (lf 14497259716) (lf 3326231) (lf 8560081976655523119240))) (node (node (lf 2617434119) (lf 103366241173668) (lf 53332690051105) (lf 3408241)) (node (lf 10182981046450943836164) (lf 175926021685296) (lf 139104396091621) (lf 16107044899)) (node (lf 55528357437477) (lf 6375989319) (lf 1711436585126035516) (lf 16644751446)) (node (lf 1417261) (lf 16711885015) (lf 3309867) (lf 1417261))) (node (node (lf 2751602697) (lf 9076653868811560468630) (lf 195720318328868) (lf 3383707)) (node (lf 14429642899) (lf 117111747289221) (lf 132507192058031) (lf 131952670539816)) (node (lf 125906229436549) (lf 1712209) (lf 141304224686305) (lf 1925350)) (node (lf 4228259887) (lf 53332555817045) (lf 3309885) (lf 4228259887))) (node (node (lf 1216014781417381894) (lf 4094074925) (lf 9076843046387410583718) (lf 10469269532)) (node (lf 120407060603027) (lf 180324605132808) (lf 141303419347121) (lf 117659958689846)) (node (lf 127005875364007) (lf 132506252353681) (lf 3416479) (lf 127005875364007)) (node (lf 3288719401) (lf 123709890977949) (lf 3539273) (lf 3288719401)))) (node (node (node (lf 2483200005) (lf 12550840499) (lf 6376054863) (lf 3375461)) (node (lf 1543675923) (lf 4228309039) (lf 2056427) (lf 14228414548)) (node (lf 2214830097) (lf 14832771277) (lf 140754200477912) (lf 15436775508)) (node (lf 385069) (lf 1540282755446259734) (lf 3211559) (lf 385069))) (node (node (lf 11208302727) (lf 12617949348) (lf 12986944728738600452128) (lf 3539313)) (node (lf 1252030384766599174) (lf 175925887369248) (lf 139104396091565) (lf 16912449571)) (node (lf 55528894275589) (lf 100949364644900102929432590) (lf 1153060609606910172) (lf 15033262176)) (node (lf 12685025453) (lf 16711950553) (lf 3391797) (lf 12685025453))) (node (node (lf 11342520455) (lf 16845873339) (lf 128108474179749) (lf 3539327)) (node (lf 14429905047) (lf 1026932878448541828) (lf 1974385) (lf 13087703092)) (node (lf 1368103) (lf 6510223437) (lf 141304157569248) (lf 16107044971)) (node (lf 91277957943850287122137102) (lf 68725718605853) (lf 3473729) (lf 91277957943850287122137102))) (node (node (lf 11745239183) (lf 8389107757) (lf 136904835916005) (lf 100066027552796)) (node (lf 85835946946058649289785356) (lf 1486246157188972620) (lf 9445818463007429755056) (lf 12214689846)) (node (lf 8486285992611741450374) (lf 1080987069898653840) (lf 3211529) (lf 8486285992611741450374)) (node (lf 3288703017) (lf 123709890928845) (lf 3293515) (lf 3288703017))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x9523b8c40f0d15 0x1852126c24d0a0a 0x87412842558c86 0x1dd60a5823e8ee7) (w 0x1dde0e281c70205 0x188c2bc864f0a5d 0x1de625182cb08b6 0x181a3bdc64d0c41)) (q (w 0x195c2e346078cae 0x1dfe326864a8efb 0x1e0e29787818c26 0x1e1625683e7087a) (w 0x1e1e282850b08e5 0x196e2bc865b0a9d 0x1e262158425061d 0x1e2e11382250559))) (q (q (w 0x19243c6c6570ca9 0x30c06480168f1f 0x18da3c9c06d0f23 0x139429787958efe) (w 0x1e66280853e8f2f 0x176a2ccc64d0b31 0x191c2fd479b8c9a 0x195432b86108f3b)) (q (w 0x17023d0c4410f3f 0x1df42de45c18c86 0x181632686048f47 0x17843d2c61b0c31) (w 0xaec3d4c4410f4f 0x1eae3cd85be8577 0x1eb62bb85bf0465 0x153a3d7c4290751)))) (q (q (q (w 0x195c2ec47b18542 0x2fe2c780be8f67 0x8e23dac77d0bb1 0x195c31a47b78a0a) (w 0x15c62b885948f73 0x17fa2cac5090a81 0x69c17f85b70c1e 0x1ef6289851e8f77)) (q (w 0x152a3dfc2210471 0x15d42dc433d867a 0xa442a145b9834e 0x164632085908f83) (w 0xaf23e1c40f0729 0x165a3e2c4410f4e 0x6f40da45978aea 0x16fe32685be8f8f))) (q (q (w 0x1c5635e8715002d 0x12f620884bd0a8d 0x6623d9c7b30ca9 0xe9a3e4c12b025a) (w 0x101422347cb8852 0x111e2db81a6880b 0x13a42dbc7b90ca9 0x15323e6c5510f73)) (q (w 0x5cc0cd47cf8b6e 0xf2c192830e8fa3 0x3de07b83d28fa7 0x334351870b0f21) (w 0x1c2434f87908fab 0x1f5e3da82b88f23 0x193a2e0c5c10c9d 0x170429947d98c86))))) (q (q (q (q (w 0x132427d855e8b83 0x1f7602780ec8fb7 0x1f4e1cb87d30729 0x14c23efc4650e39) (w 0x1df432447e18f1e 0x1f4e3e983a88fc7 0xa8429987e30485 0x1f9615082428fc7)) (q (w 0x1f5e15087d70485 0xae43cdc79b0c95 0x16a432185dc8fcf 0x1fae1e884308fd3) (w 0x1fb608e81150692 0x134c17f879d0c59 0x172a3f8c2a30fdf 0x106c2e5c2430cb6))) (q (q (w 0x190c2f8465b8542 0xbe43fac6150fe7 0x19042b447f78882 0x119c0e484c68ff3) (w 0x7240ce47fb88c6 0x14323fec4c70386 0xa3c0da47ff8a56 0x200e32185a89003)) (q (w 0x4cc27581890c72 0x201623184670942 0x8e4144c2891001 0xc3fc85fc9003) (w 0x1e0c21d47f985fe 0x14ca1f3c3e70f07 0x201e2bb864b8c96 0x110c404c7810a65)))) (q (q (q (w 0x203610e823a9017 0x203e07a83fd07a5 0x204614582930369 0x153a409c13908b1) (w 0x98c15648158f3e 0x15ca40bc11d022e 0x188422a45738aea 0x7140da45758aee)) (q (w 0x1dcc11d82390552 0x88c2864577843a 0x206609c81888c43 0x172a40dc2230369) (w 0x1e04221481d8542 0x207e3d382b88f03 0x9ec1184821887a 0x1f9e3f385329047))) (q (q (w 0x8c4412c7ab0571 0x20a6404843c904f 0x14c2415c34905e1 0x20b613d82bf0f36) (w 0x15ec2d682070319 0x15ee1b182f90bea 0x14c2417c65b0e05 0x17d2418c27b0956)) (q (w 0x1f7a2d6c5ad0c36 0x17d611781330272 0x11023efc42d0751 0xb2c1c7483386d2) (w 0x15ac2b48002906b 0x15ae2e082308ad3 0x1b9a2e0c0f30231 0x16e431948378596)))))) (q (q (q (q (q (w 0x5dc40d82509073 0x17c417a481b825a 0x15e622186150af2 0x16a241dc21d046d) (w 0x994286425584aa 0x6d440d822304cb 0x16ba2d4c177025a 0x15f42e845af8afa)) (q (w 0x20f611080168ba3 0x171241fc16f0369 0x1fd422145c58afa 0x16d62da81a69083) (w 0x6d22fec5fd05fd 0x20f2146c28d050e 0x20f611f82390296 0x18ea421c79b0a6d))) (q (q (w 0x211630b863b8c7a 0x15e2423c44309d6 0xbd22bcc3630596 0x81c40c48498596) (w 0x21363bd85a69097 0x178c275857d0c7d 0x213e0e282388afb 0x8a22f9c63d0be5)) (q (w 0x3cc13540a5814a 0x2146261846484d7 0x158e2b285630005 0xe7a2b2c63d0b55) (w 0x3d418748538172 0x215e16182f090ab 0x774269829d1071 0x188241cc54b0a9e)))) (q (q (q (w 0x1cd242cc1b50a72 0xa2441e485b86c6 0x200242ec12d02de 0x217e096817d043a) (w 0x88400b81570fb5 0x1f6e28e8239047e 0x14c2430c2a10fcd 0x4e40c5486384f6)) (q (w 0x219607881068317 0x25a433c04b10ad 0xba442d486980de 0x21ae10b809690b7) (w 0x14aa436c2d90735 0x16a624f85a9035a 0x1432437c41b0d95 0x197441c4871844a))) (q (q (w 0x1864414861b04fe 0x29a439c41b087a 0xef4290487581e2 0x11ac43cc50f10ef) (w 0x21f63d3844290f7 0xe04371487f857a 0xedc43d88818dc2 0x220e235850f0a42)) (q (w 0x13c02b80990ccd 0x1c0c36286678af6 0x26433548858cb6 0x1cd42bd804f00ae) (w 0x154c1db88850d96 0x217442f81e102ee 0xd0418582e102be 0x14841db82f1069a))))) (q (q (q (q (w 0xb0c025846b0a1e 0x57c32d870690bb 0x6d412f850c90bf 0x5dc4068239038a) (w 0x217439c885f043a 0xedc178830b1106 0xb0c287812d0a42 0x1474236846b0096)) (q (w 0x1bd242ec46b0a1e 0xe0439c485f8702 0x1482443c729110b 0x11ac2878889876e) (w 0x223606580e29117 0x2212447c0610125 0x214442c48859116 0xb6c16e802d08ca))) (q (q (w 0x130c31081b485b7 0x1cb229cc4630a72 0x16b442546218702 0x216c39688599092) (w 0xe0417086cb0e6a 0x22142a982db0a72 0xbc41808177025a 0x11b4445804b0586)) (q (w 0x143c0af885d02e2 0x2e4071488588d6 0x16ac31e860b073e 0x106c38e804f1032) (w 0x1c9429c857b040e 0x1c64364855305b6 0xbc418088850e52 0xb84096815f1116)))) (q (q (q (w 0x5c40bb804b0586 0x143c235846d10ba 0xb6e235850f0a3a 0xb6c185888905e1) (w 0x12c161850f10ee 0xd8c42c42db88d6 0x24419183788a73 0x195c2d243238132)) (q (w 0x196c36545ab8b8e 0x20bc39a460b8d8a 0x19c3c980928d8b 0x196c42f4793902e) (w 0x1e4c335482f82be 0x1e4e09081230d06 0x19ac42cc0670131 0x1e4c15e81f50416))) (q (q (w 0x1f942e386570bb2 0x4b441786f70542 0xbc41a683410692 0x57c362804b0586) (w 0x5bc28e855310ee 0x222c16d846b0a1e 0x199e32d86668b8f 0x254402802b05b9)) (q (w 0x15c29c866b0e5a 0x15ec43b8719009e 0x1b14103866710b6 0xc0416182e10a1e) (w 0x13f204ac34d0682 0x182c0f080950aa6 0x4b40af85c702fa 0x2174237846d08d6))))))) (q (q (q (q (q (q (w 0x222c178834105b6 0x41a04ac04b0586 0x222439c44fd81ea 0x11ac383815f0cb6) (w 0x25604a82db0a1e 0xb6e14180b10ad5 0x14ba29cc825045d 0x92c28645c78946)) (q (w 0xc241a685a90fda 0x143c29083b705e2 0x11b4235804b0586 0x92e04a852d0866) (w 0x45c13180a50ffd 0xbc4184834d0fda 0x4b41db8733014b 0x14b4219804b0586))) (q (q (w 0x106c12585210456 0x11b4235850f082a 0x207437b4263812a 0xe04125815f1112) (w 0x98e235850f04c6 0x148439183b70149 0x12c161812d10ee 0x1bd2052c22b0866)) (q (w 0x57c1db87d3103a 0xd2402582c305e2 0x16a443b87228b53 0x11ac287824b014a) (w 0x98c04a852d08da 0x92e1de83a8814b 0x1c622d4c7230e66 0x29420d887b1112)))) (q (q (q (w 0x296235850f04c6 0x1432131c2290ffd 0x992133c26904ce 0x98c133811b04c2) (w 0xc241a680cb0186 0x4b429083b705e2 0x11ac02582c30a1e 0x8ac04a852d08da)) (q (w 0xe8c4154263814a 0xbc2132c04b0586 0x994131830b019a 0x29602582c3014a) (w 0x186c1b286190885 0x98e10282bf0bc2 0x1832132c04f01c5 0x223a133c2ff0f3a))) (q (q (w 0x97414a426980da 0x21e0f4808684bb 0x186430d85e1057d 0x81415f42958886) (w 0x182e1c086e088db 0x1bd2052c0a51105 0x18360af81770cb6 0x10cc30cc4df0abd)) (q (w 0x48443980950a5a 0x1834146868107d6 0xcc41858095025a 0x1c6402582c305e2) (w 0x21dc34e87211116 0x1836287846b014a 0x5f40a881e10fb5 0x8e4110821d002e))))) (q (q (q (q (w 0x546096883d047e 0x9b41c087e30ded 0x18341f1815f02ee 0xc2c180834102a2) (w 0x14b4052888b05e2 0x12c235846f0866 0x186e04a850f0586 0x15da32dc21910b1)) (q (w 0x19ac32d817d0196 0x484309844306ca 0x4b432586830c9a 0xa342af838107c6) (w 0x544136860d0c36 0xc2c1808341069a 0x4b444580a505e2 0x11ac02582c30a1e))) (q (q (w 0x254296843308de 0x296287851c812b 0x94204ac09508d6 0x106c3d841518196) (w 0x11be1de851a85e3 0x92615e87b50491 0x2152306c50f0a35 0x1e2408e8119069a)) (q (w 0xc9c232461b8586 0x196e1df85208c97 0xfbc16d46678a1e 0x187e32b861e85b7) (w 0x150428481bd046d 0x1fc04c41c38386 0x187e30f86548d8b 0x147232ac7b90a95)))) (q (q (q (w 0x1e2628784830ab2 0x143c23f845108ed 0x1e763ec86228f27 0x94a3dcc45b0a62) (w 0x136a3e9c0490096 0x71c08447d98696 0x18e632186388fb7 0x3aa3ffc63509d1)) (q (w 0x9411d4805807e 0x190c311482581da 0x190e20a844c8c47 0x1132415c36b0899) (w 0x14c2213c36b084e 0xb8423d482f8946 0x21560af84cb107b 0x1ee616584a30f71))) (q (q (w 0x116e22d879d0a69 0x148229ac63d0c49 0x1e76287862588fe 0x156442cc4830a45) (w 0x13ac31c85f090b7 0x17c602b836705f6 0x93a31cc07f03e5 0x9411f485d82ee)) (q (w 0x21ee079810690e7 0x220e38f83810e5d 0x11da3e3c1e30f8d 0x1e5427548858082) (w 0x142c11b488b8a5e 0x2246285823a911f 0xbea2b9c5730005 0x5ec129489380ae)))))) (q (q (q (q (q (w 0x225e03f811c912b 0x94a44cc1570475 0x226e10e877303ce 0x8ea44ec7b30aa1) (w 0x814339484f909e 0x17942f1489f840e 0x9340f4811c8bc7 0xd9c27548a18556)) (q (w 0x22961bb809a9147 0x15da453c1bd0435 0x10041ca45779136 0x22ae22884709153) (w 0x153a456c027072d 0x32c07347e18fc2 0x22c62838468915f 0x71e01481c702b5))) (q (q (w 0x71a043c043010d 0x4bc11441c78256 0x127e24f852a8453 0xbca26ec49b09b9) (w 0xb0416e42f38586 0xb7e16082de85bb 0x6020bec12d02f9 0x4b40bf4181825a)) (q (w 0x136e24d84da82ff 0x131a262c4990989 0x126426444c78932 0x56e095815a8993) (w 0x5720acc12b02b1 0x144c3b9415d8256 0x1dce289851c8a57 0x1f1a459c3b1072d)))) (q (q (q (w 0x126c3ec47c78256 0x12d624a84b48fb3 0x12c2259c4950965 0x4a40b444b1892a) (w 0x59e094816682d3 0x134a0a0c1270281 0x49c0a144d3892e 0x54628981508287)) (q (w 0x206a0e1c28f0385 0x12643fe481b8a2e 0xcf620f833c8933 0xa2f8c2090be1) (w 0x159c001456f8ade 0xe2b680028acf 0x69a2b6c5b1034d 0x16ec0ef41a78b66))) (q (q (w 0x16c62e9825883bf 0xbfa12cc5d504b1 0x17ec17f45b38bf2 0x174e2ff82fe8b77) (w 0xcfa17fc60105fd 0x16c219fc6570c06 0x18f42c345b18c9a 0x77e31e81de8b0f)) (q (w 0x9622c4c5e50b11 0x19142c642598bca 0x15b6322856c8b1b 0x159a2d9c6450b65) (w 0x191c0d345678c8e 0x16ee32385ba834f 0xa2d0c6410b41 0x183c2f440038c62))))) (q (q (q (q (w 0x15be307856e8bab 0x5a2e9c60f0ba5 0xc1c00b45e58e22 0xb061608016860f) (w 0x5a2f4c699002d 0xc0c00b42c38586 0xc3618680168607 0x5a2fcc6c7002d)) (q (w 0x1c2400b45fb8e1a 0x180638b80168bff 0x5a301c713002d 0x1c3c00b460f8e16) (w 0x5e36f80168c63 0xc3a00ac015061d 0x2c187463d8d36 0x46008830e8017))) (q (q (w 0x1792187c6b50c79 0x4942f445e58d6a 0x17e634885f88bd3 0x17fa2fdc6ab0bf5) (w 0x1b0430045ff8d3e 0x180e35c86028c03 0x18c2307c6a30c1d 0x1a5400b46318d5e)) (q (w 0x18f640d824c802f 0x8ba320c1390465 0x9ec34646458272 0x940ad464784f2) (w 0x1912326c23b109e 0x5438a46578b7e 0x1a363b2800b0022 0x1a4606780c50e29)))) (q (q (q (w 0x194c34cc5c5045d 0x1a6e09c84a30a62 0x5c435ac51708ed 0x197c2e882448d8f) (w 0x87c25d82968dbf 0x224411f823b08ca 0x8ea384c48b029a 0x228a385c14d0442)) (q (w 0x15a2386c20b0946 0x1c3e1cf838905ca 0x1c4613d82810cf9 0x1c4e0f181ed0121) (w 0x177c31d836309d5 0x1c5e10384a3057e 0x1ff611f81c70211 0x1fe61c283830ff1))) (q (q (w 0xbea40dc36305f5 0x4cc22c48419082 0x8c2451c77b047e 0x105c2a748b58b7e) (w 0xd741b082fe916f 0xd86284854486bb 0x152627485490881 0x139e24a849709cd)) (q (w 0x22e609481270311 0x203e292842d101d 0x88445dc0d7014d 0x18fc2a448bd81e2) (w 0x18ac25a45498c3a 0x1e7c21e44b58ba6 0xf5c20b88b70f3f 0x230620b843c917f)))))))) (q (q (q (q (q (q (q (w 0x150a195c32b0989 0xf6c46048c38a4e 0x231601682de9183 0x10b434648c7864e) (w 0x178c15f48c9885e 0x1ec03780909197 0x49c22b86a8919b 0x23463c6854e919f)) (q (w 0x234e24a85310ecd 0x1a3246ac42f074d 0x7642a648d7881a 0x7642a848d983ae) (w 0x18a425941d783ae 0x18e20ecc4950b66 0xb442ba46398556 0x9cc29942d1895a))) (q (q (w 0x23761ac85fc91b7 0x8f611e85090a85 0x153a46fc4970a95 0xcd42a548e1853a) (w 0x115a19ac41d0882 0xa7415c48e3892a 0x239e01682c091cb 0x2c00a80110bf5)) (q (w 0x23ae14c854e91d3 0x15d2473c12b11cd 0x134a189c313062e 0xdbc04b43178c5e) (w 0x18ac258462f8102 0x18cc26948ed8ba6 0x239613988e48c67 0x23be0fb81ff088d)))) (q (q (q (w 0x23c626b817708e5 0x5400580110c1d 0x178c47248f38e66 0x23d646885d891cb) (w 0x23de15e87e90319 0x1eea47cc8f50571 0x1e342a848e191c2 0x227644e82bc91f7)) (q (w 0x23f620883fd0d19 0x152a47fc5270a89 0xc9416f49018996 0x1c481c395072e) (w 0x2041b78092800f 0x1e7e3cf854e920b 0x116a483c4d708f1 0x116e09b827f095e))) (q (q (w 0xc94484c00b05bd 0x1f9a485c395072e 0x174a3f3c3eb0502 0x17f2486c41d082e) (w 0xad2487c41d082e 0x23ec30842b58fd2 0xebe1d783948fd3 0x8da47dc3eb0879)) (q (w 0x15d2488c12f0256 0x1df412249138946 0x210c15f49158bb2 0xafa48bc27f0956) (w 0x7ac0be49198f36 0x42248dc47708e2 0xaac42e491d80e2 0x247e146823890bb))))) (q (q (q (q (w 0x1de2490c55f0a3d 0x12b422a477987c6 0xc9c16f44ad8592 0x26401180969247) (w 0x249e18e868c924b 0x24a628883b70a3d 0x1d2495c3650881 0x1d604b80990046)) (q (w 0x144c496c5550a3d 0x10041cd492f877e 0x24ce25b853e9263 0x225249ac64d01d9) (w 0x3343d748958a2e 0xfc44247af876a 0x24de4038658910b 0x24e61f582830a9e))) (q (q (w 0x148249dc06101d9 0x154c28f493d8906 0x250606983aa927f 0x250e1058369108d) (w 0xeac1d4834905e5 0x32407549458a22 0x2114221494780b6 0x184074494989d2)) (q (w 0xb422f815a9297 0x39c01e80ec929b 0x254606680e6929f 0x119229bc7810a6d) (w 0x14723c0c4bb02a6 0x11ca4a9c50f0906 0x5424aac471012a 0x114423249578556)))) (q (q (q (w 0x256e244851c92b3 0x118a4aec06101c5 0x2424afc47f08a2 0x25860be807f03c2) (w 0x25524adc55312b5 0x258e287847f08a2 0x2596287847f0a39 0x1334171833d067d)) (q (w 0x1e644ad433d8f1a 0x213c4a6433f896e 0x253609482428f33 0x1a6a4b3c4510a19) (w 0x194076469b84f6 0x8e411088e692d3 0x25b61cc896b847e 0xe524b7c4cb12c5))) (q (q (w 0x53411f49718776 0x11341a3811c92e7 0x25de058823092eb 0xeaa4bcc3651081) (w 0x7240ac497b8a2a 0x25f623083988393 0x15124bfc2d90731 0x17141184981881e)) (q (w 0x261601380ec9307 0x261e084802301c9 0x26261d483490755 0x39a125c5110495) (w 0xdd427f498b876e 0x263e20583ae931b 0xe5a4c8c06701c5 0x11624c9c395064a)))))) (q (q (q (q (q (w 0x8e24cac5c30a6a 0x245415c499784da 0x266e10282bc9333 0x15324cec5f305ed) (w 0x11fc306499f8542 0x26861ff839a8c1b 0xe961d280490751 0x3441d3804101d5)) (q (w 0x1ff614887fc9347 0x11924d2c5111111 0xa8412249a7896e 0xbae17583ac9353) (w 0x11224d5c3b10f85 0x114423349ad86e2 0x26c618e8392935f 0x14824d9c1cd098d))) (q (q (w 0x1fcc2ee49b5890e 0x26e613d822e936f 0x14444ddc4871111 0x1e863d08550937b) (w 0x26fe1ba80710135 0x3924e0c1210571 0x48441349c3819a 0x271e1d88394938b)) (q (w 0x118a4e4c22504a5 0x14820e4c4670392 0xef428f49cb8a26 0xbce02582f2939b) (w 0xea41d5834908d6 0xedc1cb446b8a42 0x27461df88ae939f 0x94a4e9c205031d)))) (q (q (q (w 0x9c07449d582e2 0x2766289887693af 0x3b24edc5190751 0x16840b449dd877a) (w 0x2c00a85fe8b43 0xea24efc7230022 0x1c408249e18a2a 0x122444449e3880e)) (q (w 0x10dc2e548898a32 0x1f8e15087d70fc6 0x8da4f2c1e509b5 0x66a4f3c14d043e) (w 0x93a4f4c16f041e 0xf1417f49eb8a2e 0xa9c3dd49ed8636 0xb40ac42a5854a))) (q (q (w 0x27c622886c693df 0x27ce0da881111fd 0x27d605680b30ae5 0x6d24fbc3e3100d) (w 0x15cc4f649f984b6 0x14cc1188531003e 0xf0407349ed845e 0x27c624089f08783)) (q (w 0x1ab24fdc41b0a9d 0x143c35649fd88fe 0x2806165845893ff 0x1a724dcc1271371) (w 0xef4501c6a10702 0x281e0738a05876e 0x81c33080670d1d 0xefc07346618416))))) (q (q (q (q (w 0x1df42ec82b69413 0x4a43f282a11417 0x32c40e8696941b 0x1a3c2b28186903b) (w 0x17a412380650b9a 0x4a406580c30d2e 0xf402780b9024e 0x1a8420d881c8bd3)) (q (w 0x1adc2ac86a5019a 0x17a609485e90cc2 0x91c2e8865f05e1 0xefc07646618252) (w 0x1a5c35086610d4a 0x17a405c80cb019a 0x81c45c45e9940e 0xa0441446618b5e))) (q (q (w 0xaac400481d87d6 0x49610e81250d66 0x49609280cb0a55 0x128c45c884d119d) (w 0x11fc34786a9040e 0x1adc35686b3890e 0xefc32d851f0ab2 0x200609286bf0a26)) (q (w 0x1a74426c3bd072d 0x1dec22c82c50596 0xe043504a07824e 0x21dc1db8a02941f) (w 0x2482501c5130a42 0x1ab45018483140a 0x49628981251002 0x2172400c0df04a5)))) (q (q (q (w 0xddc04c485d8a2e 0x49609286ba9243 0x24b2501c5551251 0x1aea502c6bb13fe) (w 0x1472502ca05077e 0x121c3564a1193fe 0x1ab250aca111427 0x286635b8a178906)) (q (w 0x17342b288b9040e 0x28465088a150d1e 0x284450ac1290fc9 0x1a82508c1250d2e) (w 0x284435d4a1b9252 0xa842e6894c9423 0x81c4dd868e943b 0x106c350836309d2))) (q (q (w 0x1f942e8865f0aa2 0x1a940948a1d0c76 0x154c35b850f140a 0x49434b8a110542) (w 0x174c2eb82848d43 0x197c15e88b70242 0x28343be85d10bb2 0x6940d081290fca)) (q (w 0x1a94296822b0d62 0x49434b82a1140a 0x133446784e3094a 0x1aa450885530d6e) (w 0x1a9435084cb12c6 0x17444a641a1940a 0x1a5c15081a10c4e 0x68635686bb024a))))))) (q (q (q (q (q (q (w 0x69624186b30d6d 0xb72142c36309d1 0x281c35445d7864e 0x147c290855f0912) (w 0xedc21981a10a22 0x49434b87e50b92 0x69435641258252 0x49435283b30a42)) (q (w 0x49628881a10d7e 0x128c22b86610c4d 0x28640d086bf024e 0x1a3a0d0c9fd0d52) (w 0x8ea0d0c1a11426 0x115e43b81a58a0a 0x283a330c41b0a95 0x27fc43b4125824a))) (q (q (w 0x1aec0d081250d3a 0x6861b28442824b 0x215a350c16f120d 0x1ace23986b18696) (w 0x49434985bf1371 0x1a3c42586a8919f 0x21dc356847f090e 0x494349812913fe)) (q (w 0x1a7435d88cf0b4e 0x143c2418876920f 0x241c35b86ad1373 0x1722356c69d0d76) (w 0x1472467ca15119e 0x233c34b851313fa 0x285c28e49078d76 0x241c35487790d6e)))) (q (q (q (w 0x49c28f83bf0d4a 0x1a5c35d85130d5a 0x1a9635d85e9119e 0x131619681cf0989) (w 0x253445c82af045d 0xabe2e885af0b8a 0x9e42a1840f0ced 0x17242df822f04da)) (q (w 0x140428986970fca 0x49434981270252 0x1a9435f83810d3a 0x17a41c0869d08de) (w 0x169a33bca130253 0x17a428f46a58f5a 0x144c1c0869d077a 0x4a64fe81288d5b))) (q (q (w 0x4943498127055d 0x19dc34786ad0d2e 0x16f43be87e4824b 0xb141cb42af845e) (w 0xef4092862708b2 0x4961c0869d024e 0x49609281290d51 0x1aea093c343089d)) (q (w 0x14ca092ca1b024a 0x17a409241298ca6 0x17a62a482bc824b 0x189e2b285c3045d) (w 0x1aea33bc02d05b9 0x143c4aa4125824a 0x1a4e18f89b08d1f 0xcfa34bc50f12cd))))) (q (q (q (q (w 0x12144f4433f8aa6 0x1a8624286a08d3b 0x2502354c3f90729 0x344a246ad8a32) (w 0x12d624a84b48d6f 0x245a35dc1210fcd 0x107c19e46bf8406 0xdfc180837c867b)) (q (w 0x11d4281847886fb 0xcf61ad833c86ff 0x107e1eb83e105fd 0x103c2a3897d0479) (w 0x231c1cc44758522 0x103c148823d0a8e 0x151c2628108847b 0x131609f823288f3))) (q (q (w 0x1eb629283fd0f81 0x14141cb87990475 0x19da3ccc3bd0a3e 0x118c2328677864a) (w 0x8ca3e0c4b7067e 0x117c16f47e7932a 0x128c29b445f805a 0x1d34474453786c6)) (q (w 0x12fc14785469173 0xb242528454851f 0x158c2c580b48593 0x31c07340b5824a) (w 0x11540dd84b2918f 0x9ec3f144b388b2 0x49e093844a8fc7 0xada467c27f0a65)))) (q (q (q (w 0x2732474c2a1122a 0x72c4fc49078abe 0x45c082810703da 0xdc06041cb8232) (w 0x27820f6c2450486 0x178c15b40d781ae 0xc5421e49158ca6 0x154c28d43158882)) (q (w 0x49441c49178a22 0x158e09285629073 0x159a001c1250005 0x4943fc4567824a) (w 0x15ce09285728ff3 0x15ba2b4c1250ad1 0x494223456f824a 0x16e609285b8888f))) (q (q (w 0x15b22dac1250b69 0x4940d3456d824a 0x1c3e092870e834f 0x1eea470c12511c1) (w 0x49447747bb824a 0xa9609282a491df 0x27d24a0c12513d9 0x12344e54125824a)) (q (w 0x2536288893e928b 0x25561de83b10e6d 0x1c624b3c50f0df9 0xef4392497d876e) (w 0x15bc2d18166932b 0x25f64aa897c8b47 0x13ea4d8c78704a5 0x15bc2ce44dd89ba)))))) (q (q (q (q (q (w 0xd8c3e641438286 0x26ee20d85508b3b 0x23ba4f4c57305fd 0x27b615c82bf0536) (w 0x14fa47dc12111f5 0x734084453f8a12 0x4b441f41cd839e 0x34c4ed41cf86fe)) (q (w 0x8c400f8142907f 0x159c05f4143845e 0x27a616389e8817f 0x20f24eac51713a9) (w 0x2e4073483d82be 0x27e6020885693eb 0x11c24fec139031d 0x1eea4ffc4730096))) (q (q (w 0x189c0c74a058956 0xb8442946278272 0x214e28b847b04ae 0x27be23289ef08c5) (w 0x281e02480450239 0x2122402c0471009 0x7c0a04a0d85c2 0x9bc13b85b88283)) (q (w 0x28463d582b6941f 0x2642509c0cb04a5 0xedc4e54a158186 0x286611682be942f) (w 0x127424d868f0ead 0x287628787569437 0x286c3a083bf0a42 0xd8c20d843a9437)))) (q (q (q (w 0x288603380ec943f 0x286c36a84870ead 0x286c24187568dab 0x177c2f447618ec2) (w 0x1bb22f4c5650b5e 0x934295815f1096 0xa6415087010196 0xe9a376c7610daa)) (q (w 0xedc06685a9141a 0x106c2ee87330fe6 0x1bb43e282bd082a 0x60c3a684910a1e) (w 0x81c1b185e909be 0x11fc50d87610daa 0x1eea2d4ca1b0eae 0x5f22f4c4a7094a))) (q (q (w 0x251c42b847b115e 0x127418581b30936 0xef41c087228367 0x1b540c187330366) (w 0x143c2d481230ce2 0x126e1db89508617 0x60c50d830b0921 0x126c3b084df0daa)) (q (w 0x127623f87568617 0x1ec2185ca1b0616 0x22b42f245a98dbe 0x1796003894f01da) (w 0xb2c2f881b30ce1 0x128c0c185e50e46 0xefc496874d0ed2 0x1b543b0830b0e82))))) (q (q (q (q (w 0x25420d9c757073a 0x1ccc1858741077e 0x39a0d9ca1d0366 0x12740d9430b81a6) (w 0x245441741b39436 0x15b62b68628893b 0x63a2f2c56f11dd 0x21d22f8c13703fe)) (q (w 0x116206ac22501aa 0x1532169c13b05a6 0x58c2b44629853a 0x81c27546718b6a) (w 0x1b7e10382b68dab 0x167a376c3e10885 0x1c8e0b38701834e 0x1cce151829d088d))) (q (q (w 0x1d923a0c0270735 0x19407141b38366 0x1d5e09084428e9b 0x90a3b0c0bd0ad1) (w 0x164a0c2c2b7030a 0x15ba001c1ed0006 0xb341c7459382c6 0x1da616588a28ecb)) (q (w 0x15a2451c1231335 0x2f42b949158166 0x12be25785309337 0x218a506c4e50ebd) (w 0x9fc2574a1b892a 0x16862d085b4895f 0x63a50ec17b08ed 0x8d2511c01b003e)))) (q (q (q (w 0x13209ac13504ee 0xf742fe4a2580f6 0x9d411743dd87da 0x2fe04f80be84eb) (w 0xd7417f831909d5 0xd7623e84628633 0x562513c0bb0489 0xccc17a4a298986)) (q (w 0xd76228835c8667 0x18f20dac1b30369 0x6cc2bb463d8366 0x20460d988108aef) (w 0x1fea146c1b30519 0x6cc30d47fb8366 0x1f1e0d987c68c37 0x2a144c1b30511))) (q (q (w 0x6cc008400b8366 0x560d980148023 0x2422485c1b31215 0x6cc48f49098366) (w 0x27ce0d989f2923f 0x73a0e5c1b30395 0x30c30041b38366 0x5a300c0e7039f)) (q (w 0x135c31c4a2b8016 0x2232516c1770422 0xcca517c21d0c9a 0x445154333866e) (w 0x12ec2324337802a 0x8ea515c48b0292 0x26ba518c12f0256 0x6e415b49af8902))))))))) (q (q (q (q (q (q (q (q (w 0x111a0dcc22f0286 0x26ba519c26f04ee 0x83404849af829a 0x414084810b1022) (w 0x1fc0484a3580da 0x83c10a81b4946f 0x1bc07981b49473 0x28ee4088109020e)) (q (w 0x28f615582a90369 0x20ca51fc1cd0a89 0x3c40e548338246 0x9dc09e822e9483) (w 0x204443d81b4827b 0x275428586c690f7 0x17c06480e29487 0x29060618a40948b))) (q (q (w 0x1532166c2cd13d1 0x4c52049e9899e 0x28f42e081b49483 0x291e46c82b68b83) (w 0xaac51e8811147d 0x28fe283850b04ae 0x292609789d50d5d 0x15da521c4851485)) (q (w 0x1acc23b4a4b8196 0x1f6423946b3890e 0x13a642284e8949b 0x15da527c4870dd1) (w 0x8740658253025a 0x66a529c51314a3 0x6d410a8a5593f2 0x1b1c0f787d90696)))) (q (q (q (w 0x142c12684870f0e 0x295e28982530446 0x1ba252cc4870149 0x20ba4b7c54b12de) (w 0x32438a4a5b8f2a 0x135c2394a5d8186 0x29861fb868c94bf 0x298e1b683730d19)) (q (w 0x1a320d0c1230341 0x1744664a658856 0x299e148823e919b 0x472534c4c30369) (w 0x21440da4a6b83c6 0x78414489e7111e 0x1482447c199033a 0x156429149e7891e))) (q (q (w 0x29143004a6d891e 0x29be06185fa8c03 0x119c2328327098d 0x175e2eb846494e3) (w 0x24b2539c28d047d 0x178c31f492d877e 0x29de0f2819a94eb 0x1f260a687c9111d)) (q (w 0x223e0b7820d0329 0x26d253cc15f0331 0x74c0da49b58a1e 0x29f6151854e94f7) (w 0x8fc10f81450369 0x2a061468a7f8472 0x2812466c2131199 0x30c00b4a058952))))) (q (q (q (q (w 0x29e60998a789507 0x2a161fb84070029 0x2a1e1df879d0dd1 0x205a53aca750579) (w 0x1fea1a9c34f06a6 0xefc5364a8985ba 0x29862038a6094db 0x1e1c1a58a3914a9)) (q (w 0x5c44ea8a430446 0x290e1518a469473 0x1802301c0c30c05 0x73a300c3bf12d2) (w 0x5c452b41cf8192 0x138e2718862948f 0x6e62f185c50371 0x1d7252ac1710d65))) (q (q (w 0x48c4a14a8b8f3a 0xc9c03284989287 0x6060f081808933 0xbc22b6c56d0961) (w 0x95a3c7c5330f1e 0xdc42274a8d8556 0x36c2898a54951f 0x1dce246877281b7)) (q (w 0x65252ac0f50209 0x1aca0cac12b025a 0x82c15e46b38a1e 0x15f415b4a918246) (w 0x84c10681b48afb 0x48c3d48a909527 0x15bc3994a9586d2 0x2a6642b847a952f)))) (q (q (q (w 0x146a54dc8cb0c7d 0x2114220451b891a 0x143c49644e589ca 0x95612a818e908b) (w 0xd4a022c04510ad 0x1fb43c9435389b2 0x136c0f581ef03e2 0x224e1b28892953b)) (q (w 0x246a54ec3531539 0xf9434546b18d62 0x118c5148466953f 0x2a8602384769453) (w 0x25d2551c6130875 0x12fc0da49758856 0x1b1610886c4897f 0x11924d8c5171361))) (q (q (w 0x2920dec9ef037a 0x392052c4830aa6 0x11f44ac4aa58196 0x2a9e51e863c92b3) (w 0x187e46f861f11c5 0x58442585ab0485 0x176c15b45ab853e 0x1eea555c6571553)) (q (w 0x2abe1988aad83a6 0xaf2534c52714d1 0x17640c380770112 0x17343be856503be) (w 0x161426781610fca 0x81c2b785691466 0x22611680778542 0x151a0c3c0050d61)))))) (q (q (q (q (q (w 0x77e408854314d2 0x1ffa2c2c1771519 0xd6e1ad833d099a 0x206a3ffc1fd1465) (w 0x6c51185ad8b5a 0x2a363d482be94d3 0x1612508ca110469 0x22d42ed45858a2e)) (q (w 0x1440c64ab1856e 0x2ad61508ab09567 0x2a6255bc05b0e29 0x20e042808303e2) (w 0x2262042c3b1107d 0x145c47841f1843a 0x22665188a80907f 0x15da478c91114fd))) (q (q (w 0x125450245779462 0x17a624a85e89223 0x20a3e0c4890f81 0x121451c408383d2) (w 0x20e646f883883d3 0x28d2502c503147d 0xa443df4a358012 0x25b400289229473)) (q (w 0x14242a2839908c2 0xa4411f840f0472 0x10041dc839488c3 0x8f623a823c9247) (w 0xc6223ac3b512a1 0x4c4502431989ce 0x256c28187c089cf 0x151c29384be8f83)))) (q (q (q (w 0x11ca25fc8110a86 0x1f9405c815f153a 0x256e228850f1352 0x17024b6c42514c9) (w 0x1d6a44bca3d112e 0x3d408c485d90ba 0x28fe09c86a4940b 0x16ac42585931465)) (q (w 0x16b62d6818e8b27 0x48c1b4887d1521 0x11663bd845886d3 0x1c1243eca6b102d) (w 0x18ec2e64a2f945e 0x29ae078810294cb 0x16e253fc55310b1 0xb720fec20303fa))) (q (q (w 0x142c1284a81863a 0x230c0da45038a06 0x27e40d948c38512 0x6ce0d884d70d3a) (w 0x50e0d1826f0285 0x26a20d1c0c91505 0xcd43f8469d8172 0xc5446f854f0a96)) (q (w 0x12fa19ac61d0cbe 0x19023f8c40f145a 0x28fc0c748df8b7e 0xce019816893f3) (w 0x28fc26785a11095 0x9bc13b82b10b3a 0x129c3804169840e 0x18ec42586d50066))))) (q (q (q (q (w 0x170c14e82a30aca 0x1440b482351422 0x27e41b182070272 0x5a610381390836) (w 0x21c2158c4e90881 0x237c3a844e98a4a 0x4bc096825290e3 0xae43ff82bc825f)) (q (w 0x4bc55347ff8e66 0x20408e412f8a2e 0x2624fcc42b11bf 0x2846040811d0686) (w 0x29260b88a4914ad 0x295e1fc840b0d19 0x29ea541c1e30369 0x42451980f300e6))) (q (q (w 0x1ce00c856f020e 0x28d2083c2030e65 0x9f42234a3580c6 0x41c15f4a7b84e2) (w 0xb242fe41078572 0x28ca164c70f070e 0x41e3ff8107033e 0xa6423d850b13d5)) (q (w 0x152c2a782e10996 0x145c303878d073e 0x2a661b186d48fff 0x80e13b82031569) (w 0x214a54ec4d908f5 0x23ac28385091202 0xb02429c6070f1a 0xb541878011002a)))) (q (q (q (w 0x24241cc490185b2 0x4b40bb84be9213 0x1c3c19c8316954f 0x187218bc39f0a96) (w 0xc5a046c08d0b12 0x28640c7431794fa 0x106c15085a88673 0x181c3c683168b13)) (q (w 0x178c2d78338862f 0x158c2c580b68673 0x110446088dc816f 0xdc2bd4563862a) (w 0xb961728051073e 0x29a21cfc389016d 0x232c2a440218042 0xe7c2a782790242))) (q (q (w 0x106c303878d05ca 0x1526103802106c6 0x15ee150841b11a1 0x2dc04481210575) (w 0x841ad80bd013e 0x106c10382a10b12 0x584121402186c6 0x81c5464089854e)) (q (w 0x32c4ea42bb86c6 0x232e1dd88ae8b17 0x2346103820b0cc5 0x24a46ec0510add) (w 0xeec07349d580f6 0x22a61dd88a89433 0xb044984a698e8a 0x440058015061e))))))) (q (q (q (q (q (q (w 0x113c09386a906e2 0x1aa62ab83bb0802 0x22ba319c5b90c65 0x11c0724931877a) (w 0x9e43e18684808f 0x11fc4ad4685877a 0x1df42df86450e76 0xa8415b85d90bb6)) (q (w 0xe7434289310df2 0x1d0c4da86cd040e 0x248c37283bd14fe 0xe04393868594d2) (w 0xe04342871b108a 0x9e43b8854292b7 0x1e64291477184da 0x4543f5811c8f33))) (q (q (w 0x259a3f5c07f1422 0x149449949678a26 0x257c26a83911202 0xe4653f84b712c6) (w 0x11ea3ccc3bd0f31 0x24ce26c817905da 0x148a546c3bd0f79 0x8640cd4523877a)) (q (w 0x28a418082dc9573 0x6a410880749453 0x27b40e98a7a9577 0xf6c2e9828f1186) (w 0x10f418a835907aa 0x27b2147c1210882 0xfa4221431594f6 0x7dc15e48c386be)))) (q (q (q (w 0xc5618a829f13db 0x2af6030805b002d 0x1d24e9c05713a5 0xa8c4f640758102) (w 0x2afe10881b493db 0x86a560c4a11531 0x79c2394ac3837e 0x2b1e02d80e2958b)) (q (w 0xb3e02a82cf1035 0x292a4cdc3891335 0x1fc55d4ac98a2e 0x2b2e1ac84409577) (w 0x2b3613e81ff057d 0x153c2a581dd09a5 0x134e05784c483bb 0x28323b0c0bb0ec1))) (q (q (w 0x118a506c495092e 0x2b3e1bc8321063a 0x2a5e1c4813d152d 0x219e238886708e5) (w 0x11a2568c09f016d 0x14e2569c15705b2 0x1d6a56ac2790242 0x15403b4ad78a46)) (q (w 0x2ad456cc18f00ef 0x1a9405e80bb06b6 0x4e42c48021040e 0x1cf43aa87490eb2) (w 0x1d6c2a986d10dd2 0x1bf2352c38115ae 0x1a96352875b13b2 0x16f456bc78d0f61))))) (q (q (q (q (w 0x197c13c869895b7 0x106c3e187b10d12 0x1b4439e87490272 0x1a9424983bd0dd2) (w 0x154c1de87bd0dfa 0x124e35284930922 0x124e24989230eb5 0x14f41ca46a58f32)) (q (w 0xef429087b70e93 0x1ef61ac88e08f6f 0x1eda352c6a50eb5 0x1d6c35285530922) (w 0x95422044938926 0x24cc38a425580ae 0x12f443280731212 0x1494345840f097e))) (q (q (w 0x1dc413c85010a0e 0x1ce35e876304da 0x2ec0398adb045d 0x1ce20d8589017a) (w 0x182225ec6570c25 0x1a6419a46098cae 0x4e425e86999182 0x1dc2352c2790836)) (q (w 0x12f630884bd10a6 0xd9433a82110c71 0x12fc26b84bd0882 0x1a94345840f154e) (w 0x1c1420d84df0d7a 0x1d44378813900e6 0x1a2c3f88674897b 0x1c1425e81210246)))) (q (q (q (w 0x4e424986bd00e6 0x1ce36c87510de2 0xcd225ecad70c21 0x12f414788c10bc6) (w 0x1d8c20d812109be 0xa3e11e868b0d7a 0xcd628b86bd1495 0x1cc36c828f0e0a)) (q (w 0xe242b440738926 0x1fcc2da82e5059e 0x133c13e82710c0e 0xac415d86110c2a) (w 0x106c1b181210882 0x1524438428f840e 0xe0422086130c22 0x8f4378841b06c6))) (q (q (w 0x1d8c3a8828f0d16 0x15ec2a48168897f 0xadc1678a9682d3 0x5a42ec85bd0bda) (w 0x11e4136860905ca 0x103c11e86f1097e 0xe0420d828f0d16 0x1dac10387510ec6)) (q (w 0x158436c874500e6 0x5a65168a3a80e7 0x48c102836504a9 0xcc13b870084ab) (w 0x63c40c82bf053a 0x27b42d78139057a 0xe7c32040338bc6 0x15430e85c504f2)))))) (q (q (q (q (q (w 0x2fc11a42cf80a2 0x1540288317059e 0x171430881390836 0xb8c41c42cf8c3a) (w 0xcc0ff82cf0fee 0x18443c6861d0836 0x1a2c2078168859f 0x1102172c6bd0242)) (q (w 0x20e2167c41b059e 0x1844019878d03fe 0x1af40b4439f8c3a 0xe7c21e83d5097f) (w 0x9041c082cf06b2 0x19d4172876309be 0x1d4420d813904aa 0x1a2c13c86988a93))) (q (q (w 0xb3c1ac839f0a92 0x1d8c1c0824105ca 0x4e412a867509be 0xb7a167c7510836) (w 0x3c41cc810500e2 0x38c030805b0e2a 0x2e456a868b081e 0xb3c38282a10b12)) (q (w 0x124c09c82550cea 0xb3e20d86d90ea2 0xb8c172c78d1071 0x106c22087f70c22) (w 0xb961728610873f 0x15264f68a7b0571 0x176418b899b145d 0x174c17f87330a92)))) (q (q (q (w 0xd641af82e51182 0x106c09d8137073e 0x1d8c3a886d90242 0x23040fb87bc8b6b) (w 0x63c2f888c30882 0x17843c688030f4a 0x17c609085d90bba 0x23042e987330a91)) (q (w 0xe7c1ac835f05ca 0x17c456681210836 0x1b643a887630b6a 0x1c12172c1210836) (w 0xe7e35e82a11592 0x4842a483890add 0x1e943b085628713 0xe242ec85e1062e))) (q (q (w 0x1441cf83350e0a 0x1b643b182e500aa 0x118434581210836 0x137c16786f10926) (w 0x11ba039c74500e6 0x1cc28785530906 0x143c4e642cf8926 0x1912172c49300e6)) (q (w 0x48413c82bf0f56 0x2f405d8ad8866b 0x16240108aab147e 0x81c33f835b0542) (w 0x8620d81390c3e 0xaea1c4c28f0cf9 0x1a1c2a4c12104f2 0x16d614c89ea8ac7))))) (q (q (q (q (w 0x8fc1cb89931189 0x17c61de8749077a 0x1cc17284930d0a 0x18261de87c28927) (w 0x206417a88550509 0xd8c2d385ef0c6e 0xa3c45780208c73 0x106c1de81390c3e)) (q (w 0x180a010c41b0ac6 0x251c07680e700c2 0x954301c6730ac7 0xef4010874f0272) (w 0xe2437740218836 0x182401086e70dd6 0x27d416440218702 0x1dec303833d09a6))) (q (q (w 0x187430986110b8a 0x1b4c1de81210882 0xd8c367839d10de 0x1f0c33d42c98dae) (w 0xef401086c30592 0xb9416784930be2 0x1ce491802180e6 0x8ba010c8a90041)) (q (w 0x167c09f81a704de 0x2f409e81670b46 0x17141218a27048a 0xb2c489413d8ba2) (w 0x59e1e78412827f 0x424081831f088a 0xd8c50641a78136 0xb2c3f342c98ebe)))) (q (q (q (w 0x1dfc50d42cf8272 0xa6420a855085cb 0xbca1c4c24d13b6 0xea41d5842f012a) (w 0xb2431a878d0712 0x125c497894d0e7e 0x2561db80d30a32 0xedc069851908d5)) (q (w 0xe24172865885e7 0xbcc129821d0dd6 0x125c1db80950ece 0x1bfc3b180d30a32) (w 0xb9626a88aa812b 0x1cc2179c5530721 0xa0c4144095812a 0x584338438987d6))) (q (q (w 0xf741ef80b68723 0x1db205bc5690bfa 0x15321e7c7470ab2 0x17143c6865309c6) (w 0xf761188ab50b7a 0x14da209c2070669 0x1f4c42b444587d6 0x11dc12984d50742)) (q (w 0x12c0be446b88e6 0x112a025c47308e2 0x7bc156417d87ea 0x23cc1c089de855b) (w 0x5f6211817c87eb 0x124e20e84cd0aa1 0x1272269c5610a8d 0x217c37b449d8542)))))))) (q (q (q (q (q (q (q (w 0x14de069857689c7 0x119a2b4c9630e39 0x29ac2ff459f88fe 0x184149806f0b47) (w 0x19a4071812f00b6 0x106c14782550d02 0x4e439080e712fa 0x1a6c394892f0e36)) (q (w 0x121c364847f0e3a 0x120c3928a530dc2 0xe1c2fe42558196 0x12a4303833d0e1e) (w 0xd8c50f87830c22 0x144c2af851c851f 0x14b421984df04aa 0x18f40f789b0867b))) (q (q (w 0x1b821c3c1a902ee 0x168a2a4ca530a92 0x4bc037805b00c2 0x168e09180e30cd2) (w 0x187426580330ad1 0x20442d184410562 0x81c1b185490d02 0x291c364833d0e52)) (q (w 0x1a7c390839d0836 0xe1c52986e10482 0x1c62019c2550196 0xce12a8033142e) (w 0xce01989d10e35 0x1c72158c2551395 0x12840c581c512b2 0xae4431804f0b46)))) (q (q (q (w 0x178c2d7877f01c6 0x153c340865f0cb2 0x94c14c815f0d76 0x1b244be841b04a2) (w 0xac41db869f03d2 0x294394827b025e 0xcc39287890e36 0xcf62898a530dc2)) (q (w 0x198432f85c50be9 0x142c34784cb09da 0x144c13d851d067a 0x1b84052872904aa) (w 0x25f43c4871b14a6 0xcc39281e90d92 0x32c15883b70d3e 0x15c15a818e8067))) (q (q (w 0xcc38f418f840a 0x7a613d82b68067 0x137212ac7bf0bfd 0x13ea158c301063a) (w 0x12240e442b58992 0xc3e1fb830e8393 0x1a6c355847f14e1 0x4c409581ab0a5a)) (q (w 0x121c2fc812b8d72 0x2400986af0906 0x28c434a41ab801e 0x18c20d5c9a50356) (w 0x3c00480130f3a 0x18e43bd8812867b 0x19e44d5869f0596 0x121c2fc8207066a))))) (q (q (q (q (w 0x1ae419e85fb0d5e 0x280c49f85210d4e 0x5c1db85110262 0x4c004800f1462) (w 0x215a0d5c1ab0d82 0x120c23b847309aa 0x4c409686af0a1e 0xcd600786bd0356)) (q (w 0x4c4096800f0d65 0x11fc5268792867b 0x1b041c085ff00e6 0x143c19e85f90256) (w 0x28c400b83350d5e 0x4b435e81ab0d46 0x2400981af0262 0x12dc4ac4009801e))) (q (q (w 0x4e203830e801f 0x1082095c90105bd 0x264c16f412d84ce 0x2b405980028263) (w 0x6ae1c281ec8007 0xa120d7c0ad1229 0x4fc551426794ea 0xe6a187c36307c6)) (q (w 0xfcc22543358806 0x108606f8896867b 0x13261da80cd0f95 0xb0c1d583b70e29) (w 0x144438a44dd8012 0x13761ce87d509ba 0x14fc2a385851021 0x11c40f584da8a93)))) (q (q (q (w 0xf8c21d41eb88ee 0x15a61ea839888ef 0xfd400482c11099 0xc1c181830d09ba) (w 0x7143ed43038012 0x21da0e2c1cd08d2 0xcd2186c50f090e 0xc0c38a43358776)) (q (w 0x18402d860e87eb 0x17c032860e88d3 0x264c22f83968b0b 0x11b22d1c23f08bf) (w 0x4c4426446d8246 0x1743e84131877a 0x17c6276895e8b7b 0xb922fac56f0629))) (q (q (w 0xd1c048460785d2 0x9ec29c43478136 0x7a610381e88a73 0xeac1e583491201) (w 0x246a304c51513c2 0xfec005461f9542 0xffc5474631881a 0x18f622886b48c73)) (q (w 0x976082825d0211 0x19c6140811f057d 0x167a211c4230751 0xfec1ca459f88a2) (w 0x19ee1de80e68cf3 0x2dc3d8833b0a99 0x7c05480370f1a 0x209c4cc83f10bb2)))))) (q (q (q (q (q (w 0x1f5c43082b90a72 0x562054c2810542 0x26141cb40b78eee 0x19fe54587528a73) (w 0x1db41e788590eb9 0x19fa1e7c9230866 0x180233fc2071556 0x100c1ca46019246)) (q (w 0x1b6c323867e8d0b 0xa843008685079e 0x1c1a1e7c923077e 0x248c1df83cf115e) (w 0x248c287875c879f 0x28c22f823a8c03 0xe5c073894f0582 0x1bcc30088770a72))) (q (q (w 0x248c36083bf079e 0xf3e06383aa8583 0x2682300c41b1051 0x24dc3d8464785aa) (w 0x1ba234ac7110cff 0x22bc36e46998f12 0x24a416088808d3f 0x1a6634c86ee8d47)) (q (w 0x1ba2352c8571235 0x155435146a78cce 0x24ec33246a38de6 0xefc53686c3040a) (w 0x81c4b486c28d5f 0x1abe1df86af0dde 0x18433283671115 0x128c35783bf01da)))) (q (q (q (w 0x2a1c35183d50dce 0x1ace42186708d5f 0x13aa357c6af0d31 0x8241b3826d14b6) (w 0x18401186650212 0x1b9c1df80ed0946 0x82635786a3150e 0x81c140849d0d3d)) (q (w 0x2a1c35186e7077e 0x1152104c2090cfa 0xd9e2e3864f0c46 0x115637384a3106e) (w 0x1a9c1048a4f0d85 0x82650481a30d32 0xa3a34cc0571081 0x128c3cb428f8836))) (q (q (w 0x68c00c828e8d3f 0x1cc37986eb0172 0x1b941ea83bd136a 0x11fc24186ef0412) (w 0xe5406686e310f2 0xc343744073877a 0x21da0d1c39d1102 0x1ba4147c50f08fe)) (q (w 0xe7444081a30042 0x154c49441a38de6 0xe1c3ec89b08d47 0x14417346a78742) (w 0x1abe1b188491036 0x68e0d1849b0dc5 0x1b92259c77b0965 0x126423346b58412))))) (q (q (q (q (w 0x25ba0a7c14f08ca 0x10ec37386110f1a 0xd8c0d183e3061e 0x1ae6404843a8933) (w 0x126437046bd87c6 0x80610084ea8933 0x1432360c0f30205 0xe5c1e686090146)) (q (w 0x28e2288515072a 0xd721cac5150c0d 0xea21e6c9010972 0x143628883b7019a) (w 0x181e216842f066d 0x27521cac47d0729 0xd4173460980b6 0x10ea173c2f505f6))) (q (q (w 0x25ea21dc41d06b2 0x36412946f385de 0x4aa06cc519044a 0xebc4e789930796) (w 0x144412588ad1312 0x270c06683b10de2 0x374379412b8762 0x1bce02089d48497)) (q (w 0xbaa37fc3fb14a9 0xa8445142eb81ba 0x18742e289768e03 0x1c3e0f784da8e0f) (w 0xae015832905b9 0x96e12d81bf1505 0x3cc12b80870229 0x48440e47118446)))) (q (q (q (w 0xc041a082b48e7f 0x6ce10786a10366 0x8ca15ac0671571 0x170c4d481ed013e) (w 0x2872350c2a10b9a 0x22523a4c51705de 0xfd23b0c21d019e 0x15da3b0c76103e2)) (q (w 0x1d863b08517018a 0x1d9e36483810d95 0x1dc639383810e6d 0xcb6196832912bd) (w 0x19c23bbc2230f8d 0xc142184671840a 0x19dc00747838602 0xa3233bc4b706ba))) (q (q (w 0x25cc384847302de 0x1214228814d034a 0x1dd452282548e13 0x1dd60648ac684ab) (w 0xffe1f983ff0d19 0xadc3c4c79b0a65 0x14323c9c2a10502 0x11f4172450d885a)) (q (w 0xad624782b485cb 0xac2319c4970c65 0xb2c22c42b1864e 0x1ace14086b288b3) (w 0x98a235c51708d5 0x78402542638246 0xfd20f0c4fb08e6 0x5342eb47978016))))))) (q (q (q (q (q (q (w 0x6722ebc451135e 0x1c24232802709e2 0x11444d7814d0bae 0x1e6e1c0871c8e13) (w 0xd7c37647ab8e5a 0x53454081e08ddb 0x2564228851502ae 0x6d20f0c47d06ba)) (q (w 0x1ede28582231456 0x1ca219ec4250679 0x33439c82c10702 0x127e24f86968583) (w 0xf4a160c2c11411 0x6121e9c0f507ee 0x5420c2c5d10bc6 0x5c42354151844a))) (q (q (w 0x215c02487ec88d7 0x1f641a5808303de 0x20e2d58a328093 0x85c037803f0121) (w 0x255c51e817f0086 0x142c228850304a6 0x221415840438a26 0x2284520809b11ce)) (q (w 0x1e0c18e81bd08ca 0xac16e8327064a 0x257428980430392 0x3b445681ce8087) (w 0x1e7409841c981ce 0xac61f98970839f 0x7260e483bd0edd 0xb321f9c5e31145)))) (q (q (q (w 0x140e1c78383070a 0xe0439c898b0edd 0x1ce406681c90e52 0x7260e487290702) (w 0x187402885e30be9 0x1fe22fac4431082 0x7b2169c4ad05a6 0xe1417f82a50b2e)) (q (w 0xb2c34c42a58706 0x12b6091872d06ca 0x1b8234cc41b14f9 0x68c37847838256) (w 0x1b84039867a8f7b 0x18da039c6e90de2 0x1ef425184eb027e 0x4fc1b186b4827f))) (q (q (w 0x1ce3788073040e 0xe6a09fc3e30f05 0x85c55f42d785ae 0xfbe1f787928d6b) (w 0x137c22a855f0a35 0x1b940d183e30a5a 0x279c37744558412 0x4ac370851108aa)) (q (w 0x1b9409f81a288ab 0x2af4072413f8412 0x1c0433283cf019a 0x1b943d8865f0bc6) (w 0x115436185110412 0x1ab436e451b882a 0x14405a451b8a36 0x20d409d82f7070a))))) (q (q (q (q (w 0x185430284590fe6 0x20dc21e873f0c26 0x68c09f82090dca 0x105422a86c308a6) (w 0x4ac370851b05c2 0x201c1368102816b 0xbdc00b85ef01e2 0x68c072804f00c2)) (q (w 0x1c441b86f305c2 0xcdc332867d06ea 0x2d428681230242 0x1b9422980730dde) (w 0x1154361813f0412 0x1b8428d83a30692 0xc4415240178256 0x1e9430388cf0876))) (q (q (w 0x196432e85d10efe 0x222436e87b10cbe 0x1b9437584990dde 0x105409f839d0412) (w 0x1b9c0d1812b0dc2 0x178c3804017802e 0x14441d440738cbe 0x24a00bc0cd002e)) (q (w 0xfcc30e40938652 0x1eec472865e816b 0x2464257412b91c2 0x1a6209fc27f03fe) (w 0x1112152c9ed0f66 0xa52188c1210502 0xa56090828107d6 0x241a039c07305e1)))) (q (q (q (w 0x1ba4194c50f1372 0x1b8410481a30a5a 0x5e00b86e30702 0x182a0d1c2a11381) (w 0x5c1db86e3077a 0x82630986ec802f 0x4ac1ac82e30fed 0x82616882088257)) (q (w 0x24aa168c06f10d5 0x12ac10042e38246 0x5e00b86f08403 0x4e4350863b1531) (w 0x81c5558a330ae2 0xcde2d587310542 0x1714122809f0c81 0x17a445b865f0ba2))) (q (q (w 0x9bc2c98285099a 0x81c2d582a11556 0x7b43d184c48747 0x18ec1d180011446) (w 0x15c409c86a10aca 0xa841038aab1466 0xcde19b85ab0e62 0x19ac1d1c46901c5)) (q (w 0x16c4138806b0116 0x1e404e80010142 0x17a431484e103da 0x9140b181610172) (w 0x1df42ed84a70fca 0x163c2c185df0b0e 0x22dc2d985810b76 0x17643c684930e62)))))) (q (q (q (q (q (w 0x12941508207057a 0xcec1e387ba8003 0x1e34252854f0a9a 0x1ae25387310bb2) (w 0x1e625287310259 0x9c42a384090d05 0x1e41e485b104da 0x1ac31487b1099a)) (q (w 0x10cc3f281610aaa 0x176c25187390942 0x1cdc2ec878d0efa 0x1ae1508207057a) (w 0x603580010e55 0x7b405c809d0745 0x1aba035c77d048a 0x17b423087190596))) (q (q (w 0x128c39c872b00d6 0x1cc42dd858f0bce 0x48c33584a50542 0xcdc00b81210d06) (w 0xe8a035c72b0002 0x174412280b91472 0x124c03540798cbe 0x1ce41508079116e)) (q (w 0x19ac09086830946 0x419b80170246 0x11f43c040018e56 0x155c202406b88a2) (w 0x22e09182b880f3 0x22e2050c0c914dd 0x45a096c42f085a 0x23c1aa43a38142)))) (q (q (q (w 0xfec27e408f8082 0x1b4098875086ab 0x4b4396879b0753 0x404135412d80e2) (w 0x17ec29480f7044e 0x1fc03d88b9036a 0x1c403786ab0102 0x188207bc12d00da)) (q (w 0x47407885fb01ba 0x1c7403680f70236 0x13206ec12d0752 0x23c04c83410142) (w 0x6d415681e703c6 0x205a026c6ab147a 0x28f402681b10142 0x3d41d1404d8d56))) (q (q (w 0x1b4038804d1172 0x13603780dd025a 0x1342fd80f10745 0x29a026c12d00da) (w 0x4340da85fb04c2 0x134088807f00f6 0x1aac037806d01ba 0x1eec4f488ec809b)) (q (w 0x23e2a7854d0676 0x22ec3c689fb0e59 0xa64299878b0c92 0x17140c2822e81bb) (w 0x1d4c06e873a81ef 0x9b440883d5150a 0x20403f8103020a 0x376078804d0d56))))) (q (q (q (q (w 0x25c18f83431171 0x40c082825b0796 0x13406e81170d56 0x19fa04bc0a101e2) (w 0x5443a840dd882a 0x9b41ea80dd0df6 0x1fc40887530232 0x41435580f1022a)) (q (w 0x25c078804d0142 0x25e02680f10206 0xfd2050c0e11159 0x13c40de40dd8186) (w 0x40621283d281c3 0x452086c96b072d 0x932088c11906a2 0x7ca01ec03f007a))) (q (q (w 0xcfa01fc17500fa 0xedc271407d8cee 0x4b63ce828f0237 0xb74232815713dd) (w 0x215c18087fb098e 0x11cc23881a902f2 0x175a025c4510096 0xedc3ce415188fe)) (q (w 0x1f6179807c82eb 0x272c4ec83b7110d 0x6163db846a82f3 0x6120bcc47f02f1) (w 0x20fc3b984f5032a 0xca0c2c45108fe 0x19643304195877a 0x11fc34784cb13ee)))) (q (q (q (w 0x1d8400b827b08a2 0xb408580b6837b 0x11944f788690086 0x13b4279866b08c6) (w 0x259434186cb04c6 0xf8c16d81bd076e 0x38400481950716 0x11fc3478433030a)) (q (w 0x5c0bc827b08a2 0x10e23f89cb0ec2 0x259205bc47f1395 0x10e02184330abe) (w 0x2da06dc0db1491 0x1a9c06d40e1876e 0x11440b8894513e2 0x554514417988fe))) (q (q (w 0x4bc1c3885109b6 0x1a3c3b081790196 0x4b4021847f08a2 0x1f4096847f13b2) (w 0x4b2021c12d0086 0xb043a3407d81c2 0x4be1c0872a81c3 0xefc0aac9d90066)) (q (w 0x10c23f807d016e 0xe8406d4043825a 0x93c126850b0d8e 0x121c4e581710a1e) (w 0x1b1c285858a80fb 0x1f424381ef0fb2 0x1f406589b080fb 0x46a03ec48702e2)))))))))) (q (q (q (q (q (w 0x1f4243850f10ee 0xce42fb407d936a 0x2de02b81231126 0x46e1c0849b0ded) (w 0x10c48189d7139d 0x240a096c0cd077a 0x10c1de81798a72 0x46e08d86f5030b)) (q (w 0x8e4099826d0f71 0x65610e8033101a 0x46a0dec27f0b71 0x1a0a0f1c3bf115e) (w 0x22ba0f7c6810702 0x143c52842278772 0xe040108724849f 0x19cc1de856284c3))) (q (q (w 0x8bc2df85db08da 0x9ae3b686d704f6 0x98436b874f0272 0xb061c08724851f) (w 0x93c00b8743051e 0x10c03e811b03c6 0x170c29a8a00851f 0xbce1db830a85b7)) (q (w 0xa3c39a830b8236 0x844be88ae851f 0x1f40f183290066 0xc7e08d80330086) (w 0x253c062806107e9 0xce61de867b01da 0x223204bc09707e9 0xb2c10385ad009e)))) (q (q (q (w 0xc2c18f86210272 0xc7e021811b051e 0xcfe36580210ecd 0x23440918a9b0e19) (w 0x46c13d83390cc6 0xa3c185833f0db6 0x1f4021831f0d9e 0xce41c086c88673)) (q (w 0xc2c03e831f0d96 0x93e1278016863f 0x93a19cc3630529 0x652127c11b063e) (w 0x656296873b0652 0x1d1c1c080210e35 0x143c29b872b032a 0xe04179872a832b))) (q (q (w 0x8434d80e085e7 0x5c366812d0e56 0xbcc38d873b032a 0x10c03e811b051e) (w 0x285a03ec24f03c6 0x55403e86f90906 0x4b637c807d0906 0x55620383f70015)) (q (w 0x204a096c1e30259 0xb4a0cac64f0c46 0x17cc29a82fb00a2 0x1e1409541e38596) (w 0x4ae09f841b054a 0x198436586450e59 0x194c32485c50f1a 0x4fe13d83e30a66))))) (q (q (q (q (w 0x14ca127c95300f9 0xba41bf4195832a 0x132c09f428f89aa 0x87434780db002e) (w 0x1f424180430a16 0x65206dc12d0236 0x143c528801704f6 0x1b2c165812d07c6)) (q (w 0x284c185811b02e2 0xc2c06d811b0a1e 0x10e021830b0e5a 0x1f402189b90065) (w 0xc2c39c40438236 0x10c03e824f0aa6 0x6141c080328087 0x17d2021c0430236))) (q (q (w 0xf94420838500aa 0xb5a02ac3630242 0x39a03ec00b0c62 0x53c0a840db81ba) (w 0x1c9208dc48708a2 0xf6435c412d90ee 0xadc0ea813c827f 0x82c5108668827b)) (q (w 0x1c74021812d093a 0x143c13d88770f3a 0x26f438c414f890e 0x546243850f10ee) (w 0xad42f1808b0cd1 0x1f8c178815f0cbe 0xa8413d85590e36 0x157c1df814e8117)))) (q (q (w 0x14b402181510116 0x2964243850f10ee 0x147429686188117 0x53e243850f0cb6) (w 0x22640d484d70365 0x4b420d873f0d02 0x25f41ce852d029e 0x5c32d871b136a)) (w 0x53e243850f0116 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,554661819300654854364505497641),(1,767548819398283230912360652806),(3,125358822826131),(4,163),(5,119860593524869),(7,1139543212379906212),(8,119860593524871),(9,1013431426018992285),(10,119860593524883),(11,1474612),(16,1139536064345866327),(21,14228693133),(25,136903426236500),(30,104465886683271),(31,71938096854073946101915783),(33,16711999542),(34,117661570228367),(35,118758464094343),(36,609139043696168096007787823303),(37,343045504485543991795495103969040855908520),(38,1026907036435193956),(42,279806488991766923455397961757),(53,1085494519158710445),(57,436896996302069777),(58,62871780490838325389918353),(59,153825243701387330015069966704472743813126),(60,76473450434700799750308045),(62,8043753310768690602117),(65,1000289707808156016120263254057),(66,122060220833975),(67,113260906021007),(68,170427993677865),(69,9187518973138401132597),(70,106690655276233193636855816),(71,7748150371563726288815945106800684),(73,7674768880898411708552),(74,7181353014),(75,8412422442476639387748),(80,117108122919045),(81,69823915677937673894011027),(82,139104932995303),(84,4612163430228015972381),(90,1589823998936817681),(91,29318960121565953266982929),(95,243207025671061508),(106,12282208403),(107,1040453574210543763),(108,118209782268051),(109,14496612484),(110,10134536324),(112,138555176222816),(123,15975159623998408925225),(128,137454054760605),(131,14906410425567597207584),(134,972894630118334598),(136,113812205420694),(141,623997044287580282018101371049),(146,1842018980395655174),(147,1153045214430691535),(148,237502900961340),(149,2535563674273743322603169310310408),(150,9187586566172655353940),(151,123159664394325),(152,136904500224132),(154,1387137825308483604),(158,589422230777082323524917927237714318786599),(159,4612122919274396909628),(160,10773132750418941878293),(161,93090977724882706120196102),(167,75264155693709994553745492),(170,1013431426018943109),(172,810742502202318980),(173,1026915284316102788),(174,1026919682631049348),(179,9298167940976408625307),(180,626470506182420855094754123921),(186,136904701681879),(188,15302590677),(190,9445872500154771898583),(191,1035923583082487942),(192,1035927981732978822),(195,4990064567963310287404147288637573),(197,10920927384338228887560),(199,2287666503660031180817),(208,193520556802065),(209,1441205211099488285),(210,16577372324),(211,5111704550177276009940930406744200),(213,11438233373681035755575),(215,1787975784867209222),(218,102266259734690),(220,1072086299454296194049378500614),(222,15089999660526044921902),(225,1153060604975915181),(226,8449626720234194182301),(227,125355601207437),(228,2064508),(229,8191345249716041629846),(230,130306893258909),(231,1121523315305521284),(235,210013029539887),(236,37480832969667857997201452),(238,1720576275800375374),(239,77380587539282836839481501),(240,4888650045273899197649841059971253),(241,1052286816235600844749368049705),(244,11806479219254102499369),(245,74357793388417197140459718),(246,11438233373679492194322),(247,117661972529180),(248,125906363785349),(254,1842034377115516977),(256,13577366650331427348521),(257,508936998019768340),(260,4612140935321771155488),(275,136904298897591),(276,837769598330101906),(286,1153060607123431581),(292,2287643989510319243286),(293,127008090284167),(294,104465886920854),(298,954866487243645012),(300,1950092727538901018),(301,105016045478050),(302,9298149904035226034316),(304,9335133490563202809943),(305,436899745416683537),(306,1228809),(307,4169459609947844509728),(308,936835043887792261),(309,5111783786803193312731074398691364),(314,1387177408666705956),(322,1657386792662081584),(324,1139514621721690274),(326,851279847053607069),(327,8892375605649576943782),(330,563003285104361501),(342,131404458836150),(343,270246217769074724),(344,15101288661),(349,4169401061503286976544),(352,131955623329879),(353,896305396087570564),(356,202326246514785),(358,32039855016569794759639046),(359,454910295165706260),(360,8892267487368790024334),(365,169881325183012),(366,116561924366468),(367,125358017388676),(369,193520556818449),(370,9076883578784258318534),(371,12102532333116357984324),(373,1108007568553926791),(376,210013231177783),(383,1837526928123871308),(385,136898996650116),(387,932334193106534532),(390,136904701550761),(391,4612194980717128302677),(392,563012082607071261),(393,229254953050189),(394,122113314174696520581120029),(395,15237515059725240287236),(396,1010270297401675909507230244912),(401,72543814246061062355009672),(405,1080994217999442092),(406,1121523316177870989),(409,180326282944580),(410,123709353918621),(411,529872492695226070266886397993),(412,563012082338234397),(414,1153045214363582677),(419,932341889620869256),(425,1076487318427582614),(426,120410818969757),(429,62128246087728),(430,1085497268072390852),(432,1139540462862303411),(435,4612194984565687418948),(436,508960090381336593),(446,131956429430928),(447,1071984270166769830),(452,4612122919271846379549),(456,262460819782225059435908317188),(458,1085494519158989007),(463,136354945474623),(466,1108007568621101191),(471,136903963369685),(480,1117015867253227670),(486,72846304058987637320040653),(487,1108004270018969747),(494,37783101106373986005458964),(499,4612172460519766753357),(503,562996686356873245),(506,9798992004),(511,1117016417478811854),(521,4169419077550594138141),(527,15053020599040051159118),(528,67103315912816914985099409),(529,9076811514592278274198),(531,9445818456959042117839),(541,193520556802127),(547,1819512527466643500),(555,1121523864859746468),(556,229254953082916),(557,4612140932571850973225),(559,128107601895589),(560,139102516584605),(566,1441205211099373585),(567,1153058410315186389),(570,1843415),(571,12987070831177568526416),(572,77380587588826833874288797),(585,1720437186572705854),(589,2040023),(590,4612194980714644955184),(591,76171514154727767998415026),(598,564565339024565516764923109393),(600,13429734148748914294828),(601,126043946483018685240410180),(602,37480722248671019093557292),(606,23690199095),(607,626472622171589622108276367505),(612,15101255878),(617,76473708756679523212951740),(622,118207298977924),(626,34156213174251582665654304),(627,76472933903327293913407638),(628,9335160511064878538899),(641,102762605791365006471888902),(646,16711901399),(657,140754200363221),(661,1121500773102297238),(668,14497259653),(671,1153060608667254963),(676,5192923327529852774867304614961302),(690,3481897),(691,216055242866692),(692,14295793757),(693,563000534983155732),(694,277331515939669825596911108140),(695,222652312633348),(697,224851335888900),(698,229255422976068),(699,135252212621462),(700,34155881083315910609518624),(701,227055661408311),(702,4169450593402741030960),(706,963863238788849750),(708,53332152868886),(710,3186967),(712,3252503),(714,1153060608666992819),(715,3350807),(716,3416349),(718,4169459609949992108080),(719,1121523316177797284),(720,32038674285319895036256262),(721,1049457474728853685),(724,51681207705622),(726,34155733378734739530481672),(727,3547433),(730,1040432131183263807),(731,3137905),(732,1842030525603495980),(733,1769972933713313868),(734,8560329678483520364679),(735,3416373),(736,67102135280663800927461526),(738,3547445),(739,1711436585461653596),(741,51681207705638),(744,3547447),(745,1824016129241759820),(746,3318087),(753,3547457),(754,32038674262799146375233540),(760,77682671474287549171409092),(761,3481929),(764,756685010740740136),(766,1783483732595425356),(767,954843394345042004),(768,4612122918174616682528),(769,131955891765264),(770,3416405),(772,114358941220999),(774,1153058409308528856),(775,963850593599782998),(781,8301953676907440742550),(783,609136625549358428175966994583),(786,1121531562649493720),(787,3726512548007251353608),(791,1085481321462112396),(793,4132570614954423861292),(796,9445818456959042101453),(797,3481969),(798,8560329707622524969126),(801,1153045214162190431),(803,1031448024223228109),(805,8560320698774472663204),(806,1026920232789541001),(810,508967237341282352),(811,1878056573977665577),(819,136904768807137),(824,1441220602986995729),(827,9335137995816192155860),(828,120411020501149),(829,16711852182),(834,123709555384477),(838,136354073264332),(839,9187550532977523703905),(840,136351724003460),(841,118761551700173),(842,6641530496803094102071),(843,1126036811544305842),(845,563012082606710825),(846,20804984887),(847,4612194985665199046736),(849,139104932995287),(850,4990047236500344315688310736748678),(852,139104395993301),(856,4990064567963310287404147288637574),(857,4612172457767900258321),(858,1085469776657268881),(859,9187514495383337353363),(861,68725986803741),(862,4612122919273994256444),(863,563012082002665504),(864,103366643654796),(866,1085481871150817416),(874,1657386792527724585),(879,1441214007326769193),(895,120410818715788),(896,1441205210763829265),(899,1589817401732931613),(900,5111763977345377464978629696233634),(901,125906229469331),(903,131957436039359),(904,609128766018722270408665645200),(905,860283745827127432),(906,136349240836228),(907,37783101282034712773468192),(913,32038674249289998237229062),(921,222108462866476),(927,68725987065885),(928,990910679572619397),(932,8560329705974398378119),(934,11342626949),(939,1585320401323032605),(944,127008962437301),(946,1531274456545263621),(947,117661972627496),(948,1878104410854039637),(952,16644751572),(954,1187975),(955,860288146155643045),(956,4612194980717128228900),(957,3416421),(958,3383607),(959,3416445),(963,1071984270166614182),(964,176480005619772),(966,3383679),(967,4612122918174616682551),(968,116558367064148),(970,3121521),(971,981897982155833478),(972,1153058408100176040),(973,125358553464919),(974,136904701681880),(975,436900847075967008),(976,4058720597062372016160),(978,3514721),(979,2892097),(980,1445708813008764960),(981,125358688600164),(982,1153060607526084765),(983,16510623959),(984,25636356151),(985,3137857),(986,2629943),(989,32039854985043497118449708),(992,1139547611097506004),(993,139102718173341),(994,3579091732649252093984),(996,9335097462316812542088),(998,4169459608299785142320),(999,24764071998),(1002,10134519894),(1003,32989040132128),(1006,1769481),(1007,1108005919353659542),(1008,563009333357953084),(1009,563003283426680870),(1010,20804198438),(1012,194071185047614),(1013,554661822141755223577036202120),(1014,8265105224756295286926),(1015,33854018603825024171868206),(1017,3449161),(1018,2892105),(1020,3911092592480805240836),(1022,9335079442970500726941),(1023,124830114095222513684111382),(1024,1108003718115508390),(1026,14496882823),(1029,4612122918174146920480),(1030,12282405028),(1031,139102919516317),(1032,1139514621251829917),(1034,23690199102),(1035,999899184512549006),(1036,10920927384338698674214),(1037,1477242806694608904),(1039,194067963543584),(1040,3579091739246321958944),(1041,169333179719700),(1042,118759403962501),(1043,279256165802835988),(1045,9445818456959444779215),(1046,563009330606374944),(1047,1711436585461653564),(1048,1711436585461260333),(1049,1585329197751713809),(1053,103366375415972),(1054,9076870067985173766183),(1055,8892375605650314944687),(1056,3579082725450399875080),(1058,139104932913377),(1059,34156139337732942207516704),(1061,10920981453922841731110),(1063,12148162733),(1069,1121528813870391512),(1070,136351724224687),(1072,563000534983172128),(1074,120958896808083),(1075,74357719601440902302318798),(1078,1031445275444158597),(1081,103366240837765),(1082,97867072192659),(1083,136905708339413),(1085,9335043388884110295197),(1086,999899184713875598),(1087,3579082725449997352992),(1089,15436792020),(1090,9076843046387410083975),(1091,138552828133500),(1092,1121528813736091831),(1093,4612194984565083340848),(1094,1499272),(1095,8560329677933764706449),(1096,15235195044),(1097,1477234008655208465),(1099,67102135271651103778979985),(1100,99517480640669),(1101,1107986125795221654),(1102,495447640218402848),(1103,131951059410985),(1106,8892344050210917417096),(1107,1080961229026295973),(1108,16980386005),(1110,118761551110277),(1111,1769655),(1112,1130533264211607716),(1113,14430150852),(1114,229252201357332),(1115,210013231210558),(1116,1026940575633997924),(1118,118209647976595),(1119,436899197338763296),(1120,1585320401255530525),(1121,1585320400316006429),(1123,14497276051),(1124,136354408882380),(1125,15101239479),(1126,779215654804922503),(1128,92368641335345),(1129,208924121587772),(1130,972895730905170070),(1131,9150580475938649784477),(1132,25635987503),(1133,208915598639163),(1134,1823980390281453572),(1135,999912929481638033),(1137,195720251220004),(1139,108312969494662),(1140,32989040214038),(1141,25637150814),(1143,1819512527466668073),(1144,103366241140905),(1146,21542715454),(1147,2287612460464636952584),(1148,51681207746592),(1149,1585335794821480477),(1150,1139547059999326365),(1151,1139540462862303419),(1152,1031444175731146949),(1153,125358822826116),(1154,1085481319381696648),(1157,1026940576305160398),(1158,1824016129711661132),(1159,1783483733065326668),(1160,37783101318059662709833774),(1163,9335174030110970544343),(1166,990904630581108881),(1167,815249400767201437),(1168,8892344050210917433480),(1169,139104932864213),(1170,936845489248256133),(1171,1117012568382750917),(1172,17181909207),(1174,139104933036257),(1176,16711852215),(1178,1026939474444435624),(1180,4612122919272450531357),(1181,14496702597),(1182,1121531563320598744),(1184,63144577091458478538218955279278686214),(1185,508966138031079441),(1187,14496702599),(1188,34156213124709237045723168),(1189,118757323317381),(1191,1769607),(1192,1769687),(1194,14564368470),(1196,1085497268072390820),(1197,1139537711398125655),(1198,10067517573),(1199,1121526065091354820),(1200,55012323650655255618715782),(1201,1121527164602982497),(1202,140754200355045),(1203,16712130614),(1206,136354543165644),(1210,9445746394416597680278),(1212,3579082718850914066440),(1214,136903760986196),(1215,125908847075461),(1216,9335178530960543547549),(1217,238048294379540),(1219,8117540273316345069701),(1220,1108004270019043478),(1222,77380144848956864352092305),(1223,1139547609352544461),(1224,11342626961),(1225,14497259725),(1226,1121528263174127700),(1227,12148162621),(1230,233650919079944),(1231,25636487223),(1233,122060287959175),(1234,16712007895),(1235,9335137996365948010660),(1236,20804198422),(1237,139102651064477),(1238,8892344075504718643405),(1241,1135039063399170237),(1242,136904701575337),(1243,2695489),(1244,136905372786901),(1245,1720435537305329726),(1246,136904701567145),(1247,8892253978219175354504),(1248,1441205211233746973),(1250,3578947606465455824916),(1251,14765711573),(1252,1107986124788383891),(1253,136904768684215),(1256,16711950519),(1257,162730472669201),(1259,118760477474949),(1260,136904768659639),(1262,16711852168),(1264,1040453574210543766),(1265,1013422626637562001),(1266,131957436039345),(1270,175925014896672),(1273,76473265944715673285705885),(1274,1769495),(1275,1878069770600489020),(1276,1013423728363749521),(1278,10920927384338698674184),(1279,9076870068535266394247),(1281,139104932864215),(1282,999919526551462038),(1283,122059146903687),(1284,16711950486),(1285,170978219360304),(1287,1842030525804879918),(1288,7637807827212045525128),(1290,11342602385),(1292,15101239446),(1295,1585329197751697495),(1297,1333091880732368901),(1298,7305658333200229924999),(1305,1819512527668027438),(1306,76472675419212386325897349),(1307,792729751416569992),(1308,139100368904339),(1309,9335043388883439165585),(1310,105015642783906),(1312,122060555919507),(1313,210028196233263),(1323,1139547059999383758),(1326,16644235396),(1327,74357830281905344559308966),(1328,1117016417478754461),(1329,1117016417277452433),(1330,3023159),(1331,139100368961693),(1332,139104865656928),(1337,815247201072857245),(1339,8818588598565325815944),(1340,1044928031409627173),(1343,1139547611097522392),(1346,1013431426018943123),(1348,623994323909329235074583462020),(1350,140754200207543),(1352,1441214009675595793),(1353,837766848812695697),(1354,508960090515554321),(1358,74357461319989076585472166),(1359,1116978476005171285),(1362,14497013896),(1364,228702579818544),(1365,3726521559055132393513),(1366,52894415723250505335914540),(1367,62568368002913901759381548),(1368,279256165802967060),(1369,1333091880732508167),(1370,270246217769156628),(1371,1116972981668618372),(1373,8892267504412428304529),(1376,1657454962584330281),(1377,1080967826297438376),(1378,74357719601440902302130351),(1381,1585320401457242144),(1383,72544109497576526230200526),(1384,3099179117818564100100),(1385,8707894651364685815941),(1387,27716730935)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2692195,get4 s2692195 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2692195 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x240a787090235 0x22c00b84870a5a 0x22e243850f10ee 0x53e1b188150881) (w 0x106c02181518542 0x6561488254830b 0xbb44f2896302b9 0x28942de88cd0332)) (q (w 0x2e43a685ff02e6 0x6540338a150b12 0x48409181ef0cd2 0x4b438d897d030a) (w 0x29449689b5137a 0x143c045830d0e52 0x199a045c4870086 0x4b6045812f090e))) (q (q (w 0x2a4a097c2a107b9 0x52c11d819d043e 0x26443ba80c307ea 0xe04045415d80ce) (w 0x10c0918860830b 0x29e4117419584f6 0x194c2e485c5048e 0x2e41f1853313ee)) (q (w 0x654335806701c6 0x121c021801704f6 0x223c539419587c6 0x250c09986830cd6) (w 0x1cb425187790622 0x14b41c587350236 0x264208dc48707c6 0x8640ce814b0faa)))) (q (q (q (w 0x23c20d9c48700ce 0x9fc139841d155a 0x82445f879f04da 0x19ac09183651016) (w 0x1c2439682a10366 0x61439881950236 0x121c021852d07c6 0x4b4004808b0716)) (q (w 0x1f2438585848237 0x28e41f281ee830b 0xe2c02785851082 0xd43fc41958702) (w 0x210425284cd00a6 0xd8c2bc88471292 0x14e10581230596 0x8e40b78a770f0d))) (q (q (w 0xf940f782911132 0xe2c091819500a6 0x1cb416583630e62 0x19aa029c381030a) (w 0xe0439a805302ba 0x2c413c89c480a7 0xe01b800282bb 0x17144d487e50466)) (q (w 0x1f520c2c2a10ba2 0x656071810300da 0x66c549828b01e6 0x2420d9c38100ce) (w 0x654079810b1526 0x2044307806d0e9a 0x28540d9816f02e6 0x1cd41b4866b00ce))))) (q (q (q (q (w 0x14c00b815d03de 0x10c15084870012 0x221c0968381014a 0x246045838b0236) (w 0x19c0718a350fa9 0x1df42c881aa8217 0x2a4454a85d9121e 0x1cd4398810b0cd6)) (q (w 0x14c00b815d03de 0x10c15084870012 0x46c4438381014a 0x2441f083d50716) (w 0x26a2029c12d0116 0x14cc32985d10006 0x22e13d82a10fc6 0xe12280030485))) (q (q (w 0xfd2029c9bd00a5 0xa84021409181a2 0x1cac1c0871a8217 0x5c49487990237) (w 0x137c2af805304f6 0x132c025412d8a5a 0x1e3423783b70a9a 0x1cec2ec847f0c1a)) (q (w 0x157c096849d0dbe 0x90428784df040e 0x10c02986cd0216 0xef408d404b8a5a) (w 0x2aac258411b876e 0x1fbc315819f03ee 0xf1418d833b0ba6 0x4b629887b10a9a)))) (q (q (q (w 0x120c287811b0a41 0x1c6a025c04b0e86 0x46e287838110ee 0x1c6c08d847f0041) (w 0x126c395411b8702 0x8e400b411b8236 0x12c08d80e082bb 0x234c096404b80a6)) (q (w 0x3dc329865f0a66 0x384021811b84f6 0x4b6085804b108a 0xefc096885b0dad) (w 0x2782096c0530096 0x9b450540918122 0x3b444f8873048a 0x30c06483f51276))) (q (q (w 0x1b5c07381738172 0x10c096801710b6 0x14c085804b077e 0xefc0b98a08825b) (w 0x9b424e417389be 0xc0c030887311a2 0x24d44a780ed0442 0x10c0b986cf077e)) (q (w 0x42c42280e1025a 0x12c1df879d00a6 0x174434e80e682e7 0x65613d882f0ca6) (w 0x1f9426681631281 0x1df42df87b1133e 0x176c329865f013e 0x7a407b88e90bb2)))))) (q (q (q (q (q (w 0x6543a586cf040e 0x5cc00b827b07ba 0x10c09683bf0f3a 0x42c025884501c2) (w 0x8c197404b80a6 0x14ec1be800b004e 0x261c4a582e901ca 0x43400b400b874e)) (q (w 0x9e06b80908047 0x1942048c0cd11a9 0x1a7c297833b03c6 0xd8c1f184a3061e) (w 0x35e0b18502813f 0x1144086c6b112c5 0x14c02182410a1e 0x18243cd84830096))) (q (q (w 0xbc1928166825b 0x2b0c45381090206 0x184134809b00fe 0x1a1a017c609012e) (w 0x1d3c103802f0672 0xbe29684330d9e 0x143c228847f0219 0x12c02980430482)) (q (w 0x14c096802f021b 0x1f2017c6090096 0x25c33c82690102 0x81c1b182950d0e) (w 0xa8408d407d8e9e 0x1b3c49e807c812f 0xef402580530a1e 0xbe304802f021a)))) (q (q (q (w 0x70410d84f512c9 0x221403d809903ca 0x114423f89630d62 0x14c02182410a1e) (w 0xfac430407d8096 0x13434381210502 0x12c021802f00fa 0x11bc276855e805f)) (q (w 0x143c2cf846505ba 0x258c23f84510866 0x17c4544404d8096 0x143c4b2887705ba) (w 0x258c23f84510a5a 0x97c11c407d8096 0x135c0da821f0d2e 0x14c0ac89650abe))) (q (q (w 0x12c4b180090866 0x54c114849e821b 0x10c120810d035a 0x167a006c305001a) (w 0x1ac403e800d0c96 0x14c02182410a1e 0x258c23f84510a5a 0x258c0c3800d8096)) (q (w 0x904287845108fe 0x1f602580530086 0x19b2096c2a106d1 0xbc03e86cf00e6) (w 0xbe02580530086 0x10c02980730d9d 0x24ec0e7407d8096 0x19b41c0871d077a))))) (q (q (q (q (w 0xb4006407d80fa 0x1144277895f08ca 0x2b3c025896308fe 0x114423f8963068a) (w 0x12c219802f00fa 0x13b40868464801b 0x1ac4002896500d6 0x11fc025896300a6)) (q (w 0x143c021824108a2 0x14b421989650abe 0xbe025800d0e5a 0x167c0268acf0125) (w 0x19ac099835300f6 0x178c2e2846d045e 0x1444280c90c7e 0x90428786b1050a))) (q (q (w 0x1144021852d0866 0x1cb44b184cb08fe 0xbc00b827b0096 0x343658735040e) (w 0x137c04b404d80a6 0x5c026852d0086 0x14c00686cb005e 0x1b2c296811a801b)) (q (w 0xbe02184df00a6 0x90428786b10d1d 0x13602580530086 0x84403f871303e5) (w 0x71c4b0828d09ae 0x142c448864d0472 0x1aec3418775009a 0x25f41f184ad0cd6)))) (q (q (q (w 0x42c01780170a42 0x24120850f0906 0x1b2c00684530096 0x73a017c04300a6) (w 0x27c38c897d0a72 0x1b2c398802f0e6a 0xbe006804b00a6 0x19a413681230e2d)) (q (w 0x22b4439893b0e4a 0x39c4a780c307ea 0x1c9203ec01701da 0x1f434d813904d6) (w 0x34296804b00a6 0x251c49d80da80fb 0xbc1c0807c8127 0x1b542bd863480fb))) (q (q (w 0x10c017804b06c6 0xef4160800d0946 0x250a03ec02f00fa 0x1843a0866307aa) (w 0x39c4a780c30bf2 0xe0436483bd01da 0x14c03e86d70946 0x1f6017800d0096)) (q (w 0x994095409f89be 0xf6405c86c90e42 0x106c3cf85a907c6 0x3402580531372) (w 0x1f40858043005e 0x1b4c2f1813c81b7 0xbc43f1811b0cbe 0x14c021827b0a5a))))))) (q (q (q (q (q (q (w 0x27c017800d0096 0x142c026409f8216 0x19a407187750c9a 0x2e41c0801700a6) (w 0x27c4dc841b0b52 0xbc02184830216 0x36c091800d08a6 0x1372006c07d0096)) (q (w 0xedc463893b129e 0x1362af8928805f 0x14b4025807d8866 0x14b404b409f801a) (w 0x120c4d2800c812f 0x8438e400d813e 0x36e396809f8702 0x81c15087cf0509))) (q (q (w 0x42e26580430096 0x1144086c61f06a5 0xd2c28780430482 0x42c02986cf08fe) (w 0x114423f810c8217 0x13541a5810b0e9e 0x10c02982410a1e 0xedc1de87aa8217)) (q (w 0x2461748090821b 0x1d4c086809f0e5a 0x34029810b12c6 0x2c28f410b8096) (w 0xf541f280270d0e 0x1e942208443082a 0x10cc28782bd0bc2 0x81c1b180cd0542)))) (q (q (q (w 0x1b3c0868a7f0e9e 0x27c396804b0086 0x2e029800d0ea6 0x2c091802f0cd9) (w 0x1d4c029809f0e5a 0x1c72005c04b001a 0x27c396800b131e 0x3402987531172)) (q (w 0xbe0ba800b8216 0x178c30487010cd1 0x26ec4af865f063a 0x221c38c87670982) (w 0x258c26582a1001a 0x114423f86a50096 0x10c120810b00a6 0x4443b832d0a1e))) (q (q (w 0x904287802f0d4a 0x114408580530086 0x7aa017c00b08fe 0x221c052870f140e) (w 0x90428784310d4a 0x10c00680530866 0x258c23f84510216 0xbc1c5804b0016)) (q (w 0x1434005c00b02ea 0x34029875301b6 0x27e2878625005f 0x257c25b804903d5) (w 0x27c1de888705ba 0x90428786a5000a 0x10c00680530866 0x114400583050612))))) (q (q (q (q (w 0x12c017896308fe 0x722002c02f02ea 0x2374041400b801a 0x2aac2d680ad0166) (w 0xbe1508139059e 0x124c04488b70f75 0x238c36a84a50542 0x1dec3be878d0c7e)) (q (w 0x16942d7827704de 0x4e44fe86270b4e 0x12c1b18043040e 0xb2c0174049800a) (w 0xaf456b85d8805f 0x152041c2a1040e 0x106c39887190596 0x1d9c02181210106))) (q (q (w 0x12c002805312a2 0x39405c8588813f 0xe043928049009e 0x36e021804b14fe) (w 0x39c07680250f21 0x7bc06d801714ce 0x29fc1c08725013e 0x14c00589510ece)) (q (w 0x4cc3ee85ac81b7 0x81c025801714ce 0x7bc0178a7f0e6a 0x1c64103809f0596) (w 0x1d9c06d87310e6a 0x1402180530096 0xbe4a8800b14fe 0x5c13685a30a41)))) (q (q (q (w 0xa8419b80010afa 0x1b2c39a8363040e 0x29fc4a8802f0042 0x12c219850f0016) (w 0x14229804300a6 0xa443b486368017 0x15400b86d503de 0x10cc19b800106c6)) (q (w 0x616587670e62 0x25f400080a50e69 0xedc1de8887000a 0x10c029800d0016) (w 0x2944ca40018096 0xedc1de88870702 0x1dc024402f801a 0x1c84555802f06b6))) (q (q (w 0x162415080bd0176 0x1d9c09c80430096 0xef41c0800500a6 0x81c0174049876e) (w 0xedc1de87670092 0x205450f402f80a6 0x4840f787fd07aa 0x5c05282610106)) (q (w 0xa84000841b005e 0x1422980430096 0xedc1de88870ece 0x6029800d0016) (w 0x160aa8a850585 0x2e00a80110f2d 0x1e82006c4a306cd 0xb2c0064011899a)))))) (q (q (q (q (q (w 0x1334488400d87c6 0xbe3f4843c802b 0x10e1fe84110015 0x2a024c26f104d) (w 0x1a52025c3f90816 0x9ec09740538456 0x14cc07e823080ab 0x209a03bc2810152)) (q (w 0x436840838542 0x2964808392813f 0x1c3a06dc5d10485 0xdc403c410b869e) (w 0x43620c8aca80f3 0x5a08dc27b0ad5 0x88400b412b8a56 0x4f60a28016825f))) (q (q (w 0x5a0a2c237002d 0x8fc00b41558476 0x52e0a5801682c7 0x5a0b3c21d002d) (w 0xa1c00b4173843e 0x5360a6801682eb 0x5a0a9c153002d 0x8ac0ac415782ae)) (q (w 0x61e148801682b3 0x5a0cac83b002d 0xa3400b419f8aee 0x6b640680168357) (w 0x5a0d9c1c3002d 0xa2400b41c3909e 0x73e44d8016838f 0x5a0f1c825002d)))) (q (q (q (w 0x22f400b41e59122 0x7be48f801683d7 0x5a0f9c7ad002d 0x8f400b41f788ae) (w 0x7c60f880168417 0x5a0d2c1a5002d 0x118400b421194ce 0x876115895a8437)) (q (w 0x5a10fcad3002d 0x265c00b4221873e 0x8ae115825c8453 0x5a119c761002d) (w 0x1ac00b41e183c2 0x1ae1ba809a802f 0x1c9c11bc0010e3d 0x63441e82f88473))) (q (q (w 0x20140c8817e831b 0x5120bfc0eb04a6 0x1a120bac17302ea 0x9cc0de423b8776) (w 0xe44559856e837b 0x8fe2ac8928847b 0x50c0dc82770e45 0x439b41438b8a)) (q (w 0x69428f41b98e5e 0xf8c045811a848f 0x148c22f82468117 0x93e13d89f6848f) (w 0x13aa12ac12f10e9 0x7411a425d896a 0x762cc85bf01fe 0x15ca04fc09f0db1))))) (q (q (q (q (w 0x54c0ca40ff806a 0x54e0e781c7036a 0x38a0cac36308ed 0x11ea11ac05b01a2) (w 0x594121425f83ce 0xedc48b4261854e 0xccc171805884cb 0x6bc2b385fd0afe)) (q (w 0xf8417a8035015a 0xd61b183831036 0x111a02cc6a90ee1 0x1e44073423d847a) (w 0xefc496850503c6 0x6e41c088a90ee2 0x9ae10e875a83c7 0x78c0dc89230866))) (q (q (w 0x9fe000888283c7 0x8f20f1c1e30ee2 0x9a211ec29f0536 0x3c421887150686) (w 0x9a608a811d01ea 0x150a010c0670041 0x1c52143c5410656 0x17604f806300ba)) (q (w 0xbec17a801b01fd 0x1dbc1f182388037 0x2a7c11c40638002 0x1dfc29740ff8002) (w 0x14401d82f68513 0x6760ce809e8077 0x5520a6c14d013d 0x34c0e7428b825e)))) (q (q (q (w 0x3a402083aa839f 0xdbc346404181a2 0xa46284815c851b 0x253c076802507e9) (w 0x17e02f809e804b 0xedc00080c70d6d 0x6660cc809e818f 0x25740f582350e29)) (q (w 0x7fc2dc4235819a 0x283c15c82bf053a 0x7c56841ff93da 0xa561dd8770803f) (w 0xa6e45783bf076a 0x59c01e81c31479 0xa7e289819e807b 0xa9614d80cb0e8a))) (q (q (w 0xa9414f81210d15 0x1fc13442a78196 0x7bc33a803d0556 0xa6c00481670762) (w 0xa7c07380e30246 0xf615380cb054a 0xf433a82350781 0xa94091829f054e)) (q (w 0x151201ec0cb0536 0xc041e642359162 0x16009800484d3 0x882009c4950ad9) (w 0x9ec11442218002 0x5626780148453 0xf7200ec0af0039 0xaa438840af84f6)))))))) (q (q (q (q (q (q (q (w 0x2de10280b68537 0x27a14fc48f013d 0x85404f42138426 0x51e0a3809e842b) (w 0x27a09ec13d013d 0x122c04f42a5891a 0xad6240809e854f 0x27a160c485013d)) (q (w 0x83c04f42198432 0x836106809e841f 0x27a033c067013d 0x52c04f406580ca) (w 0x6460c8809e8297 0x27a0b5c16b013d 0x5bc04f416d82da 0x5c60b8809e82df))) (q (q (w 0x27a0a4c149013d 0x66c04f41938326 0x27e0cb809e8337 0x5620adc18302b5) (w 0x60c24841598306 0x23e24a808e8307 0x5720cbc0510bc9 0xa043c742c382ce)) (q (w 0x19406c83f485a7 0xb7628c880085af 0x1d52035c21900d5 0x107a176c7630002) (w 0xbce2218441083a 0xbde10a820f0369 0x116217dc2070b59 0x76c2d043038272)))) (q (q (q (w 0xbec425828500a2 0x18dc2d38139040e 0x20620edc27704de 0x12fa0cbc18b032e) (w 0x17f43b5833111fa 0x2c434582cb03b6 0x1dbc09c89d30cea 0x1d6c1c8870504f6)) (q (w 0x9bc13b85a7032e 0xb3c0598763015a 0x6be16781af0706 0x6bc17e835f05cd) (w 0x17bc16581250bd6 0x9bc0cb803b059e 0x2cc05682cb0ec6 0xee2f785a7059e))) (q (q (w 0xec09c82db045d 0x2554393803b8606 0x4e60dc83b50e8a 0x1d143b58ac109a5) (w 0x6444e483f4835f 0x5620c8c06500be 0x23ac12640298052 0x1e340b887ff0172)) (q (w 0xb6e02f83f483b7 0x31606780c507e9 0x2692064c0c901b9 0x19407440cf854a) (w 0x3a616c839681bb 0xb740cd822305ed 0xbee16c88b285bb 0x58a0fbc14d03ed))))) (q (q (q (q (w 0x5c416b42fd8296 0x4bc0a6815485af 0xa940fb4007800e 0x6740c08198825f) (w 0x94c3bb819a8303 0x8540ce41f7849a 0x1d14000873c842b 0x7de0fb81988607)) (q (w 0xc16160816f14bd 0x78625b823303c1 0x2a184c4270015 0x1192185c33d0856) (w 0xfd20a4c4c30292 0x3aa186c05f00ca 0x89418641918322 0x7f60fe82fe861f))) (q (q (w 0x6a01ac38d0069 0x3b2188c0ad071a 0x204005431b80ce 0x85609e8214863b) (w 0xd1c0e8832106f1 0x7da04dc06f0136 0x1d240b880d305ae 0x3aa0e8c2b508a2)) (q (w 0x30c18640eb861a 0x26cc0b140c381da 0x5342328467064e 0x55218fc451056a) (w 0xc140da832182e6 0x242288017029a 0xc960b98144860b 0x66a144c4a10511)))) (q (q (q (w 0x66e160820f02de 0x6d40c4813302e9 0x252a0bac15f03ce 0x288c3b24189819a) (w 0xf415e420f847a 0xfb400941e983d2 0xfd211ec5330a62 0x144166432780b6)) (q (w 0x93c13d8aa8859b 0x3de13d80f68653 0x271c29e80410045 0xec401340238762) (w 0x1ae038806a8083 0xc32195c3b11325 0xb040b882dd01b2 0xcb606980e285bb))) (q (q (w 0xc764df831d0131 0x252197c0670432 0x2a199c497133e 0x26fc18e833786de) (w 0xc34196431d8432 0xcb628c8251044a 0x27ca19cc2770461 0x10bc21041498292)) (q (w 0x1304261880f0016 0x79c40b433b8012 0xd160048548867f 0x107421b81ff083d) (w 0x10e40ff82fe868f 0x8d21a5c41706be 0x141c01581c50052 0xbe2014c5450212)))))) (q (q (q (q (q (w 0xeb2015c2f5059a 0x105c1a5802b05c2 0x7160698519082a 0x7e626781f90509) (w 0x133c2df83390f75 0x7f408382670bb6 0x133427242358ba6 0x128439987bb121a)) (q (w 0x20440da8545036e 0x934284822302d6 0xa8c14e829904a2 0x107400842238012) (w 0xc4402482348023 0x174c08385dd0fe6 0xf841eb8011083e 0xacc45a423586c6))) (q (q (w 0x124c26686590b3a 0x2ac42678a0e84a3 0x94420f81fd0b3a 0xa1621b83e107ae) (w 0x433783b70635 0x25411a82b38246 0x88a11ac39d0482 0xf5c1ea82350566)) (q (w 0x90404a851907c2 0x25606f8363073a 0xaac40881df08f1 0x37c04a8561065a) (w 0x256004843307aa 0xedc063830d1549 0x3aa04ac0950ed6 0x77e06683b7018e)))) (q (q (q (w 0x1fcc01ac7a50069 0x88e05985dd0bc2 0x7f43dd84cf04cd 0xb242db833283fb) (w 0x12410181fc846b 0x442e981070446 0x41e1b183e107ae 0x1ec413789830cbd)) (q (w 0xd20fec437050a 0x2cc2e685cf0be6 0xd608381fd0006 0xd4059c1df0e09) (w 0xa840594035873a 0x2541ce8235006a 0xd40ef876a806b 0xae43da8002806b))) (q (q (w 0xa7c13240958542 0x197c0ea80da8167 0x10742688551113a 0x205417940db8542) (w 0x28cc3dd890d06b2 0x9dc1508049141e 0xe1406040498106 0x12dc22881488183)) (q (w 0x1732083c0090582 0x9840188039133a 0xb2c1ce80c10063 0x91425985c88073) (w 0x137c29682cb0072 0x41c3a840398542 0x165c315875b0072 0x74c06d841f0ba6))))) (q (q (q (q (w 0xd405987630092 0xe61ea83d707c2 0x6141ac861d05e5 0x9bc13b8a0f0f76) (w 0xc4421a81d68093 0x174412485f30cbe 0x9840b280310b9a 0x12406d841f024a)) (q (w 0xe41c68095045a 0xd40598763073a 0xc615083d707c2 0x19d4033880f0639) (w 0x2cc01880398246 0xd40598705006a 0x12600482dc8063 0xd405980310eb6))) (q (q (w 0xd9419786748063 0x254041403586ae 0x26ac01882388107 0x2564e387268063) (w 0xc41ea868b07ca 0x30600086888167 0xc4059823907ca 0xc61ea80b3075e)) (q (w 0x2ce39383d5138d 0x77c018876f07c6 0xe54134868c8063 0x2541d7823881b7) (w 0xea04ac3d507c6 0x25741fa403b873a 0x41407881078eea 0x97a082c0cd00e2)))) (q (q (q (w 0x1a3408e82e909b2 0x28ec03f81051192 0x114428a880f019a 0xec3a881058012) (w 0xf541c680b70cea 0xf9434580950ede 0x6ba05bc0310166 0x110413686170c76)) (q (w 0x1dac1b184330576 0x18ec09a825c824b 0x81c2ed85df0b7e 0xf5c3b18347083a) (w 0x19d20a4c76b07c2 0x5240928123020a 0xd8c05b82cf0ea2 0x2543b7803107aa))) (q (q (w 0x1dac05983e50d16 0x4e407340b78eb6 0x5620a4c0cd073a 0xd74014802d0526) (w 0x5243a8800f096e 0xf54014c38b0ede 0xf9434580950062 0x126c3ad80b70166)) (q (w 0xdb41b9800a8063 0x108c2808100812b 0x1ae033806a8167 0xc424d84750e89) (w 0x2de1068a368063 0x4062b285f30319 0x52620683fb0015 0x6d20b2c62f0d19))))))) (q (q (q (q (q (q (w 0x2440841858012 0x6ae00481aa831b 0xc1a0d7c009038d 0x240f741b58012) (w 0x75600489f2838f 0x28f20e5c0090395 0x242e041d78012 0x7be004887a83bf)) (q (w 0x28ea0fec009112d 0x240b442038012 0x88e004842082d3 0x1ad2116c00904b5) (w 0x240a942358012 0x91600482f682a7 0x292004c00902e9 0x2964c487df0096))) (q (q (w 0x242a051c0a307e9 0x14544c481758fbe 0x926066839d12aa 0x2260448a6503f1) (w 0x255422187070e4d 0x110a12dc031073a 0x294124425d8e0e 0x1dbc39380cd12aa)) (q (w 0x1d8c1ce80a90106 0x1a2c28a82790242 0x372052c75b0e8a 0x15e41fa872712aa) (w 0x3761ce82e105de 0x3741d6810b08f5 0x36412682530a16 0x34c0e881710ea2)))) (q (q (q (w 0x1dac01880a50e0a 0x14543a2868b0242 0x104c3a840d98eb6 0x10fc20a804101d2) (w 0x9742f087270f4a 0x36410382bf04b6 0x1dac01883630eb6 0x1d1434582790242)) (q (w 0x37628a87ae81b3 0x242a06cc47501b1 0x28a085c39d12aa 0x255412580db01d2) (w 0x176c1a540a3873a 0x22d412e843d0876 0x2c409082790e0e 0x28c14781748163))) (q (q (w 0x1c9c0af80cd0762 0x14541ce80830fae 0x1d6c13c80d90107 0x36e34587450242) (w 0xb0406d80490e09 0x42a06dc75b01b2 0x28c1d587df0692 0x2c439383b1010a)) (q (w 0x1a2c06c87630062 0x36c3ad85150e8a 0x216052870501a6 0x214051c0dd0eb5) (w 0xd045128714810b 0x3c4389809900da 0x237c08b881710fa 0x296066842f0102))))) (q (q (q (q (w 0x2c64648a050d19 0x3663ba895d0e29 0x2dc0c686c10309 0x84c0a3809a81b7) (w 0x1b405b80db031a 0x19d409687048137 0xc402f806705ae 0x1d143b580e30eb6)) (q (w 0xdc39140db819a 0xaf44d487e511b2 0x18442f185d10f1a 0x9bc01a84430c3a) (w 0xe4041880f04ee 0xe74150808b0ede 0xb0404287630062 0x1c9c3ad80490e0a))) (q (q (w 0x254406d87450762 0xc06b8242806b 0x187430985d10c0a 0x461b180110886) (w 0x94201cc8150329 0xe0c16387bb121a 0x22d41c7826f1466 0x12630285bf026a)) (q (w 0x10c02783530201 0xc08280e30b9a 0x1d141b18515073a 0x2143ad84510ed6) (w 0xb9a001c241019a 0x175421d88b70632 0x17bc30986370cb2 0x2ad40248a33141e)))) (q (q (q (w 0xda400886750006 0x1d8c01882a10112 0x1dac103874506c6 0x4e41d887270ea2) (w 0x10bc1d64003873a 0xcec1a2804305d2 0x132c08040118a2a 0x48c0d089490c2e)) (q (w 0x126103836300ae 0xc38285610021 0x11440248675010a 0x1dac1ce81390ea2) (w 0xc43ad85150e8a 0xe740454003819a 0x178c3f981c48023 0x1af4329864f083a))) (q (q (w 0x2b400887050a66 0xc3b7827b0236 0xec439383630ec6 0x254401887450ed6) (w 0x3340584003806a 0x271c4c488d68023 0xa2024c5150fbe 0xd43ad87510cee)) (q (w 0x26ac393852d0006 0xec01a4029810a 0x1c9c014803b8e8a 0x122014c0851356) (w 0x25a024c0cd0762 0xd5c015408389be 0x12ec1d684ff05c2 0x232434681fd0786)))))) (q (q (q (q (q (w 0x2632015c1f50ec6 0xae0fa802b0972 0x132c11184150a95 0xdd427f84f9042e) (w 0xca414c80110972 0x145421d855d0056 0x17bc1ca80ad019a 0x1c1412786590c26)) (q (w 0x9ec13186750106 0x1c9c01887450236 0x11f43b780850092 0x1c9c01d87510eb6) (w 0x1d6c04280290092 0xe23a8003006a 0x460da80d11311 0xa8413d80f70251))) (q (q (w 0xe24d80028053 0x1d72015c2790345 0x612018c6fd012e 0x25b4224403581e6) (w 0x44401f80348077 0xb4449286910e2a 0xd626a836f0102 0xfe3f6834d0089)) (q (w 0x12641887950401 0xaa041c7eb0405 0xfd2015c1210f52 0xd041a18a251482) (w 0x8340b780990646 0x80c03f80670136 0x14fc22e8ac4810b 0xe6408a85050a16)))) (q (q (q (w 0x132c07880a70042 0x81c3e680d901c6 0x103c101807f010a 0x2e433a802b0d16) (w 0xd8c2c48a950eb6 0x1dbc3b882a10836 0x15843b580030e6e 0x9e447c40858866)) (q (w 0x226150841b0242 0x22e091881f05c5 0xabc17a81430bed 0x4cc3ad837f05c2) (w 0xb7c22982a7013e 0x1b41ab8399058a 0x2dc36282ad03ce 0x19c04181b103a6))) (q (q (w 0x19d410c820300d6 0xa84120841b0116 0x2f405d80b9010a 0x1dbc3b8840f0b12) (w 0x10cc3b180890d16 0x1c8a035c0030e6e 0x174415e87e503f6 0x48c171861d0bc6)) (q (w 0xd54186831d0cea 0x9b413b826f10ca 0x214150841b00d6 0x1dc42078589017a) (w 0x1d8c044868b0ede 0x3a035c0030e6e 0x257401081a902b2 0x20e071840f0406))))) (q (q (q (q (w 0x20c33a80b505c5 0x224345806b0eb6 0x1cdc20d85890172 0xc3b787710542) (w 0x2f400f406b810a 0x17142c48823045e 0xbc449c865f0702 0x106c150806b04f6)) (q (w 0x76a00fc0030e6e 0x9e422086110576 0x1ae1b1841b0242 0x20cc33a80671119) (w 0x1d6c20d81db0c22 0x2a7421840838e6e 0x7f4273811507a2 0x19d401f817700fe))) (q (q (w 0x73409181d703de 0x106c2078345024a 0x32c3ad85170ac2 0x7a2042c4330e6e) (w 0xf9a045c20711ea 0x22c14e87bb002a 0x12432a813f099e 0x56103836304f6)) (q (w 0x543b780850ee1 0x1a2c041820706b6 0x1d8c3b5875b00d6 0x1cdc00f87050836) (w 0xc3c0fb40158006 0x145c160817104a6 0x19d403380e28093 0x32c024875a80d7)))) (q (q (q (w 0x7c38280150093 0x230408682fe8107 0x176430881ff1186 0x1e9c23640858242) (w 0x18b40ee408b85c6 0x230c460810d0b76 0x2143c681210836 0x26605f8230812f)) (q (w 0xdc0c5897f0ea1 0x6418b809900a2 0x284452b85c50b5e 0x1c1406589c10532) (w 0x18742f182bf03ea 0x5426f8085012e 0x22c33a8763003e 0xe04393808304f2))) (q (q (w 0x106c09083890ede 0x289201bc0030e6e 0x65c3a8408582f6 0x3e40af801d1202) (w 0x29c1cc825701de 0x2141fa809d044a 0x1c9c5088a57006e 0x145c1c083890ede)) (q (w 0xa742d786130eb6 0xfc09082bf03ea 0x18742f189c10532 0x1d8c00a84df012e) (w 0x19d400f87050196 0x106c04182790116 0x7600184330e6e 0xb9448084e907e9))))))))) (q (q (q (q (q (q (q (q (w 0x16c25b835d08a2 0xfc00e802100c2 0x18742f189c10532 0x145c0458675012e) (w 0x1c9c3b780cb0eb6 0x48413c83810712 0x7c382841b0ec6 0x137c21980030e6e)) (q (w 0xfa00ec083002a 0x2ada01bc78d11d6 0x103c0b4405b80c2 0x26fc01a868c80c3) (w 0x8ac4828148806b 0x153c14c8035042e 0xfd403686ff00c2 0x5406a805b010a))) (q (q (w 0xdc3c686750d16 0x22c00f87050196 0x10cc20d801d0106 0x1c9a01ac0030e6e) (w 0xc3b840378702 0x85c4df8164812f 0x21204cc6ff0456 0x1bc38a81d7007e)) (q (w 0x14cc1ea809900da 0x18402d86490ede 0x5404b80d5006a 0x20c04586750d16) (w 0xc39b841b0866 0x7c38280cb003a 0x81404640358eb6 0x15c1b2812305c6)))) (q (q (q (w 0x5a4084867500d2 0x5400f87050836 0x103c39b826d0106 0xd413d876f0ee2) (w 0x1d6c00e868b0006 0x1fc07d8184802b 0x237c08e81190d1a 0x7e1b78074803b)) (q (w 0x49c3498a6306f5 0x190a01ac401089e 0x3f433a8053012a 0x1dbc05480af023e) (w 0x1dac3b1833d006a 0x1d141dd82a10d16 0x9ac2ad4035802a 0xe043938035007f))) (q (q (w 0x1c1400a80030e6e 0x113c0938926806b 0x78c2ad4053867a 0x100c1dd800300a6) (w 0x543a28035066a 0xd60018737006e 0x44c04083ff0891 0x86403389211432)) (q (w 0x2a408f867506ee 0x1c143b186a90ede 0x543a283bb006a 0x5411d874480c3) (w 0x72a030c0610d16 0x18401b406981ea 0x1c9a030c0030e6e 0x543a280611196))))) (q (q (q (q (w 0x18600187370702 0x1d600a8a190e89 0x1dbc2df877f00ed 0x1a2c4d486a90b92) (w 0x8ec00a87450ec6 0xd438280750172 0x1a3201ac0150e8a 0xda034c96d00d2)) (q (w 0xd60018737006a 0xc00a826b0e6d 0x156c029839a80eb 0x543a283bb00ea) (w 0x178c0f440758e4e 0x14cc4ba86530532 0xffc200876f0ab6 0xeec01a807507aa))) (q (q (w 0x18410380150e8a 0x32c3b5872704f2 0xfc0294075806a 0xcd420183bb0e6e) (w 0x1a2c00180150e8a 0x1cdc1c0872700ea 0xc14a403f8006 0x23a029c0150e8a)) (q (w 0x9d40db80130546 0x21b44ac813302b2 0x1d441ea83df07e2 0x16fc3bf86570a66) (w 0x176c25087270f1a 0x19c441683810bb2 0x18433a8205023e 0xa0c029803f09be)))) (q (q (q (w 0x1cdc00a821d0ede 0x264c01d40138006 0xfc1c0872706ee 0x4c02980030e6e) (w 0x543a2868b0eb6 0x290c12c86328077 0x1e342a681b701de 0xa640eb81170bc6)) (q (w 0x27e404086530c92 0xffc29983310856 0x1c9c065803b07aa 0x1dbc14180130702) (w 0xc39b875b043a 0x137c01a80150e8a 0x1122009c68b007e 0xb544b6806906d6))) (q (q (w 0x9ec31387510196 0x1aa420183350ede 0x18410280570776 0x543a2803f0026) (w 0x85c452403b806a 0x29040fe805b00de 0xb440fe40538196 0x2984065896d0102)) (q (w 0x8b40844069880e 0x12ec27d861b0382 0x145c009847d05ca 0xdac18080350196) (w 0xfc26a80150e8a 0x114441f81df0eb6 0x4c3ad803f08fa 0x1532037c0350196)))))) (q (q (q (q (q (w 0x18f203ac2b70f66 0xa6408e8045010e 0x1bc43384cb00ea 0x189c3a8847d08a2) (w 0x15c3ad851704f6 0x1dbc33a80cb040a 0x18401f800300b2 0x11601a80150e8a)) (q (w 0xa7432c877f0479 0x6dc03a854b0546 0x20fc43381850996 0x189c3a8847d08a2) (w 0x10ac14d803b0e4e 0x145c13d84df082a 0x32c10280570eb6 0xc02c876f0cea))) (q (q (w 0x1d14030803f0026 0xda01dc035002a 0x1cdc01d80450806 0x543a280130006) (w 0x8ac08782d08077 0x14c4b6807113c6 0xc0098059006a 0x543a2803b06ee)) (q (w 0xec1bb8069007e 0x543a2803f0026 0x47c0544013806a 0x41de871e802b) (w 0x32c15d8190806b 0xac37e896713b2 0x4c00083631106 0x9e400181b90836)))) (q (q (q (w 0x4c00080350eb2 0x1a2400181b90702 0x1a2409080130002 0xae18180130002) (w 0x277201aca8d0065 0x248c441403b80ce 0x38400980030002 0x19ba01fc4330026)) (q (w 0xe0438f803b002a 0xee00087550dfa 0xa402a80fd0151 0x43aa80010dfa) (w 0xac009803f0076 0xca014c0030372 0xc0dc8381044e 0xa601580290026))) (q (q (w 0x3841c089230e49 0x180a019c0130866 0x4c1df875f002a 0xc0dc80290066) (w 0x274438140158056 0xac0098029002a 0x540608012802b 0xef406180e6802b)) (q (w 0x162445786fc8053 0x2e433d402b8002 0xc0c00983bd0056 0x52015c0030372) (w 0x1c7a00ac02b0476 0x4c015c0010702 0x5600181b9002a 0x2a019c7a70341))))) (q (q (q (q (w 0x18e419e830b1056 0xa438f403b8772 0x1a22014c0130002 0xd437e80890f86) (w 0xc0dc80150aa6 0xd60098001077a 0x401a88af0061 0xef4014801509be)) (q (w 0xa600982370026 0x54018c5590075 0x1c7c01483030026 0x6e2009c0130002) (w 0xe0400940158702 0x17aa001c0030372 0x174a009c2e70036 0x230c460890d1596))) (q (q (w 0x10bc46f401b8242 0xd617583f48053 0x53415381e5134d 0x694008403b8006) (w 0xbec1d8814d000e 0xf3c1fa40078006 0x4628a824b05d2 0x8a01fc0d3033d)) (q (w 0x8e00189290a22 0x12c17d80110eb5 0x72401183b1138e 0xc0c389808023) (w 0x116001812e8047 0x132c15a816f0f0d 0x106c15087a10eb6 0x1a2c0d7812106c6)))) (q (q (q (w 0x29a4001814d0422 0x58c022876b0e0a 0x53401d81ad02aa 0x27fc473403b8006) (w 0x754432850109ae 0xc011840f030e 0x18cc2f189ec8047 0xcc413e82710c3a)) (q (w 0x12c410802f087a 0x23e2017c12107aa 0x484150841b04da 0x9f41388aae808b) (w 0x1a340c283e907b6 0x1494293879f11f2 0x48401780450a8a 0xd7416a80230d16))) (q (q (w 0x11f42288017001e 0x12dc26f841b0eb6 0xc01d82ed0542 0x154c1de8246801f) (w 0x8cc3ad40238006 0x3c3828003005f 0x4843e2400f8046 0x82c3ad868b0442)) (q (w 0x1dac2b0820706c6 0x3c20d84330076 0x24c33740238006 0x106c1508759152a) (w 0x11649886fc8077 0x8c00083bd0076 0x87c52e400f801e 0x3e00781b88047))))))) (q (q (q (q (q (q (w 0x4400788a90605 0xf2c1d2400f8392 0x694145800b07ea 0x1c1d889c705f6) (w 0x6e41958003029a 0x38c02e8674800f 0x16a447c80b90246 0xa2c136841b0542)) (q (w 0x1c001814d02c6 0x17c0238192800f 0xa5c16c81bf07ea 0x8ec145839702e6) (w 0x14b41dd816302aa 0xc0c001814d001e 0x23240204007800e 0x6e419582fb0eb6))) (q (q (w 0xee00182548023 0x3d436289bf0519 0x10608b881710fa 0x23ec345803b01b1) (w 0x197433a80b90f4a 0xa8417880730b52 0x11e007803b8836 0x1acc09984a112b1)) (q (w 0xa0408f8205031e 0x205c27b80228097 0x19d4040801f1576 0x113422483d50096) (w 0x5c11d868b12da 0x3c120875b08a2 0xac4005836b0542 0x11c18183bb0c8e)))) (q (q (q (w 0x47c430401f8006 0x49a011c00f0502 0x19d2025c3bb0806 0x11341ea8a630046) (w 0x12c345896d024e 0x3c296801f0ab6 0xeec32382b10016 0x1c00880470606)) (q (w 0xc28c803e800f 0x1c0178704801f 0x27d42d440078006 0x322008c41b0542) (w 0xef407380ed0142 0xc841224007800e 0xa9c0a6805f033a 0x1940c0401f8006))) (q (q (w 0xc1400f802387ea 0xa9c0a6828b034a 0xc940c2401f8006 0x6640d9816d035e) (w 0xbe001805f033a 0xbf40cc816f035d 0xbc1fa802300ca 0x1d6a011c0030516)) (q (w 0x5340e48023056a 0xc219801f0ac2 0x14b418f875a8047 0x7e001801f0046) (w 0x1a240c383610289 0x8e00183d507ca 0x6e090801b0629 0x80c48e83370d89))))) (q (q (q (q (w 0x612017c003030e 0x1e9400d403f91fe 0x6bc01f40478bc6 0xcc380403f89ae) (w 0x7ac06680d90cea 0xc15086bb0d16 0x1c9c38281c907c6 0xfa019c007003e)) (q (w 0x1d6c33b81e1002e 0xc0038033096e 0x55c01a40178e6e 0x10c0a28501085e) (w 0x7ac26985950a82 0x7e2019c003030e 0x9cc0de808f0b6e 0x1b7a01ac4a90956))) (q (q (w 0x12a417f80350f12 0xe4445841d082e 0xd61b1820707c6 0x7405285af0011) (w 0x1b54464800b0c7e 0x16c25084c30982 0x1a2c0f5803303e6 0x1c0415e86750242)) (q (w 0x1c14150876b040e 0xc06684330ac2 0x1a2c07f87568013 0x1b543ad84a10066) (w 0x177c2f0863b0f4a 0x158401a81c90012 0x1d8c21984530542 0xd8c00387270e0a)))) (q (q (q (w 0x7c00b87370ed6 0xe3c05580128013 0x2400380368027 0x5e14484648013) (w 0x72400387c10e49 0x43518758803b 0x741c081b90392 0x1c11c401d8012)) (q (w 0x6e4019c381003f 0xd60048489134a 0x1c941c0804d0371 0x1c00e852d006a) (w 0x6e200ec0090866 0x8a01ac381019e 0x110c36a84a1004a 0x1e9406383b706c6))) (q (q (w 0xaf42ef85e10c76 0x41508035040e 0xe040dc81c9003a 0x842011c009003e) (w 0x5a012c003004a 0xd8c221861303ca 0x74004814d054a 0x83a00bc00307c6)) (q (w 0x16bc30282bd070a 0x187430984950bc6 0x81c1b18443108e 0x8c00b83e30d7e) (w 0x1a2200bc01f003a 0x41db80c7004a 0xe040dc81210012 0x5e00b801f0392)))))) (q (q (q (q (q (w 0x2400a84df00f9 0x7c00b852d003a 0x2600480010dfa 0x57200bc00302a9) (w 0xc0b3401d8006 0x8e0018172803f 0x4aa012c003030d 0xc0cf40358006)) (q (w 0xfe00181aa8073 0x70a021c0030359 0xc0d7404b8006 0x15600181ea80a7) (w 0x7c202bc003038d 0xc10840598006 0x17e001822080bb 0x8ca030c0030435))) (q (q (w 0xc0a940658006 0x1be001829080d3 0xf2038c0030295 0xc09e403d8006) (w 0x1d6001824680e7 0xb0a03bc003039d 0xc17e407d8006 0x21600182148107)) (q (w 0xc9a001c0030281 0xc0a043c0e51296 0x43b540098012 0x8c0c240898eb2) (w 0x2623a80088117 0x24422589a30009 0x1a2c21483b50992 0x240038770800b)))) (q (q (q (w 0x1e003800904fe 0xe2004c189004d 0x1c28c80590d22 0x14641548068804f) (w 0x13201ac007006a 0x9c06f80351112 0x1dc0bf4035800e 0x19400f8059018a)) (q (w 0xecc4e580070a32 0x6e40038027006a 0x275c48140078066 0x1c45983b1019a) (w 0x1c416d80e2804f 0xce066805d00aa 0x9e0dc80270e4d 0x205a00bc071002d))) (q (q (w 0xdbc21780810d8a 0x7b42c6859a806b 0x11641c281bb0006 0xb2c302838f0aea) (w 0xe6031879e8007 0x19d402783e312f1 0xcc08380e30392 0x3343a882cb00aa)) (q (w 0x17440014033800e 0x1aa001c61d0c26 0x1a2c1f280030342 0x1c06687510066) (w 0x19d402a81068067 0xcc09081230d16 0xce38282a1019a 0x16c40788fd005d))))) (q (q (q (q (w 0x26dc449402f80aa 0x1443fc404d8e02 0x5841fa88f70032 0x10447781bd00f6) (w 0x10742e982ff04e6 0x18c1048861082a 0xd401781c90072 0xe2c02a805b0eb6)) (q (w 0x33415088bf0ec6 0x1d44165804d0cea 0x4a00cc0070e0a 0x76418988c30fea) (w 0x181422c8575026e 0x6a009c3e50596 0x4a00dc5db0c26 0x1e7c20e801b0d76))) (q (q (w 0x22fc00c868b07ca 0x1d4438282a10ec6 0x4e003876b0066 0x4ec1c283910b95) (w 0x19643bf845911b6 0x8d200cc2a10f62 0x1b408181a701e6 0x1fc03d803f07ea)) (q (w 0x116c00c84150082 0xd401781c907c6 0x154066805b010e 0x19d400981210d16) (w 0x1c141c58033009a 0x1dac3a882cb0ec6 0x1cc1434013800e 0x1c012805d00de)))) (q (q (q (w 0xa419f80a48033 0x11e447e842f0102 0x19d4066805500b6 0x1c140128019009a) (w 0xa00cc00709be 0x484221887f040e 0x72400c868b07ca 0x137c00683630ac2)) (q (w 0x1d4401382cb0026 0x1c3a287050542 0x3625e84408007 0x126c39b800f0005) (w 0x4e0c189a48007 0xc0dc40198002 0x6e00387508007 0x9634583eb05a5))) (q (q (w 0x14c0c280230039 0x8e160819b010a 0x8433a83650019 0x1a2c3ad81210046) (w 0x1c001841b00c2 0xc1c081c90e4e 0x22c02b400d8ed6 0x86160819b010a)) (q (w 0x8403382e30ce9 0x1ec432e87a5004a 0x1dac001841b0eb6 0x124382400d801a) (w 0x148a006c00d0ed6 0x7243ac829f0aa6 0x5411c800d0002 0x4c200ac003073a)))))))) (q (q (q (q (q (w 0xa7c2908505002e 0x1d200bc3bd000e 0x3400b89950abe 0x361c580150a5a) (w 0xc00ac3810471 0x1972006c00d002f 0x1a2c3d8865f008e 0xc3b1841b00c2)) (q (w 0x1f442e80528043 0x84382801f0047 0xc01b800d0392 0x180401685688043) (w 0x10c025822902b6 0xec382801f007a 0x8400680070006 0x3401b8002801b))) (q (q (w 0xc1de8010801b 0x8600080448023 0xa008c00d0022 0x36008800d0056) (w 0x184345812102a1 0xc006841b0392 0x4600183810e4e 0x1c1400f80230391)) (q (w 0x247416f40118022 0x20c1ea86750732 0x1e9413685c71066 0x19743f0868b0efe) (w 0x1ec4150873f0cb2 0x1c20d801b0946 0x8e008800d0006 0x9b43f085b50eb5)))) (q (q (q (w 0x1a2c02b816b003a 0x128c382873f003e 0xc20d80230036 0xa00ec011001a) (w 0x7600e80110076 0x7c02f82290fc1 0x6c25187050eb6 0x34001801d0836)) (q (w 0x4600180370022 0xa843448121029d 0x18400080030836 0x8400881c9001a) (w 0xef403a40038022 0xc296855f0022 0xc0c00b800d09be 0x33446380ea8007))) (q (q (w 0x46001800d876a 0x1e42ab817d0611 0x280c3b583b50852 0x2a00bc0030392) (w 0x1d6c0488a61135a 0x10a411f83b50166 0x22b4481400b819a 0x1c1da872701ca)) (q (w 0x19d4004875a8037 0x1a2c00d83ef040a 0x8fc21480cd0016 0x4400b8003076a) (w 0x2400c876a8013 0x1c12004c0070022 0x8fc009400b801e 0x44004800b0002))))) (q (q (w 0x260dc80070006 0xc00383bb02f1 0xc400480370017 0x5400440138006) (w 0x78a004c0890026 0x4e0e480030146 0x12743ad82810009 0xc3a88011040e)) (q (w 0x2426f852d0ab6 0x1c1400981b9000e 0x1400781b8800b 0x26940c1800c800b) (w 0x6e4000800909be 0x60038003000a 0x800b0029 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h28 h32 h36 h41 h44 h51 h52 h58 h59 h63 h64 h74 h76 h79 h80 h92 h100 h122 h127 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u105 := (R u41 Z2064 41)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u41 Z2924 41) 57)
  have u49 := (R u57 (R u41 Z2926 41) 57)
  have u25 := (R u57 (R u41 Z2928 41) 57)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u41 (R u37 (R u1 Z1677 1) 37) 41)
  have good : Claims4 f s2692195 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1195,Z2367,Z3670⟩,⟨(R u79 Z335 79),(R u32 Z1516 32),Z2677,Z3950⟩,⟨Z717,(R u101 Z1889 101),(R u121 Z2935 121),Z4060⟩,⟨Z988,(R u57 (R u41 Z2067 41) 57),Z3372,Z988⟩⟩,⟨⟨(R u1 Z44 1),(R u121 Z1271 121),(R Z2404 u15 15),Z3776⟩,⟨(R u1 Z417 1),(R u63 (R u32 Z1560 32) 63),Z2753,Z3997⟩,⟨(R u32 Z793 32),(R u101 Z1934 101),(R (R Z3102 u92 92) u122 122),Z4118⟩,⟨(R u21 Z1045 21),Z2205,Z3501,(R u21 Z1045 21)⟩⟩,⟨⟨(R u65 Z118 65),Z1341,(R (R Z2460 u44 44) u64 64),Z3854⟩,⟨(R (R Z534 u12 12) u15 15),(R u101 (R u65 Z1692 65) 101),Z2796,Z4014⟩,⟨Z904,(R u101 Z1985 101),(R Z3206 u122 122),Z4136⟩,⟨(R u85 Z1105 85),(R Z2270 u100 100),Z3566,(R u85 Z1105 85)⟩⟩,⟨⟨(R u76 Z178 76),(R u85 Z1484 85),Z2586,Z3898⟩,⟨(R u76 Z600 76),Z1765,Z2862,Z4039⟩,⟨Z941,Z2025,(R (R Z3315 u96 96) u127 127),Z4155⟩,⟨(R u85 Z1156 85),Z2340,Z3618,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1201,Z2371,Z3718⟩,⟨Z358,Z1533,Z2684,(R Z3954 u51 51)⟩,⟨(R (R Z723 u74 74) u80 80),(R u101 Z1895 101),(R u121 Z2941 121),Z4082⟩,⟨(R (R Z1011 u28 28) u52 52),(R u57 (R u41 Z2080 41) 57),Z3399,(R (R Z1011 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z67 65),Z1282,(R u79 Z2415 79),Z3810⟩,⟨Z465,(R u79 Z1591 79),Z2767,Z4001⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1938 101),(R u121 Z3150 121),Z4122⟩,⟨(R u85 Z1060 85),(R Z2219 u105 105),Z3510,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1366 u28 28) u59 59),(R Z2483 u80 80),Z3873⟩,⟨(R u79 (R u76 Z543 76) 79),(R u36 Z1724 36),Z2804,Z4023⟩,⟨Z922,(R u101 Z1995 101),(R u63 Z3231 63),(R Z4141 u51 51)⟩,⟨(R u85 Z1109 85),(R u37 Z2291 37),Z3574,(R u85 Z1109 85)⟩⟩,⟨⟨Z247,(R u85 Z1493 85),(R Z2592 u122 122),Z3907⟩,⟨(R (R u76 (R Z615 u74 74) 76) u92 92),Z1808,(R (R Z2884 u52 52) u64 64),(R Z4043 u51 51)⟩,⟨(R Z962 u51 51),Z2031,Z3321,Z4159⟩,⟨(R u85 Z1167 85),Z2344,Z3649,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1218,Z2375,Z3758⟩,⟨(R Z400 u80 80),Z1545,(R Z2696 u100 100),Z3982⟩,⟨(R u79 Z767 79),Z1905,(R u121 Z3028 121),Z4094⟩,⟨Z1025,Z2154,Z3425,Z1025⟩⟩,⟨⟨(R u1 Z90 1),(R (R (R Z1311 u25 25) u28 28) u58 58),(R Z2429 u127 127),Z3823⟩,⟨Z478,(R u32 Z1609 32),Z2776,Z4005⟩,⟨(R u85 (R u65 Z875 65) 85),Z1958,(R (R (R Z3180 u58 58) u61 61) u64 64),Z4127⟩,⟨(R u85 Z1066 85),(R u76 Z2253 76),Z3517,(R u85 Z1066 85)⟩⟩,⟨⟨(R u36 Z151 36),(R Z1390 u92 92),(R u121 Z2516 121),Z3877⟩,⟨(R u76 Z547 76),Z1729,(R u63 Z2826 63),(R Z4027 u51 51)⟩,⟨Z926,(R u101 Z1999 101),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R Z4145 u60 60)⟩,⟨Z1128,(R u101 Z2317 101),Z3579,Z1128⟩⟩,⟨⟨Z288,(R u32 Z1503 32),Z2641,Z3913⟩,⟨(R u79 Z645 79),(R Z1813 u100 100),Z2889,(R Z4047 u60 60)⟩,⟨Z971,Z2051,Z3326,Z971⟩,⟨(R u85 Z1171 85),Z2349,Z3654,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨Z35,Z1227,Z2387,Z3762⟩,⟨(R Z404 u80 80),Z1553,(R u101 (R u85 Z2736 85) 101),Z3990⟩,⟨(R (R u79 Z773 79) u80 80),(R u37 Z1911 37),(R u121 Z3041 121),Z4114⟩,⟨(R Z1039 u92 92),(R (R (R Z2168 u74 74) u105 105) u122 122),Z3452,(R Z1039 u92 92)⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R Z1337 u74 74) u92 92) u122 122),Z2444,Z3828⟩,⟨Z512,(R (R u32 (R Z1629 u28 28) 32) u64 64),Z2791,Z4010⟩,⟨Z898,(R u37 Z1970 37),Z3186,Z4131⟩,⟨(R u21 Z1077 21),Z2261,Z3525,(R u21 Z1077 21)⟩⟩,⟨⟨(R Z162 u12 12),(R (R Z1470 u25 25) u61 61),(R (R (R Z2565 u49 49) u52 52) u58 58),Z3882⟩,⟨Z554,Z1758,Z2851,(R Z4031 u60 60)⟩,⟨Z930,(R u36 Z2016 36),Z3307,(R Z4150 u51 51)⟩,⟨(R u21 Z1133 21),Z2332,Z3614,(R u21 Z1133 21)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u32 Z1512 32),Z2645,Z3942⟩,⟨(R u79 Z657 79),(R (R (R u36 Z1843 36) u44 44) u52 52),Z2906,Z4056⟩,⟨Z981,(R Z2058 u100 100),Z3333,Z981⟩,⟨Z1189,Z2361,Z3661,Z1189⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u32 Z1197 32),Z2368,Z3680⟩,⟨(R u79 Z343 79),Z1519,Z2678,Z3951⟩,⟨(R (R Z718 u74 74) u80 80),(R u101 Z1890 101),(R u121 Z2936 121),Z4061⟩,⟨Z989,(R u57 (R u41 Z2070 41) 57),Z3384,Z989⟩⟩,⟨⟨(R u65 Z62 65),(R u121 Z1274 121),Z2409,Z3778⟩,⟨(R u65 Z446 65),(R u63 (R u32 Z1562 32) 63),Z2764,Z3998⟩,⟨(R u32 Z797 32),(R u101 Z1935 101),(R (R Z3104 u92 92) u122 122),Z4119⟩,⟨(R u21 Z1046 21),Z2214,Z3505,(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R Z2461 u44 44) u64 64),Z3861⟩,⟨(R u79 (R u76 Z539 76) 79),(R u101 (R u65 Z1698 65) 101),Z2797,Z4017⟩,⟨Z906,(R u101 Z1986 101),(R Z3207 u122 122),Z4137⟩,⟨(R u85 Z1106 85),Z2276,Z3568,(R u85 Z1106 85)⟩⟩,⟨⟨Z179,(R u85 Z1487 85),(R Z2588 u122 122),Z3900⟩,⟨(R (R (R u76 (R Z612 u74 74) 76) u80 80) u92 92),(R u36 Z1770 36),Z2863,Z4040⟩,⟨Z944,(R u36 Z2028 36),Z3317,(R Z4156 u60 60)⟩,⟨(R u85 Z1157 85),Z2341,Z3619,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u32 Z1202 32),Z2372,Z3721⟩,⟨Z377,Z1536,Z2686,(R Z3958 u60 60)⟩,⟨(R u79 Z761 79),(R u101 Z1896 101),(R u121 Z2943 121),Z4084⟩,⟨(R (R Z1013 u28 28) u52 52),Z2117,Z3412,(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z68 65),Z1288,(R u79 Z2417 79),Z3816⟩,⟨Z466,(R u79 Z1596 79),Z2768,Z4002⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1939 101),(R Z3155 u127 127),Z4124⟩,⟨(R u85 Z1061 85),(R Z2220 u105 105),Z3512,(R u85 Z1061 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1378,(R Z2484 u80 80),Z3874⟩,⟨(R u79 (R u76 Z544 76) 79),(R u36 Z1726 36),Z2806,Z4024⟩,⟨Z923,(R u101 Z1996 101),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z4142⟩,⟨(R u85 Z1110 85),(R u101 Z2304 101),Z3575,(R u85 Z1110 85)⟩⟩,⟨⟨(R Z272 u5 5),Z1496,Z2630,Z3908⟩,⟨(R (R (R u76 Z616 76) u80 80) u92 92),Z1809,(R (R Z2885 u52 52) u64 64),Z4044⟩,⟨Z967,Z2045,Z3322,(R Z4162 u60 60)⟩,⟨(R u85 Z1168 85),Z2345,Z3651,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1220,Z2376,Z3759⟩,⟨(R Z401 u80 80),Z1546,(R Z2697 u100 100),Z3983⟩,⟨(R u79 Z768 79),(R u37 Z1906 37),(R u121 Z3029 121),Z4096⟩,⟨(R Z1036 u92 92),(R (R Z2164 u105 105) u122 122),Z3427,(R Z1036 u92 92)⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R Z1312 u25 25) u28 28) u58 58),Z2435,Z3825⟩,⟨Z479,(R u32 Z1620 32),Z2777,Z4006⟩,⟨Z883,(R u37 Z1960 37),(R (R (R Z3181 u58 58) u61 61) u64 64),Z4128⟩,⟨(R u85 Z1068 85),Z2255,Z3519,(R u85 Z1068 85)⟩⟩,⟨⟨(R u36 Z154 36),(R Z1391 u92 92),Z2541,Z3879⟩,⟨(R u76 Z548 76),Z1732,(R Z2829 u51 51),Z4028⟩,⟨Z927,(R u101 Z2000 101),Z3301,Z4146⟩,⟨Z1129,(R Z2325 u105 105),Z3591,Z1129⟩⟩,⟨⟨Z290,(R u32 Z1504 32),Z2642,Z3914⟩,⟨(R u79 Z647 79),(R Z1814 u100 100),Z2893,Z4048⟩,⟨Z972,Z2052,Z3327,Z972⟩,⟨Z1180,Z2356,Z3656,Z1180⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1230 u96 96),(R u63 Z2388 63),Z3763⟩,⟨(R Z405 u80 80),(R u32 Z1554 32),(R u101 (R u85 Z2742 85) 101),Z3992⟩,⟨(R (R u79 Z774 79) u80 80),(R u37 Z1913 37),(R Z3099 u122 122),Z4115⟩,⟨(R Z1040 u92 92),(R (R Z2169 u74 74) u122 122),Z3488,(R Z1040 u92 92)⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R Z1338 u74 74) u92 92) u122 122),(R (R Z2456 u44 44) u64 64),Z3829⟩,⟨Z528,(R (R u32 Z1630 32) u64 64),Z2792,(R Z4011 u60 60)⟩,⟨Z899,(R u37 Z1972 37),Z3199,Z4133⟩,⟨(R u21 Z1083 21),(R u76 Z2262 76),Z3540,(R u21 Z1083 21)⟩⟩,⟨⟨(R u76 Z172 76),(R u85 Z1475 85),(R (R Z2567 u52 52) u58 58),Z3883⟩,⟨(R u79 Z555 79),(R Z1759 u100 100),(R Z2856 u127 127),Z4032⟩,⟨Z932,(R u36 Z2017 36),(R (R Z3312 u96 96) u127 127),(R (R Z4151 u51 51) u60 60)⟩,⟨(R u21 Z1142 21),Z2333,Z3615,(R u21 Z1142 21)⟩⟩,⟨⟨(R u79 Z331 79),(R u32 Z1513 32),Z2646,Z3943⟩,⟨(R u79 Z660 79),(R (R (R u36 Z1844 36) u44 44) u52 52),Z2908,Z4057⟩,⟨Z982,(R Z2060 u100 100),Z3337,Z982⟩,⟨(R u32 Z1190 32),Z2362,Z3663,(R u32 Z1190 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u32 Z1199 32),Z2369,Z3708⟩,⟨(R u79 Z346 79),Z1525,Z2680,Z3952⟩,⟨(R (R Z719 u74 74) u80 80),(R u101 Z1891 101),(R u121 Z2938 121),(R Z4062 u60 60)⟩,⟨Z990,(R u57 (R u41 Z2074 41) 57),Z3385,Z990⟩⟩,⟨⟨(R u65 Z64 65),(R u121 Z1277 121),(R u79 Z2412 79),Z3780⟩,⟨(R u65 Z449 65),(R u63 Z1566 63),Z2765,Z3999⟩,⟨Z830,(R u101 Z1936 101),(R u121 Z3137 121),Z4120⟩,⟨(R u21 Z1053 21),(R Z2217 u105 105),Z3508,(R u21 Z1053 21)⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1364 u25 25) u28 28) u59 59),Z2472,Z3866⟩,⟨(R u76 Z541 76),Z1712,Z2802,Z4018⟩,⟨Z920,(R u101 Z1987 101),(R Z3209 u122 122),(R Z4138 u60 60)⟩,⟨(R u85 Z1107 85),(R u37 Z2278 37),Z3570,(R u85 Z1107 85)⟩⟩,⟨⟨(R u76 Z181 76),(R u85 Z1488 85),(R Z2589 u122 122),Z3901⟩,⟨(R (R u76 (R Z613 u74 74) 76) u80 80),(R u36 Z1774 36),(R (R Z2880 u52 52) u64 64),Z4041⟩,⟨Z953,(R u36 Z2029 36),Z3318,(R Z4157 u60 60)⟩,⟨(R u85 Z1159 85),Z2342,Z3620,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1214,Z2373,Z3752⟩,⟨Z379,Z1543,Z2688,Z3959⟩,⟨(R u79 Z764 79),(R u101 Z1898 101),(R (R u121 (R Z2945 u105 105) 121) u122 122),Z4088⟩,⟨(R (R Z1014 u28 28) u52 52),Z2135,Z3422,(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z71 65),Z1305,(R u79 Z2421 79),Z3820⟩,⟨Z469,(R (R Z1601 u96 96) u127 127),Z2770,(R Z4003 u51 51)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1941 101),Z3158,Z4125⟩,⟨(R u85 Z1062 85),(R Z2222 u105 105),Z3514,(R u85 Z1062 85)⟩⟩,⟨⟨Z139,(R Z1388 u92 92),(R Z2486 u80 80),Z3875⟩,⟨(R u79 (R u76 Z545 76) 79),(R u36 Z1727 36),(R u63 Z2814 63),Z4025⟩,⟨Z924,(R u101 Z1997 101),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z4143⟩,⟨(R u85 Z1111 85),(R u101 Z2310 101),Z3577,(R u85 Z1111 85)⟩⟩,⟨⟨Z284,Z1500,Z2636,Z3910⟩,⟨(R (R (R u76 (R Z617 u74 74) 76) u80 80) u92 92),Z1810,Z2887,Z4045⟩,⟨Z968,Z2046,Z3323,Z4163⟩,⟨(R u85 Z1169 85),Z2346,Z3652,(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1221,Z2382,Z3760⟩,⟨Z402,(R Z1548 u96 96),(R u37 (R u21 Z2710 21) 37),Z3984⟩,⟨(R (R u79 Z771 79) u80 80),(R u37 Z1907 37),(R u121 Z3039 121),(R Z4098 u60 60)⟩,⟨(R Z1037 u92 92),(R (R (R Z2166 u74 74) u105 105) u122 122),Z3428,(R Z1037 u92 92)⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1314 u28 28) u58 58),Z2437,Z3826⟩,⟨(R Z480 u12 12),(R u32 (R Z1627 u28 28) 32),Z2778,Z4008⟩,⟨Z894,(R u37 Z1961 37),(R (R Z3183 u58 58) u61 61),Z4129⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u76 Z2256 76),Z3521,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u36 Z157 36),(R Z1392 u92 92),(R (R (R Z2562 u49 49) u52 52) u58 58),Z3880⟩,⟨(R u79 Z550 79),Z1755,Z2838,Z4029⟩,⟨Z928,Z2009,Z3302,(R Z4148 u51 51)⟩,⟨(R u21 Z1130 21),Z2329,Z3596,(R u21 Z1130 21)⟩⟩,⟨⟨(R Z298 u69 69),Z1507,Z2643,(R Z3915 u60 60)⟩,⟨(R u79 Z648 79),(R (R (R u36 Z1839 36) u44 44) u52 52),Z2894,Z4054⟩,⟨Z979,Z2053,Z3328,Z979⟩,⟨Z1182,Z2358,Z3658,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u121 Z1265 121),(R u63 Z2390 63),Z3764⟩,⟨Z406,(R u63 (R u32 Z1557 32) 63),(R u101 (R u85 Z2745 85) 101),Z3995⟩,⟨(R (R u79 Z775 79) u80 80),(R u101 Z1932 101),(R (R Z3100 u92 92) u122 122),Z4116⟩,⟨(R Z1041 u92 92),Z2170,Z3495,(R Z1041 u92 92)⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1339 u74 74) u122 122),(R (R Z2458 u44 44) u64 64),Z3830⟩,⟨Z532,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2793,(R Z4012 u60 60)⟩,⟨Z901,(R u37 Z1974 37),Z3200,(R Z4134 u51 51)⟩,⟨(R u85 Z1103 85),(R u76 Z2265 76),Z3563,(R u85 Z1103 85)⟩⟩,⟨⟨Z173,(R u85 Z1481 85),Z2579,Z3885⟩,⟨(R u79 Z556 79),(R Z1760 u100 100),(R Z2858 u127 127),Z4034⟩,⟨Z934,Z2019,(R (R Z3313 u96 96) u127 127),(R Z4152 u51 51)⟩,⟨(R u21 Z1144 21),Z2335,Z3616,(R u21 Z1144 21)⟩⟩,⟨⟨Z332,(R u32 Z1514 32),Z2674,Z3944⟩,⟨Z684,(R u37 Z1873 37),Z2910,(R Z4058 u51 51)⟩,⟨Z983,(R Z2062 u100 100),Z3339,Z983⟩,⟨(R u32 Z1191 32),Z2365,Z3665,(R u32 Z1191 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u32 Z1200 32),Z2370,Z3716⟩,⟨(R Z349 u69 69),Z1532,Z2682,Z3953⟩,⟨(R (R Z720 u74 74) u80 80),(R u101 Z1894 101),(R u121 Z2939 121),Z4063⟩,⟨(R Z1010 u28 28),(R u57 (R u41 Z2076 41) 57),Z3395,(R Z1010 u28 28)⟩⟩,⟨⟨(R u65 Z65 65),(R u121 Z1280 121),Z2413,Z3783⟩,⟨(R (R Z455 u74 74) u105 105),(R u63 Z1571 63),Z2766,Z4000⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1937 101),(R u121 Z3138 121),(R Z4121 u60 60)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2218 u105 105),Z3509,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1365 u25 25) u28 28) u59 59),Z2482,Z3868⟩,⟨(R u76 Z542 76),(R u36 Z1723 36),Z2803,Z4021⟩,⟨Z921,(R u101 Z1988 101),(R Z3210 u122 122),Z4139⟩,⟨(R u85 Z1108 85),(R u41 (R u37 Z2287 37) 41),Z3572,(R u85 Z1108 85)⟩⟩,⟨⟨(R u76 Z184 76),(R u85 Z1490 85),(R Z2591 u122 122),Z3902⟩,⟨(R (R (R u76 (R Z614 u74 74) 76) u80 80) u92 92),(R (R Z1791 u33 33) u51 51),(R (R Z2881 u52 52) u64 64),Z4042⟩,⟨(R Z959 u51 51),(R u36 Z2030 36),Z3319,Z4158⟩,⟨(R u85 Z1166 85),Z2343,Z3644,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1215,Z2374,Z3756⟩,⟨Z392,Z1544,Z2691,Z3981⟩,⟨(R u79 Z765 79),(R u101 (R Z1904 u69 69) 101),(R u121 Z3027 121),(R Z4090 u51 51)⟩,⟨(R (R Z1015 u28 28) u52 52),(R (R Z2143 u44 44) u58 58),Z3424,(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨(R Z87 u74 74),(R (R (R Z1310 u25 25) u28 28) u58 58),(R u79 Z2426 79),Z3821⟩,⟨Z476,(R u32 Z1608 32),Z2771,(R Z4004 u51 51)⟩,⟨(R u85 (R u65 Z873 65) 85),Z1957,(R (R (R Z3179 u58 58) u61 61) u64 64),(R Z4126 u51 51)⟩,⟨(R u85 Z1065 85),Z2252,Z3515,(R u85 Z1065 85)⟩⟩,⟨⟨Z141,(R Z1389 u92 92),(R Z2487 u80 80),Z3876⟩,⟨(R u76 Z546 76),(R u36 Z1728 36),(R u63 Z2815 63),Z4026⟩,⟨Z925,(R u101 Z1998 101),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z4144⟩,⟨(R u85 Z1112 85),(R u101 Z2311 101),Z3578,(R u85 Z1112 85)⟩⟩,⟨⟨Z287,(R u32 Z1501 32),Z2639,(R Z3911 u51 51)⟩,⟨Z618,Z1811,Z2888,Z4046⟩,⟨Z969,Z2047,Z3325,(R Z4165 u60 60)⟩,⟨(R u85 Z1170 85),Z2348,Z3653,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1224,(R u63 Z2385 63),Z3761⟩,⟨(R Z403 u80 80),(R Z1550 u96 96),(R u37 (R u21 Z2716 21) 37),Z3985⟩,⟨(R (R u79 Z772 79) u80 80),(R u37 Z1908 37),(R u121 Z3040 121),Z4100⟩,⟨Z1038,(R (R (R Z2167 u74 74) u105 105) u122 122),Z3430,Z1038⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1336 u92 92) u122 122),Z2439,Z3827⟩,⟨(R Z481 u12 12),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2790,Z4009⟩,⟨Z896,(R u37 Z1969 37),(R (R Z3184 u58 58) u64 64),(R Z4130 u60 60)⟩,⟨Z1076,(R u76 Z2259 76),Z3524,Z1076⟩⟩,⟨⟨(R u36 Z160 36),Z1393,(R (R (R Z2563 u49 49) u52 52) u58 58),Z3881⟩,⟨(R u79 Z551 79),Z1756,Z2839,Z4030⟩,⟨Z929,Z2011,Z3304,(R Z4149 u51 51)⟩,⟨(R u21 Z1131 21),Z2330,Z3603,(R u21 Z1131 21)⟩⟩,⟨⟨(R (R Z322 u5 5) u15 15),(R u32 Z1511 32),Z2644,Z3941⟩,⟨Z651,(R (R (R u36 Z1842 36) u44 44) u52 52),Z2900,Z4055⟩,⟨Z980,Z2057,Z3331,Z980⟩,⟨(R u32 Z1187 32),Z2359,Z3660,(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u121 Z1268 121),(R u63 Z2399 63),Z3775⟩,⟨(R u1 Z408 1),(R u32 Z1558 32),(R u101 (R u85 Z2746 85) 101),Z3996⟩,⟨(R u32 Z791 32),(R u101 Z1933 101),(R (R Z3101 u92 92) u122 122),(R Z4117 u51 51)⟩,⟨(R u21 Z1044 21),(R (R Z2195 u44 44) u59 59),Z3500,(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R Z1340 u74 74) u92 92) u122 122),(R Z2459 u64 64),Z3832⟩,⟨(R (R Z533 u12 12) u15 15),(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2794,Z4013⟩,⟨Z903,Z1983,(R Z3205 u122 122),Z4135⟩,⟨(R u85 Z1104 85),(R u76 Z2268 76),Z3564,(R u85 Z1104 85)⟩⟩,⟨⟨(R u76 Z175 76),(R u85 Z1482 85),Z2583,Z3886⟩,⟨(R u79 Z557 79),(R Z1761 u100 100),Z2859,Z4037⟩,⟨Z936,(R u36 Z2022 36),(R (R Z3314 u96 96) u127 127),Z4154⟩,⟨Z1154,Z2339,Z3617,Z1154⟩⟩,⟨⟨(R u79 Z334 79),(R u32 Z1515 32),Z2675,Z3945⟩,⟨Z692,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2911,Z4059⟩,⟨Z985,(R Z2063 u100 100),Z3352,Z985⟩,⟨(R u32 Z1193 32),Z2366,Z3668,(R u32 Z1193 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
