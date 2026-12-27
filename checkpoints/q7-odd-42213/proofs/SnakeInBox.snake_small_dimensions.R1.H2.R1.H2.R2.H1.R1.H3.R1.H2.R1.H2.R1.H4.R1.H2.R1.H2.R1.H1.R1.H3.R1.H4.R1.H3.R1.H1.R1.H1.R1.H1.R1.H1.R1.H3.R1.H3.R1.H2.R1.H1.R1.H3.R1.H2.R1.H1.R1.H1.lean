import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2753263 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10470015004) (lf 57349) (lf 57349)) (lf 1433763) (lf 6107619411) (lf 2056403)) (node (node (lf 95117487743109) (lf 14227955796) (lf 95117487743109) (lf 95117487743109)) (lf 12550824083) (lf 14698569883) (lf 3227907)) (node (lf 18790662152) (lf 1564859) (lf 1843297) (lf 3408193)) (node (lf 55528894308389) (lf 1695939) (lf 136904835916005) (lf 3506535))) (node (node (node (lf 872488965) (lf 15436374118) (lf 872488965) (lf 872488965)) (lf 11611185293) (lf 121510599237829) (lf 140754200363224)) (node (node (lf 114908697059469) (lf 15772418144) (lf 114908697059469) (lf 114908697059469)) (lf 846777897163456660) (lf 68725718556749) (lf 3358995)) (node (lf 156136825397274) (lf 5704818693) (lf 141302345441489) (lf 3490121)) (node (lf 6641602578041397330052) (lf 14027432077) (lf 2056427) (lf 3408249))) (node (node (node (lf 1105927) (lf 125355600674856) (lf 1105927) (lf 1105927)) (lf 11879702671) (lf 119311441748119) (lf 1711436586065690716)) (node (node (lf 10134659219) (lf 16644923512) (lf 10134659219) (lf 10134659219)) (lf 16711622837) (lf 123709890928845) (lf 3522845)) (node (lf 12819112091) (lf 5839052807) (lf 59930162274341) (lf 3408215)) (node (lf 11745419399) (lf 100949364644900102929432590) (lf 1067481769849749676) (lf 3383707))) (node (node (node (lf 1122313) (lf 138550545711156) (lf 1122313) (lf 1122313)) (lf 401449) (lf 136354006221012) (lf 1153060608667254972)) (node (lf 954848892909928580) (lf 103916399665309) (lf 69825498701911) (lf 3162411)) (node (lf 15100813469) (lf 180325276237892) (lf 61029808136231) (lf 3473761)) (node (lf 128104984289445) (lf 6510223437) (lf 7449976881) (lf 136349106503696)))) (node (node (node (node (lf 1161947396767268868) (lf 12080930868) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 1925307) (lf 14295916691) (lf 1728691)) (node (node (lf 95118293049477) (lf 14228111444) (lf 95118293049477) (lf 95118293049477)) (lf 20669964338) (lf 53332555817045) (lf 3326211)) (node (lf 1270064576834273307) (lf 2621502) (lf 193520556818512) (lf 3522881)) (node (lf 88253503491431971867082756) (lf 1053962173398220994) (lf 136355080093924) (lf 3162479))) (node (node (node (lf 4630814725) (lf 1925283) (lf 4630814725) (lf 4630814725)) (lf 15906218125) (lf 972894631594852500) (lf 2056315)) (node (node (lf 114908697043081) (lf 126459138850916) (lf 114908697043081) (lf 114908697043081)) (lf 12819308695) (lf 105181121531399715726983244) (lf 3375385)) (node (lf 103914386186381) (lf 11953940565911115702276) (lf 8302034753247350751392) (lf 3244363)) (node (lf 1368103) (lf 15906611405) (lf 7315693613) (lf 3506553))) (node (node (node (lf 2617434119) (lf 136350717116456) (lf 2617434119) (lf 2617434119)) (lf 16040452263) (lf 122609976631495) (lf 208915598770268)) (node (node (lf 10403111059) (lf 1925246) (lf 10403111059) (lf 10403111059)) (lf 1531963) (lf 123709890863261) (lf 3326245)) (node (lf 12819062935) (lf 56630687883271) (lf 1603340847750348836) (lf 3539287)) (node (lf 1384489) (lf 14027448463) (lf 7449927759) (lf 3506559))) (node (node (node (lf 2751537157) (lf 15033983072) (lf 2751537157) (lf 2751537157)) (lf 97318390276241) (lf 6376104027) (lf 1720444884832075870)) (node (lf 5838659603) (lf 139100905971885) (lf 105785658228184424664186958) (lf 3309867)) (node (lf 303139) (lf 180325276221448) (lf 1612349146650951718) (lf 3228003)) (node (lf 8560118009301034123428) (lf 6510223377) (lf 202317522370608) (lf 92369446043676)))) (node (node (node (node (lf 1597573) (lf 14228414548) (lf 1597573) (lf 1597573)) (lf 7315267629) (lf 8043744303020015894674) (lf 3080313)) (node (node (lf 9731956871) (lf 14362173526) (lf 9731956871) (lf 9731956871)) (lf 103916265447589) (lf 51133398294557) (lf 3482023)) (node (lf 14698127515) (lf 1614019) (lf 123710025179345) (lf 3293509)) (node (lf 125905692598437) (lf 7315529805) (lf 1925227) (lf 3441009))) (node (node (node (lf 13221568645) (lf 16912769148) (lf 13221568645) (lf 13221568645)) (lf 4228259887) (lf 52232641470535) (lf 8523833435)) (node (node (lf 7674638256168252850316) (lf 138553766936676) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12013854871) (lf 105181121517887267174711324) (lf 3490073)) (node (lf 103914386137229) (lf 125908377182341) (lf 9445746396616225063072) (lf 3359055)) (node (lf 10846892702916925472774) (lf 5436465223) (lf 68726792429645) (lf 3375485))) (node (node (node (lf 11208302727) (lf 116560312827956) (lf 11208302727) (lf 11208302727)) (lf 1450033) (lf 972895731106496662) (lf 139105067180221)) (node (lf 99516339626131) (lf 12819341499) (lf 139103053717661) (lf 3309863)) (node (lf 14966841487) (lf 127007486173319) (lf 130307497435301) (lf 3293533)) (node (lf 1333088032240467976) (lf 16040845519) (lf 7449731119) (lf 98965710602256))) (node (node (node (lf 139273) (lf 1925315) (lf 139273) (lf 139273)) (lf 1466419) (lf 8255168603) (lf 14093884496544365527102)) (node (lf 14429642899) (lf 1135011022429913260) (lf 123710025195735) (lf 3391797)) (node (lf 1351843) (lf 745551) (lf 128108608413863) (lf 3424613)) (node (lf 8560118009301034107016) (lf 123709085556881) (lf 1007715) (lf 117658213859356)))) (node (node (node (node (lf 1335443) (lf 15033720928) (lf 1335443) (lf 1335443)) (lf 11879686309) (lf 186922681647172) (lf 141303956185305)) (node (node (lf 13892706439) (lf 14362329174) (lf 13892706439) (lf 13892706439)) (lf 846777897163571364) (lf 53332555767837) (lf 3244301)) (node (lf 981886983818403986) (lf 1613893) (lf 123709890961617) (lf 3375433)) (node (lf 99517413499013) (lf 7315496973) (lf 1007723) (lf 3359091))) (node (node (node (lf 11074183301) (lf 13087604776) (lf 11074183301) (lf 11074183301)) (lf 7449600047) (lf 1540282755446358038) (lf 16846119099)) (node (node (lf 1812127763) (lf 136354877866086) (lf 1812127763) (lf 1812127763)) (lf 101167016493206) (lf 123709890977949) (lf 3293467)) (node (lf 8117288054694580748428) (lf 1630279) (lf 15504023779) (lf 3473749)) (node (lf 127005338443943) (lf 7449731143) (lf 139104127590573) (lf 3473789))) (node (node (node (lf 11208417415) (lf 126455917625396) (lf 11208417415) (lf 11208417415)) (lf 3288703017) (lf 136903762043093) (lf 1153060609606910172)) (node (lf 117108525670533) (lf 16845889723) (lf 1826911) (lf 3424553)) (node (lf 999903581619568782) (lf 1035941177349128326) (lf 1062975421309026468) (lf 3318163)) (node (lf 92919941079177) (lf 1712209) (lf 131407143362735) (lf 123154966773776))) (node (node (node (lf 92368171745412) (lf 117661971955796) (lf 92368171745412) (lf 92368171745412)) (lf 12550840499) (lf 16846135515) (lf 17249009888)) (node (lf 1761431) (lf 1564735) (lf 15101321423) (lf 3522869)) (node (lf 1351717) (lf 1695949) (lf 1071984270166999206) (lf 3359079)) (node (lf 1433773) (lf 1728595) (lf 811059) (lf 10469859356))))) (node (node (node (node (node (lf 155653) (lf 11274616867) (lf 155653) (lf 155653)) (lf 1532079) (lf 5839151123) (lf 2056371)) (node (node (lf 95118293082253) (lf 15772319828) (lf 95118293082253) (lf 95118293082253)) (lf 1482805) (lf 16846119067) (lf 3252619)) (node (lf 18790662152) (lf 1564847) (lf 53332690051153) (lf 3440961)) (node (lf 55528088969221) (lf 1794255) (lf 128108608659625) (lf 3539303))) (node (node (node (lf 2483101701) (lf 876579) (lf 2483101701) (lf 2483101701)) (lf 15906218149) (lf 119311307415701) (lf 140754200363192)) (node (node (lf 114908697059465) (lf 136354475212896) (lf 114908697059465) (lf 114908697059465)) (lf 12416606375) (lf 51132995575837) (lf 3227927)) (node (lf 156136825397260) (lf 6778560517) (lf 123709622460577) (lf 3539273)) (node (lf 8412526040113757855906) (lf 14832738501) (lf 1941613) (lf 3424633))) (node (node (node (lf 1543577607) (lf 126455112319016) (lf 1543577607) (lf 1543577607)) (lf 16040468655) (lf 122610110881991) (lf 208915598884972)) (node (node (lf 10403094675) (lf 16912449643) (lf 10403094675) (lf 10403094675)) (lf 16711622825) (lf 139103322218709) (lf 3178789)) (node (lf 12819112087) (lf 6912794631) (lf 1603340847750594628) (lf 3424599)) (node (lf 15503581351) (lf 14027448519) (lf 1135037413930401964) (lf 3408255))) (node (node (node (lf 2751537159) (lf 12080627764) (lf 2751537159) (lf 2751537159)) (lf 3288670225) (lf 136354476007638) (lf 69827243663455)) (node (lf 954862087049461892) (lf 139100906021045) (lf 69825498701903) (lf 3195179)) (node (lf 15100813457) (lf 1477224662940811272) (lf 1612349146651181126) (lf 3490145)) (node (lf 128104447385737) (lf 663629) (lf 7449747505) (lf 9664708624)))) (node (node (node (node (lf 1106053) (lf 1597475) (lf 1106053) (lf 1106053)) (lf 1053944579064430754) (lf 14698602707) (lf 137454121795762)) (node (node (lf 112711552966797) (lf 123159664394326) (lf 112711552966797) (lf 112711552966797)) (lf 169328347856932) (lf 68725987057755) (lf 3350935)) (node (lf 1270064576834265106) (lf 21475344432) (lf 193520556802128) (lf 3547567)) (node (lf 88255274378863047984037892) (lf 1679437) (lf 128108541542568) (lf 3285391))) (node (node (node (lf 9463472261) (lf 16643981347) (lf 9463472261) (lf 9463472261)) (lf 8707709976289488437388) (lf 990909030104334484) (lf 8523849851)) (node (node (lf 6493974569610265067656) (lf 15301697636) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12416508055) (lf 105180088500219139439820828) (lf 3408153)) (node (lf 121506572230797) (lf 125908377247941) (lf 9445746397716005191840) (lf 3260747)) (node (lf 25841275035655) (lf 15906480269) (lf 8389501005) (lf 3539321))) (node (node (node (lf 4764917767) (lf 138549740404776) (lf 4764917767) (lf 4764917767)) (lf 16040583343) (lf 122609976533143) (lf 141304224768237)) (node (node (lf 14161207443) (lf 138555109113976) (lf 14161207443) (lf 14161207443)) (lf 4228341811) (lf 139103322218653) (lf 3211559)) (node (lf 14966546583) (lf 12027736550504854511622) (lf 130307766132933) (lf 3359067)) (node (lf 26940786663461) (lf 14966972615) (lf 7449927727) (lf 3539327))) (node (node (node (lf 73733) (lf 15302418532) (lf 73733) (lf 73733)) (lf 97318457409704) (lf 6241869907) (lf 1720444884832075838)) (node (lf 5838659591) (lf 139100905971869) (lf 12913153249393756520526) (lf 3326251)) (node (lf 319523) (lf 647245) (lf 13208364209366475784230) (lf 3309923)) (node (lf 8560081976655523119240) (lf 663569) (lf 1657385143260282928) (lf 98966515908636)))) (node (node (node (node (lf 1204359) (lf 14362001443) (lf 1204359) (lf 1204359)) (lf 3020201997) (lf 1744981) (lf 3080313)) (node (node (lf 113809185431687) (lf 15772336214) (lf 113809185431687) (lf 113809185431687)) (lf 103916265447573) (lf 68725718605853) (lf 3514795)) (node (lf 102814874558611) (lf 1630403) (lf 141302345490649) (lf 3342661)) (node (lf 99517145063557) (lf 6241755205) (lf 893035) (lf 3457393))) (node (node (node (lf 10000375941) (lf 1032227) (lf 10000375941) (lf 10000375941)) (lf 7449485359) (lf 52232641470487) (lf 8523833403)) (node (node (lf 7674638256168252850312) (lf 15301853284) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12819161239) (lf 105181121531399715324264476) (lf 3522841)) (node (lf 121508719730837) (lf 954875284410613892) (lf 1859683) (lf 3375445)) (node (lf 10847144904496058220550) (lf 6376005711) (lf 68726792429613) (lf 3391869))) (node (node (node (lf 13355786375) (lf 117659824472116) (lf 13355786375) (lf 13355786375)) (lf 3288719401) (lf 999917878962077846) (lf 141304224653533)) (node (lf 117108525670547) (lf 12685107379) (lf 139103053652125) (lf 3326247)) (node (lf 855771900466610318) (lf 127008023044231) (lf 1062977070778040516) (lf 3342685)) (node (lf 1333091880732508168) (lf 14966972559) (lf 69826438291535) (lf 13087408144))) (node (node (node (lf 335881) (lf 16644595832) (lf 335881) (lf 335881)) (lf 3959857203) (lf 8255135771) (lf 141304224751841)) (node (lf 14429642899) (lf 1135011022429913244) (lf 15101321435) (lf 3424565)) (node (lf 1368227) (lf 876623) (lf 127008828350631) (lf 3457381)) (node (lf 385069) (lf 123159329751244) (lf 1007699) (lf 123155772080156)))) (node (node (node (node (lf 1597587) (lf 15301640227) (lf 1597587) (lf 1597587)) (lf 12685025453) (lf 1531274456545771588) (lf 141303956185273)) (node (node (lf 927837190414786694) (lf 125359358771296) (lf 927837190414786694) (lf 927837190414786694)) (lf 846777897163571348) (lf 68725987057741) (lf 3293453)) (node (lf 1286173) (lf 5704884293) (lf 141302345474265) (lf 3408201)) (node (lf 125906229502117) (lf 14027432133) (lf 1941739) (lf 3391859))) (node (node (node (lf 13221666949) (lf 116559507521576) (lf 13221666949) (lf 13221666949)) (lf 91277957943850287122137102) (lf 1540278906820018198) (lf 1135045110511911098)) (node (node (lf 3422740499) (lf 138553901154406) (lf 3422740499) (lf 3422740499)) (lf 104465954029718) (lf 139103053766869) (lf 3391773)) (node (lf 8117414157133615939732) (lf 5839118407) (lf 8634112179769926238370) (lf 3490133)) (node (lf 11342766215) (lf 5302181903) (lf 130307497500845) (lf 3506557))) (node (node (node (lf 13355901063) (lf 12080472116) (lf 13355901063) (lf 13355901063)) (lf 3288703017) (lf 136904298930391) (lf 1153060609606910140)) (node (lf 117110136348821) (lf 12550824091) (lf 53332690034775) (lf 3457321)) (node (lf 999903581619536014) (lf 5436399685) (lf 1062977070777794724) (lf 3375457)) (node (lf 128104447402149) (lf 6510223439) (lf 131407344877742) (lf 125353990062096))) (node (node (node (lf 1155085) (lf 123159530176596) (lf 1155085) (lf 1155085)) (lf 12148170899) (lf 14832853147) (lf 3162371)) (node (lf 14429642887) (lf 8523341883) (lf 14967070935) (lf 3277119)) (node (lf 29140078370853) (lf 1679555) (lf 1044962122311188646) (lf 3408231)) (node (lf 1417379) (lf 5839167571) (lf 679987) (lf 15771861020))))) (node (node (node (node (node (lf 286727) (lf 11275624488) (lf 286727) (lf 286727)) (lf 1925295) (lf 14430150867) (lf 1859795)) (node (node (lf 112710479126669) (lf 136353669906516) (lf 112710479126669) (lf 112710479126669)) (lf 169328347856932) (lf 9224371956933029675162) (lf 3260675)) (node (lf 2293768) (lf 21475344432) (lf 1585320401457348688) (lf 3473729)) (node (lf 55528894341157) (lf 1925327) (lf 136904835915945) (lf 3309933))) (node (node (node (lf 4630585349) (lf 1925155) (lf 4630585349) (lf 4630585349)) (lf 12684992653) (lf 990910679573217476) (lf 140754200232120)) (node (node (lf 114910844559503) (lf 138553498501216) (lf 114910844559503) (lf 114910844559503)) (lf 12416606359) (lf 68725718556701) (lf 3277079)) (node (lf 86322065875085) (lf 55531042086981) (lf 141302345441441) (lf 3162443)) (node (lf 8412490009117514285188) (lf 15906480325) (lf 8389501029) (lf 3449251))) (node (node (node (lf 2617319431) (lf 11275165736) (lf 2617319431) (lf 2617319431)) (lf 12819226791) (lf 122610110881943) (lf 208915598884956)) (node (node (lf 12013707411) (lf 16913358972) (lf 12013707411) (lf 12013707411)) (lf 136901614280873) (lf 123709890928797) (lf 3227941)) (node (lf 14966595735) (lf 56630687948871) (lf 1603340847750594596) (lf 3473751)) (node (lf 15503515783) (lf 14966989007) (lf 1957999) (lf 3441023))) (node (node (node (lf 73735) (lf 14228676692) (lf 73735) (lf 73735)) (lf 401425) (lf 136354476007636) (lf 69827243663423)) (node (lf 954862087519248516) (lf 139100906021021) (lf 69825364451415) (lf 3244331)) (node (lf 123705863938193) (lf 180324605132808) (lf 1612349146651181094) (lf 3514795)) (node (lf 128105521225897) (lf 6510223437) (lf 7315529777) (lf 10469269532)))) (node (node (node (node (lf 1204357) (lf 1597603) (lf 1204357) (lf 1204357)) (lf 1417261) (lf 14430134419) (lf 2039929)) (node (node (lf 918828892453707908) (lf 125358687682646) (lf 918828892453707908) (lf 918828892453707908)) (lf 20669964324) (lf 53332555816989) (lf 3416479)) (node (lf 10537361555) (lf 21475344432) (lf 123710025212121) (lf 3178821)) (node (lf 99517413531813) (lf 5436448837) (lf 136355080093864) (lf 3375473))) (node (node (node (lf 10000343173) (lf 16644333688) (lf 10000343173) (lf 10000343173)) (lf 1433647) (lf 990910679573102740) (lf 8389615707)) (node (node (lf 7674566190327676371080) (lf 15772450916) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12819259559) (lf 105181121531399715726983196) (lf 3424537)) (node (lf 88521223348365) (lf 117111747289221) (lf 9445746397716005126304) (lf 3293515)) (node (lf 56628003282983) (lf 8707854109071898083468) (lf 8389500973) (lf 3187075))) (node (node (node (lf 4765048839) (lf 11275321384) (lf 4765048839) (lf 4765048839)) (lf 16040452239) (lf 999917878962176198) (lf 141304224768221)) (node (node (lf 14161240211) (lf 16644030584) (lf 14161240211) (lf 14161240211)) (lf 4228341787) (lf 139103053717709) (lf 3227943)) (node (lf 12819062927) (lf 127008023109831) (lf 130307766132901) (lf 3178845)) (node (lf 22542605918217) (lf 16040714439) (lf 8523735119) (lf 10939924496))) (node (node (node (lf 2751537157) (lf 15436636262) (lf 2751537157) (lf 2751537157)) (lf 97318457376912) (lf 8255152219) (lf 1720444884831944766)) (node (lf 1252047976952643590) (lf 139100905906333) (lf 12913288357932669026382) (lf 3522863)) (node (lf 417827) (lf 745549) (lf 131407277777095) (lf 3375461)) (node (lf 8560118005452542083208) (lf 6510223377) (lf 202317522141232) (lf 13087506460)))) (node (node (node (node (lf 1335431) (lf 14362632278) (lf 1335431) (lf 1335431)) (lf 7315234853) (lf 1531274456545771588) (lf 3080313)) (node (node (lf 11745239183) (lf 136353804124246) (lf 11745239183) (lf 11745239183)) (lf 101716973625493) (lf 53332555767885) (lf 3547567)) (node (lf 120407060603027) (lf 1728707) (lf 141302345490641) (lf 3211591)) (node (lf 125906229469349) (lf 7315497029) (lf 909419) (lf 3482023))) (node (node (node (lf 11074117765) (lf 1335422) (lf 11074117765) (lf 11074117765)) (lf 4228243495) (lf 52232641372183) (lf 16980599003)) (node (node (lf 7674638256168252833928) (lf 15435915366) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 104465954128038) (lf 123709890978005) (lf 3244315)) (node (lf 121508719730829) (lf 1026932878448541828) (lf 6913040483) (lf 3391829)) (node (lf 10847144907794593103878) (lf 7449747535) (lf 110016824868412175078228012) (lf 3416479))) (node (node (node (lf 11208351879) (lf 123157382692916) (lf 11208351879) (lf 11208351879)) (lf 3288719401) (lf 999917328870719638) (lf 141304224653501)) (node (lf 117110136283283) (lf 12685107355) (lf 9298167940976811344076) (lf 3375401)) (node (lf 999887088542466190) (lf 1035945575865442498) (lf 1062977070778040484) (lf 3211615)) (node (lf 1333091880732491784) (lf 16040714383) (lf 69826438291503) (lf 116557896908816))) (node (node (node (lf 92918464454791) (lf 16913031292) (lf 92918464454791) (lf 92918464454791)) (lf 3557187603) (lf 104576584825608357357961242) (lf 17249042680)) (node (lf 1237127) (lf 1135011022429847708) (lf 123710025162959) (lf 3473717)) (node (lf 1466531) (lf 876635) (lf 131407143297191) (lf 3506533)) (node (lf 483373) (lf 114912791199888) (lf 1007667) (lf 125354795368476)))) (node (node (node (node (lf 873787397950718084) (lf 15302156388) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906250925) (lf 186923151433796) (lf 141303956054201)) (node (node (lf 26939175837705) (lf 126458870415456) (lf 26939175837705) (lf 26939175837705)) (lf 828761849185206420) (lf 53332555702301) (lf 3457297)) (node (lf 156132597514252) (lf 6778626117) (lf 123709890961569) (lf 3424585)) (node (lf 125905692565637) (lf 14832771277) (lf 1958123) (lf 3252619))) (node (node (node (lf 13221798021) (lf 117659019165736) (lf 13221798021) (lf 13221798021)) (lf 11879702695) (lf 1540282755446259734) (lf 2072701)) (node (node (lf 5570224147) (lf 15436071014) (lf 5570224147) (lf 5570224147)) (lf 104465551376534) (lf 121510733455517) (lf 3440925)) (node (lf 8117414157133615939724) (lf 6912860231) (lf 1876069) (lf 3539285)) (node (lf 15503532199) (lf 7449862223) (lf 139104127393965) (lf 3539325))) (node (node (node (lf 13356032135) (lf 15772057652) (lf 13356032135) (lf 13356032135)) (lf 401453) (lf 136904298930389) (lf 1153060609606779068)) (node (lf 117110136283269) (lf 16845856923) (lf 69825498701915) (lf 3506473)) (node (lf 999903581216882830) (lf 4765294601) (lf 1892455) (lf 3408225)) (node (lf 97318121824393) (lf 663631) (lf 131407344681134) (lf 126453501706256))) (node (node (node (lf 9887797121270329483268) (lf 125358553464916) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1532083) (lf 16846151899) (lf 3187075)) (node (lf 18790662152) (lf 8523341871) (lf 14967038159) (lf 3350935)) (node (lf 55528357437477) (lf 1794253) (lf 1071984270166769830) (lf 3424615)) (node (lf 1532077) (lf 6107603027) (lf 1666398938913718322) (lf 136349911810076))))) (node (node (node (node (node (lf 286739) (lf 12080021539) (lf 286739) (lf 286739)) (lf 1532067) (lf 14698586323) (lf 1859763)) (node (node (lf 112711552868493) (lf 138552693194836) (lf 112711552868493) (lf 112711552868493)) (lf 169328347856932) (lf 1810525) (lf 3293443)) (node (lf 1269787) (lf 21475344432) (lf 193520556818524) (lf 3506497)) (node (lf 55528894275589) (lf 1794243) (lf 136904835899561) (lf 3342701))) (node (node (node (lf 2483134469) (lf 1335403) (lf 2483134469) (lf 2483134469)) (lf 15906349229) (lf 990910679573217428) (lf 136904768684216)) (node (node (lf 97316510998665) (lf 15033417824) (lf 97316510998665) (lf 97316510998665)) (lf 12819308711) (lf 68725718491165) (lf 3326231)) (node (lf 103914386186389) (lf 55531042021381) (lf 9445746397716005191888) (lf 3195211)) (node (lf 8412526040113556504708) (lf 13758931085) (lf 7315693645) (lf 3473785))) (node (node (node (lf 4764803079) (lf 15771959336) (lf 4764803079) (lf 4764803079)) (lf 11745419407) (lf 119311441649815) (lf 1711436586065690716)) (node (node (lf 14161191059) (lf 1032299) (lf 14161191059) (lf 14161191059)) (lf 136351858458792) (lf 139103322218701) (lf 3309861)) (node (lf 14966595727) (lf 47834057990151) (lf 1603336999258325028) (lf 3490135)) (node (lf 8486285992611741450374) (lf 16040730831) (lf 8523735143) (lf 3473791))) (node (node (node (lf 2751537159) (lf 14362894422) (lf 2751537159) (lf 2751537159)) (lf 97318524493969) (lf 1794139) (lf 69826438225983)) (node (lf 1237015) (lf 103915996946589) (lf 69825364418639) (lf 3260715)) (node (lf 1335331) (lf 180325276237832) (lf 1612345298024710182) (lf 3539297)) (node (lf 6789194545579406164104) (lf 794705) (lf 202317522370640) (lf 10940022812)))) (node (node (node (node (lf 1335429) (lf 14227767331) (lf 1335429) (lf 1335429)) (lf 3288703013) (lf 14698569875) (lf 3080313)) (node (node (lf 1171471) (lf 126458199326806) (lf 1171471) (lf 1171471)) (lf 103915996995733) (lf 68725718605909) (lf 3449251)) (node (lf 12550643867) (lf 2621488) (lf 141302345490653) (lf 3227973)) (node (lf 95119098552453) (lf 6241787981) (lf 136355080077480) (lf 3408241))) (node (node (node (lf 11074084997) (lf 16912449571) (lf 11074084997) (lf 11074084997)) (lf 3288719399) (lf 1761367) (lf 8389615675)) (node (node (lf 7674638247921714299016) (lf 136354743648356) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12819259543) (lf 105181121531399715726917660) (lf 3473689)) (node (lf 103914654638229) (lf 125907840311429) (lf 9445746397715736690848) (lf 3342667)) (node (lf 56627600613383) (lf 1695823) (lf 7315497005) (lf 3219847))) (node (node (node (lf 10134560903) (lf 13087703092) (lf 10134560903) (lf 10134560903)) (lf 8781505959783715618958) (lf 999917878962176150) (lf 139105067180253)) (node (node (lf 7748434236364146507923) (lf 16912466044) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8254873627) (lf 121510330736797) (lf 3260711)) (node (lf 14966546575) (lf 118211393151111) (lf 128108474179749) (lf 3277149)) (node (lf 1333091880732508196) (lf 13893165199) (lf 8523735087) (lf 92368640737296))) (node (node (node (lf 2751602697) (lf 1597547) (lf 2751602697) (lf 2751602697)) (lf 97318323159184) (lf 6376087635) (lf 1720444884026638398)) (node (lf 1237139) (lf 851282596235411612) (lf 12913288357382577635406) (lf 3375413)) (node (lf 811043) (lf 876621) (lf 131407277777063) (lf 3391845)) (node (lf 8560118009301034123400) (lf 123709085573265) (lf 202317387923504) (lf 116558702215196)))) (node (node (node (node (lf 1597575) (lf 15033172003) (lf 1597575) (lf 1597575)) (lf 7315234829) (lf 186923151433810) (lf 3080313)) (node (node (lf 13892722831) (lf 138552827412566) (lf 13892722831) (lf 13892722831)) (lf 103915996881045) (lf 68725987057749) (lf 3383707)) (node (lf 14698373275) (lf 1859779) (lf 141302345490593) (lf 3293511)) (node (lf 125905424130181) (lf 7315628109) (lf 876643) (lf 3539313))) (node (node (node (lf 13221601413) (lf 98967321215016) (lf 13221601413) (lf 13221601413)) (lf 7449468967) (lf 1540282755446358086) (lf 16980598971)) (node (node (lf 1204243) (lf 15772467302) (lf 1204243) (lf 1204243)) (lf 104465954128022) (lf 139103322218715) (lf 3277083)) (node (lf 6936696433977169445004) (lf 1026937276495052932) (lf 13060772241828668530722) (lf 3424597)) (node (lf 11745435815) (lf 6375989319) (lf 139104127590605) (lf 3441021))) (node (node (node (lf 13355835527) (lf 125356405981236) (lf 13355835527) (lf 13355835527)) (lf 401455) (lf 123709622509781) (lf 139104127525053)) (node (lf 99516339626117) (lf 16845873339) (lf 8265136760400524181660) (lf 3408169)) (node (lf 999903581619568790) (lf 963883583311200390) (lf 1044961022799544484) (lf 3277151)) (node (lf 101716168335525) (lf 8781650092566125265038) (lf 110621361574202983892762670) (lf 117657408552976))) (node (node (node (lf 92918464454789) (lf 1597566) (lf 92918464454789) (lf 92918464454789)) (lf 1482931) (lf 14967087323) (lf 17249042656)) (node (lf 14429642887) (lf 1135011022027194524) (lf 15101321431) (lf 3506485)) (node (lf 1859747) (lf 1486246157188972620) (lf 1071984270166999238) (lf 3539301)) (node (lf 10994736881380318609442) (lf 123159329751184) (lf 811091) (lf 126454307012636)))) (node (node (node (node (lf 1089541) (lf 15435874339) (lf 1089541) (lf 1089541)) (lf 12684992677) (lf 119311307530437) (lf 136904835801273)) (node (node (lf 10035389090457605750792) (lf 15033262176) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 846776247694688404) (lf 68725987057693) (lf 3522833)) (node (lf 1279072873654468620) (lf 6778691653) (lf 141302345474257) (lf 3457353)) (node (lf 125906229436549) (lf 15906513101) (lf 1925347) (lf 3375481))) (node (node (node (lf 7231862348606289805445) (lf 123156577386536) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12819243183) (lf 119311441748167) (lf 68727732019293)) (node (node (lf 10109185075051814371347) (lf 16643981419) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 12416622761) (lf 139103053766813) (lf 3490077)) (node (lf 8117414157133615890572) (lf 6912925767) (lf 55531981545509) (lf 3359063)) (node (lf 127004935774343) (lf 7449731087) (lf 1135037413930598572) (lf 3359103))) (node (node (node (lf 7305658333200028598407) (lf 136351522422836) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288670225) (lf 123159866687700) (lf 1139548160517701820)) (node (lf 810733704834072708) (lf 9224227824150620029082) (lf 53332690001999) (lf 3522857)) (node (lf 10805813393) (lf 5436383241) (lf 61029808365607) (lf 3440993)) (node (lf 128105521160359) (lf 6510223439) (lf 7449976913) (lf 9664552976))) (node (node (node (lf 86321394720901) (lf 126458065109076) (lf 86321394720901) (lf 86321394720901)) (lf 1466515) (lf 14967070875) (lf 3195139)) (node (lf 2293782) (lf 1432213954964701230) (lf 1008928926708973774) (lf 3375425)) (node (lf 29139809902597) (lf 1925325) (lf 1071983720075411622) (lf 3457383)) (node (lf 1925293) (lf 5704933395) (lf 2056419) (lf 138548935098396))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10da468c33f086d 0x1d7a469c34509be 0xa8246ac6ad0f4a 0x235e06b819905ce) (w 0x19b246cc277056d 0xfec21c48db8c56 0x87c110813691bb 0x19042f9841491bf)) (q (w 0x1a443db873911c3 0x15243b887730d1e 0x19b2348c5a5063e 0x1ed43b748e38be6) (w 0x1524473c78f11cb 0x1f0439f48e98bde 0x23b63da87b291d7 0x141c32088ef8eba))) (q (q (w 0x23ce2d8849b11e3 0x19aa47ac6070af1 0x23ac35448f78b8e 0xe2247dc43911f3) (w 0x10e247ec4f909e6 0x180421348ff8bf6 0xfec20b49018cb2 0x24163e087be9207)) (q (w 0x34409b49078f62 0x23b43c74909821a 0x24362f386411217 0x1b3a487c5fb0511) (w 0x14d42b146cf8f16 0x1aee3da86ba9223 0x184c3df87c10f3d 0x1cfc3e087329227)))) (q (q (q (w 0x1bcc3d286bc922b 0x1c02142c2850246 0x1ebc39349178f6a 0x246e3e0875a9233) (w 0x247e284891d8f7e 0x17f2490c9150831 0x1bca3ccc6970f32 0x1e543a249238f4a)) (q (w 0x1ed439a49258efe 0x1cfa494c75d124f 0x1d943b1491b9236 0x1424496c7071257) (w 0x24c648b86f0925f 0xb3c0854933860a 0x1bc414542cf88e6 0x1e9439b44738d1a))) (q (q (w 0x48c20d86bd126b 0x24de27b844e8d7b 0x10dc49cc5f30cd1 0x24f63e086fe9277) (w 0x82a49fc7c10f61 0x1f043c64941831a 0x1afa4a2c7791287 0x1ed43c746bf8d26)) (q (w 0x184c34987a8928f 0x1d6439649498ec6 0x252e0fb83770dd2 0xa6a4a6c1bb0571) (w 0x254606a894f84f6 0x24ea4a9c0d50039 0x1baa1dfc3bb077e 0x1e82375c1f70d16))))) (q (q (q (q (w 0x184c49dc6f10f6a 0x255e2fc854692ab 0x82a4acc2eb0cb9 0xbe4186495b8c6e) (w 0x1a8e3ce86a292bb 0x1a9a4afc4d1084d 0x86410546a78d16 0x258e3da86f092c3)) (q (w 0x21ce41688730039 0x1cec4b2c7650ded 0x25a620c828b12cf 0x25ae3b987950e71) (w 0x25be2a3896d8832 0x15f24b8c9290a15 0xbac14d4973837a 0x25de0db82ba92eb))) (q (q (w 0xc3449ec93d0f7d 0x25ee498830e92f3 0x1cea4b8c9710839 0x1824228497d8eca) (w 0x26063d287a292ff 0x261630889838e06 0x249c3d04987861a 0xfec30984191313)) (q (w 0x26363e087789317 0x18c4336498f8eda 0x264e30482b89323 0xe224cac6350909) (w 0x17ec20c4997897e 0x1ba637481f69333 0x17b44a1c9430f7d 0x26764a1866a9337)))) (q (q (q (w 0x45620781150909 0x23da207c9890c1d 0x5d415c499f927a 0x9dc4ba49a182e6) (w 0x248e49187b692eb 0x1e943db49a38512 0xa344918644934b 0x254e06e8952934f)) (q (w 0x25ee130897b0519 0x24c414449a98302 0x26b6130830e9357 0x1eca4d7c9070c85) (w 0x26ce18489b1922e 0x1bc44dac7b50dad 0x1b643d28702936f 0x13fa4ddc30f1373))) (q (q (w 0x54c1e5847f88fe 0x5e40e744ff82b6 0x26fe2438424937b 0x1f143a1c7a50e85) (w 0x1c724e1c4371383 0x271e3af89c58f4a 0x1a024e4c50906ce 0x2437289cb8f3a)) (q (w 0x155c11185c2939b 0xba410549cf8aa6 0x1b663d286d893a3 0xa6c4e8c2e313a1) (w 0x244e5872893a7 0x24ac28449cb86ee 0xadc16c863a93ab 0x19124ebc27f0c16)))))) (q (q (q (q (q (w 0x19124ecc68d0f66 0x277628589db91de 0x273a4a0c9410539 0x1e7439449df8662) (w 0x278e2f8854493c3 0x10da4f2c2770539 0x1ed438d49e789c2 0x12fc24249e98e6a)) (q (w 0x16dc2aa49eb8222 0xb94176820a93db 0x265e269899685cb 0x742de803b0759) (w 0x43c06183890416 0xb9409f813d0222 0x18d408a49ef932e 0x21403f8389003a))) (q (q (w 0x8aa4f8c99713de 0x82c00e89f38072 0x4fc09e86370186 0xe7c1d080a50cbe) (w 0x26c17289f107e6 0x27c64cb8173048e 0x1a224fac1810a8d 0x9ec06746898d16)) (q (w 0x27de2fb85428d17 0x1a3439a876f082a 0xc0410f820a93f3 0x9dc46c829d0536) (w 0x27f613e860a93f7 0x14124ffc40b0c72 0x154a500c7c91256 0x1d943a34a038632)))) (q (q (q (w 0x253e068894e8e8f 0x73a502c0d112e9 0x9f41054a078302 0x282e06b89749413) (w 0x1cfc34b875b0a0d 0x18ac3204a0d886e 0x284631a860a941f 0x82a509c499082d)) (q (w 0x18d431b83890b7a 0x265c17286610cba 0x285e1f38508942b 0x190450cc8ef0a15) (w 0x287649683089437 0x24c41844a1f8a0e 0xf9c2854a218512 0x1ecc346875d1447))) (q (q (w 0x289e4ed8506944b 0xc32514c4590c41 0xf2c1ab4a2b84c2 0x28be4d88642945b) (w 0x26ec0e94a31861e 0x20f403982611377 0x74a519c1a9037a 0x1a4c36e8a3584c2)) (q (w 0x28de1f383670e42 0x28ee41e8a3980e6 0x57251ec5ad0c85 0x182c31d82dd079e) (w 0x1a5c39f843707f2 0xe0c1c283cb0eb6 0xc4c1f383570a12 0xa8c270863d0672))))) (q (q (q (q (w 0x15cc02e82a70556 0x1d943904a339466 0x213236ec6dd147f 0xce45198a419472) (w 0x17843214a338352 0x28ce0de8a329487 0x414359c6950d65 0x6a419c8a36948b)) (q (w 0x291e41d8a3780e6 0x28cc5148a49837a 0x13ec2274a338ae2 0x9842d28a309497) (w 0x293e0398366949b 0x188a528c0e70205 0x1072519c5711466 0xc7c20a4a53863e))) (q (q (w 0x295e49a87b694ab 0x168c18c8641083a 0x105a52cc5550aae 0x1cec52dc6450be6) (w 0x1bdc34786930f6e 0x1a0400446f38de6 0x2964459473b8d06 0xa342fa81790302)) (q (w 0x296624b86f30512 0x17ec3478737082d 0x1bcc32282890f6e 0x10744f483628e6f) (w 0x15c452c884c86c7 0x296651981bd0ae6 0x105a4dac9b50e69 0x1cda52ec28b0bf6)))) (q (q (q (w 0x29643158a33092e 0x29662d286409467 0x41252fca391081 0x169450d4a6180e6) (w 0x150a50dc62b07ce 0x10542fb8a638b4a 0x1dbe34687350ede 0x20da532c10f02ad)) (q (w 0x6f45198a370582 0xd92519c5710c46 0xc7c42b4a6780e6 0x29ae07380fe94d3) (w 0xada536c3950c81 0x29be0b981c31412 0x29c60de831f1081 0xccc1be837f13ad))) (q (q (w 0x154c2aa803d003a 0x29ce01e833693af 0x1d7c347871d06c1 0xa6253bc50b14eb) (w 0xb643054a7984ee 0x82c537827d14f7 0x1b7a53ec1c302e6 0x9ec00e46df8d2a)) (q (w 0x2a060dc820a94ff 0x275a541c5010ced 0xc4c3138447087e 0x2a161f3836693af) (w 0x1a5437c4a8780e6 0xd8e1f383628d2b 0x19024e6c9cd03ed 0x66c53c4a898b46))))))) (q (q (q (q (q (q (w 0x5cc16089d69517 0xb044f249d780ba 0x2a3e4e3850a951b 0x182c3148a250c81) (w 0x67c00e840d04f6 0x168c02e81730626 0xccc01d8a8c9523 0x275c5488557074a)) (q (w 0x155a4ebc63d0626 0x2a4e0bc8a918632 0x17d4379c6f30511 0x2a5e41b8a958e6e) (w 0x2a5254cc4971472 0x6f454c4a9b892e 0x15c40d4833913ae 0x275e24b84130ae6))) (q (q (w 0x7da54cc3e706c1 0x295c20b4a9d8dca 0x1902550c641153f 0x1ccc3d884170be6) (w 0x2a962f885429547 0x82a394c72906ed 0x29fa553c2e705c2 0x29fe150829b0326)) (q (w 0x2502554c9b10c91 0x25062d0860305ae 0x1e4a555c5f30c89 0x2ab63b087938f2a) (w 0x2a12557c50b0bde 0x2ac61f38a8f951e 0xc7c53b4ab380e6 0x2ade4208ab587ce)))) (q (q (q (w 0xce40de84971566 0x29de1f38a769573 0xd824ebc9d71571 0x4442424ab9863e) (w 0x2af61f38ab89577 0x126455fc3e712e1 0x1bc43da86aa9583 0xa4410f81a09587)) (q (w 0xf419983a30cc2 0x239438d4ac58aa6 0x2b12564c549158f 0xfb44744ac58b6e) (w 0x2bc51c87cf04ca 0x91c11e802f063e 0xe7c10581a514be 0x5cc2d185bd0756))) (q (q (w 0x18dc2d081790352 0x121c55a8a5e91d3 0x87c0d14acb8672 0x2b2c33081a38522) (w 0x16841c48ac511d2 0xc4c151860b0c6a 0x104c0d481730672 0x188421f862303ae)) (q (w 0x23a61a685730ae2 0x297a562c261140d 0x1d7c347871d1572 0xeb41ec8acd8a12) (w 0x104c19c831314e6 0x2b3e4cc828a94e7 0x1a34568c6f10e6a 0xf9c284875d15a7))))) (q (q (q (q (w 0x154c18c8a39106e 0x113c11084d914e6 0x70c16082ab0416 0x75c2b9857102e6) (w 0xe2419c81a902f2 0xd82539c313069a 0x18dc5394ad5947e 0x182c2d0864d0c6a)) (q (w 0x23a4151861d0ae6 0x68c565865e94e7 0x103400e803d0aa6 0x5cc1898a730c02) (w 0x75c2b9857100ba 0x2b2455c41a38352 0x16dc52f83e7063e 0x192c305840b0712))) (q (q (w 0xa8c0d1859b0b46 0x6a419c831303ae 0x23a40bc834d0ae6 0x29ce01c829a8347) (w 0x1fa2564c02f00f1 0x2adc2438499027e 0x88410f8039033a 0xc6424c83629597)) (q (w 0xe244f783ad0fd2 0x9fc305864d0c6a 0x1f3c0388acb003a 0xce418980ab07ee) (w 0x88410c88470a02 0x126455b43638446 0x104c07287e90336 0xc3448b8ad081cb)))) (q (q (q (w 0x20dc1d682650632 0x57c50283f70f9e 0x5041c480cf01ca 0xadc326863505f2) (w 0xc4c00e827f0c16 0x211c0bc85010672 0x1c6a0a0c2230442 0x29c441b8ab915a6)) (q (w 0xf9c0ce819914be 0x6660d481791472 0x27c40a680e5019d 0x50413f8363056e) (w 0x70c53e8199003a 0x140419c8a39108e 0x2b2422181a902e6 0x68c3138447087e))) (q (q (w 0x15c42b9834d11d2 0xa6a072c31300ba 0x6f40724141843e 0x5363ca871e81cb) (w 0x68e08281998d5e 0x10721b1c9e90831 0xc641fbc68d0e6a 0x2adc28585570eba)) (q (w 0xf9c51c87e90932 0x23a61608a788e3f 0x197c2de8abb0711 0x245e1898847132e) (w 0x1a3c4f7c7030619 0x2ae4115871d04a2 0xe2417c8a5f0116 0x192c31a82b70aaa)))))) (q (q (q (q (q (w 0x10fc53e89170c06 0xf9c3138443088e 0xb94189834d142a 0x15c42b9871f0386) (w 0x6a451c8173108e 0x43c16f443f8672 0xe242de820b122f 0x265c300840b0cbe)) (q (w 0x265e42382e50626 0x136432585551599 0x18744cb844f0c16 0x285415382ab0546) (w 0x5cc18981c3087e 0x15cc38f83e7069a 0x6a451c88470ae2 0x3960de80e50672))) (q (q (w 0x10fe03980710f9d 0x68e03981a31509 0x1c7e08288d50a15 0x15524cbc2c111b1) (w 0xc6420c49f18b72 0x17d43364a158aae 0x29c649386aa94bf 0x2253ec4950829)) (q (w 0x212a33dc67d0cf6 0x3940de867d9472 0x3960d4833913ae 0x1b6a4ebc8eb0ddd) (w 0x2b2e3578ab78f2a 0x141a566c8f90875 0x1a541454ad18932 0x39c17c899695a7)))) (q (q (q (w 0x2b6653880fe95af 0x2b760738adb882e 0x2b7e0b4816d0515 0x2b8619c81bd1475) (w 0x6a4571c1bd1481 0xd7c2844ae58672 0x1ccc3ad81050832 0x279c39f86970d52)) (q (w 0xce41fd8ae509c2 0x2b9e088838895cb 0x1c0c574c7a50d59 0xc34576c0ff15d7) (w 0x6a45728ae095df 0xfec4f340e581ca 0x2b96189835695c3 0x285a578c22705dd))) (q (q (w 0x1ac0824af38eb6 0x1a3c00486ad15eb 0x1424341875f0d02 0x200c0fb83e70dca) (w 0x1654105820d1472 0xbec17e85a10c6e 0x238c075860b0cd2 0x10f41fc85f30806)) (q (w 0x1a5c39f87bf086e 0x6a419c84e115e6 0x188c0b982a30ae6 0x6a419c8a410ae2) (w 0x28ea340c1bd0386 0x6f4523868388b2 0x3940d483390d02 0x2922340c5710c42))))) (q (q (q (q (w 0x2b5c47140e581ca 0x1cfc3df89e7087a 0xce451d468f89c2 0x101422746ad8352) (w 0x189c15586ad0dcb 0x1a0c356c1bd0ae2 0xce426c84e1037a 0x243c4f346838352)) (q (w 0x1a5c346873f0de2 0x20dc284875b0eba 0x1a5e19c8a3907ce 0x116451d81bd0352) (w 0x39434181a90672 0x29d42844a39837a 0x109418c8a4787ce 0x28ec224860b0c9a))) (q (q (w 0x6a419c86970d5a 0x1a0407286830ae6 0x28e431382a3037a 0x6a419c8ae30ae2) (w 0xb144e88a7e8893 0x232452081730372 0x1744a981a90672 0xe220dcc31302e6)) (q (w 0x10a421383a30976 0xc4c1ab8459080a 0x5cc13b89d28ae7 0x1d6c3e0868e8c9b) (w 0xd3451d84e10a12 0xce4423857307ce 0x5cc02e89530352 0x6e451b81bd0626)))) (q (q (q (w 0x155a072c0e50892 0x17ec21d41b98662 0x15ce03981028893 0x1a0611382d705e9) (w 0x1c1c34987631445 0x1a3e086813a8d07 0x1912349c0830161 0x1ecc34bc2890bea)) (q (w 0xa22346c68d0de2 0x1ab607f86b112ca 0x1bc621e891b0a11 0xada0ccc1990205) (w 0xcc4216476384e2 0x25960728a8292a7 0x274e41e84e11099 0x28de204827f0c15))) (q (q (w 0x28e6069810d019d 0x19f251dc40904fe 0x259451986230586 0x3942b883390352) (w 0xc4c514835681cb 0x19f6522876686af 0x1a5e3dd86f70d2d 0x1bc2496c92d0a15)) (q (w 0xe841f9496587ce 0x1b521d0c0b30156 0x44409d4a338f82 0x292606181549483) (w 0xb6e16e82db0c15 0xb76189844b1459 0x1d52225c91b0a09 0x13bc48cc3771232)))))))) (q (q (q (q (q (q (q (w 0x28b616a82f089df 0xbd204dc2470135 0x7f417b4a75843e 0x250c2f442f385e6) (w 0x173c12a82f78cd2 0x268e4d186429287 0x41253fc2c10c45 0x1b6c3ca8ad78d5e)) (q (w 0x55c1e78ae695c7 0x23f618988fd02b6 0x1552573c4f70a51 0xd92579c557074a) (w 0x14a236ec1d30dba 0xb043134af78786 0x1e54357810095f3 0xc3a36dc1d30db6))) (q (q (w 0x10142144aed95da 0x1bce25286f295f7 0x1cda57ec7c10ed9 0x17e42a24737894a) (w 0x1be43b8828b15ff 0x1ef43db870b0f4a 0x240c52b86448df3 0x11643134b01894a)) (q (w 0x26ee03989ba9607 0x74a582c34d08bd 0x26742f44b0780e6 0x158c2f88670933b) (w 0x2c262fb85628ce3 0x11743124b0b8876 0x2c3e22d8624961b 0x2ca588c3eb06cd)))) (q (q (q (w 0x171c3344b13812a 0x2c5e2528416962b 0x19a23dfcafd0f7d 0x1e943e2499b9336) (w 0x2c6e29c857a9633 0x26943b84b1d8b02 0x2c862a48643163f 0x23a2591c4f50899)) (q (w 0x1132539c27714e6 0x1142592c40b09e2 0x105a593c0f3081a 0x1e02594c8dd122a) (w 0xc642ac4b2b8eca 0x190c49f8778965b 0x24fe29a85a50aca 0x18ac2528a9f0c89))) (q (q (w 0x15a4492843a953f 0x1c865958720965f 0x7f413c81a50531 0x6660cc83669657) (w 0xae2598c7b50ef5 0x21ca599c05b00ba 0xa6c53c80c10072 0xf342ee4b3584ee)) (q (w 0x2ce65638364966f 0x252a59dc221027d 0x158a59ec5d30baa 0x15e259fc5e9128a) (w 0x1e943c84b418a72 0x2d163be85e91687 0x264c15b8245038d 0x1e342f64b478c12))))) (q (q (q (q (w 0x2d165a285649693 0x24fe31585c7127d 0xcfc48189150875 0x239c2f4491587f6) (w 0x2d362f885629697 0x2d3e20d8a570c8d 0x1dc25a8c3250b62 0x25ac2a147718f4a)) (q (w 0x2d562d1865a96a7 0x266a58ccb190ef9 0x1e543bf499b8c56 0x1cd659887348eff) (w 0x29a420c4b318ace 0x13dc2974b5787f6 0x2d6e264853096b3 0x2d7627884b90a55))) (q (q (w 0x190a3bcca330ef1 0xce42bf4a338b4a 0x16945904b5f8b8a 0x15c415c4b21863e) (w 0x39c15c4b6188a2 0x1dca5b2c1a916c7 0x160431347738f2a 0xa6c1688a7496cf)) (q (w 0x2d0c38e4a75853a 0x2da604a824e8e3b 0x2dae17c80e7056d 0x5e43018b550a91) (w 0xad25aac2a10536 0x26943d14b6d8386 0x2dbe3078645134b 0x23ac3cf4b718c56)))) (q (q (q (w 0x2dce19f860f087a 0xeb25bac3390acd 0x23725bbc5a30632 0x244c46d4b799382) (w 0x2df622b86e496f7 0x105a5bfc3190a8d 0x21fa4c4c60f1312 0xfec4474b818b8e)) (q (w 0x2bf439f4b8390fe 0xcfc18f843b0a8e 0x8fc4b0473f8a6a 0x2bf6029857a92c3) (w 0xda25c2c0310aad 0x181c14e4b8787d6 0x1a2634480089713 0x15925c5c1c50571))) (q (q (w 0xcfc2b44b8d8ef6 0x2e4604a815a971f 0xbd25c9c4a50c89 0x67c14e4b958406) (w 0x2e6612482b4972f 0x9dc46c82450571 0x2e7631b820b1737 0x171c2f6871d06cd)) (q (w 0x14d42b24b9f87d6 0x5060a0829c9743 0xd923d1cb430f45 0xbe415d4b4386c6) (w 0x171c2f44ba38352 0x1ecc4a385e8974b 0x1c2638587088f67 0xbe415a49478616)))))) (q (q (q (q (q (w 0xaec123815a974f 0xfac2f742478606 0x2eae29a85669753 0x18a432f4bad867e) (w 0x8641354baf8b46 0x27ee5cd89fa9763 0x2cba5d9c62b0c89 0x2a7a5dac5c7067e)) (q (w 0x1540554bb787f6 0x31c3054bb980a2 0x2ef600580e09777 0x16415a4bbf8026) (w 0x2f0e58c866e9783 0x2f1619f85c70ad2 0x109a3bec7a50ef9 0xfec59447a58986))) (q (q (w 0x2c863158b209653 0x19625e3c9af11b5 0x18ac3354bc98a96 0x2f3619c84509797) (w 0x27861bb89e10e1d 0x22c25e7c5ff0ab1 0x8840d24bd1863e 0x15404d4bd3806a)) (q (w 0x26e0b88bd280ab 0x176a31dc5a10c75 0xc4c1aa45db8b3a 0xd66189835886ab) (w 0x104229dc3170a75 0xc441994411862a 0xcd618883348667 0x71a19bc311066d)))) (q (q (q (w 0x16742ee41c782e6 0x17062cd85c08bbb 0x16fa2e1c59b0b85 0x5c40d245bf8b36) (w 0x6860b881a0834b 0x1a020d3c171034d 0x5c44b046818ca2 0x2cde2ce8b3692c3)) (q (w 0x6ca2dac5930b69 0x5ac0d841b382d6 0x6d60b581b48363 0x175a0c4c1690311) (w 0x165c29b45d78b2a 0x62e0b4818a8a6f 0x2c32539c2c114e5 0x58447e4bd38ce6))) (q (q (w 0x2cae1038b2a91fb 0xefa5a8c4a116a1 0x165459e43bf89ce 0x1a1e3438008967b) (w 0x2233fc67f0011 0x1a8405f40098d0a 0x1a1637081f6817f 0x7da350c6e303ed)) (q (w 0x1bb411d41f78dce 0x1b8639283768477 0xdda371c72706ed 0x1cb41bb46e78e56) (w 0xdde39783768ddb 0x11d21e0c7310781 0x1da429b44758e96 0x14de3b585368e4b))))) (q (q (q (q (w 0x2fa2fec79b0bf9 0x1f041e040bf8f82 0x11d63e084748783 0x1a722fec7b50bf9) (w 0x1d94358469d8f2a 0x1b0638586c08d63 0x8ea34fc70b0d3d 0x1eb43c4423b8e16)) (q (w 0x1a163d686848e17 0x19fa370c7ad0dc1 0x1ebc350467f8f5e 0x1b8e3d786e28d43) (w 0x1b32362c79d0d89 0x1e7438746cd8f3a 0x1c963ce87248e1f 0x7da004c78b0011))) (q (q (w 0x1e2c37341f78f16 0x1a6e3ac869a8dcf 0x1c4235cc7590d71 0x1d6438b47118eb2) (w 0x1c9e3ac87508e2f 0x1bb2343c7590d0d 0x1bf436446ed8eb2 0x1b4e37e86d28d93)) (q (w 0x7237ec8710039 0xc5400e43818702 0xc46188801c862b 0x72395c80b0039) (w 0xc4c00e472d90de 0xc5e18b801c8627 0x721bdc37b0039 0x20e400e4387870e)))) (q (q (q (w 0x1cc6435801c8e5f 0x723a5c8650039 0x21dc00e475190ea 0x1d96433801c8eb3) (w 0x723b4c86d0039 0x213c00e476b90d2 0x1e2e3e9801c8f13 0xe2200ec7ed0039)) (q (w 0x20341c4401b8036 0x4600883888f2b 0x1e5200bc0170711 0x20a437e43899052) (w 0x14ee0bb853a8dfb 0x1cb2395c1670e55 0x5dc18b472d904e 0x14de0b78536862f))) (q (q (w 0x1cba392c16f0e49 0x2074398472f900a 0x1d2e408874a8e63 0x1d623a8c8310ea1) (w 0x20543b24759906a 0x1da641087688ecb 0x1e223b5c8190ed5 0x1f343c547899012)) (q (w 0x763f3801c8f17 0x15623caca6f0575 0x2614187479b8b46 0x9d413989cc8f3b) (w 0xa34144817f0f5b 0x50401781a48f5f 0x6c43947b5853a 0x1f064608011002e))))))) (q (q (q (q (q (q (w 0x17c438088e50a89 0x1f362d28a4d061e 0x1a3438047d38302 0x1fb6252830f0fcf) (w 0xad2405c1bd0af5 0x89c32e480d94ea 0xe9430088298b82 0x130c4808427085a)) (q (w 0x184449d82889073 0x184c4c18308909f 0x9942d28ba890cb 0x21a619f885890cf) (w 0x10f420183410e75 0x171c42c486b8872 0x21be18f88b290db 0x9dc438c1930539))) (q (q (w 0x20a6414865890eb 0x11423e9c2610fa5 0xf6405a487781ce 0x293601c82989307) (w 0x17ba537cb2b04f2 0xc3c382879307ce 0x1902595c2610b4a 0x239447685450be2)) (q (w 0xffc1fe89ca9753 0x2f5e1f3836897ab 0x19225ecc49912e1 0x29c420e4a25944a) (w 0x11525eec10517b7 0x26641444bdf89b2 0x256a4ccc963124e 0x256e330865d043a)))) (q (q (q (w 0x27325f0c4590c49 0x17a24e6c1ad035e 0x6925f1c5a30b8a 0xa6414d80390446) (w 0x2f96330865d0c06 0x29be13c8a6f0535 0x15fa5f3c4d30279 0x13744c84be98bba)) (q (w 0xf7c1f283769323 0x2fb6301865e97d7 0x11425f7c5a70bcd 0x1a940764bf18c02) (w 0x199c28440098012 0x16542f446a58bda 0x5a40e74bf38b26 0x102c4f541cf82d6))) (q (q (w 0x1e5a4f5c63509f6 0x3c40674bf58d66 0x9ec5fcc40d17ef 0x1a925fdc0d1021a) (w 0x16d2352c7670f2e 0x141a3c2c6ed0f0a 0x122426e8991123a 0x2ff655b87a6923b)) (q (w 0x10525ffc9270831 0x13742834c018912 0x105a602c4891807 0x1d6c493890511c6) (w 0x300a603c5070eba 0xf419a4c03891a 0x36c2134c09874a 0xda2606c4d11817))))) (q (q (q (q (w 0x3742134c0f8e3a 0x13f427d87c09823 0x14d42e385629827 0x305e1ef850a982b) (w 0x30660ea85410bdd 0x306e03983e706d2 0x1eac60ec709061d 0x1e4c60d88ae983f)) (q (w 0x1c0c38286d9138a 0xda260dc79d061e 0x1d62610c073063e 0x308e4648011002e) (w 0x2aa612c5a30bcd 0x142a613c0910106 0x16542f34c2987ca 0x151440d4c2b8b26))) (q (q (w 0x179a616c16902de 0x3ec3ac4c2f877a 0x30ce48286a89863 0x142a60dc2611835) (w 0x190c4614c35892e 0x28ca61bc5930b32 0x18bc3224c398c56 0x30f63598a609877)) (q (w 0x310630b8c3f8f56 0x310e07880f710e5 0x311611882330cd5 0x1142623c277053d) (w 0x5e40e84c4981f2 0x2da61818b689897 0x31360b5816903a1 0x16c62d8832513f1)))) (q (q (q (w 0x19024fcc0731899 0x12c2b34c4f954a 0x8cc1178ba08097 0x314e034810498a3) (w 0x151462ac7730f4d 0x2f5262bc5350c2a 0x316620b841d064a 0x316e1db83bd0ac5)) (q (w 0x1eaa025c0490095 0x18540818c5d8d66 0x318629a854298bf 0x1972631c3db0e51) (w 0x19a2632c29f0c06 0x19b2633c5990b2a 0x150a634c2fb0c66 0x317430b4c6b872e))) (q (q (w 0x31be359857298db 0x10aa638c5350095 0x31bc3d54c73880a 0xed43344c6f8c2e) (w 0xc2263ac4e30a12 0x2a943214c7785f6 0x31e601e8310954b 0x105a63dc3e906d1)) (q (w 0x5c3984c7d817a 0x75263fc0110036 0x3fa0c1c18300d2 0x3743a84c818d62) (w 0x2b2e56581d49907 0x28fc3d44c85820a 0x32262f88c74990f 0x322e20280db0855)))))) (q (q (q (q (q (w 0x31e2646c2f90cd9 0x3e415e4c7982e2 0x324635180ec991f 0x324e2c985970a85) (w 0xaf264ac6330cd5 0x40a64bc0e70352 0x9643744c9991aa 0x5c3b24c9b84a6)) (q (w 0x3276449801b0022 0x271e28489c706d1 0x74a17fc6fb05fd 0x113a37dc30d1372) (w 0x1c2418449b99886 0x32860d481d0993f 0x252a651c67d0a11 0xff420a4ca598d2))) (q (q (w 0x2ba43818308994f 0x32ae180820a9953 0x1f02575caeb0209 0x314a656c4d3097e) (w 0x18dc32f4caf8d66 0x32ce19183649963 0x150a65ac31d06ed 0x1dec2b34cb7963e)) (q (w 0x32ee19c84529973 0xb5c5374cbd81ce 0xcd265fc63b14df 0x330621384290746) (w 0x2eca661c00d01aa 0x32a408149b39366 0x29cc0d24cc581ce 0xc32663c2c114f2)))) (q (q (q (w 0xc641b24cc995d6 0x33363158a269997 0x1152667c0110669 0xc225bac98d16ea) (w 0x13743764a2f945e 0x13743944cd189c6 0xff46004cd389c6 0x232400d8c229803)) (q (w 0x33563cc87329847 0x335e2028459084d 0x1b6a43bc33910ed 0xad446c81a901ce) (w 0x6a415c46db84ee 0xbe437dccc50df6 0x98413b82c10db6 0x306e60d80730db7))) (q (q (w 0x141a662c0dd1519 0x127c2834cd9892e 0x328665082b899b7 0x33760ba81710531) (w 0x1dba66fc33908a9 0x37400e476f892e 0x3541894ce181b6 0x2aa6554830e99c7)) (q (w 0x26c41874ce58b5a 0x338606a8ce099cf 0xc4c0ba8a110711 0x2ba44f74ce9862e) (w 0x14ee2cf853a93df 0x105a4dec6d91379 0x33ae28389299252 0x19aa526ca4d0535))))) (q (q (q (q (w 0x267c1864ced920a 0x11e431d499f8c56 0x33c6206831499df 0x2c2679c62b0cd1) (w 0x29143cb4cf5812a 0x33de1818b6c948b 0x33e606d8aa70535 0x2aa67dc6b314a1)) (q (w 0x1df43814cfd8122 0x34061e385dc99ff 0x142263dc07118f5 0x2102681c361076e) (w 0xf6c6814d05857e 0x341e03281029a07 0xc324a4c9490a15 0xce42264c5198a2))) (q (q (w 0x342e1d283349a13 0x34361b080650695 0xda2687cc5b0a11 0xec42b14d0d9a1a) (w 0x343e68783b5876a 0x2c2688c35f0209 0xad2015c0b30056 0x3c43984d13836e)) (q (w 0x23b45558b169a2b 0x8540c44d17924e 0x346e3d086129a33 0x2dba68ec3270839) (w 0xf341ac4d1f8be6 0x441894d218ada 0x10a426084b50182 0xb72691c05b084a)))) (q (q (q (w 0xb6431d42dd80b6 0x349e49587a89a4b 0x2432694c0e70575 0xbda486c5c70c56) (w 0x189217bc5c70c56 0x18ac4ce4d2b8ce6 0xfec4c4499d8b4a 0x34b6261842c9313)) (q (w 0x179a697c54b1051 0x1f243374d318f26 0xc7c1fb8d1a9a67 0xfac607886687ef) (w 0x2a962d28aa490cf 0x2d3e2f885f7169d 0x17cc3ba897d0835 0x106e5a786470a86))) (q (q (w 0xd92323c33f173d 0x168c2ad4b9f863e 0x2bf60288afc981f 0x246e283891b0871) (w 0x349e3078d270a11 0x1741248575038d 0x349e1f38d268aeb 0x34d622783cb06b1)) (q (w 0xcf42b14d3788a2 0x171c3374d398b92 0x17b4556850a9a77 0x34fe027872e9a7b) (w 0x69250cca190c91 0x197a0d2c29d0282 0x3942bc4d418b72 0x1d1c6994d438aee))))))))) (q (q (q (q (q (q (q (q (w 0x154a699c8d10b8e 0x2e626a2c5810a72 0x3d43974b998496 0x10142284d4781de) (w 0x352e068872e9a93 0x353606e80d50e5d 0x265a6a7c1c51639 0x2eb25e0c2771782)) (q (w 0x1640e34d51931a 0x30402c872e9aa7 0x350a6aac2b7056a 0x188a6abc5810a72) (w 0x17343344d598b02 0x3a407586889ab7 0x21ae394837710d6 0x173419d83bf0781))) (q (q (w 0x158a1dfc90511d6 0x357621e83c1924a 0x298a6afc5a31a61 0x1b143944a638a6a) (w 0x358e18c84249ac3 0x359629a831f12dd 0x191a6b3c1070241 0x1c45c34d6980e2)) (q (w 0x23ac4c68b0a970f 0x35ae11e81c69617 0x19826b6c71906cd 0x2d4c20c4d6f8986) (w 0x2a2e1738a8a9ae3 0x2e5a6b9c3fb1769 0x3ec6a44d7581ae 0x35e607a82b89aef)))) (q (q (q (w 0x15126bdc9f70831 0x35c6a54d7d8a6a 0x5140a581389a97 0x126c2d58a24828b) (w 0x18ac489866a8297 0x11a423784169aff 0x171417c8bca88df 0x360e29c860a9b03)) (q (w 0x109a640cc810ded 0x3fa6c2c4250076 0x10725edc49917b6 0x17146ab4d878932) (w 0x2b462708ad09b13 0x56a6c5c9670511 0x58c2944d8d849a 0x2bde27a8af69b1f))) (q (q (w 0x36463098c8706c9 0x151a6c9c3c902b5 0x68262ac61518aa 0x15442154d958446) (w 0x365e39984188aa3 0x3fa6ccc3ef0a5d 0xf2c2284d9b91f2 0x11642274d9d889e)) (q (w 0x368637782889b3f 0x1efc2a14da38f32 0x369622d89368f7f 0x10a26d3c4cd19ad) (w 0x151a6d4c4270746 0xd926d5c6f50ee6 0x28fc5334dad829a 0x1c243bb4daf8f02))))) (q (q (q (q (w 0x36ce2c086209b63 0x113a6dac1630a5d 0x114a6dbc44d00b6 0x36da6dcc0f7069e) (w 0x11526ddc40508b2 0xccc2ab4dbd81ee 0x150c47385e69b7f 0x370626c852691cf)) (q (w 0x2404696854b0c41 0x370e03881029a5b 0x23e17c808f02b5 0x170a6e2c409084d) (w 0x14e42ab4dc78452 0x372e6c584189b93 0x19624ebc9d70511 0xe7c2128dcd8c02))) (q (q (w 0x5842944dcf8736 0x17b26e9c4c91ba3 0x170a6eac26507d6 0x16143134dd7844e) (w 0x376e4e287029bb3 0x19ba6eec2610bd9 0x29c40804ddf923e 0x37861ac844c94e3)) (q (w 0x113a525c40b1495 0x36542a94de38816 0x7b26cac6050aae 0x257415e4de5837a) (w 0x379e1ec852c92bb 0xada6f4c05d06b1 0x130c2124deb8c12 0x37be0de82b89bdb)))) (q (q (q (w 0x307e30b8265183d 0xadc6f8c2710511 0x88611081a09be7 0x37d615f819513c9) (w 0x5c008801b0e95 0xd4c6784df79106 0x4e2678c453089e 0x17726fcc4c9010a)) (q (w 0x11a41bb4dfb8486 0x11743104dfd872e 0x125c31588f09bff 0x380e01e81a09c03) (w 0x38162aa8553043e 0x158c2b382370361 0x382629c880a9c0f 0x9dc16080db0539))) (q (q (w 0x82c1728cb09c17 0x102406a868a9963 0x29260608a489c1b 0x196411382d10415) (w 0xb40f34e0f8cba 0x1eb41444e118072 0x63c13481ea8f5b 0x16ec2ac4e1380ee)) (q (w 0x38262c18e089c2b 0x9842b38779039d 0x5ac2c0881f067e 0xc7c2a341cf82de) (w 0x31b663680fe9c2f 0x20bc70cc93f1065 0x306c40b845b1a56 0x2e5c0c9881b1006)))))) (q (q (q (q (q (w 0x204c07d80f30e56 0xb0413b8a8d02d6 0x1cfe1fd873e9c37 0x313270ec6df13f1) (w 0x1cc08286af156e 0x289e24f8a26989b 0xbe440f81bd0569 0x1d6c482866d162a)) (q (w 0x313440183e70a12 0x387e27082c104ee 0x23440738def103d 0x14243ad88eb0872) (w 0x387c40185f307ce 0x13841608277189a 0xa6c060872a9c3f 0xad40db89d114e6))) (q (q (w 0x20940b389971782 0x1caa710c2c104ee 0xa6c0608e2381ea 0x274453982c104ee) (w 0x38960b388250606 0x14ec5ddc2d91775 0x6ec0de820b0e56 0x9dc4128167031a)) (q (w 0x38a662688029c4f 0xa6c71282b91c4e 0xc0c4e8829914e6 0xb0413b8167104a) (w 0x32ae0cd8caa9c4b 0xc0c4e882991c4a 0xb0413b882502ce 0x38947108e289c4b)))) (q (q (q (w 0x3d406b872a9c43 0x32a407f4e258182 0x38ae17c80e71953 0x3842716c2c11782) (w 0x1a4440d4e2f8436 0x1aaa348c1690b0e 0x203c25280ff1a2e 0x1f94716872b01ba)) (q (w 0x388441780c11c4a 0x5ac70c4d1781ce 0x2c1c3bc85649c33 0x206c6fa880304c2) (w 0x5bc0b58e190b8e 0x38664198e21105e 0x2c1c1fd85fd0dad 0x116c130880f1026))) (q (q (w 0x37d45b3880308ba 0x18ac0b7816d02d6 0x207c710882f1066 0x30b270cc2c11c32) (w 0x206c2d28a33163e 0x20bc419862b1c32 0x10bc70d4e199c42 0x345c70c841308be)) (q (w 0x20ca70dc2c10c4a 0x2f844098e1f9c3e 0x386440b8e1b101e 0x206a70dcd170582) (w 0x16142c088031656 0x205c53f8e1b103e 0x345c710882f1c32 0x388468b8e190cee))))) (q (q (q (q (w 0x20cc5db88129657 0x13645ba4d1788b6 0x20cc5d98c070f62 0x345c40b8e1f1026) (w 0x203c25286910c4e 0x5bc0b580d5018e 0x29d43f282f9105e 0x2e6c4128997154e)) (q (w 0x6f440f8e2102ce 0xb0413b8b2b0572 0x7c4252869096eb 0x1cac06e802d101e) (w 0xae441781bb16ea 0x9dc5538a750fca 0x82c10f821b1c42 0x2e6c0b3899705a2))) (q (q (w 0x38a441282c11656 0x2dd60ca8e268d23 0x301e037825f1991 0x4b6059812d015d) (w 0xa6441281671955 0xb045cd82770d22 0x30b2655cb2b132e 0x9842d2830d1b62)) (q (w 0x38844178cab1036 0xae45ba880305f2 0x1a4414d8a730532 0x265c1608b9b04ee) (w 0xcfc2b346919656 0x1592595c16f02d6 0x200c2c1881f0b8e 0x1b7c0b7816b13f2)))) (q (q (q (w 0x2dd63cf898d0f56 0x2532438c0dd10e1 0x1694616494d81f6 0x38743d54c2d9036) (w 0x5a470b4cab8c22 0x2d8c6364d1782de 0x36c668b881a96c7 0x32ae3488cab1055)) (q (w 0x386634886171055 0xae25bacb751065 0x9dc2c481bd14d6 0x2dd43d586b3057e) (w 0x1a4465588031c32 0x82c29d8a7a8b13 0x20940b3818d032a 0x184c62e810494f7))) (q (q (w 0x86c0f8806116eb 0x29ec180820b0532 0x16244128167018e 0xae40de88d91736) (w 0x1a4441582bf04ee 0x82c10d8a4c94f7 0x64c01681f10602 0x23640dd8a7b0e56)) (q (w 0x20940b382b91736 0x162615f858904ee 0x31b2395cba90f41 0x1a44415858901ce) (w 0x29ee18182ba8b13 0x2dfc2154ba9836e 0x121c25283f9101e 0x1f943158bb30bfa))))))) (q (q (q (q (q (q (w 0x5b44e88aa7105e 0x5bc0b4882502ce 0x388a0b3c8ed11ca 0x6dc18182bb01de) (w 0xa6c14e819302ce 0xafc13b86130f42 0x20ac2c48df51036 0x2d020b3c8330d22)) (q (w 0x24e421c45898386 0x59c65588028d23 0x1f96304829c82cf 0xd82412c9f91005) (w 0x2f0c2b24939872a 0x2a2654485549683 0xcca5bfc3e70bd9 0x9845834bc3874a))) (q (q (w 0x27e655b89f898bb 0x32ae31584e10cd1 0x184270cc4971205 0x2b92395c5a50e56) (w 0x38762bc8e1b879a 0x59c403896315bd 0x30b62c38c2c9c3f 0x38860b38adf100d)) (q (w 0x38a2711ce1d1015 0x1e84309882b0586 0x387c68d4e259c3e 0x38a61cf85529c4f) (w 0x1174311863d0ced 0x389c4158e250c4e 0x16144124e25901e 0x1b5c7128b2b103e)))) (q (q (q (w 0x389c4158e1f0ef6 0x345e4c78d16904b 0x388270fc2c30c4d 0x18ac4194e258dde) (w 0x5bc0b68e250f32 0x2b7a412c82507f6 0xa2a4aac82b12aa 0x30a249dc6131276)) (q (w 0x389c4154c29892a 0x206c68b8b2a9057 0x2cae2c28587103e 0x1bd268bc2c30c46) (w 0x200c56f89f993f2 0x59c403882b1a2e 0x10bc22f8e1e95bf 0x200c5958d178826))) (q (q (w 0x20944178673189a 0x197256fc82b15be 0x19cc6ff4b2b8996 0x20bc56f880f1c4b) (w 0x24ac50b4825904a 0x1d9c34a8e2095bf 0x20cc27083e70a12 0x1b5a412c825102e)) (q (w 0x73c412447388e6 0x389e2708a16839f 0x5b40b584731589 0x59c403881b02d2) (w 0x2b4c3c141cf839e 0x161440d881f175a 0x5a40b6816b0b0e 0x5b64128167100e))))) (q (q (q (q (w 0x5b60b681cf1005 0x14c20e7c2671625 0x13842834825878a 0x5b60b6882a958b) (w 0x31d41d885f313cd 0xe5c1c785ee9057 0x31d613e89169627 0x38b621e8b5f0d21)) (q (w 0x5b440984591c3d 0x205a718cc4d1006 0x10946f684871446 0x30b42a3882f0632) (w 0x1dec3c088e51256 0x207c41985c70aca 0x38c42c385851036 0x5a40b58c4d1006))) (q (q (w 0x204c22c840502de 0x387c401416982da 0x161c6d8416b93f2 0x188a0b7c169101e) (w 0x3244669481b8586 0x3fc28484951066 0x116c40b83e71446 0x208c003800502d6)) (q (w 0x5a4407816d1026 0x5bc37b892b0d62 0x1bd43b989f91006 0xf419940059c42) (w 0x201c0028954800f 0x115c3d2400582ce 0x2c6458a4167880a 0x5ae1d58dc682d3)))) (q (q (q (w 0x367a0b6c2c11781 0xafc43a416f880a 0x201e1ce8dce9007 0x37f2407c1651bf1) (w 0x164c3c248138b26 0x205e12e8ce48f0b 0x9ba1dfc4e7077d 0x330a136c26d03f2)) (q (w 0x1384699426f8812 0xefe1ee83be903f 0x208e244849506ed 0x1542417c53513e9) (w 0x19743308c650c02 0x154606d82eb09a2 0x19843008c090855 0x36c175895918ca))) (q (q (w 0x26643d0483389a2 0x61c14548758c2a 0x25664b3828c92ab 0x2eb24fac53b0c15) (w 0xe9433049f98e6a 0x302616086249783 0x30b620180e90875 0x36ac1454c4d867e)) (q (w 0x3246230852a98cb 0x330e07f88f911b9 0x17d43d685cf0cd1 0x141468289030a) (w 0x34ce2c381e899cb 0x17ec3228a57162d 0x169450c4d9f8bea 0xcfc2b14dab87ce)))))) (q (q (q (q (q (w 0x31fa6e3c5351b63 0x1242b44c7f915a 0x14dc1a085c70876 0xefc1bb86ed0d12) (w 0x144c688eb0bee 0x37e602281b09b9f 0x272a6fec0e90871 0x237421b80e9068a)) (q (w 0x1d5427649cb800a 0x38c64638e218dc6 0x150a719c33f0875 0x38d62fb831d0b4e) (w 0x1052671c0dd19c5 0x23b449384a114da 0x175e11b85d694db 0x14aa4f1c9e31465))) (q (q (w 0x8dc2f64825904a 0x17cc6ad4e37845e 0x38e622b8dec9ab7 0x179c2f682110f09) (w 0x247e48f8b149c77 0x1b1439d80630315 0x1742294e3d800a 0x1394334405980b2)) (q (w 0x58c0aa4e3f8c62 0x1394273894a9c83 0x2b543d44e43800a 0x251c3de4ad58c26) (w 0x391e13982889c8b 0x39261f883ef0021 0x392e41485b90cb1 0x141a726c6050855)))) (q (q (q (w 0x2cf2727c509071e 0x143d74b3d800a 0x273600289cc8f5f 0x19fa33dc0050cf5) (w 0x145ea467f800a 0x1a26002868897ab 0x1a1a39dc0050e75 0x143744687800a)) (q (w 0x1bae00286ea8dd3 0x1a1254ec0051539 0x143504685800a 0x7de00281f68d43) (w 0x2262cc00518b1 0x146524009800a 0x252e002894a994b 0x21aa64dc0051935))) (q (q (w 0x143d6486b800a 0x1eb62c38e1e800b 0x39462c285871151 0x159a729c6e70e9d) (w 0x161470f4e558686 0x396647a82b89caf 0x14e40de85830af1 0x22340c0883c9cb7)) (q (w 0x397e64f87ca9cbb 0x1b1e0c586870d8d 0x398654e86cd0361 0x34aa731c4e70cdd) (w 0x12246754e6588b6 0x5c3b54e6789b6 0x39a6450801b0022 0x113a735c68906ed))))) (q (q (q (q (w 0x2f02736c40d01e6 0x6041454bc18746 0x7bc01781e89cdf 0x39ce30186589ce3) (w 0x39d658085f50de5 0x8a61148227027d 0x2a062be81731501 0x12aa59ccb390a85)) (q (w 0x114a255c6e10e9a 0x156a73bccf106b2 0xecc2f34e79833a 0x1e7c48285cd0cd2) (w 0xbba73dc7a70f26 0x1273ec1f90406 0xa340758023041e 0xbfa73fc0ff020a))) (q (q (w 0xafc53c42ff83ee 0x6fc1a9857a9d03 0x137c26d87289d07 0xadc0db8a089d0b) (w 0x39aa504c2c30576 0xafc4384e878636 0x3a2e0de857e9d13 0x1e8434a892714b9)) (q (w 0x168432d4a5d8f56 0x1c2aa4e8d8b36 0x167c2cd837f0aa6 0xdfe0d4857e800f) (w 0x752747c4e111b5 0x1742bb4e918302 0x3a4e2cf859d0af2 0xa6c30580c70df9)))) (q (q (q (w 0x3a562cf85a1149a 0x74a6dec3531b79 0x23da5fec61517fa 0x5e45964e978c56) (w 0x3a663598100965b 0x378274dcb03000d 0x15a26f0cdbb080a 0x16b44a54cbb9976)) (q (w 0x3a7e2fc8db09d3b 0x354e15a8d53056d 0xd82750c92511a1 0x10143054ea3867e) (w 0x9dc752c59f0b42 0x2ff60398bfc9d4f 0x17a2754c03b0665 0x380c2a94eab8b4a))) (q (q (w 0x166c0ff8e038aaa 0x3abe4568ead8b3e 0x14b25fec1a917f9 0x116c5724eb1898a) (w 0x38e62028e389d67 0x3ad626184051b09 0x3a2a75bc993089d 0x36c2745c59f0b3a)) (q (w 0x23da75cc8f70be2 0x2441ac4ebb85fa 0x3afe13b82b49d7b 0xaea760c0f50df9) (w 0x367c66a4ec381f2 0x273266acb17094a 0x114a762c27304ea 0x39c15e4ec781f2)))))))) (q (q (q (q (q (q (q (w 0x1902765c2f91d93 0x1e5a766c62d091e 0x3b0a4a3cb7f128e 0xfec52a4ec385f2) (w 0x1152767c4c31106 0x752768c0f91326 0x9dc1634ed380e6 0x1e7c4758e329dab)) (q (w 0xbe46944ed78c2e 0x1440ee81c69a53 0x71c02e8d7683bb 0x3b6e2e5894a9db3) (w 0x155276cc4591db1 0x2e8276ec59f0b36 0x22b4503ca070ef2 0x171c00581a11dba))) (q (q (w 0x8140ff88b7038e 0x8160d4884710ba 0x15dc4508eb30c41 0x23241028d43038a) (w 0x98453f859f070a 0x8162ce82c3108e 0x20bc60a835b0bd9 0x1b7c472898d0f2e)) (q (w 0x171c13086d70daa 0x23240c082611da6 0xb0c4238a7f10ba 0x167c1028579116e) (w 0x29fc1618eaf0b3a 0x20be3158642840b 0x36c2102c2050c45 0x247c3ad85f1131a)))) (q (q (q (w 0x13842e383e70a12 0x16746a188b71d5f 0x19cc45088c90b3e 0x121c55f4edd840a) (w 0x166c2d082eb0cbe 0x9744a54edf863e 0xc3c68182fb05fa 0x1c0438d875d0612)) (q (w 0x25c424a84891332 0x2f643fd8edf10ba 0x3a6c1f388ad063e 0x3b744498b031106) (w 0x19cc45088c90b22 0x26a44564e9b840a 0xb0c42e88471d5a 0x3a6e74d8ead8582))) (q (q (w 0xc7c511876f0eb9 0x1b4276ec4970edf 0x19da770ce070d0e 0x3b8e74d820508ba) (w 0x81674d8a830409 0x16747498eb30aed 0x150a541c59f070a 0x171c29a8dc7131e)) (q (w 0x169418f8a83116e 0x814450845b1126 0x3a6c4628ee31106 0x1a102c6271192) (w 0x189c10288ad1dc6 0x122c59e40079d5a 0x263e0bc828c840b 0x24ac5628ecf1141))))) (q (q (q (q (w 0x371c3bd8781124e 0x2afa541c5c7090e 0x2c3c44188a1063e 0x2324541889317c2) (w 0x166c2d08659090e 0x161c4568585116e 0x23b45194a83800e 0x2c3e315877b157f)) (q (w 0x220c74b831f0f7d 0x224c0d48be11d86 0x171c5878dc71742 0x2a0c46285a51192) (w 0x22dc2c388ad0a6a 0x36c23dfc0070b0a 0x2b1c1b04945928a 0x6a47614a838a86))) (q (q (w 0x26344828ba10cde 0x37e2563c5090eb6 0xc240828ba105fa 0x266438086ab0ef6) (w 0x21744b888230da6 0x16445ec87fb1dbe 0x3abc4498ac709c6 0x220c18f85c707ce)) (q (w 0xe1456384d91bc2 0xf9c2e38587115a 0x228430c8eaf1126 0x22dc3df88c90ce6) (w 0xe1600388470b0a 0x1e4c2a1835b0bcd 0x3a5c3e187c711ca 0x2e8444981a91d86)))) (q (q (q (w 0x16945878c151b8e 0x23242e38385118a 0x161c45b88ad0a6a 0xe1600388470b0a) (w 0x1efe2d485a71295 0x18ac187893d1629 0x3a4e575830e958f 0xe1474dc26100e6)) (q (w 0x16842658658870b 0x295c52a4ead8b36 0x270c58a4ec38c82 0x3b3e38e8a4e9387) (w 0x36c276fcb0f1829 0x270c3e285f70efa 0x3b8e19f85c7162a 0x294a772c2c30709))) (q (q (w 0xc3c4418701124e 0x168432c84870986 0x1c1c2861b0b36 0x3ba633e8a229dcf) (w 0x19642438683061d 0xe1430d85a10b36 0x3b944238261000e 0x3bac77388a09dd7)) (q (w 0x3b9e772884704c2 0x3bae5118aad16fd 0x228475682c105dd 0x160445b85c71dd6) (w 0x211c1308ee7115a 0x3a3432c84871dca 0x166c10485a103fe 0x232400383850c36)))))) (q (q (q (q (q (w 0x8267228a3283ff 0x22b43e982c110b9 0x231400383850b02 0x1e772884703fe) (w 0xc3c4cf87090d49 0xf74409438587ce 0x1e4c58a8bb30bda 0x1c14375890511da)) (q (w 0xc3c2d686ff0e02 0x171c31585911462 0x22dc4cf82fd05f6 0x3b944238261000e) (w 0x1e46481ff118a 0x56c0ffc05706b1 0xc7c20c459b88a6 0x184c64383669d1b))) (q (q (w 0xfde24b83f6990f 0x34662a38d190a85 0x3ab634487130651 0x14a2772c31f1331) (w 0x1314773c4f708ae 0xc7c2478ca69dd7 0x3bbe13a80089ddb 0x3bc60be825903a9)) (q (w 0x14d463884351c0d 0x9fc0778a389de7 0x3a40804a398812 0xc74635850a9deb) (w 0xbec64a4c6b87c2 0x1c3ce88c09def 0x211e42382611df3 0x17ba77dc07306d1)))) (q (q (q (w 0x122c5f54efd84c2 0x1a2277fc5070a12 0x190a780c0e901d6 0xce47454f038c5e) (w 0x2c54782c437116e 0x23ac42386310802 0x173c54e4f07920a 0x28dc76088d89e13)) (q (w 0x1592760c59f0b42 0x1a442f880eb1cc2 0x252a785c5c7162a 0x22b421b83bf1c6a) (w 0x22dc7458e5b0672 0x167417d8f071e16 0x1e8447281c90b22 0x1e7c482898d11d6))) (q (q (w 0x1c46088470c26 0x3c2c7824f079192 0x7242c88c6911c6 0x1e7c482898d11d6) (w 0x1c46088470c26 0x97412b8f071192 0x3c1e15f88d89e0b 0x10c13a8ce51c79)) (q (w 0x414427828d004a 0x1acc2c8887501fe 0x1e7c48287ab0d2a 0x220c00388c10c22) (w 0x13dc783885d16fa 0x232417d8a9d01f2 0x974423859105f2 0xc745414ce584ae))))) (q (q (q (q (w 0x3a2c72d8339115a 0x17842f188b71296 0x17c431885c70b9a 0x1674336866f18d2) (w 0x95c12e88470b22 0x230430b879f120a 0x224c4648ce5000e 0x178e4508ef91e0a)) (q (w 0x2c52672c05b15c9 0x9741834e3d8c56 0x230469385e29e0b 0x8442f345e3800e) (w 0x9743ce4f0b8bda 0x22b2786c0071182 0x3a2c72d8339157a 0x1a2255ec8470b3a))) (q (q (w 0x41407480eb004a 0x139c272837701fe 0x23241c985e30b22 0x1eac359898b1312) (w 0x3a2e00388c10c2e 0x39fa787c3970bcd 0x2e40854e7f8b22 0x9dc7448ec09e23)) (q (w 0xc3c73f885d057e 0x1c2442382f905fa 0x185c3d586950d66 0xc2446480071182) (w 0x1eac3848e8b1106 0x1c4608e7f8c2e 0xa3401480049d17 0x3c1c12e885d1332)))) (q (q (q (w 0x164417c8ef905fa 0x3a52760c8c9108e 0x3a5615f8277129a 0x1a543848ec10611) (w 0x41402180e70f42 0x183c3d586b301fe 0x1bf2760c0071182 0x101475a8e6d1b6e)) (q (w 0x224c760888308ae 0x23142f184d91d16 0x138446446fd9142 0xfe450987fa9d17) (w 0x9dc74a860b05d6 0x224c423859f0b42 0x1ba22cfc5e31d16 0x17b466882571c8e))) (q (q (w 0x164428184951e1a 0x1e4c3d586950bc6 0x1c46086170f4e 0xf940148bd48b43) (w 0x142c20b841d14ba 0x164427185c70b42 0x178c55e88b71256 0x41402187a9147e)) (q (w 0x249c2cf885d01fe 0x185c3d586b30f42 0x252a2cfc0071182 0x167c46445a184ae) (w 0x29761de84ee8b3f 0x167e37e859f1189 0x231637e8e8b0bc5 0x220c4628ea71125))))))) (q (q (q (q (q (q (w 0x3a2c44948c58b3e 0x37c47524abd8bc6 0x230430b87ab0d2a 0x231442e8abd000e) (w 0x167e37e859f1106 0x179a37ec2f90611 0x23b42d58641071e 0x23163d387930f42)) (q (w 0x1c4608e7f1125 0x2af62e38d7e9127 0x3c1c46488b705f2 0xafc13b80f91bde) (w 0x167c42380071182 0x316c6b04e7f9126 0x396c2fc818b116e 0x21d41908289051a))) (q (q (w 0x16ac29584571106 0x190c2438469115a 0x28f433a8bb31466 0x211c0e485910b3a) (w 0x228431e85e309b2 0x18ac73f885d1126 0x1e8447687ab0d2a 0x167c308879f131a)) (q (w 0x22840b080071182 0x39fc42e87370ff6 0x2df22cec59f0c56 0x178c26c873781f2) (w 0x224c2ce88831142 0xbec374459d9192 0x211e66887fb85fa 0x18ac3338a3d118a)))) (q (q (q (w 0x23b42cf85e30b22 0x167430b88c90f42 0x1c2418480071182 0x1c46086170f56) (w 0x16465a688f6800f 0x390a2cec3fb14d9 0x5ec3d7459f85f6 0x3644a945e3851a)) (q (w 0x220e0d4856890bb 0x17c42b248938576 0x22b62e38b151143 0x159245bc48b1295) (w 0x284a11cc2350472 0x1a5449382890bf6 0x18c07581009183 0xef41d985ec80c7))) (q (q (w 0x254e1db843a9193 0x3c0434483490875 0x39fe2348ca69ac3 0x33ca236c46d0f31) (w 0x139c21b8e8b8772 0x1b9c3a784ae9d2b 0x11bc3a984ae8e9f 0x23ac21d84371e02)) (q (w 0x105c20c83930f3e 0x3a963d0892707f6 0x3a32753c371095d 0x3be64938ec187f6) (w 0x3a322d9c5b30c85 0x8bc0da4f07924e 0x1b82786c1d103aa 0x12bc752874d076e))))) (q (q (q (q (w 0x105c20c839308de 0x3a963d0892707f6 0x137c6368f011045 0x1e8449383fb082e) (w 0xd740824f138c2a 0x23ac3d586b3086e 0xfec20c8f158f3e 0x3c5e30a87a1124e)) (q (w 0x3c041bb84e71099 0x10ec1ae81009e33 0x3c7601281049e37 0x10643d586b31e26) (w 0x18543d0892707f6 0x4140128f189e27 0x211478b846f1e36 0x1e7c47587ab0d66))) (q (q (w 0xfec20b84190726 0x3c6678d84189e2f 0x16643214f1b87f6 0x16741bb4f1f8b26) (w 0x167627284e70c56 0x3c86780833b06ed 0x3c5a791c1850519 0x18543d089271882)) (q (w 0x72e0e58ba09e2f 0x3c96190833b1cd5 0x34ea793c26117e5 0x2e72794c8ad1746) (w 0x7142bd4b9d800e 0x18a464682b69e57 0xec41dc85e6991b 0x3cb60bd828c8763)))) (q (q (q (w 0x19b41dc863106ed 0x173c33743b98cde 0x3cc6048805e9e5f 0xcec19f86ed0a6d) (w 0x14de29b87989e67 0x95612d82551539 0x96e250848f0e51 0x1562753c36b1d4d)) (q (w 0xd0479246578cae 0x2c4c3a74f258636 0x88601a82209627 0x2c4e46484691625) (w 0x3cd60ba81730569 0xd9279bc31b0829 0x14da79cc34100ce 0x47229bc6630b8e))) (q (q (w 0x16e40d0466380fa 0x3cf61d983609e77 0x277a105c0070415 0x1c3ca49df800e) (w 0x27ee00389fa8f2b 0x2a9a172c00705c9 0x1c4e74aa7800e 0x23f600388fc939f)) (q (w 0x2582326c0070c99 0x1c4e84961800e 0x46003801093a3 0x5a4adc00712b5) (w 0x1c00d4017800e 0x333e0038cce8037 0x348a67cc00719f1 0x1c7074d23800e)))))) (q (q (q (q (q (w 0x32c60038cb09c1f 0x2822724c0071c91 0x1c5404a09800e 0x2a061c6850a800f) (w 0xaea79fc0110f11 0xc7c6494f4181ea 0x6c00b87689927 0xecc6174f438022)) (q (w 0x3cf61db8f3c985f 0x3cfa7a2c3e71291 0xa7279fc01b002e 0x38827a3c17502e2) (w 0x11c62f8847118b6 0x1cba7a4c7930bd1 0x179a7a5c0110036 0xe7c32c4395872a))) (q (q (w 0x12e0258e069e9b 0xa1a7a7c0470875 0xafc78b4f518bea 0x37262c18dc89e2f) (w 0x3d4e20a853d14d1 0x151a7aac22d13a1 0x34c43d34f578a6a 0x16942a44d318c1e)) (q (w 0x37260ca8dc89eb3 0x11a424b84a11c41 0x3d7604a80aa9eb7 0x3d7e4c484691c41) (w 0x3d8619c8e0910d1 0x3a927b1c25d0315 0x43c1054ea59e3a 0xb9409f813b0106)))) (q (q (q (w 0x854361818a9e3b 0xa4321867b0a82 0x21d4427828d0bea 0x150662080eb01d2) (w 0x82a43ac1951d01 0x2a2c7b2c3030602 0x24440d488b30576 0x39c6f788bd0ad2)) (q (w 0x20d41db83bd0876 0x26347188f6784ee 0x3c5c307879f11d6 0x213423483fb10c6) (w 0x200424b84a11882 0x22f27b4c989094a 0x15044a94f6b9c12 0x128424b83fb1ebe))) (q (q (w 0x23b43d586951312 0x183c3cf88eb0f42 0xe4c20c45419ed2 0xfec08d8f670e9e) (w 0x3104426898908d2 0x21d24a9cf170a82 0x15a445981b11eaa 0x19fc45e86cb1de6)) (q (w 0x3ac07480251bde 0x4141db83bd01ce 0x128c7af841918da 0x9dc78b89531002) (w 0x20d4620884d07f6 0x1eac3598541119e 0x263447587a1124e 0x262478986150f3e))))) (q (q (q (q (w 0x1acc2a08ea492a7 0xfec20c8f130f56 0x150630a87a1124e 0xc14109809d00f9) (w 0xaf408582f9023a 0x1cec0de86990d6a 0xa342b18025117a 0x9c42fc8273020a)) (q (w 0x3ac07485410512 0xedc1de843b01ce 0x218c20c83931ebe 0x23ac4c68f1312a6) (w 0x1acc34a86c1124e 0x1eac3d0879f0e12 0x262423483fb0c2a 0x3a0204ecc41109a))) (q (q (w 0x3c9420c4213831a 0x1506114865e860b 0x4400d80170039 0x1a6610f8660803b) (w 0x3d2a35ac9d10cb9 0x12644004953802e 0x3a961938e6a9313 0xce419f8f6b10dd)) (q (w 0x23ac21b84191de7 0x18543d0879f124e 0x3104426809d07f6 0x3c4e13b8dee813b) (w 0xad278bc257130d 0x3043c44f4b8c0e 0x3d060dd8f409eab 0x25da7afc2df0415)))) (q (q (q (w 0xba47b3c9d11eca 0x3a1e1908e869ed3 0x1dae07780f50ed5 0x249c3d586b31e31) (w 0x1e841fd879f11d6 0x3a1c20c4f198c1e 0x3c6407480eb1ed7 0x183c3d0892707f6)) (q (w 0x27604e84e709ca 0x3a1a78cc38f06c1 0x19aa7b6c0e901d6 0x8fc0f34f6f8b9e) (w 0x25dc4e84f7193a2 0x382459b8e5a9ee7 0x171472d886c9eeb 0x3de610a82869eef))) (q (q (w 0x3dee33585e1060d 0x18ac3218a3d0ff6 0x3d94532820a9efb 0x224e17c889294cb) (w 0x17a27bfcc45060d 0xb942a04f818b9e 0x181c15e83031eca 0xc0c6c645418bfe)) (q (w 0x36364058579166e 0x2741fd8f150c1d 0x3c8421b409d9316 0x6f42b288b49317) (w 0x3c562cb85950352 0x3824455831f0a85 0x16542c98db1116a 0x310404e88450b2e)))))))))) (q (q (q (q (q (w 0xce4764843a9e43 0x9c447588e51e42 0x16643d085fd1e2a 0x1e7c4c6859707f6) (w 0xbe404e8c41108a 0x24142ca88c70cd6 0x2742cc860f0f3e 0x203613b880c813b)) (q (w 0x5c44048a8d1059 0x2a9c7b28d129d93 0x344e13b829b0282 0x3c8607a80ef10e5) (w 0x1edc42b89351ea5 0x121c10d8bb31a66 0x237c0448139026e 0x1e2415a8f650292))) (q (q (w 0x2eb246fc0f501de 0x2cba7a9ce33124a 0x2cbe42c8f6110da 0x2cbc7c1cf5310ad) (w 0x6a40de8f8590b2 0x3b241fd80e711be 0x3e1e04e885f02c2 0x161470ece1d0af5)) (q (w 0x3e2e59b85789f13 0x3e3e2c28f8d8af6 0x17f43e4855f0cd5 0x3e1471987410e8e) (w 0x1c6c1b2455f90b2 0x1842d28b388bfb 0x1c0f785330672 0x1cfc45e85850af2)))) (q (q (q (w 0x39c11f886f1166 0x6dc5cd8b99056a 0x5040bc8aa705c2 0x37d44668a8d0536) (w 0x38ca003c09d04ee 0x21644348911124a 0x24962c386268e7f 0x344a59ccaad0bd9)) (q (w 0x233a689c09d1d92 0xc52003c975000e 0x25d629d860b0196 0x84a7c8c3930e9d) (w 0x84e1818f65154e 0x21cc0dd8f210576 0x20b468980d101ae 0x12644944f93813a))) (q (q (w 0x3352494c3fb15a2 0x5047b34ad18c56 0x14d456888cb0536 0x9dc7908f131172) (w 0x200c6fa88af105a 0x2b4604e87fd07f6 0x1f8266ac2971ee1 0x22e412882671ad2)) (q (w 0x27440db8cf71c22 0x20b413b8f21149a 0x2741fd8a9f1196 0x2e744bb8f5e9ecf) (w 0x3840c680c31eca 0x3d9c7b48a4d1d02 0x232c41682770826 0x2741fd87fd153e))))) (q (q (q (q (w 0x219a568cf9315a2 0x2332433c31f00e2 0xad2568c09d15a2 0x9dc55381b70426) (w 0x168c2ac87309ebf 0x10643218319063e 0x38cc3a0892711da 0x18ac7c7882107f6)) (q (w 0x8040bb8173002a 0xbac14b8f5f1062 0xa5e06b80d101ce 0xad40de8d650ed1) (w 0xfec07a8f650e62 0x33740c6827702f2 0x35c14b88e910ea 0xa5e5688d1301a2))) (q (q (w 0x265c15c81730425 0x84e5688277052e 0x1e04e8ec9000d 0x34414bc0f50eb1) (w 0x6ec3ac4d1381ae 0x34406b8d130572 0x1e13b8213000e 0x15f43398b0515c9)) (q (w 0x5047b242138c4e 0x25044ba4b0584ee 0xad44a0c1b7037a 0xa6c0c98b0502da) (w 0x2b4413b8df5151a 0xacc7178f6492eb 0x39c7a987f4960b 0x171c5a24d138fee)))) (q (q (q (w 0x155c2d182510a66 0x344c2c3855b03e2 0x2d161fd8a9f0fee 0x27445a28d731175) (w 0xad40d481b7037a 0x64c016803b160a 0x25d406080e114e6 0x1c56882770826)) (q (w 0x3847a3497581ce 0x104c4ba8019001e 0x2c642b44975800e 0xcfc5a2c5c71d2e) (w 0x344e1fd8a9f0fee 0x1dec49380e91ed5 0x3ac27284e70ad2 0x2ed45e285c71c5f))) (q (q (w 0x344c1fd88bb067e 0x31c5ce860a978b 0x21d4070818d0a76 0x2f144e88a7311d2) (w 0xbe40d4817313f6 0x3c4c4cb8b9b0572 0x2b4413b841312ea 0x359445e4975800e)) (q (w 0x188a689c8b3178b 0x2e6468985850426 0x10bc209880d13a2 0x9dc14d8df507f6) (w 0x37d44a08a8d02f2 0x2a340c982770536 0x427 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,93091199058786144848232452),(3,55617266184822279421730868),(4,387322213545590788),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,981897982155915292),(21,7674638256168252850309),(37,108209708004949294739423255),(42,113260906021007),(44,999917878961823879),(49,153937466695687),(71,999887088273317903),(77,125355601207437),(78,8120885333),(95,15237379927543069720595),(114,1121523314164293729),(138,9224371956933029240979),(150,62870636581021727692275848),(160,828761849185280148),(162,8228238735114278961292),(165,8389402701),(166,3481929),(179,1139534415213011092),(180,1616862093402497118),(181,16913375373),(182,136901949825159),(183,1121518367436087446),(193,1333121018260430853),(196,10773132750418941878276),(197,10773348923201055662084),(204,43985162911752),(208,810742502202318980),(209,6510133289),(210,68915560935102388437680260),(211,1026919682631049348),(216,1324083581899038726),(217,1324114368224616454),(218,1324114368627269638),(220,8560320698775009263749),(227,1035923583082487942),(229,108202919603131817482592293),(231,7674633757517434462344),(238,1035925232752582793),(251,1806001728584532012),(255,126457663250575),(258,2576175538225075449395465706487852),(260,563017030409109552),(261,102266259734690),(265,2776693255116327924826771132417568899209027669),(272,98967322140813),(276,8744747577974843482260),(284,1612345298024652847),(285,130870278536229392593764366),(291,999900284091367574),(298,1783483730447704105),(301,14610384314611744284750),(310,11879645328),(311,1026939476591943827),(322,3394439627833014984716),(331,83022926872702),(359,155039394127890),(365,124258908332187),(366,14966907031),(370,1139514621251829917),(377,138551150149788),(379,4686036004056188305456),(383,4649056922773817245740),(386,841831266569084167774582398994),(392,887298196832829572),(393,896305396087570564),(394,950348591616016516),(395,124804368744580),(409,116561924366468),(410,125358017388676),(411,125358554259588),(426,126458200178887),(427,77380439978837199902269574),(428,126457663250566),(433,180875367694404),(443,1837526928123871308),(445,923326993851793540),(447,1071983720075411495),(448,932334193106534532),(450,572025879065796656),(451,986377388634980484),(452,119860593524899),(458,1657385141381210181),(464,67707446749699107198189704),(472,202317387915335),(474,1612345298024800335),(476,1010274529158593929368744550462),(479,227057674674255),(480,1544795152240623686),(507,563016480653582421),(519,2793593),(520,981902380739747986),(525,114852565035852490252918852),(543,11275468809),(548,1540278906014556182),(549,1544788004811014224),(566,15237452008780970213426),(567,186923352809557),(568,886403153830026617971119218764),(569,163281033904164),(570,124826092304153396034289690),(575,1008928926440472731),(597,262472305979671137239970709532),(631,38085074455495893823635532),(639,67707742001203571661652110),(667,1022660578643478133876143570994),(669,15436906723),(672,5132011720998753307411646059298964),(680,9445872502353392214173),(687,313089688625210243656003363777265992613910),(697,18790817814),(698,131404995559591),(708,1071984270167023791),(712,115465624213971494951764030),(717,569519521424225365397653946518),(718,1032565307883643844397829382229),(719,314468810017979606455573397548),(720,32039854985043497118474284),(728,15385147562958699274317),(729,1711436586065633325),(730,13429788191944442740780),(735,138554371768492),(736,130307430383788),(737,138554371571884),(747,13503584176538181550119),(749,16040902830),(750,16040706222),(753,11363671760105730547718),(766,228703116754952),(797,138555311210682),(803,4685936913315822444552),(806,9334881263145949913236),(811,76473007717346079250292900),(817,703230943148113449829527584772),(824,945894393560854486646461612094),(829,213856219611140),(830,2891784),(831,216055242866692),(832,138004615635100),(833,21542740060),(834,1751958533056086060),(835,222652312633348),(836,224851335888900),(837,7748447747163028619411),(838,229256563753013),(839,8117414157133615890579),(840,115465033918161135642271766),(841,62870636653085369849487502),(842,3547445),(843,235303877705781),(844,9445872506202152607909),(845,3318029),(846,3481873),(847,3547409),(848,1769972931565568044),(849,3252503),(850,15938558890169411821616),(851,3350807),(854,3557179414),(856,3514649),(857,3547417),(858,77380587633858429484122274),(860,3318043),(861,3416349),(862,3394583760615424368652),(863,3514653),(864,3547421),(866,3252517),(867,30224768984008543076139012),(868,3350821),(870,3252519),(871,3285287),(873,3350823),(876,3449129),(877,136901344698376),(878,2582850441485029261320),(879,3547433),(880,1751958535203831884),(881,1769972933713313868),(882,999917878962200726),(883,1806001730732277836),(884,1819512527466643500),(885,1842030525603495980),(886,1824016129241759820),(888,3579091736498750930966),(889,562996686222671901),(892,1715930838434488356),(893,6789203493946868965384),(894,2621631),(900,3547457),(901,3187055),(903,3252549),(904,3318085),(907,3318087),(910,3023177),(911,53332488617992),(912,2941257),(914,218259904036963),(915,3318109),(916,1783483732595425356),(917,563016480653541412),(918,80273342496875),(919,756685010740740136),(920,1026900988382969956),(922,2941269),(923,123709958054101),(925,218254266122244),(927,569506823791896192379183857686),(929,3449175),(931,3514711),(933,954843394345042004),(935,307041169819187842248950251548),(936,1134987379439861884),(940,80273342496894),(945,104465953898547),(946,963850593599782998),(948,1035908187637710950),(949,123155436830816),(951,563005485268828245),(952,3449189),(953,3481957),(956,2941225),(958,3449191),(959,3481959),(962,37480722248671019093557292),(964,810728206269186100),(965,657604719426961424),(969,3481969),(970,1040435979876663446),(972,1860053722890649650),(973,1031448572636463213),(974,991280),(977,3088753),(978,9335065929974743187604),(982,136904567357609),(983,93091199058786144848519174),(985,209464347951152),(986,68915560935102388437680265),(991,32947139749155317058322478),(992,1117012568181407864),(998,563005481980076068),(1001,68726255165481),(1010,950360688592978068),(1011,176480005619765),(1014,562996686222655517),(1021,1819524075560099884),(1025,99517144924293),(1027,9445872495206566863053),(1029,1044962122311188649),(1031,8301958157414907936913),(1033,1837528577726980174),(1035,8389361709),(1037,140754200363177),(1039,4685936918815998361662),(1041,15053020599040051159118),(1042,9445746396616225054880),(1044,9445872513899271258316),(1045,945892588104301574292467490895),(1047,208915733127276),(1049,9445872501803636400285),(1052,77380587534781988810170516),(1059,38387305919409498479910956),(1063,8120606770),(1070,8449599696438547423365),(1074,991294),(1075,68726255427601),(1076,1035926876180766772),(1077,846783026873813153361980653572),(1078,1035926878865449012),(1079,125352781979717),(1080,7859141737249454235781),(1081,1116972980930379896),(1082,125906699329705),(1083,972895731105456151),(1089,1612380483202375750),(1097,108205649932928860409086015),(1104,1612356293946564646),(1110,14094924830806597419046),(1115,2535563673064669874986708757757996),(1120,15976758422209103831069),(1122,1697925787183595597),(1124,202316515500080),(1128,1540287703718486098),(1129,12618036870511105556559),(1130,2892057),(1131,828761848849604741),(1132,104465954152598),(1133,1720444885033271358),(1134,1540282755446382614),(1135,12505114708316597362530907198643911844784961633626737076748340),(1136,114860497212369227316109380),(1137,1720444882952806462),(1138,3416421),(1139,4058770140507771895876),(1140,136901815607460),(1141,3383639),(1142,3416445),(1143,3121505),(1144,4612235516962065334364),(1145,4612235513113774637133),(1146,1071984270166614182),(1147,1720444884832018494),(1148,2810137),(1149,1265563178176757782),(1150,8301953676907440742550),(1151,1540282755446104086),(1152,77380587570808037050065044),(1153,186923151450197),(1154,3383679),(1155,3137917),(1156,6936791011218812985484),(1157,3121521),(1158,4686036004056188289104),(1159,20670210101),(1160,1612349146651205702),(1161,3137657),(1162,463921344993206294),(1163,9224227824150620029085),(1164,1580821749363753036),(1165,3579091739247999860758),(1166,572010485097603134),(1167,4686022490508124471376),(1168,188571949088836),(1169,3121461),(1170,1121522215793655977),(1171,3416405),(1172,572010484829167645),(1173,3514721),(1174,176478126571600),(1175,176478126587984),(1176,2629941),(1177,20737146928),(1178,3449173),(1179,1013428677844287638),(1180,1477240606530576454),(1181,66524010659876),(1182,3137857),(1183,572025879065829414),(1185,4686022493256701829161),(1186,1661888742552256599),(1187,60479649595440),(1188,66526963794000),(1189,32039854985043497118449708),(1190,968375086901174407),(1191,846777897163399315),(1192,959370087072440467),(1193,981897982156013608),(1194,1387164214124494853),(1195,1603336997244919844),(1196,22884556836),(1197,77380587498732848208527522),(1198,1441249748434731056),(1199,9335025395928627650708),(1200,105015844151461),(1201,3416373),(1202,436900846740488214),(1203,2793781),(1204,3136315825087020679204),(1205,2924885),(1206,196268530483268),(1207,3726683702387559399460),(1208,436899747094724676),(1209,1071984270166769833),(1210,455616644585929015479493107764),(1211,855785096015585430),(1212,25703202864),(1213,3557105700),(1214,3514709),(1215,972895730301034646),(1216,3449209),(1217,6493974569610130817105),(1218,2629753),(1219,8120680496),(1220,702630817612669013),(1221,6936846556150277352343544537473028),(1222,3383655),(1223,20670881845),(1224,1720444883154198590),(1225,116010826121366),(1226,9335052421375286984858),(1227,136901949825174),(1228,229253879201845),(1229,4686036005155095838768),(1230,4686036005155565453360),(1231,572025879065509936),(1232,12349366422),(1233,563017030878797874),(1234,3121529),(1235,563017029805056036),(1236,6778429481),(1237,21542379570),(1238,2621481),(1239,210564866326636),(1240,3121473),(1241,69827377725502),(1242,2793769),(1243,2531625),(1244,74961592143371466978656376),(1245,3221561382),(1246,1896106156053831718),(1247,972894631594852445),(1248,3137879),(1249,38387896242240905932324934),(1250,3449161),(1251,436900846270709768),(1252,436900846270726152),(1253,465523892308108917260761201217490842075140),(1254,262474420308376188456381071364),(1255,9298203974172413624516),(1256,1139514621721690274),(1257,963862685744357416),(1258,235851754487888),(1259,23018774578),(1260,229256563998812),(1261,194072191909980),(1262,563017030140919888),(1263,76170886956420413016080517),(1264,1463728159052120140),(1265,14021128846213328445476),(1266,101167217803412),(1267,12618144956902162448454),(1268,2793801),(1269,139102919516317),(1270,9335097462319832735908),(1271,18858098736),(1272,9335097462319832473764),(1273,71333560125763488272449669),(1274,1126026365982359730),(1275,1603340847750471748),(1276,1535784104560877606),(1277,828761848111349908),(1278,137454121795771),(1279,124259512541371),(1280,1724931989905834064),(1281,1062977070778040389),(1282,1139511872942481555),(1283,33249260523574189116170278),(1284,9187334327205899813014),(1285,1139511872942481541),(1286,3579091739247999860806),(1287,1711437685778645084),(1288,1139534965237235890),(1289,1531277205324840989),(1290,102767254987942251570307154),(1291,23623114846),(1292,563009333559525456),(1293,572025878931578972),(1294,2891838),(1295,53332622934078),(1296,4161183794),(1297,23623114844),(1298,68726725288028),(1299,563017030140936221),(1300,1153058409375523029),(1301,21475344425),(1302,1135011022027194523),(1303,68727664902206),(1304,68727664902192),(1305,208915598884965),(1306,162730472685576),(1307,137454121820307),(1308,14295474323),(1309,117108525678739),(1310,208915598884909),(1311,3514697),(1312,8117553784115428565140),(1313,1711436586065715249),(1314,3022856),(1315,53332622753860),(1316,999887088206897294),(1317,120411020517526),(1318,846777897163571333),(1319,180325276237865),(1320,18791718920),(1321,186923755470933),(1322,1531279404817883218),(1323,3121493),(1324,1711436586065633372),(1325,1711554783766872149),(1326,38085258972478975867797580),(1327,1720444882952634419),(1328,2293801),(1329,1603350193733673028),(1330,67101803230257777208434838),(1331,180324605132841),(1332,1026919676791791668),(1333,2293911),(1334,15385147574503101579341),(1335,9261292448533922095272),(1336,22884302856),(1337,136901815607429),(1338,76169374120719644240347284),(1339,53332488536132),(1340,103366442524836),(1341,101166815166614),(1342,12544222866021097775172),(1343,140754200363189),(1344,1585320401323008069),(1345,3984951637365066612804),(1346,180326417088520),(1347,180326417088553),(1348,940904556004053346858570825820),(1349,1031425481885720733),(1350,136901345706132),(1351,436899746759098376),(1352,1044961022799282245),(1353,1044961022798503973),(1354,68725651447861),(1355,6641584539998488272936),(1356,180326417088580),(1357,68725986992181),(1358,1783483730447679532),(1359,572025877857714205),(1360,4612235516961729716306),(1361,1855551773201891413),(1362,1711563579859968068),(1363,851279847053607069),(1364,68726725247024),(1365,208915598639187),(1366,3023201),(1367,486442092244631600),(1368,53332488536072),(1369,53332488536105),(1370,454916894853079110),(1371,3481897),(1372,1477236208819634246),(1373,9224371956933029675165),(1374,572025880273805374),(1375,229256563998821),(1376,53332018757661),(1377,2531609),(1378,1585336894333091927),(1379,572025879065772080),(1380,92370050818182),(1381,1265537886321934344),(1382,1265559329550417942),(1383,12545173125541533229092),(1384,74960190033170581072551988),(1385,238047824592932),(1386,66525822763076),(1387,3473416),(1388,2793494),(1389,50583239802902),(1390,83019302608978),(1391,28790497374),(1392,12618144956902162473030),(1393,2433032),(1394,117661570228358),(1395,8302025743849005645984),(1396,3449113),(1397,2629640),(1398,393238),(1399,4161142806),(1400,1067457028019355804),(1401,1044961022799618212),(1402,2293765),(1403,68010194893611054185111712),(1404,136904768684213),(1405,972895731307806868),(1406,1044962122310688903),(1407,1603340847750209572),(1408,563017029469773853),(1409,1121523864994226360),(1410,472950223541155072772687437957),(1411,162730942472230),(1412,1612349146651058246),(1413,15237506057473788264470),(1414,1153058408905744568),(1415,197370861035621),(1416,180324604715016),(1417,911161349525590077253867667484),(1418,1720444884832018526),(1419,1531292598487629853),(1420,3137895),(1421,1044962122512515238),(1422,1121523316177813670),(1423,3121509),(1424,572025878931480612),(1425,8302007728900404797638),(1426,1013430327178879174),(1427,118761685827731),(1428,423388948346871830),(1429,9445872513899069669533),(1430,1062975421307985957),(1431,38219949996325063522992006923194515478),(1432,1535784104359411750),(1433,109413756452999),(1434,74960337620640570996211832),(1435,16040648878),(1436,194071184932912),(1437,66497856833789775383339156),(1438,38387490413869084560539692),(1439,4058770141607283441712),(1440,38387453520385336395939878),(1441,382851053001408520),(1442,4686036001305194381350),(1443,69521019982594984262156422),(1444,226506777952304),(1445,196270208417840),(1446,1612356293946564678),(1447,4612172461619144204356),(1448,4612235513112969232461),(1449,1535786853340037188),(1450,7221171720671603680784827072421956),(1451,12544812889799421239348),(1452,9445746394417134698656),(1453,77379554463061318959366301),(1454,77379554476576516559077533),(1455,1040455769877504071),(1456,576949881743031782161312530582),(1457,101167016493177),(1458,101167015452695),(1459,1121523316177961144),(1460,1071953480082833553),(1461,101167015649303),(1462,1040435979876712623),(1463,68727665008732),(1464,69827377963100),(1465,544992186069606422),(1466,991240),(1467,8117504253864033755205),(1468,1724930340168572950),(1469,572025880273731646),(1470,1013431976379195542),(1471,202317522280496),(1472,1035944471051493460),(1473,1035945576267300947),(1474,8560320698771720708229),(1475,22012264465),(1476,1022418282630906004),(1477,1040432680938946695),(1478,1873557925038669862),(1479,1612349146651090982),(1480,8191210148874247389329),(1481,1711436586065502237),(1482,1135011021691650204),(1483,8449437547608159715461),(1484,131403989008559),(1485,101167217893526),(1486,76473819184912146277613718),(1487,1477236208819552264),(1488,1612349146651205670),(1489,101165136601127),(1490,1657394489109307440),(1491,101167016493119),(1492,101166815191190),(1493,1612345298226036774),(1494,1612345298226176038),(1495,1139531664621265005),(1496,97318457376933),(1497,208915733127260),(1498,4685936913318104317974),(1499,572025877991956509),(1500,6494006103054195196039),(1501,8338788611661828890771),(1502,954848892909928583),(1503,116558702747783),(1504,1153060606586691772),(1505,130306356584580),(1506,8486069782990484553764),(1507,4686036011753105244222),(1508,77380587633865579531305157),(1509,1720444885033402430),(1510,972895731106103367),(1511,1130533264211607716),(1512,1135032458745126981),(1513,1139547610023633080),(1514,32039670540121858879045636),(1515,180326417072136),(1516,436895898468384797),(1517,436895897662758934),(1518,50583239688200),(1519,968389381894357087),(1520,1153058408234655928),(1521,202326180470832),(1522,633901773084911518939671339176),(1523,76472122102460217629556876),(1524,8523413688832585220262),(1525,1837526928593731665),(1526,1139540462862303411),(1527,1657385142790520909),(1528,1130522268155822230),(1529,24696938544),(1530,3023129),(1531,7933045805483725848723),(1532,968371786755506323),(1533,118209647976595),(1534,91817341485097),(1535,229253879316548),(1536,1531277205727518788),(1537,1585336894333083677),(1538,1585336894333083733),(1539,4161085457),(1540,140754200232117),(1541,8117540287063797440669),(1542,9335025395928627847325),(1543,1044961020786016365),(1544,8117540287063797440645),(1545,1117015317564457080),(1546,1612358492500041798),(1547,193520556802127),(1548,911213333151293993680575471624),(1549,125356473065513),(1550,3547184),(1551,991249),(1552,1477236208819634217),(1553,119860593524862),(1554,202326045212752),(1555,53199119357155448965890183),(1556,193520556744781),(1557,24696938576),(1558,188022327394323),(1559,202317388046415),(1560,968356942811529342),(1561,3137817),(1562,1585335794821406800),(1563,25503432811),(1564,208915733127269),(1565,208915598639163),(1566,3547177),(1567,3088425),(1568,991273),(1569,1117010915222388856),(1570,1720444884831576111),(1571,103366241058964),(1572,118761685926086),(1573,1333156202162733064),(1574,188023401275411),(1575,114861087508179586625798212),(1576,13209309965288424849455),(1577,18790817797),(1578,544991086826258468),(1579,544994935452770340),(1580,841831266974935055394060419076),(1581,1612345298024915023),(1582,19864559654),(1583,8120352776),(1584,1603340847884836932),(1585,14610298741270820560972),(1586,3726683693039764258852),(1587,210015244607582),(1588,210015244501051),(1589,13135667103081949831245),(1590,991254),(1591,8120508438),(1592,1612345298225651719),(1593,990910129817288852),(1594,1126004373065261213),(1595,21475876923),(1596,108312969494662),(1597,180326417072145),(1598,1531274456545288211),(1599,1026940575633997924),(1600,2531350),(1601,76170185763930494244798588),(1602,26391030824968),(1603,66525822763016),(1604,14094897809208564785231),(1605,8117535783463230546077),(1606,115461676867482286417764446),(1607,118210252128422),(1608,633900261816965561004399952032),(1609,195720251220053),(1610,1720444884026376251),(1611,104465550336023),(1612,23689609224),(1613,1819512527466668073),(1614,981902380337037398),(1615,3547198),(1616,89467299855024883839041544),(1617,53332622835720),(1618,7748194937404919201578057411706924),(1619,1531274456948449348),(1620,507926),(1621,14093884498193632993367),(1622,9335169515514481582200),(1623,29058473989),(1624,76473265944715673285705885),(1625,1477236207812411397),(1626,15053020601238873030725),(1627,1715930838434857028),(1628,1873554076412198950),(1629,886432171481282684980134993958),(1630,999917878961037335),(1631,76171587928187214358814888),(1632,8412688192243149996164),(1633,51682885672982),(1634,1121513417351659653),(1635,9187505472788638302376),(1636,4161142792),(1637,180333127974920),(1638,572025878663118940),(1639,1026940575633998021),(1640,14942434715138039472204),(1641,14610393321811267543116),(1642,42040709774929214065692443350488227976),(1643,1121517267924459668),(1644,1585335794821480533),(1645,1585335794821480477),(1646,103366442524835),(1647,999917328870326343),(1648,959366236432547868),(1649,7859209291242790887558),(1650,117661570228375),(1651,3121200),(1652,626461136084909589234153734276),(1653,436900847076155474),(1654,1860056473280561214),(1655,138555311235258),(1656,69823657410009289765077124),(1657,1720444885033402462),(1658,7674638264415596716172),(1659,127005942497455),(1660,64382089111547529435299997),(1661,29059375112),(1662,6493974569610130817159),(1663,2941249),(1664,16040730798),(1665,1585447395251576900),(1666,1026922432013565992),(1667,18790662151),(1668,999917878962176071),(1669,130307430326404),(1670,99143944944950097314693188),(1671,13209454080476299665487),(1672,18791145541),(1674,8412683654553561759844),(1675,9187523506977551081557),(1676,881501563282706316697627066372),(1677,3407993),(1678,1531279404817883141),(1679,68727597662291),(1680,131407277514886),(1681,4564077015301645584507787325751447),(1682,138555311210687),(1683,8120967262),(1684,101166210342935),(1685,1139547610023657656),(1686,5192923331458787924176897320853652),(1687,633901773896644844117984641221),(1688,66527836340304),(1689,75264081708555524902273188),(1690,69521204589670402033369222),(1691,8486475169637499846790),(1692,196819494387791),(1693,1720444883556876350),(1694,495449291499372592),(1695,6198786132583686111272),(1696,9335178527112722612397),(1697,9187550532977523703905),(1698,1121526065091354820),(1699,92369111253032),(1700,972895731307823254),(1701,6678478045741919027240),(1702,7859128219301800099880),(1703,1121523316177813639),(1704,1860043277731553318),(1705,8486358059002610696360),(1706,57430765635247113562521640),(1707,1121527164602982497),(1708,1153058409308528824),(1709,1720444882952806479),(1710,33249260510085932839911446),(1711,233662126604368),(1712,123625283092460846325055492),(1713,990910679573217349),(1714,463926292661288996),(1715,156141053771805),(1716,572013783363747857),(1717,1035925232349929606),(1718,226504764604424),(1719,9445872506202488479932),(1720,3984951637365402255428),(1721,4685936913318305644566),(1722,8449437547608159789189),(1723,972895731307823239),(1724,101167016493191),(1725,13135613063734913310788),(1726,1603340847884836900),(1727,572025880273862718),(1728,1720506462113882237),(1729,1126026915805282482),(1730,990910679573217413),(1731,1531277205324726301),(1732,1121523316177100897),(1733,22884556850),(1734,574474002033427405741900431510),(1735,8302034753247350751377),(1736,66525151657992),(1737,8191295734861366821014),(1738,70126147096801536703266948),(1739,226505100247108),(1740,77379554490087314904318097),(1741,2809878),(1742,972895731106570390),(1743,563000536660860957),(1744,27649286194),(1745,549493036112322610),(1746,1121520016703504534),(1747,9335174015816044224660),(1748,972894631594926228),(1749,68726255525980),(1750,233650919079944),(1751,197367035363369),(1752,1612349146651181143),(1753,1153058409308528856),(1754,9445746397715736690833),(1755,999917878962176135),(1756,999917878962151559),(1757,1121518367436087431),(1758,1040453574143393927),(1759,70126147164364328817426564),(1760,9445746396616225063007),(1761,18790662161),(1762,990910679572709523),(1763,1612349146651205719),(1764,1040457421158785193),(1765,382851052867067954),(1766,1153060608667254995),(1767,68623971410889460827654563190678896644),(1768,8302034753247350751389),(1769,8302034751047790600349),(1770,24696963089),(1771,138554371571901),(1772,1121523315305283753),(1773,2695489),(1774,202317522141225),(1775,4685968444013859700798),(1776,75264118773202451481403598),(1777,999919528296767638),(1778,8560329682881567031432),(1779,9445746397716004733009),(1780,126457663250599),(1781,116011228922006),(1782,9335065929974743187652),(1783,1040432680939102358),(1784,20670996533),(1785,1387213151184011317),(1786,125906229469332),(1787,981901280825409620),(1788,1324083581899038729),(1789,16040706225),(1790,1540282755446358035),(1791,1153058409375604949),(1792,4686036004055785652309),(1793,71335183677961894102401192),(1794,71335183677961894706446504),(1795,108209708004949294739423238),(1796,127008962560169),(1797,1121513417351659677),(1798,959366236768223379),(1799,77380587633858430155210914),(1800,6789194545579406041221),(1801,8560068465856640852101),(1802,8449626711987856973988),(1803,1603336999258464292),(1804,1531292599292977237),(1805,131406002446470),(1806,8560329705974331129990),(1807,136904768684201),(1808,38085074460002242498510924),(1809,70126220951341720818466950),(1810,1139547610493493461),(1811,193522570109015),(1812,8560320698774741164228),(1813,1564823),(1814,7748727289405614060789395989651478),(1815,172881721430969244383014913364776324481047),(1816,4649011904371877331020),(1817,1540287703248683030),(1818,195719848419405),(1819,202315508604967),(1820,1139534415213011140),(1821,911161349673182041492402323532),(1822,1720444885033345118),(1823,1720444884026613847),(1824,8302034716959037333646),(1825,314468810017979606455237853228),(1826,25568985136),(1827,20670013493),(1828,1013429776952729733),(1829,9445872513898734256301),(1830,1022438075987951764),(1831,193520556818509),(1832,1121524411662123108),(1833,1571814550109012044),(1834,1612345298024448007),(1835,136904701575337),(1836,8781695141205238923414),(1837,130857387729065),(1838,8412679160296561352741),(1839,3137598),(1840,32038674249289998237229062),(1841,14093884489945752133694),(1842,1139547610023649464),(1843,436899197473169490),(1844,1008926177124515936),(1845,32039854985043494433767428),(1846,122060287959187),(1847,1387164214124494889),(1848,8560118009301034123397),(1849,1153060608667254963),(1850,562997787881807901),(1851,549710667369995814319500083332),(1852,8707908163811694452869),(1853,1697926886695206991),(1854,103915929854108),(1855,1531276106215891012),(1856,103366241099940),(1857,8560329705974398263431),(1858,14610298741271156154444),(1859,32039855016569794759639046),(1860,959366238378991749),(1861,14093884498192559104071),(1862,186923755413586),(1863,14093884498192760496190),(1864,10920927384338698674184),(1865,393224),(1866,115465033918169381509677135),(1867,1720444885033345086),(1868,29058318344),(1869,41),(1870,309517956961044677848734318638),(1871,1612349146651090995),(1872,1616848897383784530),(1873,1477237308465479748),(1874,2150185509078979950898182321487878),(1875,12839492374438441771036),(1876,116561924366485),(1877,1657393389731881008),(1878,30226244885681618611650564),(1879,69825901371479),(1880,77379554490085665703985309),(1881,9187491977934352736390),(1882,9335065929974877429893),(1883,8191327264456402321558),(1884,115465624213971494951903294),(1885,1720444884832018479),(1886,1035941177348726927),(1887,104465954152614),(1888,186923755429973),(1889,37783433354955438108090450),(1890,262474420123940274566078980100),(1891,122060287959238),(1892,89620130758708),(1893,97867675459607),(1894,1711436585126027349),(1895,202865264607273),(1896,999917328065298598),(1897,162730942472228),(1898,136351858450600),(1899,544992185599803414),(1900,75264118741675602070536359),(1901,274854729056008854737420501036),(1902,68726255525973),(1903,572025879065829446),(1904,886396201584064465941450244100),(1905,572024229798330455),(1906,229254953082933),(1907,8302025743299115614368),(1908,6510313480),(1909,8302003224201131196573),(1910,1531292599561445461),(1911,3173078699497383575556),(1912,1333121018059104264),(1913,6235566998301337772101),(1914,153937466515464),(1915,210015244632123),(1916,229254953099349),(1917,180325276221481),(1918,202317387923497),(1919,15054128499942419603550),(1920,224855966539780),(1921,208915598770235),(1922,21475344429),(1923,229254953082962),(1924,14610393324560650289196),(1925,202317522141229),(1926,89471357796387604540751878),(1927,1657385142253649997),(1928,1270064576834265111),(1929,1040432681140428950),(1930,196823924138091),(1931,8120680495),(1932,1477231810236170308),(1933,12619104324228106330134),(1934,626464157218677832465591206033),(1935,25502392427),(1936,136349576364152),(1937,169331569106989),(1938,32039855025580842439712786),(1939,24696938537),(1940,115465624470698665555320926),(1941,1044962122311188615),(1942,169328347815977),(1943,1720444882952634415),(1944,7305658333200229924999),(1945,32040224014508262012059719),(1946,12752191651),(1947,1531274456545771597),(1948,1477228511097069575),(1949,76473302878739515617616004),(1950,180326282944580),(1951,981897982156111924),(1952,104465954054279),(1953,1035947774888738918),(1954,8120967260),(1955,101167217795220),(1956,233653603762224),(1957,124807321944230),(1958,9445872513898734297293),(1959,12617964804666367746055),(1960,169333045501988),(1961,3800484190580791099414),(1962,6641507992001781465140),(1963,1603338098971279396),(1964,1603350193599184932),(1965,38085775481313039936561230),(1966,6494042131851214160008),(1968,8449419526606472929332),(1969,10773348925949834731524),(1970,12819202210),(1973,841831266569075158925791346694),(1974,32039855025580842909474839),(1975,1720444884831682607),(1977,626455090828532135695547121814),(1978,127008962363561),(1979,8449419526609157611572),(1980,1387168612171005997),(1981,14094753694022032531518),(1982,122115602805093649527840874),(1983,14094753694022032146479),(1984,1657394489108856879),(1985,564555063376437201102078001174),(1986,4665399918335828677977887385894934),(1987,20554418688556970038666229149834050448485608235060),(1988,75264155684703894810968198),(1989,8560329705973324562598),(1990,1044962122310992038),(1992,307041169819187842248950194204)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753263,get4 s2753263 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753263 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22cc0f785851789 0x6ec02782d112c2 0xa6c0bc821302da 0xfec7648df5151a) (w 0x3820f7c277013a 0x1d62109c0c1160a 0xad4109880d94e6 0x2452109c0c104ee)) (q (w 0x200446788bd094a 0x6dc07389d11283 0x25d40f78213037a 0x20342098ad1000e) (w 0x1c4ba81ef0182 0x3045de421395a2 0x84c00780e0901b 0x104c0f780c1101a))) (q (q (w 0x7be4ba800715a2 0x84e14d89d114e9 0x1adc2b2823303ed 0x191461d82cf0be2) (w 0x26343dd830b0242 0x1ccc4be87090d82 0x22f42528b170e7a 0xbe41fd8801119e)) (q (w 0x3a44a041f7841a 0xb444e8820b03ee 0xae40b981a91e26 0x7de13b89971736) (w 0x14ec1058bbb0eb1 0x29cc4748875031a 0x5cc0dd821303ee 0x3c4c4cb8b9b0572)))) (q (q (q (w 0x2b44003897503de 0x125c594400784ee 0x3d4a0f7c85509c2 0x50c46f41f787f6) (w 0xacc40482ed10c2 0x20241fd8f65055e 0x1c04e885f10c6 0x161c0cb8a148427)) (q (w 0x1cfc58588570e66 0x27442f83fb10d2 0x39c2119c86d10b2 0x8cc2c288f50486) (w 0x202410580f50f12 0x39c04e800710be 0xabe13e827f0c0e 0x161442b886d0e7d))) (q (q (w 0x87c10d81e91a66 0x217c1fd82b5055e 0x84c00380e7013a 0x7be7c381ee8427) (w 0x6dc15882e510c2 0x39c00388090426 0x38a109c00710c6 0x202420980c1160a)) (q (w 0x86c70880e28e7f 0x104c39f82b5055e 0x84e00382130182 0x215a157c6771035) (w 0x6f442c81f7165e 0x39c1fd82130352 0x161c7c141f7800e 0x1c0fb88628427))))) (q (q (q (q (w 0x1e24044813683ef 0x3bc7b281490286 0x7dc003880901ea 0x1e247c482328e7f) (w 0x217c217823381ea 0x9fc30380e7013a 0x181c13f8232901b 0x217c217873f056a)) (q (w 0x218c073809d000e 0x39c0f74233800e 0x1dfc3e488ac83df 0x138446e87450e8e) (w 0x218440d867310aa 0x217c073821303de 0x216443183fb013a 0x8cc0d481bd0562))) (q (q (w 0x245442c41ef800e 0x4f40f684870b0a 0x38c044818f005a 0xad47b281490286) (w 0x3040738809101a 0x50e209809d10be 0x50a109c67308bd 0x218c0f781f7000e)) (q (w 0xfec7c24143800e 0x6a40de886303df 0x50e00380e70286 0x7de1fd862b0abd) (w 0x34ea119c6731655 0x8cc42a84e116f2 0x7dc430830305ca 0x180c138880910b2)))) (q (q (q (w 0x274003885f0572 0x7de0a182bb05f2 0x23d4405824b166d 0xae430382bb0b0a) (w 0x139c4938f6a8467 0x3a5c77187c309ca 0xbe41fd804101d2 0x8cc0fb88590576)) (q (w 0x274003885f0286 0x16743e1455f8c56 0x7c7808e971dc6 0xae413f855f0f12) (w 0x7dc42c82bb05f2 0x1c42f81430466 0x207a0fbc62b013a 0xc0c707455f87f6))) (q (q (w 0x157c42a86730996 0x21822afc2f91012 0x8cc42c855f03ee 0x1c42f82b90c06) (w 0x218c0a182bb013a 0x27e45ab4143800e 0x6a40f741f790ae 0x38bc77141ef837a)) (q (w 0x6a41fd886910da 0x7bc31581bd10b2 0x2b8442a41ef800e 0x1e0440d87470ce6) (w 0x21a40fb85690b0e 0x217c43688590352 0x7bc43081bd013a 0x1c43180070286)))))) (q (q (q (q (q (w 0x2d5c39a8c148287 0x161c42c886910ae 0x2184339881b0b0a 0xfec4948a9f10aa) (w 0x217c0a187eb10c6 0x188a003c09d000e 0x362442c41438b0a 0x27c20f7cb150cd2)) (q (w 0xafc42f41f78322 0x1e04e80070586 0x1f822afc90b1465 0x5e44b7459d80e2) (w 0x29c420c47358532 0xfbc1f887c08e7f 0x207e27c87c0901b 0x309a46fc7471e35))) (q (q (w 0x171c5a648f580ea 0x24a62dc820a922b 0x25f43b987bb189d 0x250652a85a50e72) (w 0x25863d889051d2d 0x25d62ab8bc30aa9 0x1e5a50ac5df06c1 0x25b45aa4a718e12)) (q (w 0x1ce43b98aa492db 0xc7c20c897d0f76 0x38cc4e088f694eb 0x2a9674c87489383) (w 0x2f0a568c20f0bd1 0x2b862ab85550076 0x2c160f680610201 0x82a594c25d1c85)))) (q (q (q (w 0xa6c1508279031a 0x23d613488f484f3 0x3a72595c49715b5 0x132400d4b2f8b56) (w 0x2d4c20a4b558972 0x250618f894096a7 0x1c413289ef0205 0x2de612b830c93df)) (q (w 0xd9a5ddc333139d 0x1f243384bbd829a 0x10dc3a287470efe 0x174e1a284e70ba6) (w 0x3cfa338c31f16a5 0x3dfa5a9c4b7098e 0x61c0028bc385fa 0x1cf434a828d1e46))) (q (q (w 0x3b9420c87010f86 0x23741d88f5a978b 0x1bd447587930876 0x3882613c2890dde) (w 0x1e4c21d88dd0762 0xfec3d887b911d6 0x190c2fa8c269877 0x123c25083fb1876)) (q (w 0x313e0038c27952a 0x95c1bb85d10bd1 0x61c0c280051e02 0x1ee437c86950f26) (w 0x3e022e8c0eb0f7a 0xd1c21b46f984ae 0x1be40028e431296 0x341a1a3c28904e6))))) (q (q (q (q (w 0x3b945e286ab01d6 0x18ac689c3fb063e 0xd1c2e88c3a9a67 0x1064791848f064e) (w 0x24d43c98aa116a2 0x1edc3dc869511d6 0xfec51987bd0f62 0x35c21a3c0070b4a)) (q (w 0xd1c2f8862b10de 0x174628083fb0b4a 0x1bdc4be8bd10831 0x344c4674c3b8512) (w 0x17d461d4d89800e 0x174400383fb1b12 0x30ee0de82328ba3 0x10626c4c33f1829))) (q (q (w 0x357256ccbd115b2 0xdda6fac4e7068a 0x86c09e4e119e02 0xad47b281490112) (w 0x1cc47c48e710c0e 0x6f461d80ef01ea 0x2cbc3214149903a 0xbf417d84e711da)) (q (w 0x38cc4e08ee30e82 0x39440a44e2f8c56 0x22cc2178e2f1152 0x252c34a8e468293) (w 0x174c10682570f96 0xbe47b2899f1d2e 0x2a5424784a107f6 0x123c24381488ba7)))) (q (q (q (w 0x2a7c3fa8161152a 0x38be1fd80071166 0x9fc39d801f0e61 0x139c15b8f4104b6) (w 0x18ac40e8ee30ba6 0x30ec4548007152a 0x38bc07380e901d6 0x290c18345d39166)) (q (w 0x241438087bd0cd6 0x38be37789630d2a 0x174445882c30ba5 0xc6460745d18cea) (w 0x174e47689990c86 0x1d243a08695131e 0x39464648e20981f 0x3c6a47fc8ff0511))) (q (q (w 0x1bdc47586b112fa 0x6f47c44e998dde 0x368a764c5391d3b 0x1da400f868904ea) (w 0x3bc07a8e0906ee 0xce419d83411e66 0x14f46078e330876 0x12841fd80e70c56)) (q (w 0x1c2c38a95091e 0x155429c88bc9e37 0xa3460781791c66 0x313c74c85a30c7e) (w 0x2a542c3850107f6 0x18fe78d80e7000e 0x168c20c8a570c85 0x313e2ab85550632))))))) (q (q (q (q (q (q (w 0x8c4cc86ab0201 0xada735ce6b0052 0x1c043038f1b8dfa 0x18ac1fd85d3189e) (w 0x28267b28a089e67 0x161c79981710322 0x38c2799c0070586 0x10dc3bd853318b6)) (q (w 0xfec60785d3189e 0xcfc54a848f0942 0x263423884368ba7 0x17d414486ef11d6) (w 0x91c53281910ba6 0x39d4250833f1002 0x20d461d8a95117a 0x387c29285131e66))) (q (q (w 0x161c28083fb0586 0x1ac2fe4471800e 0x96c743873b1332 0x18ac19f8ee309ce) (w 0x11c22e9ca95091e 0x11c633a85d10c7e 0x2c2c0d486a91609 0x22ec2e3833f1ae6)) (q (w 0x3d43a88ec9032e 0x161c21782c301de 0x27022fec0e7119e 0xaec6d882f90be2) (w 0x35cc3a281a90efe 0x18fe2e383fb1c66 0x36c403583e31b9d 0x1dec399836506c2)))) (q (q (q (w 0x3a1c4cc84190e36 0x171c1fd84e709ca 0x17d44eb49c1867e 0xfec4e08ee3086e) (w 0x18fc07480eb067e 0x14f41618c3b1176 0x11c400388cf0bfa 0x228a238c5d10cea)) (q (w 0x1c04e88cb1536 0x6a459845d188e2 0x11c469988a68bfb 0xc7c6b8463f800e) (w 0x11c431f889a9383 0xc4a31fc0071536 0x39c56c49d79666 0x234256cc63f07f6))) (q (q (w 0x2c161fd831f1242 0x233c61d84e11176 0x11c431f88a51162 0x18fe56c85d10586) (w 0xc6415c85fd0831 0x15542ad86070a66 0x18fc2c38d168bfb 0x17b2238c4710ba2)) (q (w 0x35b22e8c3d904a2 0x18fe2e3833f1616 0x2b66250848f1295 0x112e1f3844b11a1) (w 0xcfc46885f10781 0x171c27083c19dc6 0x2cce1328e929663 0x313e3f08c0f80e2))))) (q (q (q (q (w 0x209427987c107e2 0x345e23085310a56 0x3dd4699c3030579 0x58468b4d6d837a) (w 0x2a5424384a50ffa 0x11c421784131146 0x2a6c003809d1196 0x345e04e88cb000e)) (q (w 0x3a72575caeb0611 0x1dec6d84d7381ea 0x3a762c3881a9b9f 0xc7c1a385f11ae1) (w 0x22a21a3c3fb0b4a 0x3a40758c3b0ba6 0x1fd40b0814901ce 0x121c24783471166))) (q (q (w 0x14041fd8a951cea 0x345c74e80070586 0x44409c414988e2 0x372c2fa8d12868f) (w 0xb0c0a145d387f6 0x371c50a8d708287 0x50c45d8535067e 0x1ccc39c898d029a)) (q (w 0x3a744588bd10832 0x345c238814907f6 0x28565878d888293 0x104c689c45f0c49) (w 0x11c468b82c3085e 0x345e0c78f6488e3 0x3a120a4c14908e1 0x2c6469d44718d9a)))) (q (q (q (w 0x13943188ee29d93 0x3d4e2ff81f69e67 0x1f027adc2650619 0x179a7afc65f0b6e) (w 0xc6c3a74f678e3a 0xa227b4c419082e 0xc947524f7192c6 0x3a9604a820a864b)) (q (w 0x3dfe13482670415 0x3e061f6892f1eb5 0x1c2e9c31f0ba5 0x2f127c1c09d119a) (w 0x9d41928bc58bea 0xc961928dca9f0b 0x1aac3a08f4f0201 0x382445c4dcb81d6))) (q (q (w 0x3d3e21d8e330672 0x3d3c3a089271ed1 0x1394273863d07f6 0x3e0c4578149119a) (w 0x128c7354f4f813a 0xa2456d828d04ea 0x1c1fd8e991e9e 0x27446684e509ce)) (q (w 0x3d3e34387fa9cd7 0xd941f1806b1c21 0x106439c814d06c2 0x3da607483fb1d0e) (w 0x139c7358f87886a 0x39ae04e88cd09ca 0x1b241468f6315d9 0x106420b839306ee)))))) (q (q (q (q (q (w 0x3ac6e58e99124e 0x13947c18e6b0002 0x7241fd88cd09ce 0x2332735c007013a) (w 0x2747358e9989c2 0x3d8e0758f869cd7 0xfec46e8f070e81 0xc967c283249f07)) (q (w 0x1fec380825d061d 0x1a1c1448a2112c6 0x3a41fd8419064e 0x1c7c18d8b01d6) (w 0x6cc12b823a9b17 0x272c37487fb0776 0x1d0c3658f23086e 0x1f1433f86870d2a))) (q (q (w 0x2f1433483270f96 0x17346c585f504e6 0x7241fd832506d6 0x3e0c07580e9000e) (w 0x25547a7866c8367 0x1ccc34a89051e46 0x3ac0748ec10e7a 0xc7c5e2423b8c62)) (q (w 0x3e0c07581b30476 0x1a0d9c00707f6 0xc1421b423b8512 0x1bbc37b88eb12fa) (w 0x3b8c45c430587f6 0x9c42fa8d6d0777 0x39c07483050476 0x23340d988af1986)))) (q (q (q (w 0x22e211dc09d1cd6 0x38fc58a85c51cb6 0x38241dd43058c62 0x1f143a184370672) (w 0x22bc11d8631060a 0x2741fd88cd0366 0x1d7450b423b9cd6 0x30743cb4305924e)) (q (w 0x272e0758f688777 0x2f1660781630fc1 0x2ffa6c5c0230519 0x3fc56d86ab1f22) (w 0x6442dc85fc9cd7 0xc9444e889b0b0e 0x3ac21a8c3b1412 0x20641fd80e701d2))) (q (q (w 0x229c16184e509ce 0x1c0a4823b0ce6 0x139c1fd8e6a8bfb 0x8ec33988a709ca) (w 0x39ae2fe81490c7a 0xbf412e84a31c85 0x32a45768adb05f6 0x229c1fd85fd1cd6)) (q (w 0x17f611d81490ce6 0xae417c81a91681 0x27c43038533056e 0x282444e81910b8e) (w 0x161c66180e71876 0x206416181b31136 0x8ec0a48673114e 0x3bcc21d45fd8bfa))))) (q (q (q (q (w 0x249c20c86a911d6 0x13841fd80ff0d56 0x136c26f8f630bfa 0xfa41b34e6b8bfa) (w 0x30ee1618c3a9de7 0x1d6c49383bf1ed5 0x399c1f385090eba 0x330c07480eb07f6)) (q (w 0x17f62fe8e6b1987 0x161c45e8b051165 0x104c22f8e1f1bb2 0x19cc2fe82c3085e) (w 0x526735823b0292 0xf022fec2650c8d 0x366c71943c18b8e 0x17e41444b0587f6))) (q (q (w 0x1a1c3688e071b37 0x26340a6836500d6 0x1cf439987390d2a 0x3a40758e870832) (w 0x482733c33f160a 0x3a407f410b8216 0x1acc6e583251cd7 0xc7c20c873d124e)) (q (w 0xfec74e81431152 0x139c00381490476 0x139c2728e6709ca 0xc9600381c907f6) (w 0x3a740a181b31151 0xc941e081490476 0x138466141b387f6 0x330e1618624864b)))) (q (q (q (w 0x1dec55c85df1221 0x14d46b88bff0e36 0x50c45e4d71863e 0x35c474e88b29b97) (w 0x6cc1fd8dcb067e 0x14220d9c23b0292 0x25a26b8c5e7155a 0x226a6e5c181063e)) (q (w 0x3ca2733c89d1ab2 0x2634482843901ce 0xc7c4b64f6391d6 0x2b941248b1c92db) (w 0x1e4c5bf4f698bba 0x71c06082b89ed7 0x3e162fc896e9f07 0x2a9446e4dcb9b96))) (q (q (w 0xce40d48b1c9f0f 0x60418f8dca9f1f 0x2a965528e329b97 0xa32565cacb0201) (w 0x27044554f918d2a 0x3e4e56181009383 0x155a7cac21f0341 0x141279dc5531e76)) (q (w 0x24144564f978eba 0x90c2c448ad931a 0x3e6e04b80ac9f33 0xa327cecf910f55) (w 0x31d41054ac39586 0x3e7e49e8a5e98eb 0x3e8670182190aa9 0x19b433482fb1679)))))))) (q (q (q (q (q (q (q (w 0x3e8e0b08530967b 0x9aa5a5cb4b1af9 0x90605a80ad0482 0x82c2ee80831f35) (w 0x1e527cdc15f1a02 0x1bc6424fa59eca 0x60c4da84189f4f 0x18dc4944183864e)) (q (w 0x16e47b28c749253 0x134c32c49b58cbe 0x171c7a44c758b6e 0x3ea61c887849e93) (w 0xf9c7d5c0731945 0x3ebe19f81a29f5b 0x252a7d8cef90eb9 0xe7c4144fb384e6))) (q (q (w 0x5e454889989f6b 0x9840828c850d56 0x22cc2c0853900e6 0x3652548c3fb1b96) (w 0x5d40078d830666 0x24a43304d958b02 0x178a494c2e50cba 0x3ac0d686ab12c6)) (q (w 0x1cc55289bb020a 0x22f446383fb04c2 0xb441774a919522 0x2a46548884c9f6f) (w 0x3eb27dacfb50cb1 0x16c47e4fb989c2 0x3eee2ec8b1d1ed2 0x16227dec1c31a65)))) (q (q (q (w 0xb947b281c31f76 0x31d432e8d951c96 0x3da26cac5810996 0x162415e85d901ea) (w 0x3da62c081c30606 0x2c1a7ddc3331e75 0x1b7c58e8fbf8352 0x10645a1873d0672)) (q (w 0x7145724fc180e6 0x17747e1c5790aee 0x10440068fba9f8b 0xbbc4fe8fc50706) (w 0x19742dc85b71cfa 0x27c27e3c5390cb2 0x26ea34cc5b90d32 0x251445a4fc98352))) (q (q (w 0x25162ca859717e6 0x1cc5828f6d1685 0x139419f8f6d87f6 0x21027e5c3c109ce) (w 0xf9c6d985091f62 0x104c41f845f09c2 0x180c6ca4fb1885e 0x174c42089291ed2)) (q (w 0x211421784130996 0x2a4474d8fb1100a 0x1b046b381549f9b 0x240c4a9873d012e) (w 0x121c25b84c70a1a 0x3da4105450d82c6 0x3f1c34c86030c6e 0x143234cc5390b02))))) (q (q (q (q (w 0x36cc34c848715ba 0x303c3e785d31082 0x104c7d88fcd0fd2 0x201442283fb085e) (w 0x2c12286ca911d36 0xf0427384e51396 0xfec2868843067e 0x14365488e9b108a)) (q (w 0xcfc0d48b1d1179 0x9840d189bb0672 0xfec6e588b30ba7 0x32124e5c673114e) (w 0xc642ab8a9182f2 0x160413080731f82 0x372c339889b0a72 0x2b761fd89cb1f72))) (q (q (w 0x227c56e8fcb1139 0x272c33983fb1f72 0xefc2e68b489397 0x272c2864add87ba) (w 0x213442283249397 0x272c2868673107e 0x143629e8b56864b 0xee24e5c32510c5)) (q (w 0x10d478083e30ff6 0x299c7788ef50d0e 0x1cc0c1873f1842 0xc7c79c826107f6) (w 0x1acc36f8905029a 0x143439e87330e72 0x132c494418390b6 0x32145498bdc8773)))) (q (q (q (w 0x20242098699090e 0x14e42c0883704c2 0xee43018f688a1b 0x215c039850d1b2a) (w 0x202421784130306 0x20dc7dc88550ce6 0x216c7b64183864a 0x3772286c86910b2)) (q (w 0x139428646999d9e 0x2b740c188590782 0xc9441b82611396 0x172476d418387f6) (w 0x1436497830e864b 0x104239fcf9f1441 0xc1a066c0cd0902 0x33416f44818e7e))) (q (q (w 0x2662497c27d13fa 0x3a6c42449cb8632 0x77611e81dc9527 0x3ad2582c2771d11) (w 0xafc7894b4988ae 0x359e0b08eea96af 0x9e26cac4591bc1 0x3d1c4fd427999ba)) (q (w 0x367e2528d9e93f7 0x1efa597c593165d 0x165419247bf8b26 0x32363018c8c864b) (w 0x2c4a66ac29319a9 0x15444194b1397e6 0x20ce0af88f48aa3 0x150247ac2e51369)))))) (q (q (q (q (q (w 0x7146bc454182ee 0x2fce0398c84936b 0x29e4642c17904c2 0x33dc4e84d798582) (w 0x35e413b88351b97 0x35e60c1884d0582 0x3847b280c1056d 0x29e4539829b0336)) (q (w 0x35426f0c2770582 0x35945a18733039a 0xfec459886f1d1a 0xee46f041cd867e) (w 0x19cc0738b9b13a2 0x174c03988a7154a 0x21340e682c1106a 0x60c1fd8413117a))) (q (q (w 0xfec67541cd9af2 0xfec4fc8e8c8ba7 0x2a961608d1293f3 0x2f925a1c19b1ec9) (w 0x3e0a5f2c2eb0996 0x331c07081f90026 0x9dc1608a730536 0x29e42a68660998f)) (q (w 0x2742689c2eb0996 0xf0c2bb4d5182e6 0x1e4c5f185789acb 0x5e435781a90aaa) (w 0x14e45f981051376 0x2f8e13080730b02 0xad407381a91769 0xba44e88f651736)))) (q (q (q (w 0x35e67d485ec97e7 0x14244208f070eb9 0x10bc209845f16ce 0x13841f3883f07f6) (w 0xbe47bd4e89907e 0x5e46aa85f10a92 0x1cd438489050ee6 0x1ce453c8a7312da)) (q (w 0x3a344e8873d0e66 0x16044208cf7063e 0xfec74486730c46 0x3a6c13b82c1100a) (w 0x1cd61fd8b308a93 0x6a41748f650569 0x21045f289f9198e 0x9dc16088050826))) (q (q (w 0x37824b6c6731086 0x188c4b68d1317e6 0x210c39a883f0ce6 0x104c16082770a92) (w 0x73474d880507f6 0x7e447a41838306 0x18dc0fb820a839b 0x27020fbc8f50bfe)) (q (w 0x15260d985930b2e 0x387a39ac0710209 0x10bc209881b0426 0xfec2c385488427) (w 0x36320c1c1830426 0x180c15e4213837a 0x207e279881e8a93 0x21224b6c3cd19c9))))) (q (q (q (q (w 0x1fec18649c194c2 0x3d945c88a6493f3 0x25760d4895c94cb 0x9843588707061d) (w 0x2a4a5f9c9c11723 0x60e0c188bf0476 0xc2211dc17f0515 0x18c44a5473f8e7e)) (q (w 0x344e3b38a22998f 0x24b61f6892d1eb5 0x14b26c6c3ef0a59 0x23da6f0c161103e) (w 0xc7c5414e899142 0x3b6e12b86ea9d6b 0x274413c4eeb84ba 0x3bd62ec8ae484f3))) (q (q (w 0xcca783c0e716ad 0x2740c14f138736 0x3ce630382b68307 0x197208bc1170909) (w 0x39c7de4f478bfe 0x6044b1828c9eb7 0x23ee47d80fe9ed3 0x32041454f6d81ce)) (q (w 0x100c07488fa9903 0xa340c3800491f7 0x1fec1844f7b9e46 0x3e7e03586871f07) (w 0x20fa7d4c5f51edd 0x3ec6424883b1c4a 0x3ea27e0c6d71da5 0x3c8c7bd82890ff6)))) (q (q (q (w 0x3a448289630d0e 0xc3c57686ff0e02 0x2104422806b00ca 0x3a47a74fa99d26) (w 0x1ac438080ff0612 0x1947bd86f712c6 0x3ac2244fc780d6 0x23ac7bd82890682)) (q (w 0x41435586a912c6 0x3ea412e82571f8e 0x3a6c4268841108a 0x3ea674d88368893) (w 0x3e3c4dd44498892 0x332a7e3c2610346 0x2f8c2244fcb8672 0x3396672857a9f9b))) (q (q (w 0x2fca7e7c3ef0a51 0x17d41444bf39f9a 0x1d6c34a89050cd2 0x21344e985090ece) (w 0x13344a94fcd885e 0xf9c7e64fd18976 0x16047d88d430b8a 0x14e40c18bf31092)) (q (w 0x3f1c42a4bf38892 0x214441b85811c4a 0x11240c18bf310be 0x2ce659c85088893) (w 0x2fce069840912bd 0x142446ac8d501fd 0x3f4e01c842c9f9b 0x32327eac3310372))))))) (q (q (q (q (q (q (w 0xbe43b14c8d89c2 0x3f6613882bc9faf 0x21327edc1c30415 0x21147d2820d1f3e) (w 0x1c2435981051882 0x3ac07486130f56 0x183416380e71342 0x310441b4f9f8892)) (q (w 0x1acc7cf80fe9fbb 0x112622486130f56 0x3c327cfc2fd1edd 0x26847d24f0d82fe) (w 0x1fc06c813e9f4b 0x13e404b815a9fbf 0x56c1e280b29fc3 0xcac2ac4fe3812e))) (q (q (w 0xbe47ec4fe58b6e 0x6f438482890612 0x138461d88cc9fb3 0x39c7ec87670a0e) (w 0x50c74c4fe7890e 0x3fc3598d129fd3 0x1f22689c4871fce 0xb0c466866d15be)) (q (w 0x39c2a48def05f2 0x2b7e3148603037a 0x1aa447589051c59 0x2b7c0a188cd01fe) (w 0x6f47a3865d1fd2 0x39c411181a695bf 0x8747b241a783d2 0x14e432f82b5034e)))) (q (q (q (w 0x35cc2ff860702ee 0x10bc2c282c31876 0x19e456f41a7837a 0x38b612b82fe95bf) (w 0x112468981a715bd 0x12ec26687c0834f 0xbe439f88cc95bf 0x9c42fd8f6d057a)) (q (w 0x8fc1054d138512 0x5dc15a82d11e8f 0x7a46b9821b0c0e 0x6f42c282c31876) (w 0x6f474c8d129edb 0x69c14681791eda 0x30ea0d3c449085e 0x3a6450b4f6d94d6))) (q (q (w 0x1bdc358892b1eda 0x3d920d3c449034e 0x1f6440c876b1c26 0x181c15a82f913de) (w 0xb0c1198d7301ce 0x10bc0d388a30b0a 0x3f320d3c449037a 0x218c07383e709c2)) (q (w 0x217c42a82c30466 0x69e22481bd034e 0x3dea119c7671c4d 0x1acc1194e2784ae) (w 0x3a6633981428467 0x3db674c81bd1a25 0xc24035825d1e9d 0x1c040828fcd861e))))) (q (q (q (q (w 0x3f9e37b89630d62 0x17fc29c83f11051 0x3fa60b182130a5a 0x3a445f8fe71ed9) (w 0x3db674c88cd01d6 0x303c3f08fe909b2 0x39c42f88850986 0x3dba7f5c1831d32)) (q (w 0x17d47f6c30f127a 0x3dec144825705fa 0x233445f8fef9fce 0x3ac7f58583115e) (w 0x3fae74c885f01d2 0x3fc35589631a25 0x1f847f484d91a27 0x221426181bd181e))) (q (q (w 0x388a7f4c1831d32 0x1be42cf4e23837a 0x1e4c7918ca91a26 0x3fc35586af12c6) (w 0x22bc2d1838b117e 0x17fc29c86591052 0x23347f480f51c46 0x130c42f81bd085e)) (q (w 0x3fac0c18e99110a 0x20a61f185e68b3f 0x199c72187930f7e 0xbec12e84e509ce) (w 0x2bb468986af05fa 0x3fa645f80ff1952 0x23342c18ff1915e 0x217c0de8feb0b3e)))) (q (q (q (w 0x1504711459f9d32 0x15060de800b01b2 0x145430381cf1f89 0x3d9453282bd1fc2) (w 0x1504439883300ea 0x130c41681bd1476 0x29c437c451582c6 0x168c17c8f7b0612)) (q (w 0x14e432f82bd115e 0x136410985ff0c0e 0x1f840b18fe71eda 0x39c07480eb181e) (w 0x221426188bf037a 0x60c74c885f119a 0xaf430382128a83 0x32a468982f909b2))) (q (q (w 0x303c3f08163037a 0x2b942be42139d32 0x14841bc81cf0bba 0x14e432f8d850b82) (w 0x384c03b85ff0c0a 0x84c07a8f211c46 0x150460787e102c6 0x221426181bd085e)) (q (w 0x73e0c18e9910be 0xbf42fa87cb1edd 0x22bc7bd82891fb2 0x3ac73e8f751fce) (w 0x10bc109851501d2 0x303c3f088cd117e 0x3a640e7885f110a 0x14e47f841cf8306)))))) (q (q (q (q (q (w 0x73c07380f51c46 0x233442f81bd085e 0x2ef435741cf9d32 0x1cd403883eb0427) (w 0x3a40758fee8a2b 0x233445f81bd1fd2 0x73c74c8583115e 0x69c2cf8e9910be)) (q (w 0x3b2c18441a78892 0x73e144827101fe 0x349a2a0c25d0ff5 0x389c183459f89c2) (w 0xc4c40545c181d6 0x63c6f24833862e 0x3bc41982a91eca 0x1c240e74a3b81ea))) (q (q (w 0x1eac35981bd0d2a 0x11260d384490c1e 0xc3a5dec2750511 0x3f322a0c3090a82) (w 0x3fc08280e901d6 0x112442d88631a27 0x183c3d586b30e12 0x169c41441a7834e)) (q (w 0x255a224ce3f06ee 0x20a60c389550646 0x1a2400285cf0891 0xa241468275030a) (w 0x384e1cd833492af 0x15fa711c0250a8d 0xce42e282f91e96 0x10e421e869111c6)))) (q (q (q (w 0x1e22348c8eb120a 0x34c3474e2781a6 0xa34107830e8d1f 0x5c00d83109d33) (w 0x3b2e198832b0712 0x333c00d83150855 0x3d2e1c480170022 0x20e277acef50af5)) (q (w 0x3db6339845d1b66 0x14227e2c0731595 0x45400d4fd98ece 0x3fa62de820a9fcf) (w 0x2b27f5c4871e89 0x10e27f7c0370062 0x3c2221cc4e50802 0xf8c2f785ed0b5e))) (q (q (w 0x3c72784c72904aa 0x300c6314f1d82be 0x10da631ce4f0a12 0x9943e74b5f96be) (w 0x9f45784ff184c2 0x152415e865d0cb2 0x238c5af866e8cb3 0x2d7e04880ac95e3)) (q (w 0xa327f9c3351bd9 0xaf24dbc1d5136e 0x24cc7374ff584fe 0x3fde20384249267) (w 0x9c0c54ff98976 0x258c47588fe804f 0x62e07f86ab0d52 0x3f8c0a9847f02b5))))) (q (q (q (q (w 0x37c215447f812a 0x6c0088017062a 0x23fe2db8ecb0712 0x4124f3c5fb13cd) (w 0x2b0c08242138426 0x1086210855a9587 0x3fca7f1c6010849 0x37a7f9c4c31b0a)) (q (w 0x6045614ffb8182 0x3fce3008ff29ffb 0x342c7ffc6011bd9 0x374685cd6f0cba) (w 0x3fca800c4c30526 0x3ed62618fb5100e 0x34b622e84c31a59 0x2f2631a8bc91ff1))) (q (q (w 0x35bc32e854b1ffd 0x37346f6454b8986 0x23fe2618ecb11fe 0x5c6b7c3890629) (w 0x2fcc42e860118ea 0x130c76588ff1bda 0x11742a58e2491ff 0xf8424e850a98eb)) (q (w 0x94e129830c9b9b 0x94a0e5c1cb1af9 0xcfc533425385fa 0x2e942e381ca9ff3) (w 0x1e7c4c687a111ca 0x21320e5c7a70f26 0x1eac384830f04c2 0x400e2cf8fff8c2e)))) (q (q (q (w 0x3d8a802c21b04d5 0xf027b1cb150be6 0xad21e0cee30be6 0x3f8c32e4ee3838a) (w 0x337666e88089fc7 0x12c2803c4d90781 0xc8c5eb50099ca6 0x1a4780406d80da)) (q (w 0x17241a28910a017 0x23ac4158508a01b 0x319c463482b920a 0x403e1ed850898cf) (w 0xaf2808c259061d 0x5c18a41dd83ba 0x141c2468beaa027 0x171c71f50158a12))) (q (q (w 0x40666388f7aa02f 0xd9c1b080250651 0x31ac2388df8a037 0x2eb429a85cb06ce) (w 0x11c61f3833f1b8e 0xe4c80d870f1d09 0x1ea451f894906c2 0xf9c615501d8c1e)) (q (w 0xcfc238901c9857 0x10c42b1447187ce 0x30942a944318bee 0x28fc4958470a03b) (w 0x1e7c3d488e5131a 0x3d8a238c6170f42 0x61c7114f63920a 0x11c46934e23820a))))))))) (q (q (q (q (q (q (q (q (w 0x11c60c190030392 0x11c42ca85971b61 0x11c630b879f131a 0x69c69384e1117a) (w 0x25dc6a882baa03f 0x354615f886505f2 0x3d0214bc0ef052d 0x323432e50219eca)) (q (w 0x39c5ab8d51117a 0x141c243867918da 0x1e7c3d489051256 0x11c4280860d0c2e) (w 0x3236801901f057e 0x138445e829716ad 0x407c8018b05191a 0x3d8c3cf447188e2))) (q (q (w 0xe7c1cd8552991b 0x1b1a7b1c3f31aa3 0x3a64146827501d6 0x1acc384828901fe) (w 0x1b1e30987ab0d2a 0x1acc3638d8b0209 0x1b1e30987ab0d2a 0x1a1a6c5c0f50629)) (q (w 0xc3c17d8c9b1cd6 0x1eac359870910ca 0x30544264c9b8c2e 0x1e7c4c68c411082) (w 0x1b8a735c33f0c2e 0x1b2c5d285ed0722 0xbf473081b104ba 0x17c402488f705f6)))) (q (q (q (w 0x36c458585691c7e 0x211442683bf0b8e 0x400e482898d067e 0xf8c0d780291d59) (w 0x3ab65278b0703aa 0xcfc62680731ff2 0x28fc3c9900304c2 0x1ea43d386df11d6)) (q (w 0x60c30b87ab0f3e 0x210a735ce6b0a7a 0xaf2735ce6b1882 0x35413c500381ea) (w 0x199c6e3497792ee 0x32ce0358cb2a03f 0x408e07583490879 0x3b826fec4031bf9))) (q (q (w 0x14d4770c33f189a 0x100471a8e30a04b 0x3ac1a490230876 0x388c812502388e2) (w 0x1acc0e4900d2046 0x23ac3d088e50f56 0x185c3cf898d0a6a 0x25dc3ac4e239cd6)) (q (w 0xafc5828f41052e 0xbe441a8e2310c6 0x25de45988651cd6 0x185c3cf898d1b11) (w 0x9747308b8e9c47 0x22ac3cf898d0f3a 0xbf417d85c70c2e 0x39ac4bb8e230392))))) (q (q (q (q (w 0x3ac1a48b0a9c47 0x26347118eb8a047 0x25dc2e39023120a 0x183a4bbc6170f3e) (w 0x16bc5d24c8d991a 0x3984365825d0dc6 0x2c2c2b480490362 0x38fc4c6833f077e)) (q (w 0xbf417d89050b8e 0x36c42cb860f0f46 0x3ae2024c5c7131a 0x16be2e3898d120a) (w 0x1b3c6fc40498092 0x13b41f1875706ce 0x17dc20085671c42 0x1b3e19f8b731c66))) (q (q (w 0x39ac0e4853d0d8d 0x2e923d1c9770eaf 0x1be25b9c25d1ef2 0x7ce0f982571af2) (w 0x16542e585c90d9d 0xcfc4c688eb1616 0x1b2c57a867e8d9f 0xbe441a8f729c47)) (q (w 0x39c43a82bf0612 0x72423888630d9e 0x28fc3cf87ab0e12 0x1e8c02486170f52) (w 0x25dc0e486170f3e 0x11c645e80499cd6 0x255a367c0eb1ef5 0x1a54414810100ca)))) (q (q (q (w 0x1e9c3c987a111ca 0x1acc48288b5077e 0x183c3cf84710f56 0x3d3a3d1c0491152) (w 0x3a42e08f231052 0x1a5438487a301d6 0x11c445a87a111ca 0x124454860f0f56)) (q (w 0x634810876888e3 0x274413c8e8101aa 0x39c58282bf1752 0x9e642c80ff1042) (w 0x183c3d586b308e2 0x9e43ab80491cd6 0x39ac30b87ab0d66 0x13cc7a140498092))) (q (q (w 0x11c60d3804884f3 0x344a2e0caf50d0d 0x1c247ff8c41108a 0x1d5e30b87ab0d66) (w 0x3afa3d1c1c52005 0x3a42e04829857e 0x3c1c07f495781d6 0x25de30b87ab0d66)) (q (w 0x1ba2414c1bd1051 0x25dc0244af58b82 0x3812024c75708e2 0xcc42ac44718caa) (w 0xf044264655833e 0x20fc42189d30eaf 0x26347704977885e 0x1ac3ad8d1391d6)))))) (q (q (q (q (q (w 0xcfc4e4850900ca 0x3ebc4d488a89c0b 0x1de40ea4e6b92ee 0x60403982611b12) (w 0x226c41f88a70ef3 0x218a735ce6b113a 0x39ac42c88551d5e 0x3a062808fb09cd7)) (q (w 0x1b544c68c151199 0x22bc0c0826103aa 0x37fc039833f0092 0x3a0602481831d02) (w 0x22bc42487791199 0x1242c58e810ce6 0x162c71247799cd6 0x1243bc88b91d03))) (q (q (w 0x3a0442f47799cd6 0x1de60248e6b0ef2 0x9846c48c1d0f05 0x25dc7d7889b114e) (w 0x210c7dc88bc92ef 0x252a4bbc977113a 0x407c1864e6b85f6 0x1c8c38c8709131a)) (q (w 0x293c0b18de69d03 0x35a426c8e810fc2 0xcfc13088cd0782 0x12445788491172) (w 0x20e2740c9770986 0x11745e98eb9a002 0x1de64bb87791d02 0xf742d486ed13f1)))) (q (q (q (w 0x37742f48e3f07c6 0x1dfc384878d0f8e 0x171c6c48783131a 0x212445c88cd04c2) (w 0x1de433988bf115e 0x40a3bcc04912ee 0x3ee446642338466 0x12442488a30092)) (q (w 0x3a0614181a692ef 0x2f5a119c0730465 0x2adc1f382611832 0x3f3260cc793029a) (w 0x23ac6fe8ca300ca 0x14243b3875b0e12 0x70c4e88a729d7f 0xbe415b82b50ed6))) (q (q (w 0x1cc16082770df6 0x206441f8261034e 0x1d62770c9770ef2 0x29cc06a8d4d0466) (w 0x39c0e189d10c9a 0xadc0b68f35056a 0xbe40d382c104ee 0x98437d42338ef2)) (q (w 0x2874284464d80e6 0x10bc32689d307ce 0x69c11982770582 0x8ce4bb8ee10ef2) (w 0x2f4c7b69001034d 0x8cc3bc867308ba 0x70c4e88b348467 0xbe446c82b51dc6))))) (q (q (q (q (w 0x193613b882d0df6 0x1c0c5748f5b0205 0x20b44e8830f0df7 0x311a4bbc27700e6) (w 0x7540bc8f2101ba 0x39c08186af156e 0x25745834a1d9092 0x1ac455b870712bb)) (q (w 0x270459ac2610d5e 0x1cc13b8977143a 0x69c024884904c2 0x3c9a3bcc7790466) (w 0x211430b87a70f26 0x31942fd896e92ef 0xaea4b7c181063e 0x269430849c19bd2))) (q (q (w 0x287606e8b96934b 0x1ee4770c7931855 0x4400d872c9dc7 0x3b843d34f07802e) (w 0x3d3e45f8ee18c26 0x3d6e20284570899 0x3adc17c84d90cdd 0x294422a4f6d8576)) (q (w 0xd7c2b188b5069a 0x105c2f383f906b6 0x249c4c68793083a 0x1e843cf87a70d66) (w 0x16542c986150f56 0x3a6c4224a518b2e 0x294445f845b1986 0x294624384c31102)))) (q (q (q (w 0x116c1ec8d31117d 0x164c528852b0a5a 0x3e47f04d318b2a 0x19ac6ea82f90fbe) (w 0x1e7c3d389050f26 0x34c433988bf0c1e 0x1e5a698c5950b32 0xf0c2f4845319f6)) (q (w 0x2114293807304c2 0x116c3398cc314a2 0x1f7a528c5950b26 0x1e9c3c98dd502c6) (w 0x294445f85950c1e 0x1f7e44888c71a62 0x183c3d088ed1e3d 0x190a67dc8c314a3))) (q (q (w 0x34c62f4878f11da 0x16642c9884504c2 0x2c7c61b4f738b2a 0xce47684c939926) (w 0x1ec44c685631e2a 0x164c7b982c30c86 0x230c2cb85950b32 0x22d41a68ec69da3)) (q (w 0x33ec45f845b1da2 0x333a3efc8910fbe 0x36141968331096a 0x3d6c6dd8d230e5a) (w 0x116c413840516fa 0xbe44d7866a999f 0x1646db8609057a 0x16642c9872d01f6))))))) (q (q (q (q (q (q (w 0x149a02cce6d0b2a 0x155c1d4839f0c36 0x216c14681790ab2 0x2d9c6f449af8582) (w 0x3b4622d84531d6e 0x190c3de8695135d 0x1814783832f1da2 0x16407c8da51bc6)) (q (w 0x333c4408c931156 0x16642c9845b1cda 0x1cc62540599186 0x6f42b888450aae) (w 0xaf40d4856b116a 0x114c22783390c12 0x22fa4d7c5970b2a 0x231c02c8c4b99f6))) (q (q (w 0x115202cc7df1122 0x10345ab8c9386b2 0xafc13b894d01e6 0x6dc66a82b4999f) (w 0x293440189d1005a 0xafc4a68ccf0e5a 0x3c1a401c277104e 0x25da4a6c4b7098e)) (q (w 0x1a546f848039006 0x200c42d86130f56 0x200e44887df00b2 0x21144018f150579) (w 0x1e4c33582f91e4e 0x1e7c3d3898d120a 0x16542cc80f90c26 0x3c1a401c891118e)))) (q (q (q (w 0x378c30089779e9a 0x102c4bb4ccf889e 0x1cc0cc49778c02 0x39c4bb844d0672) (w 0x149c42283d9199e 0x399422d86730586 0x1644a68803117e 0x224427b88910fbe)) (q (w 0x3cc07d872c80b3 0xbe407c82b68fbf 0x16542cc866b1007 0x2d9c2c38ed8929b) (w 0x11645818b9b0572 0x3d3c4bbc2770582 0x1cc66589ae999f 0x114c42286050672))) (q (q (w 0x136417c82bf089e 0x28fc633866b129a 0x1ea436f898d120a 0x119430987ab0f3e) (w 0x9dc2ca8599117e 0x23a24d7c89f199e 0x265c5cd89d11686 0x3e441389af0582)) (q (w 0x1fe418f8bda935f 0x1f7c4388a0b1102 0x1f7e15f827701ce 0x6a45d08b191299) (w 0x21c66f782b9116a 0x306c42282bf0fbe 0x9dc2ca89af1156 0x21c23efc891113e))))) (q (q (q (q (w 0x211415f80f90b2a 0x9dc44888ab1836 0x241424b8aa290e3 0xb044bb894d1102) (w 0x3e462582770b26 0x227c3ef88c310e2 0xfe422a47df9122 0x164770889e90e3)) (q (w 0x25de7d68844929b 0x18244d7cb350209 0x25dc26c80f908aa 0x3c524bbc84500e6) (w 0xbe433587c50efa 0x16542cc82b70572 0x16144054aa38586 0x13641f3891f116a))) (q (q (w 0x2a8c303860908aa 0x247a551c0f90b32 0x2a8c4bb4b1987ce 0x243c20b4977917e) (w 0x1d843c98e3a9547 0xdbc1b98a23156a 0xdbe1f3859506ea 0x3ad20fbc58703ed)) (q (w 0x7da1b9c5970b26 0x21120fbc2c31752 0xdcc45581f70346 0xdbc24384990ff2) (w 0x220454d88c307ce 0x209c26c80f902de 0x30aa1b7c33910b6 0xdbc1f38509155a)))) (q (q (q (w 0x2cfa1b7c8bf12ee 0x1364763437384c2 0x1f7c4a6836e86eb 0x22444638059113e) (w 0xdbe2d28e0080b3 0x14a23efc5a30c85 0x3f3a4a6c4f3096a 0x364c294497789f2)) (q (w 0xe6403e4aad89f2 0xe6624f8daa80fb 0x237e358897d11bd 0x149c1be838307e9) (w 0x2ad625b852b02c6 0x3bba2f5ca710bd5 0x2dd4427804300d6 0x9941874b3598da))) (q (q (w 0x2f6e0218104967f 0x215a625c9671d19 0x3242633ca691af6 0x5dc3054c9182c6) (w 0x17415e4ccb82ea 0x21440c18852999f 0x1240c1874a99ab 0x364e4728c6099f7)) (q (w 0x27da75ac31f18c1 0x239433084190b46 0x5cc7ed49f7924e 0x2042763c5390afe) (w 0x3b6640a8ed18306 0x3b8664e81831bed 0x3bbe1e1801706b1 0x6c1c483111c71)))))) (q (q (q (q (q (w 0xfc47248df7002e 0x366627a8d989bef 0x3262783c4f11569 0x3c8415e4c9980e6) (w 0x10c62c4f1584ee 0x316668e80ff020a 0x65c2ab803103d5 0x3b2c26084249a3b)) (q (w 0x3d363048da89e4f 0x2e260cf8b890371 0x105c021802517a9 0x3d3e07f8105083a) (w 0x40c02280470acd 0x9fc5fb404598e2 0x18242264047881a 0xc4c18a844c97ef))) (q (q (w 0x151c1af8b7498e3 0x1e1c2da4f738a6a 0xf945f745b58dd6 0x1e1e2c0855687cb) (w 0x2b825f7c7d3110d 0x92c72c4f798072 0x1e560fc81c30f2a 0x267a4b2c33f12c9)) (q (w 0x306456b4fb184c2 0x1b6c4284ad780e6 0x1b6e43e80731ffa 0x379616185851bc9) (w 0x38d41bb8d070d11 0x1db43a38c4d1c66 0x2c2c3c084e50d52 0x2e046c48d5d1bea)))) (q (q (q (w 0x14d40738881003e 0x1d2a683c87f067e 0x222443e8d0701ea 0x28ec03b874a9a0f) (w 0xbe44f787d501ea 0x6f46b98607056a 0x20440738d070b0a 0x1b6c41d82c3085e)) (q (w 0x1ac032868893df 0x38cc71a83770206 0x1aa43b68747189a 0x37d4585878109ca) (w 0x22045c08d891aba 0x28ee43f833f0a6a 0x1a24683c4e70891 0x1e343e38cb30782))) (q (q (w 0x1e044c6877f147e 0x3a40758b811b12 0x30ec43f833f1476 0x222443e888113de) (w 0x11224f7c6db1076 0x1f1c4408b811cc6 0x2eb44c6877f0f1a 0xadc15c82f90352)) (q (w 0x157413f82c301de 0x1b6c41d888910fa 0x3bc61d4bad93de 0x1e0451f8cb29abb) (w 0x28ec6c48f011beb 0x12a51dc87f067e 0x14d47808e359bea 0x2eb2731c6d3067e))))) (q (q (q (q (w 0x27bc6ae887f1476 0x21f444486db1076 0x17d43ef855a8db7 0x1f7e146828902f2) (w 0x258c475890f1c65 0x27be07f86ab0d52 0x28ee0c1804910f5 0x21445348efb106d)) (q (w 0x25bc2fb8e8c975b 0x5cc0bb857a9abb 0x214c0248cd49f9b 0x2f4c7328ed89f9f) (w 0x3f6e130872e9db3 0x38727fec3f11ba5 0x38760bb8173002a 0x40062008469086d))) (q (q (w 0x12aa801c3931e31 0x2464275501f872e 0x40860338bd49233 0xd82812c3f10a51) (w 0x178a1dac3b5067a 0x16dc2ac45e3904e 0xe262058388a04f 0x3422814c3ff082d)) (q (w 0xf0c1ac4d0989b2 0x3a5c6948b0aa057 0x105a816c9050b8e 0x5c45794d1f9a3e) (w 0x15542e18af382ee 0x40c66ed830ca05f 0x20d2543c261150e 0x209c42350338cce)))) (q (q (q (w 0x179c12e8397106a 0x349c1f3903316fe 0x185c3d387931e8a 0x5400c800f10e6) (w 0xd341c48ce8a067 0x5400780190afe 0x251a1c4c17702e6 0x26841618ce99fb6)) (q (w 0x54007801901f2 0x40d627088349fb7 0x1da441a85c71fb5 0x219441690350eca) (w 0x3f6e00a8019001e 0x161419c8a870e5d 0x3c00c85790afe 0x2a1e0bb8173002a))) (q (q (w 0x3c00c858519d1 0x2cdc7e64ce9802a 0x3f6c54385c519d2 0x33a6432882d0402) (w 0x2a1c2e2866f1069 0x1da469d8834950f 0x14243ad8905150e 0x54007801919d2)) (q (w 0x2a1e432882d07ce 0xbe40b98175191d 0x1cc27edca8719d3 0x3e242c0872f15ae) (w 0x644108fdb1c3a 0x5dc0b98015001e 0x3cd27edca872066 0xcfc0d188050586)))))))) (q (q (q (q (q (q (w 0x3f6c543903305f2 0x3f6c67487649fb7 0x2a1c00a8019001e 0x8ce1198ed0950f) (w 0x5dc0b881fb205d 0x3f6e06f84289da3 0x2382817c3830c75 0x2682470c31b0b56)) (q (w 0x2bfc4aa49a1857e 0x25560c3896311ca 0x2bfe2c08f8b1639 0x3e327c5cb370af5) (w 0x40ce100817702e6 0x14aa81ac7d30f11 0x18ac1045037873a 0x826130883519d2))) (q (q (w 0xc7c818d03114cd 0x4bc298503984c2 0x3ae47da80df1782 0x40e43a58da71c72) (w 0x19cc1c484c719d2 0x348410488311db2 0x40cc2c2872f0672 0x206422d8aff0e62)) (q (w 0x5cc0bb8201150e 0x82600a800f0032 0x39c1fc848715b5 0x114c22685271022) (w 0x177468084f51eb6 0x15fc22d86730402 0xc1a1c4c17302ee 0x1e5c3848adb99d2)))) (q (q (q (w 0x17141c488311d56 0x1cbc13082090afe 0x2bfc39890330b0a 0x2064100817702e6) (w 0x540078019150e 0x28cc4858eaa8413 0x3f342c2872f04c2 0x20d459b88310c56)) (q (w 0x2a1c40c82010ce6 0x171400a800f0032 0x189416088088713 0x1cc41c4872f0fa6) (w 0x5cc0bb820115fe 0x3e2400a800f0032 0x540b981770412 0x20c47c482328713))) (q (q (w 0x5cc00a8aff0712 0x82440a820102ee 0x17a45ff878e8713 0x1cc4418831f0b4a) (w 0x16040c183fb04c2 0x3e2470e88110e5e 0x5cc2e2838908ba 0x64543881902ee)) (q (w 0x82440a8015001e 0xbd4096878a8713 0x204466e829d10ce 0x5c40ba845d0c3e) (w 0xf3c5438819040e 0x1e42bf8ae50786 0x20240fd820104d6 0x205411988310fa6))))) (q (q (q (q (w 0x1cbc2c087310412 0x5dc1c485790b0a 0x6400a800f02e6 0x104431d8cca825b) (w 0x80610380190826 0x337414e80db05e9 0x81c0b8817503f6 0x121c55441759012)) (q (w 0x1d2c0ba861b0a4e 0x16943e9812d0402 0xe0c1e5883104c2 0xf0c39882330e5e) (w 0x15fc2c0858515ca 0x82440a83890af2 0x2a1c40c817702e6 0x4b600a800f0032))) (q (q (w 0x5d614182c102e9 0x171c315855f0bd1 0x1dc475a41778b4a 0x18ac51982018f6e) (w 0x1da40ba8811106a 0x540078019025a 0x32520bac8310b4a 0x3cd4730890505f2)) (q (w 0x97402687b10586 0x5dc4888a33045e 0x2c3c2e3862b127e 0x20140968769104e) (w 0x5400780190fa6 0x20c40ba8789106a 0x5d600a800f0032 0xccc1d3839b0169)))) (q (q (q (w 0x161c74d872e8413 0x640ba881d1da2 0x20920bac015001e 0x34b447f82ef025e) (w 0x38942c5854b1792 0x130c22e86730582 0x34b41498c748467 0xe2622e86731d72)) (q (w 0x20d440a90070a55 0x161c06f8a29025e 0x4b43b48d2d18ea 0x19cc00a800f0032) (w 0x3b641c484c308ba 0x152e543881902ea 0x37c298812f1a15 0x157e26188391f6a))) (q (q (w 0xe242af854b0465 0x81c007801903f6 0x5d43398ed9025a 0x7ee543881908ba) (w 0xa344b1870115b5 0x20440ba81830eca 0x1e240c0826103f6 0x5400780190e62)) (q (w 0x81c1618804840f 0x5d454388191db2 0x1aac4b185e2840f 0x26ec08281ad035e) (w 0x9843c4812d0ed2 0x18842c3872f00e6 0x20440c1876508b6 0x2064339820703f6)))))) (q (q (q (q (q (w 0x540078175150e 0x1d9422d8c090032 0x19cc0fd88110306 0x54007801902ea) (w 0x2012096ca871032 0xc3c07382611342 0x1eac359870901fe 0x3c09688730c22)) (q (w 0x157a0bac0150032 0x5cc0e741af88ae 0x1eac34a86b30e12 0x21cc0ba87890c22) (w 0x5400c800f025a 0x4b607c8a64802b 0xb920bac45b0899 0x7ee73986611f7a))) (q (q (w 0x2f7a103c48f0c89 0x8ce6368d2701ce 0x11541c4c4d91a4d 0x39a400a83150626) (w 0x178e2d586408a97 0x150a30fc5851065 0x2e8c456462586b6 0xb0c30f87691a76)) (q (w 0x1cba408c905002a 0x14243ad88111f5a 0x369426c8e6907ce 0xc4c1c380f908aa) (w 0x5418a837b0702 0x128447048118eb2 0x115427b854a904f 0xe04189838701f2)))) (q (q (q (w 0x21cc00a831506f6 0x34e44a5454b9022 0xf8c1ee89189023 0x15dc12485dc9067) (w 0x116421442498af6 0x1e6e3cd8c7e8853 0x1092470c4570849 0x3384215490b898a)) (q (w 0x187a4d0c487093e 0x161c4e74a87802a 0x1da475787589553 0x152c64e8a8715b7) (w 0x541c3837b0702 0x1cc40d4893e9747 0x34943ac8587056a 0x2f4c22e87511c3e))) (q (q (w 0x9dc3058ba31cd2 0x1c3a58a870ed2 0xc543968317058a 0xdec1c0854b193a) (w 0x2f7e1418015070e 0x349431d82031aa5 0xb0413b860b17ff 0x182a665c3170aba)) (q (w 0xb0413b8b67197e 0x11746f68ccb0ed2 0xc4418a8bdf062e 0x3ba265fc015070e) (w 0x160412449a19342 0x26843a84ccb8ef2 0x1cc18983171996 0xc4418a8bdf0e5e))))) (q (q (q (q (w 0x32fc734854b193a 0x541c3837b0702 0x327465f8e6915b6 0xe1c1bd83810a96) (w 0x2cc43ac49a1802a 0x152c64e83fb15b7 0x541c3837b0702 0x3b845ef8bfe9663)) (q (w 0xdec1c3854b1342 0x9dc30582c10702 0x2ffe18b8015062a 0x92431d858114dd) (w 0xb0413b860b17fe 0x2f7c18a8313062e 0xe1c2a589a11dc2 0x268600a838106f6))) (q (q (w 0x6ca537c1b30e5d 0xe042a58c9d0e5a 0x2f7e00a838706f6 0x2ffe0d085c30ab1) (w 0x8a42ac821f1675 0x121c3c581651677 0xc5c0718a950a2a 0x7419f84130622)) (q (w 0x60c3a887891cea 0xe1c1bd854b193a 0x31fc5ff80150702 0x39a45ef872f0fa6) (w 0x26843c48311062e 0x152c64e81830ea2 0x541c3837b0702 0x1f4c537401d9662)))) (w 0x32740c187510e5a 0xe1c1bd83810a96 0x1e2e4d08789002a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,93091199058786144848232452),(3,761166616981053492),(4,387322213545590788),(8,119860593524869),(10,163),(11,119860593524871),(13,119860593524883),(14,9187136147929091072085),(19,10773348923201055662093),(21,7674638256168252850309),(34,13209129821303330324487),(35,118207835963539),(36,139102516093015),(37,108209708004949294739423255),(42,113260906021007),(44,876630),(49,153937466695687),(54,1477236209624621061),(62,9887945740058032709636),(71,999887088273317903),(77,125355601207437),(78,8120885333),(95,15237379927543069720595),(102,117661972979867),(114,1121523314164293729),(133,85844137570676891225137170),(138,9224371956933029240979),(139,9224371956933029675195),(150,67103315863271821391667345),(160,828761849185280148),(161,140754200354985),(162,8228238735114278961292),(164,1157518020081016917),(165,8389402701),(166,3481929),(179,1139534415213011092),(180,1616862093402497118),(181,16913375373),(182,136901949825159),(183,1121518367436087446),(186,9187491980683735875782),(187,572025879065829424),(193,16979255381),(196,10773132750418941878276),(197,51682885410838),(204,43985162911752),(208,810742502202318980),(209,6510133289),(210,68915560935102388437680260),(211,139103724535895),(215,5192923325111779752207657496363140),(216,1324083581899038726),(217,92915846799445),(218,1324114368627269638),(220,8560320698775009263749),(227,1035923583082487942),(229,13909417048110218911785),(230,76473782494107422634033309),(231,1441321224341078069),(238,8486358055704008507529),(247,7748497031952146794153034841309236),(249,911162256884100628022653730863),(251,626472923960273100361683935382),(253,633901773380108981305634693270),(255,126457663250575),(256,1715930838569099349),(258,2576175538225075449395465706487852),(259,1711436586065551445),(260,64080337249461892902092932),(261,102266259734690),(265,5369282568),(272,98967322140813),(276,8744747577974843482260),(281,968389381894119521),(284,1612345298024652847),(285,1387137825644027909),(288,62870489056614781230874760),(291,999900284091367574),(292,1044962122311254214),(297,175930383654953),(298,1783483730447704105),(301,14610384314611744284750),(310,11879645328),(311,1026939476591943827),(316,8486515706431924699238),(322,3394439627833014984716),(331,10134519934),(343,1135044010866114729),(359,155039394127890),(365,124258908332187),(366,14966907031),(370,1139514621251829917),(377,138551150149788),(379,4686036004056188305456),(383,4649056922773817245740),(386,22884917342),(392,887298196832829572),(393,896305396087570564),(394,950348591616016516),(395,124804368744580),(402,4095641104608263618604),(409,116561924366468),(410,125358017388676),(411,125358554259588),(419,8117553768722064375948),(426,126458200178887),(427,77380439978837199902269574),(428,126457663250566),(433,180875367694404),(439,4686036000207494955093),(441,4058770141607283441705),(442,118761685827679),(443,1837526928123871308),(445,923326993851793540),(447,1071983720075411495),(448,932334193106534532),(450,572025879065796656),(451,986377388634980484),(452,14966268001),(458,1657385141381210181),(460,68726255525917),(464,67707446749699107198189704),(472,202317387915335),(474,13209345994085242626116),(476,77380587539285585618550941),(477,3022896),(479,227057674674255),(480,69825901346903),(498,1657385142790660173),(507,563016480653582421),(519,2793593),(520,981902380739747986),(525,114852565035852490252918852),(528,71335183677959147806695588),(532,9187446939739324186772),(536,13208364209366274596947),(540,1540300897656692758),(543,11275468809),(548,8276169015705756936495347660415054),(549,3800466180031243804754),(566,15237452008780970213426),(567,186923352809557),(568,636377653311096785366848798888),(569,163281033904164),(570,124826092304153396034289690),(575,4543789646985258791548578461524104),(576,572008833883742256),(597,262472305979671137239970709532),(631,38085074455495893823635532),(639,67707742001203571661652110),(646,53332622835760),(650,573457),(667,1022660578643478133876143570994),(669,15436906723),(672,222122824687722),(676,138001461330070),(677,118207298977924),(680,1153060607123431581),(687,5192923325111779756711257123733636),(697,18790817814),(698,131404995559591),(708,1071984270167023791),(712,115465624213971494951764030),(717,569519521424225365397653946518),(718,136349106503689),(719,69827109331031),(720,32039854985043497118474284),(727,1860056472005304382),(728,15385147562958699274317),(729,1711436586065633325),(730,307042076882518952194490089516),(735,138554371768492),(736,222669895254022),(737,138554371571884),(744,202324166713454),(745,436900847076171861),(747,13503584176538181550119),(749,16040902830),(750,16040706222),(753,1711436586065559629),(757,1445715960773869616),(766,572013783363493896),(783,75264155427970127204761732),(786,13134568224772871299143),(797,138555311210682),(799,4685936913317969969160),(803,4685936913315822444552),(806,5132063717805613465656470968541192),(810,8707894651364685815941),(811,76473007717346079250292900),(812,633901772789628501372242722966),(817,703230943148113449829527584772),(824,3984951637365872042066),(829,213856219611140),(830,2891784),(831,216055242866692),(832,138004615635100),(833,21542740060),(834,1751958533056086060),(835,222652312633348),(836,224851335888900),(837,7748447747163028619411),(838,229256563753013),(839,8117526762517664342163),(840,1022608294704956338390071697430),(841,62870636653085369849487502),(842,3547445),(843,235303877705781),(844,60478508810281),(845,3318029),(846,3481873),(847,3547409),(848,1769972931565568044),(849,3252503),(850,15938558890169411821616),(851,3350807),(854,3557179414),(856,3514649),(857,3547417),(858,77380587633858429484122274),(860,3318043),(861,3416349),(862,3394583760615424368652),(863,3514653),(864,3547421),(866,3252517),(867,544990536332124200),(868,3350821),(870,3252519),(871,93091199274981467554693143),(873,3350823),(876,3449129),(877,1121521665768611924),(878,2582850441485029261320),(879,3547433),(880,1751958535203831884),(881,1769972933713313868),(882,999917878962200726),(883,1806001730732277836),(884,1819512527466643500),(885,1842030525603495980),(886,1824016129241759820),(888,3579091736498750930966),(889,562996686222671901),(892,202318663221295),(893,1445782485925748744),(894,2621631),(900,3547457),(901,3187055),(903,3252549),(904,3318085),(907,3318087),(910,3023177),(911,53332488617992),(912,2941257),(914,218259904036963),(915,3318109),(916,1783483732595425356),(917,563016480653541412),(918,80273342496875),(919,756685010740740136),(920,1026900988382969956),(922,2293777),(923,123709958054101),(925,218254266122244),(927,69825297104949),(929,3449175),(931,3514711),(933,954843394345042004),(935,307041169819187842248950251548),(936,1134987379439861884),(939,756661368556019752),(940,80273342496894),(945,104465953898547),(946,963850593599782998),(948,1035908187637710950),(949,123155436830816),(951,563005485268828245),(952,3449189),(953,3481957),(956,1139536064345866327),(958,3449191),(959,3481959),(962,37480722248671019093557292),(963,9187519006130528878756),(964,810728206269186100),(965,9187136147929091055701),(969,3481969),(970,1044962119492427926),(972,1860053722890649650),(973,559614791815138281999890751588),(974,991280),(977,127006345150599),(978,9335065929974743187604),(982,136904567357609),(983,93091199058786144848519174),(985,209464347951152),(986,68915560935102388437680265),(991,4021845121114304888878),(992,1117012568181407864),(998,563005481980076068),(1001,68726255165481),(1007,114859317102700197466578997),(1010,950360688592978068),(1011,176480005619765),(1014,562996686222655517),(1021,1819524075560099884),(1025,118209849475135),(1027,9445872495206566863053),(1029,1044962122311188649),(1030,9150598490336890331256),(1031,8301958157414907936913),(1032,7261365112529082334672294693421100),(1033,1837528577726980174),(1035,8389361709),(1037,140754200363177),(1039,1117016417612955768),(1041,15053020599040051159118),(1042,9445746396616225054880),(1043,1711554783766814797),(1044,127006345175209),(1045,124834577955048839111696463),(1047,208915733127276),(1049,3911142141423495331921),(1052,77380587534781988810170516),(1059,38387305919409498479910956),(1063,8120606770),(1070,8449599696438547423365),(1074,991294),(1075,68726255427601),(1076,1035926876180766772),(1077,846783026873813153361980653572),(1078,1035926878865449012),(1079,125352781979717),(1080,999917328065019987),(1081,1116972980930379896),(1082,125906699329705),(1083,972895731105456151),(1089,1612380483202375750),(1097,108205649932928860409086015),(1104,1612356293946564646),(1110,1860056472005361702),(1115,2535563673064669874986708757757996),(1120,15976758422209103831069),(1122,1697925787183595597),(1124,202316515500080),(1128,1540287703718486098),(1129,12618036870511105556559),(1130,2891798),(1131,828761848849604741),(1132,104465954152598),(1133,1720444885033271358),(1134,1540282755446382614),(1135,235851083325462),(1136,8302025743299115630788),(1137,1720444882952806462),(1138,3416421),(1139,4058770140507771895876),(1140,136901815607460),(1141,3383639),(1142,3416445),(1143,3121505),(1144,4612235516962065334364),(1145,4612235513113774637133),(1146,76473782494107422701142173),(1147,1720444884832018494),(1148,2810137),(1149,6308945939),(1150,8301953676907440742550),(1151,5192923325414011220623765154676916),(1152,77380587570808037050065044),(1153,186923151450197),(1154,3383679),(1155,3137917),(1156,6936791011218812985484),(1157,8302007727800893079709),(1158,4686036004056188289104),(1159,20670210101),(1160,1612349146651205702),(1161,3137657),(1162,1612358493842235462),(1163,9224227824150620029085),(1164,32040076422541273759072332),(1165,3579091739247999860758),(1166,572010485097603134),(1167,4686022490508124471376),(1168,188571949088836),(1169,3121461),(1170,1121522215793655977),(1171,3416405),(1172,77380587539282836839481501),(1173,3514721),(1174,53332488470545),(1175,75566202618122521378521275),(1176,2629941),(1177,3726521555206640369705),(1178,3449173),(1179,1013428677844287638),(1180,1477240606530576454),(1181,66524010659876),(1182,3137857),(1183,572025879065829414),(1184,563005484933226578),(1185,4686022493256701829161),(1186,126451018555440),(1187,60479649595440),(1188,66526963794000),(1189,32039854985043497118449708),(1190,8302021240249244057760),(1191,846777897163399315),(1192,959370087072440467),(1193,981897982156013608),(1194,1878060425019826181),(1195,222669895819287),(1196,22884556836),(1197,77380587498732848208527522),(1198,11807249370530416295977),(1199,9335025395928627650708),(1200,1715941285405974590),(1201,3416373),(1202,463924094242054166),(1203,2793781),(1204,3136315825087020679204),(1205,2924885),(1206,131406002446487),(1207,454917444138868777),(1208,436899747094724676),(1209,1071984270166769833),(1210,8560320698774942154884),(1211,8302025743848468381841),(1212,25703202864),(1213,3557105700),(1214,3514709),(1215,972895730301034646),(1216,3449209),(1217,6493974569610130817105),(1218,2629753),(1219,8120680496),(1220,702630817612669013),(1221,6936846556150277352343544537473028),(1222,3383655),(1223,20670881845),(1224,1720444883154198590),(1225,116010826121366),(1226,9335052421375286984858),(1227,136901949825174),(1228,229253879201845),(1229,4686036005155095838768),(1230,4686036005155565453360),(1231,572025879065509936),(1232,1121495822816559236),(1233,563017030878797874),(1234,3121273),(1235,563017029805056036),(1236,6778429481),(1237,21542379570),(1238,2621481),(1239,97866601537544),(1240,3121473),(1241,69827377725502),(1242,127005942497415),(1243,238717171281461256),(1244,74961592143371466978656376),(1245,3221561382),(1246,1896106156053831718),(1247,972894631594852445),(1248,8486430124843791220886),(1249,38387896242240905932324934),(1250,3449161),(1251,436900846270709768),(1252,436900846270726152),(1253,229261395533877),(1254,262474420308376188456381071364),(1255,9298203974172413624516),(1256,1139514621721690274),(1257,963862685744357416),(1258,235851754487888),(1259,7342632901535245418628),(1260,229256563998812),(1261,194072191909980),(1262,563017030140919888),(1263,76170886956420413016080517),(1264,1463728159052120140),(1265,14021128846213328445476),(1266,101167217803412),(1267,12618144956902162350131),(1268,2793801),(1269,139102919516317),(1270,9335097462319832735908),(1271,56630687735830),(1272,9335097462319832473764),(1273,71333560125763488272449669),(1274,1126026365982359730),(1275,1032519373351505882108977127492),(1276,14906410433264178561068),(1277,101167217688724),(1278,137454121795771),(1279,124259512541371),(1280,1724931989905834064),(1281,1062977070778040389),(1282,1139511872942481555),(1283,33249260523574189116170278),(1284,1121490876557967510),(1285,1139511872942481541),(1286,3579091739247999860806),(1287,1711437685778645084),(1288,1139534965237235890),(1289,1531277205324840989),(1290,572025879065829463),(1291,23623114846),(1292,563009333559525456),(1293,572025878931578972),(1294,8449568153646822473861),(1295,53332622934078),(1296,4161183794),(1297,23623114844),(1298,68726725288028),(1299,563017030140936221),(1300,1153058409375523029),(1301,21475344425),(1302,1135011022027194523),(1303,68727664902206),(1304,68727664902192),(1305,208915598884965),(1306,162730472685576),(1307,137454121820307),(1308,14295474323),(1309,1139533859148005463),(1310,208915598884909),(1311,3514697),(1312,8117553784115428565140),(1313,1711436586065715249),(1314,3022856),(1315,53332622753860),(1316,999887088206897294),(1317,120411020517526),(1318,846777897163571333),(1319,180325276237865),(1320,8389599339),(1321,186923755470933),(1322,1531279404817883218),(1323,3121493),(1324,1711436586065633372),(1325,1711554783766872149),(1326,38085258972478975867797580),(1327,1720444882952634419),(1328,2293801),(1329,1603350193733673028),(1330,67101729398244386383511697),(1331,180324605132841),(1332,1026919676791791668),(1333,2293911),(1334,15385147574503101579341),(1336,3023169),(1337,136901815607429),(1338,68726255427666),(1339,53332488536132),(1340,103366442524836),(1341,101166815166614),(1342,12544222866021097775172),(1343,140754200363189),(1344,1585320401323008069),(1345,3984951637365066612804),(1346,180326417088520),(1347,9187518973139810828420),(1348,940904556004053346858570825820),(1349,1031425481885720733),(1350,136901345706132),(1351,436899746759098376),(1352,90712930852872),(1353,16644374648),(1354,68725651447861),(1355,6641584539998488272936),(1356,180326417088580),(1357,68725986992181),(1358,1783483730447679532),(1359,572025877857714205),(1360,4612235516961729716306),(1361,1531393204271358005),(1362,9445854485206171025589),(1363,851279847053607069),(1364,76171514145718918536790185),(1365,208915598639187),(1366,68010194893606654997430422),(1367,486442092244631600),(1368,53332488536072),(1369,53332488536105),(1370,9445872500154973249752),(1371,3481897),(1372,1477236208819634246),(1373,9224371956933029675165),(1374,572025880273805374),(1375,229256563998821),(1376,53332018757661),(1377,3557064712),(1378,1585336894333091927),(1379,572025879065772080),(1380,92370050818182),(1381,216195324518252552),(1382,1265559329550417942),(1383,12545173125541533229092),(1384,1657385143259996197),(1385,238047824592932),(1386,66525822763076),(1387,6778789929),(1388,309517049787042102961060036652),(1389,44130736737877501208617042),(1390,69824827482160),(1391,9335169515514951745656),(1392,8560320698774942154901),(1393,2433032),(1394,117661570228358),(1395,8302025743849005645984),(1396,3449113),(1397,507912),(1398,393238),(1399,4161142806),(1400,7748727289405614060789395989651518),(1401,127558718431395),(1402,84628718344001738762240006),(1403,68010194893611054185111712),(1404,136904768684213),(1405,972895731307806868),(1406,1044962122310688903),(1407,9187519006130528698534),(1408,563017029469773853),(1409,1121523864994226360),(1410,117110136447109),(1411,162730942472230),(1412,1612349146651058246),(1413,15237506057473788264470),(1414,1153058408905744568),(1415,197370861035621),(1416,180324604715016),(1417,111225750629473961313173532),(1418,1720444884832018526),(1419,1531292598487629853),(1420,572024229798355038),(1421,1044962122512515238),(1422,1121523316177813670),(1423,3121509),(1424,572025878931480612),(1425,8302007728900404797638),(1426,1013430327178879174),(1427,118761685827731),(1428,314468810017979606455237877806),(1429,563003285440184342),(1430,1062975421307985957),(1431,4612176960270029504558),(1433,139272),(1434,8120877109),(1435,16040648878),(1436,495449291633590320),(1437,567044850418962585529831628948),(1438,945824577910272770929064509484),(1439,2621457),(1440,38387453520385336395939878),(1441,1031429330176352418),(1442,4686036001305194381350),(1443,69521019982594984262156422),(1444,1139534415213011077),(1445,4058770141607484588068),(1446,1612356293946564678),(1447,4612172461619144204356),(1448,4612235513112969232461),(1449,9335065932723052249140),(1450,1013431426018943123),(1451,127005741097110),(1452,9445746394417134698656),(1453,77379554463061318959366301),(1454,77379554476576516559077533),(1455,7674566190327542120583),(1456,576949881743031782161312530582),(1457,101167016493177),(1458,101167015452695),(1459,1121523316177961144),(1460,1071953480082833553),(1461,101167015649303),(1462,1040435979876712623),(1463,68727665008732),(1464,69827377963100),(1465,111232539170909070238826541),(1466,991240),(1467,8117504253864033755205),(1468,21475344431),(1469,572025880273731646),(1470,1013431976379195542),(1471,202317522280496),(1472,1035944471051493460),(1473,1035945576267300947),(1474,8560320698771720708229),(1475,22012264465),(1476,70126147105802138955186309),(1477,1040432680938946695),(1478,1873557925038669862),(1479,1612349146651090982),(1480,2301993),(1481,1711436586065502237),(1482,1135011021691650204),(1483,8449437547608159715461),(1484,131403989008559),(1485,101167217893526),(1486,76473819184912146277613718),(1487,1477236208819552264),(1488,1612349146651205670),(1489,9187239737317724815457),(1490,1657394489109307440),(1491,101167016493119),(1492,101166815191190),(1493,1612345298226036774),(1494,99140329878559292205432884),(1495,1139531664621265005),(1496,97318457376933),(1497,208915733127260),(1498,4685936913318104317974),(1499,572025877991956509),(1500,6494006103054195196039),(1501,76170886956420412948971652),(1502,20669964307),(1503,116558702747783),(1504,1153060606586691772),(1505,1720550988039798831),(1506,136354542657656),(1507,4686036011753105244222),(1508,633901773269419509667948331221),(1509,1720444885033402430),(1510,972895731106103367),(1511,1130533264211607716),(1512,1135032458745126981),(1513,1139547610023633080),(1514,32039670540121858879045636),(1515,180326417072136),(1516,436895898468384797),(1517,18790670343),(1518,50583239688200),(1520,1153058408234655928),(1521,136904701681705),(1522,633901773084934034738583503005),(1523,76472122102460217629556876),(1524,8523413688832585220262),(1525,1837526928593731665),(1526,1139540462862303411),(1527,9298113831801591341097),(1528,1130522268155822230),(1529,1139529467276009619),(1530,3023129),(1531,999917878962077875),(1532,968371786755506323),(1533,118209647976595),(1534,91817341485097),(1536,1531277205727518788),(1537,1585336894333083677),(1538,1585336894333083733),(1539,4161085457),(1540,140754200232117),(1541,8117540287063797440669),(1542,9335025395928627847325),(1543,17),(1544,8117540287063797440645),(1545,1117015317564457080),(1546,1612358492500041798),(1547,193520556802127),(1548,1914085373479559176),(1549,125356473065513),(1550,3547184),(1551,991249),(1552,1477236208819634217),(1553,119860593524862),(1554,202326045212752),(1555,2555893127714840090218091273166870),(1556,193520556744781),(1557,24696938593),(1558,188022327394323),(1559,202317388046415),(1560,968356942811529342),(1561,3137817),(1562,1585335794821406800),(1563,25503432811),(1564,208915733127269),(1565,136904701190294),(1566,3547177),(1567,3088425),(1568,991273),(1569,1117010915222388856),(1570,1720444884831576111),(1571,103366241058964),(1572,118761685926086),(1573,169881325183058),(1574,188023401275411),(1575,16644178040),(1576,13209309965288424849455),(1577,18790817797),(1578,544991086826258468),(1579,544994935452770340),(1580,102769025321361849212117070),(1581,1612345298024915023),(1582,19864559654),(1583,8120352776),(1584,1603340847884836932),(1585,119696643221691613122904093),(1586,3726683693039764258852),(1587,107606942758591797379375156),(1588,210015244501051),(1589,13135667103081949831245),(1590,991254),(1591,8120508438),(1592,67103352950414751847989380),(1593,990910129817288852),(1594,77380587629359780612186300),(1595,21475876923),(1596,108312969494662),(1597,180326417072145),(1598,1531274456545288211),(1599,1026940575633997924),(1600,29140413874198),(1601,76170185763930494244798588),(1602,1351721),(1603,66525822763016),(1604,14094897809208564785231),(1605,8117535783463230546077),(1606,6788973842805157511255),(1607,118210252128422),(1608,633900261816965561004399952017),(1609,69521425950599287017750662),(1610,1720444884026376251),(1611,104465550336023),(1612,23689764886),(1613,38387859362259706017005572),(1614,981902380337037398),(1615,3547198),(1616,89467299855024883839041544),(1617,53332622835720),(1618,7748194937404919201578057411706924),(1619,1531274456948449348),(1620,507926),(1621,14093884498193632993367),(1622,9335169515514481582200),(1623,29058473989),(1624,76473265944715673285705885),(1625,180326685523973),(1626,15053020601238873030725),(1627,1715930838434857028),(1628,1873554076412198950),(1629,886432171481282684980134993958),(1630,999917878961037335),(1632,8412688192243149996164),(1633,140754200232105),(1634,1121513417351659653),(1635,314473948358500805854194155564),(1636,4161142792),(1638,572025878663118940),(1639,896320791397974151),(1640,14942434715138039472204),(1641,14610393321811267543116),(1642,1139528367697461300),(1643,1121517267924459668),(1644,1585335794821480533),(1645,1585335794821480477),(1647,999917328870326343),(1649,7859209291242790887558),(1650,70126220951341723301494935),(1651,3121200),(1653,436900847076155474),(1654,1860056473280561214),(1655,138555311235258),(1656,69823657410009289765077124),(1657,1720444885033402462),(1658,7674638264415596716172),(1659,127005942497455),(1660,64382089111547529435299997),(1661,9334710100518767632471),(1662,6493974569610130817159),(1663,2941249),(1664,16040730798),(1665,1585447395251576900),(1666,1026922432013565992),(1667,8276169015705756936495347660480599),(1668,972895731105652807),(1670,99143944944950097314693188),(1671,13209454080476299665487),(1672,18791145541),(1673,124825391345890241378566148),(1674,8412683654553561759844),(1675,860280448634601605),(1676,881501563282706316697627066372),(1677,3407993),(1678,70126147164344535259332741),(1679,1531292600903630933),(1681,4564077015301645584507787325751447),(1682,138555311210687),(1683,8120967262),(1684,101166210342935),(1685,1139547610023657656),(1686,77380587629359780612186260),(1687,633901773896644844117984641221),(1688,563017031013466160),(1689,97868280283286),(1690,69521204589670402033369222),(1691,8486475169637499846790),(1692,196819494387791),(1694,495449291499372592),(1695,6198786132583686111272),(1696,9335178527112722612397),(1697,9187550532977523703905),(1698,1121526065091354820),(1699,92369111253032),(1700,972895731307823254),(1701,6678478045741919027240),(1702,7859128219301800099880),(1703,1121523316177813639),(1704,1044961022799651021),(1705,8486358059002610696360),(1706,57430765635247113562521640),(1707,1121527164602982497),(1708,1153058409308528824),(1709,1720444882952806479),(1710,1531279404347858985),(1711,233662126604368),(1712,123625283092460846325055492),(1713,990910679573217349),(1714,8781695141208057848015),(1715,1013428127954239645),(1716,572013783363747857),(1717,1035925232349929606),(1718,1040457419950727318),(1719,65894242622850078675615876),(1720,495455339148984400),(1721,9187519004480455909527),(1722,8449437547608159789189),(1723,972895731307823239),(1724,7464233776523039370340580437917740),(1725,13135613063734913310788),(1726,1603340847884836900),(1727,572025880273862718),(1728,1720506462113882237),(1729,1126026915805282482),(1730,990910679573217413),(1731,1531277205324726301),(1732,1612358492500041815),(1733,950348591951659140),(1734,77379554490089513927573649),(1735,8302034753247350751377),(1736,66525151657992),(1737,1878060425154437188),(1738,9187514498681872752846),(1739,226505100247108),(1740,77379554463065167384281233),(1741,20670341173),(1742,972895731106570390),(1743,68725181407261),(1744,27649286194),(1745,549493036112322610),(1746,1121520016703504534),(1748,972894631594926228),(1749,68726255525980),(1750,233650919079944),(1751,197367035363369),(1752,1612349146651181143),(1753,1153058409308528856),(1754,9445746397715736690833),(1755,999917878962176135),(1756,999917878962151559),(1757,1121518367436087431),(1758,1040453574143393927),(1759,70126147164364328817426564),(1760,9445746396616225063007),(1761,18790662161),(1762,990910679572709523),(1763,1612349146651205719),(1764,1040457421158785193),(1765,76473081337668845903954082),(1766,193520556679197),(1767,1873557925038669911),(1768,8302034753247350751389),(1769,8302034751047790600349),(1770,24696963089),(1771,138554371571901),(1772,1121523315305283753),(1773,2695489),(1774,202317522141225),(1775,4685968444013859700798),(1776,633900261816956547207403905144),(1777,999919528296767638),(1778,1121523312151003272),(1779,9445746397716004733009),(1780,126457663250599),(1781,116011228922006),(1782,9335065929974743187652),(1783,1040432680939102358),(1784,20670996533),(1785,1387213151184011317),(1786,197369115754501),(1787,626465669999504546960073957460),(1788,1324083581899038729),(1789,16040706225),(1790,188022797295635),(1791,1153058409375604949),(1792,4686036004055785652309),(1793,71335183677961894102401192),(1794,31133455853815995061370920),(1795,108209708004949294739423238),(1796,127008962560169),(1797,1121513417351659677),(1798,959366236768223379),(1799,77380587633858430155210914),(1800,32039855025576994484183044),(1801,125358352932996),(1802,8449626711987856973988),(1803,1603336999258464292),(1804,1531292599292977237),(1805,131406002446470),(1806,127558852722851),(1807,136904768684201),(1808,38085074460002242498510924),(1809,162196755726342),(1810,1139547610493493461),(1811,64381941429492603098791988),(1812,8560320698774741164228),(1813,1564823),(1814,4649056922773817270316),(1815,1391682112235454526),(1816,4649011904371877331020),(1817,1540287703248683030),(1818,727939876666342372480336977925),(1819,202315508604967),(1820,1139534415213011140),(1821,911161349673182041492402323532),(1822,1720444885033345118),(1823,1720444884026613847),(1824,8302034716959037333646),(1825,314468810017979606455237853228),(1826,25568985136),(1827,20670013493),(1828,1013429776952729733),(1829,9445872513898734256301),(1830,1022438075987951764),(1831,193520556818509),(1832,911161953988499884568253923376),(1833,1571814550109012044),(1834,1612345298024448007),(1835,136904701575337),(1836,8781695141205238923414),(1837,130857387729065),(1838,8412679160296561352741),(1839,3137598),(1840,32038674249289998237229062),(1841,15089900578587208384535),(1842,1139547610023649464),(1843,77380439942792452984569952),(1844,1008926177124515936),(1845,314468809833471633321831546924),(1846,122060287959187),(1847,1387164214124494889),(1848,8560118009301034123397),(1849,1153060608667254963),(1850,562997787881807901),(1851,549710667369995814319500083332),(1852,8707908163811694452869),(1853,1697926886695206991),(1854,103915929854108),(1855,1531276106215891012),(1856,139103723774005),(1857,8560329705974398263431),(1858,14610298741271156154444),(1859,32039855016569794759639046),(1860,115465624213971494951698470),(1861,14093884498192559104071),(1862,186923755413586),(1863,14093884498192760496190),(1864,10920927384338698674184),(1865,393224),(1866,115465033918169381509677135),(1867,1720444885033345086),(1868,175942530408493),(1869,41),(1870,140754200338601),(1871,1612349146651090995),(1872,1616848897383784530),(1873,1477237308465479748),(1874,837764099563724943),(1875,12839492374438441771036),(1876,116561924366485),(1877,1657393389731881008),(1878,446499648925451108525249122385554298781704),(1879,69825901371479),(1880,77379554490085665703985309),(1881,9187491977934352736390),(1882,1603340847884836949),(1883,8191327264456402321558),(1885,1720444884832018479),(1886,1035941177348726927),(1887,4685950429615350276176),(1888,186923755429973),(1889,37783433354955438108090450),(1890,262474420123940274566078980100),(1891,8781690636507039613100),(1892,1616862092127354942),(1893,1031444175731146949),(1894,1711436585126027349),(1895,202865264607273),(1897,162730942472228),(1898,136351858450600),(1899,544992185599803414),(1901,1842030525603520556),(1902,68726255525973),(1903,572025879065829446),(1905,25569353825),(1906,229254953082933),(1907,8302025743299115614368),(1908,6510313480),(1909,224857241894961),(1910,1531292599561445461),(1911,1035947775090065607),(1912,1333121018059104264),(1913,1477234008789229576),(1914,591805464999363113123002499206),(1915,210015244632123),(1916,229254953099349),(1917,180325276221481),(1918,202317387923497),(1919,15054128499942419603550),(1920,224855966539780),(1921,208915598770235),(1922,21475344429),(1923,9445872500154771898583),(1924,980559736975376149370164953129),(1925,202317522141229),(1926,732949363068061302342146899973),(1927,1657385142253649997),(1928,1270064576834265111),(1929,116562259910788),(1930,9150440844006081462392),(1931,8120680495),(1932,1477231810236170308),(1933,175934209933462),(1934,76472675441733133644497041),(1935,25502392427),(1936,136349576364152),(1937,169331569106989),(1938,32039855025580842439712786),(1939,567044548113810799563835556045),(1940,115465624470698665555320926),(1941,1044962122311188615),(1942,169328347815977),(1943,1720444882952634415),(1944,7305658333200229924999),(1945,69825901322327),(1947,1531274456545771597),(1948,124807321944214),(1949,626467786025566774630070681732),(1950,180326282944580),(1951,981897982156111924),(1952,104465954054279),(1953,1035947774888738918),(1954,8120967260),(1955,860289795288826018),(1956,1914099667869425712),(1957,68916889267328125742186644),(1958,972894631259168916),(1959,102769025321356900939972684),(1960,169333045501988),(1961,9335183032362221281449),(1962,6641507992001781465140),(1963,1603338098971279396),(1964,1603350193599184932),(1966,6494042131851214160008),(1967,5132068674705365723200650558799992),(1968,8449419526606472929332),(1969,8560320698775747829966),(1970,12819202210),(1971,180877045629008),(1972,229254952820777),(1973,233653603672112),(1974,945851479941218425294440882286),(1975,1720444884831682607),(1976,27984830514),(1977,13134626772667740069924),(1978,127008962363561),(1979,8449419526609157611572),(1980,8560320698774942032005),(1981,11363671786494479417350),(1982,122115602805093649527840874),(1983,837766848812695697),(1984,53332622688273),(1985,1819630179841818668),(1986,3726625153942196477988),(1987,423386199433068552),(1989,8818588629355476664486),(1990,1044962122310992038),(1991,1121523316176773159),(1992,29058572324),(1993,20736819208),(1994,851279296895164548),(1995,1873550777609060432),(1996,1044962122512343215),(1997,72240180694484919283490952),(1998,25300475940),(1999,210015244730415),(2000,71335183677961894102442152),(2001,9445746396616225063069),(2002,127005942448278),(2003,26391030824977),(2004,12080971828),(2005,53332622835753),(2006,6510329897),(2007,56631359103017),(2008,572025879065509929),(2009,262470492037476325645896499244),(2010,77380587534781988810170577),(2011,860291444757594268),(2012,69825498636329),(2013,5132024103121443089840328007811204),(2014,127005539819670),(2015,162738928484393),(2016,228701640138788),(2017,8781695141208057888974),(2018,26391030824982),(2019,1121523316176986153),(2020,11207573545),(2021,180333263233032),(2022,127558852591779),(2023,1139528365549494324),(2024,9335047913926496157736),(2025,8117540287062857785477),(2026,70126147164368727669645445),(2027,101165136601139),(2028,237501021929552),(2029,534854480019694073211467743364),(2030,98967321780276),(2031,66498779238544706290983045),(2032,8301967182756507205777),(2033,77380587498748243787415740),(2034,9335083949870810767524),(2035,75566055071188231870718099),(2036,9335119967121145446562),(2037,14832050273),(2038,572024227046490159),(2039,7674732831760427630725),(2040,11275468849),(2041,76473819383094722090934476),(2042,104464745939091),(2043,990912329042010308),(2044,1477237308465381417),(2045,810733704968315012),(2046,8302034751047588880529),(2047,11275321465),(2048,1540282205959020614),(2049,180326148710470),(2050,103915728519336),(2052,307041169708493863709275947036),(2053,1842020079101992969),(2054,1612345298226176079),(2055,193520556818511),(2056,21475205161),(2057,65894242622850079749456004),(2058,15054128489496455135261),(2059,1720444883556851799),(2060,886458159327616273191163772951),(2061,99143871148965503710101574),(2062,111229735725244657940938832),(2063,269902968640626434002379194396),(2064,262468981064678267939490701316),(2065,1860047126156468231),(2066,68010268698602297154076817),(2067,9335083949870273822884),(2068,186923151433747),(2069,126457864577158),(2070,1022594089162317438359349944390),(2071,138555311120570),(2072,315289361472421929),(2074,54407048935482762275364905),(2075,77379554490087315038904480)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753263 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e2c63f8581139d 0xc4418b801d0ed2 0xe042a58c9d0306 0x7600a838706f6) (w 0x1d6450a8a870ed1 0xc5c31e8aa90e62 0xe042a58c9d0622 0x1e2e00a838706f6)) (q (w 0x1da45e98adb1cd1 0x268400e874b034e 0xdec1c0854b193a 0x1d441618015070e) (w 0x11746f6478b8f16 0x242c7ed4a6f9cd2 0x1940cc4a8788ba 0xc742018e850e76))) (q (q (w 0x25942fb8a830646 0x2b6e1f3833f0b4a 0x10ce2fb84331c09 0x32740e4872d15b6) (w 0x2a1c73483e70a96 0x1d4418b8aa90e62 0x268400e874b0f16 0xdec1c08311062a)) (q (w 0x1da2396c015070e 0x187e00a872d0c3e 0xe1c30f8ba314dd 0xc541bd83810622) (w 0x187e00e874b002a 0x117448589a11fb5 0xc4418a801d0e96 0x268481a472d802a)))) (q (q (q (w 0x1da23c5c61f0e5e 0x273c537c5811f5e 0xc5c31e878b18fe 0x32743968e690622) (w 0xdec30f872f0a96 0x1e2e00a83870702 0x1d443bc8a6f1e75 0x1cbc3968e690f16)) (q (w 0x268400e874b0c3e 0x152c64e8311062e 0x541c3837b0702 0x213c2fa8b6e803b) (w 0x28cc3cd86428c3f 0x213c14685f502f2 0x1e2e2e38db08e5b 0x1a5418883170e59))) (q (q (w 0x183c3d088ed0f56 0x152c64e8cfb0ea2 0x541c3837b0702 0xaea18bc01d10e6) (w 0x39c0d482f9057e 0x10c471985691d2e 0x23ac19f85c7162a 0x183c3cf8905131a)) (q (w 0x21cc67d87510c56 0xe042a58c9d003a 0x10c600a838706f6 0x1da46e48a330e61) (w 0x23b4188862b0862 0x33ec3a8860f0f42 0xdec1c0854b193a 0x744398015070e))))) (q (q (q (q (w 0x1cbc18b87890eb2 0xe1e0738c5e862f 0x744398c41062d 0x15dc0de858e803b) (w 0x13d46db43178afe 0x163e2788db68863 0x6a396c5f30875 0x14e41a6860b0906)) (q (w 0x19546eb8c468eb3 0x15623cdc539033e 0x3d7a340c2910d02 0x2b7c2158601080e) (w 0x69c44282950522 0x102416d49a18306 0x3b2c4d04a6f9c1a 0x18d41058ec70bb2))) (q (q (w 0x19e24d0c82d0c6e 0x153432f865b0986 0x28dc43981c50af6 0x66c0cf85391342) (w 0x3d9478a49a18522 0x21cc0e28a87905a 0x38a44e74aa9833e 0x1fec79786e895b7)) (q (w 0x2cc6597864295bf 0x19c62f985f10ce1 0x2e8e3d088ed1871 0x3142338c6710c81) (w 0x26b25efc5350472 0x26c44d64bff99fe 0xfc46114c478c92 0x34b441c4c2387de)))) (q (q (q (w 0x34bc310483988ba 0x10b44808601074a 0x129c4a54901884e 0x32fe14b82b898a3) (w 0x332e03580651a25 0x337641a82971411 0x23344318193031a 0x40e5c8810299c3)) (q (w 0x98438186d91da5 0x33a6642884c9723 0x2dfa67dc49b0a15 0x33846744cff84c2) (w 0x342e01e8fd299c3 0x2aa689c7d3119d 0x32d21e4c0b50792 0x14d46408c651cc6))) (q (q (w 0x32fc68b82b49903 0x231c6404cb5906a 0x137c65a82710392 0x14d41f38e0509b6) (w 0x22cc0ed88a71132 0x206c5868be1117a 0x5e416181431d3a 0xf6c37841db8392)) (q (w 0x17d451946f189be 0x1a543dc82871037 0x16946be87770ee6 0x1ddc3d688b28eef) (w 0x229c22e8dd9117a 0x229c33988cf0586 0x10a2640c1db02f2 0x17846e34cb5880a)))))) (q (q (q (q (q (w 0xa0c0d388bd1afa 0x1bd43b986ef131a 0xc644df850a8bc3 0x14d46be85470bca) (w 0x1bdc49586f50ee6 0x1bd472b88bc8deb 0x178444c840508b2 0x258c3808179061e)) (q (w 0x76c64085010cee 0x22244668ce119d2 0x3c461841db9166 0xf401c84288bc3) (w 0x76c4c74429880a 0x64466e41db99c2 0x33a446681db032e 0x1bd64ea877483b7))) (q (q (w 0x76a4c7c61303b5 0x65442689bf9882 0x218c7ce898e93ab 0x11324c7c17913aa) (w 0x114a4eac57707a2 0x2a62618c3cd07a2 0x12f40084c818672 0xd345914cbf899e)) (q (w 0x130425a80109647 0x39c6374cdd9a16 0x3152674c84d19c3 0x218a62ac8bd0a6a) (w 0x21340bc8c1b12f6 0x101449b497b931e 0x25ec45384571a2f 0x25ee44481db19d2)))) (q (q (q (w 0x33a601e84051981 0x51e05781470169 0x15ea0f0c1e10491 0x7840a381e303b2) (w 0x1f8c45e8c8108aa 0x151c63d85330a6a 0x1e843d488e5147e 0xc6420281790c2a)) (q (w 0xe6c2f081d9914e 0x115c19a8379074e 0x78601e88b319d2 0x7620f1cc551165) (w 0x13dc27e83a70736 0x20d40f18cf1066a 0xf418c88b302f2 0x263c4bd81e10846))) (q (q (w 0x31920ecc88903b6 0x17840ec41e18a6a 0x1cac46741d9807a 0x38e47a288a68847) (w 0x10942438423090e 0x22240ec840502f2 0x7660ed898f1166 0x142470386d31025)) (q (w 0x343c1af835d1292 0x14d462b804516ea 0x1eac35988bd03c6 0x1ea4495879f131a) (w 0x218a0f1c8b30c2a 0x1a540738b57051a 0x5e40e481e30f56 0x76c4c7897b0c2a))))) (q (q (q (q (w 0x22240ec8457114e 0x1e720ecc1db18da 0x32409b41e38422 0x1bac40940c98182) (w 0x1242d288ce8847 0x76c0ec88991112 0xc3c71683088a8f 0x654431827303c6)) (q (w 0x151c45989bf109a 0x184c3d58709118e 0x23b42fa864303b6 0x12446786130f42) (w 0x76c0ec88991112 0x332c19f8c868a8f 0x22cc45e85351ee6 0x239442681951052))) (q (q (w 0x218c309879f0f42 0x22640bc85471276 0x317a0ecc1db03b2 0x76403981d1192e) (w 0x9dc30987ab0dbe 0x5e42a3893b10c6 0x1c2418482f903b6 0x7460ed86130f56)) (q (w 0x76609c8a2d027d 0x7820edc38d0651 0x13c46f141e18302 0x151e29c87868653) (w 0x109a2f0c4fb1d95 0x8f4798472b897a 0x8f604884ff08fe 0x11fe3b388c10eb9)))) (q (q (q (w 0x39da27fc20f0519 0x184c42f478789ee 0x1ba2414c75f1302 0x333241ac25319a2) (w 0x326428448c189c2 0x25ee25a8f3e9277 0x263e1f883ef1e7d 0x3b0a4dfcb4f196d)) (q (w 0x1edc3b885430bee 0x29a4516c62b14b2 0x21425a7c8570b4a 0x173456c4007800e) (w 0x315676f885896af 0x34f262bc1a710b1 0x1bd475a4c5f84c2 0x25fc15e46f587ce))) (q (q (w 0x15942b181a90672 0x218c7578c5692ff 0x3e40b74c5790c2 0x214c4318ddf09b2) (w 0x218c43683e718ae 0x3d0469b4c658aba 0x319417c82c301f2 0x315c4298459080a)) (q (w 0x13747884c658aba 0x1b04456812101fe 0x288c3b3875b0d66 0x321e17d87eb0932) (w 0x9443c98c250455 0xf9c5118d3d0ec2 0x215c2d186f4984b 0x125447a865f19a2))))))) (q (q (q (q (q (q (w 0xb940448c25090e 0x152c35c818f190e 0x6a4301827f0ff6 0x2ea415d82b7041a) (w 0x3e47a0886d1412 0x216c40482f90586 0x157462b885310c2 0x2264318c6510a2)) (q (w 0x2e841b48e371bf1 0x23944c68a3f0f1e 0x6620c7c76d0eea 0x197c076860119be) (w 0x168c001800100d6 0x63c70b8c610312 0x29a410682ed0a6a 0x20240fb8a0910ae))) (q (q (w 0x171c0e4885310c2 0x315c42980f910c6 0x1b4c364848709b2 0x138c42d88230d4e) (w 0xf9c2e380891bbe 0x6632885110c6 0x32542f98f371295 0x1d6c493890511ee)) (q (w 0x142c12e82570eba 0x377c271891d1a7a 0x1faa0c4c3e70b8e 0x216c0c484990002) (w 0x224632885110c6 0x40a188588003 0x1e5459b8e588113 0x3e46f74143888e)))) (q (q (q (w 0x6f40a1880b0c0e 0x442c85850c3a 0x2260448c5710a6 0x33c407b80f118e1) (w 0x21640448e56831f 0xce40cc40018002 0x11640b7844d01ce 0x21dc4e44089880a)) (q (w 0xf9c04484d91276 0x7de22c840500e6 0x315c4298001106e 0x1b2600580de8d4f) (w 0x21423cacffb1981 0x21b467f46a78d4e 0x24761f38c5e90ef 0x29a452a902117ad))) (q (q (w 0x1a9c42b806d10b6 0x27146ab88570b4e 0x1d7c2e285cd124e 0x142c69e8aaf0eba) (w 0xf9c000883710c6 0x1b6000883704c2 0x1e5c3598a61106d 0x20dc1f38ddd155f)) (q (w 0x19c1a54c258002 0x19e1f38ab917ae 0x1d8428486670619 0xd2e391814d0e12) (w 0x29a4371871500cd 0x215c42d8489092a 0x17346ab834b0d4e 0x218c0368c250b8a))))) (q (q (q (q (w 0x9841f3855d18ae 0x21da033c001106e 0x19c4318837155e 0x36bc2b340018002) (w 0x162c31040678a6a 0x19cc2098cd508b6 0x72429e855d10c2 0x1e22036c00110aa)) (q (w 0x2d241a5c0fb01e6 0x1de422e88531a2e 0x21540e4806d10a2 0x1b629e88610002) (w 0x20e40d780d31ff5 0x116c3398b491a2e 0x19cc22d8cc2835f 0x20dc000885510c2))) (q (q (w 0x37041e0406d80da 0x335422e84c31f6a 0x218c29e806d10a6 0x442a88610ce6) (w 0x159e1328d6880db 0x2ad4293898f0fa2 0x117426183c109b2 0x19cc431885319aa)) (q (w 0x1a9e000885510c2 0x3ea243bc4f70a55 0x1a9c22d86210b0e 0x2154339806d10ae) (w 0x3ea2036c8610002 0x214c22d86210b0a 0x19cc0368859034e 0x6430800110aa)))) (q (q (q (w 0x28c2036c4a5188d 0x98443186a78c56 0x442b8aaf8b4a 0x2ad46618836956b) (w 0xf646da87d0956b 0x1e4c6ee8dd509ee 0x21b4130830f0e0a 0x18842c3883710c6)) (q (w 0x3bf255acab51b66 0x186c2aa4c258e3a 0x3d946388b47033a 0x23f479f8605069e) (w 0x247ec44f08a6 0x20dc1308859158e 0x14bc23388fc958f 0x246473680f91ba6))) (q (q (w 0x168c2d583d910ae 0x17a42f68eab1192 0x216c40487c70f26 0x116c21780010a02) (w 0x2b1c41b826110da 0x37a415e48fd82c2 0x114c0ad8609079e 0x58417c80f9089e)) (q (w 0x315c47e8e9698af 0x23f642c845b0002 0x16ac48c84931765 0x23b43c985e91192) (w 0x1fac18787010e0a 0x4280885b11fa 0x20dc130886d085e 0x121c6f348fd958e)))))) (q (q (q (q (q (w 0x2e941078d7c958f 0x1c4294c578b52 0x1e42d845b08ba 0x26343b886251221) (w 0x189629a87b10f6e 0x241452c81ef10ad 0x2b143ae875b11da 0xda262fc0010c56)) (q (w 0x215c191836980d6 0xefc4e281ef10d6 0x1d6c3af88eb120a 0x126c1f3862b10b6) (w 0x7be0008c5f0916 0x14122e9c4970ba5 0x21424edc49713b6 0x13643b38089186a))) (q (q (w 0x1cc2b9893b0d66 0x29a453340898002 0xf9c2f34c358672 0x2261f3808898bf) (w 0x3cfa632c11102b1 0x3c9c79f4c718222 0x325e46a850a990f 0x163c2138d851ea9)) (q (w 0x2c8c64384b50652 0x283a65bc457080a 0x3e422a4cc1934a 0x1ac032873a999b) (w 0x33a607c844e99bf 0x20da67fc4050899 0x116467f4d178366 0x3486469894a99ff)))) (q (q (q (w 0x171c4c689050b21 0x103e2078d1e8b23 0x13f479f4d2f894a 0xfe46664d3b89f6) (w 0x182415884549aaf 0x113419c85629afb 0x2fa226c3f90bee 0xc6c53e40bf8212)) (q (w 0x29f617e86ea8213 0x1412096c15f0259 0x2326d3c4e307b6 0x160c741408d844a) (w 0xd4c22842258a72 0x9fc07982b89b5f 0xce426c89c89b6b 0x1e3a6e0c451089e))) (q (q (w 0x315442b4d939b26 0x22441b85870b0a 0x33fc19c8a290002 0x2ad442a816f01ce) (w 0x43158b188113 0x142460c876098ab 0x20dc42b83e700e6 0x315442c85851b66)) (q (w 0x2ad442a808909b2 0x13dc33b40899452 0x2ad6000863d0112 0x335c19a80c106f5) (w 0x25ea62ac4051b0a 0x5bc6918c550746 0x2c8c55a81751b76 0x19dc2028809196e))))) (q (q (q (q (w 0xe8e000863d0112 0x215a4bdcb0f1221 0x23f419c897b0f5a 0x22433b840502ea) (w 0x216443680010c7a 0x239453141758746 0x10943e188570632 0x13d42878e3d190e)) (q (w 0x21640ba84d909e2 0x18f420286770746 0x389a044c0890002 0x304189417581b2) (w 0xe8e67f8dbb02de 0x21540448feb10bd 0x23f63158a588a1f 0x143e202850f084d))) (q (q (w 0x217c3d28b7110c1 0x143c24384050112 0x33a2287c405084e 0x1ea4495850709b2) (w 0x121c26088550c1e 0x1e96044885f080a 0x35dc0af805316bd 0x39da4bdc50f02ea)) (q (w 0x25ec06f80130712 0x1ea451f8c7b0fa2 0xc641cd83a70c1e 0x202442a84251b0a) (w 0x143c044885f080a 0x1e1a1c4c7a506f2 0x202401d80df0026 0x143c212811b06f2)))) (q (q (q (w 0x143e20283890f4a 0x1cd43e8898f1acd 0xe2430787ab0d66 0x217c28787eb06fa) (w 0x31b442f43898112 0xe261c480e70112 0x1b22287c4bd1575 0x39c37246c98026)) (q (w 0x34ec044885f18da 0x101466640898712 0xd8419c8ccc8713 0x185c3d48a3f080a) (w 0x1b96044845910be 0x1424668885b0a81 0x1eac384885b1b9a 0x217c30b87a91256))) (q (q (w 0x22422b885508b2 0xd1e25e83468f4b 0x25c05683c30711 0x57c03083471e7e) (w 0x1e943f580710fa2 0x1e241a7838892f7 0x57c04b8155021a 0x1c43e8807f0696)) (q (w 0x3cfc25e8c728697 0x1b9418c897b0696 0x5521a5c7a50fd6 0x3dc048834f18e2) (w 0x57c1a581750712 0x1e943f580710fa2 0x185c3d586b3020a 0xf9c044845910be)))))))) (q (q (q (q (q (q (q (w 0x5d6044845710aa 0xd2e04484591051 0x349c1c4ccd10a81 0x216c30b87ab0e12) (w 0x116442f845710aa 0x5d60ba838b0112 0x2152372c0910161 0x1424044845707ce)) (q (w 0x21540ba84d90696 0x31ca044c08908ae 0x22443141758662 0x36141d18cd68697) (w 0x14a23d2c40508b2 0x18ac513482982ca 0x2ad612585dc92f7 0x2aee2e38d930bd1))) (q (q (w 0x2c8e01b83a70665 0x249c42b85a518cd 0x16946bd4c5591ca 0x319e4728927063e) (w 0x17a411b83dd1295 0x8de1308b071df6 0x31c63fd83970dd9 0x19ac321864509ce)) (q (w 0x24143de8e3f19e6 0x31ee31586ef0d2a 0x304016804f0e95 0x20ae270882a990f) (w 0x32de168821b1e8d 0x17141bf4d2383ce 0xdfe1308ddd03a6 0x323a69dc43f0201)))) (q (q (q (w 0x114c30483391106 0x12a6c9c0f9089e 0x23ac21e84370bee 0xdb42564dbb931a) (w 0xaac345436d8966 0xaf2256c2770536 0x70c2c484b38496 0x14e470d857a9b93)) (q (w 0xa6a6f1c40d0026 0x379e13b82d1054e 0x24bc46c829112e9 0x1024300800d0a72) (w 0x15e2065c0cb081a 0x31c0658de71bc6 0x3cc57240cb8a72 0x15ec2bc82bd079a))) (q (q (w 0x32c30582d90026 0x2b82497c53904ee 0x35406088d9052a 0xb5c16c892f095a) (w 0x14e4065860b05b6 0x1b442440cb84ee 0x2b82036c8850ffa 0x1554113829f01aa)) (q (w 0x14e40e1820b0336 0x12b6065801904ee 0x304497cab50579 0x15e42bd83cd04ee) (w 0xa7a1e6c539095a 0x12b60cd8555044e 0x12b410580ef1b91 0x14e400c80cb079a))))) (q (q (q (q (w 0x37242ee401984ee 0x15e4065c05b06a2 0x14e413b81c50af6 0x1d2c0c18764879b) (w 0x23321e6c019079a 0x16223a5c889013a 0xa7c4e881c31dea 0xf34005819f15c2)) (q (w 0x82a1e6c2770a72 0x12b414f85c305c6 0x155c2aa8ae1065e 0x5cc0e28313033e) (w 0x14e42bc85770b12 0x12b20b9c01904ee 0x9dc29c819b15c2 0x14e40e28f8a895b))) (q (q (w 0x1364648497582e6 0xe041244de3890e 0x6429c89750626 0x155419785c292eb) (w 0x14e44ba819f0aae 0x37221e6c4ad079a 0xf340e185d919ca 0x540b982770a72)) (q (w 0x155c0dc831082e7 0x714189819f079b 0x6429c85790aee 0x724bac1731c3a) (w 0xf361e68ce5833e 0xf340e280cb0af5 0x387400c82770a72 0xf32065c97502e6)))) (q (q (q (w 0x36420b9c5390032 0x540b943cd80e6 0x25d61a98f2a82e7 0xa7c2aa82e30b85) (w 0xc4401d8c79065e 0x67c2a54d918a72 0x12b41058d910aae 0x9dc2bd8fcd0386)) (q (w 0x32c4ba81730032 0x19442e14d918a72 0xa7c008840b0c16 0x155c2aa8ae1065e) (w 0x9dc2568313033e 0x14e44ba81730032 0x660658d91069a 0x3c0b88af31b7d))) (q (q (w 0x32c4ba81730032 0x16dc31d400f8a72 0x156200cc37d05b2 0xa5402340cb9686) (w 0x5ce2058a1082e3 0x67c008832f204d 0x19b473f8728895b 0xf741e6884d19be)) (q (w 0x1e84493836506c2 0x1ea451f879f120a 0x98481846518c2e 0x2dc18c86511092) (w 0x16dc17c86290196 0x6c15e860b0716 0x12b42a580f3081a 0x160413b853902e6)))))) (q (q (q (q (q (w 0x15c419c80150b06 0x1641a68353001e 0x44c31d40cb885e 0x1034068868b0c16) (w 0x44e13b853901e6 0xa7c1738f65191d 0x44c189819f01ae 0x3c2b8801504ee)) (q (w 0x232a089c37d06a6 0x168c636806d80da 0xc4c0cf832f0ab2 0x14e415e80e701e6) (w 0x542c1858104ee 0x44c1a9800f0ae2 0x16ec7b241138196 0x1562345c113002a))) (q (q (w 0x182a508c19f065e 0x28442a5840d1a4a 0xd4c13b85390d16 0x44e08980cb06fa) (w 0xec345cdd70ab1 0x275c0cf8b97149a 0x5413b85391b6a 0x313a508c00f0ae2)) (q (w 0x2a4a579c16310ca 0x2bcc29683d915aa 0x113c23282f90cea 0x11e423e8c8f0552) (w 0x156420583190c16 0x9dc29c819f0022 0x15c419c85830b02 0x44c508834d001e)))) (q (q (q (w 0x5c42ac447d8196 0x152c199840d0eb2 0xd4c13b853908fa 0x5c606581131422) (w 0x249c3288f190839 0x185c3d48a3f0f42 0x1fa4252864088fb 0x344452746419096)) (q (w 0x28fc3d586b308fa 0x23b432086170f52 0xbe431486170f42 0x34415e860b00da) (w 0x9dc05b80f3081a 0x190223ec42f00b2 0x18a43d088ed1882 0x102c036860b0c2e))) (q (q (w 0x11f4189801101ae 0x168c2a68dd7053e 0x9dc29c811302e2 0xce400a85830b02) (w 0xd341a9800f0ae2 0x9844c3406d8196 0x9dc07982bd05f2 0x12b441788868197)) (q (w 0x1c2c37085d708ce 0x76c1f183dd0e1a 0x168c5838a4f0bd2 0x1b7c4768a3f0f26) (w 0x1e843d487a70ab2 0xf3430b83190f56 0x14e42ae853d04c2 0x32c189819f003e))))) (q (q (q (q (w 0x164036883b110a 0x16042178353069a 0x15c419c80150b06 0x100421d406d801e) (w 0x1c3438986e11e02 0xa40ed83e307ba 0x23ac51f8ed3149e 0x1eac3cf87a90dbe)) (q (w 0xce413083cd0c2e 0x20ec44288791102 0x3c2c185810a7a 0x310441e40cb80da) (w 0x1a2a089ca93013a 0x44a0b8c29105d6 0x1b400785830b02 0x13cc720406d8196))) (q (q (w 0x3bc18940cb8222 0x3d9415e805b0227 0xf3613b819f0336 0x10b40ac816308c5) (w 0x1e6c0b886570232 0x9b407783130662 0xde41c183cf049e 0xa4416e805b15ca)) (q (w 0xc0c15a82bd0526 0x160413b85390406 0x15c4036856d0b06 0x44a08cc00f002a) (w 0x16c57283790f36 0x9dc15a82bd0526 0x4644e8857100da 0x21220b8c00f002a)))) (q (q (q (w 0x2122127c9872062 0xc64127826110ca 0x82c0cd82270ab2 0x4640b882f905a2) (w 0xce42c185810a72 0xaf208cc00f002a 0x21940b8c2f914d6 0x212430b87ab0d66)) (q (w 0x160c2c0827704c2 0xc32127c00f0ae2 0x1c24359827702e2 0x3c2b886170f56) (w 0x15c41e64171849e 0x26ba127c00f002a 0x93c14f80dd1e42 0x4640b8884900e6))) (q (q (w 0x1b42c1858104ee 0xea40084119801e 0x5c60ba865508f2 0xcac00c83cd0ab1) (w 0x3cc70682bd0eb2 0x338c30581710626 0x4641a9834d080a 0x9dc29c857100da)) (q (w 0x18ea00cc00f002a 0x1014195842b099a 0x13f400d406d8906 0x29bc22a848300da) (w 0x182c00c80f31c1a 0x1b629c8277080a 0xa7c32783a91bad 0x4660ba819f0caa))))))) (q (q (q (q (q (q (w 0x15fc15e83d11569 0x5c607d81c508aa 0x1b208cc0dd0231 0x5c408c854b01aa) (w 0x9dc29c84050c16 0xba414f406d8032 0x70c25941198336 0x5413b820b1d8e)) (q (w 0x46431d41718032 0x3834537848302e2 0x14e451b80d504ee 0x82c5cc8ec6849f) (w 0x3bc127426d85ae 0x18ec1c185dc849f 0xc440e2857f05bb 0xb9c11386810caa))) (q (q (w 0x7e40fe819b053e 0x6400a82770a72 0x3d41884313849e 0x33bc1be842b0f36) (w 0x93c00a81710c76 0xc4629c82770c16 0xaf40cf80f50701 0xb5c16c85dd053e)) (q (w 0x542bf83110406 0x9dc305824f0032 0x339414f43118a72 0x15bc0e28ec705ae) (w 0x6400783130622 0x14e413b860b049e 0x3274266842a8623 0x3b1c10585d91d96)))) (q (q (q (w 0x18d431b81190092 0x1b400c80150622 0xc4629c82770c16 0x82c7f285d90f81) (w 0x18dc08c89a11d8e 0x5413b85390c6a 0x160403688950032 0x1e6c5434119801e)) (q (w 0x3b1c2b7863b06fa 0xe0600785810032 0xe0416b8aa9053d 0x160418881190626) (w 0x9dc305824f001e 0x9b414d41198a72 0x14e430581190282 0x46600c801504ee))) (q (q (w 0x118c0a281611d61 0x5ac267839f085a 0x51617a86751bae 0x5142568fe52025) (w 0x3b2c00a82910ab2 0x67c6c54145880e 0x2e642ec8145053e 0x14e476381710416)) (q (w 0x3c00a858104ee 0x464127806d0032 0x1c0c5748a60828b 0xa462c18a9284db) (w 0x212a16bc00f0b02 0x97417f431194c2 0xc3c432831384ae 0x168c188882f186e))))) (q (q (q (q (w 0xcac16485390ab2 0x23b43d586b30e12 0xe0602486170f42 0xe041e6ca351079) (w 0xfc03082bd0352 0x1b42c1819f0756 0x195430b87ab0dbe 0x93c13b87a3062a)) (q (w 0xcac29c80150232 0x66c70a4381801e 0x640e28be88877 0x10ec0a2820306f2) (w 0xe1a231c5390656 0x3d9401f838100c2 0x67c32a83ab05ae 0x4640a28463062a))) (q (q (w 0xcac21d824f002a 0x80c2ee403f8a72 0x46407a81708233 0x3741bd81c50afe) (w 0x93c00c8015007e 0x14e4195843b06f2 0x1eac3598310807f 0x46630b8fff1afe)) (q (w 0x7cc36681b50799 0x12441e8f0900e6 0x19ac2cc86310232 0x1e4c7ff8d7f1dee) (w 0x1e7c3d386df120a 0x26ba08cc6170f56 0x1cc13b864d0552 0x16042c1884904c2)))) (q (q (q (w 0x25e433541b5801e 0x6d446581f38c56 0x46442488cd04c2 0x14f417c8ab5075e) (w 0x171402085830aba 0x6429c81c50afe 0x1e8c007858100da 0xb8c0a2406d84ee)) (q (w 0x19543cd829f0b72 0x1b400e80dd033e 0x93c13b8539007e 0x1b607d8b8a807f) (w 0x182c16d84830c75 0x2572023c40d008e 0x15fa08cc26104ee 0xb9c0b84145925e))) (q (q (w 0x14e402341b585c2 0x129468f404784ee 0x160c0da87e9049f 0x360415e41b5801e) (w 0x740e2884d0afe 0x14e40da829f033e 0x11c425801904ee 0x3c04e8583107a)) (q (w 0x1e7c493890501f2 0x310441e860f0f42 0x11e0078583013a 0xfc0238c411075) (w 0x462023c00f0b06 0x185c3d586df0e12 0xbe46bf884c8233 0x7142bf82bd0b8a)))))) (q (q (q (q (q (w 0x249c12787e91a96 0x20ec425860f0f42 0x6413b85390232 0x11c0078583007e) (w 0x46607c883c808f 0x39c637883b013a 0xfc0078583008e 0x5e414a8ca0808f)) (q (w 0x35c00e41b584ee 0x11c148424f81a2 0x26ba023c00f0b02 0x60c41e429180e6) (w 0x3e467082959076 0x11c01f800f0b06 0x310414a42a985ae 0xba45e0843a85b7))) (q (q (w 0x144c27a81710036 0x182c22a84650c6e 0xb6c0b9840d164e 0x6401f82d70552) (w 0x11c00785810b06 0x5120b8c53904ee 0x5cc256801d038a 0xfc16b82a905b6)) (q (w 0x11c00785830032 0x5160b8853904ee 0xb8632d851b0cbd 0x274417085b91ec9) (w 0x9dc2b785d9057a 0x114c22a8601002a 0xaa416d814509ea 0x160c00c803f008e)))) (q (q (q (w 0x2ba171c2d7001e 0x1f3a173c09707de 0xb41738c5d0e6a 0x16e414f826b0066) (w 0x274400e82e1033e 0x15fc0d481c3038a 0x1eac35986df05c6 0x115422986010c2e)) (q (w 0xaa416d801509ea 0x160c00c803f05ae 0x14e413b8047001e 0xa7a170c14502e2) (w 0x7426b819f049e 0x70c0e289d10d6a 0x11945f88c310afe 0x5141bc82e10cf2))) (q (q (w 0xaa416d8173002a 0x160c00c803f05ae 0x9dc023800f0b02 0x1bca007c1710a72) (w 0x3b2c2a940199b3e 0x217c04e8852807f 0x60c44a404790a2 0x133c3644145910a)) (q (w 0x5c63048f4d084a 0xaa61d583a71a89 0xb5e15e8ed50575 0xb6e25a84c112a5) (w 0xb8662980630e75 0x1b0c33d83ff1d19 0x1062171c06500d6 0x215c1718d190bee))))) (q (q (q (q (w 0x1ac41b8e5b14d2 0x14e41bf431180e6 0x2eb419c856110b2 0x1cc0e483671bba) (w 0xc562ef8261160e 0x82a1bdc3291c91 0x83404a865f05aa 0x1e140ad815716a6)) (q (w 0x13dc0b180f91fc2 0x21542d183e307ba 0x2dfc2f485ed0fa2 0x261c17c86651baa) (w 0x1e4c31886291012 0x18ac43086150f4e 0xf742da85e685ab 0x3c3c20a436b86d6))) (q (q (w 0xdac4a5831b07c6 0x97412b88371eee 0x18ac31882d504c2 0x249c42d85f30c66) (w 0x18543d387930f42 0xb5642b808910a2 0xdae2ca83bf0dd9 0x400c50783911271)) (q (w 0x1ea451f87a111da 0x10041b543818c1e 0x1ba47218cf3086e 0x10621b5c90511d6) (w 0x13043e0438792b2 0x85c03e4391896a 0x85e27b873680fb 0x34b21d5c1631fc1)))) (q (q (q (w 0x19cc63a443b8ce6 0x11e606e8b8888c7 0x242a23ec40b0b1d 0x19cc41c448388ba) (w 0x12ce203850e895b 0x37da26bc4bb1791 0x164c2da450f87de 0x15361a689d48a37)) (q (w 0x2bfa2b6c15f14c9 0xcec378456f8a72 0x97e12f8fa68b1f 0x332a2dac0151f35) (w 0x8a40ec45d780e6 0x3c7c1bb45d982d6 0x4400e46419e02 0x193e088810d0c9b))) (q (q (w 0x2cba328c1f91729 0x139c272882f1f3e 0x24143d088ed0c56 0x11a432246558f3e) (w 0xfc463f46578c5a 0x324a332c531104a 0x371233dc01301e6 0x40dc5ac468181a6)) (q (w 0xfc47a1468b89ee 0x2d746cc85310d6b 0x23fa361c16508b6 0x20946ff855f09ae) (w 0x21fc22e868101b2 0x19cc361888f0306 0x21fa2afc1650996 0x143a361c1830092))))))))) (q (q (q (q (q (q (q (q (w 0x594265853116ba 0x5942878ee68de3 0x1b0c447887f0996 0x143e361888f13d6) (w 0x1bce0c189eb111d 0xeb235ac3ef0d69 0x105445483190b6e 0x18c42e6874f14aa)) (q (w 0x22d4336866f11c6 0x2b9a20ac38b0c7a 0x59426586f30d6a 0x223a379c183111e) (w 0x1da2385c18309ee 0xeb406180910076 0x16f40ab815b1e3a 0xbe409680f903f2))) (q (q (w 0x223c08d8821082a 0x179a20ac0850306 0x95c12e8ef70a36 0xf7446485cd063e) (w 0x11bc48c451b9e7a 0x1e4c38584150a36 0x1e9c4938905147e 0x22f43d0879f0f52)) (q (w 0x18f428088b50c2e 0x22e40b2838b0996 0x60c44786f308b6 0x146e66f8a9c882b) (w 0x56c1eb824b0bb5 0x56a2edc0f7069e 0x40409f80e7196e 0xac0568061005a)))) (q (q (q (w 0x434720470b80fe 0x1c2c3b480f10e1b 0x1eac35980970bb6 0x10547a184f50c2a) (w 0x59426588210d6a 0x223c379845b1172 0x60c44789eb0306 0xfbc27a8528882b)) (q (w 0x19cc28788b88d6b 0x105443f84570de2 0x15442af89008a1f 0x12445c867308ba) (w 0x105443f850f111e 0x9e429544158996 0x19cc22e84cb104a 0x60c43f86c31172))) (q (q (w 0x4bc2314279911e 0x201c13c8fb5095a 0x1b0c45c845d0ce6 0x3e8c447818310fe) (w 0x22e422e84cb0ce6 0x223c0c1887f0d86 0x132c0b0887684f3 0x157e22d86730a1f)) (q (w 0x307c3ee427984f2 0x9e613c88b9082a 0x178a20ac3b71d15 0x326451145e38726) (w 0x7f4101826a8de7 0x212c024883a8407 0xd9c0ed83648e17 0x1cde04e88ca83b7))))) (q (q (q (q (w 0x14ba3acc3370759 0x38ca3b4c52b073a 0x6ca3cdc3fb1242 0x221c42588079186) (w 0x11740d988869043 0x225c42588c31c3e 0xf047808d068367 0x28fc3c687c71966)) (q (w 0x171c3c0898d0efe 0x22c446188cf1b12 0x16142c388bb067e 0x6ce44b884b0366) (w 0x19aa410c821112d 0x1cb42248ef714fa 0x1e043bf87470f8e 0x8342c388b11b8e))) (q (q (w 0xf042738a091c3e 0x230c19f8b0b0f1a 0x233c2e388971062 0x208422e8dd91176) (w 0x330a0d9c1b31096 0x2086425882108ba 0x1d4458289ef10c1 0x376445d80f501de)) (q (w 0x6cc073884b08ba 0x52444341b3912e 0x208442588c30366 0x6ce10b8149912e) (w 0x1d4622d83391891 0xf740328bd51d19 0x32cc55c83650b4e 0x249c4728a3f1d6a)))) (q (q (q (w 0x2086488877b0f02 0x2e840d480f91325 0xfe47468733131a 0x221c5e888210ea2) (w 0x22c446785c70366 0x22ec46186270b0e 0x212c0a4845b1bb2 0x30820a4c84b0586)) (q (w 0x23e42b941b3984a 0x3fe23a8c3fb1c66 0x2b4a1b1c3fb06c6 0x35744b7873d0bf2) (w 0x3a6c0a448218302 0x20c610b88968293 0x92241cc2c113f5 0x3e144b4487795ca))) (q (q (w 0x44425c848491c7 0x55423b84d491f3 0x1d9c41544d5827a 0x1cda415c6a90d66) (w 0x32bc39e49018292 0x10bc552490b9e02 0xc7c47149218826 0x212c458818107f6)) (q (w 0x19dc4908000925f 0x22ea490c7371202 0x24bc2c089399d5e 0x240445288cf1242) (w 0x2c6c45847378e6e 0xcfc0d48c191176 0x68c4dd86af0672 0x229439b8261020a)))))) (q (q (q (q (q (w 0x201c42580731202 0xff41ff8e868e6f 0xae2403c41d082e 0x1bb42a0490184ee) (w 0xe3c1fe874e9243 0x209c78182368e9f 0x1e3c51f831f0b4a 0x3bb43b987b911ca)) (q (w 0x2caa11bc77512fa 0xfec1bb84171216 0x30a23b9c4db09be 0xfec08489270eba) (w 0x214a084c85110a6 0x33623bac8511206 0x1dd4493875d0ee6 0x214466a87370212))) (q (q (w 0x412084c85310b6 0x33ea3b9c0ff2016 0x137c26d837717d6 0x1fec7b747759dfe) (w 0x24144768a3d1662 0x1bb42a086ff0e02 0x240e24984a70c56 0x24142d98e4319e5)) (q (w 0xbf417d88ed14da 0x3aac4ce878f0f1a 0x3c0a485c3fb0c56 0x217a497c2fb1c8a) (w 0x21424acc0011882 0x2abc4ac434b8696 0x14cc11b854292b3 0x6a419c85c50afe)))) (q (q (q (w 0x2c1c7788a671d56 0x169436b871b0f1e 0x8de633807304c2 0x42620984970211) (w 0x150e2e581ad0ac9 0x10b21a5c4970695 0x3b7c42b45cb865a 0x395c2c3885910d2)) (q (w 0xc324aec0011c3e 0x20dc130826d84da 0x2576431845d12ba 0x1e4c33583150c85) (w 0x241447689c50db2 0x1bfc38087030e0a 0x43158261060e 0x2c747e58546862b))) (q (q (w 0x74c76981a902f2 0x25a603989c50db2 0x345c4ae831510c5 0xc5642d895d10a2) (w 0x44348edf10c5 0x216400387ad10ae 0x215a003c0071cae 0x1c41b895917c6)) (q (w 0x13945978d3092b3 0xbf417d8add0782 0xc54431895d8c56 0x20dc130895910b2) (w 0x218a003c001000e 0x1e4ac800710da 0x3ea218ac16116b5 0x1c429845b0f5a))))) (q (q (q (q (w 0x2ae462a871a92b3 0xf644c78b250672 0x215c27b81630a52 0x219c3e88b4f090e) (w 0x422d895910ae 0x214c431808910a2 0x36cc42c4007800e 0x21541a5800090cf)) (q (w 0x19dc661434b800e 0x1c000863d12b3 0x806100867092df 0x3e422883f919d5) (w 0x13641a5800710aa 0x25e6431808910a2 0x215c58a867710cd 0x218c31580070c7a))) (q (q (w 0x14f461a48678002 0x1d7c48289c510ce 0x1c42a8cd90eb6 0x25e426c896f106e) (w 0x4431808910a2 0x17c42998a8890cf 0x1bcc65e8a8e92f3 0x20dc1a5807307ce)) (q (w 0x1c42a886712de 0x1c55888548de7 0x30f43b3486780e6 0x1c42a835b0a16) (w 0x68c42a486790ce 0xd6c1bf4987800e 0x18144c3833910d2 0x1abc3c98ab7084a)))) (q (q (q (w 0xc644338487020a 0x1cc000810910a2 0x1c42a86f310a6 0x4244ac88368213) (w 0x42600380010c7a 0x98477d8c1d0e45 0xf9c084896f106e 0x16ca084c00710aa)) (q (w 0x27621bfc25919ce 0x285a2d9c75d0be6 0x1c42a84e103de 0x1bce42981ef90c6) (w 0xd2c000876f10a1 0x1c42a810908b2 0x3a747e388368edf 0x18f43b788570cee))) (q (q (w 0x1bcc000800710aa 0x215c3b786f290cf 0x136c2008a0c8de7 0x21a62eb875a8edf) (w 0xaba4acc5030331 0x1bcc003863d0b0e 0x3cc2a540018002 0x45598836855f)) (q (w 0x214c1a5800710aa 0x249c403400183de 0xd0c19e8a230eba 0x11641a588510002) (w 0x219c42c81ef10a6 0x424003885510b6 0x314c0318c9a8003 0x184c3d586b310b6))))))) (q (q (q (q (q (q (w 0x1e82003c00110be 0x442f860f157e 0x3bdc4a541098c56 0x171411683811c7e) (w 0x215c72d8f751ec2 0x18ac42d8a3d0212 0xefc48287a111da 0x69c430860f0f3e)) (q (w 0x426000885f10c6 0x42441b800710c5 0x9fc68e8788800f 0x160c1128d6d0486) (w 0x6f429c8e5b1eea 0x58c059410981f2 0xf641f3806110aa 0x2ae45cf8dfb049a))) (q (q (w 0x214419c834d166e 0x349a0f7c8630112 0x22442a846506ea 0x3a32112c00110be) (w 0x7bc11284f71aae 0x2e1c3e887a1124e 0x214430a87a9147e 0x218c00388530112)) (q (w 0x33320f7c00110be 0x2e7a121c57f0c0a 0x13dc12183390622 0x1e844728927037a) (w 0x18543d48a3f10ae 0x442f808910a2 0x215464082248487 0x215c53481ef0486)))) (q (q (q (w 0x18543d48a3f0212 0x1c429808910a2 0x3f74000885f10c6 0x3462003c00110be) (w 0x3a3403582e30bee 0x1147304109820a 0x37543e840459742 0x215c0e6856c83df)) (q (w 0xce460f8ab90fa2 0x1fac22784530c02 0x349c243849909b2 0x14041f38f4508ca) (w 0x184c3d48a3f1012 0x104c42f804701f2 0xd7444141cd8002 0xbe45ba8419057a))) (q (q (w 0x1e8449382d511ee 0x18241fc886d131a 0x2414209804701f2 0x216430988630f3e) (w 0x896000885f000e 0xbe40ad83ab1d79 0x90e0b183390b22 0x315c29a8bdf0089)) (q (w 0x2394359885b044a 0x3bdc620898d0f42 0x37543e88243199a 0x3e43d3879310da) (w 0x1e7c482885509ee 0x1c2443081cd10c6 0x11c42c86130f56 0x4209885f000e))))) (q (q (q (q (w 0x215c56c8978808b 0x15a45d08565082a 0x6a416381df03ae 0xbe417e82bd056e) (w 0x18ac74b8ef7147a 0x1e84476885b10da 0x184c3cf8905131a 0x1c02380f910b2)) (q (w 0x114000841310be 0x7ba0e6c8630c12 0x115466888550486 0x136451e88c50ff6) (w 0x21b471e862b1d2e 0x3e402281cd10c6 0x23b44828793008e 0x184c3d0879f0f4e))) (q (q (w 0x1c42c885b0826 0x16ba022c00110be 0xf043cf865505f6 0x3f3c43088530c1e) (w 0x442f88510112 0x218c003804510b2 0x1e7a9865e8003 0x21c2022c21116fd)) (q (w 0x249c55c8e8d0672 0x11e3d48a3f0f42 0x7fa044c2510055 0x35464141cd879e) (w 0x11f4218801683af 0x7fe24c888683df 0x124112c09d10f9 0x101c16980ce8487)))) (q (q (q (w 0x24463f820b0e62 0x20740a98097012a 0xb4e07a8730819f 0x184c45742d59472) (w 0x4c416a80ce85c7 0x4a40af808300fe 0x13e463f40cf810a 0x3dc68a412989e6)) (q (w 0x13f427d8c7e8623 0x20747b280ce8687 0x2a41eb40cf8106 0x914125805f0153) (w 0x3dc00b815b069e 0x1a3c09d87310222 0x254067807f02be 0x5521a5c0850686))) (q (q (w 0xd0c1a5812b0622 0x25403f808502be 0x4ac16a81548623 0xd2e03f82d48257) (w 0x2ca054c0530151 0x8fc054805f0786 0xd2c0ad82450496 0x4ec3988111002e)) (q (w 0x2140af812b0d1e 0x17e04a80cf00fe 0x57c11f82d50479 0x12f452040a980fe) (w 0x29c0288b688257 0x29c05480b2814f 0xf440948311012a 0x33c0958c7f078a)))))) (q (q (q (q (q (w 0x17e02f808502be 0x1fc02f8a390e61 0x29e40e8f6480bf 0x29c054c2d502a5) (w 0x207402f820b021e 0x31fc04b807f0106 0x2140af80cf0256 0x4940af80a880bf)) (q (w 0x17c06987310122 0x20c40e8f6500fe 0x39c4cb82e280bf 0x43af89811236) (w 0x20747b28a9b19b2 0x125c1fd84d90106 0xd0c44681831162 0x21f404281291136))) (q (q (w 0x4d448b405f80be 0x1cc431c81150502 0x2540488c7f0416 0x214041881d012e) (w 0xb4a053c05f00fe 0x29c0ac815b021a 0x3d9402f807f02be 0x22c202fc81d0106)) (q (w 0x12fc053c89b1536 0xb4416c813d11f2 0x17c0af881d0416 0x29a054c151012a) (w 0x34400084bf16aa 0x252a067c0d310fa 0x236c33583bd1ede 0x139c4c588dc822b)))) (q (q (q (w 0x22bc6d2888d0b42 0x1d0c18380290c26 0x1f1438489991302 0x17ec08a87cb0f86) (w 0x226c4558e470512 0xa3454a84a11536 0x22cc45886291c5e 0x83406789951fce)) (q (w 0x43463f84670152 0x31c0a8809705f2 0x34400080d310fa 0x82c11387588153) (w 0x2d541f8813d05a2 0x45654d8000819f 0x45445882e517cd 0x21f405480cf1136))) (q (q (w 0x57c40e80d301a2 0x25404b810d00be 0x2414747888c8153 0x2ecc13f87b117f2) (w 0x2a6c43e40cf85f2 0x22ca092c89b099e 0x2d54458889b019e 0x4dc09c82e5090e)) (q (w 0x207404b80950152 0x2a6086805f02be 0x2c41ce83c518fd 0x4dc09c8cb708ee) (w 0x60c44640cf903a 0x17c094834309aa 0x4ae43e815f02aa 0x134c44d81151161))))) (q (q (q (q (w 0x33c099812b0992 0x21f40af805f02aa 0x226c1f88128822b 0x2c403083d91946) (w 0x45409e8cb70156 0x136406780d301a2 0x57c40e80a902aa 0x2a6077810d00be)) (q (w 0x11dc5aa812518fd 0x2a9c000809702ae 0x54c04a82e51162 0x33e40e815f021a) (w 0x1bb43fd817b070d 0x10dc74a88db1e4a 0x4561fd88eb120a 0x1ccc3218b770831))) (q (q (w 0xb0c42081150f62 0x2a54457848f056e 0xfc41fd809d0c56 0x4a444688b30716) (w 0x21f454d889b09ee 0x33c09c80d3018a 0x2a9c17280011162 0x55c0a984d9012a)) (q (w 0x57c40e88ab01de 0x2a408680b700be 0x2d5426980a6818b 0x34c04b8c7f10fa) (w 0x55c0a984770002 0x32409e8909026e 0x57c08680a9018a 0xf9c4ed40a780be)))) (q (q (q (w 0x2a6459862b09b2 0xeb407182290b7d 0x2a444d84c907e2 0x29c02f815f066e) (w 0x2a631e82830826 0x2a8449385df1f2d 0x22346558497082e 0x2a409483431136)) (q (w 0x316459862b09b2 0x226c44684971589 0x24ac05481290686 0x2a645980c50f92) (w 0x8b4062ce990009 0x1c2434a80e31e3a 0x106419085090ece 0x10440e88ab060a))) (q (q (w 0xf9c269841309b2 0x223427b889b0686 0xa0c05488b10306 0x2662054c0a70e62) (w 0x1d6c4828d5b1d0e 0x22ac1f385090eba 0xff445984d90082 0x226c053873107fe)) (q (w 0x2a41fd888d09ee 0x3266d7801c8153 0x172a067c9151629 0x1cdc44341158982) (w 0x125c20b4125912e 0x364069801c8257 0x4de3158bc6826b 0x174a09dcc7d1399)))))))) (q (q (q (q (q (q (w 0x13cc47c415189c2 0x8a660b8c5882ab 0x8f60e38d6b1eb9 0x8fe0ab83d302a5) (w 0x20ba140c0fb055d 0x27444442d3934a 0x2743f742d99132 0x13c15d42e38fe2)) (q (w 0x27443f430580a2 0x127c3f74311911e 0x1b0c4474337892e 0x90e121888c8687) (w 0x170a102c49b0409 0x14e42a385550656 0x248c146434b8b02 0x6841a5434f8c86))) (q (q (w 0x194c50189708697 0x16c0ad4375890e 0xe762f5830e8703 0x1a543a189e7050d) (w 0xef665587cb0f8a 0x3eaa1e1c9e90839 0x94c41a894b07b6 0x3cb46148c051c8e)) (q (w 0x1acc4b187070ece 0x1cc08286ab0d62 0xf9c130839c878b 0x20f21e9c3311076) (w 0xea46a243d79f8e 0x14e47ea89df0662 0x19dc6d943a98b02 0xea400e44158a02)))) (q (q (q (w 0x212a1d4c539146e 0x35cc61d44319f8e 0x14e416e8a36897b 0x3c1a581fd03f2) (w 0x7459b8d4e899f 0x117c1a581f9099e 0x350c280800f097a 0xd2e20a85810a72)) (q (w 0x1772267c5c31c05 0x9fc6e48bbb06f2 0x11644ba8281003a 0x160429c8d430696) (w 0x18ac444434b882a 0x3fc42188a9b1462 0x17746fd824d015e 0xaa420a8d4308b2))) (q (q (w 0x160428083791ec6 0xbc6a285a30a72 0xd2c1978547032e 0xde443b800f0002) (w 0xd2c00585810a72 0x350c1ea85dc8553 0xfca20ac5810a72 0x105405744d5878e)) (q (w 0x160429c8d4309aa 0x2a6c1e944158a02 0x168c6a185c50862 0x31e40188de50aaa) (w 0x160429c82a9139e 0x41a5800b001a 0x50c25e42a9801e 0xb0c0de87ad1c12))))) (q (q (q (q (w 0x50a1a5c5810a72 0x11047d241438aea 0x27c41e9c64b1b06 0x25d46ac8c790aaa) (w 0x342808b6708be 0xaa41a5800f1f76 0xf4a218c5390b02 0x35f42188d450b72)) (q (w 0x15ec124837907a2 0x2d9c6ac845f0286 0x160429c8d430a02 0xe720a1c34b0552) (w 0xe7620a8ff107ce 0x168c110802f1762 0x350c2e28d450a8e 0xaa41a5800f1f76))) (q (q (w 0xe721e9c5390b02 0x15544f885a304d6 0xf4c63c8031006e 0xf4422a8fbb081a) (w 0x9240e182ab06f2 0xaa46a185c50af6 0x25d40a1800f0696 0x196201bc5810a72)) (q (w 0x110c0ae89eb08f6 0x5cc1528a4b0c3a 0x380c2db8fbb0022 0x2cdc55a81f9049a) (w 0x350c01b834d0aea 0xd2c15485810a72 0xa5201bc143001e 0xaa41a580371f8e)))) (q (q (q (w 0x50e1558c30806f 0x72135c34b07ad 0x192c3298a371faa 0x15342ee81f91c06) (w 0x11645148975080a 0x14e42c0800f0696 0xaa40d3826a854b 0x350c01b82a5001e)) (q (w 0xde15485810a72 0x31e413f840d1b05 0x9ae2c0853912ea 0x6841bc800b10ed) (w 0x35142a389cf0446 0x1eda152c5810a72 0xaa6130864312d2 0x229c41f88a50c56))) (q (q (w 0x17d4239439d88b6 0x413082a91da6 0xd3e315834e8553 0x151c0bc82a90291) (w 0xaa60078d450b46 0x524154834f1099 0x41ce8db30cee 0x3c6a281790b46)) (q (w 0x116c78342a98a8e 0x14543ec434f8ce6 0xd3c7b180af073b 0x82c7cc8589049a) (w 0x4431a840b13fa 0x88400a85390b6e 0x351411181a1005e 0xce42c08547001e)))))) (w 0x154c2a9069a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1474612),(2,93091199058786144848232452),(3,626468995062080377695061254313),(4,387322213545590788),(7,15504023733),(8,119860593524869),(10,163),(11,119860593524871),(12,68725181423645),(13,119860593524883),(14,9798992004),(19,10773348923201055662093),(21,7674638256168252850309),(27,136904701681761),(31,71335183677961896652873934),(34,1657385143327531053),(35,113949449821403916792406096),(36,139102516093015),(37,108209708004949294739423255),(42,113260906021007),(44,876630),(47,1026907036435193956),(49,153937466695687),(51,3800484181234002763814),(54,1040449723772059783),(62,1207024624592855044),(68,7674566190327676313649),(70,918838238302544004),(71,999887088273317903),(77,125355601207437),(78,8120885333),(83,8412422443576889213028),(84,564568061321507654595737460789),(95,8377333391694153308158770741952531),(98,96725429240930439706755076),(100,69823436044574056038678660),(101,8302021207809422663822),(102,117661972979867),(103,14094924830806597419078),(114,1121523314164293729),(129,2751643656),(132,881516076996489590781547806760),(133,85844137570676891225137170),(137,896305396423114884),(138,8302007727800557142149),(139,9224371956933029675195),(140,92369110876200),(146,138552828133500),(148,1026944425065545828),(149,1531292599292960850),(150,8191322737215798485137),(154,117108525670534),(155,572025879401316414),(157,462801633372736456280669692492248284061700),(160,828761849185280148),(161,8818516562964070736039),(162,1139547059529613432),(163,8228184702363708260488),(164,138555177050236),(165,8389402701),(166,3481929),(168,572025878663061589),(170,1126023616599310493),(179,1139534415213011092),(180,1616862093402497118),(181,16913375373),(182,136901949825159),(183,1121518367436087446),(184,65289853495511063534657671),(185,1139534965237276850),(186,8449599695888791535749),(187,572025879065829424),(193,16979255381),(196,38387305946432196829683774),(197,51682885410838),(199,8523395679932774629508),(204,43985162911752),(208,810742502202318980),(209,6510133289),(210,68915560935102388437680260),(211,139103724535895),(215,76473745596118427185619124),(216,1324083581899038726),(217,486444290798125097),(218,89467189116013653673713672),(220,8560320698775009263749),(227,1035923583082487942),(229,13909417048110218911785),(230,15436669071),(231,1441321224341078069),(232,11073994836),(235,9298118379386046562428),(236,623988277361513036796581281932),(237,99143871148965503038455812),(238,8486358055704008507529),(240,3800484180133484576809),(241,8121065517),(247,8302007728900404772999),(249,572025879535271984),(251,1121514519010222121),(253,633901773380108981305634693270),(255,9298113844446847803421),(256,4612172463818771497045),(257,12550807720),(258,314474553005990655443782287404),(259,1711436586065551445),(260,64080337249461892902092932),(261,102266259734690),(265,5369282568),(267,15101255893),(272,98967322140813),(274,1026937271394009175),(276,871612556682229075378531172437),(281,968389381894119521),(283,69820078246200353770471465),(284,1612345298024652847),(285,1387137825644027909),(286,569503199117631917162293690502),(287,932349587209011350),(288,62870489056614781230874760),(289,1139536064412590180),(291,999900284091367574),(292,1044962122311254214),(295,99516339626118),(297,175930383654953),(298,1783483730447704105),(301,14610384314611744284750),(303,2751758353),(309,75567051244920453209825445),(310,4161142825),(311,1026939476591943827),(316,1139537164662710374),(320,14429642884),(322,3394439627833014984716),(328,11946606633),(330,1139528367697362984),(331,10134519934),(338,623997043955529873244663742632),(340,616563963479779290828024119392),(343,118207634522244),(359,155039394127890),(361,69827377963116),(362,8412674650653982752868),(363,1116997172468170902),(364,117661972283513),(365,8302030245798761267240),(366,1135045110847193262),(368,1788082989532782610),(369,963886878959804444),(370,1139514621251829917),(371,8301967175058919096456),(377,138551150149788),(379,4686036004056188305456),(383,4649056922773817245740),(386,104465953792135),(392,1035945576267456614),(393,567511831393288241),(394,9445746394416664912029),(395,9150657044280147460294),(402,4095641104608263618604),(404,1013430327178879126),(409,116561924366468),(410,125358017388676),(411,954848891298914397),(417,1139537163924217958),(419,8080633258976881049740),(421,136904701681833),(423,1139547610023682263),(426,126458200178887),(427,77380439978837199902269574),(428,126457663250566),(433,463918596079779881),(436,180325276221445),(437,68623971457932995266443518069738684460),(438,12839492374438441811996),(439,4686036000207494955093),(441,4058770141607283441705),(442,5213205735924504865742811975819344),(443,1837526928123871308),(445,68010047315151562520797317),(447,563017030408970281),(448,8191250689517230866567),(450,572025879065796656),(451,382851052867067940),(452,11806488222607415697484),(456,9150598491986426708088),(458,1657385141381210181),(460,68726255525917),(462,123154966773830),(464,67707446749699107198189704),(465,75263823593770421912248452),(468,623997346851076579002435674246),(469,1013423728363749521),(472,202317387915335),(474,13209345994085242626116),(476,77380587539285585618550941),(477,3022896),(478,314474552969070140199497277476),(479,227057674674255),(480,69825901346903),(481,180875837481028),(482,4685950429614746017833),(484,7637744768020833730696),(486,10921436354321060249608),(498,1657385142790660173),(507,563016480653582421),(519,68727597662293),(520,981902380739747986),(525,114852565035852490252918852),(528,71335183677959147806695588),(529,269902968603732939256145231916),(532,1121514519010779269),(537,31133418915285803584520215),(540,1540300897656692758),(541,9335174023513430990996),(543,11275468809),(548,8276169015705756936495347660415054),(549,3800466180031243804754),(550,108207052182773762571952211),(561,9335174023513430991036),(566,15237452008780970213426),(567,186923352809557),(568,636377653311096785366848798888),(570,124826092304153396034289690),(572,8560320691626237665413),(574,1013430327178879111),(575,1589824000480419869),(576,572008833883742256),(577,9187491975735597891741),(597,262472305979671137239970709532),(598,1139547610023633044),(601,1126021967331893405),(606,1121523315976618153),(615,623991905946996018478318977192),(619,77380587557302186171629781),(631,38085074455495893823635532),(639,169328347848749),(646,53332622835760),(647,9445872500154570563741),(650,573457),(653,3910970977696532807689),(667,1022660578643478133876143570994),(669,15436906723),(672,222122824687722),(673,1612345298024521769),(675,1121523316177797284),(676,138001461330070),(680,1153060607123431581),(687,1139547610023649437),(691,69825901289489),(694,8191129076933927813265),(695,1121523316177617062),(697,18790817814),(708,1071984270167023791),(711,53332153065494),(712,1860056472005165118),(717,569519521424225365397653946518),(718,136349106503689),(719,69827109331031),(720,32039854985043497118474284),(727,1860056472005304382),(728,15385147562958699274317),(729,194072191664211),(730,8818381432431905480840),(736,222669895254022),(737,138554371571884),(741,8117540287063461625989),(744,202324166713454),(747,1860043277530226697),(748,76171071383303461140668564),(749,569519521387300352600585650311),(750,16040706222),(752,8449613206687674122437),(753,1711436586065436741),(766,572013783363493896),(783,68727597662261),(786,14056914439506230026321),(797,138555311210682),(799,4685936913317969969160),(800,940872212109557755406398447620),(803,4685936913315822444552),(806,981897982155833478),(807,927853683961716870),(808,138551150108828),(811,208915598663771),(817,703230943148113449829527584772),(818,5192861427202936664554650370973796),(824,14020088505353087189077),(829,8486502191235264528531),(830,2891784),(831,216055242866692),(832,990910679572783251),(833,21542740060),(834,1751958533056086060),(835,222652312633348),(836,224851335888900),(837,9445746394417134674080),(838,229256563753013),(839,8117526762517664342163),(840,1022608294704956338390071697430),(841,62870636653085369849487502),(842,3547445),(843,235303877705781),(844,60478508810281),(845,3318029),(846,3481873),(847,3547409),(848,1769972931565568044),(849,3252503),(850,15938558890169411821616),(851,69827377856560),(854,3557179414),(856,3514649),(857,3547417),(858,68010194893611054184792209),(860,3318043),(861,3416349),(862,3394583760615424368652),(863,3514653),(864,3547421),(866,3252517),(867,544990536332124200),(868,98966516703367),(870,3252519),(871,93091199274981467554693143),(873,3350823),(876,3449129),(877,1121521665768611924),(878,2582850441485029261320),(879,3547433),(880,1751958535203831884),(881,1769972933713313868),(882,7674638256168252833927),(883,1806001730732277836),(884,1819512527466643500),(885,1842030525603495980),(886,1824016129241759820),(888,633901772974213054940499288148),(890,3984960646214729842773),(892,202318663221295),(893,1445782485925748744),(894,2621631),(900,3547457),(901,6198664521646495924264),(902,68010268414839232853581966),(903,3252549),(904,3318085),(907,3318087),(910,3023177),(911,53332488617992),(912,2941257),(914,218259904036963),(915,3318109),(916,1783483732595425356),(917,8080646798916378140820),(918,1540298698364862486),(919,756685010740740136),(920,1026900988382969956),(922,2293777),(923,138546787311701),(925,218254266122244),(927,69825297104949),(929,3449175),(931,3514711),(933,136353669955671),(935,2515281263158786781188151438852124),(936,463918596079558678),(939,756661368556019752),(945,104465953898547),(946,963850593599782998),(948,9445746397715736666272),(949,123155436830816),(951,436899747497435206),(952,3449189),(953,224868919074857),(954,15054128499942419603543),(955,563006585048571940),(956,1139536064345866327),(958,3449191),(959,3481959),(962,37480722248671019093557292),(963,557138307605708095968894828676),(965,1612358492500017239),(969,3481969),(970,564565947767651425617968291972),(972,1860053722890649650),(973,463918596079779862),(974,991280),(977,127006345150599),(978,9187478468785342161058),(982,136904567357609),(983,93091199058786144848519174),(985,209464347951152),(986,68915560935102388437680265),(991,4021845121114304888878),(992,1117012568181407864),(998,563005481980076068),(1001,68726255165481),(1007,114859317102700197466578997),(1010,950360688592978068),(1011,176480005619765),(1014,562996686222655517),(1021,1819524075560099884),(1025,118209849475135),(1027,12544263402266236141574),(1029,1044962122311188649),(1030,9150598490336890331256),(1031,8301958157414907936913),(1032,7261365112529082334672294693421100),(1033,1837528577726980174),(1035,8389361709),(1037,208915598712883),(1039,1117016417612955768),(1040,55531041890345),(1041,15053020599040051159118),(1042,9445746396616225054880),(1043,1711554783766814797),(1044,68010268698602297355378833),(1045,1265581320789745743),(1047,208915733127276),(1048,1135030815450693718),(1049,3911142141423495331921),(1052,136901345591444),(1059,38387305919409498479910956),(1063,8120606770),(1070,8449599696438547423365),(1074,991294),(1076,1589827299887996937),(1077,846783026873813153361980653572),(1079,125352781979717),(1081,1116972980930379896),(1082,125906699329705),(1097,108205649932928860409086015),(1104,1612356293946564646),(1110,1860056472005361702),(1115,2535563673064669874986708757757996),(1120,572025878663102551),(1122,1697925787183595597),(1124,202316515500080),(1128,1540287703718486098),(1129,12618036870511105556559),(1130,2891798),(1131,828761848849604741),(1132,104465954152598),(1133,1720444885033271358),(1135,235851083325462),(1136,8302025743299115630788),(1137,3726625153942196494372),(1138,3416421),(1139,4058770140507771895876),(1140,136901815607460),(1141,3383639),(1142,3416445),(1143,3121505),(1144,4612235516962065334364),(1145,4612235513113774637133),(1146,76473782494107422701142173),(1147,1720444884832018494),(1149,6308945939),(1150,1711437685778587740),(1151,5192923325414011220623765154676916),(1152,101167217819798),(1153,38388006936215596711755805),(1154,3383679),(1155,3137917),(1157,314474552969110680293866119216),(1158,4686036004056188289104),(1159,20670210101),(1160,1612349146651205702),(1161,3137657),(1164,32040076422541273759072332),(1166,60479649841193),(1167,4686022490508124471376),(1168,11806488222606945796172),(1169,3121461),(1170,1121522215793655977),(1171,3416405),(1172,77380587539282836839481501),(1173,3514721),(1174,53332488470545),(1175,572025879401029680),(1176,2629941),(1177,3726521555206640369705),(1178,3449173),(1179,1013428677844287638),(1180,9298194910891219886167),(1181,436900846270488598),(1182,3137857),(1183,572025879065829414),(1184,563005484933226578),(1185,4686022493256701829161),(1186,126451018555440),(1187,60479649595440),(1188,66526963794000),(1189,32039854985043497118449708),(1190,8302021240249244057760),(1191,846777897163399315),(1192,959370087072440467),(1193,981897982156013608),(1194,1878060425019826181),(1195,222669895819287),(1196,3579096243396241702920),(1197,77380587498732848208527522),(1198,38388006954235493383397424),(1199,9335025395928627650708),(1200,1715941285405974590),(1201,3416373),(1202,463924094242054166),(1203,2793781),(1205,2924885),(1206,131406002446487),(1208,436899747094724676),(1209,1071984270166769833),(1210,1044962122311327879),(1211,8302025743848468381841),(1213,572025878663118877),(1214,3514709),(1215,886430358055547184898269569122),(1216,3449209),(1217,6493974569610130817105),(1218,2629753),(1220,702630817612669013),(1222,3383655),(1224,1720444883154198590),(1225,116010826121366),(1226,9335052421375286984858),(1227,136901949825174),(1228,229253879201845),(1229,4686036005155095838768),(1231,572025879065509936),(1233,563017030878797874),(1235,563017029805056036),(1236,6778429481),(1237,21542379570),(1238,2621481),(1240,3121473),(1241,69827377725502),(1242,127005942497415),(1243,238717171281461256),(1244,74961592143371466978656376),(1245,3221561382),(1246,1896106156053831718),(1247,115154796490756147546595396),(1248,8486430124843791220886),(1249,38387896242240905932324934),(1250,3449161),(1251,436900846270709768),(1252,436900846270726152),(1253,229261395533877),(1254,262474420308376188456381071364),(1255,9298203974172413624516),(1256,1139514621721690274),(1257,963862685744357416),(1259,7342632901535245418628),(1262,563017030140919888),(1264,1463728159052120140),(1265,14021128846213328445476),(1266,101167217803412),(1269,139102919516317),(1270,9335097462319832735908),(1271,56630687735830),(1272,9335097462319832473764),(1273,71333560125763488272449669),(1274,1126026365982359730),(1275,1032519373351505882108977127492),(1276,14906410433264178561068),(1277,101167217688724),(1279,124259512541371),(1280,1724931989905834064),(1282,1139511872942481555),(1283,33249260523574189116170278),(1284,1121490876557967510),(1285,1139511872942481541),(1287,1711437685778645084),(1289,1531277205324840989),(1290,572025879065829463),(1291,23623114846),(1292,563009333559525456),(1293,572025878931578972),(1294,8449568153646822473861),(1295,53332622934078),(1296,4161183794),(1297,23623114844),(1298,68726725288028),(1299,563017030140936221),(1300,1153058409375523029),(1301,21475344425),(1302,38388006945227194952753220),(1303,68727664902206),(1305,208915598884965),(1308,14295474323),(1309,1139533859148005463),(1310,208915598884909),(1311,3514697),(1313,1711436586065715249),(1314,3022856),(1315,53332622753860),(1316,999887088206897294),(1317,120411020517526),(1318,846777897163571333),(1319,180325276237865),(1320,8389599339),(1321,186923755470933),(1323,3121493),(1324,1711436586065633372),(1325,1711554783766872149),(1326,38085258972478975867797580),(1327,1720444882952634419),(1328,2293801),(1329,1603350193733673028),(1333,2293911),(1336,3023169),(1337,136901815607429),(1338,68726255427666),(1339,53332488536132),(1340,103366442524836),(1341,101166815166614),(1343,140754200363189),(1344,1585320401323008069),(1345,3984951637365066612804),(1346,180326417088520),(1349,1031425481885720733),(1350,136901345706132),(1352,90712930852872),(1354,68725651447861),(1355,6641584539998488272936),(1356,180326417088580),(1357,68725986992181),(1358,1783483730447679532),(1359,572025877857714205),(1360,4612235516961729716306),(1361,1531393204271358005),(1363,851279847053607069),(1365,208915598639187),(1366,68010194893606654997430422),(1368,53332488536072),(1370,16040706239),(1371,3481897),(1373,4685959440113609506864),(1374,572025880273805374),(1376,53332018757661),(1377,3557064712),(1379,9445746397711977652305),(1380,92370050818182),(1381,216195324518252552),(1382,1265559329550417942),(1383,12545173125541533229092),(1384,1657385143259996197),(1387,6778789929),(1388,309517049787042102961060036652),(1389,9298203974172413665476),(1390,69824827482160),(1391,122115601665565293843791916),(1392,8560320698774942154901),(1393,2433032),(1394,117661570228358),(1396,3449113),(1397,507912),(1398,393238),(1399,4161142806),(1400,7748727289405614060789395989651518),(1402,84628718344001738762240006),(1403,68010194893611054185111712),(1404,136904768684213),(1405,972895731307806868),(1406,1044962122310688903),(1408,563017029469773853),(1409,1121523864994226360),(1411,162730942472230),(1412,1612349146651058246),(1413,15237506057473788264470),(1414,1153058408905744568),(1415,197370861035621),(1416,180324604715016),(1417,111225750629473961313173532),(1418,1720444884832018526),(1419,1531292598487629853),(1420,572024229798355038),(1421,1044962122512515238),(1422,1121523316177813670),(1423,3121509),(1424,572025878931480612),(1425,14228693133),(1426,1013430327178879174),(1428,314468810017979606455237877806),(1430,1062975421307985957),(1431,4612176960270029504558),(1433,139272),(1434,8120877109),(1435,16040648878),(1436,495449291633590320),(1437,567044850418962585529831628948),(1438,945824577910272770929064509484),(1439,2621457),(1440,38387453520385336395939878),(1442,4686036001305194381350),(1443,69521019982594984262156422),(1444,1139534415213011077),(1445,4058770141607484588068),(1446,1612356293946564678),(1448,4612235513112969232461),(1450,1013431426018943123),(1451,2576175538225186111841110199746604),(1454,77379554476576516559077533),(1455,7674566190327542120583),(1456,576949881743031782161312530582),(1457,101167016493177),(1458,101167015452695),(1459,1121523316177961144),(1461,101167015649303),(1462,1040435979876712623),(1463,68727665008732),(1464,69827377963100),(1465,111232539170909070238826541),(1466,991240),(1468,21475344431),(1469,572025880273731646),(1470,1013431976379195542),(1471,202317522280496),(1472,1035944471051493460),(1473,1035945576267300947),(1474,8560320698771720708229),(1475,22012264465),(1478,1873557925038669862),(1479,1612349146651090982),(1480,21542281252),(1481,1711436586065502237),(1485,101167217893526),(1486,76473819184912146277613718),(1488,1612349146651205670),(1489,207266465685605),(1490,1657394489109307440),(1491,101167016493119),(1492,101166815191190),(1493,1612345298226036774),(1495,1139531664621265005),(1496,97318457376933),(1497,208915733127260),(1498,4685936913318104317974),(1499,572025877991956509),(1500,6494006103054195196039),(1501,76170886956420412948971652),(1502,20669964307),(1503,116558702747783),(1504,1153060606586691772),(1505,1720550988039798831),(1506,136354542657656),(1509,1720444885033402430),(1510,972895731106103367),(1511,1130533264211607716),(1512,1135032458745126981),(1513,1139547610023633080),(1515,180326417072136),(1516,436895898468384797),(1517,18790670343),(1518,50583239688200),(1519,1612464595372122159),(1520,1153058408234655928),(1522,633901773084934034738583503005),(1526,1139540462862303411),(1527,9298113831801591341097),(1528,1130522268155822230),(1529,1139529467276009619),(1530,3023129),(1531,999917878962077875),(1533,118209647976595),(1534,91817341485097),(1535,2940969),(1536,1531277205727518788),(1537,1585336894333083677),(1539,4161085457),(1540,140754200232117),(1541,8117540287063797440669),(1542,9335025395928627847325),(1543,17),(1544,8117540287063797440645),(1545,1117015317564457080),(1546,1612358492500041798),(1548,1914085373479559176),(1549,125356473065513),(1551,991249),(1553,1013429776952729726),(1555,2555893127714840090218091273166870),(1556,193520556744781),(1557,24696938593),(1558,188022327394323),(1559,202317388046415),(1560,1076479072627450006),(1561,3137817),(1564,208915733127269),(1566,3547177),(1567,3088425),(1568,991273),(1569,1117010915222388856),(1570,1720444884831576111),(1571,68726725247017),(1573,169881325183058),(1574,188023401275411),(1575,16644178040),(1576,2535563671855633374897740915769373),(1579,13578406989543475290157),(1581,1612345298024915023),(1583,202317522370657),(1584,1603340847884836932),(1585,119696643221691613122904093),(1586,8191340761509778399374),(1587,229256563826773),(1588,210015244501051),(1589,13135667103081949831245),(1590,991254),(1592,314469717118199716344416952364),(1593,990910129817288852),(1595,21475876923),(1597,93394205601235259647254572),(1602,1351721),(1603,954846144130785364),(1604,14094897809208564785231),(1605,8117535783463230546077),(1606,6788973842805157511255),(1607,118210252128422),(1608,633900261816965561004399952017),(1610,1720444884026376251),(1611,53332488618006),(1615,3547198),(1617,53332622835720),(1618,7748194937404919201578057411706924),(1619,1531274456948449348),(1620,507926),(1622,9335169515514481582200),(1624,76473265944715673285705885),(1626,1121514519011033236),(1627,105016045478050),(1628,1873554076412198950),(1629,886432171481282684980134993958),(1631,995412629462950021),(1632,572025880273846364),(1633,140754200232105),(1634,1121513417351659653),(1635,314473948358500805854194155564),(1636,4161142792),(1638,122060220809414),(1639,896320791397974151),(1640,14942434715138039472204),(1641,14610393321811267543116),(1643,1121517267924459668),(1644,1585335794821480533),(1645,1585335794821480477),(1646,8302007727800624390277),(1647,26642366473),(1649,7859209291242790887558),(1652,122060287959250),(1654,1860056473280561214),(1656,69823657410009289765077124),(1657,1720444885033402462),(1658,7674638264415596716172),(1659,127005942497455),(1660,64382089111547529435299997),(1662,6493974569610130817159),(1663,1121518367436087494),(1664,16040730798),(1665,1585447395251576900),(1666,1026922432013565992),(1668,972895731105652807),(1669,990910679572848773),(1670,99143944944950097314693188),(1671,13209454080476299665487),(1672,18791145541),(1673,1134976382108344361),(1677,3407993),(1680,465523892308116344900996899985041612193836),(1681,472950223541155074972583215240),(1683,8120967262),(1684,101166210342935),(1685,1139547610023657656),(1687,68727597604893),(1689,97868280283286),(1690,69521204589670402033369222),(1691,8486475169637499846790),(1692,196819494387791),(1693,153942903357462),(1694,495449291499372592),(1695,6198786132583686111272),(1696,9335178527112722612397),(1698,1121526065091354820),(1699,92369111253032),(1700,972895731307823254),(1701,6678478045741919027240),(1702,7859128219301800099880),(1703,1121523316177813639),(1704,1044961022799651021),(1705,8486358059002610696360),(1706,57430765635247113562521640),(1708,1153058409308528824),(1709,1720444882952806479),(1711,233662126604368),(1712,123625283092460846325055492),(1713,990910679573217349),(1714,8781695141208057848015),(1715,1013428127954239645),(1716,572013783363747857),(1719,65894242622850078675615876),(1720,495455339148984400),(1722,8449437547608159789189),(1723,972895731307823239),(1724,7464233776523039370340580437917740),(1725,13135613063734913310788),(1729,1126026915805282482),(1730,990910679573217413),(1731,1531277205324726301),(1732,1612358492500041815),(1734,77379554490089513927573649),(1735,8302034753247350751377),(1737,108207052182773767940718695),(1738,9187514498681872752846),(1739,226505100247108),(1740,77379554463065167384281233),(1741,20670341173),(1742,972895731106570390),(1744,27649286194),(1745,549493036112322610),(1746,1121520016703504534),(1747,1585336894333091919),(1748,972894631594926228),(1749,68726255525980),(1750,233650919079944),(1751,8523368657784918950023),(1752,1612349146651181143),(1753,1153058409308528856),(1754,118209849376915),(1755,999917878962176135),(1756,999917878962151559),(1757,124832438024648248009474088),(1758,1040453574143393927),(1760,65289927304980062171430920),(1761,18790662161),(1763,1612349146651205719),(1764,8560329707621182726294),(1765,76473081337668845903954082),(1766,193520556679197),(1767,1873557925038669911),(1768,8302034753247350751389),(1769,8302034751047790600349),(1770,24696963089),(1771,138554371571901),(1773,2695489),(1774,202317522141225),(1775,4685968444013859700798),(1776,633900261816956547207403905144),(1777,633900261816929527804703006813),(1780,126457663250599),(1781,116011228922006),(1783,1040432680939102358),(1784,20670996533),(1785,1387213151184011317),(1786,197369115754501),(1788,1324083581899038729),(1789,16040706225),(1790,188022797295635),(1792,4686036004055785652309),(1793,71335183677961894102401192),(1794,31133455853815995061370920),(1797,1121513417351659677),(1799,77380587633858430155210914),(1800,32039855025576994484183044),(1801,125358352932996),(1804,1531292599292977237),(1807,136904768684201),(1808,38085074460002242498510924),(1809,162196755726342),(1810,1139547610493493461),(1813,1564823),(1816,4649011904371877331020),(1817,1540287703248683030),(1818,727939876666342372480336977925),(1819,202315508604967),(1820,1139534415213011140),(1821,911161349673182041492402323532),(1822,1720444885033345118),(1823,1720444884026613847),(1824,8302034716959037333646),(1825,314468810017979606455237853228),(1827,20670013493),(1828,1013429776952729733),(1829,9445872513898734256301),(1830,1022438075987951764),(1831,193520556818509),(1832,911161953988499884568253923376),(1833,1571814550109012044),(1834,1612345298024448007),(1836,8781695141205238923414),(1838,8412679160296561352741),(1839,3137598),(1840,32038674249289998237229062),(1842,1139547610023649464),(1843,77380439942792452984569952),(1844,1008926177124515936),(1845,314468809833471633321831546924),(1847,1387164214124494889),(1848,8560118009301034123397),(1849,1153060608667254963),(1850,562997787881807901),(1852,8707908163811694452869),(1853,1697926886695206991),(1854,103915929854108),(1856,139103723774005),(1858,14610298741271156154444),(1859,32039855016569794759639046),(1860,115465624213971494951698470),(1862,186923755413586),(1864,10920927384338698674184),(1865,393224),(1866,115465033918169381509677135),(1867,1720444885033345086),(1868,175942530408493),(1869,41),(1870,140754200338601),(1871,1612349146651090995),(1872,1616848897383784530),(1873,1477237308465479748),(1874,837764099563724943),(1875,12839492374438441771036),(1876,116561924366485),(1878,446499648925451108525249122385554298781704),(1879,69825901371479),(1881,9187491977934352736390),(1882,1603340847884836949),(1883,8191327264456402321558),(1885,1720444884832018479),(1887,4685950429615350276176),(1888,186923755429973),(1890,262474420123940274566078980100),(1892,1616862092127354942),(1893,1031444175731146949),(1894,1711436585126027349),(1895,202865264607273),(1899,544992185599803414),(1901,1842030525603520556),(1902,68726255525973),(1903,572025879065829446),(1905,25569353825),(1906,229254953082933),(1908,6510313480),(1909,224857241894961),(1911,1035947775090065607),(1913,1477234008789229576),(1915,210015244632123),(1916,229254953099349),(1917,180325276221481),(1918,202317387923497),(1920,224855966539780),(1921,208915598770235),(1922,21475344429),(1925,202317522141229),(1926,732949363068061302342146899973),(1929,116562259910788),(1931,8120680495),(1933,175934209933462),(1934,76472675441733133644497041),(1935,25502392427),(1936,136349576364152),(1937,169331569106989),(1939,567044548113810799563835556045),(1940,115465624470698665555320926),(1942,169328347815977),(1943,1720444882952634415),(1944,7305658333200229924999),(1945,69825901322327),(1948,124807321944214),(1950,180326282944580),(1953,1035947774888738918),(1954,8120967260),(1956,1914099667869425712),(1957,68916889267328125742186644),(1959,102769025321356900939972684),(1960,169333045501988),(1963,1603338098971279396),(1964,1603350193599184932),(1970,12819202210),(1971,180877045629008),(1972,229254952820777),(1973,233653603672112),(1974,945851479941218425294440882286),(1976,27984830514),(1980,8560320698774942032005),(1981,11363671786494479417350),(1982,122115602805093649527840874),(1983,837766848812695697),(1984,53332622688273),(1985,1819630179841818668),(1987,423386199433068552),(1990,1044962122310992038),(1991,1121523316176773159),(1992,29058572324),(1993,20736819208),(1994,851279296895164548),(1996,1044962122512343215),(2000,71335183677961894102442152),(2002,127005942448278),(2006,6510329897),(2007,56631359103017),(2008,572025879065509929),(2009,262470492037476325645896499244),(2010,77380587534781988810170577),(2011,860291444757594268),(2012,69825498636329),(2014,127005539819670),(2015,162738928484393),(2016,228701640138788),(2017,8781695141208057888974),(2018,26391030824982),(2020,11207573545),(2024,9335047913926496157736),(2027,101165136601139),(2028,237501021929552),(2031,66498779238544706290983045),(2033,77380587498748243787415740),(2035,75566055071188231870718099),(2036,9335119967121145446562),(2037,14832050273),(2038,572024227046490159),(2039,7674732831760427630725),(2040,11275468849),(2041,76473819383094722090934476),(2042,104464745939091),(2043,990912329042010308),(2044,1477237308465381417),(2045,810733704968315012),(2046,8302034751047588880529),(2048,1540282205959020614),(2049,180326148710470),(2050,103915728519336),(2052,307041169708493863709275947036),(2054,1612345298226176079),(2055,193520556818511),(2056,21475205161),(2058,15054128489496455135261),(2059,1720444883556851799),(2060,886458159327616273191163772951),(2061,99143871148965503710101574),(2062,111229735725244657940938832),(2063,269902968640626434002379194396),(2065,1860047126156468231),(2066,68010268698602297154076817),(2068,186923151433747),(2069,126457864577158),(2070,1022594089162317438359349944390),(2071,138555311120570)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753263 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x116c41f825f0fb1 0x97c0a18b6684bf 0x92468083d5015e 0x15ec2bb81c31762) (w 0x88c0d0802f0552 0x35142a381790442 0xbe2c0800f0a72 0x50e0b983290ced)) (q (w 0xe720b9c32f0021 0x7f431d8673028e 0xe943058fa11c06 0x1e47898cf1081a) (w 0x2c8c0b9801d0666 0x2d9c15181431d96 0x3c4ba80151b66 0xce42bc80f9005e))) (q (q (w 0x14e42c08577069a 0x98403986dc8287 0xce40a1845b107e 0x14e42bc85770352) (w 0x50e01783190b02 0x15ea0a3c9990e35 0x51c1b283391f92 0x20fc43d826100e6)) (q (w 0x160429c845b08b2 0x7e459b8bf0828f 0x14e42aa8e0304d6 0x39a20b9c00f0b02) (w 0x7e459b42219496 0x88433984cf0492 0x36cc6188173074a 0xc6407c8143028e)))) (q (q (q (w 0x42c08539005e 0x572017c037001e 0xf541d4860b019a 0x353c15182a707a2) (w 0x2cdc2b785dd05ba 0x133c066c1f903fa 0x16045b385390ce6 0x19da0a1cdb3001e)) (q (w 0x50a0a3c88b034e 0x3347014143874a 0x14e40a386730286 0x3c2c08b671b66) (w 0x50e2fa8642819b 0x1eec2aa82890b46 0x1cf44be81790d2a 0x51e1fd8419070e))) (q (q (w 0x334155896d1639 0x3c15240cd96ce 0x69c339888a82bb 0x10440068bba82e7) (w 0x7f431d860b0752 0x2b941bc8383099e 0x15e42bb81c50546 0x2d9c0b9815d019a)) (q (w 0x3c2c085391b66 0x3564292815a819b 0x57615182b1055a 0x7f4208863b0c16) (w 0xf2c19984cf001a 0xa941bc8383079e 0x15dc007845d1d66 0x14e42c08579038a))))) (q (q (q (q (w 0x360c0fe863a82e7 0xde41c1841f099e 0x160429c8357054a 0x19dc73382a308be) (w 0x33429e855d02e6 0x15e40e28577001e 0x22920b9c5390b02 0x5746c142218292)) (q (w 0x7f400682dd0822 0xf441ea84cf1776 0x9240e183790706 0x3c2c085390af6) (w 0xe94267415d88ba 0x57459b81f91c06 0x3c2c08539054a 0x133c1d282a482bb))) (q (q (w 0x14e459b81f91c06 0x107c305425f8b02 0x7f40a382dd10f6 0xde44e784cf0632) (w 0x15ec12481c30546 0x57433b8e6704be 0x14e429e855d02e6 0x411080cd0b02)) (q (w 0x51e01b802f001e 0x1c6c1e68f8f06c9 0x20f403989990dae 0x57418c82a482bb) (w 0x51c445845d10f2 0xbc066800f0002 0x60c4454147806e 0x21e418c815c82e7)))) (q (q (q (w 0x574548854682bb 0x222c130845d00e6 0x3340a381a7107a 0xdc0078001005e) (w 0xde4918642805f 0xba066c16103b1 0x111c25e402f8696 0xad415d86071016)) (q (w 0x161470f81bd0586 0x181c7158dee828f 0x2cdc40581470586 0x5762c281470496) (w 0x39c17c825115dd 0x39c40894147828e 0x6f41618015028e 0x25cc72c805b0b0a))) (q (q (w 0x161416181bd02ba 0x3f7c347801c8227 0x57652b8670828f 0xc8c4aa871b17ad) (w 0x266438041c380d6 0xf9c4b884950712 0xffc34341fd863e 0x1c2449385411d1a)) (q (w 0x1d9c3ae806500d6 0xf9c0fe8509138e 0x1b3c07f41fd863e 0x97e3598a6a8497) (w 0x14c2135cdfd05c1 0x121c4fb42a387e2 0xa960828bdd0d56 0xa9e31684db11e1)))))) (q (q (q (q (q (w 0x17342e7837f1295 0x984315890b125e 0x1cdc24784a10b4a 0x5e454642a98306) (w 0x17ec2f989a28557 0x50e0a18288855b 0x29d2158cc391099 0x92a156c5a5055a)) (q (w 0x1f4c42285a50df2 0x1e4c10b883d109a 0x1ef43dc86b30d2a 0x1f4c158c2b10fa6) (w 0xb763e982ad1076 0x2d7c303861b15f9 0xbe43ed87a30576 0x22cc26c8481181e))) (q (q (w 0x58416a8dd3062a 0x1174340801d038a 0xcd41cd83a7098a 0x117413084831b0a) (w 0x16d42bc42d5898a 0x3ef4180861b15fa 0x71407a87a31326 0x14a218ac6050c12)) (q (w 0x36408a8e490252 0x1a0433283150e62 0x1f6c0b084c508ba 0x45616a8c0f080e) (w 0x18ac4a587fb1fd9 0x248c79641298dda 0x368c1398129147a 0x18ac56e825b0e4a)))) (q (q (q (w 0x98445588b30253 0x2a5424784a107f6 0x2a467842d58aba 0x14a2054c0150502) (w 0xc5627b80f906f6 0x59416a888d0152 0x2cca054c11510fa 0x121c54a406f80de)) (q (w 0x21f403787db0152 0x98409440a9822a 0x22cc1fd848f0942 0x2a422d8a95111a) (w 0x22ac420811510fa 0x44c017855d05ba 0x36c68581a48153 0xb0422e8e0b098a))) (q (q (w 0x5e4590411584ee 0x26d41274129951a 0x9dc426812905ab 0x45441d82c11082) (w 0xbe45c88a2a822b 0xa6c0bc8aa716da 0xb0400a8277151a 0xb0413b811505aa)) (q (w 0x44c01780a90002 0x12940ae8a528153 0x26d2094c5a5022b 0x20ea0aec2770582) (w 0x3fc41874115822a 0x1944802870905ce 0x1ed43de809b19ba 0x1cbc3218a8d0536))))) (q (q (q (q (w 0x21340ae862b1a9a 0x169408a845d04de 0x9dc74d88410fd2 0x18f4089802f0582) (w 0x95c125409b8152 0xac61588840822b 0xac216ac7d30fe9 0x4089802f1d36)) (q (w 0x6441d42b18136 0x9843f6887c85bb 0x1fa216ec2dd0fa6 0x415882dd05aa) (w 0x44c01780a90136 0x2a64d480008137 0x1fd4446845b0a1d 0xac60d386730152))) (q (q (w 0x14c416ac3f112a5 0x1cd43e781651b32 0xd3c18f89990d56 0x20ec14a84cb08b6) (w 0x19cc15888410fd2 0x524089802f0002 0x60c3f842b18136 0x39945f282dd8fde)) (q (w 0x44c01782b10582 0xac604d81490ce6 0x3040398ae30369 0x29e4539829b01c2) (w 0x399414a82770236 0xb0413b8dcb0582 0x2234410887881c3 0xeac4a941b5852a)))) (q (q (q (w 0xbe407381630d16 0x1aac3e7830901fe 0x20ec7728c0f0e02 0x116c0008e9b1082) (w 0x40d381b5069e 0x5401782b101c2 0x26c0a486730226 0x117460481ae81c3)) (q (w 0x9847e041b58ce6 0xa6e4468e5d1ed2 0x302400081b5107a 0x19cc070845d0ef2) (w 0x44c017809b0292 0x38604880788137 0x29cc4a789b50039 0xb0400a8cf7154e))) (q (q (w 0xa0406441b584ee 0x32413f8b608193 0x10d408142b18502 0x68c49585090207) (w 0x223438383e700e6 0x1422191c7d3135a 0x306456584350ec2 0x6041f380730346)) (q (w 0xc8c13088b1112e 0xc8c0d3829a8647 0xb0414dc1130002 0x3b6c3ba4323805e) (w 0x1e4c3b38f030bde 0x1aac35786b311da 0x1a5408a830e865f 0x3c043ba87670e12))))))) (q (q (q (q (q (q (w 0x4562d281c301fe 0x1aac19789631e45 0x212c08ac5a5022a 0x210441e83e7034e) (w 0x44c0178323108a 0x1dd20d3c2c10002 0x134466b41c38ee6 0xcbe16080a88647)) (q (w 0x21f419ac3c51165 0xb04000802f065e 0xd2e0d3842f00b2 0x20ec1a7c1fd1099) (w 0xbc1a583579082 0x16416080010226 0x68a1a5c1a7085e 0x101407c84510672))) (q (q (w 0x69c0fb834a86cb 0xbe47fa872e86f7 0x3947e8873f1b0a 0x11446ce8daf09b2) (w 0xdec42680f902de 0x116416080010226 0x3960d3834b080a 0x32406983990fd1)) (q (w 0x101422c8cd71b0a 0x3242438a248193 0x212c54d85a51076 0x3940fb80c99082) (w 0x44c1608001034e 0x34240cc41f7805e 0x1cc6e080e71276 0xdee5f7887c8697)))) (q (q (q (w 0xdec54d88211161 0x44c01780c903ee 0x3940d382c10002 0x39633b8be08193) (w 0x21040728edd1075 0x3e46ce40e59096 0x2c0c1588d851fa2 0x20d3c459080a)) (q (w 0x2f643f481b506ae 0xf9c0d3883b063e 0x44c017884101ca 0x10bc02c80c90136) (w 0x39660d80008193 0xf9c1a586090521 0x208407241a78192 0x20dac0c9005e))) (q (q (w 0xbc0da8c1b066a 0x6d6064842f00b2 0x11640da8ad710f9 0x326064802f034e) (w 0x3220d3c4291989 0xa0c14d80c981f2 0xbec49941b5805e 0x1de414a41f784e6)) (q (w 0xf9c08a429b907a 0x14244778c38822b 0xcd61f389d3109a 0x212c41e88450229) (w 0x6d442080c90536 0x2a5a08ac113005e 0xcd442541b58506 0xa6e41e88410ef2))))) (q (q (q (q (w 0xa5441d836f1095 0x21044e9884d0536 0x3540ae801c8537 0xa6a0aec277034a) (w 0x32408a80011836 0x278a064c113005e 0x4562d288e511da 0x37415582610f99)) (q (w 0x20fc44d845f02ba 0x57631e86771812 0x22940c1877910f5 0xac20aec88b02ba) (w 0x11642028b03034e 0x39c17c8aee834f 0x27445cd8b6d04c2 0xa6e13b801514e6))) (q (q (w 0x20fc14d82810521 0x8da148c15d04ee 0x21ec1488221063e 0x227c44d815d034e) (w 0xbc44d80a9107e 0x44c04d80c9107e 0x32444d883f065e 0xbe01781130136)) (q (w 0x1f0a04dc6db10f1 0x3e44cb40a99396 0x236a064c9b305f2 0x13841848113927a) (w 0x60c70c873682bb 0x8de3398620834f 0x344a148cc0f0fc5 0xa6e0e488b30ef2)))) (q (q (q (w 0xaae20284590849 0xac60088cbf0b95 0x72197c2650a19 0xc8e1918bf301b2) (w 0x14c20b9c17310f5 0x1caa19ac4c31f6a 0x8bc183434b880e 0xdbe18f883a86af)) (q (w 0x1f92008c0111add 0xdee60880dd1a16 0x12e41c3c0170c99 0xe1a1ccc4c916aa) (w 0x594151401b8036 0x2d746cc801a8547 0x20a21c3c1650546 0x1694516439d87e2))) (q (q (w 0xf741d88360874b 0xfd21d4c78f0e36 0x2c327813900fe 0x1ca42e68dde8763) (w 0xc7c1d243c599a6 0xf3608a875c874b 0x2cba008c0170021 0x126411440178b9a)) (q (w 0xf3e1c98d0c8453 0xf4625d84cd0035 0xf4e4458a9b10f1 0x21eac4fb1cd1) (w 0x241c61c42c5858a 0xc92208ce3d07af 0x10562f485ef071e 0x266420fc3190fbd)))))) (q (q (q (q (q (w 0x1f2c3e1869511da 0x10d677b8e608863 0x1a02220c4b51fed 0x206c7b84443898a) (w 0x6145a5447391da 0xa8a23dc25d0b52 0x8f415a42a38992 0x351c7b28ac900fe)) (q (w 0x2a344fd814101ea 0x3b2a0a0c02f100a 0x10b42c584b592ee 0x1174262834b0c4e) (w 0x9dc0a0434b805e 0x13dc1e0883c8283 0x28409c44b989b2 0x254c6a381110196))) (q (q (w 0x25dc2948ffd0762 0xbf4594895c8977 0x10c41e0866b1dee 0x12ec22d8619107a) (w 0xab424384a11082 0x18ac4228001152e 0x171c28086730442 0xbc421884d0972)) (q (w 0x5061a5883b0282 0xd2e15c8303038d 0x351c397827f056e 0x2ac3c985d08863) (w 0x3a5c04187c7015a 0xae417c8f6500a2 0x14604885c7056e 0x162c26284b50905)))) (q (q (q (w 0x182413b862701c6 0x4c04880cb00a2 0x210c4028d470862 0x213428086730442) (w 0x16842f64051805e 0x1e3451e8e470907 0x40b427387b10dde 0xf6441e833f0782)) (q (w 0x12842478529062a 0x8f454b84b9090e 0xcc01680011076 0x14400580d701b2) (w 0x19cc110862b108a 0x213442185c70a02 0x25744cf4051805e 0x148405a883d04a2))) (q (q (w 0x57c028802d08b6 0xbc42185c700fe 0x18f433b815f0282 0xdd47bc813e80a3) (w 0xd2c79c423d88e2 0x7f4420823d0c0e 0x34dc22c86191076 0x3abc41e80f9168e)) (q (w 0x282c41f800107ce 0x2114028884b0ce6 0x2c0178843100a 0x2102028c07f02be) (w 0x181441d823d03fa 0x19dc07c8d370646 0xb0430d883d0002 0x21340288eaf0c3a))))) (q (q (q (q (w 0x2c0178843108a 0x20fc1f3807f02be 0x146028884c847b 0x25c8028399027d) (w 0xc47f780b5012a 0xc603f815f0076 0x170a10ec21d1cf1 0xb409f855b0992)) (q (w 0x87412082f11592 0x94410181771082 0x12ea101c07f0016 0xb41cc8139029e) (w 0x80c01580b5012e 0xae0af807f0062 0x375c76f855b1081 0xec01c813d067e))) (q (q (w 0xc541d8864f107a 0xac28f83ef07e2 0x14430e82c10c36 0x14043398221109a) (w 0x2c0178843047a 0x552015c07f02be 0x21042ac85ff0c0a 0xa5439b82ad1bae)) (q (w 0xec01c80011076 0xec409e80d701b2 0xfc472483990c9e 0x1fc0af800b07de) (w 0x13643ab4031907a 0x1f3c21f8ef28077 0x102c27d811680a3 0x45e6c2872e81af)))) (q (q (q (w 0x38f20a7cecb0849 0x16ac80d42039402 0x3b2c155421d8b4a 0x2934000423d87a2) (w 0xc56035810085e3 0x361c24c8a811e9d 0x15121a5c8450fd2 0x38ea1bac5a915a2)) (q (w 0x136480480470a6e 0xe663d387930f3e 0x14fc645828b0001 0xce41b0901b0632) (w 0x1e6441d8405199a 0x28fc1cc862b092e 0x1e7c3d484870d2a 0xf9c30789490f56))) (q (q (w 0x1374271811b09b2 0x2f4073870f19a2 0x334c0828cdf0176 0x2ee4e980ff108a) (w 0x1a4c05580532055 0x20f205ec1cd0106 0x21ccc83b013a 0xd1c7a5443f966a)) (q (w 0x1fc6398175065a 0x15b21a3c15f197e 0x36c2238f1d03f2 0x11c620284d1181a) (w 0x10fa25ac09d0e15 0x28fc028880508e2 0x212c19c86170f52 0x2132028c4b5107a)))))))) (q (q (q (q (q (q (q (w 0x1eac35980bb8176 0x14441d892b1852 0x14630b87a909b2 0x12646c38d110a15) (w 0x1bf416b443f8fd2 0x31cc2238ce300ba 0xd7c2858487084a 0x4384860d100a)) (q (w 0x10fc41d8405166a 0x249c3d4892b00a2 0x185c3d586b30f42 0x2a1418c84b5107a) (w 0x185c3d48a3f0672 0x185c3d48a3f1532 0x1fa2028cd270672 0x1acc801849f0176))) (q (q (w 0x185c3d48a3f0f56 0x349c7a280510672 0x2ee19f8dba80a3 0x80a16bc0db0001) (w 0xf9c24b8189108e 0x210c4228817109a 0x80e41d8497005e 0x121afc84b0716)) (q (w 0x1a5418784ff04ae 0x1d9c03580650e12 0xf9c26c85091946 0xde401788451b2a) (w 0xc2417c816c887f 0x1fa424f8683088f 0x10fc00080db1a9a 0xd7c22c84051b52)))) (q (q (q (w 0x274c66d435f9096 0x1fa422387071256 0x36e00080db1a9a 0x285a21fc0e71071) (w 0x406d843f11aa 0x10fe1af884b13a6 0x1ca43228cdf12b1 0x21142c7843d0e5a)) (q (w 0x10f6626833f0716 0x2b0c35780291b59 0x1ca47808cdf020a 0xa61c5884506ee) (w 0xa446983db0865 0x210c626833f087a 0x122c3b743db805e 0x1ca466f81048867))) (q (q (w 0x111e26f900e887b 0x1eec359892b087a 0x211462683db0f7a 0x210c19f84330716) (w 0x3a401443db805e 0x1acc3ad844701fe 0x10cc1ed874911d6 0xa60178843067e)) (q (w 0x17ec01188d30c81 0x1a34144828d0916 0x1c04475896311da 0x8c469043db8dfe) (w 0xc2418785fb04e6 0x1c1c1448e990916 0x1ac44b1868d11d6 0x10fa219c6ab0d52))))) (q (q (q (q (w 0xd7c41e884b0052 0x1d744e98cd88053 0x69e41e81a7124e 0x212c1af80291076) (w 0x367427d89528053 0x213424b80c886bf 0x3264258a9b0002 0x3e4202835f02dd)) (q (w 0xd7e064883b0052 0x1a3221fc9970001 0x111e35584330936 0xbc421884501b6) (w 0x11c60d3883b107a 0xde10880371d31 0x1a1c1a280230779 0xdc3fd894b040a))) (q (q (w 0x122c24d83db061e 0x57446082fb05fa 0x3a4426862b01b6 0x11c407f810501d6) (w 0x211441e81a71076 0x80a01bc02f1086 0x212c01b835f08b2 0xc6c1f0897081b7)) (q (w 0x116441d849701b6 0xde425803706be 0x254a064c0c91075 0x57623b80db89fa) (w 0x57467f833914ed 0x121c65a83190052 0xa601b80c919ae 0x69201bc27b0001)))) (q (q (q (w 0xdec3f286270a9e 0x3262138609085a 0xa220d2c4330209 0xc3c1188e991f66) (w 0x3abc42141a78612 0x20f44268203805e 0x32dc05542058052 0x29cc000415982b2)) (q (w 0x292c7fe895284f7 0x244327435f89ee 0xeac0ab815b1ffa 0x49c65b8152877b) (w 0x4f427c8b54824f 0x3040618a49024e 0x2c4056802d0e5e 0x9021edc163100a))) (q (q (w 0x4c40b180b50436 0xf6c02781268437 0x4c40b188050162 0x34fa058c21b01c2) (w 0x58c05180cb1492 0xfbc1f8895309e6 0x2f3c15688408147 0x3f9c4258dd71076)) (q (w 0xb940008f9501a6 0x24404a8d4b0e5e 0x254c27980a302b2 0x4c405883f107de) (w 0x28e0b188050266 0x19142d2836f137d 0x18a45e784a51082 0x104c4ca84851096)))))) (q (q (q (q (q (w 0xfec54f884c8163 0x14644258787107a 0x13cc40280b1096e 0x35344ca82f28163) (w 0x89c058883b05b6 0x55c168820b043e 0x25439780c70182 0x1fa40b188050122)) (q (w 0xfc44a984f30146 0x13c0ac40b187de 0x2924720808d0e5e 0xfbc4a984f30162) (w 0x28c0b1880507e2 0x173c62285ec811b 0x230c02488808163 0xa2c01181048183))) (q (q (w 0x83c7a840c78e76 0x3860f1830f0c86 0x49e39e87bd14b5 0xc2412b82cd05fd) (w 0x4843848817061e 0x63400041318d82 0x56614c80008267 0x20c6c29d0001)) (q (w 0x2364000420f91ae 0x90616080008437 0x2145c29f0001 0xa0c06f42998542) (w 0x38e14180e281bf 0x2068c0d10001 0xa4c00040d581aa 0x37606e80008527)))) (q (q (q (w 0x20c9c1930001 0x9dc000429d857e 0xa7e14182ee84ef 0x2147c28f0001) (w 0x66c0004195832a 0x67e0cf80008337 0x682150c283058d 0xa0c17941a18506)) (q (w 0xb061758000857f 0x2163c2e90001 0x23a400042e994f2 0xbbe4fd800085d7) (w 0x2179ca0b0001 0x2a3400043db954e 0x109e53f800087c3 0x2219c9d10001))) (q (q (w 0x2fec00044719736 0x9be137800088ef 0x2242ccf90001 0x3414000416d82da) (w 0x12f66a580008973 0x2264ca8b0001 0x279400044cd9aea 0x13567058000899f)) (q (w 0x39f2286c5510001 0x2e74000450f8506 0x149643a80008a3f 0x3eda29bca050001) (w 0xa0c47f453f8506 0x11e623c80008a8b 0x3fea2a3cc090001 0xa0c0ec454b8506))))) (q (q (q (q (w 0x15364a8800083b3 0x6ba2a7c2830f29 0xa0c0b841af8506 0x93e127800082e3) (w 0x22a8c2830d91 0x3c000456f943a 0x15d614185d8801f 0x22bcc9010001)) (q (w 0x2be4000457f8fca 0x75e0eb80008b03 0x2066c2830199 0x302c000428386f6) (w 0x6064800086f7 0x326442802f10fd 0x161607a80ef0ec9 0x121c75a896b14a5))) (q (q (w 0x163e32d865d0b46 0xc742d0c7090711 0xf9c2f388e70f2e 0x16d64898cf2863b) (w 0x16fe0648183111d 0x252a2e1c7e71359 0x23b47668ad90b62 0x39c57645b18b4a)) (q (w 0x115c202814e8b97 0x27c047830c829f 0x27e0c28776811f 0x6166308b1f0835) (w 0x1c0c4758ae904d5 0x393c652426b8dfe 0x20ac48287671806 0x94c80886a90d66)))) (q (q (q (w 0x22fc13582e1119a 0x23b40a1426b91f6 0xc4c187414392c6 0x16640a187010612) (w 0x407a170c62b0c5e 0x23b45b882d30cae 0x2292189c6110f42 0x1cda20dc8871062)) (q (w 0xca476545998306 0x101422b8e391b3a 0x1b8c3aa84e88ba3 0xb8e17187fc89d3) (w 0x174e228851308a9 0x17664b189271545 0x241447b8c95198d 0x95c12e83dd07c6))) (q (q (w 0x3ad455d88e70eda 0x17ae2e38535063e 0xaec17c89610c85 0x18ac5878ba10352) (w 0x3a5a2f7c5a50b8e 0x125c10043d787ae 0x169410046198b4a 0x18ee13289468403)) (q (w 0x5fc2fc85430009 0x150e146828902f6 0x4620484070021 0x2d3202dc05b199d) (w 0x101e32486450bbe 0x102610d856f1a8d 0x33476b800f1085 0x10ac03f8b3b07f2))))))) (q (q (q (q (q (q (w 0xcc406c87cf1c9a 0x13140738d471b86 0x184c3d586b302c2 0x2cf2066c217107a) (w 0x23b4417839703c6 0x24143158b6f0f42 0x108a320c6130f3e 0x21145b7882f03c6)) (q (w 0x184c3d088ed0c56 0x33cc27382fb05fa 0x12d4309879f120a 0x10dc200864083c7) (w 0x23ac0f18667067e 0x219425a86130f3e 0x1f3c1ec8d8e83c7 0xc645c383610847))) (q (q (w 0x39c2298339084a 0x115c20284f701fe 0x28fc3d586b305b6 0xeaa320c6170f52) (w 0x219407f82f901ce 0x1eac35987350f9e 0x240a320c6410c2e 0x21341df8b7105f6)) (q (w 0x1c24184879f108a 0x20f425a86130f56 0x31a325c7e90c82 0xbe415083410ec6) (w 0x334007836b153a 0xe5c6fe8c6916f6 0x2dc416983131082 0x28f44218bc31872)))) (q (q (q (w 0x213431583bf03c6 0x14043068413108a 0x23b434a87090092 0x1e7c48288eb0f42) (w 0x1eac359864b0236 0x190441e84b50c26 0x31c2cf883e818f 0x13ec06d40cd909a)) (q (w 0x1014028823281b7 0x31c41f80cd107a 0x3c47e88116818f 0x33fc22884fd01ee) (w 0x31c4248459080a 0x1f3c12880ae819b 0x26343c68dd516fe 0xbc42185c7182a))) (q (q (w 0xe9c765839b1082 0x3f441ac842500a6 0x13f406d883f109a 0x116420284f709f6) (w 0xbc06681cd0672 0x101467480c71092 0x336063884908b2 0x20fa06dc3e71bbd)) (q (w 0x31c4248029042e 0x1dec3c54029819a 0x31ec3de8a3c819b 0x23da078c62b0d2a) (w 0xa0c6aa82f91cbe 0x90401788430002 0x613b80c71092 0x296417c84091081))))) (q (q (q (q (w 0x1f0c38488ed0612 0x31c42482410f96 0x194413d411784ee 0xbe410d8d531a8e) (w 0x121c26281170cd6 0x117412082770002 0x210c2e3862b0c7a 0x60638849005e)) (q (w 0xeac2f480891a8d 0x2cbc0b1809707de 0x19ac80b87cf05f2 0x1e4c59f8bc31dee) (w 0x1ec43dc8709120a 0xb6c32283af0f7a 0x18ac014883d090e 0x212401788430b8e))) (q (q (w 0x108c2f34089818e 0x1ee43848793167e 0xbf459786430f7a 0x3bdc335901709ce) (w 0x1174014883d162a 0xbc42185c70c56 0x22604480c71092 0x1f143be8d9b0f15)) (q (w 0x171c00080f10112 0x20f40178843108a 0x213406388490052 0x1f3c6b4884c8003) (w 0x130c29581631fe2 0x210c00081490ce6 0x1174014883d005e 0x20f2000c0c71092)))) (q (q (q (w 0x213406388490406 0x6000883f0052 0x212401787571085 0x20f400084d9018e) (w 0x40ac59240018052 0xd7c294895301ee 0x59435a84f71ffa 0x20f442487cf08b6)) (q (w 0x15741e0860f1baa 0x1e4c3e289810b8e 0x1fa424b883f0f8e 0x1f0c4768bb3094a) (w 0xa6000883b1c7a 0x323c7308b7304ed 0x8d42fa82f9009a 0x2c5433780cf0352))) (q (q (w 0x2414456879318d2 0x1e7c3d38695131a 0x171c42286110f56 0xf9c12e8b388113) (w 0x13422d8e61107e 0x263445680cf12fe 0x3bdc0448849108a 0xbf417c8b150be2)) (q (w 0x20f42e3866f01f2 0xa1c10a85e8818f 0x31c6d0411784ba 0x17d417c80f9087e) (w 0x21242e38b150cde 0x20ec2cc883d0112 0xf9c71b41e38002 0x13422d8e61107e)))))) (q (q (q (q (q (w 0x18cc450856312fe 0x20f42e388450be2 0x20f46cd897e8407 0x10fc000883b0b32) (w 0x116c58c883e8467 0xa0e41e80891092 0x21242e382030466 0x1f2c34a883d0112)) (q (w 0x1f1c3c987c50efa 0x441d859903c6 0x166408c42038052 0x398208cc0011076) (w 0x2d042b18233809a 0x19cc06d883e850f 0x21244258d9b0a8e 0x1f2c34a883d0112))) (q (q (w 0x1df414385f10506 0x21142e381e30f8a 0xa0e000883b0b32 0x10cc105819b05d5) (w 0x391c143c24108e2 0x22442488050592 0x2de414142db907a 0x46410182f905b6)) (q (w 0x78c3e586950e12 0x441d85991096 0xa3421f41198052 0x85418382f901f2) (w 0x171c08c825d0bd2 0x1c2441e80891092 0x1f1c3c987cb0d2a 0x441d859903c6)))) (q (q (q (w 0x3cba014c84d0052 0x200c52f408985fa 0x3c150828904e2 0x24143d586950732) (w 0x2124000860f0f3e 0xa44268843005e 0xbc7a288488053 0x441d884b092e)) (q (w 0xe2c02287848233 0x154c2aa803d0666 0x1e4c62f853d0b46 0x184c26e84e30f4e) (w 0x18f400088490052 0xbc29c81190b8a 0x11940c74045909a 0x20142a98555007a))) (q (q (w 0x1404014853909b2 0x82a01ec001005e 0x254c31a80d70b12 0xd3401e85b90b6e) (w 0x201408c80450aee 0x27fc4a9403d8a72 0x20142dc85b70416 0xf742f340458a72)) (q (w 0xb4c61784e88233 0x1144258ecd104e 0x249c47687930b12 0x211430787a10f4e) (w 0xbc424842f0052 0xd3401e80011076 0x1162d185390aee 0x1e8434a8927159d))))) (q (q (q (q (w 0x5e4007860f0f56 0x1142a985550632 0x441d802f1092 0x5e456740458a72) (w 0x63e2a985550632 0x63c2d188330bcd 0x1eac34a884508de 0x1e9c3c987a1124e)) (q (w 0xa4000883b0c26 0xbc4248539085e 0x3c02285c5007a 0x15c46f882b8807b) (w 0x11600787ab0d2a 0x182415b82f910c9 0xa426c804508aa 0xbc424803d0c2e))) (q (q (w 0x3c01782a101f2 0x11638a8d0c807b 0x1d7417c85d9087d 0x1bac4118a230312) (w 0x626000883b108a 0x62412e83bb16fd 0x62607c88430b8e 0x317c5978c291c75)) (q (w 0x1ea43d3892b0f26 0x138c0c488490c26 0x441d83e709ba 0x1a820c7c8430b8e) (w 0x1d542f685e70422 0x211448c84eb07c6 0x1e9c3c985c7085e 0x249c23741e38c1e)))) (q (q (q (w 0x212430780290f42 0x78c101c0011076 0x212429e8029031e 0x40720f1c03d1086) (w 0x316c1ee83190a66 0x28fc3c981e31e7a 0x1e7c3d487a7131a 0xa4424858d0c1e)) (q (w 0x78e01e88430b8e 0x116c592847d06b1 0xb4e17c8d928507 0xb6e2e3898d0b22) (w 0x37543e781632049 0xa0c4a982db0f1a 0x171c26c83af076e 0xb5216dc45b1086))) (q (q (w 0x58c23385290d6a 0x20fc21784d909d6 0x1f3c10886a10eaa 0x21146ea85ed0bce) (w 0x1e5a108c83f08b6 0x1e344c682d3193e 0x84216ac45b0b8e 0xb6c16a8dd50846)) (q (w 0x63c41f81e308b6 0x171c01484d90a7a 0x32520c7c03d1086 0xbec42185c71cbe) (w 0xbf412b894683c7 0x38dc45042118b8e 0x210a189c0b105b7 0x171c18943418422))))))))) (q (q (q (q (q (q (q (q (w 0x1e4c3cf8905131a 0x80c48c43138f4e 0x183c18983b307c6 0x210c21788451092) (w 0xf40f1818f0682 0x108c2f642038052 0x116c16a82571baa 0x210c2e384d90406)) (q (w 0x78c0c78341107e 0xd9a01ec029007a 0xf4426418f9bf2 0x78e0008399007b) (w 0x80e3e78ff11ad1 0x444041808d0279 0xccc6a389530ada 0xac4bb84bb073a))) (q (q (w 0x4402852b0a52 0x38c264408d82c2 0x351c0a080130ada 0x201430e802b0862) (w 0xbc4218203011a 0x20fc41e884d02c2 0x401e8295040a 0xa426c81e31092)) (q (w 0x4f405181388057 0x254c2b681110106 0xfc41f78d470666 0x80c015852d0062) (w 0x5840178843100a 0xa54102883f109a 0xf441e81e31092 0xa601484d90002)))) (q (q (q (w 0x18ac0148b010fd1 0xf441e8599109a 0x1662014c0011076 0x2fd46ea402b9cea) (w 0x366407387cf1a76 0x171c777895308a6 0x14bc0178843109a 0xa0a018c45b0ed2)) (q (w 0x113201ec02f0706 0x2e4c54f87b1131a 0xc4339884b0c56 0x116c42685c7007a) (w 0x441d88430fd2 0x4c40934031805e 0xc441e8599176e 0x441d87e9108a))) (q (q (w 0x20f2018c029090e 0x13dc01788430076 0xf64c68d928077 0x2360388a451ba9) (w 0x210c2e381630f9e 0xec018884d005e 0xc420788488063 0xa424380011076)) (q (w 0x28e11c88108077 0x3fc0828043100d 0x1eac3d086b3124e 0x212424388450c26) (w 0xebc000883b0062 0x212c26384b712a6 0x2132018c0290076 0x104403403b96e2))))) (q (q (q (q (w 0x441d8845097a 0x212c01d8848824f 0xc401484870996 0x5b42648f648077) (w 0x212c0da88050482 0x20ec01484870996 0x133421841318002 0x212c0da82770482)) (q (w 0xbc01484870996 0xec000883b0262 0x3fac01440318062 0x20fc31e82051092) (w 0x8440c4403b8062 0xbc42185c71dee 0x24144c0860f1092 0x166441e875b0ebe))) (q (q (w 0x142c098c0011076 0x12fc2698953075e 0xa4243803b1096 0x2134018883f07ce) (w 0x69c4b3834a8283 0x300c61487010d56 0x211423f85d91b4e 0x504000883b0fd2)) (q (w 0xc441f8029090e 0x7d40854141909a 0x1b9c37686b71f06 0x10741ff83fd0636) (w 0x1b0438488451426 0x369c3d089270f56 0x1ea44958029090e 0x2134018883f0c26)))) (q (q (q (w 0x1fa4000883b1092 0xa2c0288bf68217 0x5746dc872f033e 0x166441e846508ee) (w 0x249c0a081270582 0x1ea44958da70f42 0xc441f88490c26 0x121c42680011076)) (q (w 0x42c25f84d312a6 0x14601d884b0052 0x4c448284e3018d 0xa42438a230eb6) (w 0x441d803b0b32 0x1440178843109a 0x3d3a014c031107e 0x252a018c41d071a))) (q (q (w 0x137427183e506ea 0x31c3c98bdf1dee 0x1d84384898d120a 0x14d442287670eb6) (w 0xee2e380291082 0x14627185030905 0x10640238ea70e9d 0x83456f8727083a)) (q (w 0x31a427b80f9025a 0x249c08d8805108a 0x2e1c3e7879f120a 0x14043d48a3f06de) (w 0x441d86170f42 0x11e31e80291082 0x3c0c37c8e7b0b61 0x23b42d2862b147a)))))) (q (q (q (q (q (w 0x31e3d387930f42 0x1e8447289271af5 0x11a4023883e8217 0x249c1b78ca71802) (w 0x185c063884b0f42 0x441d80291082 0xbf478b4127908a 0x4c630b810b0f7e)) (q (w 0x169c2ef86e30089 0x3bdc17d88f70216 0x10bc42281310c66 0x1ea451f879f120a) (w 0x2104000883b0c2e 0x340c41f40458052 0x49c0228f3d008e 0x1ea44958a3f06de))) (q (q (w 0x210430b80c71096 0x2114000883b0052 0x239401d4045909a 0x5e47ab403b8eba) (w 0x1f0c30e88e502b2 0x180c314866b19d2 0x198432f87fb0c02 0x142424384d919a2)) (q (w 0x169c2d4803b1446 0x21342e388e70b46 0x21141f382050582 0x210c29a836f085e) (w 0x2124014802f1082 0x160201dc001008a 0x162c01d883f08b6 0x1144248029005e)))) (q (q (q (w 0x8dc156884a8077 0x2104000883b08b6 0x2124014802f0b16 0xd3a022c03b008a) (w 0x2104000883b108a 0xec022883f0052 0x11677c87408077 0xddc3698e351ac1)) (q (w 0x18ac27284e716a2 0x10dc7198c2d109a 0x1664422833f008a 0xbc421853507f6) (w 0x441d809d1092 0xa4420803b107a 0x1dc41b78a628077 0xbc42186490f6e))) (q (q (w 0x12942d283991092 0xa4420842f0b32 0xec3f480011076 0x12942d28184808b) (w 0x20fc22d82371096 0x21041b7858b1582 0x1fa4000883b0052 0x210c022883d0076)) (q (w 0x2664084403b805e 0x1e84359892711ca 0x21041b786170f56 0x2124000883b0052) (w 0xebc00d40018076 0x121c26384b7100e 0xee27c8d8c8053 0x1163e0802f1e85))))) (q (q (q (q (w 0x16fa023c3c71ac9 0x31e017860d0b1e 0x3f8c32e8bc11fe5 0x5a460a410b8986) (w 0x4c606c8346824f 0x390a0a0cd230569 0x38f44628ef705fa 0x1e7c48285c71d2e)) (q (w 0x18ac3d088ed147a 0x3ec0e08d3282bb 0x26344828e8882d3 0x95c11941858b8e) (w 0x67e29280008313 0x39520dac62d040d 0x9d40bf8543139a 0xa2414685f904e6))) (q (q (w 0xcdc0ff87fe8383 0x22240c1889883c7 0x233c54d888883eb 0x80e04e888a83ff) (w 0x66c2c28f65056d 0x205413b82e904f6 0x172c238419b8482 0x904130819b0866)) (q (w 0x16843cb419b902a 0x8161308ddd1672 0x223c2e3891d0001 0xf9c59c4207805e) (w 0x223c00085c704c2 0x271477d4211805e 0x377410287910726 0x224410382110a06)))) (q (q (q (w 0xbc44785c70002 0x3dac35742059132 0x68c4dd81050ac2 0x702103c26100e6) (w 0x1c044c689631e5a 0x223c44889ad0dfe 0x162a108c001005e 0x401784270336)) (q (w 0x844102888b0ce6 0x10fc077801c8337 0x8467b2820582da 0x2054175827b0266) (w 0x161423842838336 0x50214ac193058a 0xa3c0db8211005a 0xb1c219829507c2))) (q (q (w 0x66c40a82c50506 0x1d9c6e683888283 0x1acc45682118e0e 0x6a407f86a90d62) (w 0x282413e82b501ce 0x46c287820b0a7e 0x334428442838586 0x2394495854118d6)) (q (w 0x1e0c3bd87810e12 0x161c44685351742 0x22440f381f10352 0xf9c017888f0b8e) (w 0x1ac4359821083e3 0x7c40308ca3020a 0x303c3eb828304d2 0x223c40a889107ce))))))) (q (q (q (q (q (q (w 0xa0c10f82c3005e 0xbc44788151122 0x39c13886ac83e3 0x6dc1818ba9056a) (w 0x7c43f882e50586 0x50444c819b102a 0x398411c835683e3 0x2e8460a8ef7009a)) (q (w 0x3b94380877b0f86 0x223443c853508f6 0x19cc1618e9d17a6 0x72444881f11116) (w 0x223c44c85c70336 0x2232026c141005e 0x104c0fe845f0f5a 0x1a0f8c8910a02))) (q (q (w 0x357c2ad40078b72 0x3fc19881970d5e 0x205450480e70b0a 0x7c443c83e70b0e) (w 0x223c44c85c70282 0x1a0fec19b005e 0x7f42dc81910842 0x21e402685870f5a)) (q (w 0x66c44c814103e2 0x263480c80fe800f 0x1d6c12b86b30d2a 0xf9c5118d3d0ece) (w 0x35c45d7891e83e3 0x1fec67641fd8b8e 0xe2466886290dfe 0xc742d185a70cbe)))) (q (q (q (w 0x11ec29a83e703fa 0x121c0f841fd8b8e 0x2244003888d03fa 0xbc44788990b8e) (w 0x48a003c141009a 0x1cf405a86c100f6 0xa428c851d0fe2 0x18444884870996)) (q (w 0x1c43eb8f7f00ca 0x31c31b831f054a 0x134661845d10f2 0x222c3398e9d111a) (w 0xa60cd8815000e 0x1f0c37c84351741 0x26642d1877b0f1e 0xa9403280290cc2))) (q (q (w 0x11ec02681c91122 0x117443c831f0b8e 0x19cc74e888d1986 0x2264003819b1116) (w 0x1e017888f0282 0x2972014c1950001 0x24b47c08489092a 0x2494000404d8c76)) (q (w 0x50675780c8818f 0x22743ec82630c8d 0x3c9c0224195914e 0x66e0f68000808b) (w 0x1baa0f6c4fd07a9 0xc2418782fb04b2 0x8c400241f184a6 0x1c2434a83091d32))))) (q (q (q (q (w 0x31b43ce87ab0086 0x27720fec61316ea 0x28c74b4211893e 0x26344828f03147a) (w 0x122c3c7878d11da 0x14d448685e70936 0x171c1f3862b0b4a 0x87e017888e8147)) (q (w 0xb7211cc34d0035 0x3efc647425397a6 0x14cc596425985f2 0xa0e02481f484c7) (w 0x390a147cbcf0cbd 0x1664060429598ee 0xa9622e84408183 0x161206bc63901ad))) (q (q (w 0xd0c2df42d581f2 0x7b627b81ec8627 0xac20a8c1510b31 0x3405342b181b2) (w 0x29e0b18976801b 0x94a01dc1630075 0x2c042cc42539cca 0xcce5db8598863b)) (q (w 0xc5a19bc40d0cf5 0x57c0a34317805e 0x5e2e78016828f 0x2f0a153c48b054d) (w 0xfb419743418c56 0x26604c85da865f 0x21a3c31f0f35 0x4cc000426984d2)))) (q (q (q (w 0xd2e2c380008267 0x21a7c5830001 0x99c00042c38586 0x7960f2800084cf) (w 0x203bc0770001 0x64c000407580ea 0xa7614e80008327 0x20efc1df0001)) (q (w 0x6fc00041b7836e 0x6f60de8000837f 0x20c8c1910001 0x6ec0004197832e) (w 0xb1616280008377 0x20f4c1e90001 0x7ac00041e783ce 0x71e0e481c68003))) (q (q (w 0x16320d0c1c90341 0x7242c541eb8392 0x1e60e4807886af 0x6820e4c1c90541) (w 0x88e2a985570446 0x50a150c1bd0af5 0xa340bc85590b46 0x19e5b2806686bf)) (q (w 0x363fa800d0fb5 0xfc400e80d90761 0x2ac17380b50122 0x388c02540ab898a) (w 0x9a403b80b48097 0x8c7c840818102 0x184c0fe8b750f56 0x40a434341fd9186)))))) (q (q (q (q (q (w 0x10c01180c485cf 0x8b407f828d020a 0x20b445f82e50582 0x31634a86b30e12) (w 0x48c01081830011 0x126436081210172 0x3fc08280430ffa 0x1af2004c6b3018a)) (q (w 0x9401082850bf6 0xbc45a40218046 0x138c4114023917e 0x252a062c50b0a12) (w 0x126c27185030162 0x1e0406740b18c56 0x36421540cf8f92 0x22140c1c405065a))) (q (q (w 0x21e2116c379195a 0x1014470428589ee 0x1f842ce8b108583 0x32140f5855a865b) (w 0x3ab21b5c45d0656 0xcfc3a186d9189a 0x23321b7cff900e6 0xdba1bac8b9174a)) (q (w 0x1e441ba436f938a 0xdac2d1826106de 0x225445c853d0826 0x1174260832b0582) (w 0x95c1668af486d7 0xc3c18480eb04ba 0x1ff462680ff023a 0x23ac35886bf0e02)))) (q (q (q (w 0x1bbc37b8963010a 0x22fc28a828d0fc2 0x2cfa08ec07b067e 0xdd63f0832d1bb6) (w 0x4760bc811d0051 0x3134025c04b01fd 0x1c0c475898d15d2 0xada1c1c33f0dfe)) (q (w 0xe3630380e7053a 0x23ac585872d1485 0x3fc35586a911da 0xc3c18482f9071a) (w 0x35400e80410706 0x3a92020c533067e 0x58c7b2815305be 0x37c2a582bf0186))) (q (q (w 0x1f8404280870082 0x181c72680330a2a 0x20b408e8559179e 0xdac44a88b9067e) (w 0x232c260832b0582 0x1a7c047403388ba 0x66439180e70e12 0x1f842ce832d04ca)) (q (w 0xf642918511101a 0x1aac35d811e8083 0x3d940ab8107020a 0x21404381630ffa) (w 0x3a466f85fd0fc2 0x136403d882d01ce 0x22fc27384e50e52 0x150203dc3c10716))))) (q (q (q (q (w 0x1ec58580878dfe 0x1bb4370874d0952 0x171c1e084e709ca 0xeb4019863d119a) (w 0x22fc20985010716 0x225445c833f0082 0x1174260832b0582 0xa541e0403386fa)) (q (w 0xbd4144819e8083 0x10417f82c90596 0xc3c184825d04ae 0x22fc3de87090d2a) (w 0x1ee78188ca8083 0x1c442f3871d2035 0x252c374832507ba 0xc3c12e825700f6))) (q (q (w 0x46203dc8bf0a7a 0x313421e80df8b92 0x23ac57481198f26 0x1ec37f87030e0a) (w 0x1924249833f117e 0x10646587fd0082 0x15b203dc62d0c85 0x38cc19684d901ce)) (q (w 0x1edc47589c511a2 0x20b4200807b0f62 0x11741608895067e 0x1acc475811880f7) (w 0x4663de87b10f72 0x1ca438983dd2035 0x1ac0328cdf0d12 0x47e2558648823b)))) (q (q (q (w 0x140408e836707ba 0x47608d88bf0826 0x104c28080df023d 0x47206fc11b117e) (w 0x1e4447589c5189a 0x1ec08c80df0f1a 0x22fc29e84130082 0x232c1608895067e)) (q (w 0x99c67a404188ba 0x16dc2dd804080f7 0x22e41c580330b46 0x1304195845d06d6) (w 0x6ec79082ba8067 0x233413286a68083 0x14c02b80af0fc2 0x14e41bc82a115ca))) (q (q (w 0x37ec7e14053869e 0x16dc0b588cb00a6 0xd3c01f8d510b46 0x1304160853906f2) (w 0xcac22e803306fa 0x1c044b1835e807f 0x14e474088cb135a 0xb0444a803f001e)) (q (w 0x117401984c10656 0xfe01a81a08067 0xc4a029c02d00f1 0x15e2178e810092) (w 0xae417c860715e1 0x6f434880e70576 0x185203cc90511d6 0x36744e040af82ba)))))))) (q (q (q (q (q (q (w 0xe8a06fc4051a92 0x34d46a4411981b2 0x14e40cb81b8823b 0x5f420a411f869e) (w 0x4546238f030c5a 0x23b413085a51466 0x26b438287930e02 0x5ae1988afa822b)) (q (w 0x3db426c81a91975 0x171c4c689051e52 0x6e636a81d282fb 0x74e4eb8d770039) (w 0xa5606e842907c1 0xce426c8ec91829 0x4720b7cd4902de 0x9140e3411d880a))) (q (q (w 0x9fc0798db5056e 0x6e645681b88543 0x394215fc1b70415 0x1ef44688827036a) (w 0x227c39e87490f2e 0x267a160c3fb0b32 0xb265d9864318e2 0x2e92165c5c701e1)) (q (w 0x164216fc5c71af2 0xbd62e3898d1126 0x86a17fc029099d 0x64c099876b1eca) (w 0x11c4219421b9032 0x206410d876b05d6 0xcb406e83e0865b 0x5ce21781730436)))) (q (q (q (w 0x229c043c2f5010d 0x39c07580e90d0e 0x227419f889f13de 0x7e00f8173005e) (w 0x3c04375872d1d75 0x1e343e384491dee 0x1e044c6877f0e8e 0x171c19f8d8908f6)) (q (w 0x21a10dc3c109ce 0xbd435489ef12ae 0x21e19f889f0ed6 0x229a196c07519f9) (w 0x22740b9801f010e 0x32dc0f4401f805e 0x17545e54087856a 0xb0c00f417385fa))) (q (q (w 0xa367c9828c803f 0x3ac1a48acd00c5 0x1a40bf89b68693 0x100411d886a80d3) (w 0x8aa11dc8d10bf6 0xd7e0c8808304d2 0xdae2dc81910aa9 0x79a174c13305d1)) (q (w 0x15e21bcc1bb00ea 0x3ee14e81bb01f6 0xb1e14e82c705d1 0x2b2174ceeb06ed) (w 0x11b2056c07f00ee 0x24c00d437d88d6 0x24e37280b3010a 0x2ce1f883ef0035))))) (q (q (q (q (w 0x17dc69c40938126 0xe360d48b8e8707 0x19221afc5b906bd 0x96c0da87290b56) (w 0x23b4555812a8733 0x79a095c497124e 0xfca0f3c2b3196e 0x2d41e4822b073e)) (q (w 0x9a405a422b8106 0x3cc2159c15f0106 0xd4c0df807501ee 0x95c72386ea837f) (w 0x1c243ce877501c2 0x1e8447687ab0d2a 0x38630987a91256 0x17a42f382511305))) (q (q (w 0xe6e7f4865e86a7 0xc321cec207111d 0x1acc0e1425984b2 0x185c3d4892b0f56) (w 0x1d403b801c8387 0x74042832c80ef 0x5d2098c1310036 0x2f466640d981b2)) (q (w 0x5d6096815f017b 0xe221cfc9891111 0x2cd21d1cc5f072e 0xe7c51143a7885e) (w 0x8347b28df28763 0x13f409643b3802a 0xf1e5dc81c68777 0x16e44f583bb0035)))) (q (q (q (w 0x7ea1ddc0150b6e 0x17466641fb802a 0xfc147405d838e 0x4fc2ff8b231676) (w 0x9cc510403f8cbe 0x30c4f980e2827f 0xb9478e85bd027a 0x2140af83031eca)) (q (w 0xb941cd40c3802a 0xaec301827d036e 0xebc00d80c3056e 0x30e00a825105d2) (w 0xc9438089630765 0x1f8c0618947061a 0x4fc02680f913d6 0x12242438413085e))) (q (q (w 0x1724277404d892a 0x14d42d188e70dea 0xb94459886f0cbe 0xaec30181b711ea) (w 0x121c21780f9056e 0x541f384950912 0x83413e82be8187 0x30a147c2b70576)) (q (w 0xb0c45e804d05f2 0x10bc02c88cd005e 0x36a026c497119e 0x252a061c4e30b9a) (w 0x1c042e789630766 0x1bb41748541128e 0x33442e68d70857f 0x8342d187fb1296)))))) (q (q (q (w 0x6dc172820b0cbe 0xadc15d860304fa 0x5417e82fb05f2 0x4fc06182be8737) (w 0x10bc02c80f90736 0x1254244848707ce 0xeec3f042bf809a 0x22e4457873503f6)) (q (w 0x1c0c2e38ee515d2 0xba42a089470e02 0x164061813f0dda 0x3e42808679085e) (w 0x31449580ce8187 0xba437584e3067a 0x2ce2062c3e704ba 0x171c06286a50b42))) (q (w 0x31617e82fb07ce 0x113c00484d91fb1 0x323c2a486090cba 0xbe406288b9037a) (w 0x119433c80f90186 0x140424382bf0586 0x16424a84890826 0x261f3804d085e))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8560081975006121230376),(2,93091199058786144848232452),(3,139104932773974),(4,5131981991395531406129043448700968),(6,1026901535856230416),(7,15504023604),(8,117112150016204),(10,163),(11,4686036005705858367546),(12,68725181423645),(13,14631420108),(14,9798992004),(15,9335174020755993845800),(16,3394583744669888356357),(17,8053940326),(19,10773348923201055662093),(20,125905154768936),(21,47834460495901),(23,2040039),(24,102769025321356900939997262),(25,8449622214986440482936),(27,12013690932),(29,1153045214430617745),(30,124829782202474919092928615),(31,344404972195081936976708995443426884755497),(32,74960411407591575791796264),(34,4645228938148338070026940874424422),(35,1044962122311278799),(36,139102516093015),(37,886449696736175971303243792390),(38,4361106816043035723893783497449512),(40,500916747833382032767538443242131784417324),(41,81922811281449),(42,113260906021007),(43,1139477233024032821),(44,876630),(45,109414159106183),(46,69521425950599284870406185),(47,1026907036435193956),(49,153937466695687),(51,455615735456476973395154903063),(52,29140279697413),(54,1040449723772059783),(55,335889),(58,79723788034088),(59,80274080735272),(60,124830114099704672834740264),(61,7674633752568625463336),(62,1207024624592855044),(64,7674624745369370665000),(67,574461306762596789910957735976),(68,210015244501039),(70,901137),(71,6491044579651192404832099579863048),(73,557138910629564697202163515527),(76,69521425950598187573313671),(77,1121521665903853652),(78,8120885333),(79,563006585048571949),(81,4686036002956676735073),(83,1013430876934627473),(84,210569697861685),(85,4564069576477001145677924887789704),(86,62870046285209169761968168),(87,4686036011203215286359),(88,520012603719175615015886780221611131224108),(89,123709689569425),(93,15238334719805694337064),(94,4665503919204838135875852070789265),(95,8377333391694153308158770741952531),(96,68177841971287),(98,314468810313172555329257963583),(99,1121522215793655848),(100,116556286443604),(101,8302021207809422663822),(102,1873567270887506007),(104,86321663205428),(106,117107988783156),(107,120960977658043),(108,8449599695888791609477),(109,572017632325910590),(110,117107988668468),(111,69521204589672050697109654),(112,4612231012262926278709),(113,954845044417790005),(114,125350835552297),(120,11400659863432038531159),(125,118206560108584),(129,427889798121070600),(132,881516076996489590781547806760),(133,77380587534781988810170556),(137,1445725307763671102),(138,68726389776425),(139,13578190807412156809261),(140,75263823593770421912314005),(142,8486475169637701173382),(143,1040457422299242536),(146,138552828133500),(147,4686022490508392906822),(148,68726255427613),(149,229256563794005),(150,8191322737215798485137),(152,36225824130628465555026617768793481256),(153,95118829191208),(154,117108525670534),(155,572025879401316414),(157,462801633372736456280669692492248284061700),(160,7821991510382733877332),(161,229256563884085),(162,1139547059529613432),(163,8117526762517462917254),(164,138555177050236),(165,8389402701),(166,3481929),(167,69219305198682468769243342),(168,69825498636373),(170,1126023616599310493),(172,846777896962129972),(174,13909417057456269090903),(179,1139534415213011092),(180,118209446797447),(181,8449581681490282053765),(182,136901949448244),(183,5050854846393859012713110408306750),(184,65289853495511063467188277),(185,1720444885033345071),(186,569519521387309342757544501393),(187,572025879065829424),(190,124829560837025389836492903),(193,8117535783463834329221),(194,1860056472005099558),(196,32039153918681859261530151),(197,51682885410838),(198,828760198978109492),(199,99142764254241389726203943),(200,125905692565544),(201,90718635196456),(202,69521499417757328163020808),(203,125905155432488),(204,43985162911752),(205,8560118003803140194344),(207,125906698272808),(208,774709854475821097),(209,6510133289),(210,309517050156031032579789856776),(211,96725429240950782819926069),(215,76473745596118427185618997),(216,1324083581899038726),(217,486444290798125097),(218,208915598630997),(219,11745419304),(220,38387195225408416468221960),(221,11208286248),(222,15503515688),(223,1040449721154461736),(224,108210224527296905127231529),(225,4612231012262926278697),(227,1035923583015108649),(228,136351857418281),(229,13909417048110218911785),(230,15436669071),(231,1441321224341078069),(232,11073994836),(233,534855084593230300673674985604),(235,9298118361792853803060),(236,623988277066311086771828523061),(237,99143871148965503038455812),(238,8486358055704008507529),(239,128105521143848),(240,3800484180133484576809),(241,1135023664799686749),(242,128105521225768),(243,472950223541132554774550478888),(244,8560118009300832780328),(245,136355080093737),(246,122609976574048),(247,8302007728900404772999),(248,1842148177978671145),(249,572025879535271984),(250,139102583947390),(251,4685927890723740713001),(254,138546787590197),(255,1135023662786420789),(256,563006585048891477),(257,1008923972396122197),(258,136901949423668),(259,6913007657),(260,64080337249461892902092932),(261,102266259734690),(263,828757449729155124),(264,563017030140821533),(265,5369282568),(267,15101255893),(269,38387305946434395517132804),(270,99143871261569238558179398),(271,136903559790678),(272,138555176222816),(273,70126147164355527891656745),(274,1026937271394009175),(276,871612556682229075378531115037),(277,4543725269871864853119043906969736),(278,626472621212241802047096029268),(281,32039153918680209994088487),(283,1139547610493493464),(284,1040451375120089287),(285,56830744064437499917863764471274971177),(286,76473745600618178522292430),(287,932349587209011350),(288,16711622708),(289,1139536064412590180),(291,999900284091367574),(292,1044962122311254214),(293,93097618764444815478661166),(295,86321663098932),(297,9335174021311655804956),(298,1783483730447704105),(300,11807249390873260458025),(301,14610384314611744284750),(303,3547287),(305,1062975412785160229),(307,97318524297256),(308,97318390079528),(309,982999349021063523815769055261),(310,4161142825),(311,1026939476591665204),(315,1466420),(316,1139537164662710374),(317,136901815214132),(320,14429642884),(321,1139528361925615703),(322,1013432525932642388),(323,76473745600600582778961972),(325,846774597487591476),(326,29139474235400),(327,7010591499411574333480),(328,1179774),(329,103916265185332),(330,1121514519010517044),(331,10134519934),(332,846777896022474804),(333,8412674633607256907817),(334,12415565864),(335,851282595698409525),(336,8486470648991214256169),(337,9445746394416463192209),(338,1121520016971964612),(339,563009333559517271),(340,38387305937422798216142889),(341,1121517267924459716),(342,68726255427637),(343,118207634522244),(344,8043753310768690602117),(345,7674624743720103247912),(352,1069647898437510406865450344496),(353,16711622696),(354,136901613223976),(355,139099831173160),(356,63140905975325053695091655450141524012),(357,11400659863431770071127),(359,155039394127890),(361,108207052182773762571952191),(362,10134519894),(363,117108525670452),(364,117661972283513),(365,111234383827305894330892335),(366,1139528367697264668),(367,7464241208394294090344547429515308),(368,68727732011061),(369,1117010369560412188),(370,1139514621251829917),(371,14943393974161281957892),(372,3911115110478942519345),(373,136901815468084),(375,101165137297460),(376,846777896961876020),(377,1139511871331672116),(378,15237839349687421558854),(379,4686036004056188305456),(383,1031425479670136872),(386,104465953792135),(392,1035945576267456614),(393,1139537163924963430),(394,18790662149),(395,1071983720209858758),(398,67076048461853),(401,76473745542069733964357766),(402,4095641104608263618604),(404,1013430327178879126),(406,6493974569610130808872),(407,6510329873),(409,69824827531293),(410,77380587534781988810170528),(411,1035949974515990675),(416,1720550988039823407),(417,1139537163924217958),(419,463926292795531286),(420,463918595878232071),(421,136904835899432),(423,128108608659496),(425,111227079015748392039858284),(426,126458200178887),(427,128108541542441),(428,126457663250566),(431,76473007546182902513541160),(433,463918596079779881),(434,972895731306995753),(436,180325276221445),(437,9335097462319832473640),(438,12839492374438441811996),(439,127243242994126701935853609),(441,4058770141607283441705),(442,136349106503750),(443,1837526928123871308),(444,6789194542829217570856),(445,8117540287063797243956),(446,1860040528415645746),(447,563017030408970281),(448,8191250689517230866567),(449,196819494264911),(450,572025879065796656),(451,77379554481080116186423441),(452,11806488222607415697484),(454,1612380483202375767),(456,9150598491986426708088),(458,1657385141381210181),(460,14611532742962956640334),(462,1035945568549650473),(463,954848891366023261),(464,67707446749699107198189704),(465,911220587665577501621595398237),(466,572025878931538005),(467,14429397045),(468,228705666981956),(469,1013423728363749521),(472,1585383627536973921),(474,13209345994085242626116),(476,77380587539285585618550941),(477,9335119980317230997649),(478,557140121031258947366996328593),(479,227057674674255),(480,69825901346903),(481,180875837481028),(482,980486898419940584470075768894),(483,569505617227557096896641204265),(484,7637744768020833730696),(486,194072191737892),(487,812187196989062725698027372621),(488,139103053717710),(489,8265105231898758266933),(491,572025879065829438),(493,851275997957562420),(496,136900204724276),(507,563016480653582421),(515,114861161295153132080865350),(520,572025879065829470),(525,1134975282261442644),(527,114859317102700192701390901),(531,140754200363060),(537,1139514621251829812),(540,1540300897656692758),(541,9335174023513430990996),(543,136901949571124),(545,1013428677709635731),(547,84931650991384318771388469),(549,3800466180031243804754),(561,9335174023513430991036),(568,101166815035444),(569,229256563826741),(570,124826092304153396034289690),(571,118208037281844),(572,8560320691626237272116),(573,495452590638014509),(575,1589824000480419869),(576,572008833883742256),(578,64382089098034530724585524),(597,262472305979671137239970709532),(598,1139547610023633044),(601,1126021967331893405),(604,1026922426577354792),(612,1031425481348718644),(614,8449437545957482864692),(618,1121513416210751540),(619,77380587557302186171629781),(639,169328347848749),(646,1153060607123234868),(650,573457),(653,3910970977696532807689),(655,76473819184907197804101684),(667,1139511871331786804),(669,15436906723),(672,222122824687722),(674,5192923325414011220623765154676789),(675,140754200231988),(676,138001461330070),(677,702644564997996597),(678,959370087072161844),(679,564565947767651412423493058613),(680,85771907293237),(687,1139547610023649437),(691,69825901289489),(694,8191129076933927813265),(695,8449568153646620778548),(697,18790817814),(698,76171071383292465822990389),(700,101166211055668),(703,950360687451996212),(704,136904768684084),(712,1860056472005165118),(716,8322211925),(717,569519521424225365397653946518),(718,136349106503689),(727,1860056472005304382),(729,194072191664211),(730,572025880273862750),(736,222669895254022),(737,68725651185705),(741,1237040),(744,9335083949321189236886),(745,9482639882014462361750),(747,1860043277530226697),(748,229254349103157),(750,16040706222),(752,8449613206687674122437),(753,1711436586065436741),(757,38387379746922589688864830),(759,6789077428896598384741),(780,563006585048932437),(783,68727597662261),(786,14056914439506230026321),(797,60479649595409),(799,4685936913317969969160),(808,138551150108828),(811,208915598663771),(817,703230943148113449829527584772),(830,2891784),(831,216055242866692),(834,1751958533056086060),(835,222652312633348),(836,224851335888900),(838,229256563753013),(842,3547445),(843,235303877705781),(844,60478508810281),(845,3318029),(846,3481873),(849,3252503),(851,69827377856560),(856,3514649),(857,3547417),(860,3318043),(863,3514653),(864,3547421),(866,3252517),(867,544990536332124200),(870,3252519),(879,3547433),(881,1769972933713313868),(882,7674638256168252833927),(884,1819512527466643500),(885,1842030525603495980),(886,1824016129241759820),(888,633901772974213054940499288148),(893,1445782485925748744),(900,3547457),(902,68010268414839232853581966),(903,3252549),(907,3318087),(911,53332488617992),(912,2941257),(914,218259904036963),(915,3318109),(916,1783483732595425356),(922,2293777),(925,218254266122244),(927,69825297104949),(929,3449175),(933,136353669955671),(936,463918596079558678),(949,123155436830816),(955,563006585048571940),(959,3481959),(965,1612358492500017239),(969,3481969),(973,463918596079779862),(977,127006345150599),(978,9187478468785342161058),(983,93091199058786144848519174),(985,209464347951152),(991,4021845121114304888878),(992,1117012568181407864),(1001,68726255165481),(1021,1819524075560099884),(1025,118209849475135),(1030,9150598490336890331256),(1031,8301958157414907936913),(1033,1837528577726980174),(1035,8389361709),(1039,1117016417612955768),(1040,55531041890345),(1042,9445746396616225054880),(1043,1711554783766814797),(1059,38387305919409498479910956),(1063,8120606770),(1070,8449599696438547423365),(1074,991294),(1076,1589827299887996937),(1079,125352781979717),(1081,1116972980930379896),(1115,2535563673064669874986708757757996),(1124,202316515500080),(1128,1540287703718486098),(1133,1720444885033271358),(1135,235851083325462),(1137,3726625153942196494372),(1138,3416421),(1141,3383639),(1142,3416445),(1145,4612235513113774637133),(1146,76473782494107422701142173),(1150,1711437685778587740),(1154,3383679),(1158,4686036004056188289104),(1159,20670210101),(1160,1612349146651205702),(1164,32040076422541273759072332),(1167,4686022490508124471376),(1168,11806488222606945796172),(1171,3416405),(1172,77380587539282836839481501),(1173,3514721),(1175,572025879401029680),(1176,2629941),(1178,3449173),(1179,1013428677844287638),(1180,9298194910891219886167),(1183,572025879065829414),(1184,563005484933226578),(1185,4686022493256701829161),(1186,126451018555440),(1187,60479649595440),(1189,32039854985043497118449708),(1190,8302021240249244057760),(1197,77380587498732848208527522),(1199,9335025395928627650708),(1201,3416373),(1202,463924094242054166),(1203,2793781),(1208,436899747094724676),(1210,1044962122311327879),(1213,572025878663118877),(1218,2629753),(1222,3383655),(1224,1720444883154198590),(1228,229253879201845),(1229,4686036005155095838768),(1231,572025879065509936),(1235,563017029805056036),(1236,6778429481),(1237,21542379570),(1238,2621481),(1240,3121473),(1244,74961592143371466978656376),(1246,1896106156053831718),(1249,38387896242240905932324934),(1250,3449161),(1252,436900846270726152),(1262,563017030140919888),(1264,1463728159052120140),(1269,139102919516317),(1270,9335097462319832735908),(1271,56630687735830),(1272,9335097462319832473764),(1274,1126026365982359730),(1276,14906410433264178561068),(1283,33249260523574189116170278),(1287,1711437685778645084),(1290,572025879065829463),(1292,563009333559525456),(1293,572025878931578972),(1295,53332622934078),(1296,4161183794),(1297,23623114844),(1299,563017030140936221),(1300,1153058409375523029),(1301,21475344425),(1303,68727664902206),(1308,14295474323),(1309,1139533859148005463),(1310,208915598884909),(1311,3514697),(1315,53332622753860),(1319,180325276237865),(1320,8389599339),(1328,2293801),(1329,1603350193733673028),(1336,3023169),(1341,101166815166614),(1345,3984951637365066612804),(1352,90712930852872),(1354,68725651447861),(1356,180326417088580),(1357,68725986992181),(1358,1783483730447679532),(1359,572025877857714205),(1360,4612235516961729716306),(1361,1531393204271358005),(1366,68010194893606654997430422),(1368,53332488536072),(1370,16040706239),(1371,3481897),(1373,4685959440113609506864),(1374,572025880273805374),(1376,53332018757661),(1379,9445746397711977652305),(1387,6778789929),(1388,309517049787042102961060036652),(1389,9298203974172413665476),(1390,69824827482160),(1392,8560320698774942154901),(1394,117661570228358),(1396,3449113),(1397,507912),(1403,68010194893611054185111712),(1411,162730942472230),(1412,1612349146651058246),(1413,15237506057473788264470),(1414,1153058408905744568),(1415,197370861035621),(1417,111225750629473961313173532),(1419,1531292598487629853),(1421,1044962122512515238),(1423,3121509),(1431,4612176960270029504558),(1434,8120877109),(1437,567044850418962585529831628948),(1439,2621457),(1442,4686036001305194381350),(1444,1139534415213011077),(1451,2576175538225186111841110199746604),(1455,7674566190327542120583),(1457,101167016493177),(1461,101167015649303),(1464,69827377963100),(1470,1013431976379195542),(1472,1035944471051493460),(1473,1035945576267300947),(1474,8560320698771720708229),(1478,1873557925038669862),(1479,1612349146651090982),(1481,1711436586065502237),(1488,1612349146651205670),(1489,207266465685605),(1490,1657394489109307440),(1491,101167016493119),(1493,1612345298226036774),(1497,208915733127260),(1498,4685936913318104317974),(1502,20669964307),(1503,116558702747783),(1506,136354542657656),(1509,1720444885033402430),(1510,972895731106103367),(1512,1135032458745126981),(1513,1139547610023633080),(1517,18790670343),(1518,50583239688200),(1519,1612464595372122159),(1520,1153058408234655928),(1526,1139540462862303411),(1534,91817341485097),(1535,2940969),(1539,4161085457),(1543,17),(1545,1117015317564457080),(1551,991249),(1553,1013429776952729726),(1555,2555893127714840090218091273166870),(1557,24696938593),(1561,3137817),(1564,208915733127269),(1566,3547177),(1567,3088425),(1568,991273),(1569,1117010915222388856),(1573,169881325183058),(1575,16644178040),(1576,2535563671855633374897740915769373),(1579,13578406989543475290157),(1585,119696643221691613122904093),(1586,8191340761509778399374),(1587,229256563826773),(1590,991254),(1593,990910129817288852),(1595,21475876923),(1603,954846144130785364),(1604,14094897809208564785231),(1606,6788973842805157511255),(1607,118210252128422),(1608,633900261816965561004399952017),(1611,53332488618006),(1617,53332622835720),(1620,507926),(1624,76473265944715673285705885),(1627,105016045478050),(1628,1873554076412198950),(1632,572025880273846364),(1636,4161142792),(1638,122060220809414),(1643,1121517267924459668),(1647,26642366473),(1657,1720444885033402462),(1659,127005942497455),(1670,99143944944950097314693188),(1671,13209454080476299665487),(1677,3407993),(1683,8120967262),(1684,101166210342935),(1685,1139547610023657656),(1687,68727597604893),(1691,8486475169637499846790),(1692,196819494387791),(1694,495449291499372592),(1696,9335178527112722612397),(1700,972895731307823254),(1704,1044961022799651021),(1709,1720444882952806479),(1712,123625283092460846325055492),(1713,990910679573217349),(1715,1013428127954239645),(1720,495455339148984400),(1723,972895731307823239),(1730,990910679573217413),(1732,1612358492500041815),(1737,108207052182773767940718695),(1739,226505100247108),(1742,972895731106570390),(1745,549493036112322610),(1746,1121520016703504534),(1749,68726255525980),(1752,1612349146651181143),(1754,118209849376915),(1755,999917878962176135),(1758,1040453574143393927),(1763,1612349146651205719),(1764,8560329707621182726294),(1766,193520556679197),(1767,1873557925038669911),(1768,8302034753247350751389),(1774,202317522141225),(1776,633900261816956547207403905144),(1777,633900261816929527804703006813),(1780,126457663250599),(1781,116011228922006),(1786,197369115754501),(1792,4686036004055785652309),(1794,31133455853815995061370920),(1799,77380587633858430155210914),(1800,32039855025576994484183044),(1801,125358352932996),(1808,38085074460002242498510924),(1809,162196755726342),(1810,1139547610493493461),(1816,4649011904371877331020),(1820,1139534415213011140),(1822,1720444885033345118),(1823,1720444884026613847),(1827,20670013493),(1829,9445872513898734256301),(1833,1571814550109012044),(1840,32038674249289998237229062),(1842,1139547610023649464),(1845,314468809833471633321831546924),(1847,1387164214124494889),(1849,1153060608667254963),(1856,139103723774005),(1858,14610298741271156154444),(1859,32039855016569794759639046),(1862,186923755413586),(1864,10920927384338698674184),(1865,393224),(1866,115465033918169381509677135),(1867,1720444885033345086),(1868,175942530408493),(1869,41),(1871,1612349146651090995),(1872,1616848897383784530),(1873,1477237308465479748),(1876,116561924366485),(1879,69825901371479),(1883,8191327264456402321558),(1887,4685950429615350276176),(1888,186923755429973),(1890,262474420123940274566078980100),(1893,1031444175731146949),(1895,202865264607273),(1903,572025879065829446),(1905,25569353825),(1906,229254953082933),(1908,6510313480),(1911,1035947775090065607),(1915,210015244632123),(1917,180325276221481),(1918,202317387923497),(1920,224855966539780),(1921,208915598770235),(1922,21475344429),(1925,202317522141229),(1926,732949363068061302342146899973),(1933,175934209933462),(1934,76472675441733133644497041),(1935,25502392427),(1936,136349576364152),(1940,115465624470698665555320926),(1942,169328347815977),(1944,7305658333200229924999),(1945,69825901322327),(1948,124807321944214),(1950,180326282944580),(1954,8120967260),(1956,1914099667869425712),(1959,102769025321356900939972684),(1964,1603350193599184932),(1970,12819202210),(1971,180877045629008),(1981,11363671786494479417350),(1982,122115602805093649527840874),(1987,423386199433068552),(1990,1044962122310992038),(1996,1044962122512343215),(2002,127005942448278),(2006,6510329897),(2007,56631359103017),(2008,572025879065509929),(2012,69825498636329),(2017,8781695141208057888974),(2018,26391030824982),(2020,11207573545),(2027,101165136601139),(2044,1477237308465381417),(2048,1540282205959020614),(2049,180326148710470),(2052,307041169708493863709275947036),(2054,1612345298226176079),(2058,15054128489496455135261),(2059,1720444883556851799),(2061,99143871148965503710101574),(2063,269902968640626434002379194396),(2065,1860047126156468231),(2069,126457864577158),(2070,1022594089162317438359349944390),(2071,138555311120570)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753263 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30e38486951d31 0x1e0c3e58c891a1d 0x2ba45ed40cf8ece 0x32a413a870301da) (w 0xf143518a210612 0xf9c02c84950912 0x16741f48ca281db 0x5d43f0413f8fc2)) (q (w 0x251c31d84d904a2 0x5445c85c701b6 0x1c9c384854081b7 0x33e80484b1019e) (w 0x1e4419c89c52005 0xe5c60985e7199a 0x22e42e380cf0716 0x221420288bf0236))) (q (q (w 0x8e4666417587ce 0x138c0df813e83f7 0xe2c1169009003a 0x8b645f811b0c7a) (w 0x28e41168c1303f5 0x101431e817513d6 0x5d64668009110a 0xc6463981bf0269)) (q (w 0x27142a087171a1a 0x1d9c3af88b90e12 0x18c4284813f123e 0xf9c0ba837109ba) (w 0x221445f8487085e 0x247a09fc8cd0012 0xf9c06784dd0c62 0x6147828188819f)))) (q (q (q (w 0x1e344828ef7128e 0xf9c2f387970e12 0x3e46f58ccc82eb 0x5d40c4c2f90586) (w 0x1e444e290030672 0xe5c6b885e709b2 0x18f41f38881019e 0x22245c080c90236)) (q (w 0x26004813f005e 0x1d7c19c89c51531 0xf9c07b850908a2 0x1e94155831909b2) (w 0x33e00a8459080a 0xce43b3825f1a91 0x3de1f38a470a12 0x5d618c84d908b2))) (q (q (w 0x2422c80cf0645 0x3cc2004c487027e 0x73a03ac0750376 0x33e38486b30d2a) (w 0x9cc66f82e91d25 0x198a09fc72904ea 0x3fc2e0869b0172 0x1acc36080c30a82)) (q (w 0x1d9c032806b0e12 0xf9c60785091946 0xe2409f89aa8187 0x233445f80c309c6) (w 0x1ff424e848d0ffa 0x31407641cf8012 0x12543fc87f7018b 0xbc21784890932))))) (q (q (q (q (w 0x3c2c02840ed873e 0x1c1448287931dee 0xf9c06183890dfe 0x1fbc440848d093a) (w 0x241cf80ed1702 0x472028c1cf005e 0x335c6c2854b0aa2 0x144076c40508b2)) (q (w 0x121c00481cf005e 0x1460c187c08013 0x60c3f081bf0039 0x47626c8c13065e) (w 0x12cc1a680510039 0x152408e8ccd1b7a 0x6f407c8a39080a 0x6441a7855480a3))) (q (q (w 0x168c2d288af0a72 0x14417c8f65145e 0x138c1744051802a 0x36c1c2891f05f6) (w 0x233431580511172 0x221420288bf07ce 0x127c24d848b0ffa 0x2424388cb092e)) (q (w 0x1e9426c80f680a3 0x54155831908b2 0x125c44440db890e 0x188a07bc05101b6) (w 0x60e161811d8696 0x3dc051867710fa 0x125c44080c90a02 0x3de004805101b6)))) (q (q (q (w 0x78c21780c50099 0x122401788bb1186 0x36c07b8887092a 0x1fea004c00900a2) (w 0x13600a82f9051e 0x3d94105827d056d 0x3a6c0044051802a 0x31627e85e08013)) (q (w 0x238a06dc02f01d9 0x3b60c081e10bf6 0x35da07bc2791139 0xd5c26b823d0796) (w 0x60622c802f1452 0x19cc0e7c0c51135 0xaac66b81350302 0x7c20c0c0150f4a))) (q (q (w 0xfac5c08ddd14e2 0x19cc37887d51112 0x604440887b08b6 0xd5c11b4181805e) (w 0x6064d4818083c3 0x5ba0f8c1af1135 0x171c23d87fb0502 0x6bc0f888a7113e)) (q (w 0xaac22c8d85018a 0xbc07b84050f4a 0xb0c73240c5802a 0x604062887b03e3) (w 0x18f41b687530e4e 0x31608d8009090e 0x22744538411039d 0x13dc26c8221005e)))))) (q (q (q (q (q (w 0x60600a87a50556 0x58407c8aad0b35 0x10bc7d8828505f2 0x73e444845b005e) (w 0x14a422981bb2055 0xb0c0b080f91d6e 0x116c017842f050a 0x604064887b039e)) (q (w 0x2424380c50442 0xeec7398c8e818b 0x303c24087d905f2 0x1cc13081b90352) (w 0x3e42b687d88303 0x1e5c3598735039f 0x46c0c084d91626 0x24a40fc82610c7a))) (q (q (w 0xbc07b8015090e 0xbb400581a08303 0x2fb430d89ed1a6e 0xeec15d86070c12) (w 0xbe407c81ed191e 0x6a460784810fb2 0x1cc13084d90372 0x226c243802f01ee)) (q (w 0xbb43008d408017 0x5407c812d089e 0x1f6419c85148343 0x2c07c81a108a6) (w 0x1202005c89b090e 0x6e40d482bb05f2 0x68613084d9088a 0x2fb4300805d0571)))) (q (q (q (w 0x15b412382ed11ea 0x3e401783bb02be 0x68404687d9002a 0x604005861d00e6) (w 0x3dc24385c71136 0xdf4257400b805e 0x1a14737874d0dde 0xe4c19381ad1d8a)) (q (w 0x3b40fb847b140e 0x46c2e3800b0a6a 0x227c01780f70c7a 0x189a005c8a704c2) (w 0x226c02ec34b0586 0xd7a0c0c00b01db 0x3d940a941a185da 0x2541d08077021a))) (q (q (w 0x13f42db8cb104ce 0x684222815f03da 0x542e3808d0fb2 0x171c04681ce82a7) (w 0x1f640d08153002a 0x2c44d8181011a 0xbc07b84870b8e 0xfe45e6812682a7)) (q (w 0x5f43998e8d0be6 0x365a093c2c301f2 0x113c0be831f07f2 0x49c26c82c301f2) (w 0x1dec3e18f28824f 0x111426c82c31dca 0x8aa0c0c02f01ee 0x43403b801d0072))))) (q (q (q (q (w 0x57c78e813d065a 0x20c13482ed03f2 0x6040968039802a 0x54c093808d0fb2) (w 0x121c01780f70b8e 0x31445380150016 0x30f43cb400b8012 0x54e29383d91bba)) (q (w 0xa82005c55f0015 0x4b2009c02f0026 0x57c20584fb017a 0xf7459740bd802a) (w 0x6062e382f71336 0xf741db8ecf1191 0xbf40c0c1811232 0x227c2178fb105f6))) (q (q (w 0x984110802f113a 0x47444d41cf914e 0x19dc16180f90bde 0x229c017889d0442) (w 0x884250848f039e 0x31600480c50016 0x3bbc75b861b1aa1 0x114c3028af71bd2)) (q (w 0xbc07c8da50652 0x13dc22d85290a56 0xbe401e878c839f 0x22a42e38fb11bba) (w 0x14a41ec802f039e 0x22ca01ec4f708b6 0x5843e9803d039e 0x240058221090e)))) (q (q (q (w 0x2bdc6f4400b818a 0xb0c07c8eb708a6 0x58422d84f7005e 0x2e24380c50016) (w 0x10bc5c0828502a5 0x36c3398889005e 0x21ec73282c308b6 0x364a01ec22101b6)) (q (w 0x2e0417c898d050a 0x26b4444899f0dfe 0x116c017842f04c2 0x31c2f7887c818b) (w 0x31444482c301f2 0xf4064887b08b6 0x6dc028403d81b6 0x31679c82bb06d6))) (q (q (w 0x246437f833d0b21 0x1bba064c73f0612 0x9c419e828905ea 0xbe402682b70dda) (w 0x227c21780f90192 0x128c4538e9b0586 0xbc44e87f30922 0x16c0b48e0e81b7)) (q (w 0x114c30086092056 0x13dc07c8527089e 0x54339845b005e 0x16e06d84870442) (w 0xbe427b8bff1b25 0x1fdc22d8fb10b8e 0x129440084a5005e 0x8820a9c0db00b6))))))) (q (q (q (q (q (q (w 0x17bc3fa416983e2 0x200416180f9018e 0x54c02d84a50fee 0x121c01e80db08b6) (w 0x2e005802f0012 0x3bdc37682e913f1 0x1c6c3bd87c3076a 0xf62e389990e02)) (q (w 0x228c02dc2171109 0x7ba063c00b0012 0x8641e340db8656 0x2fb42ff8ae10572) (w 0xbb40418d411e3a 0x3e41dd812d048e 0x171c0f5808d0fc2 0x208445784130aba))) (q (q (w 0x8641044153802a 0x27c42a987e1033a 0x14c17c8571180e 0x1b415b82b90ba6) (w 0xee45f6803f0c02 0x91c17685b91a82 0x13dc0e480f91f4a 0x22e400a853902c2)) (q (w 0x104c27b816102a6 0x31c41088af0392 0x2c24380091146 0x1c1c07c808e807f) (w 0x14e35786b10d3a 0x3e640cb8b850001 0x14e44ba8f8d003a 0x72000c1bd069e)))) (q (q (q (w 0x1b60568c430e1a 0x23e0b280970132 0x43c07180810415 0xb9478e813d021a) (w 0x23c00d808500f6 0x540b289eb101a 0x24c03f801c80f7 0x1fe03b81650792)) (q (w 0x1fc05a80850035 0x1fe03b8165101a 0x2343f084f700f5 0x31c20988b90b8e) (w 0x24451803f090e 0x13dc036408f8016 0xacc105406d82c2 0x4f4086810f00ee))) (q (q (w 0x25c172801b010a 0x6fc406806d012a 0x1b600a89eb02c2 0x99439a83eb00a5) (w 0x58403687e10b3a 0xfc047805389ee 0x2c00488a3090e 0x3aa42b88ada807f)) (q (w 0x4e404883590572 0x32c66685ff0c06 0xfc420581550222 0x1f8440680830076) (w 0x14b4123805100de 0x104c27b816101f2 0x19d446587d3115e 0x2445184870392))))) (q (q (q (q (w 0x1b6005803f018e 0x4e405e834f15c1 0x9a404181910bfe 0x4b420581550222) (w 0x303c45787e1101a 0x13dc0b0852d055a 0x104c00488a3090e 0x19d403688cb018e)) (q (w 0x233400a800b007e 0x6f415e403f8016 0x14a44068c4e80db 0x13dc07c8329178a) (w 0x2c24380091146 0x1974725829e80df 0xfc4406863501ae 0x27b2047c1630a5a))) (q (q (w 0x14464787c103be 0x65c30486050816 0xcdc00e8ccd0102 0xeac04a8091039a) (w 0x22e406482f902b6 0x228c0b188bf085e 0x37247c6405181f2 0x41a7853904fe)) (q (w 0x23c2908051037a 0x645180f9115e 0x3cf40028d5b1895 0x97412b804300d6) (w 0xc3c07f81050dda 0x1aac38d87c30a82 0x418f8ee50e02 0x129460788cb0fc2)))) (q (q (q (w 0x115c44284910946 0x13dc3fe88bf00de 0x121c00488a3007e 0x2c4668e9b0016) (w 0x258c4c681c08003 0x28f427f87b28013 0x13d40a7400b8b5a 0xc841b4403f89e2)) (q (w 0x115c06c89b880a3 0x173c5ab406f880a 0x5fc5de86888103 0x2c1c0ea8ad90356) (w 0x258c55b8f2d1c8e 0xddc03986ab0d5e 0x252a047c4a1091e 0x1e4c69c832505b6))) (q (q (w 0x18b431785ad131a 0x28643ad87610be2 0xf9c511814b13ba 0xfa438f4093917e) (w 0x146a04ac7e10b3a 0x41411882cd0172 0x3a64090830f192e 0xb944ad40978612)) (q (w 0x4b427e813104ce 0x57c26889eb0072 0x2ecc4654099802a 0x19e434380b70132) (w 0x1d9c38488bf0a82 0x228c511875d11da 0x10c03588cd0002 0x1ff404a8c97020a)))))) (q (q (q (q (q (w 0x1acc34a86c1012e 0xf9c51187670e12 0x25600088bf1146 0x249c04a8aa31109) (w 0x288c3b3875d0d2a 0x211a04ac8a30002 0x3a6418485071b9a 0x1acc4b187070ece)) (q (w 0x3ba204cc6ab0d62 0x228c04a80ad80e6 0xf0c02840958002 0x541ed40518642) (w 0x2de00a8432816b 0x147a05cc0150909 0x547b240bd802a 0x32600a83b8818f))) (q (q (w 0x3c7206bc0150ad9 0x5465b40d9802a 0x43e00a828681c7 0x74a08cc0150231) (w 0x540f3412d802a 0x5600a80868263 0x59c5a4854b0ba1 0x144b382e6810f)) (q (w 0x1504187825d04ae 0x23340a7c5d90e02 0x1aac082806500d6 0x404388850bb2) (w 0xb3a043c095117e 0x269c170807d0006 0x1a6c35c86c5004e 0x95c16686e9153a)))) (q (q (q (w 0x48c59f830f0612 0x205c35f87010242 0x21c46586970d1a 0x1ff445f80010a7a) (w 0x2d242a789368007 0x254442840508ae 0x194035814e804f 0x4013831f17ba)) (q (w 0x9e46688af117e 0x9c46582ad00b5 0xe04a8003115e 0x59c01f8db70269) (w 0x132c442840508ae 0x2343f04027812a 0x14c45c807b0b8e 0x25400184cb09ee))) (q (q (w 0x9c466841300a7 0x384c6b340278006 0x14c04a8b491c72 0x9e46680270006) (w 0x1ba029ca951109 0x16e04a84c5007e 0x2cfc3f08675070d 0x169432487bd0e12)) (q (w 0x115c262805b115e 0xc01388cb00a6 0x1aaa001c0950002 0x9e4428a610bb2) (w 0x10145a484f71371 0x232a02dc09508ae 0x4013805b0b86 0x1b0404b40038006))))) (q (q (q (q (w 0x26438480278d2a 0x1fbc51183e70ece 0xe246ad405b9102 0x241402c84171e9e) (w 0x1d6c38486b3124e 0x142c18d87670eba 0x16c037c3e712e2 0x10c010814e80b7)) (q (w 0x176435580ff020a 0x16c44f887b0fe6 0x200423f83b08043 0x8601088a71112) (w 0xce411981890309 0x3e479482f509b2 0x263448282c31dee 0x34f43ad825704ba))) (q (q (w 0x22045c08a2307ce 0x1164017800110fe 0x3e4062405b8006 0x1ee1a580c70586) (w 0x402d842f00dd 0x116c03d889a80b7 0x2343ec889b0342 0x116c017889d0b8e)) (q (w 0x11ec5ef823280f7 0x391c2e389111742 0x1ccc3848695131a 0x1ec18f841d0e7a) (w 0x16c44f887b113a 0x116c22c802f0002 0xe0c7a7407b8006 0x249c4c6831b082e)))) (q (q (q (w 0x1d743ad89710d66 0x222451183e70ece 0x1ec45e88a7118e 0xbc000842f0042) (w 0x86001845b08b2 0x221c1f3862b13b9 0x21ec54a88a480f7 0x116c22c800100b6)) (q (w 0x229a02dc0210006 0x1164010805b03fe 0x21fa010c00308b6 0x1164037802f040e) (w 0x391c09d405b885e 0x249c2b98b071e5a 0x1e3c35986df0d2a 0x1441308ddd0f2e))) (q (q (w 0x171c22c887b113e 0x146017845b113a 0x249c4c68b09082d 0x4141ad86ab0d52) (w 0x21ec039805117ba 0x16c44e85c708b2 0x229a028c02f08b6 0x8402888bd040e)) (q (w 0xc22d802f0002 0x288c2ec875c8043 0x22ec50d88a880a3 0x109202dc02f117a) (w 0x257c268811902ea 0x1c2404b87f7080a 0x1a5436083e70d66 0xbc45a8a230ece)))))))) (q (q (q (q (q (q (q (w 0x21e1a5862080fb 0x21fc03e867700b6 0xbc21788bd00de 0x358c54c405b8a02) (w 0x35246ce833907a2 0x325c3af80e7138a 0x1f620283e71446 0x325c16180e702f9)) (q (w 0x1f44448a230eb6 0x16c1f380030002 0x14400080030042 0xb0c5f040518002) (w 0x22ca03dc07b00b7 0x1ea03ec8cf1b56 0x19dc217807d00de 0x14433b80870a02))) (q (q (w 0x140401080030002 0x37a028c001015a 0x3e4017816f05f2 0x226c44e88a70586) (w 0x1be017805d035e 0xbc44e82c31a55 0x21ec093889a80f7 0x1ec1618d2b114e)) (q (w 0x84028806f00ba 0x1894486406f8006 0x1ee2d288fd0b8e 0x1bc10b867700b5) (w 0xe9443f405b8006 0x22ca03ec8bd1152 0x21fa046c8890402 0x13641694095952a)))) (q (q (q (w 0x26344828e3d1d2e 0x2345d985c70f62 0x884017805d00fa 0x14403780210002) (w 0x6a000c05b0006 0xe27a803f0982 0x1ef40bd86950381 0x1a3432289a70ef6)) (q (w 0x3a6c00040218c56 0x21fc54d88ba8003 0x9341c08ae4807f 0x3f0c1248ab50bba) (w 0x354440f4047808e 0x203a028c5310a56 0x1fc3e080d3021a 0x26341c6902c80b7))) (q (q (w 0x400a037c33f0b8e 0x1fe1cb838f1ece 0x270a046c08f0ae5 0x12a2047c34509ce) (w 0x1fc23484e71ca6 0x22fc757833f0782 0x22e42e388950b32 0x444a88cb1d02)) (q (w 0x4fc1444097919a 0xf0403f8469015b 0x22e42e382cb067e 0x1fe0008895117e) (w 0x1bb405689310a81 0x171419c8316815b 0x11c1a785e706c2 0x203400881550bfe))))) (q (q (q (q (w 0x2cfc77d87e10076 0x378438489c50f26 0x1ef43db87b902c2 0x129c1c786430ffa) (w 0x2b41c583970726 0x136423484e11146 0x19d43158487117e 0x444a88cd0c7a)) (q (w 0x2840554011910a 0x203403b8c65014a 0x236c77d87e105f2 0x1c2448289c5167e) (w 0x207c0b08a391bc2 0x1ff43de87b10f6e 0x129c1c786431146 0xe2c1cb83930936))) (q (q (w 0x1f02023c62b090e 0x21cc02883510066 0x14e408f834f1636 0x7942be4051837a) (w 0xce42e2803b00b6 0x2cfc21b8cf30fc2 0x1c24475890500f2 0x22bc61c87bd0f62)) (q (w 0x18f433a81bd00a2 0xee4668a3902c2 0x156459d803503b1 0x4d400e85750662) (w 0xbe40898a2a806b 0xd40e280f50576 0x7243e988af0a72 0x1ff40b08a390076)))) (q (q (q (w 0x122c249846b1146 0x4402380ad08ce 0x225424388bf110a 0x18f433a807f0002) (w 0x207a008c8cd012e 0x1ff43f08c910546 0xc742308c0f1146 0x121c00884131536)) (q (w 0x233431e86750c56 0x4604b8001112a 0x225419d890f086d 0x33cc3e287430002) (w 0x442e684e701e2 0x225446688bf012e 0x139c05640118002 0x232c74088b90782))) (q (q (w 0x22fc4668001112a 0x1e341ca8ea2806b 0xf8c3c0898d147e 0x6c43588e228077) (w 0xa2407580e90dee 0x11e000889513de 0x22e402382fd1441 0x11e00088951d02)) (q (w 0x9846ee836f0f21 0x158c2fc804700a3 0xd41f1803b0ad2 0x22e419f85c70b32) (w 0x225446688cb1d02 0x37d410d40358002 0x22fc19f80351b8e 0x232c74088b90b8e)))))) (q (q (q (q (q (w 0x3ccc4668001112a 0x23344658e811172 0x248201ac001112a 0x1c243d883bf117e) (w 0x444a8bb30f7a 0x6f40674047919a 0x3bf44668bb30f7a 0x1e4c02385ab07c6)) (q (w 0x11e4668bb30f72 0xc5c3e9860700d9 0xe442988033115e 0xce40ab823f103e) (w 0x171408380e705f2 0x10e440688db086e 0x13942008e3f08ea 0x228c0b1804708ce))) (q (q (w 0x19d431580531446 0x1ec448288eb0c7a 0x2cfc3f087bb1256 0x23345d987bd0e12) (w 0x3982019c001112a 0x2e3c2fc81c9022e 0x1e2c0378ef72046 0x22fc01988b90b8e)) (q (w 0x1ee43c9898d0d2a 0x1c243d889050682 0xd40088bb30f7a 0x460008895119a) (w 0xeb2019c49f0125 0x1d6a01ac08b0b76 0x3a1480a86d10176 0x1ac66f8f010d0e)))) (q (q (q (w 0x127407580e90426 0xcfc0d183e713de 0x14e22380fe808f 0x16e7428cdf0349) (w 0x2ecc1a08e9918a1 0x241447684e509ce 0x391c35887070d52 0x1baa036c6ab12c6)) (q (w 0x391c40982150682 0x1a340a189050e0e 0x1aac35486b112c6 0x190a03fc101051a) (w 0x22e3158bb3203e 0x1c1c7bd8231061d 0x2bac35586b112c6 0x16cc2254093820a))) (q (q (w 0x166204bc3e70a0a 0x6ec15d40a1984e 0x209c0da86ec814b 0x1ee439c87c71efa) (w 0x3abc46740ab8e0a 0xbc44b88bb018b 0x1fdc757880081a7 0x1f8c75787d881bf)) (q (w 0x1fc2083c7d70fba 0x132089c89912f6 0x127404c8a1f0b82 0x22d47d680c30586) (w 0x3a40738eaf005e 0x266270818b01d6 0x1d9c38486b3004d 0x30e74d801e804f))))) (q (q (q (q (w 0x127c4bd80971179 0xbc000811301be 0xf9c10840978022 0x226444b862b0fe2) (w 0x138404b89388227 0x40898011005e 0x404c8006812f 0x400380df0022)) (q (w 0x288a04cc011005e 0x231c1f38047004e 0xbc06f8099117a 0x9e0088001000e) (w 0x4400080c3000d 0x17c44344027804e 0xf9c1088a231562 0x34c45e849f067e))) (q (q (w 0x9c08980df012e 0x11e008802f0002 0xec02885f90095 0xa2407480eb07c6) (w 0x2b403680f11dbe 0xcfc2e3889f13de 0xf0419984e709ca 0x1fcc110802f113a)) (q (w 0x9c02388a71116 0x2cba013c0110002 0x8bc735404789ce 0x27c24984a71a72) (w 0x24fc58783d702ee 0x22025c07b0a6a 0x1a9c37f87010b5a 0x21e2004c261135a)))) (q (q (q (w 0x1c110845d0032 0x6600885010002 0x12c004805d1119 0x44017888f1122) (w 0x88400c88990002 0x14040088001000e 0x665e9809a8013 0x12e33982c3023a)) (q (w 0x411085991d36 0x1b600480110a02 0x95c35586950495 0x30e435381430f7a) (w 0x17445488bd0b4a 0x22d443f845d012f 0x3f5c1444099805e 0x2b637f86ef0612))) (q (q (w 0x22cc29a85d70125 0x3ac22e805d118e 0x2b4037888913de 0xb0c04c89ef01ce) (w 0x240088e9b0056 0x22f2004c02700da 0x94a015c87f0666 0x1b628082210586)) (q (w 0x24e1b787031359 0x117411b83570a7a 0x1b401787f704c2 0x1404110859905ba) (w 0x9c00880010fe2 0x3b7c400406d8012 0xbc3fb805d0fea 0x43f8833f08ba))))))) (q (q (q (q (q (q (w 0x266008802f0fee 0x2c3d882e90591 0xb2c03784e71c8e 0x200431583c10b8e) (w 0x1fe454a84a1091e 0x1fbc01787f70586 0x4400087f10132 0x266004802700da)) (q (w 0x2b656e90170115 0xdbc3db87c51002 0x1fdc13087f90a02 0x1fc43e98413005e) (w 0x26403680270002 0x2aa013c0110012 0x2b742728b2f1e92 0xf047d882fd05f6))) (q (q (w 0x1fdc40080c384c2 0x9c3f787f9005e 0x243f8806d0132 0x225a004c0110002) (w 0x138475f4027800e 0x22d445e806d87ce 0xbc44e8099805e 0x44c757801e8227)) (q (w 0x175c35480fe822f 0x14d41f3833f0332 0x41c01c80d68233 0x136408c80e70a2a) (w 0x2401785351c0a 0x40088027067e 0x4d406c403987ce 0x66c08381b70376)))) (q (q (q (w 0x84c268806100e2 0x74401c88b30696 0x45c2688599005e 0x9c089833f0586) (w 0xf9c00880090002 0x40088027003e 0xe406282208073 0x400880270226)) (q (w 0x100c012867e8073 0x271446886cb1d46 0x1d6c3af88eb0176 0xcfc4e485090086) (w 0x3ebc04c402587ce 0xe40088001004e 0x3a4438781da8087 0x1b5438c8729062a))) (q (q (w 0x2c2c27283e30d52 0x171c1e08add0c7e 0x229c038c073067e 0x1664017889d113e) (w 0x44000802704c2 0x1e3474882de818b 0x56c17c85af0daa 0x83417681470122)) (q (w 0x1364272815f01ae 0x9841e08add032a 0x229c03984d1113a 0x3140738221005e) (w 0x401380090086 0x26a01cc0390022 0xe4021c45f00ba 0x400880270b32))))) (q (q (q (q (w 0xbc189887b1f5e 0x9c2cc8039110e 0xcd201cc0010022 0x19cc043810b025e) (w 0x1512043c4ad08ba 0x118c26b812f104a 0xd5c22e86730996 0x21c256802f1c4a)) (q (w 0x4400480390292 0xe40258148810f 0x400880270b32 0x136406b87d48097) (w 0x1c41e0856701ce 0x7e40fa82611102 0x140407b809b0192 0x5243398009005e))) (q (q (w 0x9c2cc80870072 0xe602580010022 0x179c10e85e313c1 0xcfc2e3862b1d46) (w 0x1ec41e084e709ca 0x2592025c78d0e32 0x60c4464025804a 0xe431e80a30cee)) (q (w 0x44017888f1122 0x1c600088990002 0x22f2043c0f50039 0x138400880a3805e) (w 0x3a402d40c580e2 0x3b8c78f405380a6 0xe40a5805300b7 0x42029c071018a)))) (q (q (q (w 0x14c01280710132 0x1ec4045405380e2 0x1c627284e700de 0x2408d82c3114e) (w 0x222c44f80390826 0xbc029889d0002 0xf0445340998022 0x44017889d0132)) (q (w 0x14e02980011116 0x4008802f0739 0x68c0818fac8133 0x266029809900e6) (w 0x38841f185ab1df9 0x1f1432b88c9015a 0x1f4c1b787b70f22 0x227c209811b04c2))) (q (q (w 0x8ea056c02f113a 0x17242d5869511d6 0x14477e87230e32 0xdbc3c8833f149e) (w 0x36c2062c7d304c2 0x1dfc0ea8ff904c6 0x1d243a286df029a 0x190c46885a30bbe)) (q (w 0x984039862d0802 0x101c2f98ea08193 0xf8c06484ab0c8a 0x226c3db80c507ba) (w 0x2b413087d306de 0x227c209811b067e 0x4445802f113a 0x2401c80530132)))))) (q (q (q (q (q (w 0x1a540d340538022 0xcfc80d87230e12 0x136c0a58e850e1e 0x22da04cc3e709be) (w 0xbec11940ad8936 0x3b7c1eb893f05fa 0x1744468899013e 0xbc0008891111e)) (q (w 0x22d404b409f8022 0x398204bc45d005e 0x15a40b98ef71e16 0x263448290230f26) (w 0xcfc045804b0f72 0xf0427384e50b8e 0x12c02e88aa8097 0x58426c852907b2))) (q (q (w 0x140408d83c11dbe 0x174459404b867e 0xa946118290818b 0x3261ec8a830632) (w 0x1f8a06cc4c51ba1 0x7414b80750a2a 0x253427c83550562 0x1174221802f0002)) (q (w 0x441618b0d0a2e 0x14d419f80c901b2 0x25c02580c50b4a 0x2420984c5013e) (w 0xe4008805308ba 0x1d60b882bc8097 0x6e400d8ecb0352 0x1d204bc4d909e6)))) (q (q (q (w 0x44402a83f51d96 0x55c0ad83bd0a52 0x58416a8aad012e 0x1cc1308fb105f2) (w 0x13143e9888d10ba 0x223442e801d1132 0x110c2628001111e 0xbc029800908ba)) (q (w 0x12c01c87d30022 0x31c30d830480ab 0x21401a822316be 0x6c76586050a62) (w 0x24406580450166 0x3d460787dd014e 0x22a442e801d02c2 0x2422e8443098a))) (q (q (w 0x1f4c008802f00a6 0x14201ac04b0072 0xf0426c852907b2 0x7745af40458b8e) (w 0x3b2c04281710dca 0x32c17c80b30036 0x7438180911456 0x21741b780a7052e)) (q (w 0x114130829b0fc6 0x13143e98c0f02c2 0xbc22e84430826 0x2401c8055006a) (w 0x6e008804b00a6 0x9201ac03f1139 0x3b454d805b0132 0x96017863d006a))))) (q (q (q (q (w 0x117c01282ad0085 0xe400d83d30022 0x6b43d740258002 0x1b7c34a8b071e5a) (w 0x30c1fd82c10692 0x3ebc130889f10f6 0x41e98035004a 0x6c31e8011005e)) (q (w 0x40341bb40258072 0x1dec0c380e91ac2 0x11cc3bb80a10e82 0x123c25083fb0b4a) (w 0x1a540054035952a 0x2d142b487fb0f06 0x66c0d485c70c56 0x1a1c06b82d5032e))) (q (q (w 0x184032806b0566 0x2e1ee833d0332 0x337c71e8c330201 0x1284005825b1232) (w 0x2fa005ca95091e 0x3bdc7be86b907fe 0x1a5448287010f7a 0x9d414486ef12c6)) (q (w 0x2a54247811b0016 0xc6401e400b8b8e 0x89c570855b0a66 0x1dc086813d0272) (w 0x8340c880830566 0x226400580e701ae 0xb0c08e85130a42 0x1f5c1a58165013e)))) (q (q (q (w 0x223424384a1091e 0x241568a95181e 0x224401c80250a02 0x21e4008802f111e) (w 0xf02005c0010036 0x2204161888900e2 0x46c008802f10fe 0x94280801b0012)) (q (w 0x7ca01ec00b0072 0x35c026820d0102 0xba466f807f01ce 0x1c946d1827304ea) (w 0xfec273825b0dda 0xab454a848f0942 0x224002403f8c56 0x1bdc032806b147a))) (q (q (w 0x237c7c387bb0f92 0x2a42ad40058c56 0x4f417c82270cda 0xacc03b810d02ae) (w 0x39c06b81910106 0x1484315803f000a 0x17431188bd0a26 0x1f740b0834b0586)) (q (w 0x22d41568c0f1152 0x1654a8487005e 0x2ac144877f1d3d 0x18ac04785c701e2) (w 0x50c066403f87f6 0xfe01f85930b2e 0x1e6c3dd86f7083d 0x1c845c7404391be))))))))) (q (q (q (q (q (q (q (q (w 0xcfc1ee85c906ce 0x26643a088d0808b 0x6a40228e871c42 0x9a415981e900c2) (w 0x3a407580d70322 0x144c290804301ce 0x22cc3f1834b023a 0x123c25083fb018a)) (q (w 0x140401a82c3152a 0xd6002803f181e 0x16542cb81431b9d 0xf400280350b26) (w 0xe401280090022 0x17940c740058016 0x1fec5a2830b04ae 0x2e1cc86cd0dda))) (q (q (w 0xbec250848f0301 0x21e44cf802105fa 0x6c0008891111e 0x98401280390a02) (w 0x86008802f000a 0x123c0348e110119 0x21fc04a8add0942 0x1edc0454035916a)) (q (w 0xf0456e836f09ca 0x8401a803f1102 0x140400d80090236 0xe43e98261004a) (w 0x26008802f000a 0x600480011131 0x3a1c1ee85c90d31 0x1d441b1894501d2)))) (q (q (q (w 0x123c1a48261067e 0x28c4448a9507f6 0xe400d80090002 0x6008802f000a) (w 0x38f480b80471749 0x1ec43dc89050f26 0xc245b580fe800b 0x19a2004c7010d56)) (q (w 0xf3a008c5cd09c6 0x15041c484e30e2e 0xf9c7a2806d1a4e 0x1ea451f87ab0e12) (w 0x1e4c61580010c26 0x6e00086130f4e 0x185c0de80cf0f55 0x400d88bd0043))) (q (q (w 0x3d141d18d268037 0x1e4c3d587090b8e 0x30ac000860f0f4e 0x430787a70f26) (w 0xd61418898804b 0x233c01a83a70001 0x38459a40358002 0x1e4c6158025006a)) (q (w 0x400d860f0f4e 0x227401080008037 0x28ec59a40218036 0x57459a40258002) (w 0x183c44f8025114a 0x6c45380210002 0x22ea00dc0011882 0x2cd400040218686))))) (q (q (q (q (w 0x158c1198564804b 0x9402b81fc806b 0x3c3439d40398002 0x124467403d8d9a) (w 0x213a01fc42f05b2 0xe401f878b0bf2 0x94307879f131a 0x169436340398002)) (q (w 0x430787a10286 0x10e5288000807f 0x9545838235060d 0x3a401e8043153a) (w 0x1cc79680630202 0x1b7c3598709007e 0x183c3d586951c8e 0x38c4468403d8002))) (q (q (w 0x17e42fd8d390f16 0x187c14485ab2002 0x23ac34a87a10286 0x1e7c3d5833f131a) (w 0xe401e80010c1e 0x6012801b0a02 0x179c2f483dd05d1 0x9651d88a48037)) (q (w 0x330201cc0c7191d 0x236c4c880170162 0x1e4c3cf89051796 0x3a5200bc6130f4e) (w 0x34a201ec4e71ab6 0x75c1848c6d0376 0x1eac384829d05fe 0xfe62080010c2e)))) (q (q (q (w 0xbfc2b780d50039 0x413b829d01f6 0x21946948c6c8087 0x67c05b8045836e) (w 0x3104000803f053a 0x1741b28220807f 0x11e01f88cb08b2 0x90414a80130259)) (q (w 0x3740b5401384ee 0x35406d88728097 0x59c5a484571c72 0x3c45c404d9146) (w 0x10c01f820700a3 0x101401f804d0002 0x4a023c001008e 0x4021804708b2))) (q (q (w 0x475780508027 0x2dc7908246808f 0xa740cf81630ade 0xf043f084d904ee) (w 0x3c00088b90ace 0x4c44a80471146 0x2334000803f1196 0x19f46314047807e)) (q (w 0x1cc45f84e104d6 0x3c04988b8809b 0x104c00082610a7a 0xfc0238013112a) (w 0x88400980d2807f 0xa4c2314047807e 0x146000843b17a6 0x81405b82450029)))))) (q (q (q (q (q (w 0xb140148277033e 0xd2c23c80010696 0x11c01f8053858a 0xc0408740558002) (w 0x9042b7876b087e 0x9c02a8fb904ee 0x11c01f80510026 0x402940558002)) (q (w 0x9c023833f0346 0x144453803f0026 0x22f401f804700aa 0x4e01f802f00aa) (w 0xde01b80d50319 0xda01fc0010095 0xca400140378002 0x283a001c45716fa))) (q (q (w 0xc12023c5ab094e 0xa740f4819b01c6 0x2d8a025c0010376 0xa401b801d0376) (w 0x414e82770ade 0xfc14040519882 0xde2001c4570006 0xcfc1ba804101c6)) (q (w 0xdc2b7889510e6 0xa414e8043033e 0x14400788b904ee 0xe14466403f8002) (w 0x22e401f801304c2 0x225400188a3001e 0x24a001c00100a2 0xfc209853d04c2)))) (q (q (q (w 0x144001800f1172 0x13141bd40038002 0x12c00e40138002 0x15bc014819f006e) (w 0x4001824104ee 0x2e9a01fc0030696 0x2c1c18680438352 0x1abc3588ab70e0e)) (q (w 0x9dc1308073020a 0x401f80030482 0xfe2cc80268007 0x632028c00102b1) (w 0x410740538002 0x15e000828a80ab 0xb5a02dc0010531 0x406a40638002))) (q (q (w 0x1a600080dc80cb 0xbaa035c00104ed 0x421f406d8002 0x1d600082ee80e3) (w 0x2d203fc00105e5 0x41f040818002 0x216000827a8107 0x2da044c001084d)) (q (w 0x4238408b8002 0x2460008476811b 0x392049c00104dd 0x405c40958002) (w 0x266000816c812f 0xbc204fc0010971 0x426440a18002 0x29e00084cc8147))))) (q (q (q (q (w 0x1432054c00109a9 0x405e40ab8002 0x2ce00085368163 0x153205ac0010a8d) (w 0x400740b78002 0x2e60008578801f 0x160205ec0010afd 0x406840bf8002)) (q (w 0x31600082408187 0xa2064c001049d 0x410240298002 0x33600081928197) (w 0x4ca067c0010539 0x408440d18002 0x35e000819e81ab 0xb1a06cc00105fd))) (q (q (w 0x407d40db8002 0x17622d805c8003 0x51206ec2211195 0x2252070c125007e) (w 0x1432140e3843e 0x3ec417e82fb165e 0x18ac1e08add09ca 0x1c2478d400584c2)) (q (w 0x184c63687ab01ce 0x1c2072c0cf00d6 0x30c00e40e981f2 0x33c06c806b014e) (w 0x6dc04586768187 0x2261a58089002a 0xad4621802d0261 0x232c04581b7011a)))) (q (q (q (w 0x35c014806b01ca 0x1ff2016c0cf01b2 0x39445c88a30066 0x4061800f005a) (w 0x2c5c2f98b928067 0xca075c92711da 0x35c014806b0112 0x321c0984033819e)) (q (w 0xc0db808d056a 0x36406b802900d6 0x200c55e4089819e 0x2224044808b110e) (w 0x1ac001887f110a 0x17406b80cf001e 0x200c74b40ed8066 0x1ac5d987b1120a))) (q (q (w 0x22e43fe84a5119a 0x174076802d01ca 0x3c00080c30066 0x224045402d819e) (w 0x2bc444403381ae 0xb443c8881110a 0xcc443800f10fe 0x2cbc00d405d8006)) (q (w 0x139417e82fb0076 0x2d142b5878d09ce 0xf040d485330b8e 0x2b84444833f00de) (w 0x221c02e834b002a 0x220443f88790066 0xa4007806b0006 0xb406780d901ae))))))) (q (q (q (q (q (q (w 0x494022808a8037 0x33c06b800301c2 0x346a019c01b005a 0xcc01682030256) (w 0x54446640458036 0xb402288951146 0x378c2da40458036 0x307c2e38b710fae)) (q (w 0x27418882d90cea 0x6c016800f0006 0x11602280330c7a 0x20406483030081) (w 0xc19982e3014e 0x35c06780d900d6 0x11401688950036 0x2e32020c045119a))) (q (q (w 0x22643f885c701d6 0x39c17c8070808b 0xfec19f8bb5168a 0x3ac19f8cb880bb) (w 0x116022805d1002 0x114071802b0fed 0x30c0d48ae10a66 0x18341a5804b002a)) (q (w 0xb400d80330082 0xa4007806b0006 0x5606780d901ae 0x3104442401b987e) (w 0x52014c003002a 0x1b7c12c402b84da 0x1ac30887ab0e12 0xbe47e48c8e805b)))) (q (q (q (w 0x984035802b0067 0x28c063402b802a 0x2340e38003177e 0x10603880750172) (w 0x102001c0030e95 0x1060628015001e 0x184a022c651038d 0x6e01588950036)) (q (w 0x27445c80050b31 0x54007801b0052 0x102001c01b0006 0x5413080030b96) (w 0x2dc050801c8007 0x194034801c800b 0x1a40668052801f 0x6ec0458004802b))) (q (q (w 0x36c06382bb036e 0x1d200dc0cf00d6 0x5400e806501e6 0xa603580cf0002) (w 0x16947828f03002d 0xae0168028802f 0x98401580951145 0x21fa015c0030052)) (q (w 0xbe40d481bd030a 0x1e7c07c82b70572 0x21ec04a8613019e 0xc035802b110a) (w 0x4417e80ac8057 0x5c47e8a3d18ee 0xb5400d88970c56 0x241404a80cf002a))))) (q (q (q (q (w 0x1e843cf870911da 0x223444586110f56 0x1640158879112a 0x31a008c00300d6) (w 0xadc00e801780aa 0x33c03580f90122 0x138c018402b8002 0x36c0f185070a16)) (q (w 0x3e401582b7018e 0x1ea435989271256 0x184c06787ab0f42 0x1640358413012a) (w 0x72016c0030022 0x352018c0b300fe 0x6f444e8bab06ba 0x41407380b90352))) (q (q (w 0x1acc44d80cf18da 0x1e8447289270f56 0xc309879f131a 0xb6008802d1882) (w 0x232a020c06b1005 0x6f406d88b90c32 0x3e415b80b9018e 0x22bc4518095019e)) (q (w 0xc008806b005a 0x12e1fb8124805b 0xc406382d50149 0x12c06780db00fe) (w 0x24ac04a82290fe2 0x1e843d486b3124e 0x224444586130f56 0x104c0168895111a)))) (q (q (q (w 0x16a008c0030022 0x2dc00e8069019a 0x1d406682ae805b 0xb0c00080c90106) (w 0x12e06380708063 0x1b404280d105aa 0xb448178de880a7 0x333430580710172)) (q (w 0x13641fc80f900a6 0x1fd40358a27153e 0xb0c017853b10fa 0x3a029c0030c56) (w 0x15603a82b90376 0x21e4035801505aa 0x9c071888d0c32 0xc161860d0062))) (q (q (w 0x2f4456087fe80b3 0x1f202dc003110e 0xbc02d805300f6 0xb0c5f0800303c6) (w 0x127c03d405380b2 0x9c071888d0fe2 0x183433b805900a6 0x2aea029c0030022)) (q (w 0xbec24784a105d2 0x17ac1d2831f067a 0x169476f8be110f6 0x227c44e82210cee) (w 0xbc029889b1116 0x14e00180110586 0x1c06d80f90095 0x3a2003c01100a6)))))) (q (q (q (q (q (w 0x3f2405c404b85f2 0x1c13080c501f2 0x25444540118022 0x1e00180070022) (w 0x4606781b714f5 0x6dc0dd808b0059 0x31c15a402d819e 0x232a016c02d01b6)) (q (w 0x90c45840538c26 0x8202cc003115e 0x32343cf805b80f2 0x33c21788cb00a6) (w 0x1ac27080cf005a 0x349c4654053800e 0x1343fe405d89c2 0x14c02e80490156))) (q (q (w 0x16a024c0070cf2 0x310421780cf191a 0x12444286170f3e 0x12600384e10b32) (w 0x22a2026cba30c2d 0x32343fa809719ee 0x22bc04f8a2700d6 0x14e001862b09c2)) (q (w 0x25c0db8ba7026d 0x289c03580cf0ffa 0x138402985a5009a 0x14e024862b000e) (w 0xc45581c3115d 0x17341ef899a80b7 0xa9c1bf892f1296 0x250c45f826111e6)))) (q (q (q (w 0x14c02d85a5009a 0x124315800709c2 0x16e700888480a7 0x1760018225115d) (w 0x1742d2804d00b5 0x1c270804900a6 0xbc75788a88093 0x1ac01640538006)) (q (w 0x12421780d30586 0x264007402d800e 0x1c7dc802c80b7 0x5e41e68508805b) (w 0x289c06f80a907ce 0x18ac01784e100a6 0xb60248007005a 0x124306803f0281))) (q (q (w 0x14e0168007085e 0x1c217845f0169 0x18f433b802d0092 0x61437f402d80a6) (w 0xbe415c830d0352 0x1ac03480cb0ed6 0x227400f8261018a 0x9445188a5005e)) (q (w 0x3f12024c02d000e 0x20c03a817901ce 0x31400f82610092 0x1c01288a3114a) (w 0x1ac02a401f805a 0x226c026801e804b 0x3a5a024c003005a 0x26344828ba10086))))) (q (q (q (q (w 0xbc44e85c7003e 0x228c062806b1136 0x10e001802d0092 0x7c02187b11871) (w 0x7e001802d1136 0x171c2cc8b0f1b8d 0x274451802f113a 0x226c003801f10f6)) (q (w 0x42003c003005a 0x5404b8a39010e 0x46001809f00d6 0x36d405881bd13e9) (w 0x28400e840d01e6 0x1ac067800101b6 0x2f4406a40018006 0x22a00fc0030836))) (q (q (w 0x36c0008039036e 0xc7c5ee402d80d6 0xe63fe8885094a 0x6e00a8f210035) (w 0x540128093010d 0x314035800708ba 0xad402280048087 0x314035802f0132)) (q (w 0x315c77b8034800b 0x23942e3853517be 0x1e7c482898d0f42 0xd630887a70f26) (w 0x1acc49388e5003d 0x22c430887ab0f42 0xc0038501005a 0xbe45fe8c8e803f)))) (q (q (q (w 0x1ac00f8261061a 0xcc186401f930a 0x374035802d04c2 0xb60038501003e) (w 0x3f406680610261 0x23415a80e71886 0x33c000808b036e 0x1c0c5748a6100d6)) (q (w 0x140400f80dd005a 0xac3fa4001800e 0xc014887d1a5e 0x18443d088ed1872) (w 0x28ba00fcc410002 0x169431580cf0082 0x2b1a015c003115e 0xe40d983a502c2))) (q (q (w 0x1cc10b84f7110a 0x7c45785a50056 0x1c000863d0cea 0x7840f840018006) (w 0x1c22d802f0292 0x23b4004401f8006 0x1ac43e87f51726 0x18ac51740098006)) (q (w 0xc4004804b0b4a 0x31400f862b0052 0xbc22d80bf06ae 0x600180070002) (w 0x223c004c1bd16c5 0x18443d58709006a 0x22444468027112a 0xc067806b0002)))))))) (q (q (q (q (w 0x4446804d003f 0xbe451740298006 0x2e840d482b50057 0xa407185c7161e) (w 0x33c00f862b0b4a 0xc0358001111a 0x9c6208894803f 0x2232014c01f0002)) (q (w 0xc0148001009a 0xb40bb80e2805b 0x223400f82610052 0x72a000c0030002) (w 0x403480b8ef70f7e 0x26344828bdf006a 0x18443d5879f0e12 0x171c30680590182))) (q (q (w 0x2200fc001085e 0x7c010806b019e 0x266208001085e 0x11c5d9849305d1) (w 0x1fd463b803d061e 0x1c2447688eb120a 0x1eac3d0879f0022 0x274455887d0c26)) (q (w 0x13400180090002 0x2004cc410012 0x2c7c61c4011942a 0x2f418c81791eb2) (w 0x13140318013085a 0x6a009c00708ba 0x140406e806b019e 0x242cc8885000e)))) (q (q (w 0x16a44fc401b8002 0xec1b986ed0e12 0x362419f84e50f06 0x22fc2e385350782) (w 0x6c1308add115e 0x7e00180010012 0x1ac3d182f91991 0x22c37d89ac8043)) (q (w 0x2a4402b402980d6 0x22e4010800f0052 0x6c1308073003e 0x14042cc80dd110a) (w 0x240358001000e 0x547908024801f 0x6e067800900d6 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,1040470),(1,229),(2,9298280526567569588265),(3,1835135),(4,1040505),(5,2329638690086566881314620336029983222834356474843303870504),(6,1026901535856230416),(7,16644038780),(8,69827377815653),(9,75263491412734718017249381),(10,959367887646138408),(11,105015709769861),(12,76473745596118427118272596),(13,136353737072680),(14,9798992004),(17,8053940326),(18,117110337617960),(19,136903559970902),(21,105011750060140),(23,2040039),(24,136903627350056),(27,117110337732755),(31,136903559970901),(33,1121521665836048424),(40,103366442500260),(45,136903493402773),(47,1026907036435193956),(51,455615735456476973395154903063),(53,179),(55,15237839337042903621719),(56,16711663766),(59,80274080735272),(65,16711450772),(66,16711647365),(71,4686022490507453284431),(76,16711663751),(77,1121521665903853652),(93,15238334719805694337064),(95,16712007896),(98,2039993),(100,10537312390),(103,1515560),(110,138546787582048),(114,991272),(138,68726389776425),(148,68726255427613),(152,57733181584610906826932264),(180,9187491976829337337896),(222,15503515688),(227,1035923583015108649),(232,11073994836),(256,563006585048891477),(272,138555176222816),(283,1139547610493493464),(301,14610384314611744284750),(340,38387305937422798216142889),(353,16711622696),(369,1117010369560412188),(409,69824827531293),(419,463926292795531286),(425,111227079015748392039858284),(427,128108541542441),(468,228705666981956),(480,69825901346903),(691,69825901289489),(716,8322211925),(780,563006585048932437),(808,138551150108828),(870,3252519),(881,1769972933713313868),(1043,1711554783766814797),(1079,125352781979717),(1178,3449173),(1184,563005484933226578),(1231,572025879065509936),(1238,2621481),(1240,3121473),(1246,1896106156053831718),(1310,208915598884909),(1329,1603350193733673028),(1360,4612235516961729716306),(1376,53332018757661),(1387,6778789929),(1473,1035945576267300947),(1564,208915733127269),(1568,991273),(1587,229256563826773),(1732,1612358492500041815),(1888,186923755429973),(1936,136349576364152)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2753263 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0xae415a80171e41 0xb8c6c488b9037a 0x250463384a50ef6 0x33c00d888507f6) (w 0x22bc0358001085e 0x5e001800f0012 0x22bc4d689b11871 0xc00b800f0012)) (q (w 0x166400c80dc801f 0x421780070a02 0xc00780c50012 0x3a008c011002f) (w 0xd4a00cc0030086 0x1dc4138a3d0016 0x1c64399878d00be 0x343ed86ff0f62))) (q (q (w 0xcfc037816109ca 0x22ac3fa83c10ace 0x1c2e38011011e 0xfec00b862b018a) (w 0x64217809b0666 0x1e0018001001e 0x30e43db89351d81 0x5c01780071152)) (q (w 0x3c00c842f0136 0x20a003c0030002 0x26b40648703137a 0x3bc00e80850ca2) (w 0x26415a81a9038e 0x1ac4cf82f900e2 0x18f400780c5005e 0x2e00b800704c2)))) (q (q (q (w 0x314009802b0009 0x1694003862b0c7a 0x3c017800b1152 0x2a82002c003002e) (w 0x1443f8b830552 0x2c01188a90b4a 0xbc0048001085e 0x1c00b862b001e)) (q (w 0xc7c56040018006 0x407288cc800b 0x740278130800f 0x33c035803700a2) (w 0x400188b28013 0x20c004805a8017 0x22240e88025002a 0x4003806b0586))) (q (q (w 0x2004018803e8013 0x22f445980050c32 0x40048007005e 0x5a401f40058006) (w 0x360048005000e 0x22643aa84ed0175 0x96c01886e30d9a 0x1db41d4848f0942)) (q (w 0x298c63382011002 0x21bc00681290b4a 0x231c45e88b3114e 0x240028007005e) (w 0x2b5c002c0030002 0xc00088b3114e 0x1462088cc800f 0x116c11b40098002))))) (q (q (w 0x362808221004e 0x3445981151179 0x14000802f06ae 0x3600480070006) (w 0xbc1ab845d017d 0x10bc04d8003000a 0xc0038009001a 0xd1c19f8066800f)) (q (w 0x14437806b018a 0x2c0018001000e 0xbc45e800d0012 0x10012) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h12 h16 h27 h28 h30 h32 h33 h36 h44 h52 h56 h58 h59 h64 h79 h91 h100 h122 h123 h127
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753263 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3960 u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1065 85),(R u57 Z2076 57),(R u121 Z2940 121)⟩,⟨⟨Z285,Z4118,Z285,Z285⟩,(R u121 Z1280 121),(R u101 Z2320 101),Z3321⟩,⟨(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),(R u91 (R u79 Z1591 79) 91),Z2435,Z3615⟩,⟨Z898,(R u101 Z1894 101),Z2675,Z3791⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4004,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1108 85),Z2154,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z383,Z4136,Z383,Z383⟩,(R Z1340 u122 122),Z2346,Z3401⟩,⟨(R (R (R Z694 u10 10) u16 16) u30 30),(R u36 Z1727 36),Z2478,Z3658⟩,⟨Z930,(R u101 Z1935 101),(R u101 (R u85 Z2746 85) 101),Z3859⟩⟩,⟨⟨⟨Z88,Z4026,Z88,Z88⟩,(R u85 Z1158 85),Z2200,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u65 Z434 65),Z4157,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u91 Z1424 91),Z2366,Z3458⟩,⟨(R u79 Z753 79),(R u36 Z1774 36),Z2560,Z3718⟩,⟨(R u91 Z979 91),Z1983,(R Z2802 u120 120),Z3881⟩⟩,⟨⟨⟨Z141,Z4048,Z141,Z141⟩,(R u56 (R u32 Z1200 32) 56),(R (R Z2273 u76 76) u100 100),(R Z3210 u122 122)⟩,⟨(R Z507 u76 76),Z1532,Z2388,Z3517⟩,⟨(R u79 Z807 79),(R (R (R u36 Z1839 36) u44 44) u52 52),Z2613,Z3761⟩,⟨Z1028,(R u36 Z2022 36),(R u56 Z2863 56),Z3915⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3984,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R u85 Z1073 85),(R u121 Z2100 121),(R u121 Z2944 121)⟩,⟨⟨Z290,(R Z4123 u127 127),Z290,Z290⟩,(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),Z2330,Z3327⟩,⟨(R (R Z642 u5 5) u15 15),(R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3619⟩,⟨Z904,(R u101 (R Z1904 u69 69) 101),(R (R Z2694 u100 100) u120 120),Z3818⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4008,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1112 85),(R Z2167 u122 122),Z3105⟩,⟨⟨Z392,Z4141,Z392,Z392⟩,(R u91 Z1373 91),Z2350,Z3432⟩,⟨Z705,(R Z1737 u33 33),Z2483,Z3665⟩,⟨Z936,(R u101 Z1939 101),(R u56 Z2766 56),Z3863⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4031,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1168 85),Z2207,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u65 Z443 65),(R Z4161 u127 127),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1447,Z2370,Z3496⟩,⟨(R u79 Z762 79),Z1785,(R (R Z2567 u52 52) u58 58),Z3724⟩,⟨Z989,(R u101 Z1988 101),(R u56 Z2812 56),Z3885⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4086,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1220,(R u37 Z2278 37),(R (R Z3232 u59 59) u64 64)⟩,⟨(R u12 Z516 12),Z1544,Z2403,Z3524⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R Z2619 u52 52) u59 59),Z3769⟩,⟨Z1037,(R u36 Z2029 36),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3996,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1080 21),Z2112,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u79 Z331 79),Z4127,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1325,Z2336,Z3335⟩,⟨(R u79 Z648 79),(R u101 (R u65 Z1692 65) 101),Z2466,Z3639⟩,⟨Z922,(R u37 Z1908 37),Z2700,Z3828⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4014,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1131 21),Z2181,(R u57 Z3117 57)⟩,⟨⟨Z403,Z4146,Z403,Z403⟩,(R u91 Z1381 91),Z2354,Z3437⟩,⟨Z714,Z1758,Z2487,Z3680⟩,⟨(R Z957 u27 27),(R u37 Z1959 37),Z2770,Z3873⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4039,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1182,(R Z2220 u123 123),Z3193⟩,⟨Z491,(R u85 Z1475 85),Z2374,Z3505⟩,⟨(R u79 Z770 79),Z1810,Z2586,Z3747⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1998 101),(R u56 Z2816 56),Z3901⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z4094,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,Z1235,(R u37 Z2290 37),(R Z3237 u59 59)⟩,⟨(R u79 Z551 79),(R Z1548 u96 96),Z2409,Z3564⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1879 37),Z2630,Z3778⟩,⟨Z1041,Z2052,(R u57 Z2923 57),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4000,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1103 85),(R (R (R Z2141 u10 10) u44 44) u58 58),Z3095⟩,⟨⟨(R u79 Z344 79),(R Z4132 u127 127),(R u79 Z344 79),(R u79 Z344 79)⟩,(R Z1336 u122 122),Z2342,Z3375⟩,⟨(R Z669 u69 69),Z1712,Z2472,Z3652⟩,⟨Z926,(R u37 Z1915 37),(R u37 (R u21 Z2720 21) 37),Z3833⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4021,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1144 21),(R (R Z2193 u44 44) u59 59),(R u121 Z3150 121)⟩,⟨⟨(R u1 Z417 1),Z4151,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R u91 Z1391 91) u123 123),Z2359,Z3447⟩,⟨Z719,Z1765,(R u121 Z2516 121),Z3712⟩,⟨Z969,(R u37 Z1970 37),Z2797,Z3877⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4043,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u32 Z1193 32),Z2252,(R Z3205 u122 122)⟩,⟨Z503,(R u85 Z1488 85),Z2382,Z3510⟩,⟨(R u79 Z774 79),(R Z1814 u100 100),(R Z2592 u122 122),Z3756⟩,⟨Z1018,Z2011,Z2851,Z3909⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4114,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R u121 Z1268 121),(R u101 Z2310 101),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩,⟨(R u91 (R u79 Z557 79) 91),Z1553,(R u79 Z2417 79),Z3570⟩,⟨Z883,(R u101 Z1889 101),(R Z2642 u123 123),Z3784⟩,⟨(R u85 Z1060 85),Z2064,(R u57 Z2927 57),Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3981,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1066 85),(R u57 Z2080 57),(R u121 Z2941 121)⟩,⟨⟨Z287,Z4119,Z287,Z287⟩,Z1288,(R u101 Z2322 101),Z3322⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R u91 (R u79 Z1596 79) 91),Z2437,Z3616⟩,⟨Z899,(R u101 Z1895 101),Z2677,Z3792⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4005,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1109 85),Z2158,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z386,Z4138,Z386,Z386⟩,(R u91 Z1369 91),Z2347,Z3425⟩,⟨(R (R (R Z697 u10 10) u16 16) u30 30),(R u36 Z1728 36),Z2479,Z3660⟩,⟨Z931,(R u101 Z1936 101),Z2753,Z3860⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4027,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1159 85),Z2201,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4158,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u91 Z1429 91),Z2367,Z3488⟩,⟨(R u79 Z756 79),(R u36 Z1775 36),(R (R Z2562 u52 52) u58 58),Z3719⟩,⟨(R u91 Z980 91),(R u101 Z1985 101),(R Z2803 u120 120),Z3882⟩⟩,⟨⟨⟨(R u12 Z149 12),(R Z4049 u127 127),(R u12 Z149 12),(R u12 Z149 12)⟩,(R u56 Z1201 56),(R (R Z2274 u76 76) u100 100),Z3225⟩,⟨(R Z509 u76 76),Z1533,Z2390,Z3519⟩,⟨(R u79 Z812 79),(R (R u36 Z1840 36) u44 44),(R (R Z2615 u52 52) u59 59),Z3762⟩,⟨Z1031,(R u56 (R u36 Z2023 36) 56),(R u56 Z2869 56),(R Z3917 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3990,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u121 Z2102 121),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z293,Z4124,Z293,Z293⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),Z2332,Z3328⟩,⟨(R (R Z644 u5 5) u15 15),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3620⟩,⟨Z906,Z1905,(R (R Z2696 u100 100) u120 120),Z3823⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4011,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1128,(R Z2168 u122 122),(R u57 Z3106 57)⟩,⟨⟨Z400,Z4142,Z400,Z400⟩,(R u91 Z1375 91),Z2351,Z3433⟩,⟨Z706,Z1755,Z2484,Z3666⟩,⟨Z942,(R u101 Z1941 101),(R u56 Z2767 56),Z3864⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4032,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1170 85),Z2214,Z3186⟩,⟨⟨(R u65 Z447 65),Z4165,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u21 Z1458 21),Z2371,Z3500⟩,⟨(R u79 Z763 79),(R Z1791 u33 33),Z2579,Z3733⟩,⟨Z990,(R u101 Z1995 101),(R u56 Z2813 56),Z3886⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z4088,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,(R (R Z1230 u96 96) u120 120),(R u37 Z2281 37),(R (R Z3233 u59 59) u64 64)⟩,⟨(R u12 Z521 12),Z1545,(R Z2404 u15 15),Z3525⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1873 37),(R Z2620 u59 59),Z3773⟩,⟨Z1038,(R u56 (R u36 Z2030 36) 56),(R (R u56 Z2883 56) u64 64),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3997,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1082 21),Z2117,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z333,Z4128,Z333,Z333⟩,Z1326,Z2339,Z3337⟩,⟨Z650,(R u101 (R u65 Z1698 65) 101),Z2467,Z3641⟩,⟨Z923,(R u37 Z1910 37),(R u37 (R u21 Z2710 21) 37),Z3829⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4015 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1133 21),Z2183,(R u57 Z3118 57)⟩,⟨⟨Z404,(R Z4147 u127 127),Z404,Z404⟩,(R u91 Z1384 91),Z2355,Z3439⟩,⟨Z716,(R Z1760 u100 100),Z2488,Z3707⟩,⟨(R Z960 u27 27),(R u37 Z1960 37),Z2771,Z3874⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4040,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u32 Z1187 32),(R Z2221 u123 123),Z3198⟩,⟨Z492,(R u85 Z1478 85),Z2375,Z3506⟩,⟨(R u79 Z771 79),Z1811,(R Z2588 u122 122),Z3749⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1999 101),Z2823,Z3905⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z4098,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,(R u57 Z1242 57),(R u37 Z2296 37),Z3302⟩,⟨(R u91 Z554 91),(R Z1549 u96 96),(R u79 Z2412 79),Z3566⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1880 37),Z2636,Z3780⟩,⟨(R u21 Z1044 21),(R (R Z2058 u100 100) u120 120),(R u57 Z2924 57),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4001,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1104 85),(R (R Z2142 u10 10) u58 58),Z3096⟩,⟨⟨(R Z349 u69 69),Z4133,(R Z349 u69 69),(R Z349 u69 69)⟩,(R Z1337 u122 122),Z2343,Z3378⟩,⟨Z671,(R u36 Z1723 36),Z2473,Z3653⟩,⟨Z927,(R u101 Z1932 101),(R u101 (R u85 Z2736 85) 101),Z3835⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4023,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1154,(R (R Z2194 u44 44) u59 59),(R Z3155 u127 127)⟩,⟨⟨(R u1 Z420 1),Z4152,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R u91 Z1392 91) u123 123),Z2361,Z3452⟩,⟨Z720,(R u36 Z1770 36),Z2537,Z3713⟩,⟨(R u91 Z970 91),(R u37 Z1971 37),Z2798,Z3878⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4044,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u56 Z1195 56),Z2255,(R Z3206 u122 122)⟩,⟨Z504,(R u85 Z1490 85),Z2383,Z3512⟩,⟨(R u79 Z775 79),(R u36 Z1819 36),(R Z2593 u122 122),Z3758⟩,⟨Z1019,(R u36 Z2016 36),(R (R Z2854 u120 120) u127 127),Z3910⟩⟩,⟨⟨⟨Z247,Z4115,Z247,Z247⟩,(R u121 Z1271 121),(R u101 Z2311 101),Z3317⟩,⟨(R u91 Z558 91),(R u32 Z1557 32),(R u79 Z2421 79),Z3610⟩,⟨Z894,(R u101 Z1890 101),(R Z2644 u123 123),Z3786⟩,⟨(R u85 Z1061 85),(R u57 Z2067 57),(R u57 Z2928 57),Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3982,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1068 85),(R u121 Z2093 121),(R u121 Z2942 121)⟩,⟨⟨Z288,Z4121,Z288,Z288⟩,(R (R (R Z1309 u10 10) u28 28) u30 30),Z2325,Z3323⟩,⟨(R (R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28) u44 44),(R u32 (R (R (R Z1627 u16 16) u28 28) u30 30) 32),(R (R Z2456 u44 44) u64 64),Z3617⟩,⟨Z901,(R u101 Z1896 101),Z2682,Z3816⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4006,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1110 85),(R Z2164 u122 122),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z389,Z4139,Z389,Z389⟩,(R u91 Z1370 91),Z2348,Z3427⟩,⟨Z702,Z1729,Z2480,Z3661⟩,⟨Z932,(R u101 Z1937 101),(R u56 Z2764 56),Z3861⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4028,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1166 85),Z2203,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u65 Z440 65),Z4159,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1435,Z2368,Z3491⟩,⟨(R u79 Z757 79),Z1782,(R (R Z2563 u52 52) u58 58),Z3721⟩,⟨(R u91 Z982 91),(R u101 Z1986 101),Z2806,Z3883⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z4082,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,(R u56 (R u32 Z1202 32) 56),(R (R Z2275 u76 76) u100 100),Z3226⟩,⟨(R Z511 u76 76),Z1536,Z2394,Z3521⟩,⟨Z818,(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R Z2616 u52 52) u59 59),Z3763⟩,⟨Z1033,(R u56 Z2025 56),(R u56 Z2875 56),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3992,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1076,(R u121 Z2106 121),Z3052⟩,⟨⟨(R Z298 u69 69),Z4125,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),Z2333,Z3331⟩,⟨(R u79 Z645 79),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2462,Z3632⟩,⟨Z920,(R u37 Z1906 37),(R (R Z2698 u100 100) u120 120),Z3826⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4012,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1129,(R Z2169 u122 122),(R u57 Z3111 57)⟩,⟨⟨Z401,Z4143,Z401,Z401⟩,(R u91 Z1378 91),Z2352,Z3434⟩,⟨Z708,Z1756,Z2485,Z3668⟩,⟨Z943,Z1957,(R u56 Z2768 56),Z3866⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4033 u127 127),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1171 85),(R Z2217 u123 123),Z3187⟩,⟨⟨(R u65 Z450 65),(R Z4166 u127 127),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1461 21),Z2372,Z3501⟩,⟨(R u79 Z764 79),Z1808,Z2580,Z3742⟩,⟨Z992,(R u101 Z1996 101),(R u56 Z2814 56),Z3899⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4090,(R u36 Z157 36),(R u36 Z157 36)⟩,(R (R Z1233 u96 96) u120 120),(R u37 Z2284 37),(R (R Z3234 u59 59) u64 64)⟩,⟨(R (R Z538 u15 15) u27 27),Z1546,(R Z2406 u15 15),Z3543⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1875 37),Z2626,Z3775⟩,⟨Z1039,(R u56 Z2031 56),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3998,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1083 21),(R (R Z2138 u44 44) u58 58),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u79 Z334 79),Z4130,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1328,Z2340,Z3339⟩,⟨Z651,(R u101 (R u65 Z1703 65) 101),Z2469,Z3644⟩,⟨Z924,(R u37 Z1911 37),(R u37 (R u21 Z2716 21) 37),Z3830⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4016 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1140 21),Z2188,(R u121 Z3137 121)⟩,⟨⟨Z405,Z4148,Z405,Z405⟩,(R (R u91 Z1389 91) u123 123),Z2356,Z3445⟩,⟨Z717,(R Z1761 u100 100),(R u57 Z2490 57),Z3708⟩,⟨(R Z962 u27 27),(R u37 Z1961 37),Z2778,Z3875⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4041,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u56 Z1189 56),(R Z2222 u123 123),Z3199⟩,⟨Z495,(R u85 Z1481 85),Z2376,Z3508⟩,⟨(R u79 Z772 79),(R Z1812 u100 100),(R Z2589 u122 122),Z3752⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z2000 101),Z2824,Z3907⟩⟩,⟨⟨⟨Z173,Z4100,Z173,Z173⟩,(R u57 Z1245 57),Z2299,(R (R (R Z3312 u96 96) u120 120) u127 127)⟩,⟨(R u91 (R u79 Z555 79) 91),(R Z1550 u96 96),Z2413,Z3568⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1885 37),Z2639,Z3782⟩,⟨(R u21 Z1046 21),(R (R Z2060 u100 100) u120 120),(R u57 Z2925 57),Z3953⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4002,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1106 85),(R (R (R Z2143 u10 10) u44 44) u58 58),Z3097⟩,⟨⟨Z365,Z4134,Z365,Z365⟩,(R Z1338 u122 122),Z2344,Z3395⟩,⟨(R (R (R Z692 u10 10) u16 16) u30 30),(R u36 Z1724 36),Z2474,Z3654⟩,⟨Z928,(R u101 Z1933 101),(R u101 (R u85 Z2742 85) 101),Z3854⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4024,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1156 85),(R (R Z2195 u44 44) u59 59),Z3158⟩,⟨⟨(R u1 Z421 1),(R Z4153 u127 127),(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R u91 Z1393 91) u123 123),Z2362,Z3454⟩,⟨Z721,(R u36 Z1771 36),Z2541,Z3715⟩,⟨(R u91 Z971 91),(R u37 Z1972 37),Z2799,Z3879⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4045,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u56 (R u32 Z1197 32) 56),Z2261,(R Z3207 u122 122)⟩,⟨Z505,(R u85 Z1493 85),Z2385,Z3514⟩,⟨(R u79 Z776 79),(R u36 Z1822 36),Z2594,Z3759⟩,⟨Z1021,(R u56 (R u36 Z2017 36) 56),(R (R Z2856 u120 120) u127 127),Z3911⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4116,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u121 (R u91 Z1274 91) 121),(R u101 Z2316 101),Z3318⟩,⟨(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28),(R u32 Z1562 32),(R u79 Z2426 79),Z3613⟩,⟨Z896,(R u101 Z1891 101),(R Z2645 u123 123),Z3787⟩,⟨(R u85 Z1062 85),(R u57 Z2070 57),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3983,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1069 85),(R u121 Z2096 121),(R u121 Z2943 121)⟩,⟨⟨Z289,Z4122,Z289,Z289⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2329,Z3325⟩,⟨Z618,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3618⟩,⟨Z903,(R u101 Z1898 101),Z2688,Z3817⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4007,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1111 85),(R Z2166 u122 122),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z391,(R Z4140 u127 127),Z391,Z391⟩,(R u91 Z1372 91),Z2349,Z3430⟩,⟨Z703,Z1732,Z2482,Z3663⟩,⟨Z934,(R u101 Z1938 101),(R u56 Z2765 56),Z3862⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4029,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1167 85),Z2205,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u65 Z441 65),(R Z4160 u127 127),(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1446 u76 76) u96 96),Z2369,Z3495⟩,⟨(R u79 Z759 79),Z1783,(R (R Z2565 u52 52) u58 58),Z3722⟩,⟨Z985,(R u101 Z1987 101),(R u56 Z2811 56),Z3884⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4084,(R u36 Z151 36),(R u36 Z151 36)⟩,Z1214,Z2276,Z3231⟩,⟨Z512,Z1543,Z2399,Z3522⟩,⟨Z830,(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R Z2618 u52 52) u59 59),Z3764⟩,⟨Z1036,(R u56 (R u36 Z2028 36) 56),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3995,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1077 21),(R u121 Z2109 121),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z300,Z4126,Z300,Z300⟩,Z1320,Z2335,Z3333⟩,⟨(R u79 Z647 79),(R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64),Z2464,Z3635⟩,⟨Z921,(R u37 Z1907 37),(R (R Z2699 u100 100) u120 120),Z3827⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4013,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1130 21),Z2170,(R u57 Z3112 57)⟩,⟨⟨Z402,Z4145,Z402,Z402⟩,(R u91 Z1379 91),Z2353,Z3436⟩,⟨Z709,Z1757,Z2486,Z3670⟩,⟨Z946,Z1958,(R u56 Z2769 56),Z3868⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4037,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1180,(R Z2219 u123 123),Z3192⟩,⟨⟨Z455,(R Z4167 u127 127),Z455,Z455⟩,(R u21 Z1467 21),Z2373,Z3503⟩,⟨(R u79 Z765 79),Z1809,Z2583,Z3746⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1997 101),(R u56 Z2815 56),Z3900⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4093,(R u12 Z158 12),(R u12 Z158 12)⟩,(R (R Z1234 u96 96) u120 120),(R u37 Z2287 37),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u91 (R u79 Z550 79) 91),(R Z1547 u96 96),(R Z2408 u15 15),Z3563⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1876 37),Z2627,Z3776⟩,⟨Z1040,Z2046,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3999,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1086 21),(R (R (R Z2140 u10 10) u44 44) u58 58),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u79 Z335 79),Z4131,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1331,Z2341,Z3341⟩,⟨(R u79 Z660 79),(R u101 (R u65 Z1704 65) 101),Z2471,Z3649⟩,⟨Z925,(R u37 Z1913 37),(R u37 (R u21 Z2719 21) 37),Z3832⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4017,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1142 21),(R (R Z2191 u44 44) u59 59),(R u121 Z3138 121)⟩,⟨⟨Z406,Z4149,Z406,Z406⟩,(R (R u91 Z1390 91) u123 123),Z2358,Z3446⟩,⟨Z718,(R Z1762 u100 100),(R Z2511 u33 33),Z3710⟩,⟨(R u91 Z967 91),(R u37 Z1969 37),Z2796,Z3876⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4042,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u56 (R u32 Z1191 32) 56),Z2250,Z3204⟩,⟨Z502,(R u85 Z1482 85),Z2377,Z3509⟩,⟨(R u79 Z773 79),(R Z1813 u100 100),(R Z2591 u122 122),Z3754⟩,⟨Z1017,Z2009,Z2832,Z3908⟩⟩,⟨⟨⟨Z179,(R Z4102 u127 127),Z179,Z179⟩,(R u121 (R u91 Z1265 91) 121),(R u101 Z2304 101),(R (R (R Z3314 u96 96) u120 120) u127 127)⟩,⟨(R u79 Z556 79),(R Z1552 u96 96),(R u79 Z2415 79),Z3569⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R Z2641 u123 123),Z3783⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2062 u100 100) u120 120),(R u57 Z2926 57),Z3954⟩⟩⟩,⟨⟨⟨⟨Z35,Z4003,Z35,Z35⟩,(R u85 Z1107 85),Z2145,Z3098⟩,⟨⟨(R Z378 u16 16),Z4135,(R Z378 u16 16),(R Z378 u16 16)⟩,(R Z1339 u122 122),Z2345,Z3399⟩,⟨(R (R Z693 u10 10) u16 16),(R u36 Z1726 36),Z2475,Z3656⟩,⟨Z929,(R u101 Z1934 101),(R u101 (R u85 Z2745 85) 101),Z3858⟩⟩,⟨⟨⟨Z87,Z4025,Z87,Z87⟩,(R u85 Z1157 85),Z2198,Z3166⟩,⟨⟨(R Z429 u10 10),Z4156,(R Z429 u10 10),(R Z429 u10 10)⟩,(R u91 Z1422 91),Z2365,Z3456⟩,⟨Z723,(R u36 Z1773 36),Z2551,Z3716⟩,⟨Z972,(R u37 Z1974 37),(R Z2801 u120 120),Z3880⟩⟩,⟨⟨⟨Z139,Z4047,Z139,Z139⟩,(R u32 Z1199 32),(R (R Z2271 u76 76) u100 100),(R Z3209 u122 122)⟩,⟨(R Z506 u76 76),Z1496,Z2387,Z3515⟩,⟨(R u79 Z805 79),(R u36 Z1831 36),Z2607,Z3760⟩,⟨Z1024,(R u56 Z2019 56),(R u56 Z2862 56),Z3912⟩⟩,⟨⟨⟨Z284,Z4117,Z284,Z284⟩,(R u121 (R u91 Z1277 91) 121),(R u101 Z2317 101),Z3319⟩,⟨(R (R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28) u44 44),(R (R Z1579 u15 15) u27 27),(R Z2429 u127 127),Z3614⟩,⟨Z897,(R u101 Z1892 101),(R Z2646 u123 123),Z3789⟩,⟨(R u85 Z1064 85),(R u57 Z2074 57),(R u121 Z2939 121),Z3959⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
