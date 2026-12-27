import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s2632563 : Store4 := (node (node (node (node (node (lf 57349) (lf 483363) (lf 1080987069898670284) (lf 8188182590)) (node (lf 92918464454791) (lf 11879653521) (lf 712783) (lf 3244349)) (node (lf 30238247673863) (lf 9224227824150620029082) (lf 136905372803241) (lf 10939990040)) (node (lf 1351843) (lf 5436399685) (lf 132507057660081) (lf 123157382692916))) (node (node (lf 873787397950718084) (lf 3020201997) (lf 14564352197) (lf 3252619)) (node (lf 96217938911367) (lf 12550824083) (lf 6913040483) (lf 3162443)) (node (lf 100615985488007) (lf 16980091061) (lf 68726792429645) (lf 12080889908)) (node (lf 125905424130181) (lf 1925327) (lf 2056439) (lf 14362894422))) (node (node (lf 1105927) (lf 3154436111) (lf 1108004270019068102) (lf 3244315)) (node (lf 1812111379) (lf 34638307680295) (lf 130307497435301) (lf 3162467)) (node (lf 972861642219094152) (lf 2105535) (lf 7584211047) (lf 12215148598)) (node (lf 88859811084653856798556166) (lf 5436465223) (lf 1117028512710705334) (lf 126458870415456))) (node (node (lf 7305658333200028598407) (lf 62125695688745) (lf 761947) (lf 3309863)) (node (lf 1243022085866012676) (lf 1482921) (lf 131407143297191) (lf 83572547584016)) (node (lf 87421577519247) (lf 15369543813) (lf 62129856946257) (lf 16912449571)) (node (lf 22542538801160) (lf 6510223437) (lf 68727732019293) (lf 16913358972)))) (node (node (node (lf 286727) (lf 1532077) (lf 1080987069898653840) (lf 141304224686305)) (node (lf 756688309476966532) (lf 1466419) (lf 6510321697) (lf 3326271)) (node (lf 47832446984199) (lf 1423171021246464044) (lf 1117024664621449384) (lf 13087473688)) (node (lf 1351717) (lf 43985163288584) (lf 9445818464107210014896) (lf 131953475846196))) (node (node (lf 4630585349) (lf 15906250925) (lf 14497235092) (lf 3326211)) (node (lf 1187857) (lf 29140480991253) (lf 1876069) (lf 3293515)) (node (lf 6715326495144419672198) (lf 4228309039) (lf 139104396091621) (lf 15033679968)) (node (lf 8412490009117514285188) (lf 1679437) (lf 2056419) (lf 1925315))) (node (node (lf 2617434119) (lf 4058562945784431820814) (lf 1108004270018969750) (lf 3244321)) (node (lf 5570224147) (lf 34088551858214) (lf 1062975421309026468) (lf 3342691)) (node (lf 12550660251) (lf 140750240579760) (lf 7584210991) (lf 14362632278)) (node (lf 127005875314855) (lf 909391) (lf 1153058410315186392) (lf 138553498501216))) (node (node (lf 22541666164743) (lf 11216124826914795126800) (lf 745555) (lf 3244331)) (node (lf 1220755) (lf 2039977) (lf 9076843046387410583718) (lf 98965710602256)) (node (lf 104464276209814) (lf 6912860231) (lf 62129789829200) (lf 13087604776)) (node (lf 11879653543) (lf 7584096337) (lf 68727664771132) (lf 11879653543)))) (node (node (node (lf 1204357) (lf 1925295) (lf 6107586579) (lf 17249018097)) (node (lf 11610988677) (lf 3959873587) (lf 141302345441489) (lf 3227973)) (node (lf 87421443301511) (lf 16980091067) (lf 2056427) (lf 126454038577176)) (node (lf 55528894308389) (lf 745549) (lf 9445818463007429755056) (lf 117659958689846))) (node (node (lf 9463472261) (lf 15906349229) (lf 1761367) (lf 3277077)) (node (lf 97316511015053) (lf 29140413874196) (lf 59930162274341) (lf 3227987)) (node (lf 13745439023113) (lf 12819292335) (lf 139104396091565) (lf 16107421808)) (node (lf 56628003282983) (lf 6241755205) (lf 1859763) (lf 123159664394326))) (node (node (lf 10134560903) (lf 12819226791) (lf 14564384921) (lf 3178789)) (node (lf 12013707411) (lf 9076653868811560468630) (lf 61029808365607) (lf 3211631)) (node (lf 120409073901723) (lf 1859779) (lf 132507192058063) (lf 15302156388)) (node (lf 127005875298439) (lf 16040714439) (lf 8389615675) (lf 136354743648356))) (node (node (lf 22541666164741) (lf 16174686383) (lf 68725987057755) (lf 3178801)) (node (lf 10268876933) (lf 4228358203) (lf 136904835916005) (lf 123154966773776)) (node (lf 53328528744465) (lf 56630687883271) (lf 62129655382064) (lf 126455112319016)) (node (lf 15637815465) (lf 101553901350691461298487312) (lf 140754468946156) (lf 15637815465)))) (node (node (node (lf 1335431) (lf 3288703013) (lf 1728659) (lf 3162371)) (node (lf 87420906365063) (lf 12550840499) (lf 17181712592) (lf 3211591)) (node (lf 118209782161559) (lf 16980091053) (lf 62129722662957) (lf 138548666662936)) (node (lf 88255274378863047984037892) (lf 1794253) (lf 811091) (lf 15772074038))) (node (node (lf 13221601413) (lf 3288719399) (lf 5839052823) (lf 3277079)) (node (lf 936845489248256136) (lf 12685058197) (lf 486444291670442020) (lf 3293533)) (node (lf 13745371906056) (lf 105015642808479) (lf 8855504637150434525356) (lf 11275624488)) (node (lf 30239724199943) (lf 15906513101) (lf 16712130775) (lf 131955757547606))) (node (node (lf 13355835527) (lf 16040452239) (lf 15101272217) (lf 3326245)) (node (lf 1220629) (lf 1499289) (lf 60480052543526) (lf 3342703)) (node (lf 10335977612) (lf 6778560517) (lf 1080995317913796782) (lf 1925283)) (node (lf 26940786663461) (lf 1712209) (lf 16980598971) (lf 136354877866086))) (node (node (lf 1677860873) (lf 132503030833321) (lf 794715) (lf 3309873)) (node (lf 12147925125) (lf 4228341811) (lf 136904835915945) (lf 136349106503696)) (node (lf 303139) (lf 127007486173319) (lf 132507191877809) (lf 138549740404776)) (node (lf 368675) (lf 132506252353741) (lf 140754468831420) (lf 368675))))) (node (node (node (node (lf 155653) (lf 1342104577880981538) (lf 1008921229322190992) (lf 141304224751857)) (node (lf 84122371432581) (lf 16174686377) (lf 1576312652178309198) (lf 3309885)) (node (lf 47830433718279) (lf 1548349) (lf 1080992019110461608) (lf 92369177608216)) (node (lf 1368227) (lf 5436399625) (lf 141303419314385) (lf 125356405981236))) (node (node (lf 1089541) (lf 7315234853) (lf 14161584277) (lf 3260675)) (node (lf 113810124955783) (lf 6863008549520194945170) (lf 1594330349893869602) (lf 3195211)) (node (lf 118208171532423) (lf 16980091053) (lf 68726792429613) (lf 12215107638)) (node (lf 125906229502117) (lf 1794243) (lf 2023651) (lf 15033983072))) (node (node (lf 1543577607) (lf 7449468967) (lf 972895731106496662) (lf 3293467)) (node (lf 3422724115) (lf 34638307680279) (lf 1062977070778040516) (lf 3195235)) (node (lf 155037179535378) (lf 1548465) (lf 62129856897103) (lf 1597475)) (node (lf 88859811120685952352403462) (lf 663631) (lf 2039929) (lf 15772418144))) (node (node (lf 1122313) (lf 62125695672361) (lf 6241869907) (lf 3326247)) (node (lf 10268876947) (lf 1482905) (lf 9076870068535266394310) (lf 10604380176)) (node (lf 105014032031887) (lf 1026932878448541828) (lf 62129856946225) (lf 16912769148)) (node (lf 26391030841352) (lf 7583965261) (lf 68726792364093) (lf 136355548954736)))) (node (node (node (lf 286739) (lf 1925293) (lf 1728595) (lf 17249050865)) (node (lf 9731940485) (lf 3691421747) (lf 6510223393) (lf 3350935)) (node (lf 10256777044238822162438) (lf 1423205656064114732) (lf 1941739) (lf 117657945423896)) (node (lf 29140078370853) (lf 4698177544) (lf 8892402629997261095088) (lf 136351522422836))) (node (node (lf 2483200005) (lf 12684992677) (lf 118761350267028) (lf 3350935)) (node (lf 26940249612297) (lf 33538661720085) (lf 59930162520133) (lf 3342667)) (node (lf 7896026202252887867526) (lf 1432179320012849198) (lf 132507057823949) (lf 15302115428)) (node (lf 1368103) (lf 5436448837) (lf 2056403) (lf 16107724912))) (node (node (lf 4764917767) (lf 11879702695) (lf 1108003719927611542) (lf 3277089)) (node (lf 3025491222364862709779) (lf 34088551858198) (lf 1062977070777794724) (lf 3178861)) (node (lf 14698143899) (lf 1614019) (lf 7449927759) (lf 15033172003)) (node (lf 127004935774343) (lf 14027448519) (lf 2056315) (lf 126459138850916))) (node (node (lf 1677795335) (lf 11879702697) (lf 745499) (lf 3260715)) (node (lf 12147925139) (lf 2039961) (lf 9076870068535266164902) (lf 100065222246416)) (node (lf 104464276209806) (lf 6912925767) (lf 62129789829168) (lf 117659019165736)) (node (lf 128104984289447) (lf 6510223377) (lf 68726725247036) (lf 128104984289447)))) (node (node (node (lf 1335429) (lf 1532067) (lf 1522266157846519826) (lf 17249018081)) (node (lf 13758472325) (lf 3691405331) (lf 140752589619408) (lf 3293509)) (node (lf 100615985504407) (lf 1548469) (lf 1941613) (lf 15771828248)) (node (lf 55528088969221) (lf 181425459019852) (lf 1007715) (lf 123157516910646))) (node (node (lf 10000343173) (lf 15906218125) (lf 5839151175) (lf 3293461)) (node (lf 792713258540826760) (lf 32988905898004) (lf 59380406698052) (lf 3277139)) (node (lf 18143619768329) (lf 12819292319) (lf 139104127590605) (lf 16644292728)) (node (lf 30239321546759) (lf 7315497029) (lf 1728691) (lf 125358687682646))) (node (node (lf 11208302727) (lf 11745419407) (lf 136904298930391) (lf 3195173)) (node (lf 10403111059) (lf 1499317) (lf 56631493189671) (lf 3244399)) (node (lf 981886983952621714) (lf 1613893) (lf 132507192058031) (lf 15435874339)) (node (lf 6715398561535624495238) (lf 13893165199) (lf 1007707) (lf 138553766936676))) (node (node (lf 1677795333) (lf 132503030849681) (lf 68725987057741) (lf 3211569)) (node (lf 12147957909) (lf 4094124083) (lf 128108608659625) (lf 126453501706256)) (node (lf 158331889188880) (lf 12027736550504854511622) (lf 132507192107217) (lf 15771959336)) (node (lf 15637749897) (lf 132506252353743) (lf 1153060609606910140) (lf 15637749897)))) (node (node (node (lf 1597575) (lf 4094042157) (lf 14698602707) (lf 3187075)) (node (lf 113809185431687) (lf 12148170899) (lf 140752589619408) (lf 3227975)) (node (lf 100615985488019) (lf 2072765) (lf 68727060930637) (lf 1294371)) (node (lf 88255274414894044026257412) (lf 1925325) (lf 811059) (lf 131953610063926))) (node (node (lf 11074183301) (lf 4228259887) (lf 47834259308566) (lf 3293463)) (node (lf 936845489248239752) (lf 12148056213) (lf 59380406452260) (lf 3211615)) (node (lf 17593863946248) (lf 860289795624386718) (lf 9298240007368015970476) (lf 12080021539)) (node (lf 56628540203047) (lf 15906480325) (lf 16577781975) (lf 136353804124246))) (node (node (lf 11208417415) (lf 8781505959783715618958) (lf 16711884953) (lf 3162407)) (node (lf 29138736029715) (lf 2039991) (lf 56631426072614) (lf 3252619)) (node (lf 12617728148) (lf 1459221259950268420) (lf 1080995317913600174) (lf 16107044899)) (node (lf 22542605918217) (lf 6510223439) (lf 16846119099) (lf 138553901154406))) (node (node (lf 2751602697) (lf 11879686289) (lf 794711) (lf 3326257)) (node (lf 1237015) (lf 4501284810151336230938) (lf 136905372803301) (lf 138548129792016)) (node (lf 319523) (lf 127008023044231) (lf 141303419347177) (lf 100067638165556)) (node (lf 483373) (lf 123709085556881) (lf 1007727) (lf 483373))))) (node (node (node (node (lf 286725) (lf 1433773) (lf 1080978823360118928) (lf 141304224751841)) (node (lf 92918464454789) (lf 132503030800529) (lf 1843297) (lf 3326269)) (node (lf 47832447000599) (lf 68723570860085) (lf 1117020816129425576) (lf 98966247473176)) (node (lf 1466531) (lf 5436383241) (lf 132506789224625) (lf 126455917625396))) (node (node (lf 1409359877) (lf 7315365933) (lf 14564237461) (lf 3293443)) (node (lf 113811198828687) (lf 1482805) (lf 15504023779) (lf 3244363)) (node (lf 118209782210711) (lf 1564735) (lf 13429734148748914294828) (lf 1597598)) (node (lf 125906229436549) (lf 1925339) (lf 2023635) (lf 15302418532))) (node (node (lf 2617319431) (lf 4228243471) (lf 1108004270019068054) (lf 3178785)) (node (lf 5570207763) (lf 30239992635415) (lf 1062977070778040484) (lf 3228003)) (node (lf 155037179789339) (lf 2105533) (lf 62129856897071) (lf 1597603)) (node (lf 96218610196615) (lf 647239) (lf 16712130777) (lf 131956428636256))) (node (node (lf 13745036271623) (lf 62125695639569) (lf 8255152219) (lf 3162411)) (node (lf 10268876947) (lf 2039989) (lf 9076870068535266394278) (lf 10939924496)) (node (lf 855771350710796430) (lf 1630279) (lf 62129856716849) (lf 98967321215016)) (node (lf 26391030824968) (lf 5436448785) (lf 68727664902236) (lf 138554572243056)))) (node (node (node (lf 1161947396767268868) (lf 1433763) (lf 6107619411) (lf 17249050849)) (node (lf 11611021453) (lf 3959857203) (lf 53332555735073) (lf 3178821)) (node (lf 87421443301523) (lf 1548475) (lf 1958123) (lf 123155503644696)) (node (lf 55528357437477) (lf 5369282568) (lf 9445818464107209818288) (lf 138550545711156))) (node (node (lf 4630683653) (lf 11611185293) (lf 14094467220) (lf 3178773)) (node (lf 44533509529617) (lf 32988906012708) (lf 59930162520101) (lf 3178833)) (node (lf 1253401) (lf 12819325111) (lf 132507057823917) (lf 15436333158)) (node (lf 30239724216359) (lf 6241787981) (lf 2056371) (lf 16644595832))) (node (node (lf 4765048839) (lf 11879702671) (lf 15101272279) (lf 3293473)) (node (lf 10134659219) (lf 30239925518358) (lf 1892455) (lf 3309933)) (node (lf 14698111123) (lf 1630403) (lf 7449927727) (lf 15033720928)) (node (lf 127005875364007) (lf 16040730831) (lf 1024123) (lf 15772450916))) (node (node (lf 2751537159) (lf 132503030849705) (lf 16846119067) (lf 3309867)) (node (lf 10268876933) (lf 1116992775226982552) (lf 9076870067985174806694) (lf 13087408144)) (node (lf 104464276177038) (lf 5839052807) (lf 508967238280806448) (lf 123156577386536)) (node (lf 15637749927) (lf 7583965201) (lf 141304224768237) (lf 15637749927)))) (node (node (node (lf 1597573) (lf 1053944579064430754) (lf 1761491) (lf 17248952545)) (node (lf 13758734477) (lf 92484965266054652776169490) (lf 15101264080) (lf 3342661)) (node (lf 118208171548823) (lf 16980091061) (lf 68727060930661) (lf 131951596797976)) (node (lf 55528894341157) (lf 1695949) (lf 1007699) (lf 125356540198966))) (node (node (lf 13221568645) (lf 8707709976289488437388) (lf 5839151127) (lf 3162391)) (node (lf 936828446616682632) (lf 12148170901) (lf 59380406698020) (lf 3342675)) (node (lf 18143619751945) (lf 12819226783) (lf 139104127590573) (lf 16912728188)) (node (lf 56628540153895) (lf 7315628109) (lf 1126035161941164210) (lf 126458199326806))) (node (node (lf 13355786375) (lf 16040452263) (lf 123709622509721) (lf 3227941)) (node (lf 12013756563) (lf 12282405033) (lf 61029808136231) (lf 3260783)) (node (lf 12684845197) (lf 6778626117) (lf 132507191861423) (lf 15436374118)) (node (lf 8486285992611741450374) (lf 16040714383) (lf 1007675) (lf 15772467302))) (node (node (lf 2751537157) (lf 11879686313) (lf 1567305453124927564) (lf 3244337)) (node (lf 1220741) (lf 4094124059) (lf 136905372803303) (lf 15771762704)) (node (lf 158336117121040) (lf 127008023109831) (lf 132507192107185) (lf 131952670539816)) (node (lf 8560081976655523119240) (lf 123709085573265) (lf 140754468946108) (lf 8560081976655523119240)))) (node (node (node (lf 1335443) (lf 7315267629) (lf 14430134419) (lf 3195139)) (node (lf 96217938927759) (lf 12550856883) (lf 140752589619408) (lf 3293511)) (node (lf 118208171532435) (lf 12685058221) (lf 68727060930605) (lf 1335454)) (node (lf 125905692598437) (lf 1695939) (lf 679987) (lf 136351656640566))) (node (node (lf 13221666949) (lf 7449485359) (lf 119311441649815) (lf 3326231)) (node (lf 1204243) (lf 846776247694688404) (lf 130307766132933) (lf 3293535)) (node (lf 17593863929864) (lf 1564861) (lf 9298226494919463764140) (lf 12080930868)) (node (lf 56628540137479) (lf 13758931085) (lf 16577781943) (lf 138552827412566))) (node (node (lf 13355901063) (lf 1450033) (lf 1117015867454570648) (lf 3211559)) (node (lf 29138736029701) (lf 12282306713) (lf 60480052314150) (lf 3187075)) (node (lf 12617728140) (lf 15369609413) (lf 1076488969238724782) (lf 16107462768)) (node (lf 26940786647049) (lf 7583965263) (lf 1135045110511911098) (lf 16108052592))) (node (node (lf 2751668233) (lf 16174686381) (lf 794703) (lf 3227955)) (node (lf 30238247673875) (lf 12550824091) (lf 132506789388457) (lf 10604445720)) (node (lf 417827) (lf 963883583311200390) (lf 132507057856721) (lf 13087703092)) (node (lf 385059) (lf 132505178579089) (lf 1007679) (lf 385059))))) (node (node (node (node (lf 155655) (lf 1417379) (lf 1080987069898670224) (lf 17249050873)) (node (lf 684626317392527492) (lf 16174686353) (lf 6510321745) (lf 3211583)) (node (lf 47832446984211) (lf 68723570810925) (lf 1117024664621465768) (lf 100065759117336)) (node (lf 1859747) (lf 5369282628) (lf 9445818464107210014928) (lf 15772057652))) (node (node (lf 2483101701) (lf 11879686309) (lf 14497235140) (lf 3318163)) (node (lf 927837190414786694) (lf 33538661834773) (lf 8634112179769926238370) (lf 3260747)) (node (lf 118209782145159) (lf 4228341815) (lf 13429788191944442740780) (lf 14362591318)) (node (lf 6641602578041397330052) (lf 1053962173398220994) (lf 2023603) (lf 15436636262))) (node (node (lf 4764803079) (lf 7449600047) (lf 9076770979996205891734) (lf 3211553)) (node (lf 3422740499) (lf 34638307581975) (lf 1044961022799544484) (lf 3309923)) (node (lf 10671579283) (lf 2105521) (lf 7584211023) (lf 14362001443)) (node (lf 127005338443943) (lf 7449731143) (lf 16712016089) (lf 136354475212896))) (node (node (lf 1140924423) (lf 11215841098488869093392) (lf 6241869851) (lf 3195179)) (node (lf 12147925139) (lf 1384601) (lf 8781695141208057757862) (lf 92368640737296)) (node (lf 87421510402190) (lf 5839118407) (lf 62129722499121) (lf 100066832859176)) (node (lf 11342766245) (lf 62128917192781) (lf 68727664902204) (lf 138555109113976)))) (node (node (node (lf 1106053) (lf 1532079) (lf 5839151123) (lf 141303956250849)) (node (lf 13758505101) (lf 3557187603) (lf 53332488618016) (lf 3195205)) (node (lf 118207768879251) (lf 16980091067) (lf 1925347) (lf 125354526933016)) (node (lf 29139809902597) (lf 5369266184) (lf 9445818464106941382832) (lf 13087719478))) (node (node (lf 4630814725) (lf 15906218149) (lf 14497120404) (lf 3227925)) (node (lf 2951695242168969035784) (lf 32988906012692) (lf 55531981545509) (lf 3162451)) (node (lf 18143619768341) (lf 12819325087) (lf 139104396091597) (lf 1925278)) (node (lf 25841275035655) (lf 7315529805) (lf 1859795) (lf 16913031292))) (node (node (lf 9597689991) (lf 16040468655) (lf 16711885015) (lf 3326241)) (node (lf 10403094675) (lf 34088551759894) (lf 61029808365639) (lf 3342701)) (node (lf 102815008776339) (lf 1728707) (lf 13503521126143398363182) (lf 15301640227)) (node (lf 127005338427527) (lf 14027448463) (lf 8389615707) (lf 131956697071716))) (node (node (lf 1140924421) (lf 11879702673) (lf 137453652033690) (lf 3326251)) (node (lf 1253525) (lf 1531963) (lf 132506789404901) (lf 117657408552976)) (node (lf 855771350710796430) (lf 6912794631) (lf 62129789599792) (lf 125355600674856)) (node (lf 11342749833) (lf 62128917192721) (lf 139105067180221) (lf 11342749833)))) (node (node (node (lf 1204359) (lf 1417261) (lf 1794259) (lf 1157563659344281824)) (node (lf 918828891648401540) (lf 12282405043) (lf 17181712600) (lf 3162439)) (node (lf 118207768879239) (lf 1548461) (lf 62129722662989) (lf 136349643374616)) (node (lf 55528894275589) (lf 1679555) (lf 1007667) (lf 126456051843126))) (node (node (lf 11074117765) (lf 1433647) (lf 47834326425623) (lf 3227927)) (node (lf 936845489248256140) (lf 12685058213) (lf 55531914428452) (lf 3178845)) (node (lf 17593863946260) (lf 105015911309471) (lf 139104127393965) (lf 11274616867)) (node (lf 56627600613383) (lf 14027432133) (lf 16712130791) (lf 15772336214))) (node (node (lf 11208351879) (lf 16040583343) (lf 16711950553) (lf 3309861)) (node (lf 7748434236364146507923) (lf 1499305) (lf 60480052543558) (lf 3285391)) (node (lf 103364428988556) (lf 5167947781) (lf 131407143362735) (lf 1925155)) (node (lf 1384489) (lf 1071971074416623758) (lf 16980599003) (lf 131956831289446))) (node (node (lf 22541666230281) (lf 97318390276241) (lf 1567320846287716428) (lf 3260721)) (node (lf 1482901) (lf 8254890043) (lf 132506789404841) (lf 131951059927056)) (node (lf 1335331) (lf 118211393151111) (lf 141303419363561) (lf 136350717116456)) (node (lf 385069) (lf 132505178595473) (lf 139105000063164) (lf 385069)))) (node (node (node (lf 1597587) (lf 4094009381) (lf 14698569875) (lf 3227907)) (node (lf 113810124972175) (lf 12282388627) (lf 1859683) (lf 3342663)) (node (lf 118209782145171) (lf 139100905971885) (lf 62129722466349) (lf 11275583528)) (node (lf 125906229469349) (lf 1794255) (lf 67076786634802) (lf 138550679928886))) (node (node (lf 13221798021) (lf 4228243495) (lf 135804250415255) (lf 3195163)) (node (lf 1543675923) (lf 1499191) (lf 128108474179749) (lf 3318163)) (node (lf 14563877013) (lf 1564849) (lf 1957999) (lf 12214255651)) (node (lf 88858040197222780681601030) (lf 15906480269) (lf 16577650871) (lf 125359358771296))) (node (node (lf 13356032135) (lf 26941189333009) (lf 1794139) (lf 3227943)) (node (lf 1243006692703223812) (lf 16711606441) (lf 128108608413863) (lf 3219847)) (node (lf 12617678988) (lf 13758931077) (lf 1974385) (lf 16644333688)) (node (lf 26391030841380) (lf 62128917192783) (lf 2072701) (lf 16644923512))) (node (node (lf 84122371432583) (lf 132503030833297) (lf 745559) (lf 3178813)) (node (lf 47830433718291) (lf 16845856923) (lf 136904835899561) (lf 10200834072)) (node (lf 811043) (lf 1035941177349128326) (lf 132507057856689) (lf 117659824472116)) (node (lf 483375) (lf 132506252353681) (lf 909375) (lf 483375))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fa6115822d02ad 0xb223f5c3bd012d 0x6641018329035a 0x186c31086510cd2) (w 0x1fb600686190c3e 0xb2a3f7c5410c01 0x3a401047f18b2e 0x1fce2138429007a)) (q (w 0x17c43fac5ab0851 0x1fe614582ca8fef 0x1fee08681110041 0x110e22185a50891) (w 0x112630386130f91 0x1ff619783350429 0x1a8a3ffc4a109ad 0xb9c3bb48018dbe))) (q (q (w 0xb9c3b3480385d6 0xb5c381480585b2 0x202640288078e0e 0x200c38182e90e2d) (w 0x202e01282b09007 0x18fa406c5cd0c01 0x9d410a463f8dbe 0x203e14582b084eb)) (q (w 0xb22408c027004a 0x17e2120c2450482 0x189c31d42458a52 0x18ee17387648c4f) (w 0x15042b7481385c6 0x19b435f86a8902b 0x17d240bc2030726 0x18ac3374819862a)))) (q (q (q (w 0x3bc0a0466f8406 0x207620a84289037 0x85240fc59b096d 0x1b6c31b48218bb2) (w 0x18f6315863c8c6f 0x1eb63af87ad0041 0x82411c52f0bf1 0x144c2fc4825828e)) (q (w 0x19b63368202904f 0x107e20f814d08dd 0x1c9638e87250041 0x43e08a8117021e) (w 0x1d243d087fb0e4d 0x17342f3410f821e 0x20a620a87f28ff7 0x1bf2415c5db0b69))) (q (q (w 0x2004368482d82da 0x20c62a7882f8726 0x3d40b6815302b5 0x1fcc20c80210256) (w 0x20ce1a6839f06ea 0x60c1a6882906f9 0x83c419482980be 0x60c0e983450682)) (q (w 0x137c2db85c900be 0x20a60eb882907a6 0x20a2419c353070d 0x20a62e1880305b6) (w 0xa2c16680fb1059 0x74c382870704a2 0x200c0eb82e505b6 0x200e0d581830b86))))) (q (q (q (q (w 0x187a416c07b0dc1 0x20d600686690db6 0x130c263822f0a75 0x20e601781e0906f) (w 0xd341be83d31005 0x200e02f8829089e 0x12d2414c28b0559 0xc0c2f3483b8b26)) (q (w 0x20fe0a5846e907b 0xb22420c59b0591 0xc8c10a48438516 0x175c20f43118622) (w 0x21160c884b6883f 0x1bf2314c62b0c51 0x34c095462b8666 0x211e0c881de81a7))) (q (q (w 0x16d2424c5cd0bc9 0x64425d484b8bae 0x213e1f4848e909b 0x21462c782290b0d) (w 0x14f2429c44f0b91 0x74a428c58710a2 0x74a0f4c24b03d2 0x215616d818305d2)) (q (w 0x1f442bc3e90719 0x163c3b587b910b3 0xf2c42a824b038e 0x17c1b2834d06fa) (w 0xe32270c4df09c2 0x11ec270485580fa 0x137e26f85b710a6 0x200a270c3030559)))) (q (q (q (w 0x187c00644df89be 0x6ac0f0461f8c42 0x94412583488c43 0x163c1dc853c8497) (w 0x1f41c542518b12 0x216e1ec858e8a7b 0x1c9a42ec14902d1 0x106c415485f88f6)) (q (w 0x21861d985e49057 0x1802431c1c70429 0x5240ae4865864a 0x20d641a820290cf) (w 0x80a434c3e9070d 0x164c25946698cd2 0x1a96352839290d7 0x2064436c5ad0579))) (q (q (w 0x35606a82a290df 0x1b9a438c08d0469 0x21d603e887380f2 0x3243bc5350989) (w 0x78230cc61b0c32 0x1f409e461b80fa 0x21ee082843a90f3 0xcaa43ec1010275)) (q (w 0x60c0f4487f8d0e 0x220616d879083d3 0x1daa441c34d06f9 0xa2c166488590b2) (w 0x22260c881e0910f 0xe22445c0d90851 0xb32446c42d06a6 0x131a447c43b0b3a)))))) (q (q (q (q (q (w 0x167421d489186c2 0x225603e813a9127 0x4f244bc5150bc9 0xd343f9489981ba) (w 0x1054227805f0306 0x226e23d87bc8fe7 0x56a44ec05f1105 0xba4442489f828e)) (q (w 0x1fcc23d86110f72 0x21a23f9c3651006 0x11ec3c8480386a6 0x228604680b6910b) (w 0x228e15785970bd1 0x57c0ad808b1049 0x2440af4825884a 0x229e13f80b6914b))) (q (q (w 0x5b2454c361085d 0x36421648ab81f6 0x2222457c2af115b 0x11ec3b548b180fa) (w 0x3a40a380d69167 0x22de20c829f116b 0x34e0b580d302d9 0xdf226fc7f309bd)) (q (w 0x137a1bec34d10a6 0x180c2c744df85d6 0x22e60a5815a8fe7 0x16d245dc4150889) (w 0x179a17fc2ff05fa 0x1aea45ec51d060e 0x852400c3931002 0x1312186c30d062e)))) (q (q (q (w 0xd4c21748bf8776 0x230e28984c49183 0x12d2462c4150855 0x232615888c78b36) (w 0x135a465c07d03c5 0xe32466c43b0b32 0x129427448cf87da 0x57a468c5b709e2)) (q (w 0x106c22048d3811a 0x235e20e844691ab 0x179246cc5bf023e 0x237625988db8b26) (w 0x1a3a46fc3530991 0xf442ad468f8dbe 0x152c2a6881691c3 0x23962cc84da91c7))) (q (q (w 0x135a473c54109b1 0x15042b548e98a82 0x23b628a85e691d7 0xe3a477c5150975) (w 0x23ce03d88f187da 0x10ea47ac5cd0bd1 0x52418048e591ca 0x23e622688ba91ef)) (q (w 0x17ca47dc14902b5 0xdac3dc48fd8a52 0x240602a84e891ff 0x1272481c353071d) (w 0x18a400649058772 0x13bc2dd84e88c53 0x8a42644907894a 0x242e03d838e9213))))) (q (q (q (q (w 0x1372486c7fd0e45 0x2740b6490f86d6 0x20561f688149223 0x136a489c4a109b1) (w 0x245e1b589158942 0x246637082650e29 0x2ca48dc09f07ad 0x138a48ec05300ae)) (q (w 0x8b40d4491f894a 0xe43f54037806e 0xde0c080368353 0x1772151c1850545) (w 0x14342ae45dd8a22 0x156628685588abb 0x129a1bfc34d06fd 0xd2c1b144a786a2))) (q (q (w 0x74e0c181d286c7 0x156a0eac18303a9 0x142c29c455b8a1a 0x14ee285853a8a73) (w 0x214a0d3c181034d 0xbf406a47eb8b72 0xbf628688e081ab 0x70a0dfc17b037d)) (q (w 0x5ec0e041c382f6 0xa560be82948383 0x66a0ccc1790331 0xd2c412419b82f2) (w 0x214e3cc890c904b 0x323f6c1790fd9 0x187400646258c4a 0x36311800c8c3b)))) (q (q (q (w 0x80a311c6650405 0x19ac10146658cce 0xa5633e82948407 0xe4a333c6a10725) (w 0x1a9c1c9466b8d46 0x1a8635483928cfb 0x104a1c9c6ab0725 0x1acc20946a38d62)) (q (w 0x1aa635a84128d4f 0x128a209c6af0825 0x1b2425146ab8d8a 0x1ac636184a28d5f) (w 0x128a359c6c70945 0x1b7431a44a38d82 0x196e36e865a8c6b 0x188a34bc6dd0d2d))) (q (q (w 0x1b7433346238dba 0x104e36e84128ccf 0x194a251c6dd0945 0x1b7c30e46538dbe) (w 0x199636f86648c3b 0x1ac2335c6df0cd5 0x1b6c31746b18dbe 0x195636d86548c5f)) (q (w 0x1a4232fc6db0cbd 0x1b6c34d46918db6 0xa5636d82948d37 0x1aaa351c6db0d45) (w 0x1b5c36a46ab8db6 0x19de36b86768d6b 0x80a006c6d70019 0x1b5c33e42038dae))))))) (q (q (q (q (q (q (w 0x18ce35f86328cfb 0x1932321c6bf0c85 0x1afc349464d8d7e 0x1a7635f869c8d27) (w 0x1af235cc6bf0d71 0x1afc31246bd8d7e 0x1a8635f86a08c4b 0x1962344c68b0d11)) (q (w 0x1a2c33146598d16 0x1a1634586848cc7 0x19ea327c68b0c9d 0x1ea4010467b8d16) (w 0xe761ce80208d17 0x821a7c34f0041 0x1d0c010434b8696 0xd361a680208d7f))) (q (q (w 0x821a8c3510041 0xe8c0104397872e 0x1b063b480208747 0x82361c7a50041) (w 0x1eac01046c58f5e 0x1b263d080208d8f 0x8236ac78f0041 0x1c2401046d78f4e)) (q (w 0x1b763d180208db7 0x8236fc77d0041 0x7c1d340218dda 0x1bb63a283a6803f) (w 0xe9a00ac015074d 0x1d64376401b8036 0x1a2e3ac868a874f 0x352253c187094d)))) (q (q (q (w 0x5dc35f40d5830a 0xd460c383508d7f 0x1aca357c17f0d5d 0x5fc25146b382fe) (w 0x1ac60bf86b08947 0x1b02355c17f0d55 0x1d4436146c18e72 0x1b163b186c48d87)) (q (w 0x1b22363c75d0d8d 0x1d0436a46c98e92 0x1b5e3aa86d68dab 0x1b7236dc7010db5) (w 0x1cf436f46dd8e9a 0x8637280208dbf 0x2322372c74110a5 0x144c26446ed8322))) (q (q (w 0x64440f82ac8e13 0xa3c14688348e87 0xacc157818f0e8b 0x6c00f87ac8ed3) (w 0xab23bec7df002a 0x16f4274478f918e 0x17d23d1c1c90f43 0x16ac3d2c5390462)) (q (w 0x1fdc214842f0776 0x1ea614582ae8f4f 0x1e123d5c36b0f09 0x17c23d7c7890a82) (w 0xfb42b847a58f4a 0x23260e484e4918f 0x2386132807703c9 0x165c486c1910559))))) (q (q (q (q (w 0x14fc300492191da 0x248e2d485cb09da 0x12d2492c2890595 0xfa41c748db91b6) (w 0x17d41148820924f 0x6dc41a42298bf2 0x9bc10a48218362 0x3f430f492984f6)) (q (w 0xf7c1f383929257 0x24b62d685f687bf 0x23da497c5170ad1 0xb1c0f149318532) (w 0x1acc2cf49338276 0x5ec0bc81de926b 0x175c20d883e926f 0x107408e80d69273))) (q (q (w 0x35e07381470536 0x1d7c3ef89290df1 0x1f7e03e893281cf 0x18e6085800d0c71) (w 0x36409789250579 0x1a843668526924b 0x24ce14982ca8a4f 0x12bc2cf493b81fa)) (q (w 0x24fe2ce82ca927b 0x5b24a0c5d90be9 0x3431849438132 0x199c35b8476928b) (w 0x251e0da84da88ef 0x6244a4c07d03c9 0x23a625088e89297 0xb224a6c4b10ae1)))) (q (q (q (w 0x151c2b4494f8b2e 0x254e0d982cc92a3 0x2ca4aac5130ad1 0x1d3a4abc099011a) (w 0x25660bc817f096a 0x22b2495c1011255 0x15042b4495b86a6 0x257e28a84b292bb)) (q (w 0xc224b0c5cd11d9 0xbdc31189638cfe 0xe3a4b2c5eb0bca 0xc941a441dd83ba) (w 0xef401c836292cf 0x3dc0af8969885a 0x25b6148859e92d7 0x25aa4b7c5d10bd1))) (q (q (w 0x57c01b82bd0b66 0x75c07b831312e3 0x25d628a884892e7 0x48c3d649778fa2) (w 0x8f43004979823a 0xd941c6497b8476 0x8e44a7897a92fb 0x188c338494f8476)) (q (w 0x199c356497f84d2 0xa4419382c88d5b 0x260e33d83929303 0x7824c2c23b0591) (w 0x23724c3c17b02f2 0x19e246ec5210756 0x251407049898d26 0x262e02584da928b)))))) (q (q (q (q (q (w 0x135a4c6c4a10969 0x262a4c7c3c50792 0x1284259498b8092 0xec41da84ba9323) (w 0x265619586009327 0x261a4cbc31510dd 0xed4259499980fa 0x2676250898a9337)) (q (w 0x179a4cfc4150859 0x167a4d0c5230436 0x179a256c5e1095a 0x2fc4a245e190d6) (w 0x268e01f834a90d7 0x26824d2c3eb071d 0x78241dc5231076 0x6c36149a78056))) (q (q (w 0x267a4d4c015003e 0x1c40f249ab86a6 0x76c16649ad8326 0x26c623e86a4935f) (w 0x10544d9c0f70859 0x268e0c089a2936b 0x18024dbc12505a1 0xfdc05b49b98baa)) (q (w 0x14fc43249bb813e 0x15441ba83d6937b 0x14924dfc09f07ee 0x153a4e0c6a10d9a) (w 0x73427249c38db2 0x6c36449c58aa6 0x271e3db801f002a 0x11da4b8c0f712e1)))) (q (q (q (w 0x17642fb49c98762 0x27364bc84429397 0xd22310c1890c41 0xea43be49cf84e2) (w 0x274e143834893a3 0x13a427182550429 0x17d429885a90bb2 0x22c05b49d58bf2)) (q (w 0x27662a984ea93af 0xd8a4edc3530715 0x11e435049dd802a 0x11e435249df88fa) (w 0x10a24f1c47d13c3 0x15c24f2c415089e 0x9c410a49e78a2a 0x1a641b949e984fa))) (q (q (w 0x27b61b2844a93d7 0x6c36349ef81f6 0x17924f8c7dd003e 0x212c1d349f38b9e) (w 0x212e1a8834d030a 0x13a4271825503a5 0x129e28784a693eb 0x12d448981d90ad5)) (q (w 0x27de20e834e9227 0x2da4fcc08f02bd 0x2ca139c273013a 0x150448949fb8132) (w 0xf342ad49138942 0x269603c89a493fb 0x27fe1ed83c5070d 0x12ca500c0f70579))))) (q (q (q (q (w 0x1102501c3550a42 0xeec1b14a0586ca 0x28260de82cc940f 0x19b433486251256) (w 0x28361b283869417 0x17c2507c6090be1 0x12f43d24a118a52 0x115408a84449427)) (q (w 0x14e0298900942b 0x592480c5130965 0xda426b4a17813a 0x13122a1c5431433) (w 0x139250dc52d0346 0x131226fc4e309be 0x12942614a1d894a 0x4843604a1f89e2))) (q (q (w 0x10542234a218236 0x13c425284de9447 0xccc38f4a258b6e 0x28a6226881c944f) (w 0x233a515c07911e1 0x49c51148cf80f2 0x5ec0be82c8945b 0x28c625285b4945f)) (q (w 0x125a519c5cd0b3d 0xf42144a358c26 0xc6c2fa403d884e 0x28e61ff8498946f) (w 0xf6424a4a3b8c12 0x28fe1e7816c947b 0x69a223c5bb088d 0xc6c2fc4a41845e)))) (q (q (q (w 0x2916260842c9487 0x3b40af80310281 0x16e422784448063 0x29262db85c8948f) (w 0x1722525c9290691 0x2922526c5b709ea 0x1742224a4989e2 0x10542278a4f8882)) (q (w 0xa140fa4a518b72 0x48c2254a5380c6 0x114c30785c894ab 0x14a42624a578b72) (w 0xade15b84c494b3 0x296e294852f06c5 0x112a52ec0790275 0x3bc2144a5f86ee))) (q (q (w 0x298e20a845114c3 0x17d2532c1cb09c9 0x28c0b64a678b56 0x16842d58a4e94d3) (w 0x29b6306849694d7 0x56a537c5411019 0xa0c2c84a718626 0x29d630a849c94e7)) (q (w 0x14ea53bc4190851 0x183440c4a798466 0x29f6527834c94f7 0xee421385ab0be1) (w 0x23c05d4a7f876e 0x1faa541c3fd1503 0xf342c44a858c22 0x1a063178680950f)))))))) (q (q (q (q (q (q (q (w 0x1102544c5550b11 0x74c2724a8b86fe 0x2a3e20d8444951b 0x130a548c0ef0855) (w 0x1262520c4c71482 0x18241224a9387b2 0x2a5e2df82d0952b 0xc0245dc5bf1175)) (q (w 0xdec4fb414f829e 0xc062dd8443088a 0x9d24fbc08f02b1 0x9b42c4427584d6) (w 0x2a662fc83110aa6 0x139427385bb1105 0x2a7623083929537 0xca440b4a9f876a))) (q (q (w 0x115c2e44aa1864e 0x2a9601f81a69547 0x1314553c4c30456 0x14a412285f10b52) (w 0x12943d14aa98c06 0x17941d883868f47 0x17e2555c51b07c6 0x272a556c31b0c16)) (q (w 0x1b6a4e5c2150622 0x1c4c00a801b003e 0x1f7400a89f0955f 0x34415a82a293e3) (w 0xac3148a9e81a3 0xab42f482af0bce 0x1d163a282ae856b 0x17a2558c1110281)))) (q (q (q (w 0xdd42254ab3860e 0x13cc3d14ab5814e 0x4244a981988f47 0x19b433486250caa) (w 0xab411185ea956f 0x13421d45eb860e 0x256255cc109059a 0x144c25a4abb8a26)) (q (w 0x1de03b813c957b 0x2afe0be817b0599 0x5400d801f0d7d 0x2b0608282cc8d7f) (w 0xd22561c17d02f6 0x266439b4ac584ba 0xb8c37f82e1158f 0x2b2e1d983869593))) (q (q (w 0x239a33ec67d0d4d 0x2762473c17f02f6 0x14544ac49d9838e 0xf2c54d49598e9e) (w 0xf444414acd89ce 0x185a568c4e5159f 0x9a41a484590abe 0x18c03d825d0282)) (q (w 0x28bc4c38937064a 0xb9c39b8abf01f6 0x177c0fe81f905d6 0x7f416c873e83fb) (w 0xc0c06f86310cee 0x4b407782b1055a 0x1cec0bc800b000a 0x2b1a0fec17d1592))))) (q (q (q (q (w 0x19de0fe86ff05ae 0x1bfc33b8ac30e7d 0xb3439f41fd83fa 0x2afe1dc84c28cef) (w 0x14e2413c303104d 0xac2563c3bf0466 0x2b2439d817902fa 0xab418185f495a7)) (q (w 0x2b2439d817902fa 0x2b5e2d5842c95ab 0x10a256cc0d91181 0x37a533c45914ce) (w 0x2c002830b0d02 0xac40fe820103f2 0x1cec0bc817d055a 0x292c0d440059592))) (q (q (w 0x16ac1198333085a 0x17d42fc81490e7e 0xc6c0af815b1586 0x1d5c0bb8ad301b2) (w 0x7f43b0860d000a 0x11ec3a540058e36 0xa7447b4005800a 0xbac4cc86fe83fb)) (q (w 0x2982340c2e90e6e 0x1a444f148f7882a 0x1afe3ab86be9497 0x46607d81190ced) (w 0x46233bc8e70ea5 0x143a3817d02f6 0x16842d584448233 0xc0c2fa80050e8e)))) (q (q (q (w 0x5e40be8119055a 0x2b12561cac90e76 0x1afa562c3250606 0x16242c88555076e) (w 0x130c01f81a704da 0x175c1918311098a 0x14a450882450b52 0x2b6e564875702ee)) (q (w 0x1cec0bc817d09c1 0x155c27144e19592 0x85435f8add86ea 0x13842fc85350a66) (w 0x17642eb88e70ea6 0x1d5c0bb85a10b52 0x2b6c3ad80050e8e 0xd4c25c46bf95aa))) (q (q (w 0x2b4c06c8415085a 0x143a3817f02f2 0x1d3c27085f90a26 0xfe42c844b98d7e) (w 0x114456144e18a5e 0x1d3a35fc0050e8e 0x266439b84b709e6 0x1afc37f899f06a6)) (q (w 0x5fc0bc8ad301b2 0x12e625c80050e8e 0x12e43a988e70eb5 0x17e41228aba8973) (w 0x5e40be82ad0606 0x1d84564873b0972 0x1afe18d88228973 0x1cfa55dc3bd06c5)))))) (q (q (q (q (q (w 0xd2419282d7145e 0x266439b8ac38506 0x1cec0bc82ad0606 0x24da56ac17d1592) (w 0xb6439f8a2f158a 0x2b5437f8ac30e6e 0x5e40be82ad0606 0x267a49bcac90e76)) (q (w 0x1d1c3d183651006 0x266439b8677000a 0x1d6c4ac8ad301b2 0x9d225cc4b9126e) (w 0x1c6c192834911f6 0xc0c25c873f145e 0x3644cc8737055a 0x1d5c0bb817d15a6))) (q (q (w 0x5de564873b02f2 0xd4c0a08063071d 0x46407783e90856 0x114420a89370eb6) (w 0x143a381770dfe 0x12e606c881c82ef 0x1134002874715a6 0x143a381770e96)) (q (w 0x16d233bc60b02ef 0xbfc06a814b0bba 0xb5c252871b02b6 0x1d1c2dd84151592) (w 0x1a8c4f1471b800a 0x1400584790d47 0x1d3c401ca030eaf 0x36415683030e36)))) (q (q (q (w 0x11343a581790562 0x17342cf80050e8e 0x1cdc0bf817d0ec2 0x1c6e564873b1332) (w 0xe3a401c17f1005 0x123c3ab81350766 0x1794289858b07b2 0x11c433e47578b9a)) (q (w 0x1d3c27e875708e6 0x13641e3853f1006 0x167c38d875309b6 0x5ec3b085cd0506) (w 0x5f4158817f0016 0x1cdc226874b02f2 0x1d1c564873b1332 0xdca005c677000a))) (q (q (w 0x19fc1c3869713fe 0x177c4cf830b06a6 0x1d6c1f4861711ce 0x364226874b0016) (w 0x240be82ad0562 0x1d1c10081f902f2 0x2b2439d8681000a 0x114437f400982ee)) (q (w 0x2600287470012 0xb5c39f8179101d 0x1d1a005cac90e76 0x3640048005103a) (w 0x4640a040058016 0x18c00489990dfe 0x1cdc15880d9130e 0x2b2439d817d000a))))) (q (q (q (q (w 0xefc53c400582f2 0x2e20a8a468013 0x137a08cc60b0d7d 0x16fc51641778b6e) (w 0x5ee27b89d882f3 0x248a0bec5bb1569 0x86441d417f8b42 0x80627b8a9883f3)) (q (w 0xefe2048395080d 0x101e27385a309d5 0x2372204c4fb1551 0x33446b44df875a) (w 0x13ae0c8880e89cf 0x25fa33bc4a11089 0x1a060028305060e 0x17e443785ab1489))) (q (q (w 0x3dc19086bf8bea 0x10b401f8a068dff 0x206443785f90b56 0x20b238dc0f70642) (w 0x2b1c0af473780fa 0x20d239fc5f90e77 0x8ec17880bf1316 0xb340ef82b1055a)) (q (w 0x140da828b1086 0x77c10d82ac8e8f 0x202c0da828b0e8e 0x12840da81e10516) (w 0x1d2e357859e8e8f 0x7823a7c1970561 0xb323a9c1b700d2 0xeec2fc4757836a)))) (q (q (q (w 0x1d8629f885a8eb7 0x200e20780ff0875 0xbc4505480b86d6 0x1416682cb0376) (w 0xbc417982c8905b 0x20ee42084d8906b 0x135a420c23d0476 0x216e250884586d6)) (q (w 0x27f2437c1050271 0x1f344d448d7849e 0x14c418f85f891bb 0x248e1b5843a91cf) (w 0x16641aa85170965 0x41c14982cc926f 0x66e10c819a92b3 0x6c00a801f0041))) (q (q (w 0xfe424c49878dea 0x8e4121856e9333 0x276622684269353 0x15a42b7821d0a4d) (w 0x1a9e23486a6945b 0x28be02880550885 0x74008811d0601 0x291e3f88600948b)) (q (w 0x1423f8481102d 0x2a662d7842c94f3 0x1da2471c00511c5 0x144104769800a) (w 0x186600286189043 0x1872006c0050019 0x14314461d800a 0x187e002861e8c53))))))) (q (q (q (q (q (q (w 0x19b2312c0050c49 0x14337466d800a 0x19a600286688cdf 0x1992311c0050c45) (w 0x141014665800a 0x259600289648407 0x205a31cc0050c71 0x144bf4817800a)) (q (w 0x2516002894492ff 0x24aa435c00510d5 0x14505492b800a 0x2a860028aa09417) (w 0xad23a2c0050e89 0x1455b42b5800a 0x2aa607486c0800b 0x2ad638b84510f75))) (q (q (w 0x116e227845b0e15 0x19840e04ab5956a 0x18943364ab78c4a 0x72427984e49587) (w 0xfac37d4ac5894a 0x2b4e2ae858a9593 0x195a56ac3e90fc5 0x15ba56dc1990c4a)) (q (w 0x6c36e4adf87d2 0x2b863e1801f002a 0x1362571c6290725 0x210a572c2cd0b36) (w 0x1112573c1bb0652 0x107620e85bf023e 0x1272574c1910561 0x8c40af4aeb88aa)))) (q (q (q (w 0x60c4314aed8466 0x45c517814090c7 0x199c35b8474822f 0x110a233c467145f) (w 0x2b6a577c30106fe 0x2b6e15682af0056 0x2bc62a383c30ad1 0x13a2579c1950559)) (q (w 0x2bd62dd81cb06f6 0x2bde14581050595 0x17ca57cc3330e5d 0x1f7257dc50b0a22) (w 0xfac1f486f5050e 0x2bfe02a888295fb 0x792464c5bd1191 0x6440f24b0180f6))) (q (q (w 0x139402f84e29607 0x2952582c50f0a1a 0x220c2764a5586f6 0x2c2626882c8960f) (w 0x2c2e14581b50591 0x2b7a586cafb0fc1 0x62446f4b0f8a82 0x142c0f2838f11bf)) (q (w 0x1ec1f58b118a1e 0x2c56092872e9627 0x97426481891601 0xa1c4c3850f0a16) (w 0x2c061cd83a50742 0x11340bc88d90d15 0xd941b58799138e 0xe6c0f1838b036a))))) (q (q (q (q (w 0x1f0c03d83a50742 0x2c041a98b1306c2 0xa1c4c3877304ba 0x5e61cd83a50742) (w 0x2a2a46ccb0f15c1 0x2a2e2dc8a51082a 0x1312580c31b15f5 0x2c4e287850b0a0e)) (q (w 0x23643ee8a930add 0xe841cd825d0a82 0x1f340bc87dd074a 0x147440b4179868e) (w 0x2c5e0da88ca91b3 0x1cba58cc1b5110d 0x6d40f14b1b822a 0x2c7e0c88948963b))) (q (q (w 0x1e1a590c07d0ee5 0x2c960c88b2385a6 0x2c8458e81e50f32 0x2c860bc877304ba) (w 0x1e643c381b5108d 0x2c8438982d905c6 0x5e63b9817904ba 0x245a590c60715f5)) (q (w 0x17fc1674917836a 0x2c8618d8b20964f 0x261c594c25d1029 0xe6c1d283a10502) (w 0x5e60bc82830fba 0xe1a595c3050f51 0x16fc2da4b2d86d6 0x2cbe2878511082a)))) (q (q (q (w 0x1e1a598c2db03d1 0x237412e82e51606 0xe841cd83a509e2 0x1f5427c877300fa) (w 0x2c145984b3382f2 0x143c2868b3309ca 0x2cc60bc87d50b6e 0x74c14080a701a5)) (q (w 0x34e19f83a10422 0x34c02b805b02d9 0xd9420340d38e5e 0x2cd623d87b69667) (w 0x143c28684e30b76 0x1e414086f4966f 0x2ce642a838d0ee6 0x72459dc8cb0ee5))) (q (q (w 0x14342de84e50356 0x103c4a24b3d8a1e 0x6444a2c87b10de 0x132c1bd88dd0f6e) (w 0x62401783531536 0x7941c581ab0366 0xa043b9807d1196 0x161c3ee83ed0dea)) (q (w 0x2cf43cc8b3907b2 0xe941d0839b04ba 0x5e43ea850f0a16 0x34a59ec3650a1a) (w 0x101c27185bd0b76 0x5e43ea850f167a 0xe94557850d067e 0x12069c39b0742)))))) (q (q (q (q (q (w 0x2a4c588433f864e 0xe94557850900fa 0xa1c3b9839b0742 0x34c598825d0502) (w 0xe6c1d083a5155e 0x12642c28404967b 0x34c59e839b0742 0x6ac0f58b3a967b)) (q (w 0x16ec22e41eb84ba 0x143c59e81eb09da 0x34c28681790faa 0xe841d28aaf1662) (w 0x25143db4b3b8736 0x7940d98191089a 0x237403c89ad03c6 0xa0c27789870ee6))) (q (q (w 0xe841cd825d050e 0x25160bc87d5074a 0x1f40f288df0715 0xa043b988df8a12) (w 0x25143ee83ed0dea 0xd9459c8afd0f86 0x143c285825d1676 0x2abc59880d30f32)) (q (w 0x25161cd83a1074a 0x14244d6c07d1621 0x161420282810ee6 0xe6c12e849d07b2) (w 0x2abc0698b310742 0x25141cd83a1074a 0xd9457e8b388b0b 0x143c28685bb09da)))) (q (q (q (w 0x7ac59a81790faa 0xe94557858515c2 0x1616069839b0742 0xd94285825d11bd) (w 0x16f428781eb09da 0x2cc428681790faa 0x2c940f249458ee6 0xa1c27788dd0e6e)) (q (w 0x1f5412e8773128a 0xe841d28aaf02f2 0x1cde2c280d30736 0x261c3ee83ed1671) (w 0xd9439b82810506 0x2abc06981eb09da 0x14341cd83a1074a 0x1f542c285bd0a1e))) (q (q (w 0x142c46f40d382f2 0x34a0f5c7730a1e 0x14542b540d3868e 0x1cde0c887868b0b) (w 0x237e166859d10f5 0x13bc46e807b1605 0x25161d283a10736 0x64457ec4c50f99)) (q (w 0x1ec592c1e50312 0xa1c4c3850b04ba 0xe9428782830ee6 0x2c92598c39b0742) (w 0x130a592c50f0a16 0x82c552c4c5154a 0x34a59ac50f0a16 0x62457e4b3985ce))))) (q (q (q (q (w 0x142c0d581df108e 0x213257ec50f0ee6 0x1f8428a8571070a 0xab418183470be6) (w 0x1e6446e828b0322 0x2bf427285bd166a 0x1f7459c8773164a 0x1434288825d1662)) (q (w 0x142c1d283a10736 0xa940bc87d50a1e 0x157c254850895fb 0x2cc6207859e964b) (w 0x19bc33686af0c4a 0x1d41568307060a 0xc9c53c4b3983b6 0xed415a80bf0596))) (q (q (w 0xa2c15588f50bce 0x1aac2cf4b3b8b9a 0x1fb4334840f167b 0x63c59d82af060a) (w 0x173459c81e50316 0x2c9457d87e10902 0xa2c3b981ad0366 0x63c194833e964b)) (q (w 0x211c16489590316 0xa2c3b98b2503be 0x19a40648b3c867f 0x1b419483270fda) (w 0xb34164818b031e 0x2c9614581df03c6 0x215c1ec8aeb0f85 0x3142cf4857871a)))) (q (q (q (w 0x19b433486250d56 0x203c1568307060a 0x6cc42b81db00ea 0x1f842e68b25035a) (w 0xd9428484a915f6 0xcfc4e385bb09da 0xe6c286825d0abe 0x1f5428783a50742)) (q (w 0x261a19fc28b0ee6 0xcfc3ee8287128a 0xd0c16c82eb0f32 0xe841cd825d068e) (w 0x34c0bc87d5074a 0x167a19fc77315fa 0xb6406943a58bfa 0x1f842e68b2490af))) (q (q (w 0x6441a3834315f6 0x6ac42b879903be 0x5e412e8773067e 0x5b20bccafd03e2) (w 0xd1e02e833f80b2 0x1e1a069c2e301a5 0x1cba069c0d302f2 0xdec5464179868e)) (q (w 0x143c28688c8868f 0x41449f887a90af 0x251620a89d89193 0x21124c3c4150079) (w 0x89425a49d98b26 0xa3c4104a8d843e 0x4244724aeb851a 0x195433448e586e2))))))))) (q (q (q (q (q (q (q (q (w 0x139458281d295f7 0x2c043f04afd8b6e 0x2c960c8898c960b 0x143c108850d15f9) (w 0x2ce628a8b2495fb 0x2bf43ea8b350f9a 0xb9417487870ee6 0x1f7416d8b0515fb)) (q (w 0x142c28680d30b12 0x1f7416d8afc960b 0x2c1430387e10c22 0x2c16312866095fb) (w 0x23a259dc47111c5 0x145c40b48e986d6 0x2b644264b3d8a32 0x2cfe0c885150562))) (q (q (w 0x1e1c3cc81b51111 0x1f3403e82e505b6 0x13d427d87730faa 0x1c4c57e87dd0a02) (w 0x2c8459f87e09683 0x1dcc5a08afd0b8e 0xb6c3cc828b05d2 0x1eda590c2e50f0e)) (q (w 0x1f540da8ac11516 0xa2c59087cd09e2 0xb6c3c387730f32 0x171c1d082e505d2) (w 0xdfa560c71315fa 0xbac5604afd80b2 0xc0c3408b0c9583 0x222415681e5035a)))) (q (q (q (w 0x25cc3c381910516 0x1f3427b877300fa 0xe8420180a909de 0x34c2c4839b0b1a) (w 0x2c363ee850b0a1a 0x13b40d588891645 0x2c34590c7990b7a 0x1f427787cd0a1e)) (q (w 0x16341ec885506ca 0x34c2c484f70ee6 0x2c363ee850b0a1a 0x1edc591c44d0885) (w 0x249259fc0fb020a 0xd240af8325006e 0x4ec17680d90626 0xd9415f8b3f0272))) (q (q (w 0x1f41ec8ac110aa 0x14342c687730e26 0x2c3459080d30a16 0x1dcc03e885506ca) (w 0x143c27784f70f9a 0x16341ec85890e26 0x34c28587dd0a1a 0xe34039892a924b)) (q (w 0x203416584d513c6 0x282a586c28b1086 0x2bcc590c0dd01b6 0xc9c1a48303055e) (w 0x280c5738b0d064a 0x1e1c1458b010fc2 0x13f43e684a105c2 0x16243ea87c307b2))))) (q (q (q (q (w 0x34c285850d0b1a 0xc9c49d861c967f 0x9a4017897f0ce6 0xe3c1b782191082) (w 0x1f442a81e303c2 0x2a459f8773036a 0xf641d0839b0806 0x143406987d50b1a)) (q (w 0x1e6259fc7dd0a16 0x8742924b4185ae 0xec433386cb1622 0xc0c47a85e708e2) (w 0x1f842e68af90692 0x12a41c783691602 0x1dcc282807d10aa 0x1f0c59f87991682))) (q (q (w 0x16341ec85891582 0x34c28587dd0a1a 0xd4c4a24af98faa 0xe3c1b587b71623) (w 0x1e43ea83d9071a 0x14342c683ff0dea 0x69a59fc0d30a16 0x2cfc57c4b438076)) (q (w 0x249638987dd124a 0x2be6287850b0985 0x203c157821f0cd1 0xa2c03981311256) (w 0xca4193838d167f 0x2a6c0d58843059a 0xb843c3828b15ea 0xf6428783a10a1a)))) (q (q (q (w 0x1edc2dd834706ca 0x143c1088b3708f6 0x142c28680d30b16 0xc1c5794211857e) (w 0x205c4718a18868f 0x11a45868327068e 0xa2c250859f1406 0x2cfa1a3c5cd15ce)) (q (w 0x20b250cc1311656 0x203c15680db060e 0xb340d581f50312 0xe3c03180731432) (w 0xd1c3e68af906a6 0xb843c3828b15ce 0x1434069858b07b2 0x20b610887d50a16))) (q (q (w 0x132c3e689730e6d 0xe3c0f083530312 0x20b43b981b500fa 0x162c1ec82110faa) (w 0x846285850d01a6 0x138c39bc07d12f9 0x143442b85bd0ee6 0x36c159482d8a1e)) (q (w 0x1a041ac84b10c3e 0x26340f281b113c6 0xe3c0c8888906aa 0x215e42a836f00fa) (w 0x1f3254dc34502bd 0x2a43c38857166a 0xe8420182d70ee6 0xf6441687d50736)))))) (q (q (q (q (q (w 0x142c28680d30b16 0x182c3f082110f32 0xb4c3ee86150f86 0x18543e182110f32) (w 0x8463ee860b0fc2 0x5a22c5c6290d51 0x1a2c354c11d028e 0x2ec05c808b0132)) (q (w 0xfac37a81f30682 0x11ec1a3872f0f6e 0x34e3ea80d31682 0x1f3406982e10f0d) (w 0x1f842c184f709fa 0x34e30a87c30c16 0x36c18283071041 0x78415882ad0046))) (q (q (w 0x1dcc1058189034e 0x36c57143478f0e 0x1bd61448b2e8b07 0x1edc37a83470991) (w 0x21541c7836b06a6 0x1dcc03e850f0a16 0x14944ef86cc868f 0xc1c24385e50deb)) (q (w 0x121c47a482d8b9a 0x1e1c1a383e1105a 0x18543e1860b0fc2 0x1fb21a3c4a90fba) (w 0x62c0c7810101fa 0x6d419381e1059a 0xd1c3cc828b1616 0x2b0426685050952)))) (q (q (q (w 0x1f74069877300fa 0xa3415643478f0e 0x1a06340897f105b 0x12c42bc69b06e5) (w 0x4ec1aa847b13c6 0x5c44d2885508fa 0x25ec0fc868107d6 0x13bc3e6819103ca)) (q (w 0x17343c383470faa 0x18543e1860b0fc2 0x844069877300fa 0xa4416443478fba) (w 0x26064c0897e8d03 0x8642648353134a 0x2c7442081e10312 0x14141698799036a))) (q (q (w 0x2b04287850b099a 0x20ba579c77300fa 0x25ca417c54f1406 0xd1c57987d509de) (w 0x1f0c10880d30ee6 0x1c4c49287dd0c2a 0x846016886a81a7 0xd1e314869506b5)) (q (w 0x2b0a3eec44d0929 0x11fc571486b83f2 0x2bce31186ca924b 0x22d21f8c6ad07e1) (w 0xa7e20c829f0236 0x1ab60db83711229 0xf841c783b1091d 0xd544cd848e916b))))) (q (q (q (q (w 0x1834580499b87c2 0x2be62308a2e95eb 0x1794578857109be 0x1f84580c5cd0a2a) (w 0x2c3606987c315ea 0x19b4595c64d02e9 0x5d259ac2f1165f 0x1e6259bc3930c9e)) (q (w 0x166c3c382c905a6 0x264c4af884d03b2 0x15a42ff8b370762 0x1794230826515e2) (w 0x2bd43f085cd0a2a 0x20324afc0d30f86 0x137c2b2881705e2 0x984131846112be))) (q (q (w 0x179457888ed161a 0x2bd43f085cd0a2a 0x257e3b980d30f86 0x167a586c9ad0e25) (w 0xe4c31486b30526 0x11fc219802b0d42 0x16ec3cc87b710de 0xd9402684ed0b7a)) (q (w 0x7940c484c503d6 0x232c03e83e30356 0x14343ea8b0d0786 0x17342af850f0a16) (w 0x2b043e18af50fc2 0x1f34389877301a6 0x252c58941eb92be 0x2b042af81eb099a)))) (q (q (q (w 0x1f34389877301a6 0xf1442a41eb92be 0x2c36456886e9297 0x16f42dd87990f6e) (w 0x7840d584ed0b4a 0xd941a984c90312 0x1f5403e8855071e 0x1c4c287850b0a1a)) (q (w 0xdac42a4b3f8f9a 0x2d1e57c88f4968b 0xcac30dc1b50c35 0x2d1c17886650d0e) (w 0x2c4c4a587730312 0x150453785690a36 0x1f842af8b3f099a 0x1c4c56087c315ea))) (q (q (w 0x98c130895f0f9a 0x257e069877303d6 0x159c4068b350bcd 0x984131895f0aca) (w 0x1f842e681eb04ca 0x1dcc06987c315ea 0x159611f88ca83d7 0x257e1e185470add)) (q (w 0x14542b089ad0f99 0xcaa4d6c0d30e26 0x159433286870fbe 0x203457c88f505e2) (w 0x1f8428e851b135a 0x1f0c0f5895f15ea 0x7ae06987730e26 0x11842b2c3ad145d))))))) (q (q (q (q (q (q (w 0x257c0f585e50ae2 0x1f0c57a87e10b9a 0x10cc42a41eb81a6 0x120c5a286b30b3e) (w 0x19ac40b86bb05f2 0x98447a84610d42 0x145428d856704c6 0x17340f58563101a)) (q (w 0x1c4c3e18af50fc2 0xc2235dc0d30ee6 0xcac15f82ed054a 0x199431186870cfe) (w 0x98c13086bb05e2 0x1f840f58563101a 0x1dcc06987c315ea 0x34c2b3894b1582))) (q (q (w 0x7ae3b981eb0e26 0xeb435dc07d071d 0x118451787df8762 0x17340f58af10bca) (w 0x1c4c3b98af50fc2 0x78a0f5c7c301a6 0xc6c2fb494b847e 0x19a40d9861e92bf)) (q (w 0x142c288895e9583 0x18842644af98fc2 0x1aec1b2835309da 0x1f542dd807d10aa) (w 0x142c28685690a82 0x188606987130a1e 0x26b606989ad15bd 0x16fc09287370895)))) (q (q (q (w 0x203419387990e6f 0x9842b18567102e 0x1edc3978415135a 0x146c23c847d08f6) (w 0x158e06987130a3a 0xc143c3862112d5 0x10541308263102e 0x11ec24387b70ae2)) (q (w 0x179c23884730606 0x17342b185e515e2 0x1dcc06981eb15f2 0x173c23085e483d7) (w 0x3fc08186288ac7 0x26b617885e68c43 0x2c4e2e883050bcd 0xb5c0f54b35902e))) (q (q (w 0x2d162a48668967f 0x16d25a3c21b102d 0x23e407d82cb0512 0x14462878511082a) (w 0x2d262b7821d0ad1 0xe1a5a5c36d0c3d 0xb840f54b4d86aa 0x19725a8c787169f)) (q (w 0x146c5174b538cca 0x17941d6856896ab 0x22f45504b578a36 0x120423f85ff16ae) (w 0x2bdc0698af90b9a 0x2d4459f87990e26 0x16ec3ea4b3f8f6e 0x23e2288ca6f0a22))))) (q (q (q (q (w 0x2d4c0e04b15962a 0x2d4e44582ae96a3 0x2c525acc0a90809 0x99a58ac7c30b7e) (w 0x188c2b7867116b2 0xe841cd83290bfe 0x34c0f581d70abe 0xc1424a851107b2)) (q (w 0x2c543cc828b16a6 0x17342268415117a 0x2cfc3e180d315f2 0x2d021cdcb4f0f0e) (w 0x17fc45e8b571542 0x7ac2e6847908fa 0x1e1c1cd80d315f2 0x25f42764511969e))) (q (q (w 0x210c16581ab1432 0xfa416b87990516 0x1edc2a487d50b76 0x173423d860114de) (w 0x14440f5850f0a1a 0x34c57c8b4f0f0e 0x2c6c069c7130736 0xe6e17180d283d7)) (q (w 0x290a286c3ed1351 0x3d445445118c1a 0x286616c80d28e27 0x1aaa57cc45901a5) (w 0x118455086a51616 0x10a4205859f0902 0x36414585cd0322 0x1dce1738772962b)))) (q (q (q (w 0x88c1da8af9162a 0x17a43d485e7055a 0x1f8414585cd01a6 0x1e641cd878715ea) (w 0x1fc55847e19432 0xe40d4868b1563 0x10bc0ad815f028e 0x2be4069820b01de)) (q (w 0x82e39787e10606 0x1f54585832502f1 0x3b407183010d16 0x7ac22180d30eb2) (w 0x2bbc01a84c881c7 0x1d640c481910f9a 0xd6287850b0742 0x6d43ea85bb11f1))) (q (q (w 0x504031803503c2 0x34c22a80e3022e 0x1dcc1cd878703d6 0x28643cc820b0f6e) (w 0xb3a01ac7c301a6 0xe40af40e38356 0x5e62c984d8822f 0x7ae311867f0615)) (q (w 0xd2105c07b0719 0x42430f403588f6 0xe860de88e48737 0x142e11f824709b1) (w 0x34a287c2250ae1 0x114420a842901de 0xd606980350f6e 0x34e03481030271)))))) (q (q (q (q (q (w 0x188431483710875 0x1196232859e8d17 0x7840f282390385 0x1d66192880c8e5f) (w 0x179a3b9c04d03c1 0x1f409c47878ba2 0x7840cd81e28f33 0xe4c1b686288337)) (q (w 0x1f0e10d81ea8f6f 0x18343e6c31b0691 0x8a412582d08fab 0x18342fa83490b42) (w 0xbdc2cf424b806a 0x239601289a68fc3 0x269e012802b03c9 0x286604c807f00c1))) (q (q (w 0x15a2577c65d0e5d 0x7921e3c3c1078e 0xb643bd4af5843a 0x2c5615f82ec95f3) (w 0x644145818b0fd9 0x1c6416c879e8fdb 0x2cfe04c80609637 0x9840f182430ad9)) (q (w 0xfe400d80a68adb 0x12640b683f307fe 0x1a8435940a7806a 0x98c13086689683) (w 0x20b6182882c969f 0xdac1c986630385 0xf644854b5386ce 0x1dce023877296b3)))) (q (q (q (w 0x10ec024804303c1 0xecc2b847738ee6 0x149a5adc3df0726 0x41c0654b5d8766) (w 0x2c2c2ff84dc96bf 0x17f43a54b61836a 0x1d2e16682cb036a 0x2d8e1b6806d0715)) (q (w 0x24d25b2c1b509b9 0x195a2fdc5fb0a82 0x16a426149358d26 0x2da627784c296cf) (w 0x69a499c1071265 0x12945b44b6b8a6a 0x85601a821496d3 0x9423fec0350ff9))) (q (q (w 0xd41884251806a 0x20de01a88368623 0x2142186c0350619 0xd400a4851806a) (w 0x8a601a8228802b 0x6a494c0351251 0xd400f401b806a 0x275601a89d4803f)) (q (w 0x27a24eec03513b9 0xd413a49e9806a 0x80601a820084eb 0x218a4e5c0351395) (w 0xeb41c34035806a 0x2db614887e090c7 0x10ea160c2c10b3d 0x25b25b7c10906da))))) (q (q (q (q (w 0xb4c3c945d18ba2 0x2dc600a86de92db 0x2dce121823f1019 0x1cfa4b1c62312c5) (w 0x7c36a4b758636 0x7c3624b77802a 0x2dee29f858e96f3 0x2dc255cc28b1571)) (q (w 0xe325b8c01f0036 0x7c3604b7d80ce 0x19bc3574b7f802a 0x5400d8b789703) (w 0x7400986d496f3 0x85404886d49707 0x57c0ad8149028e 0x2740594b839706))) (q (q (w 0x196032813a970b 0x2e1e13682790429 0x2345c4c1490429 0x2e2e188815f02b6) (w 0xcde19c83370429 0x2e3617082d70ef5 0x1860e280a100c1 0x17e20e2caed0bed)) (q (w 0xfec5bc4b8f8456 0x6c5bf4b7987ea 0x2dde00d8b7696ff 0x15ba5c8c32d0429) (w 0x23ec10a4b938a8a 0x8fc0e04b958622 0x2e664ac8933172f 0x18a25c8c3311721)))) (q (q (q (w 0x48436e4b9b8046 0x15243004b9d8236 0xeb61d6838e973f 0x16f43d182fd1589) (w 0x2b1611182ac8f47 0x18245d0c3f30931 0xcdc42e82149747 0x2e9e2a4856a974b)) (q (w 0xce419b83110389 0x7162d485b105a2 0x284427e852916cd 0x2ea6193866896cf) (w 0x1eb25d5c9e90691 0x13a208dc1210236 0x2eb627c8ad195a2 0x21da5d7c22512c5))) (q (q (w 0x1e437c4bb1833a 0x43408887ac9767 0x2ede2a984e4976b 0x2ee61fa83fb0ef9) (w 0x255a5ddc3af070d 0x182450849578102 0x14a427e84c4977b 0x2f0629a8214977f)) (q (w 0x1e963d289050be1 0x2ada482c97b174d 0x2e9e30080730a92 0x13624abc27712ad) (w 0x23622a2c5450376 0x43436f48d98a36 0x2f160298bac9787 0x1df25e3c9a9156d)))))))) (q (q (q (q (q (q (q (w 0x7c405c4bc98296 0x1ac09c4bcb83e6 0x2f3e29f8406979b 0x2f462a0836b1199) (w 0x123a579caf30a49 0xb421f7c17107de 0xfe424e43398672 0x2f560a5815897a7)) (q (w 0x2b0a5d6c5b71759 0xd945e74bd7837a 0x2bee57d8198979f 0x18345ecc47b0f8d) (w 0x2f265e4816897b7 0x8a25eec30302bd 0x2edc10a4bdf84d6 0xcdc16885b1053a))) (q (q (w 0x87c0f5429d8b7a 0xe325f1c2f117c3 0xc444ea4be587d6 0x2efc3ae417b82f6) (w 0x63c3f64bbf8302 0x2f9e1e584988fdb 0x8a2567cacf13e9 0x1da5f4c34904de)) (q (w 0x1ff41a4407782e2 0x2fb6082879897d7 0x1cbc0f2865f169d 0x2fc616d877a97df) (w 0x209c3764bf385ca 0x14c43fe48278566 0xd243fe873297eb 0x130c5b584c697ef)))) (q (q (q (w 0x16e02d84e896d7 0x2eaa498c32f1261 0x2f7c1a44bf98ffa 0x5be07d816e97bf) (w 0x8525fdc52f0b21 0x5dc2a98551074e 0x14c42d485d70bb2 0x14c410a41778a5e)) (q (w 0x52c04a877c97fb 0x8525ffc15b02be 0x3c0d341fd83fa 0x2a9411384c49803) (w 0x30162eb85f69807 0x5b25e7c1ab179d 0x13bc50e4c07866e 0x55e1198156943b))) (q (q (w 0x7f2119c5d91781 0x7f62fb8535066e 0x2f062f885a91549 0x70a034c0690275) (w 0x8cc2fc4b05960a 0x17e2119c3110bea 0x302618882150a6e 0x21da19cc1cd0671)) (q (w 0x13225c7c535171e 0x44c394422b8456 0x302e0c582ac8227 0x16b419cc5bd0671) (w 0x303e03681e2981b 0x2940508259160d 0x261e2268986960f 0x2efa270c60909c1))))) (q (q (q (q (w 0x16f44e24bbf830e 0x2a2e2278a8a938b 0x5da5afc29316bd 0x94c583417789ea) (w 0x21060dd8840960f 0x1d1a5ccc0071731 0xdb45a947478322 0x7162d181c496a7)) (q (w 0x1c6a0bdc4f702f5 0x103c5af45a38dfe 0x7f618881fc8dff 0x138a0e2c1870389) (w 0x1d4571471b8796 0x17645fe4b5f87c6 0x2ff618885f50bf2 0x17d441185d716ed))) (q (q (w 0x16842d682d09047 0x304e112856a9823 0x305619b89111749 0x2d7e1c38b5f0715) (w 0x50260bc18f0561 0xfd424c40838106 0x306e3018a4c9833 0x2a9e2528aa71439)) (q (w 0x80260ec15108dd 0x18242af8bbf0a52 0xc844a08214983f 0x30862d485f49283) (w 0x209a5e1c1111785 0xa3c15848278322 0x30963028aa29847 0x29da613c3f50929)))) (q (q (q (w 0x209c3ca4c2981d2 0x2fc65f8860705b6 0x2a8c615c2db0f25 0x30b62ef84490b6e) (w 0x2dda617c2db0ecd 0x17e42ab85d70a66 0x1d0418d82330bea 0x30b4512860705b6)) (q (w 0x2fc66178bf109e2 0x1dda616c5530b1d 0x39a618c71710f2 0xc6c2fa83490bb2) (w 0x30c40b887330666 0xec2174c318e2e 0x30c2619c3611122 0x30c65f8879d17b6))) (q (q (w 0x2fa261ac8270fa1 0xf2c3be4c378636 0x93c2eb849909da 0xd242fa8533039a) (w 0xccc18d85110466 0x18342de875f0e66 0x1e7461a84a50f8e 0x1ddc61887c70c1a)) (q (w 0x2ff25f8cbf10f16 0xac24e7c31b139e 0xb425f7cbef051a 0xabc5c881cd0512) (w 0x16f418183190622 0x30d60c7872e9863 0x191c322861d0cb6 0x22c07a815e8cb7)))))) (q (q (q (q (q (w 0x30ee04f816c9873 0x132261ec8790ed9 0x5d261fc53306ba 0x1db4266865b8cb6) (w 0x7346084c418f02 0x8a61a485f50452 0x30440e1823703f9 0x18743df81ab0cba)) (q (w 0x9940c7819103c6 0x8a430587c517de 0xccc61e81331882 0x3ec07f8c310e52) (w 0x13343b680d30e9a 0x1db43cc847b0f02 0x60c60841c388f6 0xb420fec5f50452))) (q (q (w 0x7f461881850306 0x1bb439542298b7a 0x8542fc85130a6a 0xcc4196871d0622) (w 0x183407d82290666 0xc6c0fe432d8f32 0x183407d87210666 0x8a20fec32d0f32)) (q (w 0x21ca114c0fb144e 0xcb639c860d17d2 0x1e6611182190ae1 0x1c7c199831b0659) (w 0x7f43b282290272 0x170c17681c30c1a 0x2f9c27641c397e2 0x85455781cd0aae)))) (q (q (q (w 0x1bb438785350a66 0x17d428985d90bae 0x1c0c38285f91842 0x1c34380860d0b7a) (w 0x11ec0e187070636 0x5de0bb85f48387 0x7f64fe83cb09d9 0x15a2114c0f50e7d)) (q (w 0x214059432d87c6 0x289e01c8ad690e7 0x3d439d815f0bee 0x30444de84e497cf) (w 0x14c42fb85a90b96 0x22424dec5bd053a 0x235a5f7c4a50342 0x7d424c84070af2))) (q (q (w 0x4e421d806306ca 0xde400d45798b3a 0x17d460485d702fe 0x145c196417f8622) (w 0x207a188c47f0726 0xcb60cb874f06b2 0x18a43a285490621 0xabc159828f032a)) (q (w 0x207e1db83628e8b 0x1b5246bc2d70385 0xcd419780e902fe 0x2f9c1a4873f064a) (w 0x7c43a0860d0636 0x13cc27b872303da 0x7c623d879282ff 0x299436a417f82fe))))) (q (q (q (q (w 0x1804074853f14cb 0x16842e5873b01ea 0x30842fa85f9064a 0x1e543a2830317d2) (w 0x2f9e3cd87410c1a 0xacc01a81890af1 0x1834181830f055e 0x15e442983488af3)) (q (w 0xa045f384a51762 0x120403c80730dd6 0x1d04306817f00d6 0x28ec37545798272) (w 0x15e609c80790af2 0x14fc2d080e914c9 0x30842fa82290e7e 0x1d1431083030622))) (q (q (w 0x1e6c0818795065a 0x8cc13583488453 0x2ec43fe87410636 0x5fc2408229094a) (w 0x15e439187410c1a 0x15e62eb8a368453 0xa0c5d184e116ee 0x5fe0bf860d0452)) (q (w 0x273a029c053167d 0x182c114ca4317ea 0x1dec0bf81f08e8b 0x5120bfc1c311ae) (w 0xaba31fc46b0c7e 0xb5c3834853851a 0x21ba0bfc1c302fe 0xdb41678933174e)))) (q (q (q (w 0x70e08287f11192 0x291c29f8b331191 0x38e08280e3020a 0x70437f863f0cb9) (w 0x1ac03982f1156e 0xb3443787a9047e 0x18fe082828b15ee 0x1bfe306873d186d)) (q (w 0x70c07184f70f11 0x70e26681d70c7e 0x1bfc3f8c47b0f01 0x1e437481c3064a) (w 0x5fc0eb863f10de 0x3a436f41c3899a 0x203c4d7863e8dff 0x1d9246bc1050516))) (q (q (w 0x70c43788d717da 0x227a0e1c17f099a 0x1d3c55b486f81d2 0x14d402482430e1e) (w 0x210c16589330c02 0x75c5ef83250ffa 0x17d42fc82ed0b96 0xafc3d486fd0606)) (q (w 0x1834382828b0e02 0x5fe0e1817f099a 0x5fc44fc47b0e19 0x115c24b417f8386) (w 0x227c4d7c60511af 0x2f020bfc1c302fe 0x2bfc20341c3971e 0x2e8c2c0857303ea))))))) (q (q (q (q (q (q (w 0x138251dc4f70932 0x220c4ee8019170e 0x1394274842d0aa2 0x16a42d585d90bae) (w 0x220a532c4f70b42 0x13a427283d10036 0x175c216803506ba 0x12942d085ab0bb2)) (q (w 0xf8c2b74aff89e6 0xfd435d8b7e9667 0x12640af83d9012e 0x10b25bbc5f90a6a) (w 0x2e9e2d585d713ba 0xd2a3c7c1910f1d 0xd741d3801b003e 0xd3c2164bdf86c2))) (q (q (w 0x544ee801f17cf 0x1eda4eec3a70036 0x1ede1c7838d06aa 0x1cba5f8c06b0275) (w 0x11742144bf58322 0x1cfc29a8afe9813 0xc6c57fc5110bea 0x304621882d70f26)) (q (w 0x117439f836116ed 0x10b421483530eb6 0xc6c2fa85ab0bae 0x5fc06c8c110862) (w 0x2bbe30e8aee96ef 0x16ac2148ba308b9 0x46412285f5174e 0x3645bb84310636)))) (q (q (q (w 0x16ac6044b7782fe 0x364218831b0bea 0x2dde0bf8b77090a 0x2bb40d48b9117d1) (w 0x16ac216831b02be 0x7440294c118bea 0x2e743788365097a 0x23cc1c58363069e)) (q (w 0xd4c1de80390bee 0x10a421785ab0b5e 0x16f43a6845d00fa 0x1f14394886f02be) (w 0x1e4c16b876d0636 0x18340bf80d90862 0xe3a029cb770c16 0x1a341ad4b77826a))) (q (q (w 0x14e23d8052973b 0x1a2618c5b30671 0x40c5f840698206 0x1834608851097e3) (w 0x30f606c8c118636 0x175c620c417107d 0x12641ec888c9887 0x1342058c090c1a)) (q (w 0x75c55b8ab9008a 0xa2c08282cd0862 0x12446caf70652 0xbb2002c1910316) (w 0x37415f80d9111a 0x183457f4c0981b6 0x13346044aff8636 0x2bfa622c17f00a6))))) (q (q (q (q (w 0x1fc63f880d90862 0x307c2fa81c714c9 0x1e04305831b17fa 0x36421887f108f6) (w 0xafc62282ed0e7a 0xdf2029c17f00a6 0x2a641e58363001e 0x2edc29785290fe6)) (q (w 0x29243d3426d84da 0xd321bec60508ae 0x5dc55647a7874e 0x2fa40d441778636) (w 0x1ca40af8aed0ffa 0x16ac216831b0e9a 0x112418d8a430bea 0x5fc02980d90bbe))) (q (q (w 0x5fc06c805306fa 0x71c13647f188f6 0x13d42db820102f6 0x5ee3018bfd0aa6) (w 0x27542c783cb174d 0x46418d82710bea 0x2ff42a9817b0812 0x13d430185b70e9a)) (q (w 0x5da0bdcc1b08ae 0x1fc40bd81778c06 0x14e0bf805301b2 0x5ee22b8c1b06f9) (w 0xbb2002c28b0009 0xfb45be420195fe 0x8043808c3c84db 0x1c340bf80d90862)))) (q (q (q (w 0x18b406f420180a6 0x30f40bf437d8c32 0x273a316c0530e02 0xd451d47f1866a) (w 0xc64503803f05da 0x17c45de842d02a2 0x175c20b846f0bea 0x182424c83f9155e)) (q (w 0x364218862d1746 0x1c34100805302fe 0x147c5a2415180a6 0x2d3c1f185710ade) (w 0xac15642018d4a 0x54437e462d86fa 0xdf20a8c47b00a6 0x5ec44f47f3817e))) (q (q (w 0x544029817f01b2 0xca40d6884282a3 0x5fe16c815082f7 0x5444eac45914d9) (w 0xedc1e6801a9477 0x17fc5998aa094cb 0x8fc3374a9988fe 0x41c4ac89330e96)) (q (w 0xa2c27587ed081e 0x2abe40787a9043e 0x2abc084c10912a5 0x18942fd49538516) (w 0xb2c49981b3086a 0x254c19388351372 0xa2c40784eb031e 0x2e54052816c955f)))))) (q (q (q (q (q (w 0x24c0488ae10ffa 0x21bc0ad86dd0296 0x1ca43a6830302be 0xb2c21a85fa8127) (w 0x1fb431283271372 0x2a622fdc28b0212 0x17ec4ac893303b2 0x1ea4156802b0316)) (q (w 0x1db404981d9921a 0x3bc240828b05ce 0x2a642ff8c128127 0x24e04987c49533) (w 0xca424087c31531 0x2a6614582cb064e 0x103c3a54aed8bbe 0x24340c580050cde))) (q (q (w 0x2bb415682e70eda 0x1b7419483270046 0x24c07d810d0596 0x24e3e287290516) (w 0x177c54c810706f9 0x2864378410d825a 0xe2c47881ab06ca 0x434016802511ca)) (q (w 0x1ca40888041155e 0x1db4145848103b2 0x1f143c9809305ce 0x5fc0a88a3b0f02) (w 0xd3c1a584268127 0x44622c8496821b 0x544049817f8c12 0x17d46068bfc83b3)))) (q (q (q (w 0x10b461882148e97 0x10b2048c0390122 0xde42d58ae1077a 0x15ec2bb84ed0bee) (w 0x1b740e889bd038a 0x5240a5874b0122 0x3bc45b815f02b6 0x2462de874d0606)) (q (w 0x17c43df85130f1d 0x256c3a141c59422 0x1dcc5714577904e 0xb41aa847f0902) (w 0x1d0c159859d051e 0x57a2bdc191121a 0x13bc552822d154e 0x1efc2528529143a))) (q (q (w 0x1db4048813f0af6 0x1ca40a8811305ba 0x1fc1048096827f 0x105c36e8153077a) (w 0x57c0ad842f0282 0x3bc5308c290062 0xaca018c3030122 0x2460c8874315b2)) (q (w 0x222a104c76d0f7e 0x6242fb82b30b56 0x14a42778a1d154e 0xb7409f80310412) (w 0x270a018c1510226 0x18b43d441138cde 0x17642988bf8827f 0xc0c104c5f50bf2))))) (q (q (q (q (w 0x287216ec7290e9a 0x24340c487bf0a52 0xb9c3b682dd055a 0xc43c9828b0c16) (w 0xc604981d902a2 0xc43c0817f02a1 0xd8c21340318126 0xb76145890c83b3)) (q (w 0x2d322bdc95b1099 0x1d7c114462d87c2 0xb8c39e474b8e66 0x10b40088a068ee7) (w 0x109a068c0d10546 0x1e3e2f8803d140e 0x1c7c3968b250e55 0x22de0bb8aad0a26))) (q (q (w 0x22da47ec5a911f9 0x2c943aa48b78812 0x82428987390ea2 0x5de0bb831b155a) (w 0x22da4adc23912fd 0x1e3a0bbc40902ee 0x17162d085a50b8a 0x28445b385d717bd)) (q (w 0x2f7c2eb8a108f1f 0x14a45128a1f0aa2 0x26f603c8be4916f 0x7162bb85ab0389) (w 0x10b44e1c3531099 0x17d42fc85ab0a26 0x3640e28a198606 0xcc44e741c5904e)))) (q (q (q (w 0x1164176833197fa 0x283a50fc4970e72 0x24342d5859b157a 0x36450c81910aee) (w 0x1d441984577904e 0x1d8442a43318aee 0x14143c287ab10b6 0x109a3b0c7830eca)) (q (w 0x14a45214a198b56 0x2a665a1842c9477 0x8243924aa78992 0x6c00a801f074e) (w 0x64c1ac84b6955f 0xc6c10487288327 0x2a2410a42098e9a 0x16a42ec8bb1170e))) (q (q (w 0x101a25bc4fd0a52 0x16d42e084f7038e 0x3c24f82a31106 0xd4c1b184b30022) (w 0xc0c15780d9085a 0x105c50785f50a26 0x4610783990bae 0x1632544c31b155d)) (q (w 0x44544852f07f2 0x3442da40118506 0x3462eb8417141e 0x22322c6c85b0e21) (w 0x2bdc06d83271416 0x3640cb81950b1a 0x17e418182af055a 0x17040688a890a5e)))))))))) (w 0x4429f8553094e 0x83c0bf84310516 0x4615f8bfd046e 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1764713253186938012756388855562244),(4,138554573168781),(5,16711868566),(6,220453289377796),(8,191585055368496876904258460506041819899908256472424501),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(24,1139537711398125655),(26,1040433780048076967),(27,125355601207437),(30,14497235077),(41,9335092931777203462169),(45,74357498236005667501695111),(48,59848285192545700758487175),(50,144128933447737351),(52,391835709717291015),(59,436871705521192977),(65,7969682573058819367045),(72,972833048876195881),(73,9335133492213275426903),(83,633898146196763204509475528854),(105,391835709247488007),(106,100067639189659),(107,118209647992979),(113,8560329629548071542809),(115,1116994974048518160),(132,391843407506776071),(134,972866589752868996),(135,84122774044758),(136,17181712537),(137,33854018585804027250196524),(139,108314513014917),(140,16980517069),(141,9150409306713055330424),(159,18135916674785815323361286),(167,75564874335441879278280851),(168,1139537711398584407),(171,1067456477390913684),(183,855771350710730775),(187,633901773859769341228526346293),(188,67627347927078),(189,30240126918697),(190,571993285661066193087746924678),(191,139104395993241),(201,55531914207237),(204,10773348923201055662084),(205,88255274414892394825711620),(211,810742502202318980),(212,108313439240333),(223,10846928735012546469894),(224,10847144907794660253702),(225,633901773380113489857359544488),(226,633901773564544831419966726185),(233,819750800968704134),(234,1035923583082487942),(236,1026939476390805636),(238,360325356873654309),(244,100067437764742),(245,558479892791279660),(248,123157516836918),(252,68726255132717),(254,609139043400997663483308130470),(256,14610330262619115962409),(257,220455974060076),(260,1153060609002831968),(261,43985163067409),(264,310776963134562310),(266,102266259734690),(276,1153060609002324127),(277,8707894651363545030829),(281,1153060608197116066),(288,30239925592079),(290,1153060609002873020),(293,626465668966365267346869993622),(296,633901471333153050184327233708),(310,62127104729095),(313,8892267488468435869836),(314,102266461036706),(330,14646976032994075500562),(334,4888635188480499354405059534512278),(335,12282224787),(337,837769598330101906),(346,309521884936805635531355602950),(347,8707908163813707849909),(352,4501446951832817950759),(366,454896551404675113),(382,131957435981998),(383,1108009767241474203),(384,8523368657781697724548),(390,12685000866),(392,15053052131384805220430),(406,55528894136325),(408,633901773564562913994035601449),(411,860288145685758111),(412,8523220018653901873302),(415,896320790122905735),(419,3689691126247949647876),(421,887298196832829572),(422,896305396087570564),(423,950348591616016516),(424,124804368744580),(433,125358017388676),(446,108097937136992260),(447,126457663250566),(457,224306412503116),(459,923326993851793540),(461,14647106637931078631428),(462,932334193106534532),(464,56630687752199),(465,986377388634980484),(466,53881573204018),(467,119860593524899),(470,51132458631176),(479,131956429430928),(483,62129655373895),(495,1837530776884428881),(503,508960090381033489),(504,33853465129440271045066768),(515,1071984270166769830),(516,9335174030110768922792),(521,1751949738842415122),(526,118761685704851),(527,16980336787),(545,118761685827734),(547,8523368657784919343254),(548,141303955292256),(557,136903760986136),(562,441403896880578610),(563,432396696753373211),(571,558497487125069900),(593,213861857525859),(598,37782953708079925550268453),(603,633901773933556344464017268898),(604,14497275925),(623,68726255394893),(624,9335137996365679403184),(627,9076770979995400183955),(629,454893802491289620),(645,56631426015279),(646,62125561405457),(647,508950742452011053),(648,16980476129),(659,37480722248671019093557292),(668,1080994217999302828),(669,1135039063399170220),(670,38487470710809),(673,62129319985231),(674,508963389318815791),(684,131957436235950),(685,131957436039342),(686,131407076245678),(689,8389492827),(690,432396697558720590),(694,4169450593401734242312),(699,77380587593328776247156777),(700,17181941979),(701,7748118955246662000661),(705,222852783928994738480156295172),(706,563012083211083824),(709,3320801288466613714948),(710,8486186881529672294424),(721,17181941941),(738,1153060609539891428),(744,563003834994483255),(750,138555311210682),(752,563009333827764284),(757,563000534513369133),(765,2292159899516661791140634542882820),(780,213856219611140),(781,463901000940683289),(782,216055242866692),(783,218254266122244),(784,1842020078028251140),(785,213858904293420),(786,222652312633348),(787,3318039),(788,224851335888900),(789,105015642619928),(790,55531847393350),(791,3252501),(793,3318037),(794,3186967),(795,3252503),(796,3173083187703512612868),(797,98966314582056),(798,3350807),(799,30830818381368988665061396),(801,3318043),(806,3318049),(807,3350817),(809,3219749),(810,3252517),(812,3350821),(813,16949604191293171962596845208933040134),(815,3252519),(817,3350823),(818,216057927548972),(819,213861052039244),(820,217707194990636),(821,216060075294796),(822,222105241501740),(823,224854020571180),(827,463926291520200745),(829,3350833),(830,3320801288470640820242),(832,34088820334630),(834,3350845),(836,3350847),(837,123616465476733266517180420),(839,3219781),(840,3252549),(841,3318085),(843,3187015),(845,3252551),(846,3318087),(848,222657145061452),(849,3579073721550687010834),(850,217709342736460),(851,219908097597458),(852,118210251972755),(853,218259904036963),(854,463926292795170823),(855,224307217989731),(856,216060880781411),(857,222108194734179),(858,3285359),(860,3318109),(861,43985028849689),(862,3318111),(863,9445872502351714492564),(864,756685010740740136),(865,1026900988382969956),(866,1134987379439861884),(867,1080944183911415920),(868,963850593599782998),(874,819735405523927094),(875,1035908187637710950),(877,684627416702812184),(878,1008886589873487968),(879,810728206269186100),(882,105015575674934),(886,486444288650321940),(890,4132561619852414517292),(895,810729855536627764),(900,1031448572636463213),(905,15369699461),(909,74357719601440902302277839),(914,86871217586308),(919,88859811120683203371794438),(923,64987511261043424504389657),(925,1080994217999171732),(927,9445872508401712857236),(929,454900949786730537),(930,139104395477151),(931,463926290647785513),(933,1153060609472733304),(935,454892702778163205),(937,463893304023654407),(939,463901001544704022),(940,12818817134),(941,1153060606586691772),(944,348490354683540554792092801753038125957145),(948,18135842856281025699545094),(953,10939998260),(958,1117012568181407864),(963,68726724984891),(967,9445872508951535927465),(972,62127776047141),(976,8560329705973257527462),(977,8855477612800871088297),(978,77380587633869427754934488),(979,65894058146399393546289284),(980,32989040254996),(981,1035926876180766772),(982,1116972980930379896),(983,1080990366486618164),(987,250091091976681944363867111428),(993,558479892791304238),(998,140754468454576),(1002,139103321964720),(1006,15101255888),(1007,51132458410009),(1008,441397847553171506),(1012,95118830026900),(1013,140754200363223),(1014,17531453764973553806098438),(1015,67077793439806),(1016,9445872508947911688351),(1017,108099036849946628),(1018,16846094484),(1019,1153060608667222164),(1020,34088551882774),(1021,8389492796),(1022,105014904504479),(1023,60480052568134),(1024,192970331111500),(1025,47833453633555),(1026,10268098600),(1027,83566507917336),(1028,3624206360),(1029,56630687506451),(1030,8389509182),(1031,30240126828564),(1032,30240126607365),(1033,10268082216),(1034,62129319575569),(1035,3320765255823988736044),(1036,140754468946101),(1037,118757524684936),(1038,14497276052),(1039,125358352932996),(1040,31131979875570177766735876),(1041,77380587593318336726220854),(1042,65591494578024475350147206),(1043,9445872431973909471252),(1044,32989040255012),(1045,9076816018191838306482),(1046,68723436593188),(1047,2535578532576713813189424635822126),(1048,33854018585810625662386222),(1049,13221101638),(1050,33539064520742),(1051,76171182117838041390874820),(1052,310770916827136005),(1053,495452588020785190),(1054,103912238432364),(1055,137453652033695),(1056,56628540219439),(1057,34088551882790),(1058,60480052543575),(1059,454892702644117542),(1060,8389492828),(1061,5132058759699407531524040141357188),(1062,486444289657053225),(1063,62128917282848),(1064,633901471333153050184327495884),(1065,32989308690452),(1066,43985163067417),(1067,14647174208971610841094),(1068,508960088904769561),(1069,60480052568151),(1070,104466155298966),(1071,14362591329),(1072,563017029805252677),(1073,51132458647620),(1074,12818792558),(1075,103366643671180),(1076,62128917102660),(1077,309515537338333352333466976260),(1078,1130506872711053460),(1079,12617769107),(1080,8707709976289488437393),(1081,6494015102006911402117),(1082,92368640614409),(1083,9335097462319832473764),(1084,22542136057876),(1085,391858252256043033),(1086,247715573369208839),(1087,1765445692438265902),(1088,136903559659574),(1089,117661570228358),(1090,117659958779958),(1091,30240126844950),(1092,454892702174330888),(1093,14497234965),(1094,2821381855805134102037209344951884532989181956),(1095,391851654179504150),(1096,1044961022799282309),(1097,47833453846550),(1098,22542136057878),(1099,563017031214735452),(1100,238708374114467845),(1101,138552827412577),(1102,117661570228391),(1103,123155503570968),(1104,936845491127328910),(1105,563000534983155732),(1106,103365704056965),(1107,8892267487367984693388),(1108,125908578107525),(1109,104464276111383),(1110,14094467093),(1111,945863677914292274),(1112,454892702174330905),(1113,117659019255848),(1114,53331481591816),(1115,77380587629366378084737121),(1116,120409141010580),(1117,118761685704854),(1118,563017031214342189),(1119,8560320698774472663204),(1120,14496727109),(1121,1044961022799282285),(1122,118761685811348),(1123,62129655119889),(1124,391851654649405465),(1125,26391030841369),(1126,495452589698629654),(1127,62127104794641),(1128,1121523316177813670),(1129,103365704056977),(1130,1108005919353659590),(1131,17181909217),(1132,37783101318059662709833774),(1133,563009333827960868),(1134,1026940575633997924),(1135,3210048751038498021398),(1136,508929300297359377),(1137,4095641104608263618604),(1138,22542538678277),(1139,1153060609002479789),(1140,62129320009815),(1141,62129655570480),(1142,563017031214735420),(1143,563012082606833700),(1144,62126970511368),(1145,62126970707985),(1146,8389361724),(1147,14497276057),(1148,135255031472278),(1149,103366643671188),(1150,9445872508951536099516),(1151,1080981565830127687),(1152,130298906689604),(1153,13221101576),(1154,67077793480751),(1155,8892371100950437871782),(1156,8449626707038779580580),(1157,43985028849681),(1158,454896551270432809),(1159,60480052453414),(1160,855780147139362961),(1161,508966138433806377),(1162,56631627399206),(1163,463926292795285545),(1164,8855121781692070961176),(1165,8781587041620981964945),(1166,792725353370058887),(1167,9076870068535266418886),(1168,4612194980714644938793),(1169,56630687973398),(1170,3210084791379046744068),(1171,62128917086216),(1172,102266460979345),(1173,1787959290313760772),(1174,139104060145843),(1175,508967237811044429),(1176,1126003273486475423),(1177,47832917008403),(1178,2662693),(1179,62129185644621),(1180,139102919516319),(1181,34088551653395),(1182,4501460462632102674469),(1183,45633893752854),(1184,9445872475962495828130),(1185,855771350442320007),(1186,15101255876),(1187,463924642386993193),(1188,26391030824985),(1189,283753167957860360),(1190,4169419068205819101221),(1191,3691388975),(1192,62129655382095),(1193,3209994707843976339476),(1194,130299712094288),(1195,779215654939140231),(1196,47832447107091),(1197,4132331908230315040784),(1198,62129655570512),(1199,16980590828),(1200,68727060865084),(1201,274751466596843564),(1202,4612172457768168833068),(1203,140750106263615),(1204,125358419640461),(1205,125358419968181),(1206,123157449801782),(1207,68725651243067),(1208,125356943515816),(1209,15302303785),(1210,68727060865116),(1211,9150611950002508800092),(1212,9150553421901131186296),(1213,8187682863),(1214,13355319304),(1215,4132331908230449299472),(1216,33851952311759398404145168),(1217,167681563672652),(1218,247725470584791078),(1219,15101255813),(1220,2662705),(1221,56631425687559),(1222,59380540940324),(1223,6913015887),(1224,59380540940356),(1225,55531578957860),(1226,11732678730510846312494),(1227,1153060604975808660),(1228,140753663434957),(1229,454917444944371744),(1230,56631627014151),(1231,14430011540),(1232,563017030409003053),(1233,108312969494662),(1234,53330877554705),(1235,26391030702085),(1236,62127776063527),(1237,14429618245),(1238,563017030878879803),(1239,16980582625),(1240,217709812596812),(1241,14094467253),(1242,14430011573),(1243,74356870862035935812698271),(1244,7382483003),(1245,8892262985418564313228),(1246,53331011772433),(1247,8892371093253319286929),(1248,33853944789827131569438764),(1249,887268506998317097),(1250,8892375605650314944687),(1251,981902380337037398),(1252,558497487125069893),(1253,1139540459775164578),(1254,74961370777929633565278328),(1255,1153060609002553506),(1256,1117012568180719693),(1257,1153054008510218385),(1258,16980385945),(1259,936845489248256133),(1260,67627347927127),(1261,13221019656),(1262,1026940575633997972),(1263,27179884620),(1264,217709812498508),(1265,26575904844),(1266,16711868564),(1267,563012082606932016),(1268,132503634845858),(1269,14462706768234515324934),(1270,1108003719927218247),(1271,1108003719926571031),(1272,1080983771162443888),(1273,68726725247067),(1274,609136625549358428175966994566),(1275,112710277824657),(1276,112712559526033),(1277,6493970066010503446663),(1278,131957436063918),(1279,6510207044),(1280,103366241173668),(1281,68726255534157),(1282,1108004270019067975),(1283,130307430326404),(1284,463901001544548359),(1285,2089231806845254059076751080964100),(1286,13355319364),(1288,1153060609606951141),(1289,633901773896658357116762423493),(1290,9076811512392851906713),(1291,7010550965365929853073),(1292,16846094532),(1293,8892375604550803300525),(1294,1085497268072390820),(1295,633901773822875877820924756008),(1296,6752265023136403062824),(1297,1108004270018969750),(1298,1121527164602982497),(1299,137998642552965),(1300,15101255828),(1301,62126970576913),(1302,307043285955912527111399260236),(1303,432396697558696012),(1304,9224480049372071608498),(1305,68726054076466),(1306,16711950552),(1307,17181942010),(1308,140753663434897),(1309,140754468872421),(1310,15101263953),(1311,941366134325895318),(1312,70126147164355531113824388),(1313,17181941996),(1314,1040450275608092819),(1315,60477300727830),(1316,1153058409308528856),(1317,21811175500),(1318,1153058409979633880),(1319,1108004270019068039),(1320,16711868551),(1321,72846340682231216505757705),(1322,9076838533990616129671),(1323,1121528813937500375),(1324,9335137996365948010660),(1325,1139543212782297220),(1326,17593863946257),(1327,9076766473647597731975),(1328,14497235097),(1329,1761433),(1330,1076480171736342663),(1331,9445872500152691007636),(1332,932349587141869703),(1333,138003206561927),(1334,16980386008),(1335,68727060881470),(1336,12147966100),(1337,9445818463007429755049),(1338,132506252411088),(1339,14496727187),(1340,391854952915779628),(1341,139104999973045),(1342,609131789255712102254938046596),(1343,1153060607324987597),(1344,936861434247258248),(1345,1085480221950484616),(1346,136905372795095),(1347,77380144848956864620781744),(1349,136904634458318),(1350,55531914371117),(1351,1108005919353659542),(1352,118761350267033),(1353,17181712465),(1354,1139543212245655740),(1355,7932955736241568268438),(1356,7748515315452566896805),(1357,17248190604),(1358,224306613829708),(1359,224307687694414),(1360,3320765255824324354092),(1361,1153058410315186401),(1362,71335183677961894102401192),(1363,584376917884746612275324223656),(1364,756686660008181800),(1365,563017031214538822),(1366,16980517100),(1367,77380587593324935004127420),(1368,7969709596305851031687),(1369,563017029805056045),(1370,119305065381912),(1371,30829305680793252013326340),(1372,391858251249393671),(1373,125357547167876),(1375,8560320698774741164228),(1376,143617668984422448746939432964),(1377,2140029502323630850052),(1378,490925348289396781),(1379,131957302001805),(1380,1134986279256858705),(1381,59928753053766),(1382,71939646596776409890603142),(1383,4990064567963310287404147288637574),(1384,74357498236005668575559814),(1385,596758434119235748101247860910),(1386,1117024657037074513),(1387,16845930644),(1388,14496079893),(1389,247606143699950350403966746630),(1390,74357498236005668643004591),(1391,62129789739056),(1392,1008926177124515936),(1393,3320765255821304053764),(1394,495452587550883862),(1395,56628540252207),(1396,454892702778335252),(1397,31131795439656287464644612),(1399,252556090025577527100190015492),(1400,7584186447),(1401,33853944789819433645621292),(1402,490917101146767368),(1403,391847256133115929),(1404,98966314598452),(1405,30225285519868054475153412),(1406,126457663250575),(1408,563012082607063088),(1409,454892702644117512),(1410,30829600855720029130375172),(1411,74357461319992923332534415),(1412,4095641109555126394930),(1413,463904850171043881),(1414,7748515264317423296520),(1415,62129319977008),(1416,15101255749),(1417,68726724976693),(1418,1116991674909917239),(1419,463901001410486297),(1420,463901001746030614),(1421,138546787041304),(1422,463901001410486280),(1423,454892702644117529),(1424,2089231806845364757556692634509333),(1425,123709488152726),(1426,486445391383273513),(1427,61026586640406),(1428,97314363203601),(1429,222657547345936),(1430,56630687957060),(1431,3542036096222341898256),(1432,549493036447842323),(1434,309517654139239919536151314476),(1435,3542180229004751282192),(1436,4612194981816908029993),(1437,309518561313305554164793163820),(1438,34156176249234388490338350),(1439,59847953106111429574983815),(1440,3763586205431351590988),(1443,27203708975711765798461486),(1444,62129789599789),(1445,1787976885586771972),(1447,1783487578738401321),(1448,30829748429675369062522886),(1449,27204041017110589860069415),(1450,37783101318062962251612238),(1451,563017031214809165),(1452,114903528841233),(1453,123314603001751481291939888),(1454,37480722248671019093499948),(1455,279801652587444636142385905670),(1456,463909248217554985),(1457,47833319546887),(1458,495452588557656105),(1460,1085497268072390852),(1461,626467786025566774630070681732),(1462,441397847553171511),(1463,47834259185671),(1464,981897982156111924),(1465,8388993063),(1466,1153060608935755924),(1467,360325355799781397),(1468,9298172442926566744188),(1469,9445818460806795624559),(1471,981897982156013608),(1472,3763586205429203845164),(1473,56826228920444157758062646),(1474,6494042131301458346120),(1476,783720904035393691),(1477,9334836216703308955793),(1478,11341840436),(1479,9445872504003733766317),(1480,105015642783906),(1481,508963388110798895),(1482,9334836222201068511380),(1483,10847144917140509089798),(1484,10847144930335655264275),(1485,224859053506566),(1486,1747451636101980164),(1487,67077793103919),(1488,140753663434959),(1489,139104395993295),(1490,6752292051881731285142),(1492,1783460090746355756),(1493,9445818437715709345954),(1494,75264155684703894810968198),(1495,490925898380771374),(1497,1116971880478351369),(1498,9150301217023463555192),(1499,74357830281905344559308966),(1500,9150598490336890331256),(1501,59928551669828),(1502,1139548160853319905),(1503,1139536611148849264),(1504,633901773380113489854272471208),(1505,6641544022998964535348),(1506,5050929127934815293999836757803145),(1507,279805279438555332391464910852),(1508,74961001793504165426806904),(1509,1049453073729200270),(1510,13745371906055),(1511,1044962114592628775),(1512,62129319895062),(1513,1153054010859258061),(1514,120407194763404),(1515,255033179546521786635035754500),(1516,136354475212887),(1517,1157564209099112535),(1518,9933258813),(1519,125908712800453),(1520,558479892791279653),(1521,558480992504234021),(1522,53331011706888),(1523,7231853341407437701252),(1524,9445872480911237595281),(1525,9445579739237803376799),(1526,391843406902665236),(1527,1044962122512277637),(1528,47830903496711),(1529,16710549556),(1530,727939574434689301093657149446),(1531,77380402887170325631746168),(1533,77380587593332631719747760),(1534,1153060609002422434),(1535,74961001721437225540026488),(1536,810742502202318983),(1537,71335183677961894102442152),(1538,139104060399804),(1539,6752283039184717004942),(1540,42041865849984027182257926516464885781),(1541,270245118056177705),(1543,26391030841351),(1544,1139534413065109652),(1545,508967235126427693),(1546,6752283039184717004945),(1547,238718270792957957),(1548,140752589545617),(1549,1139547611097522392),(1550,1126020317460258975),(1552,140754468757692),(1553,29139474219027),(1554,1139547611433074913),(1555,123709555335313),(1556,1769619),(1557,136904230830134),(1558,77380144830941916288123055),(1559,136900472389672),(1561,1044961022799708293),(1562,727939572700690847966047551493),(1563,1153060605579772049),(1564,12617654405),(1565,932349587141869713),(1566,1139534413065109525),(1567,1139536614974398628),(1568,16779010207),(1569,16980336799)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2632563,get4 s2632563 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2632563 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3465fe87f10e41 0x34400887f10e55 0xc6c411401197fa 0x1f32008c2d70022) (w 0x762253caf7064a 0x12dc3c741d9807a 0x170608288de896f 0x2dd23e6c1b506d6)) (q (w 0x16ac55347f181b2 0x17c418c83150b52 0x27c45ef85330bf2 0x3ec12548238af2) (w 0x1e6c5c88c3d0272 0x17e429a875d162a 0x1dd42fa807d0b5a 0x23fc2e0424b8e2a))) (q (q (w 0x13b22e0c431036a 0x237e2ab81cf06f2 0x1f5c2e082d30f35 0x3e4075839d11be) (w 0x176410a824b0d7e 0x17d461085350b42 0x1d7438a831b0bf2 0xada125c1110eea)) (q (w 0x284412284090b52 0x76215bc4fb0a52 0x17e42fa852f0b56 0x29fc24e452f8636) (w 0x7663d285ab03b2 0x1684612452f8a5e 0x17d425e8a188b83 0xe9c1a747a58bf2)))) (q (q (q (w 0x17d43d285c091ff 0x239c4a045c188ae 0x239e1b58b608f4b 0x22ca4a0c3270cd9) (w 0x1db24f8c76d0862 0x1caa0e2c47b038a 0x7160e287510452 0x8a2507c5a30e41)) (q (w 0x71450785a30e7a 0x8a607b8704838b 0x209a0e2ca3b0389 0xfa4481457b8af6) (w 0x286650c85f4941f 0x2b924b3c25d12cd 0x141c5e04a7f836a 0x170c26688eb0a26))) (q (q (w 0x2a244b386009513 0x172c01887c10a82 0x1f142fc85f50a6a 0x259e18d81c508f6) (w 0x1efa53fc54114fd 0x1e042d5857b12ce 0x290c2d18a370a26 0x25a22bdc47b0eda)) (q (w 0x1cec0af85f70b56 0x17da4b3c31b01de 0x57c39d803710da 0x182c2bd403781ee) (w 0x1d41ac892690db 0x1cee39d85f692d3 0x2262544c0710c41 0xc6c01b407180e2))))) (q (q (q (q (w 0x2af62ce890c806f 0x141a576c0ef085d 0x62426484cb094a 0x15c40f283530a26) (w 0x242e132807b1216 0x78257fc61f0c91 0x182c5394b1580ea 0xe6e083839a94e7)) (q (w 0xe341c3802906b5 0x37406d86288053 0x4fe145813e9667 0x22325a1c1510e21) (w 0x223606c80dd01b6 0x2d161dc83b70985 0x1c0c38785770e09 0x168c5a6c60b02fe))) (q (q (w 0xbb25b0c60b038a 0x2d865b0812d0b86 0x95c2c783f3155d 0x9c42eb84e10692) (w 0x2d843d283151032 0x168a0e2c60b038a 0x245c3aa44e18c12 0x71439c87510e82)) (q (w 0x290a0e2c5c30a0a 0x714282c5290c12 0xdac29e41c590da 0x182451d8b4c8f4b) (w 0x18242e18a1e9033 0x1cf44f48760922f 0xc6c2fa85d90662 0x206448b86090b86)))) (q (q (q (w 0x21b428281c510da 0x2a9a0e2c86d09c2 0x30cc5b5422b8456 0x1c3422e87a506a6) (w 0x21143df849f05b2 0x1e04473879311d2 0x15043b685c30862 0x23a43df433188f6)) (q (w 0xcc45b2896c8ec3 0x11ec1b5876d0a82 0x141c23d87c10f8a 0x1dba198c5c3038a) (w 0x70a40cc77511d2 0x126424f83d912aa 0x2064436c541108a 0x141c3b887750c1a))) (q (q (w 0x206619885c3038a 0x44438a88e90e1d 0x245c5498854922f 0x30443cb491786d6) (w 0x209c5a180d91812 0x1d543c287cb0222 0xcc40e285c3122e 0x21b438a47cb9032)) (q (w 0x92c411486d8222 0x2e6c5b5424b8b86 0x137424f81b70726 0xd4c1d58481108a) (w 0xdac3d2880b10aa 0x21b4125854108fe 0x170c6048bec8497 0x30dc37948239686)))))) (q (q (q (q (q (w 0x1d5424c83d91216 0x1e5c39683330fae 0x92c3c281111046 0x170c0e285070f96) (w 0xcc430688190662 0x716198860d0b46 0xf8c0db802f068d 0x1e9442a88cb03ca)) (q (w 0x92e1b5880b00fa 0x822198c12105a1 0x1f2e23d82098c16 0x1f2c23d87610f89) (w 0x170c5d180108ec3 0x182c17087010023 0x20663b081c502fe 0x16323b0c9d50ec1))) (q (q (w 0x1d8438787150a82 0xa0c253458d9032 0x461528010894f 0x129c00882d70e81) (w 0x34617080d08023 0x344253c2e10e79 0x1f2c2c681c50022 0x17fc42d40118c16)) (q (w 0x23a43cd40d195ee 0x1e22068c0d105ae 0x34606882e111d2 0xb5c3ca81051199) (w 0x3443e7854106d6 0x291c2fe82c081a3 0x163406881c48583 0x24fc49140118022)))) (q (q (q (w 0x3e607c86da81a3 0x23322c6c21911d5 0x2ef21b8c10306e2 0x12de2af8bbf096e) (w 0x1d8646682c709b9 0x1c3240cc9d90c01 0x208e0e2847b05ce 0x71225bc60b096d)) (q (w 0xdac3b0486d85ce 0x12dc43687150a82 0x20240e280111046 0x2062436c1c503ae) (w 0x21b44ea87150a82 0x440e28823096e 0x29cc543878e9033 0x13f4294860b0506))) (q (q (w 0x134c21983a48f1f 0xa2c16685410ec2 0x1e4a1d2c10515ee 0x1e3c3e283a505ae) (w 0xb843c043a588f6 0x23321d2c47b074a 0x41457b878f8bfe 0xb5c3cd482386d6)) (q (w 0xf8c039838c90db 0x6fc32e866b0c3a 0x13742c98601047e 0x12041b8847f108a) (w 0x202c411886d0a82 0xe9425b81d706d6 0x4143c788c8837f 0x6fc1b58b8d074b))))) (q (q (q (q (w 0x460e280111032 0x1c4423d89d50f81 0x223431f41bf8022 0x12de09681d70b86) (w 0x12de25b82d70f2d 0x71425b82e10f09 0x1c32008c1bf0022 0x15ec305847b12ce)) (q (w 0x4b401b8052837f 0x442bd860b037e 0x1f2c1718092837f 0x24e23d80110e1a) (w 0x24c09682e100a5 0x1392049c011037e 0x420dfc4e3113a 0x24a008c47b0062))) (q (q (w 0x10b2018c01109c2 0x8bc2d585390eb6 0xc544cb8a7b0bf2 0xc404980110c1a) (w 0xcc2018c01101ee 0x130415e409383a2 0x16ac2d985f7038b 0xb8c22e8429085e)) (q (w 0xc42e18431062a 0xcc600880f70022 0x44190860d0d7d 0x4407b80310662) (w 0xc612781f48023 0x1d2a198c60717b5 0xbac5ec44b78022 0x1f3444f44e18022)))) (q (q (q (w 0x2fb40bb87f08a73 0x14e43ec87c10e22 0xcc427089f10022 0x1f343b241778022) (w 0x13840bb87850e0a 0x11ec61587c682ef 0x19c20bbc1770022 0x17142e444e18c46)) (q (w 0x115c297453988ae 0x182400887770af7 0x442bb87d08b8b 0x182446b45778c12) (w 0x15de0bb85c50aee 0x443e888e90fc5 0x15dc28183310a72 0x15ea281c1770022))) (q (q (w 0x140c3ec85398c0a 0x1e2a281c1770022 0x440bb85030a72 0x5de00883310b46) (w 0x168c198c96702a1 0xcc225bc177096e 0x12dc3058177006e 0xb941758150806f)) (q (w 0x110201bc177006e 0x5b2198c415089a 0x154448f44b787a6 0x15de30a84988a07) (w 0x187a2bdc603116d 0x6b456045c581ba 0x181651f84948c07 0x85235fc3b30a49))))))) (q (q (q (q (q (q (w 0x24ac166427f84fe 0xa2c06d80dd0c06 0x1e3e03c813c8e97 0x1f2e09d89ef0719) (w 0x442268c430e4d 0x61c2da47f1892e 0x17c1684819830a 0x21b618c85f89047)) (q (w 0x443a445318a62 0x227606c86ec911b 0x5da44fc60d0af1 0x28da0bbc2d302a2) (w 0x2e8c28348b78c1a 0x2a9c0e182db17be 0xb5c44f83190bde 0x16ac30682d30b52))) (q (q (w 0xd2459486f88387 0x1f643f18b9117d2 0x17e42e08a950a6a 0xb4c0a880110386) (w 0xb5c0bb88b70c1a 0x4416d875e82ef 0x113424b417782ee 0xc6630687490387)) (q (w 0x1706306844d0a5d 0x1dac3d98c3d104d 0x170630685c10efe 0x1f4444823903c9) (w 0xc642e045ef8322 0x29f22e0c17705a6 0x11344c38331083a 0x1bba20ec5bf082a)))) (q (q (q (w 0x1ee41ec83f51216 0xb6c3b58ba30932 0x8aa413c60d083a 0x17c42fc85a90b56) (w 0x209c5ef89c70a66 0xb4c18c85c1083a 0xb5c0bb889f0c1a 0x574067815282ef)) (q (w 0x5de16c817682a7 0x10761e5801b06fd 0x1c922e0c45514d9 0x145456d45f1942a) (w 0xbac3c548278a3a 0x1764187814e913f 0x22de1838c0a829f 0xa442e884350595))) (q (q (w 0x2e7c53786ab0cda 0x118455086a50d42 0x14741da85cd0902 0x247e2388392922f) (w 0x4ec022804709b5 0x3dc51444db933a 0xd341a78440927f 0x25b62408a2e92cf)) (q (w 0x24ba4cbc3ed1215 0x13c426343e787ce 0x60c0c384e8925f 0x2766008877e933b) (w 0x1b024f7c4fb1481 0x13fc3a84a1f912a 0x60c00c8ad089ff 0xec44314a3b830e))))) (q (q (q (q (w 0x14542b3802890c7 0x20064008482947f 0x29060c381810989 0x1322539c41b074d) (w 0x29ee0c381810a52 0x137253ec3c5102d 0x1c020dec1bd06de 0x12dc1bf4a8785ce)) (q (w 0xc9422184cd0032 0x114417386c11616 0x6400e80130e02 0x4c00e86c9021e) (w 0x12de38e87010032 0x7454388e70d81 0x12de25b80190026 0xdfa473c8d90ad1))) (q (q (w 0xccc3924aa78796 0x64009801d155f 0x2b4616c86d49583 0x64009801d096e) (w 0x12de38087730e02 0x2d943ff84ff0e71 0xdd4539884a89ff 0x64009801d09da)) (q (w 0x1c923b9c1870306 0x7454b884b824a 0x60c00c8013030a 0x14fc4aa84c894e7) (w 0x16f451d84ed0a12 0xd941b583530eaa 0x1b6c36088590d76 0x6042af82d905ae)))) (q (q (q (w 0x1d241f481870306 0xb6c00c801d0026 0x7436a8aaf14e6 0x267a4aac0190026) (w 0x240e06c81351206 0x1322500c3131401 0x99a419c3651066 0x15a411e84e189c2)) (q (w 0x29ce28a83050ae2 0x181c557c31b0eb5 0x109c1b183990bba 0x206422780130426) (w 0x2ca63af85b9082a 0x205c589896b0e79 0x1b242398303082a 0x173423d884911da))) (q (q (w 0x7436185150ac6 0xf2411e80190026 0x14542b8856903f2 0x64009801d0d86) (w 0x17724b5c76307d2 0x16e45458819073e 0x239a545c4150426 0x150440683270652)) (q (w 0x64009801d0dae 0x20cc27648e78ec6 0xe7c1cc855b0a76 0x239c2dd88190bba) (w 0x11ec23e86c9082a 0x81c2af896b08f2 0x60400c8013003a 0x84c10681870306)))))) (q (q (q (q (q (w 0x4e2419c95507d2 0x1b0403e8a1f1206 0x114427980fb0db6 0xbf4220899d0896) (w 0x8342af85bb0ee6 0x61c0c08c3f07d2 0x11ec36484151066 0x239e00c801d0026)) (q (w 0x291c33982f10cc9 0x4cc13384a70f52 0xe3c35d8507026a 0xecc42783ef1482) (w 0x21041da851f0a26 0x170c2b78a2d0ad2 0x177c4aa83e90abe 0x11f423c84a91066))) (q (q (w 0x239c36b8541096e 0x147e00c8013003a 0x1fac220836509fd 0x1d7c2dc844f0c0e) (w 0x239c36b85410a3e 0x7423d86c9082a 0x20cc4aa80190026 0x147e19389b889ff)) (q (w 0x15042a28569167a 0x25541f486d70942 0x13fc361847d08f2 0x239e00c8013003a) (w 0x15a419383291679 0x1140e0496b8c02 0x75c25386611086 0xd9428489df071a)))) (q (q (q (w 0x1dcc27684e50752 0x25ac29f85490bfe 0xfa40c381830b86 0x1b0c23e847912aa) (w 0x20642e584cd09fe 0x1b2420a88e70b76 0x74009855f08f6 0x1b2459488330032)) (q (w 0x4c00e84ff08f6 0xfa42b444a78032 0x1dce23889f289ff 0xc1406e80db1585) (w 0x20a457488b70366 0x1f40c885ef1112 0x14bc3b188198516 0x129c3a686130b8e))) (q (q (w 0xba436082db0daa 0xb9436f82eb0db6 0x6400e80130d86 0x129c3a686131546) (w 0x1d8c59c86d69067 0x115c419852f0b6e 0xb9417486df0d82 0x64009801d0d86)) (q (w 0x20ce253874d0c26 0x1f3436483191515 0x1b5425b82e90d82 0x115c52482db0dae) (w 0x20cc253874d0c26 0xc6600e80190026 0x20ce0c081851401 0x222635c847f08e9))))) (q (q (q (q (w 0x203423f823f16a5 0x159c2b081e30716 0xb6436d86bb00fa 0x8342af87a30d82) (w 0x60426483530a36 0x1d8c36a8513030e 0x4c18c87ad0022 0x141a3d1c019003a)) (q (w 0x245c36a87a305ae 0x179c3a885131482 0x17342af88ed0bd2 0xc643d680110ec6) (w 0x1e8e00c801d0026 0x7944708261165d 0x129c09d81390556 0x4c00c88330dbe))) (q (q (w 0x1b6c360807d003a 0xb4416c82d701f6 0x60c0c28ac10b7a 0x1b7c3d18305060e) (w 0x1eb400887631066 0x6400e80130632 0x6a461383a691cf 0x52c22c842f077a)) (q (w 0x1d2c0af815b0e02 0x5ec4a9866901b2 0x2d5a103c71d040e 0x2bdc1948a790bfe) (w 0x81c39c82e70db6 0xc0c2e688e70daa 0x1b7c3d18305060e 0x1eb400887631066)))) (q (q (q (w 0x4c00e80190632 0x81e3aa84a70e9a 0x2d5c53c823f121d 0x81c473c54114de) (w 0x17343d18307060a 0x443b188330dbe 0x7400983190f5a 0x10542f842078032)) (q (w 0x1c0425b87550b76 0x81c36484a70e9a 0xc6600c801d0026 0x2f7c2f8c5a1107d) (w 0x841b283f50662 0x109c1a98a2b070e 0x1f741ec8415089a 0x7400982070d92))) (q (q (w 0x1e8e253874d0032 0xe3403c8a7311d9 0x16ec27683651032 0x14542b485410eaa) (w 0x61c0c187a30d86 0x27f41ec85cd117a 0x1c74253874d0fba 0x1b2441986df0632)) (q (w 0x6400e8013040e 0x7620c3c55f041a 0x1d42419c4a9089a 0x1d8c30688330f46) (w 0x129c3a6871d030e 0x81c364855f0632 0x61e00c801d0026 0x144c0048bdd0bcd)))))))) (q (q (q (q (q (q (q (w 0x49419982d08013 0xb5c39c42d18b7e 0x6400986d510f2 0xb443924319803a) (w 0x60c0c281870daa 0x7400982070d92 0x49460a41878032 0x6ac27686d6840f)) (q (w 0x291c167853f0a82 0x112c07d81250daa 0x61c1a7834d06a2 0x115408a8442894f) (w 0x1d4628d85e48e9b 0x1e8e22881870219 0x2a7c0eb83ef04cd 0x199433785070ce6))) (q (q (w 0x2374289821d0986 0xfa456f896b0ad2 0xd2c1d183510abe 0x15040c38397073a) (w 0xc9c23e84790dae 0x16fc36a85fd0652 0x16e42dd87a30db6 0x17f42268ae08bfb)) (q (w 0x61c1cb83a3073a 0x2a7a086c187021a 0x24aa2fec3ef08fa 0x6d403e86bb1072) (w 0x19cc2fe826714fe 0x87433486650cde 0x15041f48adf0ad2 0x20e61988ae09067)))) (q (q (q (w 0xe8c1ce834d1066 0x1b6c0868187072e 0x243e19483270f46 0xe8c1ce834d1071) (w 0x20e60868187072e 0x245e09c89030275 0xd344aac0fb0895 0xfa448b8187069e)) (q (w 0x1e8c36d807d021a 0x364226842a922f 0x25ac4aa813892d7 0x1b0403e891715c2) (w 0xd3c1a6834b09e6 0x61c1cb83a3073a 0x245e08687a30db6 0x13a427182550ab5))) (q (q (w 0x98c3a58b4e84ab 0x1b7c0c884eb03be 0x1b54360832712e6 0x1e8c36d81cd038e) (w 0x43412a89170d86 0xd440c3834d073a 0x74a4aac1ab0abe 0xe74086825503da)) (q (w 0x157c1a88187069a 0x245c284495592aa 0xd341ce810d04aa 0x7242af8351030e) (w 0x113c215496b92aa 0x255416d896a8857 0x245c16d850892ab 0xd341ce810d04aa))))) (q (q (q (q (w 0xb5c2af8351030e 0x19cc2fe826692d7 0x15a410e86650cde 0x20e41f48adf0bfb) (w 0x156c11b853f03ae 0x1b6c193895509da 0xd341ce810d0f46 0x1b542af8351030e)) (q (w 0x1e8c15282ed12d6 0x113c213496b92d6 0x61c1a7834b12d6 0x2b7c19385fc92d7) (w 0x1b0416a86d507d2 0x156c11b853f12e6 0x25544b586df09da 0xd441a68255122e))) (q (q (w 0x1e8c36d810d0abe 0xb5641c8187073a 0x112c487884b0da9 0x4340c3834f069a) (w 0x2372086c2d50dae 0x129c39242d58e12 0x2b8441986da894f 0x15144dc844d08a2)) (q (w 0xb2c07d84430b26 0x16fc36a86010b2e 0xe741cb8541069a 0x16ec36b81870746) (w 0x43608684a7021a 0x1bb2253c0d9085d 0x14ec26445fd8a2a 0x89c4844709834e)))) (q (q (q (w 0x1e8e22b8426844f 0x20e60c3834f0696 0x2b84086847b138d 0xe8c1cb839d1072) (w 0x11742134839830e 0x61c086834f0696 0x62416a484b9072 0xb5615988ed0bce)) (q (w 0x1b52484c5411089 0x271c360863f05ae 0xe8c1cb839d021a 0xb5418288e7030e) (w 0x10b406c85cd117a 0x1b141a7834b06a2 0xe7408689c70022 0x1eb40c383a3072e))) (q (q (w 0x26ca473c6db1072 0x1b7c0c3834f0696 0x124405d48e791ce 0x89c0108349011a) (w 0xc0c1998709132e 0x17f416a872511ba 0x10b406c80f70dbe 0xd2c1a8855f084e)) (q (w 0x271c00886c5069e 0xe8c1cb839d021a 0x20e43d681d7030e 0x239c0eb80891096) (w 0x1eb400886c50b9a 0xe7408689c71072 0x89e0c383a3072e 0x89c36a88ad17d9)))))) (q (q (q (q (q (w 0x271c1a7834b11ce 0xe8c1cb839d021a 0x2bb2086c6db030e 0x3bc216422788b2) (w 0x4340c3834f0696 0xb562ca843a821b 0x84609d82110279 0x12721cbcabf106d)) (q (w 0x18722fec61507fe 0x284c2e4470981b6 0x1fdc2d285ab0776 0x1a821ddc429085e) (w 0x11cc24747f786ce 0xdd4281483787c2 0x2ec1e780b29073 0x13ec29584c2879f))) (q (q (w 0x237606d8ab69097 0x105401f803b0855 0x10ae1e88442807f 0x239e03580490275) (w 0x1f2a2e2c0db0b89 0x16c4fa490f80fa 0x16ec1ba844080b7 0x21f6035887c922f)) (q (w 0x163a3d0c4a50f41 0xc143014955959a 0x26761d5835a92d7 0x24ba297c60d0a5d) (w 0x3ac214492f894a 0x86415949b38832 0x170c44f49f38436 0x28061ae842e913f)))) (q (q (q (w 0x284e1fd83f516e1 0x259a50fc3fd17f5 0xc061808123023a 0x290a4b3c06d06e5) (w 0x1054213803d140e 0x1e34539c607089e 0x290a545c47b0efe 0x105421387eb097a)) (q (w 0x1dfc3c68607089e 0x2dc225eca8b08f6 0x1e323f5c3f307f2 0x12f625e8781135e) (w 0x2fca545c4531469 0x227c38287650f9a 0xba43c28a8b0efe 0x1e143d58914913f))) (q (q (w 0x82c37449158f06 0x21441ec83ff0417 0x2454422853f09aa 0x10c44ec876517a6) (w 0x21163c287830942 0x161c35285130ac5 0x14fc2a583d90c3e 0x280c42d88550326)) (q (w 0x116438287ab1016 0x1ab442287850942 0x1e343c287650f06 0x244a0c9c43113b2) (w 0x64c3c485878a2a 0x1e343c287650f06 0x15a20c9c43113b2 0x28fc12546ad9526))))) (q (q (q (q (w 0x1e1422c87050f56 0x1a9434886ad092e 0x1ebc5ab847f0902 0x27643c685cd0f12) (w 0x1eac10546ad8862 0x82e24c83d907fe 0x1d940c984a90d5a 0xd220c9c89f0f16)) (q (w 0x14fc4068325107a 0x17342c8858f0a26 0x1e2c21889d90f1a 0x1ab60c98283113e) (w 0xe3403c88130e09 0xf641ff87ab0dd2 0x1ab60c981d70d5a 0x2b9421984d30581))) (q (q (w 0x1c143bd8105074a 0xb060eb881305ae 0x64c3c286ad0f5e 0x1ebc16087848327) (w 0xcaa160c1930c2a 0x1f341308a3f135a 0x203425487ab0496 0xe4c34486a50d22)) (q (w 0x1e145ab847f0902 0x10c44ec878d0b9a 0x1c145b28af88497 0x161c3c1824b0f56) (w 0x1e243d782c10eca 0x27643c681930c2a 0x227c3c587850862 0x236423a85e48327)))) (q (q (q (w 0x16fc09288f88497 0xd943a682ec8583 0x1c84160877b16ca 0x2bf2195c7650efe) (w 0x64c19543d387a6 0xcae44f87af0f0a 0xe2a2c3c6150385 0x161c195468986de)) (q (w 0x26320c9c1930efe 0xcae28c88eb0432 0x172228cc30d0691 0x1b7a2e4c61109f6) (w 0x279401e80e914a2 0x1e2c23d877f082a 0xc5c2a982508d5b 0x11ec3bf4251861a))) (q (q (w 0x1e2c356844f0f57 0x204e0a5816a8d5b 0x15c241ec14b16e1 0x17c0f4484584c6) (w 0xe2a02fc4e309ca 0x11b42ee41e99696 0x28d22eec2ff0b6a 0x1ab43c0885188ae)) (q (w 0x33422246ad8f16 0x11162dd84150852 0x2da241cc5bb1071 0x2a6242dcbdf0a56) (w 0x12945b484c70a5a 0x16fc225489f89de 0x1ac30f4913824a 0x4940b4491580e6))))))) (q (q (q (q (q (q (w 0xb2c32e8b96935b 0x265c3c14a35859a 0x79447885710962 0x170c3b2826500f6) (w 0x10542204a3f8f12 0xa2220c5b9089e 0x262c50445b98d22 0x2a4e08e86de9413)) (q (w 0x11da54cc5490cd9 0x13bc41c4a9f88fa 0xe3c02383729073 0x147c40b4abf870e) (w 0x1284195854507ce 0xdec223432b8a82 0x1c840918442888f 0x5b404687fc8a8b))) (q (q (w 0x1ba2560c73d0166 0xd943908ac1137a 0xa0c02e805500b2 0x147c4d48832937b) (w 0xfa416b877b09ba 0xd944de87890f5e 0x2e2419c37b0f0a 0xfac3c486e9050e)) (q (w 0x1f41c6885907b2 0x1641b288330eca 0x170c356483380aa 0x1bfe07a86fe8d5b) (w 0x294400580cd0699 0x48c549400b8882 0x110610f84ba819b 0xe1a4dec50b0c01)))) (q (q (q (w 0x20cc2a24a51947a 0x298c382881d0dfe 0xedc3ee45458f02 0x2dc22a2c545128a) (w 0x29ac1bb8833907e 0x1bfc39081230886 0x15162a2881d082a 0x59a40eca0d0885)) (q (w 0x2644ab80611712 0xcd40b640618246 0x267c412830d013a 0x209637f85450e7a) (w 0x56414081610165 0x1bfc41280cd0116 0x1c84030c73d00c2 0xe3c03189a50dd2))) (q (q (w 0x1aec3b2838706ca 0x298c382844d0f02 0x28364d581618a8a 0x2641bb883d02cd) (w 0x283437f80610246 0x1c8403180790dd2 0x1b7a506ca630e0a 0x1ff44ab808d10e6)) (q (w 0x27c0b3816d028e 0xa042d0883f16e2 0x3ec1b286e90896 0x4f409c838d02e2) (w 0x1c8420a873d141a 0x11343c08a630e0a 0x1a0433448738a8a 0x21040b6892b064a))))) (q (q (q (q (w 0x2c7404f802f0432 0x1e145b881b50c36 0x1dec2d085bb107e 0x1ba407d89130896) (w 0x215403b813906ca 0x584439876500fa 0x298c38284150e42 0x1de2a2844d0f02)) (q (w 0x27a43fe808d1375 0x10fc0b3816d0292 0x18c05a4161813e 0x3ec06681390116) (w 0x9ce139827e816b 0xddc36f808b13ae 0x59c22581470292 0x1cf404f8161016a))) (q (q (w 0x15145318705082a 0x2d605a816684ff 0x1bfc10a808d17a9 0x176c05a8099013a) (w 0x9fc5b8814b107e 0x298c38284150e7a 0x1ba41f4878907b2 0x11343c0807707d6)) (q (w 0x2dc203bc7210a8a 0xa040458bd5079e 0x1c84066808501b2 0x5c452e40b580ee) (w 0x1ba405a82ec819b 0x10f43908913019a 0x298c382841501f6 0x1514227844d0f02)))) (q (q (q (w 0x5a404f883c816b 0xc5c0af427f82da 0x1c8413f87fd011a 0x2d406686e90e7a) (w 0x1514226878101b2 0x9fe03b8a630e0a 0x26941c6804b0421 0xf6c4f0468187d6)) (q (w 0x12c070838d0c5e 0x38605f81310002 0x168439081611065 0x249c1b287890896) (w 0x1ba407082110716 0x4c409788b50d02 0x1cf403b80b504fe 0x1e045318705082a))) (q (q (w 0x23d203bc545089a 0xc6c3c680b58912 0x23c09d815f0606 0x298c09e870481c3) (w 0x1b7c1af899e82c3 0x1bfc0478159028e 0x1dc1bd87210423 0x59c0a4892884ff)) (q (w 0x15439080b30d03 0x10f413f837f00b2 0x23c1ca85450e7a 0xcac516427f80ee) (w 0x1ebc1f48a6f08fa 0xcae23c87850f12 0xcac1fe8273016d 0x59c0b68149064a)))))) (q (q (q (q (q (w 0xea439e81230132 0x1843b24167811e 0x3ec070806300fa 0x1dec0b386ff104a) (w 0x298c38284151226 0x1dc2a2844d0f02 0x48c108406184fe 0x1c8403085bb0896)) (q (w 0x18603b841504fe 0x58406c89ab1349 0x184374817100f2 0x11343c08a630e0a) (w 0x26405b40618a8a 0x24a4186886680ef 0xd844cf40e184de 0xf400589e482c3))) (q (q (w 0x156a005c415089e 0x374384416784ae 0x10342078b5e8423 0x374013880e84df) (w 0x21d409c42739132 0x3fc244813a84ff 0xdfe08686c68657 0x1cba0c3c1870eb9)) (q (w 0x1a341ad8001005e 0x151633586670cba 0xc7e0d1831f0579 0x156a049c5bd0125) (w 0x14fc3ac46c7841e 0x1c265ef84c28dff 0x3e2397c417084d 0xbc45d740f981d6)))) (q (q (q (w 0x11c022888e8e7b 0x14de29b886c8eb3 0xb323aec59d16dd 0x2eea412c2cb172e) (w 0x218c312884906ae 0xd5e2a688e30cda 0x10d41488b090ba1 0x24cc068847f06ae)) (q (w 0x3462ff83a106d6 0x218c42483af1595 0x17460a4816a86af 0x2fba419ca7b030d) (w 0x3cc07c483d89e6 0x3e6197814e81e7 0x26da0a7c4ef0a05 0x116440d432f8b7e))) (q (q (w 0x206e3058bfc8a07 0x26b2180c5bb0601 0x182c4e748678666 0x21ce0eb899690db) (w 0x51c447c01506fd 0x2d042cf48998296 0x2124559852492af 0x26ae23f8392932f)) (q (w 0xc1c3fd82231051 0x1adc2e6824a935b 0x28bc424424b8cce 0x173c23085e88d6f) (w 0x26164c281de936f 0x273e17982f10595 0x212c00d8379029d 0x5720a7c5b7094a))))) (q (q (q (q (w 0x1ff4186884b811a 0x18242fc49e1866a 0x27962df87968c13 0x5b41eb82570ab1) (w 0x1f622acc12306ee 0x28363da8011135e 0x2834516c44d14d9 0x29761d88750941b)) (q (w 0x137253dc0110ef1 0xe2a26ec23f048e 0x1f6a549c38d133a 0x140452b4ac1962e) (w 0x1214224849694af 0x5c437d444988ae 0x220c02e816c9587 0xf4458382571597))) (q (q (w 0x220c4fa425785fa 0x27d60c7862885fb 0x73c203805904b5 0x10c3ac405989de) (w 0x4dc544813c8eb3 0x2b86030877e9513 0x2b962918a8d0ff5 0x1c12576c25d15bd)) (q (w 0x1844ec4af985b2 0x12f63c684bd0f16 0xd9c4b2832b0f6d 0x21644b488450ada) (w 0x14543b9807d07d2 0xcae030877f097a 0x264c26f8a5d03b9 0x17344248481145e)))) (q (q (q (w 0x77625e85150ac6 0x1c1419580610efe 0x12f4382832b1602 0x1e0422c84948657) (w 0x15c41ec832b07d2 0x1eaa2b6c4bd0a2a 0x1dfc0ee832b14c6 0x776195856d14c6)) (q (w 0x1eda2b6c56315c5 0x18a44d5839109be 0xd5426f838e8ee7 0x167c255884889bf) (w 0x4e423f80c3145e 0xd643b98621081e 0x173442a86bb06da 0x1dce03e84df1356))) (q (q (w 0x10ba449c8930595 0x2fc4314496586be 0x212439e85e892d3 0xd4c44f473d8b9a) (w 0x1dcc35d84170f06 0x1e043c483d90fd6 0x1d9409681510f1a 0x1e043c486150932)) (q (w 0x227e04688a68ee7 0x1dce24082d70ee5 0x4e417c80c30529 0x10cc21c86a512ae) (w 0x14fc23f860116ae 0x1734266836509da 0x129409681510f1a 0x11fc2a240c38f06))))))))) (q (q (q (q (q (q (q (q (w 0xa5603e853d06ae 0x23940cd8b2b0cad 0x6ac21c813b0272 0x1e0c43982950186) (w 0xb5c3b2807d0656 0x16f426682bf0902 0x1ab409681510f1a 0x2b8423d87730abe)) (q (w 0x3b404140c395f2 0x3b63058baa8107 0x1d920a8c0610f55 0x1e0430a82d70416) (w 0x20fa105c0c302a2 0x12643f5841b08da 0x1c84199812502d2 0x82c3bf87810c2a))) (q (q (w 0x141c0c9420b82a2 0x82c0a8878105ae 0x2112061c6ad0186 0x5443c041938a3a) (w 0x82e21b859e82a3 0x54214ac45902a1 0x2c343bf42f98aee 0xe3c1a98061082e)) (q (w 0xffc3f586e900f2 0x1dec0a882f907b2 0x4045e642f98186 0x185414a84968657) (w 0xa5617c870502a2 0x15a42b7821d09c1 0x138c0f684ec85f3 0x14fc3d78a3f0b76)))) (q (q (q (w 0xf6450985690dd2 0x144c39089390932 0xc6c30685111842 0x1e2c0a8878d13b2) (w 0x7b614a87890d5a 0xa543c481dd0c75 0x11b61a0816c83bb 0x1d9443986e90132)) (q (w 0x1ab4390849705ce 0x15160a882950f12 0x20c36f80e514ed 0xb9c439876481cb) (w 0x1ab42a280e50dd2 0x22a2072c2950f12 0x1c840728bc301e2 0x1d944458bec81cb))) (q (q (w 0x13b420385a509e6 0x1843bf84a50a7e 0x2c9a2a2c0c30ef6 0x1c1408285450356) (w 0x1dec030877f01ca 0x41459340e58186 0x284c48d8bde8a8b 0x3643748c41085a)) (q (w 0x13cc3b28bed10e6 0x13b420385a10b4a 0x116438285450356 0x54429f84a501ca) (w 0x1dec030877f0e42 0x1ab414a87890186 0x12ec1c0887a81cb 0x7e410f85990ae2))))) (q (q (q (q (w 0x4144e7896315ca 0x25840a884590e0a 0x1dec14a87890a2a 0x77438243818186) (w 0x26844b189cf020a 0xe0424a83d90ae2 0x3943c189610a2a 0x7b42e680c30ef6)) (q (w 0x1dfc14a87890a92 0x1ada072c15100c2 0x29e423f84810a3a 0xca41c0c0610efe) (w 0x3944068b57064e 0x54424280c30ef6 0x7b42e682950f12 0x544242838081cb))) (q (q (w 0xc9c2e68b570703 0x1ebc3c4880d0652 0x394061877b052a 0x7744ab40e583da) (w 0x92c38284350522 0x11fc1ab88c91126 0xd940a884850efe 0x15242e684cd01ca)) (q (w 0x1e24061877b0a8e 0x1862ff8061052a 0xca414a83810f11 0x1844068b57064e) (w 0x1e24061877b0b9a 0x2b82030c4bd052a 0x135c2c986010ec2 0x1e143d780e506ca)))) (q (q (q (w 0x30c3bd829500c2 0x30e0d6898480c3 0xd4c072cad7146d 0x1444289884d02a3) (w 0x14143d98ae901b2 0x5dc3c8828b0ed6 0x206c19a872683bb 0xc6c0ee82830692)) (q (w 0xec443041dd8e92 0xa563a4830c83db 0x8021c0c36b0749 0x13bc50d43a58c3e) (w 0xc9c17d44bd894a 0x422282c5d50522 0x3845c245118eba 0x285c186463b861a))) (q (q (w 0x7b440b415582aa 0x1b7e19a830c8d5b 0x24a413d87fd0ba1 0x1c1618980608dd3) (w 0x1c8607a80e906fd 0x300a128c34304a1 0x97458143438aea 0x203c09881e08aeb)) (q (w 0xc9c07e81010fda 0x1d760da88431632 0x15340dd88410491 0x24aa0ddc3290482) (w 0x253c124476584e6 0x1dce182896e8493 0xb2c4e7823f17c1 0x270c217477b859a)))))) (q (q (q (q (q (w 0x8fc5eb477f8bc6 0x1e0614587f9059a 0x2cc23c1c2d300c1 0x47c1bf4785851e) (w 0x144c3fd411f824e 0x1fec11182b2824f 0xc3447d4789860e 0x1ed2138c27113d2)) (q (w 0x443d8478b8022 0x1eae00887b28f1b 0x21fa3d7c4731675 0x18442ad47eb8cca) (w 0x14ee1ae853a90c3 0x13c4252892f098a 0xf54450487f834e 0x224e10289fd0ab6))) (q (q (w 0x1fa4262823102ad 0x184c0f8879082af 0x16c22342319492 0x111436a47e986f6) (w 0x13c417484150fd2 0x2242222c5b7094a 0x13c42528445007e 0x115c3c9403f8462)) (q (w 0x3742c14231807e 0x8c623d8230888b 0xfc118844f0f21 0x13c42528c32807f) (w 0xabc06d8ada8463 0xfe16d803e8b07 0x432224c4490f91 0x25a2453cc3910de)))) (q (q (q (w 0x1cba454c0dd01b6 0x3643bf472f86c6 0x1bb60c888db0dda 0x2484376844f1109) (w 0xb9403088510f26 0x1e6c28a82e90ece 0x1e423bfc03f0f2a 0xfc174803714e6)) (q (w 0x111a01fc77f0f3e 0x264c51744478246 0x22164548a888eff 0x22a603e8a050719) (w 0x2dd246dc97300c1 0x23ee06c87bd0c0e 0x5201fc2db007d 0x2a8a48dc83f1332))) (q (q (w 0xfc27a860f8c1e 0x25a623d85b71856 0x13d44b48a850f21 0xb94030403f807e) (w 0x25be074834c92d3 0x101a01fc2db007d 0xaf24b9c55106ea 0xd3a075c29b01d6)) (q (w 0x1fe0a0808300fe 0x57a041c6111499 0x22f459a4095812a 0xa6e175870a8283) (w 0x13924c2c61d13d5 0xc601a82150062 0x17a4d0c2eb0e19 0x2a8a02fc4a50686))))) (q (q (q (q (w 0x270e4d083438c26 0x24824ecc2eb0e29 0x281628a89eb8dda 0x18422b82e90e06) (w 0x13c4175870f05ca 0x270c27a89d91342 0x13c429c49a18b6e 0x1124175870d1386)) (q (w 0xbea29cc5b71342 0xf24089883108d6 0x25ae183896a88d7 0x11ec29c49a1855a) (w 0xb944f580609387 0x1c544e1851508b6 0x116e17482eb0e06 0x12a44e18a730e15))) (q (q (w 0x116e22d82eb0e32 0x156a4ecc20510fd 0x2a941028415122e 0x270c38585690a26) (w 0x13c425282e907d2 0x116c3878a250a7e 0x113c17585390e2a 0xb9417589c30e16)) (q (w 0xb9427a8a8485cb 0xb9617589c30e16 0x178222dc4170851 0x24ba29cc5151182) (w 0x5447f45e1917e 0x15445ef814e917f 0x16cc21181c4829f 0x7c00d888e838b)))) (q (q (q (w 0x56404584048847 0x2002447c00f1132 0x16c21545d38ba6 0xf24400405b86ea) (w 0x13c425285e08857 0x22661f283928bc3 0x13921acc3590975 0x252212bc4e904ae)) (q (w 0x24544f1418d831a 0x22fe00d88be9183 0xb34393832502dd 0x2ba20b7c28b1086) (w 0x1ecc2ef828b11f6 0x14c174876b007e 0xb940968969054a 0xa9402987490e8a))) (q (q (w 0x1c9c172812d12d2 0x4b44b482a500a6 0x30040e948fb85ca 0xf442ab88d103ce) (w 0x25a4152803f057e 0x3c41e82fc91ff 0x175c518483d894a 0x14cc4e349c3882e)) (q (w 0x83c15189c30e12 0x79c5d680170ab6 0x2e3c47f883d034e 0x14c01f82bf0b6e) (w 0xb940968969054a 0x289430384f1094a 0x23ec22b87b10af6 0x4b44b482a500a6))))))) (q (q (q (q (q (q (w 0xbfc0b741e785ca 0x155c46882150356 0xfc2db83d107aa 0x115c3d88a250e92) (w 0x4b44b482a500a6 0x1294278887705ca 0x23ec0f3892f0842 0x181c18785f482df)) (q (w 0x16dc17e80170546 0x25a4152803f057e 0xc200bc4f1094a 0x5c3638035178a) (w 0x5bc4e385d71386 0x15ec0f385e110ee 0x13c422b87b1144a 0x16dc3a488fb094a))) (q (q (w 0x4b44b482a500a6 0x4f200bc44f05ca 0x3d4503403182e2 0xc6c1dd8a431432) (w 0xd600b8c1b0c0e 0xd20b7c4470e51 0x5e00b86071492 0xf423780cf0695)) (q (w 0x3745744035884e 0xa2c4d082cc819f 0x1054227803c83cf 0xbf6574871e8547) (w 0x8c402d89d910c1 0x12942788a251492 0xa9401f82bf0b6e 0xba4041801712d2)))) (q (q (q (w 0xbf4395405b889e 0x1054273837f088e 0xdec4b7423181b2 0xa2c2db84290462) (w 0xba420a803f12d2 0x16c2278083030e 0x184c524405b8546 0x30a436e408388a6)) (q (w 0x105415182e90fd2 0x12942788083089e 0x20e01f82bf0b6e 0x10a4074816f0db9) (w 0x5be22784150546 0x1e8c151881f0939 0x5bc3098453082a 0x1c9c02dc05b0106))) (q (q (w 0xb9444a876a8107 0x21940b6416f80b6 0x5c3de85cd0a7e 0x2b3c02b816f01f6) (w 0x2894278808305d2 0x129402d88510f62 0x5be2db803f057e 0xc3421288b9029d)) (q (w 0x53e2e4855313de 0x2b3c007816f04ae 0xafc2db808305d2 0x1d244b482a5007e) (w 0x1ec451284f1094a 0x53a041c05b10a2 0x3c3a48969054a 0x13c439382e9159e))))) (q (q (q (q (w 0x16c42887b1144a 0x16dc01f82bf094a 0x21fc3748892829f 0x2b3c0078099029e) (w 0x5c439386ef05d2 0xb9401f82bf0b6e 0x1d2400b8969054a 0x1ec451284f1094a)) (q (w 0x3e041805b10a2 0x25a417488190ed5 0xb9400b87bd007e 0x3e02d800f0f66) (w 0xd0a02dc2111469 0x53e27880838b6e 0x6b4334874b17d9 0x5be1458105059a))) (q (q (w 0x2e72118c32715ed 0x8c40b742a38cce 0xb9401f828b116e 0x3a118c969001e) (w 0xba43b742fd88f6 0x53c3b642ff8462 0x8c417e82ff05d2 0xbf41a1876c829f)) (q (w 0x125a118c2e90b6e 0x27c411886130b8e 0x8c6007823109f2 0x2ba418280db0c05) (w 0x248445888b7019e 0xb94145814f0462 0x79a0a7c969007e 0x2ba4067819101b6)))) (q (q (q (w 0x53c17e8448819f 0x11ec224414f802e 0x1dd2118c00f002e 0xbfe0a784f509f2) (w 0xc3e1838ac50bcd 0x5ba1a1c5b70c1d 0x14620b7c28b116e 0x17e252805f176e)) (q (w 0x1efc12885750691 0xb3419281ab00be 0xba43b6807d15ee 0xa9415f83430c22) (w 0x41400b89690516 0x28ec17e82e5007e 0x5e00784310b6e 0x5c0a780830f89))) (q (q (w 0x33c3e7401785fa 0x5c27a84f105fe 0x3c08289690516 0x8c40a7803f05ca) (w 0x5e1f98b7e801f 0xfe373887517c9 0x13fa02fc41b1839 0x20e3b887750a82)) (q (w 0x1ce423d800b0ed5 0xadc29740cf8eda 0x235a0a7c61108ae 0x30ba067c0cf0c22) (w 0x11f423c8a6f1542 0xfa44ae851d0a36 0x21443b6800f0ee2 0xd22118c0cf0eea)))))) (q (q (q (q (q (w 0x21443b6831b15da 0x1de406787750c0e 0x1dc42a08601064a 0xade0678775001e) (w 0xb9628a851b0051 0xada17ec3131261 0xc6c28985f30b96 0x21443b6800f0106)) (q (w 0x8c43bc8607019e 0x33e1438a808107 0x8c6047891d114d 0xade03980dd0271) (w 0x25a17fc11d0d81 0xe6445c8bd5062e 0xc4e5178974812f 0x2d5c24083290495))) (q (q (w 0x173423f880d0a3e 0x76630681d88687 0xeee05c89d70111 0x22840598055154d) (w 0xeea059c3d3011a 0x5921ddc3d3154e 0x107438f87fd0296 0x15402e80b907fa)) (q (w 0xfc14380b30776 0xd94096873907a6 0x5b402e83ba8167 0xfc56f83d304ba) (w 0x1804192871f025a 0x15041b284d70b26 0x2ce3b880b30eea 0x1d9c14f8c390d81)))) (q (q (q (w 0x5921ddcaa102cb 0x90c18183091086 0xeec406883103fe 0xc0c01f871f06f6) (w 0x133423c83930d0a 0xd5c42488f5044a 0x22cc059836508fa 0xfa452582e482cb)) (q (w 0xd941ab884902ca 0x1c7c18d88a682cb 0xc540e682ec8613 0x154c04e80ed04b6) (w 0xa1c40d820f066a 0x1dac1bd83090eea 0x1c7c0b2877914f6 0x2cc01f812d0e72))) (q (q (w 0x3b6041877706ca 0x59661c886f0d81 0x1b7c04582ff02a9 0x1c7c39c81650c76) (w 0xdec243838d00c6 0x2cc01f80ed1166 0x2f544ee403f86ca 0x22c4cf816106be)) (q (w 0x3b607a8aa88167 0x1ac1c188030ad9 0x3dc030416580e6 0x83e077870281ef) (w 0x5a17fc93f00c1 0x5e30a85771332 0xc26240847f0625 0xd1a00bc0170ee9))))) (q (q (q (q (w 0xe3452e836d0612 0xc262e683ed1456 0x11fc1ab83131525 0x191c347821106da) (w 0x5c240830902ea 0x121409c80dd01b6 0xc441828a988613 0xc462e688bd11da)) (q (w 0x152423f8b570725 0xc440cc882d0cda 0x3fc31086250cae 0xc462e688bd0206) (w 0xfb418ac64702e9 0x11fc5ab856f0cd6 0x1734240854912f6 0xd7e1ab8a78868f))) (q (q (w 0xa3441343bb8872 0xd1c1dd83050f0e 0x22f41888073027a 0x40c07f85cd0902) (w 0xb4c030831101ba 0xb4e24081050ece 0xc461ab88031249 0xd1e2a4897b0add)) (q (w 0xc1414689610b05 0x32a1ddc5cd117a 0x10cc14780db028a 0x19b430f864308fe) (w 0xe0c1a383bb0cd2 0x1ac2e688bd0622 0x182c29841458902 0xb8e171806087a3)))) (q (q (q (w 0x27821eac22311d5 0x1ff413d88a102c6 0x92c1f4819282c7 0xf8c1c74421902e) (w 0x31c21d444783da 0x187c26e826f12ae 0x2d5c2c28383070a 0x25ec5cf83470402)) (q (w 0x1b424085cd0a92 0x1abc3c240c780ea 0x21144b1866f109a 0x7b45ab83e30a82) (w 0x1fec10084210c3e 0x12042e680c711b2 0x31e23f807500da 0x182137c31d00c1))) (q (q (w 0xae403042bd857a 0xaee15d80608573 0x182170c2e100c1 0xa640304297852e) (w 0x67e0cf80608533 0x1820d1c1a300c1 0xa9417641a5834a 0x69e15281a685db)) (q (w 0x35218ec32100c1 0x35c03040d5854a 0xc864da806081af 0x10221c2ca7100c1) (w 0x168c0304409854a 0x14e15280528843 0x8aa224c2a51685 0x25c4030422b854a)))))))) (q (q (q (q (q (q (w 0x113e4d98060854b 0x18218fc31f00c1 0x3ac03040f381e6 0x114e25e806081d7) (w 0x1820e2c1c500c1 0x10ac300406185fa 0xf141c642fd8b9a 0x4e2237c3c30857)) (q (w 0x170c43944bd9256 0x62c15944d78abe 0x13c630a899889cf 0x205a27ac5770f71) (w 0x2acc18289c10bde 0x117c51788490bd2 0x1aec4e383c503da 0x13d41ec83f310aa))) (q (q (w 0x1c2c3b585cd09e2 0x1ee424282d905ae 0x13c63c181770f7a 0x19b422f86bd0905) (w 0xad41f98305138e 0x90c1e489990932 0x1ef410b85cd101a 0x1c9c08081dd0ffa)) (q (w 0xc9449d87f90592 0x1ee430a8749090a 0xb9c38582e10516 0xad20eec4f10f22) (w 0x2adc2e6880d0a96 0xa2c3fc82c90202 0x1ea406d88290056 0x1ef414a82370606)))) (q (q (q (w 0x13c43c882e10636 0x7741a482e70e16 0x1ee43b582830c2a 0x13dc50e825089eb) (w 0xc9c2898a0b0f6a 0x8dc27a89ad0ff6 0x62401580db052a 0xc6c41487a90f7a)) (q (w 0x1d240ee83490606 0xa2c3dc82830c2a 0x1dac173870b05c2 0xbb20eec4f10f22) (w 0x7740eb84f10b86 0x1bba278c12d052b 0x4043f68be911c2 0xb34192832701fa))) (q (q (w 0xc6c14587491086 0x2c943d984090f72 0x6d44b48a430a26 0x1ed4174876b1102) (w 0x1fb2204c607001e 0x8ec5d444f5864e 0x1ef4174876b116e 0x22044b4828b0812)) (q (w 0x1ed40c7892b1616 0x25a4174876b001e 0xba43b5861b1102 0x78c440800f0f6a) (w 0x1f400787b5036a 0x102644082e90ed6 0xc9c15880dd1415 0xa2c421817b09ea))))) (q (q (q (q (w 0x13e608080fd036a 0x1ed40da84090599 0x1dac440828b001e 0x305a204c96905d2) (w 0x25ec5a3452f81ba 0x2bc42b5856305e2 0x17345ab880d0ff6 0x11641a284968a63)) (q (w 0x14e40ec87bc8ad7 0x3642af84590f66 0x76616c87910f52 0x2e0229cc60d14cd) (w 0x3042838505099a 0x1dac1be84c502f6 0x1fec173859f0a26 0x1b2402085cd135a))) (q (q (w 0x10a420585af0832 0x14e43de842f06c2 0xac0ec84a90ad6 0x1ea406c82ad0312) (w 0x1e4422c85c30516 0xb8c2af870b05b2 0x11ec1a141d98e16 0xb242cd89468a73)) (q (w 0x15b6550880c8ad7 0xc1c0ef821d0ff5 0x296c4a241df8316 0x2c6a10ec609130e) (w 0xb043cf45758022 0x1f24160c7350f7a 0x5dc51687908af7 0x16de09288ba8b47)))) (q (q (q (w 0x1c3446582d70ed9 0x1ca43c985b708a2 0x168e2bd85a30f62 0xb5c2ba88cb14f5) (w 0x8fc2d180110f3e 0x15aa11dc3290476 0x62c57a456b836a 0x170c43987b88aeb)) (q (w 0xa6e204829a8b47 0x1eea204c3b50a49 0x91c42145b78536 0x9842b782478486) (w 0x2c4c0c884088b8f 0x2e4a204c1fb105a 0x203c3cf45c984c2 0x17ce56187188bc3))) (q (q (w 0x106620c8417117d 0x2eda301c05d1045 0x3dc21741cf839e 0x182606d861e8c0f) (w 0x16ec1e9846d092d 0x105450a81150e9a 0x9fa08ac71f089a 0x113453a446d8bfa)) (q (w 0x3ec445846c8c1f 0x454381844d082a 0x109c1a98a5088db 0x1054308c44306ca) (w 0x2072236c46d089a 0x109c01a83530246 0x3b201ac4150b42 0xfec2118035149e)))))) (q (q (q (q (q (w 0x1ce413f87dd07b2 0xd606c844d082a 0x105401a80fb0c21 0x454381871f089a) (w 0x113420a842908da 0x28ac61386e6806b 0x1dd401a894506a6 0x113408a870308da)) (q (w 0x1fe41938b50806b 0x3ec4028887117a 0x18c033850305c6 0x89c1a98b2d11e2) (w 0x4e2076c3ed0b9a 0x21d41698a2b15b2 0xfb41a380ed0e06 0x173424b86150eea))) (q (q (w 0xd43b58a7b090a 0x125a076cc270dce 0x24cc55b41158c2a 0x1d9c1a185450bfe) (w 0x514188836b0f06 0xb4c09c807300d6 0x1dd41a38481090a 0x1dac53d85cd022a)) (q (w 0x83c06c83d9006a 0x83e20c8428822b 0x3b408a842f076e 0x59409d40ed892a) (w 0x231c2b8817507c6 0x198410d851d0c9a 0x15242a281c116a2 0x273c1c084810686)))) (q (q (q (w 0x114c5f54115820a 0x185407b82a504e2 0x1ce408a877505da 0x29ec18184850b86) (w 0x1dac3b383810ee2 0x3b422c8703006a 0x2a8411286b6822b 0xd5c464847f0902)) (q (w 0x12143b3811506da 0x29ec07684590e06 0x4ea08ac0350ed6 0xadc00b81450612) (w 0x28840b4416594f6 0x9fe45c814b01ea 0x9fc0b282d3002d 0x1dac53d84850f06))) (q (q (w 0x3b422c8703006a 0x1c7c18181150666 0xed4242896c802f 0x5c2f484610ff6) (w 0xd43b58a7b0b9a 0xd60238628802f 0x27c2076c1a30579 0x244c1764115802e)) (q (w 0x1dac20a85c3007e 0x1db438f812d022a 0x91c3004017802e 0x5c5318702807f) (w 0x1ff200bc1150ed6 0x112c0b685a701da 0x1b0409183770146 0xc84152803917be))))) (q (q (q (w 0x1c7c06b88b902be 0x105439c80f70e0a 0x5e00b81150ed6 0x2a7a08ac31b1871) (w 0x1dda0b2c8b508f2 0x2afa00bc0170106 0x26a40bc40838d32 0x5e213fc541068e)) (q (w 0x258a0bcc97b0472 0x4044e782cf0372 0x210c02487f88373 0x20e33580828473) (w 0x172c2c989010bed 0xb4e1128440854b 0x6ac2a084ed1419 0x210c30089fd0796))) (q (q (w 0x1f5419283350932 0x157c17682750e4e 0x444008874909e2 0x29b422682bf08ae) (w 0x17642e585a90b42 0x1f8a184c60d146e 0x1f64399874517a2 0x1d7c3dd810500a6)) (q (w 0x113430681110612 0x1c2a029ca6d08ae 0x26bc38b80110386 0x14e306811100a6) (w 0x5a184c04d04d9 0x28ac37c42e785ce 0x623 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1764713253186938012756388855562244),(4,9298240007362243960954),(5,16711868578),(6,220453289377796),(7,2040039),(8,16979533911),(10,119860593524869),(11,1376296),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(20,1459221260218761286),(24,436862909092601864),(26,1842011281465352196),(27,139103523110999),(30,14497235077),(31,549473243091083311),(41,1139534414674845749),(44,596759038545247553771170816135),(45,2068941968996903739531796521590790),(47,1126020317795803295),(48,137451504132148),(50,144128933447737351),(52,391835709717291015),(56,238713322386694149),(59,7674638255618497020039),(63,534853873785703163543575216273),(65,30830929201459865328386116),(72,972833048876195881),(73,8523251546600273862791),(74,112712559730836),(75,986375739501838468),(83,633898146196763204509475528854),(89,7933027780639453225093),(90,68725986787361),(97,247725470450524196),(99,4612194973017929228297),(102,53327991848977),(103,1085481873164083336),(104,4612185974616713781292),(105,391835709247488007),(106,100067571884085),(107,118208171499572),(112,797226205157925004),(113,8560329629548071542809),(114,140754468503700),(115,1116994974048518160),(117,103365100068916),(118,8449455560357066211380),(121,81922609283096),(123,1220660),(124,1139513522008613011),(132,391843407506776071),(134,80273342496881),(135,84122774044758),(136,17181712537),(137,33854018585804027250196524),(138,16979730565),(139,108314513014917),(140,16980517069),(141,9150409306713055330424),(143,1080982120351064196),(147,15905824828),(159,2213857015963320467462),(160,2535603291982183741980529763196974),(162,2535581001201429410583261841793028),(167,1139547611097473192),(168,140754468110405),(169,8043627195132495962252),(170,57430950030625308885000333),(171,8560320698772324827284),(176,125908510998661),(177,936853736726454417),(178,558499686349275144),(179,131957436039359),(183,37782141857665005685907481),(187,16980385975),(188,60480052142127),(189,30240126918697),(190,571993285661066193087746924678),(191,139104395993241),(195,1966243),(198,454889953663721497),(201,563012081197359145),(204,10773348923201055662084),(205,88255274414892394825711620),(207,125905424130100),(209,125905692565556),(210,125905155432500),(211,774711505958502453),(212,108313439240333),(220,18740600954530314533937159),(221,56628540227631),(222,60480052191239),(223,74357719601440902302318798),(224,10847144907794660253702),(225,17181712599),(226,8744788131264694026292),(231,74357830281905344559308935),(233,819750800968704134),(234,1035923583082487942),(236,68009973104784121855967256),(238,1013427571419430952),(239,562979093499682854),(243,309501634506904309066553769988),(244,14647106645077568585732),(245,558479892791279660),(246,68727664648261),(248,123157516836918),(252,68726255132717),(254,609139043400997663483308130470),(256,14610330262619115962409),(257,220455974060076),(259,7932924204995788923025),(260,139104395984992),(261,4501446954582133850135),(263,118761081897108),(264,1769943792292634630),(266,102266259734690),(270,1139543211977138364),(275,15101100185),(276,83572883357720),(277,584376917884746612275928170549),(280,61964385023746814304723057),(281,1153060608197116066),(284,34088551882759),(285,558512880690389039),(288,30239925592079),(290,1153060609002873020),(291,61026586763311),(292,4058562949632722518030),(293,309519165517929411003717992494),(296,633901471333126028036807303330),(298,74357793388417197140459718),(299,609139043437913678975182618783),(310,62127104729095),(311,12684992564),(312,1085464827848286356),(313,247727118711201797),(314,102266461036706),(319,62129319837743),(330,68009973244400110096007221),(331,12282388532),(332,12550823988),(333,16711860310),(334,4888635188480499354405059534512278),(335,12282224787),(337,3689754181594427990020),(338,1139514068072964164),(346,309521884936805635531355602950),(347,29138736037893),(348,12684795956),(349,11074183220),(350,846774597487591476),(352,1135030809477693494),(360,968374537145335967),(361,55529901105197),(362,67625804152854),(366,454896551404675113),(368,1384500),(369,1253428),(370,11954053171846933250118),(371,1253416),(374,1116992774421545013),(380,34156213048129349400985616),(382,4612118413475410706494),(383,15101255732),(384,8523368657781697798276),(388,62125024354311),(390,12685000866),(391,563017027187785773),(392,9150233644884560478233),(393,37783101282034165031223372),(394,215510721765392),(396,734116428223029268),(398,16980090932),(399,9335083923479846879284),(400,14430011444),(405,30238247649287),(406,55528894136325),(407,7932955736241568268447),(408,135255031472326),(411,860288145685758111),(412,8523220018653901873302),(415,896320790122905735),(419,67077793251375),(421,887298196832829572),(422,896305396087570564),(423,950348591616016516),(424,124804368744580),(427,8389238854),(428,59380406190085),(431,4612077870081768800300),(433,125358017388676),(440,495452589698260999),(446,108097937136992260),(447,131951194325124),(448,56630687752217),(450,10335977524),(457,224306412503116),(459,76171182117838041390915780),(461,1787976884513071108),(462,932334193106534532),(464,56630687752199),(465,986377388634980484),(466,279801652587390578101906882564),(467,119860593524899),(470,51132458631176),(477,37783101092859337825787910),(479,131956429430928),(483,62129655373895),(487,932341889620869256),(488,16980517037),(489,15436669071),(490,508963385963290661),(495,1837530776884428881),(499,508967237811183693),(503,508960090381033489),(504,33853465129440271045066768),(515,1071984270166769830),(516,110016861775403971802210345),(521,1751949738842415122),(524,14161658060),(526,1035947775090065607),(527,16980336787),(528,17181941812),(529,131956026753228),(533,5369356296),(545,118761685827734),(546,27203708975707365537128454),(547,563017031214538760),(548,9334737104521325355032),(551,14496718900),(553,1085494519158644788),(557,14698610836),(562,441403896880578610),(563,432396696753373211),(565,20272998840449095182809489202433343532),(567,647176),(571,558497487125069900),(593,213861857525859),(595,14497120277),(598,37782953708079925550268453),(603,10939588632),(604,14497275925),(606,14646962506250126950404),(619,1031390842704961553),(621,3800484196624749502471),(622,56629546967087),(623,68726255362056),(624,2140043014223769698320),(627,270245117720600596),(629,454893802491289620),(634,19042611039491840274481158),(636,31131869235639781557477399),(639,62129789829217),(642,32989308706842),(645,56631426015279),(646,62125561405457),(647,508950742452011053),(648,47832447131655),(652,1153025970024071330),(655,7382458423),(659,37480722248671019093557292),(663,238718270792998917),(664,68727060938860),(667,140754468577453),(668,563012083210969143),(669,9298240007367680368812),(670,38487470710809),(673,62129319985231),(684,594280740024647187356850438279),(685,131957436039342),(686,131407076245678),(689,8389492827),(690,432396697558720590),(693,463909248687333417),(694,37782990552020230328475692),(698,490921499461754888),(699,16175079632),(700,17181941979),(701,1134975282261442614),(705,247606143699950350403966803974),(706,563012083211083824),(707,16175079639),(709,3320801288466613714948),(710,508966138433347621),(721,72543998749500355939475473),(731,14362280022),(732,1787984033016807494),(736,139103322169497),(738,1787958190802116614),(739,4169324478868675223593),(740,508963388110790697),(744,104466155298958),(745,553995536496705612),(750,9298267022916855414939),(752,9297978736455073431572),(757,563000534513369133),(759,454892702577008665),(760,135804384592031),(761,9297843639466133823521),(765,2292159899516661791140634542882820),(766,132506252411025),(769,9076694405056833142919),(770,8302007724501015715990),(771,14497120308),(772,14646953499050939301892),(775,132506252402896),(780,213856219611140),(781,463901000940683289),(782,216055242866692),(783,218254266122244),(785,213858904293420),(786,222652312633348),(787,3318039),(788,224851335888900),(789,105015642619928),(790,55531847393350),(791,3252501),(793,3318037),(794,3186967),(795,3252503),(796,3173083187703512612868),(797,6973598930422750871688),(798,3350807),(799,30830818381368988665061396),(806,3318049),(807,3350817),(809,3219749),(810,3252517),(812,3350821),(813,16949604191293171962596845208933040134),(815,3252519),(817,3350823),(818,216057927548972),(820,217707194990636),(822,222105241501740),(823,224854020571180),(827,463926291520200745),(829,3350833),(830,3320801288470640820242),(832,6530877072654057218190),(836,56629412298759),(837,123616465476733266517180420),(840,3252549),(841,3318085),(843,3187015),(845,3252551),(846,3318087),(848,222657145061452),(849,3579073721550687010834),(850,217709342736460),(851,219908097597458),(852,118210251972755),(853,218259904036963),(854,309521885379608566890307633196),(855,224307217989731),(856,216060880781411),(857,222108194734179),(858,3285359),(860,3318109),(861,43985028849689),(862,3318111),(863,13429734148748914237484),(865,1026900988382969956),(866,1134987379439861884),(868,963850593599782998),(874,819735405523927094),(875,1035908187637710950),(877,684627416702812184),(878,1008886589873487968),(879,105016045355167),(882,105015575674934),(884,797226205157925006),(886,65286606431652692009328681),(890,4132561619852414517292),(895,16040583293),(898,1548340),(900,8707908163813708087502),(905,15369699461),(909,74357719601440902302277839),(912,16107348102),(914,86871217586308),(919,1026941126060900484),(923,64987511261043424504389657),(925,9335178533160573436052),(926,563000535184474158),(927,9445872508401712857236),(929,454900949786730537),(930,139104395477151),(931,463926290647785513),(935,454892702778163205),(936,563017031214661709),(937,463893304023654407),(939,463901001544704022),(940,47832446869511),(941,1153060606586691772),(942,463901001746030617),(944,4058747614811174461495),(946,14646962521644095184919),(948,18135842856281025699545094),(953,68725651234869),(957,4575067280097163911190),(958,1117012568181407864),(959,3726674699586888122404),(960,255033179546553311831286497284),(961,1499188),(962,549493036447866899),(964,68723033874452),(965,1139537163924217958),(966,1139533865389334624),(967,17593863929873),(972,62127776047141),(976,8560329707622524969126),(978,463918594938707993),(979,65894058146399393546289284),(980,32989040254996),(981,1139536064412590180),(982,1116972980930379896),(983,37783027504065619404734508),(987,250091091976681944363867111428),(993,558479892791304238),(997,74356870952051293712228360),(998,463918594066292761),(1002,139103321964720),(1006,15101255888),(1007,51132458410009),(1008,441397847553171506),(1013,283758665985802284),(1015,67077793439806),(1016,1153060607929049209),(1017,108099036849946628),(1018,16846094484),(1019,1824007332947394631),(1020,34088551882774),(1021,8389492796),(1022,105014904504479),(1023,60480052568134),(1024,432395048022818892),(1027,83566507917336),(1028,3624206360),(1029,56630687506451),(1030,8389509182),(1031,30240126828564),(1032,30240126607365),(1033,120409275228302),(1034,62129319575569),(1035,3320765255823988736044),(1036,4612140912229879193625),(1037,139104395575458),(1039,125358352932996),(1040,31131979875570177766735876),(1042,88859811125191751070040070),(1044,32989040255012),(1045,9076816018191838306482),(1046,68723436593188),(1047,2535578532576713813189424635822126),(1049,139103590449315),(1050,33539064520742),(1051,68725986926624),(1052,1085494519158989007),(1053,495452588020785190),(1055,137453652033695),(1056,56628540219439),(1057,34088551882790),(1059,454892702644117542),(1060,8389492828),(1061,103365704106129),(1062,486444289657053225),(1063,62128917282848),(1064,2040033),(1065,32989308690452),(1066,43985163067417),(1067,14647174208971610841094),(1068,508960088904769561),(1069,8892371100950639263949),(1070,104466155298966),(1071,14362591329),(1073,6241755206),(1075,118209782210714),(1076,62128917102660),(1077,309515537338333352333466976260),(1078,139104395706530),(1079,12617769107),(1080,8707709976289488437393),(1081,9150666050372171538449),(1084,22542136057876),(1085,391858252256043033),(1086,30238717452295),(1089,117661570228358),(1090,15089828494601804316697),(1091,30240126844950),(1092,1824010631885021260),(1093,14497234965),(1094,139102583545977),(1095,72543260843754245170823301),(1096,1044961022799282309),(1098,22542136057878),(1099,563017031214735452),(1100,1837518131426869265),(1101,138552827412577),(1102,671095724884533289),(1103,1085481871016599694),(1105,563000534983155732),(1106,103365704056965),(1107,846764150851944561),(1108,74356907868128910745346073),(1109,104464276111383),(1110,14094467093),(1111,945863677914292274),(1112,454892702174330905),(1114,53331481591816),(1115,562979093835259945),(1116,120409141010580),(1118,563017031214342189),(1120,436890946974662665),(1121,1044961022799282285),(1122,118761685811348),(1123,62129655119889),(1125,26391030841369),(1126,495452589698629654),(1127,62127104794641),(1129,103365704056977),(1130,1108005919353659590),(1132,37783101318059662709833774),(1133,15301247017),(1134,2068937015120757474300021983723524),(1135,9076838540037728886919),(1136,508929300297359377),(1137,4095641104608263618604),(1138,22542538678277),(1139,21442624430087),(1140,62129320009815),(1143,563012082606833700),(1144,62126970511368),(1145,62126970707985),(1146,8389361724),(1147,14497276057),(1148,135255031472278),(1150,9445872508951536099516),(1153,968317902564565013),(1154,67077793480751),(1155,8892371100950437871782),(1156,62129319985239),(1157,614090803484090946724596883473),(1158,454896551270432809),(1159,74356870952051294316265497),(1160,855780147139362961),(1161,968389381894627487),(1162,218254735982601),(1163,1040450275608510671),(1164,8855121781692070961176),(1165,633900866870184683978479624325),(1166,792725353370058887),(1167,15053106167432971141196),(1168,4612194980714644938793),(1169,56630687973398),(1171,62128917086216),(1172,102266460979345),(1173,1787959290313760772),(1174,139104060145843),(1177,47832917008403),(1178,2662693),(1179,62129185644621),(1180,139102919516319),(1181,34088551653395),(1182,4501460462632102674469),(1184,1819488887765319724),(1185,855771350442320007),(1186,15101255876),(1188,26391030824985),(1189,283753167957860360),(1190,4169419068205819101221),(1191,3691388975),(1192,62129655382095),(1193,3209994707843976339476),(1194,5192893617573409778599405383106694),(1195,302088200883787143912926838834),(1196,47832447107091),(1197,4132331908230315040784),(1198,62129655570512),(1199,16980590828),(1200,68727060865084),(1201,274751466596843564),(1202,118761014329477),(1203,98531217821735768159494153),(1204,2039860),(1205,309503447969474753250602401796),(1209,8892375605649576943782),(1210,68727060865116),(1211,9150611950002508800092),(1212,9150553421901131186296),(1213,8187682863),(1214,13355319304),(1215,4132331908230449299472),(1216,33851952311759398404145168),(1217,167681563672652),(1218,30830781591473526803578884),(1219,15101255813),(1220,2662705),(1221,56631425687559),(1222,59380540940324),(1223,6913015887),(1224,59380540940356),(1225,55531578957860),(1226,11732678730510846312494),(1227,901258132033129809413424119861),(1228,140753663434957),(1229,454917444944371744),(1230,1459221260285812740),(1231,14430011540),(1233,108312969494662),(1234,53330877554705),(1235,26391030702085),(1236,62127776063527),(1237,224306211176524),(1238,68723168157741),(1240,217709812596812),(1243,8389353532),(1244,7382483003),(1245,8892262985418564313228),(1246,549499634591744047),(1247,8892371093253319286929),(1248,33853944789827131569438764),(1250,8892375605650314944687),(1251,981902380337037398),(1252,558497487125069893),(1253,1139540459775164578),(1254,74961370777929633565278328),(1255,33539064520726),(1256,1117012568180719693),(1257,1153054008510218385),(1258,16980385945),(1259,936845489248256133),(1261,13221019656),(1263,27179884620),(1265,26575904844),(1266,1112515566226948150),(1267,563012082606932016),(1268,132503634845858),(1270,1108003719927218247),(1273,29140346839060),(1274,15089675365617135403014),(1275,112710277824657),(1276,112712559526033),(1277,6493970066010503446663),(1279,6510207044),(1280,125908578574484),(1281,68726255534157),(1282,7969556451925133008937),(1284,463924641380319239),(1285,2089231806845254059076751080964100),(1287,108309479432200),(1288,1153060609606951141),(1292,1153060607324881084),(1294,1085497268072390820),(1295,77380587593332631518183569),(1297,1108004270018969750),(1299,137998642552965),(1300,15101255828),(1301,62126970576913),(1302,16980386007),(1303,432396697558696012),(1305,68726054076466),(1307,17181942010),(1308,140753663434897),(1310,15101263953),(1312,129757943210147),(1313,17181941996),(1314,1040450275608092819),(1315,60477300727830),(1319,1108004270019068039),(1321,72846340682231216505757705),(1322,9076838533990616129671),(1323,1121528813467656361),(1324,9335137996365948010660),(1327,9076766473647597731975),(1328,14497235097),(1330,1076480171736342663),(1332,932349587141869703),(1333,138003206561927),(1334,16980386008),(1335,68727060881470),(1338,132506252411088),(1340,391854952915779628),(1342,3320756245875954925612),(1343,508963386433019926),(1345,1085480221950484616),(1346,136905372795095),(1347,11342733336),(1349,16711950551),(1350,55531914371117),(1351,1108005919353659542),(1352,118761350267033),(1353,1459221259547115524),(1354,1139543212245655740),(1355,7932955736241568268438),(1357,17248190604),(1358,224306613829708),(1360,3320765255824324354092),(1365,563017031214538822),(1366,16980517100),(1367,140754468577477),(1368,7969709596305851031687),(1369,563017029805056045),(1370,119305065381912),(1371,30829305680793252013326340),(1372,391858251249393671),(1373,125357547167876),(1374,454909196123938857),(1375,12027736550504988786756),(1376,76170812696472137985499161),(1379,131957302001805),(1380,1134986279256858705),(1381,7896134314485085364366),(1382,71939646596776409890603142),(1384,689131016330182710),(1385,596758434119235748101247860910),(1386,1117024657037074513),(1387,16845930644),(1389,247606143699950350403966746630),(1390,74357498236005668643004591),(1391,62129789739056),(1395,56628540252207),(1396,454892702778335252),(1397,31131795439656287464644612),(1399,252556090025577527100190015492),(1400,7584186447),(1401,33853944789819433645621292),(1403,391847256133115929),(1405,30225285519868054475153412),(1407,158880638222340),(1409,454892702644117512),(1410,30829600855720029130375172),(1411,74357461319992923332534415),(1413,463904850171043881),(1415,62129319977008),(1416,15101255749),(1417,68726724976693),(1418,22542538801157),(1420,463901001746030614),(1422,463901001410486280),(1423,454892702644117529),(1424,2089231806845364757556692634509333),(1425,123709488152726),(1429,222657547345936),(1431,3542036096222341898256),(1433,1842001386330562566),(1435,3542180229004751282192),(1436,4612194981816908029993),(1439,59847953106111429574983815),(1442,1044961022799651021),(1444,62129789599789),(1447,1783487578738401321),(1448,30829748429675369062522886),(1450,37783101318062962251612238),(1451,563017031214809165),(1452,114903528841233),(1453,123314603001751481291939888),(1454,37480722248671019093499948),(1455,279801652587444636142385905670),(1457,47833319546887),(1458,495452588557656105),(1462,441397847553171511),(1465,8388993063),(1466,1153060608935755924),(1467,360325355799781397),(1468,9298172442926566744188),(1469,9445818460806795624559),(1473,56826228920444157758062646),(1477,9334836216703308955793),(1480,105015642783906),(1482,9334836222201068511380),(1484,10847144930335655264275),(1487,67077793103919),(1488,140753663434959),(1490,6752292051881731285142),(1497,1116971880478351369),(1498,9150301217023463555192),(1499,74357830281905344559308966),(1500,9150598490336890331256),(1502,1139548160853319905),(1507,279805279438555332391464910852),(1508,74961001793504165426806904),(1509,1049453073729200270),(1511,1044962114592628775),(1512,62129319895062),(1514,120407194763404),(1516,136354475212887),(1519,125908712800453),(1520,558479892791279653),(1521,558480992504234021),(1523,7231853341407437701252),(1524,9445872480911237595281),(1525,9445579739237803376799),(1526,391843406902665236),(1530,727939574434689301093657149446),(1531,77380402887170325631746168),(1534,1153060609002422434),(1535,74961001721437225540026488),(1538,139104060399804),(1539,6752283039184717004942),(1543,26391030841351),(1545,508967235126427693),(1548,140752589545617),(1552,140754468757692),(1553,29139474219027),(1555,123709555335313),(1556,1769619),(1557,136904230830134),(1558,77380144830941916288123055),(1562,727939572700690847966047551493),(1564,12617654405),(1565,932349587141869713),(1568,16779010207)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2632563 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8aa1a1c2e9002d 0x16a42d585d717be 0xdc2948a95177a 0x1cca115c0530b6e) (w 0xba41bbc75f0e8a 0x1ff43ea422b8456 0xbb2220c3d10ebe 0xafc39984410506)) (q (w 0x872220c22b0b82 0x295c0a7421d8636 0xa520a7c22b0882 0x53c008817f043a) (w 0x14dc5f5414f8abe 0x176417689c704ea 0xc6c39385f50fe2 0xafc2e18011145a))) (q (q (w 0x53c0c380530c1a 0xdc13a8bf682ff 0x176450c84570f76 0x17e42fa875b0a66) (w 0x14dc0bf814f030e 0x108a0bfc31b0c1a 0x14c306817f0af2 0x275430681c3029e)) (q (w 0x53e170801680a7 0x10820bfc3cd0e35 0x2d92029c0530c1a 0xca401f418786d6) (w 0x2ce07a80b2807f 0x8761cf83990809 0x8ae0eb85c31215 0x9d635283f10b71)))) (q (q (q (w 0xd21cfc35713bd 0xd61c78387004a 0xfc607e81010c31 0x110619489ad1281) (w 0x115e02981770f21 0x5a236c04b0c71 0x12dc3aa419f833e 0x231c28a87be89db)) (q (w 0x2a82278c26509ae 0x10dc5af45038902 0x1a3444383dd133a 0x1430c896b0b8e) (w 0xa2c084818f0322 0x14de182840d081e 0xb422387f70715 0x30c1be866d00ea))) (q (q (w 0x4fc1828537101e 0x4242ca840f081a 0x1a8229bc28b116e 0xd9c1f1859f0b9e) (w 0xe2c1c788ef0d5e 0x1d4472802d036a 0x225c2b1877e8a8b 0x17342cf86af0a2a)) (q (w 0xe6c21d8923078a 0x19a4336866f0a8a 0x22dc40780c3105a 0x1aac51945458516) (w 0x16560c8828b0cd2 0x1fec58982ab12a5 0xdac3e08a1d0a26 0x16ae0c887bf0312))))) (q (q (q (q (w 0x2a4c0ed84f51085 0x41c30c81db8d1a 0x63c0c885ab0876 0xe6a083c28b0212) (w 0x16e60da875711ca 0x167c35785211099 0xd9c4d5843303da 0x19a42dc835f0b9a)) (q (w 0x203c061882d0cde 0x76a1afc28b116e 0x41c20786190b56 0x4241af818f0322) (w 0xbc44dc41078516 0xac42cd8a8c83b7 0xd8a1afcbe103d6 0x12a408a899f13f2))) (q (q (w 0x238437883030f1a 0xf2408945ab8322 0xf2611d8b9e8227 0x1fca2dcc51b12b9) (w 0x26422e0c2390056 0x1e422e3c52103da 0x1cc0a245f58022 0x183633b88da828b)) (q (w 0xdfc35d83d90c1d 0x1592307c353002e 0x2874289884908fe 0x1c1415e45658eaa) (w 0x159436188190c23 0x1aec1c580d90782 0xdfc3e6807d17da 0x6144d18353002e)))) (q (q (q (w 0x159636484850696 0x841ec8079071d 0x113430a85fd0926 0x2872249c37f06a6) (w 0x16ec272849d0ae6 0x1c0427684550c2a 0x268c1a8837f0926 0x1b5222ac34b0306)) (q (w 0x13b2249c17700a6 0x115427e84ef0c1e 0x1f7222ac34b06fe 0x1d0222ac455103e) (w 0xdc029875f05be 0x185405340378022 0x1d5427b80e3064a 0xdfc09683810256))) (q (q (w 0x29e36486d5041a 0x38e380845914e9 0x1c7407180a70ac9 0x1b141db83990daa) (w 0xd2c22a86c9006e 0x1c0201bc35d06fe 0x2fd43c140a785b2 0x1e941b389ab0cc6)) (q (w 0xafc053807d0a7a 0xdc16b801716c6 0xd7436183a906a6 0xde1a584550d92) (w 0x1b5c03c836b0711 0x29042b98acd09da 0xd2c0c1835306a2 0xd8c1ec84550d92)))))) (q (q (q (q (q (w 0xdfc1ff8021006e 0x13b43d286d6814f 0x38e27e84ef002e 0xd4c1bf8363014e) (w 0xdc22a86c90696 0xd4c071837e814f 0x1e843aa40e38696 0x1d0429e836506d6)) (q (w 0x60c1a980170aca 0x124c36280e30696 0x4ea095c4550d92 0x2a440684411656) (w 0x18c043853f020a 0xb840fa858f0daa 0x4b4095828305ae 0x12141a581831346))) (q (q (w 0x1b14071837f0c2a 0x38e22a86c90926 0x38c38084590939 0x29c1bf86150696) (w 0x2aba01bc03706c6 0x1d8c1bf83630c16 0x294c1c540a78696 0xd94010853d002e)) (q (w 0xd441bf84e9134a 0xd2c0c189a306a6 0x25fa071c0370dba 0x12ec41685ef044a) (w 0x26940c887431292 0x38c27b801711b6 0xd4c086837f0b76 0x1b7405386c30d92)))) (q (q (q (w 0x7cc06740a7806e 0x841b1881f06fe 0xdc36e8353134a 0x841428ad3002e) (w 0xd8c40f89a5072a 0x5c1a5820d06fe 0xdc36e89910a26 0x183436186d706a6)) (q (w 0x1b0c1a980a70dae 0xc0c06c815e814f 0x2a1c00b890d15d2 0x2b441458363077a) (w 0xd2c053870105c6 0x11ec36e40a78d86 0x29e0538037019f 0xe4c4ab80c50069))) (q (q (w 0x11cc2388487054e 0x11f428988490ff6 0x13b41718a1d0b9a 0xd62548701096e) (w 0x38c2dd847b0d91 0x1b74053837f09de 0x1a2431440e3806e 0xaf406d80dd122a)) (q (w 0x11c418183930d4a 0x11f442487fb08e6 0x1b5c0c2851301b2 0x1b74053803501c6) (w 0xd4c4d1834b006e 0x268c308412b86fe 0x265a0f9c34b030a 0x1b3c1c984710b9e))))) (q (q (q (q (w 0x7cc06d80dd0c52 0x1aec1b4836f07c2 0x290427e80170a7a 0xd407186d70256) (w 0xd4c086837f01b2 0x12a401b86dd1346 0x5a01ac34b014e 0x29041d784fd0d76)) (q (w 0xc1c42485130dea 0x12a4086837f1146 0x1b741a980a70696 0x123443c40e3806e) (w 0x12341c7412b8d76 0xa140fa8063027a 0x38c095801709fa 0x840c189a306fe))) (q (q (w 0xd4c053834b134a 0x7ca071c0370dba 0x259a071c0e301ee 0xe3c1c3847b0d36) (w 0x11cc23884870d4a 0x5c23e85131092 0x12dc2768a87143a 0xd4c1bf803501c6)) (q (w 0x1b74053834b1346 0x14a45564035806e 0xdfc01a8763006f 0x11da01ac0a70696) (w 0xfdc5bd40a788f2 0x172c1d383250c02 0xc6c51b893913a6 0x4b43058087143e)))) (q (q (q (w 0x1c7414181f5111a 0xba43d681810306 0x123a043c37f150e 0x266c4c780a7814e) (w 0x38e250817107d6 0xcec1d3809f1795 0x274c2eb857d05ae 0xc6c08c8a371486)) (q (w 0x843058213041a 0x21c27b86d701c6 0x20cc361837f150e 0x1b1424986dd006a) (w 0x394289889c810f 0x20cc36184211486 0x5c1bf860b006a 0x1c92043c6c5010e))) (q (q (w 0x1b141bf80870e8a 0x38e15080f8810f 0x216a02fc5db00bd 0x154c02c40e5872a) (w 0x3e601a832080b3 0x5e208cc6df02a9 0x63c002412b847a 0x28e0518558800b)) (q (w 0x136a0aac34504a1 0x177c00441798942 0x24637680908013 0x5a0f9c501002d) (w 0x9e400b420d84ee 0x8f613580168427 0x5a128c281002d 0x13f400b426b8506))))))) (q (q (q (q (q (q (w 0x9e6279801684ef 0x5a140c4f7002d 0xa1400b428385ae 0x2160428016850b) (w 0x5a040c081002d 0x72c00b41c7838e 0x7260e480168397 0x5a0cec19d002d)) (q (w 0x7bc00b41a18342 0x5e0fa801683df 0x7520e9c1d703a5 0x75c0d341d583ae) (w 0x7d60eb8508834f 0x222150c1d70a0d 0x75c176408983ae 0xa9e2af887283af))) (q (q (w 0x1c92115c55f0455 0x1fea16bc34d1226 0xb5a16fc3070aea 0x114454842e1869e) (w 0x221c45b84f90db6 0x6d4043834f006a 0x1b5c17086d50516 0x3e41bf827709de)) (q (w 0x8bc0d3832085c3 0xd41a88709098e 0xba6170839d0746 0x1b520cfc19f098d) (w 0xcee40782ed8506 0x6241a7842d01b2 0xd4401a819f098e 0x69a170c2e905c2)))) (q (q (q (w 0x8be26184c7045e 0x131a174c54d1379 0x22b4159434b84ee 0xe5611386dc869b) (w 0x19b411389df0db9 0x30c048882d0a42 0x21c01a8191135a 0x1144568828b05ce)) (q (w 0x13bc27640c38d92 0x30c36182e1045e 0x4b41a8803506fe 0x22ba061c6c905ce) (w 0x132428985e70b2e 0x30a1a6c34d0312 0xb8c01a839508f6 0x67e13b819e8187))) (q (q (w 0x2a121cac4fb045d 0x1b520f9c37f03e6 0x1b0c0c882db0c36 0x3c36b81f3072a) (w 0x1b6c1a8803506fe 0x12443541f38186 0x22c42f78b03105a 0x1b5a16dc07d0322)) (q (w 0xaac27781e11042 0xd341178307060a 0x225406d82db0d86 0xd41bf807d10f2) (w 0x21c038841506a2 0xbb21cac0c30db6 0x30c36d86a51256 0xe741ed842a873b))))) (q (q (q (q (w 0x4ec45a82ab136e 0x1b6c0438395027a 0x26c21d3c1970186 0x36c1558915136e) (w 0xede04380c30db6 0x3f436a831905ad 0x1b6c46080c30db6 0x30c36d81370186)) (q (w 0xe9c20a83b705af 0x166c2f184b48633 0x267a1d3c2b10566 0xd424783a701b2) (w 0xc6604388370632 0x36c48a839d0275 0x1a9406186db01ba 0xe7416b813c873b))) (q (q (w 0x20dc18c83db08f2 0x30c36d8087082a 0x60417042d7872a 0xe5416b86c30696) (w 0xb5e1a8803506fe 0x60c1a582d103ad 0x1b0c17081850302 0x7cc1a8803506fe)) (q (w 0x256a0c1c0c30e4a 0x1f40f281e103f2 0x21c0868191105a 0x30c36d82d702e2) (w 0x171c4ef41858306 0xc1433685cd16a2 0x221c3d4823f008a 0x4cc14186d50ff2)))) (q (q (q (w 0x614043833b032a 0x60c06186db05ae 0x91c220880c808b 0x24ac31283050cd2) (w 0x65c08080fd0f52 0x11409c833b032a 0x1b6c0438183030a 0x1160c282ed0186)) (q (w 0x40616b80b5010d 0x16ec4b987a709d1 0x27e43c086d70502 0xc0c18383051172) (w 0x1b5444381ab0202 0x37406d812f0506 0x1c940c2804501b2 0xdfc16b81710042))) (q (q (w 0x30c36d808706a2 0x1142c386dc808b 0x644141404586fe 0x4063d482b30daa) (w 0xc941998af70da9 0x11436480c30db6 0x97458f826a8307 0xdfc08083030692)) (q (w 0x4060c180c30db6 0x8bc0d3857f0991 0x13220c2c26b04fa 0xc0c1598189024e) (w 0x40436181850692 0x21c1a880350306 0x406392837f0c2a 0x49e1bf86151471)))))) (q (q (q (q (q (w 0x1eda0c1c57706fd 0xf641c6836708fe 0x49c01080790306 0x37402286c90d86) (w 0x30c36d810101b6 0x13242be84988043 0x10b41a78181098e 0xd41bf86150042)) (q (w 0x33c08080d906a2 0x25a4010c0450d92 0x1e0c36a40458f5a 0x406010814e819f) (w 0x33a07cc02101f1 0x166c41740cf8042 0xb2c240847f0486 0x21c0868a47059e))) (q (q (w 0x3e436487cd020a 0x43606186db0202 0x7b43fd82d312c5 0x632093c5cd0a42) (w 0xc9c0938a7903f2 0x404067810d0652 0x3e436480870042 0x21e36180c30db6)) (q (w 0x2f9a067c0210f05 0x36427784c70302 0x1b543e68bed0dae 0x1b24043819f019e) (w 0x30c36d802101f2 0xd61bf803506a2 0x1341b582b7156d 0x84c0ce8016810f)))) (q (q (q (w 0x33e04e816a8187 0x132a07cc60b0489 0x1e72080c52b06ba 0x38403b410d8506) (w 0x49e34a8a9280ef 0x1a9434a83dd0051 0x1cc03589150c52 0x2ec02780b68053)) (q (w 0x255c2198a92809f 0x1a94348807d0a5e 0xa7c03b8034816f 0x21ec269888682d7) (w 0x1aaa0c0c599020a 0x102c1b1859f0952 0x10a433483bd0072 0x60e181830502be))) (q (q (w 0x131428280c704f1 0x624233838f094a 0x20a428d85610e56 0x60c3fd88f512c2) (w 0xfc2a080090e5a 0x26b429c83530902 0x173422c822701de 0xa2c24287350e62)) (q (w 0x63602880b8830b 0x29e42cd83050569 0x242445e837116ae 0x202c2e684810a82) (w 0x67e37e87350e62 0x406e87690775 0x10342cf41a7860a 0x10e403e814483cb))))) (q (q (q (q (w 0x5162e68357088e 0x20b40d380b70331 0x22f40cf8a79051a 0x10c442f83130b9a) (w 0x1cd40a283930cb2 0x12042af86fd0022 0x232c14140b788fe 0x25ec5cf8723047e)) (q (w 0x173437e80b7007e 0x1c6205bc0110e6a 0x11ec39441458022 0x157c0088723030a) (w 0x2de05b82d9016e 0x20b4157802b0331 0x194c3328305051a 0x67e0bb8706830b))) (q (q (w 0xa3c575804915dd 0x644574832d0272 0x2152024c8b100fa 0x12d45778567009a) (w 0x22c403e859b15d6 0x98c02480dd01b6 0x5020f9c1911292 0x111c57881f98ac6)) (q (w 0x16ac3e485cd0a2a 0x12406c81f3121a 0x1f42f7894904c6 0x308a0f9c1910f8a) (w 0x12c09c424581b6 0x684448427d808e 0x23120d0c279094a 0xf4c0b642d786c2)))) (q (q (q (w 0x2c5431242e18886 0x2c2c4ac844109ea 0xb643c981b50742 0x1e343e482e305ce) (w 0xbb621882eb0f8e 0xc9c18289330569 0x167a18cc28b0b9a 0xc6433786af0a6e)) (q (w 0x41c28887c50902 0xa2c4d682ed025a 0x173416c8793007e 0xbac3e3878d0f92) (w 0xb8c25482e70862 0x18940cb8358820f 0xbb408387bf1732 0xfc334865f0cda))) (q (q (w 0xb643c989ad0b9a 0xbac3e3878d0f92 0x264c53c42ed8862 0x179417681910633) (w 0x1efc4d685cd007e 0x10c43c687c9020e 0xbac3e382d90f26 0xcee2908a7885db)) (q (w 0xcec176810905cd 0xa2c4d681070f7e 0x1e343e485cd007e 0x1e4c21882eb0f8e) (w 0x8e415a410785b2 0xc9c18284811266 0x1e4c2e6828b020e 0x10c43c687c905b2)))))))) (q (q (q (q (q (q (q (w 0x41e17182eb0f8e 0x9842c28243108d 0xbc016880e8487 0xbae29b8544805b) (w 0x203c3d483050009 0xbb61828852800b 0x146c41689f50725 0x1a441ad434b91b2)) (q (w 0xd2c352800116c6 0x1e821a5c5150a36 0x27ea1a7c1c904f2 0x202c48a43518102) (w 0x1ffc2858a7c86b3 0x173425088e30c02 0x148c0ca84b486c7 0xe760e38bb6872b))) (q (q (w 0x6d441d43a18502 0xede47e8a58874f 0x9dc29682130b21 0x1f6c3e6879e8427) (w 0x61e0c38710877b 0x7c00d80150069 0x8200dc3f3002b 0x7e00e80130032)) (q (w 0x154c0e3805912a9 0x287202cc4a50502 0x821edc19d0a5a 0x2842d485af1236) (w 0x73412d8b07014a 0x7c14f85190aa6 0x70c00fc3330b7a 0x16428c40218f3e)))) (q (q (q (w 0x674262405984d6 0x41c3d840a58a6a 0x73610d850e820f 0x108a12dc46308c9) (w 0x13c05c808f0136 0xfec1fa8422809f 0x27c00a404f809e 0x67e0cf87188137)) (q (w 0x249a037c06f11e1 0x4da211c02d1022 0x127c461442b8eca 0xbb41838afa88ab) (w 0x1002231c7a9101e 0x2ec1e782350772 0x41c3864401811a 0x108c1f48bc688cb))) (q (q (w 0x2040918b3e8927 0x9b224ec37b0396 0x2e6430f44b586da 0x6dc60744b78cbe) (w 0x75612981d4836f 0x20aa076c26f01d9 0x7d45e742538532 0x135c46588550ade)) (q (w 0x9be2e1826507da 0xc740d1853510e1 0x4c4328819a8347 0x50214cc8e507e2) (w 0x12ee1218515078e 0xa2c084837d0009 0x15e02b81d48987 0x7561e38a2f0bc9))))) (q (q (q (q (w 0xb321e3c2e30e0d 0x22da149c293017e 0x8942f244d78516 0x12f433444db8bd2) (w 0x13b60918a5e897b 0x13ce040808506fd 0x5401a808f06a1 0x6401a44f78166)) (q (w 0x124a009c01d0026 0x6649d88430472 0x221a00ec9150715 0x3d40b044f99256) (w 0x7ec4e08b1289f7 0x14065ef899e89fb 0x1ea2283c2830f3d 0x2e2284c80f17c2))) (q (q (w 0x182421540b98136 0x2e2287c87d04e6 0xfdc00a40b99506 0xa161428a830172) (w 0x1a7435784af157d 0x1984331859f0562 0x124c0e080c9017e 0xa2c2ea851f0a82)) (q (w 0x150400c44939352 0x151628f83270a57 0xbe2295c5ff0a55 0x1514295856f129e) (w 0x4c29a820685f3 0x14d60ed81ea8a57 0xfdc04f889f180d 0x2b7a2acc013024a)))) (q (q (q (w 0xac22b0c54904c2 0x27022b2c2af17c6 0x2c4c182890d08fa 0x11c423981fb051a) (w 0x15ce0d582d08acf 0x522bec98b0215 0x16242d48555168a 0x84434c45558b22)) (q (w 0x2ad4530457f86e6 0x105421887170b0b 0x16ae13c84c48b33 0x13cc01a803b0801) (w 0x2e2c0ae8351028e 0x2341068323040a 0xfec00a403b8026 0x22c022415d87ea))) (q (q (w 0x81627983cf009e 0x81405d808f0029 0x2a3a102c4f31772 0x1552106c41b0be2) (w 0xf5a191ca110a52 0x93c1df816d087a 0xd245f48015049a 0x8cc2fc83350a66)) (q (w 0x936009831b0af2 0x17e456381530e7d 0x2e009800a82a7 0x1112127c30709cd) (w 0x22a2200c36906de 0xfa420a8733049a 0x16fc07c87c70fc6 0xb440a940f98636)))))) (q (q (q (q (q (w 0x1be40738721123a 0x1f8c56388e102be 0x3e43e8819106ee 0x290c51b85ad0bb2) (w 0x2c38b831b0af2 0x229a073c00b03ae 0x21e40b886f91286 0x1f8c3998333024a)) (q (w 0x283c4cf40f98636 0x1f8c03e80f901b2 0x182c38b87c703ae 0xd22073c00b01ce) (w 0x8f439980f9866a 0x54e009831b0466 0x12cc23c847d1391 0x29543ec423d8942))) (q (q (w 0x1c843998415047a 0x1f442d0851302be 0x290c18d85df158e 0x54e0a98377146e) (w 0x8f639081610069 0x11f427689d108ed 0x13da1bbc41508f2 0x94401d87fd1876)) (q (w 0x4c18d886f1272 0xea4051877c8077 0x11f41bb84770b76 0x48c01d83bf08f2) (w 0x28e49c85df0f8e 0x1c8401a8117133d 0xc6c43780a3022f 0x1f1c0a9860b0e66)))) (q (q (q (w 0x54e2eb83228147 0x28a191c02f06b5 0x75a051c00b01ce 0x30ec3be40e7857e) (w 0xdde49c8333024a 0x51c43786df02d1 0xd21dfc013023a 0x10542dd8a550342)) (q (w 0xd2445287fc8837 0x1e7221ec01302aa 0x12244f182830a1e 0x143c352444588e6) (w 0x22c042863a88ef 0x562259c0131872 0x3a40a3886f0232 0xc5c42541198026))) (q (q (w 0x1f1c22287e682b3 0x11dc39b879c888b 0x122423e8733082a 0x11de2388473090e) (w 0x1054243c5bb14a9 0xcfe19f891289cf 0x4c1fe808f00ed 0x1f9c23b844480ef)) (q (w 0x2c3e387170146 0xc8c06e82b08147 0x23420143fd86b6 0x162411a8101079a) (w 0xc5c296819d0426 0x1e72109c27704d6 0x107211ac05302ee 0x16ec39989cd107e))))) (q (q (q (q (w 0x1c841ae8a4f14d6 0x105427d8429128a 0x25445174403889a 0x83420e44458a2a) (w 0x261c1808979139a 0x121423084450752 0x1f9c226849507b2 0x1ccc00987e3046a)) (q (w 0x113424a84030fa2 0x100c24a420d8146 0xcc54d43a9889a 0x8342c380a28067) (w 0x52051c0a31516 0x30144e585a915ba 0x83600985bb0bee 0x4b421884150b09))) (q (q (w 0x26a412440a38146 0x1be2120c3290482 0x45c091803b07de 0x1f8c051873310de) (w 0xf3a124c7c70636 0x5b44bc808b010a 0x1c5a045c251013e 0x47422542498492)) (q (w 0x11f45508a6e879f 0x16e44ae851d08f2 0x100e3ec87e315aa 0x10764bc81190069) (w 0x11de24e84458966 0x28c1f784f78df2 0x100c38b87330fc6 0x4343e382490fce)))) (q (q (q (w 0x1ccc00987450493 0x100e5d9813c87df 0x5440980990889 0x1dc222408b8116) (w 0x2341a8844480ef 0x1be403b808b0ffa 0x4c135842b02e2 0x1f6457383070cd2)) (q (w 0x1f1c12487a9060a 0xfbe1f787e70e2e 0x100a045c0770115 0x100e1f7871708ee) (w 0x1f1c201817109ed 0x19a21f7c3ef0e2e 0x278a201c305060e 0x21f430f848f07c2))) (q (q (w 0x26ec3be44458146 0x1b7c3fe88b9011a 0x5c437c80770116 0x36406e80db088a) (w 0x9ac3e3871707de 0x43439980130492 0x5ac1dc892c80ef 0xddc118808f05a2)) (q (w 0x26434080e70f3a 0x1be408a88a712f2 0xc6c42781710e66 0x1dc3e387170146) (w 0x2c4070408b8026 0x23d2047c0130d02 0xccc04783490606 0x1ccc37c81d7024a))))))) (q (q (q (q (q (q (w 0x1f9c30b884f02e2 0x1f8c03b80a30116 0x112045c7170f8e 0x49419980b3067e) (w 0x11620a829f0ab2 0x21e40b886f903ae 0x1c5c3e380770116 0x2cc20e40b18e66)) (q (w 0x1112070c9bf09ce 0x123a0b5c0db01ba 0x11437c42318146 0x5ac3ce823107d6) (w 0x8c64bf81e282d7 0x1be458c80e10fb1 0x384022879c81c3 0x5ac0b8812f0df2))) (q (q (w 0x1c5c05887c70e66 0xe32022c08b00ee 0xea44bb4077809a 0x1f9c05187e3008a) (w 0x2a5a045c045046a 0xf4c48985b300ae 0x5b419f817c80af 0x2c600982148147)) (q (w 0xc32070c0130ff9 0x4c494416b8026 0x85600983a282fb 0x2e42124c01313d1) (w 0x4c19b430d8026 0xcfe0098ba4866f 0x2ff214ec0130539 0x4c11943778026)))) (q (q (q (w 0xe8e0098b948467 0x2e2a1d4c0131035 0x4c43643b98026 0xfbe009874487a7) (w 0xc02103c013040d 0x4c13843018026 0x1fe009807e84e3 0x55220ec0130dd1)) (q (w 0x4c0b141558026 0x166009805882c7 0x112009c0130a31 0x5b2022c08b0b0e) (w 0x994587405780ae 0x11409685988117 0x99618288d8808b 0x1e4a222c2830f35))) (q (q (w 0x49402b44778506 0x78a247c33300af 0xb5a0d8c1b10256 0x2c02242d781ea) (w 0x277c1ef85b88017 0x11ec3dd404588f2 0x2f443ec43df8016 0x139e00587bb020a)) (q (w 0x59c2ad82591595 0x59e0bf81bf04aa 0x2c20bfc0d50bb9 0x5642ed80e1019e) (w 0x1df4202883f0296 0x11fc51740cf8932 0x1eec18883b102b3 0x2c3dd84810016))))) (q (q (q (q (w 0xfec20b80ce837f 0x1ccc60c849902ba 0x81404c8812819f 0xd143f1886f114e) (w 0x944067849102c6 0xf7c3e38733037e 0x101a067c7170fc6 0x8742028a650796)) (q (w 0x12542528397168a 0x58e3898c2906fe 0x105c41f85a102cd 0x58c1288205092a) (w 0x129413c837f0396 0x1ccc38984e71852 0x2c3f187c7046a 0x3a40a389f682c7))) (q (q (w 0x1cba074c2050efa 0x12cc61380e90732 0x1f1c39981bf04a2 0x1c5c06781630fc6) (w 0x2f62067c10d07be 0x3a600587bb046a 0x43624087df02b1 0xccc453811b1285)) (q (w 0x4343dd411b9872 0x1c5c06783df0016 0x3a607487e6819f 0x17a2086c4390271) (w 0x58e07485cd019e 0x10414581051049 0x684141837f0f3a 0x59e3ec800b0f76)))) (q (q (q (w 0x6fe13081ad1195 0xfb408dc11b0df1 0x9840df879d0ade 0x152432f886f02ce) (w 0x120453c86a50e66 0x1f4400587e30f76 0x12045508af682cf 0xc0c0b341bf860e)) (q (w 0x3a438b8307060a 0x1f8c067889702c6 0x33c3a880e90b9a 0x11fc07485cd0fc6) (w 0x25720b1c00b0f76 0x2b9c0df88d907c6 0x59e182848108fe 0xa0c13088150235))) (q (q (w 0x1fac3f7411b8e66 0x1e7408d81bf8b9a 0xc0c182830702ce 0x1c5c00587bb11ea) (w 0x1f8c07480cf02c6 0x3a625285aa819f 0x9e4272411b8a26 0x33a0b1c4a50392)) (q (w 0x289c62041678aee 0xfe43be809717aa 0x2ecc09c80d902ce 0x33c30a8ba10e2e) (w 0x8141ff8166840b 0x59e1ef87c7019e 0xa0413581a10879 0xccc42e8248840b)))))) (q (q (q (q (q (w 0x18544cc8bc8843b 0x1f1c06786151742 0x1e7419980fb07be 0x1eec38b8167020a) (w 0x87400940cf8016 0x1960b8806482cf 0x4e30a8c2d0025 0xa72067c0cf0e65)) (q (w 0x2ac27041c98392 0x12c42b485710a92 0xcf446940ab832a 0x92648883b8843b) (w 0x7aa10ec21d01c1 0x2b5c39d4255839a 0x9660af81a10072 0x57c437807f0351))) (q (q (w 0xd14302842917fe 0x89c07784970682 0x1f1c39980cf08b2 0xe454d407f87be) (w 0x11640788227092e 0x2ed41ef87c7019e 0xe603f80cf0e66 0x1fe2a0876114dd)) (q (w 0x1ea2067c3430071 0x11e423e814104ca 0x173457383e90b72 0x257434882e481e3) (w 0x16e423c89e30802 0xe2078c0f107d2 0x1da2132c00b0536 0x173423c88bd0802)))) (q (q (q (w 0xa6e1b783e90b92 0x30aa132c47b04c9 0x1ec400787c10f9a 0xe406782650016) (w 0x119423d85b6801f 0xe2005c00b001e 0x1bea005c00b10a2 0x3e0318079050a)) (q (w 0x1cb201cc1531421 0x10401a40cf87de 0x140420f823c82a7 0x71c274837506f6) (w 0x1cb42dd8279094a 0x14ea0e3c233049a 0x5fc26384c502ae 0x55e2dd8279094a))) (q (q (w 0x105415f81c70fb6 0x71c5ba87d2838f 0x2f456d41c781b2 0x15c420d80470432) (w 0xd4c289892710d2 0x8ce26384c50dfa 0xabc2e181c708b9 0x2c41481890516)) (q (w 0x1ef43fa8a36838f 0xabc0e384b901b2 0xfa417c41c78516 0x10b41a987d7134a) (w 0x56a126c41501b2 0x13142f685b501aa 0x9342dd8279094a 0x185c06c82bf0636))))) (q (q (q (q (w 0x35620a800b0b86 0x1ca4132c86f0835 0x185c06a87c10636 0xbe206ac00b0b86) (w 0xfa421683531456 0x36406a87cf0f7e 0x129411940d5882a 0x1c3438783e904f2)) (q (w 0xabc06a87150e22 0x35641481890516 0x1b242d281cb04ad 0x129461484290e4e) (w 0x1ed43d582790342 0x170c30b80d508ba 0x2c14582af01b2 0xa2c12682ae81ab))) (q (q (w 0x55e20a81568343 0xafc0ab81a10f81 0xabc06c88290312 0x170c22e85df0516) (w 0xca457d41578016 0x151400c89ad0397 0x55c119c7cf0f7e 0xa2c15788290056)) (q (w 0x1c3c08d87fa82af 0x245c0d0411b8e22 0x1ac2c141a1882a 0x6843dc8927135a) (w 0xabc06c842f06a6 0x105448b41a18516 0x2f7c0d087b10f82 0xabc06c842f08b6)))) (q (q (q (w 0x62408d81570516 0x8cc06a81c71052 0xac06a81c70236 0xa2c41482af0312) (w 0x2ae4205842881ab 0x1174166823f156e 0x354218810515ee 0x20a401585c30952)) (q (w 0xa2c15780db01b2 0x11ec3df41578016 0xb320d0c15701aa 0x24ac48a861f00ee) (w 0xfa400c83290cd2 0x1f9403bc28b0a8a 0x96455d815e838f 0x1f5c18d8233885a))) (q (q (w 0xac03b824d81b2 0xa2c15780db1052 0x96603b87b884af 0x11cc23886a30959) (w 0x20a414588f50ff6 0xa7412b81c6853b 0x36c0158259082a 0x20a40ca828b055e)) (q (w 0x71e0d0815708f6 0xc6c119c4150465 0x1f044b087c90f1a 0x55c0d081c70f8a) (w 0x2c14582af01b2 0x35408d814482af 0x55c00588290312 0x3042828b5081ab))))))))) (q (q (q (q (q (q (q (q (w 0x11c01f837d0526 0xd4c4938869054a 0x1c2c20a831b085a 0x6544b081450e32) (w 0x55c38a870d01aa 0x20a4157802b01b2 0x72a023c00b0516 0x6600c84230a8a)) (q (w 0x3060b6809d0161 0x106c37b811d01c6 0x2941a980e1134a 0x1cc413c84a5098e) (w 0x62400c87d70f72 0x35614582b1043e 0x3741f481cd00ed 0x994398407781b6))) (q (q (w 0x35403b87d70f72 0x6415840d58606 0x661f48077039a 0x35614580d50fca) (w 0xc071c6a70b3d 0x19a410184630d56 0x173401f89ad08f6 0x13454941578516)) (q (w 0x24ac48a82cd0343 0x71e33486910c3e 0xfc0ab80dd01b6 0x3544d685cd060a) (w 0x1f3a06ac28b08f6 0x6614580d50032 0x106c378811d0231 0x62426383531456)))) (q (q (q (w 0xa2c31f82b10f62 0x1f0425282790f8a 0x237c11e40d58e52 0x2941d1886f0a02) (w 0x16ec45c84a504f2 0x4661288348814b 0x16ec052817f02b5 0x14e20abc4a5082a)) (q (w 0x1e3457b87c90bfe 0x35406c81570f62 0x1f143e087bf0e52 0xc0c00582bf0032) (w 0x7fc0e088348033 0x19fc30e830b0cba 0x87c3bd83f101fa 0x5fe5a884f881ab))) (q (q (w 0x1734182803f0806 0xac43a7821f01aa 0x1bda06ac28b0656 0x8e403283250232) (w 0xfc201861f1256 0x93430b87e50b9a 0x36c03b87b9082a 0x170c23d80d501ba)) (q (w 0x2c00c84a90606 0x1de0bf866880cb 0x5d208cc2330f19 0x192c43e82cd0612) (w 0x100c10180771256 0x26b42e68305007e 0x36406e81190f92 0x1943e287c101aa))))) (q (q (q (q (w 0x2c14580190952 0x51455f40198606 0x13fc2a485470806 0x195428983530d2e) (w 0x66426284c70ca2 0x2c1f481cd0312 0x1c4438784a504f2 0x1c2c05286fc80cb)) (q (w 0x1c2a052c1450e32 0x55c06f859f081e 0x1bf4201862f0d56 0x36405285cd007e) (w 0xafc3878065101e 0x108c38883030516 0x196005870d0e2a 0x29614582470481))) (q (q (w 0x11cc2388af10d41 0xc144ba85150cda 0x11f411c84928233 0x7ac17889cf106a) (w 0x1940528119028a 0x1c5438683e9039a 0x6600580470032 0x282a023c87d00ed)) (q (w 0xfa42a285411692 0x36c414802b0376 0x1902032c28b055e 0x11e43fc81431256) (w 0xac2ea832705f6 0xa2c15780db1052 0x8f4091803a8287 0x57c4cf886f0352)))) (q (q (q (w 0x1f940abc7cf0636 0x282c10b89ad032a 0x1943dc87310286 0xabc01580d901b6) (w 0xe0414581bb1052 0xfa42a2825480cb 0x3c614581bb01e2 0x210c40684d5073d)) (q (w 0x1bdc1288349064a 0x10ac2ef81710c2e 0x170c334866d17c2 0xac403283030376) (w 0xc20bfc00b0516 0xec37b803180f2 0xc144e787e501f6 0x1cc41c087b902fe))) (q (q (w 0x278a01dc06501e2 0x6a6495817f916a 0x282c4e78131025e 0x6ec01d80dd01b6) (w 0x55a01dc0650516 0x1f94284898d01b2 0x7ec4d6821f044a 0x1ee4398803b042e)) (q (w 0xe0414581bb01e2 0x210456f403b80ca 0x88c2c64065848e 0xabc01580db1416) (w 0x1422078c28b1052 0x150428f828b0376 0x14541fe8a2a82af 0x1734298817516ae)))))) (q (q (q (q (q (w 0x19a4348842b02ae 0x150428f866d0c9a 0x19a42e2828b0376 0x147c0de828b0376) (w 0x86c60941578a82 0x147c0788157037b 0xec3e285410376 0x277a01dc0190516)) (q (w 0x7ac41481990a2e 0x195433685690846 0x147c1f48b490cd2 0x147c336866f008a) (w 0xfa42a080651692 0x6401d87150e1a 0xe3413e810a8033 0xa3c48a847b0272))) (q (q (w 0xee31b83e9055e 0x5c4032c26716b5 0x36c48a88b5124e 0x11e423e86a10076) (w 0x19b433786230ce2 0x99c2b8403b8cd2 0x2afc31c84b1019a 0x187434c867307d2)) (q (w 0x2c008850681e3 0xac07885828383 0x72e15780db055a 0x128c2cf84690825) (w 0x260a0ffc1990ca2 0x15c42cf826708d2 0x3341aa84b1095e 0x1ac493838d0096)))) (q (q (q (w 0xac06d81ff0396 0x175414682ad055e 0x11f423d83e90076 0x160c1f38392819b) (w 0x36c156802b0c52 0x12c45ae402b855e 0xab4015806b124e 0x11e423e85970b9a)) (q (w 0x3342a4834709fe 0x218c42740cd87d2 0x11e41c68393026a 0x1874314869906e6) (w 0xa0c3c841cb87d2 0x4ec119c9030447 0x72c035838d0096 0x165c06e88bd0382))) (q (q (w 0x1e6412282ad0566 0xfa40668b490a8e 0xdcc34b8650819b 0x29c03988630332) (w 0x72e1f4813d109e 0x1ce039802f124d 0x19d40b88065157d 0x196432a81cb0d2e)) (q (w 0x7fc0cc80070ca2 0x1cc2a3854907d2 0x19ec34f40078562 0x18b42b8837304ce) (w 0xfa43c780a70a2e 0x24f2032c5470a92 0x72e09c89270192 0x1a6c133894d157d))))) (q (q (q (q (w 0x24dc35086a50cf2 0x5c40e581330196 0x15241f480f100ca 0x19615880730a8e) (w 0x32e035827d0719 0xbd423c8065000d 0x7040f585d505e6 0xfa406580cd039a)) (q (w 0x1ab455f40078a92 0x100c34d847908f6 0x151c00385cd060a 0xfa406681cd0a92) (w 0x194434b8abe800f 0x19629381990766 0x1941f384b10105 0x11f42cb82b100e6))) (q (q (w 0x7040f5834708f2 0x76c27f83e9039a 0x20341a387ea80cb 0x76c03280838b9a) (w 0xfa406681cd000e 0x15c433a8266800f 0x22d41da8079122a 0x8cc1f4884f014e)) (q (w 0x36c1f481cd0382 0x151c2a480cd000e 0x11e4223881680cb 0x17341828403122a) (w 0x7342a4854700ca 0x1c06d83e9019a 0x1a5c1d98abe800f 0x19fc341847d13be)))) (q (q (q (w 0xfa40e681c10616 0x1c27f81db0106 0x11141f480cd039a 0x1ac1c640078032) (w 0x11e4015406586de 0x9fc01d828d08fa 0xfa403285411692 0x76c0df81ea8057)) (q (w 0x150413f8b490056 0x64003844507d2 0x1c00c8476800f 0x243a003c0191012) (w 0x170c0eb401987d2 0xee00580070057 0x20e03e8165109d 0xd94065c4151225))) (q (q (w 0x47c22540cd90b2 0x21641b28415022a 0x5c406686e30b7e 0x16cc04940cd8106) (w 0xa7c08a8035084e 0x1ed439386ef0666 0x170c00880cd08ba 0x5c403e892706a6)) (q (w 0xaba066c00b0106 0x5ac19c82891206 0x49404783490606 0x17cc44d833307d2) (w 0x33430b87350fb6 0x2c00385c30106 0x69c151403b8076 0xf1423c84bb102e))))))) (q (q (q (q (q (q (w 0xec2e68193088e 0x1f449383e910b2 0x225201dc0070ac2 0xa2c297807d0352) (w 0xae015800a8107 0x27fc025c04b0afd 0x3644cf83530a7a 0x443dc8879112a)) (q (w 0x14ac0fa40cd8016 0x7442d8892d09d2 0x21bc08b837b0126 0x1cc437b831b0666) (w 0x16ec01580cd02e2 0x170c3f280110f72 0xd32066c7d70016 0xd40f083610556))) (q (q (w 0x105431c804111ce 0x36c038807d0862 0x11ec3dc40f190f2 0x1f3c25280f1022f) (w 0x21e444a80db05b6 0xc0c05a411f80e2 0x45a05ac3330692 0x1bdc05a808f024a)) (q (w 0xafc14f811f02e2 0x177c30b87310056 0x170c01d87d7019a 0x243201dc00b000e) (w 0x205c293828d03b6 0x13fc5a483b308f2 0xfa42e489270a82 0x33642c836900fa)))) (q (q (q (w 0x16e43f582f10535 0x172442c875d14de 0xec06683e90326 0x123c39840cd800e) (w 0xccc2668056823f 0x45c3cd873102cb 0x1c01d80cd0eba 0x1aec1e0804a8077)) (q (w 0x3644cf83530a7a 0x4403e88790276 0x4e2066c00b0f1a 0x191402083f10422) (w 0x1ca40ba88a70c8e 0x45e378828b0a5e 0x14ac199892d0125 0x1ca4049c31b114e))) (q (q (w 0x45c3c981f30f7e 0x1e3413786f100fa 0x2c06687c50f82 0xec00387c90636) (w 0x13342478728819b 0x2c3ae878d0f26 0x1c01d87c9019a 0x39e2e180e6819b)) (q (w 0xa7c07841178016 0xb6c3df84a50e52 0x4ec038887901b6 0x3c63c987c100fa) (w 0x1abc1c982a903c9 0x1204034888515de 0xb6c08b80f10f62 0x1c443c813b01b6))))) (q (q (q (q (w 0x3c603e85cd088e 0x191c0b582370cc9 0xccc04781750692 0x1f142e688bd05da) (w 0xc5c10341a78de2 0x494199808f0692 0x45c3c984f10de2 0x782047c7c50016)) (q (w 0xaac34986250342 0x4963b985e90cda 0x2e7a047c08f0e51 0x2cba0d0c2611296) (w 0x3ec0d341a985da 0x4920d3c07d0272 0x69c06e80db02b2 0x23c3d88481016e))) (q (q (w 0x45c3c981f309e2 0x68422388bd01e2 0x2c03e87c50b9a 0x202c23f834a811f) (w 0x1ca402b87b10902 0x29bc3c98531064a 0x23c266875d0a82 0x177c2e686170342)) (q (w 0x1f401d87c5019a 0xee00580070b86 0xfa411580930dc1 0x1c01d870d0e2a) (w 0xa341af408f8016 0x1c3c0c88ae90566 0x1c6438a8561011e 0x23e003803b0e1a)))) (q (q (q (w 0xd4c43483651225 0x1c5404780d9133e 0x1bf401d870d082a 0x1c64224870b0056) (w 0x23e01d8711000e 0x2afc41685150645 0x1a4434d866d0282 0x278c4ef847908f6)) (q (w 0x24e2e683e9106e 0x1b844f3822b0e1d 0x1c541f4800b1232 0x5f41778664819b) (w 0x2a40b980b50c8e 0x24c066802b0dfa 0x173445e861708fa 0x15842e1808f0bbe))) (q (q (w 0x1c5400580070e1a 0x594385408f8076 0x1c34047802b08f6 0xec37e803b000e) (w 0xee3c587da800f 0xada047c4a705d9 0x16a05ac0030216 0xa2c31f810510fa)) (q (w 0x33657f817480b7 0x3c61b383dd10a9 0x103445e8aab1541 0x60443d82d50a86) (w 0x45e1b5810515ee 0x3ec09b88dd110d 0x1f6c05285bb11f2 0x113443e827314da)))))) (q (q (q (q (q (w 0x36c0358984814b 0x50615b81370276 0x28a20acc5bb13c9 0x3ec09b816581b2) (w 0xe1a0bec44d1446 0x5640be83651622 0x12c09e40a5814a 0x12e1ee83830282)) (q (w 0x1f720a0ca2d0a0d 0x296052817d87b2 0xc9c09a80ab101d 0xd941c382cb071a) (w 0x23e419887d301f6 0x16ec39a8a450836 0x11341458a6d0fb6 0x294003814102fa))) (q (q (w 0x115c3de40a5800e 0x29600380a50157 0x1c2e1817703ad 0x23520a0c0a50016) (w 0xf645bc885506ca 0x9bc37d844d0fba 0x2c3ed87bd0b76 0x2960a08007014a)) (q (w 0x9cc01f83bb00ed 0x5062e688bd10fa 0x4dc0bec0fb11f1 0x173451e83468303) (w 0x5644458180834f 0x60620a844d0282 0x5d20dfc965111d 0x1dc326802d00de)))) (q (q (q (w 0x26b4176832b0cda 0x2caa037c5cd007e 0x2adc220804d04da 0x36c09788870596) (w 0x173401f806f01ba 0x72e242806f8516 0x5d446783650661 0x736242866d0c9a)) (q (w 0xd4c0c28a2b0629 0x734182808f12c2 0x5642e688bd034e 0x113424281810396) (w 0xcac18380768303 0x50411141a78f52 0x1bc11141418302 0x1c24281810282))) (q (q (w 0x59443c406f814a 0x60617684bc8283 0xb2c0f381b309e9 0x60406d812f110e) (w 0x4e20c0c28b0a5e 0x5f420a807d1116 0x68445e818102b2 0x11340a0807d0b9a)) (q (w 0x506052806f000e 0x11d40f082a904b5 0x187c35c8a93009a 0x19a433686910d56) (w 0x22f409280db00fa 0x56606d807d088e 0xd4c29e804b0d75 0x2c4c0c485130992))))) (q (q (q (q (w 0x1ecc0ac84a5105a 0x21e409d80db05b6 0x12e3da807d00e2 0xad20bec8bd165d) (w 0x14f436483c50082 0x1294264835306c2 0x20b449081890f66 0x240be8305051a)) (q (w 0xa7c0d480d901b6 0x6043c8826f0e4e 0x173445e81a10096 0x50400587b500fa) (w 0x294003848500de 0xf741f185d28013 0xaca025c27f0792 0x594037c9f307aa))) (q (q (w 0x1802052c541037a 0xabc2cb828d0fd6 0x12c2a081570a6a 0x2940b2800b090a) (w 0x12e00480070156 0x1372037c1bd00dd 0x55c3f5827f0706 0x22f453782ed027a)) (q (w 0xa41c640a58b9a 0x2d5c40084010786 0x150429885150b9a 0x18e409d414181b6) (w 0x9fc26e836f0706 0x5044db83050fd6 0x29406e80db02ae 0x2962e688bd14de)))) (q (q (q (w 0x18d405ac0b50331 0xac432386450ca6 0xfb42cd836f02ea 0x1fac13f850b09ba) (w 0x173445e8a6f02ae 0x2942a085310a2a 0xdbc066417d85da 0x1fac13f84dd07da)) (q (w 0x36c0a089b7060a 0x2940ab817d01ba 0x29653785cd117a 0x1f7422183d912f9) (w 0x29402540cd889a 0x2960048007090a 0x2aa037c54100dd 0xbb43f541579452))) (q (q (w 0x504230812482fb 0x6840be80dd01b6 0x29bc3ae85cd117a 0x2940258b3900fa) (w 0x260048007090a 0x24008863f0a0d 0x30d430f404b8016 0x9bc32d40a58cbe)) (q (w 0x2fb4069813901fe 0xec025807d10f2 0x242188007090a 0x76c3f5404b8016) (w 0x164c15783c90c02 0x1504484806f0b36 0x1c242804b0702 0x1fea025c00b0012)))))))) (q (q (q (q (q (q (w 0x1be24088f516aa 0xd1c22388d903a9 0x17341f68079119e 0x23437288128283) (w 0x13cc04c8351009e 0x21bc3758251114e 0x1bc18181410506 0xbb4242848108fe)) (q (w 0x2dc005404f8c7e 0x1434465404f809e 0x19243348b4f02ea 0x34c09c80ff014a) (w 0x1f443c824f17da 0x13e1768485009e 0x29bc3c484dd0fd5 0x13c08b836b05da))) (q (q (w 0x12e00480070096 0xe3425a83e3166d 0x8ec09a8ab7010e 0x2bdc02d847f110e) (w 0x120406d80dd020a 0xe92027c5070016 0x2bdc288847f064e 0x16e24080db01ba)) (q (w 0x10ec54983031579 0x104081836d114e 0x36c06e8691014a 0x11fc100406f80fa) (w 0x2a4c357820a8207 0xa3457786950322 0x1a4442813b0baa 0x1bc32481750206)))) (q (q (q (w 0x1f402d826f0df6 0x120406d80dd009e 0x10c4005803b016e 0x1c02584850022) (w 0x49a027c00b0012 0xdc44668b330262 0x13c1b5854111d2 0x13e02580dd0012)) (q (w 0x16e15181e90d49 0x146c4824069888e 0x24541dd86a50cd2 0x1be2e688bd00d6) (w 0x1bc223831300d1 0x1be24085cd08fe 0x222414686b304b5 0x374092806902b2))) (q (q (w 0x68445e848101b6 0x2de2e6807d088e 0x111c05b851503f1 0x374037807d0342) (w 0x121424085cd01b6 0x24025804f000e 0xd5c014806880df 0x173424088e908fe)) (q (w 0x36c027806f06d6 0x26004804b01ba 0xa602981770f35 0x12e00480070fca) (w 0x51c027c4870069 0x167c19281690816 0x1d3c357884301f6 0x19bc5a88023056e))))) (q (q (q (q (w 0xcac01f873100ee 0x173417687d70516 0xc02011c445135a 0x10543ee8917037e) (w 0x1cc401180d9089a 0x24003804b0fae 0x12e0bd81808047 0x1a63f581131019)) (q (w 0x28c0f185b30ae5 0x8dc19986f704be 0x2ec019803480df 0x2340ae80990692) (w 0xcfc037816b04f6 0x52c0a38069046e 0x1f5c199886702da 0x1cc43cd80290fca))) (q (q (w 0x93c09c80fb0096 0x1f9403e82ed10f2 0x1c01181650052 0x18fc22240238012) (w 0x5d41f283888067 0x29e4326806f83da 0x239c1878441064e 0x21c55b82d500d6)) (q (w 0x41457b8887047e 0x443f284850516 0xcc06d80dd0016 0x8c3dc8007088a) (w 0x1b3c20440338012 0x14440b78b330ee6 0xd5c352409997da 0x29423f84810872)))) (q (q (q (w 0x1f4069813901fe 0x2c00887e50132 0xaa40d782b48147 0x12044a481e30556) (w 0x173406d807d12f6 0xed444486cc814b 0x4940348b130812 0x36c06e809900fa)) (q (w 0x29e205bc0a50b9a 0x2dc0c884df105a 0x29603e80a505be 0x443f284850146) (w 0x8c3dc80330016 0x332011c009000e 0x5d403c813901f6 0x19a4336842b0c9a))) (q (q (w 0xbb4242828b0376 0xce01487e50f12 0x1c3dc8165088a 0x2032051c0230012) (w 0x1e24471881709ba 0xdac240847f06ae 0x17ac1b140b785da 0x28bc02d859d0ee6)) (q (w 0xe4c06e83590d16 0x11fc1ab80b70d4a 0x16e405836b0902 0x121405180110fca) (w 0x2c0118009000e 0x2401480068147 0xcc08f879a8053 0x2dc3dc4033899a)))))) (q (w 0xce0b287e50066 0x1214019805b0f71 0x8c05180290fca 0x1c62004c0070012) (w 0xc02011c19f00a6 0x1c2268415007a 0x1bf4004870b0e22 0x298012)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,309511305987302251089151295506),(3,131956428963893),(4,131951596314649),(5,983093),(6,220453289377796),(7,623994625623959996607456550921),(8,16979533911),(9,72846340961486831948906672),(10,14631420108),(11,8560081975006121230376),(12,609131486839352852613479792665),(13,1085491219885859020),(14,1787967539536666642),(15,5192893615457531263271939228295221),(16,42540407629094350857332252095724044341),(17,123705259687960),(20,1080947480298438709),(21,100065759109161),(22,37936842579973),(24,53327991832593),(26,9798992004),(27,16980517093),(28,77380587593332633128796335),(29,1035945570361876582),(31,67073900716079),(34,15054367190723140051041),(35,16948833462204113462208488191880798212),(36,30527369432344319551021076),(37,309501634506917822614953205768),(39,8523364151433089925252),(43,8486470652292165263401),(44,9445818460258449211432),(45,4612149941971404103705),(47,120410953179295),(48,137451504132148),(50,56630217744391),(52,37783064393028724102381612),(55,713091246061679937388858843144),(56,238713322386694149),(57,508960086690045957),(59,16948833462204113462208488191410880516),(63,4612194981815968645175),(64,79723788034088),(65,3578916077418968252441),(66,79723788017704),(67,1764745439023238241396491630592018),(68,684622468900487209),(69,508963389251592209),(71,972885280040640565),(72,7969556449176353939497),(73,2535581005736524718768788301250592),(74,112712559730836),(75,986375739501838468),(76,37783064325473080357232665),(77,981896879624298639),(82,2535578529856409295052487394533397),(83,4575229423429523963936),(85,123709420437590),(88,12483674284),(89,968387180253814917),(90,397495997264963553526183194427341182017542),(91,563006584109047828),(92,72845824349043035328356488),(96,7010600512108992053393),(97,72846340952451042572828712),(99,4612194973017929228297),(101,118210789040287),(103,139104396034150),(104,4612185974616713781292),(106,252570295641913349577896042516),(107,118208171499572),(112,12819202207),(113,14757944752004022026258),(114,1085494519159013581),(115,684613667505217577),(116,1062976521021718568),(117,103365100068916),(118,1031422182813761588),(120,508954591950610457),(121,81922609283096),(123,1220660),(124,1153024870512451743),(128,1085495068914720932),(131,123159664861280),(132,391843407506776071),(134,391852201921904648),(135,84122774044758),(136,17181712537),(138,16979730565),(140,309519165702428367590812663852),(141,406090276678895526644539523096),(149,6912614447),(159,2213857015963320467462),(161,3578938598716579684377),(162,684615321202122776),(167,426024),(168,140754468110405),(169,9798975495),(170,9298244508218663141565),(171,123704991252566),(176,125908510998661),(177,9076870067985376010280),(179,77380144641764341377654934),(181,1548462),(188,463926289104052231),(189,30240126918697),(191,217709812121608),(193,294036700261193179211995393668769370193964),(194,118781573913544846685339688),(195,69518842933483376707182616),(198,7674638251220450525319),(201,563012081197359145),(205,88255274414892394825711620),(206,125905692565544),(208,549501280100622344),(209,9335083922380335226932),(210,125905155432500),(211,20771256383536552227191100363944132612),(216,56628003282952),(219,56628070391815),(220,18740600954530314533937159),(221,56628540227631),(224,558494186174062632),(225,17181712599),(226,8744788131264694026292),(227,2028384578034299047804909327106052),(228,596757225156310956347804008488),(231,74357830281905344559308935),(233,819750800901324841),(236,68009973104784121855967256),(238,1013427571419430952),(239,562979093499682854),(245,558479892791279660),(246,68727664648261),(247,11074084904),(248,123157516836918),(254,609139043400997663483308130470),(255,20272795989113541139236657543262650372),(257,220455974060076),(258,633901471333121484849392164904),(260,139104395984992),(262,626468995062089382146610790572),(263,118761081897108),(264,1769943792292634630),(265,9445818459158601900072),(266,120406322233476),(270,105014031974545),(275,15101100185),(276,83572883357720),(277,8449153783441662484497),(279,70126147164355527891656745),(280,277316099921608229407858753544),(282,139104865755256),(284,34088551882759),(286,1080989819079901318),(289,4612194980714175127593),(290,29139474259987),(292,9334908272647475462289),(293,309519165517929411003717992494),(295,562979093499682836),(297,9076816018191838306356),(298,4575301481022420893742),(309,16174686248),(312,132503030718612),(313,247727118711201797),(314,277328795487595776311523065872),(315,132506789388328),(320,132506789404712),(321,1499176),(322,8892312515667676954664),(329,30239120072723),(330,68009973244400110096007221),(331,12282388532),(332,247604632505741808273891450901),(334,309515538777346030968089518098),(335,12282224787),(336,1117024664621465641),(337,3689754181594427990020),(339,1117018609252900881),(347,29138736037893),(348,12684795956),(349,11074183220),(350,846774597487591476),(352,1135030809477693494),(360,968374537145335967),(361,55529901105197),(363,125908578656389),(365,309515537153829871254816047108),(366,454896551404675113),(367,562979093499682824),(368,8486475169636157743254),(369,1253428),(371,1253416),(372,67077122310191),(373,2535581003922766950882578583027736),(374,68723436593172),(382,4612118413475410706494),(383,15101255732),(390,12819292332),(391,563017027187785773),(396,30528808431512153143738404),(398,16980090932),(399,9335083923479846879284),(400,14430011444),(406,55528894136325),(407,7932955736241568268447),(411,105015642783903),(413,37782953708076625404739628),(421,20771479616322655758118899177258033170),(423,1040457421293019176),(427,8389238854),(433,37782732347149391365619756),(443,140754468872366),(446,108097937136992260),(448,56630687752217),(450,10335977524),(458,563005485335617581),(461,1787976884513071108),(462,74357830281905344559308840),(463,222659494027334),(464,9076883578784056729640),(467,495452588020785193),(468,16980517038),(470,51132458631176),(475,77380587593332633128894628),(476,1139506373907873937),(478,76170812957718852141391897),(479,14429708435),(483,100059182432280),(487,9076766473646993825939),(488,16980517037),(489,16980517054),(493,1085494519158644776),(503,16980517023),(510,97926681079911213450018841),(512,31133160611322576867893269),(513,1783494176009527342),(516,110016861775403971802210345),(524,14161658060),(526,97317450555534),(528,17181941812),(529,508960087898234885),(533,14646962521644095184916),(544,1819522973162725429),(545,118761685827734),(547,563017031214538760),(548,9334737104521325355032),(551,14496718900),(553,1085494519158644788),(554,1044961018638082147),(561,309515234996215998633901981700),(563,432396696753373211),(565,20272998840449095182809489202433343532),(566,3173159765939943784452),(567,647176),(571,123151745204264),(579,1040449725516734599),(590,8523364123394603802664),(598,37782953708079925550268453),(601,87420906283048),(603,119989651124386389173518340),(609,2535516618647980040922327681220612),(619,562980193548214313),(621,68727664771117),(622,56629546967087),(623,68726255362056),(629,454893802491289620),(630,9076766473647597805703),(637,15369691269),(638,309518863434048459936100737077),(639,62129789829217),(640,1031444175865364628),(641,3320805788220970688556),(642,32989308706842),(643,138546787041320),(644,4575053769298483200020),(655,7382458423),(663,238718270792998917),(664,68727060938860),(666,558506831027486764),(667,309519165185856479833627107352),(668,563012083210969143),(670,38487470710809),(686,131407076245678),(689,8389492827),(690,4575076286196907098132),(691,37783064370529967754616873),(693,463909248687333417),(694,37782990552020230328475692),(698,490921499461754888),(699,16175079632),(701,1134975282261442614),(702,84024144933895957916082194),(705,247606143699950350403966803974),(707,16175079639),(709,3320801288466613714948),(714,20771256442958580881072569323023048741),(721,72543998749500355939475473),(736,18740379584585983085174805),(744,104466155298958),(752,9297978736455073431572),(759,454892702577008665),(761,9297843639466133823521),(762,1139528365683712054),(765,2292159899516661791140634542882820),(769,9076694405056833142919),(770,8302007724501015715990),(771,14497120308),(780,213856219611140),(781,463901000940683289),(783,218254266122244),(785,213858904293420),(786,222652312633348),(787,3318039),(789,105015642619928),(791,3252501),(793,3318037),(796,3173083187703512612868),(798,3350807),(799,30830818381368988665061396),(806,3318049),(807,3350817),(810,3252517),(815,3252519),(818,216057927548972),(820,217707194990636),(822,222105241501740),(823,224854020571180),(830,3320801288470640820242),(841,3318085),(845,3252551),(848,222657145061452),(850,217709342736460),(851,219908097597458),(852,118210251972755),(853,218259904036963),(856,216060880781411),(858,3285359),(861,43985028849689),(862,3318111),(863,13429734148748914237484),(895,16040583293),(898,1548340),(926,563000535184474158),(931,463926290647785513),(935,454892702778163205),(937,463893304023654407),(940,47832446869511),(942,463901001746030617),(948,18135842856281025699545094),(953,68725651234869),(960,255033179546553311831286497284),(961,1499188),(962,549493036447866899),(964,68723033874452),(980,32989040254996),(981,1139536064412590180),(983,37783027504065619404734508),(993,558479892791304238),(997,74356870952051293712228360),(1008,441397847553171506),(1013,283758665985802284),(1017,108099036849946628),(1018,16846094484),(1020,34088551882774),(1021,8389492796),(1024,432395048022818892),(1027,83566507917336),(1028,3624206360),(1030,8389509182),(1031,30240126828564),(1033,120409275228302),(1035,3320765255823988736044),(1040,31131979875570177766735876),(1042,88859811125191751070040070),(1044,32989040255012),(1046,68723436593188),(1051,68725986926624),(1052,1085494519158989007),(1059,454892702644117542),(1060,8389492828),(1066,43985163067417),(1067,14647174208971610841094),(1068,508960088904769561),(1076,62128917102660),(1084,22542136057876),(1086,30238717452295),(1089,117661570228358),(1091,30240126844950),(1096,1044961022799282309),(1098,22542136057878),(1100,1837518131426869265),(1107,846764150851944561),(1109,104464276111383),(1112,454892702174330905),(1114,53331481591816),(1115,562979093835259945),(1116,120409141010580),(1118,563017031214342189),(1126,495452589698629654),(1133,15301247017),(1139,21442624430087),(1145,62126970707985),(1146,8389361724),(1147,14497276057),(1148,135255031472278),(1155,8892371100950437871782),(1158,454896551270432809),(1161,968389381894627487),(1162,218254735982601),(1167,15053106167432971141196),(1168,4612194980714644938793),(1171,62128917086216),(1173,1787959290313760772),(1178,2662693),(1180,139102919516319),(1181,34088551653395),(1186,15101255876),(1188,26391030824985),(1195,302088200883787143912926838834),(1199,16980590828),(1200,68727060865084),(1204,2039860),(1210,68727060865116),(1213,8187682863),(1215,4132331908230449299472),(1216,33851952311759398404145168),(1220,2662705),(1221,56631425687559),(1222,59380540940324),(1226,11732678730510846312494),(1228,140753663434957),(1229,454917444944371744),(1230,1459221260285812740),(1231,14430011540),(1235,26391030702085),(1238,68723168157741),(1243,8389353532),(1247,8892371093253319286929),(1248,33853944789827131569438764),(1250,8892375605650314944687),(1251,981902380337037398),(1255,33539064520726),(1257,1153054008510218385),(1259,936845489248256133),(1261,13221019656),(1263,27179884620),(1265,26575904844),(1270,1108003719927218247),(1273,29140346839060),(1276,112712559526033),(1280,125908578574484),(1281,68726255534157),(1282,7969556451925133008937),(1284,463924641380319239),(1285,2089231806845254059076751080964100),(1287,108309479432200),(1294,1085497268072390820),(1303,432396697558696012),(1308,140753663434897),(1319,1108004270019068039),(1322,9076838533990616129671),(1332,932349587141869703),(1335,68727060881470),(1340,391854952915779628),(1343,508963386433019926),(1350,55531914371117),(1353,1459221259547115524),(1358,224306613829708),(1360,3320765255824324354092),(1365,563017031214538822),(1368,7969709596305851031687),(1369,563017029805056045),(1375,12027736550504988786756),(1376,76170812696472137985499161),(1380,1134986279256858705),(1395,56628540252207),(1399,252556090025577527100190015492),(1401,33853944789819433645621292),(1403,391847256133115929),(1409,454892702644117512),(1410,30829600855720029130375172),(1413,463904850171043881),(1415,62129319977008),(1417,68726724976693),(1420,463901001746030614),(1422,463901001410486280),(1424,2089231806845364757556692634509333),(1425,123709488152726),(1433,1842001386330562566),(1435,3542180229004751282192),(1448,30829748429675369062522886),(1451,563017031214809165),(1452,114903528841233),(1457,47833319546887),(1458,495452588557656105),(1462,441397847553171511),(1465,8388993063),(1467,360325355799781397),(1468,9298172442926566744188),(1473,56826228920444157758062646),(1484,10847144930335655264275),(1488,140753663434959),(1519,125908712800453),(1526,391843406902665236),(1552,140754468757692),(1555,123709555335313),(1565,932349587141869713)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2632563 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x167c41284370715 0x1aac000802d004e 0x197c407828b08c6 0xb2a000c7a90806) (w 0x4196839b0bfe 0x14e43d4803f0806 0xa440385cd0516 0x2400380230e2a)) (q (w 0x20a40c4811a8067 0x1034223824a807b 0x1aac06f859f004a 0xf418284030c5e) (w 0x12140c2865d1732 0x1c5445e84810066 0x1734014803f0516 0xf600480070046))) (q (q (w 0x25d418282ab0631 0xcc01f803d12c2 0x1c01185cd117a 0x201c00487150052) (w 0x8c00340338012 0xb5c01a403d8012 0x11341708123023a 0xc9426680070dfa)) (q (w 0x14c428a870f14de 0x2438a870b0a82 0x14e019803d000f 0x5141b5807f1011) (w 0x2c00480330e2a 0x14dc2ca403380a6 0x5ec26b880f05da 0x103c23f895680a7)))) (q (q (q (w 0x146c0c785fb00ff 0x173414587fb1052 0x2ee15582ea8147 0x14c05d89210145) (w 0x68453c40538902 0x173445e80c7088e 0x2d8c03f837c8147 0x1c3c25284c906a6)) (q (w 0x6240c785130a36 0xbb44168b131242 0x17340518305051a 0x1c4401987150902) (w 0x2401484490e32 0x1e01e80070053 0x233426e80bf0695 0x2dc2a08a6f0a62))) (q (q (w 0x1c1b5848108fe 0x2438a8029007a 0x33c3ed40078066 0x1bec1f786e28013) (w 0x5c41f587ca8053 0x10542dd87ca8067 0x1f243de8ac90be6 0xe7201ec0790152)) (q (w 0x1c9c1d48c210b76 0xf41f7831b0c16 0xe8203fc0070502 0x16ec18d83771842) (w 0x2a630583ef0e4e 0x12cc05bc3bf0069 0x1ef439a80bb893a 0x2403f80290152))))) (q (q (q (q (w 0x70c0ee4009800e 0x24014c55f0c2a 0x11b41c54009800e 0x39400a407f8276) (w 0xe84058805f0153 0x18541928058819b 0x10c4005803b15ee 0x1740e4873480b3)) (q (w 0x58c1a785511106 0xf6c02c879f0b7a 0xec140847b0f92 0xd2202cc00b0862) (w 0x1854192826b02aa 0x11ec3e4879f15ee 0x2c218803b0502 0x1c00880590506))) (q (q (w 0x1f0a004c00b0012 0x2202cc12f139e 0xf44186405d8056 0x176003805d07a6) (w 0xdcc02080cb03a5 0x138c34d85530e6a 0xf041f086a5120e 0x14f435d845f06ca)) (q (w 0x13ec117835317be 0x1c41c84a509de 0x1ef43e487db0b76 0xb72065c00900ba) (w 0x1e7c2f0808300b2 0x1f458185ef0322 0x54c57740598012 0xb44144852f0166)))) (q (q (q (w 0xafc39a89bf053e 0x6440d5824500b2 0x1bec06587d31162 0x1f400387c9007a) (w 0x1743ed87bd0012 0x16615f82c0807b 0x1cd4041c33302cd 0xf402c802a8167)) (q (w 0x2ca01ec00900ba 0x9c4010405981f6 0x16409c80d90e6a 0x11ec3e4807d0c2a) (w 0x2c218803b057e 0xac25284ef138a 0xec0048011000e 0x166005803d0862))) (q (q (w 0x97439a86150041 0xafc02c87d31606 0x1c23d87c90056 0x4401d800900fa) (w 0x2601e84310016 0x11f42a784790ad9 0x36c0ff4021906e 0x17343d4882901ba)) (q (w 0x274a015c9ad0516 0x69a01dc21301c2 0x167c353800301b6 0xc1420182030d56) (w 0xfc4d6828b0056 0x84421540038b9a 0x8443e86d10da6 0xae2e6803f135a)))))) (q (q (q (q (q (w 0x3f409780d50539 0x1dc026839e807b 0x1fe444383270882 0xc015803d056e) (w 0x1e5c001c9ad007e 0xa01ec5cd0f82 0xf6c06640038b9a 0x1662dd8839094a)) (q (w 0xc9c290846105f9 0x11a02ecb130ee6 0xcb40d3404784e6 0xf0c54e88488167) (w 0xd5c1c6838b0956 0x1a9c443804d0b3e 0x37406d812f00ee 0x11c0ba80790166))) (q (q (w 0x19bc33282030c8e 0xf402c87bf00ba 0x173401f89ad0516 0x157c00187290f62) (w 0x12b2001c0070012 0x26dc06d80478cfa 0xbb44168b130ee6 0x13623e8305051a)) (q (w 0x17618385230ff5 0x18e405e84b30069 0xcb43758043093a 0x1e540188137027a) (w 0x10e3c8872300b2 0x278c30f80411705 0x10c06c80dd01b6 0x134034823702d6)))) (q (q (q (w 0x1643ca805d106e 0x10e3c8855f0e46 0x10c0b880bb0dd5 0xc3c887930e46) (w 0x24003855f007a 0x12c01540038506 0x1f416f87970057 0x1f416f802a807b)) (q (w 0x13ec24380b68057 0x20b40344043882a 0xb7c0c885ef009b 0x10c3ca407780fa) (w 0xac3c8872300ee 0x24003855f007a 0x10c3df402b8006 0x4ec39480db05b6))) (q (q (w 0x1e4c025887900e2 0xb7c01587c10f62 0xae001800900fa 0x17344bd8b7303c5) (w 0x12e2b38772807b 0x1f401e82df00d2 0x6242898a1c80e3 0x1a43df882d1626)) (q (w 0x1f401e82df00ee 0x1c62af80710f82 0xac0038009057e 0x1c2c380038006) (w 0x157c14a800a8057 0xc0158077800e 0x163c37f80128007 0x276c26540138c2a))))) (q (q (q (q (w 0x30c0ce852d00c6 0x1934035806e8057 0x239c04384811542 0x11fc44384410c4a) (w 0x2bdc01f80dd01b6 0x18e31f89ad020a 0x240f885cd08f6 0x1734031406b8006)) (q (w 0xbb40344063890a 0x25c00a406f8f12 0x8141ff83f307f2 0xa042ef80d90026) (w 0xe32043c26b0c2a 0xf643758079021a 0x9ac04380131472 0x1e5c39182810c2a))) (q (q (w 0x24003806b00c6 0x1c2031c2830006 0x1ba035c55f0132 0x26403e803d014a) (w 0x24031806b090a 0xe003855f0006 0x1572004c0790065 0x16242c883cd0072)) (q (w 0x278a019c2770a52 0x187c4f140398856 0x9cc4cd803901b6 0xe614584a11412) (w 0x24ec23c858b16d9 0x14242b282af065a 0xd04060403d8516 0x3ec0d5803b0056)))) (q (q (q (w 0xb2418186fb09aa 0xc4177851f0596 0x6ec2848565055e 0x9dc1f780030516) (w 0xfac057402b800e 0x204c007403b80f2 0xec37d809d02fe 0x18e0b5887d0c3e)) (q (w 0x5409d809f1155 0xec45c86fb001e 0x88408080e100c6 0x160c0c482170432) (w 0x9dc25483ef1052 0x5fa01dc28b10fa 0xec18188b9001e 0x3641f7887d0c3e))) (q (q (w 0xd2007c0db01ba 0x5c04080850d52 0x22e40f78284802f 0x5c0c488290606) (w 0x1fe444383250356 0x36400785f3025e 0xfbc13582770056 0x2a34414400f800e)) (q (w 0x1fe41938a0b032a 0xf406e80db025e 0x6ec25080391412 0x3c3e940178516) (w 0xc00b800707de 0x3c1f787bc801f 0xfbc3e4400f800e 0x1caa007c007001e))))))) (q (q (q (q (q (q (w 0x182c1358033002e 0x1c00787350e52 0x141a007c003099a 0xa0c391401787de) (w 0xeda00bc007002e 0x3c00b402b84ee 0x3c0148006801f 0x5e1828142801f)) (q (w 0xd8a014c28b1641 0x280c2cf80398822 0xadc3c084630942 0x6ec4d685cd0052) (w 0x2bcc424403b8516 0x1d3c1c783e1091a 0xec4958133005a 0x6ec33480290856))) (q (q (w 0x5e00b89ad0516 0x1a8401ecaf30ac5 0xe2c1c7836907ca 0x4cc0ba802d0e9e) (w 0xec326842b1256 0x6ec176866d0cd2 0x119a01dc9ad0516 0x147c28283b50a96)) (q (w 0xa41828b130ee6 0x6ec4d680170076 0x19405a40178516 0x277c42483e10a42) (w 0x189c32a880d0f5e 0xbb433686690fd6 0x26c2e840298f12 0x131429680b100be)))) (q (q (q (w 0xc943ca82770202 0xba4406849f0942 0x62401482370a9a 0xc437587230b9a) (w 0x24542be81388053 0xba433686690c4e 0xee12282b10b36 0xec14180290f21)) (q (w 0x1c2af80170b9a 0x3c001878905da 0x18941b7839e8053 0x7b45bb403b8cda) (w 0x100202fc3e1106e 0x153440684dd08f2 0x13f2031c5cd00be 0x2c4c3b98471008e))) (q (q (w 0x72023c28d105a 0x11c420086a50546 0x37423e805d1566 0xec2e6805f01b6) (w 0x37423e8063008e 0x762e6805f01b6 0x157c001800f0052 0x157c00b8477000e)) (q (w 0x3e003800f0006 0x1c007858700ed 0xdbc0bc8a92801f 0x19a43498625122a) (w 0xa61b78a92802f 0x19b201dc6930c4a 0x443e44017802e 0x11ec02d81c0808f))))) (q (q (q (q (w 0x17d43cf405d8702 0xc02e800e80bf 0x4ac4f981ea801f 0x14bc4a482b3051a) (w 0x133c3f0405d831e 0xabc0c5853503d6 0x18e414782450192 0x6c43ae813900ba)) (q (w 0x203202ec36f00fa 0x25fc3f581e309aa 0x1d7402e82ed049e 0xc6018807d0362) (w 0x18e0c589f31291 0xc4032c48b10a9 0x166c4c5403190f2 0x78a035c769055e))) (q (q (w 0x193c2688175015a 0x267423486950b3e 0xa3417b852f1002 0x21e429a81eb0a96) (w 0x6c403580310092 0x1f409c80630eba 0x17429e88550756 0x120c1c8803c80bb)) (q (w 0x1fac30086bd0a96 0x17418285cd0cda 0x6c4024803100d6 0x18c03e81390eba) (w 0x3c00180070abe 0xff44c482688063 0x1fc1f581b702f2 0x22d414680a70c72)))) (q (q (q (w 0x1f40d88895002e 0x8c200bc47d0eba 0x134c071403d9042 0x34339826903c6) (w 0x1754146836f0422 0x37406d81b1007a 0x5c0b8806500fa 0x3606d80dd003a)) (q (w 0x208433688b10075 0x5e06d80dd00fa 0x3642bd81570411 0x363ae855f001a) (w 0x1b3430c86930051 0x1dcc48684090d96 0x5c146800d060a 0x6c406d80dd0abe))) (q (q (w 0x13544ca400d80fa 0x1a5434385971526 0x86c5998211055a 0x25243a981e1131a) (w 0x340fd818b0aea 0x1f40d8875d01ba 0x3c00180070062 0x16c2bb8046801b)) (q (w 0xdac42a83d908f6 0xc007800d0016 0xfbc37e4003800e 0x1c0018719001b) (w 0xe3c1aa89de801f 0x11f455f401787d6 0x187c064859f095e 0xfac00b8067104a)))))) (q (q (q (q (q (w 0x1c3c010832d02e6 0x197c34d864d0db2 0x100c336866f00b2 0xbb42e6803f0dfa) (w 0x1ea4145855f001e 0x1c2c1418707101e 0x7600180070e22 0x74014c5870e19)) (q (w 0x7600380030e16 0x743d4821f101d 0x7600182830e0e 0x16ec25283a10751) (w 0x37c5a882928063 0x5cc00b802500ce 0x18cc32686d90042 0x11aa01dc66d0cde))) (q (q (w 0x147c3b9830508e6 0x164387803b064e 0xa2c00e855f0dfa 0x1c1c00785cd007e) (w 0x1c388870b0506 0x1c38580290006 0x54416940298006 0xc438781951052)) (q (w 0x1c1c4d687190c16 0xa400382830006 0x364001870b0e22 0x137c281401d803a) (w 0x11fc25b87590472 0xbb400081970cd2 0x62e6803f101e 0x12b42588433070d)))) (q (q (q (w 0x3a42c8870f07b2 0x20a43fd81890a26 0x1c388828111ea 0x7400184490e32) (w 0x25400d40298516 0xd2407080131172 0x1c3430a80290606 0x1bf400080d908f6)) (q (w 0x112438c87110502 0xc00e800704d6 0x20244d680031012 0xc00e84490e32) (w 0xe3c1f089de8003 0x6e01680270027 0x280c2cf80390c49 0x6c23184a11412))) (q (q (w 0xa2c40782ed0cda 0x4a00dc5cd15ce 0xe7a009c02d004a 0xa4c062859f09a6) (w 0x37a00ec28b0b9a 0x19b4318801d0026 0xb2a009cae70406 0xa2c193882d0b82)) (q (w 0xc00d8013003b 0x161c00340138002 0x1c2c009801b8e1a 0x201a009c00f0006) (w 0xaa009c0130006 0x6240ca870f0636 0x96003860b0006 0x894019898d0e1d))))) (q (q (q (q (w 0x426680071052 0x9440480130006 0x9ac00987190c16 0xe52012c0070006) (w 0x26b440440278942 0x4c00180250053 0x1204068856c8027 0x9623f836b06ae)) (q (w 0x400981451012 0x51401480030016 0x6009800b0006 0xc38880430df9) (w 0x5cc03d80168027 0x19b432386d10042 0x644416817b0cca 0x25ec5b98846802f))) (q (q (w 0x5c03480218b9a 0x4c3878191105a 0x3c00080070abe 0x39c00040138006) (w 0x4c00d40298016 0x15c37e40138006 0xa4383862b099a 0xc38580130002)) (q (w 0x18ac19786fc8027 0x77c38382890356 0x4c00784d7116e 0x3e00080030e16) (w 0x9c409080f50069 0x271414f801f0106 0x10c438784a509de 0x1c30a800f0006)))) (q (q (q (w 0x644010804c8027 0x1bf401487070026 0x51423d870d0e22 0x157c000800f0016) (w 0x2c12009c003000e 0x77c147806d00ea 0xc3c0fb82df09ae 0x3c0a285cd0026)) (q (w 0x4e001800b0002 0x13f403d81b1102d 0xd8a00dc35704ea 0x11ec00d8191105a) (w 0xdac23f848106ae 0x11ec03d82748037 0xd5c00d802705be 0x4c1b5847f0902))) (q (q (w 0xc000800f028a 0x600580070abe 0xd2001c0ab0f61 0x10545ef816109da) (w 0x3e0088002800f 0x462009c473123d 0x173445e89210486 0x7e17380008037)) (q (w 0xee2010c6150221 0x9e00086ef01de 0x422888f70001 0x273c11c87f28053) (w 0xb742758255064e 0x7c0bd8001025a 0x1c9c00887348057 0x1ee2018c0290016)))))))) (q (q (q (q (q (q (q (w 0x11ec3de803107de 0x43c12440338052 0x9c3778335022a 0xac07787ab0b46) (w 0x108c1f4855f0002 0xc423d87bd0066 0x17c005801f0052 0x2f7a013c00b0052)) (q (w 0x1f4c05e8361042a 0x229c18182dd027e 0x23cc37d8ab1184e 0x4b4077822706a6) (w 0xa2c084800108b2 0xc401087e5003e 0xc0078001020e 0x17c013800b0052))) (q (q (w 0xe3a007c00b0052 0x212429286bf075e 0x271a013c46f0026 0x22e44fc80b907ee) (w 0x5cc41b89de8057 0x1934365802700f6 0x12c33686230cde 0x9e00f8001025a)) (q (w 0x193402281730125 0x4096866d0cde 0x4b400e82ec8063 0x1d1c00b401d8002) (w 0x135c000812d004e 0xc200bc01f02f6 0x11f41f487b30456 0x5ec00e80170036)))) (q (q (q (w 0xa4005801f09ae 0x84000401788f6 0xc9430287268037 0x106458c8b0b01f6) (w 0x280411384290306 0x1ee40ec8a050f66 0x4b40bd85cd0036 0x41c22c84d70516)) (q (w 0x2c00f80ef002e 0x25fa00dc0290002 0x269c237838f1132 0x130c206802d00ea) (w 0x1aac3c2859f000a 0xa2c00e86690cde 0x135c01285cd02f6 0x16000812d003e))) (q (q (w 0x644048882d0675 0x41c22c84d7000a 0x5ec0008029002e 0x14a002c01b003e) (w 0x7c26b812d004a 0x6c00b80050002 0x11ec0834005801e 0xa400287910002)) (q (w 0x1e6c0008021002f 0x309c107401b800a 0xbb404780d906ba 0x1bac051800108b2) (w 0x11645028795054e 0x143c8801b002e 0xa42e18001001e 0x2002c00b003e))))) (q (q (q (q (w 0x52000c00505b2 0xb8a002c8b913f2 0x4129400b8002 0x56000814e801f) (w 0x24164832712fd 0x3dc15e85a70512 0x6c40da84150e0a 0x2c7430d82190312)) (q (w 0x1f2200bc00100fa 0x5e2af80170b0e 0x1c1437d80f70009 0x420a80090e6a) (w 0x6e17f87c88013 0x1f6c2dd88390012 0x2c3de8719002e 0x71a00bc001002a))) (q (q (w 0x1f2430d826300e6 0xca4221844d1582 0x3ec07e82c306ca 0x29fc28f8b65074e) (w 0x763f284cd0a82 0x3e44eb81d303f9 0x35c243841d006a 0x185c39a8705013e)) (q (w 0x10542e184850012 0x6c00085bb057e 0x1f6c25282a70df6 0x12a400b87e5003a) (w 0x2c3de87190b86 0x1e7a004c001002a 0x2600080090f06 0x438282710691)))) (q (q (q (w 0x1f2406c8615002f 0x1cd423d8bed01c2 0x1e7c0a783bd08a6 0x2c38c80090f06) (w 0x10740c6401b8002 0x8745bc809f1876 0x1c1445c8005114e 0x1cd423d87c90002)) (q (w 0x1e7c0a78bed01b2 0xa9c37d80010f06 0x240a7801b0fca 0x400587190b86) (w 0xaf42d380068013 0x3ac49c80f70642 0xd84027401b8002 0x48c61d401d882a))) (q (q (w 0x3dc06b823d000a 0x35c01a401f8002 0x10541b089130c06 0x414b83370b7e) (w 0x414b831f0642 0x112c2d085f68043 0x13fc07d83650a26 0x1c442a08a7f16ca)) (q (w 0x3418d8715082a 0x1bf41e7801c804b 0x10541a9886906ca 0x9419080278b76) (w 0x36000800d0e2a 0x1c1c37e82290041 0x540048001001a 0x8c386400d8016)))))) (q (q (q (q (q (w 0x22006c00b001a 0x249c3984021806e 0x4190801b06a6 0x1f430d81890037) (w 0xd4c19040238636 0x43eb8025924e 0x8b4260820c8053 0x57c00d835d097e)) (q (w 0xa400080f70642 0x6e03e831b0046 0x1e0c1908a0f0f35 0x8403e801b0002) (w 0x3600a800d0012 0xa9c378801f0e51 0xc7421087c50682 0x6e00085c305fe))) (q (q (w 0x7429e811d13d9 0x8e2dd841506a6 0x3400a801b0011 0xd4c303400d8042) (w 0x117403e89270037 0x843dc84850b86 0x44006870b002a 0xc000800b0012)) (q (w 0xe0048011001a 0x400189690fcd 0x430584208013 0x460008782801b) (w 0x1ccc0d180e1003d 0x2c3c045825d0df2 0x8d43e3831b0fb2 0x2400a800d0fc6)))) (q (q (q (w 0x1a006c0010006 0x3dc19080d71272 0x2400685bb0e66 0x44b480010006) (w 0x257c0e2842e8013 0x407b831d0852 0x117400080f70fea 0xc00587e7046a)) (q (w 0x44b440038012 0xbfc3e040038006 0xd405080b08013 0x3840d2806102da) (w 0x112c07682bd0b42 0xb241b280fb0512 0x3dc20a856b059e 0x40da80d70e0a))) (q (q (w 0xd421f8a688017 0x13ec00384290a02 0x35c20a83250642 0x1e00080f71172) (w 0x2c38888390151 0x3dc38288b9000e 0x1c2c37e800105c6 0x1c32006c00105c6)) (q (w 0xb3423c80fb1646 0xd941e2859b1542 0x2d945ab84d90a3a 0x6d453785410a62) (w 0x3cc4cf401f8b9a 0x42dd841514aa 0x7c38880270dfa 0x7409440218006))))) (q (q (q (q (w 0x251422788f9149e 0x16ec010870d089a 0x3438a801f0e22 0xafc001870b082a) (w 0x15aa006c00105c6 0x1c440c3836b0bfe 0x185407b8016803b 0x2d6437040178002)) (q (w 0x10b451c849906a6 0x7e5d089990832 0x131c2c084250935 0xae415d8349143a) (w 0x11ec3868615003e 0x129422984ef01c2 0x3417186fd003a 0x150429c401d8002))) (q (q (w 0x43828004803f 0xb2c21a8956800b 0x11fc2e6824b0522 0x10e44e780c68043) (w 0x146c55584470ff6 0x120400f85cd0042 0x92a00fc5390a92 0xc9c063844708fe)) (q (w 0x120429c8549003e 0x3400e871508f6 0x1734254801505c6 0x2242006c0010006) (w 0x2a00ec001034a 0x2e0008705000e 0x1b4435a86b101c5 0x1734237880d0a9e)))) (q (q (q (w 0xb140da81ad003f 0x4ec05f8299058e 0x86000807d10f2 0x2c740d882191301) (w 0x9e03e81b50c36 0x14fc01a805507ad 0xc06b8007101a 0x275c05c87b50002)) (q (w 0x1445c809f07ee 0x1bcc07b8705050e 0x840b880270e5a 0x1e00084a90006) (w 0x1ec43e0800b0e51 0x66c49a835a8017 0x2b435d802f03da 0x6d430d8b1d004e))) (q (q (w 0x9e00085cd00fa 0x2c01382ff0f69 0x12a40018021000e 0xb1400f40078002) (w 0x2fc14c81ad058e 0xc25488790276 0x400384cd00fa 0x2c40e780348017)) (q (w 0x14040ad800f029a 0x7422980f70e0a 0x16ec41c84a509de 0x1440b6400f8002) (w 0x14015809f0112 0x38407b8705050e 0x5c400787270dde 0x13bc00e8453025a))))))) (q (q (q (q (q (w 0x5a00ec001094a 0x3c3d8872701c2 0x2c0008453003a 0x9c0104007800e) (w 0x8c190400b8fae 0x1ee400580010e62 0x1e00184a9000e 0x4003807d0049)) (q (w 0x14c422a84d88017 0x6d430d85410312 0x3c0058008801f 0x1ed40008003000e) (w 0xc2af82a1001e 0x260068015000e 0x1cf40dc885713c5 0x64c244800111ea))) (q (q (w 0x11bc00c83e910b2 0x1f42e684470342 0x1ca4011899e8017 0x2c00080f705fe) (w 0xc00384150b76 0x117400d400b899a 0x1f40968485124e 0x155c058400f8002)) (q (w 0x5241bc808d07ae 0x229c0af83f5013e 0x3dc3828005070a 0x1ec439380058002) (w 0x2400586ef001e 0x3400a8007054e 0x28bc0f683ac800f 0x1aea005c73d0013)))) (q (q (q (w 0x136c4e083af03da 0x24007c5cd1092 0x1f4237847b0013 0xc23f85cd0952) (w 0x111c23d8b36802f 0x120403e82a70276 0x542e6847f002e 0xc0068007020a)) (q (w 0x4400083c7000f 0xd4020810a801b 0xc00984fb0c7a 0x43c8872301ae) (w 0x11bc23c800e8027 0x2fc009400f80fa 0x1f42378879112a 0x4e00184a9001e))) (q (q (w 0xd4c009848d0d75 0x1e44254800f133e 0x9400080f70006 0x1e4c00a807d0f22) (w 0x11ec0008007001a 0x1e42007c0070f26 0x1c007800105fe 0x173403e80088027)) (q (w 0x1214254848108fe 0x29ba004c55f0006 0x42e6847f0016 0x1e5c00287228017) (w 0x12142e681a10016 0xa9c37580f100fa 0x3c00a80090f36 0x1c0018013001a))))) (w 0xe00089690022 0xc00a800111b5 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h15 h28 h33 h36 h44 h47 h52 h53 h58 h59 h63 h64 h78 h80 h92 h96 h100 h106 h110 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2632563 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1053 21),(R Z2058 u100 100),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨Z173,(R u96 Z1225 96),(R u63 (R u47 Z2399 47) 63),Z3601⟩,⟨Z520,Z1496,Z2691,Z3921⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1819 36),Z2901,Z4041⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1082 21),(R u106 Z2145 106),Z3322⟩,⟨Z343,(R u121 Z1280 121),(R u57 Z2490 57),Z3661⟩,⟨Z555,(R u78 Z1545 78),Z2770,(R Z3964 u15 15)⟩,⟨Z925,(R u101 Z1896 101),(R u121 Z2935 121),Z4084⟩⟩,⟨⟨Z88,(R u21 Z1141 21),(R Z2217 u111 111),Z3445⟩,⟨(R u1 Z411 1),Z1352,Z2586,Z3765⟩,⟨(R Z613 u80 80),(R u96 (R u92 Z1639 92) 96),(R u63 Z2811 63),Z3986⟩,⟨Z959,(R u37 Z1959 37),(R Z3050 u127 127),Z4134⟩⟩,⟨⟨Z139,Z1189,(R u47 (R u37 Z2278 37) 47),Z3505⟩,⟨(R (R Z484 u14 14) u42 42),(R u96 (R u92 Z1431 92) 96),Z2639,Z3895⟩,⟨Z761,(R u106 Z1758 106),Z2862,Z4013⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u36 Z2022 36),Z3166,Z4159⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),(R u85 Z1062 85),(R Z2063 u100 100),Z3304⟩,⟨(R Z191 u100 100),Z1235,(R u47 Z2439 47),Z3612⟩,⟨Z532,(R (R Z1521 u14 14) u32 32),(R Z2699 u100 100),Z3927⟩,⟨Z883,(R (R (R u36 Z1840 36) u44 44) u164 164),Z2907,Z4046⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1106 85),(R (R (R u106 Z2166 106) u110 110) u122 122),Z3327⟩,⟨Z353,Z1296,Z2541,Z3668⟩,⟨Z559,(R u63 Z1571 63),Z2790,(R Z3972 u15 15)⟩,⟨Z932,Z1905,(R u121 Z2939 121),Z4094⟩⟩,⟨⟨(R u1 Z102 1),(R Z1154 u151 151),(R Z2221 u111 111),Z3471⟩,⟨(R u1 Z421 1),(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2592 u122 122),Z3774⟩,⟨(R u78 Z647 78),(R u96 (R Z1656 u80 80) 96),(R u63 Z2815 63),Z3998⟩,⟨Z971,(R u47 (R u37 Z1972 37) 47),(R Z3099 u122 122),Z4139⟩⟩,⟨⟨Z149,(R Z1206 u32 32),(R u47 (R u37 Z2287 37) 47),Z3521⟩,⟨(R u106 (R u78 Z492 78) 106),(R u96 (R u92 Z1438 92) 96),Z2644,Z3901⟩,⟨(R (R Z773 u80 80) u111 111),(R u36 Z1771 36),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4021⟩,⟨(R u92 Z1020 92),(R u36 Z2028 36),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u92 Z1020 92)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1068 85),(R u57 Z2083 57),(R u96 Z3308 96)⟩,⟨(R u78 Z290 78),(R u57 Z1248 57),Z2478,Z3635⟩,⟨Z543,(R u78 Z1536 78),(R u101 (R u85 Z2746 85) 101),Z3933⟩,⟨Z898,(R u37 Z1875 37),Z2911,Z4055⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1111 85),Z2170,Z3417⟩,⟨Z382,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2560,Z3701⟩,⟨Z567,(R u96 Z1584 96),Z2794,(R Z3977 u15 15)⟩,⟨Z943,(R u37 Z1910 37),(R u121 Z2943 121),Z4124⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1166 85),(R u106 Z2253 106),Z3488⟩,⟨(R u65 Z440 65),Z1393,Z2607,Z3820⟩,⟨Z660,(R u101 (R u65 Z1704 65) 101),Z2838,Z4002⟩,⟨Z982,(R u101 Z1996 101),(R u57 Z3112 57),Z4145⟩⟩,⟨⟨Z155,(R u96 Z1217 96),Z2332,Z3545⟩,⟨(R u106 Z500 106),(R u21 Z1449 21),Z2675,Z3909⟩,⟨Z795,Z1785,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4027⟩,⟨(R u92 Z1033 92),Z2035,(R (R Z3205 u110 110) u122 122),(R u92 Z1033 92)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1077 21),(R u121 (R u106 Z2100 106) 121),Z3317⟩,⟨Z331,(R u121 Z1268 121),(R (R (R Z2485 u80 80) u110 110) u111 111),Z3644⟩,⟨Z548,(R u96 Z1541 96),Z2766,Z3938⟩,⟨Z906,(R u101 Z1891 101),(R u57 Z2926 57),Z4060⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1130 21),(R u47 Z2188 47),Z3427⟩,⟨(R Z404 u80 80),(R u92 Z1326 92),(R (R Z2566 u58 58) u178 178),Z3747⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1596,Z2802,Z3982⟩,⟨Z953,(R u101 Z1934 101),(R u121 Z3028 121),Z4129⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1171 85),(R u106 Z2262 106),Z3496⟩,⟨Z459,(R u96 (R u92 Z1426 92) 96),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3825⟩,⟨(R (R (R u78 Z719 78) u80 80) u110 110),(R u36 Z1728 36),(R Z2854 u127 127),Z4008⟩,⟨Z990,Z2011,(R u121 Z3138 121),Z4151⟩⟩,⟨⟨(R u36 Z159 36),Z1221,(R u63 (R u47 Z2385 47) 63),Z3550⟩,⟨(R u106 Z505 106),(R u21 Z1458 21),Z2682,Z3915⟩,⟨(R u21 (R u1 Z836 1) 21),Z1810,Z2895,Z4032⟩,⟨(R u21 Z1045 21),Z2051,(R (R Z3210 u110 110) u122 122),(R u21 Z1045 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R (R u21 (R Z1059 u5 5) 21) u53 53),(R Z2059 u100 100),Z3301⟩,⟨Z178,(R u96 Z1226 96),(R u47 (R Z2404 u15 15) 47),Z3603⟩,⟨Z521,Z1500,(R Z2696 u100 100),Z3922⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1825 36),Z2902,Z4042⟩⟩,⟨⟨Z35,(R u21 Z1083 21),(R u106 Z2152 106),Z3323⟩,⟨Z344,Z1282,(R (R Z2511 u33 33) u53 53),Z3663⟩,⟨Z556,(R u78 Z1546 78),Z2771,(R Z3965 u15 15)⟩,⟨Z927,(R u101 Z1898 101),(R u121 Z2936 121),Z4086⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1142 21),(R Z2218 u111 111),Z3447⟩,⟨(R u1 Z414 1),Z1353,(R Z2588 u122 122),Z3767⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u96 (R u92 Z1643 92) 96),Z2812,Z3990⟩,⟨Z962,(R u47 (R u37 Z1960 37) 47),Z3052,Z4136⟩⟩,⟨⟨Z141,Z1195,(R u37 Z2281 37),Z3506⟩,⟨(R u78 Z486 78),(R u96 (R u92 Z1432 92) 96),Z2641,(R Z3897 u15 15)⟩,⟨Z764,(R Z1761 u100 100),Z2863,Z4014⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u36 Z2023 36),Z3178,Z4162⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u85 Z1064 85),Z2064,(R u96 Z3305 96)⟩,⟨(R u78 Z284 78),(R u57 Z1239 57),(R u47 Z2444 47),Z3613⟩,⟨(R Z538 u15 15),(R (R Z1524 u14 14) u32 32),(R u101 (R u85 Z2736 85) 101),Z3930⟩,⟨Z894,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2908,Z4047⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1107 85),(R (R u106 Z2167 106) u122 122),Z3328⟩,⟨Z370,Z1305,Z2547,Z3670⟩,⟨Z562,(R (R Z1574 u15 15) u32 32),Z2791,(R Z3973 u15 15)⟩,⟨Z936,(R u37 Z1906 37),(R u121 Z2940 121),Z4096⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1156 85),(R Z2222 u111 111),Z3472⟩,⟨(R Z429 u137 137),(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2593 u122 122),Z3810⟩,⟨(R u78 Z648 78),(R u101 (R u65 Z1692 65) 101),(R u63 Z2823 63),Z3999⟩,⟨Z972,(R u101 Z1985 101),Z3105,Z4141⟩⟩,⟨⟨(R u36 Z150 36),(R u96 Z1213 96),(R u47 (R u37 Z2291 37) 47),Z3522⟩,⟨(R u106 Z495 106),(R u96 (R u92 Z1439 92) 96),Z2645,Z3902⟩,⟨(R (R Z774 u80 80) u111 111),(R u36 Z1773 36),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4024⟩,⟨Z1022,(R u36 Z2029 36),(R (R (R Z3184 u58 58) u64 64) u190 190),Z1022⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1069 85),(R (R Z2086 u33 33) u42 42),(R u96 Z3309 96)⟩,⟨(R u78 Z291 78),(R u57 Z1251 57),(R (R Z2482 u110 110) u111 111),Z3639⟩,⟨Z544,(R u96 (R u78 Z1538 78) 96),Z2753,Z3935⟩,⟨Z899,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z2923 57),Z4056⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1112 85),(R u47 Z2181 47),Z3418⟩,⟨(R Z400 u80 80),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3703⟩,⟨Z570,(R u96 Z1585 96),Z2796,(R Z3978 u15 15)⟩,⟨Z944,(R u37 Z1911 37),(R u121 Z2944 121),Z4125⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1167 85),Z2255,Z3489⟩,⟨(R u65 Z443 65),(R u96 (R u92 Z1421 92) 96),Z2610,Z3821⟩,⟨(R Z670 u69 69),Z1712,Z2839,Z4003⟩,⟨Z983,(R u101 Z1997 101),(R u63 (R u57 Z3117 57) 63),Z4146⟩⟩,⟨⟨(R u36 Z156 36),Z1218,Z2343,Z3546⟩,⟨(R u106 Z501 106),(R u21 Z1452 21),Z2677,Z3911⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R Z1791 u33 33),Z2888,Z4029⟩,⟨(R u92 Z1035 92),Z2045,(R Z3206 u122 122),(R u92 Z1035 92)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1078 21),(R u121 Z2102 121),Z3318⟩,⟨Z333,(R u121 Z1271 121),(R (R Z2486 u80 80) u111 111),Z3645⟩,⟨Z550,(R u96 (R u78 Z1542 78) 96),Z2767,(R Z3961 u15 15)⟩,⟨Z908,(R u101 Z1892 101),(R u57 Z2927 57),Z4061⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1131 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3428⟩,⟨(R Z405 u80 80),(R u92 Z1328 92),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3752⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z1605 u127 127),Z2803,Z3983⟩,⟨Z954,(R u101 Z1937 101),(R u121 Z3039 121),Z4130⟩⟩,⟨⟨(R u65 Z128 65),Z1180,(R u106 Z2265 106),Z3498⟩,⟨Z462,(R u96 (R u92 Z1427 92) 96),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3854⟩,⟨(R (R (R u78 Z720 78) u80 80) u110 110),(R (R Z1737 u33 33) u42 42),(R Z2856 u127 127),Z4009⟩,⟨Z992,(R u36 Z2016 36),(R u121 Z3150 121),Z4152⟩⟩,⟨⟨(R u36 Z160 36),(R u96 Z1222 96),(R u63 (R u47 Z2388 47) 63),Z3551⟩,⟨Z512,(R Z1470 u157 157),Z2684,Z3916⟩,⟨(R u21 (R u1 Z842 1) 21),Z1811,Z2896,Z4034⟩,⟨(R u21 Z1046 21),Z2052,(R u63 (R u47 Z3225 47) 63),(R u21 Z1046 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u85 Z1060 85),(R Z2060 u100 100),Z3302⟩,⟨Z179,Z1227,Z2435,Z3604⟩,⟨Z522,Z1507,(R Z2697 u100 100),Z3923⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1831 36),Z2904,Z4043⟩⟩,⟨⟨(R u1 Z37 1),(R u21 Z1085 21),(R u106 Z2158 106),Z3325⟩,⟨Z346,Z1288,(R u121 Z2516 121),Z3665⟩,⟨Z557,Z1553,(R Z2776 u53 53),(R Z3968 u15 15)⟩,⟨Z929,(R u101 Z1901 101),(R u121 Z2937 121),Z4088⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1143 21),(R Z2219 u111 111),Z3469⟩,⟨(R u1 Z415 1),Z1355,(R Z2589 u122 122),Z3769⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u96 (R u92 Z1645 92) 96),Z2813,Z3992⟩,⟨Z968,(R u47 (R u37 Z1969 37) 47),(R u92 Z3088 92),Z4137⟩⟩,⟨⟨Z146,Z1201,(R u37 Z2284 37),Z3517⟩,⟨(R u106 Z489 106),(R u96 (R u92 Z1433 92) 96),Z2642,Z3899⟩,⟨(R Z771 u80 80),Z1765,Z2869,Z4017⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u36 Z2024 36),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4163⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u85 Z1065 85),(R u57 Z2076 57),(R u96 Z3306 96)⟩,⟨(R u78 Z287 78),(R u57 Z1242 57),Z2450,Z3632⟩,⟨Z539,(R u96 (R u78 Z1529 78) 96),(R u101 (R u85 Z2742 85) 101),Z3931⟩,⟨Z896,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2909,Z4048⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1108 85),(R (R (R u106 Z2168 106) u110 110) u122 122),Z3412⟩,⟨Z373,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2548,Z3689⟩,⟨Z565,(R u96 Z1580 96),Z2792,(R Z3974 u15 15)⟩,⟨Z941,(R u37 Z1907 37),(R u121 Z2941 121),Z4098⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1158 85),(R u106 Z2250 106),Z3473⟩,⟨(R u65 Z434 65),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2594,Z3816⟩,⟨(R u78 Z651 78),(R u101 (R u65 Z1698 65) 101),(R u63 Z2824 63),Z4000⟩,⟨Z980,(R u101 Z1987 101),(R u63 (R u57 Z3106 57) 63),Z4143⟩⟩,⟨⟨(R u36 Z151 36),Z1215,(R u101 Z2322 101),Z3524⟩,⟨(R u78 Z496 78),(R u92 Z1444 92),Z2646,Z3905⟩,⟨(R (R Z775 u80 80) u111 111),(R u36 Z1774 36),(R (R Z2882 u52 52) u184 184),Z4025⟩,⟨(R u92 Z1024 92),(R u36 Z2030 36),Z3186,(R u92 Z1024 92)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 (R Z1075 u69 69) 85),(R u121 (R u106 Z2093 106) 121),(R u96 Z3310 96)⟩,⟨(R u78 Z293 78),Z1256,(R (R (R Z2483 u80 80) u110 110) u111 111),Z3641⟩,⟨Z545,(R u96 Z1539 96),Z2764,Z3936⟩,⟨Z901,(R u101 Z1889 101),(R u57 Z2924 57),Z4057⟩⟩,⟨⟨(R u65 Z65 65),Z1128,(R u47 Z2183 47),Z3422⟩,⟨(R Z401 u80 80),(R u92 Z1317 92),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3706⟩,⟨Z576,(R u96 Z1587 96),Z2797,(R Z3979 u15 15)⟩,⟨Z945,(R u37 Z1913 37),(R (R u121 Z2945 121) u122 122),Z4126⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1168 85),Z2256,Z3491⟩,⟨(R u65 Z449 65),(R u92 Z1422 92),Z2613,Z3822⟩,⟨(R u78 Z705 78),(R u36 Z1724 36),Z2842,Z4004⟩,⟨Z985,(R u101 Z2000 101),(R u63 (R u57 Z3118 57) 63),Z4149⟩⟩,⟨⟨(R u36 Z157 36),(R u96 Z1219 96),(R (R Z2351 u14 14) u42 42),Z3547⟩,⟨(R u106 (R u78 Z503 78) 106),(R u21 Z1455 21),Z2678,Z3913⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),Z1808,Z2889,Z4030⟩,⟨Z1038,Z2046,(R (R Z3207 u110 110) u122 122),Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1080 21),(R u121 Z2106 121),Z3319⟩,⟨Z334,(R u121 Z1274 121),(R (R Z2487 u80 80) u110 110),Z3649⟩,⟨Z551,(R u78 Z1543 78),Z2768,(R Z3962 u15 15)⟩,⟨Z922,(R u101 Z1894 101),(R u57 Z2928 57),Z4062⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1133 21),Z2205,Z3430⟩,⟨Z406,(R Z1339 u122 122),Z2579,Z3755⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u96 (R u92 Z1633 92) 96),Z2804,Z3984⟩,⟨Z956,(R u101 Z1938 101),(R u121 Z3040 121),Z4131⟩⟩,⟨⟨(R u65 Z129 65),Z1182,(R Z2274 u100 100),Z3500⟩,⟨Z473,(R u92 Z1428 92),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3866⟩,⟨(R (R (R u78 Z721 78) u80 80) u110 110),(R u106 Z1755 106),(R Z2858 u127 127),Z4010⟩,⟨Z1001,(R u36 Z2017 36),(R Z3155 u127 127),Z4155⟩⟩,⟨⟨(R u36 Z161 36),(R u96 Z1223 96),(R u63 (R u47 Z2390 47) 63),Z3557⟩,⟨Z515,(R u85 Z1490 85),Z2686,(R Z3919 u15 15)⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1813 u100 100),Z2897,Z4037⟩,⟨(R u21 Z1049 21),Z2053,(R u63 (R u47 Z3227 47) 63),(R u21 Z1049 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1061 85),(R Z2062 u100 100),(R u96 Z3303 96)⟩,⟨(R Z189 u100 100),(R u96 Z1228 96),(R u47 Z2437 47),Z3608⟩,⟨Z528,Z1518,(R Z2698 u100 100),Z3924⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2906,Z4045⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1103 85),(R (R (R u106 Z2164 106) u110 110) u122 122),Z3326⟩,⟨(R Z349 u69 69),Z1294,Z2537,Z3666⟩,⟨Z558,(R u63 Z1566 63),(R Z2778 u53 53),(R Z3971 u15 15)⟩,⟨Z930,(R u101 (R Z1904 u69 69) 101),(R u121 Z2938 121),Z4090⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1144 21),Z2220,Z3470⟩,⟨(R u1 Z420 1),Z1358,(R Z2591 u122 122),Z3773⟩,⟨(R u78 Z645 78),(R u96 (R u92 Z1650 92) 96),(R u63 Z2814 63),Z3997⟩,⟨Z969,(R u37 Z1970 37),(R u92 Z3098 92),Z4138⟩⟩,⟨⟨(R u36 Z148 36),(R Z1203 u32 32),(R u37 Z2285 37),Z3519⟩,⟨(R u78 Z491 78),(R u96 (R u92 Z1437 92) 96),Z2643,Z3900⟩,⟨(R (R Z772 u80 80) u111 111),(R u36 Z1770 36),Z2875,Z4018⟩,⟨(R u92 Z1017 92),Z2025,(R (R (R Z3180 u58 58) u64 64) u190 190),Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1066 85),(R u57 Z2080 57),Z3307⟩,⟨(R u78 Z288 78),(R u57 Z1245 57),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3633⟩,⟨Z542,(R u96 Z1530 96),(R u101 (R u85 Z2745 85) 101),Z3932⟩,⟨Z897,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2910,Z4052⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1109 85),(R (R (R u106 Z2169 106) u110 110) u122 122),Z3415⟩,⟨(R Z379 u136 136),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2551,Z3697⟩,⟨Z566,(R u96 Z1582 96),Z2793,(R Z3976 u15 15)⟩,⟨Z942,(R u37 Z1908 37),(R u121 Z2942 121),Z4100⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1159 85),(R u106 Z2252 106),Z3475⟩,⟨(R u65 Z437 65),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2606,Z3817⟩,⟨Z656,(R u101 (R u65 Z1703 65) 101),(R Z2829 u53 53),Z4001⟩,⟨Z981,(R u101 Z1988 101),(R u57 Z3111 57),Z4144⟩⟩,⟨⟨(R u36 Z154 36),(R u96 Z1216 96),(R (R Z2325 u110 110) u111 111),Z3525⟩,⟨(R u106 (R u78 Z498 78) 106),Z1447,Z2674,Z3908⟩,⟨(R Z776 u111 111),(R u36 Z1775 36),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4026⟩,⟨(R u92 Z1029 92),Z2031,Z3193,(R u92 Z1029 92)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1076,(R u121 (R u106 Z2096 106) 121),(R Z3311 u127 127)⟩,⟨(R Z296 u69 69),(R u121 Z1265 121),(R (R (R Z2484 u80 80) u110 110) u111 111),Z3642⟩,⟨Z547,(R u96 (R u78 Z1540 78) 96),Z2765,Z3937⟩,⟨Z903,(R u101 Z1890 101),(R u57 Z2925 57),Z4058⟩⟩,⟨⟨(R u65 Z67 65),Z1129,Z2185,Z3425⟩,⟨(R Z403 u80 80),(R u92 Z1325 92),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3742⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1591,Z2799,Z3981⟩,⟨Z946,(R u101 Z1932 101),(R u121 Z3027 121),Z4128⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1170 85),(R u106 Z2261 106),Z3495⟩,⟨Z455,(R u96 (R u92 Z1425 92) 96),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3823⟩,⟨(R (R u78 Z718 78) u80 80),(R u36 Z1725 36),Z2851,Z4006⟩,⟨Z989,(R Z2009 u111 111),(R u121 Z3137 121),Z4150⟩⟩,⟨⟨Z158,Z1220,(R (R Z2354 u14 14) u42 42),Z3548⟩,⟨(R u106 (R u78 Z504 78) 106),(R u21 Z1456 21),Z2680,Z3914⟩,⟨Z830,Z1809,Z2890,Z4031⟩,⟨(R u21 Z1044 21),Z2047,(R (R Z3209 u110 110) u122 122),(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1081 21),(R u121 Z2109 121),Z3321⟩,⟨Z335,(R u121 Z1277 121),Z2488,Z3651⟩,⟨Z554,Z1544,Z2769,(R Z3963 u15 15)⟩,⟨Z924,(R u101 Z1895 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4063⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1140 21),Z2206,Z3443⟩,⟨(R u1 Z408 1),Z1341,Z2583,Z3756⟩,⟨(R u92 Z607 92),(R u96 (R u92 Z1637 92) 96),Z2806,Z3985⟩,⟨Z957,(R u101 Z1941 101),(R u121 Z3041 121),Z4133⟩⟩,⟨⟨(R u65 Z130 65),Z1188,Z2276,Z3501⟩,⟨(R (R Z481 u14 14) u42 42),(R u92 Z1429 92),Z2630,Z3868⟩,⟨(R (R (R u78 Z723 78) u80 80) u110 110),(R u106 Z1756 106),Z2859,Z4012⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2019,Z3158,Z4157⟩⟩,⟨⟨Z172,Z1224,(R u63 (R u47 Z2394 47) 63),Z3598⟩,⟨Z516,(R u85 Z1493 85),Z2688,Z3920⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1814 u100 100),Z2898,Z4040⟩,⟨(R u21 Z1050 21),Z2057,(R u63 (R u47 Z3231 47) 63),(R u21 Z1050 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
