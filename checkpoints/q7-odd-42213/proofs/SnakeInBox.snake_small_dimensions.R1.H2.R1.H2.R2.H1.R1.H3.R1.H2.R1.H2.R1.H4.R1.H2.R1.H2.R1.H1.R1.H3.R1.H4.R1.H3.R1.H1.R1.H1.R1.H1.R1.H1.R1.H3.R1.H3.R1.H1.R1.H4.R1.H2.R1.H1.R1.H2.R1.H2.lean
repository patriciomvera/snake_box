import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s2689890 : Store4 := (node (node (node (node (node (lf 57349) (lf 1450033) (lf 16980353229) (lf 98965710602256)) (node (lf 11745239183) (lf 101717107974313) (lf 68727060930661) (lf 12080300084)) (node (lf 120958896808076) (lf 1728707) (lf 2056315) (lf 120958896808076)) (node (lf 26940786647049) (lf 7449747535) (lf 3293473) (lf 26940786647049))) (node (node (lf 873787397950718084) (lf 97318390276241) (lf 6913040483) (lf 100066027552796)) (node (lf 936845489248256136) (lf 33539064504349) (lf 139104127590605) (lf 138550679928886)) (node (lf 1859747) (lf 6912860231) (lf 141304224768237) (lf 1859747)) (node (lf 8560118009301034107016) (lf 62127843418129) (lf 3260715) (lf 8560118009301034107016))) (node (node (lf 1543577607) (lf 12550840499) (lf 1062977070777794724) (lf 548899)) (node (lf 46732801122309) (lf 103915996946589) (lf 1080995317913600174) (lf 16913031292)) (node (lf 125905424130181) (lf 5369266184) (lf 17249042672) (lf 125905424130181)) (node (lf 4094009381) (lf 51132995510293) (lf 3260747) (lf 4094009381))) (node (node (lf 2751602697) (lf 103366442524836) (lf 128108608659625) (lf 16912769148)) (node (lf 1286173) (lf 105015844192430) (lf 1007715) (lf 131956697071716)) (node (lf 88859811084653856798556166) (lf 1679437) (lf 3277077) (lf 88859811084653856798556166)) (node (lf 4228259887) (lf 4501428942933745877018) (lf 3342691) (lf 4228259887)))) (node (node (node (lf 548871) (lf 3288703017) (lf 1826911) (lf 9664364560)) (node (lf 13892706439) (lf 101717040857256) (lf 68727060930605) (lf 15772057652)) (node (lf 122058542629006) (lf 6778626117) (lf 1007707) (lf 122058542629006)) (node (lf 26391030824968) (lf 7449862223) (lf 3227941) (lf 26391030824968))) (node (node (lf 4630585349) (lf 797232803100295312) (lf 59930162520101) (lf 125354795368476)) (node (lf 1812111379) (lf 8389107765) (lf 1957999) (lf 1597526)) (node (lf 29139809902597) (lf 6912794631) (lf 1153060609606910140) (lf 29139809902597)) (node (lf 876603) (lf 14027448465) (lf 3244337) (lf 876603))) (node (node (lf 4764917767) (lf 1482805) (lf 61029808136231) (lf 704547)) (node (lf 47832446984199) (lf 851282596235411612) (lf 62129856716849) (lf 876628)) (node (lf 8412490009117514285188) (lf 647235) (lf 3219847) (lf 8412490009117514285188)) (node (lf 11879686309) (lf 50583239688212) (lf 3211601) (lf 11879686309))) (node (node (lf 11342520455) (lf 34638307581975) (lf 131957033582760) (lf 13087604776)) (node (lf 51131384569883) (lf 4094042145) (lf 811059) (lf 138553901154406)) (node (lf 127005338443943) (lf 6241755205) (lf 3211543) (lf 127005338443943)) (node (lf 7449468967) (lf 1810525) (lf 3342701) (lf 7449468967)))) (node (node (node (lf 1204357) (lf 3288670225) (lf 1827035) (lf 9664552976)) (node (lf 26940249612297) (lf 8254906427) (lf 110016382146554406048989228) (lf 13087719478)) (node (lf 1335331) (lf 6778560517) (lf 2072701) (lf 1335331)) (node (lf 128104984289447) (lf 16040845519) (lf 3211559) (lf 128104984289447))) (node (node (lf 9463472261) (lf 3691421747) (lf 59380406698020) (lf 131951865233436)) (node (lf 14161240211) (lf 33538661785629) (lf 7584210991) (lf 15436636262)) (node (lf 55528894275589) (lf 113263053914246) (lf 8255299679) (lf 55528894275589)) (node (lf 1532079) (lf 16174948497) (lf 3277117) (lf 1532079))) (node (node (lf 11208351879) (lf 32988906012708) (lf 60480052314150) (lf 15435874339)) (node (lf 1507464) (lf 516155) (lf 62129655382064) (lf 15301640278)) (node (lf 25841275035655) (lf 12175328519692063703106) (lf 3293443) (lf 25841275035655)) (node (lf 12684992677) (lf 51682885648454) (lf 3277149) (lf 12684992677))) (node (node (lf 86321394720901) (lf 34088551759894) (lf 909419) (lf 11275165736)) (node (lf 51131384602653) (lf 4026925088) (lf 2023651) (lf 16913358972)) (node (lf 127005875364007) (lf 15906513101) (lf 3326231) (lf 127005875364007)) (node (lf 11879702695) (lf 68725718556749) (lf 3285391) (lf 11879702695)))) (node (node (node (lf 1335431) (lf 91882494582086001678942224) (lf 2105565) (lf 10469269532)) (node (lf 792713258540826760) (lf 1548349) (lf 132507057823949) (lf 126456051843126)) (node (lf 811043) (lf 97926681115943859833552900) (lf 68727664902236) (lf 811043)) (node (lf 6789194545579406164104) (lf 5436465169) (lf 3326247) (lf 6789194545579406164104))) (node (node (lf 13221601413) (lf 3691405331) (lf 1062977070778040516) (lf 12080021539)) (node (lf 46732801122323) (lf 95509714816837451367415836) (lf 132507192058063) (lf 1925315)) (node (lf 99517413531813) (lf 5436383241) (lf 8188182590) (lf 99517413531813)) (node (lf 1417261) (lf 5704933395) (lf 3211591) (lf 1417261))) (node (node (lf 1122313) (lf 846777897163571364) (lf 9076843046387410583718) (lf 1925283)) (node (lf 12550643867) (lf 4228341815) (lf 9445818464107210014928) (lf 16107044950)) (node (lf 56627600613383) (lf 1794255) (lf 3211529) (lf 56627600613383)) (node (lf 15906349229) (lf 6376104027) (lf 3318163) (lf 15906349229))) (node (node (lf 112711552966797) (lf 1107989974287311026) (lf 1958123) (lf 100067638165556)) (node (lf 103914386186381) (lf 680003) (lf 2056371) (lf 103914386186381)) (node (lf 8486322024707295297670) (lf 15906480269) (lf 3178785) (lf 8486322024707295297670)) (node (lf 11745419407) (lf 12839352759550854397980) (lf 3187075) (lf 11745419407))))) (node (node (node (node (lf 155653) (lf 3288719401) (lf 14832738461) (lf 100065222246416)) (node (lf 13892722831) (lf 12416639157) (lf 62129722662989) (lf 125356405981236)) (node (lf 12751945870) (lf 1859779) (lf 1024123) (lf 12751945870)) (node (lf 26391030841380) (lf 6375989319) (lf 3326241) (lf 26391030841380))) (node (node (lf 1089541) (lf 132503030833321) (lf 106993846205060452603936802) (lf 10469531676)) (node (lf 936845489248239752) (lf 68723570860085) (lf 139104127590573) (lf 688195)) (node (lf 1351717) (lf 5302181895) (lf 141304224768189) (lf 1351717)) (node (lf 385069) (lf 7583965201) (lf 3309867) (lf 385069))) (node (node (lf 2617319431) (lf 12148170899) (lf 1892455) (lf 1335363)) (node (lf 10182836931262867980292) (lf 139100905971885) (lf 1974385) (lf 704596)) (node (lf 125906229502117) (lf 647245) (lf 3162371) (lf 125906229502117)) (node (lf 3020201997) (lf 50583239802948) (lf 3293515) (lf 3020201997))) (node (node (lf 9740061023700435124228) (lf 1499191) (lf 132506789404841) (lf 98967321215016)) (node (lf 18143888236565) (lf 4228358193) (lf 1007699) (lf 138553766936676)) (node (lf 88859811120685952352403462) (lf 5436448837) (lf 3293461) (lf 88859811120685952352403462)) (node (lf 7449485359) (lf 14698569883) (lf 3178861) (lf 7449485359)))) (node (node (node (lf 548883) (lf 62125695672361) (lf 6376087639) (lf 9664380944)) (node (lf 13892968591) (lf 4228358203) (lf 62129722466349) (lf 131953475846196)) (node (lf 14899724430) (lf 5167947781) (lf 1007675) (lf 14899724430)) (node (lf 97318121824421) (lf 7449731087) (lf 3260709) (lf 97318121824421))) (node (node (lf 2483200005) (lf 1080961229026328744) (lf 55531981545509) (lf 126454307012636)) (node (lf 3422724115) (lf 4094009373) (lf 7584211047) (lf 15301640259)) (node (lf 55528894308389) (lf 56630687948871) (lf 1153060609606779068) (lf 55528894308389)) (node (lf 10994736881380318609442) (lf 16174948557) (lf 3195187) (lf 10994736881380318609442))) (node (node (lf 4765048839) (lf 33538661834773) (lf 60480052543558) (lf 1335382)) (node (lf 1252030384766599174) (lf 1135011022429913260) (lf 62129789829200) (lf 1925204)) (node (lf 8412526040113556504708) (lf 745551) (lf 3227907) (lf 8412526040113556504708)) (node (lf 12685025453) (lf 52232641470487) (lf 3260753) (lf 12685025453))) (node (node (lf 9731907717) (lf 34088551858214) (lf 131957033566376) (lf 11274977320)) (node (lf 33537319477269) (lf 4161241136) (lf 679987) (lf 16107044971)) (node (lf 100616656707719) (lf 7315497029) (lf 3227927) (lf 100616656707719)) (node (lf 4228243471) (lf 68725718605909) (lf 3211631) (lf 4228243471)))) (node (node (node (lf 1335429) (lf 7583703081) (lf 1827023) (lf 15771762704)) (node (lf 44532435656713) (lf 4501284810151336230938) (lf 110016824881924623630434348) (lf 12214501430)) (node (lf 303139) (lf 55531042086981) (lf 68727732019293) (lf 303139)) (node (lf 101716705222793) (lf 16040714383) (lf 3227943) (lf 101716705222793))) (node (node (lf 11074084997) (lf 3959857203) (lf 55531914428452) (lf 138548935098396)) (node (lf 115460667555987) (lf 68723570810925) (lf 7449927759) (lf 876611)) (node (lf 88253503491431971867082756) (lf 5436399685) (lf 8255168575) (lf 88253503491431971867082756)) (node (lf 1925295) (lf 1080978823360118928) (lf 3350935) (lf 1925295))) (node (node (lf 13355835527) (lf 32988906012692) (lf 9076870068535266394310) (lf 15436374118)) (node (lf 1270064574820999186) (lf 4228309039) (lf 132507192107217) (lf 15435874390)) (node (lf 56628003282983) (lf 1695949) (lf 3318163) (lf 56628003282983)) (node (lf 11611185293) (lf 51682885648406) (lf 3293533) (lf 11611185293))) (node (node (lf 95118293082253) (lf 101717107957927) (lf 876643) (lf 15771959336)) (node (lf 51131384569877) (lf 1597507) (lf 2023635) (lf 138554572243056)) (node (lf 127005875298439) (lf 14832738501) (lf 3195163) (lf 127005875298439)) (node (lf 12819243183) (lf 51132995575837) (lf 3309935) (lf 12819243183)))) (node (node (node (lf 1597575) (lf 97318524493969) (lf 2105553) (lf 10940022812)) (node (lf 936828446616682632) (lf 4094124085) (lf 132507057823917) (lf 12214689846)) (node (lf 1351843) (lf 112163408068740) (lf 68727664902204) (lf 1351843)) (node (lf 8560118009301034123428) (lf 62127843434513) (lf 3162411) (lf 8560118009301034123428))) (node (node (lf 13221798021) (lf 3959840787) (lf 1062977070778040484) (lf 12080930868)) (node (lf 29139004465157) (lf 103916399665309) (lf 132507192058031) (lf 16107044931)) (node (lf 125905692598437) (lf 5369282628) (lf 8188051518) (lf 125905692598437)) (node (lf 3288703013) (lf 6107619411) (lf 3162443) (lf 3288703013))) (node (node (lf 22541129293831) (lf 103366442524850) (lf 9076870068535266164902) (lf 16107044899)) (node (lf 14698127515) (lf 4228309039) (lf 9445818464107210014896) (lf 16912449622)) (node (lf 56628540203047) (lf 1925327) (lf 3260681) (lf 56628540203047)) (node (lf 15906218125) (lf 8255152219) (lf 3162467) (lf 15906218125))) (node (node (lf 918828891648401540) (lf 1107986675685277862) (lf 1925347) (lf 12080144436)) (node (lf 120956816408716) (lf 811075) (lf 1859763) (lf 120956816408716)) (node (lf 1384489) (lf 1695823) (lf 3211553) (lf 1384489)) (node (lf 12819226767) (lf 12839492372788972978204) (lf 3219847) (lf 12819226767))))) (node (node (node (node (lf 548869) (lf 62125695688745) (lf 16980353181) (lf 9664225296)) (node (lf 113811198713999) (lf 12416639145) (lf 62129722662957) (lf 126455917625396)) (node (lf 14899429518) (lf 1613893) (lf 8389615707) (lf 14899429518)) (node (lf 22542538801160) (lf 7449731143) (lf 3178789) (lf 22542538801160))) (node (node (lf 1409359877) (lf 132503030833297) (lf 15504023779) (lf 10469670940)) (node (lf 1204243) (lf 4094074925) (lf 8855504637150434525356) (lf 1597524)) (node (lf 29140078370853) (lf 6912925767) (lf 141304224653501) (lf 29140078370853)) (node (lf 483373) (lf 12396716465226540220432) (lf 3326251) (lf 483373))) (node (node (lf 4764803079) (lf 12550856883) (lf 61029808365607) (lf 688163)) (node (lf 10182981046450943836164) (lf 139100905971869) (lf 62129856946257) (lf 15301640276)) (node (lf 125906229436549) (lf 630851) (lf 3187075) (lf 125906229436549)) (node (lf 7315234853) (lf 50583239802900) (lf 3342667) (lf 7315234853))) (node (node (lf 9731907719) (lf 34638307680295) (lf 132506789388457) (lf 100066832859176)) (node (lf 33537319477275) (lf 4228358177) (lf 1007667) (lf 15435915366)) (node (lf 100617059377319) (lf 6241787981) (lf 3326229) (lf 100617059377319)) (node (lf 4228243495) (lf 16846119067) (lf 3195245) (lf 4228243495)))) (node (node (node (lf 9518817198302440767492) (lf 3288702993) (lf 6376054863) (lf 125353990062096)) (node (lf 927837190414786694) (lf 4094124083) (lf 68726792429645) (lf 138550545711156)) (node (lf 2214830097) (lf 6778691653) (lf 16980599003) (lf 2214830097)) (node (lf 92919941079177) (lf 4058707078566841466894) (lf 3309861) (lf 92919941079177))) (node (node (lf 4630683653) (lf 1080961229026328720) (lf 59930162274341) (lf 10469859356)) (node (lf 3422740499) (lf 8389107757) (lf 62129856897103) (lf 15302418532)) (node (lf 55528088969221) (lf 56630687883271) (lf 1139548160517701820) (lf 55528088969221)) (node (lf 1433773) (lf 14027432081) (lf 3227955) (lf 1433773))) (node (node (lf 11208302727) (lf 29140480991253) (lf 60480052543526) (lf 15301640227)) (node (lf 1252047976952643590) (lf 1564735) (lf 62129789829168) (lf 16107044948)) (node (lf 1368103) (lf 745539) (lf 3252619) (lf 1368103)) (node (lf 11879686285) (lf 47834326425623) (lf 3293521) (lf 11879686285))) (node (node (lf 11342520453) (lf 34088551858198) (lf 1925227) (lf 11274993704)) (node (lf 51129505521685) (lf 4161241120) (lf 67076786634802) (lf 16108052592)) (node (lf 127005875314855) (lf 7315628109) (lf 3277079) (lf 127005875314855)) (node (lf 7449600047) (lf 51133398294557) (lf 3244399) (lf 7449600047)))) (node (node (node (lf 1597573) (lf 62125695639569) (lf 14967087313) (lf 131951059927056)) (node (lf 44533509529617) (lf 12819341499) (lf 110016824868412175078228012) (lf 12214517814)) (node (lf 319523) (lf 46734412128261) (lf 68727731888189) (lf 319523)) (node (lf 128105521225897) (lf 1712209) (lf 3260711) (lf 128105521225897))) (node (node (lf 13221568645) (lf 3557187603) (lf 59380406452260) (lf 11274616867)) (node (lf 29139004465171) (lf 68723570810909) (lf 7449927727) (lf 1925187)) (node (lf 88255274378863047984037892) (lf 4765294601) (lf 7449862207) (lf 88255274378863047984037892)) (node (lf 1925307) (lf 5839167571) (lf 3178821) (lf 1925307))) (node (node (lf 13356032135) (lf 29140413874196) (lf 9076870068535266394278) (lf 1925155)) (node (lf 1270064576834265106) (lf 516151) (lf 141303419314353) (lf 876630)) (node (lf 30239321546759) (lf 1794253) (lf 3326211) (lf 30239321546759)) (node (lf 15906218149) (lf 47834259308566) (lf 3342685) (lf 15906218149))) (node (node (lf 112710479126669) (lf 855785096552530086) (lf 1007723) (lf 131952670539816)) (node (lf 51131384569869) (lf 565315) (lf 2023603) (lf 51131384569869)) (node (lf 6715398561535624495238) (lf 15906480325) (lf 3277083) (lf 6715398561535624495238)) (node (lf 11879702671) (lf 68725718556701) (lf 3342703) (lf 11879702671)))) (node (node (node (lf 1335443) (lf 132503030849705) (lf 140752388325584) (lf 92369446043676)) (node (lf 7674638247921714299016) (lf 4094124061) (lf 139104396091597) (lf 15772074038)) (node (lf 1368227) (lf 1630279) (lf 68727664771132) (lf 1368227)) (node (lf 8560118005452542083208) (lf 7583965261) (lf 3195179) (lf 8560118005452542083208))) (node (node (lf 882795696314450053) (lf 92484965266054652776169490) (lf 1044961022799544484) (lf 12214255651)) (node (lf 46731190509573) (lf 139100906021045) (lf 132507191861423) (lf 16107724912)) (node (lf 99517145063557) (lf 4698177544) (lf 7382745150) (lf 99517145063557)) (node (lf 4094042157) (lf 5839151123) (lf 3195211) (lf 4094042157))) (node (node (lf 2751537159) (lf 101167217918116) (lf 9076870067985174806694) (lf 16107462768)) (node (lf 14698373275) (lf 12819325111) (lf 9445818464107209818288) (lf 15301697636)) (node (lf 56628540137479) (lf 1925339) (lf 3178773) (lf 56628540137479)) (node (lf 1433647) (lf 6376087635) (lf 3228003) (lf 1433647))) (node (node (lf 918828892453707908) (lf 1107989974287311014) (lf 2056427) (lf 13087703092)) (node (lf 120958896808090) (lf 1614019) (lf 1126035161941164210) (lf 120958896808090)) (node (lf 26940786663461) (lf 5436465223) (lf 3244321) (lf 26940786663461)) (node (lf 16040583343) (lf 16980353243) (lf 10939924496) (lf 16040583343))))) (node (node (node (node (lf 155655) (lf 7583703087) (lf 139103053652125) (lf 13087408144)) (node (lf 11745222791) (lf 12416622761) (lf 68727060930637) (lf 12080472116)) (node (lf 14899724442) (lf 5704884293) (lf 8389615675) (lf 14899724442)) (node (lf 26391030841352) (lf 5302181903) (lf 3195173) (lf 26391030841352))) (node (node (lf 2483101701) (lf 132503030800529) (lf 1876069) (lf 10469687324)) (node (lf 1543675923) (lf 4094074909) (lf 9298240007368015970476) (lf 704579)) (node (lf 55528357437477) (lf 5839052807) (lf 1153060609606910172) (lf 55528357437477)) (node (lf 876591) (lf 16174948559) (lf 3178801) (lf 876591))) (node (node (lf 2617434119) (lf 12282388627) (lf 56631493189671) (lf 1335380)) (node (lf 47832446984211) (lf 139100905906333) (lf 62129856946225) (lf 15435874388)) (node (lf 6641602578041397330052) (lf 745549) (lf 3195139) (lf 6641602578041397330052)) (node (lf 7315365933) (lf 46734747664404) (lf 3178833) (lf 7315365933))) (node (node (lf 92918464454791) (lf 30239992635415) (lf 128108541542568) (lf 11274838056)) (node (lf 51129505521691) (lf 4228259873) (lf 811091) (lf 15772467302)) (node (lf 96218610196615) (lf 7315529805) (lf 3162391) (lf 96218610196615)) (node (lf 3154436111) (lf 9224371956933029675162) (lf 3309933) (lf 3154436111)))) (node (node (node (lf 1106053) (lf 7583703085) (lf 1576312102422495310) (lf 126453501706256)) (node (lf 1187857) (lf 4228341811) (lf 68726792429613) (lf 12214362166)) (node (lf 158331889221648) (lf 5704818693) (lf 16980598971) (lf 158331889221648)) (node (lf 101716705222823) (lf 16040714439) (lf 3326245) (lf 101716705222823))) (node (node (lf 4630814725) (lf 1466419) (lf 59380406698052) (lf 15771861020)) (node (lf 3025491222364862709779) (lf 8389107741) (lf 7584211023) (lf 15435874371)) (node (lf 55528894341157) (lf 98531217821735768159698950) (lf 1153060608667254972) (lf 55528894341157)) (node (lf 1925293) (lf 132505178579089) (lf 3309875) (lf 1925293))) (node (node (lf 13355786375) (lf 33538661720085) (lf 56631426072614) (lf 15302156388)) (node (lf 1515657) (lf 4228341815) (lf 62129789599792) (lf 16912449620)) (node (lf 30239724216359) (lf 876635) (lf 3260675) (lf 30239724216359)) (node (lf 15906250925) (lf 52232641372183) (lf 3178845) (lf 15906250925))) (node (node (lf 11342585993) (lf 30239925518358) (lf 893035) (lf 126455112319016)) (node (lf 33537319477261) (lf 4161142816) (lf 2056439) (lf 16912449643)) (node (lf 127004935774343) (lf 3984911095072614285324) (lf 3293463) (lf 127004935774343)) (node (lf 4058562945784431820814) (lf 68725718605853) (lf 3260783) (lf 4058562945784431820814)))) (node (node (node (lf 1204359) (lf 7583703057) (lf 2105567) (lf 138548129792016)) (node (lf 2951695242168969035784) (lf 12819325083) (lf 139104396091621) (lf 125356540198966)) (node (lf 417827) (lf 55531042021381) (lf 68726792364093) (lf 417827)) (node (lf 128104984289417) (lf 7583965263) (lf 3309863) (lf 128104984289417))) (node (node (lf 11074117765) (lf 3959873587) (lf 130307766132901) (lf 11275624488)) (node (lf 46731190509587) (lf 68723570745373) (lf 110620845065368920025317422) (lf 1597547)) (node (lf 88255274414894044026257412) (lf 5436399625) (lf 8188182622) (lf 88255274414894044026257412)) (node (lf 1053944579064430754) (lf 6107603027) (lf 3227973) (lf 1053944579064430754))) (node (node (lf 891803995215036551) (lf 32988905898004) (lf 8781695141208057757862) (lf 1335403)) (node (lf 10537361555) (lf 516143) (lf 132506789224625) (lf 1925206)) (node (lf 56628540153895) (lf 1925325) (lf 3350935) (lf 56628540153895)) (node (lf 12684992653) (lf 51682885550102) (lf 3211615) (lf 12684992653))) (node (node (lf 95118293049477) (lf 9076653869361651925158) (lf 1941739) (lf 138549740404776)) (node (lf 2213753419977885646860) (lf 581699) (lf 2056419) (lf 2213753419977885646860)) (node (lf 8486285992611741450374) (lf 13758931085) (lf 3326235) (lf 8486285992611741450374)) (node (lf 12819226791) (lf 68725718491165) (lf 3252619) (lf 12819226791)))) (node (node (node (lf 1597587) (lf 132503030849681) (lf 1859683) (lf 98966515908636)) (node (lf 936845489248256140) (lf 8389107771) (lf 139104396091565) (lf 131953610063926)) (node (lf 1466531) (lf 5839118407) (lf 68726725247036) (lf 1466531)) (node (lf 8560118009301034123400) (lf 5436448785) (lf 3244331) (lf 8560118009301034123400))) (node (node (lf 1105927) (lf 12282405043) (lf 1062975421309026468) (lf 12215148598)) (node (lf 46732801187861) (lf 139100906021021) (lf 131407143362735) (lf 16912449603)) (node (lf 125906229469349) (lf 5369282568) (lf 17249050865) (lf 125906229469349)) (node (lf 7315267629) (lf 119860928987282) (lf 3244363) (lf 7315267629))) (node (node (lf 2751537157) (lf 103366241173668) (lf 132506789404901) (lf 16912449571)) (node (lf 981886983818403986) (lf 12819292335) (lf 9445818463007429755056) (lf 15772450916)) (node (lf 88858040197222780681601030) (lf 1053962173398220994) (lf 3227925) (lf 88858040197222780681601030)) (node (lf 3288719399) (lf 6376087579) (lf 3309923) (lf 3288719399))) (node (node (lf 9731956871) (lf 1107989974220161190) (lf 1941613) (lf 12080283700)) (node (lf 990895282651873420) (lf 1630403) (lf 16577781943) (lf 990895282651873420)) (node (lf 22542605918217) (lf 6376005711) (lf 3277089) (lf 22542605918217)) (node (lf 16040452239) (lf 14832853149) (lf 92368640737296) (lf 16040452239))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9f237ac32507a1 0x9e213ac27509ea 0x4f4130427d847e 0x1be6281853a8def) (w 0x14ea37dc3b507a5 0x104c08546fd89c6 0xc9419e46ff83e6 0x1c0e19283d68e03)) (q (w 0x6ac16d814f04d5 0x15342c2859f026a 0x342a1854b0a8a 0x13d427d84548e0b) (w 0x1c2625585388e0f 0x14ec385c4e504d9 0x1c3e118826c8e1b 0x37a388c3b50789))) (q (q (w 0x1652389c247048a 0x125c34145958be2 0x1b1238ac68b0d1a 0x1c5e36686cf092e) (w 0x112a38cc4ef0a4d 0xed41e8471b8842 0x1c7e2fd85bc8e3b 0x14da390c4e70865)) (q (w 0x1c961e8872389c6 0x4e409f86df036d 0xb5429d47278236 0x15ce2fd85728e53) (w 0x96a395c5690195 0x15a4066472d89ea 0x7ac0f3826a8e5f 0x7ae118825483cf)))) (q (q (q (w 0x15ba398c4970a5d 0x17642e145538aa6 0x15be0d583510b46 0x1c92399c24304b5) (w 0x16921c3c3870716 0xf421c5c1ab0aae 0x13a421945a58dfa 0x1cd6162852a8e4b)) (q (w 0x19e22b5c5f70ad5 0x199239bc663050a 0x1cde39b82870506 0x6da2b8c5570ae1) (w 0xa1434d47398392 0x1274297473b8ce2 0xed41e3473d880e 0x1d06162825a8e7f))) (q (q (w 0x1d0e08d811d0339 0x14ea3a2c47f0a5d 0x13ac1e347478a12 0x168e2d181aa8e93) (w 0x1cd23a5c4ab0a79 0x8fc3a0474d880a 0x1d3e16a82708e83 0x14723a8c23104a5)) (q (w 0xb5413547538a06 0x1d5e09582508eab 0x17aa3acc4eb04a5 0x12dc3adc3510e3e) (w 0x1d7e09181828ebb 0x1d863aa84e50e51 0x167c3b1c5f70a95 0xb0c0db4765801a))))) (q (q (q (q (w 0x1da623f84d08ecf 0x16fa3b3c2bd0ecd 0x1d8e1a8800d0ec6 0x1caa3b5c47f0a35) (w 0x152600685470a92 0x9723b6c23104a1 0x128421d476f847e 0x1dce14c825a8ee3)) (q (w 0x6da3bac23104d5 0x10ca15fc2bf058e 0xa5c17047778256 0x1552170c10b020a) (w 0x139c21745558aae 0x7440db45578786 0x97412d82dd0ef3 0x60a3bdc23f04fa))) (q (q (w 0x9140db477d8256 0x1e0628185188eff 0x94a3c1c2d50ee9 0x120434f47858552) (w 0x122428d47878d2e 0x146a3c5c2a90f13 0xc341e4478d898e 0x1e4618683c28f1f)) (q (w 0x152e2a6854b0019 0x1a0a2a6c0d9020d 0xe2c2fa4793861a 0x1e5e18686968f2b) (w 0x9e23ccc36b0a31 0x9e608e81710efe 0x6da3bfc23f04b1 0xb3429c479b82d2)))) (q (q (q (w 0x1d963b281aa8f3b 0x10ba2cfc59f0355 0x16fc1a8479f89c2 0xb0415d81b68b7f) (w 0x1e8627c825e8583 0x1df239ac2c50e6a 0x74412d47a38426 0x8bc14c82588f4b)) (q (w 0x1ea603881008f4f 0x14ea3d5c4a30875 0x1ebe3aa87ad89ca 0x150e2a285430019) (w 0xcc22a2c75f0879 0xb443ca433185fe 0x14dc29d81ed096e 0x1e56118826e8ebf))) (q (q (w 0x146a3d8c4eb07a9 0x1cc04f47b38552 0x94c272851c8f6b 0x91c06b80b28f6f) (w 0x1ee6035809a8167 0x14623ddc21305e1 0x1ca434a47bd8902 0x1f0602c80d08f7f)) (q (w 0x175e1a8871f0bad 0x23238fc0710f71 0x7340db47b983f2 0x1f1628187288f87) (w 0x1e423e3c3a309a1 0xfd428e47c987ea 0x95427484308f97 0x1f3e1fa87108f9b)))))) (q (q (q (q (q (w 0x20405047d1817e 0x1f5625585368fa7 0x11323ebc3f50789 0x140c3e547d98842) (w 0x1f6e02a827a8f97 0x4023eec38f0981 0x12d42b747df83a6 0x139c22747e18966)) (q (w 0x1f96270844a8fc7 0x146a3f3c5030a6d 0x120421a47e98902 0x14ac27c825a8fd7) (w 0x1fbe1e183e90fdb 0xf523f8c17104ed 0xcc13047e38fc6 0x1fd606c80fc8fe7))) (q (q (w 0x1b1a3fbc4970a51 0xf523fcc6cd0956 0x7cc39c47fb864a 0x1ff627d82588e73) (w 0x323ffc4fb04b9 0x73c21f45558aaa 0x200e03083409003 0x42a402c32508a1)) (q (w 0x51412e48078102 0x9f40fb827a9013 0x143c0db81f7847e 0x13fc3f8480b89de) (w 0x203627f827c8fe3 0x9d23d2c7a504b9 0x12ac266480f859a 0x84c10886149023)))) (q (q (q (w 0x9d40fc810a9027 0x113a40bc2df102b 0x206e19288198842 0x14ba3bdc1f70ef5) (w 0x12ac402481d83aa 0x1f5e05f87d6903f 0x10fa410c5030a71 0x2096293882389ee)) (q (w 0x522413c30d0dc5 0x1ee2414c03703a6 0x46c41447b980a2 0xc0618083be9053) (w 0x5d217ec2fd0635 0x4740bc4175823a 0x5de08e817682f3 0x129218dc4790981))) (q (q (w 0x11dc25343bf88ee 0x52608d8148894b 0x52a0a3c11b028d 0x46c39c414b8236) (w 0x130623c87dc894f 0x124a24ac46f0929 0x11bc248449388de 0x57e08a815e8923)) (q (w 0x5820b1c11502c5 0x45c11e4161822a 0xc6617a8318847b 0x4ca197c2f7065d) (w 0x11c425b41338226 0x108e2398422896f 0x4da09ac1130269 0x13fc13c41378226))))) (q (q (q (q (w 0xe1e206838684f3 0x1bfa39cc4710fc1 0x44c38241f583ea 0x15462a8800c8dff) (w 0x322a3c5470019 0x166c0d5400d8a9e 0x166e2ce81aa8a9f 0x8f20d5c5a10355)) (q (w 0x16ac11e459d8b5a 0x8f62d7823c8b43 0xd422d5c5bb06a1 0x17041a845ad8b7a) (w 0x16ee2e183508b5f 0x108a1a8c5c506a1 0x178421145bd8bba 0x170e2ef84228b83))) (q (q (w 0x159a211c5db0845 0x17e42a745678bf2 0x16ae2fc85aa8a9f 0x161a211c5f90845) (w 0x17ec2f245878bf6 0x151e2fd85468b8b 0x16822cdc5fb0b35 0x17ec2d645a18bf6)) (q (w 0x157e2fb855e8b5b 0x164a2c4c5f70b11 0x17dc2db45938bee 0x16762fb859c8b6f) (w 0x162a2dec5f70b79 0x17c42f7458b8be2 0x156e2f8855a8bb7 0x322e5c5f10b95)))) (q (q (q (w 0x17c40d5400d8be2 0x16be2f885ae8357 0x16022b1c5d90ac5 0x17642e645818bb2) (w 0x174e2ec85d28b9b 0x16ea2a8c5d90aa1 0x16cc2c745bb8bb2 0x15de2d985768b1f)) (q (w 0x15922ccc5b30b31 0x16cc2c145658b66 0x16ce35c80208b07 0x822ecc6b70041) (w 0xbfc01042f385e6 0xc0e181802085ff 0x822eec6690041 0x1a9401045df8d5a))) (q (q (w 0x179636080208bc3 0x822f7c6bd0041 0x1a4401045f18d52 0x17e635880208bef) (w 0x822fdc67d0041 0x7c1af40218c0e 0x5600a835e803f 0x16ca00dc01b06bd)) (q (w 0x195c2ec435f8cb2 0xbce32182f28b67 0x1702090c1210605 0x4642e143038232) (w 0x108e08c84228b83 0x17722dec1190b79 0x193c2ef45c38c6e 0x177632385e08bb3))))))) (q (q (q (q (q (q (w 0x17ba2efc6610bc9 0x192c2f845e18cba 0x17be31f85f68bcb 0x17ea2f8c6530bf1) (w 0x17f401045f78c76 0x9e613c82748043 0x10d22fcc12b0f99 0x1c9412845fb8256)) (q (w 0x1d92303c12b0bfb 0x94c09482350466 0xcc0a4465984ae 0xbc2019c25d0f4a) (w 0x13fc22c4669854e 0xeac26c467d82da 0x76429544998932 0x2fc1e34691877e))) (q (q (w 0x1aa619286848d4b 0xf5c1de83270a95 0x85c17746ad87a6 0x8fc09e825c8d63) (w 0x1a4634885268d6f 0x1d5a35cc16d08a9 0x1ca235ec7e909ca 0x20a408046c18a16)) (q (w 0xee41db87628e0b 0x98409184328e4b 0x96a3b1c3c309ce 0x11c426647cd8482) (w 0x44c0c147dd88de 0x179c24a47e1822a 0x8e4136482b8b76 0x20be1f48744905b)))) (q (q (q (w 0x14aa418c4eb04d9 0x6ac2d848338a1e 0x12ac22542b98572 0x139413545b18842) (w 0x20de0aa826e906b 0x1aac35f8481085d 0x1bba355c2f505f6 0x20e623784750a36)) (q (w 0x13b23f4c5030fd1 0x141c28e483b846e 0x7840f18538907b 0xbe417a83c2907f) (w 0x11d423885389083 0x16ac2f184929087 0x211e0df884588de 0x7840ef8835107d))) (q (q (w 0x21260168434906b 0x9aa2e3c5ab0b8d 0x6fc249484b82fa 0x213e2398430909b) (w 0x9aa428c4e9089d 0xc4c2ab485383c2 0xa7c41e4855891a 0xd8c3cf8518907b)) (q (w 0x1242274857891a 0x78c0ef87d890b3 0x2176210843090b7 0x217e1c183890895) (w 0x10ba42cc04710b1 0x4b442448618842 0xda41b684349093 0x97c27c852a90c7))))) (q (q (q (q (w 0x211e1b6884690cb 0x11bc426838b0bd1 0x11d42388536909b 0xb44285853a90cf) (w 0x21ae1b6842e90d3 0xbb2436c42110b1 0x123c21a486f8532 0x213e237884e90e3)) (q (w 0x13b2439c2d105d9 0x146a214c5130852 0x15cc069479f8f3e 0x21de015818490eb) (w 0x5400f801b0bb1 0x21ee166853a90f3 0x155e1b183670aad 0x10ba43ec5ed096d))) (q (q (w 0x14e243fc46f08e6 0x12a43ce48818a16 0x22160a6827e9107 0x221e2dd85e70921) (w 0x1d92444c5f5096d 0x141428e488b855a 0x21ce14f8872911b 0x223e10182090b45)) (q (w 0x7c00a801b0bc9 0xedc1e148918dae 0x2256188833c9127 0x14a244bc4210865) (w 0x127c29448998a1e 0x21c244dc1b70ece 0x5440c34871824e 0x227e00d85ee913b)))) (q (q (q (w 0x1bb400f801b0bc1 0x1c3616a870c9143 0x27a451c0750201 0xbba452c21f0102) (w 0x123421748a790b6 0x2104351448d8612 0xbdc17a833a9153 0xb4c0ad826a9157)) (q (w 0x22b60ae826e82b7 0x22be1c0837d0895 0x4ca458c12304b9 0x178c24848b3838a) (w 0x3240b048b58a9e 0x284018807c916f 0x53413a4031813e 0x22e625587e680fb))) (q (q (w 0x149a45dc4810999 0x85c3e348bd8a7e 0x22fe24b85268f8f 0xcf2460c3250cdd) (w 0x11fc21748c3861a 0x12b4190844a918b 0x23263ff843c918f 0x52612e87a50291)) (q (w 0x10ea465c4a30a59 0x71442248cd884a 0xe1e1c3838c919f 0xcfa1c6c4af063e) (w 0xc3421948d1864a 0xf641ee83c491a7 0x235628184ec87bb 0x235e17a82f70679)))))) (q (q (q (q (q (w 0x21023c6c78d0a71 0x112c357484187ea 0x236616a82ec8d5f 0x237629688db8532) (w 0x237e17d82f5085d 0x1072470c3951155 0x42a471c53f0762 0x4fc13048e58116)) (q (w 0xebc00a48e7850e 0x1c404c80a30106 0x84435d860500d6 0x26610086b50426) (w 0xf52051c28704b5 0xcf21d7c2f905ee 0x23a617a82f700b2 0x1aec2ad83a300c5))) (q (q (w 0x1afc1fd853f0ba2 0xd341a28009000a 0x8c435284ed0a06 0xbe433382870cf6) (w 0xe922adc2fb05ea 0x30c26185610b96 0xd2428888410a82 0xd261a2800b000a)) (q (w 0x3b414c87a90c45 0x1aec10982ef05d6 0xb541a486bf0a7e 0x18414486050492) (w 0xcf4455855b02f6 0x172e34782f505ee 0x172c20e83950675 0x1cfc45488e901a2)))) (q (q (q (w 0x1a8c20482f505ee 0x1a9c17c82f707a2 0x3cc07688d88b97 0x1a8c17a873f1152) (w 0x35c352c6230c0b 0x1a3c35385cb05e6 0x21061f488a88b97 0x2fc475c2a704a5)) (q (w 0x172a477c23111db 0xbd43bb45cb9082 0x104c47248f185f6 0xbe428084ec91cb) (w 0xb5417548f385f6 0x23de03780d091eb 0x14e247cc21105dd 0xb5438448fb85aa))) (q (q (w 0x23fe24b843a91fb 0x8c4480c2d504d9 0x23f628188fc9207 0xf9628783e501bd) (w 0x1072352c6a50d1d 0xbdc1e8840911c2 0x2416352840505f2 0x1940fac1f50141)) (q (w 0x6dc03d808911c2 0x4041bc81db0036 0x3c35a86430a4a 0x149606c80db080a) (w 0x43c14c821705d5 0x101407088dd0a5a 0x30c11888f30a4a 0xfec2ea85650b06))))) (q (q (q (q (w 0x1cfc35d82d51152 0x2c00289050a7e 0x172c1a6834505ea 0x1a9407085110d1e) (w 0xd22002c6a70d46 0x5ec03082890492 0xcf41ca841d0ab6 0x102445488411156)) (q (w 0x34417c82f707a2 0x1a9c17a86a30e7e 0x23a434780050d7e 0xa2416080fc800b) (w 0x156c302817b0c46 0x414068841d03f6 0x10241ca8059020e 0x22a438e88ab067a))) (q (q (w 0xbd435a864305ee 0x210435186a7000a 0x4fc12e40058d1e 0x149608682f08693) (w 0x10f22adc4971131 0xf4435345cb884a 0xbe417b84090c0b 0xbec17c88d48c87)) (q (w 0x3fe03a80fe8d1f 0x133a352c2ad0f11 0x129235fc2170746 0xbdc22544a583b2) (w 0x133a38ec4ab05f6 0xaa412847898426 0x226616287309083 0x119a454c4bd09b5)))) (q (q (q (w 0x5340c348ab82f6 0x1da63b4852c91bb 0x1cc246bc7c111ad 0x14d430248e18a7e) (w 0x13b2302c2f905ee 0x23c433348e9849a 0x23c614182850cf6 0x62235dc71d0d75)) (q (w 0xaa430348f38422 0x241e0b6827a920b 0x2426166820105d5 0x23c600288f111ad) (w 0x2435380cb075d 0x159c00282630016 0xd341a283fb0b9e 0xbd41e380bf0786))) (q (q (w 0x235c141867b05f2 0x58a005c6a3000a 0x1a942cf81830b26 0xb5c168871d049a) (w 0x84c175868f0a06 0x98c00486b30c82 0xbd41e382850cce 0x2c15482f90d46)) (q (w 0x1446b82830cf6 0x181427f86ae8013 0x8bc17d82f704fe 0xb34002800b0d1e) (w 0x60c04c82f2869b 0x35c1a6814d00a2 0x190c083810b01b6 0x188c1428667059a)))))))) (q (q (q (q (q (q (q (w 0x2c347824d017e 0xa0c33d82f5078e 0xbe4351800511ae 0x80c10488b48133) (w 0x8cc28d809905d6 0x1acc320868f0a06 0x23c41428667068a 0xa0c33d800b0552)) (q (w 0x26004800511ae 0x1dba005c28104b5 0x177204cc281027e 0x1b2c00d8015003e) (w 0xb3c053876485e7 0xd16135815b04de 0xd3609f824104b1 0xafc25d821d09b5))) (q (q (w 0x8740cf45678a5e 0x13fc13b460582d2 0x19061da83d48c47 0xd42321c33108ad) (w 0x15ba347c36d07b2 0x51a357c2d905b6 0x10e40e886b38076 0x113c0f4815e8e3b)) (q (w 0x109433e47658896 0x14641b4833a91af 0x1552478c487073a 0x6da485c0b90182) (w 0xb7c16e87671196 0x37e14b80de9197 0x764486c295036d 0x2282487c52b0a4e)))) (q (q (q (w 0x412450c6ed002a 0xacc28e40df81be 0x8d401785489223 0xf0412982570462) (w 0x235e23088d68a93 0xdb421481c51169 0x4d245ac51d0a36 0x15442c480c9106e)) (q (w 0x147a489c5a30b3e 0x24561598251038a 0x324137804b07a9 0x2466192844e922f) (w 0x210608981171081 0x44632a81110ef5 0x1f8232ac8410c71 0x45448c47e18426))) (q (q (w 0xfa43a948418232 0x46408988d29237 0x194442086488227 0xabc176491d89fe) (w 0x248616f8274923f 0x442491c3b10141 0xf4a088c91d0506 0x4543aa47238e46)) (q (w 0x446088863d022e 0xbf248ec36b0675 0x13d412e492586ea 0x24a6248851a924f) (w 0xcc2495c28711ed 0x342496c455071e 0x44432a492f80d2 0x22fc089864c8cab))))) (q (q (q (q (w 0x2fc30c49318a7e 0x18e41f48405078a 0x76c1df46198222 0x1184496493386f2) (w 0x5b427f88d7084a 0x210408986510c9a 0x1f8431a8285125e 0x24c432d87830c7a)) (q (w 0x195432f81150c32 0x46408b84ed0a02 0x4461da81110c72 0x1912089c21b0fa5) (w 0xd9426841118222 0x20ba08bc36d022b 0x72c11441198532 0xee01d82fc8c33))) (q (q (w 0x1362088c1110c91 0xd0231ac4a908fe 0xbec2e0463980b2 0x16f617d85bc8b83) (w 0x108a181c2fb0605 0x118c30242fb85f6 0x1816237868e8847 0x24ba31ec2870691)) (q (w 0xfc442a4645850a 0x1936237882a8c93 0x159a1c6c40d0719 0x13c422d456788c6) (w 0x90c31e445788ae 0x13c61b2855688b7 0xe322abc36510ad 0x4ac0f5438d872e)))) (q (q (q (w 0x194621087768c7b 0xf1a32ac4051131 0x2114392850911d2 0xd9c0e280270086) (w 0x16c440c833b067a 0x444210842f0866 0x1e4408c85fa8b63 0x24cc08041198c0e)) (q (w 0x197e18184ec8cb7 0x1e42347c13104a9 0xdcc01d4777876a 0xa2c146826a86e7) (w 0x20ae192844a8fc3 0x1b7c43c482f8842 0x127c161852e9083 0xf54023845090ab))) (q (q (w 0x15542e083270956 0x139c1c683510b76 0x139c1e248578222 0x1a40b5819c90f3) (w 0x31c11c826e9133 0xfc43cc83c291d3 0x1474016888a925b 0x222e08883c50786)) (q (w 0x4442a1855d0185 0x24ce0dd81369263 0x6c00a801f0041 0x324498401f8c26) (w 0x10142964935818e 0xeac201841c926f 0x77c0f484ce9273 0x133c0df864c9277)))))) (q (q (q (q (q (w 0x8fc005493d8996 0x24fe156851c8017 0x3f40fd81d71219 0x3ee083810501f6) (w 0x9b413580470199 0xdac242856e83af 0x7ee08884330862 0x2436284840b0a6d)) (q (w 0x15ba385c70b0a71 0x2506088840b081a 0x1ce23afc1110ebd 0x44432c47398222) (w 0x150e08885428cb3 0x151a006c1110019 0x44439245478222 0x155608885548e4b))) (q (q (w 0x15422a5c1110a95 0x4442d145518222 0xe2e088838a8b47 0x153a2cfc1110b3d) (w 0x4442cd454f8222 0x6ae08881aa8b37 0x15ba356c1110d59 0x444447456f8222)) (q (w 0xae608882b8911f 0xd12426c1111099 0x44435743458222 0x152608885488d5f) (w 0x242a45ac1111169 0x444489490b8222 0x244e15487528223 0x582307c06f0c1d)))) (q (q (q (w 0x168a4a1c5510b2e 0x1c1c13d49458aa2 0x5b42308454928f 0x4ac3364949884a) (w 0x15442c6494b8da2 0x164c0af494d826a 0x15541a8415f8b3e 0xbc4167888e929f)) (q (w 0x22d4128495185da 0x138427482a905a2 0x4ac12a48b589ce 0x255627c852692a7) (w 0x76e0ed81d90201 0x7da3cdc11d0f35 0x173c1fc49578506 0xac4a649598b56))) (q (q (w 0x132a4a6c25104a6 0x256e257853706fe 0xc341e3824f0869 0x103418f83d092bb) (w 0x1cae2a3872a92bf 0x6c60d681b10591 0x1dfa164c12f04a1 0x29c49849618502)) (q (w 0x25960f184b692c7 0x1ede1fa80bf0f6d 0x253a404c2831011 0x13fc4834967860e) (w 0x25a62818708920f 0x14a24b5c16d08b9 0x10ea4b6c47708fa 0x11dc1ab84390076))))) (q (q (q (q (w 0x53422e496f88f6 0x13e027833092e3 0x62235cc4ff0d71 0x15422949738256) (w 0x11ec23c897588aa 0x5cc3ed845c92ef 0x1bc23edc47b08f2 0x3244a7497992da)) (q (w 0x25f6244856e92f7 0x1a224bfc157030d 0x1844b949818256 0xd6c1ab845f1082) (w 0x1acc21c484186ba 0x11ec23b81af0876 0x25ce1de84ec8d67 0x97a4c1c0c707a5))) (q (q (w 0xcc24c2c2eb0532 0x1024170498786b6 0x1a740ba87c500a2 0x11ec229845709fe) (w 0xec426c853f0de2 0x8a4115847908ee 0xb82028c1b3035e 0x13fc198805380a6)) (q (w 0x261a229c35b0366 0x14420b845312ee 0x11dc23c83b109b2 0x6cc0d782290456) (w 0x8fc141825c80a3 0x48c095868908a7 0xa0c0a449878306 0x4ac3448149847e)))) (q (q (q (w 0x262636f86730312 0x25e614c82a912f1 0x8d44c5c72b07a9 0x1a244bc825109d6) (w 0x263613186b50292 0xd941ec837f129d 0xf441ea833b014e 0xed418683c70786)) (q (w 0x26324c7c6b508da 0x262402f81491302 0xc74198800f007e 0x1b7c339820106b6) (w 0x5344c341498dae 0x11e427f814908ba 0x1354339820108f6 0x8ac028845f0dbe))) (q (q (w 0x16fa0a4c1b3035e 0x152c49883ed07e6 0x24024c0c6b508da 0x1bc24c3c0c70472) (w 0x260430381190552 0xf1c1e1831f130e 0x17418683b5131e 0x1a7426a86d700be)) (q (w 0x14422f86df0292 0x19cc0d981af0456 0x13d416a89848233 0x48c095845d0d12) (w 0x4640c38189029a 0x1a74100847b08f2 0x117c36f86730292 0x6cc0d7822b00a2))))))) (q (q (q (q (q (q (w 0x17c4c786d68233 0x19cc186833d00ba 0x117c36f8119063a 0x1440d981af0456) (w 0x11e435c40518d96 0x1e9c3aa411988f6 0x5340c7818b11ea 0x190a0a4c0510402)) (q (w 0x11e40a4845700a6 0x98c23d835b0366 0x1bc449b862e8293 0xbac14c82a9054e) (w 0x80423b847d031f 0x52616a81490d12 0x5240ca819701a1 0x63c344414980a2))) (q (q (w 0x1f6c13a823f059a 0x46422e81950662 0x52434e84ff02da 0x11dc1ad847908fa) (w 0x526028820108f6 0x524204887b04e9 0x63c394869c831f 0x1440ca83d109c6)) (q (w 0x1540a4831d0812 0xb542d240558dae 0x1b5c02a81190d3a 0xc740a4840900a2) (w 0x16440e0859a80ab 0x1384284816103f6 0x1ca402384af0962 0x1c3447a88690a7a)))) (q (q (q (w 0x1ad423682d50f5e 0x10240bd84430402 0x1bb423086df0292 0xcc208cc05108c6) (w 0x25aa02ac35b00aa 0x63e23d847909fe 0x1a7423c811908ad 0x1d8208cc051031e)) (q (w 0x63c34e8119029a 0x1540a4840900a2 0x22bc0ad856e80a3 0x13842848367038e) (w 0x2044267888109ca 0x1ad423684ab0e12 0xb5402886e70402 0x1bc4154868880ab))) (q (q (w 0x43431789370146 0x1bb411386130233 0x23d4177829900aa 0x80423b847d05aa) (w 0x11f408c405589ea 0x46614c84f508ee 0x52638484e11055 0x89c37681978956)) (q (w 0x7ee02886e70c26 0xbac100811905dd 0x46636b820103f6 0xb342d2c28504e9) (w 0x15602a869d0232 0x16aa08cc2990145 0xfec37685cf118e 0x1bc435a846d0a7e))))) (q (q (q (q (w 0xc84457833a8d73 0x1b9c21086b88643 0xfa4297836d00a2 0x93c1e383c9076e) (w 0x108423b8433085e 0xa9c14c80510dce 0xc3436582a90de2 0x1ae64b786df0d96)) (q (w 0xb342d282d50d39 0x1ae43b0c2eb0e1b 0x23c0fd46b98402 0x1014297853f045a) (w 0xa9c154862f0de2 0x6bc38682eb0532 0x1c3610084770366 0x1a74140823f04ed))) (q (q (w 0x154100890911ea 0x9c202ac6b90d12 0xa1c06847a7879e 0xd7a3edc6b90d12) (w 0x1f6c0c987f300d2 0x15414c81190486 0x10c202ac6b90d12 0x9820c9c1c1038e)) (q (w 0xaa417546b98532 0xa6c152838a8fb7 0x21ee37e86f48fe7 0xc1418684390dbd) (w 0x16b42e483a50676 0x257c1e8892d0816 0x11b419286cb076a 0x140c35a847b08ee)))) (q (q (q (w 0x22be36b80510dce 0x5fc22088190dbd 0x1bc2463c4770246 0xec426c853f115e) (w 0x8ac261847908ee 0x6cc0d78229011e 0x21443aa405580aa 0xc34328422982ae)) (q (w 0x8e42a3872e89b3 0x1a2409481888ca3 0x1ad4395828300be 0x3243f1472f8d3a) (w 0xfac28c432d865a 0x55c13547e38a0a 0x97c141822f0d3a 0x1bc4154868904c2))) (q (q (w 0x804175829912da 0x9aa457c0510dce 0x1a72428c15710a2 0x242616682d504ea) (w 0x25ae100877305d5 0x25be1418275059a 0x1cba4c0c0b90e55 0xfa40ac88790172)) (q (w 0x14d420e84510896 0xc943fd83d10812 0x135402886e70402 0x1540ca867309ae) (w 0x9d436586d7076a 0x13544bc82eb059a 0x25bc34482630402 0x203c0fd44d780aa)))))) (q (q (q (q (q (w 0x8b4115808f032a 0x1540d981af09ae 0x7ec36b44d78dae 0x6cc116808f0456) (w 0x25ac344408f835e 0x1b5c02a81950e1a 0x7ee26b869d05aa 0xb5411487a70f5d)) (q (w 0x7ec339822d82ae 0x14437384d70d3a 0x29c38141fb8dae 0x174228854b0a6a) (w 0xc14192833d02fe 0xb5c36f859f087e 0x4a4095812505a2 0x94412982eb0246))) (q (q (w 0x1a7411f868912f2 0x19cc11584d5045a 0x11dc23681b3035e 0x15410086b508f6) (w 0x8bc36b80510dce 0x8043b044d783f6 0x25043e2470d89ae 0x8fc14f848d0d3a)) (q (w 0x64c29486890de2 0x12d4386829912f2 0x119436f8421105e 0x11dc236847d09aa) (w 0x1b5c02886e70d6a 0x7ee02a84d703f6 0x6540fd8909011d 0x10ea02ac05509ae)))) (q (q (q (w 0x11ec23b81910316 0xe2c2fa408f80aa 0x23e04786de8317 0x20640c8c3250dad) (w 0x1b9c02a814d011e 0x14d4457408f80a2 0xed446383d109aa 0x64436b82fd08a2)) (q (w 0x61c0c1800f0246 0x23c339822b02ee 0x8041ab81b3035e 0x1443738055029a) (w 0xbf421f40518d96 0x23e281851a80ab 0x1fa20bbc1570f05 0x48c12b41958552))) (q (q (w 0x1236255882e83f7 0x15ba26ac1571035 0x134226bc4850906 0xa64175470d873a) (w 0x1d860ab88048e5f 0xf1a3d3c21305d5 0x22cc2174805861a 0x1fc1af48198866)) (q (w 0x21e6119825086bf 0x224e18683eb1125 0xc941dd840b07a1 0x22ce2a785e2915f) (w 0xe92463c88f05e1 0xc5c21945c78b8e 0xb444404909825a 0x11f4162893692d7))))) (q (q (q (q (w 0x1314410496f88ee 0x18bc4b7868892f3 0x167c0aa854a930b 0x262610984d0930f) (w 0x263628283d90a31 0x263e28382a30a35 0x261615282ab1309 0x167a4c8c39d0add)) (q (w 0x6f42b749938962 0x265e0b68274932b 0xab44ccc20f05d5 0x267606982929337) (w 0x10fa4cfc3090675 0x16424d0c47b08ee 0xd9426549a38b36 0x5824d2c4870a32))) (q (q (w 0x269e25889a39346 0x26a616b82d10b45 0x42a4d5c4ab08a1 0x13741d884150f72) (w 0x26ac376853f117a 0x53437386d7064a 0xb3413e827509fe 0x11dc1ad847908fa)) (q (w 0x1cba20ac28300a2 0x5b4339825b0426 0x1b9a397c23f0506 0x53439787b9903e) (w 0x1cbe11f828304f6 0x1b9a3f2c7e50e11 0x1cbe39784ff032e 0x434176481f882a)))) (q (q (q (w 0x25b41d882990c26 0x22f6376853f09ba 0x14423b8479103e 0x1b5c20a896f0c5e) (w 0x3c438886ca882b 0x207e17782eb01d6 0x85c339892b0c25 0x25bc317881f0426)) (q (w 0x105434e82d50de2 0x11dc23c88bd0de2 0xb544b7862f00a2 0x1b5c37884150d3a) (w 0x13fc0a687b8882b 0x1ee6141827d04ea 0x1cbe3dc82cd0e5d 0x1144273853507a1))) (q (q (w 0x5343738325089e 0xb3413e827509fe 0x824248444f8506 0x178c0c484270a36) (w 0x16ac02c80330532 0xed449680d104b6 0x8fc14186b508da 0x97409186cb0ce6)) (q (w 0x1902019c23f0506 0x1664365876510da 0x1d4c28d84210c0a 0xc9412e81190e4e) (w 0xcc0bd89070dce 0x98c35a81b50366 0x140c397823f0506 0x113c37c840b081a))))))))) (q (q (q (q (q (q (q (q (w 0x1462019c6d7082a 0xa7c4a08487022a 0x1a9435a846d05d6 0x45628185390962) (w 0xa7c4a083f10d95 0x454263851b0a32 0x1ad423686a50962 0x152a08ac5030a72)) (q (w 0x60c0c380c9004e 0x25940f4827111d2 0x16fc2d685eb096e 0x24b208cc6b508da) (w 0x464365844f876a 0x140c29c8389045a 0xb543e281150816 0x45620a80330d3a))) (q (q (w 0x24ac06880690119 0xb84143835b0366 0x102408a86730366 0x1054019869d0f8a) (w 0x190c37340338dae 0x11ac3be84d9029a 0x11ec1ad84790dbe 0xbf2046c4c30ce6)) (q (w 0x48c18089a10022 0x534139818309fa 0x1acc23484ff08ba 0x11f419886cb011a) (w 0xd741ad835708f2 0xa14339868908f6 0xa1433982130986 0xcfc19286e68023)))) (q (q (q (w 0x184c10880611082 0x136c26e83950762 0x14423b84790a7e 0x1b9c27f8454811b) (w 0x11ac3be84d9029a 0xbf436589a10dbe 0x19cc23d835708f2 0x440078115828e)) (q (w 0x2343768213035e 0x19cc01986890de2 0x84c08a4011850a 0x130c34481af02f6) (w 0x5344078708822b 0x644415845109c2 0x1f040c341198956 0x53433982130323))) (q (q (w 0x1b9c27f845d031e 0xd6c23c83310232 0x11242d8418f88f6 0x257c186882b1036) (w 0x1b7c1da86e70842 0x19cc23286cb08c6 0x11e429f808d09b6 0x14435a847708da)) (q (w 0x23637880330d12 0x1184034814b0331 0x19cc27f817312ee 0x6bc08c81150dce) (w 0x63c007803300a2 0x3e04686ed0022 0x43c2cf83a31275 0x23d417789850536))))) (q (q (q (q (w 0x23b43c182d508da 0xcc34482310d96 0x167c28587088023 0x44103820f02c2) (w 0x151c2a585790b22 0xb5435a846d0a86 0x4601986890f06 0x44060830f0e7d)) (q (w 0x9b406380c90d96 0xcc344823105aa 0x23437686f102f6 0x4a409586fe8023) (w 0x23d40c489850536 0x19cc14482130f82 0x9b406480c70022 0x3c34e823105aa))) (q (q (w 0x1ad4236808d0dda 0x3e37880330d12 0x1b5a008c9a70a79 0xfac365400f801e) (w 0xe2c29b84af06a2 0xbac16b82d11282 0x23628186b508da 0x14dc29c82d11281)) (q (w 0x1a940468207098e 0x1d4c1b686b508da 0x26a2046c5030a36 0x1841758189024a) (w 0x1c41af41158422 0x35c08a86131246 0x257c07e81010b76 0x1f441da83eb0c5e)))) (q (q (q (w 0x1ad423680cf0d96 0x1d4c1b683e900a2 0x1a2415485030a36 0x1bb414286730066) (w 0x43c43988c680a3 0xd442dd8583022a 0xed43eb83eb12be 0xdb435a846d0d96)) (q (w 0xaa4281851b0ea6 0x19cc0198689001e 0x1b9c0a689188233 0xb5c45a89970b4a) (w 0x23420a5c46d059a 0x12dc08780950122 0x14e417682eb03c6 0x16ec2c185f30296))) (q (q (w 0x1f5c1f5895f06a2 0x1ad423686cb076a 0x140c28d875306da 0x1a24154808d00a2) (w 0x6bc0da85110596 0x1b5c08c800f0066 0x3b4485895880a3 0xe241ec8605008e)) (q (w 0x1d44136853905da 0x8c416a87830f8a 0x1d4c1b680510d3a 0x3c28182a90a36) (w 0xcc34486b508da 0xce1c28350801f 0x14613a814d08a1 0x1ac2046c32510a1)))))) (q (q (q (q (q (w 0x8443344091821a 0x466270844c812b 0x152a0a5c06d01a1 0x5f43ba41738192) (w 0x574196418f85d6 0x7940f6844c82bb 0x6ce1178884835f 0x9420dac2510306)) (q (w 0x8c4175877502fa 0x75c006856c84e7 0xb2e0e384d083af 0x1c82196c30d0ec5) (w 0x10ca1abc791061a 0x1e443c784e7049e 0xd76060854a86b7 0xd7e1c4837f099d))) (q (q (w 0x105617882ab1351 0x1bec1e8804912c5 0x2502236c009076a 0x133c26684f1090a) (w 0x1f7416882d70a6a 0x94096818888ef 0xbbc07582ea88f3 0x31c064855488f7)) (q (w 0x136629f874c88fb 0x136e189886b0785 0x13f629f84050e69 0xfea28cc3850fcd) (w 0xfea2d8c5af0ba2 0xed4402434b8696 0x18be4b288808c27 0x167c320c9a9081a)))) (q (q (q (w 0x17b4317859e8c87 0x136c27085388bdb 0x18be2fa835112ca 0x17ac27484db0b59) (w 0x220428584b70526 0x18bc2bb838b01a6 0x15de1f5888c81a7 0xf0a317c48f0a35)) (q (w 0xa3c11e46698626 0x6240ef8162851f 0x12c0c24673830a 0x1a762e783fa8d13) (w 0x1ac609b81a50479 0x24a2359c53f0ca9 0x15bc2f186b58a0e 0x58a365c3eb0b56))) (q (q (w 0x24cc09b81870346 0x1b2c34e46d78ce6 0xa7c35a469d8b56 0x142c22485388d6b) (w 0x16442c686d68dbf 0xd42373c5470aa2 0x1c2c23886ed860e 0xe0c1d7840b05aa)) (q (w 0x61a1d7c3b507aa 0x1eca378c1851266 0xbba390c46f08ea 0xa9c12b4415882a) (w 0xe142b7472f8256 0x1cd617b87e710ce 0xd4239fc5510479 0x102c2068503089e))))) (q (q (q (q (w 0x14f41ed80328f1f 0xce2a889a90a76 0x1f9c37c81ed0e69 0x18be156862e8e6b) (w 0x1f623dcc2831019 0x164c36b47c182fa 0x1f462d585bf0b0a 0x1bc2406c2830e81)) (q (w 0x1b5a407c4ed04ce 0xbec18185850b32 0x13b41ed87d085f7 0xbee37380ad05f6) (w 0xc0c2c683db101d 0x31c2aa855106a2 0xc7c19a832505f6 0x1241b48009076a))) (q (q (w 0x1f462a980ca85f7 0xf4437d830f05f5 0x4dc0c142fb876a 0x15bc14f869c826f) (w 0x1ad42cd469d87d6 0x19cc2c885c58b8a 0x824109869d0656 0xbc0c4818503be)) (q (w 0x253a35ac3690052 0xf1a407c30f063e 0x184c1da83c505f6 0x184e10987dc85f7) (w 0xca17dc86705f5 0x54c2b740338aaa 0x3c405481f8656 0xfb41f9894e9017)))) (q (q (q (w 0x9443b4841817a 0x94015818890d7 0x8240c5896490db 0x2104236886d0426) (w 0x14f43d7838503d2 0x29c004822d05aa 0x1bec1da83d10092 0x1a820c5c86910ce)) (q (w 0x1f44447446d8506 0x1cac02480a710da 0x219c434818b0fa3 0x12417d80a70012) (w 0x21de37d83b507a2 0x221623a847309d9 0x1caa43bc24910ed 0x223600483d10092))) (q (q (w 0x21a416a888f08f5 0x29c2a8888d10ce 0x21dc1e1802d12c6 0xed41e880490012) (w 0x21de12482fb0df6 0x1bc440782690e8d 0x15442c6830d060e 0x1bec1da83d10092)) (q (w 0x4941528256916b 0x62417187ac917b 0xa4017825504ae 0x23460608980918f) (w 0x231c01949198012 0xce1e388bd06d2 0x167c44782a511e9 0x1f42463c54b0aa2))))))) (q (q (q (q (q (q (w 0x21a405380490012 0x34402c88b48fa3 0x62c14483c3005a 0x1a1c05387d104c6) (w 0xf4443b800905f6 0xd420c5c6fb076a 0x14f429d83850a12 0xbee0df81888513)) (q (w 0x80c171838b0511 0x14241c285b08fa3 0x61a43bc53b0a7a 0x164c19a832502c6) (w 0x1f4443b82d70b3e 0xb643a347d191da 0x4ac09286ff101e 0x12411880c703d6))) (q (q (w 0xf1c1b486fb07a2 0x94a3a3c3b5078a 0x22f401982350fa2 0x124004874710d2) (w 0x219c28886fb07a2 0xed41e283c706d2 0x22d40018032916b 0xf440248009078a)) (q (w 0x22d643386fb076a 0x21a43c1814f118d 0xed41e880490012 0x2e406088670df6) (w 0x22d448c88c78316 0xed41e880490316 0xc3437348b58df6 0x4a43a346e7805a)))) (q (q (q (w 0x24395474783d6 0x1bec1da888c9253 0x24ae258853c911b 0x24ce19a83250ce5) (w 0x1bfe11881250dfd 0x1bfa4b6c4a3087d 0x21a43e846ff8256 0xda437d83d10092)) (q (w 0x219c1da83c5078e 0xa8c39a47d184a6 0x8d412987d107d6 0x240948125111a) (w 0xf141e3836907a2 0x8d40194735876a 0x24433873504aa 0xf1437d83d10092))) (q (q (w 0x1f9c3774033876a 0x124468473588e2 0xcc446c0090fa3 0xce37d83b507a2) (w 0x1cd401988c70e8d 0xce004818b116a 0x14ea02bc07f00ad 0x16aa0c5c50b0516)) (q (w 0xda41fd85cf063e 0x1d1e2dd85c08e6b 0x13b445ac31f064a 0x231e1b487350a2a) (w 0x167a468c5c109d9 0x16fa4b7c20b040a 0x21e24bbc3f107d6 0xcd437348798546))))) (q (q (q (q (w 0xd0c1a546e7864a 0xd2e05389288687 0x58a4c0c3d10092 0xc7c19283510b32) (w 0x60c0a7859e930b 0xd160ab8344932f 0x2686060812903d5 0xa9414d888f132d)) (q (w 0xf0a4cbc23104a2 0xb4c2cf46ed8dda 0x84427682eb0522 0x25441a2810f0b82) (w 0x244cb82a9024a 0xa462be8231110a 0x20921a2c233111d 0x14fc0fdc29903f6))) (q (q (w 0x1cc24d3c49711c2 0xcfa0fdc49703f6 0x101431647318082 0xc1c193880e9357) (w 0x179c2e98342901f 0x218c2498845054e 0x17e41ee88bd04ae 0xd0e09583b5078a)) (q (w 0x612249c0450d11 0x124c1ea80470082 0x23b41a282ea8927 0x26a42e883fb054e) (w 0x1bba1a2c5bb0b5e 0xd1436e86eb134e 0x22f41f4830506d2 0xe922e8c3c5078e)))) (q (q (q (w 0x124c19f824f022a 0x242c2e4880f00ba 0xed41a885bb0b5a 0x84408741158172) (w 0x93c4d482eb05da 0x8440da4689824a 0x22fc166861109de 0x14fc126824b11c6)) (q (w 0x1b7434d89ab0a72 0x6d623a8471110a 0x2408ac3070229 0x22fc286801e8c23) (w 0x238c20e860d074e 0x102400fc8030a7e 0xed41e183e90066 0xf0c2d8836106ca))) (q (q (w 0x2fc20481b50c22 0xcc205840d0ba2 0x4520dac3b50012 0xb7c11546118dd6) (w 0x28404d810b039a 0x16430a83a90106 0xd9445083411006 0x18441e185b106c2)) (q (w 0x18c420280fb01b6 0x6d4375865d0d3e 0x10342e880bf0812 0xed400480330816) (w 0x1bbc08a41b5801e 0x80c1048642822b 0x1164344814d0306 0x17d421284ff08be)))))) (q (q (q (q (q (w 0x152c2a886e90af2 0xc7419285430aaa 0x241a0833b00ba 0x16c41b286f30dde) (w 0x1b8c35081150786 0x30405c81b50dde 0x241da85d1017e 0x456019840d0816)) (q (w 0x15541a888630cd1 0x213c24980c10172 0x103408a812b0686 0xcc00483b50816) (w 0x22f41b48344822b 0x184c1e283c707ba 0x16c20dac21306be 0x45e1af83d9022e))) (q (q (w 0xdac32682a505d5 0xd7c3c484d10a6a 0x1a2424941cd8426 0xd442dd85831216) (w 0xf0c20581cd06c6 0xd7c0da80bf022e 0x241da82130c26 0xcfa08ac1150066)) (q (w 0xac412b41b580ba 0x8d42aa41cd824a 0x17e412a83170c0a 0x8ae09583c5078e) (w 0x8d41a1c3831315 0xf1c12a822b062e 0x8ae0958009076a 0xf0c43183d907f5)))) (q (q (q (w 0x2fc48585d5061a 0x45409584930456 0x4560198009076a 0x173c1ea80c70a85) (w 0xd161b483fb0e6a 0x3a437f80c7015d 0x245c44289a10542 0xed41e2823104a6)) (q (w 0x31c1ea40af83d6 0xf74057834481d3 0x22144d083c5078e 0x2be1da8231122e) (w 0x2fc4428689132d 0x150c2bc854b0aa2 0x8c448b80af0172 0x2be4d08009076a))) (q (q (w 0x9b40ab85330cbd 0x2bc019434584de 0xd7c24840af822a 0x80c2f1811586a2) (w 0x22f432c85430aaa 0x94c11a82570252 0x174447889c8af3 0x153a2e8c5bb0ade)) (q (w 0x12440c385e30406 0xf543c48041008e 0x17441c1837f0712 0x8cc28d85790ba3) (w 0x22f4129883909ca 0x11422bcc5110552 0x15bc2de81530e72 0x5fc19f45d58b7e))))) (q (q (q (q (w 0x15e20bfc30308a2 0x241e283dd07e2 0x24cc1ea4579876a 0x124c2a385910e56) (w 0x2e406083b5049a 0xd0c4bb45e38012 0x3041da84930a96 0x20e41a1c0090172)) (q (w 0x93412585e30786 0x92e2bc83b50a22 0x245428f836b0229 0xaa441e888f0aee) (w 0x15442f483b5110a 0x2e406080091216 0x4562bc83c10496 0x15dc28f836b0ba1))) (q (q (w 0x49412783b5107a 0x22141e081150926 0x2bc2bc83b50496 0xf5208ac0090066) (w 0x15b4126c3830196 0xed4485800d06a2 0x3605c80c10012 0x1746193805d0679)) (q (w 0xfc410182130d95 0x178c4d482ea8bc7 0x178e1f883d90b76 0xed44428009081a) (w 0xf0c1a18125049e 0x15e41258885022a 0x4561da80af0066 0x124c11583430f21)))) (q (q (q (w 0xed408a812b109e 0x5fa08ac0af0066 0x31c1bf83890aaa 0x231c27683d50baa) (w 0xfc409282a30a2a 0xf1c0f583dd04a6 0x22144d087d7078a 0x5fe1da8231122e)) (q (w 0x152c2a887d70521 0x8c448b817f0172 0xcc4d08009076a 0x1dd20bfc115015e) (w 0x168c0a7877d03c2 0x2e415182b30aa2 0x5fc09581eb04a2 0x8c44d08885122e))) (q (q (w 0x241da80af022a 0x1fec19a86d6815f 0x1554056811587aa 0x32c36f83d482ff) (w 0x165c33985ad0ad2 0xa3c0c280090b76 0xc0178029047a 0xd442c6859702fe)) (q (w 0xda41ee80090b76 0x7861da83c5078e 0xbc01485950ce5 0x2b4065872b0ada) (w 0xe0c1c483d50896 0xf1c274800903c2 0x163435841e1876a 0xe0c1bf81b48457)))))))) (q (q (q (q (q (q (q (w 0x4249822b0b76 0xf741b481e1000e 0x241da83c5078e 0x149a0dac0af0066) (w 0x125c29f82c31016 0x786141865711c2 0xfa40f086130dd5 0x1bbc34d83b5078a)) (q (w 0x6d405786870dba 0x143c08d8778836b 0x14bc29388250362 0x8ae00786830e2a) (w 0xa6430682110a49 0x1b8414187ed11c6 0x46c405423d8d2e 0x125c42a88bf104a))) (q (q (w 0x1434465424b860a 0x1fc1d488a10216 0xa3e007865d075a 0x18404b80f505e1) (w 0xa3c4098615021a 0x20242f0841d072a 0xfa411f82830496 0xeac1d3889e812f)) (q (w 0x2094286841d028a 0x25c34f8497117e 0x8f4007830507d2 0x38418283e90456) (w 0x3d629f868a812f 0x42c08283e51195 0x1052115c00f00fe 0x204c30a823d821a)))) (q (q (q (w 0x8fc40485e10456 0x14fc32e869f0dc2 0x84411e422b81c2 0x15540528096847b) (w 0x241b485b106a2 0x11244d48880812f 0x6141ea8209111e 0xa406586730312)) (q (w 0x92e2cb8003005e 0x102404b822b01e9 0x2942d883e9015e 0x16b42b4824b0aaa) (w 0x10341a883b50b76 0x25e1b480090066 0x8ae29884ab11a1 0xce432681c50311))) (q (q (w 0x84c1158789099a 0x1f0a147c8850b76 0x42c05082dd05be 0x64032807f0136) (w 0x8fc1d888090bbe 0x1b8c35086170de6 0x29414780970d1a 0x15a411e824b0aaa)) (q (w 0x16ec2d683510b62 0x2bc2048009081a 0xcc1ee81b5110a 0xed41e283c706d2) (w 0x1cc41ea4097801e 0xf52050c38306fe 0x92e02e86f1008e 0x2842dd858d064e))))) (q (q (q (q (w 0xda404b80a18002 0x22141e283c707ba 0x2bc0198009076a 0x7843754097836a) (w 0x3cc07682f0836b 0x16342cb811483c3 0x1b9c1ea4115814e 0xb400483b50e56)) (q (w 0x2842dd8115051f 0x241da802d060e 0xa464018600822b 0xfa420e88e3072a) (w 0x1a2c07a81150786 0xcd63438409076a 0x4541e181e1022d 0x1a1c19a81e18426))) (q (q (w 0x10342058009076a 0x1dbc0918492866b 0x221414180ab0e7e 0x4540d4c0090352) (w 0xb4206840b076a 0xd0c34d81148687 0x1a7a1a1c40d0816 0x2dc42044158a7e)) (q (w 0xd841b2801e8a2b 0x124c28a85b10c62 0xa0c406825d0246 0x2411f83e9076a) (w 0x1b7200fc3b50786 0x102400f81b5836a 0x7e1da83c307d2 0x195431085d10a29)))) (q (q (q (w 0x7c34d86970d3e 0x7e1da83c30012 0x174440685150c61 0x10540da80090a7e) (w 0xd0c1e183e9003e 0xcd4206840b076a 0x7c30981e0803f 0x10342058009076a)) (q (w 0x6d64588492803f 0x13fc08a87010dd1 0x34408d80590ef6 0x1a34350846d0ede) (w 0x102c206801f0dde 0x25c0578033001e 0x25e07882ee803f 0x14cc27641e191ea))) (q (q (w 0xd0e22f8438866b 0x223a2bcc0c71059 0x62410482130c82 0x17cc2aa802f0052) (w 0x103405085bb06a2 0xb5411685791086 0x8e419a85788b2b 0xcd41878554866b)) (q (w 0x6122fcc3b50b82 0x23a42aa802f0052 0xda41ee85948c23 0x241da83c5078e) (w 0x21b423d89308b2b 0xd0230ac0090426 0x1143784617804a 0x151c064815507aa)))))) (q (q (q (q (q (w 0xdfc19d45878b0e 0x9c40aa85548cab 0xebe16a8579075e 0x259432184750a71) (w 0x154423d82030412 0x32449a86150a96 0xb42c385eb075e 0x15e42068009076a)) (q (w 0x166a2c3c22d05aa 0x24c42f5886d0412 0x11c430a8515096e 0x1c2c11b8155029e) (w 0xb54004826d04e2 0x3cc07682ec8bd7 0x15fc08782ec8c87 0x13b428581ab0572))) (q (q (w 0x99c44285ed0b7a 0x61410182090422 0x24d4012802b10da 0x17ac06486150c86) (w 0x15e411685870786 0x241da840d05aa 0xcc057801f0b2a 0x6ae2128342803f)) (q (w 0x9e20dbc00f036d 0x3c3bd4279801e 0xafe00782be8687 0x129a160c00f0581) (w 0x3c3b344a7801e 0x5600780148aff 0x226a00dc00f0035 0x3c4874595801e)))) (q (q (q (w 0x159e00785668bdb 0x1e6a07dc00f01f5 0x144400f400f801e 0x21ac061461582f6) (w 0x6a434d465f91d2 0xe0c12541a98d0e 0x15742b085ab0b16 0x1c00080c30352)) (q (w 0x22d446a424b8012 0xd2c49883d50156 0x154c12645618012 0x19cc2c885970b5a) (w 0x158400180250056 0x2592126c24b0012 0x21b44a085390416 0x13b4498823704ca))) (q (q (w 0x5540a785f3066a 0x159432f85bb0b7a 0x140c1fa83f112ee 0x2405783b50f1e) (w 0x9960bd803307b2 0x30a19ac5071075 0xd442b287fb014e 0x612283c02d0012)) (q (w 0x55c2fc458b80fa 0x1e3c2dd80a10c22 0x102c00480af076a 0xfc40bd8033081a) (w 0x24fc227856e8bf3 0x2841474611907a 0xf0c2bb851f06d6 0x2f41fa82af0352))))) (q (q (q (q (w 0x2bc01983b5016e 0x15a2147c17b0012 0x13b21b5c0cb0b8a 0x1fea28fc59f0b7a) (w 0x113c126824b12c6 0x2bc205828f0a06 0x5ec0198009076a 0x824109869c8497)) (q (w 0xf0c125886d0406 0x2405783b5022a 0x113c019840d0816 0x456147817b0a06) (w 0x20e441082e310d9 0xed408a84710352 0x4560bd8615015e 0x14e41e1847104c9))) (q (q (w 0x45416a8587045a 0xcc1da840d0a06 0x43a08ac17b015e 0x84c1b541a980c2) (w 0x6241ea82030412 0xc01780290d6a 0xfc41e380a10f9e 0x2bc08a83dd078a)) (q (w 0xed40bd80090066 0xa7c15685d48007 0xbc40d481888497 0x178c28d8209038a) (w 0x5fc27688b50496 0x1e3c2c785990b06 0x284001840d0a06 0xf741e38009015e)))) (q (q (q (w 0xf141f887cf0066 0xe0bd83b5022a 0x20e411782830ee5 0xc34388850d36) (w 0x5ec30a80af076a 0x28616985a28007 0xed41e285f9078d 0x42a001c1150006)) (q (w 0x6dc2d980870f3a 0x35c12f8143028a 0x8bc14c80fd01b2 0x221436e88390c5a) (w 0x195c23a84710d0e 0xf143e783e90006 0x102405783b5022a 0x7c0bd86150066))) (q (q (w 0x1041ea400382f6 0x216c0c1401f830e 0x1ddc0014115903e 0x7a40f2882082ff) (w 0x92e281883f0306 0xac48484210ce5 0x9360618001004a 0x13b411d81150b45)) (q (w 0x10842188513091e 0xe0c0a8801e822b 0x158c2d5854f111e 0x2406189310aba) (w 0x5461868002803f 0x108408a8429085d 0xbac0f28984822b 0x164c126423b8306))))))) (q (q (q (q (q (q (w 0x190411d424d8abe 0x123c24085171282 0x16ec2f984350496 0xbba11dc3d9081a) (w 0x223c0f481870352 0x1e7c29c829f0ade 0x8ec09384291352 0x29c05583d5022a)) (q (w 0xed40038151078e 0x192420685bb0a06 0x160c0bf83d90006 0x5ec01980090f1e) (w 0x146c14f859c822b 0x124c215842d09da 0x9341e383170a96 0x103428185bf022a))) (q (q (w 0xcc1da817f07b2 0xc3248009015e 0xc1da87c902f6 0xa0c09186b8822b) (w 0x1a1c34d884f1072 0xc0bd80af022a 0x21c435741158a22 0x15e41ea8383061a)) (q (w 0x192400483b5018e 0xcc1ec8003022a 0x1abc06941a982f6 0x4543248009076a) (w 0x26742cd40d38006 0xbb4087857b0ae6 0x34c1c183d504d2 0x11e443582030422)))) (q (q (q (w 0x124c27484211262 0xf6400480af0866 0x6a41fa817b0066 0x4541da8151078e) (w 0xc240848f0a26 0x7a069c17f0a2e 0x34c0158429046e 0xf6432480af091e)) (q (w 0x6a41fa817b0066 0xed40a883c702fe 0x7a069c003022a 0x1e7c424829f055a) (w 0x6a40a883c701a6 0xed40bf83d907ea 0x19240bd80af0066 0xc3443f401f8006))) (q (q (w 0x7e001801f01a7 0x145208ac515078d 0x54600483b5036a 0x13c40d4c63901a1) (w 0xf6400485b10626 0x4520dac68d08da 0xed40da88270ba2 0xc2138009015e)) (q (w 0xcc206817f003e 0x25c17541b582f6 0x8ee1098477012f 0x114c31084fd0d3d) (w 0x13c41b681231312 0xca125c5b110c6 0x5ec00180090476 0x180c471869e8477))))) (q (q (q (q (w 0xa0c0a88804849b 0x8f411d824d047e 0xed412583f30b76 0x7c00184090012) (w 0x10340bf83d907d2 0x5460da817b0066 0x262434588e30521 0x16c418984f106da)) (q (w 0x238c300424b87d2 0x8ec2dd868b047a 0x6d40a8824b07e6 0x5fc1f483d9081a) (w 0xcc2048009015e 0x5460bd801f0006 0xc5c189897b075d 0x103420580030012))) (q (q (w 0x5ec16a85790066 0xac431417f82a2 0x17ac32185b1126a 0x15e40bf83c3078e) (w 0x102c20682d5045a 0x2bc01983b502a2 0x7c001817b0012 0x245a001c00301a6)) (q (w 0xe0c32a401f8462 0x4fc23288c88067 0x47c08d825c815f 0x4ec24d844081a7) (w 0x37c085415188ca 0x21643b240898112 0x5fe216813481bf 0x172a0dac4e504a1)))) (q (q (q (w 0x6ec175423b88c2 0x58211ec251129a 0xa942d1424b888e 0x125c220424d8536) (w 0xb14473426588ca 0xefa147c6e10c62 0x404296807300ea 0x7400985ee8523)) (q (w 0x6dc03b85ee8627 0x40407e80d901ae 0x119421c43138626 0x6c00a85c286d7) (w 0x6e09f823a802b 0x8ee18e88d70d51 0xebe10e8223036d 0xc4e31f82bf0625))) (q (q (w 0x3f403980d9036d 0x45a1dfc2bf0202 0x92c27643dd842e 0x10a609f89608497) (w 0xb7616f82dd036d 0xa44296837900f5 0x98427c813909b2 0x1bdc05188e70202)) (q (w 0xf4203dc287058a 0x35c07d40a3911a 0x183422d80208857 0x86034806f00da) (w 0x1b403480d70bed 0x111e31d80d101f6 0xc1434f80af0f2d 0x1ba4230843c88a7)))))) (q (q (w 0x209c09f83250ffe 0x203c08a446d860a 0x4561f683b5063e 0x241a23bc2a50591) (w 0xa9c2a44479848e 0x136611f89068937 0x13f615f87f5036d 0x144e48384fb0cf9)) (w 0x2afc16d0c45 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,5839167529),(2,1491011),(4,67),(5,103366375415977),(6,17614197995917986568899581996653780998),(7,1040433780048076967),(8,18777495628448103840467231110435495942),(10,8043708269822064345128),(13,1040457421158785193),(15,391858251249393671),(16,815244450481340432),(24,62871669684270893469147278),(25,6375989316),(29,13691822245),(39,13826056329),(40,7010591510953762545734),(41,999908530898452615),(42,8707894651364081696900),(43,891803995416363143),(61,1139531664151879837),(62,104465954168871),(68,8191336267255731339399),(70,463918594536169513),(71,8389492796),(72,62126567956497),(74,238713322386726929),(75,51131451834397),(76,125906363785385),(80,14905446627756328017964),(81,232759024658543927256024277013),(87,8892362075607160758441),(89,115461003124883),(105,12349513891),(111,88859848212345678522023959),(116,391858252256043027),(122,1157564204535644212),(125,999920074428227738),(127,8117490733720444027025),(136,1182075622925584638699248678375628351238979588),(137,936844941103079560),(138,2150165701131656988572114420383750),(139,307043285808316058171913666588),(140,67627347927078),(144,124804368744580),(153,10773132750418941878276),(154,10773348923201055662084),(155,722987208006830026910370938884),(163,810742502202318980),(164,508967237945319486),(165,12349415557),(168,1085493417432424617),(173,56628540227631),(174,56630687752199),(175,262460819745340580137078677510),(176,10847144907794660253702),(177,10847144912193109417990),(185,119989097627488584571437060),(186,819750800968704134),(187,56628540252201),(188,1035927981531652230),(191,88255606532848564664836100),(197,6308732987),(199,2287666511357753499685),(200,101158291316774),(201,55531914371117),(202,68727060865077),(203,62129319895102),(212,12348686404),(213,1085497268072390852),(215,56631426015279),(216,103915929854108),(217,1107989974219120679),(218,67623992074276),(219,102266259734690),(230,238715522013962260),(235,212945636320753039272520499204),(237,130306893258909),(240,418868853897297949),(243,30239925592079),(245,30240126828564),(250,7674777876003038544008),(251,1107986675685302447),(253,633901773564567414845756317716),(276,56629546901545),(277,122105677245192745599516722),(278,56630687752233),(285,69217755492009345446109236),(286,2028404387190916764624879892971526),(293,5963330505628775702391204922843142),(294,1819512527668027438),(306,9335137994714465509540),(313,279256165937225769),(314,104465954168998),(316,1040435979876753580),(318,1107989974287311029),(324,123314344733815953424924734),(327,76473413343025124688560156),(328,626473226597592430476898050193),(348,307041168527758110209454997532),(351,1139514621251829917),(352,851279847053607069),(356,454896551270432813),(357,508950742452011053),(366,105015642783906),(368,122058005921934),(377,119860593524820),(381,490917101146767368),(382,13691822212),(383,896305396087570564),(384,14631461010),(385,224307217989731),(393,76472675477768527733112886),(396,11953940565911115702276),(397,131957436039342),(400,56631426146372),(406,6936804533558808641621),(407,12027736550504854511622),(408,13826056326),(410,563003834994483255),(417,1107986675685302434),(418,1010189298707611369461237751830),(420,1031425481885761705),(421,243207025671061508),(422,8449455565305607004329),(424,15053020595190753755202),(427,55531511914532),(429,3726656680788855595061),(430,119989023840511190087385094),(431,62128782958640),(437,8892393618949312905385),(441,14832672933),(451,4058707082415199346758),(453,1842030525603495980),(454,7584014415),(471,1085469776657326242),(479,9335043388883439165585),(494,307043285808316058171913502737),(498,1139548704904274066),(522,1157564204669861942),(529,8892371076208741654664),(532,1031427681043259561),(533,999920074428227731),(547,67103500384765650224259124),(551,563017029469773901),(553,455616947260294931388566118454),(555,1071984270166769830),(557,125906229469331),(566,5111622836764806862328942440276037),(571,55528894382125),(572,1040432681274646675),(573,34088081924117),(574,15089828501749569347588),(582,62129320009815),(584,13429734148748914294828),(585,391858250309730311),(586,13429788191944442740780),(588,9445818464106941554893),(589,230282539526695490887528669190),(594,1135039063399170237),(595,105015844151461),(603,13503521126143398363182),(608,131957435981998),(618,463926292795285545),(619,2292182188181463838263381710028846),(620,1040432681274745001),(621,454917444139106381),(632,55531042119757),(638,9335043388884110295197),(643,144296839210555929981677800876960987185173),(649,8560329690579155214505),(650,262471398990104467994314973190),(652,68725785616455),(655,2474716445765130410654687773966380),(658,32988570296337),(673,1751936540138848260),(674,70126147164355522254413862),(675,1769950938648330244),(676,230282539526695494737429979142),(677,1787965337157812228),(678,122058542899357),(679,1751958533056086060),(680,1823994134176776196),(681,3318039),(682,1842008532686258180),(683,68726255394893),(685,9445872508951535780027),(687,8523251547150365376681),(688,11419163617271103519593435493305606745341693050884),(690,3350805),(691,5192923329041194566386265514852509),(693,3252503),(695,262470492037476332793191841836),(696,3350807),(700,47832917008403),(703,1139514621721690274),(704,3318049),(705,3350817),(708,3252517),(709,7010591510949131485192),(711,3350821),(713,3252519),(714,633901773896662832675353378978),(716,3350823),(717,1769972931565568044),(719,1783483730447679532),(720,14499402080404399087634),(721,1819512527466643500),(722,104465886945446),(725,14352044320389790793794),(726,14499618272979467206722),(727,14794766178158820032578),(728,307041169708493860410606764060),(731,3252549),(733,14942340130748496445506),(734,218259904036963),(735,14610298737421724516418),(736,222108194734179),(737,756685010740740136),(739,277330608654923736974124138512),(742,3318097),(745,3318109),(747,12950091770787864870978),(748,1026900988382969956),(749,3285359),(750,80273342496852),(751,1134987379439861884),(752,1080944183911415920),(754,80273342496854),(758,77380587633858430155210914),(759,819735405523927094),(760,1035908187637710950),(763,810728206269186100),(765,486444289657053225),(766,454900949786730532),(770,15053034108739421585474),(771,454900949786730537),(775,1035920832222511120),(776,20771662150582052961071254800949592110),(777,7584178217),(779,43985028685829),(780,851277648030400656),(791,68727664844845),(794,9445818460806795092077),(798,454893802491289620),(801,51131451678741),(802,12282306695),(804,68726255427661),(806,307042076661112988414421516332),(808,25994340339658275512434692),(812,2150098844208105591415721020260358),(813,8855504633851362640029),(830,8560329705973257527465),(839,454892702778163205),(840,77380587633869427754893516),(846,1393949039022843942170654325664417658666582044),(850,68727664943149),(852,1035926876180766772),(853,138553766846531),(854,14647138180723541983236),(857,1139543212245295261),(859,828762948898201733),(861,16106971203),(862,4612194980714644938793),(863,7584202769),(864,6308716599),(886,1010191111985696372254583668802),(890,56631157776466),(891,846777897163497605),(892,8389378110),(893,51682885672982),(894,6308913214),(895,17613609726801645568886776846857846788),(897,56631157776406),(898,8412706192894945697949),(899,1071984270166614182),(900,67077793439806),(901,60477300727830),(902,62129655357488),(903,34088551882774),(904,50583374045204),(905,981885336094474395),(906,8744567407048492089396),(907,1067421288924741716),(908,1153060609405583580),(909,60480052568134),(910,584377824689863841435209760933),(911,936835043887792261),(912,8389484597),(913,60479448473622),(914,262468981064678267941168398340),(915,6863004042621361627236),(916,8188051511),(917,2435213424755130548228),(918,135802304004277),(919,454892702174257172),(920,43985162919943),(921,103366442524819),(922,2515281262251981745013338680082460),(923,101708449873960),(924,33551491928950896100589612),(925,101712006660136),(926,9445872508949925167261),(928,1139511873076895901),(929,1044936279962443912),(930,1153060607593250925),(931,262474119626695511910847709250),(932,46733808001044),(933,62129319952446),(934,1153060609606459549),(935,3691298838),(936,32989040254996),(937,8389361724),(938,3691397158),(939,454896551270432809),(940,45633759518740),(941,13540387581146570522690),(942,2271904730338006202848682145497134),(943,36876370046356342671261740),(944,495452589698506793),(945,56826302738913760392159300),(948,76473782453557429774450736),(949,130300517498940),(950,32989040255012),(951,101167352160420),(952,9335097462319832735908),(953,101167217918013),(954,34088551882790),(958,454892702644117542),(959,846777897297813668),(960,8389492828),(961,3691421734),(962,68723033915412),(963,8855464076159572877366),(964,62129789599785),(965,563017031214342189),(966,4612235519708495314993),(967,123315045764144396350693442),(968,55531511914578),(969,1026919676791791668),(970,30240126844950),(971,1026920776303419446),(972,563017029805252677),(976,138001327235236),(977,508962286787174438),(978,101167217918125),(979,62126568210473),(980,990895282651799685),(981,9335097462319832473764),(982,6308741171),(983,51681207705638),(984,47833453846550),(985,68727664902197),(986,7674638263315883761806),(987,562996686692458525),(988,127006345191605),(989,62126433837088),(990,563017031214735452),(991,100063746179158),(992,4058747622506346389541),(994,8389378103),(995,7584186385),(997,68725181480989),(998,103366643876021),(999,562997787881611284),(1000,25692293401736602496196629),(1001,936845491261546632),(1002,67077793439838),(1004,60480052568102),(1005,68723637919792),(1006,7584178224),(1007,990895283725705373),(1008,33539064520742),(1009,68726725238869),(1010,508967237945180222),(1011,8389509214),(1012,68727060865084),(1013,563012082606833700),(1014,9445872497403912192181),(1015,633901771609009859601386586180),(1016,8523251547150365376687),(1017,1842030525804879918),(1019,9445872513900143747260),(1020,131956831281236),(1021,56630687973398),(1022,1022420481855627428),(1023,124806919266468),(1024,8449626707038779580580),(1025,43985028849681),(1026,55531042127892),(1027,122058542801041),(1028,1031424932129947781),(1029,76473819184913246393303202),(1030,139100503318685),(1031,262470492369558261266127536146),(1032,62129655570480),(1034,999903583230419119),(1035,122058140213423),(1036,88255311515560969450618884),(1037,56631627538470),(1038,9445872497403912102053),(1040,8389509182),(1041,1130533264211607716),(1043,1135032458745126981),(1044,125355601207437),(1045,60480052543575),(1047,60480052568151),(1048,45633893752854),(1049,1153060607593251003),(1050,3691388975),(1051,247725470047715335),(1052,16912310332),(1055,8187682863),(1059,307042983687532610109160570929),(1061,2287643990610569142309),(1062,307042983687456031321362907180),(1063,7181475876),(1064,463909248687333417),(1065,247725470584791078),(1066,9445872508950931742893),(1067,18777495623497855873748518408166719492),(1068,56631425687559),(1070,59380540940324),(1071,56631426277455),(1072,59380540940356),(1073,55531578957860),(1074,9445872497403912167588),(1075,876638),(1076,770107),(1077,22542538678277),(1078,26391030702085),(1079,12684083232),(1081,8389091360),(1082,1769964133459124242),(1083,2515281262554323830841842128633884),(1084,68723436593188),(1085,56631157776446),(1086,14610325770565971460142),(1087,7181475908),(1088,7382483003),(1089,16040583290),(1090,7181320242),(1091,2271899778577775274351287710793772),(1092,15053047628335000698926),(1093,170161456337568176345753891790966115942406),(1095,1819512527466668073),(1096,119860593524822),(1097,68726255476821),(1098,55530034888709),(1099,56631627382820),(1100,8560118013149324804231),(1105,990904630581108881),(1106,1085481871150817420),(1107,463926291117498400),(1108,77380144848956864486310063),(1109,128108541542441),(1110,463901001544548359),(1111,6912958551),(1113,1643872141999194156),(1115,727939573918184966781059522583),(1116,68727060881502),(1117,563012083211083824),(1118,29140078370836),(1119,9445872513900143747292),(1120,1035920279111000104),(1121,55531042029576),(1122,130298906689604),(1126,1062977070912282788),(1127,307042983687519092713074475045),(1129,55531914567716),(1130,68726054076466),(1131,1040457421293019305),(1132,4026982432),(1133,12684025888),(1134,91812442480648),(1135,7248584771),(1136,1139543212245614780),(1137,1139543211775852689),(1138,13893091503),(1139,125906699329705),(1140,47832447107091),(1141,29140413816852),(1142,46732801359901),(1143,46732935602205),(1144,563017031214538822),(1145,22542404427784),(1146,4026982448),(1147,12349415569),(1148,34087612186641),(1149,8188182583),(1150,68727060881463),(1151,9335137996365948010660),(1152,3691397142),(1153,3691421718),(1154,563005483322351657),(1155,1040432681274720425),(1156,454917444138770437),(1157,15089819494550180372486),(1158,7382720599),(1160,563017029805056045),(1161,8389361717),(1163,391858251249369095),(1164,3136189716049103593478),(1165,14832083004),(1166,59928753053766),(1167,68723637747741),(1168,101167352111270),(1169,1085464276951482504),(1170,15906414724),(1171,135802035544228),(1172,243207025469734916),(1173,62128715710511),(1174,563017029335531597),(1175,12349415559),(1178,215421516141055859897210675204),(1179,1139548160517439645),(1180,1153054010657841309),(1181,62127776063527),(1182,2515298598550835422096582739853378),(1183,68727664771117),(1184,262472003526792244406432153644),(1185,252559716987521837668862312452),(1186,262463237744553761983627837444),(1187,74357719601440899483492518),(1188,9076870067985376010409),(1189,1026913079789002789),(1191,262470492037476332790507159556),(1192,14905446626106859135008),(1193,454892702778335252),(1194,1153060608667254963),(1195,135252212621487),(1196,262471399174598936929398964252),(1197,67077793480783),(1198,3984951630218375176245),(1199,5839142991),(1201,19949194611138482535448580),(1202,13503521126143398363185),(1203,2150158272886700103058918511525892),(1204,68727060881470),(1205,901179),(1206,9335083949869669654692),(1207,14610330271413866733609),(1208,9076870067985174806567),(1209,549493036447842323),(1210,9076870068535266394247),(1211,119688268305299409180672066),(1212,563012083143811134),(1214,20771479616327491572077834781940203566),(1215,463901001410486280),(1216,28412966863737468869582852),(1217,423386199232012307),(1219,17613609726801645310645872814238875652),(1220,62129655382057),(1222,68726725271643),(1223,68726724976693),(1224,2292174755704786923710474099212332),(1225,14610330274165867102252),(1226,2150158270771006118243477641109550),(1228,62126568210477),(1229,68727060545581),(1231,55530706542662),(1233,262474118076930293647676858374),(1234,563017031214809165),(1236,222108462866476)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2689890,get4 s2689890 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2689890 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x158e21d82990ed5 0x9bc29982db0495 0x1554376424b84da 0x15ce05e80b70a2a) (w 0xc39686370685 0x9c40f481608aef 0x15dc33282d50e16 0xed41ea87fb064e)) (q (w 0xc333878f0b32 0x245c063854a8aef 0x96c1a1822f0cca 0x16419e830f0b0f) (w 0x1cb42bb83cf01a2 0x113c2df8637076a 0x199c205840d0a06 0x13fc4ab45778006))) (q (q (w 0x16743a786648b3b 0x1fec193866f02c2 0x16760ee859907aa 0xbac33282cd1029) (w 0xe9434e820d11ea 0xe5420e85410986 0x16419e833f061a 0x7742ce83cf01a2)) (q (w 0x1f2c1f4861d0582 0x17242bb82990ea6 0x140c3c7844f0b5a 0x18dc33383b50a22) (w 0xc206840b0812 0x8fc48086648aef 0xfcc38845b3845e 0x167430e83510ae6)))) (q (q (q (w 0x16cc12d857f058a 0x199c1da83d5064e 0x19dc206840b0c6e 0x161a2cec0030aee) (w 0x161e31b86670e5a 0x15fc40b847d0cc9 0xc3c1a885bf0b0e 0x34402c833d060e)) (q (w 0x15dc33b859d079e 0x102431b8667076a 0x11f6001840d0816 0xf0c08a820f022d) (w 0x17d43c78315096e 0x16642d685470b36 0x8dc02581610b22 0x9b4138844903d2))) (q (q (w 0x15de1da83d50e16 0x15e4206840b0cce 0xcf22c3c00305aa 0x167618783c7004a) (w 0x199c1da878f0aaa 0x101421545b38006 0x172e18789668b8b 0xcec2b983650b61)) (q (w 0x16cc2e583c70786 0x10342058667076a 0x161c1e780c90006 0x11f439b82d50af2) (w 0x13fc460447d8006 0x18dc39b86650686 0xf1c1ce86168b0f 0x151c2fa8315096e))))) (q (q (q (q (w 0x5842c885990b5a 0x14241c2844903d2 0x1ca4063853d0f5e 0xf44024800305aa) (w 0x161c18ac6fb076a 0xed4333847d07a2 0x1d0431444498006 0x364393447d8dc6)) (q (w 0x205c16080fd04c2 0x161e04c80d30c52 0x15da2d9c2f50b95 0x24206840b0006) (w 0x158a2bbc2d50af2 0xcea2b1c2610ffe 0x12c429c45d186ca 0xc344d484910bab))) (q (q (w 0xf0449f86110f02 0x140c22785bb0bce 0x146c21187868bc7 0x158414c82c1084e) (w 0x17bc011806d0dee 0x188434c892f0856 0x108e14384090c7e 0x11722b0c6b70be1)) (q (w 0x13fc0b682771106 0x2ac276841f0ac2 0x17c213bc23f014a 0x136431586530856) (w 0x191413b80c30046 0xc743fd83270846 0x140c143840907aa 0x406140238816)))) (q (q (q (w 0xfd401180a70196 0xed42f183c307d2 0x113c206840b0892 0x1e3c2b885650a06) (w 0xa1c2c340238012 0x4fc230856284ef 0x1fec13b87970d32 0x108e14383b5061a)) (q (w 0x9dc01083a308a5 0x164143830d067e 0x9de00e842a8043 0x108c1e7802101a1) (w 0x1c441e387cf07d2 0x10241da85030046 0x6a2010c449050e 0x242d88365050e))) (q (q (w 0xf54020833c8047 0x8c28a8327864e 0x103420583b50782 0x108e01080090892) (w 0xa3c22980af08f9 0x11b41998531127a 0x29c05583d509da 0x141c2e0855d0186)) (q (w 0xc1c18685bb0b56 0x1124143840d0816 0xb418280210012 0x2ae1da84230786) (w 0x209c40b857f0015 0x2e14380d30132 0x23dc057c3a30c05 0x10419f800b08a6)))))) (q (q (q (q (q (w 0x10242b9880f07aa 0x1124143840d0816 0x108c1e180210012 0x2ae05580b7076a) (w 0x24bc22d814b0bdd 0x2e143800b0f2e 0xf1a061c2dd0b49 0xed401080ab0016)) (q (w 0x24d2005c4490812 0x172c2ce83c70ae6 0x32416a8579076a 0x2c010c577079e) (w 0x2e205840d0012 0xb5c2b589771115 0x21a428186f90196 0xed41e8804905ee))) (q (q (w 0x131421a40ab8df6 0xa240f685c1096e 0xd1c1ed890d09da 0x8c1a085a10bb6) (w 0x15b42b885530786 0x2f4012802b0ad2 0x112439580cb061e 0xc9402482f710d2)) (q (w 0x1bec05380ab07a2 0x8e00583b512be 0x1b42f780990bb1 0x29414380d1125e) (w 0xc3402482f70e56 0xf4401183c7061e 0x112400586fb076a 0x26621084da8047)))) (q (q (q (w 0xf4417b83150045 0x111a005c3b50016 0x15cc30f86630e6e 0x1024001867b064e) (w 0xf1c005840d0816 0x8e1da83c307d2 0x1a2c38a841f06d5 0xcfc34283a310b2)) (q (w 0x172c407890707aa 0x1b42fb80a5048e 0x344322860100b2 0x19ec1da85e311ee) (w 0x1e4c182840d0816 0x198c33c8737061a 0x2ae011800b0006 0xfa41fa84470c3d))) (q (q (w 0xe8c07a841c8197 0x294407833f072a 0x180402c806d0bee 0x19ec47b80d10c8a) (w 0x235c2608948814b 0x29434640d389fe 0x2ac38883e90196 0x19e400186630e6e)) (q (w 0x8c005840b0812 0xb34270853a8047 0x1a0c01582750866 0x1aa411d896302da) (w 0x19e4331867b022a 0xf0c1e880490016 0x1bec1da83c7014e 0x29600187370046))))) (q (q (q (q (w 0xf44052823b0f25 0x198c1da86790046 0x82011c0030016 0x8c18a840b081a) (w 0x6a2005c00b0cf6 0xc9c1e3800d06ca 0xa14205800b076a 0x5a40b783128043)) (q (w 0x159c26984568047 0x105434f841d08c6 0x18c01183dd0c7e 0xd042ac831d0d32) (w 0x151c1ea87fb0d42 0x24641f883650c42 0x3405c80bf0182 0xc1da8327078e))) (q (q (w 0xfa420584090016 0xed41e180210012 0x14e426382ea8043 0xaa428d878b1352) (w 0x259417540238a06 0xe9c20e40a58a72 0x1f1c33a40ab8a7e 0xd0403180150156)) (q (w 0xd841b285590cee 0x342a3878f0c0a 0x3ec06d83271216 0x3041f4861d0856) (w 0xf1c1e180b9017e 0xed401086670c6e 0x102c204800b0006 0x71409a400d881a)))) (q (q (q (w 0x5615482570a36 0x8616e854d036d 0x2c00185030029 0x56186830f0782) (w 0x14d419f84cd0749 0x3dc1758041021a 0x7140dd81c307aa 0x4d42e5880f01aa)) (q (w 0x23b412b82350466 0x2c00183b5054e 0x15d42d685c90782 0xda41a8858f0b5e) (w 0xc3c17a840d0816 0x54065c5b1061a 0x102c1b483510b1e 0x5600682f5081a))) (q (q (w 0xbaa028c2cd00a1 0x244c00540d5907e 0x107429f85de81eb 0xb7408340f78856) (w 0x209c2ef815101ae 0x191418280f7080a 0x1984132864e81ef 0x3de18280f70236)) (q (w 0x1bcc32e85c50bc1 0x30a07bc64501ee 0x18c40a88265031a 0x3dc30d86330c52) (w 0x183a061c06d060a 0xe8c42c860d01a6 0xe5406184c310ae 0x203c02c83d5067e))))))) (q (q (q (q (q (q (w 0x2fc068890b11ee 0x2c1da87110172 0xc3c142881705ea 0xc1c1a8830d060e) (w 0x5407a82f50812 0x30e205840d001a 0x103420583690195 0x71424840cb85ea)) (q (w 0x8c28d8257085a 0x179c00583c10552 0x1034281844f0b76 0x244c00682f50816) (w 0x2bc34f40d38016 0xcfc01e826500e2 0x17bc020806d0282 0x203c3cb803f07aa))) (q (q (w 0x103420583b50b96 0x2e400682f5060a 0x2c05f86210b8a 0x1a8400a87110812) (w 0x56061863f01a6 0x95c0e2802f02fd 0x133201ec2a90a36 0xafc08040af8962)) (q (w 0x30e38f80710102 0x14fc33a83a30bfe 0x10419f8395083a 0x203c01f83d50b86) (w 0x187420285c50b96 0x32c1e280b9017e 0x5431b80d30cee 0x102c206800d05ea)))) (q (q (q (w 0x2c00183b50812 0x3042a58976801b 0x561e383c30172 0xf044bb85890079) (w 0x1f9c1c280150a06 0xed400483d10092 0x2e40608944802b 0xf14488818b007b)) (q (w 0x1240f680150ea6 0x2437d83d10fce 0xc1da85030df2 0x144a00ac00d0016) (w 0x1f441e8403f88c6 0xed400486fb078e 0x147a065c00d0016 0x152439582a5046a))) (q (q (w 0x21dc39a82d70a12 0x1241b482f5076a 0xc94186830f10d2 0x12417a849a81a7) (w 0x1bec1da83d101a6 0x32c00a800b001a 0x3405186fa802b 0x2c00a83b5078a)) (q (w 0xc0c4ae82c8801b 0xb642cd860509da 0x16442cc81e50a66 0xc94125826f04da) (w 0x1411883b5079e 0xd4200ac40d04c6 0x31c2aa85cb0ba2 0xc00a83d50b3a))))) (q (q (q (q (w 0x98c00283b5003e 0x1034205800b001a 0x341318005062a 0x102c20685ca802b) (w 0x98c002801f0786 0xed400a83c50172 0x1418a800b001a 0x157a005c00d04c6)) (q (w 0x20ac29c86e5059a 0x36239847108ea 0x1b94186801b0db9 0x19c423984711056) (w 0x5618280030016 0x5443f83490db9 0x11cc23a84ed045e 0x1a1c1da80030ce2))) (q (q (w 0x19c434382870016 0x3200ac00b0006 0x13b4118869b045e 0x5423983b508ea) (w 0x1cec00580030ce2 0x11d427682310006 0x2c00a8473076a 0x2e26084548007)) (q (w 0xd0a006c8170afd 0x5611f827b023a 0x1eaa00fc04f033d 0x12ec22a404f8276) (w 0x2ae20980aa8147 0x22fa065c3670675 0x119421d40d38a7e 0x128c0db40f5892e)))) (q (q (q (w 0x1ff43d581b681ef 0x6840f8857f069a 0x249421d40fb833a 0x4d61608260822b) (w 0x4ee29c84a908a9 0x3ee09f874301f5 0x1be20a0c83f015d 0x121c4be415185ae)) (q (w 0x1b4034812082d3 0x116c23280fb01ea 0x3c05140f5827e 0x3e27b850f036e) (w 0x1c1c1c783af003d 0x5b4483803f048a 0xfe16b80d4803f 0x9ba06ac207015d))) (q (q (w 0x7c40bc417f829a 0xfc41f5856e82f3 0x6a645984908317 0x1f520e1c2df04fd) (w 0x16c211dc40b0a12 0x92e1e383c5060e 0x86e110821b036d 0x282110c33108b9)) (q (w 0x3740db40a1859e 0x91405181b681bb 0x13fc16e827f09f6 0x9961ce85b08147) (w 0xb82144c1290dfd 0xa3e25f83910726 0x1e820e6c1cd0cb1 0x2c22c42c19052)))))) (q (q (q (q (q (w 0x40c20887128017 0xfa40fd42c98216 0xbd610f87d283f7 0x1f217bc4ff128d) (w 0xb4439c407d85ba 0x2332183c53b0a6e 0xb7413c430f88be 0xc560a787a28627)) (q (w 0x149a193c50f01ed 0x1932198c4a1080e 0x53c3c1434386ce 0xd261b88690868f) (w 0xafc29583270a5d 0x1740ac8186864f 0xd261a4852682b3 0x9320e1c1710385))) (q (q (w 0x10141934207840e 0xd360928250864f 0x1520e1c4ff0385 0x15603c81d300ee) (w 0x1de05883e30601 0x23b203cc4f90385 0x1740c340b1845e 0x6dc290805483a7)) (q (w 0x109427c81c3064e 0x21c0ff82208387 0x8fc40440878116 0x7fe14288988117) (w 0x2132180c2f90e49 0x244b14327837e 0x3d614380f486c3 0x5a2044c0170111)))) (q (q (q (w 0x11bc26b416988de 0x21e0fc808686cb 0x7a0fcc2d91101 0x219c3af401f88c6) (w 0x45e3ee811686d7 0x1eda03dc40500f5 0xd640444371856a 0xe7402f894e8113)) (q (w 0xd0e1a184ce871f 0xe4627784f904fd 0x821c9c1c70999 0xcf2010c2dd100e) (w 0x1f321c7c33b071e 0x1c1443243b5857a 0x4121edc405058a 0xb0449b43dd810e))) (q (q (w 0xb14202865b0202 0x152160c3db0a7e 0x1c7418740558946 0xa1400f43db884a) (w 0x15fc41981b6803f 0xfd627b852a87c7 0x1a420b1c04302c5 0xf6c47044158a1a)) (q (w 0x9ea1edc45f092e 0xbba08ec11f023a 0x47e4d482ed040e 0xc4a103c2d70ba9) (w 0x42a08ec4ff023a 0xbca189c4130106 0x6da211c3fd0802 0xe7426541f383e6))))) (q (q (q (q (w 0x10b610789a88857 0x19f2223c4050c49 0x882090c12105fe 0xaac2d142218636) (w 0x10b417842ff853a 0xe741b7431b85da 0xf821b7c4830612 0xf8620583bb0a12)) (q (w 0x24341a884830855 0xa8415885a28857 0xc6c0d1824c8543 0xe744cf411f823e) (w 0x68e1e7840b0b76 0x1da202bc06700ad 0x94a033c29905d2 0xea417942b18466))) (q (q (w 0x4643480108637 0x10b648188b70f05 0x13bc27b85010275 0x1ab41c2887c8277) (w 0x17721c2c3d70e46 0x3f4080807101ae 0x11261b1833c80e3 0x1c8c1e981ed0df9)) (q (w 0x4940884385870a 0x98c00282310256 0x102c1dd83d28223 0x167c2c9842c889f) (w 0xeec4c08384885b 0x5821c2c0090816 0x11ec128883502fa 0x15742c880c5054e)))) (q (q (q (w 0x8c400485430a8e 0x3120bec78305aa 0x31600485430aba 0x1344267848b1325) (w 0x114e2df896f073a 0x115e062802b04a1 0xf4a22ec3bd1305 0xd2e062834b077a)) (q (w 0x81a236c07f0591 0x11d612981cd09ca 0x154223cc28508f1 0x1744d481cd016a) (w 0xa9c0c18187024a 0x1fc04d41cd85ae 0xd140f2838a8137 0x31c474857908ba))) (q (q (w 0x8c431e8289077a 0xd160f587510382 0xd1423ec0c9106d 0xf2c11543458462) (w 0x142c440826d0a76 0x11f4144855105b2 0x124c4a7422b8462 0xb4184838512be)) (q (w 0x181c12b84eb046a 0xe16004812b0eae 0x5f2241c38b1111 0x8c43a882510056) (w 0x2d405d85508917 0x52c32285dc8937 0xa1425fc0030297 0x1e41df44c188f2)))))))) (q (q (q (q (q (q (q (w 0x62403086090522 0x84c32386c50256 0x105c08540798d9a 0x13f429580870523) (w 0x36402a81c305ba 0x1e421280fd0202 0x15600184ff0c8e 0x130433586250532)) (q (w 0x1e600182a7088e 0x36614284790295 0x52e3ab81b30ef9 0x105c209833105e5) (w 0xe44081810b01b6 0x15415f8171010e 0xc21284ff0c8e 0x14b404380f680ab))) (q (q (w 0x9fc1c882450592 0x732043c42509fe 0x88207bc1830252 0x9fc043846d0362) (w 0x182418980f7029a 0x2402a8625021a 0x19fc27f86470d92 0x109436682cd0426)) (q (w 0x43430440558006 0x15421184470626 0xb340a582f10d8a 0x364335821305d6) (w 0x19fc27f86cd00f2 0x36c17940558006 0x1e639e80fd0156 0xa6415384470c4a)))) (q (q (q (w 0xea043c53f0006 0xf6c18784390802 0x1c5c362842508be 0x7c3358087070a) (w 0x144413180550986 0x19fc32386c90886 0x160c087401f8006 0x47c25886bf0856)) (q (w 0xa9c00481a3049a 0x1b3436486c5081a 0x11fc06a842c8077 0xec230813b0a5a) (w 0x534364866b0022 0xa9414d82990f06 0x32424582a7088e 0x110c16a85791206))) (q (q (w 0x5f2008c0030d9a 0x44109834510da 0xa6c36480090d9a 0x15e448180c90916) (w 0x21c001844305aa 0x240c2bc80c90916 0x110c00f869305aa 0xa82008c0030cfe)) (q (w 0x8c43ab401f8936 0x1560bf84588077 0x21e09683110865 0x13c1d788a9036d) (w 0x119424b84f70a1e 0x36624f84dc81ab 0xbca07bc85507c5 0x154208fc52f093a))))) (q (q (q (q (w 0x87c018414b8926 0xbfc4a8417d835a 0x68e10182ee82ff 0x23ca0bfc17f05a6) (w 0x1f0442e41b180c2 0x68e16b81a28367 0x60a0e1c21f036d 0x12ac0d9416382c6)) (q (w 0x117406241b39022 0x1f5427186f4839b 0x88603280d0843f 0xa86256832b0e35) (w 0x12da0bec08102f9 0x11a2164c53703da 0x48c21f8441084a 0x13440c4830508fe))) (q (q (w 0x85610a80611006 0xc9427380df07ad 0xa0c00a40df8dea 0x3c40768750802b) (w 0xd1622b87508663 0x1bc143846101f5 0x5ce063817281f7 0x9bc16982cf1345)) (q (w 0xa418c43858e1e 0x3a21c8c33f0676 0x18c2ac8547077a 0xc741e7805480c7) (w 0xcfc014806280ab 0x24192815d0676 0x18e11883448053 0x21ec29883cb09d9)))) (q (q (q (w 0x1fea074c421105e 0x99c07443459062 0xa2074c81b068a 0x5cc45640298992) (w 0xb3c050859f0aa2 0x52616a814884cf 0xebe2bf881d07c5 0x169a1edc0a70189)) (q (w 0x9421f1c2190a9e 0x1644098859b0536 0x32423b81611286 0x8c43ba857904da) (w 0x10b609588d28857 0x10ce23984710899 0x261a220c7590789 0xfbc0624457829e))) (q (q (w 0x242a585bf12ee 0xa5c11281b688b3 0xc4c04181051246 0x19aa082c3a705ea) (w 0xd2423f898901f6 0xecc36380110a4e 0xd541ac84c3032e 0xe5436183fd0a1a)) (q (w 0x14ac086886e81f7 0x1b1c008874d0c4a 0x238c362860901d2 0xb5407d86cd01a6) (w 0x14341fe86c3083a 0xa0c006852a81d3 0x76406e8106801b 0x191c28685270bda)))))) (q (q (q (q (q (w 0x182206ec50d0a56 0x42c335808100c2 0x37440b82df050a 0x443638325067e) (w 0x1a4c20e8395001a 0x143432386c301d2 0x43404a400d87fa 0x19fc0018680812b)) (q (w 0x3a600185dc81bb 0x14e207dc30d10c1 0xc179410b8232 0xa7c4a041d99122) (w 0xacc1a64297855a 0x3e231800e8627 0x1a4a0e6c1cd0695 0x8521a4c6950006))) (q (q (w 0x104400642158746 0xe2c2f48494801b 0x9e40fe82f68697 0x4820b8c1ad02e2) (w 0x5b40ce81ff00da 0x2012090c479050a 0xc3a0d6c42d09ce 0x3a42f241fd892e)) (q (w 0x6400e801303ff 0x661b485d08027 0x103a00ec36d12b1 0xb5438542798bae) (w 0xd36259827885ef 0x8c405c80c103ad 0xe8e1c1856e86b3 0x23d21aec0b906b9)))) (q (q (q (w 0xece28182d50f1a 0x139c1f48745085d 0xe4e1078392881f 0x76c21f81d10fbd) (w 0x7260e4880083a3 0x2220edc4ab1055 0x12bc3f340898826 0x24ac2d1442d86be)) (q (w 0xe5c3c4443f9352 0xadc28d446d895e 0x1b0a15bc38b02d2 0x1942f24473861a) (w 0x1b42f2406b80d6 0x2fc3a4447980d2 0x6bc453448b91da 0x148c12d44938842))) (q (q (w 0xc7c2dd449589f2 0x127e10987da8937 0x71e0e381bf05e1 0xc62256c2a308ad) (w 0xe5c132431986c6 0xf1418281fa84cb 0xabc46c41fb878e 0x166c2bd810e860b)) (q (w 0x12de48d841c86c7 0x121440881bb10b9 0x130611b8456890b 0x9ba105c20b09a1) (w 0x131627583b908ae 0x1f921c8c5b70721 0x216445644c98956 0x3ec04c88ce8997))))) (q (q (q (q (w 0xb2429d409991a6 0x26e032809a8593 0x13e2128461009d 0xe601c837705f9) (w 0x72e14a81cb03e5 0x7ce1dd83bd071d 0xa5635284e50625 0x521bbc2af0c49)) (q (w 0x50c4b644d389fe 0x14a420c852c89af 0x20c1d4809c8833 0xe241ec875c813b) (w 0x14ec29c81e3098e 0xdb4288883905d6 0xaa43a985030f66 0x91612284a6898f))) (q (q (w 0x125c0d5837303f9 0x129e272875486e7 0x146c052836d0eb5 0x14741ec85030ea6) (w 0x208437c83890a06 0x13661ce8278814b 0x15443c0830b0195 0x12d439c85a30032)) (q (w 0xbac0df851a8197 0x1114135430b855a 0x32c1e58237066a 0x1be42bc83450816) (w 0xc94131800508e2 0xeec065433582ba 0xb6429a845d0dea 0x11c4192815d066a)))) (q (q (q (w 0xcea065c263000a 0xe341c084910622 0x247219ac4710b76 0x6600c878106ce) (w 0xcd41c087310a95 0xf441dd83bd0ade 0x25042f487e707ae 0xcd62d1838b0b3e)) (q (w 0x35208dc11b075d 0x11bc1a540d58026 0x3e277800e868b 0x4121a5c4710905) (w 0x13fc13d41058826 0xd660048358875f 0x85217cc2f90989 0x23d434a421582f6))) (q (q (w 0xffc208841c87af 0x22143a384ec888b 0x6c09f81148907 0xfe43c04115884a) (w 0xd442818169056e 0x1b1215bc5ab0b9e 0x4021fcc6d10006 0x60a262c405058a)) (q (w 0xa2c13644db90a6 0x43447c428d851a 0x13f600186c689df 0x1d4a283c3830a31) (w 0x1f9a289c0eb01da 0x11421bfc38106fe 0xf9a0f2c1e503da 0x99a1c0c0db07fe))))))) (q (q (q (q (q (q (w 0x7c0f5426782b6 0xee42d9401f8eda 0xf161e483c5076e 0xf9e36780030db5) (w 0xf24402836d0601 0xfc42e343ff861a 0x112419f451587d6 0xcce19983d08893)) (q (w 0xc2618485570681 0x4b420f89710309 0x1ec4136441f810e 0x70e11281c28a33) (w 0x17a41a884910fc5 0x124602f8894844b 0x124402f831d083d 0x77c0f18450863b))) (q (q (w 0x89220fc1e505de 0x122410542258716 0xf1e18083c68417 0x1d42228c14f09b5) (w 0x10044484489856a 0xda43cc449187fa 0x55c253853889b7 0xb64149451f85aa)) (q (w 0x52149c50b046e 0xea40fa401589e6 0xb6611c84c083eb 0x7ba1c0c4110701) (w 0xc36641ef906a 0x13ce11a89728983 0x1892285c2b5011d 0x1b4a290c6270006)))) (q (q (q (w 0x118c09044fd89fa 0x148e2ca80dc8243 0xacc04781c504ad 0x3c1b988be8a4f) (w 0x13943d9400f809e 0x14a6202852e809f 0x2562027c04f04a5 0xa6c3ab453190c6)) (q (w 0xc3448245338466 0xdac18f83348a8f 0xdae1188784866b 0x284064802b0aa1) (w 0x23a4128825308ee 0x98c002877504de 0x11c1ac426f8462 0x9ae118826d04d6))) (q (q (w 0x1413682d904e1 0xd9438642d984c6 0x12c425781930ade 0x14ec29e84e10a12) (w 0x64e13180050d82 0xc544a981550079 0x8c414d82a50efa 0xf61098263000a)) (q (w 0x12b218ac40103b1 0xd6613180050566 0xbaa256c76301b9 0xe2413c454983be) (w 0x12ec21180f684f3 0x13a404344b98972 0x1d52043c26d05b2 0x3b412942d99346))))) (q (q (q (q (w 0xabc11883050ea6 0xd561aa8414860b 0xada12dc25b01b9 0x7e44d2840d05b6) (w 0x140c48687e71042 0x90e12180dc83f3 0x1056258883f099d 0xbc43d981bb0369)) (q (w 0xafa0dac2a5038e 0xbcc39e8075114a 0xec429f80ab088a 0x111607084470c8e) (w 0x12ee00881970d8d 0x92425d454d8d86 0x3f225dc6c30d9a 0x36c25d80dd058a))) (q (q (w 0x12ee0708447059a 0x1d4262c4c501b9 0x1b34166854c8aa7 0x1940fa454d8492) (w 0x111c32383bf00e2 0xbcc04182c501c2 0x1962a680dd0aa6 0x26a179c3ad0635)) (q (w 0xbcc20981d900ea 0x1074032829080eb 0x38422382f300ea 0x42203ac07f088a) (w 0x1d420880db0976 0x1c403ac44500fe 0x38422380dd058a 0x106c00682f280e3)))) (q (q (q (w 0x36c25d810680ff 0x3fc0ec40db888a 0x4240408083057e 0x35c06181fe81ff) (w 0x191c06d806501fe 0x3842238075088a 0x87c363406580fe 0x19420486c30022)) (q (w 0x111436680710492 0x136c1ce834080cb 0x120c05683d480e3 0xce42a581e503e6) (w 0x114c4d288bb066e 0x12c441f85d5082a 0x1741c68503034e 0x262203ac00900be))) (q (q (w 0x5a430982b7073a 0x1d6004838d00ea 0x13b44c484810b79 0x168c2cf8551015a) (w 0x5441e983370416 0xeec20583d1043e 0x1742818075069e 0x37203ac00900be)) (q (w 0x96406e407f8272 0x30e12e80dc815b 0x37206dc27d01b9 0x98406e40e184be) (w 0x41e14380dc81ff 0x372084c13d01b9 0xa0c06e41398502 0x54611f80dc827b)))))) (q (q (q (q (q (w 0x3720d3c24101b9 0xaf406e41f38576 0x4fe09f80dc8417 0x3720a1c14301b9) (w 0x9240a34145828a 0x87e16280dc828f 0x37211fc2c301b9 0x1fbc06e42418efe)) (q (w 0x9763d280dc84b3 0x37212fc57f01b9 0x1ff406e41f783ee 0x9f63f680dc84c3) (w 0x372140c8e701b9 0x116c06e42838ede 0xa4635980dc850f 0x372045c08b01b9))) (q (q (w 0x203406e42bb9016 0x6e00d80dc857b 0x372161c73301b9 0x1ec06e42c58852) (w 0xc6e39680dc80f7 0x37209ac13501b9 0x3d406e4337924e 0xb0616080dc81eb)) (q (w 0x421a7c3b501b9 0x46c06e40118492 0x3de07b80dc8237 0x372124c77301b9) (w 0x125406e43b58f72 0x45608a80dc877f 0x3721e8c4d701b9 0x5406e43d389a6)))) (q (q (q (w 0xcb619680dc802b 0x1a3a06ec4b901b9 0x1be218bc3170e92 0x9e6281853904f2) (w 0x10561bf8507067d 0x2652214c4c30429 0x13344c6828b107e 0x1f9c410808f12b6)) (q (w 0x1522145c503134a 0x382222c26f0142 0x15420f9c1a703e6 0xd320e9c45703a6) (w 0x1d4c41086f907de 0xd341fb8752869b 0x6fc047434d855e 0x6fe09282b30306))) (q (q (w 0xbea0e4c1c90f69 0x85436c42fb824a 0x189c29486da88b7 0x125614c82a70552) (w 0x30a25cc2d504d5 0x7b43ba44bb8246 0x81426781ed83d2 0x8840d8860a89a7)) (q (w 0xb0c09181450bca 0x11e4068422181fe 0xa641104287850e 0x884140866c8443) (w 0x90c25d42218532 0x34402c806b030a 0x12ee11088d8830b 0x4ec36d837301a5))))) (q (q (q (q (w 0xb9c36c845f014a 0x55c0c486d30426 0x30c0c28123029a 0x34402c806b0486) (w 0xa1c33686a70daa 0xf5a1b9c4bb0442 0x8841b9860b0422 0xdce13182870cda)) (q (w 0xb3413a814d0321 0x6120c8c21105d6 0x544325825d00fa 0xdcc34a81910c16) (w 0x1f611082870cda 0x9c402482390199 0x15ac0ab88510eaa 0x33616a859f0696))) (q (q (w 0x15520c2c5030669 0x7142664045808a 0x646152820f04a2 0x24aa107c04b02bd) (w 0x14fc20e422185ae 0x6ee0dd876c84a3 0x7ea143c0bf0881 0x7ee05f88ed09d6)) (q (w 0x46641f81df0231 0x20820efc0030cd5 0x11c3874335896a 0x30418b40478eea) (w 0x1384462852c862f 0xcbc46143738a02 0x16e440c8001004e 0xedc1a885ad0b1e)))) (q (q (q (w 0x230a197c4e711a6 0x19b21bec34106fa 0xff418a41df83be 0x5160a282fc862b) (w 0xd4c0188085036d 0x140e985a28063 0x49c1ab44bb84c6 0x90c08480e8899b)) (q (w 0x3a6083825b01fe 0x340448423023d 0x47e03d800301d2 0xc34256840f04b1) (w 0x10241ee811a84b3 0x123429d80ad09fa 0x13e428083e505aa 0x2b636183f50a56))) (q (q (w 0x1b3405680890629 0x1b0c074811f002e 0x41c03d831b04b2 0x44c029401787f2) (w 0x244304405380ae 0x5bc20b841b00a6 0x1ec074852100d2 0x13f429f84c10006)) (q (w 0xb5429f84c1091a 0x12bc197405384c6 0xdcc40285390e12 0x14841f483f30c86) (w 0xc34083807b065a 0x14c36186d50db2 0x5ec00283f905aa 0x5e13180170a7e))))))))) (q (q (q (q (q (q (q (q (w 0x764029c41b06a9 0x248c1d483ad062a 0x182c03780810226 0xbb4175810d0402) (w 0x87c14c862705aa 0x15e00b801304be 0xea4179831500a5 0x86c04081131246)) (q (w 0x97c105860900de 0x4c46d810d0006 0x87c290801700ae 0xffc3614017802e) (w 0xb3c13540538daa 0x14c361835d0b3e 0x218444b83210262 0x10840ad84cb08e6))) (q (q (w 0x8c423b8263000a 0x14e36a83f9002e 0x12e021804b1185 0x12c4a182d304d5) (w 0x1418b80b90f06 0x29c1c2405784c6 0x1b0a003c231000e 0x1b6202bc17b00ae)) (q (w 0x14fc01985d3087e 0xdb424a85b107f6 0x139c1db842f08fe 0xa6c36188050792) (w 0x11cc02b88eb04a6 0x11dc2888263000a 0x1b541fc80170462 0xef43fd403380a6)))) (q (q (q (w 0x98c002826704d2 0x434014821880a7 0x15e40b980c50b52 0x14c28c82ed05d6) (w 0x56c0ae8325105e 0x1112014c263000a 0xb54023842b0aa2 0x9bc0988029000e)) (q (w 0x98c00287510eda 0xc364823108ee 0x1fe429f8078800f 0x111c00884fd105e) (w 0x1c14c82a70a42 0x5c1fc80330006 0xa3c18e400782f6 0x21c22981730636))) (q (q (w 0x111c21182ab053a 0xa640018263000a 0x62419c838e802f 0x48c02a806708fa) (w 0xc6c1df822f09f6 0x98c002825b01fe 0xe3a014c2990426 0xce1e781730622)) (q (w 0x102c00b802904f9 0xbbc14c838d0326 0x11ac36682130f4e 0xc16a85790d92) (w 0xde40be401783be 0x18241d888a509ba 0x87c17582010422 0x77c13e80f70532))))) (q (q (q (q (w 0xc2014c53f0006 0xe9c30481c301b2 0x1014223842309de 0x5c29f80dd0052) (w 0x13f416a8013069e 0x1c0ef83f909aa 0x5f417040178006 0x15bc0ee82e08053)) (q (w 0xaac14e83e106de 0x1e9c17780e501de 0x20c01486cd0426 0xdec30482f30826) (w 0xff4223842309de 0x141f484050802 0x77c16a86c904c6 0x32401940298006))) (q (q (w 0xaac14e808708a6 0x102c2bc8263000a 0xcc16085208067 0x84c3d3838d0326) (w 0x77c1fc82d50d92 0xbd2019c003000e 0x13bc30483b1019e 0x14fc07b82c10a42)) (q (w 0x5c01480330982 0x77c1fc82d50026 0x13f40088003000e 0x1c1fc81df09aa) (w 0x218c19384ba802f 0x114405c803d0536 0xec1ad83170bf6 0x8c44a581ad08ee)))) (q (q (q (w 0xa618686d503be 0x60417c80491185 0xd5c3c881d30aa2 0x3ac14e80f302fe) (w 0x2dc13180050556 0x13c41d24033817a 0x154402e834106fa 0xd5a01dc30d0b9a)) (q (w 0x28407682371096 0x84401d817f111e 0x2dc13180050412 0xcc13183d7017a) (w 0x1c0ef83f90daa 0xb3c26684ba8077 0x84c3d380ed05a6 0x2f4019803b0f76))) (q (q (w 0x1c1fc81df016e 0xb3c25d40338daa 0xdf201dc09705a6 0xec10988470302) (w 0x2424469842f024e 0xf2427383b9076e 0xb043138033100a 0x1b54361830d0052)) (q (w 0x14441318005002e 0x1e00381df07f2 0xec426e80dd09f9 0x130438b808d0a7e) (w 0x1444100821305ce 0x38200bc0030c8e 0xbac1368299045e 0x5c0c4812305aa)))))) (q (q (q (q (q (w 0xa4410a86cc8053 0xce001810d0a42 0x240c01980290c11 0xa60018007084e) (w 0xe341f089910681 0xaac14e8551005e 0x1b3417f80f101ca 0x53c13481fd05d6)) (q (w 0x25fc0c3812309fa 0x1c13180050312 0x32406380030d92 0x63c00f402f8052) (w 0x80c17482e7002e 0x140328521005e 0x1b24003842704c6 0x5e01480c90006))) (q (q (w 0x494094829b08ad 0xcc0c4818700c6 0x5c304810d0422 0x1401480c70192) (w 0xc364800704c6 0x117c3b084fc802f 0xec426e84df0952 0x130438b86090a7e)) (q (w 0x144410082130422 0x7e0018007084e 0xbfc155814f026d 0x442c6857d021e) (w 0x17c02e85510a96 0x23400b84fd00c2 0xb542bc82ef05d6 0x109c1318005003e)))) (q (q (q (w 0x5e00186c9000e 0x7e14c80110501 0x108a014c2d505d6 0x14fc47087f701aa) (w 0xbc26486cc805f 0x13f419282eb0532 0x1c00b81df0052 0x762014c2d50006)) (q (w 0xe401a800d013a 0x4fc00d81150ee2 0x1b3410b86090022 0x191c2128461001e) (w 0x8f2007c2010006 0xce13180050462 0x1b3410b88f70c11 0x57401980f5020e))) (q (q (w 0xba4213800f09fa 0x77c01482e70af2 0x3e0018007002e 0x6c01a81070341) (w 0x11840088115027e 0x14fc366819709fa 0xa410082e7001e 0xc003801703be)) (q (w 0xb5400f82ec801f 0xbc0cb86cc8037 0x13f416a82ed0532 0x5c0ef800f0036) (w 0x2502007c003000e 0x22e44d2896b05ae 0x140c35284ab12d2 0x6e4a08184802f))))) (q (q (q (q (w 0x7e2df85c70721 0xdfc259840d070d 0xbe16281de8053 0xd0419d80250089) (w 0xce16a84c6804b 0xd630480030c15 0x9fa01dc0070d29 0x11940e1861903e2)) (q (w 0x22441d5849909ba 0x14dc16684a90156 0x1404286850f0a76 0x192c45f871912aa) (w 0x97a01ec53f092e 0x80426e81fb097a 0x124431383a705e2 0x14fc24b864b080a))) (q (q (w 0xf43df40458532 0x22441d582510812 0x22fc280850d0156 0x14fc3618045007b) (w 0xf629f803c808b 0x182c0be828704bd 0x124431383a7021a 0xf41f484050802)) (q (w 0xa6432580450d86 0x1f409e8694807b 0x182c27782d5008b 0xf42024c1df0c4e) (w 0x70c0db809f0072 0x7ec024817d0106 0x13dc200855b0c96 0x3541d384050c4e)))) (q (q (q (w 0x14fc3fb88e10922 0x26201ec03d0d86 0x138c28484210d4e 0x12c0af82d70a72) (w 0x12a40bd896b0fb2 0x71426f84dd08ce 0x1c07d88d308fe 0x14fc28884c30daa)) (q (w 0x13f421083a706f6 0x2012024c03d0da2 0x2fc36888ed09d6 0x1c62025c03d0d86) (w 0x7dc430849108fe 0xb343f884fd0092 0xc3417882ed0402 0x96412f829902a2))) (q (q (w 0x14fc0038695027a 0x192c01e86d10d86 0x124424e87188093 0x70c018817d03ee) (w 0x124086860b0762 0x964105825f047e 0x192c15e813d0c4e 0x1b4400386950d86)) (q (w 0x9ea018c53f007a 0xafc4a5828502ca 0x14bc38c89550bfa 0x1014368864b092a) (w 0x77c09181208093 0x3ec2fd843509fa 0x12c313804908fe 0x1a5429f864b0062))))))) (q (q (q (q (q (q (w 0x1b44361830d000e 0x6840ef4031807a 0x12e49682248093 0x77a029c4fb04b5) (w 0x90c0614055827e 0x1a603481de80af 0xe3a03cc19d03bd 0x1e541cb8319079a)) (q (w 0x150c1ac84d30b6a 0x11f4094812b0222 0xa8c1dd83bd0462 0x1c424d833c80f7) (w 0x3142d1805f005a 0xa8c03d81eb08a2 0x138c1de83bb00c6 0x8c4189847d0012))) (q (q (w 0x13b428285ba80c7 0x1fac181831f073a 0xb40ab833d0682 0x14c203dc05f10d6) (w 0xc0c24087bd131a 0x1fec1c1850309da 0x152c0b9845d07aa 0x167c2d1838b00f6)) (q (w 0x11f40f5845110f2 0x235203dc2310626 0x4ac118859f0b7a 0x2261c4834a810f) (w 0x13943d6808d91f6 0x25e1b383448123 0xf6a04cc1630311 0x4f4068402b8056)))) (q (q (q (w 0x48c16e858a813b 0x77c0a8828304ba 0x43401a88f7013f 0x4f404e80590a42) (w 0x4c04f409d8026 0x27e09e80d100b2 0x34404f84bf08f1 0x27400a80b3027a)) (q (w 0xb944bc8780802b 0xe5420e84b707d2 0x27e411852c813b 0x1b22050c0030d45) (w 0x11bc0d440a78006 0x2ce1548248815b 0x7d205bc46f110d 0x78c08c4085810a))) (q (q (w 0x13e154804e817b 0xa201fc503007d 0x88c0ef40298656 0x1fe03f81de818b) (w 0x77a064c46503bd 0x118c0ef40cf88c2 0x36611381de81ab 0x77a06ec21d03bd)) (q (w 0x1b40ef406f80de 0x39608481de80db 0x77a074c28503bd 0x5940ef40eb8272) (w 0x3be0b381de81db 0x77a078c16d03bd 0x5ac0ef40f3831a 0x3de08381de81eb))))) (q (q (q (q (w 0x77a07dc19b03bd 0x67c0ef41078332 0x4460bd81748213 0x11a2089c17b028d) (w 0xc0fc411582f6 0x33611b80cc8233 0x46e15982fb011d 0x10e421e81d50225)) (q (w 0x54409e825a823f 0x13a428b84308243 0xf8a093c25504ae 0x7a40484131907e) (w 0x18bc1368271046e 0x24628182d511f6 0x31606280dd036d 0x44a09bc0f504e9))) (q (q (w 0x23c36d4037806e 0x4e61f781688227 0x3fa09fc2a51331 0x5e403c40e581ca) (w 0x91408441478092 0x2042084c27504f6 0x144264415d8686 0xecc05240518956)) (q (w 0x2504164415f85aa 0x1ee031807a82c7 0x2b20b2c2a30561 0xa7c1b1416786da) (w 0x42403c416b855e 0x42616b833480f3 0x1c6c3f381af0745 0x140c21087390a72)))) (q (q (q (w 0x123c097843082db 0x6dc03f8048825f 0x13607d80ef009a 0x1a4077c06d03fd) (w 0x9020b7c24701f7 0x3ae075823f00fe 0x9605c83c10049 0x1220bac1bd0595)) (q (w 0x1220bcc0d900de 0x7cc06e804d01de 0x3dc02b80c9026a 0x3dc03e404d80aa) (w 0x3be01e800680fb 0x13e0b280ad009d 0x3fa06ec0dd0091 0x10ec21e8375094a))) (q (q (w 0x3fe21280cf00aa 0xe5c02e8323067d 0x8e41dc84ec80bb 0x4436865882f7) (w 0xab400a87ba82fb 0xfc4056417f852a 0xc4a0c0c51d0a36 0x2dc4c741858462)) (q (w 0x7b429e40b7834a 0x101c451418d85b6 0x27a08fc11f05fa 0x13dc01c81d1006e) (w 0xd5a01bc52d0202 0x1d5c056409f8256 0x78c1a540ad8626 0xea41d681d8831f)))))) (q (q (q (q (q (w 0x79c49d81ee8327 0x4c0db419785b6 0x66e00982be8333 0x148a0cec01304bd) (w 0x4c15d419f8026 0x69600982dc8343 0x28a09ac0130269 0x4c01040a38026)) (q (w 0x41600981048043 0x1320d4c0130395 0x4c062404d8026 0x2d405d81d68027) (w 0x2f40c340b58462 0xb7c47240bd82a6 0x1d4c00e851a818b 0x3cc068401d8a06))) (q (q (w 0x9ec0b7807881e7 0x3a427f80d501e2 0x193410280ae80f3 0x12ac11d815c815f) (w 0x7b40cb415d8426 0x194304416f8462 0x2bc2b740658c4a 0x112c107844c815f)) (q (w 0x15bc0f28820832f 0x22bc00c85270e72 0x6be0b283250052 0x6341af850909b1) (w 0x5be41a820702de 0x38c05483df10e9 0x21a42c8875105da 0x268c0b0829b0526)))) (q (q (q (w 0xb5409f804702de 0x21a054c2310eaa 0x12240f5816500c6 0x120a031c347030a) (w 0x8ac1de80c7089e 0x23c3b684870252 0x1ea043c5030462 0x1ee00482b5049e)) (q (w 0x18c03d86bd010d 0x23a031c009071a 0x7fa03dc2b3091e 0x6ec47a408792ea) (w 0x12e401540c7854a 0xc141b5876d008e 0xae15482d51206 0x72071c421025d))) (q (q (w 0x6bc2dd89a90c86 0xa400c88af0ea6 0x4be1548003064a 0x22bc0d785130039) (w 0x4fe15480030052 0x6a0b0c2d102cd 0x1d4c01f82d106da 0x15ba00dc0a5011e)) (q (w 0x7c05b8061017a 0x21e40b640b78032 0xa400c80b70256 0x2de1928003115e) (w 0x38c08d8061003d 0x22bc0148019016e 0x1b52030c3250006 0xb5c08540b7814e))))) (q (q (q (q (w 0x5a05ec4b502a6 0x38e26187210d76 0x1b6a027c527009d 0x2401940318062) (w 0x1b6403c86d28217 0x54c019869482a7 0xce36c80310012 0x8c400480b511d5)) (q (w 0x9ea05ac2d5008e 0x2c607486c30162 0x3ec0ea81cf020d 0xb1c27c82470a5a) (w 0x13fc074811d04f6 0x2c4313840501e2 0x65436d84ff01e2 0x65436d803b0da2))) (q (q (w 0xee01986d30da2 0x2a054c0090151 0x3a427f80f102e2 0x2a2005c425019e) (w 0x1b4c00586950daa 0xce01d80330986 0xc36680790691 0x441f3403b8066)) (q (w 0xcc058c10b0153 0x654054403b8076 0xc01d86c50066 0x1e4005403b8066) (w 0xcc01d80b10692 0xce221800b89fa 0x1034205833112b1 0x1be4176846f06da)))) (q (q (q (w 0xaa4004808f0ea6 0x4fc0e3403b85aa 0xea03cc08f025e 0x2a61a4803b8006) (w 0x2a41f3800f0691 0x1b2400480788153 0x2e00580030552 0xbc4176820d1351)) (q (w 0x94422382a7021a 0x16ec2cb80df0812 0xd41ca839f0732 0x2402c806f067e) (w 0x130445780b704c6 0x13f4001832500a2 0xf9c05480e90066 0x2ac0ec400b8016))) (q (q (w 0x14629f84051272 0x2a4074800b01a1 0x3ea03cc02b0017 0x140c28e83e904ee) (w 0x1b0c1b886270552 0x3a420480d10016 0x1e600580790d2a 0xca428a80930679)) (q (w 0xd4448583c1004a 0xc1c25981b50a4e 0xfac03c87e71172 0x1b54004851d07e2) (w 0x140c36182a90da6 0x92a012c00b0066 0x142442f859f06ba 0x1d2c4b584e109c6)))))))) (q (q (q (q (q (q (q (w 0xc436c84ab0e12 0x31c01286d50012 0x11c369823102b6 0x1b0c477803305aa) (w 0x1bc06840478016 0xd2407486bf006a 0xc436c84ab008e 0xcc00586d3004a)) (q (w 0x1b62012c0950017 0x13f400880338062 0xd2400583e702ee 0x11c0158348808f) (w 0xee1a480470076 0x19c1d0839b015d 0x5ec08785010a12 0x7ac31e82890606))) (q (q (w 0x10142cf858106ba 0x148414d87f3049a 0xf9c0aa827305de 0x1e0c16a8213016a) (w 0x1b0c01580c702ee 0xd1c01d80090daa 0xf9a015c00b0692 0x12ac0314047801e)) (q (w 0xc36480470232 0x241a4803b0056 0x10a4005402b8016 0x11e20881d88077) (w 0x47c23f84f70831 0x84c27e81151022 0x18e20287a90016 0x128c25080470041)))) (q (q (q (w 0xde202800b006e 0x20c17e81c90041 0xdc1a984130752 0x10143d48063084a) (w 0x26c0ff40378056 0x64c06b80f90e3e 0x8404084110206 0xdc163819b034a)) (q (w 0xcc015803b006a 0x8636d85210062 0xd7415282210b3d 0x27c0d68607022e) (w 0x14cc0c48043061a 0x841fc812b0f46 0x1b0c10986d50012 0x2ba010c0330016))) (q (q (w 0x110402e836907da 0x1cbc45e84750916 0x23b405f82a70466 0x2436180330042) (w 0x262010c6d50016 0x154422c85970642 0x3041e084e90086 0x82408d81bf0172)) (q (w 0x60402780ad024a 0x151c288811304c6 0xfc13c82d10a06 0xaa43a983eb07e2) (w 0x8400580090d86 0x5a201bc02b0daa 0xb4401b8213085a 0xfac1f8803f04f2))))) (q (q (q (q (w 0xaa436181130ea6 0x144436a800b0012 0xb4409c40218042 0x142c3a9803f085a) (w 0x84c24f82b50012 0x73432c40378016 0x56409281290532 0x8440d888e10812)) (q (w 0x1484032844700a2 0x13f400686c90012 0x84001800b0022 0x2ec494400d8a7e) (w 0x139c1de88eb10b2 0x98c37a870309d6 0x112201dc0210056 0x7c211810500b2))) (q (q (w 0xec204840d11c6 0x22bc0068025006a 0x4427e80bd064a 0x1b240058009084e) (w 0x8400186cd0d9e 0x21741d88634801b 0x13f44558035105e 0x1b1409580110362)) (q (w 0x2c366853f001a 0x3601080030d9e 0x76c0ae84e90321 0x441c684fd0ff2) (w 0x1b3c0058009084e 0x3426180210006 0x4424684fc803f 0x1b3c006801f0d8a)))) (q (q (q (w 0x28a006c0210006 0x117c0dc81bf029a 0x2403084fd0036 0x2c00682a90d92) (w 0x8400186cd0056 0x13ac11a814a8023 0x49c43c85a3005a 0x4ac03d86070eae)) (q (w 0x147401f86c90012 0x8400185030552 0x237200dc00d0016 0x8bc2a8827f00b6) (w 0xeec2de84ed09e6 0x7408784ff0b3e 0x160427e82cd05a2 0x127c3dd842d02fa))) (q (q (w 0xdc01180e3052a 0x6c36280110426 0x3428182a9007e 0x1b24005802b0012) (w 0x147a005c0210006 0x82c2ad400d8956 0x2c03e40118016 0x1425581188037)) (q (w 0xf2c241401d84c6 0x1415b823704da 0x7e205850304c6 0x23c1e7828d00e9) (w 0x7c24388f100e2 0xe3400e85030df2 0x98c00281190962 0x21cc04687c4803f)))))) (q (q (q (q (q (w 0x112010c5030346 0x5a44c440238016 0x64439856e804b 0xc9420f8029115e) (w 0xae00580f68053 0xb60ff806d028d 0x98403480dd0339 0x3240fe88ff005a)) (q (w 0xd6005805500ae 0x2c026822d0d85 0x3642928608806f 0x1a41bb80490402) (w 0xd402b802d07ce 0x110c02a80c901ee 0xee00580370c4a 0xfe16a822d0699))) (q (q (w 0x10e1f3800f01dd 0xdc312803b007e 0x182201bc6c9000a 0xddc176810d02f2) (w 0xd402683e70c4a 0xd6005805501ee 0x4040a780390a89 0xa7c156818f0696)) (q (w 0x29437c83890532 0xb5436480051042 0x1b34363845f084a 0xc3c0a281aa8077) (w 0xfa4201878108fe 0x2c36686c70076 0xec1bb80a48077 0x1b1c22f80350086)))) (q (q (q (w 0x1b24366803705aa 0x2c0614035800a 0xee00580da806f 0x38201fc00b04b5) (w 0x2c12140438016 0x11e0058132808b 0x69a026c00b02a1 0x2c0a1404f8016)) (q (w 0x16e005823e80a3 0x67202ec00b0481 0x2c0cf40618016 0x19600582b880c7) (w 0xd82036c00b0115 0x2c0d0406f8016 0x1d600582bc80e3 0xc6a03cc00b0585))) (q (q (w 0x2c09a407b8016 0x206005833680fb 0xf4a041c00b0769 0x2c262408b8016) (w 0x24e005813c811b 0x15204ac00b03e5 0x2c02940558016 0x56005801480a7)) (q (w 0x15a03fc00b00fd 0x2c01740578016 0x26e0058120805f 0x3aa04fc00b01c9) (w 0x2c07f40a38016 0x2a616a81e08017 0x2ae01a80030035 0x1b6401a80030061))))) (q (q (q (q (w 0xda018c0350006 0x1a40248013009e 0x110c0158057005a 0x332009c0c900aa) (w 0x12d425987550616 0xc28182d50a3e 0x4c016c1570866 0x12a009c0350062)) (q (w 0x141c18584eb046e 0x8a416a87550212 0x1bac213850302ae 0x1401880130156) (w 0xc01e4013806a 0xab4044403187ce 0x29437c8821053e 0xdc0ee8110806f))) (q (q (w 0x12a4238845512ea 0x10a01ec0051042 0x53c14c81830246 0xb5401b80a50406) (w 0x117c16a803d09ea 0x6c36986d5084a 0x4c01880050006 0xac0054013806a)) (q (w 0x4c00186d88017 0xf6429d4013806a 0x13d402140318a12 0x4e0098348806b) (w 0xc041e1803104c9 0x1940ba839d0672 0x1752018c4b1095e 0xf616a814f094e)))) (q (q (q (w 0x13f2024c1170789 0xf9c364801d0016 0x4c261800f0006 0x1bc1e3400b8036) (w 0x48c0c4805f0672 0x19c01c839d087a 0x84c29084050202 0x2a41e2401b8532)) (q (w 0x4ec00d801d88f6 0x84c177814d02aa 0x109423682d50f4e 0x12ea00dc00d09fa) (w 0x1f8402f82390382 0xe60c387550306 0x17c25d82ab0061 0x115401a81230312))) (q (q (w 0x240414684a90472 0xa64002801b05ee 0x53400684fd084a 0xb543d3803902aa) (w 0x2c0098213007a 0xe040ec400d87ce 0x13e4022806b010a 0x228c04a80430332)) (q (w 0x116c305808d00e6 0x101407e80770986 0x4c3d3829907ce 0x6e29082d50016) (w 0x140403780490e51 0x10dc0c4893700be 0x14290801b0246 0xe40aa829908da))))))) (w 0x84c01e82d50f4e 0x341f3800b0026 0x6c6c30daa 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,712789),(2,1491011),(3,16980410423),(4,67),(5,125906295644200),(6,69217718346273987013869591),(7,16979255351),(8,1153060609002873019),(9,15369420912),(10,1499169),(11,4612194983466309967938),(12,8389238854),(13,69217718526438864910213148),(14,262468980880138758063955091462),(15,2535581006945561259397299883663401),(16,37783064393027074163810336),(17,15368634422),(18,2535581002109120070633542283280425),(20,37782843036619382939025440),(21,1515560),(22,4612190478216206934057),(23,125906699345960),(24,11327897832521199504295125270866523437732336812036),(25,8322416726),(27,37783064411067312673112110),(28,32038784970289036566798374),(29,135252682408119),(30,62126098341929),(31,12617973938),(35,1315075283132653572),(38,1499315),(40,15369347237),(41,15235252408),(42,15369281576),(43,12349374611),(45,16980091053),(46,103366442541220),(48,16980091054),(49,9445872513900143394990),(52,9195020328),(54,15369429125),(56,1139548706783551660),(58,16980041885),(60,12617973907),(61,16577429688),(62,101166748041373),(63,11611185192),(64,16577396900),(65,15503704247),(67,74357719601440902301761668),(69,1892535),(71,8389492796),(72,4612190477667524861974),(73,1515703),(75,37480722248666069948809260),(76,88859811120687052333850660),(77,1540279),(78,9445732833583627378721),(79,103366442131496),(80,712771),(81,139100503253032),(82,37783064411067312673112124),(83,876631),(89,101167016157245),(98,13893034159),(101,4612185974616713781292),(105,1139548160853319900),(106,132506789404712),(116,12416639016),(118,100617059360808),(120,127005875298344),(121,101166278287400),(122,100616522227752),(131,6789194543930004275240),(137,138545713561660),(140,37783101322572059034271799),(142,127005942538412),(152,302091223419552976038078513168),(155,855785096552177704),(160,67077793480751),(164,508967237945319479),(175,4612163456067411869751),(176,33853944789828779830001708),(177,4081202447737503581844080897249893733160566828),(181,37782842847445657124610064),(182,2535563674878353806357027938058284),(185,14647106643980540108804),(191,824227458869207081),(197,2535563671855448907461402672087084),(199,33854018585804027250221100),(203,2231327530823467925406092865404968),(209,3154452512),(210,12819292332),(212,12819341489),(217,508966138433806377),(255,9798992004),(278,56630687752233),(285,62129319927895),(314,104465954168998),(316,37782842978072038698663998),(325,4612194985665668923458),(326,33539064520726),(329,32989308706842),(331,309517049860838085356178350126),(336,508963389520404559),(364,2150187975286545033979992230658054),(379,7382425622),(388,68726255362056),(389,68727664525357),(409,423386199232225349),(420,1490998),(434,279807395833728110513388732462),(443,85770296262717),(453,1842030525603495980),(457,62129789444141),(471,1040432681274720422),(499,2064508),(508,1867876),(522,8389255176),(529,139103053660244),(534,68727060684848),(557,1080989810421997585),(566,7583948841),(578,62129320009773),(585,56631627210784),(608,16107044951),(621,68727664648261),(638,1884262),(656,1277980),(679,1751958533056086060),(713,3252519),(719,1783483730447679532),(735,14610298737421724516418),(777,7584178217),(791,68727664844845),(804,68726255427661),(808,25994340339658275512434692),(853,138553766846531),(892,8389378110),(916,8188051511),(924,33551491928950896100589612),(937,8389361724),(938,3691397158),(960,8389492828),(963,8855464076159572877366),(979,62126568210473),(989,62126433837088),(994,8389378103),(1004,60480052568102),(1012,68727060865084),(1013,563012082606833700),(1032,62129655570480),(1037,56631627538470),(1040,8389509182),(1063,7181475876),(1073,55531578957860),(1081,8389091360),(1097,68726255476821),(1135,7248584771),(1149,8188182583),(1150,68727060881463),(1167,68723637747741),(1168,101167352111270),(1184,262472003526792244406432153644),(1205,901179),(1229,68727060545581)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2689890 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0xc200ec2d50039 0xbdc146818900be 0x1400d800d0246 0x1e9c01c8155003a) (w 0x84c236803d05aa 0x1b0c36a800b0026 0x344cd816a801b 0x116c177803d0f4e)) (q (w 0x130c36a82d50426 0x1ca2006c0130016 0x140c08c801f0a6a 0xc00786c907ce) (w 0x4c0058005084e 0x7fa005c349001a 0x3a402a806d00ae 0x6a4083400d8016))) (q (q (w 0x3403480f5026e 0x2c01780e900aa 0x20441c98096801b 0x1eec0d1896b099e) (w 0x2c1098015084e 0x8a009c4ab001a 0x108a00dc00b04c6 0x2c0698063018a)) (q (w 0x172008c53f0022 0x44038805100b6 0x4600580930d9a 0x1d4c101820902c1) (w 0x2cc178808f05da 0x109c049801107ce 0x2c00a800d009a 0x4a006c01b0006)))) (q (q (q (w 0x1a8c363800d002e 0x6c005808b0d92 0xfa005c01b0006 0x9d4076800d80c2) (w 0x3a402680a3034a 0xa643dd87e907ce 0x2c36880150136 0x224c32482788023)) (q (w 0x6e07883ae8027 0x7607480ed1241 0x4c00fc00b07f1 0x8e16a86c30daa) (w 0x202009c6d50025 0xb3401d827501e6 0x1b0c015801f0026 0xcc00480230692))) (q (q (w 0x9c02086508047 0x53c0c381830eaa 0xdc010809105d2 0x2416a802d02be) (w 0x1b5401985030c5e 0x86361801f0046 0x5343ec88930e71 0xb3404182750da6)) (q (w 0x24c43986490026 0x1b0c0108349002a 0x140c00f80090c5e 0x1e404340138066) (w 0xa6404f807b00a6 0x12a427e80a501aa 0x140c18588210196 0x2416a800f07ce))))) (q (q (q (q (w 0x4c001802b0d92 0x1f403f811c8043 0x18bc014801d09fa 0x1d400a83e70a06) (w 0x2436480210692 0x4c00f802b0006 0x39c14981308043 0x247c3a982eb021a)) (q (w 0xf9c28183770616 0xc36482d5001e 0xf9a007c0130a42 0x3600e804d001a) (w 0xfbc041816d09f9 0x18bc3a982cd07ee 0x140c1bb891f10e6 0x3c1a48015001a))) (q (q (w 0x2401086c90a42 0x4c00f802b0006 0x2c00383e6801b 0xbb414c803e800f) (w 0x20c40d84fc801f 0x3c1668275029a 0xd240268093002a 0x3e009801f000e)) (q (w 0x4b40b980190b7d 0x63c1e7814f0306 0xdc206840b053e 0x1f140af88fb0122) (w 0x140c317822d05aa 0x58a00cc01f0026 0x16418484150052 0x18bc1c585f501a2)))) (q (q (q (w 0x4c00f88730a06 0xd2404980150346 0xc00486c90032 0xe009800d001e) (w 0xe00184c10025 0x1b0a006c0070d29 0x12bc14f82ad0316 0x208408987810962)) (q (w 0xb5436886d50902 0xc00685110012 0x62c349400f8016 0x12c4257829f055a) (w 0x1e1c3c0828b011e 0x2400184c30daa 0x26007800b001a 0x2600480110005))) (q (q (w 0x124c242896b032d 0x3600184ab0842 0x3e2a78585008d 0xc25581490011) (w 0x25ac1b281b28023 0x124c00682a10476 0x7c05380a1002a 0x441a480030956)) (q (w 0x3a400d400d8012 0x13f40038349009a 0xb340414011801a 0x13f400a821305de) (w 0xc0038349001a 0x416c40078022 0x218c217800f09d2 0x11c4258894109b6)))))) (q (q (q (w 0x208437c829f055a 0x242408781011e 0x1c00188fd0a06 0x92000c01f05aa) (w 0x1e9c177829f013a 0x10b425884090816 0x410988210df2 0x130c2a0800905aa)) (q (w 0xd2400385110006 0xccc2684001800a 0x139c14b86f905c6 0x1fac427843110c6) (w 0x1c24085030282 0x172002c0030012 0x23c14c80050246 0x7c240878111be))) (q (q (w 0x4003800301d2 0x48c049805c800b 0x5c2cf85930132 0xa7c0d186ab0c26) (w 0x84c0bf82f10532 0x41318015000a 0x1c28880090006 0x16)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h12 h28 h32 h36 h44 h48 h52 h58 h59 h63 h64 h74 h75 h76 h79 h100 h108 h112 h122 h127 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u80 := (R u112 (R u79 (R u76 Z810 76) 79) 112)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u112 (R u108 (R u76 Z2256 76) 108) 112)
  have u106 := (R u112 (R u108 (R u76 Z2262 76) 108) 112)
  have u124 := (R u112 (R u108 (R u76 Z2268 76) 108) 112)
  have u57 := Z2912
  have u121 := Z2913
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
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
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2689890 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1182,(R u112 Z2369 112),Z3901⟩,⟨(R u79 Z334 79),Z1422,Z2764,(R Z4040 u107 107)⟩,⟨(R (R Z723 u74 74) u80 80),(R u101 (R u65 Z1703 65) 101),Z3105,(R (R Z723 u74 74) u80 80)⟩,⟨Z1001,(R u37 Z1961 37),Z3473,Z1001⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),Z1220,(R u57 Z2490 57),Z3945⟩,⟨(R Z404 u80 80),Z1506,Z2796,Z4063⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1771 36),Z3186,(R u85 (R u65 Z875 65) 85)⟩,⟨Z1041,Z2027,Z3522,Z1041⟩⟩,⟨⟨(R u1 Z90 1),(R u121 Z1268 121),(R Z2593 u122 122),Z3989⟩,⟨Z479,Z1543,(R Z2856 u127 127),Z4100⟩,⟨Z925,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R (R (R Z3312 u96 96) u124 124) u127 127),Z925⟩,⟨(R u21 Z1081 21),Z2135,Z3666,(R u21 Z1081 21)⟩⟩,⟨⟨(R u36 Z160 36),(R (R Z1340 u74 74) u122 122),Z2677,Z4014⟩,⟨Z671,(R (R Z1601 u96 96) u127 127),(R u57 Z2923 57),Z4144⟩,⟨Z959,Z1905,Z3417,Z959⟩,⟨(R u21 Z1131 21),(R Z2299 u173 173),Z3774,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),(R u32 Z1193 32),Z2382,(R Z3907 u106 106)⟩,⟨(R u79 Z344 79),(R (R Z1442 u96 96) u124 124),Z2768,Z4045⟩,⟨(R (R u79 Z774 79) u80 80),(R u36 Z1724 36),(R u63 (R u57 Z3117 57) 63),(R (R u79 Z774 79) u80 80)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1972 37),Z3491,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z39 1),(R Z1229 u96 96),Z2548,Z3953⟩,⟨(R u1 Z411 1),(R u32 Z1513 32),Z2806,(R Z4084 u107 107)⟩,⟨Z897,(R u36 Z1775 36),(R Z3206 u122 122),Z897⟩,⟨(R u21 Z1057 21),(R u112 Z2046 112),Z3547,(R u21 Z1057 21)⟩⟩,⟨⟨(R u1 Z103 1),Z1288,Z2613,(R Z3997 u107 107)⟩,⟨Z532,(R Z1547 u96 96),Z2869,(R Z4118 u106 106)⟩,⟨Z932,(R u37 Z1878 37),Z3320,Z932⟩,⟨(R u85 Z1103 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3690,(R u85 Z1103 85)⟩⟩,⟨⟨(R u76 Z175 76),Z1358,(R (R Z2698 u100 100) u124 124),Z4021⟩,⟨Z681,(R u32 Z1620 32),(R u57 Z2927 57),Z4152⟩,⟨Z969,(R u37 Z1910 37),Z3424,Z969⟩,⟨(R u21 Z1142 21),Z2329,Z3817,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u32 Z1199 32),(R u112 (R u79 Z2412 79) 112),Z3912⟩,⟨Z370,(R u21 Z1462 21),Z2776,Z4052⟩,⟨Z830,(R u36 Z1728 36),Z3158,Z830⟩,⟨Z1022,(R u101 Z1998 101),Z3500,Z1022⟩⟩,⟨⟨(R u65 Z62 65),(R u57 Z1239 57),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3957⟩,⟨(R u65 Z450 65),Z1517,(R u63 Z2815 63),Z4090⟩,⟨Z903,(R (R Z1813 u100 100) u107 107),(R u63 Z3225 63),Z903⟩,⟨(R u85 Z1066 85),(R u112 Z2057 112),Z3602,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4003⟩,⟨(R (R u76 (R (R Z612 u74 74) u75 75) 76) u80 80),(R u63 (R u32 Z1557 32) 63),(R (R (R Z2885 u52 52) u64 64) u184 184),(R Z4125 u107 107)⟩,⟨Z942,(R u37 (R Z1888 u5 5) 37),Z3325,Z942⟩,⟨(R u85 Z1107 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3746,(R u85 Z1107 85)⟩⟩,⟨⟨Z284,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u37 (R u21 Z2716 21) 37),Z4028⟩,⟨Z687,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R u121 Z2936 121),Z4159⟩,⟨Z980,(R u101 Z1934 101),Z3430,Z980⟩,⟨(R u85 Z1156 85),Z2346,Z3823,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1205,(R u112 (R u108 Z2473 108) 112),Z3941⟩,⟨(R Z400 u80 80),Z1500,Z2791,Z4058⟩,⟨(R u21 (R u1 Z849 1) 21),Z1737,(R (R (R Z3179 u58 58) u64 64) u190 190),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1036,(R u36 Z2018 36),Z3506,Z1036⟩⟩,⟨⟨(R u65 Z68 65),(R u57 Z1251 57),(R Z2588 u122 122),Z3983⟩,⟨Z469,Z1525,Z2838,Z4094⟩,⟨Z920,(R u36 Z1831 36),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),Z920⟩,⟨Z1076,(R u57 Z2074 57),Z3644,Z1076⟩⟩,⟨⟨Z141,(R Z1336 u122 122),Z2644,Z4008⟩,⟨(R u79 Z647 79),(R u63 Z1566 63),Z2906,(R Z4129 u107 107)⟩,⟨Z946,(R u101 Z1895 101),Z3352,Z946⟩,⟨(R u85 Z1111 85),(R u37 Z2278 37),Z3756,(R u85 Z1111 85)⟩⟩,⟨⟨Z293,(R Z1390 u75 75),(R u101 (R u85 Z2742 85) 101),Z4034⟩,⟨Z705,(R u37 (R u1 Z1677 1) 37),(R u121 Z2941 121),Z705⟩,⟨Z988,(R u101 Z1941 101),Z3469,Z988⟩,⟨(R u85 Z1167 85),(R Z2351 u48 48),Z3866,(R u85 Z1167 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u32 Z1187 32),(R u112 Z2370 112),Z3902⟩,⟨(R u79 Z335 79),(R u76 Z1423 76),Z2765,Z4042⟩,⟨(R (R u79 (R Z771 u75 75) 79) u80 80),(R u101 (R u65 Z1704 65) 101),(R u63 (R u57 Z3106 57) 63),(R (R u79 (R Z771 u75 75) 79) u80 80)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1969 37),Z3475,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z35,Z1221,Z2511,Z3947⟩,⟨(R Z405 u80 80),Z1507,Z2797,(R Z4081 u106 106)⟩,⟨Z883,(R u36 Z1772 36),Z3188,Z883⟩,⟨(R u21 Z1044 21),(R u36 Z2030 36),Z3524,(R u21 Z1044 21)⟩⟩,⟨⟨(R u1 Z91 1),(R u121 Z1271 121),Z2594,Z3991⟩,⟨(R Z480 u12 12),Z1544,Z2859,(R (R Z4114 u106 106) u107 107)⟩,⟨Z927,(R u37 Z1873 37),Z3317,Z927⟩,⟨(R u21 Z1082 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3668,(R u21 Z1082 21)⟩⟩,⟨⟨(R Z162 u12 12),Z1341,Z2680,Z4017⟩,⟨Z672,(R u32 Z1608 32),(R u57 Z2924 57),Z4146⟩,⟨Z962,(R u37 Z1906 37),Z3418,Z962⟩,⟨(R u21 Z1133 21),(R u101 Z2320 101),Z3810,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),Z1195,(R u63 Z2394 63),(R Z3908 u107 107)⟩,⟨(R u79 Z346 79),(R u21 Z1449 21),Z2769,Z4046⟩,⟨(R (R u79 (R Z775 u75 75) 79) u80 80),(R u36 Z1725 36),(R u63 (R u57 Z3118 57) 63),(R (R u79 (R Z775 u75 75) 79) u80 80)⟩,⟨Z1016,(R u37 Z1974 37),Z3493,Z1016⟩⟩,⟨⟨(R u1 Z43 1),(R Z1230 u96 96),Z2551,Z3954⟩,⟨(R u1 Z414 1),(R u32 Z1514 32),(R u63 Z2811 63),Z4087⟩,⟨Z898,Z1782,(R Z3207 u122 122),Z898⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u112 Z2051 112),Z3555,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u1 Z104 1),Z1294,(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z3998 u107 107)⟩,⟨(R (R Z533 u12 12) u15 15),(R Z1548 u96 96),(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z4119 u106 106)⟩,⟨Z934,(R u37 Z1879 37),Z3321,Z934⟩,⟨(R u85 Z1104 85),Z2183,Z3692,(R u85 Z1104 85)⟩⟩,⟨⟨(R u76 Z178 76),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R Z2699 u100 100) u124 124),(R Z4023 u106 106)⟩,⟨Z683,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R u57 Z2928 57),Z4154⟩,⟨Z970,(R u37 Z1911 37),Z3425,Z970⟩,⟨(R u21 Z1143 21),Z2335,Z3820,(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u32 Z1200 32),(R u112 (R u79 Z2417 79) 112),Z3913⟩,⟨Z371,(R Z1470 u157 157),Z2777,(R Z4054 u106 106)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1729,Z3166,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1032,(R u101 Z2000 101),Z3501,Z1032⟩⟩,⟨⟨(R u65 Z64 65),(R u57 Z1242 57),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3959⟩,⟨(R (R Z455 u74 74) u75 75),Z1518,(R u63 Z2823 63),Z4091⟩,⟨Z904,(R u36 Z1819 36),(R u63 Z3227 63),Z904⟩,⟨(R u85 Z1068 85),(R Z2060 u100 100),Z3613,(R u85 Z1068 85)⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2641,Z4004⟩,⟨(R (R Z640 u5 5) u15 15),(R u32 Z1558 32),Z2888,(R Z4126 u107 107)⟩,⟨Z943,(R u101 Z1889 101),Z3326,Z943⟩,⟨(R u85 Z1108 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3747,(R u85 Z1108 85)⟩⟩,⟨⟨Z287,Z1369,(R u37 (R u21 Z2719 21) 37),Z4029⟩,⟨Z690,Z1659,(R u121 Z2937 121),Z4163⟩,⟨Z982,(R u101 Z1936 101),Z3443,Z982⟩,⟨(R u85 Z1157 85),Z2347,Z3824,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1214,(R u112 (R u108 Z2478 108) 112),Z3942⟩,⟨(R Z401 u80 80),(R u32 Z1501 32),Z2792,Z4059⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z1760 u100 100) u106 106),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1037,Z2021,Z3517,Z1037⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1254 57),(R Z2589 u122 122),Z3984⟩,⟨Z476,Z1532,Z2839,Z4095⟩,⟨Z922,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),Z922⟩,⟨(R u21 Z1077 21),(R u57 Z2076 57),Z3661,(R u21 Z1077 21)⟩⟩,⟨⟨Z147,(R (R Z1337 u74 74) u122 122),Z2645,Z4009⟩,⟨(R u79 Z648 79),(R u63 Z1571 63),Z2907,(R Z4131 u107 107)⟩,⟨Z954,(R u101 Z1896 101),Z3355,Z954⟩,⟨(R u85 Z1112 85),(R u37 Z2284 37),Z3765,(R u85 Z1112 85)⟩⟩,⟨⟨(R Z296 u69 69),(R Z1391 u75 75),(R u101 (R u85 Z2745 85) 101),Z4036⟩,⟨(R (R Z719 u74 74) u80 80),(R u37 (R u1 Z1678 1) 37),(R u121 Z2943 121),(R (R Z719 u74 74) u80 80)⟩,⟨Z989,Z1958,Z3470,Z989⟩,⟨(R u85 Z1169 85),(R Z2353 u48 48),Z3868,(R u85 Z1169 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1189,(R u112 Z2371 112),Z3904⟩,⟨Z336,(R u76 Z1428 76),Z2766,Z4043⟩,⟨(R (R u79 (R Z772 u75 75) 79) u80 80),Z1712,(R u57 Z3111 57),(R (R u79 (R Z772 u75 75) 79) u80 80)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1970 37),Z3488,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z37 1),Z1224,(R u121 Z2516 121),(R Z3950 u106 106)⟩,⟨Z406,(R u32 Z1511 32),Z2802,(R Z4082 u106 106)⟩,⟨Z894,(R u36 Z1773 36),Z3199,Z894⟩,⟨(R u21 Z1046 21),(R Z2035 u48 48),Z3525,(R u21 Z1046 21)⟩⟩,⟨⟨(R u1 Z92 1),(R u121 Z1274 121),Z2607,(R Z3995 u106 106)⟩,⟨(R Z481 u12 12),Z1545,Z2862,(R Z4116 u106 106)⟩,⟨Z929,(R u37 Z1874 37),Z3318,Z929⟩,⟨(R u21 Z1083 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3670,(R u21 Z1083 21)⟩⟩,⟨⟨(R u76 Z172 76),Z1352,Z2686,Z4018⟩,⟨Z674,(R u32 Z1609 32),(R u57 Z2925 57),Z4148⟩,⟨Z967,(R u37 Z1907 37),Z3420,Z967⟩,⟨(R u21 Z1140 21),(R u101 Z2322 101),Z3811,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u32 Z1196 32),(R u63 Z2399 63),Z3910⟩,⟨(R Z349 u69 69),(R u21 Z1452 21),Z2770,Z4048⟩,⟨(R u32 Z791 32),(R u36 Z1726 36),(R u121 Z3137 121),(R u32 Z791 32)⟩,⟨Z1018,(R Z1983 u167 167),Z3495,Z1018⟩⟩,⟨⟨(R u1 Z44 1),(R Z1232 u96 96),Z2560,Z3955⟩,⟨(R u1 Z420 1),(R u32 Z1515 32),Z2812,Z4088⟩,⟨Z899,Z1785,(R Z3209 u122 122),Z899⟩,⟨(R u85 Z1060 85),(R u112 Z2052 112),Z3557,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1296,(R (R (R Z2616 u52 52) u59 59) u179 179),Z4001⟩,⟨(R (R Z534 u12 12) u15 15),Z1553,(R (R (R Z2881 u52 52) u64 64) u184 184),(R Z4120 u106 106)⟩,⟨Z936,(R u37 Z1882 37),Z3322,Z936⟩,⟨(R u85 Z1105 85),Z2185,Z3694,(R u85 Z1105 85)⟩⟩,⟨⟨(R u76 Z181 76),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2700,(R Z4024 u107 107)⟩,⟨Z684,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4155⟩,⟨Z971,(R u37 Z1913 37),Z3427,Z971⟩,⟨(R u21 Z1144 21),Z2336,Z3821,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1201,(R u112 Z2463 112),Z3914⟩,⟨Z373,(R u85 Z1475 85),Z2778,(R Z4055 u107 107)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1730,Z3168,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1033,Z2011,Z3503,Z1033⟩⟩,⟨⟨(R u65 Z65 65),(R u57 Z1245 57),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3981⟩,⟨Z465,Z1519,(R u63 Z2824 63),Z4092⟩,⟨Z906,(R u36 Z1822 36),(R u63 Z3231 63),Z906⟩,⟨(R u85 Z1073 85),(R u57 Z2067 57),Z3632,(R u85 Z1073 85)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2642,Z4006⟩,⟨(R (R Z644 u5 5) u15 15),(R u63 (R u32 Z1560 32) 63),Z2903,(R Z4127 u107 107)⟩,⟨Z944,(R u101 Z1891 101),Z3327,Z944⟩,⟨(R u85 Z1109 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3749,(R u85 Z1109 85)⟩⟩,⟨⟨Z288,(R Z1388 u75 75),(R u37 (R u21 Z2720 21) 37),Z4030⟩,⟨Z691,(R u37 (R u1 Z1666 1) 37),(R u121 Z2938 121),Z691⟩,⟨Z983,(R u101 Z1937 101),Z3446,Z983⟩,⟨(R u85 Z1158 85),Z2348,Z3825,(R u85 Z1158 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1215,(R u112 (R Z2485 u80 80) 112),Z3943⟩,⟨Z402,(R u32 Z1503 32),Z2793,Z4060⟩,⟨(R u85 (R u65 Z868 65) 85),Z1765,(R (R (R Z3181 u58 58) u64 64) u190 190),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1039,(R u36 Z2023 36),Z3519,Z1039⟩⟩,⟨⟨(R Z87 u74 74),Z1256,(R Z2591 u122 122),Z3985⟩,⟨Z477,Z1533,Z2842,Z4096⟩,⟨Z923,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),Z923⟩,⟨(R u21 Z1078 21),(R u57 Z2080 57),Z3663,(R u21 Z1078 21)⟩⟩,⟨⟨(R u36 Z151 36),(R (R Z1338 u74 74) u122 122),Z2646,Z4010⟩,⟨(R u79 Z660 79),(R u79 Z1591 79),Z2909,Z4142⟩,⟨Z956,(R u101 Z1901 101),Z3412,Z956⟩,⟨Z1129,(R u37 Z2287 37),Z3769,Z1129⟩⟩,⟨⟨(R Z298 u69 69),(R Z1392 u75 75),(R u101 (R u85 Z2746 85) 101),Z4037⟩,⟨(R (R Z720 u74 74) u80 80),(R u101 (R u65 Z1692 65) 101),(R (R u121 Z2945 121) u122 122),(R (R Z720 u74 74) u80 80)⟩,⟨Z990,(R u37 Z1959 37),Z3471,Z990⟩,⟨(R u85 Z1170 85),(R u112 Z2358 112),Z3899,(R u85 Z1170 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u32 Z1191 32),Z2375,Z3905⟩,⟨(R u79 Z343 79),(R u76 Z1434 76),Z2767,Z4044⟩,⟨(R (R u79 (R Z773 u75 75) 79) u80 80),(R u36 Z1723 36),(R u57 Z3112 57),(R (R u79 (R Z773 u75 75) 79) u80 80)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1971 37),Z3489,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z38 1),Z1227,Z2541,(R Z3951 u107 107)⟩,⟨(R u1 Z408 1),(R u32 Z1512 32),Z2803,(R Z4083 u107 107)⟩,⟨Z896,(R u36 Z1774 36),(R Z3205 u122 122),Z896⟩,⟨(R u21 Z1052 21),(R u112 Z2045 112),Z3545,(R u21 Z1052 21)⟩⟩,⟨⟨(R u1 Z102 1),(R u121 Z1277 121),Z2610,(R Z3996 u106 106)⟩,⟨Z528,Z1546,Z2863,(R Z4117 u106 106)⟩,⟨Z930,(R u37 Z1875 37),Z3319,Z930⟩,⟨(R u21 Z1085 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3689,(R u21 Z1085 21)⟩⟩,⟨⟨Z173,Z1355,(R (R Z2697 u100 100) u124 124),Z4020⟩,⟨Z675,(R u32 Z1614 32),(R u57 Z2926 57),Z4149⟩,⟨Z968,(R u37 Z1908 37),Z3422,Z968⟩,⟨(R u21 Z1141 21),Z2325,Z3816,(R u21 Z1141 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u32 Z1197 32),(R (R Z2404 u15 15) u48 48),Z3911⟩,⟨Z353,(R u21 Z1458 21),Z2771,Z4051⟩,⟨(R (R (R Z799 u12 12) u15 15) u48 48),(R u36 Z1727 36),(R u121 Z3138 121),(R (R (R Z799 u12 12) u15 15) u48 48)⟩,⟨Z1020,(R u101 Z1996 101),Z3496,Z1020⟩⟩,⟨⟨(R u1 Z45 1),Z1235,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3956⟩,⟨(R Z429 u137 137),(R u32 Z1516 32),(R u63 Z2814 63),Z4089⟩,⟨Z901,Z1791,(R Z3210 u122 122),Z901⟩,⟨(R u85 Z1064 85),Z2053,Z3560,(R u85 Z1064 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1305,(R (R (R Z2618 u52 52) u59 59) u179 179),Z4002⟩,⟨(R u108 (R u76 Z611 76) 108),(R u32 Z1554 32),(R (R (R Z2884 u52 52) u64 64) u184 184),(R Z4122 u106 106)⟩,⟨Z941,(R u37 Z1885 37),Z3323,Z941⟩,⟨(R u85 Z1106 85),Z2188,Z3742,(R u85 Z1106 85)⟩⟩,⟨⟨(R u76 Z184 76),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u37 (R u21 Z2710 21) 37),Z4027⟩,⟨Z685,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R u121 Z2935 121),Z4158⟩,⟨Z972,(R Z1931 u166 166),Z3428,Z972⟩,⟨(R Z1154 u151 151),Z2339,Z3822,(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u32 Z1202 32),(R u112 (R u108 Z2467 108) 112),Z3916⟩,⟨(R Z379 u136 136),(R u85 Z1487 85),Z2790,Z4057⟩,⟨(R u21 (R u1 Z847 1) 21),Z1732,Z3178,(R u21 (R u1 Z847 1) 21)⟩,⟨Z1034,(R u36 Z2017 36),Z3505,Z1034⟩⟩,⟨⟨(R u65 Z67 65),(R u57 Z1248 57),Z2580,Z3982⟩,⟨Z466,Z1520,Z2829,Z4093⟩,⟨Z908,(R u36 Z1825 36),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),Z908⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u57 Z2070 57),Z3635,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R Z139 u75 75),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2643,Z4007⟩,⟨(R u79 Z645 79),(R u63 (R u32 Z1562 32) 63),Z2904,(R Z4128 u107 107)⟩,⟨Z945,(R u101 Z1892 101),Z3328,Z945⟩,⟨(R u85 Z1110 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3752,(R u85 Z1110 85)⟩⟩,⟨⟨Z290,Z1389,(R u101 (R u85 Z2736 85) 101),Z4032⟩,⟨(R Z692 u142 142),(R u37 (R u1 Z1672 1) 37),(R u121 Z2939 121),(R Z692 u142 142)⟩,⟨Z985,(R u101 Z1938 101),Z3449,Z985⟩,⟨(R u85 Z1166 85),Z2349,Z3854,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1218,Z2488,Z3944⟩,⟨(R Z403 u80 80),(R u32 Z1504 32),Z2794,Z4061⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1770 36),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u85 (R u65 Z873 65) 85)⟩,⟨Z1040,(R u36 Z2024 36),Z3521,Z1040⟩⟩,⟨⟨Z88,(R u121 Z1265 121),(R Z2592 u122 122),Z3986⟩,⟨Z478,Z1536,Z2851,Z4099⟩,⟨Z924,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R u112 Z3304 112),Z924⟩,⟨(R u21 Z1080 21),(R (R Z2112 u106 106) u107 107),Z3665,(R u21 Z1080 21)⟩⟩,⟨⟨(R u36 Z157 36),(R (R Z1339 u74 74) u122 122),Z2674,Z4013⟩,⟨(R Z669 u69 69),(R u79 Z1596 79),Z2911,Z4143⟩,⟨Z957,(R u101 (R Z1904 u69 69) 101),Z3415,Z957⟩,⟨(R u21 Z1130 21),(R u37 Z2291 37),Z3773,(R u21 Z1130 21)⟩⟩,⟨⟨(R u79 Z331 79),(R Z1393 u75 75),Z2753,(R Z4039 u106 106)⟩,⟨(R Z721 u80 80),(R u101 (R u65 Z1698 65) 101),(R u121 Z3040 121),(R Z721 u80 80)⟩,⟨Z992,(R u37 Z1960 37),Z3472,Z992⟩,⟨(R u85 Z1171 85),(R u112 Z2359 112),Z3900,(R u85 Z1171 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
