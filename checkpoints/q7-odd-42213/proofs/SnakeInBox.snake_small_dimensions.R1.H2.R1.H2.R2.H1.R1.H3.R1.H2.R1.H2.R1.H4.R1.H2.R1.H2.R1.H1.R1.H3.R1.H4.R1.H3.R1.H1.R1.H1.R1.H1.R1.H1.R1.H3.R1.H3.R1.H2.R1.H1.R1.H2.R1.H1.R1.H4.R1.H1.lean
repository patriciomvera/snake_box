import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2733144 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12214689846) (lf 57349) (lf 57349)) (lf 7315267629) (lf 14564237461) (lf 141304359002361)) (node (lf 86321394720901) (lf 828761849185206420) (lf 9298167940976811278492) (lf 3391797)) (node (lf 18790662152) (lf 17114325175) (lf 1612349146651181126) (lf 3391845)) (node (lf 125905692565637) (lf 7315628109) (lf 1007667) (lf 100066027552796))) (node (node (node (lf 4630585349) (lf 126458199326806) (lf 4630585349) (lf 4630585349)) (lf 7449468967) (lf 122610110881991) (lf 3260675)) (node (lf 13892968591) (lf 855785096552530070) (lf 140202833862871) (lf 3522881)) (node (lf 88521223397525) (lf 15369543813) (lf 1941739) (lf 3244399)) (node (lf 88859811120685952352403462) (lf 6375989319) (lf 3080313) (lf 12215148598))) (node (node (node (lf 2617434119) (lf 136354743648356) (lf 2617434119) (lf 2617434119)) (lf 3288719377) (lf 8255152219) (lf 3408153)) (node (lf 1812127763) (lf 4228341811) (lf 193520556818524) (lf 3244363)) (node (lf 999903581619568782) (lf 963883583311200390) (lf 130307497500845) (lf 3219847)) (node (lf 26940786663433) (lf 1712209) (lf 16980598971) (lf 16912449571))) (node (node (node (lf 2751537159) (lf 139654889193596) (lf 2751537159) (lf 2751537159)) (lf 3959873587) (lf 15101305051) (lf 3424553)) (node (lf 1237015) (lf 8388976669) (lf 1876069) (lf 3244381)) (node (lf 1859747) (lf 1695949) (lf 140203773255855) (lf 92368640737296)) (node (lf 828755251310133384) (lf 6107619411) (lf 2089087) (lf 100067638165556)))) (node (node (node (node (lf 1106053) (lf 139650191573046) (lf 1106053) (lf 1106053)) (lf 11879686309) (lf 118761350267028) (lf 141304358969569)) (node (lf 95118293049477) (lf 34638307680295) (lf 53332690001999) (lf 3359031)) (node (lf 2293768) (lf 21475344432) (lf 127008828350631) (lf 3539301)) (node (lf 8412526037914533249156) (lf 14832738501) (lf 1666398938913718322) (lf 125354795368476))) (node (node (node (lf 11074084997) (lf 138552827412566) (lf 11074084997) (lf 11074084997)) (lf 11879702695) (lf 999917878962176150) (lf 3449251)) (node (lf 10035244958226898321416) (lf 101717107974313) (lf 17114603743) (lf 3293509)) (node (lf 990879889489084564) (lf 6912860231) (lf 1941613) (lf 3482023)) (node (lf 100616656707719) (lf 7449731087) (lf 17181909176) (lf 14362632278))) (node (node (node (lf 11208302727) (lf 15772467302) (lf 11208302727) (lf 11208302727)) (lf 97318524493969) (lf 16846135515) (lf 3522841)) (node (lf 10403094675) (lf 16845856923) (lf 141302345441489) (lf 3359055)) (node (lf 15100813469) (lf 4765294601) (lf 69826438291503) (lf 3441021)) (node (lf 1333091880732508168) (lf 53331750395921) (lf 9372081034554964132026) (lf 98967321215016))) (node (node (lf 2751537157) (lf 12550840499) (lf 14832853149) (lf 3162411)) (node (lf 5838659591) (lf 8523341883) (lf 1603336999258325028) (lf 3211615)) (node (lf 55528088969221) (lf 1695939) (lf 17248936113) (lf 117657408552976)) (node (lf 1433773) (lf 1761491) (lf 1720444884832075838) (lf 125356405981236)))) (node (node (node (node (lf 1204359) (lf 15436636262) (lf 1204359) (lf 1204359)) (lf 15906218125) (lf 52232641470535) (lf 17249050849)) (node (lf 918828892453707908) (lf 1396149973036711958) (lf 69825364418639) (lf 3522871)) (node (lf 120409073885339) (lf 1859779) (lf 127008761233574) (lf 3457383)) (node (lf 56628003282983) (lf 14832738445) (lf 1859795) (lf 136349911810076))) (node (node (node (lf 11074183301) (lf 15033262176) (lf 11074183301) (lf 11074183301)) (lf 12819226791) (lf 15101272279) (lf 3547567)) (node (lf 97317584773263) (lf 101717040857256) (lf 140202699579599) (lf 3375433)) (node (lf 10805797007) (lf 56630687948871) (lf 13429788191944845393964) (lf 3375481)) (node (lf 127005875364007) (lf 16040730831) (lf 2056315) (lf 15302156388))) (node (node (node (lf 11208417415) (lf 16643981419) (lf 11208417415) (lf 11208417415)) (lf 11879686313) (lf 1810525) (lf 3309861)) (node (lf 99516339626131) (lf 1024059) (lf 9445746397716005191840) (lf 3342675)) (node (lf 1335331) (lf 1477224662940811272) (lf 17114718439) (lf 3359103)) (node (lf 92919941079177) (lf 123709085573265) (lf 1711436586065690716) (lf 123156577386536))) (node (node (lf 335881) (lf 12550824083) (lf 15101304989) (lf 3309867)) (node (lf 10256777044238822162438) (lf 69823216705591) (lf 130307497435301) (lf 3375457)) (node (lf 99517413531813) (lf 1053962173398220994) (lf 140753462198480) (lf 15771762704)) (node (lf 1532079) (lf 14430134419) (lf 141304358985919) (lf 136351522422836)))) (node (node (node (node (lf 1597587) (lf 16913031292) (lf 1597587) (lf 1597587)) (lf 4228259887) (lf 1540282755446358038) (lf 3187075)) (node (lf 11745239183) (lf 105015777091751) (lf 123710025195735) (lf 3375425)) (node (lf 981886983818403986) (lf 6778560517) (lf 893035) (lf 3244397)) (node (lf 56628540203047) (lf 5436465223) (lf 2039929) (lf 11275624488))) (node (node (node (lf 1105927) (lf 139653010145376) (lf 1105927) (lf 1105927)) (lf 16040452239) (lf 136354476007638) (lf 3457297)) (node (lf 7674638256168252850316) (lf 1531963) (lf 9371954918371161194702) (lf 3490121)) (node (lf 14966595727) (lf 118211393151111) (lf 16980484301) (lf 3473785)) (node (lf 8486285992611741450374) (lf 16040845519) (lf 8523833435) (lf 1335403))) (node (node (node (lf 1122313) (lf 17046683755) (lf 1122313) (lf 1122313)) (lf 1466419) (lf 53332555702301) (lf 3309863)) (node (lf 10537312389) (lf 368669) (lf 1859683) (lf 3490135)) (node (lf 811043) (lf 647245) (lf 17114718383) (lf 3506559)) (node (lf 101716168319113) (lf 14027432081) (lf 140754468946156) (lf 15771959336))) (node (node (lf 92368641532038) (lf 101716973740197) (lf 16980353229) (lf 3211569)) (node (lf 12282159239) (lf 140200551866551) (lf 1062975421309026468) (lf 3490145)) (node (lf 125906229469349) (lf 7315529805) (lf 140753461969072) (lf 10469269532)) (node (lf 1053944579064430754) (lf 14564352149) (lf 1153061709118554302) (lf 117659958689846))))) (node (node (node (node (node (lf 155653) (lf 15772074038) (lf 155653) (lf 155653)) (lf 368677) (lf 14832672917) (lf 17249067261)) (node (lf 112709673787525) (lf 99517749035156) (lf 1826911) (lf 3473717)) (node (lf 2293782) (lf 17114325167) (lf 1612349146651181094) (lf 3424613)) (node (lf 125906229436549) (lf 14027432133) (lf 811091) (lf 13087506460))) (node (node (node (lf 4630814725) (lf 14362173526) (lf 4630814725) (lf 4630814725)) (lf 4228243471) (lf 119311441649815) (lf 3293443)) (node (lf 927837190414786694) (lf 828762948696850582) (lf 15101321431) (lf 3547567)) (node (lf 121506572230797) (lf 1026932878448541828) (lf 1958123) (lf 3285391)) (node (lf 100617059377319) (lf 7449731143) (lf 3080313) (lf 1597475))) (node (node (node (lf 4764917767) (lf 138553766936676) (lf 4764917767) (lf 4764917767)) (lf 3288703017) (lf 6376087635) (lf 3424537)) (node (lf 3422740499) (lf 12819325083) (lf 193520556818512) (lf 3260747)) (node (lf 999903581619536014) (lf 1035941177349128326) (lf 9298226494919463764140) (lf 3375485)) (node (lf 26940786647049) (lf 6510223439) (lf 17114816731) (lf 16912769148))) (node (node (lf 1140924421) (lf 3691405331) (lf 139103322218715) (lf 3457321)) (node (lf 3691175955) (lf 11658900732827557789724) (lf 55531981545509) (lf 3277149)) (node (lf 1351717) (lf 1679555) (lf 9372022478413690945710) (lf 98965710602256)) (node (lf 828759099802173576) (lf 5839151123) (lf 69827243663423) (lf 13087703092)))) (node (node (node (node (lf 1204357) (lf 14362894422) (lf 1204357) (lf 1204357)) (lf 15906250925) (lf 120960373522580) (lf 17249067233)) (node (lf 112710479093893) (lf 30239992635415) (lf 69825498701911) (lf 3424567)) (node (lf 10537361555) (lf 1614019) (lf 131407143297191) (lf 3359079)) (node (lf 8412526040113556504708) (lf 15906480325) (lf 2056419) (lf 126454307012636))) (node (node (node (lf 13221568645) (lf 139652339056726) (lf 13221568645) (lf 13221568645)) (lf 12819243183) (lf 972895731106496662) (lf 3457285)) (node (lf 10035389090457605750796) (lf 136901614297269) (lf 140202699612375) (lf 3342661)) (node (lf 990879889489084556) (lf 6912925767) (lf 68726792429645) (lf 3359091)) (node (lf 127005875314855) (lf 100949364644900102929432590) (lf 140754200232120) (lf 15033172003))) (node (node (node (lf 13355786375) (lf 136354877866086) (lf 13355786375) (lf 13355786375)) (lf 11879702697) (lf 16846151899) (lf 3522845)) (node (lf 12013707411) (lf 1126004372998078618) (lf 141302345375905) (lf 3178833)) (node (lf 15100813457) (lf 5436399625) (lf 69826438094895) (lf 3473789)) (node (lf 1333091880732491784) (lf 6510223377) (lf 2072701) (lf 100066832859176))) (node (node (lf 2751602697) (lf 12148170899) (lf 139103053766813) (lf 3195179)) (node (lf 5838921751) (lf 4228309039) (lf 13134568224772871192612) (lf 3244383)) (node (lf 55528894275589) (lf 1794255) (lf 17248919761) (lf 123154966773776)) (node (lf 1532077) (lf 1794259) (lf 1720444884831944766) (lf 126455917625396)))) (node (node (node (node (lf 1335431) (lf 1597547) (lf 1335431) (lf 1335431)) (lf 1062946280693858444) (lf 52232641470487) (lf 17249018081)) (node (lf 1216014783430647814) (lf 1396146124410372118) (lf 12913153249393756520526) (lf 3277117)) (node (lf 12550627475) (lf 1613893) (lf 130857387475110) (lf 3506535)) (node (lf 30239321546759) (lf 15906480269) (lf 1859763) (lf 138548935098396))) (node (node (node (lf 13221666949) (lf 15772418144) (lf 13221666949) (lf 13221666949)) (lf 11745419407) (lf 16711885015) (lf 3383707)) (node (lf 6493974569610265067656) (lf 136351858475188) (lf 14967038159) (lf 3408201)) (node (lf 12819112091) (lf 56630687883271) (lf 16980484325) (lf 3408249)) (node (lf 127005875298439) (lf 14966972615) (lf 8523849851) (lf 15435874339))) (node (node (node (lf 13355901063) (lf 16644923512) (lf 13355901063) (lf 13355901063)) (lf 11879686289) (lf 68725987057755) (lf 3326245)) (node (lf 10537312403) (lf 434221) (lf 9445746397716005126304) (lf 3359063)) (node (lf 303139) (lf 180324605132808) (lf 16040911055) (lf 3383707)) (node (lf 101716705222823) (lf 14027448465) (lf 141304224768221) (lf 125355600674856))) (node (node (lf 92918464454791) (lf 1482805) (lf 139103322218701) (lf 3326251)) (node (lf 12282159251) (lf 69823216672815) (lf 129757741859012) (lf 3408225)) (node (lf 95119098552453) (lf 1679437) (lf 140753462198448) (lf 136349106503696)) (node (lf 1925295) (lf 14698569875) (lf 141304358756543) (lf 138550545711156)))) (node (node (node (node (lf 873787397950718084) (lf 17047249022) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449485359) (lf 1540278906820018198) (lf 3195139)) (node (lf 13892722831) (lf 101717107859607) (lf 140202833862875) (lf 3408193)) (node (lf 1286173) (lf 1459221259950268420) (lf 909419) (lf 3309933)) (node (lf 56628540137479) (lf 6376005711) (lf 3080313) (lf 12080021539))) (node (node (node (lf 1543577607) (lf 126459138850916) (lf 1543577607) (lf 1543577607)) (lf 8781505959783715618958) (lf 1794139) (lf 3522833)) (node (lf 7674638256168252850312) (lf 516155) (lf 1843297) (lf 3539273)) (node (lf 855771900466610318) (lf 127007486173319) (lf 16980484269) (lf 3506553)) (node (lf 8486322024707295297670) (lf 14966972559) (lf 8523833403) (lf 1925283))) (node (node (node (lf 1140924423) (lf 17047576702) (lf 1140924423) (lf 1140924423)) (lf 3691421747) (lf 68725987057693) (lf 3326247)) (node (lf 12147990677) (lf 1024045) (lf 6913040483) (lf 3539287)) (node (lf 1351843) (lf 745549) (lf 16040714415) (lf 3539327)) (node (lf 101716705222793) (lf 15101206673) (lf 140754468946140) (lf 136350717116456))) (node (node (lf 92368641532036) (lf 101716973625493) (lf 14832738461) (lf 3326257)) (node (lf 14429642887) (lf 17114325179) (lf 129757741613220) (lf 3514795)) (node (lf 125905424130181) (lf 5436448781) (lf 140753327751344) (lf 10940022812)) (node (lf 1417261) (lf 14832787653) (lf 1153061709118423230) (lf 123157516910646))))) (node (node (node (node (node (lf 155655) (lf 136351656640566) (lf 155655) (lf 155655)) (lf 7315234853) (lf 120960776290500) (lf 141304359002337)) (node (lf 95118293082253) (lf 101167217803412) (lf 53332690034775) (lf 3506485)) (node (lf 18790662152) (lf 1144019321196298414) (lf 1612345298024710182) (lf 3457381)) (node (lf 6641602578041397330052) (lf 14832771277) (lf 811059) (lf 117658213859356))) (node (node (node (lf 9592613182895642705925) (lf 15772336214) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 7449600047) (lf 122609976533143) (lf 3326211)) (node (lf 1187857) (lf 855785096552431766) (lf 140202833862863) (lf 3178821)) (node (lf 720662262378037388) (lf 1630279) (lf 1925347) (lf 3309935)) (node (lf 96218610196615) (lf 5302181903) (lf 141303956054201) (lf 1597603))) (node (node (node (lf 4765048839) (lf 139653278580836) (lf 4765048839) (lf 4765048839)) (lf 3288670225) (lf 14967087323) (lf 3473689)) (node (lf 5570224147) (lf 16845889723) (lf 193520556802128) (lf 3293515)) (node (lf 999903581216882830) (lf 1035945575395639430) (lf 1957999) (lf 3391869)) (node (lf 1333091880732508196) (lf 6510223437) (lf 17114816699) (lf 17046683683))) (node (node (lf 2751537157) (lf 92484965266054652776169490) (lf 123709890977949) (lf 3506473)) (node (lf 5838659603) (lf 1564735) (lf 1603340847750594628) (lf 3293533)) (node (lf 55528357437477) (lf 1794253) (lf 17248936173) (lf 100065222246416)) (node (lf 828759099802157192) (lf 6107586579) (lf 69826438225983) (lf 117659824472116)))) (node (node (node (node (lf 1335429) (lf 15033983072) (lf 1335429) (lf 1335429)) (lf 11611185293) (lf 120960776175764) (lf 17249050873)) (node (lf 112711552966797) (lf 34638307581975) (lf 69825498701903) (lf 3473719)) (node (lf 12550643867) (lf 1630403) (lf 130857387704518) (lf 3408231)) (node (lf 1368103) (lf 13758931085) (lf 2056403) (lf 10469859356))) (node (node (node (lf 11074117765) (lf 125359358771296) (lf 11074117765) (lf 11074117765)) (lf 11879702671) (lf 999917878962077846) (lf 3482023)) (node (lf 10035389090457605734408) (lf 136901614297257) (lf 14967070935) (lf 3211591)) (node (lf 990878240020267148) (lf 5839052807) (lf 68726792429613) (lf 3391859)) (node (lf 127004935774343) (lf 14027448519) (lf 16711876792) (lf 15033720928))) (node (node (node (lf 11208351879) (lf 138553901154406) (lf 11208351879) (lf 11208351879)) (lf 11879702673) (lf 14967070875) (lf 3178789)) (node (lf 12013723795) (lf 483381) (lf 9445746397716005191888) (lf 3162451)) (node (lf 123705863938193) (lf 5436383241) (lf 13503516619794991923246) (lf 3506557)) (node (lf 97318121824421) (lf 12396644407632502292496) (lf 68727732019293) (lf 13087604776))) (node (node (lf 139273) (lf 12550856883) (lf 15101305037) (lf 3244331)) (node (lf 47832446984211) (lf 8523341879) (lf 1603340847750348836) (lf 3318163)) (node (lf 88253503491431971867082756) (lf 1925327) (lf 17248919729) (lf 125353990062096)) (node (lf 1925293) (lf 1728659) (lf 1720444884026638398) (lf 12080472116)))) (node (node (node (node (lf 1597575) (lf 1925315) (lf 1597575) (lf 1597575)) (lf 1433647) (lf 52232641372183) (lf 1157564759124410592)) (node (lf 9731956871) (lf 1396149973036613654) (lf 12913288357932669026382) (lf 3277119)) (node (lf 14698111123) (lf 6778626117) (lf 1071983720075411622) (lf 3539303)) (node (lf 56628540153895) (lf 8707854109071898083468) (lf 1728691) (lf 139648446742556))) (node (node (node (lf 13221798021) (lf 136354475212896) (lf 13221798021) (lf 13221798021)) (lf 16040452263) (lf 136904298930391) (lf 3293455)) (node (lf 7674566190327676371080) (lf 136351858475176) (lf 17114587351) (lf 3424585)) (node (lf 14966595739) (lf 12027736550504854511622) (lf 15906676941) (lf 3424633)) (node (lf 6715398561535624495238) (lf 16040714439) (lf 8389615707) (lf 15436374118))) (node (node (node (lf 13356032135) (lf 16912449643) (lf 13356032135) (lf 13356032135)) (lf 11879653521) (lf 53332555816989) (lf 3211559)) (node (lf 12147925139) (lf 434205) (lf 9445746397715736690848) (lf 3424599)) (node (lf 319523) (lf 180325276237832) (lf 16040911023) (lf 3408255)) (node (lf 101716168335497) (lf 15101206733) (lf 141304224653533) (lf 126455112319016))) (node (node (lf 92918464454789) (lf 3557187621) (lf 123709890863261) (lf 3457327)) (node (lf 14429642899) (lf 11732696719070832541742) (lf 129757741858980) (lf 3440993)) (node (lf 125905692598437) (lf 5436448837) (lf 130857723101360) (lf 138548129792016)) (node (lf 1532067) (lf 14832836819) (lf 140204578693311) (lf 139650057355316)))) (node (node (node (node (lf 1089541) (lf 123159664394326) (lf 1089541) (lf 1089541)) (lf 4228243495) (lf 1540282755446259734) (lf 3227907)) (node (lf 11745222791) (lf 105015642841255) (lf 15101321435) (lf 3440961)) (node (lf 6241361933) (lf 15369609413) (lf 876643) (lf 3342701)) (node (lf 88858040197222780681601030) (lf 7449747535) (lf 3080313) (lf 12080930868))) (node (node (node (lf 2617319431) (lf 15301697636) (lf 2617319431) (lf 2617319431)) (lf 1450033) (lf 6376104027) (lf 3277079)) (node (lf 7674638256168252833928) (lf 483379) (lf 53332690051153) (lf 3162443)) (node (lf 999887088542466190) (lf 127008023044231) (lf 15906480301) (lf 3539321)) (node (lf 1384489) (lf 16040714383) (lf 17114833147) (lf 16643981347))) (node (node (node (lf 2751537159) (lf 138555109113976) (lf 2751537159) (lf 2751537159)) (lf 3959857203) (lf 12839366271999406604316) (lf 3375401)) (node (lf 12147925125) (lf 1024029) (lf 15504023779) (lf 3178845)) (node (lf 1368227) (lf 745551) (lf 140203773452495) (lf 85771570872336)) (node (lf 828759099802173604) (lf 1008921229322190992) (lf 139105000063196) (lf 138549740404776))) (node (node (lf 1155085) (lf 101167217918116) (lf 16980353181) (lf 3227955)) (node (lf 14429905047) (lf 12819292335) (lf 1892455) (lf 3539297)) (node (lf 99517413499013) (lf 6241755205) (lf 1007715) (lf 92369446043676)) (node (lf 3288703013) (lf 14832836805) (lf 1153061708313116862) (lf 125356540198966))))) (node (node (node (node (node (lf 1161947396767268868) (lf 138550679928886) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 892973) (lf 120960776290452) (lf 17249067257)) (node (lf 112710479126669) (lf 1499191) (lf 69825498701915) (lf 3522869)) (node (lf 18790662152) (lf 516145) (lf 1612349146650951718) (lf 3506533)) (node (lf 8412490009117514285188) (lf 15906513101) (lf 679987) (lf 123155772080156))) (node (node (node (lf 9463472261) (lf 136353804124246) (lf 9463472261) (lf 9463472261)) (lf 91277957943850287122137102) (lf 999917878962176198) (lf 3350935)) (node (lf 44533509398537) (lf 855784546461073558) (lf 15101321423) (lf 3227973)) (node (lf 8117288054694580748428) (lf 5839118407) (lf 2056427) (lf 3342703)) (node (lf 127005338443943) (lf 7449862223) (lf 17181909208) (lf 14362001443))) (node (node (node (lf 10134560903) (lf 15435915366) (lf 10134560903) (lf 10134560903)) (lf 11215841098488869093392) (lf 14832853203) (lf 3490073)) (node (lf 10134659219) (lf 12550824091) (lf 141302345490641) (lf 3342667)) (node (lf 10805813393) (lf 5436399685) (lf 69826438291535) (lf 3416479)) (node (lf 1333088032240467976) (lf 5436448785) (lf 16846119099) (lf 17046986878))) (node (node (lf 73733) (lf 12282405043) (lf 16980353243) (lf 3522857)) (node (lf 3691175943) (lf 4228341815) (lf 1603340847750594596) (lf 3342685)) (node (lf 55528894308389) (lf 1925325) (lf 16040960177) (lf 13087408144)) (node (lf 10994736881380318609442) (lf 1522266157846519826) (lf 1720444884832075870) (lf 123157382692916)))) (node (node (node (node (lf 1597573) (lf 15302418532) (lf 1597573) (lf 1597573)) (lf 15906218149) (lf 1761367) (lf 141304224751841)) (node (lf 918828891648401540) (lf 1396149973036711974) (lf 69825364451415) (lf 3506487)) (node (lf 14698127515) (lf 1728707) (lf 130857387704486) (lf 3424615)) (node (lf 30239724216359) (lf 15906611405) (lf 2056371) (lf 15771861020))) (node (node (node (lf 13221601413) (lf 126458870415456) (lf 13221601413) (lf 13221601413)) (lf 16040468655) (lf 999917328870719638) (lf 3514795)) (node (lf 88520417992845) (lf 136901614280873) (lf 17114587355) (lf 3227975)) (node (lf 990879889489035404) (lf 6912794631) (lf 13429720636300764741676) (lf 3252619)) (node (lf 100617059360903) (lf 14966989007) (lf 140754200232120) (lf 15301640227))) (node (node (node (lf 13355835527) (lf 139653412798566) (lf 13355835527) (lf 13355835527)) (lf 97318390276241) (lf 9224371956933029675162) (lf 3227941)) (node (lf 7748434236364146507923) (lf 483357) (lf 8302034753247350751392) (lf 3227987)) (node (lf 123156108116112) (lf 180325276237892) (lf 13503584176538449985582) (lf 3539325)) (node (lf 101716168335525) (lf 15101206735) (lf 8389501021) (lf 117659019165736))) (node (node (lf 2751602697) (lf 12282388627) (lf 16980386013) (lf 3260715)) (node (lf 47832446984199) (lf 8523341871) (lf 125909316706469) (lf 3342687)) (node (lf 88255274378863047984037892) (lf 1794243) (lf 17248690353) (lf 126453501706256)) (node (lf 1433763) (lf 14698602707) (lf 141304358985967) (lf 15772057652)))) (node (node (node (node (lf 1335443) (lf 16644595832) (lf 1335443) (lf 1335443)) (lf 3288719399) (lf 1540282755446358086) (lf 3162371)) (node (lf 96216999387271) (lf 101717107957927) (lf 12913288357382577635406) (lf 3350935)) (node (lf 14698373275) (lf 5167947781) (lf 1925227) (lf 3178861)) (node (lf 56627600613383) (lf 1695823) (lf 137454121795762) (lf 11274616867))) (node (node (node (lf 7231862348606289805445) (lf 138553498501216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040583343) (lf 16711950553) (lf 3440913)) (node (lf 7674638247921714299016) (lf 136351858458792) (lf 17114587343) (lf 3457353)) (node (lf 12819112087) (lf 127008023109831) (lf 15906676909) (lf 3449251)) (node (lf 8486322024707362447522) (lf 13893165199) (lf 8389615675) (lf 1925155))) (node (node (node (lf 7305658333200028598407) (lf 16913358972) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 797232803100295312) (lf 68725987057741) (lf 3227943)) (node (lf 99516339626117) (lf 1024053) (lf 9445746396616225063072) (lf 3473751)) (node (lf 417827) (lf 180325276221448) (lf 17114718415) (lf 3441023)) (node (lf 101716705222821) (lf 123709085556881) (lf 1153060609606910172) (lf 11275165736))) (node (node (lf 92368171745412) (lf 169328347856932) (lf 139103322218653) (lf 3178801)) (node (lf 118209782145171) (lf 12819325111) (lf 125909249589412) (lf 3473761)) (node (lf 99517145063557) (lf 6241787981) (lf 1153052362329948336) (lf 139647641436176)) (node (lf 1925307) (lf 14564352197) (lf 1153061709118554334) (lf 13087719478)))) (node (node (node (node (lf 2483101701) (lf 125358687682646) (lf 2483101701) (lf 2483101701)) (lf 3154436111) (lf 119311441748119) (lf 3252619)) (node (lf 13892706439) (lf 855785096552530086) (lf 123710025162959) (lf 3506497)) (node (lf 1279072873654468620) (lf 13758931077) (lf 1007723) (lf 3211631)) (node (lf 88859811084653856798556166) (lf 5436465167) (lf 3080313) (lf 12214255651))) (node (node (node (lf 4764803079) (lf 15772450916) (lf 4764803079) (lf 4764803079)) (lf 3288719401) (lf 6241869907) (lf 3375385)) (node (lf 1204243) (lf 1007675) (lf 1585320401457348688) (lf 3195211)) (node (lf 999903581619568790) (lf 1035945575865442498) (lf 139104127590573) (lf 3187075)) (node (lf 26940786663461) (lf 8781650092566125265038) (lf 16980599003) (lf 16644333688))) (node (node (node (lf 73735) (lf 139654620758136) (lf 73735) (lf 73735)) (lf 3557187603) (lf 12839492372788972978204) (lf 3408169)) (node (lf 810733704834072708) (lf 8389042205) (lf 8634112179769926238370) (lf 3195229)) (node (lf 1466531) (lf 1486246157188972620) (lf 140203773452463) (lf 10939924496)) (node (lf 792726454291169416) (lf 1728595) (lf 140754468831452) (lf 139649252048936))) (node (node (lf 42333143965709) (lf 101167217918100) (lf 139103053652125) (lf 3375413)) (node (lf 118209782145159) (lf 140200551833775) (lf 61029808136231) (lf 3375461)) (node (lf 125906229502117) (lf 7315497029) (lf 1007699) (lf 98966515908636)) (node (lf 401453) (lf 14832836757) (lf 1148555359906676926) (lf 126456051843126))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e42431c32b082d 0x219616a85dd08fa 0x190c433c7370de9 0xa12435c4c110d3) (w 0xa82436c0d702fa 0x5dc142486f84ce 0x16cc2f5487181ae 0x21d62bf85ea90e7)) (q (w 0x1072380c7470e01 0x21de31f86330da6 0xe340474879820e 0x21f63a986d290f7) (w 0x1614149487f8d62 0x18bc388868f0a0a 0x107436b86d90c5a 0x1a22440c32b032a))) (q (q (w 0x221631f88838ea6 0x221e12d81030522 0x1bcc3a2c7470e89 0x115c444c4c10ba2) (w 0x194003488b8a56 0x164c287488d80ba 0x22460758102911f 0xc8a449c58d0bed)) (q (w 0x101420385330066 0x22561f585bf0bae 0xa4244bc87d0c7d 0x1a3c44cc5eb0b02) (w 0x1b64314862f0eae 0x12741b8489b8daa 0x161c20c489d894e 0xcc069801a913f)))) (q (q (q (w 0x101a450c405080e 0x22962eb88a38b1a 0x175a453c25b0521 0x1d4c3a848a98b7a) (w 0x9bc13681189157 0x22be30088a8915b 0x22c63f985330fd1 0x1cc2459c4db0a01)) (q (w 0x22d62cf87510ea6 0x176a45bc7410d7d 0x1d4c37848b98b7a 0x130c45ec7511177) (w 0x18cc3958588917f 0x230618181f88e57 0x230e38887290dad 0xa92462c8830cfd))) (q (q (w 0xc0415048c78602 0x232e29984f29193 0x1be245dc8bb0da5 0x233e34f88cd8df6) (w 0x179a468c4a30851 0x235620b88d38afe 0x7e246bc5bd0bb1 0x56c0b88179107e)) (q (w 0x236e17685ea91b3 0x1a6246ec1ad00ad 0x181445c48df8ea6 0xa3c441869891c3) (w 0x87c14748e38612 0x96c13b421f8446 0x239e29985de91cb 0x1be42cf862f0e75))))) (q (q (q (q (w 0x19c437686c491d3 0x7e2475c1e706be 0xa8a476c5230ab2 0x9ac13f48ef8352) (w 0x35400d48f181aa 0xe941d488d491e7 0x79c3138672874b 0x1a043a387328753)) (q (w 0x239446ac59f0ce7 0x23de1f4840691eb 0x13a247cc875082d 0x11f420348fb8b0a) (w 0x11a423d837091fb 0x130c467830891ff 0x240610481f8919f 0x6a481c7470d01))) (q (q (w 0x177a40bc7bf102e 0x241e23f89058a72 0x144a484c10b0035 0x36c13f490b8356) (w 0x243e0d182a4921b 0x1d42488c2f903f1 0x244e18488df91be 0x78248ac2af0b51)) (q (w 0x177a48bc15b02ba 0x1cdc39a49198a52 0xc242ce869d1237 0x247e3a9870a923b) (w 0x16e42f549218dfe 0x24962ca82a29247 0x1332493c5bf089d 0x19c40f3492988e6)))) (q (q (q (w 0x24ae23788e08ce3 0x15c2496c3b50ac5 0xe241b8492f8716 0x21d420c4931888a) (w 0x24d610785729267 0x24de31986890525 0x1d22450c8ff1141 0x37447948ff8e6e)) (q (w 0x24e62a1857491e7 0x24c62048931080d 0x1024190831f1271 0xc3407a801b01ba) (w 0xbb4147493b87d2 0x198439b869c927b 0x113622684b8927f 0x25062cb85d3080d))) (q (q (w 0x5124a1c5c70b2d 0x22dc38f49458532 0xbbc4a3c54d06be 0xd041f488a09293) (w 0x252e02a815d061a 0x18bc3ab86d911f1 0xa3c345868f0c52 0x1b52317c2ed0916)) (q (w 0x105c3ab86d58e6e 0x18bc2c0858711b6 0x1cdc35a462f8916 0xd544a6c6f511f3) (w 0x1bc4a8c4c3129f 0x25562de85f692a7 0x1a2e3ab87370d15 0x18724abc5eb051e)))))) (q (q (q (q (q (w 0x2566003866d0e5e 0x22b24adc7370cc1 0xa840a18145028e 0x257e16485c892bb) (w 0x105a4b0c2670501 0x1d40f249638916 0x259e17688e292cb 0x25a6087846b089d)) (q (w 0xa3a4b5c2ed0611 0x96c147496d8b0a 0x25c60b384e892df 0xc124b9c8bd0bd5) (w 0x25d60a1813d0586 0x33a312c6270c49 0x99c13f462784d6 0x25e6136859692ef))) (q (q (w 0x25ee3ac88cd097d 0x1b620c0c18109ed 0x25f634786d98df6 0x13024bfc26d03f1) (w 0x1b4c31989818de2 0x17424c2c4171307 0xbb44b749878b66 0x262e0b182769313)) (q (w 0x15cc1d6853d06e1 0x74c4c6c30d0af2 0x15e41058570931f 0x264e21985a69323) (w 0x150a4cac085016d 0x16a24cbc5711322 0x149c2e181f9131e 0x263e02a815d036a)))) (q (q (q (w 0x17dc4ccc3b30681 0xc3411882fb131e 0x6d24c7c40f00aa 0x17f24cdc22903a6) (w 0xc344c7899d9332 0x26724c7c40f00aa 0xa642d4499d861a 0x154207898f133a)) (q (w 0x17140fc498f8a16 0x26442fb8229133b 0xd041d683b30af2 0xc344c78993104a) (w 0x263e285805502ba 0x6d415582d70fc9 0x267e0ae857903a6 0x267c4d0c2290af1))) (q (q (w 0x1541868341075a 0x1c44a8499f8a16 0x25f64be82929347 0x2696075825b083a) (w 0xeb42bc49a78916 0x26ae18683411353 0x1540ae81b50452 0x4344c881f8935b)) (q (w 0x26bc16b877e935f 0x26be37884c108b6 0xf7c4afc95f0b2d 0x26bc31986d3082e) (w 0xdb41d683b3028a 0xc94186834106d6 0xaac1a083b70b96 0x6c414c829b052e))))) (q (q (q (q (w 0x574186848b135a 0x142c4cf850900aa 0x26b616e8794933f 0x264411481f9021a) (w 0x26be42d815d0af2 0x25124d8c6fb0d71 0x26bc11481b50536 0xedc1d683b30af2)) (q (w 0x574186899f0682 0x26aa4a2c50b00aa 0x142c02a894503a6 0x267e3208108928b) (w 0x424324c6310c91 0x18a43218108935f 0x264c4a249b38d3a 0x26d62568428928b))) (q (q (w 0xd524a2c98f1289 0x38408349b780e2 0x25164a285a89373 0x26ee30f861d000d) (w 0x150a435c86b0211 0x26f62b98579070e 0x267a4dfc0710211 0x43409f499f80e2)) (q (w 0x270e1f789429383 0x1c9a4e2c07106a5 0x14a42ba49c78752 0x272e07081029393) (w 0x15d24e6c37f0ba1 0x1c43be49cf8782 0x6c44bf82a093a3 0x1ad41a749d382ba)))) (q (q (q (w 0x1ad626286f50c52 0x19824eac26704f9 0xb142cb466190ce 0x5740fc89d304da) (w 0x18c433348678362 0x1a4631886908ccf 0x7e24ebc26b0035 0xb942f449d9834e)) (q (w 0x18c6318868693b7 0x2752343c95903cd 0xaac4b0495982fe 0x27764a684c492c3) (w 0x277e0b1831309ed 0x27862e282710b2d 0x79a4f1c6070fe9 0x15f4272466d8cda))) (q (q (w 0x279e360835e93cb 0xa1413f817713ad 0x181c306886093af 0x6d42e0897893d3) (w 0x264411481d303f2 0x4224bcc15d0af2 0x1adc316c62d0c8a 0x27b6087844e93d7)) (q (w 0x4224f7c5c3095e 0x14cc27a49f180b2 0x1a043a3864093e7 0x27d638086b28d03) (w 0x197a4fbc1470179 0xc413f49f98e02 0x27f6014807693f7 0x191435bc7290d6d))))))) (q (q (q (q (q (q (w 0x2806042821293ff 0x1d4449e858111b5 0x130c37886330d12 0x281612c82829407) (w 0xc22503c2ab13a9 0x4341654a098d3a 0x1c403687609417 0x283e43484c4941b)) (q (w 0xaac4374a118212 0x285629f84f49427 0x169a50bc60d0b51 0x16042f54a198c1a) (w 0x41a50ec93d1437 0x1a50fc295110a 0x71a30bc6190c2e 0x27ac4e2461980e2))) (q (q (w 0x288e31f81069443 0x1914512c7290cc5 0x28a631f89be944f 0x10724bec97d0835) (w 0xc042ff4a2b81c2 0x9da517c483145b 0x149c4ce4a318c62 0x54c0ab8276933b)) (q (w 0x170c25785fe9467 0x28de0738106946b 0x187c30e888d000e 0x22362e589e88c3f) (w 0x190a51cc34d0985 0x28f634e8a3b8e6e 0x29061848a3f8206 0x290e245898312c5)))) (q (q (q (w 0x266a522c5bd0bf1 0xc341a0499b82ba 0x26a4524c993148f 0x8a428580551353) (w 0x165c1fa85da9497 0x153417489c6949b 0x271e2f385eb044a 0x9da527c40f1355)) (q (w 0x422528c1090d02 0x16345264a5380ce 0x6d414b897992f2 0xd041b683ad02ba) (w 0x142402a840f061a 0x142c2d48a4b0b4e 0x29340e98a4e949b 0x29362d4850b00aa))) (q (q (w 0x142c02a81d31351 0xeb44bc49a98b52 0xa5c2198a47104a 0x292c52689a9036a) (w 0x1424285805502ba 0xa4a4bcc5a90b4e 0x51c09749a984b6 0x25e2526c0851497)) (q (w 0xabc4eb49798c1a 0xc340ae805511e6 0x5744bb81b493af 0x11444c14a4f80aa) (w 0xd4245840b083a 0x9ac2ff801b0fbe 0x9fc142858f0b2a 0x8c40d887cb01d6))))) (q (q (q (q (w 0x1f3c1a083b3149e 0x142c19285ad0866 0xc340ae805511e6 0x161c1494a4f93ae) (w 0x181c3ef4a558836 0x295e19287cf0c5e 0x228452cc2dd0ef9 0x574186833707d2)) (q (w 0x1f2c52b87d900aa 0x251452785a50556 0x25e44eb818d0fba 0x295e19084f6949f) (w 0x296e135801b1272 0x6c49cc1831271 0x1a243698a5494bb 0x297e03881068d13))) (q (q (w 0xf0449d4a618c7e 0x190c31486f5098a 0x1c422880e1020e 0xfa449884070852) (w 0x25e428583370866 0xc340ae805511e6 0x7cc11481e9149e 0x142c2d289aa8c53)) (q (w 0x9ac52e464380aa 0x296a498c27f050a 0x13c42ba493b84f2 0x6c0c383ed0812) (w 0x190c49d82831272 0x23cc284850b1262 0x7a44bc89d702ba 0xd041d683610452)))) (q (q (q (w 0x1540f9830d0c52 0x190e15589768c53 0x23cc4eb8629036a 0x18a602a815d061a) (w 0x18cc479c63f0211 0x24e60b381c69263 0x1e4a49dc2d7100d 0xb5c42b82d51142)) (q (w 0x10cc02a815d061a 0xb543c948a187d2 0x25e419b88a09357 0x20a44d388069143) (w 0x275e0858128934f 0x25e445082d7134d 0x291a450c325031a 0x21405c4a4f80aa))) (q (q (w 0x293c219894a94b7 0x297616b89e89297 0x20448448a19142 0x10041fe812f0252) (w 0x107445d84c29213 0x29964ff810694c7 0x254a533c2530171 0xc944ae87750796)) (q (w 0x24e40c0884292a7 0x6c36986330cba 0xf7c1f683f712c6 0xbdc2e481f90b2e) (w 0xc342d68953053a 0x1540c6815d064a 0x606414848b10ae 0x1b4a14ec3210819)))))) (q (q (q (q (q (w 0xc941ef89631262 0xa5c0a2895f00e2 0x21e407081810532 0x1c430389e90916) (w 0xc941b583b70766 0x1f7442b81b10a12 0x25e441488a10356 0x60602a830d0682)) (q (w 0x60419b894b1355 0x60616b897910ae 0x1dda14bc4bd069d 0x1c449c4341828e) (w 0x1f3c24587de87ef 0xfb413785968a13 0x114c1f08a428c67 0xb6c3ac89c68da7))) (q (q (w 0x16cc26086f90df6 0x42c06749318916 0x9bc4afc0d312a7 0x7400d8a4387da) (w 0x1b04397861d000e 0x116c22b877f06be 0x39407486d31262 0x122c3f0887901c2)) (q (w 0x1c430387f50c5e 0x1fcc3cd87ed0f92 0x5740c681810fca 0x154186832509fa) (w 0xcdc1cb862912f2 0x1b0617d85fe8c3b 0x278a369c99d03f2 0x22843f287e10c5e)))) (q (q (q (w 0xc940c6861d0356 0x1dd230ec3370c52 0x41c3c9806d132a 0x6d431f81d505aa) (w 0x1714118875303f2 0x3ac2fb85fd0d12 0x269c403899b10c2 0x756414815d031a)) (q (w 0x95c0a181471355 0xa6414d85791322 0x1fcc0ea82ad0362 0xcdc30e89450b52) (w 0xdb41d983ad076e 0x25e42858055064a 0x26bc37e41d58c52 0x1c4241886a8c3b))) (q (q (w 0x228616e87f28d13 0x1fbc4a589318efe 0x292431489790302 0x19720c0c05503aa) (w 0x18342bc41d58ea6 0x251608781288c53 0x165a4a5c3e90851 0x2662163c2c9058e)) (q (w 0x1312164c30d084a 0x109637d83cb0df2 0x125c1af88b70dd1 0x6d417c85fe8df3) (w 0xbe60ae81f10b8a 0x28a360c5c50d81 0x16cc46d48b78466 0x169a4cac48b12f3))))) (q (q (q (q (w 0x263c41c8999886e 0xaac2d4498f8302 0x18b63168662934f 0x263c0c086131071) (w 0x1022331c98f0c0e 0x1d4c37f498f87d2 0x9dc2c284e69493 0x15e41c3857294d3)) (q (w 0x29b621985ac94d7 0x1402537c0710391 0x16aa538c41b0b06 0x10d42d54a73886e) (w 0x29de04c80ba94eb 0x1d5a3a8ca490ea1 0x184c2d44a498e6e 0x29ee26e851094f3))) (q (q (w 0x281a53ec49f084d 0x109a4fdc26713f6 0x10aa53fc3ef0932 0x17ea540c0f707e2) (w 0x61c13e4a838952 0xa8a542c1eb04d2 0x4ba543c05300aa 0x15244754a89841a)) (q (w 0x160c2824a8b8a8e 0x2a3e26e850e951b 0x1c0a548c5450a0d 0x1bec38347038e6e) (w 0x2a5629485d89527 0x2272524ca490e1d 0x1c4244ec7e30fde 0xf3c26a47118e52)))) (q (q (q (w 0x2a6625184d4952f 0x2a6e1e7849f09a9 0x14520eac1d50e15 0x2a762a2870b864a) (w 0x2a7e0c680e10545 0x8ea382c7290e09 0xc942884aa18132 0x23fc39a4aa3831a)) (q (w 0x23fe546841a8e6b 0x166c20e887d0e61 0xc942824aa58656 0x2aa645a8872954f) (w 0x13a2555c4311295 0x14cc2ec4aad8626 0x24061158900955f 0xd52558c04b0a21))) (q (q (w 0x17e235cc6fb0d72 0x164c13e4ab38b16 0x2ade2c98280956b 0x1a55cc3930121) (w 0x128421646258c4a 0x2af60d982a29577 0x2ea55fc0990285 0xbfc4884ac1812a)) (q (w 0x2b0e0c182809223 0xbfc2fc8235053d 0x8c415142ff8b7a 0x17b2562c26710de) (w 0x2b140fc4ac791be 0x136c2814ac98b82 0x2b3625084289597 0x2b3e0c682e50549)))))))) (q (q (q (q (q (q (q (w 0x21ba350c6a30d41 0xf6c05e4ad19222 0x2b56016812e95a7 0xcac56bc4db0a09) (w 0x2a4e549864695b3 0x1c3a56dc051053d 0x11bc203470f8e6e 0x2b7626e850c8e6f)) (q (w 0x1e0256fc5b30bd1 0x2b8e4038ae185ba 0x17f42fd85591339 0x2b9e16e878a95cb) (w 0xb942fd4ae9909a 0x1b044608ae495d7 0xbec2fd48c18aa2 0x61a576c99d03f2))) (q (q (w 0x21ea577c02d041a 0x13445b487b805e 0x2bbe0ad8aee916f 0x17220dbc15d036d) (w 0x148c2b145c98a4e 0xcfe186833e8ac7 0x137a1a1c30d0685 0xc2c19144df8622)) (q (w 0x6d60ae81b48647 0x6e20ddc15d0375 0xc341a241b982ba 0x150e2908542868b) (w 0x6120c3c15b030d 0x56c0c4418582b6 0x62e0ad818a8313 0x2402496c5231259)))) (q (q (q (w 0x1464298490182b6 0x14be28c852e8a63 0x6820cec1550339 0x5540cf41a182aa) (w 0x9960ab8264833f 0x153a0b6c15302d9 0x146c2a6454f8a36 0x5be0a9816e8a9b)) (q (w 0x29ca4fdc2ab13f5 0x7b44c64af18c1e 0x7d60fa8a84931b 0xe9244ac36f1129) (w 0x146c54543a58922 0x24261858908950b 0x1a311c623000d 0x1884003461b8c36))) (q (q (w 0x963158024800f 0x79a310c66903cd 0x19bc0f3462b8cd6 0x89e33a822683cf) (w 0xd7a132c67d04c9 0x1afc1af46698d7a 0x19be361835e8cd7 0xd7a33ac6c506bd)) (q (w 0x1b241d5435f8d8e 0x19f636783e68757 0xf9a35ec6d107cd 0x1cb42c443e78d9a) (w 0xeae3a983aa8b13 0x18e22c4c7470b11 0x1ca401246398e52 0x89e3948226804b))))) (q (q (q (q (w 0x192a323c6fb0c8d 0x1a8c31d464b8d46 0x188639f86208c77 0xf9a334c73f0cd1) (w 0x1d0436f43e78e7e 0x186e3a0861a8d47 0x19aa315c7410c55 0x1cbc327466b8e82)) (q (w 0x195e39786568c9f 0x1aba353c72f0d4d 0x1cbc13246af8e5e 0x19f6397867c84cb) (w 0x79a003c723000d 0x1c8c33741e78e46 0x18d637686348cdf 0x1b92354c6ed0d51))) (q (q (w 0x1bb431146bf8dda 0x19d637686748c47 0x196a329c6970ca5 0x1a5c33d465b8d2e) (w 0x1a5e40a801a8cf7 0x6a1b4c3690035 0xc2c00d430f861e 0x1b0e3d1801a8617)) (q (w 0x6a362c8130035 0xc4400d430d861a 0xd8e1b1801a8623 0x6a1b7c36f0035) (w 0x203c00d46c78f9a 0x1b3640c801a8d93 0x6a367c81b0035 0x1fdc00d46d19016)))) (q (q (q (w 0x1b96408801a8dbf 0x6a376c80d0035 0x1d9c00d46fb8fc6 0x6e3c1801a8e47) (w 0xdc200cc01906e1 0x3c1b847298f4a 0x5600a8370801f 0x1a5a1b8c7bb0e51)) (q (w 0x58426f46978f76 0x1b0e0a886c289bf 0xc42362c7b90d89 0x1e64363431182c2) (w 0x1b263d886c88d8f 0x1b3a366c7c30d99 0x1ea436846cf8f8e 0x1b7e3d086de8da3))) (q (q (w 0x1bb2372c7b50dc9 0x1e7437d46ed8f5a 0x1c8e3af87228df7 0xa9200dc77b0035) (w 0xd9444a472993a6 0x1cbe0a389088e5b 0x29a239fc58504ed 0x3c187474182ce)) (q (w 0xfb44498557002a 0x5400c88168e8f 0x14423a9c853001e 0x1a4414847678356) (w 0xf542b847838eb6 0x163c13f47a38a6a 0x1eee48882a08f4b 0x1464100837f11d5)))))) (q (q (q (q (q (w 0x1faa3e6c4e709d2 0xcb44dd47e38656 0x1fde20c841d07c6 0x1dfa405c1770501) (w 0x203e16b880d85ba 0x223a408c3cf0999 0x6ac28748138aa2 0x177a40cc551102b)) (q (w 0x1144260481b88fa 0x2256189840a9127 0x9f2484c4b512a9 0x7d413489d38062) (w 0x29a6577812e83eb 0x1d14273857d0ba1 0x27741ab4a8b8e02 0x2bce0b184e893bb))) (q (q (w 0x1a1a57ac4330b55 0x17ea57bc191032e 0x83c0c34af98b7a 0x163c13e827f0062) (w 0x9fa57dc5df0bb6 0x26ea0fac26903ea 0x121c4914afd81c6 0x178e2f185889247)) (q (w 0x3c257fc58f0bb9 0x282a003c0070c7a 0xa340e440f184d2 0x120c2fb463d820e) (w 0x9843434b018a8a 0x1a1e0e3828f02d2 0x16fc25683ef12d1 0xfc407a80ce92d3)))) (q (q (q (w 0x344085826b1607 0x199c324863c960b 0x2c1e07181028c7b 0x2c26032805d0c49) (w 0x1302583cb070212 0x38c1484b0b917a 0x63c1d4862504c2 0x7240b481650326)) (q (w 0x98c1484b0d8396 0x2c32588c0e3161f 0x1ce2584cb111612 0x121c2604b0d944a) (w 0x2c5625a8af89627 0x72414584e30b11 0x1d4a271c1070396 0x2be41dc8b178956))) (q (q (w 0x161c1484b19948a 0x2c7625a85fe9637 0x176a58fc0710c79 0x79c3494b218b82) (w 0x115458942e385c6 0x2c4e1c680908d27 0xe2c591c0350645 0x2c9e0ca8504964b)) (q (w 0x2c22594cb0906bd 0x101a595c6910cce 0x2cbe23e8b2d81b6 0x2c64598c38f0bb5) (w 0x101a58cc5bd11ae 0x12b43a94b3381ba 0x20405e4b358966 0x2ce62c0828e966f))))) (q (q (q (q (w 0x216c00780150d9d 0x25404280b29677 0x2cfe27387ae967b 0x1b3a57ec0e715f9) (w 0x22ac44c4b4181fe 0x1bf437886911133 0x2d160be82129687 0x102c1c6802f0645)) (q (w 0x17425a3c0db025e 0x11a43a94b498a3e 0x2d3616e87909697 0x2d3e07a80fb102d) (w 0x2d4610c821b0bd1 0x2d4e10c821b0bd9 0xa1414182670569 0x2d5e1808af896ab))) (q (q (w 0x3f42154b598c06 0x19a438b853096b7 0x1464100837916bb 0x2d7628c8b5c96bf) (w 0x86410b8b3916a1 0x1b2e33486ca9673 0x2a825b0c2010a61 0x180c4aa4aa185fa)) (q (w 0x2d9632489be96c7 0x139a5b3c5a30e7a 0x180c57c4b698a3a 0x2db65ac880096d7) (w 0xb0616082650cd9 0x1b325b7c5850a09 0xd7a5b8c0ff01ee 0x85c14a467b8cf6)))) (q (q (q (w 0x14645a44b738432 0x2dd626d85889693 0x2dde0aa8153038d 0x27942e84b7980e2) (w 0x2d524f2c52b06ea 0x10c2824b7b82c6 0x86c10b8aca8087 0x2dfe032810896fb)) (q (w 0x139c5c0c7050e71 0x14025c1c4db0b42 0x4225c2c3a1074e 0x10402141c38386) (w 0x2e1e324873c8087 0xa3a5c4c5a1020e 0x15442bc4b8b85ca 0x2e3e26d84e4971b))) (q (q (w 0x176a5c8c3c313cd 0x1c725c9c2830b1e 0x2e5628c8b610752 0x2e5e28f851b0bcd) (w 0x2e6617485bb0bd5 0x168a5cdc38109c9 0x1b8422f4b87970e 0x2e763248a5e8dc3)) (q (w 0x102a5cfc4db0085 0x2e7439e4ba187d2 0xe742f34b9d8b46 0x2da25d1c48d0986) (w 0x36c44a4b698a32 0xf0c1aa4ba587d2 0x2ea601a830a974f 0x2d1a5d5c3cb06ad))))))) (q (q (q (q (q (q (w 0x2ebe1f48bad828e 0x297a51bc05d146d 0x11f45d74bb181c2 0x6400a86c89767) (w 0x15442ff4bb5801e 0x2ee63238102976f 0x7225ddc0dd0d99 0x72a5dec645144a)) (q (w 0x1cea5dfc109144e 0x15442894bc19362 0xfa406d840a9787 0x29a65348b54978b) (w 0x2ea25e3c2e50bd5 0x3f41534ba982b6 0x2f2e241842c9793 0x2f362d189af0e79))) (q (q (w 0x2d1a5e5c3251795 0x12342f54bcf87d2 0x146428e84e497a3 0x2f562dd85e897a7) (w 0x2f5e20483890901 0x1ce25ecc55712a9 0x235a5edc5a10e22 0x7d40fc4bdd8a76)) (q (w 0x2f7e129824d03eb 0xf4c09e81230171 0x3ec04a80150966 0x26c1e980b897c3) (w 0x276e2a289da97c7 0xf4c2a98337077d 0x22e25f2c4b30136 0x1c6c2974be78c06)))) (q (q (q (w 0x1c9c2a64be98cea 0x2fb6434810697d7 0x2fbe11f82430ce1 0xc2416d82ef11d5) (w 0x2fce177830897e3 0x2fd62aa81b10a1d 0x1b425fbc60317b9 0x209400c800f002a)) (q (w 0xf2c0a3877297f3 0x29a45fdc9eb06ae 0x1c45e28313037a 0x114422d879101b6) (w 0xd5a5fecb67104e 0x1bf24a6c4c3129a 0x2ffe2628b6596ca 0x2d1217ac69505e9))) (q (q (w 0x7e4040853d04a6 0x26c08688170ea6 0x50c09f80950132 0x3f418081470876) (w 0x21443df86f9160a 0x120c42f882710a6 0x2d344028bff0736 0x2ffc1e283cb0ee6)) (q (w 0x2d94260469596ce 0x23aa34ac695168b 0x12344ee831505a2 0x23ac03883c5090e) (w 0x21443de823f0486 0x2d96243848d05a2 0x24fe184893f0391 0x2ffc1e289b317e1))))) (q (q (q (q (w 0x12342438b6500e2 0x2d1416888510f7a 0x2d9c4208bfd0d2a 0x2d964f583568d2b) (w 0x1e445e2831300e2 0x2fc6228845b097a 0x2f8457789fd0179 0x36c5348b5508f6)) (q (w 0xbac49f49fd828e 0x2f7c4fe4a69831e 0x1e4437c8bdf8876 0xf141e5877305ba) (w 0x2fc45ff83c10736 0x209c42988510f7e 0x6f434a8287056a 0xb6c3384bf196ce))) (q (q (w 0x19d41688bef14d2 0xc4c038894d0786 0x114c3c880db1742 0x1ef4228845b08ae) (w 0x2dfc4dd4bfd90a2 0x19b4038810701c6 0x21443de823f0486 0xb4437e8649146e)) (q (w 0xc22600cbfd0982 0x1bf43508c01163e 0x209c5f88bfd0982 0x2caa58fc69516ce) (w 0xd5c35d82d117de 0x123425e867506be 0x1c4229845705da 0x2ff64d7875a97e3)))) (q (q (q (w 0x1c45f88c0191b6 0x1e4406d8ba10626 0x21443de845108b6 0x1940124c038b66) (w 0x26ec1ba837b02d2 0x23345888a37098a 0x1d2c3a686910c92 0x23ac29585d10e9e)) (q (w 0x9611f82430cda 0x1744584852b06bd 0x1a74441874512b6 0x9418486990d36) (w 0xbb42d9848d090e 0x2c2c46d402585a2 0x2c7c2d98c03004a 0x210442887bd0d2a))) (q (q (w 0x17fa1bdcb67104e 0x24442fd46958b16 0x1d2e2de860317ba 0xc943a6c3e9085d) (w 0x12f44d786bb06aa 0x13123a7c48300e2 0xb3c3c8494f929e 0xf1451bc8eb1766)) (q (w 0xfa42178325129e 0x8fc03888510f7a 0x2c2e12287730486 0xba417782d90ce1) (w 0x1e444d9c9b30612 0xf143b986751766 0x1d3c5858bff0796 0x217c246848701fa)))))) (q (q (q (q (q (w 0x1ef43df84830e96 0xdec42e885310a2 0x2d9c413880500e2 0x2f744888b188e97) (w 0x217442987bf0c06 0x1b74167845e8e9f 0x1e42585c66911d6 0x2c7e22a8b199766)) (q (w 0x2ece1bb83c31616 0x2ecc601c61d0985 0x1dcc42e88510f7a 0x1c411f8243048a) (w 0x1b744d9845e9767 0x26ce03886690cea 0x217442887bd163e 0xddc1e583c30ee6))) (q (q (w 0x2ecc4d786fd0986 0x1d3e3a7885f00e2 0x21aa5d9cb9911d5 0x209c402874b0e9e) (w 0x1d2e5b3807106f6 0x14e42bb83850bad 0x12ac258822b0ea6 0x7d42ac89550bf2)) (q (w 0x1efc2de860317ba 0x23aa0fac85d10a6 0x1dcc58c8459059e 0x1ef4122823f0486) (w 0xdf44d9422b90a2 0x8ac4d786bb06ae 0x217442887bd097a 0x8ae243848d00e2)))) (q (q (q (w 0x19244f38b110c3d 0x1bf418c83150d22 0x187e03884c513ba 0x8fc1218a370ee5) (w 0x1d3e42887bd048a 0x1a74441895b1611 0xd7c3a783090d32 0x121c115861f078a)) (q (w 0x217442887bd091a 0x2c1a115c2ed1082 0x2ecc1af875b0c92 0x1dcc58f8243047e) (w 0x217442887bd048a 0x187e0de81f510be 0x248c441895b1651 0xc243ad86990d3a))) (q (q (w 0xddc1e1861f135e 0x210442887bd1806 0x217c11582ed00e2 0x6f414382b503ea) (w 0x7d442f822b10d6 0x1c43a58287056a 0x2d9c1bd8827037a 0x8ae45585ec83eb)) (q (w 0x1d4a1bdcac70611 0x177223fc47f08d6 0x220c44c461f8b82 0x1d3e18486990e97) (w 0xd5a44cc1d50391 0xf2c4d7c6450d6e 0xc641a94a37820e 0x13a44fc81c6958f))))) (q (q (q (q (w 0x71a4fcc4db032a 0x6540e34b0783aa 0x2c662a285e69613 0x101c20483890645) (w 0x2ca600580d5163f 0xf4c24081470169 0x1762602c36b0136 0xe6c2604c078b82)) (q (w 0x255411b8aec9813 0x2c425eecbdd15f2 0x2a4c0844885910a 0x27544fd81869527) (w 0x58c5034c0b8556 0x4243228a25038e 0x99c15582a3031a 0x303e29d85d8981b))) (q (q (w 0x3f46064c1183f2 0x304e1898352981b 0x191406e86b70812 0x3ec1928107061a) (w 0x2ca4214842701c2 0x1e8460ac3e90866 0x305e0fa8071181a 0x21ae202845110d5)) (q (w 0xc8a60cc0151751 0x36c5714c1b801e 0xe245914c1d8812 0x36c1c484069647) (w 0x200c60e8ae31836 0x10241c48c1a983b 0x11e44824c1f880e 0x307c06e86df002a)))) (q (q (q (w 0x12b42598c1d0c1a 0x200c1f484331652 0x1c40fa8c17181a 0x305e3038992981b) (w 0x1f3260ec7c71829 0x9840c781bf1746 0xc240ab85810b0a 0xbb414882951246)) (q (w 0x220c3208701183a 0x1bd434e863f1156 0x10a407081071476 0x30520dfc3e90866) (w 0x6fe60b81bf0f62 0x15442fb858b0a1d 0x162c2864c158c0e 0x15440c08c1d8bee))) (q (q (w 0x1c5260ac607182a 0x2b2c1478c218d22 0x17dc2cb854504b2 0x30961818ae49847) (w 0x19d2613caa7085d 0x92614c48d090e 0x70c0e3402597e2 0x70e32486671656)) (q (w 0x279a534c23f14d1 0x138a5f8c48d090e 0x984324866717de 0x255c3ad87550b0e) (w 0xf0c4f385b91246 0x2bf43118bf11406 0x39c0718319062a 0x2d92271c2ed143e))))))))) (q (q (q (q (q (q (q (q (w 0x30ae2718b65878a 0x1aec1a989f90669 0x1abc57e81c302d2 0x121c6158bf106be) (w 0xbb450f80e7091a 0x59434341c389c6 0x1a44333870109d2 0x255c3ad87550b0a)) (q (w 0x7fc47546878bd6 0x16042dd85b912ce 0x280c1e183c50d0e 0x38c07384e30386) (w 0x70e53482ed143e 0x2bf44dd8885020d 0xe8c1e189508d0f 0x2ff449185ed13ce))) (q (q (w 0xc6418a868717e2 0x2f545f7468785da 0x1aec3588b2b1156 0x1abc2a68335138a) (w 0x30a45f8835f0e4a 0x2d94243848d05da 0x64c343819514d2 0x1a4c17147258386)) (q (w 0x1d6415c88cd11d6 0x15142aa85ed03f2 0x8f42bd85790a76 0x7d2442c30903fe) (w 0x6fe6068071037e 0x2cea501c43d092d 0x1bc2595c85b0032 0x10cc435422b8456)))) (q (q (q (w 0xc4c241886b87d2 0x1adc19283529677 0x42407d86450856 0x307c60d80dd06c6) (w 0x1f1c42d84ad0966 0x10cc4358b29096a 0x2d9624182ed07d2 0x10cc21583251441)) (q (w 0x22ac50e4a2187d2 0xfa42198406943b 0x287c0708a209857 0x2cee0fa8b3b16ca) (w 0x120c435831316c9 0x1b3c06e8c1e96cb 0x288407d84ad0966 0xc4c1f484331652))) (q (q (w 0x12d442d848310d6 0x13041218b0a9443 0xc244918873172e 0x1adc35088ab0dee) (w 0x17b2585c6bb0d62 0x19242a68c2d8eb6 0x1abc0708721020e 0x30be19283350856)) (q (w 0xf146178b0b1389 0x21ac189894d0786 0x120c0fa83e90866 0x5540c781931442) (w 0x7d459d819516ca 0x6fe0df8c0d00e2 0x136c0ca88990a09 0x226607e88c890d7))))) (q (q (q (q (w 0x41a510c60111ad 0x17fa513c1c9144e 0xf242624b0b876a 0x2cee22d84c08793) (w 0x2d960af815b04f9 0x384606c325085d 0x36c06e801a985f 0xc32619c0fb1863)) (q (w 0x3546184c3581aa 0x1d2e176874a9863 0x144428682350369 0x282651d8a08986f) (w 0xc2226fc52509bd 0xbb43a74c398d32 0x30ee06a84088e9f 0x28824e9c9d304fd))) (q (q (w 0x11242e44b319662 0x30fe1f8830e987b 0x179a38ac6490e29 0x179a45ec4c1117a) (w 0xbec2fc4c418b66 0x94c126899d03f2 0x31160388c029887 0x29ac62187690796)) (q (w 0x120c25b84af17f2 0x1ea44128c150aa2 0x155c4cb4a6b8c0e 0x11a45fc83d31887) (w 0x4ba623c82508f6 0x51c3a38c49810e 0x2fe23a3c3eb01b6 0xfac3a384b71892)))) (q (q (q (w 0x51c06d8c47175a 0x308a3a3c7a9104a 0x114c37c4aeb95d6 0x2ffc19484571847) (w 0xf2c122886b188a 0xb743c287470ed2 0x178403888231052 0x7d430389a70ff2)) (q (w 0x2f9a3a3c1bf103e 0xfd62de8aeb07ea 0x2bae29c84791151 0xfd425b84af17f2) (w 0x208426f81950e8e 0x181c4d387f914d6 0xfd60df81f5103e 0xfd43a3c6070b4d))) (q (q (w 0x26405c43f583ea 0xc0c2fc4a6b849a 0x24343c24bff8ab2 0x7d413382ab05ba) (w 0x946004c47837e 0x1a1a012c5b300e2 0x1fe401284e30326 0x1c441187a7188e)) (q (w 0x6fc1fa882b103e 0x130412189b2804b 0x22ac46689231766 0xf1444286990d3e) (w 0x1a1c4a683c10786 0x70c0ca81931042 0x1e9c3d488250e4a 0x1c453488291046)))))) (q (q (q (q (q (w 0x269c3fc82ed103e 0x9cc01288290c1a 0x6fc1fa882b03ea 0x6fe04a80b2804b) (w 0x302c2ec820f140d 0xa0a0e1c6010b7a 0xa0a0facaef0b2a 0x17bc2ba43f58806)) (q (w 0x14a410483830b2e 0x13b40c3832309b2 0xc4c0b1803509d2 0x1ccc3808b5509c7) (w 0x1df45e280db0b46 0x114413382a90fb6 0x2eaa343c3e908b6 0x2ebc3c0472580da))) (q (q (w 0x130a442c45108b6 0x1d924d9c34f0742 0x1cec4d88725110a 0x1e045e285a30626) (w 0x116c2288687100a 0x1f4c15487fc8d0f 0x7e2343c687110b 0x934104805505f2)) (q (w 0x27f421782a70ad2 0x2e8423480fd0602 0x99c06d8b5509c6 0x120c38087d90f32) (w 0x1d8416e877d07d2 0x131426083c10796 0x168c399873b119a 0xbe601282a90fb6)))) (q (q (q (w 0x9a413c8a0103f1 0x15442f784df0b2e 0x5b2271c5750ab2 0x13941af83190ca6) (w 0x2a2c2be85b50406 0x27f63a287010ba2 0x136c280834b0211 0x15d42a285510ffe)) (q (w 0x1d9412a89fd0a52 0xf041e583c3078a 0x192448f88cd098a 0x1cf439987310e76) (w 0x1f2c40288010b46 0x1854139868705f2 0xbe601288850976 0x13b2343c3c31365))) (q (q (w 0x2f1418985cf16f6 0x114422d877d01b6 0x1f6c2d187330e02 0x28061a681089367) (w 0x1302534c39b0df1 0x23a42624bab91d2 0x25404086e4975f 0x51c58280bb017a)) (q (w 0x302e3b78ae91803 0x3ec04a81190289 0x36c61880d50eba 0x165c14185c50be2) (w 0x110c2c482dd04b2 0x178437c843b0b6a 0x120c262839b07d2 0x1ccc3a28b490982))))) (q (q (q (q (w 0x36c1414c478b46 0x162416e82590f22 0x214453485b50886 0x26c3a94c4b89b6) (w 0x51c5a380bb08f6 0x41a626c2dd0f22 0x2df41844c4f8696 0x1392629c2eb18a3)) (q (w 0x40a62ac3150a56 0x2d243368c5795fa 0xb6c033874505a2 0x41c18c8afc98b3) (w 0x316e3368c5906ae 0x92c3b8875f0da5 0x1b4e2ba825104aa 0x1d42718b05061d))) (q (q (w 0x1ed43b78ae900e6 0x15a42a885231816 0xf0426084830da6 0x168c39d88cd098a) (w 0x14041458c4e8ebf 0x1d7c56584db0b12 0x16d422186d30a8a 0x9cc4fe86f90a52)) (q (w 0x1cf432485e1004a 0xf045a48731123e 0x120c380874513ca 0x13141e584c10736) (w 0x168c399873b119a 0x94412581f88ebf 0x2722605c5750d82 0xf0c3b989fd04aa)))) (q (q (q (w 0x21441e089e50796 0x2d2a4e4c7450e02 0x1e441898bc5071e 0xe5c2be82dd09ca) (w 0x9cc29489fd0ba2 0x2d2e3a2870110a2 0xb94165810d0f21 0x7e44ce881305ba)) (q (w 0x94412581d30612 0x313e42987bf047a 0x2d2c2e8857d18a9 0x2d2e3a287010a52) (w 0x5dc5e1833d102d 0x2143c84c5d839e 0x7e416e81710426 0x1d4c2e185ff0606))) (q (q (w 0x2241094c5f87b2 0x69c0d681f9061a 0xa0c2c988130a1a 0x12d43608b0518ba) (w 0x1efc16e879101b6 0x1a84627855110a6 0x27245a584c50dfa 0x2d2e425855104e6)) (q (w 0x26418181a70475 0x2f943a9853d03f2 0x15d43b9843b0d82 0xf2c1e184830df2) (w 0x131426083c1078a 0x2d2c34d86f3189e 0x1efc2f0884b0aa2 0x316a5a5c85310a2))))))) (q (q (q (q (q (q (w 0x247c47c82db18a6 0x1bc437a86a10c92 0x316e16884c50dfa 0xfa462581d91899) (w 0x1dcc1e08a690876 0x1c0462a88510796 0x31640844a6989b6 0x313648f86a118a6)) (q (w 0x130437e86f10c92 0x316c4e4856914d2 0x21443de802504e6 0x1414145810694d3) (w 0x1c0c2728347069a 0x17443a187490e56 0x3843a6470389b6 0x1d0e192834b020e))) (q (q (w 0x14a436985450a02 0x1be42da84430e06 0xf141e583c30906 0x1c3426284c10782) (w 0x136c53486410de6 0x943af88511696 0xad425d86150bc2 0x205a381c2f9050e)) (q (w 0x317a3a4c813035a 0x1d7e36088530f7e 0x2bf2409c325084d 0xbac48e8b7314a6) (w 0x14bc38b87190c42 0x1be42da85d1040e 0x131426083c50786 0x19243a288cd05a2)))) (q (q (q (w 0x1cf4399873b0d22 0x210441e87af0b3e 0x12ec30a85e10e06 0x30043b7470385f2) (w 0x280427247198f16 0x168c39e86490b9e 0x2f4c5d2878c8f5f 0xb6c033816c94d3)) (q (w 0x280419284ed06a6 0x1364327850d0b9e 0x114c22b87af13ce 0x26c439e86490e02) (w 0x2d2e2a885a30e76 0xac62cc38b0645 0x9541f4871909c6 0x1dbc42487b5178a))) (q (q (w 0x29a41398b4b0f16 0xf04228845b0e02 0x136c3d744e38796 0x130a271c70109c6) (w 0x178401284e30df2 0x1c04534845308ae 0x1cec466845108b6 0x2f143c544e38b46)) (q (w 0x30c40d681de8e33 0x1b4a62ecba104f6 0x154462e856f0ada 0x317626d8b848adf) (w 0x164036856f0e32 0xc4c24183a106aa 0x138c1e186870986 0x1cec48f89b1119a))))) (q (q (q (q (w 0x114422d85a30e62 0xb6c00e816c89c7 0x14a41c584ed0646 0x279c12a864f0aea) (w 0xf041e583c30ee6 0xcd22b7c3130e02 0xd3a38cc34f00be 0x1bd402f88f9066a)) (q (w 0x1ba450184c31806 0x114c22b866b0d5a 0x2f14189870114d2 0x317e228845b0f22) (w 0x302c1c1875f07b9 0x27b23afc8530f7e 0xe2c3a98c618b86 0x1aec3508c4f0ebe))) (q (q (w 0x12ec24183a1069e 0x313e1cb85510626 0x1b4631cbad0ee5 0x15bc62f8c4f1806) (w 0x94139884b0aa2 0x29a422984570bc2 0x1e445e283e90e02 0x16222b7c45108b6)) (q (w 0x5b4001867d140a 0x58c13989e70c9e 0x313e5c284c28007 0x1ac435b891f0dee) (w 0xf0c632c329069e 0x13a42e6852d0006 0xc4c2b784db09ca 0x138c3c88bc501b6)))) (q (q (q (w 0x116c228802514d2 0xe380845308ae 0x114422d8bad0f21 0x1c943b9870307d2) (w 0x168c3c88bc50626 0x185400186b30e66 0xbe414382b50976 0xe381845b08a2)) (q (w 0x1db217cc71906ad 0x15be1e584e3975a 0x1be22e6c5511815 0x23342b784c30d0e) (w 0x167c189873b1362 0x20f43c483e9178a 0x115c22980031082 0x1784381845108b6))) (q (q (w 0x1312001c4bb0c2a 0x167c39d88cd1812 0xbac0cc828e8adf 0x1c660cd82928e07) (w 0x19c4336862315fa 0xe741cc8500975b 0x1d82605cc4f1813 0xf141e586f917be)) (q (w 0x15bc26284c10782 0x1f5c3cc85e11366 0x167c39d88cd0fb2 0x12ec30a80030fa6) (w 0x9452c80250fb6 0x1b4c29489fc9367 0x27945a483c10796 0x120c2a887010e8a)))))) (q (q (q (q (q (w 0x300403986e48da7 0x2f7e3b78255160a 0x28060b18a0109d1 0x136c2c4825904fa) (w 0x16d4221887117be 0x19241e08b490df2 0x1c043a289e50e7a 0x13141e5859f0e66)) (q (w 0x167c39d88cd0982 0x319e38f854e989f 0x178413986d3189d 0x233426084c50e66) (w 0x942b7859f0e76 0x1b240398ac08adf 0x1db412a814710e2 0x13141e083cb160a))) (q (q (w 0x15bc2cf873b119a 0x168c5a587328adf 0x2d2e133890c9583 0x2f7a627cba50d0d) (w 0x2b043d784db10e2 0x1ccc38082730796 0x29a401283c10b3e 0x46c2cf87330e02)) (q (w 0x2f7e1e1856f08a2 0x2f7c2618c4f0df1 0x114408d85e114d2 0x1ccc380845308ae) (w 0x167c39d88cd1362 0x1c942714a698ade 0xfa42d1873b1362 0x11445348bc50626)))) (q (q (q (w 0xe2c5e244e38ade 0x2f9421d8753071e 0x15d437984c10df2 0x178413985511392) (w 0xf0c1e283c110a2 0x15be1e5877304aa 0x272605d80270171 0x1d4c5f0809b102e)) (q (w 0x2d1c0a3885308f6 0x1be458281470876 0xf141e088510bc2 0xfa41e587730786) (w 0x1bcc62686f094d3 0x1ef453484c10dfa 0xd1c2804a699082 0x1c7c0b1854f09d2))) (q (q (w 0x314c260862b1896 0x1a7437a82d10a5a 0x28ec38089fd123e 0x136c53486410c7e) (w 0x1784139856f1096 0x2d2c40288510f7a 0xf0c1e280251082 0x15be1e5877304aa)) (q (w 0x2c14438874904fd 0x1bcc62d884b01b6 0x21443de856f098a 0x15be4208b4b100a) (w 0xe2c191886d0a85 0x21c62a885748e93 0x27f622883cb18c5 0x317c35686b305f1))))) (q (q (q (q (w 0x114c22b88510cd6 0x31841c1875285f3 0x214c3df84830b9a 0x12d43af45cd872e) (w 0x2534036877304aa 0x154417c83970b9a 0xfa42f084bb09fa 0xbe62288bc50626)) (q (w 0x173633586e91405 0x1bf4033864918ad 0x279c2e684c3129a 0x136c632845308ae) (w 0x17844fe82f91096 0xfa442088510f7a 0x1d242288bc50626 0x11445a58bc5100a))) (q (q (w 0x311a17cc4e30ade 0x2ba426d83cb1402 0x9cc36989e509be 0x1314260839b004a) (w 0x1cf4324870111d2 0x138e2cf87330e8a 0x138c2b7c2dd0f11 0x2b0426d878a89c7)) (q (w 0x116c3c683c30f5e 0x17362d187330e02 0x10bc19e8c5d0f15 0x102c06a8c331862) (w 0x120c37c86870626 0x26c446685cd0986 0x168c398873b123e 0x114c3c6878907d2)))) (q (q (q (w 0x138c228845b08ae 0x2d342f0802504e6 0x185400189b305f2 0x1b408440038976) (w 0x138e102816c85f3 0x143a2e6c5450a05 0x178428686638cc6 0xb2602982c88d5b)) (q (w 0x17c62f882c50b91 0x242359c3cb0985 0x9e05c80bb004e 0x16aa369c60f0b55) (w 0x18442eb47498c12 0x1ebe29985d68ebf 0x25424d9c0491561 0x15fc20c49e58656))) (q (q (w 0x130445d841893fb 0x2806492842a9177 0x10ac21483b30685 0x29a604280bc9407) (w 0x218a558c3eb0815 0x5fc27a4ac1951a 0x6042874bdf8a6e 0x1cc42cd4be18a1a)) (q (w 0x311e26e84f49867 0x13ca625c6070b51 0xfa42154c4d89ba 0x37406a86c6989f) (w 0x99c56d8a1298a7 0x315e02881b895b7 0x2f824b9c9730981 0x3a43124c5b89ba)))))))) (q (q (q (q (q (q (q (w 0x279c1af87f701ca 0xe961d283aa98bb 0x10121d5c8c30a09 0x10c447b4c5f8626) (w 0x21f448f8a7098c3 0x318e23785de94e3 0x313a632ca490bd1 0x3e41514c6981fe)) (q (w 0x31b626d84e698d7 0x1214637c3e11175 0x22d42f44c7188a6 0x55c1474c738b66) (w 0x3ac20d4c7582aa 0x31e65c0859a98ef 0x167c63dc8830e61 0x165a63fc29118fb))) (q (q (w 0x2ee43424c8189ba 0x101401984069907 0x9fc1358ba8990b 0x226a643c40b050a) (w 0x17f2644c48b05da 0x52c2674c8b8ab2 0x323e1ed84d2991b 0x2840a14c918c22)) (q (w 0x32562a885f69927 0x325e2cf8bc106a5 0x32662ab84a50bf9 0x2e062d08b8109d1) (w 0x102a64dc20f0309 0x129c6494c9d89e2 0x327e25485fc9927 0x32862ab84b70bf9)))) (q (q (q (w 0x1402651c47d0bb9 0xc0c5414ca597b6 0x40a541c60f0b7a 0xecc2154ca7912e) (w 0x10cc2144ca98852 0x32b63008af89957 0x1022657c65f0395 0x101a658c4070712)) (q (w 0x1c142744bd797ae 0xbb42f446838d06 0x1a744ad8a6e8e0b 0x52c26a4cb38612) (w 0x109c0298428996b 0x32e619c842c996f 0x10cc65b4cbb81f6 0x12c2154cbd87d2))) (q (q (w 0x330607d842e997f 0x10aa661c6130b4d 0x15040c24cc580a2 0x21fe43f8c76998f) (w 0x1342664c07106a6 0xbb41484ccb8292 0x120c2664ccd84b6 0x334625384cc999f)) (q (w 0xc8a669c0eb0525 0x41a66ac5330a72 0x6543174cd780da 0x31fe2c08c7e8c5f) (w 0x50a66cc339085d 0x1cec2cf4cdb813e 0x337e1f6840699bb 0x175a603c533180d))))) (q (q (q (q (w 0xe0c1c384050b1a 0x338e0758ccc99c3 0x30b265ac4a91969 0x22fc2f64c2d8d22) (w 0xf6404380bc99cb 0x2f763018bdc99cf 0x109a674c55b0ae5 0xfbc4da4ceb8686)) (q (w 0x33b617282a6936b 0x13ca677c3ef0851 0xa9a64dc4f71936 0x33ce2ca8cf18602) (w 0x175a67ac61111cd 0x33de2de85330c06 0x2eaa67cc2210a9d 0x1541a14cfb88a2))) (q (q (w 0x33fe12281ca99fb 0x22a2680c46f0809 0xa8a454c46f0c0a 0x15145224d038356) (w 0x2f662528bd89a0b 0x13da0d0c6570341 0xf3c6214d078802 0xa4a621c60b06c2)) (q (w 0xbec0784d09913e 0x9340fc80f1933a 0xcf461f4d0b84a6 0x237261fc42d0852) (w 0xd7a46ec33d012a 0x23aa686c381087a 0x612687c2f105e6 0x18344734d11806a)))) (q (q (q (w 0x1414110819c9a27 0x13743b34d158a02 0x187e30f81f89a2f 0x34661f680d50c4d) (w 0xa4268dc9111489 0x21f444180eb113e 0x5cc12781de9a3b 0x150427c4d1f80ea)) (q (w 0xbb424589328a83 0x348e16b879a9a43 0x29d2692cb870205 0x230c20e4a758c26) (w 0x2dda461c32b15b2 0x4243228b77944a 0x329c20c4d2780e2 0x2d2e1558b4a994f))) (q (q (w 0x1f045a582dd0ef1 0x1de41558a168ef3 0x349e69387968ef3 0x23ba405c0dd1015) (w 0xaa44bb48ef81fe 0x1b0c0d48c6a9a53 0x99c1548d2901aa 0x1cf43338b788d87)) (q (w 0x1b0c5bcc7970b3a 0x2de2361c7790f7a 0x1ef436180dd1a52 0x3f415146c38ef2) (w 0x34ae172891c8ef3 0xa92696c0e11a49 0x102a697c1a305fa 0x6c45474aad955a)))))) (q (q (q (q (q (w 0x234e4698418951f 0x24f2698c06b0211 0x2be2699c7c518fa 0x31d43e282e50942) (w 0x34d60ab8155127a 0x31ee2d08c7b0525 0x183c3028d330f79 0x1b0c3cf815702aa)) (q (w 0xa4c07587a69a67 0x31f40ab81551a6a 0x34d6361879f1a66 0x2884294853f167d) (w 0x1f142548a8315da 0x1edc0a88157127a 0x34d43de8d3302b2 0x1974441865f0e02))) (q (q (w 0x54c0aa8071038e 0x2bc2510c6c30f3e 0x1ef45108797055e 0x3ac20e4a219a6a) (w 0x1f141728d049507 0x247c49e8c750a06 0x1c40e3865d1106 0x54c0ab81550f66)) (q (w 0x1e7c48a879702b2 0x2ddc3464b3f8d86 0x5fc50a4b7780e2 0x12d42af8aed1a0b) (w 0x316c5bb893d0f8a 0x5543d3802509ba 0x1e5c3db815102ae 0x1e7c51087ab122a)))) (q (q (q (w 0x297a3dbcb3f0d86 0x3ac149868f0c8e 0x1e7c0ab81550f6e 0x1ede48a87970d86) (w 0x28863468a250c31 0x2c5259fc1bd0569 0x291258acc7505ca 0x55449e4d338aa2)) (q (w 0x2c543d34d3582ae 0x24f414987c501d6 0x1e7c63e815702aa 0x1ede3db87bd0d86) (w 0x1eda46ec07311b9 0x18343de4b158c06 0x1edc44187310b46 0x1e7c0ab8155127a))) (q (q (w 0x1ede58a87c50d86 0x30e258ac37f069d 0x8bc4474c399106 0x1f14510893c845f) (w 0x55c0aa85a70c0e 0x1e7c157879702a6 0x10ba510c4330d86 0x16b269bc5ff0b1a)) (q (w 0x334a510c4331442 0xa4a669c15702aa 0xabc3cb80eb16ee 0x1e7c0ab815514f2) (w 0x2dde51087a70d86 0x34e62d9848b0bcd 0x1f143cb86071229 0x1d6c0838d2100e2))))) (q (q (q (q (w 0x1a3c34886470db2 0x2ddc3d580eb19a6 0x1b0c3cf8a210f4e 0x1ef463e8cd28f2f) (w 0x2886361879f0f2e 0x15142a885030f65 0x5640aa860b0bfa 0x2dde51087a7096a)) (q (w 0x69c27a85371339 0x143c5bc858b02f2 0x17fc2fe858b0006 0x1edc3e081510aa2) (w 0x1eac51087a7096a 0x1f1463a82e516ee 0x1e5c3de86911a6a 0x1cc448f86c30f3e))) (q (q (w 0x5542e641518e7a 0x163461345cd82b2 0x12d40ac85cd0bfe 0x31d41728a210f4e) (w 0x55c0aa829301c2 0x1e7c3488d350f8a 0x1cf4398891f0d86 0x5540a887b282ab)) (q (w 0x5463cb87bd0b3e 0x5562cf8b0d038d 0x10ba0abc3cb0989 0xed4523415981c2) (w 0x348a361c50f0b9b 0x1544356479782a2 0x1eae15685ac8d5b 0x54c47288c519a5)))) (q (q (q (w 0x28ca0a9c1510f36 0x5460a8879b11aa 0x19ce2cf867304ed 0x26620a8c1510f79) (w 0xcac4d2479b8c1e 0x2ee434747b38916 0xff462647b781d6 0x1e7c1568d268f7b)) (q (w 0x258a0a9c5a902a6 0x18340a9479f864a 0x29da0a9c7970f82 0x122c26047c58492) (w 0x23561bb845e918b 0x258a0a9c15302a1 0x26965d183990afe 0x130a505c26d1415))) (q (q (w 0x2a744694a218782 0x1e5c3e04a33883a 0x54c3d389930c1a 0x15ec1d8856282a7) (w 0x31f44b747978ae6 0x1f0629d85de8f4f 0x2dde29c83d50af5 0x273a0a8c15302a1)) (q (w 0xaac56d41538a8a 0x2b6e1f48caa939f 0x33825bcc6031a65 0x3ec46e4bb9870a) (w 0x309e28c8d0c91bb 0x2cc2396c4670e59 0xdb46214b318b7a 0x30161b08c049887))))))) (q (q (q (q (q (q (w 0x1e603c800900f5 0x2cc203dc3ed1651 0x59c47a4b298c02 0xe241c6812a9663) (w 0x25c626d897098eb 0x177c5c9858d1939 0x31f606d847d0bb6 0x102a60cc0191831)) (q (w 0x2e4c2ef858d164a 0x2c9623e80db0bb6 0x13a2518c25b1461 0x71c51887090692) (w 0x2e4e26d81950a0a 0x255264ec16b04ed 0x182c6474cab8c0a 0x334e15685a8991f))) (q (q (w 0x338629d82530af5 0x34362df846b0bb5 0x177a691c4df0b2d 0xaac2d54d278716) (w 0x220c43e8d088b57 0x225e44b8c769a13 0x34ce1f180e50835 0x1a0c13b4d358656)) (q (w 0xaec15e828e8d07 0x25b64b68502857b 0x140210cc21b0432 0x34f626d8d3b8656) (w 0x105c1a783df1129 0x1cec4d8873110fa 0x34fe0758104912b 0x6725dac83f1769)))) (q (q (q (w 0x39420c4d41807a 0x19ac37484949a87 0x351e195841a9a8b 0xc4c1ef887f069d) (w 0xa4a43fc40d080e 0x30d26a4cad91842 0x98c1494c3581ba 0xf2c5d74d4b81da)) (q (w 0x156c19f80569a9b 0x17bc2cb4d4f8472 0x35462af85fe8bdf 0x10ba6a9c60112a9) (w 0x11d42694d558942 0x10c4680447587aa 0x11c025842c9aaf 0x16e424785e69ab3))) (q (q (w 0x31fe63f85e89ab7 0x544247849111d5 0x357e3028b569abb 0x13026b0c5910815) (w 0x271a6b1c4c306ee 0x54454249c782a2 0x2bde0a88af6950b 0x185a3e6c1510f99)) (q (w 0x54430d461782a2 0x18960a886248c37 0x188a4ddc1511375 0x544338462382a2) (w 0xea60a883a88ce3 0x1882336c1510cd9 0x544315462182a2 0x79e0a881e68c57))))) (q (q (q (q (w 0x1a3fbc1510fed 0x5445d9400782a2 0x23ae0a888ea9767 0x2fba160c1510581) (w 0x5441714bef82a2 0x2e560a88b9485c7 0x2eb257ec15115f9 0x54462e4bad82a2)) (q (w 0x5460a88d0e98bb 0x23aa687c3c10af5 0x34c3634d658786 0x35a63068cd29acf) (w 0x35ae3118659033d 0x2354337c66f0dc5 0x35b631186708dc7 0xcb42a689bb0e41))) (q (q (w 0x35be43189630746 0x35c640f81670f9d 0x15d26b9c3cb0ee9 0x195c0ce4d758ac6) (w 0x354c4034d778cda 0x10d43694d799012 0x3c00a86ec8da7 0xd7a6bdc8330032)) (q (w 0x3dc2144d7d8c4a 0x4d40974d7f87e2 0xe246934135825a 0x78c01481dc8713) (w 0x349e2c785d68053 0x27626c0c211025d 0x1b7422e49d982ba 0xd0c216445d8cd2)))) (q (q (q (w 0x79c17a4669987e 0xbd615489d483cf 0x1b760d6833d0a21 0x360e244848513cd) (w 0x25fa6c2c21b0a99 0xab415282a10346 0x361e48885fe92ff 0x102a6c4c2a91015)) (q (w 0x6343854d8b81ba 0x96c07582908e17 0x363e0258a469b1b 0x14326c8c1670395) (w 0x148c6c9c50f00aa 0xcf46604d958a4a 0x168458681c89b2f 0x36660ca896e961b))) (q (q (w 0x366e65e83e919d5 0x7226cec5851a75 0x315c1504d9f832a 0xfa42cb4c57853e) (w 0x144a6d0c5250a4e 0x3ac6844da3864a 0x1494291850c9b4b 0x1f640388b0c9b4f)) (q (w 0x148c287818d0356 0xc945154b0d8a4a 0x328c3c74a2b854e 0x34442794da990ae) (w 0x14840f68dab89ea 0xf6c2b84dad8a4a 0x2f846d7c8330c26 0x36c629285210a46)))))) (q (q (q (q (q (w 0x149429383df0b2d 0x214c11e8b0c9b67 0x6d40f682571b62 0x149428781f31b2a) (w 0xbb448e4b0d8a46 0x149c5174db19006 0x3241864a2f8a46 0x3ac3a740c98066)) (q (w 0x322420e474f8916 0x236427a4db58916 0x14840fb81f3107e 0x148c40a41f78a4a) (w 0x216c6d888158a4a 0x14942918be110a6 0x23665868833047a 0x1cf439886911439))) (q (q (w 0x34ac2ff4a1d8b3e 0x20cc5f0885311b2 0x8f429285230a4e 0x34ae58d8c7691b3) (w 0x21f439e869101d6 0x17fc42d4db18e62 0x148c29382e505da 0x36dc11e891c9b6f)) (q (w 0x16b421a8a469b6f 0x143c6ca850d03a6 0xdb42918db710a6 0x236646c8b0d0a4a) (w 0x32126abc3e91aad 0x200a6dbc46f07d2 0x2c3446c8db9902a 0x148c02a850e91b3)))) (q (q (q (w 0x12d446c4dbb8a4a 0x216c1768a1c9b7b 0x63446c84831b7a 0x287629185250a1e) (w 0x74c50e85ad10a5 0x2c3429285230a1e 0x291c6dc88d90842 0x369c586836d1b76)) (q (w 0x1a8411e896a91b3 0xb5c6d44a1d8e7a 0x2c36290852705aa 0x216a6d4c2eb11d5) (w 0x1a5a58ec2ed163a 0x99c14f469782ee 0x36cc0708d469b73 0x212415482670546))) (q (q (w 0x22426d9c82511b2 0x36f639e8dbb8c92 0x36cc4018dbf8b36 0x20942cd873110fa) (w 0x2c726d9cb0d0fde 0x2c76291852705ca 0x3706101820709cd 0x8f46e1cb1d1239)) (q (w 0x23bc34b81e09b8b 0xa8c07b82a904ce 0x371440182a904ce 0x7866d98b0d0fde) (w 0x200a34bc2670ef1 0x7840ed86971b86 0x8f458687ef1b66 0x786075888683b7))))) (q (q (q (q (w 0x200c3f784b5104a 0x2914669891505ca 0x1a5e2918d530c02 0x24543bcc2d70fdd) (w 0x1a5e303869710ae 0x214a477c1db10a6 0xea26d9c1db086e 0x1fba6e1c2cd05a6)) (q (w 0xa7c1338dc5961a 0x22ac43a88629b8f 0xc2434c8dc990fa 0x200c1568dc705ca) (w 0x10cc412848b0e9e 0x212411e8db31066 0x216c0ed885311b2 0x184c4194db391de))) (q (q (w 0x240c64e8bac9b97 0xb4c07181991106 0x259c34c869b059a 0x8f428b8309110e) (w 0x20fc12d88d91092 0x75c15784f50fde 0xbb429285210b5a 0x216c6d987ab1006)) (q (w 0x76e0ed885311de 0x184c419874f0049 0xa1c11e82b10b4e 0x209234dc5ad0fb2) (w 0x20cc3a788ef87d2 0x9e42d385970c26 0x1a6c27a8dad0b5a 0x8f429285210a4e)))) (q (q (q (w 0x97412f8af68d37 0x2bde16b885692cf 0x169c6d9c7ef0c1a 0x16b434d88030556) (w 0x59c5df469b83b6 0x36b4038883f1b9b 0x1f6411e82ab0fde 0x6541768cb29b5b)) (q (w 0x212411e8dad1006 0x27926d6c7d911b2 0x10cc4124dcf8916 0x23644248dcf1ba3) (w 0x244c4394dd380e2 0x122c4018dc705ca 0x183442b8dd10e9e 0x148c6e983c10ae2))) (q (q (w 0x1f646d6823d0a42 0x148c6d781db0d36 0x7b40ed82570a42 0x2dbc49e469b83e6) (w 0x247c39e8691032a 0xb6c47549138e62 0x19b26d7c2d116df 0x2d9c3ec4dc78a92)) (q (w 0x214c6eac1db1ba7 0x384153469b8d36 0xf6c30585709baf 0x2b026ecc5210a46) (w 0x3bc47f4ac18656 0xf0446748ff8666 0x17dc2b882e50906 0x375442986070bf2)))))))))) (q (w 0x1a6c42d8dd91066 0x149c0f681db04ae 0x8f429081f30a46 0x1a6e489859c83b7) (w 0xada467c0710395 0x21f46a3491384ce 0x6eac5a30e62 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,5213203264880092630391047202807894),(3,3173083187703512612868),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(18,1026920227353051177),(19,515044718053547161499015979150),(20,828759099802173573),(33,1612345298024325127),(60,11275468937),(61,125358822563987),(100,7342691439533838475398),(120,77075920897963378869551261),(154,1004423673719980172),(168,314468809833471633321831620652),(169,129754184147025),(170,544958097450631176),(171,193520556802065),(172,999917328870719511),(182,10773132750418941878276),(183,10773348923201055662084),(192,1121523314164293729),(194,810742502202318980),(195,1026915284316102788),(196,1026919682362613892),(197,1026919682631049348),(206,10846928735012546469894),(207,10847144907794660253702),(208,14647174191377277050886),(218,819750800968704134),(219,1035927981531660455),(220,1035923583082487942),(221,1035927981531652230),(223,6493974569610130817159),(225,77078356174455570743861416),(234,2941225),(237,15772033190),(240,47832917008437),(243,38085074311363111413989420),(250,8412665656650008526989),(251,129204764352612),(268,108210298300736012535848998),(271,1396146124410445839),(275,128452426897000134244352014),(277,1589840494832894014),(279,1040429932092973222),(306,14646976032994075500562),(331,12101501013750364815428),(334,1031445275443626117),(350,170428262178854),(352,262462330902642123870004674578),(355,124258908332187),(356,14966907031),(369,37480611379034499618013212),(378,100617462030500),(380,2293777),(383,77380661434325732129390767),(389,887298196832829572),(390,896305396087570564),(391,950348591616016516),(392,124804368744580),(401,125358017388676),(415,126458200178887),(416,1144002826575265808),(417,126457663250566),(418,126458200121478),(431,1837526928123871308),(433,923326993851793540),(436,932334193106534532),(439,986377388634980484),(440,119860593524899),(445,572017632124321840),(452,140754468577477),(466,68629144009654251201440942259461283910),(468,1842030525603495980),(469,1544791303614152742),(484,1585320401323008017),(499,1751949738842415122),(506,995403831692378276),(507,1333121018595975206),(530,235851754471441),(550,9371954918370892693659),(558,32040076413534073967443996),(570,9445746397714998100125),(575,9335169515514481582200),(623,15436906723),(625,10773389459995748507652),(644,9371909852130196578344),(663,1639370194458083372),(664,1639378441399271468),(672,8449626711987856973988),(673,1135037413527748780),(678,1648378493358686254),(679,1648386740299874350),(689,1144045712428351662),(695,125354795573348),(708,1878068121400131634),(725,1153058408301519029),(740,1144052860663316666),(742,131406002446470),(753,126035202667773253900558386),(759,9482775003198496850098),(760,1157563659545428159),(779,213856219611140),(780,162730472685604),(781,216055242866692),(782,2891784),(783,76473266007791356970631330),(784,1751958533056086060),(785,222652312633348),(786,224851335888900),(787,7748447747163028619411),(788,1139547610896007344),(789,1769972931565568044),(790,2433032),(791,38387195238940657773371433),(792,3547445),(793,137454121574547),(794,3318031),(796,3481873),(797,3547409),(798,15975164124848787365896),(801,136901480063124),(803,3514649),(804,3547417),(805,3547421),(807,3252517),(809,3350821),(811,3252519),(813,3350823),(816,2892073),(817,9187550532427432124542),(819,3547433),(820,549710667369995814319500083332),(821,1769972933713313868),(822,1783483730447679532),(823,1571814550109012044),(824,1819512527466643500),(825,66524010659876),(826,1824016129241759820),(829,1373656166504710220),(830,1787978535861379090),(832,2531609),(833,3726683693039764258852),(835,1585447395251576900),(836,122602056810537),(837,3137847),(840,3547447),(841,1585336894333083677),(842,1148548762098712766),(843,140204444573865),(845,4686017986906684842025),(848,3547457),(849,3219805),(851,3252549),(852,3318085),(854,140204444541154),(855,3252551),(857,193520556818449),(858,436899746759098436),(859,3481929),(860,235850613440520),(862,1837518131762454546),(863,3318109),(864,140203706269883),(865,8523413693230698774662),(866,80273342496875),(867,756685010740740136),(868,1026900988382969956),(869,1517771354580566092),(870,1134987379439861884),(871,1143994578694602878),(872,963850593599782998),(873,1139547610023649464),(874,3449175),(876,3514711),(878,1040455773166313607),(879,819735405523927094),(880,14610379803865089933340),(881,307041169708493862060008505372),(882,1035908187637710950),(886,1008886589873487968),(892,38085074455495893823635532),(893,810728206269186100),(896,3416421),(897,1396172513025081391),(898,1720444884832075831),(901,1071983720074371111),(903,3449191),(904,3481959),(906,2941209),(908,11437445226701466550279),(913,657604719426961424),(914,180326417072145),(916,70730683699002957085638806),(917,1860053722890649650),(918,140754468692184),(919,8006774226187516518534),(922,3121529),(923,1139534415280095380),(927,169331434889252),(928,13135468948546837192745),(929,1261129955883491399),(930,3416445),(931,17114800344),(932,1148554809278398648),(933,1860056471401062422),(934,122060220711062),(935,572010484828921904),(936,3137893),(937,1117012568181407864),(943,1139548160517742812),(947,1040455772025577641),(956,15772057725),(961,1724912745834758166),(971,9445877009802451091630),(973,16980582625),(975,12618469232568678670418),(977,1153052361860325581),(978,138001058799764),(979,544969643463712806),(981,136903694672041),(983,1153060609606852828),(985,38387195238940656766722086),(987,20871569463),(989,631420148985217471730276384918),(990,1062976521022185689),(992,140754468700333),(994,7674633757517434462344),(998,7220787912409933663545093641322532),(1009,1035926876180766772),(1019,14648255077280829849604),(1029,828761849185247365),(1030,98966516506676),(1031,12080873597),(1032,9445746397716005191887),(1033,999917878962176071),(1034,129208119910569),(1035,1116972980930379896),(1036,1148544913740587177),(1037,140754468831389),(1073,1540287703718486098),(1074,9335178537559156260917),(1075,4746655843864697994391114873102486),(1076,2892057),(1077,31133566412661804285370376),(1078,828761848849604741),(1079,855785096552554646),(1080,1148547662855405744),(1081,1720444885033271358),(1082,1720444882952806462),(1083,1265563178176659478),(1084,423386198426435592),(1085,108313439240333),(1086,3383639),(1087,66498889738825026111062071),(1088,3800452665381587591190),(1089,3383607),(1090,8412548563055132721192),(1091,34088551882774),(1092,4612235516962065334364),(1093,4612235513113774637133),(1094,141304224751742),(1095,130857387319462),(1096,18791194679),(1097,193528878342238),(1098,113949375732655659655233606),(1099,1265559329550417975),(1100,1148536114828992690),(1101,12655038443398636167190),(1102,1013432525396541492),(1103,1540282755446104086),(1104,138550545121309),(1105,138003475005588),(1106,9445872506202152960148),(1107,1396149973036736534),(1108,140204713017569),(1109,3383679),(1110,981885336094474395),(1111,1148557009912430812),(1112,1067452076055625780),(1113,1612349146651205702),(1114,3137657),(1115,113260906021007),(1116,140754603188444),(1117,3579091739247999860758),(1118,4686022494356415168604),(1119,210562987049040),(1120,77380661348783180349800610),(1121,3800484194429417340950),(1122,1585336894333091927),(1123,1148519072331514006),(1124,1148519072331612310),(1125,139103590695108),(1126,3514721),(1127,162730942472228),(1128,1013428677844287638),(1129,115465033918161135642271766),(1130,12839492372788973019164),(1131,140754603188460),(1132,15772475569),(1133,1720444884831944759),(1134,1040449722765156487),(1135,3137857),(1136,140204712927452),(1137,279253416822571046),(1138,169328482099236),(1139,140754468774108),(1140,2891897),(1141,32039854985043497118449708),(1142,1148549309102653602),(1143,15772311638),(1144,12349513875),(1145,3375112),(1146,66524144902180),(1147,120960776331412),(1148,3449161),(1149,1603336997244919844),(1150,1139529467074683028),(1151,108211478892374322535776263),(1152,1053947328648847525),(1153,3416373),(1154,140754468700365),(1155,140754468577437),(1156,1153061709319880919),(1157,1071983718196240553),(1158,101167217918109),(1159,7010591510958125162646),(1160,9408893424920318804130),(1161,1116994424695840936),(1162,140754199945385),(1163,101166412488840),(1164,140754468700269),(1165,3449209),(1166,8120680496),(1167,3383655),(1168,2941285),(1169,1720444883154198590),(1170,950360688727212182),(1171,9335052421375286984858),(1172,77380587521269540660576461),(1173,17114833121),(1174,1144045712428294318),(1175,1153052360450875589),(1176,138550545973300),(1177,115465033918152339079282710),(1178,1153052358303129765),(1179,1860016886029533206),(1180,10920927384338228887560),(1181,138550679355445),(1182,1396185707164614694),(1183,279249567927812104),(1184,77682818980673498643841172),(1185,1017933926403367090),(1186,990912325283455124),(1187,33551602663466231273193518),(1188,314470321581150056055650746431),(1189,122060287959190),(1190,436900846270709768),(1191,436899746759098376),(1192,436900846270726152),(1193,7748434238013413949587),(1194,1153061709319880926),(1195,38387896201690914952200230),(1196,1031425482020004013),(1197,3449129),(1198,549711270910469350301679886478),(1199,945853788819996819),(1200,1121496924677243028),(1201,12618144956902162448454),(1202,6789194545579271790725),(1203,262474420123940274566078980100),(1204,139102919516317),(1205,175930383720496),(1206,108210298332287599078989862),(1207,1396149973036736550),(1208,13134545706772720951337),(1209,4686022487209388245054),(1210,76774980719648480066453646),(1211,101167352160404),(1212,1720444885033271351),(1213,1724931989905834064),(1214,26297162157928486757777430),(1215,616564868735153834017265303702),(1216,226505905651804),(1217,188572754493532),(1218,3579091739247999860806),(1219,1711437685778645084),(1220,1396185707164639270),(1221,169335864074290),(1222,9445804942310728138925),(1223,118761685811348),(1224,140753461969069),(1225,17181909207),(1226,14093884498192760496183),(1227,77380550686334786272362700),(1228,17181909217),(1229,833265998501306502),(1230,1148555905367113890),(1231,3407913),(1232,1153052360450629799),(1233,436900846270726185),(1234,945892588104301574292467490895),(1235,140754199961781),(1236,1396146124611698710),(1237,138548935098421),(1238,139648446742653),(1239,154486752968712),(1240,3514697),(1241,127008760733831),(1242,120411020517526),(1243,180325276237865),(1244,18791718920),(1245,218254266122244),(1246,77380550686334786272100524),(1247,2293801),(1248,8191210155471317213334),(1249,1017933926738911410),(1250,180324605132841),(1251,945824577910286286126261583916),(1252,7674638256168252850309),(1253,2293911),(1254,14020088513049064480837),(1255,1121500773102297223),(1256,92369445945353),(1257,101167217918085),(1258,101167352160420),(1259,990879889489035411),(1260,8634116660276118233255),(1261,1720506462113882234),(1262,436899746759081992),(1263,125909248548901),(1264,1148542163887808659),(1265,1157562005512503348),(1266,3800466180030908203016),(1267,1783483732595425356),(1268,141303955308668),(1269,2695176),(1270,9224371956933029675165),(1271,1148538865957093533),(1272,2293897),(1273,139103590695076),(1274,2924873),(1275,7674638254518985392264),(1276,31133566403654604560826376),(1277,136901480063109),(1278,1540298698834763798),(1279,2695449),(1280,65289927250955564112724118),(1281,8486475169637499846790),(1282,99516809379891),(1283,136901480063140),(1284,18858098736),(1285,1126004372998119581),(1286,11275468809),(1287,154487894016080),(1288,53332488617992),(1289,1121500773102297238),(1290,1139536614974136484),(1291,16980582584),(1292,16980582616),(1293,1720444882952634419),(1294,207269821145143),(1295,279253416017051656),(1296,193528073035870),(1297,27649032200),(1298,3481897),(1299,216195324652470280),(1300,3375145),(1301,846811137941312940441556729943),(1302,1148555359906676919),(1303,140203504623711),(1304,238047958835236),(1305,7748727289405614060789395989651478),(1306,140203706245310),(1307,436886548726816776),(1308,1585320401457160201),(1309,3449113),(1310,2629913),(1311,2629654),(1312,4161142806),(1313,100615851262099),(1314,1153061709319880894),(1315,117661570228358),(1316,3137895),(1317,990878239617589388),(1318,990887036314615953),(1319,117661570228391),(1320,29140413874184),(1321,2293765),(1322,103374594950228148538884118),(1323,125909249327237),(1324,92369446740008),(1325,62870636653085369849487502),(1326,141303955308597),(1327,18790817814),(1328,27649187862),(1329,3579091736498750930966),(1330,22078996488),(1331,7674624745369370738828),(1332,62870636653085369849487496),(1333,936844940499099788),(1334,16711868600),(1335,162730942472230),(1336,15237506057473788264470),(1337,140754200305848),(1338,136904298913976),(1339,7674638264415596716168),(1340,16711950520),(1341,127008962560166),(1342,8302007728900404797638),(1343,1013430327178879174),(1344,972895730301067411),(1345,1540282755446259767),(1346,38387490413869084560539692),(1347,896317493198864519),(1348,8117346605888185802900),(1349,15385147566807594008612),(1350,1612345297018077222),(1351,1071983720276615343),(1352,1612420065150943270),(1353,2924552),(1354,140754468946029),(1355,9445746397715736682656),(1356,9445746394417134698656),(1357,9445746394417134690464),(1358,1040455769877504071),(1359,828762948695810071),(1360,8781474434586324025489),(1361,127008760193063),(1362,544992186069606422),(1363,1612398074918617126),(1364,572025880273731646),(1365,123709958054038),(1366,107602515458931721138618404),(1367,140754468946149),(1368,120960977502356),(1369,1153061708313157822),(1370,124806919266468),(1371,1022418282630906004),(1372,1067447680156934276),(1373,9408852906269715513494),(1374,8523224525002509566087),(1375,8191210148874247389329),(1376,13209409044479757443110),(1377,8449437547608159715461),(1378,828762948898250902),(1379,1477236207812411397),(1380,5132071146352543551689834926194838),(1381,1612349146651205670),(1382,9408852906269715611798),(1383,828762946816958503),(1384,631420148985217473379543826582),(1385,8301827554674377588872),(1386,8117310574342186369157),(1387,1612345298226036774),(1388,1612345298226176038),(1389,136904097587350),(1390,130857387729094),(1391,1720444885033402430),(1392,100066028134454),(1393,138550680191030),(1394,9445881505702812680354),(1395,126454307201126),(1396,138553901416550),(1397,140754603188429),(1398,77380661348778229326250146),(1399,125355601207437),(1400,139104932864184),(1401,1603372183831986244),(1402,140754200223928),(1403,16913358901),(1404,1153061709319749822),(1405,77380587534779237883355304),(1406,218256749289476),(1407,139104060407987),(1408,1153061709117513823),(1409,968371786755506323),(1410,118209647976595),(1411,1616814808764809224),(1412,10920936392636995239944),(1413,9408965499558397796542),(1414,1925173),(1415,1396149973036482579),(1416,170428463505427),(1417,887303695062114436),(1418,1477240606530576454),(1419,77078171589914098054824056),(1420,1720506457818873950),(1421,1396161518378606614),(1422,129207045185591),(1423,1026939476390346884),(1424,140754468700347),(1425,125359158239397),(1426,1153060608130064541),(1427,13208332681418425950249),(1428,140204713124045),(1429,1144034165945630846),(1430,990910679371653277),(1431,1139529467074879645),(1432,544991083940454441),(1433,990910679371653253),(1434,1117015317564457080),(1435,62870636594536924620849285),(1436,14094708658021262041135),(1437,1585335794821480477),(1438,53199119357155448965890183),(1439,136351858475049),(1440,76774722469722402436710526),(1441,13023973324872827199510),(1442,53332622934057),(1443,8412706204990445977757),(1444,208915598762076),(1445,136901480063133),(1446,136349911851128),(1447,1117010915222388856),(1448,1720444884831576111),(1449,1720444882952527919),(1450,1116992224665829524),(1451,1153061709319749815),(1452,140204712902839),(1453,972895731106496695),(1454,4575283472122610548780),(1455,4575283472122811891761),(1456,1639378441399271473),(1457,140204713033950),(1458,12349513891),(1459,991273),(1460,195720251220004),(1461,140204712902846),(1462,1148557008099434550),(1463,37782842978067640652087342),(1464,9298127387684947132540),(1465,1396146124343336982),(1466,15385134053259932745778),(1467,1153060607928934576),(1468,140204712976574),(1469,1116992224665698341),(1470,1612345298225864751),(1471,18790817797),(1472,544991086826258468),(1473,544994935452770340),(1474,1612345298024915023),(1475,2302073),(1476,8120352776),(1477,1396220891536703526),(1478,1153061707843240112),(1479,1603340847884836932),(1480,14610298741270820560972),(1481,886454532439467932373360123940),(1482,37480722140567033904218156),(1483,210015244607582),(1484,210015244501051),(1485,13134536697925876686916),(1486,8120508438),(1487,1612345298225651719),(1488,120960709066900),(1489,14094897809210108289103),(1490,990910127669485637),(1491,1477234009393643528),(1492,108312969494662),(1493,66526963810396),(1494,51509735027116656698627264127892078596),(1495,66526963794000),(1496,18791718953),(1497,7748194937404919201578057411706924),(1498,1026940575633997924),(1499,1148555359436914878),(1500,1153060607324987597),(1501,9297974246605583335548),(1502,1265537886321950728),(1503,26391030824968),(1504,3088713),(1505,140203236311206),(1506,990910128676315293),(1507,1720480069539807326),(1508,968378385771675814),(1509,972895727079120967),(1510,991240),(1511,8412706207739225047197),(1512,14093884496543492988990),(1513,195720251220036),(1514,1720444884026376251),(1515,76170591758970140002320532),(1516,1153061709319774415),(1517,2941049),(1518,1148557008905683106),(1519,125909249466541),(1520,1121527164602957921),(1521,932341890627543180),(1522,127008023109777),(1523,17114833116),(1524,32947139744651717431099436),(1525,1837529677708247086),(1526,23689609224),(1527,1819512527466668073),(1528,14610393321811267543116),(1529,175930383663151),(1530,127008761110703),(1531,17114833069),(1532,981902380337037398),(1533,74959341374829862012354568),(1534,3137544),(1535,140754603163823),(1536,4665486585927598045061330173493350),(1537,53332622835720),(1538,76170591772475986719899784),(1539,140754468774075),(1540,1612345298024800335),(1541,13209454080476299665487),(1542,999917328870326343),(1543,140754468946093),(1544,77380587633866126401061026),(1545,180333127974920),(1546,1148554809681100897),(1547,17114800343),(1548,8634058124478226407589),(1549,8634103167071704154309),(1550,9445881514501657575622),(1551,70730573144656898392965268),(1552,2941239),(1553,2555893127110045134517148888711244),(1554,9445881505701806047394),(1555,1837528577726980174),(1556,14942434715138039472204),(1557,136903963369620),(1558,1400689310483333182),(1559,999917328869679127),(1560,99515802632220),(1561,3375225),(1562,896315842521899142),(1563,8523413684433464918150),(1564,20871364656),(1565,972892981387763859),(1566,1144052860663341242),(1567,69823657410009289765077124),(1568,1720444885033402462),(1569,1148556458747240655),(1570,53332622835753),(1571,129757876101284),(1572,8117490718327281189009),(1573,17114800312),(1574,129757876101316),(1575,118761685827734),(1576,13209309965288424849455),(1577,815243901531111464),(1578,1603350193599430733),(1579,69520245219352135872135336),(1580,130307430326404),(1581,1121527164602982497),(1582,846783026873813153361980653572),(1583,120960776290373),(1584,123709823836308),(1585,140754468831457),(1586,1616862093402554430),(1587,1765480330611507246),(1588,972895730301067399),(1589,828762948696850567),(1590,1603340847884836900),(1591,3579091739248268337174),(1592,563003285842878486),(1593,572025880273862718),(1594,923346236244992154),(1595,1540278906820018231),(1596,2924665),(1597,544965794837348374),(1598,1153060608197173405),(1599,115457101791187840623108118),(1600,1126026915805282482),(1601,2531350),(1602,120960776290437),(1603,8117513249521168187526),(1604,12655038445049581330454),(1605,1153061707239112879),(1606,8302034753247350751377),(1607,9408852909568585629841),(1608,9335065933273747423377),(1609,8301967182757513920662),(1610,1153061709118496990),(1611,66525151657992),(1612,1153061707440578750),(1613,8449626707038980866180),(1614,1387164214124494853),(1615,1153061708313141438),(1616,140754602811582),(1617,139105000063133),(1618,544996034964373574),(1619,51682885648406),(1620,972895731106570390),(1621,1148557009174143198),(1622,1148557009912316094),(1623,1873523836016951304),(1624,118761350340756),(1625,34088082022438),(1626,9445881507353825247377),(1627,999917878962176135),(1628,8191327264457945694343),(1629,999917878962151559),(1630,136904097587335),(1631,7969961829221199323271),(1632,999917328870719623),(1633,16711950552),(1634,7969961829224420794503),(1635,71637304344289428509073540),(1636,3210102802482377187369),(1637,9445746397716005191837),(1638,1396185707164639254),(1639,9445746396616225063007),(1640,9445746396616225063119),(1641,140754199961769),(1642,139104127328388),(1643,18790662161),(1644,8191322758109539254407),(1645,8191286718314249896071),(1646,3506297),(1647,120960775782547),(1648,1153060606787821713),(1649,1396185709312139317),(1650,4685968444013859700798),(1651,7563957791726800871560),(1652,1153051260871901359),(1653,69521425955105635693084806),(1654,824256599484973119),(1655,999919528296767638),(1656,1148518522240155798),(1657,1148533915738488982),(1658,139103590686940),(1659,140204712960220),(1660,1648386740299874343),(1661,121504155836510),(1662,126457663250599),(1663,1333088032106094600),(1664,1139534415280095428),(1665,8523224525002509721750),(1666,1139536614974202029),(1667,1031448574045749397),(1668,15237433991081509568534),(1669,77077654891907956163715217),(1670,140754468692125),(1671,140753327489105),(1672,887308094182588581),(1673,139104932896988),(1674,886453927976544622506294968326),(1675,1040457421293019305),(1676,99516138307731),(1677,633902378470239620021729198242),(1678,1860038328989499447),(1679,779215655408902277),(1680,115465033918153988346667030),(1681,1126026365982359730),(1682,991254),(1683,1153060608667254963),(1684,100617462030484),(1685,103374594950228149008785430),(1686,1237113),(1687,828762948495548566),(1688,18790817809),(1689,188022327394323),(1690,188023401275411),(1691,77077802650529023699435670),(1692,14093884498193632993367),(1693,1612349146651181143),(1694,1612349146651205719),(1695,153937466810376),(1696,10846928735012546469897),(1697,1540282755446358035),(1698,38085074460002242498510924),(1699,1540287703248683030),(1700,31133566489222998084861974),(1701,1396163716931960851),(1702,66526963793937),(1703,591804859909034297331337461895),(1704,9408965504507206680751),(1705,1148557009912447198),(1706,9408852905719624155286),(1707,139103322169540),(1708,999917878961578119),(1709,1720444884026613847),(1710,314468810017979606455237853228),(1711,1148557008301703351),(1712,124809335308436),(1713,193520556818509),(1714,262472608100405039658971807788),(1715,6198813155830516449320),(1716,139104932520105),(1717,30829305680793252013326340),(1718,32038674249289996760563716),(1719,56827072960676825969641413021031088132),(1720,8412679160296561352741),(1721,1134986279256858705),(1722,76775497444674020832575662),(1723,262460819745340580137078677510),(1724,75264413921088933163139126),(1725,1008926177124515936),(1726,32039854985043494433767428),(1727,999917878961954963),(1728,8744747577974843482260),(1729,14610298741271156154444),(1730,1648378493358686257),(1731,631424986680973997978596769954),(1732,824258249557876869),(1733,990907379897245829),(1734,1396163717401862197),(1735,117661570228361),(1736,10920927384338698674184),(1737,130857387704455),(1738,15772475527),(1739,1040453574143393927),(1740,11437445230550093045801),(1741,9187514498681939878094),(1742,1612349146651090995),(1743,10920936392637465042952),(1744,15772344498),(1745,130857387212871),(1746,1860038328989442086),(1747,15772475590),(1748,262470492037476331143924473900),(1749,8707894651362471149736),(1750,9187536996336493985919),(1751,4612163449471147540526),(1752,1697904892972613687),(1753,141303956201652),(1754,4685909891719534927894),(1755,1139534415280136325),(1756,855785096552554662),(1757,29058850871),(1758,25300754487),(1759,8120885303),(1760,195719848542253),(1761,224857241853998),(1762,1925300),(1763,119688342114800850189107244),(1764,15237582618667923464254),(1765,141303956201568),(1766,454892702644117512),(1767,4685936918815998345224),(1768,136904970018902),(1769,15771959417),(1770,544992185599803414),(1771,855784546461073431)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733144,get4 s2733144 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733144 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6e40db805518d1 0x331602a8cc49bb3 0x2c742cb82671005 0x2c3435087ef0612) (w 0x149c1f485a30e7a 0x2b026edc23d0a4a 0x200a560c87d123e 0x149c51785ff1716)) (q (w 0x120c0ed818d0a46 0x2e2e0e684f4945f 0x2b042828585145d 0x1cf43988691123e) (w 0xcac0ed818d0b46 0x2e2a517c8d91092 0x2e2e0ed85250a42 0x28be6ed8a2f1049))) (q (q (w 0x58c14c89d50fdd 0x7140268143161a 0x95c0dc81b70296 0x38424188330fb2) (w 0x351c20b89631716 0x2b64282883f0b06 0x8f40f981ed0656 0x1cf433381db031a)) (q (w 0x168c398891f10fa 0x23644248a2f10b6 0xd0c251842683db 0x37641f4836d0352) (w 0x7cc46c81db0862 0x95c50e880284af 0x2094517885b0b46 0x11442ee41ed83da)))) (q (q (q (w 0xf2c2b88baf0c2a 0x149c12a877107ba 0x14841b683670a46 0x28bc0f688330b32) (w 0x7b453787d883db 0x8f42d1873d0cce 0x1c9a0f6c1db031a 0x281c0dd42578752)) (q (w 0x214c0e688d903e6 0x238a50ec1db03da 0x6a4401818d047a 0x73413e8259143a) (w 0x216a0e6c1db03a6 0x200c0e682ed0d2e 0x214c0ed8a1d0352 0x19720e6cdc503da))) (q (q (w 0x1c424581c91582 0x63411e85ad1ba2 0x181c42d86131066 0x214c46c81db1092) (w 0x74e0e687d903da 0x214c0e982ab1b65 0x7cc0e681b703da 0x216a0e9c8d903b6)) (q (w 0x16a414c8dad0bf2 0x7340db85230a4e 0x214c46c81db03e6 0x13d20dbc1d303da) (w 0x15ca0e6c5250a42 0x74e2908523036e 0x322444f87830bd9 0x76e24580eb05da))))) (q (q (q (q (w 0x74a0f6c60d03a5 0x188c32c46978c0e 0x394471cd1511b3 0x19c038891f01d6) (w 0x373c3788a6300be 0xf0426184db0656 0x2f842ba848b1092 0x10dc5368833104a)) (q (w 0x6dc29285210a46 0x287634b85ad10b6 0x122c03883c11299 0x29b441988250aea) (w 0x6dc2908523086e 0x13cc3ec831310b6 0x148450e883f03ee 0x28762d686970a4a))) (q (q (w 0x28743f781ed15ed 0x227c27f8956943b 0x76c2458c891b6a 0x944abc0eb05da) (w 0xaac15788030fb2 0x7b442b85b3143a 0x14942918be11092 0x13843bc869710b6)) (q (w 0x23ba517c1ed10ae 0x9e4401859712ae 0x16cc50e85270556 0x2f8442481ed10ae) (w 0x149434b885b0a46 0x1de4517883f039a 0x74c6e581ed10ae 0x218c2c18d3a839b)))) (q (q (q (w 0x34e43ab86d50e1e 0x362440141d38916 0x103443f85950646 0x7b61b380db080e) (w 0x149e27289f5069d 0x25e444d889f0f05 0x1de6176869781d6 0xd0a3c1c70f1a75)) (q (w 0x10b4412483f809e 0x227e2458a8290ff 0x23be2cf8bc106a9 0x13924fac2e51245) (w 0x179a271c4e909c6 0x209250ec48d0a8e 0xe2e581cd0006 0x103c195843903d9))) (q (q (w 0x1e3c0fb84e10006 0x114416b87ef08b6 0x7344298baf0976 0xc4df87d88007) (w 0x148429185750782 0x167c39e8649036e 0x2f3a001c1cd10a6 0x1e3c0fb814709c2)) (q (w 0x131416e87ef08a2 0x1cec34888cd12de 0x63458e859f0e7a 0xf041ee8803148e) (w 0x20542868d950a1e 0xdb41b3852310e2 0x214c0db85250a42 0x26da0f6c4bb039a)))))) (q (q (q (q (q (w 0x7b46e9478f864a 0x12ec30a80031092 0xe0e688530b96 0xd54192832b10fd) (w 0x1b74051897483db 0x205440180eb104a 0x41c07081ed1092 0x13241ed877100da)) (q (w 0x15d41e084c70996 0x14841b681f30a46 0x28e30581b70a4a 0x11c42518431099d) (w 0xf84247841683db 0x192405141f38656 0x167c39d89b10e7a 0x28e0e688531066))) (q (q (w 0x1c40e68bcd10a5 0x90c0e544c78fb2 0x1b2c1e644c982ca 0xc05184c6879b) (w 0x9bc079895e8007 0xc2b940a387da 0xe0db85210a46 0xf141ab837d0989)) (q (w 0x2bf46068d148997 0xfa4692865701c2 0x2fc4084806700be 0x136c0e688530a2e) (w 0x133e24588250906 0xf1418a8b9b0989 0x9646d088248a4b 0x110421f872b10c6)))) (q (q (q (w 0x40a365c4c110fa 0x17c1a58d1515fa 0x279c32c810900ce 0x133c26186cb0cea) (w 0x145c26d8c0b0a4a 0x1ccc380873d0c92 0x1cec4668731123e 0x133e0e688530b46)) (q (w 0x19e20fbc1f71b89 0x91c033805f0c36 0x2ce40ff83550a2f 0x2941848b11064a) (w 0xf041ee82ed1b4e 0x212440a85751006 0x22ac4d881f7099e 0x1cc439d86a10d22))) (q (q (w 0xd9c29185a30e7a 0x6f40db852106da 0x1844419860310b6 0x15cc0e6885310ae) (w 0x14842918003098e 0xba45ea4003836e 0x73611083a8836f 0x4240fbc0650c45)) (q (w 0xdb6038835686cf 0xf7633681931375 0x26ea263c78f085d 0x10f42e844cf87c6) (w 0x3a431245218b6a 0xaa4437452381ca 0x1dc618a834e8d97 0x3ac01f803d14a9))))) (q (q (q (q (w 0x1f6631586548f1f 0x3f455547ef833e 0xbbc17486709007 0xa7606c829c902b) (w 0xa52412c18d0a0d 0x15f42814833831a 0x214e2298d649093 0x215e22b83c50989)) (q (w 0x115c1e4485b91d6 0x21fe07789ba8793 0x140a47fc19b11fd 0x28c24afc21d044a) (w 0x3a4082497582ce 0xb6440a4a2f80ba 0x2a0e2548d5e9463 0x148c31283330835))) (q (q (w 0x2c36220872a95ef 0x105c58ec3a31881 0x12a46474b8b8922 0xc0430585fc9737) (w 0x323e2a884a9179f 0x17420d8045038d 0x13fc14a404581d2 0x1fd26afcc7f00bb)) (q (w 0x24726b2c7e11192 0x20526cacbef1462 0xc0c5224da18992 0x6843364a458abe) (w 0x369e2c982a68343 0x2b226d6c2bf0e55 0x6cc2884ac98006 0x16c45e382a09b67)))) (q (q (q (w 0x147c28e872a978f 0x372e2dc835e9b8b 0x2b726e7c09500ad 0xb5c42a4dd18aa2) (w 0x20b423b87889ba7 0x376e11180929bb3 0x6546cc85e50a0d 0x377e2a8850e9bbb)) (q (w 0x1841a94de189ba 0x162c2794061865a 0x2c3e0768b0e9bc7 0x1fa43fa8de10fd5) (w 0x21646f088469bcb 0x14fc0c24de7907a 0x37ae0c68de09bd3 0x1fa43f588b11899))) (q (q (w 0x7e600181f89bdb 0x219a394c0030e51 0xc4de48678006 0x265e0018996937b) (w 0x2402460c0031181 0xc48849018006 0x2bb60018aec9223 0x1eea568c00315a1)) (q (w 0xc00747bb8006 0x560018014801f 0x2f7200cc0030031 0xc6084bdd8006) (w 0x307e0018c1e9823 0x346a60dc0031835 0xc6854d1b8006 0x187e001861e9a17))))))) (q (q (q (q (q (q (w 0x25fa60cc0031831 0xc6c3497f8006 0xe00189d89b0f 0x21524ecc2611b59) (w 0x3c37d4dad9692 0x37c607c82a49bdf 0x1b7a6f9c2eb0ce1 0x1d926fac00f0032)) (q (w 0x643664df79922 0x6400a86e49bf3 0x546f74dfb801e 0x14dc27a4def8032) (w 0xa026ffc1751bfb 0x13ea700c15f02b6 0x1252701c1750a6e 0x1b1a1acc35906b6))) (q (q (w 0x2bb21adc00f0032 0xc0c6454e0597fe 0x381e18181f89917 0x163c13488ed0bfd) (w 0x382e0218d149c13 0x37e201bc081006d 0x19c26fcc00f002a 0x1b22706c2cd05a6)) (q (w 0xcb420d4e0f81e6 0x136c27440ef81de 0x35461818d509c23 0x23aa709c5450bf9) (w 0x2f6c5654e1585a6 0x385e21e8d4497b7 0x3866125825103f1 0x21470dc10d03f1)))) (q (q (q (w 0xbd270ec12f0252 0xbdc0fc4e1f82f2 0x136c68a4e2185fa 0x389668b884e9c47) (w 0x15a713c5390bb1 0x6a714c1a5013a 0x38ae0078019002a 0x38b62a882510ae5)) (q (w 0x37d21adc01506b5 0x99c6814df5802a 0x38c610e819e9c5f 0xa7a587cd4b161e) (w 0x31c37d4d4b8356 0x37c60d48df09c67 0x38d607980f90dd9 0x388271bc377069d))) (q (q (w 0xd5a71cc2f502e2 0xf3c2694e3b86ee 0x7e271fc6111c7b 0x1ed24e0ce211382) (w 0x378a720c15f1a06 0x390e3d78de38a66 0x5ba722c65713cd 0x1c120b7c2770406)) (q (w 0x140c4234e479156 0x147428d818d0356 0x3e407988169c93 0x1b0e36185109c97) (w 0x78a726c6011171 0xed40fc82511b1e 0xa944478767046e 0x363e151826d0b26))))) (q (q (q (q (w 0x2852727cd690fe1 0x1b43b94a1582ea 0x394e2aa850e9ca3 0x31da078c0f103f1) (w 0x66447543ab8756 0x395e25387529cab 0x1d4a72cc4a71c7d 0x1cc59e4e5b895e)) (q (w 0x397630887ae967b 0x21ca72fc6011229 0x5c40fc4e6185de 0x398e13f828504d2) (w 0x399637680390c45 0x2f9a59ec24f1679 0x28240834e6788a2 0x15862b085fe9413))) (q (q (w 0xd524d7c9af020d 0x11dc6654e698d6e 0x30966128aec9cd7 0x39b624d84a50ea5) (w 0xd5272dc4b71cb5 0x36741484e6f80da 0x1b6c36b86910e22 0x120c7024d9d9a8e)) (q (w 0xb942a28d9c9ce3 0x144a6ceccad1aa6 0x6ac6c74e738a8a 0x39de0d586c29ceb) (w 0x25fa3c1c7830ead 0x3194565497f9c42 0x39e6543830c98cb 0x1b3273dc18d0525)))) (q (q (q (w 0x1d4a73ec0f301f2 0xbf41534e7f879e 0x3a0e1ea84d69d03 0x332a742c0f91ced) (w 0x43c0934ccb8952 0x39ce1928e72824f 0x2ea743c01f06a5 0x9240fc4e898136)) (q (w 0x188c40a4249849e 0x3a2e3088834849f 0x37ca746c60310bd 0x394c0fc4df385ce) (w 0x3884153859304da 0x122c5ab885e9d1f 0xf2c1aa4e918906 0x39d61568e749d27))) (q (q (w 0x3a5625784b71be9 0x2f8274bc15b13e5 0x247c5c94b199632 0x247c6ee84169d33) (w 0x72a6eec88310fa 0xc944be46618cc2 0x3a6e287850d031a 0x1c2437f86671d31)) (q (w 0x3a6626d816709ce 0x16f42fc83b915f1 0x17362e68c3695f3 0x3a76192818d14f5) (w 0x1d0274fc4451bdd 0x11143a949199232 0x13cc6f484f69d43 0x3a8e02885109bd3)))))) (q (q (q (q (q (w 0x2e4a2afc55f0a1d 0x59c3468a250e22 0x2e4e29c835a8d1b 0x157a716c53b1c59) (w 0x15ea2afc1f90006 0xdc40fc4ea58a72 0x17045f085550aa6 0x14e429d858b0b7e)) (q (w 0x15442a98b2a9d4f 0x3aae29d81f89d53 0x162c2e08bf50bbe 0xbec0fc4ead8bb6) (w 0x29de1268a769d5f 0x7e2758c2290ae5 0x8d44d04eb39416 0x26860fc8e21054e))) (q (q (w 0x1a36176868d1b31 0x17ea6ccc2351d61 0x346c48885571d42 0x235c2ed853b0a72) (w 0x180c750c5bd0f7e 0x36ac10484f49d63 0x16fc23585dc9d6b 0x39ce0c68e7288d7)) (q (w 0x17ac2f382e91509 0x381e17d8e069d6f 0x7e2317c32b0c5d 0x3ae62c585c117ea) (w 0x2c6275dce210285 0x135a58cc58b0b62 0x120c5ab44d78292 0x1ca671087289d7b)))) (q (q (q (w 0x383275fc06b177d 0x38847594ec18c46 0xd6a759c5dd0a7e 0x19d440a4ec3895e) (w 0x2ca474f85da9d8b 0xc241728cad15f2 0x12bc6fd4e9f8b7a 0x176a764caf91d8f)) (q (w 0x6c47404ecb8b62 0x2c4e0178b129d03 0x36da6c4c2671b11 0xaa47174db78862) (w 0x2f663028bd89c5f 0x2e6a5bbc61116ed 0x5240f64b9b8296 0x3a5e0b08e9683db))) (q (q (w 0x2e525eec4b517b9 0x10cc6cd4b958402 0x37b62e58dec9b37 0x353a700ce011cc5) (w 0x66410c4d4f8aaa 0x2f1e2c78bc68433 0x271a002c005161d 0x2462c49c7972e)) (q (w 0x165420584f1190e 0x11f413f858f0bba 0x2c92587c0db050a 0x51c59e4b2598fa) (w 0x31f60af8e08967b 0x31aa11ac2351a9d 0x1c469f4c6b8366 0x353e26e86ac990f))))) (q (q (q (q (w 0x325417284831a39 0x382630085bd16f2 0x180417f830118ad 0x381217fc2670556) (w 0xbec6084c579d2a 0x16f43d883031c0b 0x177c2e08eaa9cc7 0x28540fc4eab8bb6)) (q (w 0x3ace759858b0b82 0x217a766c17913e5 0x1e7e40c87670f3e 0x395a767c58f054d) (w 0x322c7554e57893a 0x388455f89c09da3 0x2afe61085049383 0x16f45228e0516f1))) (q (q (w 0x24dc31f4a458c06 0xeac2c2897c926f 0x1ac50443ab81d6 0x15641b88aec9413) (w 0x120c30089550aae 0x12dc181856092ab 0x52472b84d28ac3 0xc2468e86989da7)) (q (w 0x152461687029dab 0x303c4884c2d85da 0x303e2de860316f2 0x244276bc5930541) (w 0x38b63018b791c5a 0x3b6670c898d0abd 0x325417d850d095e 0x16f43018b790aa2)))) (q (q (q (w 0x3b7608b844e9db7 0x38b671681611031 0x151415382e50bd9 0x38428885130b26) (w 0x22ac4b18419064a 0x1b3a76fc48b10fa 0x1e845224ee181f2 0x3b9659081f89dc7)) (q (w 0x5740b08ddf0f8d 0x6400783109bbf 0x162c2ed4ee7802a 0x132c1668b949dd3) (w 0x1c0435b86fd0e82 0x1914324823f1206 0x59c0848bbf0c82 0x21143fa874180e2))) (q (q (w 0x11f47564eeb8fbe 0x42416a89d09ddb 0x2522777c64913a3 0x252643a85e71746) (w 0x1bf43ad8d63172e 0x13042288eac9de3 0x122c4e886490dfa 0x1a4c11f8bb293a3)) (q (w 0x1bf40c684c90392 0x19244558edf144a 0xf0c1e2863f0c8a 0x1dfc0388c450212) (w 0x27443e487ed0fd2 0x3bc24e8c48b1dda 0x1c43e44ef18afe 0x19247778ef38212)))))))) (q (q (q (q (q (q (q (w 0x27441f08eed1de2 0x303c775848b09fa 0x16044e349d18b96 0x90c48188ab04ee) (w 0xf0c5df86410c7e 0x1c462281670212 0x18343f887db1082 0x172c775848b13a2)) (q (w 0x217a4e8cc0f09fa 0x682775c8390f36 0x9dc49c804504ba 0x90c481887d144a) (w 0x190431f8645047e 0x1c40b38109177e 0x1163e8882d1062 0x1140d0c46f1d59))) (q (q (w 0x26643f3404589fa 0x2942022c0450fe2 0x3bb60388a5182ce 0x6843e8882d0fce) (w 0x3a2a022c0450b0e 0x1164e880450c1a 0x246648187011231 0x18344cc87410f59)) (q (w 0x1efc3cc87b10f3a 0x285a022c5cb008a 0x11440289d18562 0x320e6418276808b) (w 0x329e1f180e5194d 0x40a4a9c3ed12a5 0x1ef4689487790ee 0x3b12745ca190a66)))) (q (q (q (w 0x31142f68d630786 0x18fc455848b1ab6 0x1c408486490dfa 0x3bbe11f88ea9d8b) (w 0x311277ace8b0089 0x217c2458ec502a6 0x13742998c0f1d6a 0x201416987bf10a2)) (q (w 0x303e2378cf482a7 0x3bd40a98ec5906a 0x11e41ad4153808a 0x3a2c3ed4ef588ce) (w 0x1fc20a9c04502a6 0x11602281531d16 0x54e06983ed11f9 0x40a47ec6fd1125))) (q (q (w 0xc42064ef790d2 0x2f1e2458bc69df3 0x23142608ebd0fbd 0x1f7c5e385da9d7b) (w 0x38475e84511172 0x192445588cd0206 0x167c39e87310e76 0x166415b8b670f96)) (q (w 0xf844b14ebd808a 0x19c1e1834b18ba 0x1dee23e877a9df7 0xc0477ec55d0bfd) (w 0xa84456813e9dff 0x40c26080e10906 0x1cf439d8649119a 0x30646f48188915b))))) (q (q (q (q (w 0x2c404d8213001e 0x3b5c0a7895d015e 0x40c07084bb115a 0x1304241873d0c92) (w 0x1fd2057c73b119a 0x22b618080b185aa 0x1ca44aec53b0bb9 0x57c0ae82a29bd3)) (q (w 0x3c0e5b380449e03 0x23143be88ad015d 0x175423c847d08ce 0x1ca439d88cd08a2) (w 0x1cf4324810301c2 0x1e642cc82b70b3e 0x1e642c78de8815f 0x1f7c5e38de88e53))) (q (q (w 0x1cc445587291192 0x38405787990b3e 0x167c39e86490206 0x166475e82b71e06) (w 0x2d9c3e540af808a 0x2be02280af0e53 0x1e1a5e3c2ef1239 0x3af623e8de985aa)) (q (w 0x14ec4334f0388de 0x177c2c6858f0546 0xadc7818ee90bb6 0x20e2433c59901c2) (w 0x1f42781c6110c06 0x2bc4338b670c22 0x2d9c3e440af808a 0x1ca402280af10cf)))) (q (q (q (w 0x167c39e86490206 0x3640974045808a 0xebc05d40af8102 0x1e42782c09b0286) (w 0x3c266698f0785aa 0x6ac15689171b1d 0x1924084805910ca 0xab47208d8e90cb)) (q (w 0x217a48bc1ab09fa 0x122c48b87531dfe 0x219437e84c10906 0x38478485d30baa) (w 0x11e42338451081e 0x334c74845d588fa 0x217c4568efc90cb 0x22343c88753115b))) (q (q (w 0x120c24588650ba6 0x40c32486fd0982 0x11f423384790baa 0x14ec71045d588a2) (w 0x3b3c68182ad0f7e 0x22362c781ab01c2 0x18fc43e88ab1465 0x2234669885f0206)) (q (w 0x177c2ed88650b7a 0x62a446c1ab1dd2 0x62e0ee8029041e 0xa7c0c5820b1c41) (w 0x164c0b084dd0bba 0xab448b8e850b16 0x21020c5c1ab081e 0x3834311816b0a66)))))) (q (q (q (q (q (w 0x9dc29d81f9042a 0x3b3c12c826d0bba 0x82e3df8851054e 0x1e7c10985871315) (w 0x1d5c3a986d5011a 0x1d9c28785eb076a 0x1e442c585b10b7e 0x14ec70c82d50bba)) (q (w 0x388417b885f0916 0x3a410582e50602 0x1efc0d580e101ca 0x1e7e1f08ef08417) (w 0x217c4c5c48b0832 0x18fc324887d1c5a 0x17540c5820b0206 0x1d4a0c5c04509fa))) (q (q (w 0x2232105c46708f2 0x175643284c108a2 0x219620789cb122d 0x1e44241848b1159) (w 0x11f42e9820b0982 0x1e7c76f45d388a2 0x38b40d584fd10be 0x9b44ae81f88f3f)) (q (w 0x217c2de8cf11aa2 0x174c3cf84830916 0x21943df810301c2 0x18c432388cd0baa) (w 0x6ac0c5867f0d0a 0x35a441a418b808a 0x11472780450316 0x22ac2a288d28317)))) (q (q (q (w 0xc94378851310fa 0x174e2458a630986 0x11f42eac2d50f01 0x119c23c8df48cff) (w 0x172c6bc855d0bb6 0x3a52342c8090b7a 0x20242de86851c4e 0x15ec75385da8d0b)) (q (w 0x1d941e0845104aa 0x1e7e35984c30982 0x22ac58c867f0bb5 0x1a14245879f0de2) (w 0x21f44c5467f8fc2 0x19fa342c63f0c92 0x62c40287fb0c1a 0x183c669418b808a))) (q (q (w 0x19fc3df8eac8cff 0x39a4322467f88de 0x19fe308867e8f3f 0x62c33f879b1009) (w 0xbbc70a418b808a 0x15fc1f088751746 0x122c76f8b991ac6 0x1cec46687311156)) (q (w 0x11e4715467f8b3e 0x223623e886588ce 0x11f43c388c50f29 0x4c73b48ad88a2) (w 0x22b44aecead1dd2 0x167c16a873b119a 0x33ea4c5ce2d081e 0x1f9c3fa8ead0916))))) (q (q (q (q (w 0x262e716898b0f3a 0xdcc1208b9509cd 0x2cf475483090eee 0x1cfc367850f05ca) (w 0x58c0b9858b1d9e 0x77c2ee846b108a 0x7a4128853b1d66 0x1f1c3ca8e8f1486)) (q (w 0x19fa235c1ab0b96 0x1cc4455848b172e 0x22b4235467f8b3e 0x18c435082d5059a) (w 0x1cec46687330e02 0x42402c810301c2 0x1cf432481ab0cfe 0x276c287446b8b3e))) (q (q (w 0x17742c585b11d9e 0x272c33fce8f0a76 0x233439888ab115a 0x11ac3d681ab0e76) (w 0x3c0c2cf873d0c92 0x11ae16a860308d6 0x3b7c2bf83e11291 0x358c2cf87311156)) (q (w 0x1f9c3fa848b11d2 0x13f4301846b0fda 0x5ec52b446b8356 0x262a4edc4dd1293) (w 0x11ae022818b08d6 0x1514289888f1455 0x15fc43a85e705ca 0x22ac43e848b1dbe)))) (q (q (q (w 0x1844237895c9317 0xc343b3495d881e 0x25740224a2b8622 0xb64338446b88d6) (w 0xc6447d495d859e 0x3a5247dc16b193a 0x2ddc6fa4a3388f2 0x37dc72c8255093a)) (q (w 0x192417c87650296 0x290e2cf873d08de 0xc2258cc02109d1 0x358c77d4b958482) (w 0x21f4400848b0986 0x42439d88cd0e62 0x35e62cf873d0c92 0x3b6c64a8a331dd1))) (q (q (w 0x35e440485bd0c06 0x11ac3d08a430ff6 0xa7a022c0450316 0x151417285150b26) (w 0x10744698875064a 0x62e43e88ab0832 0x167c2a28da31b61 0x20cc07588ab18fe)) (q (w 0x30cc235c0eb1106 0x28ce6df80449067 0x19541f18dc50c55 0x80c15d819f1ad6) (w 0x34fc10e801f0f1e 0x192443e8d8d0526 0x167c39e87310d22 0x290e075825b11ea))))))) (q (q (q (q (q (q (w 0x227c6848e7311a5 0x342606986fa913f 0x1124ebc0d313ad 0x220c6664d6b9122) (w 0x1140758d6b0c7e 0x1e6c470885e9ad7 0x2de442f4d7988de 0x220c6c68d8f85ca)) (q (w 0x28cc6b588910c7e 0x2ca46bd4da3808a 0x18046568af9095e 0xdf41a84b299072) (w 0xf140cf84c5065a 0x122433688eb0cae 0x43c787f7090a 0x3ac3368657033e))) (q (q (w 0x1e3c5bc88588f1f 0x3ac14984fd05a6 0xbac17382e504b6 0x36341728b291b1a) (w 0x21f435b86fd1b46 0x18fc32286491106 0x35ac6bc81bd1122 0x227a594c0451466)) (q (w 0x122c075887d1156 0x35ae70d8140913f 0xa5413081ff0f1d 0x191435b887d0522) (w 0x220c5b986490dfa 0x1e3e07581030c7e 0x3a7c3c782e516f1 0x227c34f87f50c02)))) (q (q (q (w 0x1f9c081863f0c8e 0x2ca43f887ed0f36 0x11407584fd037a 0x33346c7478f9466) (w 0x40c31f88831b1a 0xa1c1588a1701d6 0x2ca6519878f008a 0x28cc3f8828713a1)) (q (w 0x116022878f1652 0x176a3c7c37311d5 0x52c64849d188fa 0x5400c830a9467) (w 0x2ca6190831d06e2 0x306c00c830f0815 0x306e1b88015001e 0x262a6bcc1b11d55))) (q (q (w 0x5746bc4d8d8356 0x17c19688789af3 0x19fe0d5867e865b 0x356c49182ef1add) (w 0x122c1e18c5d07c2 0x2b3e0708ace98bb 0xcb26b7c37506a5 0xfac4f6432d81d2)) (q (w 0x34826c7c47d0b7e 0x39fc7694da381d6 0x260624589809b8b 0x23342658c5d0985) (w 0x37de2458b971362 0x383405789d71cc9 0x24ca70ac1471062 0xbb46668c890d16))))) (q (q (q (q (w 0x2a0c3e3468b8916 0x38b62de89d09c4f 0x37ba720c4b71aa5 0x2d2727c46708f2) (w 0x3996191802f0056 0x123c734c3e10831 0x38760a38e1c9cff 0x358c26186931721)) (q (w 0x17b454e84169723 0x25405a4a9d90ea 0xe0c1d880149d3f 0x2fae1d48bea8763) (w 0x1012753c3231a01 0x31ea756c46707d6 0x291a63dc25b032a 0x5740b085150766))) (q (q (w 0xf2c3b74edb8026 0x3bc60758c7a9dbf 0x2ab61ef85831559 0x3c1409d844d0285) (w 0xfd427c444d8132 0x3bf617d8ca087eb 0x2f9c645820b03f2 0x1efc5758bf71cb6)) (q (w 0xdc41f585969dff 0x3902782c15f02c2 0xb544324e418aae 0x219645c8e4108fa) (w 0xa840c680e11185 0x1e7c08448c3853e 0x2a5654a8e988f3f 0x24e274ccecf0bb5)))) (q (q (q (w 0x35220eacad903aa 0x24e6404825b01d6 0x1ece3fe87b31089 0x352619580eb10ed) (w 0x2ca2532ca6506a9 0x390e3d78e430b7e 0xff459485bf0f5d 0x14cc62d8c4d0aa6)) (q (w 0x160c55f4f099432 0x14424bec97d0526 0x161c6ce4abf9cf6 0x654440897d0906) (w 0x1e6473848818656 0x2fdc2de88811a92 0x18fc081488181d6 0x3ac3ea8e091b3b))) (q (q (w 0x32b45bc8ec89c13 0x30541f58d229ce3 0xa44241895504b2 0x220c73882e51a3a) (w 0x382403881070c7e 0x3ac5fb8aeb0b7a 0x348e2de8aae92ab 0x2206691888112a9)) (q (w 0x13f417f87a118ad 0x1ffa17fcbf70b7a 0xbfc0e18c579dc6 0xbfe5758d231102) (w 0xeae1d5858712f9 0x24622c3c9190e65 0x1634202488188de 0x3826440873292fb)))))) (q (q (q (q (q (w 0x39c63fe8ef11075 0x20ba24dc49b1929 0x65456c4e7b948a 0x1cc448f8e7b1d93) (w 0x346c3fd87ad0b42 0x20b43d68bf70aae 0x2f9c2338d7b0fa2 0x322a73dc83515d6)) (q (w 0xf4c3b54ef1896e 0x3c2e11e82450aee 0x3c360b4831909d1 0x247c20e8a9f15b1) (w 0x218a54fc32b10fa 0x36fc3fd4f0f87c2 0x155c3d68bf71a36 0x119c23c8d7a9e23))) (q (q (w 0x386467481f89e27 0x14cc2c585c1142a 0x229429c8c1a942b 0x16fc2ed48a58e5a) (w 0x38645bb4ce988de 0x2cac29c875f0b82 0x3c56237892b19d2 0x38fc0a582f90eed)) (q (w 0x168439e8649094e 0xefa5ecc46f17b2 0x32147534345868a 0x28547214ea788de) (w 0xeae07583aa9e2f 0xcac1d54f19832a 0xb947094f1b832a 0x3ac3988db114e2)))) (q (q (q (w 0x3c7606380de9c27 0x3402753c58d1d4d 0x318c2ed8c590b1a 0xf3c6684d0181ba) (w 0x229623788a519a3 0xc3a680c46f1a01 0x37045ae4f1f86e2 0x59c4b88b83062a)) (q (w 0xc946954dc189b6 0x18fc289888310fa 0x3ac50f8107031a 0x3c8e12a81e29e43) (w 0x1cc448f8a8d1bb9 0x2a360ca832b0b42 0x384c43e84830839 0x3aba6eec0eb0e62))) (q (q (w 0x3c3a709cca11de2 0x153c38f866b090a 0x34f40cc8c0b0a4a 0x3abe26d87d715b2) (w 0x38162fe8c8b1c09 0x1c042f08ec91d5d 0x1cc448f887d0e66 0x3abe2cf873b119a)) (q (w 0x37ea763c4b71d8d 0x322c2338c111dfa 0x16f43da8ec717ce 0x3b6c5224c1195d6) (w 0x29166088c950aa2 0x30462de840f1d5e 0x32845da846717cd 0x30465758c111cc6))))) (q (q (q (q (w 0x16f468d8e951c09 0x151469e4d1b97ee 0x12dc7824d1b9a36 0x16f468d87a116ae) (w 0x166473d8c1115d6 0x29142cf8731123e 0x2ed2522c5bd081e 0x10e4488872d15f2)) (q (w 0x29143d887fd17ee 0x103c5758e7b1822 0xa3443a4a458b32 0x14245608aa510c6) (w 0x22ac43e840f0fbe 0x25d43e8859f0e62 0x370257cc59f0e7a 0x218c69e83e10a8e))) (q (q (w 0x2cc659887de9823 0x258c1d1822117d5 0x26245cc88750bda 0x2cc42458b9705da) (w 0x1cf43488af905a6 0x167c39888ab10fa 0x15c41e089b695f3 0x34f45c185450a52)) (q (w 0x247c3ef81670656 0x167c39d89b10e62 0x38161698d769b83 0x2a942a48e63973e) (w 0x2e5c48f8ad91a7a 0x167c39888ab1732 0x172c6e0848b1822 0x247c43e87330e02)))) (q (q (q (w 0x1f52608c59f0e62 0x24626e0c273008a 0xb54399878b08fa 0x8844754e7b8b3e) (w 0x9cc0228e7a9d5f 0x291457c8c111b82 0x1f4475e858695f3 0xa922c3c59f15f2)) (q (w 0x38443a82e5056e 0x2a9443187fd031a 0x9cc2cc8a8d1582 0x22ac3e9848b10fa) (w 0x20ea43ac59f0e62 0x20b44228875008a 0x161e52282730b0e 0x9e0f4824d004d))) (q (q (w 0x1f04772821512b9 0x114422a88758cea 0x130c2608d630786 0xf1422c84c4951b) (w 0x304611f830895f3 0x39ee4ae8dc185d6 0x12242428af90cea 0x21643e38795151a)) (q (w 0x1a4c33a8d949d7b 0x16e443189c69b2b 0x1642648bb307c2 0x85412680990176) (w 0x36543bf81471d56 0xf0c1e584510ec6 0x130c2608d630782 0x1fb43ce887d0cce))))))))) (q (q (q (q (q (q (q (q (w 0x1cec466848b1732 0x167c39e87311156 0x21d26cac7c90fea 0x130c26083c308a2) (w 0x1df443ac69315f2 0x1e643eb87df0a12 0x167c39d88cd081e 0x161c6ca8b2516ce)) (q (w 0x1a42644d95948a 0x33fe0378cfe9d8f 0x72a76dcb670fa1 0x1a4276835716be) (w 0xc54030862302d2 0x365476d4b5f8cea 0x1cec46688749b2b 0x2c9424587890b46))) (q (q (w 0x20f43d887e9108a 0x29142c38d95105a 0x21d665383668b0f 0x3b3a522c2ef1821) (w 0xcac4e24c11831a 0x3b9616a87949b2b 0x239c23e853311ae 0x167c39d88cd118a)) (q (w 0x23aa77ec8e708a2 0x13042628485078a 0x1cec16c82cf119a 0x7e410a88590b46) (w 0x1fd41fa839702fe 0x163c3e387951656 0x2abc60388d70b16 0x119c23e84510a66)))) (q (q (q (w 0x235e77e88e708f2 0x114446b848b1755 0x161a46bc58711ce 0x9340fc4d239a46) (w 0x1fec71a82a69dfb 0x63418482e505da 0x1a843338f0b038a 0x168c0fc873d0ab6)) (q (w 0xfd40b1818302fe 0x11f47898de90fce 0x301c473858b0b1e 0x1f446918839155e) (w 0x161c29988d70f5a 0x161e04d814087eb 0x1e7246bc97d0bb5 0x3bec084497d96ca))) (q (q (w 0x14246b184c31a47 0x1f5c20786030fbe 0x1cc443e873d0c92 0x12ec1fa873b119a) (w 0x7d40974de98b3e 0x19bc22f41f5968e 0x19603285228cdf 0x22ac43e89a50985)) (q (w 0x3bee5cb8858934b 0x37a2013c099004d 0xf0c2614de996ce 0x1d5c36a89629e17) (w 0xc8a787cba30732 0xe042624f258102 0x179c112854c9e4f 0x185e30b86a48a9b))))) (q (q (q (q (w 0xcac1ef8c5f06a5 0x382c20e46a590c6 0x317e431832b0b06 0x1132794c523020d) (w 0x1a8c46a4f2b849a 0x218c62f83e10caa 0x279a351c91f10fa 0x15fc1f08657143a)) (q (w 0x247c43e886318be 0x257246ac8ab172e 0x2de44234f2d96a6 0x38944044f2f90b2) (w 0x21fe076887e9c4b 0x3cc628d8d3d108d 0x2b64335822118cd 0x2aba633cf311a7a))) (q (q (w 0xc6a798c5bd0c06 0x3cce1aa834f0042 0x27446338af90f01 0x32545ab87fd0ffe) (w 0x360a5abc5bd0c06 0xd3c1be8f330d4e 0x166c39d89b1175e 0xcac3b88c669e6b)) (q (w 0x1cec4d88731123e 0xc9420a8abe8ee3 0x14562c58514957f 0x3b4279bc32b1bb9) (w 0x10442804ed18c06 0x100470e44118b06 0x172c16a86a29e73 0x1cc46df8de9037a)))) (q (q (q (w 0x1cec46684c10986 0x399c26046a38b46 0x3cee2d1873b119a 0x2c66084816b1631) (w 0x1cec4668d6311a9 0x1fd40de85a30e62 0x36fc6f48f3b0d46 0x1cf43248d228d47)) (q (w 0x358c261873110fa 0x348e2d1873b119a 0x211c79d8f3d909e 0x382a351c0450d46) (w 0x1054291801f0e7e 0x18c43248d250212 0x1684398891f0e7a 0x33dc5ab473f8cb6))) (q (q (w 0x122424584831b7e 0x1cc448f86a3090a 0x11442d1873b119a 0x104467c850496af) (w 0x1cfe39f835e8823 0x6f45ab84c5078a 0x12142448dbf1bd2 0x168c39d88cd0d46)) (q (w 0x1a8c2418dbf16da 0xcac3b88f3496af 0x11424284890916 0x1a8c24588590b46) (w 0x2d5c42c873f078a 0x122c6df8de9037a 0x1cfe35184850912 0x1cfc3f08b590fe9)))))) (q (q (q (q (q (w 0x1a8c24584831b7e 0x1ffc5ac884e8e7f 0x1a8c241848b0e7e 0x2022351cdbf008a) (w 0x23346b18dbf11aa 0x3cec2d187310e76 0x1b2239fcde9037a 0x2e0c0f181a91c3e)) (q (w 0x177402c85290ada 0x5c456481090bb6 0x27545b280d502c6 0x19241548d891a52) (w 0x1cfc2b6c5a30e7a 0x1304692845101c2 0x37a42d1873b119a 0x354367473f8d46))) (q (q (w 0x3cc468d87fc8ee3 0x1cc448f860315d6 0x2d5e6df87a10b46 0x2d940b889cb0f75) (w 0x1eee154826713aa 0x168c39e864916ae 0x3b825abcde90d46 0x38846f84b5981e6)) (q (w 0x3540b8836916cb 0x11e469489d51656 0x36245ac856d08ce 0x2d5c3e388090552) (w 0x36fc6f4873f0916 0x36fc62b456d8d46 0x2004691473f8ada 0x1cfe6df873f1012)))) (q (q (q (w 0x15b43ff8ee31011 0x1cfe6df873f0916 0x34940708e2f1e79 0x1cc44558be71df6) (w 0x1cec46684c108a2 0x19243dd4b578b46 0x2d5a3ddc5a30e7a 0x37a4351873f0ada)) (q (w 0x213c5ac8e2e96af 0x36245ab848b0f76 0x15b43518de90e7e 0x1a8e2338dee8adb) (w 0x13ca39fca210af1 0x36721c3c3870706 0x383a3ddc0eb113e 0x3aac710890f1be2))) (q (q (w 0x1f9a510c2a90f82 0x1f443fd882d12ea 0x2cc6598884492eb 0x1f843f58ec90fd1) (w 0x33345984b578f92 0x1f2c19580eb1bba 0x2cc639e86910faa 0x2d5c5988e091ce1)) (q (w 0x1cc448f89750c22 0x25d62b6859d0e7a 0x1fec195869b1e05 0x15b441783f50fa2) (w 0x1a6e15a8afa87eb 0xfd4308846f0b32 0x1844631497592ea 0x25d429983f51663))))) (q (q (q (q (w 0x25d62b68eda87eb 0x1d825abc62312b9 0x15e455083c11cde 0x93417c876096db) (w 0x2b642a2818d16da 0x1f4c755832b1a7a 0x184423787990faa 0x1cc448f873d0c92)) (q (w 0xfd42d1873b1362 0x11bc67a8b6712ea 0x52c26943f592ea 0xc6c29186aa89a7) (w 0x27ba355cb7f020e 0x3e415349ef87d6 0x34f42f28aa496db 0x188c43f871898af))) (q (q (w 0x33361738df30cda 0x33d63088bd91e29 0x136c1958e0b18ad 0x33a63088ce89a37) (w 0x20e445c8f111e25 0x36c2691c56d1e06 0x1a4407582ed1abe 0x357e39888ab0e7a)) (q (w 0x2b2c45983331c09 0x10726f4c2ef05d2 0x247c43e84ff1cc6 0x3547004e098e62) (w 0x37c471a86ed121e 0x1e1a6f8c2a91b12 0x23ec3b582d51c2a 0x34d469e854905f2)))) (q (q (q (w 0x1c0439e86310c92 0x1cc448f887d0e66 0x3946b648fb8b46 0x24cc2a482d3173e) (w 0x247c43e85ed1732 0x286c64e87311156 0x1cc4455873d0c62 0x23ee2b688fa9267)) (q (w 0x35b63d68e391be1 0x1f9c16a88ad11f5 0x17846af87fb1ada 0x23342b6882d1a46) (w 0x1f1a456c5a30e76 0x22b43088cf51e6e 0x1e8247dc5a307ea 0x2f6447d8f151c4e))) (q (q (w 0x23ee1fa88ad0c22 0x10641f182d3049d 0x93c0728ec0849f 0x37a470485050666) (w 0x22ac48f887d172e 0x136c2d18d5f0e62 0x34f2127c2ef05d2 0x2c6412744198bca)) (q (w 0x1c0439e86490832 0x168c398891f0e66 0x2e5c499424f89b6 0x3492499c7311156) (w 0x16c413a85890826 0x2df416685db0f9a 0x1c0439e86a10612 0x168c398891f0e66))))))) (q (q (q (q (q (q (w 0x24cc248848f09b6 0x93c308846f0b46 0x346c5cf88d8849f 0x2b1a13acd3518ae) (w 0xcac13a841380ce 0x1cec4d8891f037a 0x9d62d1873110fa 0x120c51982f90ec5)) (q (w 0x58c3e648d99b92 0x1d9418482cf05ea 0x1c0439e86a10eba 0x28cc17c85a30e66) (w 0x15242a38483091e 0x23645928d3d1b92 0x184448f873d0c92 0x9d426d873108de))) (q (q (w 0x168c6af81bd049e 0x93e1fa88ad11f6 0x317c32a82d30c55 0x168c398887d123e) (w 0x141c0748e0484eb 0xcac13a85e514e2 0x168c3988d5f123e 0x9d617782e9107a)) (q (w 0x1f363d88d891441 0x11d46748e591769 0x37243c484830292 0x1f343f4827505aa) (w 0x23ec6af824f0ffa 0x1cc4456846f0c22 0x93e1fa81bd0b46 0x9d607483330839)))) (q (q (q (w 0x238a3e6c3e31a85 0x1b3a456c32b1a6a 0xccc53848d996ca 0x3c5c72e433381d2) (w 0x141a471ce9708de 0x23ee48f8a71051a 0x20e2471c61111c5 0x11f42d18d5f19ee)) (q (w 0x24ce2b682d50f0e 0x34ec0ec84d913e5 0x243c11d8545046a 0x3acc12582fd013a) (w 0x1bb471a81a9081e 0x103c21c8153053a 0x11f448f87ad0b32 0x1e1c499856d0ff6))) (q (q (w 0x168c398856d05aa 0x28866b687fa9267 0x1f9c79888391abe 0x24ce2b685a31266) (w 0x21f453885e50839 0x3ac2d187311b62 0xc5c0338352958f 0x12546a286e90c36)) (q (w 0x10741f0851b074e 0x3ac47f8c7714e2 0x21f469a832b123e 0x93c4718932862f) (w 0x2384427424f87ea 0x93c2b6882f08de 0x1641ed87c4892b 0x3aac17c81050ede))))) (q (q (q (q (w 0x184423781490f6a 0x14e46748dfa8dd3 0x1ba40708ecf0ebe 0x3aac72c81a305fa) (w 0x52423787b50c22 0x338c3ff82d50f16 0x1cf432484950d22 0xfd42b6882f0b36)) (q (w 0x52c3e24495849e 0x41c3b7805907b6 0x1ed43088eab19ae 0x2d9437246e988de) (w 0x380417a80d502e2 0x1ffc6c482a91a5e 0x1ba43da80e101d6 0x1cf432484950fd6))) (q (q (w 0x93c41783f50b36 0x293c287424f8ada 0x93a17acd610a1a 0x36f451043f5808a) (w 0xfd42b6859d12ea 0x11ae176846a892b 0x11bc2cc82870d35 0xfd61fa84950c22)) (q (w 0x176a0d0c6110341 0x684127456d8c22 0x68624a83f50e52 0x6860d08b670f31) (w 0x2db21faca530c45 0x377c67a469b8366 0x1ba624a824f0342 0x4c0b08e770f41)))) (q (q (q (w 0x1554774850e8e53 0x1cc423587291d56 0x1ba459080030b46 0x93c20786110f82) (w 0xe0d0849508de 0x6860d582a91b71 0xe0018c0f0929 0x2a52127c46b1865)) (q (w 0x1fc4317885f0b7a 0x20d442087db1096 0x18bc74644958006 0x1ba641a87db1096) (w 0x1f22394c0031d41 0x1f423dac7eb1e36 0x12523e2c82f1e36 0x14246a4449590ca))) (q (q (w 0x1eca470c40f0faa 0xa1c0ca862f1272 0x1ece075868a8c5f 0x1f14470862f109e) (w 0x18ba24ac4950c5f 0xc24a86e90c02 0x247c45644958f6a 0x19c378862f90fa)) (q (w 0xcac4a884c300be 0xc39488048dd3 0x19da394c49510ca 0x2e4a3dac2470c42) (w 0x934314857b0ab6 0x16fc3cc8ce103f2 0x130422885db0b82 0xf2c46a87610de2)))))) (q (q (q (q (q (w 0x136c37483c1078a 0x1f543e985090fbe 0x18a6001840f0fb6 0x1d023e2c7410ff9) (w 0x6bc74c48658b96 0x93453b89c900ee 0x51c75582fd0132 0xb543c488d588fa)) (q (w 0xf041e580e10eda 0x2114245895110f2 0x1c43e288650f62 0x20ea3e2c5cb0656) (w 0x172c31487c50e82 0x21f45568d468c53 0x41c320863f0e02 0x3a640708e3501b2))) (q (q (w 0x59c3d68eab05fa 0x1e1c23e81d5031a 0x1f443fd807105aa 0x1ca4314882f105a) (w 0x1d043ed4629892a 0xc2e5860d1082 0x183441a47298c52 0x18a600186290e52)) (q (w 0x2bac45c8e410d45 0x1a4c54246a38c1a 0x1bf469e82e90992 0x192448f8dc9144a) (w 0x1ca6084863f0c8a 0x3843b188d50efe 0x21e41e083c50796 0x1a8c3fa848b12a2)))) (q (q (q (w 0x1e7400187f10c1a 0x1f8c3f087c900e2 0x18a43f587e90fce 0x1bc6574495892a) (w 0x1dcc0b38881048a 0x1f6a314c6111082 0x1d0630880031332 0x3aac11e85451541)) (q (w 0x1c340c681cb1a7a 0x22040ea86290cbe 0x1efc420880502ce 0x1d040388f1b0f36) (w 0x125423780030c22 0x7543cd884a83ab 0x1a920eac4950006 0x21f435b83d5199e))) (q (q (w 0x334431f86451bde 0x10dc39680710212 0x1fc43f587c90c1e 0xc24a846f03aa) (w 0x12560018efe83ab 0x21f44558f0d18b9 0x424320863f0e02 0x25441e2887901ca)) (q (w 0x20147588e9110be 0x1f6c26d80711e32 0xc41a88511082 0xbfc3ef46298656) (w 0x1d060758db48cbf 0x2a7c378889315f5 0x1d043e582ab04ce 0x1f443e9865f0916))))) (q (q (q (q (w 0x1c5456c47c58656 0xa7c070818d020e 0x1f047558e21158a 0xffc13f471584ce) (w 0x16ac38ac2670e2a 0x20243e388658556 0xcac78c807105fe 0x3c6439487809103)) (q (w 0xcac2458951078a 0x3c0438a472980e2 0x38439482ab0b56 0xcac440848b10f2) (w 0x1c5603881d5164a 0x1c543d688650ff5 0x1f141958f1900e2 0x3aaa38ac1d50c52))) (q (q (w 0x384562897707fe 0x70c422848b10f2 0x1ec43fe82ab0b56 0x1c478c8715105a) (w 0xcac0ea86290f8a 0x21f435b86a48c53 0x192447e863f0c8a 0x122c21c80710212)) (q (w 0x180c41a87db10be 0xc314840f0c1a 0x32244558d208c53 0x2554083884f0c7e) (w 0x1a96001884b01d6 0x1a4c38ac3c31765 0x1a7c37e84c9148a 0x19241e288ab144a)))) (q (q (q (w 0x300c31f86450c8e 0x70c427848b0212 0x20ec42386a50ffe 0x1c4592878b105e) (w 0x7543ea80031096 0x18a4425860d0c52 0x32244fe41c38006 0x18a624580eb12ae)) (q (w 0x199c6e488751b41 0x3a435d86b10c92 0x1a96038832b10f2 0x1a944db83c11341) (w 0x2c84428887901c2 0x217c13387bf0f82 0xc19580711d62 0x247c20c83088d4b))) (q (q (w 0x106635d86b10d42 0x365418a867512b9 0x28cc3b982450832 0x1a942418491091e) (w 0x3c6c4028eb110be 0x70c2378eab042a 0x2c943c887bf10a2 0x212c3ed884103aa)) (q (w 0x340445244198006 0x70c0ea8419086e 0x130a0e1c1c30c22 0x70a0eac06f0cc2) (w 0x3b2c46d4419808a 0x122c54686f11156 0x39ec4918b5e8cc3 0x1c0445588f901da)))))))) (q (q (q (q (q (q (q (w 0x1bd45a186a10cce 0xe5c37e86f30de2 0x1984228820b0982 0x1efc42885cb05da) (w 0x122c0018b250f22 0x82e342810681db 0x1924522887512b9 0x114426086fd0d42)) (q (w 0x3840748e811d56 0x201413380710416 0x125442f848b01da 0x21043df885109fa) (w 0xc59287910fb6 0xc41a81c30832 0x9141e581d481db 0x271c2dc8bb283ab))) (q (q (w 0x125613980448833 0x2dec0ea46618386 0x36c0fa81470ee6 0x122c00187db08fa) (w 0x22ac52284188d0b 0xc5419384198d42 0x25344a886fd0de2 0x1bc2352c48b0986)) (q (w 0x257220cc6fd0832 0x8fc38a4729948a 0x132457c84c30d26 0x22ac4ad88cd0396) (w 0x1c5634c869d0d3e 0x106434986750e51 0x122c35283c3078a 0x5a46fb441985b2)))) (q (q (q (w 0x1a7c38a887d1156 0x1064038848b0d32 0x1c410580e50833 0x70c27e86850f22) (w 0x217c3ed884110a2 0x180c33087f10006 0x3b6001883501da 0x1e02105c0710415)) (q (w 0x3ac3fe88010832 0x13f4105807101ca 0x82e3068045134e 0x2c9410587bb0f95) (w 0x18340e18045134e 0x15547898eaa8417 0x1c41768f210aa6 0x82c3d687d10ff6))) (q (q (w 0x18340e18045134e 0xb94790420b81da 0x1fec2a88b7900e2 0x1144d387d11dd6) (w 0x1bf475e44198c1a 0x41c32386490d3e 0x197c404807101d6 0x269c105841905fe)) (q (w 0xc3068045164a 0x1f2a076c1c301da 0x3b2105c7df05da 0x3ae415a42ff8f36) (w 0x1143e08afb0bb6 0xc17f87bf0386 0x3b430880ed08de 0x946f581c68387))))) (q (q (q (q (w 0x1f5c5aa816300e2 0x1fb43c681a101b6 0x3cbc42a82d705ba 0x6862cc884710b2) (w 0x256220ccba517a5 0x106441e8de70532 0xb743f684510f1a 0x215448882d71692)) (q (w 0x15443058cab0bfa 0x216425088470f72 0x197e15481dc8533 0x1ccc38087450531) (w 0xc040d042998b46 0x20c42d1873d0cce 0x200441188590532 0x208c60b88588343))) (q (q (w 0xa640d088508533 0xa6639a859c8343 0x200220fc41f1249 0x1a16411866181fa) (w 0x2b42352c0dd1585 0x176238ac7b912b2 0x10bc48885f30a7e 0xc940c6841f054a)) (q (w 0x1cc448f85010a06 0x1fb46e985bd0b3e 0x147428d87b90e2a 0x3924463441f90b2) (w 0x1cc40b3891f0fae 0x200428c85a11706 0xa8c0c68bda8be7 0x20f42f987ed04ce)))) (q (q (q (w 0x200428d8685083e 0x107e41188590342 0x140c192818d1401 0x167c398891f0a02) (w 0x107c07e851d0a36 0x107e0d088231002 0x214442c860715e9 0x1fb220fc823083e)) (q (w 0xc4c5e285f385ae 0x167c399870117a6 0x24446eb81068d0b 0xa0c3eb817f00e2) (w 0x1fb413382a901b6 0x20f4281818d1ba6 0x114422d878d0d0a 0x19243a2891f1b5a))) (q (q (w 0x167c39e87330e62 0x147428d87b910aa 0x216420f8c1710a2 0x1a160d088011046) (w 0x180c5c78aaf1079 0x14647338baf068e 0x140439987010b7a 0x1cc448f851d0a36)) (q (w 0x305c34288510b3e 0xd1e0d0882310b2 0x11cc00a800f0d89 0x16f46bf8cef0bb6) (w 0x33cc6aa46858942 0x14042818325031a 0x21442d08731123e 0x200428e851b086a)))))) (q (q (q (q (q (w 0xed434245039062 0x2aec2508cab0c0a 0xaac65288508c0b 0x21542f9851d0a36) (w 0x140c55d83250c0a 0x109a281c8011062 0x140a2f9c3e90862 0x208c20f83470cc2)) (q (w 0x2b720d0c1a110b2 0x200c41143478aa6 0xc1c0e4441f9002 0xa9c3eb818d00e2) (w 0xc1e17282670d96 0x107e41184a3083d 0x140e07b80ff0d89 0x17a417280fd0541))) (q (q (w 0x165a302c51b0a3e 0x211c26e8d051d72 0x167c398891f0a02 0x99c28e851b0f72) (w 0x1a161558a6c8cc3 0x22ac21784831df5 0x167c3308731064a 0x17841f4868510a2)) (q (w 0x202c281466181fa 0x1812281c2a904ce 0x211c0c68acb1492 0xaa42818d030546) (w 0x198441e80250fae 0x208c41882670a36 0x1cf433383068a07 0x1a14428859f18e6)))) (q (q (q (w 0x146c281885501fa 0x146c28043079046 0x19fc42345038a3a 0x21543c6847d0a06) (w 0x10bc16b82d5064a 0x1ee472482a70b2a 0x147c2f482e5123e 0x3bec07e84830a36)) (q (w 0x17842cf87311156 0x140c5b387d68a07 0x208c20f83070fda 0x2d6a281c8010342) (w 0x181642883e90866 0x198624180fd15b5 0x22f233fc60d1e11 0x146c28f8d1308a2))) (q (q (w 0x2e3a342c7ed1ba6 0xcf44238b970ea2 0x101406983130616 0xfa42198c2b190a) (w 0x222422d84510f1a 0x1b2e28f87b90a32 0x215438ac4331431 0x1984342883d0d96)) (q (w 0x2da2302c8510c0a 0x146c0b388b31242 0xc1c28186048cc3 0x208c0d0841f1062) (w 0x63c1ee41a19002 0xf763098836860f 0x105a20fc37f0a5d 0x140e604839b0b06))))) (q (q (q (q (w 0x291a342c25303f1 0xa8c2a98423150e 0x3192365c50f0a22 0x6d2394c2f30332) (w 0x1cd6287850d00aa 0x1da43a8c06d1799 0x1ee663c8b8e8f63 0x26c40838c2f06a9)) (q (w 0x1f1639e873b0c92 0xc2318a330f61 0xc123d8c72d0862 0x5842cb4305846e) (w 0x154153480b82be 0x21d600187a890cb 0x22061d680150685 0x2be4449c07117d9))) (q (q (w 0x235623489ee914b 0x23862ae83370a19 0x23f616d82d11ab9 0x1bc408380a70985) (w 0x23fe0758d1d0c7e 0x12241af8ef70791 0xb4412083a911fe 0x3ac638830905b6)) (q (w 0x19b247fc0eb147e 0x3782490c2db05a2 0x1012492cdd100aa 0x24e6594893388da) (w 0x25360c18ab714ad 0x14124aac45306bd 0x2e7c083803d007e 0xfe06d8c60807b)))) (q (q (q (w 0x109a45ac8b51671 0x6a4acc30d061e 0x25d6228845b178a 0x21c44d0c6150af5) (w 0x1ec624e87b090e3 0x10724f7c3cb12a1 0x27f643e8a711602 0x31546a3844318cd)) (q (w 0xe6c380887d123e 0x41c53286410c7e 0xcac26d84fd10f2 0xb946e488f29403) (w 0xa41288e209443 0xd841c18d749467 0x292601287ce947f 0x293e0ae81610a21))) (q (q (w 0x12ae25884ab1bdd 0x712529c0030fc9 0x199c0b28c6d0402 0x59639987010e7a) (w 0x202a0e2c533188d 0x4c361420187d2 0x38da361c16102ba 0x16f4100480b86fa)) (q (w 0x2a1e2508caa94e3 0x3c12546c2ed18fd 0x56c27a4a958b86 0xca41a74a9f82c2) (w 0x14cc27c4aa19812 0x34da0b0c16102b6 0xef60a183b7077a 0x17ca35cc6b90e25))))))) (q (q (q (w 0x120c40947138686 0x2ade1d683429027 0x5c1768bc90dbd 0x574009800d02be) (w 0x30c41414abb85ca 0xd9454a4ac38f3a 0xbc45ea4a9586d6 0x2b4661c829085e3)) (q (w 0x2b0a57ac4a11555 0x4c0af82d705ba 0x11842684ac382b6 0x1c4a580c49915f7) (w 0x33c2389c36b0932 0x11c401f4b1981fa 0x2c8607e89c0807f 0x10125adc4330811))) (q (q (w 0x2140924b5f8862 0x116c618840a824b 0x18246654b6588a2 0x1d2621b87488c13) (w 0x13e66c08a8909f1 0x2e22544c4710815 0x32da5b4c07101d6 0x3b642864b798932)) (q (w 0x15442c585c30b8a 0xbfa5bdc60b192a 0x11448a82ff91ce 0xc225bec9e910c2) (w 0xb4416d8bef1be6 0x3ac08386470d3e 0x269c3ef880900e2 0xb93922a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16979533911),(2,93702598165064096694992915),(3,3173083187703512612868),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(18,1026920227353051177),(19,7674764365205163180177),(20,828759099802173573),(27,59243416400319521383055493),(30,13209129821303330324487),(31,123709488013469),(33,1612345298024325127),(34,139103724535895),(46,93695846661227923003334678),(48,1477228511097069575),(50,1842020079101992969),(60,11275468937),(61,125358822563987),(81,12282208403),(87,990879889489010821),(88,139650057355293),(100,7342691439533838475398),(118,1139536065084063831),(119,1540278906819895303),(120,9408654724793481052317),(146,6383294111765882896529),(147,8117553768722064375948),(154,1004423673719980172),(168,314468809833471633321831620652),(169,139102717714579),(170,544958097450631176),(171,193520556802065),(172,999917328870719511),(176,139103590449315),(178,13909308957866978517030),(182,10773132750418941878276),(183,93098061459254595981475844),(192,1121523314164293729),(194,810742502202318980),(195,1026915284316102788),(196,1026919682362613892),(197,8377207150223629689048501349703702),(206,10846928735012546469894),(207,10847144907794660253702),(208,7181353014),(218,819750800968704134),(219,210015244632123),(220,1035923583082487942),(221,1035927981531652230),(223,6493974569610130817159),(225,139103523110999),(226,139103724937380),(230,15089936610131060293671),(233,4686036005155699957847),(234,436900843653201937),(237,572017632325853239),(240,47832917008437),(243,38085074311363111413989420),(246,123709488234653),(249,1540300898462031959),(250,68916889100670197430460564),(251,1823980390281453574),(252,102266259734690),(256,16778977443),(261,1144014372185038888),(268,13209264929289064030255),(271,1396146124410445839),(275,128452426897000134244352014),(277,1589840494832894014),(279,1040429932092973222),(282,8818507533770757832839),(292,837766848812695697),(295,1040401341031833655),(299,1652879341253935148),(306,14646976032994075500562),(314,1540287703718486023),(331,12101501013750364815428),(332,3121273),(334,1031445275443699845),(350,170428262178854),(352,262462330902642123870004674578),(355,124258908332187),(356,14966907031),(369,37480611379034499618013212),(376,1720444884026351671),(378,71939609653742069299576980),(380,2293777),(383,9445872513348978147415),(386,1144045709810942134),(387,262460819782225059435908317188),(389,887298196832829572),(390,896305396087570564),(391,950348591616016516),(392,124804368744580),(395,124833692506833000094949431),(401,125358017388676),(406,6308945927),(409,1860047126156468231),(415,126458200178887),(416,1144002826575265808),(417,126457663250566),(418,589328980125787105439928926342),(419,127008962633926),(428,1576329145255452749),(429,981897982156013608),(431,1837526928123871308),(433,923326993851793540),(435,1824111783464550406),(436,932334193106534532),(438,180325276221481),(439,986377388634980484),(440,119860593524899),(445,572017632124321840),(451,125909249695949),(452,140754468577477),(466,68629144009654251201440942259461283910),(468,1842030525603495980),(469,463918595073040422),(472,1076480171736342663),(478,77077212323189069018562710),(484,1585335794821341201),(486,32040076400018327283007504),(494,1157563659410440288),(499,1751949738842415122),(506,222669895254022),(507,1333121018595975206),(520,60819442221790031839121580345612943430),(521,180326685523973),(524,107602515481467864975499365),(527,1639370194458026028),(530,235851754471441),(550,42207532655818064223487422742362464392),(558,32040076413534073967443996),(565,15238051006225121468471),(570,9445746397714998100125),(575,9335169515514481582200),(586,139103723774005),(589,9445881521098727366875),(597,9408843898519966613556),(611,99140108531157698039382057),(612,1333121018059104264),(613,1585447395251560456),(615,1787976886391980036),(617,9445746397716005126289),(619,9445746396616225063069),(623,15436906723),(625,881501563282706316697627066372),(636,567044850418962585529831628948),(641,108211478892374324280942662),(644,9371909852130196578344),(650,1130534363857469606),(651,14811038588914363713847305),(656,1711436585126060123),(657,224855966539780),(658,13135667103081949831245),(659,3984951637365066612804),(663,1639370194458083372),(664,1639378441399271468),(672,8449626711987856973988),(673,1135037413527748780),(678,945896811412547758550583722047),(679,1648386740299874350),(687,77077544414110445611589794),(688,140204511453359),(689,1144045712428351662),(694,139104999973084),(695,125354795573348),(707,8191286718314249928849),(708,1878068121400131634),(725,1153058408301519029),(740,1144052860663316666),(742,72241841135667322746634374),(745,69821590973787791239544854),(746,100066027552821),(753,126035202667773253900558386),(759,9482775003198496850098),(760,1157563659545428159),(761,123709958054086),(770,64986515123335055805341793),(772,9408960997608910422173),(779,178671847522308),(780,162730472685604),(781,216055242866692),(782,2891784),(783,9335115471767049961634),(784,1751958533056086060),(785,222652312633348),(786,224851335888900),(787,7748447747163028619411),(788,572013784035156023),(789,1769972931565568044),(790,2433032),(791,1022569605905532865072076996612),(792,3547445),(793,137454121574547),(794,3318031),(796,3481873),(797,3547409),(798,15975164124848787365896),(801,136901480063124),(803,3514649),(804,3547417),(805,3547421),(807,3252517),(809,3350821),(811,3252519),(813,3350823),(815,6752323579278615953572),(816,3948067158065498464297),(817,9187550532427432124542),(819,3547433),(820,549710667369995814319500083332),(821,1769972933713313868),(822,1783483730447679532),(823,37480611536681379444654108),(824,1819512527466643500),(825,66524010659876),(826,1824016129241759820),(829,1373656166504710220),(830,1787978535861379090),(831,1139547610426417249),(832,2531609),(833,3726683693039764258852),(834,837766849148240017),(835,1585447395251576900),(836,122602056810537),(837,4685909891718528278550),(838,4685936921012873895977),(840,3547447),(841,1585336894333083677),(842,1148548762098712766),(843,4686035996358532907063),(845,1040435979809603719),(848,3547457),(849,1148557009911971892),(850,1031425481885761669),(851,3252549),(852,3318085),(853,84628497113693737793691656),(854,140204444541154),(855,3252551),(857,193520556818449),(858,436899746759098436),(859,3481929),(860,197367706468360),(862,1837518131762454546),(863,3318109),(864,140203706269883),(865,15503900835),(866,80273342496875),(867,756685010740740136),(868,1026900988382969956),(869,69823804988448438048145574),(870,1134987379439861884),(871,1143994578694602878),(872,963850593599782998),(873,1139547610023649464),(874,3449175),(876,3514711),(878,1040455773166313607),(879,819735405523927094),(880,14610379803865089933340),(881,307041169708493862060008505372),(882,1035908187637710950),(884,255045270354460631542750691368),(886,1008886589873487968),(892,38085074455495893823635532),(893,810728206269186100),(896,3416421),(897,1396172513025081391),(898,1720444884832075831),(901,1071983720074371111),(903,3449191),(904,3481959),(905,1035951624051941510),(906,16980582615),(908,11437445226701466550279),(913,657604719426961424),(914,180326417072145),(916,38387896273771052065546287),(917,1860053722890649650),(918,140754468692184),(919,8006774226187516518534),(922,8781690634856698331304),(923,1139534415280095380),(927,12987660880249826844766),(928,572010484829044791),(929,1261129955883491399),(930,3416445),(931,17114800344),(932,140204444491960),(933,1860056471401062422),(934,122060220711062),(935,572010484828921904),(936,991249),(937,1117012568181407864),(943,1139548160517742812),(947,1040455772025577641),(952,9371761222899616219262),(956,572025878461734967),(957,139103053307932),(961,1724939137335443543),(967,61961359370360222938153004),(971,9445877009802451091630),(973,16980582625),(975,5369282568),(977,1153052361860325581),(978,138001058799764),(979,544969643463712806),(981,136903694672041),(983,1153060609606852828),(984,1153060607929049209),(985,572010484828921909),(986,32038674262801896899411984),(987,20871569463),(988,544994935452770372),(989,1040401339421220919),(990,1062976521022185689),(992,140754468700333),(994,13909844948905871671304),(998,188022797295635),(1004,1328620168083259436),(1009,1035926876180766772),(1015,262474118076930293647676858374),(1019,14648255077280829849604),(1025,123709958054071),(1029,180326148710470),(1030,98966516506676),(1031,12080873597),(1032,9445746397716005191887),(1033,972895731105652807),(1034,1819524075560099884),(1035,1116972980930379896),(1036,1148544913740587177),(1037,140754468831389),(1042,1612380483202375750),(1049,8522967785732781359159),(1055,126457663250575),(1060,1612356293946564646),(1065,2535563673064669888497507639869484),(1067,193522435891277),(1069,7139717697535322627802981325979692),(1073,1540287703718486098),(1074,7342659925882862485639),(1075,98967321780276),(1076,2892057),(1077,31133566412661804285370376),(1078,828761848849604741),(1079,855785096552554646),(1080,76171477283758718630625456),(1081,1720444885033271358),(1082,139102583545977),(1083,51682885550102),(1084,423386198426435592),(1085,108313439240333),(1086,3383639),(1087,1787976884513071108),(1088,1035947775090065607),(1089,3383607),(1090,8412548563055132721192),(1091,34088551882774),(1092,4612235516962065334364),(1093,4612235513113774637133),(1094,139103053660188),(1095,130857387319462),(1096,18791194679),(1097,23689764886),(1098,113949375732655659655233606),(1099,1265559329550417975),(1100,1148536114828992690),(1101,12655038443398636167190),(1102,1013432525396541492),(1103,15238051006223510855735),(1104,138550545121309),(1105,138003475005588),(1106,436891497804308502),(1107,1396149973036736534),(1108,140204713017569),(1109,3383679),(1110,7261949420227625020639152361750532),(1111,1148557009912430812),(1112,1067452076055625780),(1113,1612349146651205702),(1114,11437553349376742924335),(1115,113260906021007),(1116,140754603188444),(1117,3579091739247999860758),(1118,4686022494356415168604),(1119,210562987049040),(1120,9445881510652762488994),(1121,470472832268456805746699124823),(1122,1585336894333091927),(1123,1148519072331514006),(1124,1148519072331612310),(1125,139103590695108),(1126,3514721),(1127,162730942472228),(1128,1013428677844287638),(1129,115465033918161135642271766),(1130,17114554525),(1131,1153060607593480388),(1132,5152187656576683996151812799365246),(1133,1720444884831944759),(1134,1040449722765156487),(1135,3137857),(1136,1148544913740849359),(1137,139103590686889),(1138,169328482099236),(1139,140754468774108),(1140,2891897),(1141,32039854985043497118449708),(1142,1148549309102653602),(1143,66525822763016),(1144,12349513875),(1145,3375112),(1146,66524144902180),(1147,120960776331412),(1148,3449161),(1149,124825649622825273462874167),(1150,38388006936216696827510830),(1151,37782843009597784906457105),(1152,105015844151461),(1153,3416373),(1154,140754468700365),(1155,140754468577437),(1156,1153061709319880919),(1157,1071983718196240553),(1158,101167217918109),(1159,7010591510958125162646),(1160,1148522920622260386),(1161,1116994424695840936),(1162,140754199945385),(1163,9187518997881305768086),(1164,126039962567322489535766569),(1165,3449209),(1166,8120680496),(1167,3383655),(1168,217711691776046),(1169,1720444883154198590),(1170,140203236565127),(1171,9335052421375286984858),(1172,77380587521269540660576461),(1173,17114833121),(1174,1144045712428294318),(1175,1153052360450875589),(1176,138550545973300),(1177,1013428677508702404),(1178,1153052358303129765),(1179,1265541735216627734),(1180,69219305189674169667272909),(1181,138550679355445),(1182,1396185707164614694),(1183,279249567927812104),(1184,77682818980673498643841172),(1185,1017933926403367090),(1186,990912325283455124),(1187,33551602663466231273193518),(1188,125909249368197),(1189,122060287959190),(1190,1031425481885515909),(1191,436899746759098376),(1192,436900846270726152),(1193,801727055402270867),(1194,123315045764145496264917068),(1195,4686022490508124414007),(1196,67103352950414751847989380),(1197,3449129),(1198,222108462727197),(1199,1612345298024652847),(1200,1121496924677243028),(1201,12618144956902162448454),(1202,6789194545579271790725),(1203,262474420123940274566078980100),(1204,139102919516317),(1205,175930383720496),(1206,108210298332287599078989862),(1207,1396149973036736550),(1208,13134545706772720951337),(1209,4686022487209388245054),(1210,4361203391989789400602839052197981),(1211,101167352160404),(1212,1720444885033271351),(1213,1724931989905834064),(1214,12349366324),(1215,9187302802008508219542),(1216,1855552871975321687),(1217,188572754493532),(1218,3579091739247999860806),(1219,1711437685778645084),(1220,1396185707164639270),(1221,124830114095222515898785879),(1222,9445804942310728138925),(1223,118761685811348),(1224,140753461969069),(1225,17181909207),(1226,14093884498192760496183),(1227,9445868003702574022860),(1228,17181909217),(1229,833265998501306502),(1230,1148555905367113890),(1231,3407913),(1232,76776087821564567201906864),(1233,436900846270726185),(1234,124834577955048839111696463),(1235,140754199961781),(1236,1396146124611698710),(1237,138548935098421),(1238,139648446742653),(1239,43985028694024),(1240,3514697),(1241,127008760733831),(1242,120411020517526),(1243,180325276237865),(1244,18791718920),(1245,218254266122244),(1246,9445868003702573760684),(1247,2293801),(1248,549700692145365843807141281937),(1249,1017933926738911410),(1250,180324605132841),(1251,115457101795687044351639596),(1252,7674638256168252850309),(1253,2293911),(1254,14020088513049064480837),(1255,1121500773102297223),(1256,140754468946077),(1257,101167217918085),(1258,101167352160420),(1259,120957017759891),(1260,1860040527677186103),(1261,127008962322565),(1262,436899746759081992),(1263,125909248548901),(1264,1148542163887808659),(1265,1157562005512503348),(1266,3800466180030908203016),(1267,1783483732595425356),(1268,141303955308668),(1269,2695176),(1270,9224371956933029675165),(1271,436900845599203336),(1272,2293897),(1273,139103590695076),(1274,1720480069539602523),(1275,7674638254518985392264),(1276,31133566403654604560826376),(1277,136901480063109),(1278,1022615853111144877463259627542),(1279,2695449),(1280,38085775467805539186163720),(1281,8486475169637499846790),(1282,99516809379891),(1283,136901480063140),(1284,279249567927681041),(1285,1126004372998119581),(1286,11275468809),(1287,154487894016080),(1288,53332488617992),(1289,1121500773102297238),(1290,77380587638366978658607266),(1291,16980582584),(1292,16980582616),(1293,1720444882952634419),(1294,14093884496543895789647),(1295,279253416017051656),(1296,7047228249940882546696),(1297,27649032200),(1298,3481897),(1299,216195324652470280),(1300,3375145),(1301,69822218352273219801628804),(1302,1148555359906676919),(1303,153937466695687),(1304,1819524075560099869),(1305,57732997112669319889961093),(1306,140203706245310),(1307,436886548726816776),(1308,1585320401457160201),(1309,3449113),(1310,2629913),(1311,76775497444672370961154222),(1312,4161142806),(1313,4464571480832150511656),(1314,175930383654953),(1315,117661570228358),(1316,8412679167448890220630),(1317,990878239617589388),(1318,990887036314615953),(1319,15503769763),(1320,454892702778335240),(1321,1139528365549494324),(1322,103374594950228148538884118),(1323,125909249327237),(1324,92369446740008),(1325,62870636653085369849487502),(1326,141303955308597),(1327,18790817814),(1328,27649187862),(1329,3579091736498750930966),(1330,43985162911752),(1331,7674624745369370738828),(1332,62870636653085369849487496),(1333,936844940499099788),(1334,16711868600),(1335,162730942472230),(1336,140204712845475),(1337,140754200305848),(1338,136904298913976),(1339,936844940499099784),(1340,16711950520),(1341,127008962560166),(1342,8302007728900404797638),(1343,1013430327178879174),(1344,972895730301067411),(1345,140204712927415),(1346,38387490413869084560539692),(1347,1148557009174143191),(1348,1013425378033901716),(1349,15385147566807594008612),(1350,14093884495994609393686),(1351,1071983720276615343),(1352,1612420065150943270),(1353,2924552),(1354,17114554531),(1355,9445746397715736682656),(1356,9445746394417134698656),(1357,9445746394417134690464),(1358,7748727289405614060789395989651518),(1359,15839568035),(1360,13209345994085242626116),(1361,127008760193063),(1362,544992186069606422),(1363,1612398074918617126),(1364,572025880273731646),(1365,123709958054038),(1366,13135072653769861390372),(1367,140754468946149),(1368,120960977502356),(1369,1153061708313157822),(1370,124806919266468),(1371,126457864577158),(1372,1067447680156934276),(1373,118208439771199),(1374,8523224525002509566087),(1375,767592648161374726387134816306),(1376,1860043277261791270),(1377,1335421),(1378,828762948898250902),(1379,4686017986907825815607),(1380,626473526762809314453939830934),(1381,1612349146651205670),(1382,9408852906269715611798),(1383,828762940978290711),(1384,279253416822571030),(1385,8301827554674377588872),(1386,8117310574342186369157),(1387,1612345298226036774),(1388,1612345298226176038),(1389,136904097587350),(1390,130857387729094),(1391,1720444885033402430),(1392,100066028134454),(1393,138550680191030),(1394,9445881505702812680354),(1395,126454307201126),(1396,138553901416550),(1397,140754603188429),(1398,9445881505701738938530),(1399,125355601207437),(1400,139104932864184),(1401,1603372183831986244),(1402,140202833797270),(1403,123625283092460846325055492),(1404,193520556679197),(1405,9445746397715938082976),(1406,218256749289476),(1407,139104060407987),(1408,9445746396066469306528),(1409,968371786755506323),(1410,118209647976595),(1411,1616814808764809224),(1412,10920936392636995239944),(1413,9408965499558397796542),(1414,15237452008780970213426),(1415,139100570427549),(1416,170428463505427),(1417,108313439338637),(1418,1477240606530576454),(1419,77078171589914098054824056),(1420,1148536114761842854),(1421,1396161518378606614),(1422,14093884498192559104071),(1423,1026939476390346884),(1424,549710363957796167558135783569),(1425,125359158239397),(1426,140754468380829),(1427,13208332681418425950249),(1428,125908712800453),(1429,1144034165945630846),(1430,990910679371653277),(1431,1139529467074879645),(1432,16980476129),(1433,990910679371653253),(1434,1117015317564457080),(1435,62870636594536924620849285),(1436,14094708658021262041135),(1437,1585335794821480477),(1438,779215654804922503),(1439,136351858475049),(1440,76774722469722402436710526),(1441,13023973324872827199510),(1442,53332622934057),(1443,8412706204990445977757),(1444,208915598762076),(1445,136901480063133),(1446,136349911851128),(1447,1117010915222388856),(1448,1720444884831576111),(1449,1720444882952527919),(1450,1116992224665829524),(1451,3910916925153410596868),(1452,1144014920800567422),(1453,1121514518809706644),(1454,4575283472122610548780),(1455,1013430876867543236),(1456,1639378441399271473),(1457,140204713033950),(1458,63475837468670134038831197),(1459,991273),(1460,66526292402217),(1461,140204712902846),(1462,855784546461073543),(1463,37782842978067640652087342),(1464,9298127387684947132540),(1465,1396146124343336982),(1466,15385134053259932745778),(1467,139103322087600),(1468,8302021240249378291847),(1469,9408879932815751585954),(1470,76775977064530128608919639),(1471,18790817797),(1472,544991086826258468),(1473,544994935452770340),(1474,1612345298024915023),(1475,2302073),(1476,8120352776),(1477,115465033918169381509677135),(1478,1153061707843240112),(1479,1603340847884836932),(1480,119696643221691613122904093),(1481,8194727381951365805273907997786199),(1482,175926021578769),(1483,210015244607582),(1484,210015244501051),(1485,140202833838225),(1486,8120508438),(1487,1612345298225651719),(1488,120960709066900),(1489,14094897809210108289103),(1491,1477234009393643528),(1492,108312969494662),(1493,66526963810396),(1494,51509735027116656698627264127892078596),(1495,66526963794000),(1496,18791718953),(1497,7748194937404919201578057411706924),(1498,1026940575633997924),(1499,1148555359436914878),(1500,1153060607324987597),(1501,9297974246605583335548),(1502,1265537886321950728),(1503,26391030824968),(1504,3088713),(1505,140203236311206),(1506,990910128676315293),(1507,69827108929583),(1508,968378385771675814),(1509,972895727079120967),(1510,991240),(1511,1148548761964495031),(1512,14093884496543492988990),(1515,76170591758970140002320532),(1518,140204712845474),(1519,125909249466541),(1520,1121527164602957921),(1521,932341890627543180),(1522,127008023109777),(1523,17114833116),(1524,32947139744651717431099436),(1525,33551602663459632861003820),(1527,1819512527466668073),(1528,14610393321811267543116),(1529,175930383663151),(1530,127008761110703),(1531,17114833069),(1532,981902380337037398),(1533,74959341374829862012354568),(1534,3137544),(1535,140754603163823),(1536,4665486585927598045061330173493350),(1537,53332622835720),(1538,76170591772475986719899784),(1539,140754468774075),(1540,1612345298024800335),(1541,13209454080476299665487),(1542,999917328870326343),(1544,1130507972356784167),(1545,180333127974920),(1546,1148554809681100897),(1547,17114800343),(1548,981897982156251301),(1549,8412706209390170570900),(1550,9445881514501657575622),(1551,8412697201091672653972),(1552,2941239),(1553,2555893127110045134517148888711244),(1554,1153061707238965410),(1555,1837528577726980174),(1556,14942434715138039472204),(1557,136903963369620),(1558,4685936917164583174191),(1559,999917328869679127),(1560,99515802632220),(1561,3375225),(1562,896315842521899142),(1563,8523413684433464918150),(1565,972892981387763859),(1566,1144052860663341242),(1567,69823657410009289765077124),(1568,1720444885033402462),(1569,1148556458747240655),(1570,53332622835753),(1571,129757876101284),(1572,8117490718327281189009),(1573,17114800312),(1574,129757876101316),(1575,118761685827734),(1576,13209309965288424849455),(1577,815243901531111464),(1578,1603350193599430733),(1580,130307430326404),(1581,1121527164602982497),(1585,140754468831457),(1587,7261672128610333088752618955194444),(1588,972895730301067399),(1589,1040432681274720391),(1591,3579091739248268337174),(1592,563003285842878486),(1593,572025880273862718),(1594,923346236244992154),(1595,1540278906820018231),(1597,4464575966839457521686),(1598,9408839381174900383916),(1599,115457101791187840623108118),(1600,1126026915805282482),(1601,29140413874198),(1602,120960776290437),(1603,153937466810409),(1605,140754602934447),(1606,8302034753247350751377),(1607,140203236532407),(1608,9335065933273747423377),(1609,8301967182757513920662),(1610,1153061709118496990),(1611,66525151657992),(1612,1153061707440578750),(1613,8449626707038980866180),(1614,1387164214124494853),(1615,1153061708313141438),(1616,140754602811582),(1617,139105000063133),(1619,6308945939),(1620,972895731106570390),(1622,1148557009912316094),(1624,118761350340756),(1625,34088082022438),(1626,9445881507353825247377),(1627,999917878962176135),(1628,8191327264457945694343),(1629,999917878962151559),(1630,136904097587335),(1631,7969961829221199323271),(1632,999917328870719623),(1633,16711950552),(1634,972895731106242695),(1635,71637304344289428509073540),(1636,3210102802482377187369),(1638,421967749342211454615469224477131268046852),(1641,140754199961769),(1642,139104127328388),(1643,18790662161),(1644,8191322758109539254407),(1645,8191286718314249896071),(1646,3506297),(1647,120960775782547),(1649,1396185709312139317),(1650,4685968444013859700798),(1651,7563957791726800871560),(1653,69521425955105635693084806),(1654,824256599484973119),(1655,999919528296767638),(1656,1148518522240155798),(1659,140204712960220),(1660,1648386740299874343),(1661,121504155836510),(1662,126457663250599),(1663,162730472669201),(1665,8523224525002509721750),(1667,1031448574045749397),(1668,6641535013599545688116),(1669,9408654726442077364369),(1670,140754468692125),(1671,140753327489105),(1672,887308094182588581),(1673,139104932896988),(1674,886453927976544622506294968326),(1675,1040457421293019305),(1676,99516138307731),(1678,1860038328989499447),(1679,779215655408902277),(1682,991254),(1683,1153060608667254963),(1684,100617462030484),(1685,103374594950228149008785430),(1686,1237113),(1687,828762948495548566),(1688,18790817809),(1689,188022327394323),(1690,188023401275411),(1692,14093884498193632993367),(1693,1612349146651181143),(1694,1612349146651205719),(1695,153937466810376),(1696,10846928735012546469897),(1698,38085074460002242498510924),(1699,1540287703248683030),(1701,8523251547150365376681),(1702,66526963793937),(1703,140204444541157),(1704,1148555359436914863),(1705,1148557009912447198),(1707,139103322169540),(1708,999917878961578119),(1709,1720444884026613847),(1710,314468810017979606455237853228),(1712,124809335308436),(1713,193520556818509),(1714,55617229331862682975256628),(1715,6198813155830516449320),(1716,139104932520105),(1717,549702807839382182799021940878),(1719,1477225213166403592),(1720,8412679160296561352741),(1721,1134986279256858705),(1723,262460819745340580137078677510),(1724,9445872503453373620391),(1725,1008926177124515936),(1726,32039854985043494433767428),(1727,999917878961954963),(1729,14610298741271156154444),(1730,1648378493358686257),(1731,77078245444448234050519202),(1733,990907379897245829),(1734,124830114095224165166227543),(1735,139103120875677),(1736,10920927384338698674184),(1737,130857387704455),(1738,1477237308465381417),(1739,1040453574143393927),(1740,140753327480999),(1741,1121522765952377038),(1742,3375126),(1743,10920936392637465042952),(1745,14094852773212156780599),(1746,1860038328989442086),(1747,1022421581300023446),(1748,262470492037476331143924473900),(1749,8707894651362471149736),(1750,208924121587804),(1751,4612163449471147540526),(1752,1697904892972613687),(1753,1040455772025577607),(1755,139103322169477),(1757,29058850871),(1759,8120885303),(1760,175925551816745),(1761,224857241853998),(1762,633900261816956552704962044024),(1763,119688342114800850189107244),(1764,15237582618667923464254),(1765,15053115188926749458508),(1766,454892702644117512),(1767,7305658333200229924999),(1768,140203236565190),(1769,16912310325),(1770,544992185599803414),(1771,855784546461073431),(1772,9335079443514820132892),(1773,1216014784571498502),(1774,113950704380119074673836087),(1775,15503483006),(1776,140203236565158),(1777,139105067114692),(1778,6641575533349660557364),(1782,9334935305786890158132),(1783,981897982156111924),(1785,1819512527802261548),(1786,981897982156128310),(1788,1135026966690889852),(1789,1035947774888738918),(1790,125909249400996),(1791,125909249401001),(1792,828761848916811924),(1793,125907236135081),(1795,140200551743650),(1797,886453927976544622506294968343),(1798,222108462784558),(1800,1603338098971279396),(1801,1153061706232332450),(1803,38085074460002242699837516),(1804,102266461036706),(1805,783720904035377307),(1806,8117351107838344331409),(1807,125906363785385),(1808,105015642783906),(1809,886453927976558133305177079814),(1810,76775239046120354976940086),(1812,7305698876042572267655),(1813,981897982155915292),(1814,140754603188381),(1815,1040432131384615062),(1816,10847144917140509089798),(1817,6641507992001781465140),(1818,1008906931979452512),(1821,1477231810236153864),(1822,9445746397716005118112),(1823,9335065933273747808416),(1824,140204713124047),(1825,1153060608197492942),(1826,1328620170231005260),(1827,1860056473280561207),(1829,1116993323036344440),(1830,140204713124060),(1831,1139532215585505332),(1832,136349106503689),(1833,127008761045158),(1834,2150190460838878828985154185560103),(1835,1117016417612955768),(1836,1139534415548506272),(1837,1148554259388268664),(1839,1148557009911980201),(1840,1720444885033271343),(1842,68916446482411162749247630),(1843,17114832989),(1844,1540282755714834454),(1845,9445872500154973225117),(1846,9408956494009484279928),(1849,127001042673703),(1850,75264155630643656852258966),(1851,8523413693229625057414),(1852,60150848751903525773131908),(1853,14906410421715883859997),(1854,1135007721545826428),(1855,1540300897656692758),(1857,9445746396616225038496),(1858,8523413693229625057431),(1859,1477219165248200709),(1860,7674777876553801015432),(1861,139104932913381),(1863,8523220015354763034774),(1865,1477234008789229576),(1866,1148540514217672758),(1867,16980418723),(1869,589329282504243935254789111830),(1870,127008961519655),(1871,7674566190327542120583),(1873,1040455772025315463),(1874,1153060606788083888),(1875,9335183030162929942732),(1876,1076487319165960318),(1877,1153060607593136290),(1878,139102919524548),(1879,274854728576339464524724011047),(1880,1148557009844887672),(1882,8707894651362471190696),(1883,945824577910272770929064509484),(1884,9335183031809378451618),(1885,67102135271651103980306574),(1886,479170746937438561736446243539663821660201),(1887,26391030824977),(1888,3910948459696651026436),(1889,9408843893572164190248),(1890,1139547060535492704),(1891,1333121018059104261),(1894,1139536614974202025),(1895,1130507972356915350),(1896,1148557008100360354),(1897,633900261816956547207403905144),(1898,423386197889835056),(1899,1022421581367271574),(1902,9224371956933029675195),(1903,1035907085978312785),(1906,139648446742581),(1907,124809201172684),(1908,140754468757724),(1910,55528894382121),(1911,262470492037476328394541334569),(1912,140754602811567),(1913,153943708860468),(1914,1139532215585407016),(1915,2891798),(1916,990910678431998085),(1918,837766849014022289),(1923,136349911810101),(1925,193520556818511),(1926,1603336999258103813),(1927,871548175553122928988525305935),(1932,463918595073040425),(1933,56630687752233),(1934,810733704968315012),(1935,65894242622850078675615876),(1936,8781690558432586162184),(1937,828755251309977736),(1938,8412634140247971733645),(1939,1585326998728343629),(1940,1842126185060958212),(1941,5152286701149666038394332898271368),(1942,122115601665565293843718173),(1944,17114833125),(1945,12102523333613684621382),(1947,13909998093276254232631),(1948,66498926853037389530767505)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2733144 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fbc6f9825915a1 0x3ac16882db04fe 0x136c4af8c5095a3 0x2e9678d880892bf) (w 0x26c463b84131159 0x1bfc383887d123e 0x16b2456c32b09b6 0x247c6334bd3855e)) (q (w 0xf0c1e2863f090a 0x13f4532810710f2 0x3c8c3bb4bd58656 0x6345ea805900da) (w 0x1fd415780eb0756 0xcac42284371072 0x18ba5eac4331056 0x25fa317c06700be))) (q (q (w 0x2d6640487c716b2 0xabc7914bd597aa 0x23c43678073035a 0x217c15781770eee) (w 0x9fc1178e0097b3 0x2b408e84c4845f 0x191432486390dfa 0x8bc06d81010f2a)) (q (w 0x27a208ec2af047a 0x192437e84c508b6 0x3ac06d81010f2a 0x78a117c06d0796) (w 0x164c0d389b3023a 0x23c413f8e010d9e 0xf2c036822f055e 0x16a45ac80eb17b2)))) (q (q (q (w 0x20e44158bd5109e 0x5c45e984370866 0x1fd4157817902ee 0x19d4568411d90be) (w 0x216463883c3078a 0xb74430422f81d6 0x38840bf80ed0c73 0x36c3678795139e)) (q (w 0xaac4fd827f11e2 0xcac78c880904ce 0x10cc41584370f8e 0xb745be4b598fbe) (w 0x20ac06d83ff0f2a 0x3af431c4b7d8866 0x191c324869f0dfa 0x169440480eb020e))) (q (q (w 0x18e608d80710556 0x229463883270ce9 0x8bc0758ad114ca 0x16a413389e91012) (w 0x20e442c863904fe 0x1c4219882b086e 0x2d644278b7d0fbe 0x12241938878845f)) (q (w 0x18e442b86748c73 0x22963248c710dfa 0x3ac43081071726 0xaac2d28809164a) (w 0x20ac21b883910b2 0x22940834b938866 0x218440480eb15a2 0x2e4c13f8a1704ce))))) (q (q (q (q (w 0x21645be822f0f2a 0x10cc41584371072 0x2d6442787df00e2 0x229619b8346845f) (w 0x2c142598cbd0d9d 0x25042248bd71652 0x102427785a70b2e 0x9461583e90306)) (q (w 0x250625d87df1056 0x120c3bb81470b0d 0x1bf426284c10796 0x17c45948649021a) (w 0x112408385c917ae 0x13bc1fd859700e2 0x13be22884bb0fbe 0x27c1df83251e31))) (q (q (w 0x14d45f08015109e 0x1b3c241856b0aca 0xfb41f588bb09e6 0x13bc20483df0b22) (w 0x27e07587df08a2 0x351c4278ea918b5 0x1c4083863f10fa 0x10341ef83eb063a)) (q (w 0x1f7c0c1809f080e 0x2da04fc94101d6 0xf2c4d98777012a 0xc8c4d78383147e) (w 0x824107831300e2 0xd4367818703d2 0x101c206859107da 0x72a277caef0fbe)))) (q (q (q (w 0x2894168852b1dde 0xb6c32086451516 0x22ec2448071020e 0x1144591840907be) (w 0x216404f884509de 0x3ac63887df02c6 0x2504155880910c2 0x213a04fc27904f6)) (q (w 0x292c3ca44ef9e36 0x27c2d3456b8eee 0x8241078796813f 0x27a42d3420f83d2) (w 0x1fd4117809f0b96 0x27c11785ac813f 0x27e42f87f5023a 0x20e408ec6131331))) (q (q (w 0x218204fc85f013e 0x1e5423e822f85ae 0xd477c458785aa 0x624689822e8f2f) (w 0x217c13985870f2e 0x218423e8d128f2f 0x250616a879505ae 0x4744a080ed045d)) (q (w 0x13ca076c4331056 0x3b43cb49418a6a 0x3ac64140ed90be 0x58c12d89931056) (w 0x2b4666988088f2f 0x2bbe24483c314c5 0x66c49bc937020d 0x1e5c5684b2380be)))))) (q (q (q (q (q (w 0x2b461f48b5a8f2f 0x2d6607a80fb0d9d 0xfa401a803116b5 0x3b452e879696b7) (w 0x2ca204fc85f013e 0x24cc59540ed8966 0xfa424f84991652 0x24ce2cf809e8f2f)) (q (w 0x5e43ef8b67013d 0x2a041d98d7e96fb 0x119c23e8b2b01be 0x31a2540c3ff08f2) (w 0x11a43678b2b0672 0xb7c3ca80d308f6 0x1fd41ff8a8110c2 0x2e4e16b87f49503))) (q (q (w 0x19b410a85330c3d 0x1f7c03381751376 0xe41698b670212 0x97c42c87c70d9e) (w 0x2a045c9886104ba 0x9dc01888f51012 0x3b92540c1630fea 0x18c45408bd581a6)) (q (w 0x1fd4499873d0c92 0x2202540c09f16fa 0x134426a846108da 0x11141d98b2896fb) (w 0x2f661f48c3f0856 0x2f6e28683b9084d 0xfa4204803516b1 0x9543ef4bed9502)))) (q (q (q (w 0xed41a9857500e2 0xf04241842d064a 0x119c59484c50982 0xc4c392877708a2) (w 0x30e630a8570981f 0x31461da83b90859 0x315e3bb83d31871 0x2f2e1a78bcb097d)) (q (w 0x19a40488d59016d 0x11140f4824d0472 0x314460c856308d2 0x303c5e583c11872) (w 0x26c446687250eee 0x166425d89330e76 0x114427883131962 0xd45f68bd9013e))) (q (q (w 0x2a041f48409080e 0x1e5c55540918f8e 0x2465f680911072 0x26ea11cc0711611) (w 0x1e5e02f8067017e 0xf1421d80bf1af9 0x1b3c02f80670786 0xcf41a9834f1832)) (q (w 0x21642178325066e 0xd4a584c0350626 0x2f2e1f48313181a 0x8540ce843b1c89) (w 0xed449685071832 0xf1412a85750a8a 0xc941a783c10786 0x213c1898859085e))))) (q (q (q (q (w 0x1cc448f88f50fbe 0x1f7c0bc87f50b42 0x58c5e5807100be 0xc4c392877709e2) (w 0x10c441c831d1612 0x24b604f83e90122 0x13c42ee85bf01d9 0x1f7a076c09107fa)) (q (w 0x2c2611e8255119e 0x30625e5c3b918ad 0x13c42cc8bcb095a 0x3b441c83130e4a) (w 0xc74218809f125a 0x163c06740ed8122 0x1cec4d880ec819f 0x125c25f40ed9266))) (q (q (w 0xea447586ef078a 0x71c467821703fe 0x5e45c9449780e2 0x2cac1cb84970fbe) (w 0x16dc16e879508d2 0x199c3a285d10b6a 0x23a4499873d0e66 0x2164294853310c2)) (q (w 0x2e84228840f02c6 0x10c441c80ed1502 0x41a24bc09f0122 0x34522dac05f0082) (w 0x1c9c32d85b511ca 0x141428082210a9e 0x120c5c2842f064a 0x18c448f88cd0982)))) (q (q (q (w 0x1cf4398873b0c92 0x6f40bc87f50b42 0x16d622883e902c6 0x16de51287391265) (w 0xa8c710817f056d 0x6340ca8809054e 0x1f7c03885b7038e 0x164c26c884f0b6a)) (q (w 0x1f1c24b84f3189a 0x2a045d0859902c6 0x244218883901da 0x30342804497813e) (w 0x30e426085450906 0x1cc439d891f119a 0x313426c884f0b36 0x11e41c7838509e6))) (q (q (w 0x11441f48599092e 0x20e40768a811742 0x3b604f80910862 0x20243fa8c7b0fbd) (w 0x2d6407e818302f6 0x3dc5a0449781c2 0x3b424b809e8b6b 0x220c3988932892f)) (q (w 0x144412d818d0526 0x3840bc8e250fea 0x137404880ed0846 0x30da2dbc497109e) (w 0x3f426e88cf9d46 0x108c24b884f0b6e 0x3a048c09101da 0x29f2076c47b08d2))))))) (q (q (q (q (q (q (w 0x103c0124497866e 0x1f7c0708b9c8b6f 0x24b6012818891d3 0x24ce42784db1701) (w 0x2443ef840f1259 0x1fd42c38ba0925b 0x24b401a80310b6e 0x23422c3c0910fbe)) (q (w 0x161c41c843107d2 0x2c7a2c3c09f11d2 0xaca2dbc03507d2 0x142c09881e31a32) (w 0x2c242ba80b7017a 0x1ddc192835300b2 0x4e405e41318e4a 0x7442884139816e))) (q (q (w 0x4c421782550272 0x1ddc42788dd0d9e 0x13a439284d909b6 0x1cec33387011362) (w 0xa1c2d0873d0e66 0xc4c1f4859902c6 0x15aa098c839006a 0x1cec4d882d50e4a)) (q (w 0x24cc71787f50b46 0x2024189884502c6 0xe341c18b590262 0xff41918c591072) (w 0xd442285b70862 0x74649988448263 0x30d43678bd50fe9 0x1f1c0e8842b067a)))) (q (q (q (w 0xd418983e902c6 0x2442c381310802 0x136c3414131813e 0xd45ac81308ad7) (w 0x1fd406d89ac8263 0x4c41f4840905ae 0x1a0e2368e828b6f 0x120c36780e11971)) (q (w 0x1fd4260807b1a4a 0x168439d88cd05aa 0x11f423c87951656 0x101441c803108a2) (w 0x21846ab8ead0812 0x24409883e90b6e 0x196c61345b7813e 0xd245d784c31a2a))) (q (q (w 0xf45e68c0b069a 0x213c0e884db1706 0x1cc448f873d0c92 0x21142d0873b119a) (w 0xb5c4dd86e091a3 0x1fd4058867304be 0xa1c46880e11c5e 0xc6418a8163037a)) (q (w 0x130c5d7843d00be 0x168439d88cd069a 0x27c0488587108a 0x34942db84311072) (w 0x38ba058c09f179a 0x13a221ec1770b6a 0x1fd433985850162 0x58c14388d1087a))))) (q (q (q (q (w 0x1c042188839037a 0x21142db85a10e66 0x2c604f80910b0e 0x21c221ec8e50fe9) (w 0x2f945958479071e 0x1be43bb8b090876 0xf041e183cb078a 0x21642288baf0982)) (q (w 0x1cf4333840f0b32 0x20e42d0873b119a 0x1b3c46e87768b6b 0x16d45d080d505f2) (w 0x16d62d0873d0c92 0x16241a68441175d 0x98c07183e51712 0x168439986750c46))) (q (q (w 0x19c4168853087cb 0xc6410383e50e36 0x2e0c605803d062a 0x213c0e884db12be) (w 0x216421e81770b6a 0x1a84218883902c6 0x247c39e86310c92 0x168439d88cd0e62)) (q (w 0x161c09888450b6e 0x2c4404809f0122 0x17c0738b888123 0x4c61f68c3a8163) (w 0x20ac0758b9d013d 0x173c43043e58122 0xd245c4443d8006 0x211455684ed0836)))) (q (q (q (w 0x1fd43ca817901b6 0x114421e82d705ba 0x21f4399870102c6 0xc430859f0e62) (w 0x1fd220dc7df01d6 0x2a2c16b884502f2 0xd2469f443d82c6 0x110639e86491b62)) (q (w 0x188c32a8d350009 0xbac6f9862b0162 0x1cf434883190882 0x38c2220c73110fa) (w 0xa4c07782eb0fb2 0x13f42c285830522 0x211442c81d109d2 0x5e4422852d0882))) (q (q (w 0x1cf4348816310b2 0x3ac398887d0e02 0x1f7c20d843d05a2 0x21842cf873307ca) (w 0x27c048882b0006 0xc43082d70fea 0x3be04f80911056 0xaa43e380d511b1)) (q (w 0x5c40bb87f51a52 0x21843ef82d70fea 0x19244df882b0006 0x27c048859f0e7a) (w 0x375a048c0ef1012 0xdd418d409f831a 0x7460b3856a81df 0x13321f2c49919dd)))))) (q (q (q (q (q (w 0x13da20dc3cf0c26 0x12b4594443d89ba 0x15ae23484068883 0x161e1f680d5080d) (w 0x16d626e866315b9 0x2e322dbc4a30cd1 0x167c3f845cf8c16 0x19ce37a891b0cc7)) (q (w 0x1b865228c290ce1 0x1f661b0836b0901 0x37ba438c45b0989 0x234622283af070a) (w 0x1072449c8930985 0x3ac43e8da51546 0xf5c1e88dee91b3 0x1a8e35187f287a3))) (q (q (w 0x1c1a46ec3010fc1 0x18a43f548e9919a 0x24b650b87f29237 0x183447384511689) (w 0x1f2435187f50916 0x1f82499c7f30386 0x24cc15680451236 0x1a8c3fa87f3125a)) (q (w 0x1a8c38a87e48d47 0x192417c46a38fe6 0xd5c496c6bb1237 0x158a499c3cb00da) (w 0xf64752456397c6 0xf2c50782f8935b 0x283e07e8d02937f 0x30fc07d80f512b1)))) (q (q (q (w 0x29f600480de92b3 0x25b2540c0fd0fc1 0x1f924b6c6910e1e 0xf546f74a8b8866) (w 0x1e6c3f94aa3879e 0x31a2351c6a30fce 0x2acc5f04aad867a 0x1d6c4b687569613)) (q (w 0x43c6f7496d8bd2 0x1a5e24586969683 0x143428780551335 0x24e649c8dee9337) (w 0x32c214844b0b2d 0x3342cb40cb818e 0x101c204844917b2 0x32e26e83e90196))) (q (q (w 0x33659485351899 0x12b408a80cf089d 0xfa420083fd1652 0x102c069877e819f) (w 0x1d142e8845108b6 0x14a42cf85b30e66 0x4566f684f30fe6 0x38ca224c9e10abd)) (q (w 0xf945bc8407190a 0xfa424b893908c2 0x157e00580ca8897 0x454067c0f5019d) (w 0x13f427084310fce 0xfa422487f5114a 0x37fc36e89db0df6 0x45249cc79d09ba))))) (q (q (q (q (w 0x112c06587e71652 0x229427e84e11272 0x1bec1f484490fea 0x13746ff86dd13b6) (w 0x33c2af41158f3a 0x14d427b8def019f 0x13743ce8dab030a 0x2e0058115114a)) (q (w 0x14dc27980cf1651 0x229426e879d0016 0x71c4ef83528017 0x1cf439d86671362) (w 0x63419280710b46 0x13843fa8de51ba2 0x102a067c4dd09fa 0x261c0c284510062))) (q (q (w 0x13dc3f985290a6e 0x13f42708ded189a 0x2ce4336444989ba 0x1f8417886af03fa) (w 0x151419a81c9038e 0x14341cc818d0366 0x1c41a9836d14f6 0xc8437d8039067a)) (q (w 0x22ac4d884490626 0x1cec34886670e8a 0x168c39e87330e62 0x13f41f4840f0fda) (w 0x1f24067800b09ba 0x3d437d400b822a 0xc944dc842c819f 0x1cec32489b106a6)))) (q (q (q (w 0x1c418985a30e7a 0x7f607e842e822b 0x16c462883fd0bb9 0xbb463f85e901c2) (w 0x15141da81fd0fc2 0x1d8c12a83d30aea 0x22ac4d887f50e4a 0x168c398873b1e62)) (q (w 0xc4c1f488e30fce 0x17c4dd43358966 0xf045d7444980ce 0x291a225c7e708a2) (w 0x4f22afcdd1124a 0x118455146af812a 0x11843f3444b8896 0x237607588dc9273))) (q (q (w 0x24e63f389391545 0x1a8c4efc469101d 0x2e0622587f113c3 0x109a5c1c0630211) (w 0x1bf25c6c43307d2 0x11442628b939b76 0xeb45c687e50782 0x24e45c088d11bde)) (q (w 0x2e0622587f1070a 0x2e047798cd30fc1 0xf0426286fd0c92 0x112c3f8893908a2) (w 0x1bf43248ef29703 0x107c2e84b9d898a 0x15f426d871b05b6 0x17c033862f0c46)))))))) (q (q (q (q (q (q (q (w 0x1bcc3a2894f069e 0x21f469a86f511f2 0x1fac3f184c50de2 0x1a8c49c8b9d037a) (w 0xf04228844b0fe2 0x107c6c689e2883f 0x131437887e1173a 0x1fc449c83c108a2)) (q (w 0x1f2220fcb810896 0x25ec4ca49e38f56 0xf0430387f50916 0x1fc4351893908a2) (w 0x107e20f8b810896 0x37ba49cc3ad1719 0xe14468893913c2 0x107c3f2844b0fe2))) (q (q (w 0xdac24c8d9a870b 0x10e0218718883f 0x37ba225c4ab1929 0x1fd2255c4ad0966) (w 0x12c45b14719896a 0x15342f548d18aae 0x179c1d1834e8a9b 0x13322f3c48d0786)) (q (w 0x51c59049399546 0x12341e184be92f7 0x81c10184ec932b 0x13b62cd87330e02) (w 0x1b724f0c075166d 0xe1426846dd89ba 0xcf421544d589aa 0x8f46cf87c89643)))) (q (q (q (w 0x3a7c05c805900e6 0xe0c06f8095028e 0x10142038763071a 0x10b424184ab0d66) (w 0xfa4004801101f6 0x199c4668c690fc2 0x2cde2d1873d0e76 0xa8a19ac8b10669)) (q (w 0x279a458c26f01ee 0x122c2a38863099e 0x2d8e23d880e899f 0x10a4192848312a1) (w 0x14b472a4b818856 0x2e3c62a82d10a0a 0x1bcc3788701123e 0x914435452d89b6))) (q (q (w 0x2e7623785da90d7 0x3ec0a38cbf1d3d 0x34c19186fb071a 0x11446428c2b080a) (w 0x13043b1877f0782 0xfa43598b3b0986 0x2f2e3f384830d46 0x25e43f087ab1de5)) (q (w 0x1bf437886491156 0x264c30986a31796 0x3646844bcb8906 0x13a44e2816c97ab) (w 0x19b438088f90c9e 0x152437986f505a2 0x222445e84c1040e 0x55a37ac4db0b66))))) (q (q (q (q (w 0x30143f087630a5a 0xbc37a848701fa 0xe5c58f801d0056 0x1a8c2e587ed1bde) (w 0x1fa44c986130fce 0x10241898cb1064a 0x14b61f4840708a2 0x1fac296836b1b35)) (q (w 0x14b65e58adb171a 0x3c7464287d91b35 0x32f456d852d17aa 0x1a8c2e583e91796) (w 0xc32296c9930c26 0x2e3465e8adb018e 0x1c44f187e08deb 0x1924455810911b6))) (q (q (w 0x16cc26086fd0de2 0x2f543ec48898d46 0x22242418cbd1b36 0x184c3f386a30b96) (w 0xc324f1c4511326 0x2e3465e8adb01ea 0x102419084ab0f3a 0x14b41f489e31962)) (q (w 0x1bd418e84aa93c7 0x278c6428c2b080a 0x14b61f4879d0a5a 0xfa44f1c0fb1641) (w 0x1dfc22d88889797 0x1f9c3518bcb17aa 0x120c29689930c26 0x32f45ea880e9113)))) (q (q (q (w 0x37ba444c6a31112 0x1a8c5c6833713be 0x222465884070956 0x1fc2296c3e90a5a) (w 0x2226241852d19f6 0x1f9c24f846d1bdd 0x33a444c4451112 0x44c58140cf81f6)) (q (w 0x222644488f68227 0x13843f983351c9d 0x178412a89a0866b 0xcd44c385290b96) (w 0x45439287c90ec6 0x1144189852d0fe2 0x203a08ac7e7070a 0x1b842604335828e))) (q (q (w 0x9540fc87c90572 0x399405e822d04a6 0x1d8c015802f066a 0x1e743f687250646) (w 0x261c103852b0626 0x13b45ae422d8fd2 0xf145f287eb171e 0x393c3bf8baf0d26)) (q (w 0x1d8c11687f308fa 0x4543f48725132a 0x1cf43508451070a 0x26c439987450e02) (w 0x1f9c2ce873b119a 0xc4c29687f11112 0x3aba08ac3e9080e 0x31cc148829504c2)))))) (q (q (q (q (q (w 0x5464bc848702a2 0x4561f481150811 0x11c41f487371261 0x4561f48407022a) (w 0x4520a8c1511501 0x54208ac3e91962 0x1cf434887ed01c2 0x10a42cd87311156)) (q (w 0x23342608ba30906 0x1cc439d82e11156 0x1fcc3bf85b30b36 0x11b423c847b0fce) (w 0x14b43f883e908a2 0x2e645b7415186e6 0x16cc2f58c41044a 0x51c0258e9e845b))) (q (q (w 0x2f5459087eb166e 0x45429687f107d2 0x9544f8813885c3 0x445b386690f92) (w 0x1c943b182e101be 0x1cf439d86491362 0xc4c1c1838d0b36 0x1e743f38405190a)) (q (w 0x45429687f107d2 0x16da170c15106c2 0x1e7401980df0022 0x454202811b06c2) (w 0xce1f482e102a2 0xbe43b183d103d9 0xb842cd873d0c92 0x1fc4019877f06ca)))) (q (q (q (w 0x34943f840338a5a 0xcc070852d022b 0x54623489ec8067 0x279a170c01114f9) (w 0x3844a5433595fa 0x12ac29687f11a4a 0x386c09e40338066 0x3ec04a8b3d1c52)) (q (w 0x1cbc5d043d1828e 0x13b65ea80330f3a 0x2eba1e8c79d07a2 0x1c943b183d108a2) (w 0xd3c192835700b2 0x1cec4d8836d0f92 0x1fc421887e70b46 0xcd2296c0330866))) (q (q (w 0x1a4c6928af90d0e 0x7f43f0852d0efe 0xd5c1a78067064a 0x23344d883e90fda) (w 0x10cc3f885a30e76 0xd5e01984310fce 0x924296c1ab03bd 0xcdc6f78927022e)) (q (w 0x37c0188e230fd6 0x2fc3f081fd1742 0x1d8c57e87f30636 0x116c32b86a71376) (w 0x1b4033834908a2 0x1f2401d8bf100b2 0x2be40848baf0986 0x1fb408d8b671a4a))))) (q (q (q (q (w 0x1cf432483e90f3a 0x1cec4668731123e 0x1f9c21987f10b46 0xd5c18980330862) (w 0x49e23481268063 0x2d41c283ad07a1 0x1640938def0136 0x1dfc0368763028e)) (q (w 0xce41e842498062 0x4f408581230df6 0x33c0a380590136 0x48e03687630102) (w 0x48c6f784691741 0x1dfc1ab83130492 0x2d0409e41238062 0xf4407d80950672))) (q (q (w 0x51c09183ff17aa 0xcc02c806d0ec6 0x192408480310efe 0x10cc3f885a30e7a) (w 0x10cc3f888670066 0x16405a40318066 0x38406781050102 0x29ac34240cf828e)) (q (w 0x1bec04089c9020b 0x10bc085810d0672 0x1e7404d80cf027a 0x168c39e864907d2) (w 0x51c01984330fe2 0x51c067813c8247 0x7e40428126819f 0x33c04a809917aa)))) (q (q (q (w 0x37bc08781510b8e 0xfa43ce81470246 0x1fc42d1873d0c92 0xf2c3b183c10866) (w 0xcc21887e70062 0xd0c016852c819f 0x2ec04a809b0df6 0x3a3a016c255017a)) (q (w 0xd0c091c1ab1a3e 0x1e7404a809b0df6 0x20545a983088493 0x47c25e82d912ba) (w 0x7f412480b700fa 0x2bf405f80c10fc2 0x16403382551376 0x19d43e480e10076))) (q (q (w 0x2d9c692810913ce 0x1fb4067877f0d26 0x192c32486a107d2 0x233439888ab0e7a) (w 0x10cc3f885a30e76 0x1d8c1e183c50782 0x10c43f380310796 0x2fc45c840318066)) (q (w 0x10cc5e687f08183 0x2fc422480cf8066 0xcc21887e70fda 0x19ca08fc03106e6) (w 0x2e4418dc0330866 0x33c3f6811f0892 0x47e01984310fce 0xdcc3f6831b0181))))))) (q (q (q (q (q (q (w 0xcc21887e70062 0xd0c1708ba08693 0x10cc3f8800b063a 0x1fa4450847906c2) (w 0x46c01987eb1c46 0x48c37d400b864a 0x1f840fe800b067a 0x1cc407080e3123e)) (q (w 0xd2432b85a31a4a 0x33c02f811f017e 0xfa43ce8b670f92 0xc401984330fe2) (w 0xf6408280b88017 0x3ec04a813d021a 0x13b40a380870f3a 0xc4005877f08f6))) (q (q (w 0x1d8c03680ce8017 0x19d4796400b8016 0x248c48e8aa90dc6 0xc62d187311156) (w 0x19d416d895d0dc5 0x168c39888ab1766 0xdcc1e1803105de 0x1f9c00584830956)) (q (w 0xcc21987f10862 0x3ce41ca40318fda 0x51c043853914d6 0x1a4c229877f0fe6) (w 0x1d8c01884510f3a 0x12ac241831b0d66 0x10c43f383c10016 0x10c43f384c10066)))) (q (q (q (w 0x2c18d84830066 0x2c241831b0986 0x2e01984310fce 0x1c62018c3211741) (w 0x180c57540338016 0x1fcc00587f5019f 0x321437a8c2a820b 0x24e208fc3e90866)) (q (w 0x2c3fa84310c16 0x2da091c03308a2 0x10bc1ec8087009e 0x38402c876304aa) (w 0x34945e682f90f92 0x116c3bf8bd516ce 0x1f9c2d1873d0c92 0x4141f483650246))) (q (q (w 0x1144019811f0fe2 0x9543e4431b8f3a 0x12c02789c5016e 0x1d8c1f48cc1064a) (w 0xd4a027c0330e4a 0xd262248107185e 0x279c02786fb017e 0xc7c1c683830d0e)) (q (w 0x233418d8ba10626 0x1cf439d86491362 0x48c3f384530b46 0xd941b983e90fda) (w 0x1144019811f0fe2 0x37ba027c1050f3a 0x1fd4082c33911aa 0xfa4660804f0016))))) (q (q (q (q (w 0x51c4f0431b8066 0xd3c3e483c104aa 0x37ba1abc325138a 0x95446a814717c6) (w 0x10bc0708a5f0f92 0xbc392876306ae 0xfa45d083130646 0x1924027800b0fea)) (q (w 0x168c39d89b10e7a 0x1144019811f0fe2 0xc6c5ea84e10f3a 0xd244f3431b8fce) (w 0x1bec18980bf0d0e 0x1fb45ea80311742 0x26c439e864907d2 0x1fc42d1873b119a))) (q (q (w 0x1e742288033023e 0xd5e4768d868693 0xd2407d8105085d 0x115c229831b0fd2) (w 0x1fcc02783e90fce 0x1fd4228803317ce 0x112c38941058016 0x48c3058cb70b86)) (q (w 0x1fd41f481050862 0x13e019804f0016 0x1fca082c0fb19b1 0x1fd43f3845b17ce) (w 0x13c3bf84510016 0x114408f8114809f 0x2b3407080330f3a 0x10c41f4800b0fea)))) (q (q (q (w 0x1d1c3fa4033809e 0x456219800b009f 0x140a091c4210bfd 0x122c4d2431b8732) (w 0x42400f88f48693 0x144c16482a6803f 0x319a164c1ab111e 0x89412b438589fa)) (q (w 0x356c439854d1732 0x24321ccc5b3091e 0xf461578be10b26 0xc641f08b9f099d) (w 0x31542748863083a 0x1d5c38086d50e1e 0xcac26d848b0eaa 0xc64743442183a6))) (q (q (w 0x315402083e1099e 0x2b644318d3d083a 0x1c04245832b0842 0x1c3c47c86d50eaa) (w 0x382a210c4db0eae 0x21f420e84170b06 0xecc585444b923e 0x20c1ca44ab948e)) (q (w 0xfcc4a14083863e 0x9fc14d862687e7 0x8dc15344cf84ce 0x291a11bc1b1151e) (w 0x143c15383b501ee 0x165c16280110a22 0x13a626e826707da 0xb1c27480d5099d)))))) (q (q (q (q (q (w 0xa0a267c4dd07da 0x7e40bf84e981aa 0x133c00b82670362 0x7e413d8dfc89db) (w 0x99c06382370546 0x137427684cf002e 0x140e0bf828289db 0x140c0fc80f3046d)) (q (w 0x99c00b84cf09da 0x1f0c0ad81c4846f 0x2ca44a08014899f 0xa9c162859707d6) (w 0x99c2858a4700a6 0x13745fa8bdf03f2 0x1862276c5530d86 0x205c2d0873d0cce))) (q (q (w 0x6340b181830d8e 0x295c18545038366 0x269c281450b89ee 0x6cc2858d170aca) (w 0x137411b84ed0a22 0x142c5d484f30d86 0x137427685110366 0x142a276c6c3046e)) (q (w 0x14340d9830d0306 0x1b0c11b84dd0a1e 0x55440b44ed89da 0x15940c68071134e) (w 0xc342798a7b0a1a 0x5e40c18ba90d8e 0x137411b850b02c6 0x140e0388c9682ab)))) (q (q (q (w 0x1efc281865f0d8d 0x159c1928313134e 0x293c27b850f0aca 0x340ad815d153e) (w 0x55626e823702aa 0x55411bc33d1b65 0x15020aac4dd09da 0x2ca427944ed82fe)) (q (w 0x140c663843c8a07 0xa92285c4dd1652 0x24022a0c2a71226 0xd9425c456784da) (w 0x28bc4dd45b786c2 0x1dc4205461996fe 0x1b42313c7f51b16 0x3400b800314e2))) (q (q (w 0x33e4459464b8026 0x2b0c3e1465f95ae 0x214c261464b8c96 0xa4a334cd630982) (w 0x141a339c2911c62 0x22d412b4685833a 0xde458a42579b0a 0x1ccc3a2880b130e)) (q (w 0x1b862cd873b1362 0x1c4e230846d0ea5 0x200a38cc10d0281 0x36c5ea472f8946) (w 0x44e13881128e6f 0x2de2138c0dd1299 0xfac0a8477187de 0x200e74b8a1482a3))))) (q (q (q (q (w 0xef2429c601134d 0xcdc5ed43bd896e 0x222628d8bea90cf 0x28fa450c1471381) (w 0xc9c57748ed8716 0x23de1228ebe91eb 0x1b8a480c2451411 0x36c0fa437786ee)) (q (w 0x1b8e0738b2283eb 0x2482317c0710c5d 0x2e5c11649139692 0x21ee43d812e845b) (w 0x2486075825b1d35 0x15d428782290e69 0x182c2e1849a924f 0x152428d88fc8937))) (q (q (w 0x24e64888ae49263 0x2dea325c64b1221 0x24bc4cb49438952 0x2674114850e925f) (w 0x123c2a6494b8b16 0x25366e5872706be 0x265e1ea83cf1769 0xe524d0c4490211)) (q (w 0x20ba4d2c08d0a7a 0x10f44e0c81d1e36 0x60c19080dd15a2 0x5419d83468307) (w 0x18221a3c4dd1282 0x25b2304c471086e 0x128465b496d85da 0x27860698cde93bf)))) (q (q (q (w 0x98c13082db060d 0x1cb41e78dfa84c7 0x212c21b860f1772 0x183c26b88210006) (w 0xc425843708ee 0x39ac25183079042 0x10c418344d78c22 0xe8458e430789ae)) (q (w 0xa4413182948743 0xe6c620426385da 0x37fc0fc44d7873a 0x243e76b890f13db) (w 0x27b62c9826d13d9 0x243e150826d121d 0x29ac1298e071ad5 0xc3ee49f18172))) (q (q (w 0x87411285069413 0xd540778352843b 0x14146088a2c81df 0x127457d4a158a8a) (w 0x28fe3978806893b 0x2662527c06d0ee9 0x288a53dc4bb07ba 0xbb407580711a3a)) (q (w 0x29f63a388609447 0x113a30bc61701dd 0x39f2227c10f08ca 0x6ac365446580ea) (w 0x192437e83488d97 0x1c0c6664a818c7e 0x24fe122893e951f 0x2bae30385511611))))))))) (q (q (q (q (q (q (q (q (w 0x12be2e184af0bf5 0x1072577c2ab0b59 0x21f46e48ac1159e 0x30cc567c32b0916) (w 0x2c0e13382a295f7 0x188c584c0e31a49 0x19245bf86a11cf6 0x91a585c5a30e7a)) (q (w 0x188c33b8bcd00c6 0x25ac45a895d0c42 0x39c07186a10d22 0x349439e82cf05b2) (w 0x7c76040638b46 0x39c5858062962b 0x1c9c6c240639a4a 0x6dc5e8819f0cb6))) (q (q (w 0x67e17182bf057a 0x31cc1688bd104ad 0x22ac39e86910b66 0x7fc17685a30e62) (w 0x7fc39888ab033e 0x22d469280e7162a 0x1a4458886a112d6 0x168c39e864905da)) (q (w 0x11f45e2419f80c6 0xaf65b387f084af 0xcc15e868915b5 0x19408442bf81c2) (w 0xe4c2a140658206 0x122c73043938422 0x7360e68726963b 0x28b2208c5830821)))) (q (q (q (w 0x21fc2e887e10b62 0xd541a7802106fe 0x1c843358457078a 0x122424187ed0e3e) (w 0xdfe24587f5090a 0x2b5a43fceb50ae5 0x37fc39887e9123e 0x6343f882b70b36)) (q (w 0x267476786071192 0x28b42fe858b0b1e 0x1e7463b87e10602 0xcac24587f50906) (w 0x2c8e6a380e1042a 0x1fa415389ed0f91 0x141c69e818d0322 0x1e7410a8b230a8a))) (q (q (w 0x27b415b4b238656 0x6343f482a7118e 0x15142ac85071a7a 0x38448f85990f3a) (w 0x31dc3f083011a8e 0x166c398887d0656 0x3b3a463c48b0fea 0xdfc516854f104a)) (q (w 0x3841808b23118e 0x1d1463b8d470fc2 0x1cec4d8891f0e66 0x1fcc2cd873110fa) (w 0x120c195840f14a6 0xdfe24587f50912 0x19ac22483c506a9 0xdfc208871f0e42))))) (q (q (q (q (w 0x1fb42458489090a 0x1cec4d8891f0656 0x166c398887d1a6a 0x195c5b3844a86ff) (w 0x3ac18d83c513ce 0x218c20e83e10986 0x21f448f88cd06fe 0x1fb42cd87310e76)) (q (w 0x22ac116437f8656 0x1b842a3859b0e62 0xf842078a530fe6 0x10462c1832b0a02) (w 0x19ac2248d6f06a9 0x20962a7871f0e42 0x19546a08ddd0b41 0x26dc010805f0c36))) (q (q (w 0x20941ce8aa106aa 0x1fb420887f50c16 0x8841f183e10fce 0x160c19585050a02) (w 0x10460a4880e8043 0x2b3230dc6831139 0xfa421887f51372 0x3ca44a6489d8016)) (q (w 0x2e9a463c7ed0dc2 0x4743f349b9864e 0x312c3fa87790916 0x6f415887e10d46) (w 0x2c8e2458778959b 0x2cde441887d1a55 0x1c1259ec31f0819 0x94c77e4b418eb6)))) (q (q (q (w 0x1a8c208861a9693 0x1a8a30dc4370c26 0x10dc30d84d50822 0x1bd458f44118c26) (w 0xf2c4a744d587d2 0x1f84591804e8c37 0x1f9420887e70d46 0x2dd237ac7ab022a)) (q (w 0x1bcc1d188890582 0x261416882ef01ca 0xb6c4b988bb0982 0xe8e24585b3117a) (w 0x291416d8b8b1765 0x1bc4350887d1156 0xb4447546f38dfa 0x122c78784c29177))) (q (q (w 0x2dd646f8a4496a7 0x19d440a88bb10e6 0xe8c22986f316a6 0x222c56682870fda) (w 0x1f9c2d982db0916 0x2c72566c6a30822 0x26ea46fca4511be 0x28bc168866d16fe)) (q (w 0xf8c46f88bb1502 0x222c16d8acd07c2 0x1f943f685b30916 0x1f9c08a86f50f92) (w 0x13e02786a30822 0x122c4a883c516dd 0x1fb45bcc96307c2 0x21cc174887d11be)))))) (q (q (q (q (q (w 0x151462d87eb143a 0x16cc3f2848b1882 0x1fa43a387f51156 0x45437a87c9009e) (w 0x1f8c20887e70d46 0x22ac620854518b6 0x1fa43a387f50916 0x10443f386a3009e)) (q (w 0x1c447981150fca 0x21fa027c6f50f92 0x2bb42fb85370b16 0x1bd62ab84b71de2) (w 0x39d243fc3c11321 0xd7c03287c91d0a 0x192446684c30786 0x1d6c3ac845308ae))) (q (q (w 0x2f842a28d39117a 0x16cc591848b0fc2 0x1e743f286ad0fea 0x10443f386a30fda) (w 0x2bcc0ee4065822a 0x1b543fb82550632 0xf2c3ab89e70ec6 0x21cc638888b0dfe)) (q (w 0x16cc2458d8d0ba6 0x3843fa82e511ea 0x6ac73a86071a96 0x1fb43ce8cd3055a) (w 0x1f9435184110fce 0xf0c19389508ba7 0xf84579c8bb0fef 0x2b3446f82db1116)))) (q (q (q (w 0x1a8c3f685b30916 0x2b3603884110fce 0x2374488887f1125 0x30542a88aeb0906) (w 0x1f2456687f50c0e 0x10443f3879d0ba6 0x1cfa2e9c7e50fd2 0x3b5468e823d0de2)) (q (w 0x1544575848305ca 0x1fd439fc607182a 0x1f942e987e11646 0x10cc20887e70d46) (w 0x1942c984d909ba 0xca435a4065809e 0x247c1c245d38786 0xf8c45646b58d62))) (q (q (w 0x104c02f844909c6 0x279c35a8d9506a6 0x1f9c2e984db0fda 0x14ac293487f8822) (w 0xf844c24527878a 0x194c43f48ad890a 0x1fb42e9852706be 0x1f9c35188ad09b6)) (q (w 0x18bc37845d38822 0xf0c26080eb129e 0x21fe26d848911ea 0x1b5e36b87110709) (w 0x1b5c69a84491401 0x21fc1af89e70a46 0x22b42e983150632 0x10443f386a30fda))))) (q (q (q (q (w 0xcb425e8a648e23 0x261629186250892 0x279c4c286d71a69 0x114c3f6845706be) (w 0x1a8c20887e70e22 0x1b5c35a84128daf 0x1a8c388845708a6 0x1ba235ac4110fce)) (q (w 0x23d41e180eb1346 0x1f943f186b50912 0x136c20887e7022a 0x1ad603287eb0fd2) (w 0x1b5e07080eb1ac9 0x261624584210459 0x1fb443f88ad0ba6 0x10443f384db0a4e))) (q (q (w 0xb6c75b45d38d46 0x1ad42d9848b0842 0x149c2e9842188a6 0x10443f386a30fda) (w 0x1f943f187e909b6 0x149e03287eb022a 0x10822e9c9eb1371 0x1fac35187e70fda)) (q (w 0x104408a87e500ca 0x10863f48527062a 0x21fc45689850e21 0x1f9c35187ed0842) (w 0x4543f287e30822 0x149c18a80650fd6 0x195422541158fd2 0x25042c589fc8843)))) (q (q (q (w 0x297c5948def0c7e 0xc043e486f5095e 0x149e303879d19a6 0x120c0eb8d0f14c5) (w 0x380c29a8ae509f6 0x32842578b291bde 0x312c20887e70f3a 0x235459441d78c0e)) (q (w 0x380c2b98557101e 0xbec7038e190a6e 0x1e7429382b103ae 0x75e3038c4b0d46) (w 0x15140c68b071a75 0x13640b185f919e2 0x1c427d858b0b26 0x37bc3e485351282))) (q (q (w 0x32842578cd31652 0x38407588dd0fc2 0x2de20ebc60703ae 0x28a443e8dc905d2) (w 0x1c446f89510786 0x122c35187ed0f92 0x1dfa17dc4110fce 0x6a422d86fb0146)) (q (w 0xb94151832112e6 0x25fc48789ed1c06 0x10443f3879d1a5e 0x149e15686a30b66) (w 0x5ec3b1825512c9 0x3cc53186fb0796 0x122c29380e101f2 0xbec15684110fce))))))) (q (q (q (q (q (q (w 0x1fd42d989570fc2 0x1f9c35187e303ae 0x45403287eb0822 0xb4416d8a8480cb) (w 0x13c0328a8a822b 0x358c229822c809f 0x22ac4668ba30982 0x16cc2cf87310e76)) (q (w 0x1143f980658916 0x75e3fa804f0fe2 0xa9a17dc9b70f91 0x38417d81ab111e) (w 0x135c1728545083a 0x26c44398c410742 0x1cc439d887d1156 0x167c24880450fe6))) (q (q (w 0x198a17dc04f0fe2 0x5444074411809e 0x205433a83731bde 0x356c2f481fb0906) (w 0x15142a981f91882 0x164c136888f1ca6 0x16cc3f6879d0b1e 0x1cc445581ab05f6)) (q (w 0x54602287f30822 0x17a4172869b1ced 0x6ac207850f0a8a 0x5b41be84ea8a4f) (w 0x193c295801d0ba2 0x19b46ae80f30df6 0xba417782a70d36 0x16cc16d87ed05ca)))) (q (q (q (w 0x14b402c88c689d7 0xbec27e801d02e6 0x1cc4455873d0c92 0x1fc402287f30822) (w 0x35f2296c251009e 0x1fb401c86e10826 0x1143f9804f0fe2 0xb22fcc3250fd2)) (q (w 0x102c296887b0056 0x28c39b8aa30df6 0x17e44078149089e 0x151448583251a66) (w 0x164426c84eb0bd2 0x6ac0de85270b16 0x1cec4d8887d0e02 0x271c247848302a2))) (q (q (w 0x1ccc3a287e905b6 0x104439888ab05f6 0x1143f985b309fa 0xb426e8526805b) (w 0x104439888ab0b66 0xb60a880450fe6 0x299a0a8c04f0579 0x5443e442bd810a)) (q (w 0xb63f3802d02a3 0x1fcc01684711019 0x1fd40eb87e7008a 0x75e00587e4805b) (w 0x19a2016c7f5005a 0x2e6458e873b119a 0x122c2cf87311156 0xc0416485fe85f7))))) (q (q (q (q (w 0xb440c85510b16 0xafc52f402d82a2 0x2e1c038889d0fce 0x1bea15fc04f0fe2) (w 0xb6c6ae42c9812a 0x17a417787e30dc2 0x1f943f681b71882 0x2c52987f30b66)) (q (w 0x1cc4455804f0fe2 0x21ca227c02d0822 0x84431448f9262 0x1b8447e804f0fe2) (w 0x1fcc25d87ed0fc6 0x1f9402787f114a6 0xb43f585490016 0x247c4d8844f0043))) (q (q (w 0x1044398873b10fa 0x1fcc03287e4889f 0x1fc4032c00b14a6 0x113c3f344eb809e) (w 0xdfc3f2444f89d6 0x1cec46684c10066 0x149e02787f10b46 0x28c0a382490285)) (q (w 0x1fcc15f880f0f92 0xc0407e81fd16d6 0x149c241844f0fea 0x1f9401981570ec6) (w 0x1fac2d1873b119a 0x1f9c02787f1005a 0x2f9c4688e4e8493 0x1f9c1bf8248857f)))) (q (q (q (w 0xb43f5804f0fe2 0x1b45cd87628493 0x1fb470b831b06aa 0x92425d844f0fea) (w 0x1144398891f10fa 0xcc3f2832b1016 0x1fc42d1873b1362 0xdfe01687eb009e)) (q (w 0xc943f185f30fc9 0x85c10d85068a4f 0x136c5c2865e8a5b 0x14841cd8d448bf3) (w 0x1cec4d8852f1e66 0xea439385f90e3a 0x1cc448f82d105b6 0x1ccc3a289130d4e))) (q (q (w 0xea437783590b46 0xb6c16884bb0fda 0x24721acc04f0fe2 0x1cc448f821d0a5a) (w 0x1fc41ac821d8b46 0x1fac49587f3009e 0x924241852706fe 0xd66016844f0fea)) (q (w 0x34ea1bfc72f0491 0x160c07088dd142a 0x1fac1958863154a 0x17e602787f1005a) (w 0x1fd2331ca150a01 0x1f941ac844f0bf2 0x167c398891f10fa 0x12a402787f106fe)))))) (q (q (q (q (q (w 0x926124844f0fea 0x1f941ef80e11ba9 0x9241f4802d0fd6 0x31ca1acc04f0fe2) (w 0x1b5c1ba82e5091e 0xadc4db8d950542 0x26c445585950f92 0x351c3f183590e76)) (q (w 0x167c398887d07be 0x1fcc01687eb0fca 0x1fc412483e914a6 0x846394375809e) (w 0xa9c67882e50fea 0x1cec4d8891f0b2a 0x167c398887d06b2 0x13c3f88a530fe6))) (q (q (w 0x1fa2010c24907d2 0x6a456c86fb1292 0x247c1ba8021031a 0xb43f5859f0e62) (w 0xfa43f283ed0b22 0x8602787f10492 0x33c4516818d1521 0x13ac43187f50906)) (q (w 0x1cc4070887d123e 0x1fac2cd832b1baa 0xf7c2ca858d005a 0x1f9c12483e90fca) (w 0x8602787f10042 0x115c25f83790ba1 0x9262298946805b 0x13c3f880650fcd)))) (q (q (q (w 0x846df87e080cb 0x7e21acc04f0fe2 0xcc5d5437594d2 0x1f9402787f10fce) (w 0xafc3fa437f86b2 0xafe1ac87e500ca 0x113e21d8b631bdd 0x20c4f889d70591)) (q (w 0x1e742278def010e 0x10ec24180650fea 0x203c0a385210a52 0x155c2ba42c986fe) (w 0x1be429085290592 0xf141e5876304aa 0x1943fa81510fda 0xdfc5d7839b0782))) (q (q (w 0x1d1401982bf0fe6 0xd643f285a30e66 0x19602787f10fce 0x294a15fc2111571) (w 0x19402787f1150e 0x128429388b28593 0x2bb21acc7eb00ca 0x194250860b0f3a)) (q (w 0x79402481ba86ff 0x126128817503ba 0xdfc02483590fd1 0x544010804f0566) (w 0x1cc448f85590a8a 0x12ec18b40498822 0x26c439887eb00ca 0x1f943f0859f0e76))))) (q (q (q (q (w 0x6ee02787f10042 0x6ea024c5e10092 0xcc2e841bb8bc2 0x2a8c3a285770a52) (w 0x17142e187331c32 0x12842fb859f0b62 0x12416487f30376 0x1fc4032879d0c16)) (q (w 0x172019c151009e 0x31cc39e8db10d22 0x294c07587f30b3e 0x1f8402787f10fca) (w 0x1fd4176800b0042 0x843f087eb0066 0xbb441981d68017 0x13c3f880210fc2))) (q (q (w 0x250c3fa40218016 0x1e740a8800b0042 0xfd44ae400b80ca 0xce1db883e8043) (w 0x38f2024c5c70595 0xdf44e6404f894a 0x54606a8bba80cb 0x2f7a0ddc0e31759)) (q (w 0x10c458041d789ba 0x2ad468382848593 0xd662a88bce8597 0x25121bfc6111251) (w 0x14e41ca439b88d2 0x18ec35d441187b2 0x123e2588b16889f 0x16d2258c7a50015)))) (q (q (q (w 0x86411344bf8aa2 0xbcc10f85490332 0x89e00f8afc843f 0x2c6a179c5150bfd) (w 0xeec09d44eb8d22 0xe3c2a1413f827e 0x6bc04b823a871f 0xeee0018820812f)) (q (w 0x24ea28ac003103d 0x169c157800b0c1a 0xac42d645278b5a 0x140a2fcc5270a87) (w 0x114413d840707d6 0x15942a988bd09ea 0x16cc2458be10a8a 0x181c30988090ff6))) (q (q (w 0x16b426e87f90bf2 0x2c822fcc8070b4e 0x142a31dc33d119e 0x32c6fa8b290262) (w 0x18ec43387a10dbe 0x4c626e852707d2 0x13740988b5b14ad 0x4c62d3860d0bf2)) (q (w 0x19fc285c4370ff5 0x142c09845278262 0x17e616b800a8a17 0x201c2b284f502f2) (w 0x13742858be10a4e 0x18ec48a85f88c77 0x1fe231dc527100e 0x2ff469c46a38866)))))))) (q (q (q (q (q (w 0x1fe40388d4f1012 0x149c40381310866 0x13742858be10a8a 0x3112098c63b0f96) (w 0x29141d4450b8786 0x1a7c4a682d3036e 0x191c54083c51156 0x1c40848c450c7e)) (q (w 0x291470641b78916 0x10cc0db88288a4f 0x169c3ee863b90aa 0x55400584fd19a6) (w 0x1ab44308be10a8a 0x8dc41446a789ba 0x11a44f08ba9036e 0x18ec16a87930a06))) (q (q (w 0x21542a9854509fa 0x13cc27a86ad10c2 0x13745f086a70aca 0x1a9e3ee81550016) (w 0xab43d589ed0d95 0x13745fa84cf0d4e 0xfce1f98018899f 0x55400582d7099d)) (q (w 0x1a9e7428916899f 0x133e098867f099d 0x1cb214dc29b0855 0x20da307c60f086a) (w 0x5542fc46b594f6 0x3202365ce8b0d6a 0x1ad2223c5c7088e 0x1b2c09846d785ae)))) (q (q (q (w 0x108c3534131899e 0xa7c15285930ece 0x133e3d581ab055a 0x1862353c9830839) (w 0x9cc15846cb8f9a 0x1bd616d83a88ddf 0x1bee13382ab18d5 0x10ba388cef70981)) (q (w 0x299239bc3370966 0x2e0407088931026 0x94005476380e2 0x264c16b83dc8eff) (w 0x1b5a1eec4331432 0x4c41ee881d0386 0xab4536479d837a 0x133c5198e348f4b))) (q (q (w 0x6ac3d687a51cea 0x1fec3ce87d1055a 0x27ec71a87fa8f3b 0x1e963fd879d0016) (w 0x2af406e80d50dd9 0x1e9413382ab12ee 0x1e763fd879d0016 0x1e9635685511565)) (q (w 0x2d4a3cec11d0f39 0x222c22988bb0de6 0x122c1d188df05b6 0x264407843a38b66) (w 0x1e844a883c117fe 0xa0c49a89bc8de7 0x144c0c68cb3047a 0x1c406d86f3064a))))) (q (q (q (q (w 0x2b8c379c2e50aa2 0x2bac24185f50b26 0xe8c4048c150d5a 0x1dfc2e587fd1002) (w 0x1e7416b800b0262 0x202440083a28f43 0xb5c3bf87a10c0e 0xe8e09887fd0f3a)) (q (w 0x122c46f888b15e5 0x1bcc3c047a185b6 0x120c2fa859305ba 0x305430386ad15d6) (w 0xf8403887a11012 0x20043ce800b0efe 0x15fc09887fd0b96 0xf421d1c2d70746))) (q (q (w 0x15fe70083d18aaa 0x2c16e878101b6 0x1e741d187cb05ae 0x17d415785f88beb) (w 0x1121d1c3a30f96 0x285c09881c3055e 0x300a2fac3a3100e 0x17d435146f380da)) (q (w 0xe8e1d188071432 0x60414d45f599a6 0x2ec214dc3a30f3a 0x139c3848e8f0c92) (w 0x3ae426c85d70a52 0x35e475581e917ea 0x35c416a878508fa 0x4c402287cf103e)))) (q (w 0xe8c2fa89a70016 0x1a8e0388dcc8baf 0x8f42bc83c11889 0x122c31d85450d46) (w 0x210c414800b09fa 0x175c2fa87dd0262 0x264c2d386c3134e 0x2bcc79d0746))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,16979533911),(2,93702598165064096694992915),(3,3173083187703512612868),(5,1474612),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(15,1261074419808641029),(16,10330654088128563920902),(18,1026920227353051177),(19,7674764365205163180177),(20,828759099802173573),(22,114860939934234693262360653),(24,1031445275376517253),(25,15436669071),(27,59243416400319521383055493),(30,13209129821303330324487),(31,123709488013469),(33,108210298300759652438523911),(34,139103724535895),(36,986392784549593242),(39,9445881507354093674656),(46,93695846661227923003334678),(48,1477228511097069575),(49,572023680243523613),(50,1711436586065436741),(60,11275468937),(61,125358822563987),(65,8707854109071897665669),(72,17047003262),(75,71938096854073946101915783),(79,855784546460033047),(81,12282208403),(87,990879889489010821),(88,8120623111),(96,119696643221691613122756637),(100,7342691439533838475398),(101,571997517233665424536315781252),(102,1040457422635385037),(103,17114833101),(118,121509860581509),(119,12102523333613012975620),(120,9408654724793481052317),(130,999917328870793351),(137,118210050556051),(138,4686036005705455714380),(142,2040033),(143,1121518367771648162),(145,77078245444445487419154622),(146,6383294111765882896529),(147,986376289861664908),(152,136904701681718),(154,1004423673719980172),(156,8228184702363708260488),(159,932349587209011350),(168,1135006621899997308),(169,139102717714579),(170,127008962437301),(171,193520556802065),(172,999917328870719511),(176,139103590449315),(178,13909308957866978517030),(182,10773132750418941878276),(183,93098061459254595981475844),(192,1121523314164293729),(193,616563358832248884098415124521),(194,810742502202318980),(195,1026915284316102788),(196,1026919682362613892),(197,8377207150223629689048501349703702),(206,10846928735012546469894),(207,38387859362267956112711720),(208,7181353014),(218,819750800968704134),(219,314470019349695156247251558441),(220,1035923583082487942),(221,51509735027116656698627264127892119556),(223,6493974569610130817159),(225,139103523110999),(226,139103724937380),(230,13540410107939457957927),(232,3800484180133484576809),(233,4686036005155699957847),(234,436900843653201937),(235,127008962420909),(237,572017632325853239),(240,47832917008437),(243,38085074311363111413989420),(246,123709488234653),(249,1540300898462031959),(250,8412706189046654959773),(251,1823980390281453574),(252,102266259734690),(254,999917328870719671),(256,16778977443),(261,1144014372185038888),(263,1153061158020030629),(268,13209264929289064030255),(270,66527366266927),(271,1052357243690982082456530075695),(275,14647975868945192624151),(277,1589840494832894014),(278,115457101809193444918804556),(279,139654889193525),(282,8818507533770757832839),(283,1040455773166428295),(284,1333122118241820708),(292,2535576055185477949893440275316782),(295,1040401341031833655),(299,1139528916379541661),(305,767561212363871965140964524036),(306,14646976032994075500562),(312,125906430894213),(314,1540287703718486023),(331,12101501013750364815428),(332,3121273),(333,616563963000163950958151524406),(334,1031445275443699845),(350,7674624745370176069774),(351,130302598029444),(352,262462330902642123870004674578),(355,124258908332187),(356,1153045214363574432),(357,1031443624028971172),(368,98966516703367),(369,37480611379034499618013212),(376,1720444884026351671),(377,77077802691065268636467366),(378,71939609653742069299576980),(380,2293777),(381,38388007003776739223199788),(383,9445872513348978147415),(386,1144045709810942134),(387,1139537164662710374),(389,887298196832829572),(390,896305396087570564),(391,950348591616016516),(392,124804368744580),(395,124833692506833000094949431),(397,13209409044479287631951),(401,125358017388676),(406,6308945927),(409,1860047126156468231),(410,32039854985043496916934660),(415,126458200178887),(416,1144002826575265808),(417,126457663250566),(418,589328980125787105439928926342),(419,1040457422635303047),(420,15238595941778422685775),(427,77078245372370848803291298),(428,1148544913673797815),(429,981897982156013608),(431,1837526928123871308),(433,923326993851793540),(435,1824111783464550406),(436,932334193106534532),(438,180325276221481),(439,986377388634980484),(440,119860593524899),(442,4219201764453317869295736454258824),(443,37480611536681379645997084),(445,572017632124321840),(447,9335065933273479381197),(450,886403153092134329877170602060),(451,125909249695949),(452,140754468577477),(455,1135037413527888044),(457,138554371768461),(460,7748194943147759620655658113286188),(461,120407261946004),(464,1720444885033148487),(465,136904701296694),(466,68629144009654251201440942259461283910),(468,1842030525603495980),(469,463918595073040422),(472,1076480171736342663),(477,1139537163924217958),(478,9408807865323961450646),(484,1585335794821341201),(486,32040076400018327283007504),(488,75264155482020471102480481),(494,136903626850357),(498,1013430327178879126),(499,1751949738842415122),(505,8338856175002692501651),(506,222669895254022),(507,1333121018595975206),(520,9335043405928150999180),(521,180326685523973),(524,107602515481467864975499365),(525,9187491980684071469263),(527,1121522766153736407),(528,1022656950980499006108392144936),(530,235851754471441),(542,127008962543780),(544,1031446924644434117),(547,8523427207879213932722),(548,26642366473),(549,1022627332297918447693611843624),(550,42207532655818064223487422742362464392),(551,2695441),(558,32040076413534073967443996),(562,76169078905243975587799164),(565,15238051006225121468471),(570,9445746397714998100125),(575,9335169515514481582200),(583,9408956492909435781240),(586,139103723774005),(587,8523409190731657134287),(589,140203236532443),(590,1153045214363582624),(597,9408965495159814340742),(599,140754602909886),(600,138001058529332),(607,1148554809681158270),(611,99140108531157698039382057),(612,1333121018059104264),(613,1585447395251560456),(615,1121523313560445097),(617,9445746397716005126289),(618,75264044986226156642779268),(619,1720444885033164879),(623,15436906723),(625,881501563282706316697627066372),(628,99517749035155),(629,1950104272545177622),(630,8449626711987857039533),(631,9371981886633818906665),(636,567044850418962585529831628948),(641,1062975421309206734),(644,9371909852130196578344),(645,53332622827561),(650,1139536064412590180),(651,14811038588914363713847305),(656,1711436585126060123),(657,224855966539780),(658,13135667103081949831245),(659,14906410433264178602025),(662,1612345296145489967),(663,1639370194458083372),(664,1639378441399271468),(672,9150440845105727586454),(673,1121515066686341288),(678,115465919361883271307444302),(679,1648386740299874350),(687,1148544913942167758),(688,140204511453359),(689,628945781760990156851004973196),(691,860288146155643045),(693,986407079744086164),(694,139104999973084),(695,125354795573348),(700,9445854489048622530614),(703,616563961819419185311542050913),(707,120960776052883),(708,1878068121400131634),(725,1153058408301519029),(730,1121527164602982526),(731,1144037465621446861),(740,1144052860663316666),(742,72241841135667322746634374),(743,1148544913673683120),(745,53332153065480),(746,100066027552821),(747,77380587629360879385198646),(753,126035202667773253900558386),(755,115464517409333669045854276),(759,9482775003198496850098),(760,1157563659545428159),(761,123709958054086),(764,1474685),(770,64986515123335055805341793),(772,140204444491933),(775,1139547610023682263),(779,99135606872476204293734404),(780,1788082989532782610),(781,436899746087575560),(782,2891784),(783,9335115471767049961634),(784,1751958533056086060),(785,222652312633348),(786,224851335888900),(787,76774907058785067677499444),(788,572013784035156023),(789,1769972931565568044),(790,2433032),(791,15237474529527617470473),(792,3547445),(793,137454121574547),(794,3318031),(796,436896997912526856),(797,41875732724520524282321271367500472361),(798,15975164124848787365896),(801,136901480063124),(803,3514649),(804,3547417),(805,1148522920622260345),(807,3252517),(809,3350821),(811,3252519),(813,3350823),(815,110629920931005530200719430),(816,3948067158065498464297),(817,7261734054629727131314445433454662),(819,3547433),(820,871547570499917315161912098860),(821,1769972933713313868),(822,1783483730447679532),(823,37480611536681379444654108),(824,1819512527466643500),(825,767611684168060962188527058950),(826,1824016129241759820),(829,1373656166504710220),(830,1787978535861379090),(831,1139547610426417249),(832,2531609),(833,1153045214162165920),(834,7261830580099658199337906934710278),(835,1585447395251576900),(836,122602056810537),(837,4685909891718528278550),(838,4685936921012873895977),(840,3547447),(841,1585336894333083677),(842,1148548762098712766),(843,4686035998007800348727),(845,1040435979809603719),(848,3547457),(849,55528894365737),(850,1031425481885761669),(851,3579091739247999762454),(852,3318085),(853,84628497113693737793691656),(854,140204444541154),(855,8191075029339883053191),(857,193520556818449),(858,138555176222816),(859,3481929),(860,197367706468360),(862,1837518131762454546),(863,3318109),(864,140203706269883),(865,15503900835),(866,80273342496875),(867,756685010740740136),(868,1026900988382969956),(869,14648255179535881527337),(870,1134987379439861884),(871,1143994578694602878),(872,963850593599782998),(873,1139547610023649464),(874,3449175),(875,138555175993397),(876,3514711),(878,1040457422433755271),(879,819735405523927094),(880,572025880273592390),(881,56628540227591),(882,1035908187637710950),(884,255045270354460631542750691368),(886,1008886589873487968),(887,101717040758837),(889,53332622835729),(890,1842040974185283630),(892,38085074455495893823635532),(893,1121523313090666631),(896,3416421),(897,1396172513025081391),(898,1720444884832075831),(901,1071983720074371111),(903,3449191),(904,53332622934038),(905,1117016417478754424),(906,16980582615),(908,8191210155471317213326),(913,657604719426961424),(914,180326417072145),(916,38387896273771052065546287),(917,1860053722890649650),(918,140754468692184),(919,15101255863),(922,8781690634856698331304),(923,1040449725517127830),(927,9408961000899189858359),(928,572010484829044791),(929,1261129955883491399),(930,3416445),(931,17114800344),(932,140204444491960),(933,1860056471401062422),(934,122060220711062),(935,572010484828921904),(936,991249),(937,1117012568181407864),(943,1139548160517742812),(945,7969961829217642086441),(947,1040455772025577641),(952,1013430327178879111),(956,572025878461734967),(957,139103053307932),(959,1026874047126208553),(961,1724939137335443543),(967,61961359370360222938153004),(971,26643423241),(973,16980582625),(974,136904700592182),(975,5369282568),(977,1153052361860325581),(978,1153061709051388094),(979,544969643463712806),(983,1153060609606852828),(984,1153060607929049209),(985,572010484828921909),(986,32038674262801896899411984),(987,20871569463),(988,544994935452770372),(989,1040401339421220919),(990,1062976521022185689),(992,140754468700333),(994,13909844948905871671304),(998,188022797295635),(1004,1135030266232430748),(1015,262474118076930293647676858374),(1019,436900846740561928),(1025,9445872514449094074537),(1029,180326148710470),(1032,9445746397716005191887),(1034,1819524075560099884),(1035,1116972980930379896),(1037,140754468831389),(1042,6652942344439250424300411138981906),(1049,8522967785732781359159),(1060,1612356293946564646),(1065,1148557009911996597),(1067,193522435891277),(1069,7139717697535322627802981325979692),(1074,7342659925882862485639),(1076,2892057),(1077,31133566412661803815411720),(1078,828761848849604741),(1079,855785096552554646),(1080,1585335794821365789),(1081,1720444885033271358),(1082,139102583545977),(1083,51682885550102),(1084,423386198426435592),(1086,3383639),(1088,1035947775090065607),(1089,3383607),(1090,8412548563055132721192),(1091,34088551882774),(1092,4095636594410358423596),(1093,4612235513113774637133),(1094,139103053660188),(1095,130857387319462),(1096,18791194679),(1097,436900846270488598),(1098,113949375732655659655233606),(1099,1265559329550417975),(1100,1148536114828992690),(1101,12655038443398636167190),(1103,15238051006223510855735),(1104,67102135271651103778979985),(1105,138003475005588),(1106,127008962699471),(1107,1396149973036736534),(1108,140204713017569),(1109,3383679),(1110,436899747497435206),(1111,1148557009912430812),(1112,968375087236694163),(1113,1612349146651205702),(1114,11437553349376742924335),(1115,113260906021007),(1116,140754603188444),(1117,37782842978067640651989036),(1118,4686022494356415168604),(1119,210562987049040),(1120,9445881510652762488994),(1121,470472832268456805746699124823),(1122,1585336894333091927),(1124,1148519072331612310),(1125,139103590695108),(1126,3514721),(1128,140204712845519),(1129,115465033918161135642271766),(1130,17114554525),(1131,1153060607593480388),(1132,15238051060649135104055),(1133,1720444884831944759),(1136,1148544913740849359),(1137,139103590686889),(1138,169328482099236),(1139,140754468774108),(1140,2924897),(1141,32039854985043497118449708),(1142,9371981930071911170222),(1143,66525822763016),(1144,12349513875),(1145,3375112),(1146,53332153065494),(1147,2751758353),(1148,3449161),(1149,124825649622825273462874167),(1150,38388006936216696827510830),(1151,37782843009597784906457105),(1152,34087612104721),(1153,3416373),(1154,140754468700365),(1155,140754468577437),(1156,1153061709319880919),(1158,101167217918109),(1160,1148522920622260386),(1161,1783634368037355566),(1162,140754199945385),(1164,126039962567322489535766569),(1165,3547153),(1166,8120680496),(1167,3383655),(1168,71939609680693839752781877),(1169,1720444883154198590),(1170,140203236565127),(1171,71939794170728999500038312),(1173,17114833121),(1174,2695185),(1175,9445868003702574022853),(1177,6510116881),(1179,247725469846388744),(1180,9445881505702342918306),(1181,138550679355445),(1182,1396185707164614694),(1183,279245719435616264),(1184,125909249663172),(1187,33551602663466231273193518),(1189,77078282337941328869294242),(1191,436899746759098376),(1192,436900846270726152),(1193,801727055402270867),(1194,123315045764145496264917068),(1196,8523395679932774629508),(1197,3449129),(1198,222108462727197),(1199,1612464595372122159),(1200,1121496924677243028),(1201,12618144956902162448454),(1203,262474420123940274566078980100),(1204,139102919516317),(1205,175930383720496),(1206,4686022494356817502246),(1207,1396149973036736550),(1208,13134545706772720951337),(1209,4686022487209388245054),(1210,4361203391989789400602839052197981),(1211,101167352160404),(1212,1720444885033271351),(1213,67103315912816914985099409),(1214,12349366324),(1216,1855552871975321687),(1219,1711437685778645084),(1220,1396185707164639270),(1221,124830114095222515898785879),(1222,9445804942310728138925),(1223,118761685811348),(1224,140753461969069),(1225,17181909207),(1226,1585336894333091919),(1227,1026944424730042468),(1228,17181909217),(1229,8781690634856899723441),(1230,1148555905367113890),(1231,3407913),(1232,26644512786),(1234,8117504253867792375965),(1235,140754199961781),(1236,1396146124611698710),(1237,138548935098421),(1238,1153060606586519697),(1239,43985028694024),(1240,3514697),(1241,127008760733831),(1242,120411020517526),(1245,218254266122244),(1246,9445868003702573760684),(1247,6510313489),(1248,8486511197877111808041),(1249,1017933926738911410),(1250,180324605132841),(1251,115457101795687044351639596),(1252,7674638256168252850309),(1253,2293911),(1255,1121500773102297223),(1256,140754468946077),(1257,101167217918085),(1258,101167352160420),(1259,120957017759891),(1260,1860040527677186103),(1261,127008962322565),(1262,436899746759081992),(1263,9408852906269715611783),(1264,120960775856275),(1265,1040450275608510599),(1266,3800466180030908203016),(1267,1783483732595425356),(1268,141303955308668),(1269,2695176),(1271,436900845599203336),(1273,139103590695076),(1274,1720480069539602523),(1275,7674638254518985392264),(1276,31133566403654604560826376),(1277,136901480063109),(1279,2695449),(1280,38085775467805539186163720),(1281,8486475169637499846790),(1282,99516809379891),(1283,136901480063140),(1284,756672915240050728),(1285,1126004372998119581),(1286,11275468809),(1287,8523364137141049639081),(1288,53332488617992),(1289,1121500773102297238),(1291,16980582584),(1292,16980582616),(1293,1720444882952634419),(1294,14093884496543895789647),(1295,279253416017051656),(1296,7047228249940882546696),(1297,572008835561480233),(1298,3481897),(1299,216195324652470280),(1301,69822218352273219801628804),(1302,1148555359906676919),(1303,153937466695687),(1304,1819524075560099869),(1305,57732997112669319889961093),(1306,140203706245310),(1307,436886548726816776),(1308,1585320401457160201),(1309,3449113),(1310,2629913),(1311,1135030815584911414),(1312,4161142806),(1313,4464571480832150511656),(1314,175930383654953),(1315,117661570228358),(1316,8412679167448890220630),(1317,990878239617589388),(1318,990887036314615953),(1319,138548129792009),(1320,454892702778335240),(1322,103374594950228148538884118),(1323,125909249327237),(1324,92369446740008),(1325,62870636653085369849487502),(1326,141303955308597),(1327,18790817814),(1328,27649187862),(1329,3579091736498750930966),(1330,43985162911752),(1332,62870636653085369849487496),(1333,936844940499099788),(1334,16711868600),(1335,162730942472230),(1336,140204712845475),(1337,140754200305848),(1338,136904298913976),(1339,936844940499099784),(1340,16711950520),(1341,138555177050236),(1342,1135044009791570044),(1343,1013430327178879174),(1344,1265581320789745743),(1345,140204712927415),(1346,38387490413869084560539692),(1348,1013425378033901716),(1350,14093884495994609393686),(1351,51509735027125421705989895565921632260),(1353,2924552),(1354,17114554531),(1355,9445746397715736682656),(1356,9445746394417134698656),(1357,9445746394417134690464),(1358,7748727289405614060789395989651518),(1359,15839568035),(1360,13209345994085242626116),(1363,1612398074918617126),(1364,572025880273731646),(1365,123709958054038),(1366,1040450275608289415),(1367,140754468946149),(1368,120960977502356),(1371,126457864577158),(1373,118208439771199),(1374,8523224525002509566087),(1375,767592648161374726387134816306),(1376,1860043277261791270),(1377,1335421),(1378,828762948898250902),(1379,4686017986907825815607),(1380,626473526762809314453939830934),(1381,1612349146651205670),(1383,124828380101258145113579607),(1384,136903627669652),(1385,8301827554674377588872),(1386,8117310574342186369157),(1387,1612345298226036774),(1388,1612345298226176038),(1389,136904097587350),(1390,130857387729094),(1391,1720444885033402430),(1392,100066028134454),(1393,138550680191030),(1394,9445881505702812680354),(1395,126454307201126),(1396,138553901416550),(1397,1148554809680838753),(1399,136903694672053),(1400,139104932864184),(1402,140202833797270),(1403,123625283092460846325055492),(1404,193520556679197),(1405,55617339782627599774916695),(1406,218256749289476),(1407,139104060407987),(1409,828762948898177174),(1410,118209647976595),(1412,8120623123),(1413,4464589477637534228486),(1414,15237452008780970213426),(1415,139100570427549),(1416,170428463505427),(1417,108313439338637),(1418,693282995916813767222120038406),(1420,1148536114761842854),(1422,14093884498192760496175),(1423,1026939476390346884),(1425,572025878663061559),(1426,140754468380829),(1427,13208332681418425950249),(1428,125908712800453),(1429,1144034165945630846),(1430,990910679371653277),(1431,1139529467074879645),(1432,16980476129),(1433,990910679371653253),(1434,1117015317564457080),(1435,15237402456538739040278),(1436,14094708658021262041135),(1437,1585335794821480477),(1438,990910679035838597),(1439,136351858475049),(1440,1945624866200600631),(1441,13023973324872827199510),(1442,53332622934057),(1443,8412706204990445977757),(1444,102266460979345),(1445,136901480063133),(1446,136349911851128),(1447,1117010915222388856),(1448,1720444884831576111),(1450,1116992224665829524),(1451,3910916925153410596868),(1452,1144032512986611838),(1453,136903627415685),(1454,4575283472122610548780),(1455,1013430876867543236),(1456,1639378441399271473),(1458,63475837468670134038831197),(1459,991273),(1460,66526292402217),(1462,855784546461073543),(1463,37782842978067640652087342),(1464,9298127387684947132540),(1465,1396146124343336982),(1466,210564999929897),(1467,139103322087600),(1470,77379738971042150021128352),(1471,18790817797),(1473,18790621189),(1474,1612345298024915023),(1476,8120352776),(1478,136904097587398),(1479,1603340847884836932),(1480,119696643221691613122904093),(1481,23690141751),(1482,175926021578769),(1483,210015244607582),(1484,210015244501051),(1485,140202833838225),(1486,140754468946145),(1488,120960709066900),(1489,14094897809210108289103),(1490,9371765713852779126825),(1492,108312969494662),(1493,66526963810396),(1494,51509735027116656698627264127892078596),(1495,66526963794000),(1497,7748194937404919201578057411706924),(1499,1148555359436914878),(1502,1265537886321950728),(1503,26391030824968),(1504,3088713),(1505,140203236311206),(1506,990910128676315293),(1507,69827108929583),(1508,968378385771675814),(1509,127008090284167),(1510,991240),(1512,14093884496543492988990),(1513,136903694655657),(1515,76170591758970140002320532),(1518,140204712845474),(1519,125909249466541),(1520,1121527164602957921),(1521,932341890627543180),(1522,127008023109777),(1523,17114833116),(1524,32947139744651717431099436),(1527,1819512527466668073),(1528,14610393321811267543116),(1529,175930383663151),(1530,127008761110703),(1531,17114833069),(1532,981902380337037398),(1533,74959341374829862012354568),(1535,140754603163823),(1536,4665486585927598045061330173493350),(1537,53332622835720),(1538,76170591772475986719899784),(1539,140754468774075),(1540,1612345298024800335),(1541,13209454080476299665487),(1545,180333127974920),(1546,1148554809681100897),(1547,17114800343),(1549,8412706209390170570900),(1550,9445881514501657575622),(1551,8412697201091672653972),(1552,2941239),(1553,2555893127110045134517148888711244),(1554,1153061707238965410),(1556,14942434715138039472204),(1557,136903963369620),(1558,4685936917164583174191),(1560,99515802632220),(1561,3375225),(1562,896315842521899142),(1563,8523413684433464918150),(1566,1144052860663341242),(1569,1148556458747240655),(1570,53332622835753),(1571,129757876101284),(1572,8117490718327281189009),(1573,17114800312),(1574,129757876101316),(1575,118761685827734),(1577,815243901531111464),(1578,1603350193599430733),(1580,130307430326404),(1581,1121527164602982497),(1585,140754468831457),(1588,972895730301067399),(1591,3579091739248268337174),(1592,563003285842878486),(1593,572025880273862718),(1594,923346236244992154),(1595,1540278906820018231),(1598,9408839381174900383916),(1599,115457101791187840623108118),(1600,1126026915805282482),(1602,120960776290437),(1603,153937466810409),(1605,140754602934447),(1606,8302034753247350751377),(1607,140203236532407),(1608,9335065933273747423377),(1609,8301967182757513920662),(1610,1153061709118496990),(1612,1153061707440578750),(1613,8449626707038980866180),(1614,1387164214124494853),(1615,1153061708313141438),(1616,140754602811582),(1617,139105000063133),(1619,6308945939),(1620,972895731106570390),(1622,1148557009912316094),(1624,118761350340756),(1625,34088082022438),(1626,9445881507353825247377),(1629,999917878962151559),(1630,136904097587335),(1633,16711950552),(1634,972895731106242695),(1636,3210102802482377187369),(1641,140754199961769),(1642,139104127328388),(1643,18790662161),(1645,8191286718314249896071),(1646,3506297),(1649,1396185709312139317),(1650,4685968444013859700798),(1651,7563957791726800871560),(1653,69521425955105635693084806),(1654,824256599484973119),(1656,1148518522240155798),(1659,140204712960220),(1662,126457663250599),(1663,162730472669201),(1669,9408654726442077364369),(1670,140754468692125),(1672,887308094182588581),(1673,139104932896988),(1674,886453927976544622506294968326),(1678,1860038328989499447),(1682,991254),(1683,1153060608667254963),(1686,1237113),(1688,18790817809),(1689,188022327394323),(1690,188023401275411),(1692,14093884498193632993367),(1693,1612349146651181143),(1694,1612349146651205719),(1699,1540287703248683030),(1702,66526963793937),(1704,1148555359436914863),(1705,1148557009912447198),(1707,139103322169540),(1709,1720444884026613847),(1710,314468810017979606455237853228),(1712,124809335308436),(1713,193520556818509),(1715,6198813155830516449320),(1716,139104932520105),(1721,1134986279256858705),(1723,262460819745340580137078677510),(1725,1008926177124515936),(1729,14610298741271156154444),(1733,990907379897245829),(1734,124830114095224165166227543),(1735,139103120875677),(1736,10920927384338698674184),(1737,130857387704455),(1738,1477237308465381417),(1739,1040453574143393927),(1740,140753327480999),(1741,1121522765952377038),(1742,3375126),(1745,14094852773212156780599),(1747,1022421581300023446),(1748,262470492037476331143924473900),(1750,208924121587804),(1751,4612163449471147540526),(1752,1697904892972613687),(1755,139103322169477),(1757,29058850871),(1759,8120885303),(1760,175925551816745),(1761,224857241853998),(1762,633900261816956552704962044024),(1763,119688342114800850189107244),(1764,15237582618667923464254),(1767,7305658333200229924999),(1768,140203236565190),(1769,16912310325),(1772,9335079443514820132892),(1773,1216014784571498502),(1775,15503483006),(1776,140203236565158),(1777,139105067114692),(1785,1819512527802261548),(1788,1135026966690889852),(1789,1035947774888738918),(1792,828761848916811924),(1795,140200551743650),(1798,222108462784558),(1800,1603338098971279396),(1801,1153061706232332450),(1804,102266461036706),(1806,8117351107838344331409),(1807,125906363785385),(1808,105015642783906),(1809,886453927976558133305177079814),(1813,981897982155915292),(1814,140754603188381),(1815,1040432131384615062),(1818,1008906931979452512),(1821,1477231810236153864),(1823,9335065933273747808416),(1824,140204713124047),(1825,1153060608197492942),(1827,1860056473280561207),(1829,1116993323036344440),(1830,140204713124060),(1832,136349106503689),(1833,127008761045158),(1835,1117016417612955768),(1836,1139534415548506272),(1837,1148554259388268664),(1839,1148557009911980201),(1840,1720444885033271343),(1843,17114832989),(1844,1540282755714834454),(1846,9408956494009484279928),(1849,127001042673703),(1850,75264155630643656852258966),(1852,60150848751903525773131908),(1853,14906410421715883859997),(1854,1135007721545826428),(1855,1540300897656692758),(1860,7674777876553801015432),(1863,8523220015354763034774),(1865,1477234008789229576),(1866,1148540514217672758),(1870,127008961519655),(1871,7674566190327542120583),(1875,9335183030162929942732),(1876,1076487319165960318),(1877,1153060607593136290),(1878,139102919524548),(1880,1148557009844887672),(1883,945824577910272770929064509484),(1885,67102135271651103980306574),(1888,3910948459696651026436),(1889,9408843893572164190248),(1890,1139547060535492704),(1891,1333121018059104261),(1894,1139536614974202025),(1895,1130507972356915350),(1896,1148557008100360354),(1897,633900261816956547207403905144),(1902,9224371956933029675195),(1903,1035907085978312785),(1906,139648446742581),(1907,124809201172684),(1908,140754468757724),(1910,55528894382121),(1914,1139532215585407016),(1915,2891798),(1923,136349911810101),(1925,193520556818511),(1926,1603336999258103813),(1933,56630687752233),(1934,810733704968315012),(1935,65894242622850078675615876),(1936,8781690558432586162184),(1937,828755251309977736),(1938,8412634140247971733645),(1939,1585326998728343629),(1941,5152286701149666038394332898271368),(1944,17114833125),(1947,13909998093276254232631)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2733144 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15e4430830115d5 0x1e744c986c30bae 0x269c00582d70746 0x3b464245798746) (w 0x154c19b85128baf 0x15a4014830c8a27 0x1e745f08767046e 0xe8c15688b10af2)) (q (w 0x17e2014ca0f0b26 0x1e740988237804a 0x28c06c830c8beb 0x10ac60f82dd0efa) (w 0x2ab428980fd136a 0x29b421983e90536 0xe8c09885f50f32 0x17d411b87ce8beb))) (q (q (w 0x28aa11bc79d0262 0x3cc07c84cf1466 0x6ac15687a91cea 0xe8c1568a6d0746) (w 0x34c3664237846e 0x2ab428985d7163e 0x29b421983e90536 0x9400582d50f26)) (q (w 0x183441481310746 0xa214dc79d0af2 0xa6c3ee82ad0356 0xe8c11b87c31052) (w 0x3c8a014c5790c1a 0x1bc4359877508ca 0xab40d58d8d1cea 0xa420786c30916)))) (q (q (q (w 0x1e742bc860d0746 0x1bec0a88976846f 0xa6e2bc860d0746 0x90c11f82cd1111) (w 0xa6c005863b0d46 0x210c3fb84fd0b5a 0x8dc3ee80710262 0x15e430680290916)) (q (w 0x974444429b8f3a 0x1c43fb81b714a2 0x1a8c11f82430916 0x1f7414d82ab0016) (w 0x13f44218855046e 0x15e430683a30262 0xb5c0dbc79d0052 0x90e5a583a2846f))) (q (q (w 0x99c4bb8abd1861 0x1f34224810084bb 0x1d6c3ab86490daa 0x23d463889e7138e) (w 0x222c16d825d01c2 0x122c27e87890f1a 0xaac12182dd0b66 0xa40db82370016)) (q (w 0xa61d1879d0262 0xe8c2d682ab0bf1 0x4062bc802913d2 0x10041ff83f90c4d) (w 0xe8c13989610df6 0x15e430380290122 0xa44f485f90202 0x69c72940298af2))))) (q (q (q (q (w 0x16d2098cee90203 0x9ac27441b78aca 0x169c16e89e8846f 0x150a121c0db0f2a) (w 0x90c01481bd050e 0x9765e985f88487 0x90c3ef85a713d2 0x26cc0ef42438802)) (q (w 0x3aa418f830f035a 0xfac00589210ad2 0x169c1ef859107da 0x2443e3840717a6) (w 0xa41218c2b1056 0x1640c689368537 0x8ba1d1c1e503ba 0x119613983f9808a))) (q (q (w 0x1194142c2850015 0x2a267c0910b4a 0x13a648a83f987f2 0x20ac3ef829b099e) (w 0x20aa14dc2431856 0x133e1218c2b07f2 0xc4c4e28a05157d 0x236432286b71106)) (q (w 0x3ac03881070c7e 0x30ac41580290122 0x150c2c982828a87 0x121473445438122) (w 0xa6c2a184ce8ad3 0x12cc5c642438486 0xbac588429b866e 0xb4403088eb1376)))) (q (q (q (w 0x132400e84851b06 0x21644228b1f004a 0x6dc27a406180e2 0xf0c1e2806109ba) (w 0x289435b86fd098a 0x18fc32286491106 0x2c0388b450212 0x27a412e87df05ae)) (q (w 0xa466185a71072 0xff422883130122 0x186121840307f6 0x10120dbc56509e9) (w 0x32ca121c3e90866 0x23ac6f98bef031e 0x31c416884cb0cea 0x218435b86fd05b6))) (q (q (w 0x297c0e186450c92 0x23d442c81bd00e2 0x13a43ef418f81d6 0x20e40c789931056) (w 0xa44c989991056 0x9760488061087a 0x21821fdc4331795 0x1e54595847905be)) (q (w 0x31c069800b1952 0x11141fd86cf00f6 0x24421e87c709aa 0x184568824307d2) (w 0x36477240c78866 0x2b4406380dd0016 0x2f4c1fc40c780c2 0x1f7a16fc0c71056)))))) (q (q (q (q (q (w 0xa416f818f831e 0x20e40488061087a 0xb7e063882b1986 0xa421b818f1071) (w 0x10f4063882b05be 0xe8a030c09100c2 0x9f412c82691c32 0x244232800b0f8e)) (q (w 0xb7c075825d0b4a 0x18401480c71056 0x3c0768b3c80c3 0x4bc099812c818f) (w 0x26f2096c47b011a 0x4ce4cd873503d2 0x1820c7c3eb0ad5 0xb94176825d95d6))) (q (q (w 0x16fc23385dc85bf 0xfe623e87848747 0x50604c83030281 0x42c0a0812501e1) (w 0x3c78f40d181a2 0x50616e8786824b 0x1d046ef43038d6a 0xc9418686ed0da2)) (q (w 0x119652c87dc87f7 0x1432267c89f1301 0x10342c883eb0762 0x2a7c01243b1880e) (w 0x1b0c287840f0aca 0xc4418681810b4e 0x6065e986ed0d8e 0x2f843e88cc91039)))) (q (q (q (w 0x10345238313076a 0x3741ef859107d2 0xa419281811666 0x30da0c0c58717a6) (w 0xa41438b330b22 0x30da26ac18117a6 0xa1c0c084d50622 0x6062c38bd30052)) (q (w 0xc8c1c689b31d3d 0x2c7c20683b10b22 0x50400480db028e 0x18417689010ed6) (w 0x70c07586b50c0e 0x2f4c01487d1103a 0x2982004c5a70302 0x1821c6c0eb113e))) (q (q (w 0xa4524838d0e8e 0x181c030438d97a6 0x169c1c687dd1646 0x2f4c0148a490386) (w 0x31c46d488fe871b 0x1f743b082d111ea 0x221d8c0eb0fae 0x260c08bcb071a)) (q (w 0x169c203827b036d 0xd1a0dbc4dd0b5a 0x10f21a3c5531652 0xd1a13dc40d04f6) (w 0x2456e81b707d6 0x2ca413d40098302 0x225c643427b8b5a 0x9ec1c687d1103a))))) (q (q (q (q (w 0x2f4c01483df07d6 0x2419e833b064a 0x27fc4e2427b8302 0xe343e8881d190e) (w 0xcf41928bd30052 0x101418981810012 0x6dc287433b84f6 0x15413d833b09ba)) (q (w 0x1e12004c1810012 0x1514790418185ba 0x2c6618008836f 0x9ee524881c8013) (w 0x140c0fc8279088d 0x15542b28a9f188e 0xc0a13cc1d709ba 0xcee3ec827918b6))) (q (q (w 0xc0c267802508c9 0x169c30380610676 0x330c22885ad1432 0xa40058bd30012) (w 0x25cc2418b8c8607 0x1f741ad85b3066e 0xbb4267827b004a 0x181c0308bd30052)) (q (w 0xe3c49340258b4e 0x143439a83ad03d2 0xd4204433b8aa6 0x164c2c88283163e) (w 0x11440128d7b0676 0xa41438bd31986 0xfb461e8c80804b 0x1cd437681f104d6)))) (q (q (q (w 0x60c6bd85531b26 0x137401482870fa2 0x316c2a982788307 0x181c2d680250306) (w 0x11ec6618bd30b4e 0xc0c23e80db08d2 0x31da004c00b0012 0x1a4436a82951d3a)) (q (w 0xbb4382875b0eae 0x1d6a012c02901d6 0xbb4382802509d6 0x962d9802901d6) (w 0x1820c1c2f90ed5 0xa417282ed0f4a 0x1842a28b4084f3 0xa4435681330d22))) (q (q (w 0xa1c2c2857d09b2 0x3c82099c2790052 0x1f4413c80710aa2 0x10dc0148433103a) (w 0x1c479043038012 0x10cc40e87d104f2 0xcee00484370052 0x1a443808f0d04c5)) (q (w 0x20b4099875b0eaa 0xcec2a280250e0a 0x16a418180610b66 0x10cc40e80eb1062) (w 0x10dc3e885cb0052 0x161478641338012 0x1a44380829104c6 0x1c14416875b0eaa))))))) (q (q (q (q (q (q (w 0x16cc0758831004a 0xbb40db802905da 0x1c4099860700c2 0xa4219881d0fa2) (w 0x502012c009086e 0x404700813381b6 0x2c0048437055e 0x164c099827e8203)) (q (w 0x2c01282af0202 0x239a012c009086e 0xabc0e185330f7a 0x9435a8a170c1a) (w 0x10dc219881d0016 0x2c8c12e40258012 0x40631f8a5f0fba 0x4ce01480eb004a))) (q (q (w 0x22ac5758da300c1 0x2c9409981b790fa 0x4ce00580250052 0x40401281b70051) (w 0x2c09985a5161e 0x94004802901d6 0x2c3c2d28b248203 0x36c157857e8267)) (q (w 0x4040dbc00b004a 0x9a416380488203 0x15541a381f907d6 0x13740eb8c5b0b9a) (w 0xa1c21987a91492 0x94004800b0052 0x9765a8896a8093 0x2a024c1010091)))) (q (q (q (w 0x406012804907a2 0xabc08080db1c01 0x2a024c0490016 0x34746ce410181b6) (w 0x12d413d426381d6 0xb9425d800b04c6 0x12fc01481b70092 0x9460a84830bc2)) (q (w 0x49600a812484c7 0x2834084430387e6 0xc0c4a08c75028e 0x6dc26e8c8107d6) (w 0xb0c162800b04d2 0x10cc13d42c38092 0x1d6c32482c304f7 0x15142a983050e0a))) (q (q (w 0xa1c25d80090016 0x9402481b70052 0xb0e13180610b66 0x2c1618c5b04f5) (w 0x940db84bb0012 0x24219882884f7 0x24005813304f6 0x18fc52f87dc84f7)) (q (w 0x122c34b8d1d0266 0x98c030827b01d6 0xa402482e5036e 0x12601280090016) (w 0x34742a8848b00c1 0x4ce01280291e42 0x297c31f807105be 0x6de01480eb004a))))) (q (q (q (q (w 0x184099860704f1 0x22ac0028da30892 0x9427e888310fa 0x2242002c6570052) (w 0x279c00281338c7e 0x31ba002c7d70052 0x2be2131c48508aa 0x23d413180051726)) (q (w 0xa407581b70efa 0x20a2002c0250092 0x292433f81b78302 0x124012800b000a) (w 0x6da002c0090866 0x285c03084330f76 0x12400480291896 0x1400582af004a))) (q (q (w 0x2611584c0800b 0xb4c59c81c10fdd 0x24f4166896b0212 0x4c4755402584b6) (w 0xa1c50b860d0562 0x11f4014800504e6 0x1143d482d50f0a 0x3272022c00504e6)) (q (w 0x12603381090d02 0x112098c54b19c9 0xc544f340458866 0x11450c41b79376) (w 0x70616a8004808b 0x140a115c4ad1af5 0x1b7436685650196 0x13744ed8c5b114a)))) (q (q (q (w 0xac42d380450f86 0x141398029050e 0x175a065c4330b5a 0x98e1f484330536) (w 0x2c7c06989e30d99 0x98c1f48433008a 0xb5c02287930196 0x12065c0050382)) (q (w 0x11435a81c185ae 0x9e60c68bc284c7 0x20a2065c0cb04c5 0x32e06580450382) (w 0x1ad4065873f0051 0x1a2c0304263808a 0x11400286b504c6 0x70401480cb01d6))) (q (q (w 0xa6157800a800b 0x1161f880f50851 0x2722030c60d0fb9 0x283474940cb9692) (w 0x108c2d341c18ec2 0x3b72030c5cb00c2 0x28da131c3ef095a 0x1b1a13dc761141a)) (q (w 0x2ca4202429b990a 0x145be8b8c855f 0xb0e348896e8563 0x3b0a162cb650015) (w 0x274c00542df896e 0xc162c684088607 0xd6c36380d9024d 0x2f405983d9012a)))))) (q (q (q (q (q (w 0x25ec042825317c6 0x2bf405f81470f96 0x1640338449141a 0x120c3cc81090206) (w 0x1f5c5f885e10a12 0x39c58a800a8677 0x2c446928b0f116a 0x1f2c15a820b12d6)) (q (w 0xd1e2f085990fae 0x25ec36381eb0195 0xe363cc80a3028e 0xe3e184852d12b9) (w 0x2be434986751462 0x1cf435083970fae 0x1cec4668731123e 0xe343be87d50b46))) (q (q (w 0xce41d683b70382 0x26c40fe8325066e 0xfa425985a30e76 0x2cc0258ab6871b) (w 0x2ce019808514b6 0x51c05789d70d8d 0x26c419284510382 0x143ed85a30e76)) (q (w 0xb5400540af867a 0xb5427143ad986a 0x1b1c2be80310fa6 0x1c7c3ef80bf0a9a) (w 0x19ac5f386530c4a 0x19c02f84bd06be 0xc4c1a9834f0d0e 0x1e643eb83ad1742)))) (q (q (q (w 0x22ac399870109fa 0x202c22888cd0e62 0x168c39d89b1064a 0x115419e80050fb6) (w 0x2bc3be845b0fba 0xc4c14b8416815f 0x36c596840d07be 0x116c3be82d70016)) (q (w 0x2bc3e784391412 0x1cc443e84bb08a2 0x1f6c2d1873b1362 0x360a057c325000a) (w 0x306a14bcd331342 0xede018831f024e 0x1b1c07680811b16 0xcdc19e8b0507d2))) (q (q (w 0x1f5c06d82970f9e 0x1cc443e873d0c92 0x2bc26283c50982 0x26c40e08147119a) (w 0x143ed85a30e76 0x2e8214bc00b064a 0x51c0768081076e 0x29dc5a4837481db)) (q (w 0x1e6436380770226 0xcdc19e80ed028e 0xb5c50441138782 0x3646b343758f9e) (w 0xa5c1ba833d0226 0x131419289b10382 0x168c39d88cd015e 0xd4a089c0050fb6))))) (q (q (q (q (w 0x2fc41898ba90f2e 0x2f7477a87df1742 0x1e643eb846516aa 0xf1426089b1064a) (w 0x1314089833d066e 0x168c39d88cd015e 0x2c1d680050fb6 0x1df43cc833d05aa)) (q (w 0xb7450440af8226 0x44c3be80af0f9e 0xe3a057c0050fb6 0x2be433a86f90bca) (w 0xad40f488a08227 0x36c58784231c3a 0xa5e1f4847d165e 0x2bf40618e2302dd))) (q (q (w 0x19b4311864d0caa 0xb3470686210c56 0xb4c10e806700be 0xa5c00581091a4a) (w 0x1f542cc87990fae 0x1cf43188649015e 0x26c40e08731123e 0x1f7419285a30e76)) (q (w 0x30e2418a090f9e 0x1f5c0318be70fbd 0x1f7c614838e852f 0x1f2c2a0830105ca) (w 0x108c61a8055052e 0x131422884051742 0x16643cc87d7069a 0x247c35080af0faa)))) (q (q (q (w 0x2c57c83250e62 0xfa43ee877d05aa 0x1cf439d88cd0186 0xc4c50487cf0b46) (w 0x168c39e86490212 0x196410e8684852f 0x121c61480630226 0x1a1c02f8bdd0fbe)) (q (w 0x1df457c829706a6 0x1f543cc87d70186 0x247c39e86a1015e 0x1cec4d888cd0e62) (w 0x1f3c3ee83250b46 0xe3467e40c39412 0xb9410580e10a82 0x2f9c1c78d250fbe))) (q (q (w 0xc943eb84550cea 0x1a8405787d50b32 0x1f74398891f0e7a 0x11446b18a090f9e) (w 0x30c26183c30982 0x44e2d1873b119a 0xd6c17283b30e31 0x8f45a480870612)) (q (w 0x51c4b480bb016a 0x1e6402c81130efa 0x1cf435080af0066 0x1f7419289b10382) (w 0x130c1e08a090f9e 0x168c39d88cd0186 0x168c39e86490212 0xc2411e80b2816b)))))))) (q (q (q (q (q (q (q (w 0x50c3ef82e51c0e 0x116c3be81470676 0x2bc01987991016 0x70439e86490d42) (w 0xc942d1873b1362 0x34940708483016a 0x1c74711852e8187 0xea432b8afd0a42)) (q (w 0x244c1e183c511d6 0x30c26282d105b6 0x247c39987451a4a 0x168c39d88cd0e62) (w 0x2f3402f8067043a 0xc9405787d5016a 0x37cc0f340c38fae 0xc2415c82db045a))) (q (q (w 0x51c05d823d1692 0xf041e1877d0cea 0x130c6b18b3b08a6 0x2f3402c80c30982) (w 0x23340e080b5043a 0x1cec35088ab1362 0x1f5c2d1873d0e62 0xcc3ea83250f32)) (q (w 0xcac22540af815e 0xfe01f800a816b 0x1194061c2d70201 0xf541bf41138b96) (w 0x14cc5948c4c8383 0x8b625a8c2483cf 0xd8400284b51b35 0xae616b87dc852f)))) (q (q (q (w 0x25cc1728a130415 0x314c3be80fb08b6 0x366c658848301b6 0x16cc002836107d2) (w 0x10cc00582970fbe 0x27da06dc7dd0572 0x1f7c43c80591a16 0x1f543cc80eb0c52)) (q (w 0x82e3be800b000a 0x82c14bc6430f95 0xcac3598761010e 0x2cec261877d0782) (w 0x44c00580050faa 0x3ac14b420b8f9e 0xcec77b820a8677 0x82e3e7800b0226))) (q (q (w 0x1f741058c4b0a11 0x292c1d8437581b6 0x322c07881fb011a 0x1f3c1b987990c0e) (w 0x1424241847b01b6 0xdd415587cb0416 0x36c00587dd0226 0x114c456408d88ca)) (q (w 0x82e4d089e681b7 0x2321bac4891e15 0x1f72046c7dd05ae 0x284c005437f8226) (w 0x5140908142875b 0xec6259835a8243 0x301413d43b7888a 0x3d4363802b005e))))) (q (q (q (q (w 0x2b6c65e8d9b01c2 0x23425d8005076e 0xdfc6158ad10626 0xbe135800a8057) (w 0x1f54195833b0d4d 0x21da135c00b000a 0x1f54005833b0656 0x1f7416b8483000a)) (q (w 0x9ee01587cf06fe 0x1f7c2848779052d 0x342c74442978f9e 0x16450683c1028e) (w 0xcac3cc887914c6 0xcac5068a64876f 0xac3e780050faa 0xedc07884bd149a))) (q (q (w 0x2354475835b042a 0x2c19d829711ea 0x1f5c16b82db05a2 0x23400287d50f32) (w 0x11441bf802b0f9e 0x116c3be845708a6 0xb5c13542978fba 0xd6c3e788d50a12)) (q (w 0xede3038ca084d7 0x824106814717c5 0x163c47f82830ec2 0x17dc1728e070f96) (w 0x155c30383b70c86 0x1c42104c7990fae 0x2c19d82090a12 0x9ec046826b0572)))) (q (q (q (w 0x1f741bf802b0f9e 0x2a046c465052e 0xc04257420993f6 0x9ee1958ac684d7) (w 0xa5e71582dd1bf1 0x2a0bec17d0015 0x9f4005417182e2 0xa06140800a84fb)) (q (w 0x2a15cc86d0015 0x9fc005433b90de 0xaae155800a84ff 0x37a141c2830015) (w 0x35c00540df84e6 0x35606a800a81af 0x2a06ec0dd0015 0xaa4005417782ee))) (q (q (w 0x99e133800a8553 0x2a134c2690015 0x5fc005417982f2 0xade13982b682ff) (w 0x612159c2730565 0x9cc0c4418584e6 0xdfe48a800a8313 0x2a1e8c9d50015)) (q (w 0x25dc00543df940e 0xfce4b0800a87e3 0x2a203c9a70015 0x2cbc0054423958a) (w 0x1116582800a887b 0x2a223cbc50015 0x2d1c005444b96aa 0x1ee03d800a897f)))))) (q (q (q (q (q (w 0x2a267c90d0015 0x273c00544d59862 0x13ae600800a89d3 0x2a284c8850015) (w 0x2c94005452d9a16 0x15ae1398d108a87 0x2a2bccc350015 0x2b24005457f9b16)) (q (w 0x169663e800a8b0f 0x2a2dace2f0015 0x387c00540f181e2 0x173672f800a8b7f) (w 0x2a2ebcb0f0015 0x7d400545f59d9a 0x9c6138800a83eb 0x2a2fbc8530015))) (q (q (w 0x16ac00545f992ea 0x189e1398c9a8b57 0x2a302c2730c09 0x9cc78e44198832) (w 0x190e478800a8c77 0x2a276c4ed0015 0x9cc170464d97be 0xb86352800a84e7)) (q (w 0x2a0aac1550015 0x95c00546559606 0x195e577800a84af 0x2a165c2cb0015) (w 0x5440054237846e 0x75e0eb800a82a3 0x2a068c0d10015 0x3cc368400b965a)))) (q (q (q (w 0x378c55740f381f2 0x171413485968cd7 0x19fe13482828b8b 0xabe21883e9055d) (w 0x1b2a340c2d10de9 0x1a6434e887d1476 0x1a4c6b18bb28d0b 0x192454088ab0dfa)) (q (w 0x1a2e52282d90c7e 0x11440de8cf70385 0x217c59d885d0982 0x1864324868b0dfa) (w 0x1a1665388510d0a 0x1c5c31184130a5d 0x2a1431086710a42 0x13fc0cd82610dc2))) (q (q (w 0x31cc2a482950522 0x1cec4d887330e8a 0x21cc39e86911622 0x66e2cf87311156) (w 0x124a23ac14908e9 0x17ac221867d0dd6 0x355a249c8ab0e56 0x14865988db719aa)) (q (w 0x14be41b8a3f1051 0x20a22f5cb83048d 0xfe616b82d507f2 0x25b233ecc290cd1) (w 0xfb458f468b832a 0x88411287a68d47 0x1a960178952844b 0x120477385330a05))))) (q (q (q (q (w 0xfb41f581248903 0x14e0298864824b 0xfae29b817f09f5 0x234a15fc2bf016d) (w 0x1a9e455887d0916 0xb7a356c11b08c9 0x28243ed8cad019e 0x1ab43e783010b96)) (q (w 0x335c5cd87608d87 0x1f6c2cf873d0c92 0x1cbc36146cb81c2 0x1341ac81b88d87) (w 0x1b2c2a081430466 0x52423884a90602 0x112a1acc6c30efa 0x36446482b702fa))) (q (q (w 0x2edc4ce86c70b1e 0x28c3cc81b10366 0x1f3c00186ad0efa 0x6c618085410fb6) (w 0x302c2a786810e4d 0x1f5426d8acb12be 0x1a8450487d70362 0x2334398891f0e7a)) (q (w 0x1f6c3e7859f0e76 0x15040c683590fa2 0x28220d8c5e10602 0x2b043ea40c38186) (w 0x120c1808541031a 0x12d43e7859f0e62 0x22c09a454f8fb6 0x30c2a781b30d8e)))) (q (q (q (w 0x1ab43be80a308f6 0x12d416f87cf0006 0x30e18085410fb6 0x85447e862b0841) (w 0x524094810d03f2 0x1b8417d87d108e2 0x1e643eb827b0656 0x172c232859f0e62)) (q (w 0x112c0bf82db05a2 0x282416b85990226 0x11ac3e541138fa6 0x4d62cf873102aa) (w 0xbb4382805d1b61 0x22ac39e869101d6 0x34f408942df8e62 0x44e2cf8731123e))) (q (q (w 0x160c16d8d770a09 0x17941958275082e 0x1f5c17782e90226 0xb7c398891f10fa) (w 0x44e50485b30b3e 0xcac2a486e111f9 0x1f5c089887318e6 0x28242cf87311156)) (q (w 0xb5c09a81f48227 0x4d608987d51412 0x323213ac3590f95 0xd4c1a78a0d0782) (w 0x119216fc4050626 0xb7c23782fb88e2 0x10c41f4842d064a 0x34b42d1873b1362))))))) (q (q (q (q (q (q (w 0x182c64c42df8946 0x1f3c0018464869f 0xc5c13a435985be 0x182c027855f0faa) (w 0x26c439884bb0bc2 0x167c0a481f50e76 0xb5c2cc835908e2 0x7d616f87cf1412)) (q (w 0x11c40fa81350fbd 0xb7c3e783590292 0x23140898248826b 0x2c7469c87d70742) (w 0x122c01687311156 0x1cec46687330e8a 0x16cc09a87d10b3e 0xd244a341f59412))) (q (q (w 0x2c7469c87d70226 0x122c01687311156 0x1cec46687330e8a 0xf8450485b30b3e) (w 0x1cc443e81f512c6 0x44e09a87d10b3e 0x167c39d88cd06e9 0x3c20fac1350fa2)) (q (w 0x99c080828302fe 0x150416b87d3035e 0x28c06181b10d8e 0x148c3e5801d0602) (w 0x103c3cc80e101d6 0x114c1af81030187 0x16643eb84c11ac6 0x233439e86491412)))) (q (q (q (w 0x1df43ef859f0e76 0x4d43e881130d5a 0xa0a0d8c1f50006 0x5fc141417d82fa) (w 0x30c42b835e82ff 0x7d40d884851a4a 0x44c3ef86ad0efa 0xc50485990fae)) (q (w 0x1f442cf873b119a 0x2045f140c3826a 0x114c26041138a5a 0x12b41d841b1890e) (w 0x92623d8c4883eb 0x8340fc82150d01 0x4a4097835f021a 0x23340d8845108ae))) (q (q (w 0x247213ac59f0e76 0xde447582ef16a2 0x9d44c38baf05b6 0x22ac46682d10362) (w 0x16cc2cf87310e76 0x1d8213ac7990fae 0xf041e583bf0136 0x1f442ab80af175e)) (q (w 0x30c3e781f5026a 0x3ec66d42df86b6 0x111c1068ba91c0e 0x1f7c16f8451025e) (w 0x16643cc844b04ea 0x111408081350fa2 0x30c3e781f505ae 0x12fa13ac35b072e))))) (q (q (q (q (w 0x9d423d8447063a 0x30c3e782d707d2 0x168c5e0872484eb 0x1f44223831305bf) (w 0xd6606187cf026a 0x1d841ac84511a99 0x1f4416b8275028e 0xb7c3b04275826a)) (q (w 0x1aba16fc1350fa2 0x51c07686c701f6 0x43c558831305be 0x9d41b58469095a) (w 0x40406187cf088a 0xa642e5846505ae 0xa6623e8be684eb 0xd1a16fc2750fba))) (q (q (w 0x1a4432481f503fa 0x167c057873d0d42 0xfa406c840b063e 0x1f7423e81350fa2) (w 0x1f7c06187cf04ea 0x94c30f435985be 0xf0405c8a6b0a72 0x120c0fa84c3010e)) (q (w 0x1b1c04a80af03fa 0x1cec46680a3028e 0xd6423e83e90f32 0x30c3e782750fba) (w 0x2e62cf81350fa2 0x1a843488649068d 0x9d43ee859f0e7a 0x1f1216fc2df0fbe)))) (q (q (q (w 0x23341a3c6b30906 0x1f3c50683e90e76 0x2e43b083cb0186 0x167c09a87d105be) (w 0x2f9c4688ef48173 0x9d43ee80c30f9e 0x17040fd81f885bf 0x1f541c785dd102a)) (q (w 0x1b1c6e781b3035e 0xf0c1a580830cea 0x130c1ec8539017e 0x17c24181f5000e) (w 0x349402c8067141a 0x42457c81fd01fa 0x23341c686931dea 0x1f2c3508649123e))) (q (q (w 0x2bc39e87310e76 0xb7c3ef85a300c6 0x1f3c1f487990fae 0x1f4413a87dd0186) (w 0x20e05c877d026a 0x3ec07a8ef50535 0xfa45c6842b0966 0x2be04187db0866)) (q (w 0x10141c5860d0bbd 0xfa425981f51dea 0x2e604187db0866 0x2bc05c80610851) (w 0x20c3ed843307d2 0x1e6417d811e80c3 0x20c3ed802b0fa2 0xac3e884a300c2)))))) (q (q (q (q (q (w 0xae04187db00c2 0x1014189892d06a1 0x1d8450681250656 0x13340a583c107aa) (w 0x143ea841b09a2 0x184c21b802b0f9e 0x11c4030c0830fb6 0x182057c5cb08ca)) (q (w 0x1f6c0578a7b08de 0x155c77a40618106 0x2343008d531172 0x20c3ed80610fa2) (w 0x183416a8406815f 0x143ea86290f96 0x20c3ed808d0f9e 0x1f4401580af0fbe))) (q (q (w 0xbfc3e740af80c2 0x2bc3be847d0056 0x1f6c03087d1011a 0x1f44046860d0106) (w 0x18604187db00c2 0x3bd41d783b90ae1 0x1834030853311ce 0x1f3c0e180830fb6)) (q (w 0x1de43ef40af8056 0x1f3c3e580610906 0x12a405787dd0056 0x2bc04687d100c2) (w 0x16aa015c0830fb6 0x10dc3ee802b05ae 0x1f6c057808d0fa2 0x2343e886130106)))) (q (q (q (w 0xae04187db015e 0x2472030c3db09a5 0x1dc41a1408383fe 0x85c424408d94fe) (w 0x1420f40af96a2 0x25bc02088a68173 0x2fe0b18e108083 0x37ea061c4731209)) (q (w 0xa0a092c753000a 0x4ca09ac15f02b6 0x285a099c0eb166e 0x2dcc5ab415f8052) (w 0x15fc40b8a410072 0x58c0118313046e 0xa442c284e709ca 0x21442ed858d1622))) (q (q (w 0x1c220d9c5430f22 0xbb43db81b31b76 0xc075884110be 0x20ac03187848367) (w 0x14a40d98823104e 0x11bc631892b0a86 0x322a0d9c61102be 0x7d630880cf1cda)) (q (w 0x10743b9848300c1 0x1a3c31f86d919ae 0x217c1768ce3166e 0xcac3088eab03ea) (w 0x1efc24a884b01d6 0x209a030c46f0f36 0x6cc03081f58f36 0x124c2dd8bac80c3))))) (q (q (q (q (w 0x22a441582ed1622 0x3844550852902d6 0x1ccc38084bb0f72 0x1cec4d88731123e) (w 0x1c0c26d882305a6 0x168439e869104b6 0x208c5888ec082d7 0xbb4495882a84eb)) (q (w 0x1c0c0b5831904ea 0x136c39e86910086 0x1684398891f04b6 0x10e03085150366) (w 0x89438285b10ad9 0xbb44c480410fde 0x1e1423b892b1056 0x22ac34882d5059a))) (q (q (w 0x168439e82d30e62 0x1840de80431046 0xf8c6a340418366 0x102021ca8f051a) (w 0x3a9a020c0610006 0x11bc46b85db0712 0x1040e181f480c3 0x175c585878482d7)) (q (w 0x208c5378d910326 0x14e42bb419380e2 0xbb42f68bf90a8a 0x1ec44158e590906) (w 0x2e6c0a583db1922 0x8f412287690c22 0x11bc33388ab0326 0x14542ce873d0e62)))) (q (q (q (w 0x5ac2cc82b50056 0x5ac5b482870082 0x149a020c0410056 0x205a0c9cb7f0c46) (w 0x6ce015807500e6 0xe92076c0d901d9 0x21f426b85470922 0x16fc01541f59156)) (q (w 0x9d6037893e844b 0x1762146c18d1279 0x14cc30684f50b16 0x14a454984e68537) (w 0x1834038847d0bbe 0x59c002882109b6 0x15aa15ac2d50f0a 0x3cc414d866b041e))) (q (q (w 0x207a107c60d000a 0x83e0de820f056a 0x14cc27d83fd0b4d 0x1e6c40e877f1a26) (w 0x8e214dc60d041e 0x58c11cc0710c5a 0x101c3fc829b056b 0x18340028821041e)) (q (w 0x19c57e80c0841f 0x2334084810315f2 0x200c72140c18c8e 0xfe41bf429b8f5e) (w 0xb7e107802b0c1a 0x8543368afd110d 0x39344158eab05da 0x207c02482cd05a6))))))))) (q (q (q (q (q (q (q (q (w 0xb7c0af825b0536 0x1fe430687a91046 0x126107802b1ad2 0x209c4718b670055) (w 0x2d445f9415f8092 0xf240d8835f0d02 0x22ac39e86a10b66 0x167c39d88cd0e62)) (q (w 0x7960f2802a841f 0xaa13ec16304f9 0x3084593417982f2 0x14b453480f08537) (w 0x135c44a42df94ee 0xbee39888ab0922 0x143c192818d14a9 0x9e217fc0eb0a1a))) (q (q (w 0xb946d88295064a 0x154407582ff0d2a 0x1cc443e873d0d22 0x12cc11542798b3e) (w 0xbfe5228dc28457 0x1c141a5c3a71111 0x20821a8c5811436 0xaac3a44359800a)) (q (w 0xcee07e833a86b7 0x4ea1b5c2530425 0xc9c17d437f812a 0x30e30880c285f7) (w 0xc2a193c0030ff1 0x27cc366838b9586 0xe3e5d48311071b 0xe2c3e1861100c1)))) (q (q (q (w 0x186185838f0862 0xc1c7cac30d99 0x4743df43a18616 0xc2c03086d10742) (w 0xe96305899880c3 0x1c5c2438b990c41 0x3c9a1d8c53116ba 0x257c60583b106f2)) (q (w 0x136c3dc8e11040a 0x1a8418986c50dca 0x247c39987010e7a 0x1cec46687311156) (w 0x29c436786c90b3e 0x1f0c03086ed0da2 0x2d444a342058616 0x2aec48e85e91246))) (q (q (w 0xc8c2d885e706e6 0x1b1410284fd0402 0x26c439888ab0626 0x29c4367859f0e76) (w 0x1f0c03086ed0da2 0xc8a100c38b0616 0xe2c3e1860d0712 0x80618582010f7e)) (q (w 0x6c65d181b11765 0xc2c0de81c3071d 0xe8410042058402 0x95403687228713) (w 0x5745d4805903be 0xe2e18582050056 0x22bc0758a010d99 0x334c1fe8c590dbe))))) (q (q (q (q (w 0x1b243e386070e8e 0x1b94102802b0402 0xc2c1c487bf000a 0x1bdc359438f8716) (w 0xd4c12a86b70e46 0xc4c191832b11da 0x1b94102802b03de 0xc2c1c487bf000a)) (q (w 0x1bb424585e10716 0xe341c7820100c2 0x205a030c3111752 0xb543bd824316ce) (w 0x103c6ab86ed0efe 0x1b420f7c06102c2 0x7bc03081610386 0xec20f7c6cd0056))) (q (q (w 0x167c39888ab040e 0x16412a81de8403 0x56c17c8bcd0e46 0x167c39e864902ba) (w 0x1c543df415d83de 0xdc20aec6cd02ba 0x8160678a951c82 0x1b3c314816b0dd9)) (q (w 0x35a437286df040a 0x1b4443a87bf000a 0x1840b081ef02ba 0x18a4367415d8d9a) (w 0x35a42e686df02c3 0x70c2408d1282d7 0x49421b86ed02d6 0xc3a9860d0a86)))) (q (q (q (w 0x5741b1836906de 0xc3a98a190d9a 0xda41b783630d9a 0x189c0e1416b82ba) (w 0x101423e80de8387 0x22345f340df8812 0x1bb431482d50d9e 0x35a436f80df086e)) (q (w 0x1d4c092816b0386 0xc3c03083110006 0x5741b1836f06d2 0xc3421740df8d9a) (w 0x16d46fd4125861e 0x2bf427186df09b6 0xd341af89e70ca6 0x130426184550786))) (q (q (w 0x233457c81250906 0x1cec07080670e02 0x168c6928bcd0e66 0x2d9c01585f50d92) (w 0xdbc1b483110d8a 0x57438a881706c6 0x95c00d8d570dda 0x37c36886cd00c2)) (q (w 0x18418888ca8037 0x1ee46148a38824b 0x302c29282011c1a 0x1cf435084db12be) (w 0x1cc448f87330e02 0x5ae2d1873b119a 0x37ec01287670dbd 0x22345f386cf02d6)))))) (q (q (q (q (q (w 0x3494015803b05aa 0x19244558b67179a 0x1cf439886a10d22 0x1b1409286c90b46) (w 0xd8c1b7830d0622 0x355c3768715102e 0xda400d80df0da2 0x6e03086cd02ba)) (q (w 0x98a012cc2d1c19 0x12cc65d40df8b8e 0x3ce07e80f2824b 0x366a0aec4a30455) (w 0x182c027416b800a 0x31e06c80c6809f 0x32a066c3610199 0x1842fc40cb801a))) (q (q (w 0x7be2a487288387 0x2fa2100c51b128d 0x5c06842058a32 0x2be10d80ae81a3) (w 0x7d2089c00d0225 0x136c01e41f58662 0x8ae1ae8398807b 0xaa128c2510055)) (q (w 0x5c4015417382e6 0x98e156802a82e3 0xaa12ac2550055 0x1d4015424b8496) (w 0x1ce039802a80eb 0xaa0bbc1770055 0x68c01542a98552 0x6960d2802a8347)))) (q (q (q (w 0xaa0d3c1a70055 0x6ac01541ad835a 0x5d60ba802a8357 0xaa0bdc17b0055) (w 0x76401541cf839e 0x6a60d4802a83b3 0xaa014c0290055 0x78c01541dd83ba)) (q (w 0xae0ef802a83c7 0x6e20dac1bd0369 0x6f40c341b9837a 0x6160de8184830f) (w 0x1e20c4c1bd0311 0x6f403b4079837a 0x77e0de82b680ef 0x20920dec1bd0ddd))) (q (q (w 0x12d43a642ad8a36 0xc2e0bc84f6856f 0x1442191c2d70035 0x73c2d443318356) (w 0x133c14b434d902e 0xd8c00d85cb04ce 0xb5c0ad836906de 0x1bb43678b230dbe)) (q (w 0x1b441a686130c0e 0x205c00d81cf14da 0x73e1e588ee82b7 0x14320dac2310369) (w 0xc442a88ddf061a 0x312c0b042978d9e 0x1437283230052 0x58600286e51e36))))) (q (q (q (q (w 0x184c78d80290b5d 0xc8c0b086ed086e 0x1b7a0b0c0050dca 0xd361918161080e) (w 0x7c41ef81b902b5 0x165c2f885c9053e 0x181c4be830f06de 0x1b7c13382ab069a)) (q (w 0x6c2e5831102c2 0x56e1918817000a 0x6c56882dd09a9 0x205c0ad86d100c2) (w 0x5865e6815b8646 0x1ed2187c5a302b5 0xb9419d434d96a2 0xb4416d834d123a))) (q (q (w 0x56c00d86c50b66 0x1b3a19dc3230552 0x99c154833b1132 0x584038832300da) (w 0xcee18787311156 0xf6c30584311969 0xd760b0806d0e46 0x25ac16882db0699)) (q (w 0x1b7c1ae86cf0b66 0x1b400d86c50676 0x1cf4350816100e2 0x58618787311156) (w 0xa54130822106a1 0x34b421742218522 0x2eac09a830d0906 0xc8c0b086ed0386)))) (q (q (q (w 0x13540ad801b07d2 0x4d600d832305ba 0x56c09a824f0da1 0xcc44be830c8387) (w 0xc440e186df0552 0xe120e1c2970646 0x10742f283e1170a 0x21f40758b3718ee)) (q (w 0x136c48f8d3b0656 0xf8457b8726849f 0xcac48f83850cbe 0x335a130c87d1a6a) (w 0x7cc1e6835f0a46 0xd546048261159e 0x93c36f862f0552 0x1b141958c550826))) (q (q (w 0x1c0439e86490646 0x26c448f887d0e66 0x70c37284db0e76 0x1b4400d85a10e62) (w 0x56a00dc15b026a 0x6e364801b16ce 0xbb438282db0441 0x2d9c18541358b66)) (q (w 0x18418883230036 0xfb4544401b82b6 0x9540a68ad280c3 0x8860d5802a8387) (w 0x93e12881750055 0x16453d8bcd10b9 0x6a148c14b017a 0x35c0be42978352))))))) (q (q (q (q (q (q (w 0x14423417d8b1e 0x151c459430d90a2 0x94412581f8861f 0xc7c06c840a8623) (w 0xcc61b0847f07d2 0xac621a86130561 0xcee29a831d09f5 0x21721a8c3e916bd)) (q (w 0xd8e3af835d85ae 0x10dc06182dd10b9 0xc741ca80870f22 0xdbe1eb843708da) (w 0x72c0cb80230c2d 0x1b544ad8d3514de 0x23e46ca80710656 0xdbe29a836e8397))) (q (q (w 0x1840ad80390125 0x19c4080808b0c6a 0xb7416d82d70f22 0xaec11180c310ba) (w 0xe7c12288510612 0xe5403e80a9015a 0x1a7431b83d50a6a 0xdbc3b982450396)) (q (w 0x209c42584e100e2 0x10dc236831d06a2 0x162c1b1817880c3 0xd8429a850309f6) (w 0x10dc236831d06ca 0x1861b280cd00c2 0x2a7203ec2590505 0xa9415182e50b26)))) (q (q (q (w 0x21f40d5818b01c2 0x97c13b408b9156 0x2a63a388348127 0x62e23d831d0819) (w 0x295a0e5c2e5176d 0x88e26e817b82f6 0xd8465882730685 0xaee190898e84ef)) (q (w 0x1cc434888ab0269 0x31a40ad41358e7a 0x2d6c1f9415b9cf2 0xfa4501431d81ba) (w 0x280c0258c4e86a3 0x6e21b1c00507d2 0x3dc45882a10462 0x159c0f1423184de))) (q (q (w 0xa3a137c2a50546 0x6ac0f1407d80fa 0x10e144804286cb 0x2b7a0dfc073037d) (w 0x285a144c2ef0a92 0xd0c3a6436f84c6 0x2ca423d8ba086e3 0xe2e0d38e528713)) (q (w 0x3c00a801902c1 0x20420b0c47308c6 0xd40c2438d893e 0xe560bc84fa871f) (w 0xe6625089df19d5 0x104c1aa831b04c1 0x247c31789b118aa 0x1cc439d870110fa))))) (q (q (q (q (w 0x98626d832b0e66 0xc6e59485350729 0x2b5c45981cd0cbd 0x173c4c8894a839b) (w 0x3c6c40343558aa2 0xed41cc439f909a 0xfa421885f30bfa 0x3c00d43a18942)) (q (w 0xf3c007c019002a 0xb24341800e802b 0x3a00cc4311536 0x311a164c49d094e) (w 0x13d21d8c1750a6e 0xed629f817582ea 0x5ce1378173052d 0xa02137c17107a1))) (q (q (w 0x3fc32a429782ee 0x9ba1dcc2a90352 0x370c1af426f8552 0xf360598e068793) (w 0x17fa0ddc2d30375 0x162c1168e070aca 0x12d4185839507d6 0xf5e21f8b0c845b)) (q (w 0xf8e42683070f15 0x3a1f9c5950505 0xd3e305834f095e 0x1021fcc09b001d) (w 0x89c692415f82be 0x19b42cf873d0c92 0xff63018908844f 0x10260d5888f1631)))) (q (q (q (w 0xd5447083d5001d 0x182c2508c950b16 0x162c6a8440b8936 0xc0414f441b8716) (w 0x3ec6e7441f8356 0xcf619e81ad00e6 0x2632204c5510811 0x1b044608c1d0622)) (q (w 0x182c24d85510952 0xf8e16a83e28843 0x8cc0dc442b85ae 0x10fe2e281f88467) (w 0x35e06b8ad50505 0x8ca134c2691385 0xc04403404d809a 0x378449281b48467))) (q (q (w 0x81e10385d0836b 0x182c24d87a3001d 0x6ec081444b8aa2 0x145a0ddc25b0e06) (w 0x484139446380da 0x1196233800e8243 0x119e06788d117ce 0x3c00d8087037d)) (q (w 0xb340dd41bf81da 0x1a444268807003e 0xb5c2cf873d0c92 0xb7a00fc4671ba6) (w 0x6c3ba8073028e 0xc4c1c1831f0e4a 0x6ee222847b088e 0xb942ff858f0505)))))) (q (q (q (q (q (w 0x42216fc1770202 0x20c48e821908c6 0x41400d82df1622 0x11140dd800f0aae) (w 0x247c32483e911aa 0x1a4439d89b10e62 0x210a10cc5a30e7a 0x45c45981f9049e)) (q (w 0x17fc0a285450ab2 0x2c4401041178b86 0x168c39e86490d22 0xb1c18d84de8043) (w 0x51408b8119001e 0x15410e802105ca 0x10bc19280330096 0x247c1f4801101f6))) (q (q (w 0x2c42d188550e62 0x213440382190f26 0xc84116405588ce 0x1544e58370822f) (w 0x1562d1873d0c92 0x2dc58982110ae9 0xefc192835300b2 0x1c943ba83d30136)) (q (w 0x5445d083110626 0x155c08287d90d82 0x21341f4821900aa 0x168c403873b1362) (w 0x10ba02ac01f08ce 0xaa108ccfd00a2 0x1d0c0e6421982f2 0x114c16884c505b6)))) (q (q (q (w 0x257c26d8c0b1b5e 0x1cf432486a10bc2 0x233442b8731123e 0x8620e6c59f0e76) (w 0xce42178051008e 0x1460a38112808f 0x954116c147037d 0x3c18d876d049f)) (q (w 0x6a163c8d5088a 0x33f410882b701ea 0x1e2412a81170432 0x3d61f482c70eba) (w 0x36b43c684510831 0x1d1438082dd039a 0x1db20e6c59f0e66 0x111400d811700a2))) (q (q (w 0x26c15f85748423 0x1d743c4803107a6 0x135418882110fb2 0x3d42ab81050d82) (w 0x2f3402c806d039a 0x3d616e846707d2 0x1c9402c84eb0edd 0xc4c1c18311179a)) (q (w 0x11ec26f84470b8a 0x26c41f4800f0636 0x7363c588d50e76 0x1b43b783d309d5) (w 0x1b041888bcd00b2 0x3d43c581cd0aae 0x7c02a859f05ba 0x1b4127876a80ab))))) (q (q (q (q (w 0x50446a8445179a 0x1daa07ac467106e 0x2f3400d806d00a2 0x5041f48105088a) (w 0x7c02a883701ea 0x4c00d401f88ce 0x73a006c017001a 0x634179401380da)) (q (w 0x38445389a905ca 0xfa42ae8337085e 0x7e006801e802f 0x1460a280110231) (w 0xf041ec8a4f0f89 0x2354007853d0aea 0x201c00b82d50f26 0x1a442a8846707d2))) (q (q (w 0xc4416b85a30e7a 0x106c2a886c103f2 0x267200bc00d003e 0x15445db86950716) (w 0x164c4704055801a 0x23540dd8283001e 0x2c241fa40f5801a 0x8410b807c820b)) (q (w 0x1e4c0828df3123a 0x1a4432489b101ea 0x1674058873d0e76 0x86403885502a2) (w 0x2edc470812d001d 0x6c141817d0b26 0x135403ec44511aa 0xfa46cb82dd0f02)))) (q (q (q (w 0xfa46cb807c81eb 0x163c0e5828e80fb 0xac0c6828304b2 0xb7426a8bcd00b2) (w 0x1a4418883e91b2e 0x7e40b8859b0e7a 0x3420d85510d82 0x1f6080807c8057)) (q (w 0x365c010802b01e9 0x7e40b881fb07d2 0x7c20d85510d82 0x860068467002e) (w 0x843c382dd106d 0x1b040fc817100fa 0x5c00f85510836 0x10fa00bc00d08ce))) (q (q (w 0x378426e81d7034e 0x5ec5b8401f801a 0x68c1ab86951d9e 0x3423381f10ab2) (w 0x17bc26c85008043 0x7e42ff826d0a8a 0x192c49c8021133a 0x5d2010c00d07d2)) (q (w 0x136c42180210a6e 0x1cc448f866309b2 0xc04233884d0b3e 0xfa407e81fd064a) (w 0x5c204801705ae 0xaa40a883f08043 0x15e4217402b8772 0x1f600683e907e2)))))))) (q (q (q (q (q (q (w 0x3dc00d80dd052d 0x99c15483b900fa 0xe8200bc0170042 0x182c00c8af5026e) (w 0x84006840a8043 0x5e5b380170043 0x10fa03ec0b303f9 0x2ca400784dd09da)) (q (w 0x50c1de80330132 0x2ce00683e9085e 0x3d60a3811301d9 0x3ec21783cd0165) (w 0x51c07a801b1b2e 0x235422283e90a5a 0x2c408240b3801a 0x5a08cce7b01eb))) (q (q (w 0x2ca45d04017896a 0x4de0d58bc2825b 0x516168820f0699 0x51c67383f90175) (w 0x146c38281a08177 0xf4c00741518a3e 0x5d612a8ce70176 0x5ee12c8ced1435)) (q (w 0x26c15e84b31d75 0x340a380fd07a6 0xf1417f835e8377 0x43409f41cb890e) (w 0x5d60a38174839b 0x4243b281cf80b2 0x73c3bb421185f2 0x85c161424f8212)))) (q (q (q (w 0x152c2f6837b0eb6 0x1dca147c2ed091a 0x73e17c8109039e 0x12341e1854719c9) (w 0x187c2c583b4852f 0x3442085330bba 0x156c1c3800e857f 0xb0e2bd85730b16)) (q (w 0x248c3ad8649039d 0x132a163c2ed0876 0x1c0c58882d308c6 0x1a444d888cd0612) (w 0x2e3c38487070d42 0x5644d742df84b6 0xf4c44081599ca2 0x2cd43a9855b0aea))) (q (q (w 0x14cc15f824b12d2 0xdf41c082df1082 0xb1c337837706e6 0x46c2e5884b052e) (w 0x217c17683e910a2 0x1b9a16fc45117ce 0x19bc22f828f1b86 0x2f9419b8158851f)) (q (w 0x5664b48b350ea6 0xa3c1b9837d078a 0x46c2e582df058e 0x2f9c42f83e910a2) (w 0x2054098428f88a2 0x1b9c35f82d31b86 0x19bc22f848d0786 0xb343da413190a2))))) (q (q (q (q (w 0x233418486b305a6 0x248c3ad87590d42 0x6ec11642c7890e 0x300a116c0a304aa) (w 0xb7e3b98e510796 0x217c21d8487045a 0x24cc3b942f397ce 0x222217fc969045a)) (q (w 0xdf417f431b8436 0xa3c40282f30262 0x2f9c42f811b0b96 0x3c1c098c71508a2) (w 0x18ec1398350851f 0xfa42198c2b190a 0x4c41478273800a 0xa3e1ae813188a2))) (q (q (w 0x3a179c9e91325 0x19bc25984ad06e6 0xbb46168297058e 0x98c403825b05aa) (w 0x114408f8a6d0906 0x34002884d10aa 0x7e413682a0858f 0xbca136c00d1c42)) (q (w 0x4c414782d7058e 0x229406687528263 0xa3e2598440819b 0xb5c428850b0cdd) (w 0x100420842c78262 0xbfe0a380870492 0x10144f180c9189d 0x21c17f82490256)))) (q (q (q (w 0xcc45a782df028e 0x212c3c883e9166a 0x114416b885d0906 0xbfc4ac40c9801a) (w 0xb7c5f2800f01da 0x562095c00d12d2 0x1234337837306fa 0x217c0958487097a)) (q (w 0x114442580c917ce 0xb5c42e83e910a2 0x19240c940c98f22 0x6241b5412b8d42) (w 0x1044535828f0c3e 0x3b4043853907b2 0xb7c2598b35028e 0xb5c42e84510906))) (q (q (w 0x21e00681310f22 0x3b616b8e6710b9 0x2ec1df804b00ed 0x93405083d30ab6) (w 0x25a470e812d0062 0x22ac4fa4031801a 0x6c31f80950242 0x3640698109169e)) (q (w 0x59c4fc88048097 0xc4c0f4884112f6 0x345d08e1d0062 0x31141e282c68063) (w 0x114416f80310096 0x217c038879110ba 0xb5c064808701da 0x27ac1b640318262)))))) (q (q (q (w 0x12f4246866f06fa 0x3b442f8031090e 0xb5c428813100e2 0xe3c279403185aa) (w 0x14cc3d7858b13e6 0xb5c38a884c8097 0x5ea043c031000a 0x3fc66286ff1156)) (q (w 0xc8c40381d112e2 0x278434684830626 0x47c1218433190a 0x267a050c00d07d2) (w 0xbcc050860d1232 0x4c416b8031010e 0xa3c121408788a2 0x342288843023e))) (q (q (w 0x21c16b80310e2a 0x21c2288272810f 0x183402540318062 0x21e183882e8097) (w 0x8c2050c03107b9 0x25ea008c0050022 0x51c1f784ad00fa 0x1cbc402407d801a)) (w 0xf3c04687528193 0x10c427e81ed07aa 0x2360508031106a 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,16979533911),(2,2040039),(3,3173083187703512612868),(4,4685968444013859799102),(5,990910679371456564),(6,163),(7,14631420108),(8,9187446923794593243177),(9,66526963613713),(10,123709689569484),(11,17114521721),(12,140752589611168),(13,9798992004),(15,9408879935013968576552),(16,17114603735),(18,1000293939048533692663571324978),(19,7674764365205163180177),(20,136901613223976),(21,9298127387683134537768),(22,114860939934234693262360653),(23,12013690932),(24,968339897092644917),(25,15436669071),(27,59243416400319521383055493),(30,1612442605139566599),(31,123709487816756),(32,1139536065151549495),(33,56830784629256706962842096296255610884),(34,122060287959187),(35,4645221509601186605065140856848424),(36,139104932773974),(37,76473745600619275146928169),(38,126455045546025),(39,1148541614803247264),(40,549711270910478342657527627911),(41,896320791733747847),(42,9408879931164336685096),(46,93695846661227923003334678),(48,1031448024290271352),(49,572023680243523613),(50,1711436586065436741),(57,79723788034088),(58,79723788017704),(59,75325540171817),(60,9664798761),(61,125358822285364),(62,69521315270119999340257425),(65,8120680493),(67,1139537160098857056),(69,1022608294705032899583736995880),(70,7932807082814215004213),(72,17047003262),(73,169328347742227),(75,71938096854073946101915783),(79,855784546460033047),(80,1121514512769065013),(81,12282208403),(84,1148541064778285152),(87,14094924830806597050415),(88,8120623111),(89,77077470609135694175674420),(90,124832438024648248009343016),(92,136904298946775),(93,8043717261627418091656),(95,1603372183966228548),(96,15827878430676097622045),(97,16980385997),(99,981903479848280197),(100,1117016417075396662),(101,7674683292164526555269),(102,9150625517982573060216),(103,17114833101),(104,77077212075463598836686900),(106,10000425012),(107,8117369121137342062644),(109,563003285842878534),(110,10000310324),(111,120960977658043),(119,12102523333613012975620),(120,9408623198495906701364),(121,100615448461398),(122,222669896097847),(128,10537312308),(130,1824111788833562630),(137,77076658673141387415822388),(138,4686036005705455714380),(139,77077470577581358114570280),(140,96724396290845444044824605),(142,2040033),(143,1121518367771648162),(145,77078245444445487419154622),(146,118761685901447),(147,986376289861664908),(149,130870905923689030699073542),(153,47833453936695),(154,13909417057456000262166),(155,1148544911861538856),(156,8228184702363708260488),(159,932349587209011350),(160,123155772317792),(162,519972560685230352111480373851512631558184),(168,210015244607574),(169,139102717714579),(170,127008962437172),(171,193520556802065),(173,4381532844222993537424536546345080),(174,122609976574048),(175,1139534415144861751),(176,1139534415615680718),(178,13909308957866978517030),(181,136904097587406),(182,10773132750418941878276),(183,93098061459254595981475844),(184,95118829191208),(185,455617249196583936362812604456),(186,981871040161447976),(187,90718635196456),(188,125905154768936),(190,1130498624762978356),(191,1031422182813761588),(192,117658214178902),(193,153946661453920),(194,774709854475821097),(195,1026915284114505769),(197,1031443075682246804),(199,120411020042388),(205,2576175541247500705901034825154582),(206,10846928735012546469894),(207,38387859362267956112711720),(208,7181353014),(209,100617059360808),(210,96218475716648),(211,127005338427432),(212,100616522227752),(213,127005875298344),(214,127004801294376),(216,520009945263184050020176301467082112221228),(217,9150242665829321605160),(218,9408879935012694573097),(219,262473817026211139638289022980),(220,1035923583015108649),(221,968387731620339857),(222,101717039816745),(223,4422097670079130550668317504446504),(224,1139534415682797773),(225,8301741978034784763944),(226,139103724937380),(229,6490685541978626338277417627852841),(230,7637807833260030664854),(231,10331293693842241290280),(233,4686036005155699957847),(234,436900843653201937),(235,127008962355252),(236,101715899654184),(237,572017632325853239),(238,828759099600830504),(239,136351857418281),(240,47832917008437),(241,828759099600601128),(242,828759099466383400),(243,1139537714687459534),(247,4686022490508392587311),(249,1540300898462031959),(250,15237582630763155349583),(251,1823980390281453574),(252,102266259734690),(254,999917328870719671),(256,4095636601008770613294),(258,4021840617514677665836),(259,1711436586065559597),(260,136901479669812),(261,10330654112321108541458),(263,38388007003776739223126033),(264,10331158566062210334760),(268,8449401510561984184360),(270,66527366266927),(271,1052357243690982082456530075695),(272,8523220017553651859496),(273,127008962027560),(274,125906362728488),(275,36573917014325177474203692),(277,945824578020966750568317640748),(278,8043748790673100382248),(279,139654889193525),(281,1148556456263385142),(282,8818507533770757832839),(283,11007057972),(284,56628540153892),(289,136903963369668),(292,923325895078477969),(293,11879702568),(295,84634179300884525567246352),(296,11879686184),(298,11879456808),(299,1139528916379344948),(302,14094753694022032089135),(304,113945907641191959571914806),(305,136901614297128),(306,14646976032994075500562),(307,12282388532),(308,1017933926738911284),(309,140754602909879),(310,828762948428464278),(311,100616924201000),(312,125906430500916),(314,34087612235793),(315,69521204567149655117496373),(316,9408879931159705477175),(317,572023680042459191),(318,101167015559205),(319,101167016345652),(320,828760198978109492),(321,97867541938228),(322,101166076821556),(324,1720444885033345071),(326,1396207702229049394),(327,125909048418501),(328,76170628607400296552956028),(331,572013784035090494),(332,17114833053),(333,11474338738489728098345),(334,1031445275443699845),(340,101717106917416),(341,136901614297140),(342,812126751030109872368464019474),(343,8449622216636043550926),(344,1121520017173307552),(345,136351858475061),(346,90716621955113),(347,140202162569366),(348,828757449729155124),(349,1031443076353261701),(350,7674624745370176069774),(351,76473708666573438824775720),(352,262462330902642123870004674578),(353,77380513783836690148098223),(354,63475837256996001871011892),(356,9445746398265492471968),(357,1031443624028831796),(367,1116971880478941278),(368,1031425481684066356),(369,37480611379034499618013212),(376,1720444884026351671),(378,71939609653742069299576980),(380,2293777),(381,113949375732673804147286095),(385,101167016222772),(386,138003206406292),(389,1031448572635545640),(390,8053940326),(391,13208440770560342483014),(392,102266460979240),(395,124833692506833000094949431),(397,4095636594410358448172),(398,1121514516997251124),(403,1139528365683712054),(406,6308945927),(409,1860047126156468231),(410,32039854985043496916934660),(413,15369609380),(414,1040449721154461736),(415,126458200178887),(416,1144002826575265808),(417,126457663250566),(418,589328980125787105439928926342),(419,933513183026348575589851602952),(420,15238595941778422685775),(421,4095636603756207259692),(422,7748194942241065057763209997778960),(423,140202833707198),(426,77380661425344374216720546),(428,136903559790678),(429,1148554809278128180),(430,138555109081141),(433,1121515068900688009),(434,8523224525002375233576),(435,1824111783464550406),(436,932334193106534532),(438,180325276221481),(439,139104932519976),(442,193520556761167),(443,37480611536681379645997084),(445,572017632124321840),(447,7010483408622471749767),(450,886403153092134329877170602060),(452,69219046921740840957354132),(453,127008761045032),(454,9445746396616225120463),(457,138554371768461),(458,1062975419294580776),(460,77077507516135194125549774),(461,120407261946004),(463,9298194941127789568041),(465,16980476123),(466,17114800353),(468,1842030525603495980),(469,463918595073040422),(470,1121500773102043188),(472,127008962355240),(475,140204444344510),(476,968374534258720808),(477,1139537163924217958),(484,3911115110478942478382),(488,101167352021044),(491,1860040528415645746),(495,136901479923764),(497,1035951617675673653),(498,1013430327178879126),(499,1751949738842415122),(501,125907236134964),(504,101167351889972),(505,116009483796532),(506,222669895254022),(507,1333121018595975206),(509,571996005891846866384056254519),(510,140204713033943),(515,140754199961652),(521,180326685523973),(525,1148544913472086056),(527,9408879910273146044456),(528,1148544913673306152),(529,828762948495392820),(530,235851754471441),(533,126458937524277),(542,1139529467074682932),(546,118208037281844),(548,26642366473),(549,1148544913942257870),(550,42207532655818064223487422742362464392),(551,2695441),(558,32040076413534073967443996),(561,1807988108998335414281),(562,139103053660364),(565,15238051006225121468471),(570,1153045214564819101),(583,9408956492909435781240),(586,139103723774005),(587,8523409190731657134287),(589,140203236532443),(590,1153045214363582624),(597,9408965495159814340742),(600,138001058529332),(607,8412706204989036666932),(611,99140108531157698039382057),(612,1333121018059104264),(613,1585447395251560456),(615,101167016419380),(623,15436906723),(625,881501563282706316697627066372),(628,1121500773101920308),(631,9371981886633818906665),(636,567044850418962585529831628948),(644,8412548518521824772136),(649,127008023109798),(650,1139536064412590180),(656,16980386007),(663,1134975282261442614),(673,140754468184116),(678,115465919361883271307444302),(687,1148544913942167758),(688,140204511453359),(689,628945781760990156851004973196),(692,1540284404982276118),(695,125354795573348),(700,896305396288897076),(707,626473526762809309505466318900),(708,1878068121400131634),(722,9408839381174766108724),(725,1153058408301518900),(731,1144037465621446861),(745,53332153065480),(746,100066027552821),(747,139100570230836),(753,126035202667773253900558386),(757,91888692688094768088285189),(763,1148557009911996468),(770,64986514884640426391511093),(772,140204444491933),(775,1139547610023682263),(780,1788082989532782610),(781,436899746087575560),(782,2891784),(784,1751958533056086060),(785,222652312633348),(786,224851335888900),(788,572013784035156023),(789,1769972931565568044),(791,15237474529527617470473),(792,3547445),(793,137454121574547),(794,3318031),(796,436896997912526856),(798,15975164124848787365896),(801,12349235252),(803,3514649),(804,3547417),(806,125909249400884),(807,3252517),(811,136903694671924),(813,3350823),(816,3948067158065498464297),(819,3547433),(820,871547570499917315161912098860),(822,1783483730447679532),(824,1819512527466643500),(825,767611684168060962188527058950),(826,1824016129241759820),(829,1373656166504710220),(830,67299307009266404275240643420846669868),(831,102815344263220),(832,224858517356590),(833,1153045214162165920),(834,982999349021063523815769055261),(835,1585447395251576900),(836,122602056810537),(837,4686022494356817502249),(840,3547447),(841,1585336894333083677),(842,1148548762098712766),(843,4686035998007800348727),(845,1040435979809603719),(848,3547457),(849,1026939472229589124),(850,707147614802567220),(851,15237582622516415488022),(852,3318085),(853,84628497113693737793691656),(857,193520556818449),(858,138555176222816),(859,3481929),(860,197367706468360),(862,1837518131762454546),(864,140203706269883),(873,1139547610023649464),(875,138555175993397),(876,3514711),(880,572025880273592390),(881,56628540227591),(884,255045270354460631542750691368),(889,53332622835729),(896,3416421),(897,1396172513025081391),(898,1720444884832075831),(901,1071983720074371111),(903,3449191),(905,1117016417478754424),(906,16980582615),(914,180326417072145),(917,1860053722890649650),(918,140754468692184),(919,15101255863),(923,1040449725517127830),(930,3416445),(931,17114800344),(933,1860056471401062422),(935,572010484828921904),(936,991249),(937,1117012568181407864),(945,7969961829217642086441),(956,572025878461734967),(959,1026874047126208553),(961,1724939137335443543),(967,61961359370360222938153004),(973,16980582625),(975,5369282568),(983,1153060609606852828),(985,572010484828921909),(992,140754468700333),(998,188022797295635),(1004,1135030266232430748),(1034,1819524075560099884),(1035,1116972980930379896),(1037,140754468831389),(1049,8522967785732781359159),(1067,193522435891277),(1069,7139717697535322627802981325979692),(1076,2892057),(1077,31133566412661803815411720),(1080,1585335794821365789),(1081,1720444885033271358),(1083,51682885550102),(1084,423386198426435592),(1086,3383639),(1089,3383607),(1091,34088551882774),(1092,4095636594410358423596),(1093,4612235513113774637133),(1094,139103053660188),(1095,130857387319462),(1096,18791194679),(1097,436900846270488598),(1101,12655038443398636167190),(1104,67102135271651103778979985),(1105,138003475005588),(1106,127008962699471),(1109,3383679),(1114,11437553349376742924335),(1115,113260906021007),(1116,140754603188444),(1117,37782842978067640651989036),(1118,4686022494356415168604),(1119,210562987049040),(1121,470472832268456805746699124823),(1122,1585336894333091927),(1124,1148519072331612310),(1126,3514721),(1130,17114554525),(1133,1720444884831944759),(1136,1148544913740849359),(1138,169328482099236),(1140,2924897),(1141,32039854985043497118449708),(1145,3375112),(1146,53332153065494),(1147,2751758353),(1149,124825649622825273462874167),(1150,38388006936216696827510830),(1152,34087612104721),(1153,3416373),(1154,140754468700365),(1155,140754468577437),(1160,1148522920622260386),(1165,3547153),(1166,8120680496),(1167,3383655),(1169,1720444883154198590),(1170,140203236565127),(1175,9445868003702574022853),(1180,9445881505702342918306),(1181,138550679355445),(1182,1396185707164614694),(1184,125909249663172),(1191,436899746759098376),(1192,436900846270726152),(1194,123315045764145496264917068),(1196,8523395679932774629508),(1198,222108462727197),(1199,1612464595372122159),(1203,262474420123940274566078980100),(1204,139102919516317),(1205,175930383720496),(1208,13134545706772720951337),(1209,4686022487209388245054),(1212,1720444885033271351),(1219,1711437685778645084),(1220,1396185707164639270),(1221,124830114095222515898785879),(1226,1585336894333091919),(1227,1026944424730042468),(1228,17181909217),(1230,1148555905367113890),(1234,8117504253867792375965),(1237,138548935098421),(1238,1153060606586519697),(1240,3514697),(1242,120411020517526),(1245,218254266122244),(1247,6510313489),(1248,8486511197877111808041),(1252,7674638256168252850309),(1256,140754468946077),(1259,120957017759891),(1260,1860040527677186103),(1262,436899746759081992),(1266,3800466180030908203016),(1267,1783483732595425356),(1271,436900845599203336),(1273,139103590695076),(1280,38085775467805539186163720),(1285,1126004372998119581),(1288,53332488617992),(1291,16980582584),(1292,16980582616),(1294,14093884496543895789647),(1295,279253416017051656),(1296,7047228249940882546696),(1297,572008835561480233),(1298,3481897),(1299,216195324652470280),(1302,1148555359906676919),(1303,153937466695687),(1304,1819524075560099869),(1306,140203706245310),(1309,3449113),(1310,2629913),(1313,4464571480832150511656),(1314,175930383654953),(1326,141303955308597),(1327,18790817814),(1334,16711868600),(1337,140754200305848),(1338,136904298913976),(1340,16711950520),(1342,1135044009791570044),(1344,1265581320789745743),(1345,140204712927415),(1346,38387490413869084560539692),(1350,14093884495994609393686),(1353,2924552),(1355,9445746397715736682656),(1356,9445746394417134698656),(1363,1612398074918617126),(1364,572025880273731646),(1365,123709958054038),(1368,120960977502356),(1371,126457864577158),(1381,1612349146651205670),(1383,124828380101258145113579607),(1388,1612345298226176038),(1389,136904097587350),(1391,1720444885033402430),(1392,100066028134454),(1393,138550680191030),(1394,9445881505702812680354),(1395,126454307201126),(1396,138553901416550),(1400,139104932864184),(1404,193520556679197),(1405,55617339782627599774916695),(1406,218256749289476),(1407,139104060407987),(1416,170428463505427),(1417,108313439338637),(1420,1148536114761842854),(1422,14093884498192760496175),(1423,1026939476390346884),(1425,572025878663061559),(1428,125908712800453),(1435,15237402456538739040278),(1436,14094708658021262041135),(1439,136351858475049),(1441,13023973324872827199510),(1442,53332622934057),(1444,102266460979345),(1446,136349911851128),(1448,1720444884831576111),(1452,1144032512986611838),(1456,1639378441399271473),(1459,991273),(1462,855784546461073543),(1463,37782842978067640652087342),(1465,1396146124343336982),(1466,210564999929897),(1467,139103322087600),(1474,1612345298024915023),(1476,8120352776),(1478,136904097587398),(1479,1603340847884836932),(1480,119696643221691613122904093),(1482,175926021578769),(1483,210015244607582),(1484,210015244501051),(1485,140202833838225),(1486,140754468946145),(1488,120960709066900),(1489,14094897809210108289103),(1490,9371765713852779126825),(1499,1148555359436914878),(1502,1265537886321950728),(1503,26391030824968),(1507,69827108929583),(1508,968378385771675814),(1510,991240),(1512,14093884496543492988990),(1515,76170591758970140002320532),(1522,127008023109777),(1523,17114833116),(1528,14610393321811267543116),(1530,127008761110703),(1531,17114833069),(1532,981902380337037398),(1533,74959341374829862012354568),(1535,140754603163823),(1539,140754468774075),(1541,13209454080476299665487),(1545,180333127974920),(1547,17114800343),(1551,8412697201091672653972),(1553,2555893127110045134517148888711244),(1556,14942434715138039472204),(1561,3375225),(1569,1148556458747240655),(1573,17114800312),(1575,118761685827734),(1578,1603350193599430733),(1592,563003285842878486),(1593,572025880273862718),(1599,115457101791187840623108118),(1602,120960776290437),(1607,140203236532407),(1609,8301967182757513920662),(1610,1153061709118496990),(1614,1387164214124494853),(1615,1153061708313141438),(1617,139105000063133),(1619,6308945939),(1620,972895731106570390),(1622,1148557009912316094),(1625,34088082022438),(1630,136904097587335),(1633,16711950552),(1643,18790662161),(1646,3506297),(1649,1396185709312139317),(1651,7563957791726800871560),(1656,1148518522240155798),(1659,140204712960220),(1663,162730472669201),(1670,140754468692125),(1674,886453927976544622506294968326),(1682,991254),(1683,1153060608667254963),(1686,1237113),(1688,18790817809),(1690,188023401275411),(1692,14093884498193632993367),(1705,1148557009912447198),(1709,1720444884026613847),(1710,314468810017979606455237853228),(1712,124809335308436),(1713,193520556818509),(1721,1134986279256858705),(1723,262460819745340580137078677510),(1735,139103120875677),(1737,130857387704455),(1738,1477237308465381417),(1739,1040453574143393927),(1740,140753327480999),(1742,3375126),(1745,14094852773212156780599),(1747,1022421581300023446),(1751,4612163449471147540526),(1752,1697904892972613687),(1759,8120885303),(1760,175925551816745),(1762,633900261816956552704962044024),(1763,119688342114800850189107244),(1764,15237582618667923464254),(1768,140203236565190),(1772,9335079443514820132892),(1773,1216014784571498502),(1795,140200551743650),(1801,1153061706232332450),(1808,105015642783906),(1814,140754603188381),(1818,1008906931979452512),(1821,1477231810236153864),(1823,9335065933273747808416),(1824,140204713124047),(1827,1860056473280561207),(1829,1116993323036344440),(1832,136349106503689),(1833,127008761045158),(1835,1117016417612955768),(1836,1139534415548506272),(1837,1148554259388268664),(1840,1720444885033271343),(1849,127001042673703),(1853,14906410421715883859997),(1854,1135007721545826428),(1855,1540300897656692758),(1863,8523220015354763034774),(1866,1148540514217672758),(1877,1153060607593136290),(1878,139102919524548),(1880,1148557009844887672),(1883,945824577910272770929064509484),(1890,1139547060535492704),(1891,1333121018059104261),(1896,1148557008100360354),(1897,633900261816956547207403905144),(1903,1035907085978312785),(1908,140754468757724),(1910,55528894382121),(1923,136349911810101),(1925,193520556818511),(1926,1603336999258103813),(1933,56630687752233),(1936,8781690558432586162184),(1938,8412634140247971733645),(1941,5152286701149666038394332898271368),(1944,17114833125),(1947,13909998093276254232631)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2733144 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x212c2518c8512b1 0x10c41f48451011a 0x340508031106a 0x11d471f800e811b) (w 0x34e30884a30292 0x3a076c0730035 0x524027860b08ea 0x2840468b4c809f)) (q (w 0xc42188834811b 0xe3400741218142 0x4b630881c10e5a 0x484096808d10b9) (w 0x28401888350946 0xf2c379403188a2 0x1ebc29982c2811b 0x25c40388a928143))) (q (q (w 0xf0c45f8a1c8243 0x1dcc72889ee8263 0x126424f82ae82b3 0x11ec234800e82f7) (w 0x39441e58a108313 0xf141e441938ee6 0x25ac2628995042e 0x1a7c37e89891246)) (q (w 0x191c32488831156 0x73a0e0c2ed0c7e 0x70416b885d12d2 0xd720e7c8510062) (w 0x20d40e7885f0532 0x7464b4822c839f 0x20d4018819306ba 0x64e78381cf100a)))) (q (q (q (w 0xa641e181cb10bd 0x1a7c37e885d098a 0x424323864905ae 0x21440188071168a) (w 0x64e7838193106a 0x3a0e7c389001d 0x13415341ed936a 0xce01981fd0b2a)) (q (w 0x2672026c00d03f1 0x3448841f9801a 0x8b60068ae4842f 0x15e2118c00d06d1) (w 0x342c34273801a 0xabe0068e20854f 0x3a3a078c00d01e1 0x3475542c3801a))) (q (q (w 0xbce00688a0858f 0x381a17fc00d12b1 0x3449c4307801a 0x47e006811e8647) (w 0x3b42198c00d1691 0x347094337801a 0x56e006815a8673 0xd52188c00d0621)) (q (w 0x342104351801a 0x36006811686ab 0x10c4237817b0259 0x4b65a6885c822f) (w 0x64e1ae85210325 0x50e07e80330285 0x6460c880af0391 0x8c20e4ca3d0395))))) (q (q (q (q (w 0x11ec13b41cb824a 0x11b400742318486 0xfda0bdc49f02f6 0x7fc3228967144a) (w 0x2efc0848eed0632 0x48603881670242 0x9213bc2d71099 0x19c56d86230906)) (q (w 0x221c08480e101c6 0x218442a82ed0382 0x24ec16b825b0dc6 0x1b5c012c00504ee) (w 0x10cc5368a1904c6 0x2d140e4810881c7 0x21840e0c3c300e2 0xb5c20782870342))) (q (q (w 0x10cc50c83e90ec6 0x7260718a6d037a 0x313c0ae828f0461 0x6f40e480fd15b6) (w 0x141f4843314da 0x94c17941c981c6 0x64a03ec4ad00fa 0x7043b142318e2a)) (q (w 0xfa401880250c0a 0x38c11881930866 0x2112012c0310326 0x9442788590242) (w 0x64c07181c9000a 0xb543c540258062 0x29e43fd4031810e 0x64c11886d6810f)))) (q (q (q (w 0x960c98c17004a 0x4fc04b810d0099 0xaf44e48e4b102e 0x3b4a071c3d30136) (w 0x1aca09fc361079e 0x8020c9ccd710d2 0x2a0445586a7163a 0x369c4f941c18c7e)) (q (w 0x8ec152823503b2 0x6c17e81a3013a 0x138414e82bf1c96 0x3ab20d1c47d02a6) (w 0x2ec05e8ce71e4a 0x1ba40a383c10366 0x68c42084db02b2 0x20140a988270656))) (q (q (w 0x170417b8a0a8177 0x122c40280bb0622 0xcda05dc8270c52 0x2f642f80cf1cb6) (w 0x2ee42e847d0176 0x54e02c81751ca1 0x9421c82d70175 0x212c41a82d50f22)) (q (w 0x209c24a835c8177 0x2d1205dc0bb004a 0x4ac36d41a386ee 0x254407281a303e6) (w 0xcac245832d10f2 0x2f4095c0710ba6 0x212c16a879108fa 0x209c428885d092a)))))) (q (q (q (q (q (w 0xb5c05d8835004a 0x2f619083048177 0x1e446c784751b89 0x2ec308846f05aa) (w 0x1d4a0e4c85d0906 0x2ddc0ecce571b1e 0x3c1c163813f0496 0x217405d861108de)) (q (w 0x18446188408463 0x76429c86831a4e 0x11bc0a4813f05fa 0x201478382c70c22) (w 0x72411881df1e36 0x125423786111096 0x2ec012882710ba 0x2354027406185ae))) (q (q (w 0xbf4649404f88e2 0xc0423a834e8177 0x6ac161413f8c16 0x76644488bc8393) (w 0x1be03783cb13c9 0x6a0efc2fd1e55 0x12a409f410b8216 0x8c60248828827f)) (q (w 0x253a11ac87d0ad1 0x4c211dc457078a 0x49c0ba429d891a 0x8c215fc0750102) (w 0xb0e030802505ae 0x3c5948d611281 0x181c1358301076e 0xc1613185a885ef)))) (q (q (q (w 0x7940ef817304d9 0x1d4076417384aa 0x6a0b9c17303bf 0xf4c1a241e5857e) (w 0x3c04c80730ab6 0x26b46c782c702ea 0x120c35a847d04aa 0x107416b87870ed6)) (q (w 0x9419582d519ae 0x14417864701d6 0x1b64348875b1b46 0x1841618ce30d1e) (w 0xb5414c878a857f 0x184002884d109e 0x10c64e8844866f 0x363c16982930142))) (q (q (w 0x240c441887d0496 0x190431f82c70906 0x40c23e81e110ee 0x96c43088590f2a) (w 0x3ac19b82d50656 0x1e3c00740438586 0x155c0fd88550b86 0x17f41168cad0bf6)) (q (w 0xbac24184850912 0x78443b82e505ce 0x28616180eb00c2 0x28435a8e2d0f0d) (w 0xcdc16a832b0086 0x27ca021c0610586 0x10a050c7af0b16 0x118a021c2d7057e))))) (q (q (q (q (w 0x18fc184810905a6 0x7862458dc90d32 0x4ec03a80730215 0x2640f082e5089a) (w 0x329c0708765028e 0x17840128877011a 0xb543c0832b0916 0x1fec03080050ffe)) (q (w 0xb1c12582150586 0x42e16a878108fa 0x354c45c855708c9 0x20240678e95019e) (w 0x10c03088070216 0x2664030404385ae 0x10e03083050086 0xb5c40387b30d69))) (q (q (w 0x18416180430c1a 0x42e030804314ba 0x1dd40a380a302e5 0x122c43b808d01c2) (w 0x213419582d50f26 0x181c00280250d6a 0xb0c02186130c1a 0xb5c030810b04c6)) (q (w 0x10e030804314ba 0x12741648a97001d 0x4aa046c4370d06 0x1ecc3ff880105ae) (w 0xc413b410b85aa 0x1416180430216 0x3c6c043403180c2 0x6f4002810b0062)))) (q (q (q (w 0xc603082c30086 0x21e0078b291281 0x1840028c4b109d 0x42e02181bd0062) (w 0x42c78d8c4b1011 0x6f4161803100c2 0x8d40d140318086 0x23d452f88930c7e)) (q (w 0x25c00d410b85aa 0x3c1d7855b0196 0xbcc09d85b7021e 0x1dbc0a3824d0132) (w 0x28c41d816703aa 0x7a40f8804b055e 0x11f408582c701c2 0xc401285cb0c1a))) (q (q (w 0x1e2c24584bb0bc2 0xb0c021884705aa 0x1413b8061000a 0x524046402580c2) (w 0x184c16a878b0097 0x1840028025105e 0x184306881a804b 0xb54095408d8a66)) (q (w 0x14743c18b96812f 0xb5c04b40998a36 0x1e1a04bc48b0132 0x184306808d1332) (w 0x20b402587888197 0x9404b82d50196 0x18430682c30086 0x32e01280430242))))))) (q (q (q (q (q (q (w 0x14dc04285630ae5 0x1b5a085c1e904a6 0x9404b80610196 0x20c2065c2c30086) (w 0x10c04b80cb023a 0x9601282c300c2 0x9ac00780cf04ed 0x181c0188301076e)) (q (w 0x1840028025109e 0x1e54046822e812f 0x96012884505aa 0x1e4c67b8e411119) (w 0x6141e089a48197 0xbdc19d80d90f3e 0xedc5948189001e 0x32c046823304d6))) (q (q (w 0x10c0388031050e 0x1e22018c0610c0e 0xb5401888430532 0xb0c04b832b05ae) (w 0x19840904025804a 0x25c1958043004a 0x184c02540258586 0x10e351801a8063)) (q (w 0x92025c2af0541 0x1b41a340619486 0x25e5b38024811b 0x4e66b84150025) (w 0x1e12065c3bb1099 0x2162067c7930006 0x147c28d81a10e0a 0x4861e5834681b3)))) (q (q (q (w 0x772095c19f0ed5 0x246c0958255051a 0x18c434888e502c6 0x96c01285a30e7a) (w 0x4ae01285990566 0x19242ea89690421 0x4ac3fc88070e7a 0x20a2095c0250b46)) (q (w 0x37c188413b82be 0x144c0ee8161001e 0x96c061893d031a 0x18c447281630d22) (w 0x30e01285a30e7a 0x63406fc25503b9 0x30c17c893d0eea 0x18c432488e502c6))) (q (q (w 0x168c39e869104b6 0x25a406940c3804a 0x10ac15980c281a7 0x4ac01285990276) (w 0x1fe429088068187 0x93a061c12b0186 0x1e544b486491236 0x1cf400b886105aa)) (q (w 0x33a095c0250b46 0x180c16a85bd13a2 0x9409588291056 0x1fe400b8808819f) (w 0x30e06180ce8257 0x7443b78edf0119 0x20bc42682d50f16 0x942d1873b119a))))) (q (q (q (q (w 0x9440e4408d87d2 0x1c04981630442 0x16402f806701c2 0x18c432481091a4a) (w 0xa1c01285a30e7a 0x236061808d0127 0x30c04680930195 0x30c397808d804a)) (q (w 0xb1c774838a8127 0xb54308878508ee 0x2341f180931052 0x208c00b80d8811b) (w 0x168c39888ab011a 0x5c414408d804a 0x6ac4c5409390c2 0x103c0658061100e))) (q (q (w 0x30e012859f0e62 0x1cf43488ce3100d 0x7220afc0250b3e 0xa4404080851cfa) (w 0x920b0c3db04aa 0x5843ba41678ea2 0x20dc0af89ab02ce 0x103c06580030186)) (q (w 0x12aa061c025011a 0x223c2c5823300a6 0x201c0d581370a1e 0x32c430855100c2) (w 0xc0618025081e 0x945b38025011a 0x1c845f8854c80c3 0x146c69c8830811b)))) (q (q (q (w 0x18616b80608187 0x1cec466806d0241 0x207400b88388243 0x63406f8776826f) (w 0x561ea801481bf 0x239410182cd044d 0x1a4439c825b043e 0x22ac0a8891f0c62)) (q (w 0x942cd873d0e62 0x2b2c2f1891c82bf 0x19e40b7824709b6 0x19b43158d770c9e) (w 0x2bc5e34161804a 0x3140b040af804a 0x1ccc00382cd04be 0x57c17c81510c62))) (q (q (w 0x1cf416986490206 0x2bc5e6806700be 0x166c398891f1156 0x3ba003c061004a) (w 0x188c224832f007a 0x1924338866d0d52 0x26c4398891f0e7a 0x3a02fc59b0e76)) (q (w 0xb4402f40af9cb2 0x166c39888ab0512 0x1e00380ce80bf 0x316411801710b1) (w 0x20da003c2d7000d 0xc9c40340cf8006 0x136c328816e81df 0x19c31786230b0a)))))) (q (q (q (q (q (w 0x22440818bcd01d2 0x34d439e86310c92 0x942cd873110fa 0x1e04b8061000e) (w 0x1a4c6148f0b0ce9 0x22940f3402595f2 0x19e23c846480c3 0x1924081803b1799)) (q (w 0x207a01dc5a30e7a 0x2f2204bc845002e 0x5c3c24103855e 0x115c4aa415f8f2a) (w 0x1942958b8e82c3 0x13e254804e82cf 0xf3c25283511929 0x1520b7c60b0896))) (q (q (w 0x157c1d883b3060e 0x13fc38240559ba2 0xabc0e6804c82e7 0x26e04d83d3057a) (w 0x6161cd8249001d 0x204157837f0035 0x28c0878127010a 0xbcc6b084f88103)) (q (w 0x62404084b91652 0x49e012895c8103 0x118c17884ff1825 0x2ce4171893d0616) (w 0x20c58882590b26 0x22ac4d8828312d6 0x1cc439d86a10d22 0x21542cd80630e7a)))) (q (q (q (w 0x1c0bc809305da 0x6f600382688347 0xe2c1858b29009a 0x1c26e81d7114a) (w 0x68c08087928393 0x21540e4884d00c6 0x2d9c00380931052 0x6ec03e81ce8347)) (q (w 0x1f600380fd02aa 0x68c4038b670055 0x1aaa015c0071052 0xaa46ca8d6300e2) (w 0x192456789b1119a 0x166c39e87310e76 0x32c6df80ef0916 0x3bc0aa8007081e))) (q (q (w 0xac20784e11b7e 0x15a415641a3800e 0x21f447d89b11a6a 0x36c4398873b05d6) (w 0x3ac47a832b0b36 0x7c1f683fa8377 0x1c4928dd10446 0x37441d98278803f)) (q (w 0x103c0dd80cb0abe 0x7360d188610056 0x99c46482e11cf9 0x2d9c15441cf800e) (w 0x103c0e680ef039e 0x1c0d188610056 0x73679b85a28347 0x103c13d88330195))))) (q (q (q (q (w 0x32a0e8c02b05da 0x20dc305816f039a 0x2184015840f0346 0x894077416f83a2) (w 0x1c015840f02de 0x100c141402b96ce 0x162c2c980070bba 0x5e429989f3072a)) (q (w 0xae015816f800e 0x92c0d280730431 0xfcc21e41a3800e 0x1820d2c0070202) (w 0x53a030c5330746 0x11141148b13016e 0x2adc00d80770372 0x7f40a1803300a6))) (q (q (w 0x3f41f48321051e 0x1c1338103055e 0x19c1ff81248067 0x1c06a80dd0036) (w 0xae5b3802a80ef 0x18c59f85d70f0d 0x2de00382870b32 0x40e23e88a31945)) (q (w 0x49600380290b59 0x4e400783910485 0x2b6c1b18ca9051e 0x35cc11e80e1136a) (w 0x1d8c6598a1f0782 0x4940ca83e900e2 0x1ad4002884d0866 0x29f4176802b10ba)))) (q (q (q (w 0x4e6015885d0866 0xaac18e801102b5 0x49409c880704ce 0x1c015885d0866) (w 0x50e21981248273 0x4e20a7c0dd0575 0x45c41a416f82de 0x1c15a8284822f)) (q (w 0x8e457f827c839b 0x2cfc00381cd00ee 0x1844258533050e 0x1de0b7802b0272) (w 0x40412b817f0065 0x5bc09c80610976 0xac03b880504ce 0x6440934077800e))) (q (q (w 0x247c4558a250dfa 0x49e31f86450c92 0x1dc3c881918212 0x3cc4030885f1096) (w 0x5bc03888510272 0x4e401581170056 0x2012030c1390e2a 0x1c3148077844a)) (q (w 0x45c0e2884a822f 0x28208bc00702f2 0x11bc00381790c22 0x1844138117106a) (w 0x2172050c02b10ba 0xac050885f1e62 0x1c08081028143 0x1a1430e8b908207)))))))) (q (q (q (q (q (q (q (w 0x45e03888510916 0x1e4408b8f3110bd 0x12ec21c85330206 0xac42e8061104e) (w 0xac42e8ec50142 0x28600382248057 0x21343148c4b10c1 0x1c01486b5000a)) (q (w 0x18411880a1100e 0x10041f541398056 0x108c1f8826d02df 0x1c443c81c581c2) (w 0x122c09c86570656 0x8c431488070556 0x1ad4002884d00c2 0x73a0e6c0070056))) (q (q (w 0x184118839f0556 0x1c09c802b000a 0x4e40e688608273 0x1c0148a168273) (w 0x73e09c802b039b 0x1d941e083310af5 0x1c478d806f13ca 0x1bc51187fe80df)) (q (w 0x3c6c3fd406f8916 0x101c603806f105e 0x1e6c00285330c1a 0x18411881cf000e) (w 0x213a037c1390056 0x7347988407174a 0x1bc00380050c1a 0x18401582310272)))) (q (q (q (w 0x18600386a48057 0x1be59b870b0529 0xbb448e82db0289 0x16cc2cf87311156) (w 0xc8403a80368273 0x42c02681a30036 0x404222867f028e 0xaa01bc00702f2)) (q (w 0x1cc445581510272 0x35414040758b3e 0x287403a402f805e 0x16cc2cf87311156) (w 0xdc0c140758056 0x172c30a80630f0e 0x17842cf873d0c92 0x1d441884fd0056))) (q (q (w 0x207450e813880eb 0x1cc445580751046 0x1d601585b30b3e 0x1d40e48847033d) (w 0x42c0e4882e8217 0x67c40e410b80ea 0x1d603a810b1046 0xb6c5e881450611)) (q (w 0x22ac39e86a105da 0x42e2d9859f0e62 0x185416e803702bd 0x72400b802b0b96) (w 0x5c090877700ea 0x1d409b859f07d2 0x44c06880ec8273 0xbe43b4814702ea))))) (q (q (q (q (w 0x57c46a8bf9096e 0x192409c882b05ba 0xcec015859f0e7a 0x36fc003817900ea) (w 0x3462c9864c80eb 0x2940978283011e 0x25ac02f834d003a 0xcec39888ab05a2)) (q (w 0x1a842d982db02f2 0x1cf434882ed1622 0x1c080802b0b3e 0x22ac0a884710292) (w 0x1e1202fc59f0e62 0x66c070805f1556 0x5444bc82db0906 0x167c39888ab05da))) (q (q (w 0x13c415405f8056 0x23e003815f007e 0x17c168831b12d5 0x16cc38283a705b6) (w 0x1cf4350808f12f2 0xac2cf87311156 0x17e03a802b05ba 0x17a03ac007029d)) (q (w 0xbe43b9405f9b7e 0x1e440e485e1006e 0xb6c42d40ed80be 0xa2449182d10227) (w 0x18fc32488ab0dfa 0xbb442880ed0273 0x72442585b3053a 0x4e2076c05f0056)))) (q (q (q (w 0x3b209cc5b3053a 0x17842e5861505ba 0x3b602f88350056 0x235440b80470ea5) (w 0x19fc1888445001a 0x123c1f487910202 0x1c02f81790676 0x394412a8218801b)) (q (w 0x32023c00700b2 0x3b442f802b05ba 0x384555400d80be 0x51616e802a81db) (w 0x209c006803f0f22 0x44a006c00700be 0x192459b86fd05d6 0x63c0a981070c7e))) (q (q (w 0x10e442887910202 0x23d463882d1081e 0x44e003883501d6 0x664023823b16dd) (w 0xb4442883ab031a 0xcac07588f518e2 0x217c207801f1096 0x20d4006802b1646)) (q (w 0x1c017401f80be 0x41c1cd8152805f 0xbb459b81490c7e 0x11e003810101d6) (w 0x2d34023804f10bd 0x34015832b008f 0x14420a7c05f003e 0xc9411b8817035a)))))) (q (q (q (q (q (w 0x13741118007008e 0x5e4015814f1096 0x1c00f805f001a 0x7e1958132801b) (w 0x812023cb670019 0x1a4c4c3820706f2 0x16cc5d1845b10e2 0x2aac1f2817a80bf)) (q (w 0x19471d41338862 0x1941b6414f88ba 0x261c103820506f2 0x4e408440658b66) (w 0xba09cc2ed00e2 0x364c6cc881709e2 0x2ac402685551ca6 0x3340c48271037a))) (q (q (w 0x212c26e88a503ae 0x172c2f086150272 0x20d408088510056 0xa1c59f8047007e) (w 0x131a017c007001a 0x32cc31e80e10d76 0x1dcc1e58245144e 0x1c40ca84b50166)) (q (w 0xfc41a83e9001a 0x1c023802f10be 0x170c091818e8167 0x3346e88551036a) (w 0xbc42f80b31096 0x404023800d050e 0x5140238791000e 0x391a017c047104e)))) (q (q (q (w 0x41c790863f0a8a 0xac2d982ed01d6 0xbc78d884b00e2 0x12aa059c047001a) (w 0x6d459f82730962 0x2cc42f89251ba2 0x3c6c425840f050e 0x1c023800d005e)) (q (w 0x196c05a8200801b 0x2c74061816108a6 0x34e401684c106ea 0x1ccc3a284bb0916) (w 0x1cec46687311156 0x1b8445d402f8b66 0x1cc443e81f503e6 0x11e195821d0b3e))) (q (q (w 0x83c3b281c9006d 0x20042e586151746 0x1fe42d985e10ff6 0x1cec46687311156) (w 0xac006812b0b3e 0xdc02f8780806f 0x1cec3a288ab119a 0x4ac2cf87330e62)) (q (w 0x343fd802b09c2 0x141c199819c806f 0x36c33a82ad0cb2 0x1ffc1958d35043a) (w 0x247c207880100aa 0x215c398887d1362 0xbc404873b119a 0xe5c01587fb0b3e))))) (q (q (q (q (w 0x4040c5818f001e 0x103c21c8ae1000e 0x2d9c006802b006e 0x1fe401f8ae0806f) (w 0x3401b80070056 0x17e16d804680ab 0x69c2aa888f0505 0x19fc3ff83b1009a)) (q (w 0x17c00381790202 0x202202fc02b1002 0xaa02fc05f009e 0x3402a805f15c2) (w 0x53c0324037806e 0x1cec4d887330e8a 0x1562d980710b3e 0x28201bcb67006d))) (q (q (w 0x6a01bc03716ce 0x4cc03a80f701fe 0x6bc5b6405f8862 0x15a032c00704ce) (w 0x27419f818500f2 0x43402680bb035e 0x52423881010252 0x1da02bc00701f2)) (q (w 0x1de0038037001a 0xdc40282670505 0x1e60038101001a 0x33fc22884250cc9) (w 0x1f401987731742 0x4040bf807902c6 0x55403b82670f22 0x34402805f106a)))) (q (q (q (w 0x21440c88007006e 0x554425807700e2 0x2014413805f106a 0x1e60038037001a) (w 0xc9402982c50c35 0x1f415b80330ee6 0x4040bf821701fa 0x55403b807104ce)) (q (w 0x201402f883507d2 0x1c0158037001a 0x7a40198ba080fb 0xd0c13981b90fb2) (w 0xc0458c82b700a6 0x55401585cb01fa 0xdc402805f04ce 0x217c03e8007001a))) (q (q (w 0xdc413807700f2 0x26c12680e28067 0x5fc0308081055e 0x1e4407081470202) (w 0x45c43c81590a8a 0x99c2f0848b03a6 0xcac01584bb081e 0x3440281551096)) (q (w 0xdc03b80710066 0x2f440b4053800e 0x3c43a980650ac2 0x5fc0c5818f0146) (w 0x201418082670202 0x2d34003800d006e 0x12ec21c805310be 0xdc019802b081e))))))) (q (q (q (q (q (q (w 0x15c06b881680a7 0x524051847104ce 0x99c080817f000e 0xcc207807702aa) (w 0x14c41a800d100a 0xac5a68007006e 0x4040bf400d806e 0x11400d4033800e)) (q (w 0xde05c817b197a 0x2c22281cb0311 0x1a2a022c00707d2 0x14e2d981390a36) (w 0x15e029804515cd 0x15c16e80450f0d 0x1140c8878080af 0x20043ff87fb00e2))) (q (q (w 0x1d40a1800500ae 0xdc015800d0866 0xde006843300ea 0xcec5ac8ca903d9) (w 0x1d41f487470122 0xde01b800d0866 0x2072022c1250019 0x1d1c41580531986)) (q (w 0x3400288210056 0x15e01b87f9008a 0x15c0bc80290595 0xca02fc007001a) (w 0x21a019c00701a2 0x3c419c8bff0b16 0x3430388d50066 0xac0c08033800e)))) (q (q (q (w 0x207402f80531056 0x1fe44108057086e 0x34002802b006e 0xa41658044806f) (w 0x116003800d02f2 0x1478d8031105d 0xac00680450d2e 0x2ba2029c2ed006e)) (q (w 0xdc2e580531e36 0x340158045000a 0xdc78d804480a7 0x19d473d878a80af) (w 0x1a7c37e88570066 0x41c63886470c92 0xc3441780710c72 0xac27783a500ae))) (q (q (w 0x11400680050b32 0x14e01b80eb00a6 0x36c11d85491b5d 0xcac03881d3053a) (w 0xc457040578b66 0x1ffc40080570ff6 0xcc570405f800a 0xdc015805f1012)) (q (w 0xce0068053008a 0x1a40e3802306a5 0xfc2011c6b10cba 0x1e1201bc0070202) (w 0x208403880370322 0x11614381a11056 0x14e245809900ad 0x114029809107bd))))) (q (q (q (q (w 0xaac6258a6d0142 0xac00680050066 0xf140e04053800e 0x122c6388a5f1126) (w 0x114029884f038a 0x29b462580050056 0x3405086570556 0xaba015c0070066)) (q (w 0x38d41d683f102de 0x99c1708a790cae 0xac019800d0556 0x1c140400d800e) (w 0xce00382b88057 0xa0a022c00704fd 0x1c0804053800e 0x18600380d480bf))) (q (q (w 0x5b2032c00701b9 0x1c1334069800e 0x1de00383d080eb 0xeb203cc00707bd) (w 0x1c1f8407d800e 0x21e00382088103 0x111204cc0070879 0x1c258409b800e)) (q (w 0x2860038264813b 0x1ea051c007097d 0x1c160407b800e 0x2d600382e28167) (w 0x133a05cc0070efd 0x1c27440bb800e 0x3360038508817b 0x150a068c0070605)))) (q (q (q (w 0x1c15340d5800e 0x38e00385a481bb 0x17da078c00701e1 0x1c01f40f7800e) (w 0x3e600385aa807f 0x138a07ec0070c85 0x1c12b40ff800e 0x48e00382368203)) (q (w 0xaaa005c0070015 0x1c0144125800e 0x4ce00381768053 0xaa209cc00706b5) (w 0x1c0b84145800e 0x556003826e829f 0xc720acc0070771 0x1c0be4163800e))) (q (q (w 0x1e00380d682db 0x31cc16882db0695 0x18c3c940d79552 0x15242a38dae82df) (w 0x5de01486d282e3 0x209a0bcc6b510b9 0x4dc41a417b86b2 0x1ac5de8d3082fb)) (q (w 0x43c0ba406b848a 0x3ec04a8073027a 0x118c5e64095828e 0x2c4459c81ff01f7) (w 0x1cf439886911156 0xbb405c891d0b3e 0x19dc2f5410f801a 0x3494336862115fa)))))) (q (q (q (q (q (w 0x2ce40a881ff059e 0x1a4432488ab12d6 0x4f639e87310d42 0x20520a8cbd10635) (w 0xd3448e82ef0cfa 0xb4416d8ba3041e 0x1cc445585b310ae 0x5fe2cf873b119a)) (q (w 0xc4c0a387250ec9 0xfa423e81010146 0xc640344183801a 0x2d442be84e509ce) (w 0x24740418b6112ba 0x1cc445587330e02 0x167c39d88cd15f2 0x94518871b0ca2))) (q (q (w 0x5fc40381830f02 0x167c39d89b1119a 0x2e408787fd1002 0xc544ee4069801a) (w 0x91c61483cb00da 0x19c40b0867712e6 0xa5c0f783a90c42 0x54456f40838b66)) (q (w 0x19f4338410f8b66 0x51c0c2415190ae 0x90407087730e6e 0x1a44466815116e6) (w 0x212c087875b0eb2 0x25ac16881ff0106 0x1e4402f885107d2 0x34176884105ba)))) (q (q (q (w 0x2f4442b820a8107 0x28ec4668b111246 0x1a7434f88831156 0xbb442880830d32) (w 0xc4c5fd40838b66 0x25a408080a302a6 0x3442e83e908fa 0x41c0008afc8203)) (q (w 0x2574231866d07ea 0x1a443248b111672 0xbb4167896b03fe 0x2ce4060868e8003) (w 0x437e802512ba 0x3043ac400192d6 0x214408087910002 0x4043c840018106))) (q (q (w 0x20c000869f0182 0x2e4034880510a2 0x17ac3124001801a 0x2e41f386bd0cee) (w 0x136c0cf4025801a 0x7fc05a802513b2 0x2c4445a892301ce 0x1a4432488ab1a4a)) (q (w 0x247439e8731027a 0x208c176810b0b3e 0x43fc8827103e 0x28a000c00d0172) (w 0x2dc07d402588fa 0x1a4445a8b11106e 0xbb4418891d03fe 0x3ea034c59f0e7a))))) (q (q (q (q (w 0x188c44484db1e1a 0x25e46398671074e 0x7fc073806905a2 0x20c448e8d25116a) (w 0x1cc445587330e02 0x1cf434882ed1622 0x1a6006882d0b3e 0x792012c00d0049)) (q (w 0x20e04d805f012a 0x43fd80691069 0x3f4068801a8003 0x184032801a80d3) (w 0x5140ac808100c3 0x194099802a812b 0xa940d480688057 0x2d603a8155055e))) (q (q (w 0xac07980b7828a 0x403a80b9028a 0x2d9c04a40c1801a 0x40608835103a) (w 0x3060ef81748003 0x2b4055805b1bb5 0xc24053810680b7 0x2d0c34c863f0986)) (q (w 0x132053c2ed0e96 0xd40c340ab829e 0x31544748856806b 0x2b40f78dae815b) (w 0x3ee0a1800081a3 0x11412c87030cd1 0xb4416d8691119a 0xa44bc875b0eb2)))) (q (q (q (w 0x16640bd82311046 0x121c24680d081fb 0x16cc411805f01fa 0x207c0bd84db0462) (w 0x346000800d0b32 0x53c07982af00f9 0x3443fc8079010e 0x8c203ec00101f6)) (q (w 0x403e80fb0302 0x40a1881c80fb 0x1f640b5407d80fa 0x2e403e40d1823e) (w 0x58c0ad40f3801a 0x10cc2cc807501f7 0xc9414d829481fb 0x654214842701c2))) (q (q (w 0x120c3ad88da8203 0x65414a81010d22 0x4407d410b85da 0x42c3fd8075024a) (w 0x1ad465485b301c2 0x10cc00580990312 0x20b426d859907d2 0x400280f3105e)) (q (w 0x2412005c00d00fa 0x2b6c654815d00ce 0x38430683e90866 0xb7441b8071143e) (w 0x1441782ed032a 0x3cc00587870002 0x4407e400b80fa 0x1f400587fb024a))))))))) (q (q (q (q (q (q (q (q (w 0x2072000c00101e6 0x3403e80010172 0x39fc1ce867a8003 0x226c26182471ac6) (w 0x29c0ff821b1686 0x21443a781db05da 0x46df80eb0916 0x460a28afa8017)) (q (w 0x44065808b1865 0x122c20780ef028a 0xac72580b68023 0x20140a2807d80ea) (w 0x46000800b0022 0x2c000802f0b3d 0x51401b402f8022 0xbc40282dd0f22))) (q (q (w 0x3672005c00b0022 0x46075848b0e96 0x1cc0f1402f8002 0x95402280610352) (w 0x1d426d86e91ae6 0x122c4218807109a 0x285c0068029000a 0x2c01780010052)) (q (w 0xbc5918000805f 0x17c04087fc80e7 0x36c08a408b801a 0x1d43ff832b03a6) (w 0x14045888b0176 0x22e24585b30052 0x345204cc00d0add 0x19643ab80390e1e)))) (q (q (q (w 0x11433a887300c2 0x4c426d80db05ca 0x1e2c3c6832b1186 0x1d404c888b05ba) (w 0x14245808b15c2 0x2c00085b30052 0xd2005c073005e 0x40c0d2840d0a76)) (q (w 0x2ca017c00d08fa 0xf5c20b84ff02ca 0x122c1f089231ab6 0x136c39888ab10fa) (w 0x358c30c89e6806b 0x222476389ba8073 0x16e46ad8035011a 0xd244628d630072))) (q (q (w 0x291451787cd1732 0x199c43e88ab119a 0x1cc439d86a10c92 0x210c42a859f0e7a) (w 0xd6006848b10ba 0x2600482cf1b8d 0x2a14336823f06f5 0x122c22c8455059e)) (q (w 0x2616c848b0012 0x1e4402f8439005d 0x103c01a8003022e 0x2c00080110002) (w 0x2c7416d81b08023 0x233401687311156 0x1ccc3a285b30e76 0x22ac061848b0b3e))))) (q (q (q (q (w 0xb6000859f0e62 0x762017cb751cc1 0x174c168868102c2 0xb6c017807100ae) (w 0x16cc245802d10a2 0x46008800b0002 0xb6000848b1445 0x4940388a211185)) (q (w 0x210c426880700ea 0xbe00680050916 0xfd430c88150011 0xcb465382d9024e) (w 0x20043ff878100e2 0x49404040098916 0x1f040c38078806b 0xd407c806507fe))) (q (q (w 0x1430680d50012 0x4016802f001a 0x1ffa004c0110016 0xb6591880100ae) (w 0xb743c5878d00ad 0xb403a81250176 0x44002800b0002 0x3bc40240098012)) (q (w 0x462ca8b1e8017 0x3442085151085 0x20bc176801e805b 0x40678835000a) (w 0x65c0db401f8012 0x2b641878d950826 0x247c35b8d3503e6 0x42431f864510fa)))) (q (q (q (w 0x1fec1b780710656 0x20bc418882d003e 0x40678835000a 0x7e0068009106e) (w 0x2a3459b805d0269 0x1cf434880eb05da 0xbe2cf87311156 0x2ec0a040358002)) (q (w 0x2400f8075028a 0xd9c0728a5e8073 0xe45228a2f0ce2 0xb6c01a87fb05a2) (w 0x167c39e86a10c92 0x4004801f1062 0x2cdc0b98294806b 0x407588831156))) (q (q (w 0x2244000403985da 0x1441780390c7e 0x7e00f85b30012 0x2b640c68e350545) (w 0x244168001123e 0x2d2000c00d00ea 0x1d4004802b1c6a 0x21c0004039824a)) (q (w 0x24002882f024a 0x1fec01c807111e6 0x2401a8835003e 0x376406987888003) (w 0x39ea004c00d0976 0xec5e6813d03ee 0x1a843488b110012 0x20f4004c5a30e7a)))))) (q (q (q (q (q (w 0x3440f800105da 0x52c035876c803f 0x10d40ca89971532 0x7c42081770c1e) (w 0x34000881f0c22 0x140048840803f 0x4176801f1076 0x26006881f107a)) (q (w 0x55469280e10095 0x243fe8075019a 0x7e5b3800d1086 0x7c420812514e9) (w 0x440f80090ffa 0x1ff2004c00d1086 0x20ec09280291e36 0x103c016800515e2))) (q (q (w 0x3400088430012 0x207c01f856e8013 0x7e00680090002 0x22016c009005e) (w 0x33401b403585ba 0x15201cc00d0ffa 0xb6c02382fb0456 0x1e24238805f0072)) (q (w 0x20f425d802d006a 0x167c39888ab0002 0x260068009003e 0x3c6c016c0290b5d) (w 0x20ec0008613086e 0x24420800d000a 0x29ca00fc00d003e 0x7c3fe8035824a)))) (q (q (q (w 0x2442080010c26 0x14840b74009801a 0x22ac06c8001007e 0x7e2f0859d0e62) (w 0x1624216828b154d 0x22ec0cd844301c2 0x120c26d828902ce 0x247c3808aa9074e)) (q (w 0x31cc28d87311156 0x1674399874505b6 0x10c400482ed0b66 0x3b409a40398002) (w 0x167455484830072 0x7e00f82ed0002 0x425d85210a5d 0xfc5714039803e))) (q (q (w 0xe404a85cb0002 0x2ba00fcb67003e 0x4ec00040398292 0xc6405f403b803e) (w 0x19c412c862300a6 0x110c07382d10b12 0xa240b381710336 0x1c045548c7309b6)) (q (w 0x1e1402f87311156 0x1a44588882300c6 0xbb4399874505b6 0x242ce873d0b66) (w 0xbb412e80d6808f 0x22ac39e86a10b66 0xec023859d0e62 0x241c01c403b803e))))) (q (q (q (q (w 0xe630884771a1a 0x349407080dd1739 0x18443fc814502aa 0x7c01d80011052) (w 0x8f41b2404796ce 0x3845c4891d00b2 0x6ac14f82e50546 0x602025c075028a)) (q (w 0x11c5b38145006e 0x7e00f803b0ff2 0x1846428461183d 0x128c6cb82ff092e) (w 0xee006843107d2 0x7c25d852102f1 0x12441340478002 0x425d8179008e))) (q (q (w 0x4440944047803e 0x15542a9804d001e 0x339c1c980850aea 0x53412a83db0386) (w 0xfc0004049801a 0xfe023801f169a 0xbb457484db0201 0xb400283e90b96)) (q (w 0x52400084350c26 0x401f84a30562 0x2016c0470012 0x524571403f8192) (w 0x10d430982b101f2 0x401684a3007e 0xb602385cb003e 0x209a01ac6130069)))) (q (q (q (w 0x4016801f0062 0x7e01680470302 0x36c427f846b0195 0x3ac1768c7f052a) (w 0x1cf4348840f01de 0x7a016c7311156 0x23f475b402f805e 0x7c0b3828903e6)) (q (w 0xc600485b305b6 0x434029838b0155 0x28c09485950b22 0x52423880310ffe) (w 0x21f4380800100be 0x1ccc3a287311156 0xc600688010b3e 0xbc018802f15c1))) (q (q (w 0x7c2cf802d0063 0x18bc5e6403f828a 0x167c39884db050e 0x12c0658009003e) (w 0x7c2cf840f005a 0x1f34050872a805b 0x23ac6ae866d07c2 0x7d416e887d0f1a)) (q (w 0x1c0426d81670512 0xb6c01787311156 0xb4439987450b66 0x2ba4004801f0b3e) (w 0x172c018804b006e 0x2012016c03f005a 0xbe00681450082 0x2cdc37f8c5511f9))))))) (q (q (q (q (q (q (w 0x136c0f787790656 0xbb400f80eb10a2 0x122018c0090b66 0x335c3b989d70366) (w 0x17c23881490c7e 0x39cc56f40378002 0x220c4558b37052a 0xfc01b8b4c807f)) (q (w 0xbb407580311096 0x103c017885d0063 0x5144028001003e 0x1f4402402f805a) (w 0x425d81790082 0xc201bc00d081e 0xb401780370b96 0x17c3c84031803e))) (q (q (w 0x201403a82dd008a 0xb401780370062 0x1654051402d803e 0xc65b3802c805f) (w 0x1c029820d030d 0x1e006805f025e 0x2ea01bc00d0081 0x524238800d005e)) (q (w 0x2cfc01b885d169a 0x2014016840f0002 0x1a017c01f0062 0x240201bc0a30b2a) (w 0xbf403a8275013e 0x9345bb8026807f 0x9e01c83db0296 0x19b44dd816911ed)))) (q (q (q (w 0x7c653832d05d2 0x113c02d40478012 0xf1c18a807f06da 0x18d402384911aba) (w 0xfc17482d9102a 0x1e440138773048a 0x11bc1638039042a 0x4428801f0c22)) (q (w 0xb40188009005e 0x52423880068013 0x217416e80750f22 0xc4000802d0012) (w 0x6000811d005e 0x49403a80bd00d1 0x346df8096800f 0x3442087fd0002))) (q (q (w 0x9417c83408013 0x4144ae401f8002 0x257c01e801f02be 0x247c39e86490d42) (w 0xfa4062859d0e62 0x2f9a012c001002e 0x180c5fb833900ce 0x4ac012882b004f)) (q (w 0x9600080930002 0x2c016c1bb062d 0x26c43988025081e 0x4004859d0e76) (w 0x217c013885c804b 0x308a012c001004a 0x40ab86b31816 0x12b425981be805f))))) (q (q (q (q (w 0x1ddc12a81470106 0xc600080170136 0x1da446a807b0181 0xbe4018882b0872) (w 0x9425d82dd02be 0x42ce873d0c92 0x46c0474039801a 0xb74047403d8002)) (q (w 0x40128039026e 0xfe1758b948073 0xb7c19486b91709 0xea44df885102c2) (w 0x2941e582db007e 0x20a01fc2d110a2 0xfc023c773028e 0x136c46a84b502a6))) (q (q (w 0x209c402885f004a 0xfe00080390012 0x233401784b5008d 0xfc34c869f123e) (w 0x2b4413885f10a2 0xe4012800909b6 0x9401c8b4d0002 0xe640068c42805f)) (q (w 0x172c27e83e90862 0x209c017817d004a 0xbe000803910be 0x1cec4d8802d0e61) (w 0x1672016c0010b3a 0x24012802d04c2 0x2802004c001005e 0x44a016c00100da)))) (q (q (q (w 0x46c012832b0976 0xbe0178009100a 0x217c017804f1069 0x945a680010012) (w 0x27431940098012 0xa8a012c0610036 0xac01281a91a5a 0x51403a84fd09be)) (q (w 0x1da017c00d0012 0x6a414f8217029e 0x51403a802b004a 0x24017885f004b) (w 0x3400084fd09be 0xae091801a8013 0x161421d83350ce5 0x7418f80ff001e))) (q (q (w 0x2e8418986870056 0x194432c8be500ce 0x57c0308af901ea 0x2c43bb801f067a) (w 0xfa401d817d0242 0x24427882b0122 0x1ccc38086490d22 0x1cf439d88cd1362)) (q (w 0x442288590b3e 0xc40af401d801a 0xec0be82dd0242 0x20ac1f48009109e) (w 0x167c00e88610002 0x36fc00088090002 0x1da200ec0011012 0x10e403d82f90182)))))) (q (q (q (q (q (w 0x5c0af803d11aa 0x20a200fc001001a 0x192400f802705ba 0x7400b859d0e7a) (w 0x1aca015cdbf003f 0x63c06087650026 0x192425d843900f6 0x167c39d88cd0e7a)) (q (w 0xbd2009c00d00be 0x546218471125e 0x4c3fd860b0936 0x17c00180170aa2) (w 0x1ffc00f8781001a 0xb74015801d0012 0x7400b802b0016 0x14f4470800e8007))) (q (q (w 0x22402982130b26 0x6c07883110266 0x26c6cb841b0d82 0x154402f84b511aa) (w 0xfa442f80091096 0x2d340008003104e 0x209c2a883fd10ba 0x24001884b10be)) (q (w 0x120c5db400b8002 0x1dcc2c582e50326 0x54c060850d1e42 0x1e4408988d5064a) (w 0x1544013885d01d6 0x217c40280091096 0x103c21c807b0006 0x400684bb0016)))) (q (q (q (w 0x217c013885d05ba 0x212a005c0010006 0x20d442f800906aa 0xe00080030016) (w 0x426f8025109d 0xc004804b001a 0x3e0a280768017 0x2c42f841f1095)) (q (w 0x240018075028a 0x73443040038002 0x37a004c0010006 0x3ac19583ab005a) (w 0x213c0148a6d1056 0x20244228003000a 0x3400080910012 0x2e25a80d08013))) (q (q (w 0xc0148c4b0011 0x24048800e8013 0xc0148c4b0002 0x217a004cdc10007) (w 0x297c002864719ba 0x20e405c80eb09de 0x3400180011012 0x4e5b38002801f)) (q (w 0x4009807910bd 0x3e0008091001e 0x56001800d006d 0x4600680110089) (w 0x12dc18380e30089 0x63c00880c70066 0xc21c8b3f00be 0x132c00488ea8023))))) (q (q (q (q (w 0x1adc34f86fd0992 0x19143238649144a 0xb44638830d1076 0x3ac78d8a5f0c72) (w 0x3400180b900e2 0x1c343808f0c8013 0x3a44f383851376 0x174c05680db01ca)) (q (w 0x1ffc26d832b1402 0xe7c00488010ffa 0x2e42078011000a 0xc14c801300e2) (w 0x2a2008c00d0002 0x20bc78d881d0866 0x443fd8835000a 0x46001800f0026))) (q (q (w 0x141cf800915c1 0xc00680b9025a 0x1400589c08013 0x9c00487fb106a) (w 0xc00780130022 0x2e07b8eb08013 0x247c4dd818d0045 0x3a41c289e719e2)) (q (w 0x2b406d80e101ca 0x212c26d832b1402 0x21042e9885100ea 0x34000800300e2) (w 0x5b45fa81f88023 0x31c25b8a2d0d2a 0x154402f88d50086 0x3418080750d36)))) (q (q (q (w 0x16343448bb68037 0x1843c88bd708b6 0x154434d801b146a 0x1d421c885d0022) (w 0x2e420783010016 0xc04003800d0006 0x2c00388348017 0x3c00480130602)) (q (w 0xc42c8118800f 0x52400a40098002 0x1924004879508e2 0x20242ce873d0d42) (w 0xc9443540098002 0x128c0a58b8d0eee 0x213c277882b0032 0x2442f80050c26))) (q (q (w 0xc42280711012 0x217a004c00d0002 0x1c0048013006a 0x31408c40098002) (w 0x192435087f9011e 0x400185a10e7a 0x3bc0278ae08017 0x2e00b800b1b7e)) (q (w 0x1fe409d86090301 0x1ba007c021104e 0x162c31f82e51106 0x154464a8107193e) (w 0x12a4075860b1096 0x440028ae88023 0x1c478d8041009e 0x2b8a002c00d0006)))))))) (q (q (w 0x14402879b009e 0x240058021001e 0x1440dc4005800e 0xc041358cf1116e) (w 0x2e6c0f481eb027e 0x12a407087130646 0x1c44258a011886 0x2a0c0bc80750c16)) (q (w 0xc09c88410976 0x209c6478001001a 0x2409c80130e5e 0x5000e) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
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
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h10 h12 h16 h28 h30 h32 h33 h36 h44 h52 h56 h58 h59 h64 h79 h100 h106 h116 h120 h122 h123
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2733144 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4059,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1080 21),(R u106 Z2158 106),Z3291⟩,⟨Z284,(R Z1338 u122 122),Z2379,Z3564⟩,⟨(R (R (R u12 (R Z587 u10 10) 12) u16 16) u44 44),(R u79 Z1598 79),(R (R Z2615 u52 52) u59 59),Z3776⟩,⟨Z928,(R u37 Z1913 37),(R u57 Z2925 57),Z3945⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4126,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1142 21),Z2201,Z3323⟩,⟨(R u79 Z346 79),(R Z1390 u123 123),Z2414,Z3619⟩,⟨Z698,(R u106 Z1758 106),(R u101 (R u85 Z2736 85) 101),Z3821⟩,⟨Z962,(R u37 Z1969 37),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3986⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4145,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u32 Z1190 32),(R u37 Z2284 37),Z3433⟩,⟨(R u1 Z417 1),(R u21 Z1458 21),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3665⟩,⟨(R u79 Z774 79),(R Z1813 u100 100),Z2798,Z3868⟩,⟨Z995,Z2011,(R u121 Z3138 121),Z4013⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4167,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u57 Z1248 57),(R u106 Z2356 106),Z3510⟩,⟨Z512,(R u30 Z1520 30),Z2541,Z3745⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1889 101),Z2852,Z3900⟩,⟨(R Z1039 u116 116),(R u57 Z2076 57),Z3211,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4064,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1103 85),(R (R u106 Z2167 106) u122 122),Z3296⟩,⟨Z290,Z1352,Z2387,Z3572⟩,⟨(R (R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28) u44 44),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2636,Z3783⟩,⟨Z933,(R u101 Z1936 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3953⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4131,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1156 85),(R Z2219 u123 123),Z3333⟩,⟨(R Z374 u16 16),Z1422,(R u79 Z2418 79),Z3639⟩,⟨(R Z720 u94 94),(R u36 Z1771 36),Z2753,Z3830⟩,⟨Z970,(R u37 Z1974 37),(R (R (R Z3100 u116 116) u122 122) u123 123),Z3998⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4149,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1214,(R u101 Z2310 101),Z3439⟩,⟨(R u65 Z437 65),(R u85 Z1493 85),Z2478,Z3680⟩,⟨(R u79 Z807 79),(R u36 Z1822 36),Z2824,Z3876⟩,⟨(R (R Z1014 u28 28) u52 52),Z2026,Z3155,Z4017⟩⟩,⟨⟨(R u36 Z157 36),(R u121 Z1268 121),(R u106 Z2362 106),Z3517⟩,⟨(R u12 Z521 12),(R u32 Z1557 32),(R (R Z2565 u52 52) u58 58),Z3752⟩,⟨Z899,(R u101 Z1894 101),(R u120 Z2894 120),Z3908⟩,⟨(R u85 Z1060 85),(R u121 (R u106 Z2093 106) 121),(R (R Z3233 u59 59) u64 64),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4090,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1112 85),Z2181,(R u120 Z3304 120)⟩,⟨(R Z298 u69 69),(R (R Z1364 u28 28) u59 59),Z2399,Z3579⟩,⟨Z654,(R u101 (R u65 Z1704 65) 101),(R (R Z2644 u116 116) u123 123),Z3789⟩,⟨Z943,(R u101 Z1940 101),(R u121 Z2942 121),Z3958⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4135,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1166 85),(R u106 Z2250 106),Z3339⟩,⟨Z387,(R (R Z1441 u76 76) u96 96),Z2425,Z3652⟩,⟨(R u79 Z752 79),Z1782,(R Z2777 u56 56),Z3858⟩,⟨Z980,(R u101 Z1987 101),Z3105,Z4002⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4156,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u120 Z1221 120),Z2329,Z3495⟩,⟨Z491,(R u32 (R u30 Z1504 30) 32),Z2484,Z3706⟩,⟨Z830,(R (R u36 Z1840 36) u44 44),(R u120 Z2837 120),Z3880⟩,⟨Z1018,Z2046,(R (R Z3179 u58 58) u64 64),Z4025⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u121 Z1280 121),(R u106 Z2368 106),Z3524⟩,⟨(R Z538 u15 15),Z1566,Z2586,Z3758⟩,⟨Z920,(R u101 (R Z1904 u69 69) 101),(R u120 (R Z2906 u116 116) 120),Z3913⟩,⟨(R u85 Z1066 85),(R u121 Z2106 121),Z3241,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4100,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1131 21),(R (R Z2193 u44 44) u59 59),Z3318⟩,⟨(R u79 Z334 79),Z1372,Z2409,Z3614⟩,⟨(R Z669 u69 69),(R u36 Z1728 36),(R u37 (R u21 Z2710 21) 37),Z3813⟩,⟨Z954,(R u37 Z1959 37),Z3052,Z3982⟩⟩,⟨⟨⟨Z88,Z4140,Z88,Z88⟩,(R u85 Z1171 85),(R (R Z2274 u76 76) u100 100),Z3395⟩,⟨Z403,Z1447,Z2429,Z3658⟩,⟨(R u79 Z759 79),Z1809,(R u120 Z2793 120),Z3862⟩,⟨Z985,(R u101 Z1998 101),(R u57 Z3117 57),Z4007⟩⟩,⟨⟨⟨Z141,Z4160,Z141,Z141⟩,Z1235,Z2344,Z3505⟩,⟨(R u106 Z503 106),(R u32 (R u30 Z1514 30) 32),Z2488,Z3722⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1873 37),(R u120 Z2841 120),Z3885⟩,⟨Z1029,(R u120 Z2053 120),(R (R Z3206 u94 94) u122 122),Z4029⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z1316,(R u106 Z2372 106),Z3546⟩,⟨(R u79 Z555 79),Z1592,(R Z2592 u122 122),Z3762⟩,⟨Z924,(R u37 Z1908 37),(R u120 (R Z2910 u116 116) 120),Z3941⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u106 Z2147 106),(R Z3259 u123 123),Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4060,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u30 (R u21 Z1081 21) 30),(R u106 Z2161 106),(R u120 Z3292 120)⟩,⟨Z286,(R (R Z1339 u94 94) u122 122),Z2382,Z3568⟩,⟨(R (R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28) u44 44),(R u79 Z1599 79),(R (R Z2616 u52 52) u59 59),Z3778⟩,⟨Z929,(R u101 Z1932 101),(R u57 Z2926 57),Z3948⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4127,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1143 21),Z2205,Z3325⟩,⟨(R Z349 u69 69),(R Z1391 u123 123),(R u79 Z2415 79),Z3620⟩,⟨Z706,(R Z1761 u100 100),(R u101 (R u85 Z2742 85) 101),Z3823⟩,⟨Z967,(R u37 Z1970 37),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3990⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4146,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u32 Z1193 32),(R u37 Z2287 37),Z3434⟩,⟨(R u1 Z420 1),(R u85 Z1487 85),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3666⟩,⟨(R u79 Z775 79),(R Z1814 u100 100),Z2804,Z3873⟩,⟨Z1001,(R u36 Z2016 36),(R u121 Z3143 121),Z4014⟩⟩,⟨⟨(R u12 Z152 12),(R u57 Z1251 57),Z2358,Z3512⟩,⟨(R u12 Z515 12),(R u30 Z1525 30),Z2551,Z3746⟩,⟨Z883,(R u101 Z1890 101),Z2858,Z3901⟩,⟨(R Z1040 u116 116),(R u57 Z2080 57),Z3226,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4084,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1106 85),(R (R u106 Z2168 106) u122 122),(R u120 Z3298 120)⟩,⟨Z291,Z1355,Z2388,Z3575⟩,⟨(R u79 Z645 79),(R u101 (R u65 Z1692 65) 101),Z2639,Z3784⟩,⟨Z934,(R u101 Z1937 101),(R u121 Z2939 121),Z3954⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4132,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1157 85),(R Z2220 u123 123),Z3334⟩,⟨(R Z377 u16 16),Z1424,Z2420,Z3641⟩,⟨(R Z721 u94 94),(R u36 Z1773 36),Z2770,Z3833⟩,⟨Z971,Z1983,(R (R Z3101 u122 122) u123 123),Z3999⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4151,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u120 Z1215 120),(R u101 Z2316 101),Z3458⟩,⟨(R u65 Z440 65),(R Z1496 u94 94),Z2481,Z3689⟩,⟨(R u79 Z812 79),(R u36 Z1825 36),Z2826,Z3877⟩,⟨(R (R Z1015 u28 28) u52 52),(R u36 Z2029 36),Z3158,Z4018⟩⟩,⟨⟨(R u12 Z158 12),(R u121 Z1271 121),Z2365,Z3519⟩,⟨(R u12 Z522 12),(R u32 Z1558 32),(R Z2566 u58 58),Z3753⟩,⟨Z903,(R u101 Z1895 101),(R u120 Z2899 120),Z3909⟩,⟨(R u85 Z1062 85),(R u121 (R u106 Z2096 106) 121),(R (R Z3234 u59 59) u64 64),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4093,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1128 u94 94),Z2183,(R u120 Z3307 120)⟩,⟨(R (R Z326 u5 5) u15 15),(R (R Z1365 u28 28) u59 59),(R Z2404 u15 15),Z3602⟩,⟨(R u79 Z656 79),Z1712,(R (R Z2645 u116 116) u123 123),Z3791⟩,⟨Z944,(R u101 Z1941 101),(R u121 Z2943 121),Z3959⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4136,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1167 85),(R u106 Z2252 106),Z3341⟩,⟨Z400,(R (R Z1443 u76 76) u96 96),(R u79 Z2426 79),Z3653⟩,⟨(R u79 Z753 79),Z1785,(R u120 Z2790 120),Z3859⟩,⟨Z982,(R u101 Z1995 101),(R u57 Z3106 57),Z4003⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4157,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u120 Z1224 120),Z2332,Z3496⟩,⟨(R u106 Z492 106),(R u32 (R u30 Z1511 30) 32),Z2485,Z3716⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R u36 Z1842 36) u44 44) u52 52),(R u120 Z2838 120),Z3881⟩,⟨Z1020,(R u120 Z2047 120),Z3187,Z4026⟩⟩,⟨⟨Z173,Z1288,Z2369,Z3525⟩,⟨(R u79 Z550 79),Z1571,(R (R Z2588 u116 116) u122 122),Z3759⟩,⟨Z921,Z1905,(R u120 (R Z2907 u116 116) 120),Z3915⟩,⟨(R u85 Z1068 85),(R u121 Z2109 121),Z3247,Z4048⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4102,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1133 21),(R (R Z2194 u44 44) u59 59),Z3319⟩,⟨(R u79 Z335 79),Z1375,Z2411,Z3615⟩,⟨Z671,(R (R Z1737 u33 33) u42 42),(R u37 (R u21 Z2716 21) 37),Z3816⟩,⟨Z956,(R u37 Z1960 37),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3983⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4141,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1180,Z2276,Z3399⟩,⟨Z404,(R u30 (R u21 Z1449 21) 30),Z2435,Z3660⟩,⟨(R u79 Z771 79),Z1810,(R u120 Z2794 120),Z3863⟩,⟨Z988,(R u101 Z1999 101),(R u57 Z3118 57),Z4008⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4161,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u57 Z1239 57),Z2345,Z3506⟩,⟨(R u106 Z504 106),(R u32 (R u30 Z1515 30) 32),(R u57 Z2490 57),Z3724⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1875 37),(R u120 Z2842 120),Z3886⟩,⟨Z1032,(R u120 Z2057 120),(R (R Z3207 u94 94) u122 122),Z4031⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z1328,(R u106 Z2373 106),Z3551⟩,⟨(R u79 Z556 79),(R u79 Z1595 79),(R (R Z2593 u116 116) u122 122),Z3763⟩,⟨Z925,(R u37 Z1909 37),(R u120 (R Z2911 u116 116) 120),Z3942⟩,⟨Z1076,(R u106 Z2148 106),(R Z3260 u123 123),Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4062,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1083 21),(R (R u106 Z2164 106) u122 122),Z3293⟩,⟨Z287,(R (R Z1340 u94 94) u122 122),Z2383,Z3569⟩,⟨(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),(R Z1601 u96 96),(R (R Z2618 u52 52) u59 59),Z3780⟩,⟨Z930,(R u101 Z1933 101),(R u57 Z2927 57),Z3951⟩⟩,⟨⟨⟨(R Z61 u10 10),Z4128,(R Z61 u10 10),(R Z61 u10 10)⟩,(R u21 Z1144 21),Z2214,Z3327⟩,⟨Z353,(R Z1392 u123 123),Z2416,Z3632⟩,⟨(R Z718 u94 94),Z1765,(R u101 (R u85 Z2745 85) 101),Z3824⟩,⟨Z968,(R u37 Z1971 37),Z3097,Z3992⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4147,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u32 Z1199 32),(R u101 Z2304 101),Z3436⟩,⟨(R u1 Z421 1),(R u85 Z1488 85),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3668⟩,⟨(R u79 Z776 79),(R Z1815 u100 100),Z2806,Z3874⟩,⟨(R (R Z1011 u28 28) u52 52),(R u36 Z2022 36),(R u121 Z3144 121),Z4015⟩⟩,⟨⟨(R u12 Z155 12),Z1256,Z2359,Z3514⟩,⟨(R u12 Z516 12),Z1553,(R (R Z2562 u52 52) u58 58),Z3747⟩,⟨Z896,(R u101 Z1891 101),(R u120 Z2887 120),Z3902⟩,⟨(R Z1041 u116 116),(R u57 Z2083 57),Z3231,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4086,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1108 85),(R (R u106 Z2169 106) u122 122),(R u120 Z3301 120)⟩,⟨Z293,Z1358,Z2390,Z3577⟩,⟨(R u79 Z647 79),(R u101 (R u65 Z1698 65) 101),(R (R Z2641 u116 116) u123 123),Z3786⟩,⟨Z936,(R u101 Z1938 101),(R u121 Z2940 121),Z3955⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4133,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1158 85),(R Z2221 u123 123),Z3335⟩,⟨(R Z379 u16 16),Z1429,(R u79 Z2421 79),Z3644⟩,⟨(R Z722 u94 94),(R u36 Z1774 36),Z2771,Z3835⟩,⟨Z972,(R u101 Z1985 101),(R (R (R Z3102 u116 116) u122 122) u123 123),Z4000⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4152,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u120 Z1218 120),(R u101 Z2317 101),Z3488⟩,⟨(R u65 Z446 65),(R u32 (R u30 Z1501 30) 32),Z2482,Z3697⟩,⟨Z818,(R u36 Z1831 36),(R Z2829 u56 56),Z3878⟩,⟨Z1016,(R Z2035 u56 56),Z3166,Z4021⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R u121 Z1274 121),(R u106 Z2366 106),Z3521⟩,⟨Z528,(R u32 Z1560 32),(R (R Z2567 u52 52) u58 58),Z3756⟩,⟨Z904,(R u101 Z1896 101),(R u120 Z2900 120),Z3910⟩,⟨(R u85 Z1064 85),(R u121 (R u106 Z2100 106) 121),(R (R Z3236 u59 59) u64 64),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4094,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1129,Z2188,(R Z3313 u96 96)⟩,⟨(R u79 Z331 79),(R (R Z1366 u28 28) u59 59),(R Z2406 u15 15),Z3610⟩,⟨(R u79 Z657 79),(R u36 Z1724 36),(R Z2646 u123 123),Z3792⟩,⟨Z945,Z1957,(R u121 Z2944 121),Z3960⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4138,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1168 85),Z2255,Z3388⟩,⟨Z401,(R (R Z1445 u76 76) u96 96),(R u79 Z2427 79),Z3654⟩,⟨(R u79 Z754 79),(R Z1791 u33 33),(R u120 Z2791 120),Z3860⟩,⟨Z983,(R u101 Z1996 101),(R u57 Z3111 57),Z4004⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4158,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u120 Z1227 120),Z2333,Z3500⟩,⟨(R u106 Z495 106),(R u32 (R u30 Z1512 30) 32),Z2486,Z3719⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R u36 Z1843 36) u44 44) u52 52),(R u120 Z2839 120),Z3882⟩,⟨Z1023,(R u120 Z2051 120),Z3198,Z4027⟩⟩,⟨⟨Z179,(R u30 Z1293 30),Z2370,Z3540⟩,⟨(R u79 Z551 79),(R Z1579 u15 15),(R (R Z2589 u116 116) u122 122),Z3760⟩,⟨Z922,(R u37 Z1906 37),(R u120 (R Z2908 u116 116) 120),Z3916⟩,⟨(R u85 Z1069 85),(R u106 Z2144 106),Z3253,Z4049⟩⟩⟩,⟨⟨⟨⟨Z35,Z4124,Z35,Z35⟩,(R u21 Z1140 21),(R (R Z2195 u44 44) u59 59),Z3321⟩,⟨(R u79 Z343 79),Z1378,(R u79 Z2412 79),Z3616⟩,⟨(R u30 Z691 30),(R u106 Z1755 106),(R u37 (R u21 Z2719 21) 37),Z3817⟩,⟨Z957,(R u37 Z1961 37),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3984⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4142,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1182,(R u37 Z2278 37),Z3427⟩,⟨Z405,(R u30 (R u21 Z1452 21) 30),Z2437,Z3661⟩,⟨(R u79 Z772 79),Z1811,(R u120 Z2795 120),Z3864⟩,⟨Z989,(R u101 Z2000 101),(R u121 Z3132 121),Z4011⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4165,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u57 Z1242 57),(R Z2351 u42 42),Z3508⟩,⟨(R u106 Z505 106),(R u32 (R u30 Z1516 30) 32),(R u121 Z2516 121),Z3742⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1879 37),Z2849,Z3896⟩,⟨(R Z1037 u116 116),(R Z2059 u100 100),(R (R Z3209 u94 94) u122 122),Z4032⟩⟩,⟨⟨Z247,(R (R Z1336 u94 94) u122 122),(R u106 Z2374 106),Z3557⟩,⟨(R u79 Z557 79),(R u79 Z1596 79),Z2594,Z3764⟩,⟨Z926,(R u37 Z1910 37),(R u57 Z2923 57),Z3943⟩,⟨(R u21 Z1077 21),(R u106 Z2154 106),(R Z3262 u123 123),Z4057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4063,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R u30 (R u21 Z1085 21) 30),(R (R u106 Z2166 106) u122 122),(R u120 Z3295 120)⟩,⟨Z288,Z1341,Z2385,Z3570⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R u32 (R u30 Z1608 30) 32),(R (R Z2619 u52 52) u59 59),Z3782⟩,⟨Z932,(R u101 Z1934 101),(R u57 Z2928 57),Z3952⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4130,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1154,(R Z2217 u123 123),Z3328⟩,⟨Z372,(R Z1393 u123 123),(R u79 Z2417 79),Z3635⟩,⟨Z719,(R u36 Z1770 36),(R u101 (R u85 Z2746 85) 101),Z3825⟩,⟨Z969,(R u37 Z1972 37),(R (R (R Z3099 u116 116) u122 122) u123 123),Z3997⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4148,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1205 u56 56),(R u101 Z2307 101),Z3437⟩,⟨(R u65 Z434 65),(R u85 Z1490 85),Z2469,Z3670⟩,⟨(R u79 Z805 79),(R u36 Z1819 36),Z2823,Z3875⟩,⟨(R (R Z1013 u28 28) u52 52),(R u36 Z2024 36),(R u121 Z3150 121),Z4016⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u121 Z1265 121),(R u106 Z2361 106),Z3515⟩,⟨(R u12 Z520 12),(R u32 Z1554 32),(R (R Z2563 u52 52) u58 58),Z3749⟩,⟨Z898,(R u101 Z1892 101),(R u120 Z2889 120),Z3905⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2086 u33 33) u42 42),(R (R Z3232 u59 59) u64 64),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4088,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1109 85),Z2170,Z3302⟩,⟨(R Z296 u69 69),(R (R Z1363 u28 28) u59 59),Z2394,Z3578⟩,⟨(R u79 Z648 79),(R u101 (R u65 Z1703 65) 101),(R (R Z2642 u116 116) u123 123),Z3787⟩,⟨Z941,(R u101 Z1939 101),(R u121 Z2941 121),Z3956⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4134,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1159 85),(R Z2222 u123 123),Z3337⟩,⟨Z381,Z1435,(R u79 Z2424 79),Z3645⟩,⟨(R Z723 u94 94),(R u36 Z1775 36),(R Z2776 u56 56),Z3854⟩,⟨Z979,(R u101 Z1986 101),(R (R Z3104 u116 116) u122 122),Z4001⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4153,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1220,Z2325,Z3491⟩,⟨Z455,(R u32 (R u30 Z1503 30) 32),Z2483,Z3701⟩,⟨(R (R Z829 u76 76) u96 96),(R (R (R u36 Z1839 36) u44 44) u52 52),(R Z2830 u56 56),Z3879⟩,⟨Z1017,(R u120 Z2045 120),(R u30 Z3178 30),Z4024⟩⟩,⟨⟨(R u36 Z160 36),(R u121 Z1277 121),(R u106 Z2367 106),Z3522⟩,⟨Z532,(R u32 Z1562 32),Z2577,Z3757⟩,⟨Z906,(R u101 Z1898 101),(R u120 Z2905 120),Z3911⟩,⟨(R u85 Z1065 85),(R u121 Z2102 121),Z3239,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4098,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1130 21),(R (R Z2191 u44 44) u59 59),Z3317⟩,⟨Z332,Z1369,(R Z2408 u15 15),Z3613⟩,⟨(R u79 Z660 79),(R u36 Z1725 36),Z2700,Z3810⟩,⟨Z946,Z1958,(R (R (R u121 Z2945 121) u122 122) u123 123),Z3981⟩⟩,⟨⟨⟨Z87,Z4139,Z87,Z87⟩,(R u85 Z1170 85),(R u106 Z2261 106),Z3394⟩,⟨Z402,(R (R Z1446 u76 76) u96 96),(R u79 Z2428 79),Z3656⟩,⟨(R u79 Z756 79),Z1808,(R u120 Z2792 120),Z3861⟩,⟨Z984,(R u101 Z1997 101),(R u57 Z3112 57),Z4006⟩⟩,⟨⟨⟨Z139,Z4159,Z139,Z139⟩,(R Z1229 u96 96),Z2343,Z3501⟩,⟨Z502,(R u32 (R u30 Z1513 30) 32),Z2487,Z3721⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R (R u36 Z1844 36) u44 44) u52 52),(R u120 Z2840 120),Z3883⟩,⟨Z1026,Z2052,(R Z3205 u122 122),Z4028⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R (R (R Z1312 u10 10) u28 28) u58 58),Z2371,Z3545⟩,⟨Z554,(R u79 Z1591 79),(R (R Z2591 u116 116) u122 122),Z3761⟩,⟨Z923,(R u37 Z1907 37),(R u120 Z2909 120),Z3917⟩,⟨(R u85 Z1073 85),(R u106 Z2145 106),(R Z3258 u123 123),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4125,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1141 21),Z2200,Z3322⟩,⟨(R u79 Z344 79),(R Z1389 u123 123),Z2413,Z3618⟩,⟨(R (R Z693 u10 10) u16 16),(R u106 Z1756 106),(R u37 (R u21 Z2720 21) 37),Z3820⟩,⟨Z959,(R u37 Z1962 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3985⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4143,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u32 Z1187 32),(R u37 Z2281 37),Z3432⟩,⟨Z406,(R u30 (R u21 Z1456 21) 30),(R (R Z2456 u44 44) u64 64),Z3663⟩,⟨(R u79 Z773 79),(R Z1812 u100 100),Z2797,Z3866⟩,⟨Z990,Z2009,(R u121 Z3137 121),Z4012⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z4166,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,(R u57 Z1245 57),(R Z2354 u42 42),Z3509⟩,⟨(R Z506 u76 76),(R u30 Z1519 30),Z2537,Z3743⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2850,Z3899⟩,⟨(R Z1038 u116 116),Z2064,(R (R Z3210 u94 94) u122 122),Z4033⟩⟩,⟨⟨Z262,(R (R Z1337 u94 94) u122 122),Z2375,Z3563⟩,⟨Z558,Z1597,Z2613,Z3775⟩,⟨Z927,(R u37 Z1911 37),(R u57 Z2924 57),Z3944⟩,⟨(R u30 (R u21 Z1078 21) 30),(R u106 Z2156 106),(R Z3263 u123 123),Z4058⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
