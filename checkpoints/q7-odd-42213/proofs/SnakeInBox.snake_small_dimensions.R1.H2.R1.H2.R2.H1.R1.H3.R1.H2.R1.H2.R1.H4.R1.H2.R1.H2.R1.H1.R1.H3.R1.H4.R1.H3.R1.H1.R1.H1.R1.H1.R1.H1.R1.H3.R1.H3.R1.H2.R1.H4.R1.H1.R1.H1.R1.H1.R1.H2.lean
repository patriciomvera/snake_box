import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s2753263 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 2031811) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10994736881380318609442) (lf 100949364644900102929432590) (lf 3178765)) (node (lf 918828891648401540) (lf 3557187603) (lf 16846151899) (lf 3375433)) (node (lf 12282159239) (lf 12685107355) (lf 127008828350631) (lf 3359091)) (node (lf 95119098552453) (lf 1026937276495052932) (lf 2056403) (lf 14228414548))) (node (node (node (lf 4630683653) (lf 15772336214) (lf 4630683653) (lf 4630683653)) (lf 7315365933) (lf 114912791199888) (lf 3309861)) (node (lf 936828446616682632) (lf 1387141674136010772) (lf 14967070935) (lf 3391829)) (node (lf 14698127515) (lf 139100906021045) (lf 876643) (lf 3359103)) (node (lf 56628003282983) (lf 963883583311200390) (lf 8389615707) (lf 98967321215016))) (node (node (node (lf 4765048839) (lf 2031851) (lf 4765048839) (lf 4765048839)) (lf 3154436111) (lf 119311307415701) (lf 3309867)) (node (lf 14161240211) (lf 1396146124410372118) (lf 17181638864) (lf 3342685)) (node (lf 12819062927) (lf 69823216672815) (lf 139104127590573) (lf 14362476630)) (node (lf 100617059360903) (lf 1695949) (lf 141304224768237) (lf 116560312827956))) (node (node (lf 2751537157) (lf 1450033) (lf 999917878962176198) (lf 3522871)) (node (lf 117110136348821) (lf 855784546461073558) (lf 130307497435301) (lf 3408231)) (node (lf 1351843) (lf 1859779) (lf 131407143362735) (lf 15436316774)) (node (lf 101716705222823) (lf 100344827939109294114897932) (lf 17249042680) (lf 15772074038)))) (node (node (node (node (lf 1597573) (lf 1597566) (lf 1597573) (lf 1597573)) (lf 1925293) (lf 14027448463) (lf 3293461)) (node (lf 13892722831) (lf 12550840499) (lf 68725718605909) (lf 3490121)) (node (lf 963870385950048390) (lf 12550824091) (lf 1071984270166769830) (lf 3539315)) (node (lf 125905424130181) (lf 6912925767) (lf 1728691) (lf 15302156388))) (node (node (node (lf 11074084997) (lf 126459138850916) (lf 11074084997) (lf 11074084997)) (lf 15906250925) (lf 14698602707) (lf 3309863)) (node (lf 936845489248239752) (lf 103916265447573) (lf 1827023) (lf 3539285)) (node (lf 86322065875085) (lf 139100905971869) (lf 1925347) (lf 3473791)) (node (lf 30239724199943) (lf 5436399625) (lf 16980599003) (lf 116559507521576))) (node (node (node (lf 13355786375) (lf 1925246) (lf 13355786375) (lf 13355786375)) (lf 91277957943850287122137102) (lf 117112082825364) (lf 3522863)) (node (lf 5704425491) (lf 101717107957927) (lf 15504023779) (lf 3342687)) (node (lf 14966841487) (lf 4228358193) (lf 1067481769849749676) (lf 16912613500)) (node (lf 6715398561535624495238) (lf 1695939) (lf 140754468946108) (lf 12080472116))) (node (node (lf 92918464454789) (lf 3288703017) (lf 999917328870719638) (lf 3375425)) (node (lf 954862087049461892) (lf 136901614280873) (lf 1062975421309026468) (lf 3539303)) (node (lf 1351717) (lf 6778691653) (lf 7449976881) (lf 1278078)) (node (lf 101716168319113) (lf 15906480325) (lf 3227907) (lf 14227767363)))) (node (node (node (node (lf 1335443) (lf 14227955796) (lf 1335443) (lf 1335443)) (lf 1532067) (lf 16040845519) (lf 3473689)) (node (lf 13892968591) (lf 6863008549520194945170) (lf 1567320846287716428) (lf 3244363)) (node (lf 172041) (lf 4094124085) (lf 136904835915945) (lf 3219847)) (node (lf 125906229436549) (lf 47834057990151) (lf 141303956054201) (lf 1335403))) (node (node (node (lf 13221601413) (lf 138553766936676) (lf 13221601413) (lf 13221601413)) (lf 15906349229) (lf 1744981) (lf 3424553)) (node (lf 10109040946669330530323) (lf 846777897163571348) (lf 17248805081) (lf 3473751)) (node (lf 846763051944411276) (lf 1135011022429847708) (lf 7315693645) (lf 1179683)) (node (lf 88859811084653856798556166) (lf 1477224662940811272) (lf 2072701) (lf 11275165736))) (node (node (lf 11208417415) (lf 16040468655) (lf 188022797295686) (lf 3473717)) (node (lf 5704687637) (lf 105015642841255) (lf 1603340847750594628) (lf 3342691)) (node (lf 122058542629006) (lf 175926021685296) (lf 7449927759) (lf 11275567144)) (node (lf 22542605918217) (lf 1053962173398220994) (lf 69827243532351) (lf 12080627764))) (node (node (lf 1155085) (lf 97318524493969) (lf 16711885013) (lf 3506497)) (node (lf 3691175943) (lf 136351858458792) (lf 61029808136231) (lf 3342703)) (node (lf 55528894308389) (lf 55531042021381) (lf 1657385143260282928) (lf 12080930868)) (node (lf 8560118009301034123428) (lf 1695823) (lf 3326211) (lf 15301640259)))) (node (node (node (node (lf 1409359877) (lf 14228111444) (lf 1409359877) (lf 1409359877)) (lf 4094042157) (lf 663631) (lf 3293467)) (node (lf 114910844559503) (lf 33538661720085) (lf 69825364451415) (lf 3440973)) (node (lf 155037179535378) (lf 8389107765) (lf 136355080077480) (lf 3441021)) (node (lf 8412526040113556504708) (lf 118211393151111) (lf 140754200232120) (lf 16912449571))) (node (node (node (lf 7231862348606289805445) (lf 16644882534) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288719399) (lf 186922681532436) (lf 3162411)) (node (lf 14161191059) (lf 1499191) (lf 14899937488) (lf 3440987)) (node (lf 103364630315148) (lf 4228309039) (lf 68726792429645) (lf 12214992950)) (node (lf 127005338443943) (lf 647245) (lf 1711436586065690684) (lf 11275321384))) (node (node (lf 1122313) (lf 12819226767) (lf 1540282755446259734) (lf 3408183)) (node (lf 117108525670547) (lf 855785096552530086) (lf 1603340847750348836) (lf 3457381)) (node (lf 303139) (lf 811075) (lf 7449731119) (lf 1597596)) (node (lf 1333091880732508168) (lf 7315529805) (lf 1720444884831944766) (lf 117659958689846))) (node (node (lf 95118293082253) (lf 97318323159184) (lf 8255168603) (lf 3227973)) (node (lf 47832446984199) (lf 8254890043) (lf 1612349146650951718) (lf 3457393)) (node (lf 88253503491431971867082756) (lf 125907840311429) (lf 1007667) (lf 1597475)) (node (lf 8560118009301034107016) (lf 6375989319) (lf 3482023) (lf 876611))))) (node (node (node (node (node (lf 1106053) (lf 16912449603) (lf 1106053) (lf 1106053)) (lf 1433773) (lf 14027448519) (lf 3358995)) (node (lf 9731956871) (lf 3959873587) (lf 14698569883) (lf 3408201)) (node (lf 14429642887) (lf 16845873339) (lf 1071984270166999238) (lf 3391859)) (node (lf 125905692598437) (lf 1630279) (lf 2056371) (lf 14362001443))) (node (node (node (lf 4630814725) (lf 16644751446) (lf 4630814725) (lf 4630814725)) (lf 90673421238059478307602444) (lf 14430150867) (lf 3326245)) (node (lf 7674638247921714299016) (lf 101716973740197) (lf 1827035) (lf 3424597)) (node (lf 102814874558611) (lf 139100906021021) (lf 1007723) (lf 3383707)) (node (lf 30239321546759) (lf 1035941177349128326) (lf 8389615675) (lf 100066832859176))) (node (node (node (lf 9597689991) (lf 16912449643) (lf 9597689991) (lf 9597689991)) (lf 7449468967) (lf 118761551708356) (lf 3326251)) (node (lf 7748434236364146507923) (lf 1396149973036613654) (lf 1859683) (lf 3211615)) (node (lf 14966546575) (lf 12819325111) (lf 130307497500845) (lf 15302000740)) (node (lf 127005875364007) (lf 1679555) (lf 139105067180221) (lf 117659824472116))) (node (node (lf 73733) (lf 3288719401) (lf 999917878962176150) (lf 3359035)) (node (lf 117110136283269) (lf 101717107974313) (lf 1062977070778040516) (lf 3424615)) (node (lf 1368227) (lf 1613893) (lf 131407344877742) (lf 1278059)) (node (lf 97318121824393) (lf 14027432133) (lf 3162371) (lf 16644489270)))) (node (node (node (node (lf 1204359) (lf 117661971955796) (lf 1204359) (lf 1204359)) (lf 1433763) (lf 14966972615) (lf 3375385)) (node (lf 113811198713999) (lf 12148170899) (lf 68725718556749) (lf 3539273)) (node (lf 188437) (lf 16845856923) (lf 1071983720075411622) (lf 3252619)) (node (lf 99517413499013) (lf 5839052807) (lf 137454121795762) (lf 15435874339))) (node (node (node (lf 13221568645) (lf 15301697636) (lf 13221568645) (lf 13221568645)) (lf 12684992677) (lf 14430134419) (lf 3326247)) (node (lf 1204243) (lf 101716973625493) (lf 14967070935) (lf 3359063)) (node (lf 103914386186389) (lf 139100905906333) (lf 2056427) (lf 3506559)) (node (lf 56628540203047) (lf 5436383241) (lf 16980598971) (lf 117659019165736))) (node (node (node (lf 10134610055) (lf 16913465468) (lf 10134610055) (lf 10134610055)) (lf 11879702695) (lf 118761551593620) (lf 3375413)) (node (lf 46732801122323) (lf 105015777091751) (lf 8634112179769926238370) (lf 3514795)) (node (lf 104463940632718) (lf 516157) (lf 1135037413930401964) (lf 1179774)) (node (lf 8486285992611741450374) (lf 1794255) (lf 139105000063164) (lf 15772057652))) (node (node (lf 92368171745412) (lf 3288703017) (lf 14564384981) (lf 3408193)) (node (lf 1237015) (lf 101717040857256) (lf 1062977070777794724) (lf 3309933)) (node (lf 29140078370853) (lf 5704818693) (lf 7449747505) (lf 11274616867)) (node (lf 128105521225897) (lf 13758931085) (lf 3252619) (lf 14228676692)))) (node (node (node (node (lf 1597587) (lf 15772319828) (lf 1597587) (lf 1597587)) (lf 1053944579064430754) (lf 16040714383) (lf 3490073)) (node (lf 927837190414786694) (lf 1482805) (lf 12839492372788973043788) (lf 3260747)) (node (lf 153933104447496) (lf 8389107771) (lf 136904835899561) (lf 3375485)) (node (lf 6641602578041397330052) (lf 56630687883271) (lf 136904835801273) (lf 1925283))) (node (node (node (lf 11074183301) (lf 15301853284) (lf 11074183301) (lf 11074183301)) (lf 15906218125) (lf 51132995510293) (lf 3457321)) (node (lf 10134659219) (lf 828761849185206420) (lf 17248805073) (lf 3490135)) (node (lf 86321998758028) (lf 1564735) (lf 7315693613) (lf 1335440)) (node (lf 88859811120682653817520134) (lf 180324605132808) (lf 68727732019293) (lf 15771959336))) (node (node (lf 13355901063) (lf 12819226791) (lf 188022797295638) (lf 3506485)) (node (lf 46732801122309) (lf 105015642841239) (lf 1603340847750594596) (lf 3375461)) (node (lf 122058542596238) (lf 1597507) (lf 7449927727) (lf 12080873524)) (node (lf 10920688686960707141640) (lf 1679437) (lf 69826438225983) (lf 12214362166))) (node (node (lf 147339658502148) (lf 97318390276241) (lf 136354006221012) (lf 3522881)) (node (lf 5838659591) (lf 1531963) (lf 1612349146651181126) (lf 3375473)) (node (lf 55528088969221) (lf 97926681115943859833552900) (lf 202317522141232) (lf 12214255651)) (node (lf 8560081976655523119240) (lf 5436465223) (lf 3350935) (lf 15302418532)))) (node (node (node (node (lf 2483101701) (lf 125358687682646) (lf 2483101701) (lf 2483101701)) (lf 7315267629) (lf 663629) (lf 3326235)) (node (lf 114908697043081) (lf 1387141674136125476) (lf 69825364418639) (lf 3490125)) (node (lf 155037179789339) (lf 8389107757) (lf 1925227) (lf 3473789)) (node (lf 1368103) (lf 127007486173319) (lf 136904768684216) (lf 16912769148))) (node (node (node (lf 1105927) (lf 138553901154406) (lf 1105927) (lf 1105927)) (lf 4228259887) (lf 1531274456545656852) (lf 3195179)) (node (lf 12013723795) (lf 34638307680295) (lf 17181688024) (lf 3178845)) (node (lf 10403111055) (lf 8523341879) (lf 68726792429613) (lf 1179715)) (node (lf 100616656707719) (lf 647235) (lf 1711436586065559612) (lf 100067638165556))) (node (node (lf 2751537159) (lf 16040583343) (lf 119311441649815) (lf 3424567)) (node (lf 117110136283283) (lf 855785096552530070) (lf 130307766132933) (lf 3506533)) (node (lf 319523) (lf 1614019) (lf 69826438291535) (lf 14228357204)) (node (lf 1333091880732491784) (lf 6241755205) (lf 1720444884026638398) (lf 125356540198966))) (node (node (lf 112710479126669) (lf 1466419) (lf 6376087579) (lf 3342661)) (node (lf 12282159251) (lf 94905178124558541550665754) (lf 131407277777095) (lf 3482023)) (node (lf 88255274378863047984037892) (lf 125908377182341) (lf 811059) (lf 1335363)) (node (lf 385069) (lf 7449731143) (lf 3514795) (lf 1925187))))) (node (node (node (node (node (lf 1204357) (lf 16913031292) (lf 1204357) (lf 1204357)) (lf 1417379) (lf 14966989007) (lf 3522835)) (node (lf 113809185431687) (lf 3691405331) (lf 16846119067) (lf 3424585)) (node (lf 14429905047) (lf 12819325083) (lf 1071984270166999206) (lf 3473779)) (node (lf 99517145063557) (lf 5839118407) (lf 1859795) (lf 14362632278))) (node (node (node (lf 9463472261) (lf 138552827412566) (lf 9463472261) (lf 9463472261)) (lf 11879686309) (lf 14698586323) (lf 3211559)) (node (lf 936845489248256140) (lf 101716973740181) (lf 14967038159) (lf 3473749)) (node (lf 120407060603027) (lf 103915996946589) (lf 1941739) (lf 3408255)) (node (lf 56628540153895) (lf 5436399685) (lf 8523833435) (lf 11274838056))) (node (node (node (lf 10134560903) (lf 16913358972) (lf 10134560903) (lf 10134560903)) (lf 4228243471) (lf 118761551708308) (lf 3522861)) (node (lf 1220629) (lf 11437260579116744491030) (lf 6913040483) (lf 3277151)) (node (lf 14966841499) (lf 12819292335) (lf 139104127393965) (lf 15436218470)) (node (lf 127005338427527) (lf 1794253) (lf 140754468946156) (lf 125356405981236))) (node (node (lf 335881) (lf 3288719401) (lf 972895731106496662) (lf 3391803)) (node (lf 810733704834072708) (lf 136901614297269) (lf 1062977070778040484) (lf 3457383)) (node (lf 1466531) (lf 5704884293) (lf 131407344681134) (lf 2031772)) (node (lf 101716168335497) (lf 15906513101) (lf 3187075) (lf 138550679928886)))) (node (node (node (node (lf 1335431) (lf 125358553464916) (lf 1335431) (lf 1335431)) (lf 1532079) (lf 16040714439) (lf 3408153)) (node (lf 11745222791) (lf 12550856883) (lf 12839492372788973043788) (lf 3162443)) (node (lf 1543675913) (lf 9224227824150620029082) (lf 136904835916005) (lf 3449251)) (node (lf 125906229502117) (lf 6912794631) (lf 141303956185305) (lf 15436374118))) (node (node (node (lf 10000375941) (lf 15772450916) (lf 10000375941) (lf 10000375941)) (lf 11611185293) (lf 14698569875) (lf 3375401)) (node (lf 1543675923) (lf 103915996881045) (lf 14967038159) (lf 3408215)) (node (lf 103914386186381) (lf 851282596235411612) (lf 1941613) (lf 3539327)) (node (lf 56628540137479) (lf 180325276237892) (lf 16846119099) (lf 125355600674856))) (node (node (node (lf 11208351879) (lf 2031742) (lf 11208351879) (lf 11208351879)) (lf 12819243183) (lf 1761367) (lf 3391797)) (node (lf 3556941829) (lf 105015777091735) (lf 1876069) (lf 3228003)) (node (lf 122056126677134) (lf 516145) (lf 1957999) (lf 1277987)) (node (lf 1384489) (lf 1925327) (lf 140754468831420) (lf 16644472884))) (node (node (lf 92368641532038) (lf 401453) (lf 136903762043093) (lf 3440961)) (node (lf 3691175955) (lf 136351858475188) (lf 1892455) (lf 3342701)) (node (lf 55528357437477) (lf 6778560517) (lf 202317522370640) (lf 11275624488)) (node (lf 128105521160329) (lf 15906480269) (lf 3260675) (lf 14362001475)))) (node (node (node (node (lf 873787397950718084) (lf 16644735060) (lf 873787397950718084) (lf 873787397950718084)) (lf 1417261) (lf 8781650092566125265038) (lf 3522841)) (node (lf 114908697059469) (lf 33538661834789) (lf 1567320846287667276) (lf 3293515)) (node (lf 1269787) (lf 68723570860085) (lf 128108541542568) (lf 3391869)) (node (lf 8412490009117514285188) (lf 98531217821735768159698950) (lf 140754200363224) (lf 2031651))) (node (node (node (lf 13221666949) (lf 15435915366) (lf 13221666949) (lf 13221666949)) (lf 8707709976289488437388) (lf 186923151433796) (lf 3506473)) (node (lf 10403094675) (lf 846776247694688404) (lf 17248755921) (lf 3539287)) (node (lf 103364630364308) (lf 4228341815) (lf 8389501005) (lf 11275468840)) (node (lf 88859811120685952352403462) (lf 180325276237832) (lf 68726792364093) (lf 16644374568))) (node (node (lf 13356032135) (lf 11745419407) (lf 188022327394326) (lf 3522869)) (node (lf 10182981059645083369476) (lf 100617327796375) (lf 1603336999258325028) (lf 3391845)) (node (lf 999903581216882830) (lf 565315) (lf 8523735119) (lf 12215091254)) (node (lf 1333091880732508196) (lf 5436448837) (lf 1720444884832075870) (lf 13087719478))) (node (node (lf 86321394720901) (lf 97318457409704) (lf 1794139) (lf 3547567)) (node (lf 5838921751) (lf 4228358203) (lf 1612349146651181094) (lf 3408241)) (node (lf 55528894341157) (lf 125908377247941) (lf 202317387923504) (lf 12215148598)) (node (lf 8560118005452542083208) (lf 6376005711) (lf 3416479) (lf 15435874371)))) (node (node (node (node (lf 4630585349) (lf 126458199326806) (lf 4630585349) (lf 4630585349)) (lf 4094009381) (lf 14027448465) (lf 3178789)) (node (lf 114910844559501) (lf 1387141674136125460) (lf 1576312102422495310) (lf 3359055)) (node (lf 10537361555) (lf 68723570810925) (lf 893035) (lf 3506557)) (node (lf 30239724216359) (lf 127008023044231) (lf 2056315) (lf 1032227))) (node (node (node (lf 2617434119) (lf 15436071014) (lf 2617434119) (lf 2617434119)) (lf 7449485359) (lf 1531274456545656852) (lf 3244331)) (node (lf 14161207443) (lf 1396149973036711974) (lf 17181688016) (lf 3277149)) (node (lf 12819062935) (lf 8523341871) (lf 110016824868412175078228012) (lf 1597584)) (node (lf 127005875314855) (lf 745539) (lf 14020088513050138345532) (lf 12080144436))) (node (node (lf 73735) (lf 16040452239) (lf 118211661586583) (lf 3473719)) (node (lf 99516339626117) (lf 828762948696850582) (lf 130307766132901) (lf 3539301)) (node (lf 417827) (lf 1630403) (lf 69826438291503) (lf 14362574934)) (node (lf 101716168335525) (lf 7315497029) (lf 14093884496544365527102) (lf 126456051843126))) (node (node (lf 95118293049477) (lf 3691421747) (lf 12765696389844770185242) (lf 3211591)) (node (lf 14429642899) (lf 12819341499) (lf 131407277777063) (lf 3506545)) (node (lf 88255274414894044026257412) (lf 954875284410613892) (lf 203417839222834) (lf 1597603)) (node (lf 483373) (lf 5302181903) (lf 3547567) (lf 1597547))))) (node (node (node (node (node (lf 1335429) (lf 1032259) (lf 1335429) (lf 1335429)) (lf 1532077) (lf 16040730831) (lf 3277077)) (node (lf 11745239183) (lf 12282405043) (lf 1126021967331868826) (lf 3457353)) (node (lf 118209782145159) (lf 16845889723) (lf 1044962122311188646) (lf 3506547)) (node (lf 125906229469349) (lf 6912860231) (lf 1859763) (lf 15301640227))) (node (node (node (lf 10000343173) (lf 14362329174) (lf 10000343173) (lf 10000343173)) (lf 12685025453) (lf 14295916691) (lf 3227943)) (node (lf 936845489248256136) (lf 103916265447589) (lf 1827031) (lf 3490133)) (node (lf 981886983818403986) (lf 139100905971885) (lf 1958123) (lf 3441023)) (node (lf 56627600613383) (lf 4765294601) (lf 8523833403) (lf 13087604776))) (node (node (node (lf 11208302727) (lf 1032299) (lf 11208302727) (lf 11208302727)) (lf 7449600047) (lf 972894631594852500) (lf 3457327)) (node (lf 3556941843) (lf 105015777091763) (lf 106993846205060452603936802) (lf 3318163)) (node (lf 14966513807) (lf 105015844192430) (lf 1135037413930598572) (lf 2031760)) (node (lf 127005875298439) (lf 1925325) (lf 1153060609606910140) (lf 126455917625396))) (node (node (lf 92918464454791) (lf 401455) (lf 999917878962077846) (lf 3350935)) (node (lf 954848892909928580) (lf 136901614297257) (lf 1044961022799544484) (lf 3506535)) (node (lf 1859747) (lf 6778626117) (lf 7449976913) (lf 16912711804)) (node (lf 101716705222821) (lf 14027432077) (lf 3195139) (lf 12214845494)))) (node (node (node (node (lf 1597575) (lf 126458065109076) (lf 1597575) (lf 1597575)) (lf 1925295) (lf 13893165199) (lf 3424537)) (node (lf 13892706439) (lf 12282388627) (lf 1567303803656110156) (lf 3195211)) (node (lf 188425) (lf 1548349) (lf 128108608659625) (lf 3187075)) (node (lf 125905692565637) (lf 56630687948871) (lf 141303956185273) (lf 1925155))) (node (node (node (lf 11074117765) (lf 16644866148) (lf 11074117765) (lf 11074117765)) (lf 15906218149) (lf 8043744303020015894674) (lf 3408169)) (node (lf 1812127763) (lf 846777897163571364) (lf 14967054545) (lf 3424599)) (node (lf 103914386137229) (lf 1135011022429913260) (lf 8389501029) (lf 1278096)) (node (lf 88858040197222780681601030) (lf 1477224662940811272) (lf 1135045110511911098) (lf 126455112319016))) (node (node (node (lf 13355835527) (lf 16912466044) (lf 13355835527) (lf 13355835527)) (lf 11879702671) (lf 52232641372183) (lf 3424565)) (node (lf 5704425477) (lf 101717107859607) (lf 59930162520101) (lf 3309923)) (node (lf 122058542629014) (lf 499761) (lf 8523735143) (lf 1335452)) (node (lf 26940786663461) (lf 1794243) (lf 69827243663455) (lf 138550545711156))) (node (node (lf 92368641532036) (lf 401449) (lf 16711885015) (lf 3473729)) (node (lf 5838659603) (lf 136351858475176) (lf 61029808365607) (lf 3285391)) (node (lf 29139809902597) (lf 55531042086981) (lf 202317522370608) (lf 12080021539)) (node (lf 6789194545579406164104) (lf 1062963875027648652) (lf 3293443) (lf 14362894422)))) (node (node (node (node (lf 1089541) (lf 138552693194836) (lf 1089541) (lf 1089541)) (lf 3288703013) (lf 1712209) (lf 3195163)) (node (lf 114908697059465) (lf 29140480991253) (lf 1826911) (lf 3342667)) (node (lf 155035032051730) (lf 4094074925) (lf 136355080093864) (lf 3416479)) (node (lf 8412526037914533249156) (lf 127008023109831) (lf 140754200363192) (lf 2031779))) (node (node (node (lf 13221798021) (lf 15772467302) (lf 13221798021) (lf 13221798021)) (lf 1433647) (lf 186923151433748) (lf 3522857)) (node (lf 12013707411) (lf 846777897163456660) (lf 140752388292816) (lf 3359067)) (node (lf 103364630364300) (lf 8523341883) (lf 8389500973) (lf 12080775220)) (node (lf 100617059377319) (lf 180325276221448) (lf 1711436586065690716) (lf 138549740404776))) (node (node (lf 7305658333200028598407) (lf 16040452263) (lf 1540282755446259734) (lf 3359031)) (node (lf 99516339626131) (lf 105015642742935) (lf 13134568224772871192612) (lf 3424613)) (node (lf 1335331) (lf 581699) (lf 8523735087) (lf 1278019)) (node (lf 1333088032240467976) (lf 6241787981) (lf 1720444884832075838) (lf 116560447045686))) (node (node (lf 95117487743109) (lf 97318457376912) (lf 6376104027) (lf 3178821)) (node (lf 47832446984211) (lf 4094124083) (lf 1612345298024710182) (lf 3441009)) (node (lf 55528894275589) (lf 117111747289221) (lf 1007715) (lf 548899)) (node (lf 8560118009301034123400) (lf 7449747535) (lf 3449251) (lf 15436636262)))) (node (node (node (node (lf 2483200005) (lf 14362173526) (lf 2483200005) (lf 2483200005)) (lf 7315234853) (lf 14027432081) (lf 3227941)) (node (lf 792713258540826760) (lf 1387137825643986964) (lf 1576329145188302926) (lf 3375445)) (node (lf 12550643867) (lf 103916399665309) (lf 909419) (lf 3539325)) (node (lf 25841275035655) (lf 1035945575865442498) (lf 8523849851) (lf 1335422))) (node (node (node (lf 4764917767) (lf 2031723) (lf 4764917767) (lf 4764917767)) (lf 4228243495) (lf 117112149942421) (lf 3260715)) (node (lf 12013756563) (lf 1396149973036711958) (lf 140752388292816) (lf 3293533)) (node (lf 14966546583) (lf 69823216705591) (lf 139104127590605) (lf 14228258900)) (node (lf 127004935774343) (lf 12175328519692063703106) (lf 1711436585126035516) (lf 13087703092))) (node (node (lf 2751537159) (lf 8781505959783715618958) (lf 122609976533143) (lf 3506487)) (node (lf 117108525670533) (lf 855785096552431766) (lf 128108474179749) (lf 3359079)) (node (lf 811043) (lf 1728707) (lf 110621361574202983892762670) (lf 15302099044)) (node (lf 128104447402149) (lf 7315628109) (lf 17249050873) (lf 12214689846))) (node (node (lf 112711552966797) (lf 3959857203) (lf 14967070931) (lf 3342663)) (node (lf 118209782145171) (lf 12685107379) (lf 128108608413863) (lf 3539313)) (node (lf 99517413531813) (lf 1026932878448541828) (lf 2056419) (lf 14227767331)) (node (lf 483375) (lf 7449862223) (lf 3383707) (lf 2031683))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xada428c38908a1 0x62e06e818b064a 0xada429c28705b5 0x176242ac0dd030a) (w 0x8b409848578b3e 0x1a9421a48598456 0xda426c86d90bf2 0x14c20a45f98a5e)) (q (w 0x93412884a902a6 0x217638b86d490b7 0x34414e485f8dea 0x1aaa431c27d10c3) (w 0x219e34088658e46 0x1c52434c7230cad 0x67415e486b8e2e 0x18f40bd82010682))) (q (q (w 0x17a42f285eb0c3a 0x1412436c0010bc6 0x153c2eb486f8b0e 0x21ce432860a90e3) (w 0x21d62ec8579057d 0x17dc2fd87270cbe 0xf4243bc6af0d66 0x5243cc4a90946)) (q (w 0x110c222803501b2 0x17142c0844490f7 0x21fe13e82be90fb 0x1c4c440c7230e41) (w 0x47406b81309107 0x221e43586f4910b 0x13ca444c56d0b6e 0x1c8c34f488b898a)))) (q (q (q (w 0x1c5c335488d8d56 0x2246388868e911f 0x15f2449c88d0871 0x193a380c5ff0e02) (w 0x1bec358464f8e1a 0x21a432548958dca 0x226638b86a0912f 0xa7a447c88f0c99)) (q (w 0x1a8a44dc5f50c9a 0x129c231489d8e1a 0x228619d85d8913f 0x185a451c7230cd1) (w 0x1c8c38946178e22 0x229e0bf8212914b 0x90612282410579 0xa7a122c3ed0b95))) (q (q (w 0x1c8c37948a984fa 0x1bd2456c6df1157 0x1b1c34a48af8e2e 0x22c610083bf0c82) (w 0xac2459c1bb05b9 0x36c00a48b58516 0x22e61fe8450916f 0x190a45dc30f0b91)) (q (w 0x1112321c2010be6 0xca42e448bd8846 0x23061128212917f 0x52461c7170c99) (w 0x194a400c7971002 0xa7c462c6a70d96 0x232613e88c78872 0x232e36c86fb0d49))))) (q (q (q (q (w 0x52466c4d50872 0x6f428448cf823a 0x234e19482b091a3 0x1c8246ac1b705bd) (w 0x1b2c35348a39146 0x2366462843891af 0x173246dc2e90b2d 0x1c8c36f48dd8a5a)) (q (w 0xb72470c6d311bf 0x16a424348e38b12 0x1906320820091cb 0x15cc455c8ab0e41) (w 0x23a645585d691cf 0x4962168125090d 0x1c62469c28711a5 0x1c3438c464f8c9e))) (q (q (w 0x23b632785ba91d7 0x38c45b48ef8542 0x83424085ae916f 0x21a438948f1841e) (w 0x23d624b88a091e7 0x18ba47bc33b0579 0x23ee32688f98e2e 0x5c4137829b03aa)) (q (w 0x23fe1f4854a91fb 0x1c7a480c5ad0b15 0x108c43d49038bfa 0x1540b1835d0742) (w 0x1abe38686ae90f7 0x241e22889058e4e 0x16e2484c70d0d09 0x196a481c6611206)))) (q (q (q (w 0x242e393865b8e1a 0x18f4486c70b0bd1 0x8bc2a5490f8002 0x7e2488c4e309ce) (w 0x244e2a58229045e 0x18c248ac3270425 0xc8448a49178e1a 0x44868690922b)) (q (w 0x229c159490d877e 0x246613e829a914f 0x16e248dc70b0d21 0xa1c159491d861e) (w 0x1a8438b8682923f 0x248e09084869243 0xaf2492c53f09c9 0x9f415e49278af6))) (q (q (w 0xc8c19582129253 0x24b60b884d49257 0x54c0a68305068d 0x17c62f985f0860b) (w 0x23fa2f9c28b0185 0x13940fc84e70452 0x10d247fc2e9030e 0x84a497c5f50d42)) (q (w 0xacc15883430456 0x162a498c28710a6 0x21943894933851a 0x24de36586b2926b) (w 0x35c45a49398cbe 0x24ee42a8015116b 0x84a49ec17103a9 0x374469493f851a)))))) (q (q (q (q (q (w 0x250e19d89289283 0xa724a2c5a90b15 0x14bc3ed49478632 0x252e23685949293) (w 0x7224a6c40b0741 0x7624a7c24b03c2 0x24e4160495184de 0x25562fe868a92a7)) (q (w 0xc644abc5370b71 0x256e365868892b3 0x15a42dc495d8c6a 0x18562fe861492bf) (w 0xed24b0c4ab08c5 0xda421a496380ca 0x259e44e871892cb 0x194c2fd86a7086d))) (q (q (w 0x17ac2f480008bf7 0x17dc35184368bd3 0x17de2dd85eb8e32 0x17da351c8f90d41) (w 0x47c0a748f98632 0x2406214890092d3 0x1f124b5c0650765 0x34447c496d86d2)) (q (w 0x25be1b487da91f3 0xb6a4b8c3dd0b6d 0x25ce0b181c3127e 0xaba4bac0d10f75) (w 0xa1c3e54977850e 0x25ee2fe863692f3 0x84a330c5fd0cc1 0x344454497d8372)))) (q (q (q (w 0x25fe2fe86549153 0x25da487c90f0401 0xb9448f4981831a 0x26161b184e69307) (w 0x17ee2bc85fb0539 0x23e647c831901a2 0x18f410049878f42 0x17ae2f585b68c7b)) (q (w 0xefa4c4c57709a1 0xc7c10946918d22 0xc0c453498b864a 0x1be2453c52b0b06) (w 0xda41d646f98df6 0x263e2c182b4931b 0x264632687170c19 0x24f24c9c85d0d05))) (q (q (w 0x2174317499584de 0x15d42fe86fe932f 0xcc15845fd8ce6 0x266e014806a9333) (w 0xa7a4cec22b0561 0x1bec343499f81a2 0x1d4a4d0c6110d0f 0x2fc14849a381a2)) (q (w 0x26964908438817f 0x269e47b85791141 0x17fe2ff86570e42 0x25da4d4c0750271) (w 0x47c18649ab85ca 0x26be1728852935b 0x10e24d8c54109c9 0x17624d9c4e706c6))))) (q (q (q (q (w 0x226430649b58af2 0x17942f18000936f 0x1796174893a8bc7 0x18ca49dc8650c95) (w 0x26ee30889b98df6 0x11524dec87308a9 0x3d413e89bf92a6 0x5640ae899e9383)) (q (w 0x271609083d09387 0x253a307c70d0c1d 0x15e42ea494f82c6 0x27261ae83a0938f) (w 0x11124e5c991053d 0xdec27349cd818a 0xad401b8014939f 0x11142258589084e))) (q (q (w 0xc0c19849d1916e 0x262c2f249d38462 0x16e22f2c1630372 0x47409a49d58632) (w 0x276602a89c893af 0x16ea4edc0790149 0x193438a829d0af2 0x11b443d45f58bea)) (q (w 0x1d4467487b93b2 0x233e2208139026a 0x20ca4eec37b0895 0xa3c2c549df89ce) (w 0x47406149e1884e 0x109c14789e381b2 0x1b2c36d84d893cb 0x27a621483d093cf)))) (q (q (q (w 0x195c4f5c7230c59 0x27b609081348caf 0x16da4f7c0b50299 0x108c23149f18a5e) (w 0xc2c184858a93e7 0xd7422f894c8617 0xefc44886c288bf 0x2536180832e9123)) (q (w 0x11524fac2550125 0x1c6a49cc2c51272 0x15e431985b90df6 0x14bc18c88fd132a) (w 0x23f611583308c67 0x27de2ea88ab0add 0x12f24fcc59f1141 0xd741d0840b0806))) (q (q (w 0x225c14e49fb80aa 0x27fe237859493fb 0x209a500c4ff13f6 0x280e23789c19382) (w 0x282502c2e50b2d 0x2442503c02b0062 0xecc1d083630782 0x28261ae838308de)) (q (w 0x54c0a7840f1389 0x12e24e2c35d10f2 0x107c1d08a0b894e 0xbac16789c50782) (w 0x1da43a58a090b36 0x19b434483510666 0x18c431a870d0d96 0x1541ae806503b2))))))) (q (q (q (q (q (q (w 0x9bc18c82931092 0x213c3dc86331066 0x177c28084ff0336 0xe5c4e046339402) (w 0x218c40c876910f6 0x213c18c83830336 0x6f43f38a010bbe 0x27a4231487b8c66)) (q (w 0x3d44138879072e 0x1c5c32c82c101d6 0xd740cd887b0c9a 0x6f43f3827d1092) (w 0xda44ef49c18c66 0x2064068843906c6 0x3ac25384630846 0x1b2c32c86a70582))) (q (q (w 0x193432983a10e2e 0x166c43d83c103ba 0x1f9c13e8a031382 0xe0c0cd8633037a) (w 0x140427f805506ba 0x18ce1f484e48743 0x25741d9464d89ce 0x21ee032836903b2)) (q (w 0xd8c22549c18706 0x16e42bb84d113bf 0x1c3438b87190daa 0x1940ec86310c5e) (w 0xd740b1819b116e 0x213c297826f00aa 0xba43dc8a010bbe 0xe843e884ff0b36)))) (q (q (q (w 0x18c44e088188c63 0xba43dc826f0336 0xe843e884ff0b36 0x27044e888188c63) (w 0xd740cd8631061e 0x1ee4137805502c6 0x1f4427f859b05d2 0x100c25c46318742)) (q (w 0x29403d89108dab 0xecc20b83630e96 0x18d43658689076a 0x9bc424806503b2) (w 0x18c441983830ed2 0xba40e487b904aa 0x66c2cd82e5129e 0x177c280805502c6))) (q (q (w 0x13fc1d087d11402 0x18dc4aa8a088c63 0x19443d81d91066 0x2064424838304de) (w 0x17943b4463788e2 0x1f4431886370f72 0x1541ae819b0742 0x177c424850109fe)) (q (w 0x1c8c36943a19402 0x17962bd84d28a03 0x195436b8631853e 0x1c7c38c86750e1a) (w 0x1956236859a8c6f 0x15ba43dc06503b1 0x15dc2ee48b791d2 0x11c42cc45dd89e6))))) (q (q (q (q (w 0x253e237859891d3 0x17524aac087014d 0x140439049c18a9e 0x239e47385d48e43) (w 0x141a4e8c70d0e4d 0x280628689e98992 0x1b5a501c921076d 0x13642dc88eb91d6)) (q (w 0x283625284609413 0x266614389991355 0x283e21484a108c1 0x284607f842b08c9) (w 0x1aaa509c3690871 0x223421b4a1593d6 0x1b2c3734a1788a6 0x286e1b184e89433))) (q (q (w 0x13d42dc88a50dbd 0x1152452c4c50a5e 0x1a2250ec4f9112a 0x65415746899432) (w 0x1b8250cc2070512 0x15416e4a1f8e2e 0x5a415b4a2180a6 0x289620685649447)) (q (w 0x4e2513c9930765 0x219c1d94a29845a 0x28b626485049457 0x1bda517c46f0b35) (w 0x1b8c2b78a318e1a 0x28d637985729467 0x2292519ca3309e9 0x1152452c59f0a9e)))) (q (q (q (w 0x28de1c48437111a 0x13142a7852f1465 0x28ee42f856e9473 0x15ec36586e709ed) (w 0x15dc27946b38d66 0x11543598938947b 0x10ec4b385bc8d67 0x1b5a21dc36f0a72)) (q (w 0xea42b946d78e1a 0x28fe46584d09273 0x1b8a520c52d0b8d 0x167c47349d193a2) (w 0x1efc3e5887891cf 0x1b9637d86e490f3 0x10e2350ca1f0d41 0x129c25f4a1f92da))) (q (q (w 0x291625284be9487 0x1b7a523c4a10975 0x14bc2dc46df93d6 0x29261c1850a93d7) (w 0x29360cd8a4b8a9a 0x28261b4852f1411 0x1a9e29789e70d4d 0x16f626c88eb0b79)) (q (w 0x279e0cd80eb05b9 0x166a36cc6fb0db1 0xbf447e4a4f8a1a 0x1a1247ec2b30562) (w 0x21c12f46859462 0x29462c182b09463 0x294e21c80c50b92 0x5a42c18a4109b1)))))) (q (q (q (q (q (w 0xb62520c2b70562 0xd8c1f74a558386 0x11ac4f94a578a5a 0x9c01482b693e7) (w 0x288e0628a2294b3 0x72252dc11f0269 0x297612982d700a2 0x1aaa52fc54f101d)) (q (w 0xda422a84d50a02 0x2302280c4c50712 0x12428346ab849a 0x16dc44385749183) (w 0x298e2c382ae94c3 0xaca532c363076d 0xf942604a678b0e 0x17c62f8800094d3))) (q (q (w 0x13a2530c59f14c1 0x71c16e4a6b8452 0x29be1c486b294db 0x54a538c38909f1) (w 0x8341984a73810e 0x29de0c882b294eb 0xb6253cc417097d 0x94c16e4a7b84ae)) (q (w 0x84c53ec28710a6 0xed2540c5ab14ff 0x131427a4a838d0a 0x26764ce82b2950b) (w 0x15ba543c9a50765 0x22bc2b74a898a9e 0x19d433947158e2a 0x22be19982d88ce7)))) (q (q (q (w 0xd1416f825502a5 0x2a3601781389517 0x2a3e1c484c509ed 0x9d2548c59d0b95) (w 0x29f44984a93844a 0x2a562cf85ba9263 0x2a5e2a783891439 0x2a66023804d013d)) (q (w 0x2a6e005800301cd 0x176a54ec05105b1 0x1a9c21c4a9f93a2 0x1b8e38686e28d4f) (w 0xed2386c4970975 0x167c5044aa190ce 0x2a8e26d85c49413 0x19e2552c59f0bad))) (q (q (w 0x13a248dc3bf1236 0xda44184aa78afe 0xbc11681949553 0x27d602689f49557) (w 0x2aaa52ec16314b9 0x5941484aab82c2 0x16be29585ae8523 0xe7a2b1c5270ac5)) (q (w 0xd741d1439f86ba 0x132e1b084ca8747 0xdf2217c35f085d 0xd6c1bf437d86b6) (w 0xe061ad838086ff 0x72a0e4c1630391 0x149c2b241cb82c6 0x152629285488acb))))) (q (q (q (q (w 0x151a2a5c5250a95 0x5840ca45478a4a 0x64e0b08192832b 0x6620cbc161032d) (w 0xc2405f419982c2 0x274e2e189d2817f 0x2892355c1610d55 0x147429e4a258a4e)) (q (w 0x6ce0ad81b28a7b 0x6d20d7c15b035d 0x56c0d841b582b6 0xdce1aa83728363) (w 0x5e21cac3570729 0x147c2af417982b2 0x131e29084c68abf 0x5f20bdc15902f5))) (q (q (w 0xb944cc417d82b2 0x23a62ef88e89333 0x2862489c5251225 0x122c21d4a198422) (w 0x22e624d88b88877 0x233a42dc24f10b5 0x56443648cf86b6 0x17be2f7800090db)) (q (w 0x22f3c5e70001 0x180c05840018bda 0x2c630280b08bdb 0x802301c6390401) (w 0x18fc10046058c76 0x88e32282228403 0x92231cc6470491 0x198c17d42498c92)))) (q (q (q (w 0xbee33282fa8c77 0xefa31fc68d077d 0x1a4c1df46458d1e 0x192634a83be8c8f) (w 0xf821dfc697077d 0x1a641f046638d36 0x100634e840087c3 0x11f2332c6b708f9)) (q (w 0x1b34263447d8d72 0x1a3e36884c68d1b 0x15f2263c6cf098d 0x1c242be46938e06) (w 0x1a5e383857c8d2b 0x17b22bec7050af9 0x1c8c31d45ed8e46 0x100639184008c77))) (q (q (w 0xbea332c7230cc9 0x1c5c34942fb8e2e 0x18e637d86388d27 0x198a309c6cb0c25) (w 0x19d405846638d96 0x88e33a82228163 0x180a124c6750491 0x1c3c31f46038e1e)) (q (w 0x179e38885e68c7f 0x1912302c7110c09 0x1c2c30f46458e22 0x189e38586268c3f) (w 0x1a3233ac70b0cf1 0x1bbc00046798e16 0x80637782008003 0x1822323c6ef0c8d)))))))) (q (q (q (q (q (q (q (w 0x1b1c30c46098d8e 0x1a3636386be8c33 0x19222f7c6c70bdd 0x199c31146498d8e) (w 0x186e333861a8c47 0x52315c6670c55 0xd7c00a43c98792 0xd6e1ad801486bf)) (q (w 0x52333c7790029 0xd4c00a46998ffa 0xd761ae801486a7 0x521b0c3610029) (w 0xf3c00a43c38786 0x1a6e3d38014879f 0x5234ec7f30029 0x201400a46b78fd6))) (q (q (w 0x1afe40480148d73 0x52363c7ef0029 0x1fdc00a46cb8faa 0x1b3e3df80148d9b) (w 0x52368c73d0029 0x4c1e840158eb2 0x1bbe3be83d08027 0xf42004c00907a1)) (q (w 0x1e4c377400f801e 0x132e0b384ca87a3 0x199a05fc165017d 0x1e4434c466782ae) (w 0xd4e3bd83528d33 0x1a3a1b0c16706c1 0x57c263468f82be 0x19e60af8678898f)))) (q (q (q (w 0x1a7234dc76d0d35 0x1e0435b469d8f12 0x1ae63cd86b88d6f 0x1b1a35fc79f0d7d) (w 0x1dd436546c78f0a 0x1b363c686cc8d97 0x1b42367c7710d9d 0x1d3c00a46d18e66)) (q (w 0x1bbe4b982de802b 0x18c237dc51311fd 0x5c426c463182e2 0xa0413f890e8e07) (w 0xa8414e816f0e0b 0x3c00988008e0f 0xa6a384c8410012 0x1c644bf86d70bca))) (q (q (w 0x5c429785b90e3e 0x1c2e0de85068bcb 0xb62387c661057d 0x8c42e4471191fa) (w 0xfa42c087178a92 0x1c8e43e84450896 0x1f1a399c3890f8d 0xda4419473d8a9e)) (q (w 0x1de60c282b28eb3 0x17123bec3190ea5 0x21dc22947178e2e 0x1e9e0de85048f27) (w 0x15dc32886d909a5 0x14bc0b885e50536 0x27a2f2c5e50af2 0xaba3dfc24d04b2))))) (q (q (q (q (w 0x286414487d58066 0x1fbe55581388fd7 0x226421c47f3856e 0x17ee2fd85f68fef) (w 0x243a3fec46d0b31 0x652402c1a1034e 0xabc1588033045e 0x20262e685c90b06)) (q (w 0x1fae14487eb0561 0x46243bc0ed0bd1 0x160c2e540af815e 0x25ce2c0846491ff) (w 0x15ba487c283121d 0x75250cc51d0a3e 0x248a556c15b02b2 0x2abe2d484ab0852))) (q (q (w 0xa2c21580fd0185 0x14f2558c0d7023a 0xafa375c6490dd6 0x2ad60768ab3850a) (w 0x2ade44c80c50871 0x54a55cc5ab0b91 0x43034abb8106 0x181e11281948003)) (q (w 0x2af61f4803706fd 0x13da55fc10508c5 0x38c1a94ac1834a 0x3842224ac381b6) (w 0x2b1e0718444958b 0x1314564c54f09e5 0x1941b483b69597 0x2b3e0d182c0959b)))) (q (q (q (w 0x2124004800f0d7d 0x20c03c809e95a3 0x57c269878695a7 0x3c443b4ad582b2) (w 0x2b5e440860a90ef 0x134243ac88110e9 0x1fc44018ad98a5e 0x210a56dc35506b2)) (q (w 0x2b7628e85230b72 0x203456fc59f13d5 0xc41bf4ae1902e 0x38409c844907d6) (w 0x2b962d185ba95c7 0x2b9e07e81031001 0x2ba611d823d0bad 0xadc15a828705dd))) (q (q (w 0x2bb6082846495d7 0x28c2577c02109b1 0x95c48a4a31868a 0xb0a578c1630a4e) (w 0x75a579c23b0472 0x24ba57ac15b02b2 0xc4c5724af786de 0x2be60328af495cb)) (q (w 0xf5457dc9890b6d 0x406a4afd8a72 0x2bfe01f84f68003 0x2c061fc83ff09e5) (w 0x134257fc03d15fd 0x5cc5774b03898a 0x1af4064849295df 0x124e34886470bd2)))))) (q (q (q (q (q (w 0x2c1615a85830b91 0x2c1e291851f0ba9 0x1712584c57b09a1 0x26242dc4b0b8a5a) (w 0x2c3601b835a9313 0x1a72587c1c305c1 0x2c460048013001e 0x2c4e0b9806103b5)) (q (w 0x2baa4ddc9bb03b5 0xccc2ec4b158fde 0x2c360b08b0c962f 0x134258cc10505c1) (w 0x175a58dc51d0a42 0x9ec1584b1d8b4e 0x9a43204b1f857e 0x3c363426384c6))) (q (q (w 0x2c8641080130012 0x119a591c86b1529 0x16ac2e54b258206 0x21d64348874964f) (w 0xeca594c6df03b1 0x265c0eb4b2b86da 0x2cbe47584d0965b 0x3ac598c38308cd)) (q (w 0x2cd618187ea9667 0x65259bc0db0889 0x2ce617289771332 0x16f259dc3630765) (w 0x16f60b6831b0a76 0x1ba259ec00906fd 0x4c5684b3f8cc2 0x11b42224ad19092)))) (q (q (q (w 0x217458d4b418846 0x5940b082ae9687 0x2d1e33e8394968b 0x2d2607080e30029) (w 0x21742684b4b8206 0xad45558130969b 0x19a443482be969f 0x2d4e06d835c96a3)) (q (w 0xf425a4c0db1691 0xd841ae8165128a 0x21d619d887496ab 0x141c28182570391) (w 0x132e29484ca96af 0x15ba3eac7d50561 0x1be42698a85039e 0x2d6e215835e96b3))) (q (q (w 0x4e25aec59f0ba9 0x21c0524b5f80f6 0x2d8e1a28a5496c3 0x2aac5b2c5890569) (w 0x2da632b81d696cf 0xe525b5c4070ac9 0x14e42684b6d8cfe 0xfa41bf4b6f86ce)) (q (w 0xd5c1aa83ac96e3 0xce40d582bc96e7 0x21dc0d682c096eb 0x2dde320863d0bde) (w 0x2de61fb83f309e5 0x9605380250149 0x5e25bdc1b705b1 0xe842824b7d843e))))) (q (q (q (q (w 0x13ec20683a28743 0x117e029845e96ff 0xb7a5c0c0bd085d 0x167c4444b8381d6) (w 0x96404948898a9e 0xf2c251814f029a 0x96634987248127 0x27de2a7859f13ed)) (q (w 0x22da5c2c5df0b31 0x13aa45bc52f0b3e 0x11c4604b878a5a 0x2e2643288509183) (w 0x2e2e2a8838709e5 0x23025c6c54f0bb5 0x137c0ca4b8f8992 0x11434d4b91806e))) (q (q (w 0xacc4ce81949727 0x2e5e2a085ca972b 0x138a5ccc4250891 0x29ea5cdc50d0992) (w 0x40434d4a7b84b6 0x35c34d4b9d81f6 0x2e860e38a00973f 0x2a761438a9d135d)) (q (w 0x72a5d1c8df151d 0x14342cb4ba580a2 0x3bc07985f0974f 0x10025d4c3bf08a6) (w 0x21942aa83851172 0x22e644a84f28803 0x13da5d5c4c515b1 0x22ac2b64bad912a)))) (q (q (q (w 0x2ebe1b184429157 0x2ec626283691199 0x115245ec46b1179 0x8bc53f4bb390ca) (w 0x25dc2e485cd0b56 0x2ed612581ca94ff 0x10e25dbc6810769 0xc944c04bb9947e)) (q (w 0x2eee06e8a769303 0x134a5dec10105b9 0x3745cf4bbf898a 0x2f0609f8132973f) (w 0xafc55a81ab121d 0x11dc21b490f8586 0x2f1607a84549787 0xa725e3c4c90b15))) (q (q (w 0xcec4034bc984fa 0x2f3609087569797 0x11125e7c3190bc9 0x2c325e8c443006a) (w 0x112415b82b10516 0x11c4561844497a7 0x12f420b83ae9587 0xba42c887a500ca)) (q (w 0xeca5eac35506ae 0x10e25ebc35506ae 0x22641aa8bd70222 0x2f1435886870d5a) (w 0x2f663f48bd786ae 0x1c4c1a8895f0bad 0x1a4c380866b0e4a 0x167c1ac827d0632))))))) (q (q (q (q (q (q (w 0xd5c5e2495f8676 0x2f76462829c97b7 0x2dca5efc25d02a5 0x2440a94be1882e) (w 0x2f961bd8b3c97c7 0xeca36ac4a50da9 0x241a94be780b2 0x10240a94be98026)) (q (w 0x2fb6117819297d7 0x2b025f7c11d0ead 0x11225f8c35906ae 0x12a45f14bf389c2) (w 0x2fd64328bc497c7 0x2fde05a80df06a5 0x108c1bd846b088d 0x2fee38786b497f3))) (q (q (w 0x112c25483e517c9 0x49c5fb84bb0982 0x16042e485c50602 0x1fec2ef847117a2) (w 0x16743804be586a6 0xf940044bf786b2 0x218a5fec4c10952 0x1ef41aa80d111b2)) (q (w 0xc3c18081270652 0x23665fe84ba8603 0x1ef40628a8d0569 0x226415f827d0872) (w 0x2f6c35a86ad0cc2 0x236423787ed01ea 0x1fec2e688070676 0x1d5c18085df06aa)))) (q (q (q (w 0x2f343e98be50fd2 0x22fa180c3530ffe 0x49c2c188d98bbe 0x2f3418080bf0612) (w 0x107425f43018ffe 0x12fe23684628613 0xa725a6cb4d0d59 0x13425e6c7010c96)) (q (w 0x11bc44f4be58e42 0x1ef41948756913f 0x2f6c35a897f10c6 0x2fbc1804bfd861e) (w 0x194436c84d48603 0x21c44e884f297df 0x2ffe1ac83570a9e 0x2ffc3fa8a4f15b5))) (q (q (w 0x25aa600c8030b3e 0x2fc4601c6e712b6 0x29dc1a94c058f4a 0x1d5c3de811d17aa) (w 0x2b6c13d827d018a 0x217434986870872 0x2f1435686b11132 0x11bc23887ed0fd2)) (q (w 0x167c1ac835506ae 0x105c25c4bd59006 0x256c4b587a4980f 0x30043fa86db0a22) (w 0xd5c2cd833b17fe 0x2f54401859f06aa 0x302e19d85d69813 0xec2606c50d0b29))))) (q (q (q (q (w 0x2b6c36d895b14f2 0xd5c2ca850d00ca 0x301c2ba43b186aa 0x14bc56d885d0dea) (w 0x26a2607c8030fe2 0x1cec08e835301ba 0x19cc1a8830f0eae 0x113408449a98676)) (q (w 0x4743618153093a 0xc6c18987570c0a 0x1fe43bb83bb06a2 0x4261808803077a) (w 0x424336891710f5 0x66c0e4825504a6 0x175c2a685570a0a 0x13244d4872d1142))) (q (q (w 0x9bc1d8858f181e 0x1ef43fa82e90f4a 0x302419d895f17fe 0xc04401859f17aa) (w 0x1162084c7d30ffe 0x1abc25387ed01ea 0x200c1ab89f90e4e 0x4241ddc4970763)) (q (w 0x1a5a084c3010fa6 0xc062cf835904fa 0xef63fa850d15b5 0x116637389371789) (w 0x201a34bc0651651 0x14c23141098212 0x2fc41de477788c2 0x1a0c340885d11be)))) (q (q (q (w 0xd541ab80650766 0x2b2c40343bd8fa6 0x2b6c36988df0ff3 0x144c28887f10fea) (w 0xef61ab83bd0f4a 0x4241ce84a71649 0x2f8425b49a988de 0x2e32592c5df08de)) (q (w 0x269c4034b298676 0x1ca459281a5092e 0x1b9c372866112b6 0x269e3d28bf10dd2) (w 0x2ca63948b29100d 0x125c59486e50ff1 0x1fe628987f106ae 0x2b2c373895b1649))) (q (q (w 0x144c3f887f9100e 0xef44d487f5134e 0x10e21dec7d306ae 0x236c3de87f981a2) (w 0x1b8444c85df06aa 0xd641ab854f09e6 0x11b43bb49a7900e 0x269c60249a98846)) (q (w 0x26a43f4835506ae 0x167c19d8bfe934f 0x269e4d38803100e 0x153c19d8a9f09e5) (w 0x125c1ac8357100e 0x4243e989a70fa6 0x10442b249a7877a 0x141c28181c5164b)))))) (q (q (q (q (q (w 0x2f5608184689653 0x1ddc2ef83bb100d 0xeee2c2846f0b2a 0x1442378b2908cd) (w 0x139a5f0c39d0a0e 0xeec5f04bf186fa 0x1f4c1de89a70fea 0x107439d41098212)) (q (w 0x134442f856c8777 0xc0618087bc877b 0xecc4d3c8671789 0xba43d28065180b) (w 0x303a604c35506ae 0x1b4c137888111ea 0x293c2888c010f4a 0x257c3de8c090b36))) (q (q (w 0x177c401859f0676 0x22ec14d48f5900e 0x1b74369897f17ee 0x1e943f88171125a) (w 0xd542ca85110a1a 0x200a45dc27d06b2 0x1ef445d8bf792be 0x201c47a85991812)) (q (w 0x22ee08487ed0fa6 0x9f447ac33b057d 0x1fe61aa87f89803 0x2f6256dc6d915b5) (w 0x4243f688bb08e2 0x153c40348bb8fa6 0x1b941ac835709e6 0xb025eccbdb0d62)))) (q (q (q (w 0x136c2ca4bdb81ea 0x1fd243ec87d0896 0x23da5ecc7ed17b2 0x303e3748c098cc2) (w 0x22ec3e9810917b1 0x216e42d80a68213 0x1a4a45dca690b99 0x4243ff4a6984fa)) (q (w 0x2f6621384448213 0x2fa63fd800f17d1 0x139a608c2330a95 0x12a425c4c138992) (w 0x2f765ee8438982b 0x2fa260bc93b0539 0x16042e24c198946 0xf8c1f28c1b8886))) (q (q (w 0x2fa421288e4983b 0x2fdc4034c1f983a 0xec44034bf78bbe 0xec624b84c10bbe) (w 0x255a610c07b026d 0xec425c49578636 0x30021d8c7d30ffe 0x8c42a54c2381ea)) (q (w 0x200c2cf8bfe984b 0x309e137835097ff 0x1d5c09a8bcb061e 0x4243e98439018a) (w 0x1a0c44c868b0ce6 0xd541d88417075e 0x201a614c06506ae 0x1fa42128ac30602))))) (q (q (q (q (w 0xd5c1d7895b1852 0x1943ff87d306aa 0x1dda180c3b1082e 0x219c1d74ac38852) (w 0xc0456187ed178a 0x1f4c1aa835700ca 0x2fa2180c3b1082e 0xec418083af8776)) (q (w 0x1fa45fe87ec8603 0x121c60f85c90852 0x1f4c1d783cb0b52 0x200c2ef83b10212) (w 0x3062084c7ff0602 0x4261d88109080a 0x201c4af87171005 0x16a456d857c8603))) (q (q (w 0x165428983010b3a 0xd6417487bd04fa 0x4243d287d30ffe 0x166a180c7ff0b32) (w 0xba43fa83bb8a22 0x201c5e587bd17fe 0x1f4c18085df17ee 0xebc08487a50ffe)) (q (w 0x256c5b941098762 0xd641ab84f30dce 0x242433643018a9e 0x42420f873a875f) (w 0x2f5c3f641098762 0x1f4c23887e908de 0x15ca084c7ff0212 0xc642df43b184de)))) (q (q (q (w 0x1cee18c829a8afb 0x11823e9c9b70225 0x6fc0fa48678746 0x258621489609587) (w 0x138a56dc42908c5 0x2dce2c284e717da 0x13425e5c1bd03e9 0xa5c3494b0b9616)) (q (w 0x2fa602a83a297af 0xd425f6c1bd05b9 0xd5c5644bf784c2 0x125c25e4ac986b2) (w 0x2ffe116819297fb 0x247e1718187123d 0x3c00480130d6d 0xe745ad4c199026))) (q (q (w 0x4ca5adc46708c6 0x9442b24c1f80f6 0xe240e883b29853 0x11dc1df4c2b951e) (w 0xd044584c2d87be 0x11c42ca4c2f867e 0x30ce01b81929863 0x13cc27b8243035d)) (q (w 0x30de264870a986b 0x106c2db83db0759 0x3841594c398a6a 0x2c9a61dc28705ca) (w 0x17c2593c2131256 0x17ca61ec0cb01a6 0x27ba61fc42701b6 0x2e5c10949ef8166))))))))) (q (q (q (q (q (q (q (q (w 0x31061a28343122a 0x310e43280f508a5 0xa9605b82a50521 0x7ba622c6610d51) (w 0xa72623c033004e 0x9cc0f947058e0a 0x13a2624c0690302 0x143c61b4c4b8a86)) (q (w 0x3e4567817a986f 0x190431e85ef0c3e 0x13dc36f8aac959f 0x14343c5838904de) (w 0x1a52626c15f02b6 0x19843cc879d0b3e 0x56c07a82c10bbe 0x1352627c15f02ba))) (q (q (w 0x57439d4c5186d2 0x26e457a473b82b2 0x2cc080866695eb 0x266417282870562) (w 0x55c3c78345122a 0x314c2ef8a7e98a7 0x55c3c78345122a 0x153c3c54a7f85ca)) (q (w 0xb94469874c98a7 0x199c4a0874c98ab 0x26bc54e8c550166 0x199a53fc2e514fe) (w 0x2cc3a6810101ba 0x315e1138c4698ab 0x9bc43d86930c5d 0x5740ad891f0ed6)))) (q (q (q (w 0x1e643ce859f02be 0x23ac56a4c5994fe 0x31643c3852f13d6 0x29fc3cc879d0b3e) (w 0xb9414382b1061e 0x262c3a64a7f98aa 0xb9453e878f02ae 0x8b454c4c5594fe)) (q (w 0x35c10986ab0cce 0x55c3a687310686 0x266415782dd0f1e 0x29f41438c550562) (w 0x55e53f89af05ca 0x57c0ad838909ed 0x2ab44cb8ad48ccf 0x1dac3c3826f0a5e))) (q (q (w 0x1de2355c5110a1a 0x41c459473181c6 0x57c0ac8c508e9b 0x1e523c7c7870ef3) (w 0x70c516415782ae 0x28b6333878a9167 0x1e5253fc5890565 0x23dc3ce4aad8bbe)) (q (w 0x75c316886918ab 0x1dac0ac815d02b6 0x1dcc556859705d2 0x1dac032879502ae) (w 0x1e54556859705d2 0x21a40ae8c5498b3 0x56c03281d70c5a 0x31560ab877302b2))))) (q (q (q (q (w 0x1e0c547838908b1 0x14444a787870f16 0x31543b582e90a26 0x56c556879518b2) (w 0x19724a7c1570ee6 0x26c2556c06515ea 0x7341774af5831a 0x163c5948b5698b3)) (q (w 0x2a7e54f84f498b7 0x1daa62ec9b910f5 0x175a62ac2e918aa 0x23dc485c33b1216) (w 0x1dcc0ae815b0b3e 0x317e4a7879902ae 0xac630c3e906f9 0x166c3558c5298c7))) (q (q (w 0x1e643ce8c5f08de 0x2f6a629cc55129e 0x1dcc5edc15d02b6 0x3156629878302ae) (w 0x165a355c6ab1459 0x197437286ab189e 0x1e640ab877318aa 0x1aae6298783129e)) (q (w 0x2be24a7c26f10f5 0x2ab41604a2d9372 0x1aac174876b01ea 0x55c3b9815d02b6) (w 0x22820abcc530f06 0x55c3ca46ab8e4a 0x2ab620689c882af 0x230c39d4af98a0a)))) (q (q (q (w 0x1dba627c1570ede 0x1c2a39dc1570e76 0xf942714c5395f2 0x1de6470877898ab) (w 0x2f6a62fc2e70b35 0x1dbc0ac88a9112e 0x192c39d489782ae 0x1c042cf879c8e77)) (q (w 0x1cee0af815d0e76 0x152246ec30f11b9 0x199a5edc3ed0466 0x144c3c587870ef2) (w 0x199e17385970a22 0x270c3bcca2d0ca1 0x225c3b986670ed6 0x199e0ab876f0f2a))) (q (q (w 0x225e0ab89c30edd 0x1cec4e1c5df0f31 0x30c2333c7950cce 0x199c3bf8a2d8bbe) (w 0x1122632c73b0f32 0x3142e58c678b02 0x31a61b1852d061e 0x319244dc89b0c5d)) (q (w 0x31444d4c4d989a 0x5740ad8723132a 0x55c3b7878702b2 0x1e6462685df08e2) (w 0x226e333877f0e76 0xa6c56a8c6909a9 0x1b844bf885d053e 0x1e1c3c58a8f0dd2)))))) (q (q (q (q (q (w 0x5740ad85130a22 0x55c3b7815f02b2 0x1cec3cc86670efe 0x226c3b5466798ca) (w 0x9c44aa46678cce 0x1e6620284c08e77 0x15d244dc5a50d25 0x26b24aac3df07ae)) (q (w 0x199c3ca4ad5851a 0x11b421189cc8ccf 0x57414f86670f06 0x1de40ab876f02b2) (w 0x196462789c282bb 0x55c3b7815b1286 0x11b462f87731296 0x5743b586670f06))) (q (q (w 0x2ebc26a49c38f3a 0x153c27a86e110ba 0x14443c3878b0f3a 0x5743b589c30a26) (w 0x108c0af815902b6 0x566333878308da 0x5764dc86510535 0x317c3b989430f39)) (q (w 0x21a40ab876f02b6 0x55e3bc876b0c96 0x5643bf85130f1d 0x1e0c237815682b7) (w 0x1de43b5815b0cce 0x1dfa0abc6510db2 0x1e540ab8159112e 0x56601b837c82af)))) (q (q (q (w 0x162a0adcb3109ed 0xc2c05f81210b5e 0x131e1ac84c682bf 0x1a3a333c3590cf1) (w 0xfb4608467986b2 0x1dae1728a9c8d1f 0x30b225fc423097d 0x122c57b476f8a3a)) (q (w 0x1de60598b4a8ee7 0x1002375c51d0dd5 0xc03744018936 0x80c13c406d80da) (w 0x109c59b406f84ee 0x9e61eb8afc84ef 0x24b2200c4190801 0x16045f9477f898a))) (q (q (w 0xca42e485cd160a 0x2af4224478381c2 0x22fc58285cd0b02 0x10e23c3c0e10652) (w 0x2f6c09c478b97ae 0x1c023cac5cd0f1f 0x5dc14f479d8cf2 0x24b65018434912f)) (q (w 0xb9c2cb49c386d2 0x231646282a09407 0x2a3a54ec5a9117d 0xfa42e64abd8d42) (w 0x2bf6172859895ef 0xe2408988731789 0x1152598c0f500ca 0x2d2e1c48b3781de))))) (q (q (q (q (w 0x12ea5f7cbef053d 0x144c0f84bf388e6 0x30b607a8a369823 0x8ec493c92709e9) (w 0xe24279423b847a 0x44a626c4c5047b 0x20b45884c4f81ea 0x115401e84f89623)) (q (w 0x17c4263838b0a9e 0x219420083bf0c92 0x114a632c15711be 0xe3c4864c6981de) (w 0x55c229845101de 0x1914361849e921b 0x31b6403884718d7 0x2d4a637c38908a9))) (q (q (w 0xa141604b5381c6 0x25c421a4c7181ee 0x25c643588990916 0x15ca3ccc7990975) (w 0x110a639c2390486 0x21743184c7588d6 0x15cc10d86ea98ef 0xc6c2dd4c798ada)) (q (w 0x9f45a8835098f7 0x1542334b518676 0x1242334c7d80a2 0x3f45ad4c7f808a) (w 0x32060088005094e 0x320e2d284990ba9 0x55c24c849b1161 0x321e3398350990b)))) (q (q (q (w 0x9fc4304c898e3e 0x107c20e800890c3 0x1c5c2a085c49917 0x1c1e0ab8706991b) (w 0x178a402c1571009 0x55c2f345e382ae 0x17c60ab85f08bcf 0x17ba2f4c1570bd1)) (q (w 0x55c32045ef82ae 0x190e0ab86428c83 0x180a31ec1570c79 0x55c302460382ae) (w 0x8060ab82008c0b 0x98a458c1571161 0x55c249426382ae 0x60ab80008927))) (q (q (w 0x2dda43bc15710ed 0x55c4874b7782ae 0x2ea60ab8ba8921f 0x1c12617c157185d) (w 0x55c61e470582ae 0x55e0ab8ace987b 0x317a567c0d90d35 0x144c4144c8f8a26)) (q (w 0xd9c2684c918a22 0x18a40d84c939162 0x191c35e4c958bde 0x32661c684f6992f) (w 0xb7264dc51118bd 0x143c2824c9d90de 0x1eaa64fc4c9037a 0x1882650c81b02e2))))))) (q (q (q (q (q (q (w 0x6ba651c17b0bde 0x176a0d7c63d0c4e 0x11bc5c24ca58936 0x32a62f883be994f) (w 0x237c160857b09e9 0x10ac07f84629957 0x32be0b8829e995b 0x32c60fb802903e1)) (q (w 0x1d6a659c5830b89 0x8c409c4cb581a2 0x58c4be4cb78466 0x134265cc50912fb) (w 0x1aec2474a27944e 0xe8c233448f8c7e 0x7c6514cbb96b6 0x13aa65ec29b053a))) (q (q (w 0x30f433c4cbf831e 0xcb2660c3890716 0x25da661c203041a 0xe742834cc585c6) (w 0x6dc49f4cc7837e 0x24fe17382df05b6 0x1cc2664c3651951 0x245c393473185c6)) (q (w 0x6942eb81d51997 0x2922666c59f0a9e 0x3d415f4a498336 0x14ac2e34ccf84fa) (w 0x56427245c78a4a 0x14a429283c709c6 0xf1e0cd850a82b3 0x149c4b18a4910f5)))) (q (q (q (w 0x66c2824a498a52 0x334e02489c899a3 0x140a66ac17103b5 0x149c66bc50500aa) (w 0xe745ea4cd98a52 0x171e2e3884497ab 0x21c266dc1a51251 0x153c45b4cdd8b3e)) (q (w 0x3386068811299bf 0x219a671c6150225 0x22c2433c9a90846 0x1a5c27c4ce58a6e) (w 0x15ec11e46978a9e 0xb645d282da99cf 0x271e4e3829c974b 0x76a674c3890759))) (q (q (w 0x24245244ceb91f6 0x15d437f86f712f6 0x5c44bc82d89493 0x25e60ec81db0336) (w 0x15ba676c03506f9 0x14ac2e24cef8a5e 0x30cc2714cf18a4a 0x14941048c3389ca)) (q (w 0x3dc2294cf38a52 0x33de02881c899eb 0xc1267cc30f0569 0x21ea67dc053009e) (w 0x1340a94cfd92f6 0x3406679882c99ff 0x171a681c36912d5 0x1e9a2e3c30f0632))))) (q (q (q (q (w 0x27223d3c5290a4e 0x108c63a4d0588de 0x341e471846298eb 0x342643885770479) (w 0x342e10e822109a5 0xd42686c10505bd 0x414233488f911e 0x3446070844a9a1f)) (q (w 0x16da30fc61f0c79 0x3132689c5a10912 0x1f8268ac98d0ace 0x3436199833b1a1a) (w 0x11a268bc5df19e1 0x76a68cc10511c6 0x1d40504d1b80ca 0x2e0e1998b829a3b))) (q (q (w 0x78e02381e30395 0x13a2378c6430de1 0x5a414d4d1f86fa 0x348e2a988b09a43) (w 0x3496294852509c9 0x20b449e86df1509 0x153c00181931a4a 0x83c10488370396)) (q (w 0x24f60cd87b30f96 0x71c2818d050b29 0x14a41e68849127a 0xb9c3d9826f140a) (w 0xe942b9493d8a4e 0x237c37f877f1596 0x18bc316897b10ba 0x9bc68d854f04de)))) (q (q (q (w 0x28143e5884902e2 0x141441b82e70f66 0x34042938529127a 0x7223bfca0505ce) (w 0x208249ec50519b2 0x171442249ff93fe 0x24f2295c5250a56 0x24f6294820f0a4e)) (q (w 0x204a680c33b1091 0xc643f088631862 0x1dfc29582e90f96 0x21a466789fe9a4f) (w 0xba43e58d270c96 0x27fe3bf87e11a02 0x333441681691a49 0x20dc0d288491472))) (q (q (w 0x27fc3d9893d04de 0x1dfc3f0852b1a02 0x9b4458452b8b2e 0x14ae2ef852a8eff) (w 0xa7415f80ad1979 0x27ac0d6827d19b6 0x167c18c894312ae 0x21ac396897f0cc2)) (q (w 0x2b619d8cdd0e4a 0x14143f0819b1285 0x1e9e29485270f4e 0x27fe61a85ef0c51) (w 0x149c66c8d050a05 0x134266cc529079a 0x153c2628c4d11c2 0x14bc1b48cd9106e)))))) (q (q (q (q (q (w 0x11c4409846f1042 0x166c424852b108a 0x20b4238815891c3 0x337a0acc59b11c2) (w 0x1ecc19d883704de 0xb9417487e1127a 0x21240ac852b108a 0x3366056883691c3)) (q (w 0xb9c33087e10f4e 0x17944f587b30e3e 0x1fec47087cb0632 0x2114424859f02b2) (w 0x9bc66645e58a56 0x24f43d9833b106e 0x211417282e90fc2 0x5a442481590a56))) (q (q (w 0x1e9e2f2882d1a4a 0x7743f0850519b1 0x1e9c3e58cf305ce 0x21242f2882d1a4a) (w 0x149c295884502b2 0xa820acc7fb0a52 0x1b5c5ac452782d2 0x1c4c38c871b11be)) (q (w 0xd24438452b898a 0x1bcc39489eb0ade 0x1b8446f86e510d6 0x17962cf854f0a5e) (w 0x2f923d3c0d10fed 0x34344098cdd06d2 0x2a14410819b0ffa 0x21242a785e5189a)))) (q (q (q (w 0x131467888450a5e 0x144441b8513105a 0x22b411e47fd82b2 0x13444c983ac9027) (w 0x1ecc2ef87fc915b 0x13441d2856c8ffb 0x1c94394885d0df2 0x20840cd8d0d19ba)) (q (w 0x17945658c4d150a 0x153c3fe88450a5e 0x20dc41684c51092 0x5643d985110a26) (w 0xc6459c87ca8ffb 0x1ff40e68209061e 0x238613d82bc8413 0x133428a852f1491))) (q (q (w 0x14c4458493d839a 0x3d43c949938a66 0xccc4bc4a498676 0x1c7c339897b06a2) (w 0x1ff4137820913d6 0x282c4104209905a 0x105c10487e11492 0x9bc0ac893d00ca)) (q (w 0x21142cf882d0ffa 0x24f24bcc849170a 0x21144bc8497180e 0x1ff41378159170a) (w 0x259c4b24979905a 0x29225f2c5b716b3 0x8243f0841717fa 0x33c4422859f127a))))) (q (q (q (q (w 0x1634237882100ca 0x9bc0ac882d12f2 0x341a104c8490ffa 0xe2441084a7020a) (w 0x1f8427483630766 0x76c0cd81a502d2 0x1c9c4bd890910f6 0x19429485250e5a)) (q (w 0x255c61c8c848a4b 0x3ac5d987130d02 0xe2434b819b05be 0x20dc13787fb0a36) (w 0x82428688490b3e 0x208228dc7fd02b2 0x2e942c4851b157e 0xcdc19e84970fc2))) (q (q (w 0x21c44e083330676 0x2e14422859f0a4a 0x1ff413781cd041e 0x82428688371092) (w 0x241c4e0420f82b2 0x149634289628a37 0x125c25e84170ae6 0x21141c4859f0a36)) (q (w 0x16342378cf11042 0x143441b854f041e 0x1ff413781590412 0x179456542099092) (w 0x14a61c4851a841f 0x20dc3f080ad0f95 0x1fec28882e705d2 0x2114424820902b2)))) (q (q (q (w 0x125c53c46979a2e 0x164c2c78a49127a 0x1f2c17287e104de 0x564286882d179e) (w 0x345c42286970f66 0x27aa3fdc2091092 0x129c25d47fd9912 0x163c3fd8821105b)) (q (w 0x1fee0ac82090b26 0x69466e8ccb10f5 0xd4249ec26f0676 0x14a24bcccdd1146) (w 0x163c2cf85930e1a 0x345c42287fb106e 0x29e60ac82091092 0x54c55fc04f0745))) (q (q (w 0x2084253810508ce 0x171c4bc833314f2 0x24f43f082e50f96 0x1ecc13787fb106e) (w 0xf3468b88450d2e 0x56410485930b1e 0xccc66741599092 0x13545be84d08413)) (q (w 0x171e1b487f6879b 0x11ac25c469781a2 0x122421a47b3894e 0x9a40ed47cb86d2) (w 0x3ec4f1426982da 0x44a3f0c427051e 0x208607787fb8192 0x114241bc3371639)))))))) (q (q (q (q (q (q (q (w 0x15542b9484587e6 0x278e03283b69093 0x29e631e81a30bd1 0x2f125bec26f0ae9) (w 0x11dc2db4bfd8712 0x3cc2f84c398b42 0x14c4e44ccb81de 0x33662cf89c0999b)) (q (w 0xdf401880350271 0xc6c136835099b7 0x15cc10d856c99e3 0x191c35e849099e7) (w 0x1af62f08bf28c8f 0x6c414186050c49 0x27ce08289f28c0b 0x19020acc1591081))) (q (q (w 0x21c2420c33d066e 0x34062a78a3d947a 0x3436150816b0e0d 0x13e24eec0df13b9) (w 0x15dc27a4d178336 0x349e2a789c11a4b 0x13d2694c0f90bd1 0x17ba123c23f048e)) (q (w 0xdac21e4d2b8346 0x16c07981129a5b 0xffc1fa85729a5f 0x37406b869c9a63) (w 0x17c41c984549a67 0x21046524d359996 0x11441fd8b5c9a6f 0x1b042484d398936)))) (q (q (q (w 0x34ee08584528d83 0xefa58ac3291629 0x16e269ec5f10f96 0xd340ec453b8a76) (w 0x34fe0d1805b0586 0x75c0ed82390369 0x115402081d69a83 0x16e26a1c0f300b6)) (q (w 0xe9c0894d458b46 0x17c26a3c43908aa 0x27526a4c3bf0716 0x2fca6a5c51d0a46) (w 0x25c41df4d4d8862 0x353e24c849b0b3e 0x332c6a8c385077d 0x5d41504d5386ae))) (q (q (w 0x3445094d55862e 0x14ee18d853a9aaf 0x19020e7c1cf1509 0xc4c6a24d598506) (w 0xdac1c28ca89ab7 0x357e0d088b09abb 0x2a0217cc2f90e01 0x71c2834a8182b2)) (q (w 0x167458b82da9ac3 0x6400f81da962f 0xfcc1fd856c8033 0x5ac18b82a09ac7) (w 0xfec2d283be9acb 0x76a1fdc5db0bb2 0x155c2ed4d678436 0x9f40b5886c9ad3))))) (q (q (q (q (w 0x20c02b4d6b82e2 0x1aec1c2863e9adb 0x131a35dc3db0922 0x35be1c283890c92) (w 0x35c613582650c79 0x1a426b9c3df0a79 0x16da6bac48b0912 0xe2c6ae4d778af2)) (q (w 0x25543234d5d86ca 0x2ffe0178bfe92ab 0x2556698847712a9 0xb62380c2950e01) (w 0x1e726bcc16502c6 0xb0415f81a50ba2 0xe2c02f83b28ba3 0x2ace07b8ab28f3b))) (q (q (w 0xeb26bdc5410325 0x56410943f587ea 0x1bbe0ac86ee8427 0x1bea498c1591261) (w 0x56449546fb82b2 0x262e0ac898a9257 0x2712488c1591221 0x56448a49c582b2)) (q (w 0x260ac8008922b 0x4a007c159001d 0x56459e401382b2 0x31060ac8c40967b) (w 0x322a593c159164d 0x56449f4c8b82b2 0x32e60ac8cb8927f 0xbe20acc15912f9)))) (q (q (q (w 0x87c0be42f98506 0x25f600486ce82fb 0x19026bec10105bd 0x30bc6354d7f8672) (w 0x2c6e1b48b1a985f 0xfb46c0ccb70a91 0x1b2a6c1c1390b96 0x1ae26c2c0090026)) (q (w 0x8043624d878026 0x4c00786cc8403 0xfe41fa46c58012 0x36264468c6e87eb) (w 0x25f6009800f12f9 0x362e0b281610565 0x15dc23c8b0118d5 0x363e37c856e9b1b))) (q (q (w 0x364600480130d35 0xe257fcaff1869 0x143c6094d9380ea 0x240078d869b2b) (w 0x32f410b83509b0f 0xc5c3204cbd8536 0x3443e74d978622 0x366e1c584549b33)) (q (w 0x131426a4d9d81f2 0x368663788289b3f 0x15226d1c0d10f89 0x4e42e5807900f6) (w 0x369e29784d89b4b 0x31aa6cac1871b29 0x27a6d4c4770916 0x4e409d892b04e2)))))) (q (q (q (q (q (w 0x27a6d5c0750266 0x30dc3994dad810e 0xd3c4aa4daf8706 0x1e408f82129b63) (w 0x36ce4958139026a 0x33126dac61d02f5 0xd0c1094db7830e 0xf6c21c4db9868a)) (q (w 0x61c6d24dbb8c8e 0xca415882b70b06 0x36f60bf8cc49b4b 0x172a6dfcd5d0871) (w 0x3c00a4dc1996e 0x17326e1c0090026 0x143c2814dc58456 0xc5c0ba829a9b8f))) (q (q (w 0x372e20f8d869b93 0x36126c8c00f1b21 0xc5c6514d85801e 0xdc46544ca38046) (w 0x373e1438bec9b9b 0x24ac52dca5b0425 0x2acc11f81b09ba3 0x160c122423f98e2)) (q (w 0xac46d2817f0102 0x91642a82b70272 0x35f2638c0b30d9d 0xccc0a94d7d8376) (w 0x33261b58cc89b4b 0x374e06480cf0be1 0x10e26eac25b02a5 0xd546644dd79992)))) (q (q (q (w 0x376e1eb83ac9bb3 0x175a6eec5e10979 0xf5c1db4ddf8aae 0x226e33c889a9bc3) (w 0x327a609c1871825 0xd426f1cc37144a 0x256442085d70ad2 0x37962cf83190b72)) (q (w 0x25a66dc89690425 0x191a574cae906a1 0x155c2b74de787b6 0x36e44958dc09bd3) (w 0x15fc2c382e1068a 0x28941a28bde9b83 0x35d25efc70b0a0a 0x32c0698deb8bd2))) (q (q (w 0x1142069c439086a 0x8740bd4d539aa6 0x226a6f6c29f053a 0xdac1b48cc90be2) (w 0x37be24d8cc89137 0x20d26f8c8811815 0x147c0cd81bd09ea 0xa1c3884df38a42)) (q (w 0x1dc44c187968e23 0x36e45bd4df582c2 0xa1c158899d1316 0x40407d880096f7) (w 0x4f403e81329bef 0x3ec36782d91b72 0x22545474df98202 0x1cf450e4dfb98de))))) (q (q (q (q (w 0x1f1250ec7c71b5e 0x28763e38a1d1bf6 0x37e46fec19b037a 0x1a0a6ffcdf501d6) (w 0x332c66483b31a9e 0x2874086c0f3021a 0x1ef424d84990712 0x38063e380cf0192)) (q (w 0x37fc5f682dd0336 0x380e0628df516f6 0x144457ccaf90a0d 0x6244c283b29c0b) (w 0x17c43e2805d0a26 0x1a4c6a78687098a 0x1ccc63786ad0d62 0x167c2268e050f8e))) (q (q (w 0x40436787bd0f9a 0x2894282498581d6 0x1444704c5071c0f 0x1cac27785d69c17) (w 0x31bc35689370d26 0xeca706c7c7143a 0x4347064e0f8d06 0xb7c1998e0b0e66)) (q (w 0x126424b89851516 0x3243de859f0936 0x3802086c7cd019e 0xa3c086819b037a) (w 0x2dec701827b0b0e 0x1b32086c0c51bea 0x66c0de869d1bf6 0x614075810101f6)))) (q (q (q (w 0x1d944c189310e22 0x37d408689a3123e 0x2b2a086c0c50b62 0x1f144b683ad0d12) (w 0x144c20b87c70e66 0x177c50184bd0a22 0x37d45bd87cd0f9e 0x5607d80148e23)) (q (w 0x6146be8765135e 0xa1c4ce82b31b72 0x3146fa89a3018a 0x125c062810d0e22) (w 0x37d45bd87d0821b 0x1642978a268e23 0x32e40fb84c30706 0x140441e85110a0a))) (q (q (w 0x3ac12687591066 0x6dc53e8a7b05b2 0x26740b4898b063e 0x247c42689830562) (w 0x22546374985850e 0x1ccc65cc88b144f 0x2d346374e018f8e 0x166a5a6c52f098a)) (q (w 0x1c443b44e038a26 0x2dea086c0c5021a 0x2dee06287119bea 0x1dac00a4e118eca) (w 0x6142d888fd1c27 0x37d449882871306 0x20c455484d49c2b 0x2e041e287169c2f))))))) (q (q (q (q (q (q (w 0x281428884cb0b16 0x16742bb8e170bbe 0x384a70cc2870862 0x385470c85d90666) (w 0x6140b4891f089a 0x24dc3958b7b1306 0x3ac22986ad10ba 0x38440628df51262)) (q (w 0x13bc50e4b7b821a 0xb543498e050f8e 0x37fc5ae827b0b0e 0x1ab449b872b0202) (w 0x1f3422680eb08a6 0x3cc2f744ef8b3e 0x6f43208a1d1c23 0x24fc16f82150336))) (q (q (w 0x1ef4199833d066e 0xe1469e87c49c27 0x114c22880f31b5e 0x1c9c44c89710d5e) (w 0x33c70988570e4a 0x37d42cf84ef0192 0x1f343de810d018a 0x225456544ef96f6)) (q (w 0x1f1c39987c508a2 0x177c50185110a26 0x1f3408684ef0f9e 0x4365bd89a316f6) (w 0x13be4698985109d 0x132c2c580bd06bd 0x3142778768912b 0x3146fa810d0fa2)))) (q (q (q (w 0x36e44c58dbc821b 0x37dc16f8985868a 0x35c06e88010376 0x2dee3b287970e22) (w 0x262c0db898505b1 0x13a434e4d3d850e 0x16e41b183690a5a 0x1ab444c886b0872)) (q (w 0x167c705878d18de 0x82c0b38163001a 0xca41568d3d0f36 0x37406b80eb061e) (w 0x6f45d886cc9a7b 0x4046dc869d05b2 0x2d140bf828702d2 0x37469e89ab1b6e))) (q (q (w 0x2dec086871101ae 0xb740b189848e23 0x2dec1438711135e 0x13be6fa84ee8e23) (w 0x35c4c2c1010d7d 0x6ec35f4d3d81ba 0x35c06e8d3d05ba 0x13be143871109de)) (q (w 0x1c46143899d1b71 0x6dc0de88a71129 0x614388876b05b2 0xa1c48f89830562) (w 0x315c6dc471196f6 0x37ec3af489585ae 0x28ca453c76101d6 0x14b413084c30a9e))))) (q (q (q (q (w 0x144c27581f909ce 0x66c0de8761114e 0x9c01a889505b2 0x2cc0738999030a) (w 0x2dec14384310e22 0x39c6c5471189de 0x10c43888011000e 0x274427c471189de)) (q (w 0xe24453c54f19ba 0x3bc6eb49d18ec2 0x126c27c86e11132 0x1d9a62bc0f30932) (w 0x2a042c549d193a2 0x39c0bf84cb0172 0x24544cc89ab1b6e 0x66c0b1893113a2))) (q (q (w 0x26bc53e82dd0666 0xa1c21887111b9e 0x13bc3b484ef16f6 0xb5c3b88df88997) (w 0x26ca169c4cb05a6 0x1f1434f85130312 0x1f343998e011766 0x94465844ef8e7a)) (q (w 0x1b3c277851110de 0x1dc408682130202 0x161c07584cb0f9a 0x3802388c28d051e) (w 0x304428887c50e7a 0x1c44115822703e2 0x132c07587cd05b2 0xb546ff49b385a6)))) (q (q (q (w 0x132c3e884cb1366 0x2cc44a80e89367 0x3a244ac7710862 0xb643888227188e) (w 0x26cc0598431112a 0x132c0758dfd0996 0x13ba388c4cb0fa2 0x113408086cf1c0a)) (q (w 0xa3c2c380eb0f9a 0x43416982d909df 0xb4e26587d10996 0x1f4244ac5df1405) (w 0x132c16982d51bfe 0x3a403e813685a7 0x13bc16c8db9027a 0xb4c21880b30ee2))) (q (q (w 0x1f44265810d0e22 0x28743e842d38996 0x3ac169819b037a 0x167c70642d38996) (w 0x1c462ef85c889df 0x1f3c4d9c3451256 0x160c13d877109de 0xccc26587cd05ba)) (q (w 0x2892277c2d305be 0x1444437870b04b6 0x274616e858705be 0x126424d88991bad) (w 0x3bc66e85290e4a 0xccc3de810d0076 0x274427787c705be 0x167c26587cd05a6)))))) (q (q (q (q (q (w 0x14a46a78724943b 0x1b3c00b8ccb19ba 0xb7414787bd143a 0x13bc3e382df0666) (w 0x132c3e682d313a2 0x1dc44d944ef8b3e 0x26cc27787ce9367 0x132c3e682dd0b06)) (q (w 0x132c3e882d305be 0x1f1455e8a1e85a7 0x1cf462b852889df 0x66c3de810d0e66) (w 0x37f42cf81bd0f8e 0x144c44a49b38996 0x1f343e3819b09de 0x4344d987cf037a))) (q (q (w 0x132c3e884cb05a6 0xb4e3508aca821b 0x436265810d0ea5 0x26c2265c5110b2d) (w 0xb8c3e644ef8306 0x43608682e385ce 0x374a4d9c88713d5 0x24dc21c8a1d9b3a)) (q (w 0x196432f88991a9e 0x5a406288cc9503 0x12ea5bdc2af0562 0x10e2608c5b10bc2) (w 0x31402c87d38fa6 0x3042623c2b703ea 0x10c42398a49092e 0x304608687e3089a)))) (q (q (q (w 0x315e20e841f0e11 0x256c22983f518d5 0x1b6c245848910ca 0xda46d385f90da6) (w 0x3046608884c9a7b 0x2f126d7c1230425 0x15ec5bd4bad975a 0x1aa433082bf04f6)) (q (w 0xda412280c50872 0x212c426833b0652 0x2dee2548708848b 0x1d926dec36f0c8d) (w 0x9163f180f5048a 0x9126c4cd8912c9 0x2fca122c10d1822 0x373e2f08a49092e))) (q (q (w 0x184c6fcc9371a8d 0x37f632c865f1132 0xafc6ffc33b1099 0xabc062827b1bfa) (w 0x19c5694e0d856e 0x10041c28bb695a7 0x1d941948e0c9c27 0x212c41781870fc6)) (q (w 0x38562a082129c1b 0x383270cc24d02a5 0x1f8c1228c1101ea 0xca43b24245821a) (w 0x2d665ac85ba9823 0x235c36c871d15f5 0x38364b2852f0d4a 0x1a045fec86517f9))))) (q (q (q (q (w 0x152a70dc389075a 0x220466e4e1d87d2 0x31842724e1f8e26 0x10e2711c4e71c43) (w 0x1f744b7838905a6 0x38962b383ac85a7 0x2b0e6488ac31051 0x232e52088cb14a5)) (q (w 0x175c520c54d0a09 0x38a6492837c9c4f 0xe243f2820f0fb9 0x1c3c38f4e2b8fba) (w 0x167c4f5833b01ea 0x11645654e2d9076 0xc3c13d8e2d0712 0xafa22cc2b70566))) (q (q (w 0x1a9454086d91612 0xcec07a84391492 0x2c2641d83690a5e 0xe2421c8bf50d3d) (w 0x38aa584cb0906d2 0x2c24169445988b2 0x4340848459018a 0x1cac19d8cdc85a7)) (q (w 0x20a41c48bc5126e 0x43416987db1062 0x6e413881f085a7 0x382c0df86ca88b3) (w 0xadc531885501ae 0x1ce43aa84591316 0xb1242ac5110eea 0x3d40fd833b0362)))) (q (q (q (w 0x188c315801f02f2 0x22746ce83bf0872 0x122433088650802 0x1c7c38987190916) (w 0x167c50489eb16b2 0x378424942c586d2 0x33c1c284990222 0x10e46ce8bc508a6)) (q (w 0x2264343893712ca 0xafc32c865d0cbe 0xda416280f50676 0xadc159830f04f6) (w 0x124e0cd81f4858b 0x3d408982c300b2 0x1aa430a86610676 0x91428883690872))) (q (q (w 0x73442a82c5018a 0xb4c276810d0212 0x10cc2dd42c5848a 0x19646fe8a8110d6) (w 0xacc187827b057e 0x215607a859f056e 0x1244c582510a11 0x66c56182af03e2)) (q (w 0xafc1618d3304f6 0x21540628dfd0ebe 0x1e2407a833b1492 0x144416287db1062) (w 0x43408482d309da 0x3d45a642c5848a 0x1f9c4278759107a 0x1e7c4c5876885a7)))))))))) (q (q (q (q (q (w 0x10e462282c090ab 0x311c062827b0336 0x116442a82b7055e 0x14443ac80f50e96) (w 0xb1441987e705a6 0x366a162c245021a 0xefc21c8dd301e6 0x1b6c432840111ae)) (q (w 0x136424584890da6 0x1f943f389490bf2 0xefa169c3690212 0x10046ce88559ba6) (w 0x1b4c245848910ca 0x1a9c1b48da70bf2 0xda408681090bf3 0x1a9c07a8d3c8d4f))) (q (q (w 0x6c2353c10d0212 0x1bd4161894998e6 0x136436e885d0cc2 0x18a41df85310836) (w 0x374c2f783850932 0xda46ce8bc508a6 0x33c06480f50a02 0xafc2bd8e169587)) (q (w 0x1ad4356866110ba 0x1aa42bd870e9613 0x2b0c21c88cd0e1f 0x3d4427833b1612) (w 0x7341b482d30d4e 0xb140b4810d0212 0x31bc482887085a7 0xe2c02e8a2a8d4f)))) (q (q (q (w 0x262c11b8c951b3a 0xb0c15f827b0562 0x3212482c0f51502 0x33c41618ae50352) (w 0x1ab4339866110d6 0x35746648bc50d6a 0x1a9c482843306ca 0xcec524849b0932)) (q (w 0x31406480cf0ebe 0x6a62cf80f5039a 0x175c03185571929 0x219444081131b3a) (w 0x3d4354869f0c2a 0x2b0e67186b4920b 0x35746648bc500ba 0xb0c55a89050872))) (q (q (w 0x29246fe849b0932 0x167c07a81cd0676 0xcfc08d80b09613 0x8f466e8cc90af6) (w 0x1b9439584390c36 0x126c0d688991a9e 0x1ab435889370912 0x153c2948a970d6a)) (q (w 0x6a45848c6f185a 0x243a0d4c0f50b3e 0x3d43598cf1035a 0x20c40d48832921f) (w 0x43408482d30fb6 0x232a0d4c2c502c2 0xb1606287550652 0x1a9446f86871a29))))) (q (q (q (w 0xb145dc84390d3e 0x132c3ee84c50712 0x1d82162c3690bbe 0xb4e06288cb0652) (w 0xafc16185791209 0x198407a833b156a 0x20f40e688cb8d52 0x132c1b482d30872)) (q (w 0x32cc15949058bbe 0x10e426880c50a5a 0x1ab40b4889910ba 0xe2407a8bc50a02) (w 0x4242ef8905098a 0xb141b48245021a 0xb160d48245021a 0x1d7c46c832914a1))) (q (q (w 0x23643af4905818a 0x31e41d5811294a3 0x153c2948c830936 0x18542d88a510b3a) (w 0x1cac35886f90d6a 0x132c4148c6f126e 0xf6c41980f50bbe 0x1ab444c8c2d0872)) (q (w 0x177c265882918de 0xb143ed890501ea 0x91408681090352 0x1bec63184e48353) (w 0x61c28984c91826 0x58b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,25389877416323669033009156),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,824244503850303620),(12,1333091880732368901),(18,936845489248256133),(54,11275468937),(55,11879645328),(73,986372990856986758),(86,4686036001304925888565),(87,155037179535383),(88,15975105562108967944211),(95,100067639189659),(105,6896328782291059806809152731652102),(132,1491011),(134,6752269497594676944948),(146,1126021967331434643),(171,28317776298909169624835092882556359134184931999748),(172,1040433780048076967),(173,886432171481282684979665190950),(174,1337602078235050020),(175,76170665509898944110633115),(188,10773132750418941878276),(189,10773348923201055662084),(190,10773389486384832880644),(197,828761848849604741),(201,810742502202318980),(202,1026915284316102788),(203,1026919682362613892),(204,1026919682631049348),(212,564556275180318199595875868724),(215,262460819745340580137078677510),(216,10847144907794660253702),(217,10847144912192706764806),(218,10847144912193109417990),(228,819750800968704134),(229,1035923583082487942),(231,108202919603131817482592293),(241,1035925232752582793),(256,1580821747216007212),(260,1396220893684228149),(263,572025879065829446),(265,102266259734690),(273,130870204740245898366582796),(285,108210298300736012535848998),(286,1612349146651181143),(287,767611684168205080125381959686),(288,1396146124410445839),(290,614073876751733410591840837684),(291,1612345298024652847),(292,130870278536229392593764366),(300,210564664803378),(305,1819512527466668073),(308,1333121018059104264),(315,118761551470739),(316,14021128846212858519629),(328,837769598330101906),(338,837771247731761301),(354,76171514154727767595720873),(361,42540427884255067142697061355071504405),(369,101717107875892),(380,1860040526267899959),(381,126035017979635242799349786),(384,69825901232195),(386,999899184512549006),(388,1153043564894740625),(389,124258908332187),(425,80273342496835),(429,887298196832829572),(430,896305396087570564),(431,950348591616016516),(432,124804368744580),(441,11953940565911115702276),(446,116561924366468),(447,125358017388676),(448,125358554259588),(458,12027736550504854511622),(463,126458200178887),(464,75264413966151874183225470),(465,126457663250566),(471,2695489),(472,202317522141225),(477,1121523315305283753),(478,4058770140507771895876),(479,15053020595190753755202),(481,923326993851793540),(483,1071983720075411495),(484,932334193106534532),(486,881501563282706316697627066372),(487,986377388634980484),(488,119860593524899),(496,126941195970631135958433804),(506,180326282944580),(509,8276168942867201469388755357417534),(512,227057674674255),(535,981902380739747986),(541,37783433323421443616636948),(556,70126220762169095992148113),(559,14966907031),(574,15495814512753783824410),(583,32039965719555534293139522),(585,8560118005452407636007),(607,1121518367436087446),(611,222108194734179),(613,1153058409308160169),(631,9335097462319832473769),(640,3800484190580992409622),(653,4686022490507923087430),(658,202865264607273),(659,1387199398966370324),(660,572024229798330455),(661,14056914439506230026281),(669,1711436586065633325),(670,13429788191944442740780),(675,138554371768492),(676,130307430383788),(677,138554371571884),(687,13503584176538181550126),(689,16040902830),(690,16040706222),(702,1711436585126035509),(727,138555311210682),(734,37783433323425291303231529),(739,229254953082900),(744,68629671273075783261677231825687486486),(750,945894393560854486646461612094),(753,1751936540138848260),(754,1616862093603823717),(755,1769950938648330244),(756,1787965337157812228),(757,4612235516961729716244),(758,15237235799160585879571),(759,1823994134176776196),(760,1842008532686258180),(761,7748447747163028619411),(762,15385147558008749203476),(763,4612235508165166727188),(764,21104029996759812856713130335250341924),(765,4612100396326377136148),(766,176478864670768),(767,1860056471401062438),(769,1751958533056086060),(770,2150187974379703077300932383662086),(771,1026918033095172228),(772,3318037),(775,3449113),(777,3514649),(778,3547417),(779,3219739),(780,3318043),(781,3350811),(783,1319612968828518444),(785,3350821),(787,3252519),(789,3350823),(792,107605761626495690282967060),(793,8560320698774472663204),(795,14056905428455328612372),(796,128452426897000134244352014),(797,124826092160020613624643610),(798,1783483730447679532),(799,14352044320389790793794),(800,1819512527466643500),(801,1842030525603495980),(802,14499618272979467206722),(803,37480611536681379444654146),(804,14942340130748496445506),(806,1044961022799618212),(807,3121461),(810,1121523864994226360),(811,2548009),(813,3449143),(816,3547447),(817,129661279064764051601522700),(818,15237560095721850101786),(819,218259904036963),(825,3547457),(826,3252549),(828,224307217989731),(834,3023177),(835,3481929),(836,2941257),(838,3318109),(839,16913375373),(840,14610298737421724516418),(841,229256362475570),(842,237502699683890),(843,229254953082933),(844,80273342496875),(845,756685010740740136),(846,1026900988382969956),(848,2941269),(849,2793769),(851,4686022490507453120534),(853,1873567272162541623),(855,3449175),(857,31133049903831589178359830),(859,954843394345042004),(860,1134987379439861884),(861,307041169708493865358073569346),(862,1135043460439130324),(863,80273342496894),(864,1837536823929946188),(866,1035947774888738918),(867,963850593599782998),(869,819735405523927094),(870,1035908187637710950),(871,810728206269186100),(872,80274013601924),(874,118761685901511),(875,3449189),(876,3481957),(879,2941225),(881,3449191),(882,3481959),(885,307042076661112988414421516332),(887,8523251547150365327510),(888,1652879341253935148),(892,3481969),(896,15237560097918792671269),(897,13134568224770857803817),(898,51177427936563469212387987540404125700),(899,51177427936563469212387987541813526534),(900,136354073264332),(901,8560329705973257527465),(902,17181638751),(903,1535781902920114198),(904,139105000169660),(906,209464347951152),(907,1153060609606844620),(912,3137893),(913,9445872501803837989012),(920,7859137233649826865285),(921,1035926876180766772),(925,936844941103079560),(926,1035926878865449012),(934,7932928714643804070023),(940,125352781979717),(949,1121500773102297223),(951,15053034108739421585474),(953,1878069770868924493),(955,999917878962176135),(956,968391030020956309),(958,98966516506685),(959,262470492037476332793191866414),(961,9445872502353392214173),(963,9445872501803636400285),(965,1032544755960121346228140548133),(967,1067478468630126740),(969,4685896380920115945494),(970,9445872501801958482068),(972,17181638863),(974,1477228511097069575),(979,229253879201845),(985,14430150864),(991,860283745827127432),(997,1531292599561445461),(1001,382843353198395400),(1002,846777897163571333),(1008,117110270566547),(1013,8412562077158187901096),(1015,8412562066711552172180),(1017,68915708522567426263720084),(1019,229253879201812),(1020,186922681524277),(1021,1261054626384470024),(1022,4612235513111425548336),(1024,136349240836228),(1026,2150190453584585897409895756611588),(1028,77380587534761645697310888),(1033,1661888742552256599),(1040,1261055730123956232),(1046,17181638871),(1051,210015244632123),(1056,1819524075560099884),(1058,1540282755446349903),(1060,1657394487230062640),(1064,188023401332823),(1065,855785096552554646),(1066,262470492295739762522475110406),(1067,1720444885033271358),(1068,779213455781740692),(1069,62871780360216891752513671),(1070,3416421),(1071,3023205),(1072,1387155418501308469),(1073,1387155418501275701),(1074,3383639),(1075,75264118773202451481403598),(1076,3383607),(1077,3416445),(1078,28318010464902690997973752619012672195767316824068),(1079,1071984270166614182),(1080,1720444884832018494),(1081,2810137),(1082,1860056471401062422),(1083,1787965339640979460),(1084,122609238179892),(1085,162730942472230),(1086,77380587629359780008206484),(1087,1396149973036736534),(1088,3383679),(1089,3137917),(1090,846776246285262988),(1091,3121521),(1092,4686036004056188289104),(1093,1612349146651205702),(1094,2810197),(1095,169878707732528),(1096,12950091770787864870978),(1097,188571948974100),(1098,1139547610493149353),(1099,11363649242107861958661),(1100,3416405),(1101,567612091668746426044034145318789565267974),(1102,3449173),(1103,136903627784342),(1104,1720444884831944759),(1105,3137857),(1106,4686036001307274739750),(1107,4686036001305194381350),(1108,1387155418165714980),(1109,210563859578960),(1110,3984951637365066612804),(1111,828762948696850495),(1112,262470492037476332793191841836),(1113,8781695141208258961583),(1114,846777897163399315),(1115,4686036005155565453360),(1116,1544795152240623686),(1117,1153060607324954812),(1118,14430150804),(1119,1153060609606459549),(1120,1044962122310688903),(1121,3416373),(1122,1535760461839237140),(1123,3136252766445698842644),(1124,3136252767545411797012),(1125,844313493950929752449404436500),(1126,3726683702386619613204),(1127,537330359618613449152261136518),(1128,8781695141206178586793),(1129,9334881264245931221140),(1130,7010591510958125162646),(1131,3514709),(1132,1139548161389797533),(1133,1153058409375244457),(1134,140754467790909),(1135,3383655),(1136,1396214294936739878),(1137,950360688727212182),(1138,1139532766213980314),(1139,4686036005155095838768),(1140,139104932765880),(1141,3121509),(1142,1391681012522254396),(1143,37783433282875301464145940),(1144,138555311251631),(1145,3121463),(1146,1396185707164614678),(1147,1396185707164614694),(1148,68725651447861),(1149,2531625),(1150,76169374120719644240347284),(1151,139104060145843),(1152,1017933926738911410),(1153,1400688211777126460),(1154,76473745596095884914622485),(1155,210562785665094),(1156,3449161),(1157,1400689311288770615),(1158,56826647010267201814057758871617847300),(1159,435612939779201573601031727481722870620164),(1160,9298203974172413624516),(1161,76171071437359852419358856),(1162,1139514621721690274),(1163,3449129),(1164,1387141674270367780),(1165,11990861078954968186946),(1166,1711471770639220844),(1167,1031424932129874068),(1168,2793801),(1169,1126021967331868829),(1170,9335097462319832735908),(1171,108210298332287599078989862),(1172,1396149973036736550),(1173,1139514621251829917),(1174,414377900331532296),(1175,229254349103172),(1176,6789226077373598974100),(1177,1126024165750956215),(1178,3121495),(1179,3514711),(1180,1657385140776992777),(1181,2810165),(1182,572025879065452585),(1183,75262642858011976906588310),(1184,9334881264245931221125),(1185,1396185707164639270),(1186,1139534965237235890),(1187,1387177408264028180),(1188,111232022549472370430894086),(1189,1153058409375523029),(1190,1135011022027194523),(1191,19864559654),(1192,162730472685576),(1193,1544764912113598486),(1194,111225750674509957587025968),(1195,208915598884909),(1196,1711436586065240109),(1197,3514697),(1198,2695465),(1199,572025876649533493),(1200,120411020517526),(1201,180325276237865),(1202,186923755470933),(1203,3121493),(1204,67102135280663800927461526),(1205,180324605132841),(1206,1026919676791791668),(1207,1026920776303419446),(1208,1878069772278210637),(1209,1130522268155822230),(1210,819754093932625941),(1211,846777897297813668),(1212,4686036001304657494064),(1213,3547433),(1214,981897982156111924),(1215,3547445),(1216,8449437548707872874653),(1217,1121496924677243028),(1218,824241754735673470),(1219,6641584539998488272936),(1220,114861087508179586625601596),(1221,851279847053607069),(1222,1477236208819634246),(1223,1130506872711053460),(1224,2531609),(1225,269902968825080357342314709038),(1226,1333121018595975206),(1227,2924841),(1228,1121499673590669445),(1229,92370050818182),(1230,828761849185280148),(1231,1387155418031472676),(1232,2695449),(1233,98966516178965),(1234,180875367579668),(1235,180875501813815),(1236,1121518367436087431),(1237,1121499673590669476),(1238,9224227824150620029085),(1239,1121500773102297238),(1240,9335097462319832473764),(1241,1661896990164557884),(1242,1720444882952634419),(1243,2793753),(1244,3481897),(1245,1265537886321934344),(1246,154487222747158),(1247,3210048751039303434262),(1248,1720444884832018526),(1249,454914145604206600),(1250,918843738142515350),(1251,945879281988109298831693619220),(1252,117661570228358),(1253,1265540635704983572),(1254,118761551708181),(1255,8560320698775009263749),(1256,75264155495535668031176854),(1257,138004615635100),(1258,1711436586065690677),(1259,103364630315155),(1260,117661570228391),(1261,7674638263315883761806),(1262,1031443076219117701),(1263,118761551200325),(1264,1126024165952250003),(1265,180325276221481),(1266,959367336481177747),(1267,828762948695810071),(1268,1044962122512515238),(1269,1711436586065633340),(1270,120409140994196),(1271,122055791108238),(1272,1711436586065633372),(1273,122060220833975),(1274,113260906021007),(1275,4686036004056188305456),(1276,1720444885033271351),(1277,140751851282599),(1278,1400652473018236948),(1279,59485042142221567771490256506192969732),(1280,1121523316177813670),(1281,1153058409375260841),(1282,1153058409375260853),(1283,936857034120347781),(1284,4686036000206689370148),(1285,14497276112),(1286,972895731106570438),(1287,120411020517574),(1288,972895730301067411),(1289,186923755413524),(1290,2810153),(1291,3468402264857574031380),(1292,24696938544),(1293,1062975421308764229),(1294,123625283020402151702061077),(1295,12544812889799286751252),(1296,896317493198864519),(1297,846777897162416149),(1298,16040648878),(1299,197369250111510),(1300,846771848775704724),(1301,188570942341128),(1302,139104932921557),(1303,136904768676024),(1304,8781474434586324025489),(1305,4058770141607283261478),(1306,226506777952304),(1307,3800443658184345960468),(1308,4686036001307274641446),(1309,196270208417840),(1310,115465624213971494951764030),(1311,1535786853340037188),(1312,1044962122310926447),(1313,140751985631440),(1314,1153040266292756687),(1315,140752186966231),(1316,69825297309751),(1317,1040455769877504071),(1318,1040455766186188839),(1319,1121523316177961144),(1321,841876607301413202392781594692),(1322,8523251547150365376687),(1323,936861431831044165),(1324,846777897163235461),(1325,6936759492618826784916),(1326,105014636109975),(1327,1035944471051493460),(1328,4686036004055449993264),(1329,1022420481855627428),(1330,180333128056840),(1331,1022418282630906004),(1332,1878068121399910453),(1333,8449626707038779580580),(1334,8523224525002509566087),(1335,3800421126440300625942),(1336,1612349146651090982),(1337,999903582626168977),(1338,1135011021691650204),(1339,8449437547608159715461),(1340,17613609726801645310645872814238875652),(1341,1076461478293684399),(1342,828762948898250902),(1343,950360688592978068),(1344,51676314511675318182117431073426653239),(1345,202865264607240),(1346,1612349146651205670),(1347,382844455797030920),(1348,1657394489109307440),(1349,999900284628361366),(1350,846767450192248965),(1351,1612345298226176038),(1352,139104060145787),(1353,97318457376933),(1354,1711437685778513980),(1355,572013783363665942),(1356,792725353370058887),(1357,116558702747783),(1358,1153060607526084765),(1359,38387453520385336395939878),(1360,188571613446152),(1361,9445872513899606876357),(1362,1720444885033402430),(1363,1130533264211607716),(1364,1135032458745126981),(1365,125355601207437),(1366,131406002446470),(1367,139102919516317),(1368,118209647976595),(1369,1396163717401862163),(1370,170428463505427),(1371,229258174308420),(1372,140754468438203),(1373,999903580948406407),(1374,1535784104560877606),(1375,126457663250575),(1376,13208332681418425950249),(1377,188567720722440),(1378,972894631594729629),(1379,972894631594729605),(1380,196821105041475),(1381,1612358492500041798),(1382,1477236208819634217),(1383,64381498707634834069553192),(1384,119860593524862),(1385,6494033129600567091335),(1386,9224227824150620070045),(1387,3137817),(1388,1603350193599430724),(1389,999919528296767638),(1390,208924121587772),(1391,1711437685778587708),(1392,114857251049340193007632444),(1393,8412674679793524318365),(1394,208915598639163),(1395,136353871487108),(1396,115464222261428487344062511),(1397,9150431836806961201300),(1398,972895731106496695),(1399,13134568224769045602309),(1400,1139542110049312935),(1401,1396146124343336982),(1402,9335097462319832539309),(1403,1153060606586691772),(1404,8560329705974331129990),(1405,114861087508179586625798212),(1406,1153058408301519029),(1407,886453927976544622506294968343),(1408,1612345298024915023),(1409,1603340847884836932),(1410,9445872479811256221844),(1411,210015244607582),(1413,107603843818215887296282692),(1414,108312969494662),(1415,8523251546600273993878),(1416,1026940575633997924),(1417,1333121018260430853),(1418,76473708702606087356129428),(1419,945862056898437423727169757278),(1420,968378385771675814),(1421,195720251220053),(1422,1720444884026376251),(1423,767579650659674710034358919190),(1424,981902380337037398),(1425,1878070871991222332),(1426,16040845486),(1427,9335115446478148223133),(1428,8560329705974935371911),(1429,1477236207812411397),(1430,1607807609510068232),(1431,1715930838434857028),(1432,463918594066292756),(1433,999917878961037335),(1434,9261292448533922095272),(1435,188022327394323),(1436,75264044833085625088704680),(1437,180333127974920),(1438,1026940575633998021),(1439,2941239),(1440,136903627808916),(1441,229255355867204),(1442,103366442524835),(1443,14462706768234515324934),(1444,117110136283270),(1445,188023401275411),(1446,4612149944720183296022),(1447,564557484106178380711255556244),(1448,4685743240939995267094),(1449,7859209291242790887558),(1450,626461136084909589234153734276),(1451,70126220951332925597876358),(1453,69823657410009289765077124),(1454,1720444885033402462),(1455,923341288241266833),(1456,936845491261546636),(1457,1040432681274720431),(1458,950362887616233620),(1459,68916557090809215412502669),(1460,1400642026651025416),(1461,16040730798),(1462,15053002578593220976646),(1463,1603350193599430733),(1464,130307430326404),(1465,70126147096801536703266948),(1466,1396172513025081391),(1467,421967749342159459622661963987299036446724),(1468,1612345298024800335),(1469,136354408906956),(1470,202317387923497),(1471,131407277514886),(1472,981902380739747991),(1473,828762947890700311),(1474,139104932790456),(1475,1044961020786016365),(1476,227056064118871),(1477,196819494387791),(1478,1720444883556876350),(1479,1044962122512015495),(1480,1049447026616762533),(1481,6198786132583686111272),(1482,68915560935102388437680260),(1483,1139548160047677613),(1484,120410819035284),(1485,1121526065091354820),(1486,824251100920053800),(1487,6678478045741919027240),(1488,9187519006128649724039),(1489,1860043277731553318),(1490,69520245219352135872135336),(1491,1153058409308528824),(1492,6936846556150277352341345514569732),(1493,1603350193733673028),(1494,3800470679781103820838),(1495,118761551708229),(1496,463926292660912148),(1497,227054990180374),(1498,1035925232349929606),(1499,226504764604424),(1500,3984951637365402140692),(1501,8449437547608159789189),(1502,828762948696850567),(1503,1603340847884836900),(1504,1004389038701052044),(1505,1531276106215890964),(1506,188022327394359),(1507,1126026915805282482),(1508,1387141674270367764),(1509,70126220762173494038659208),(1510,4501446939737518915604),(1511,68726255165481),(1512,118761551708293),(1513,64383048373767858728108166),(1514,1040453574143393927),(1515,15385134050507932082197),(1516,118761551200403),(1517,15906668685),(1518,3136252770294190981140),(1519,574474002033427413438683201686),(1520,9187523510829668032647),(1521,113812205592726),(1522,4612235516962333753429),(1523,180329101443140),(1524,126457663250599),(1525,999914030134444182),(1526,8523224525002509721750),(1527,30528992813381748808515604),(1528,70126147164364328817426564),(1529,1153057858948612308),(1531,175933739221052),(1532,1031442526463230085),(1533,1544768760739938326),(1534,227056064061495),(1535,98967322140813),(1536,1396185707164639254),(1537,197367035363369),(1538,391851655052058632),(1539,14899937361),(1540,1950128461331185702),(1541,1720444884832075831),(1542,1153058409308528856),(1543,1616862088905768998),(1544,139104865460405),(1546,14497218767),(1547,1544767661094092820),(1548,981901280825409620),(1549,9445872506201884500164),(1550,9445872495206566863053),(1551,923324245609709713),(1552,923341288241315985),(1553,1396185709312139317),(1554,138554371571901),(1555,175926021685289),(1556,16040706225),(1557,886464203846024866999950450725),(1558,3800443658184346230804),(1559,2150170653798250262905154383044652),(1560,140754200363221),(1561,71335183677961894102401192),(1562,886453927976544622506294968326),(1563,1040457421293019305),(1564,1711436585126060123),(1565,9187437916045448609949),(1566,15089819494550180372486),(1567,959366236768223379),(1568,76473782494091480386674850),(1569,227055460081719),(1572,8560068465856640852101),(1573,8449626711987856973988),(1574,1612349146651205719),(1575,1261055728110698504),(1576,1603336999258464292),(1577,574474002033391384641664237702),(1578,8560320698774741164228),(1579,136354073288849),(1580,136351858475049),(1581,5213195832101848433809075872383144),(1582,233649442463782),(1583,1121523865061089449),(1584,130306356584580),(1586,562167573798006463100146181658044742647812),(1587,138003005079700),(1588,188022797295635),(1589,38085074455495893286748226),(1590,567505785891438668),(1591,188023401275414),(1592,6641507992001781465140),(1593,202315508604967),(1594,14430150852),(1595,126041880375618785197236244),(1597,1711436586065559597),(1598,999917878961823879),(1599,999917878961578119),(1600,127008090284179),(1601,1720444884026613847),(1602,2576128491667288936085707345477676),(1603,238048428654640),(1604,209461126332464),(1605,119860794368133),(1606,1153060609606647981),(1607,1121522215793647785),(1608,1121524411662123108),(1609,484580037223544979833145699940831188074540),(1610,252559716987521837668862312452),(1611,12876304794493026664514),(1612,1612345298024448007),(1613,1121523315305275561),(1614,71939646596753318401589398),(1615,1071983720276615337),(1616,8412679160296561352741),(1617,2028411816040115190003808122060806),(1618,14093884489945752133694),(1619,139104932782264),(1620,262470492037476332790507159556),(1621,124833028351988749761298454),(1622,999917878961954963),(1623,11363649242107862130708),(1624,8560118009301034123397),(1625,140754468831411),(1626,116558701961237),(1627,130303739011220),(1628,4058747622508896763926),(1629,549710667369995814319500083332),(1630,435612606965043339685143058709363996901382),(1631,8707908163811694452869),(1632,247617931981227830882779701269),(1633,103915929854108),(1634,846777347407683748),(1635,8560329705974398263431),(1636,262470492295739758674184388614),(1637,1842020080779714564),(1638,117661570228375),(1639,1396163717401862197),(1640,1071984270166999079),(1641,117661570228361),(1642,10920927384338698674184),(1643,1071984270166999175),(1644,1720444885033345118),(1645,954875284410564765),(1646,1720444885033345086),(1647,4686036001307274756144),(1648,1261054628464869384),(1650,2535571103424878000936832075251758),(1651,1612349146651090995),(1652,1477237308465479748),(1653,1391638675888308232),(1654,116561924366485),(1655,1657393389731881008),(1656,175930249560109),(1657,202317522141229),(1658,1540282755446136851),(1659,819750800968704151),(1660,815249400095998013),(1661,999908530898452615),(1662,238047488974886),(1663,999903582089298055),(1664,14094924830806597222462),(1665,1477236208819552297),(1666,1121515618052923526),(1667,67103352950426848959185046),(1668,115465624213971494951903294),(1669,1603336999258267693),(1670,6247244621162532862840330308976646),(1671,999917878962077879),(1672,972894630655205533),(1673,1711436585126027349),(1675,1612380483202375750),(1676,8191322751510926254246),(1677,162730942472228),(1678,7674552679528794226821),(1679,71335072983978957992132740),(1680,1387199398966370354),(1681,2251609940426824538008949281472556),(1682,1612356293946564646),(1683,14094924830806597419046),(1684,119989097627488584571437060),(1685,122406174453919455710953476),(1686,1531274456545263621),(1687,1261055727171174407),(1688,202316515500080),(1690,123625283092460845251313668),(1691,1000371008844328908165869068332),(1692,14094852773214035828815),(1693,188022797295637),(1695,11438314421428945076231),(1696,732949363068065805943653335046),(1697,12618906059738542538759),(1698,1711436585125773371),(1699,103375702624076647056457748),(1700,2150158273491163044394182490865668),(1701,208915598762037),(1702,1153057858948612181),(1703,8458775002182810373307018299220034),(1704,123314344715807602564980802),(1705,846783026873813153361846001668),(1706,1387164214124453908),(1707,186923755413557),(1708,14905446623357811671084),(1709,208915598770235),(1710,262470492369558261266127536146),(1711,17614360255192095367082413534394785831),(1712,8560329705973257527431),(1713,202317387915335),(1714,1387137825308483604),(1715,10920963408737201324040),(1716,1720444882952634415),(1717,3456788386828252150479121295447848218536230916),(1718,7305658333200229924999),(1719,262473515126851682402793218114),(1720,1783483730447704105),(1721,13429788191944442880044),(1722,119688268305299409180672066),(1723,1711436585126035507),(1724,104465954168995),(1725,76473302878739515617616004),(1726,855785096552456327),(1727,14905446627756328017964),(1728,1067478469703868564),(1729,9335178526560819060884),(1730,981897982156128310),(1731,1135026966690889852),(1732,3800484193329906098198),(1733,101167217795220),(1734,886403153830026617971051954242),(1735,233653603762224),(1736,981897982156013608),(1737,59243416400319521383055493),(1738,1040457421158785193),(1739,1819512527668027438),(1740,1135006070466060309),(1742,188022327271431),(1743,1603338098971279396),(1744,12618608899682665685014),(1745,1026919677798555669),(1746,122055858176063),(1747,1603350193599184932),(1748,311998672742916423160309596226),(1749,5131868102424439727948114179457157),(1750,792729751416569992),(1751,6420241645857810899091),(1752,111225750674509957587025981),(1753,9334836216703174738065),(1754,14315123785353289572356),(1755,1031427681043259561),(1756,105015642783906),(1757,6896326306411276438006324468924436),(1758,2515281264669944078225535354314818),(1759,6896281735733937502403331363078162),(1760,626466273170921566891439997076),(1761,119860593524892),(1762,1153060608666869925),(1763,8781690636508918759593),(1764,1387164214124494893),(1765,9298140912781171499132),(1766,17614319690375003757757909580850020358),(1767,76171477184669074957459511),(1768,9334836222201068494996),(1769,1842018981268070406),(1770,1076482368477511822),(1771,6896281735733863683899087267184646),(1772,32039855016569794759639046),(1773,1477231810236170308),(1774,138555109916880),(1775,1720444884831682607),(1777,1040457420286312617),(1778,1000371018179327176932072439861),(1779,37480611536681379444596802),(1780,1657394489108856879),(1781,2535563671855448907461399987404804),(1782,762659319474213650280250245124),(1783,21103644603739338064692769609220243462),(1784,1860056473280561207),(1785,1612389283255345259),(1786,100616253898804),(1787,136351724003460),(1788,129669839200694831606317076),(1789,463926292795146262),(1790,1400667318572466196),(1791,16643514423),(1792,69519875951159203171041302),(1793,1121522215793655977),(1794,75264155684703894810968198),(1795,8560329705973324562598),(1796,1044962122310992038),(1797,9187519004477771554982),(1798,563005484933226564),(1799,228703116754952),(1800,14942254549157745410052),(1801,572004986801217544),(1802,9335119980315284979874),(1804,999896435800588430),(1805,463918595744235575),(1806,138554371514540),(1807,1715941285405974590),(1808,70126147164364328347664516),(1809,8560320698774942154884),(1810,1477241707988303940),(1811,945856316234981845352651374654),(1812,626467786025566783427304521860)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753263,get4 s2753263 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753263 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x139437dc2311c39 0x144c53382b709ce 0xd46304a51830e 0x1b32584c4e709ca) (w 0x126c24c8cc90076 0x2ad421c8bbb01ae 0x232c3b08a491bfa 0x1f7441e80f50676)) (q (w 0x33225acc0c50212 0x24dc01d84391696 0x1b8437386cb1132 0x126c24c8bbb01ae) (w 0x153c2948755047a 0x4243f287e70b3e 0x1640894bf5818a 0x13dc0cd8c1383ea))) (q (q (w 0x1ad435886150dca 0xe245fa80f5178a 0x3140c381cd16b2 0x294458485870986) (w 0x10c416281870a26 0x6a428988db0bbe 0x1aca0d4c245021a 0x2c72122c393035a)) (q (w 0x9662d3828304b2 0xb1615f85790bad 0x2a12359c26d1909 0x5fc1094a51967e) (w 0x262c15882b70512 0x2b4e1398ad2967f 0x2ee25acc3831789 0x13d25fac36f07be)))) (q (q (q (w 0x3392622c5530356 0x2d343e34c478a6a 0x2a041614b4d8a22 0x318607a833b1492) (w 0x31ba631c1f50336 0x31e63e387331456 0x14046fd81690925 0x318c0b485f88927)) (q (w 0x3d45a687d10212 0x1f343e7810d0f76 0x247409a45f98352 0x2ee436c80c50e36) (w 0x1b3c2bd811d09a2 0x2a040338069057e 0xcec52487530e6e 0x1f442cf85f90a5e))) (q (q (w 0x4343dd80f50212 0x6a43e787c512da 0x1ab42f88d4e8bf3 0x31e4637824500c6) (w 0x2a0455980f50f8e 0x375248ec33b1492 0x38142828053009e 0x24742648a011c16)) (q (w 0x4242268c610336 0x1eec52484970a26 0x6a43e687d1021a 0x33243308ab49503) (w 0x3d463782450d6a 0x6e42b28502848b 0x8fa5a6ce051392 0xec6648dd31bfa))))) (q (q (q (q (w 0x132448883c1169a 0xefc31382450f8e 0x2a041b183650d22 0xcec524849b0932) (w 0x1f3c08481cd089a 0x4343dd80f50a26 0x6a42fc87cd0fa2 0x17e651f8434847f)) (q (w 0x38041d6856709a1 0x1f1c3e2896d098a 0x144c2cb4a3f8e66 0x21743438a3f1503) (w 0x3d45e286ad0d62 0x1eec2ef84cb0e66 0x6a43e6823f021a 0xda46038e1a8353))) (q (q (w 0x8fe226843108e6 0x113421885b10d79 0x160c6c085ca8d7b 0x232c21c4a3f856a) (w 0x1c2420e808098c7 0x28fc090802f02fe 0x318c06281350272 0x191c1e9823f0972)) (q (w 0x10c423983690eca 0x304424c849b0212 0x1e4c24b86bd1096 0x3d4417833b089a) (w 0xba408687e3039a 0x31cc64a40818352 0x1be41618d9d147f 0x324067866110ca)))) (q (q (q (w 0x1aa434f86a5082e 0xda44b284b918c6 0x11342188473047e 0xcec07a8793092e) (w 0x1f8c0e681090102 0x6a4174882f021a 0x8fe1b48e0c8103 0xfde2ba83f70add)) (q (w 0x6a417480811099 0x25944468d9c8103 0x10d438784d4911b 0xe144d383f48e1f) (w 0x1af2639cc6b1823 0x213235ec2e9092e 0x1f8c35e8ce39492 0x219450e46bd85d2))) (q (q (w 0x7b40f580a6943b 0x20e42a68dc683db 0x3396637856d0706 0x1be449b8417075a) (w 0x197c29684b90d0e 0xafc2e584970cba 0x9ec2c185870f26 0x10cc19482b5109a)) (q (w 0x61c07a80c50eca 0x3456218844d08e6 0x1a9c32383db18c5 0x11dc07a884d0936) (w 0x7346fe82bf0af2 0x1e4c4264d3381ea 0x212c07a8d151a66 0x105c6728bc49a2b)))))) (q (q (q (q (q (w 0x14b425c86f9126e 0x172c24b865d0cbe 0x160c2c38793057e 0xca415a884d04f6) (w 0x61c07a80c50eca 0x3396218844d08e6 0x143c2648b090569 0xafc194883904f6)) (q (w 0x10c46fe8765146e 0x3454672818701ea 0x20435e8dff1096 0x43408482e90fc6) (w 0xe2c51540818352 0xe1460246bd9b3a 0x28ae35e8dd3077e 0x10cc244848b0222))) (q (q (w 0x4343dd810919cb 0x18c6f54d158102 0x2ad40898d9d1822 0x198430a88651886) (w 0xda450f86a90d3e 0x42468a87c501ea 0x3456040810d0f76 0x1c3c0d881fb02f1)) (q (w 0x1b6431086290586 0x1aa435285ef0cc2 0xda46c48965111a 0x223606480cf0e1f) (w 0x1eec0e680f50212 0x1c3a699c081021a 0x185455a811300c6 0x34cc21b86a90cc2)))) (q (q (q (w 0x73407a81091a2a 0x2043e2810d0f76 0x16a40078b4c8e1f 0x1cdc20e87170afe) (w 0x14443e785df097a 0xf4c1eb8e1b0f8e 0x125c23b8c110c8e 0x4343dd844d0212)) (q (w 0x345621980810f9a 0x3d4699c7930fa1 0x4343dd8d151a7b 0x2fd268ac0810e1e) (w 0x198432382bf0af6 0x34f435484771822 0x1f1407a8369143e 0x4343dd81091a2a))) (q (q (w 0x2232387c0810e1e 0x232a446c0f5039a 0xafc2bc87d110e2 0x1aa434f86611102) (w 0x424387888d086e 0x4343dd81cd01ea 0x1f42387c0810f8a 0x1eec387888d8676)) (q (w 0x2d62387c081021a 0x1a7c5acca0110ca 0x1f346398439123a 0x33245808a3e97eb) (w 0x1be4089805d0756 0x1ad435886150dca 0x2fd41b58d5d178a 0x252251fc19b01ea))))) (q (q (q (q (w 0xeac2f78629121e 0x10e4031805d074e 0x182c34f86f30226 0x15ec51f8c430cd2) (w 0x37f455a82c3057e 0x122424580f519ca 0x243e1be8910874f 0x29021d3c88d074d)) (q (w 0x2d3437e856d037e 0xedc20e84c912b6 0x1134088873718f2 0x3d42ef84bd0a26) (w 0xf7c1eb89498f9a 0x125c23b8c110c8e 0x1eec38783a70f9e 0x734040810d0212))) (q (q (w 0x1eec07a8d330866 0x318a51fc081021a 0x3d415f85790d4e 0x2fd607a8dfd1483) (w 0x2fd4608c3650c8d 0x1f4423b83a70936 0x1c3c07a8a3f1a66 0x73408681090f76)) (q (w 0x4343dd888d0102 0x66c5ac43a78102 0x10d4630891d0d3e 0xec6e9491d8f9a) (w 0x14b40ee85eb1c0a 0x1f1c2648b9b09ce 0xd8c1b28245077e 0x144c084859f123a)))) (q (q (q (w 0x126c1d387cd0e1e 0x1eec07a87930932 0x11340d48081021a 0xf8c0c4837c8353) (w 0x17142bf84e309ca 0x174550491d8a26 0x25246ae8cc9178a 0x12f420b891d0a5a)) (q (w 0x126c38781090192 0x3d43c984970932 0x177c218810d0f76 0x2043e681a90f9e) (w 0x1aa43308a408353 0x232c21b470f887a 0x126c1d38109048a 0x1eec07a87930932))) (q (q (w 0x6a404081cd021a 0x73408481a90e1e 0xe9c040810d0f76 0x1eec44680810fa2) (w 0x1772040c081021a 0x1ac449b86e50e56 0xe3c24d855b08a2 0x6a628988da821b)) (q (w 0x20c45548be70925 0x31bc35886870712 0xe9e1b485f8848b 0x19843728ce7057d) (w 0x124e63786b50d62 0x140435688990f15 0x156e262836918de 0x1a4c21c829709a9))))))) (q (q (q (q (q (q (w 0x34a14bc89910ba 0x126c44c89371b3a 0xafc3c986590cbe 0x27e226ac27d0676) (w 0x177624d8385120e 0x1c142fcc33d15d1 0x25fc1508d5502ee 0x10e433587250d52)) (q (w 0x358c6d4470f8d2e 0x219437c845508a6 0x1e2e14e864b0ca2 0x11542298d6318d5) (w 0x1c4c38d88650df2 0x27542bc878a911b 0x122c0688319111a 0x1e2e04088f90912))) (q (q (w 0x99c1df85590add 0x5dc0ba87051996 0x1c6c31b897f0df2 0x37a22acc0f30e3e) (w 0xe44228463784ce 0x18dc3828c851162 0x44a1c8c29d04fe 0x1834483c0f300ba)) (q (w 0xda434b870f123b 0x28fe06880809293 0xdc41c885591119 0x10ec21c8d550912) (w 0x1be43fc8a3f0bd6 0x1c6c4bf8865113a 0x27ac38f87130e32 0xe46040852f0632)))) (q (q (q (w 0x167c06887591771 0x20429783910aee 0x235c55484388877 0x25222acc29d0ca6) (w 0x204068884f1006 0x17ac2bc85588bd7 0x156621d808101a2 0x175c0de854d0a11)) (q (w 0x9141c1834b1076 0x6f44e8424588aa 0x22361c48aca8bd7 0x144443288810489) (w 0x156c21c883b0d3e 0x1a7a122c0d11552 0x156e21c88cd0e02 0x133c2f486370c79))) (q (q (w 0x25fc37c829f112e 0x3cc35486a50af6 0x91421c855b01de 0x34442788031552) (w 0xc4418b85e10876 0x24e2122c0810ab2 0x44c22a82670aae 0x219420086f91162)) (q (w 0x1a7c35285310c2a 0x2aa421c8bb90d52 0x15dc04080d11006 0xefa267c84f0b4a) (w 0x14c420087019996 0x2fbc5dc869f02ee 0x3444018aa90872 0x15e42bb85a5099e))))) (q (q (q (q (w 0x156418b8311048a 0x916040843b109e 0x1be44318db1086d 0x196432e88c31132) (w 0x3d4267cccf0f26 0x9143f285598676 0x213c401808101a2 0x34426742458876)) (q (w 0xb9c3f2833b01ea 0x10ec401884f048a 0x4da122c5e10102 0x36e409e807d044e) (w 0x3814658858705b2 0x17ac07d81010d3a 0x275221dc789037a 0xcdc24d886b188e))) (q (q (w 0x1a9c29486ad067a 0x10ea267c59f18de 0x113426788291922 0x218221dc8330fe2) (w 0x99c39688b112fe 0x25e466e810d042a 0x122c18c83331b72 0x10ea086c8f90912)) (q (w 0x2043af88f90912 0x17a400b869c9273 0xb6c6be8d75051e 0x1fc4294810d0936) (w 0x20447c859f0f12 0x3bc07985eb1052 0x436419893901d6 0xd4449cc56913a9)))) (q (q (q (w 0x2204335871f0bae 0x274632588c312fe 0x9f419d8da3053a 0xc64149810d0fb6) (w 0x436419859f0102 0x290607a8dfd199d 0x1f6c6d18aa18676 0x20c4419810d05ce)) (q (w 0x17840408293048a 0x27541b18b86821b 0x149c122c86b0f4e 0xc6435a86ad12fe) (w 0x31bc333452781a2 0x126434989370d22 0x196432f83650936 0x9f415f84d50f26))) (q (q (w 0x31aa26ac33b0b3e 0x2ba622a8453070a 0x2d66339897f1979 0x34c54a84891991) (w 0x17745ac86a90e3e 0xcec26a80f901ee 0x351a069c27d0632 0x194c432861311ae)) (q (w 0x2f9e4318b878c96 0x13245fac1bd1c09 0x17c41408bcc98c3 0x30dc1df86cd002e) (w 0xe2c6b780fb0202 0x31bc22a8383070a 0x167c18c84cd0a4e 0x122424580d101d6)))))) (q (q (q (q (q (w 0x318e040851311f2 0x31ce1ab852708a9 0x3ac289808118c6 0x32dc2a54c638b3e) (w 0x2c2427384e507d2 0x1f740b484c918f3 0x149c5c38c6f0542 0xa4c218875512ea)) (q (w 0x135407583190a26 0x2042cf8c630212 0x20f226ac0eb099a 0x5a463784e50992) (w 0x14b42d982a10a4e 0xc64289878b170e 0x3ac04088f901a2 0x275226ac4d5100e))) (q (q (w 0xd8c296843912ce 0x1f4a3c5c4e709ca 0xa0465480230036 0xa7415083850716) (w 0x2e1c245848908aa 0x144c06888f90a4e 0x31cc2cf80810632 0x259e2cf85130102)) (q (w 0x15ac0878cc9076d 0x215c2eb83510936 0x1c942c382db0666 0x9143c5866b0d06) (w 0xc642fd84890b3e 0x24fa631c0f301de 0x5840c1893f9b72 0x204173851318c6)))) (q (q (q (w 0x1b845644c63947e 0xd542f587a70fea 0x259c173808118c6 0x130c5808c6c92cf) (w 0x9143c584510dc2 0x122424580d10a4e 0x1142122c38911f2 0x192c43288df1b1a)) (q (w 0x60c1228579053a 0xe243b48a8b12d2 0x34447c883d0916 0x259c403879f0bd6) (w 0x144c1738c5f0962 0x1e2a122c0810632 0xa843ee81690992 0x42418c8b87099e))) (q (q (w 0x133e47c84890b3e 0x17a43d380631c1d 0x14a424d8d751992 0x23e4244859f0712) (w 0x100446b8dd68a4f 0x5a4150864b0ca6 0x149c3ee84c90f16 0x122426780ef01e6)) (q (w 0x734069897511f2 0x20418c84cd0526 0x144c069c59f0212 0x1e2e07a8be6899f) (w 0x133c3f3896781a2 0x20418c84d5048a 0x304a122c5e1021a 0x2a5c5d9819b0c16))))) (q (q (q (q (w 0x31840c4883b0712 0x34407d81010d72 0x213c289844d05ce 0x3446fe44cf81d6) (w 0x9f419d82bf09ab 0x20407584cf0fca 0x15dc35344cf909e 0x1b9416f823d0666)) (q (w 0x31bc54b86b10336 0x106c6324b018a9e 0xecc1d6823d00c6 0x10e434186e10d3e) (w 0x126c24c8cc90f4e 0x2f9e1c4854f01a2 0x14a42288579182d 0x2f9e1c480d117ce))) (q (q (w 0x21c4609c33d035d 0x1a7c46f888109f2 0x126c24c8cc90872 0xe242a781cd0a52) (w 0x10e46f78450982f 0x1b843738899126e 0x305c2bb85a5047a 0x3cc5f383170622)) (q (w 0x153c1c48b0101de 0xae417385eb1076 0x133c0688803099a 0x1f92267c081109e) (w 0x213c06884cf1542 0x43404085e1048a 0x9161b48bb8821b 0x152a267ca2106b9)))) (q (q (q (w 0x2d643964aa18452 0x3ec08086b89603 0x105c130857296b3 0xe245d98bb697cf) (w 0x305e3478138976f 0x318624584891161 0xe2442885771171 0x107c3a348b98a52)) (q (w 0x1e64251870918c7 0x319623984c10976 0x378c639c34505c1 0x10c46324c91837a) (w 0x32a6086844d18cb 0x1e2a5fac10117e9 0x1b8411e478b8632 0x34562898a0299cb))) (q (q (w 0xda41c885771771 0x149c41443918a5e 0x3ac07780f30bd6 0x1fc4419875f0876) (w 0x34447c84890722 0x2f721c8c08105ce 0x14bc1b48bb90af6 0x32a468a83908877)) (q (w 0x34421d4391821a 0x149e040843b8632 0x1f6c28980d30fcd 0x20418c8ca912ce) (w 0x2522069c3910a4e 0xe460688bdd0af2 0x2ee2293c2e70995 0x13141c48c4d1c4a)))))))) (q (q (q (q (q (q (q (w 0x237c34385271076 0x2aa421c869f0d4a 0x333a4a4cd151062 0x259e4b38dfd0696) (w 0x34c4a487e501ea 0x32a4086808101a2 0x4362f2888c81a7 0x1a1c436801b0765)) (q (w 0x1a9418b83110cc2 0x232421c8bdd0d52 0x1694294401b84fa 0x14fc384486d8932) (w 0x17f41a848c98b96 0x30f420d83be8bfb 0xf5c2e7856c9293 0x10d418b86931ae6))) (q (q (w 0x32f466086ed077e 0x367422a8c3d1aba 0x21a437c89370cd2 0x73415f865d0cbe) (w 0xcec13e80d30b62 0x226446184990936 0x15b2654c0810196 0x33061d68cbd8d0a)) (q (w 0x1a4c1ef83d70b9e 0x332433c83bf086a 0x32a407c844f187a 0x226424c849b04fa) (w 0x33022e7c0810196 0xefc21a83df07ae 0x124c07c8c3d1992 0x32c2e783890a9e)))) (q (q (q (w 0x126424d833b0102 0x304421b40cb9132 0x226406585cf8872 0x126424d80d30b62) (w 0xeb44a4801a8197 0x2acc6ce844f1992 0x196434186ad057e 0x9f424d84990196)) (q (w 0x10da00dc33b0102 0x32e44c84391b7a 0x11524a4c36f1b99 0x24dc21c84370d76) (w 0xafc32c865f1132 0x9c410946bb84fa 0x2fec2294c1184e6 0x15cc2ab899297f7))) (q (q (w 0x12e420b834f0aea 0x10e418886a50df2 0x10c423983690722 0x125c06887ff089a) (w 0x213424c849b0102 0x15e42ad870e987b 0xa044a4855b8af6 0x18f429886368e1f)) (q (w 0x225c2f885e9077e 0x1aa418b831112fe 0x25264a4843917ba 0x31bc1c18c371071) (w 0x22642e74bdd88aa 0x1f8c5ee86ad1953 0x3443ff85b10036 0x213424c849b0102))))) (q (q (q (q (w 0x6e61e882f01a6 0x267a5eec5ef1081 0x30f6068829d1946 0xecc20d80630e01) (w 0x10e43528687075a 0x113c651c0ef1992 0x3443ff801b1983 0x213424c849b0102)) (q (w 0x6c654891c8037 0x16c4426849b0932 0x20406980d10ffe 0x34ce2e3860c8037) (w 0x12442aa868d1a6d 0x171c35644919bce 0x34de04080d108a6 0x1c3c06586f51291))) (q (q (w 0xdc466586c08197 0x1b060688439086e 0x211465283490ae5 0x219444086f9053a) (w 0x1aa434f86a512fe 0x32c2aa83b90d82 0x34469b80ef01e6 0xd2604080d30b62)) (q (w 0xff40d982670491 0x114448686411082 0x25fc35786251aaa 0x1cb439385e70bde) (w 0x9fc2ad85d506e2 0xee42aa83490af2 0x34c2d881cd0196 0x3bc07a808101a2)))) (q (q (q (w 0x1762065cd3701e6 0x22046aa889717ba 0x355c354869f12fe 0x169407980ef01a2) (w 0x6cc1b4855a8367 0x34469b80f30196 0xc5c4e340cb8102 0xf6c6f384910aaa)) (q (w 0x24dc44c872b0872 0x114c50b8b870d5a 0x304c69341b381a2 0xe0c61b8839171a) (w 0x219446f888108a2 0x10e418b83110d3e 0x3440e68c3d053a 0x2134065882f0102))) (q (q (w 0x3cc07787ff0036 0x1142124c0f50fc6 0x194c43288d71b7e 0xd2606887ff0c96) (w 0x32441dcc5291071 0xd24124827b0af2 0x3ac07a80ef0fc6 0x20bc04085b10366)) (q (w 0x6c069884d0196 0x327c3f141b38ffe 0x2704450854d1072 0xee2124c5a51906) (w 0x3d41c187e3186e 0x22643578d4708a2 0x1cb439287270c2a 0x20bc0d985a50492)))))) (q (q (q (q (q (w 0x3443ff884d0196 0x142a00dc01b0102 0xcd46bf41b39392 0x126419d86ba8493) (w 0xee618781388693 0xd2c35a897f10c5 0x3d413e845317f6 0x34c2ef801a87fb)) (q (w 0x14a617385ea8923 0x22e22eac6611801 0x1fe46dd45eb8a9e 0x31bc51b86ad1132) (w 0x15ec2628dec8d77 0x17bc3108629186a 0x237c34383b300c6 0x1aa434f86a512fe))) (q (q (w 0x19e2314ccc90872 0xd3c2ba46798be2 0x12f429684170d83 0xc3c35286f90b9a) (w 0x1c3e1b483910872 0x345429388290fea 0x28fc248801b01a6 0x125c38748458102)) (q (w 0x2040698491147e 0x29c39c470f8212 0x6e42b2841316d6 0x280428181e503c2) (w 0x78626485110706 0x24740f08ca308a9 0x42434f889910ca 0x173c00d84910996)))) (q (q (q (w 0x4243ee870f0fb6 0x126c24b85b1108a 0x7860698a3f0932 0x18a43fc86a11591) (w 0xe2435d80ef01e6 0x73424d849903c2 0x28fc06985b10102 0x20a43fa80ca83c3)) (q (w 0x124400d8d150a4e 0x16a419685c88c53 0x14c007820d138a 0x38141cd8a2504b6) (w 0x14fc0ee8a010a0a 0xd8c5cd84e70a82 0x132c288844d0872 0x104c6d2432d8992))) (q (q (w 0x15345a685db0952 0xe0c5008503037e 0x2204229845101d6 0x1324196869f10ca) (w 0x1f7406585110fb6 0x7842f586290212 0x34c0408293089a 0x32e51f84910036)) (q (w 0x34c2d885590101 0x32c15c8109147e 0xa5c2ce8b0a8197 0x159c44541e190ba) (w 0x78434186e1131a 0x7861b484c51772 0xa5e3f385271079 0x7844198d150fcd))))) (q (q (q (q (w 0x32c06882970712 0x204069801b0922 0x3d406889668197 0x32e04080cb01a7) (w 0x114a0f0c16f1ad5 0xda4463429792a6 0xbe40f0432d82e2 0x786354869f0cc2)) (q (w 0xbe63b08ba70ebd 0xa7c0b7867903c1 0x9f4354897f053a 0x66c1c189be83c3) (w 0xc12248c5050a06 0x15662b084110826 0x2d5a314c57b09e5 0x95c5004679955a))) (q (q (w 0xb72350c5651392 0x2332387c1cb0166 0x2902196c32d0af6 0x74408947f981a2) (w 0xa5c35a88a90c2a 0x3d413e8453170e 0x2b0c229484581a2 0xe0c0cd8a009173)) (q (w 0x26e422881d7118f 0x2336325865110ca 0x35040ed86271ae1 0x35c42a68570921b) (w 0x17342f485030a5a 0x11441b58383074a 0x226443286ff0872 0x2434317862d12f6)))) (q (q (q (w 0x267c150827f061e 0x211426484ed119a 0x19445c80ef01e6 0x174430548cd81a2) (w 0x5ac0e886430226 0xcfc1a082c11152 0x9f43fc8dfd170e 0xcb22e8c0d101ea)) (q (w 0x21123fcc17106d2 0x2b0c63745d18ba2 0x22a64dd8112908b 0x3d413e8dfd0581) (w 0x216608e8858921b 0x18c615088dd0c61 0x243246ecaab131d 0x914415490d81a2))) (q (q (w 0x25264d68212848b 0x22be13d88af1369 0x64a4a9c9910225 0x68c14b49678456) (w 0x155c45840f981f2 0x138c6bd84e6852f 0x26460288506931f 0x267e46f88811a4d)) (q (w 0x2824ddc2511165 0x70c4a449c78112 0x694486494985c2 0x285e53487c8921b) (w 0x252251bc0eb02a9 0x1fc38449499b72 0x28fe09a81390242 0x84a520c9b5053d))))))) (q (q (q (q (q (q (w 0x8942724a6995aa 0x16a42e54ac39866 0x2c2e06887f895ab 0x2efa5a6c0791b71) (w 0x93c13a4a3b9476 0x271a127c0a90142 0x2dac109856500f2 0x2e1e6dc86ee938f)) (q (w 0xdc458986a30871 0x2ee62f78d968d47 0x195c4944bdd833a 0x2fee19c819d132a) (w 0x29a2609c5ab1c29 0x29a62e585411b72 0x210261ac53f0b89 0x15fc6194c918c92))) (q (q (w 0x153c6c74c9f8b8a 0x3cc02d88b89993 0xf661ec86ea80b7 0x2d5a693c3b10ade) (w 0x15ec6044d378706 0x19e254fca9f0e5a 0x25fc6b24d418006 0x353e1f287169a8f)) (q (w 0x2b4410985611165 0x16a42d5853f0a82 0x24ac3cf85c90b9a 0x2a0c2b84d6b8f3e) (w 0x28042a6852d0706 0x80c0e188b31866 0x1d2a2b8c4c90a1a 0x97420b8cd3014e)))) (q (q (q (w 0x26ec2b88a010ac2 0x1da46b581c31166 0x14342cb82eb00ca 0x9bc22687f91066) (w 0xdf45b94a8381a2 0x14340b28007178e 0x35ae585883296e7 0x24ac2e48c130b99)) (q (w 0x1c1c18888049827 0x19402d887b1042 0x35944bd861504de 0x10e41b586b512fe) (w 0xe2422886ad1132 0x327a383c847100e 0x2442c984210a7e 0x54c54584bd010e))) (q (q (w 0x1f9c07584bb1b72 0x80c032890d108a 0x304c11b8707092e 0x2a0c41e879f1ad6) (w 0x1c1e3dc80d10ed2 0x20a2486cd4f0b89 0x35946934a838bd6 0x1aa4352897f0df2)) (q (w 0x12642e78d2784de 0x14c4e24d4f8936 0x35be2b08a010d42 0x2842c38cd30a0d) (w 0x1d0c1708593010e 0x2e1c6dc81c30982 0x24ac1e083ed07ca 0x17142e487170462))))) (q (q (q (q (w 0x10743a14d718f12 0x17326b9c4a9097a 0x35ee49582130a8a 0x35ec6bec1c318e5) (w 0x16ac6b98b111aff 0x1e246b885830b52 0x126c24c8ca89ae3 0x3ac08988b90c1a)) (q (w 0x1942e887db1ae2 0x16c4226882b0fe2 0x35bc45945d18ff2 0x32344958db90386) (w 0x143461a85c916e6 0x158408086a096e7 0x70c1a288b305c2 0x38a44c746a18a1a))) (q (q (w 0x263a646c00702c2 0x35c60018d6f86fa 0x28042b0853f1392 0x80c0e188b3193e) (w 0x165c1758c8d1826 0x10c42e8850d0992 0x21ea2e8c707089a 0xe0c4bd8a010336)) (q (w 0x19421c8a870d52 0x1264654862e993f 0x5a446681db0936 0x1d8c64f836309ce) (w 0x14342d880650eae 0x2722466c26f0992 0x15942828503038e 0x15046e289b0993f)))) (q (q (q (w 0x1744466875e9953 0x2a0a2e8c7f90e0e 0x20ac3f8854f1a9e 0x23363fc85b11052) (w 0x1264541c0f31945 0x17ac422849b1947 0x1dec3c8878d0712 0x2df41d284388f1b)) (q (w 0x219437c88d708a2 0x343432586510ca6 0x1c442e2830f0a5a 0x92686c8350fea) (w 0x1d143668d739916 0x92c0e0814b023a 0x160c2d482e104aa 0x22e40758db91a1a))) (q (q (w 0x1943c685eb00b6 0xd4202dc2370406 0x1aa469386730ba6 0x204c41a4d0d84de) (w 0x204e28f85211432 0x17ac1fe805b0fb9 0x2474660811280b7 0x173c35488990c2a)) (q (w 0xd5c1aa8a869983 0x16c24d84991982 0x16c4032878d1826 0x16e466826f1026) (w 0x2a1c07980ef1bb1 0xe242d880650d76 0x1d842f5849b0932 0x174402d826f1026)))))) (q (q (q (q (q (w 0x46a02dc0d10e0e 0x2c422985d188f6 0x365c30c85ef01de 0x156c29688970c6e) (w 0x219437c891d0b9a 0x2264187831112fe 0xe44354869f0d4a 0x2dca058c3690872)) (q (w 0x165c17586a10b06 0x2c43d6850d1826 0x1db43d8844d0862 0x1d44383805b0f4a) (w 0x2a0c35d40b180b6 0xe242f5849b0932 0x1ec42d880b10f5e 0x344383805b0f4a))) (q (q (w 0x21042fe405b8bbe 0x1bfa058c6490dd6 0x9bc2b980b11a8e 0x10042aa8a348163) (w 0x133450f43918832 0x17f602d87d08ab7 0x332c20d884107f5 0x9a441085ef089e)) (q (w 0x1a8c3e98acd12d6 0xda43ce826f00ca 0x25ec440868707f7 0x1aa434f86a50c2a) (w 0x156e3de87c90ab6 0x2dcc60985830d41 0x165c17587530d43 0x10c42ad87c50a1a)))) (q (q (q (w 0x1e842ef8771089a 0x255469d455b80b6 0x1a044ad88650dfa 0x1941378acd1386) (w 0x1eec19d8d3c8d47 0x30a4125850b1b82 0x2f0405080a519a6 0x21e4254808700f6)) (q (w 0x105c25e8737092e 0x11343ca892b0d46 0x1ef43e487710b62 0x177c4d184cd018a) (w 0x1cdc66980a68d77 0x105c500856104ba 0x15c40e188b31376 0xbac4d180651826))) (q (q (w 0x1aec3e2850d0b2e 0x9bc3b8844d0ab6 0x156e02d87a10bbe 0x105c2b8c5250761) (w 0x1ccc2f58497097a 0x177c2ad873d0f8e 0x16e02d87a10bfa 0xa6a2adc5511a45)) (q (w 0x2c3c59345fd82d6 0x223c15046bb9b72 0x1e362d88d4e8e0f 0x33f2410c05b1099) (w 0x2c5c16e872d0336 0x2e1c1018a690b06 0xbc403288b901d6 0x2084187882f0f2e))))) (q (q (q (q (w 0x1d943da826f0ff2 0x347a44bc05b0f9a 0x233603f822d00fa 0x3060608483085d) (w 0x1a1c1b2841b13c5 0x173c2ab86a5190a 0xe442d884990f1a 0x9bc3fc8311062e)) (q (w 0x226c2d286aa8907 0x3dc0f084390b9e 0x9f419d80f90f26 0x16c427688970fc6) (w 0x120c13787f90722 0x1ffc3e687b51042 0x20e207cc05b107e 0x20fc24180f90bd6))) (q (q (w 0x20843da87cd0ffe 0xccc64340f980b6 0x160c58b82db0e5a 0x2e1c101832b14d2) (w 0xbc403288b901d6 0x1fe4417826f0f2e 0x1f343da882101f2 0x26d414e41e180b6)) (q (w 0x19a433588811186 0x7843b2448386a2 0x34342e741e180b6 0x20fc2d881e10932) (w 0x9bc1c887f90ffe 0x1f343da882101f2 0x30418641e180b6 0x1fda186c28d1266)))) (q (q (q (w 0x17c0ec46ab86c6 0xcec447829c8f1b 0x1bac6c7488f84fa 0x1c1c1a8816b0cde) (w 0x33ac6b246eb84de 0xeac375884102d6 0x10e41b286490162 0x153c2f584991a1a)) (q (w 0x223c3f181e11072 0x1fe4410839101f2 0x1f343ff883f0b62 0x2c602d87b504de) (w 0x3e602d87cd01a2 0x304c10985c11199 0x78626485831afa 0x244046825d0365))) (q (q (w 0x6ce12581e28123 0x219a0f1c2870e61 0x362c59f46eb88da 0x1cc66c589308e0f) (w 0x311a3fcc3571ab9 0x14744c948218a3a 0x156e28f855a90cf 0x8ea048c2550121)) (q (w 0x1064709423b8356 0x96619f825884ab 0x36aa44bca1912a9 0xca445a489b800e) (w 0x2f4c0018b70919b 0x172c2c4844909c2 0x38415b82b10b06 0x1e0c3c344e18652))))))))) (q (q (q (q (q (q (q (q (w 0x1e1e4958a688f07 0x2ef248ec1671b81 0xa1c35f8933838e 0x1da417288cd1282) (w 0x19462748cd80b6 0x10e4354861512ab 0x26d63f387591327 0x28044e1c19b129d)) (q (w 0x21944dc8bc50706 0x26d44aa860b0c22 0x233646687b90fce 0x39c6dc80b305b5) (w 0x25dc4cc82b1031a 0x2e8a4dac28705ca 0x2ec4543869f03a2 0xe2441987591426))) (q (q (w 0x245460989b483a3 0x21142ef80eb14fa 0x744172879f00ca 0x16c218883d0f72) (w 0x2cc43f341d1919a 0x284a534c83d0f72 0x7445344a83957a 0x6346dc41d1919a)) (q (w 0x29a61948808919b 0x39c101800b0e1d 0xb944cc82b11672 0x13742e6470f850e) (w 0x191a55ec32912ee 0x2a7c5c6464788ee 0x2c1c1fd4a9f8a9e 0x18544bd88810d0e)))) (q (q (q (w 0x1a7c3528357089e 0x284c3e98a870d52 0x1d7c1abc06506d2 0x2814172850d14d2) (w 0xb9417c43fb8bbe 0x33f434547d3899a 0xb741d9819b150f 0x3ac07780f31bb2)) (q (w 0xe242f588450932 0x9bc12a88130fa6 0x28141fd8515157a 0x177c03282e5050e) (w 0x1f4e201850287f7 0x2c1e2548561097a 0x304c2e6853f1b0a 0x13243ba8329153a))) (q (q (w 0x177c2868755161f 0x17ac6518844962f 0x1f6c58b87dd0712 0x4243ef825506ae) (w 0x20d21fdc06507f6 0xe0c3fc882b1402 0x2acc5e2819b0872 0x21a44328a130586)) (q (w 0x183430584991132 0x3d44aa8b311172 0xfee03283fb0676 0xb64075819b152d) (w 0xc9c48a8db914fa 0x2acc6a18dd8908b 0x1bcc330897b10ca 0x36746ec4a978dfe))))) (q (q (q (q (w 0x18b443488651566 0x2a5c5be83ab03b6 0x138c273852d02d2 0x15ca54bc26f06c6) (w 0x29a43a84b1787b2 0xb942ef85970a1a 0xb62598c3fb0f46 0x1c3c0cd83271b72)) (q (w 0x10c43d68a691506 0x1ebc14382e50eda 0x21144da470f8bbe 0x177c2cb870f157a) (w 0xb941438b310f5e 0xfec3b684310f46 0x14fc20e8d908e1f 0xca454e85cd097a))) (q (q (w 0x125c39a8751108b 0x3d450987930f5a 0x13b419d87a51196 0x232e1fd870f0bbe) (w 0x1d4446c859d0d4d 0x1ebc387833b01ea 0x16c0e883fb1196 0x34e06987d083a3)) (q (w 0x1a521fdc7c90101 0xd2433085230a42 0xcec13e83fd199e 0xd2607a82b90212) (w 0x32a1fec7df0195 0x14841224695908e 0x3454122c0cb0a3a 0x74406983fd0bbe)))) (q (q (q (w 0x1cec257815281a7 0x1414460805304b6 0x6e40438e051402 0x22543ef43fd8992) (w 0x144c12246a78196 0x1a9c1a483fa8e1f 0x37621a4c70f0b62 0xd2406946a78932)) (q (w 0x177c0d440d383a2 0x34e0e880d3048a 0xb820e8c1bd17bd 0x128c5bd42458b06) (w 0x20fc00d80b08693 0x103466640b181a6 0x2041ab87b48e1f 0x21340588293107e))) (q (q (w 0x29cc4b4435781a6 0x51425c48959b72 0xdf40e383e305c2 0x63406e84e91002) (w 0x84c4428139026e 0x304c2d585c103c2 0x3ac2648d7d0f0e 0x1e5c2f588b91072)) (q (w 0x1134239884d050e 0x36dc3da80650862 0x20bc3f187650652 0x78606980b106ae) (w 0x31043c3808702a1 0x107c38485a90242 0x78424b84b9083a 0x20bc23987650e8e)))))) (q (q (q (q (q (w 0x1e5c218844d06ae 0x338c06987e30162 0x6c3da40b181a6 0x19424c8cc083c3) (w 0x1ffc41f85b10162 0x34c426826f0722 0x2c6069883f03c2 0x2902069c6f10abd)) (q (w 0x18bc31688811186 0xd5e2d288b083c3 0x3d45d6857b137d 0x1bf444b84348abf) (w 0x278c341895b1132 0x1bc654b8a2b0836 0x2fec4ca8d2b1b2d 0x1fae19087ea9197))) (q (q (w 0xb4e414836905a5 0x66c1698dfb1209 0x84c6dc8b6305b2 0x24c43f5899d01d6) (w 0x31417282871bea 0x16c14985df0162 0xca43f78b0485a7 0xb4c3aa47eb8bbe)) (q (w 0x2c4062805b0fd6 0x17e02f86bc85a7 0x12641df841b0d45 0x95402f87931ba6) (w 0x1943b1875f06d2 0xae408485b101ea 0x1d4406287eb0676 0xb4c3b480c50fd6)))) (q (q (q (w 0x16c05880c50fd6 0x153c58787dc80bf 0x76c4bd86ff0ade 0x1f9c3d1806504de) (w 0x5a4172852d09ba 0x2c142c182b10b9a 0xb4e2ef88d90652 0x9bc5d9862d03b5)) (q (w 0x3ac03282f90712 0xb944c1893102d2 0xb4c3a787510eaa 0xb4e26685df018a) (w 0x3c0098b5516ad 0xbe615c85df160e 0x1a8e0d283890abd 0x2da416146bd907a))) (q (q (w 0x1fbe20e84bc8fd7 0x1b143c98745092e 0xcec03287eb034a 0x2a7407a82f90d7a) (w 0x177c46c85810afe 0x1cd424b884485f3 0xbe43dc833b0f26 0x14fc26e8c1301ea)) (q (w 0x17340b081690322 0xbe62ef8329160a 0x1bc23f5c1a514dd 0x9bc3c982550932) (w 0x1fac3b084c90a1a 0x16c407a876300ca 0x1d4419d82b90212 0x31416982f90ed2))))) (q (q (q (q (w 0x16e02f805b0162 0x1e3c09c88dd0b95 0x2c4062805f8652 0xb4e02d876501f2) (w 0x12f217cce190609 0x125c2f546f18692 0x35f40a988390fd7 0x1e5c1438df71b72)) (q (w 0xcec07a8b1e908b 0x21a442287e305de 0x84c0ed808d0c5a 0x47408f80651002) (w 0x5a40c68191026a 0x3143b2832915d6 0x213416987970162 0x3e402d87b504de))) (q (q (w 0x236692887080b7 0x2c406883fb00b5 0xda45a186e08163 0x147c41a882b189a) (w 0x177c0d484cb0196 0x2c602d80b105d2 0x24ac51f878f164d 0x99c32140f98f2e)) (q (w 0x15844e441a984da 0x20fc00d805a85a7 0x128c25d401b8162 0x245455c821280b7) (w 0x132e2bf85c88163 0x5c4461885d0c61 0xa840bb87048c63 0x230c63b48459aaa)))) (q (q (q (w 0x76c318862e91b3 0x205446ec5df00ca 0x9bc516890582e2 0x377c64249318036) (w 0xd2c4dac5d9132b 0xa84298857904fe 0x23644408d65053e 0x76c317862d1186)) (q (w 0x20fc3ff884d00ca 0x24c613781711262 0x24c44178a2d1019 0x28b43d449318036) (w 0x28b43e04a2b8f6a 0x6c51589310f9a 0x28fe3178d1a9263 0x23760b8826f11b9))) (q (q (w 0x1e6460e805b1621 0x203423885df0982 0x290628c801b11ba 0x1e6460e805b1b21) (w 0x1ea423885df0982 0x16e00d8a410f6a 0x130425d8c1d10f1 0x1f04520c4710bbe)) (q (w 0x6c498805b0f9a 0x24c62d4871680b7 0x2cea537c2eb11d1 0x1a843ad4a738706) (w 0x13243eb8c8d0bbe 0x113451686a18a1a 0x2a0e02d850d0036 0x1e1c20d859d1329))))))) (q (q (q (q (q (q (w 0x2e1c2278203076a 0xc441a580eb03c2 0x256c6b282a10226 0x18d446188810c26) (w 0x1940ed862f0c5a 0x16245b141e184de 0xdec06f84491ba2 0x113e3cb8b871bee)) (q (w 0x1c244cac41d0971 0x4e41ba84410692 0xcac03c8ad509d2 0x7840b4844f0a82) (w 0x13243a38765109a 0x20543cb87ff107e 0x2a0c17887e30036 0x143451541e180b6))) (q (q (w 0x16c00d81e10f6a 0x1f042868a2c83c3 0x16c00d81e10f9a 0x78606c8bd880b7) (w 0x273c220c0330895 0x58c16e4a8386f6 0x70c1094a9782ca 0x2af654b8b869573)) (q (w 0x2b5603a80df0271 0x48409d8c8b0141 0x12a404481528277 0x14fc1ba84e8960f) (w 0x2c7e1268212961f 0x2892293c5df0a4d 0x160c282870b1afa 0x2cc60de85c90996)))) (q (q (q (w 0x15fc264841f0e2d 0x2d8259cc1d1097a 0x2cee495807b04e2 0x2ce41a4841f0eca) (w 0x142a598cb310e8e 0x1c2425e8b6b0806 0x9146be8db90a8a 0x132c2e685830b52)) (q (w 0x377a2a2c7970b92 0x35fc1a44b399146 0x17242a285830b56 0x107c1a445458f2e) (w 0x2cc259fc89503da 0x314a598c5270f2e 0x37c3b24b43837a 0x132438b83770892))) (q (q (w 0x37dc5a1857f0b0a 0x20542268b310202 0x1e52598c01b0a4e 0x1d942a28df701be) (w 0x15b22a2c01b102a 0x2cfc46a4b698836 0x235604383450f2e 0x37dc03a8069013d)) (q (w 0xcac138808711aa 0x15143a387651256 0x1e5c0de8b310a1e 0x24745a145458a4e) (w 0x24760de800301be 0x12cc2c3873b193d 0x36e444a82e1160e 0x24744008ad300ce))))) (q (q (q (q (w 0x1d943cb81bd13ca 0x149c3a38815089a 0x2724284491d8036 0x12d41e0873b0aca) (w 0x13242e58bd10a92 0x3124034857f0b0a 0x24740808df71686 0x20540de844d0e8e)) (q (w 0x1d92598c01b0a4e 0x2f4425a873b1256 0x37dc5a180690b0a 0x2cc43a3891d0202) (w 0x149c40a8797089a 0x12cc0f6491d8036 0x2b4c0418b87112a 0x9120f6c8010e8e))) (q (q (w 0x4e42e5807d1b72 0x27940f680df0f1e 0x20543cb81bd0eca 0x7b600d85270a1e) (w 0x4e42e5803118cd 0x1d944f2c0df0f1e 0x143c40a81ed1bee 0x23520f6c01b0a4e)) (q (w 0x1d943cb892b0656 0x7b629381ed0e8e 0x1a43b280df1135 0x24743a381ed1bee) (w 0x151400d8527102a 0x15162888a2c83db 0x6c0f687e30fae 0x6244e7405b80b6)))) (q (q (q (w 0xd7438541ed8992 0x6045e5489b86c2 0x3ec44d82cd1b72 0x4ac22441818202) (w 0x9744e2814b07d2 0x16244378cb30e16 0x24ac6dc8d7d0b0e 0x4ea46ac1bd0656)) (q (w 0xa0414e413b80ea 0xd9c20d8662923b 0x169423e46638a62 0xefc2988b6888fb) (w 0xf8c1bf4b319906 0xa046ef8bb8967f 0xa8414f834b0af2 0x170419989ac96d3))) (q (q (w 0x304c109892b06a2 0x116413d829504da 0x5a46f6817b09ca 0x7342f18b690c3a) (w 0x5ee26484ef099a 0x321424a811708f9 0x106c30c868d0c92 0x14b431b85751b2e)) (q (w 0xc5c188834f0b96 0x45e00d85b1061e 0xa7214ac6170235 0x2194229447d84fe) (w 0x185e06c86ce892b 0x2c9c08f8c210a91 0x152613982710426 0x200430ec0d913ad)))))) (q (q (q (q (q (w 0x27942a481ef037e 0xa7414f830f02d2 0x1e5c17687470eca 0x5ea346c5110a1e) (w 0x6fc2a488010156 0x5a456a81f503f2 0x20fc14e829f061e 0x1d1c3b28a2d0f2e)) (q (w 0x1cb43468a2d05da 0x21a433088c30cd2 0xae40848c010cb2 0x3d4089805904fa) (w 0x107460c417b80b6 0x321425e83d303f3 0x16a44508ddf092e 0xc4410e87110b3a))) (q (q (w 0x42414e829f061e 0x6c408827d0572 0x230c396833b0bbe 0x1cfc60086590cc2) (w 0x174031817b102a 0x16c00d80f50226 0x182c4348c0082f7 0x5ee02d80f502f6)) (q (w 0x20622a4c5111099 0x6c2a4884d145a 0x15143e0417b82f6 0x5ee00d817b0f9a) (w 0x1ed432f861312a9 0x1524600884c8a93 0x2414406454981ea 0x165c3d4850d04de)))) (q (q (q (w 0xbac2a485df11d2 0x6c0bd805b0572 0x1f3415c8a6e8a93 0x5ec2a4801b0f82) (w 0x1444175405b80b6 0x1084645837e82f7 0x389a2a4c3e30806 0x142a346c57f0b3a)) (q (w 0x15240ac8b3d080e 0x1e5425e832b07c6 0x15fc2c085a90892 0x12f43ca890d0646) (w 0x241600789c88a93 0x26b63aa8cc31bc5 0x143c0f68df711a9 0x74246ac7e30f2e))) (q (q (w 0x132461b8b4300a6 0x103448241d18a1e 0x5641ba85070a0a 0x16042d585a90892) (w 0x37da482c50f0992 0x1e5c1a486bb06ee 0x170c22487e30b06 0x1f8a35dc32b0b02)) (q (w 0x4cc2c4814505c2 0xfa41f684491782 0x56435d85c50e2e 0x15243ca832b0646) (w 0x13343b28323818a 0xc8e191875e8a93 0x32a44d689050b91 0x172235dc50f0992))))) (q (q (q (q (w 0x1324654890511aa 0x152419186bb0a1e 0xc8e226805b018a 0x24ac486858316c5) (w 0x1f8c3cb8795097a 0x304c101844e8a93 0x1524227c7e30f2e 0x16c24b80c50eca)) (q (w 0x22bc14d46bb85e2 0x1e5407c830f0386 0x230c44085490952 0x5c40ed862f0c5a) (w 0x1ed4417806504de 0x3e63b280c50fc6 0xf44007801306b5 0x3e22a4c37b06ea))) (q (q (w 0xbc435d8765089e 0x6c40a832300b6 0x12d44ef83b681f3 0xd9c6a44323882e) (w 0x319a1b3c3b7076a 0x4e403f85cb06fe 0x24ac6e889e50f1e 0x1aee07d889a889f)) (q (w 0x5446fb81211ae5 0x1e5c0438271112a 0x112a3c7c3450406 0x12c41a480a507d6) (w 0x21c138878f0966 0x1e5c062844f0e8e 0x1524225478f8eca 0x2d0c1cd84b10946)))) (q (q (q (w 0x13242878c3703a2 0x1f8c062844d0f1e 0x141a0e8c0f900b6 0x21bc08082d385a6) (w 0x70c5b18a8b0b0e 0x71c08080568f1f 0xd6c036839b011e 0x112403e80790a92)) (q (w 0x16042d481390c3a 0x1f63c3892b1ba2 0x404224837b06b5 0x2d8c5458589051e) (w 0x1e3c227407d80fa 0x113a03ec07d0a32 0x112c2c4854916c6 0x12c425484a3088a))) (q (q (w 0x1e5c062844d00fa 0x74417887e30eca 0xd9a03ec05b01f2 0x1f440a40f98222) (w 0x248a03ec7cd0036 0x1e3e2d481d1884a 0x169c17d861b0231 0x106c64283bf0622)) (q (w 0x113c1b38dc9046e 0x1d943cb883f105e 0x1264461801b102a 0x348422c41198936) (w 0x13bc3468dd1022e 0x42408c84c90a1e 0x1e5c41f827d0572 0x1a1c32c88c30cb6)))))))) (q (q (q (q (q (w 0x1cb424d865d0df2 0x1d1c3b28c010cc2 0x1cec02c833b01ea 0x6e424b878f18ae) (w 0x6c40a87471b66 0x24dc22987970eca 0x45e07a8c010cbe 0x4440e981a317b9)) (q (w 0x19745a889b90532 0x20fc3da8c0104de 0x42407a80c5022e 0x45e06380cd0572) (w 0x46600c81a30001 0x16c17681170f99 0x55a03ec07d0572 0x1f208bc17102d6))) (q (q (w 0x149c3eb41578a8a 0x55e03e801b02ae 0x177c2388c0d0e45 0x16c14cc0c503a7) (w 0x25741b342ed80fa 0x12f40b8841703b6 0x125c24c86a1101a 0x177c40887e9089a)) (q (w 0xe44229801b0f52 0x6c3d4826f00ca 0xd9e43280cd018e 0x1a840ed81711019) (w 0x19408583670c5a 0x6c3d4826f089a 0x55c02d807d05da 0xff4346890c82af)))) (q (q (q (w 0x125c6d984bd0372 0x1cfc49b872d08a6 0xcec600865f0cc2 0x3d422685110b2a) (w 0xd9e00d85df0f02 0x14344dc88cb1019 0x9bc2cb865d16a2 0xae408482eb1802)) (q (w 0x177c1b387a91022 0x31c066807d018a 0x16c3ad815701ea 0x1f020abc2ed0036) (w 0x31403e801b03a6 0x213403ec15700b6 0x42413e811682af 0x49400941178572))) (q (q (w 0x16c14c815685db 0x16e03e801b1032 0x114a03ec02b0141 0x292c22841578932) (w 0xd9e13787348533 0x28214cc2990bb5 0xdfc22143fd8106 0x76c47d82a0889f)) (q (w 0x149e2968a1a88b3 0x110a2a2c4250889 0x39422445db884a 0x4c004800f06be) (w 0x39629f854907a2 0x113a350c5810885 0xe6c285444f97a2 0x333a3c7c561038a))))) (q (q (q (q (w 0x272c4aa479593fa 0x22be2c0844e9137 0x17342e48b710d41 0x346a465c2a901c6) (w 0x307445748d584de 0x11c443e48fb921a 0x16a455185da90fb 0x172426d86a0920b)) (q (w 0x39460d44db8b9a 0xf441af495d8a92 0x160461a800f135b 0x257422181e113ba) (w 0x136c516495d8a92 0xe244b544db88e2 0x275e11382749397 0x1dc2350c6a10b91))) (q (q (w 0x2d9c09c49df968a 0xe3c44549e595c6 0x38458a49fd8aa2 0x178e2f186769437) (w 0xd7a33bc1b305c1 0x153c6414a4b801e 0x3de07b8d2894df 0xed41d6801d06e5)) (q (w 0x2a8e2bf850a803b 0x2c5606680c70be1 0x138a4c2c0fb1309 0xd7a593c3e507c6) (w 0x4041704b438202 0x2cae0318b2a968b 0x27fe1c48b4b13fd 0x2d9e07983931765)))) (q (q (q (w 0x153c46f88811a11 0x99c58b863696d3 0x125c44a41fb83f6 0x140c4ec850496e3) (w 0x294021899a93b3 0x71c5a240438152 0x6441bd84e8968b 0x2dee2f587b896e7)) (q (w 0x1b7e44686df03b5 0x18b446f8acb1099 0x20bc0b8826f03b6 0x28ac61880650712) (w 0x19436f4a2b8036 0x213436fc26f02e2 0x28ac2ef882f0f6a 0x14545164a2b8a2a))) (q (w 0x28ae5158839170f 0x28ae5158a410f99 0x290651587830ec9 0x23a45d1c8cb0e45) (w 0x28ae5158a4108e2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,25389877416323669033009156),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,824244503850303620),(12,1333091880732368901),(13,16979255381),(14,99143871148965503710101574),(18,936845489248256133),(33,7674638260567641563276),(45,139103724535895),(47,9335079421529151479956),(54,11275468937),(55,11879645328),(62,7674732823513889079429),(64,761166616981053492),(70,115465624213971494951698470),(72,1040455773099253903),(73,986372990856986758),(86,4686036001304925888565),(87,155037179535383),(88,9445872475962495828130),(95,100067639189659),(96,117661972979867),(101,92915846799445),(105,311994441502579288907440308268),(114,626469297182805273467113865372),(123,14647106643980540108804),(124,446468079719961639672241948649217136410628),(132,1491011),(134,572025879065829463),(139,421967749017621098016838501415330152333316),(140,49183139729873303872123949227830321170),(146,1126021967331434643),(157,5792975780109901430917),(171,1540300897656692758),(172,1040433780048076967),(173,886432171481282684979665190950),(174,1337602078235050020),(175,76170665509898944110633115),(188,10773132750418941878276),(189,9187528014426543669428),(190,10773389486384832880644),(192,574474000741979680196495859848),(197,828761848849604741),(201,810742502202318980),(202,1026915284316102788),(203,1026919682362613892),(204,1026919682631049348),(212,224857241894961),(215,262460819745340580137078677510),(216,10847144907794660253702),(217,126455716831369),(218,10847144912193109417990),(228,819750800968704134),(229,1035923583082487942),(231,108202919603131817482592293),(232,1126021967331893405),(233,1139547610426286228),(240,118761551274131),(241,959367338091946117),(246,8560329707623531487365),(252,8043735294171023548500),(253,7464241208394552344761579363385391),(256,1580821747216007212),(260,1396220893684228149),(263,572025879065829446),(265,102266259734690),(273,130870204740245898366582796),(285,13209264929289064030255),(286,1612349146651181143),(287,68726255485013),(288,1396146124410445839),(290,1130507972356915350),(291,1612345298024652847),(292,1819512527802261548),(295,7674620246167789863048),(298,69824827482120),(300,572017632392732727),(305,1819512527466668073),(308,1333121018059104264),(315,118761551470739),(316,14021128846212858519629),(328,837769598330101906),(330,216060075130907),(331,2576140874392338483305826174320684),(332,7748727289405614060789395989651518),(338,837771247731761301),(354,115463853326540416083222550),(361,591805464999363113123002499206),(369,101717107875892),(374,9224371949235441213587),(380,999899184713875598),(381,126035017979635242799349786),(384,69825901232195),(386,999899184512549006),(388,1153043564894740625),(389,124258908332187),(390,619038331847659695132846284983),(401,12102221654569715400712),(406,30528513198035831756193812),(420,16644825292),(425,80273342496835),(427,2576170584952838601561957374214188),(429,887298196832829572),(430,896305396087570564),(431,950348591616016516),(432,124804368744580),(435,11275468849),(441,11953940565911115702276),(446,116561924366468),(447,125358017388676),(448,125358554259588),(456,69824827482160),(458,12027736550504854511622),(463,126458200178887),(464,75264413966151874183225470),(465,126457663250566),(467,486444291670638677),(471,2695489),(472,202317522141225),(476,86321596039229),(477,1121523315305283753),(478,4058770140507771895876),(479,15053020595190753755202),(481,923326993851793540),(483,1071983720075411495),(484,932334193106534532),(486,881501563282706316697627066372),(487,986377388634980484),(488,119860593524899),(492,307042076661112990063823175724),(496,126941195970631135958433804),(506,180326282944580),(507,202317387915312),(509,810740847498403892),(510,936828446482432135),(512,227057674674255),(535,981902380739747986),(541,68726255427637),(544,972894630655074437),(551,1026939476592181452),(556,18135842865286575351300104),(559,14966907031),(574,1387141674538803220),(577,38386863039906499495591956),(583,32039965719555534293139522),(584,589329584920792282746161872918),(585,4058747614810637525014),(586,227055460081686),(607,1121518367436087446),(611,222108194734179),(613,140754468757692),(615,60150848751903525773131908),(618,1400667318572720150),(621,9445872513349582495932),(624,1139527816062607517),(631,9335097462319832473769),(640,3800484190580992409622),(653,4686022490507923087430),(658,202865264607273),(659,1031448570488528965),(660,1121523313090568342),(661,14056914439506230026281),(669,1711436586065633325),(670,13429788191944442740780),(674,120411020501140),(675,138554371768492),(676,1031444175731146949),(677,138554371571884),(684,1076487318427582614),(685,33551491928950896100589612),(687,463918595073040422),(689,16040902830),(690,16040706222),(696,60478508810281),(702,1711436585126035509),(727,138555311210682),(734,37783433323425291303231529),(739,229254953082900),(743,841836707325581754763187863572),(744,155037515333659),(746,1950128461331210262),(749,120411020501188),(750,572025877991907383),(753,1463706163987136516),(754,1616862093603823717),(755,1769950938648330244),(756,1787965337157812228),(757,69825901346903),(758,15237235799160585879571),(759,1823994134176776196),(760,1842008532686258180),(761,7748447747163028619411),(762,15385147558008749203476),(763,4612235508165166727188),(764,14094753694022032130095),(765,4612100396326377136148),(766,11363464594523139973161),(767,1860056471401062438),(769,1751958533056086060),(770,2150187974379703077300932383662086),(771,1026918033095172228),(772,3318037),(775,3449113),(777,3514649),(778,3547417),(779,64381941429492603098791988),(780,3318043),(781,3350811),(782,117110606110867),(783,1319612968828518444),(785,3350821),(787,3252519),(788,1612349146650951731),(789,3350823),(792,126039962567257065372590100),(793,8560320698774472663204),(795,202318663221295),(796,128452426897000134244352014),(797,124826092160020613624643610),(798,1783483730447679532),(799,14352044320389790793794),(800,1819512527466643500),(801,1842030525603495980),(802,14499618272979467206722),(803,37480611545690227966836802),(804,14942340130748496445506),(806,1044961022799618212),(807,3121461),(810,1121523864994226360),(811,2548009),(813,3449143),(816,3547447),(817,1932099771653791756),(818,15237560095721850101786),(819,218259904036963),(825,3547457),(826,3252549),(827,69520245214845787398389897),(828,591805464999363113123472277638),(834,3023177),(835,3481929),(836,2941257),(838,115461677083684206663426110),(839,16913375373),(840,14610298737421724516418),(841,229256362475570),(842,92917188976725),(843,229254953082933),(844,80273342496875),(845,756685010740740136),(846,1026900988382969956),(848,9445872495206566756540),(849,56630687752233),(851,2576128491667288976624701799546886),(853,229261395533844),(855,3449175),(857,2576128491667288936085707345502254),(859,954843394345042004),(860,1134987379439861884),(861,574474000446768720773330813060),(862,1035897189366685737),(863,80273342496894),(864,202317387923517),(866,1035947774888738918),(867,963850593599782998),(869,819735405523927094),(870,1035908187637710950),(871,810728206269186100),(872,80274013601924),(874,118761685901511),(875,3449189),(876,3481957),(879,4685936921015021379625),(881,3449191),(882,3481959),(885,9187514498681872752846),(887,8523251547150365327510),(888,140754133057740),(892,3481969),(893,138554371514557),(896,262470492369526738817313333252),(897,13134568224770857803817),(898,51177427936563469212387987540404125700),(899,6789217066326523355284),(900,136354073264332),(901,8560329705973257527465),(902,17181638751),(903,131406002446487),(904,139105000169660),(906,209464347951152),(907,1153060609606844620),(912,3137893),(913,9445872501803837989012),(920,828762948898046100),(921,1035926876180766772),(925,936844941103079560),(926,1035926878865449012),(934,7932928714643804070023),(940,125352781979717),(949,1121500773102297223),(951,15053034108739421585474),(953,1878069770868924493),(955,999917878962176135),(956,968391030020956309),(958,98966516506685),(959,262470492037476332793191866414),(961,1153060607123431581),(963,76473782494087081736028317),(965,4612077878327904739348),(966,1333091880732508167),(967,1040455772629491847),(969,4685896380920115945494),(970,26296424243129542303432724),(972,17181638863),(974,1477228511097069575),(979,229253879201845),(985,14430150864),(991,860283745827127432),(997,1531292599561445461),(1001,8781695141208057848015),(1002,846777897163571333),(1008,117110270566547),(1013,122604070166615),(1015,140752388219025),(1017,68915708522567426263720084),(1019,229253879201812),(1020,32039855025580842439712786),(1021,1261054626384470024),(1022,4612235513111425548336),(1024,136349240836228),(1026,2150190453584585897409895756611588),(1028,77380587534761645697310888),(1033,126451018555440),(1040,37782953658532082238308398),(1046,17181638871),(1051,210015244632123),(1056,1819524075560099884),(1058,6247244631740855176926266120110086),(1060,1657394487230062640),(1064,188023401332823),(1065,855785096552554646),(1066,262470492295739762522475110406),(1067,1720444885033271358),(1068,779213455781691539),(1069,62871780360216891752513671),(1070,3416421),(1071,3023205),(1072,1387155418501308469),(1073,1387155418501275701),(1074,3383639),(1075,32946955232168386186657838),(1076,3383607),(1077,3416445),(1078,69825901322327),(1079,1071984270166614182),(1080,1720444884832018494),(1081,2810137),(1082,1860056471401062422),(1083,1787965339640979460),(1084,122609238179892),(1085,162730942472230),(1086,9445872513349582495892),(1087,1396149973036736534),(1088,3383679),(1089,3137917),(1090,846776246285262988),(1091,3121521),(1092,4686036004056188289104),(1093,1612349146651205702),(1094,1612358492500041815),(1095,4685743240939995267092),(1096,12950091770787864870978),(1097,188571948974100),(1098,67102135271651103778979985),(1099,13577362136837067915312),(1100,3416405),(1101,26296165957184563393626132),(1102,3449173),(1103,136903627784342),(1104,1720444884831944759),(1105,3137857),(1106,4686036001307274739750),(1107,4686036001305194381350),(1108,1771072098453525004296),(1109,210563859578960),(1110,3984951637365066612804),(1111,1130528865292820684),(1112,262470492037476332793191841836),(1113,8781695141208258961583),(1114,846777897163399315),(1115,4686036005155565453360),(1116,423386195205193736),(1117,1153060607324954812),(1118,14430150804),(1119,1153060609606459549),(1120,1044962122310688903),(1121,3416373),(1122,1535760461839237140),(1123,1121523316176773159),(1124,76473782579680766376657084),(1125,633901773084893518285124313237),(1126,8449469073905264402594),(1127,537330359618613449152261136518),(1128,8781695141206178586793),(1129,9334881264245931221140),(1130,19864559652),(1131,3514709),(1132,15385071001762416369684),(1133,1153058409375244457),(1134,9335173953133142679572),(1135,3383655),(1136,1396214294936739878),(1137,950360688727212182),(1138,1139532766213980314),(1139,4686036005155095838768),(1140,139104932765880),(1141,3121509),(1142,1391681012522254396),(1143,37783433282875301464145940),(1144,138555311251631),(1145,3121463),(1146,1396185707164614678),(1147,1396185707164614694),(1148,68725651447861),(1149,9445872501803837989073),(1150,76169374120719644240347284),(1151,139104060145843),(1152,1017933926738911410),(1153,1400688211777126460),(1154,77380587557302186171629781),(1155,153937466523655),(1156,3449161),(1157,1400689311288770615),(1158,1153060609606844625),(1159,76170886956420412948971652),(1160,9298203974172413624516),(1161,76171071437359852419358856),(1162,1139514621721690274),(1163,3449129),(1164,1387141674270367780),(1165,11990861078954968186946),(1166,1387141674135879699),(1167,1031424932129874068),(1168,2793801),(1169,1126021967331868829),(1170,9335097462319832735908),(1171,108210298332287599078989862),(1172,1396149973036736550),(1173,1139514621251829917),(1174,414377900331532296),(1175,229254349103172),(1176,1153060608130375884),(1177,1040432681274720391),(1178,3121495),(1179,3514711),(1180,14020088513050339352625),(1181,2810165),(1182,572025879065452585),(1183,9187302802008508219542),(1184,9334881264245931221125),(1185,1396185707164639270),(1186,1139534965237235890),(1187,1387177408264028180),(1188,5071174386037333283627667668836502),(1189,1153058409375523029),(1190,1135011022027194523),(1191,19864559654),(1192,162730472685576),(1193,169876023050248),(1194,1261055728110870548),(1195,208915598884909),(1196,1711436586065240109),(1197,3514697),(1198,633901773121796015282944852148),(1199,572025876649533493),(1200,120411020517526),(1201,180325276237865),(1202,186923755470933),(1203,851279296895164548),(1204,67102135280663800927461526),(1205,180324605132841),(1206,1026919676791791668),(1207,1026920776303419446),(1208,1878069772278210637),(1209,1130522268155822230),(1210,819754093932625941),(1211,846777897297813668),(1212,4686036001304657494064),(1213,3547433),(1214,981897982156111924),(1215,3547445),(1216,8449437548707872874653),(1217,1121496924677243028),(1218,100615448461438),(1219,6641584539998488272936),(1220,114861087508179586625601596),(1221,851279847053607069),(1222,1477236208819634246),(1223,626467786025566774630070681732),(1224,8560329705973257265287),(1225,3210116312180875141140),(1226,122060287893649),(1227,2924841),(1228,1121499673590669445),(1229,92370050818182),(1230,828761849185280148),(1231,1860056472005361702),(1232,2695449),(1233,98966516178965),(1234,180875367579668),(1235,180875501813815),(1236,1121518367436087431),(1237,1121499673590669476),(1238,65894242622850078675615876),(1239,1121500773102297238),(1240,9335097462319832473764),(1241,1661896990164557884),(1242,63473212966838806023228981863002882092),(1243,2793753),(1244,3481897),(1245,8560329707621518287023),(1246,154487222747158),(1247,3210048751039303434262),(1248,1720444884832018526),(1249,19865591849),(1250,918843738142515350),(1251,72240180694484919283490952),(1252,117661570228358),(1253,1477237308465381417),(1254,118761551708181),(1255,8560320698775009263749),(1256,93394205601241853764010037),(1257,138004615635100),(1258,1711436586065690677),(1259,103915728519336),(1260,8781695141208057888974),(1261,7674638263315883761806),(1262,1031443076219117701),(1263,103366442377268),(1264,1126024165952250003),(1265,180325276221481),(1266,68916630877785510250782868),(1267,828762948695810071),(1268,1044962122512515238),(1269,1711436586065633340),(1270,120409140994196),(1271,122055791108238),(1272,1711436586065633372),(1273,122060220833975),(1274,113260906021007),(1275,4686036004056188305456),(1276,1720444885033271351),(1277,140751851282599),(1278,1612345298226176079),(1279,59489889650504704169129987041851916292),(1280,1121523316177813670),(1281,1153058409375260841),(1282,1153058409375260853),(1283,936857034120347781),(1284,4686036000206689370148),(1285,14497276112),(1286,972895731106570438),(1287,120411020517574),(1288,972895730301067411),(1289,186923755413524),(1290,2810153),(1291,15385395272484083482679),(1292,24696938544),(1293,76473708702623680414679197),(1294,124836680703722657956683797),(1295,12544812889799286751252),(1296,896317493198864519),(1297,846777897162416149),(1298,16040648878),(1299,197369250111510),(1300,846771848775704724),(1301,77380587543790837130657879),(1302,139104932921557),(1303,136904768676024),(1304,8781474434586324025489),(1305,4058770141607283261478),(1306,226506777952304),(1307,999903581216817175),(1308,4686036001307274641446),(1309,4058770141607484588068),(1310,115465624213971494951764030),(1311,228701640138788),(1313,140751985631440),(1314,1153040266292756687),(1315,140752186966231),(1316,69825297309751),(1317,65894242622850079749456004),(1318,1040455766186188839),(1319,1121523316177961144),(1320,1400679964164792358),(1321,841876607301413202392781594692),(1322,8523251547150365376687),(1323,936861431831044165),(1324,846777897163235461),(1325,6936759492618826784916),(1326,105014636109975),(1327,1035944471051493460),(1328,4686036004055449993264),(1329,1022420481855627428),(1330,180333128056840),(1331,1022418282630906004),(1332,77380587534759446472622237),(1333,8449626707038779580580),(1334,8523224525002509566087),(1335,1720444883556851799),(1336,1612349146651090982),(1337,180333263233032),(1338,1135011021691650204),(1339,8449437547608159715461),(1340,17613609726801645310645872814238875652),(1341,1076461478293684399),(1342,828762948898250902),(1343,950360688592978068),(1344,1153058409173942441),(1345,8560320698775210991749),(1346,1612349146651205670),(1347,180872884330534),(1348,1657394489109307440),(1349,999900284628361366),(1350,846767450192248965),(1351,1612345298226176038),(1352,139104060145787),(1353,97318457376933),(1354,1711437685778513980),(1355,101167352012950),(1356,792725353370058887),(1357,116558702747783),(1358,1153060607526084765),(1359,4685936917165052977190),(1360,138554371571889),(1361,1130534363857469606),(1362,1720444885033402430),(1363,1130533264211607716),(1364,1135032458745126981),(1365,125355601207437),(1366,131406002446470),(1367,139102919516317),(1368,118209647976595),(1369,1396163717401862163),(1370,170428463505427),(1371,229258174308420),(1372,8523233532201361793186),(1373,999903580948406407),(1374,1040432681274671254),(1375,126457663250575),(1376,13208332681418425950249),(1377,71335183677961894102442152),(1378,972894631594729629),(1379,972894631594729605),(1380,196821105041475),(1381,1612358492500041798),(1382,1477236208819634217),(1383,64381498707634834069553192),(1384,119860593524862),(1385,779215654804922503),(1386,959370085260206213),(1387,3137817),(1388,1603350193599430724),(1389,999919528296767638),(1390,208924121587772),(1391,1711437685778587708),(1392,114857251049340193007632444),(1393,8412674679793524318365),(1394,208915598639163),(1395,136353871487108),(1396,846789071945633084276749123606),(1397,9150431836806961201300),(1398,972895731106496695),(1399,13134568224769045602309),(1400,1139542110049312935),(1401,1396146124343336982),(1402,9335097462319832539309),(1403,1153060606586691772),(1404,8560329705974331129990),(1405,114861087508179586625798212),(1406,1153058408301519029),(1407,886453927976544622506294968343),(1408,63638818702590038332034387890814468102),(1409,1603340847884836932),(1410,9445872479811256221844),(1411,113812205387921),(1412,8560320698774942154901),(1413,55531041890345),(1414,108312969494662),(1415,9335083949870810767524),(1416,1026940575633997924),(1417,1333121018260430853),(1418,1842008535035191302),(1419,61147003097276738521830034948630118444),(1420,968378385771675814),(1421,195720251220053),(1422,1720444884026376251),(1423,860289795288826018),(1424,981902380337037398),(1425,1878070871991222332),(1426,16040845486),(1427,1044961022799651021),(1428,8560329705974935371911),(1429,180326685523973),(1430,1607807609510068232),(1431,1715930838434857028),(1432,67798376576661560823769888034120122434),(1433,999917878961037335),(1434,9261292448533922095272),(1435,188022327394323),(1436,1445725307562082351),(1437,626460531585038723286136234129),(1438,1026940575633998021),(1439,125358352932996),(1440,136903627808916),(1441,7785350246907816067204),(1442,1040435979809603719),(1443,14462706768234515324934),(1444,117110136283270),(1445,188023401275411),(1446,7047480483959836647565),(1447,564557484106178380711255556244),(1448,4685743240939995267094),(1449,7859209291242790887558),(1450,626461136084909589234153734276),(1451,70126220951332925597876358),(1452,1135007721545826428),(1453,69823657410009289765077124),(1454,1720444885033402462),(1455,923341288241266833),(1456,936845491261546636),(1457,1040432681274720431),(1458,950362887616233620),(1459,227056064061447),(1460,1860056472005304382),(1461,16040730798),(1462,15053002578593220976646),(1463,1603350193599430733),(1464,55314702657000102192881759),(1465,8707894651364685815941),(1466,1396172513025081391),(1467,421967749342159459622661963987299036446724),(1468,1612345298024800335),(1469,756661368556019752),(1470,202317387923497),(1471,131407277514886),(1472,981902380739747991),(1473,828762947890700311),(1474,139104932790456),(1475,9335174024063388131496),(1476,227056064118871),(1477,196819494387791),(1478,1720444883556876350),(1479,1044962122512015495),(1480,1049447026616762533),(1481,6198786132583686111272),(1482,68915560935102388437680260),(1483,1139548160047677613),(1484,120410819035284),(1485,1121526065091354820),(1486,824251100920053800),(1487,6678478045741919027240),(1488,9187519006128649724039),(1489,77380587534777040806289589),(1490,69520245219352135872135336),(1491,1153058409308528824),(1492,6936846556150277352341345514569732),(1493,1603350193733673028),(1495,118761551708229),(1496,463926292660912148),(1497,227054990180374),(1498,1035925232349929606),(1499,463918595743858696),(1501,8449437547608159789189),(1503,1603340847884836900),(1504,1004389038701052044),(1505,1531276106215890964),(1506,188022327394359),(1507,1126026915805282482),(1508,1387141674270367764),(1510,4501446939737518915604),(1511,68726255165481),(1512,118761551708293),(1514,1040453574143393927),(1515,15385134050507932082197),(1517,15906668685),(1520,9187523510829668032647),(1521,113812205592726),(1522,4612235516962333753429),(1523,202324166713454),(1524,126457663250599),(1525,999914030134444182),(1526,8523224525002509721750),(1527,30528992813381748808515604),(1528,70126147164364328817426564),(1529,1153057858948612308),(1530,75264155684703895750516887),(1531,175933739221052),(1532,1031442526463230085),(1534,227056064061495),(1535,98967322140813),(1536,1396185707164639254),(1537,197367035363369),(1538,391851655052058632),(1539,14899937361),(1540,1950128461331185702),(1541,1720444884832075831),(1542,1153058409308528856),(1543,1616862088905768998),(1544,837766848812695697),(1545,9445872502350774812829),(1546,14497218767),(1547,1135037410843009172),(1548,981901280825409620),(1551,923324245609709713),(1553,1396185709312139317),(1554,138554371571901),(1555,175926021685289),(1556,16040706225),(1557,886464203846024866999950450725),(1558,3800443658184346230804),(1559,2150170653798250262905154383044652),(1560,140754200363221),(1561,71335183677961894102401192),(1563,1040457421293019305),(1564,1711436585126060123),(1565,9187437916045448609949),(1566,51177306289150289357950901632423313414),(1567,959366236768223379),(1569,227055460081719),(1570,1612345298024587311),(1573,8449626711987856973988),(1574,1612349146651205719),(1576,1603336999258464292),(1578,8560320698774741164228),(1579,136354073288849),(1580,136351858475049),(1581,5213195832101848433809075872383144),(1582,233649442463782),(1583,1121523865061089449),(1584,2535563671855448907461402672087084),(1585,16644710605),(1586,140754133106773),(1587,138003005079700),(1588,188022797295635),(1589,38085074455495893286748226),(1590,567505785891438668),(1591,188023401275414),(1592,6641507992001781465140),(1593,824256600089084054),(1594,14430150852),(1596,76170886956420412948643997),(1597,1711436586065559597),(1598,999917878961823879),(1599,999917878961578119),(1600,127008090284179),(1601,1720444884026613847),(1602,2576128491667288936085707345477676),(1604,209461126332464),(1605,119860794368133),(1607,1121522215793647785),(1608,314468809833471633322033012780),(1609,484580037223544979833145699940831188074540),(1610,252559716987521837668862312452),(1611,12876304794493026664514),(1612,1612345298024448007),(1613,1121523315305275561),(1614,71939646596753318401589398),(1616,8412679160296561352741),(1618,14093884489945752133694),(1619,139104932782264),(1620,9445872504003733766317),(1621,124833028351988749761298454),(1622,999917878961954963),(1623,11363649242107862130708),(1624,8560118009301034123397),(1625,140754468831411),(1626,116558701961237),(1627,130303739011220),(1628,4058747622508896763926),(1629,549710667369995814319500083332),(1630,180877045629008),(1631,8707908163811694452869),(1634,846777347407683748),(1635,8560329705974398263431),(1636,1914099667869425712),(1637,1842020080779714564),(1638,117661570228375),(1639,1396163717401862197),(1640,1071984270166999079),(1641,117661570228361),(1642,10920927384338698674184),(1643,1071984270166999175),(1644,1720444885033345118),(1645,954875284410564765),(1646,1720444885033345086),(1647,4686036001307274756144),(1648,1261054628464869384),(1650,1873557925038669911),(1651,1612349146651090995),(1652,1477237308465479748),(1654,116561924366485),(1655,1657393389731881008),(1656,175930249560109),(1657,202317522141229),(1658,1540282755446136851),(1659,819750800968704151),(1660,815249400095998013),(1661,999908530898452615),(1663,999903582089298055),(1664,14094924830806597222462),(1665,1477236208819552297),(1666,1121515618052923526),(1667,67103352950426848959185046),(1669,1603336999258267693),(1671,999917878962077879),(1672,972894630655205533),(1673,1711436585126027349),(1674,1153058409173934249),(1675,1612380483202375750),(1676,8191322751510926254246),(1677,162730942472228),(1678,7674552679528794226821),(1682,1612356293946564646),(1686,1531274456545263621),(1687,1261055727171174407),(1688,202316515500080),(1689,154488162394132),(1690,123625283092460845251313668),(1691,70126220951324128565051463),(1692,14094852773214035828815),(1695,11438314421428945076231),(1696,591805464999363113123472277637),(1698,1711436585125773371),(1701,208915598762037),(1702,1153057858948612181),(1704,123314344715807602564980802),(1705,846783026873813153361846001668),(1706,1387164214124453908),(1707,186923755413557),(1708,14905446623357811671084),(1709,208915598770235),(1711,17614360255192095367082413534394785831),(1712,8560329705973257527431),(1713,202317387915335),(1714,1387137825308483604),(1715,10920963408737201324040),(1716,1720444882952634415),(1717,1026889989977710633),(1718,7305658333200229924999),(1719,5132024103121443089840328007811204),(1720,5132024103121443089840328007811207),(1722,119688268305299409180672066),(1723,1711436585126035507),(1724,104465954168995),(1725,77380587431177754084917405),(1726,1040432131183337622),(1729,9335178526560819060884),(1730,981897982156128310),(1731,1135026966690889852),(1732,3800484193329906098198),(1736,981897982156013608),(1737,59243416400319521383055493),(1738,1040457421158785193),(1739,1819512527668027438),(1740,1135006070466060309),(1742,188022327271431),(1743,1603338098971279396),(1744,12618608899682665685014),(1745,1026919677798555669),(1747,1603350193599184932),(1750,792729751416569992),(1751,6420241645857810899091),(1753,9334836216703174738065),(1754,14315123785353289572356),(1755,1031427681043259561),(1756,105015642783906),(1761,119860593524892),(1765,9298140912781171499132),(1767,76171477184669074957459511),(1768,9334836222201068494996),(1769,1842018981268070406),(1772,32039855016569794759639046),(1773,1477231810236170308),(1774,138555109916880),(1775,1720444884831682607),(1778,1000371018179327176932072439861),(1780,1657394489108856879),(1784,1860056473280561207),(1785,1612389283255345259),(1787,136351724003460),(1788,129669839200694831606317076),(1790,1400667318572466196),(1793,1121522215793655977),(1794,75264155684703894810968198),(1795,8560329705973324562598),(1796,1044962122310992038),(1800,14942254549157745410052),(1807,1715941285405974590),(1808,70126147164364328347664516),(1809,8560320698774942154884)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753263 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd442eb830f1521 0x14b429986491082 0x15bc641841b0832 0x19cc37987290762) (w 0x223437488df0dca 0x20e4426826f0a9e 0x1ffc41f882f0f6a 0x16a515ca2b0bbe)) (q (w 0xcec3d14a418526 0x232c02d4a918f72 0x177c23888e903a6 0x13843b241d39456) (w 0x16c50d8764975b 0x29da50dc1d31456 0x4c34c4a2b81c6 0x1f225dcc00f0012))) (q (q (w 0x11bc41f4bbd93aa 0x2f4e18c87c89797 0x20fa5e5cbcb0975 0x207c5e5cbcb0bbe) (w 0xc3c4d587c897b3 0x76c2dc89d502d2 0x1bfc37a897b10d6 0x1ec4032826f0ade)) (q (w 0x2f7628f85230a3a 0x2f7e58d88eb15b9 0x1f544158811061e 0x317c34c851303c6) (w 0x78e17382870e9a 0x13cc6f983831a31 0x1f244ea871311be 0x14745ee82e703c6)))) (q (q (q (w 0x210c290851f0a46 0x343a0f1c46f195a 0x11bc0f18835072e 0x1f7c40f8bd9107e) (w 0x26a45e8869883c7 0x2c6a279c46f0846 0x2f4a5ecc7190dae 0x210c5ef830f1332)) (q (w 0xb945ec8bbc97a7 0x1a640838c7d1a0e 0x32b4291851d17a6 0x27525dec84308de) (w 0x1f2419985d71106 0x341c2c482e505c2 0x1a640838c7d0eee 0x32b428f85230a3a))) (q (q (w 0xf942c784b697a7 0xa840b484e909ce 0x12de17287c901a2 0x119c6838a4f17d1) (w 0x25fc25b4bd988de 0x1f244ea83190e3e 0x2ee41bc8bd905ca 0x41444f8adb0b0a)) (q (w 0x20445de882b17a6 0x14742378cad09e6 0x211c41f88430a46 0x78e0f187df103e) (w 0x78a25bc5df0975 0x207c253881f1796 0xa0c41085b883c7 0x29e60ce8a7889e7))))) (q (q (q (q (w 0x175a56dc52d13a9 0x25fc440871f1272 0x9f414e888f0c96 0x128c25c49398b3e) (w 0x2ef625489949773 0x2f2e2548beb0971 0x33453c88770581 0x7225e9c27d018e)) (q (w 0x726282850300aa 0x2f6630988d71bf1 0x162a5eec25b068d 0x1f0a5efc16502ce) (w 0x2c0a5f5c7c10036 0xda45814bfb90ba 0x13941168c329607 0x307625384bc9837))) (q (q (w 0x132428581631571 0x308600d87809573 0x6c60c4c358f0a 0x16142854c419642) (w 0x3c1d14c4788c2 0xd6c63a4c498806 0x3064007801307a2 0xc2260cc41f1916)) (q (w 0xe4c2af4309894a 0x37dc1704c4f835a 0xc4c6424c53850e 0x14342814c778636) (w 0x73c2694c7d8992 0x1c94393885d0dc6 0x131466c854f13ee 0x152422141cf8a5e)))) (q (q (q (w 0x17f618e85fc990f 0x7541eb821d1161 0x22f2646c26f0aea 0x3fc06148bd81c2) (w 0x118264fc42b051e 0xd7c2304ca38b12 0x167c3fe4cc186ba 0x6c3eb4cc38676)) (q (w 0x1bb429e4ce38fb2 0x1434273453d8c86 0x1bbc12d8c9c8ddb 0x2082377c2030386) (w 0xd422d1c5a30b42 0x9bc4bc4ceb8632 0x16c5e7881699fb 0x1f5445a86b69a13))) (q (q (w 0x1dac16c81c31316 0x34363c0828705ca 0x1ada684cd090f81 0x262c0c588b51266) (w 0xb946868b631b72 0x1e043ad8d09050e 0x62c35b4d09901a 0xb746dc810101f6)) (q (w 0x3436143878105b2 0x1ba44bd82e51386 0xb94686819b151e 0x203c36f87c10eb6) (w 0x1b7e40c880d1a12 0x3ac513ca271119 0x342640c880d101e 0x4040c080690d6d)))))) (q (q (q (q (q (w 0x2fd42c382d90e7e 0x1e046848511037a 0x1b7c3d482e7089a 0x289e513880e9a13) (w 0x17c4686c49b1661 0x1bcc3948b2b0bd6 0x1b9c46f86e512b6 0x3bc0798a5f111a)) (q (w 0x14a44078389144e 0x203440887e91a12 0x342636f87a91032 0x1fa452f8ca51661) (w 0x1b9437987291022 0xccc0cd8a8f11be 0xb9c07d82db05ba 0x206440684ed051e))) (q (q (w 0x2a3e68486df0f52 0x2caa652c0fb0a51 0x332c687c6e712b6 0xe243f48a27111a) (w 0x343c57f4a27901e 0x203c5138a8e95ff 0x1b7c3d48d09194a 0x244a36fc80d1032)) (q (w 0x2b6c27549138056 0xa8414e81690af2 0x9f43ca4a278632 0x25b44f187a08f2b) (w 0x59c2834a8f8f82 0x329c61a4adb82c6 0x107c25c4c3591d2 0x58c0068af8994b)))) (q (q (q (w 0xf6c6ed4af982ce 0x34661ef848e9a13 0x330a448c8910939 0xe1c1d64d1f84de) (w 0x14fc2744b7996f2 0xf4621483d09a43 0x2eca691c4030745 0x2e0e4408cdd1706)) (q (w 0x349e187831913bd 0x19360b381610c99 0x2d52694c4e50a96 0x44285839707a2) (w 0x59c0b1800d000e 0xcec58c86ca87a3 0x3400381650022 0x30825aac33302c6))) (q (q (w 0x81469441d383a6 0xad2610c16702c2 0x16ba694c7711692 0x8443758bdf0796) (w 0xcfc58e4d2b8846 0x34f61b284349a77 0x16ba49dc93b1789 0x2f7c1088d2b0942)) (q (w 0x381c5004bdf8846 0x28942834d2b8a1a 0x59c0b18e089a87 0x171c3414d478416) (w 0x2d243c0836912d6 0x59418782b5018a 0x167c3fe800d02c2 0x2f3c3b8879f16aa))))) (q (q (q (q (w 0x107c26047fd84de 0x1c00886d11a93 0x23ec2604d4f801a 0x177c6a783d091f7) (w 0xe0c5bf87fd0f36 0x1a746a385110d36 0x59c105846f1a56 0x34003801102c6)) (q (w 0x15945b58a4487a3 0x142c23785df0416 0x13023fec16302ce 0x2916237820b16d6) (w 0x1e7c6938b5506a1 0x1bfc3398a450b1e 0x15343fe879b19de 0x1a6c13783d10a16))) (q (q (w 0x34ac34e8d470a22 0x44105816702c6 0x33ba1e8c00d000e 0x349c13789eb110e) (w 0x2b6c288858f0d36 0x1e7c512879b0b3e 0x1c008820b0bbe 0x114a3fec54d001a)) (q (w 0x219436580f50e1a 0x16643b886f305ca 0x1a6c1378bcf19de 0x1ff42a683d10f0a) (w 0x59c1058d2b0d3a 0x34003801102c6 0x58c0b383d11c0a 0x38140e9470d801a)))) (q (q (q (w 0x34695870d0f36 0x1e14105816702c6 0x2adc15941d387a2 0x2f3c2b787710dea) (w 0x1a743cd83690a5e 0x14342c9801b04de 0x381457c87810d36 0x5942a681d308e2)) (q (w 0x440b3816302c2 0xf443c2800d000e 0x103c05386d083a7 0x1ac28589c90806) (w 0xf44102820b04ea 0x59c0e985050a22 0x44006800702c6 0xacc070833083a7))) (q (q (w 0x5840b2820513be 0x1e7a108c7710422 0x1b2c13781a51472 0xf4617482e50d36) (w 0x440e986cd0422 0xa4c3cd800d000e 0x74c1e886cc8423 0xf4600680070022)) (q (w 0x153c2cf89b30add 0x1b5c581470d8a5e 0x167c4f587fd8e32 0x1e041e88d270f3e) (w 0x440e986cd0422 0x1e6c297800d000e 0x22041998b1c8423 0x1c4c1738d79035e))))))) (q (q (q (q (q (q (w 0x1b2c11c826d0082 0x2294386888b13d6 0x17942a7859f015a 0x74c36687910ef6) (w 0x445e7876d0632 0x1b3c3cf800d000e 0x1c008879b0422 0xf8c0544211801a)) (q (w 0x2a21e8c37d07d6 0x13a42a5868f07ca 0x59c0b086d107a2 0x1ac102820b04ea) (w 0x8443c48c210a26 0x59e00680070022 0x59418783191a51 0x12ea0b2c161001a))) (q (q (w 0x125c6bc82058b1e 0x24f42f583330d96 0x2f7c3cf878512f2 0x9bc0b3847102ca) (w 0x1e2461085130d36 0x74c366879b0422 0x59600680070022 0x1454482879912b9)) (q (w 0x11c42ef82e5145a 0x21f415484da82cf 0x82e23885df1746 0x1e14108c7eb0975) (w 0x1b34289894b0f3e 0x34003801103a6 0x1dee0b284710bbe 0x23ec3bd816705d5)))) (q (q (q (w 0x177c61a81d30416 0x20b20b3c47102ca 0x6c36381d388de 0x5942ef81670f02) (w 0x5960088007001a 0x3ac2bd84a702b5 0x16fa0adc2c3057a 0x11ac47d41678866)) (q (w 0x1c0b288008417 0x22520b2c00d0022 0x11bc23042bd820a 0xd741af88010867) (w 0x16ea3bdc4a702ca 0x14d42db47918912 0x221e1d284d08fd7 0x17ba4a5c48b1a79))) (q (q (w 0x16da4d9c0c9019e 0x95c2b249df9042 0x111a12bc5070a06 0x1946704a3988da) (w 0x11c45a48446948b 0x1a6404086b7088f 0x1dec590835f06b6 0x5941e783c30792)) (q (w 0xd7c2234ab78526 0x2e92223c16506b6 0x2adc2d7820d060e 0xf3c3bd84471882) (w 0x162c17283c90786 0xd840b2835f050e 0x14bc5cd8b109693 0x143459a4b558a5a))))) (q (q (q (q (w 0x162c5a482570b5e 0xd741b082e5050e 0x111c6208ab706be 0xf241e183cf0ef6) (w 0x34cc4aa4b3582ca 0x114c61782be9693 0x12242458d7501ee 0xe141fa845081ef)) (q (w 0x5cc0b6857b01ee 0x1a1c36c8da709a2 0x1a7c352866110ca 0x263207bc3690d52) (w 0x5ce1c28419134e 0x374a1fac3531439 0xefc1fa86810f3a 0x122407b843902e6))) (q (q (w 0xd4c34c8be50916 0x143434e83690d96 0x2cd41ae836116ae 0x1ae45aa8ab70d36) (w 0x111c35b835b1882 0xf0c1e4877b1642 0xefa07bc165079e 0x10e4245817307ea)) (q (w 0x1b4c36d88d7086a 0x3dc2bb85a109a2 0x2d5c286869d06d2 0xd4c34c836116aa) (w 0x2c8455b835d06b6 0xf3c3bd8c410d72 0x1adc0b283c90786 0x3de59a86cb088e)))) (q (q (q (w 0x1b2c07b86a30d99 0x2c8455b869b166a 0xf3c1e183c90ef6 0x1a6406540f782ca) (w 0xf0c1e4877b1642 0x13a20b9c165079e 0x28a21a9c1930a96 0xfd665b84e90456)) (q (w 0x10c41ad836101d2 0xf241e783c31b86 0x2f3c588835302ca 0xd6c1b081730d36) (w 0x6c35c80f70d9e 0xf0c1e4877b1642 0x29aa07bc165079e 0x11c42214173844a))) (q (q (w 0xd7c07b86b706a7 0x8f207bc16506b6 0x3dc400423d8a9e 0x140c0de851881ef) (w 0x12843bb44478a16 0x162c24280128a33 0x2baa34cc4c9072e 0x247c0c88b73184a)) (q (w 0x274c27446cd8992 0x23224d3c2a7123f 0xa9c2248581084a 0x6c02d88150556) (w 0x30fc213830a9193 0x15842a488c893a7 0x16ac2d482131572 0x13742e548c98f2e)))))) (q (q (q (q (q (w 0x278440081c70a0e 0x6340c884c91192 0xbbe0c382ef054e 0x23263cb8db918a5) (w 0x64450ec801038e 0x29ae62a89109453 0x2ade4208d690c81 0x2cd62aa84190761)) (q (w 0xe9e2db8577074d 0x22dbc0c70bcd 0xae40848ab3199e 0x206468887d096ab) (w 0x24ee49d886296ff 0x2e8e20e841f15a1 0x1c8e238887d0e45 0x256c5e28b2b13fd))) (q (q (w 0x1b4c36d886511be 0x213a4ffc389098a 0x27fc269852f11d2 0x13144038423104e) (w 0x9dc35f803b088a 0xeec41e8833039a 0x3843b449ff85d2 0x6140b489ff17bf)) (q (w 0x261449f49ff830e 0x11c44ff4c218f3e 0x27fe42687d11032 0x11c42cd8b910895) (w 0x213415682a70456 0x15245d18c14855b 0x4e409a8aab0242 0x1da43a580e10896)))) (q (q (q (w 0x30565d184b89557 0x27fc15684711555 0xab640c884d0fa2 0x213c18c826f08b1) (w 0x27fa555c5cd13ff 0x8bc1158aab0bbe 0x5a406280330326 0x114a115c7b90526)) (q (w 0x209c25c89ff892e 0xa840858b410646 0x18d4461886512b6 0xc640ed862f0c5a) (w 0x11c42ef884f04de 0x137c0cb432380ca 0xc8c618844b006e 0xa4c0b480650456))) (q (q (w 0x226a0cbc4710f72 0xdc220422b84fa 0x65e0cb884c8647 0x10260548409013d) (w 0x33aa220cbcf109d 0x2e8c3a5489b84de 0x12ec26084a31557 0x36442c4c3588e2)) (q (w 0x209a42ccad30d7e 0xeec32a883d17fa 0x271232ac51308e2 0x381439d8053083e) (w 0x20f42648a011a56 0x209c0a4844d17fa 0x11c43d980a70972 0x544104882698a7))))) (q (q (q (q (w 0x36435f80830a32 0x2e8c2128121088a 0x7a40f38c530966 0x192c434865503ba) (w 0x30840cc87e71232 0xc8c42788590632 0x1da43a584710bbe 0x27aa0ccc29302d2)) (q (w 0x1c6c14d81e78af2 0x2efc36e86d912fe 0xcc51c41e98a5e 0x30d201bc423006e) (w 0xab40cb884d0332 0x104423341979032 0x26445ab4199881a 0xab61cb8a0c8413))) (q (q (w 0x4e232ac0a30e95 0xdca42cc133129a 0x336c27443d587aa 0x1bb24a6c5cb0afe) (w 0xb9451746ed8992 0x283625585489323 0x85e10c82170541 0x86626483a118f9)) (q (w 0x20921d0c4a71975 0xdd42254a2f894e 0x2efe19d89789473 0x308620f841d12f9) (w 0x27c44fc84771919 0x21ac4dc86f90e5a 0xb0c32c865d0cc2 0x330c189852f0b3e)))) (q (q (q (w 0x9bc45b85550aae 0x167c5f24c358676 0x315604087c098a7 0x1554189831b18c1) (w 0xcec13788b71986 0x336e2aa8c60991b 0x2a7a670c5131861 0x327254fc33b034a)) (q (w 0x1bbe22d86ef144a 0x2d6c08180fd1981 0x34a619d87ba9a4f 0x249e33086e3124d) (w 0x13da699c10505d5 0x82a27bc4c51806 0x3084521420b8bbe 0x300e2378a470e6e))) (q (q (w 0x1f0c5f584710421 0x300c3e785df0fa2 0x1f0a108c7cf0bbe 0x8443e3805b1806) (w 0x2df2108c7cf0bbe 0x301c2b946858d0a 0x1cf423787290df2 0xb825f5c7a104de)) (q (w 0x54c2c4840f17d2 0x300e082846308ce 0x34f6199833b0f76 0x84469e8beb19b9) (w 0x1f0a5f5c7c708de 0x1f24237847118aa 0x1b5c443888a98ab 0x1314389871911be)))))))) (q (q (q (q (q (q (q (w 0x139c1f48912910f 0xeda489c18909ca 0xa0c53c4d3d80c6 0x1cb449387269a8f) (w 0x4840a849278bae 0x9ae13585749a9f 0x132463e89fb0a09 0x3040af49fb8a1a)) (q (w 0x25544db843682bf 0x118c240858a936f 0x108c22280b3016e 0x2f4463844818992) (w 0x321c4b08519088a 0x31c62358423055a 0x17a26aec10508d1 0x349a6b9c06300ba))) (q (q (w 0x32c3d04d798312 0xfee1fd87a09aff 0x1186236842308c1 0x1baa6c0c52f16f9) (w 0x3242375c3cb0942 0x1a043e88b690802 0x176c3e18363075a 0x1ef43e684710dd6)) (q (w 0x13b423a84170f92 0x32463e085350a6e 0x1f0c25084610f99 0x1f0464883830e66) (w 0x153c3e84c9189da 0xeb44ad86fd0ada 0x105c37587c30e66 0x11c42ed836309da)))) (q (q (q (w 0x1bae3e08c910f9a 0x153c46f88811479 0x324610887cc947b 0x2b543be46eb8dd6) (w 0x46c2f6477d861e 0x2b561ca83b28237 0xb726c5c39d08c9 0x1bd26c6c28f01fe)) (q (w 0x2cc1e14bfb97f6 0x108c5e88b4106fe 0x129c4d484bf0886 0x31c6211877118e2) (w 0xafa6c7c5e51115 0x1c9c33086e30c52 0x1eec19d8c0b0e5a 0x363c3e2851318be))) (q (q (w 0x12fc5f5838301d6 0x8442cf84230866 0x18a663887c70e7a 0xd8c6c7c85d1755) (w 0x321c22187250f8a 0x125c25084a519b2 0x108c63887c70c52 0x37c30b46298422)) (q (w 0x12fc059835c8c2f 0x362a4d4c4611352 0x18a43e64c718206 0x366e04180a48c53) (w 0x1f44314c46b0c51 0x2f444d48b409b4b 0x26226d4c42308da 0x15926d5c85d10d6))))) (q (q (q (q (w 0x2fec2b74db184b6 0xfac1be4bfb8a9e 0x226450f40318062 0x90c20c88b0943f) (w 0x9bc43d89e30ade 0x2a8655081f29b77 0x36f642083df0c91 0x175c2dc85bb0936)) (q (w 0x220438f8c8316ba 0x36fe2cf864b12fe 0x2c7a2dbc0cd0b6d 0xf1a58fc2fd044e) (w 0x9bc1d881d90a9a 0xe0c68b8b18878f 0x41423184670b12 0x370643284509a2f))) (q (q (w 0xa1c15882cf0be5 0x371612d82e09b87 0x141a6e3c1c31166 0x10ac00584c9155a) (w 0xbf416582b0955b 0xa9c7114dc9850e 0x14264830d10a6 0x2f421584270b02)) (q (w 0x37245568504861b 0xc3626480b9061a 0xb8420680ff1391 0xc1c00585070a0a) (w 0x1324143830d0b16 0x37261558b08955b 0x370c06d80b310a6 0xc2c1818307155a)))) (q (q (q (w 0xa1c264830d0b16 0xad406d8b088617 0x84c0c684e50462 0x4414384c90386) (w 0x36c4170430d8616 0x141c20682870166 0xc36264830d0a0a 0x63427282310569)) (q (w 0x84c07d8dc6955b 0x44185830d155a 0x1592008c2870992 0xc2e029839b1b8e) (w 0xa1c0e385070a0a 0x6c363430d8992 0xc36008830d0d6e 0x24540e182d31165))) (q (q (w 0xc0c88b09056a 0xb4e14384c9061a 0xad42a583210425 0x13945848379155a) (w 0x71c1ae819109ce 0x141428188b302c6 0x58e00882870992 0x13240c68b091559)) (q (w 0x71c6a1430d850e 0x95a35bc1630992 0x132435b835d0792 0xde42a546b78022) (w 0x1adc0c884e709ca 0xb4e18682d30992 0x15846e38ccd0a0d 0xa1c26482d30386)))))) (q (q (q (q (q (w 0xd6a0b1c16502c6 0x644169c4e7139e 0x141428181c706ba 0x58c57c80110992) (w 0x33360c880f68d6f 0xc2c28342d385a6 0xa1c26482d3038e 0x1adc0b18af90022)) (q (w 0x132400882d282c7 0xe746b0430b82ca 0x1394190854a8d6f 0xd45868379056a) (w 0x1dea6a1c4c906b6 0x84c6a184e70322 0x141c56d81c3061a 0x1adc1858011050e))) (q (q (w 0x152a56dc4c902c6 0x24214858b0b86 0x13945848379056a 0xc341ae819109ce) (w 0x1adc1858011050e 0x58c56d83970992 0x5843268bf08023 0x1adc1858011000e)) (q (w 0x16ba008c4c902c6 0x5861e283070a7e 0x327a0b1c8cd09d1 0x10a44a2430b8556) (w 0x241bc8d20861b 0x22143b245c38322 0x1a2c3398351061e 0x1ed413780650766)))) (q (q (q (w 0x29a326c3630062 0x19340b14885883e 0x4c170853f0666 0xc342e1877b01fe) (w 0x143c28682870992 0x4427f838302ca 0xe20b1c397073a 0x48c2d7403981ba)) (q (w 0x10ac06b85f30b16 0x48e14384c901fe 0xad41928db91631 0x48c1ae819101ba) (w 0x4427f8165050e 0x1d92091c3c5073a 0x58c09180110a1a 0x17ce61284e88247))) (q (q (w 0x64453b87d5006a 0xa1c2648d8d099e 0x133e00884ff02ca 0x5946dc83250ec9) (w 0x13a401a82b51632 0x143414384c90322 0x13a2326c01109fe 0xdf421586990616)) (q (w 0xa1c264864d0ef6 0x58c09184cf073a 0x133e06b87648617 0xd74326c0dd0ec9) (w 0x137461282b5099e 0x143414381230616 0x58c1ce801102ca 0x4428688148247))))) (q (q (q (q (w 0xc2e00d875c82c7 0x133e18385af11a6 0x3743ea8035123d 0x133c059835d0322) (w 0x27241e58b810b16 0x132416c8a2105ba 0x440b284ff050e 0xc403e44cf8246)) (q (w 0x309412f84e900de 0xad43b283291316 0x5941ae81910c9a 0x2724201840f0782) (w 0xca42f9406f80a6 0x3ec037407d854e 0x143414384c9059a 0x4427f84fb0a1e))) (q (q (w 0x1be0b184cf0246 0x1d9406b807d0569 0x2c4e483c106fa 0x27c3a3425f800a) (w 0x143446482290466 0x532119c01109fe 0x8ca27dc1210946 0x3741ae804f0092)) (q (w 0x58c267825f0eca 0x1324143850d0246 0x16ba119c01102ca 0x162c18388230036) (w 0x13a41be83c5085e 0x1bc17080dd0466 0x58c267825f0eca 0x4428684ff0246)))) (q (q (q (w 0x36e2091c4c9050e 0x1d9409182b5064a 0x1bc17081650a1a 0x2334143801109fe) (w 0x13fc143806f05c2 0xd72037c01102ca 0xb84029812381f6 0xa1c0c8818d1b72)) (q (w 0x1f4093815082c7 0x103c07d835d06f6 0x14c4e483c10796 0xd1416c82e108be) (w 0x1bc14384c9041a 0x1f6008816509fe 0x27241e086cd0245 0xb6417082a900a6))) (q (q (w 0x13fc037850d050e 0x440b2807d122a 0xd441d783b2824f 0x1d42119c7b500ca) (w 0x13a41b1823304de 0xbf4109818d0462 0x1f44c581270666 0x143c28684c9061e)) (q (w 0x1f600881650706 0x440b284ff02c5 0xad40708764824f 0xa1c03e81270467) (w 0x1f6008806f0a1a 0xdd40b0816309d1 0x3fc61f82e10d32 0x2d4c2c58bf906ba))))))) (q (q (q (q (q (q (w 0x1bc03e839d0846 0x59414384c909fe 0xdd4224406f8022 0x12b4009407d8846) (w 0x30fc234848500fa 0x108c2c5806f01fe 0x36c203ec4c9050e 0x11a428582e10822)) (q (w 0x2fe2093c107038e 0x36c03e416181c6 0x108c09381610ef6 0x1f603782870992) (w 0x49e0c683270569 0x84c55c81c31b89 0x5860378165050e 0x12140b081270b5d))) (q (q (w 0x36c1438c3f13a6 0x2ae20b1c4c913c2 0x97e181821314f6 0x15920b1c0fb02c5) (w 0x142c1aec5af0796 0x269c5b9835b038e 0x63415a83250462 0xa1c2648203040e)) (q (w 0xebe0b1806f02ca 0x1124366810106b5 0x5940b085af078a 0x1324143858b02c6) (w 0xf221adc0110a1a 0xad417081910202 0x83418183070aca 0x1bc0b2850b06b6)))) (q (q (q (w 0x1324143858b02c6 0xc0c66682b486b7 0xd6c27e81c71572 0x58c0378011075e) (w 0xd6e26482870b16 0x84c2b085490891 0x16a42d581271572 0x162c037816506b6)) (q (w 0xac21adc4c9050e 0x162c1ad899d04be 0x1bc0b282870992 0xf945e084bc84bf) (w 0xcc42f08c250d1e 0x170c5878a4a8663 0x59415384e90662 0x2d0a198c4250a92))) (q (q (w 0x158419882b50322 0x2ae40b0821314f6 0x59428682870992 0x97c0b1806f0022) (w 0xad418f876484bf 0x4428682871452 0x1eaa198c25f02c6 0x634625435b92a2)) (q (w 0x13241ba8331075f 0xf2610685648663 0x142c1e4810102c1 0xcc407183c3038e) (w 0xf040b1806f02ca 0xcc62648375075e 0x2eb417789150465 0x208c0b2806f050e))))) (q (q (q (q (w 0x3774008850d00fa 0x96c6d88411080e 0x1bc26481c70a16 0xa1c5a280110a1a) (w 0x1504190825e80fb 0x6445b986cd056a 0xcc403e80f701c6 0x4428682870992)) (q (w 0x41c536407d82c6 0xc7c192816082c7 0x35c06e80f68467 0x6342c0894884bf) (w 0x8cc08e82b50186 0x14343b28165050e 0x63450e42ef8022 0xc96008850d0322))) (q (q (w 0xc9415a82330ec9 0x44286828705de 0x1d45e08bf28467 0x17840828df70e8e) (w 0x44286807d0eca 0xc427442338466 0x12c2b780a10a5a 0x142c12f854d008a)) (q (w 0x66c20b81690eca 0x21ec1e38d1b0e8e 0x44c30889b90df2 0x19413784c901d6) (w 0x5ca025c0c50f6a 0x1e41e080a506fa 0x142c464856516d6 0x37412f81c70106)))) (q (q (q (w 0x12c3a387651afa 0x143414384c90466 0x1f403780110a1e 0x15041e0894c8097) (w 0x96c19488c90aca 0x71c285828705c2 0x2ac406e825f064a 0x208c03784c90eca)) (q (w 0x143440a804b0036 0xc92037c01100fa 0x16ac15a858b0856 0x1bc09381610642) (w 0x6c41182870992 0x1434025807d102a 0x6c41181050022 0x1f4008850d102a))) (q (q (w 0x6c3d540118096 0x1524271404b8f52 0x205400d882280df 0x49e2c4844280fb) (w 0x5861f683eb1735 0x5ce512820d0b5d 0x1cac1a88ddf18ed 0x1ab449b867312e2)) (q (w 0x31da119c59f0d6a 0x36044f5855704f2 0x143410c42ef8b3e 0xac414580f68433) (w 0x17ba190c2b70322 0x284a192cab31b3a 0xcc602e86211366 0x13c43e384c9078d)))))) (q (q (q (q (q (w 0xed41d88a8f0706 0x9bc43d8065039a 0x33c2f443af8ace 0xed21e1cd750192) (w 0x86c2dc43c78222 0x10e210dc31b06a2 0x47c0a843c9918a 0x7b628781ec87db)) (q (w 0x185a22fc4a713e5 0x177c43e448581c2 0x136e2ef84da899f 0x1c8a27ec4290a31) (w 0x257c05645198bbe 0x170e20e8c18815b 0x34aa29ec51d0a79 0x5944e345f38992))) (q (q (w 0x193607089e48c2f 0x1f7a34cc3551879 0x1b362918521142e 0x1c8e3478cb710b1) (w 0x3da43ec4a30979 0x48408e88c58012 0x36540c38e209193 0x80c53a48cd8992)) (q (w 0x168423b85ba91a7 0x206c00d880c923f 0x1e6420f8b10928b 0xca409c49498982) (w 0x25462cf89f0929b 0xbd617b82f5057d 0x30ba4afc33b124d 0x2f14667845307f2)))) (q (q (q (w 0x269e07a886910ca 0x1dfa4e3c2e90775 0x1ab4119897115e6 0x126424d833b01ea) (w 0x33c08942339492 0x86c53c477f80c2 0xa1414185790576 0x274e64689508577)) (q (w 0x13044f2c41f0d89 0x27c62378a470612 0x30c447d890512b9 0x6c40784710f32) (w 0x27c62ef89f1103a 0x27ce2608a470b85 0x285e00d8aaf1039 0x285c505841d13c9))) (q (q (w 0x22424f2c01b103a 0x96c2b14a179786 0x40c1cc8153082a 0x97c03a894c8ac7) (w 0x53250ecab101ee 0x11bc41c4a21823a 0x279600d881d13ca 0x28a620e84a50971)) (q (w 0x20e42ef878313e1 0x20b24f2c9e5101e 0x27c6237882d8bbe 0x1faa4f2c9e50e89) (w 0xaec1614a4b87b6 0xae4084833b057e 0x81c10682748577 0xed41ea83b284eb))))) (q (q (q (q (w 0x2a3e1c083ee94eb 0x28ba55cc4a71b51 0x15ec11e4a2f9846 0x2bce07a82bf15b7) (w 0x198437184a7104a 0x20ec5c6872d0e4e 0x125c238833b0776 0x197c49b89fe961f)) (q (w 0x27fe3e78a2f01ea 0x31ba517c9a10225 0x210c06548939126 0x227a58cc8170f6e) (w 0x32c40b4b4381d6 0x3d43f28c5f08e2 0x2d4e41287b71086 0x2cac2f58ccb1a19))) (q (q (w 0x1b944ad86f30e52 0x22342a786e711be 0x20c44018843109e 0x1444289883b0712) (w 0x2d4e41287b716a6 0x124a58ccb191049 0x32e44184b6b8676 0x2dac3f28c5f0a26)) (q (w 0x213c2a788250712 0xb125b9c3bb1076 0x1ba437286610e52 0x11c45b942c58676) (w 0x2c665a987b71632 0x222a5a9c54f16d5 0x2dae0758383058a 0x11bc58784630866)))) (q (q (q (w 0x10ce211884f0a9e 0x20ec219845f0fc9 0x166c28988310776 0x10ce3db8b1908de) (w 0x2bb6237838315d9 0xecc1988d570799 0x226442e895b1656 0x131444586e10dce)) (q (w 0x36640c28982879b 0x414471488b818a 0x1a7c46f8a850336 0x1d343bd888b1426) (w 0x1f945768a110b12 0x205c55483cd0706 0x20c4427854f0866 0x20ec401859b0a26))) (q (q (w 0x1edc58c846f0776 0x2c0c23c88668e9b 0x1b646228c0b171a 0x1a7c35288df1102) (w 0x13142a782591426 0x14cc5fd44798676 0x1c1c11b864104da 0x3146cc89b30ece)) (q (w 0xe343a6825908f2 0x205c55483cd070e 0x153c40188430866 0x144c41884c5109e) (w 0x11bc1dd883b0b36 0x11e212cc7b71632 0x2aa46cc83cd070e 0xf36266854f1006))))))))) (q (q (q (q (q (q (q (q (w 0x205c25f8b6b08c1 0x36a21e6c54f079a 0x225a219c4a70f36 0x218c21b8b8d069e) (w 0x230c44c86f90e5a 0xafc32c865d0cc2 0x10e21a7c33b04fa 0x192c34f84618d32)) (q (w 0x3c42338383147a 0xf341a780eb01da 0x366419d827d1006 0x322c25c434f8f9e) (w 0x349c23cc961079b 0xc3c09b46998f36 0x1d9c431813b00ea 0x3ac15f86591186))) (q (q (w 0x20ec69380690d32 0x1e6c2198817069e 0x1f3c253846f04fa 0x1f94427833b05d2) (w 0x1d243db825905ce 0x20ec0ac868c869f 0x16b435c8ce915a6 0x176c0e88bd106c6)) (q (w 0x107c20e8d87084a 0x12e40f0858f082e 0x197434384710976 0x1d243b386610e5a) (w 0xba44ff87cf1846 0x1f9419d834f104a 0x5663db825905ce 0x56440b8d991bf9)))) (q (q (q (w 0x3d417487cf1846 0xb9c3f2834f104a 0x56642787b704b2 0x50c1878bf70149) (w 0x107c03d8c1f0272 0x3146c387490ece 0x182c4aa84a30952 0x213c19d8c430cd2)) (q (w 0x17c212cc159092e 0xefc5598d9d0efe 0x126443488650c1e 0xd443c986690cda) (w 0x11c41378255102e 0x96440188430972 0x19419d80f507a6 0x107c3a4434f82b2))) (q (q (w 0xd3e427834f0c1f 0x210c418864712c9 0x2e3c41846479006 0x31412f8b4907fa) (w 0x163403d88170272 0x12e43a4876708e2 0x20ec12c860f097a 0xd3c18781590d46)) (q (w 0x183e3428acc869f 0x17c41df841b0a62 0x301406780c90716 0x1e4c5548b490932) (w 0x19407a88031086 0x20c413783910676 0x1d3618787f28d33 0x1d9c33980e106a2))))) (q (q (q (q (w 0x1940e683b70d16 0x1e4e12c8c068ef7 0xd8c3f9cd110ecd 0x1a6440b87930ef6) (w 0x20ec19d826f149e 0xbaa3bdc1590d46 0xae40ac81cd0fe6 0x4644aa47f386c6)) (q (w 0x18544bd8ab30586 0x3d41db868b0cc2 0x9bc3c987f300ca 0x200c40b82eb0526) (w 0xcec15c8159039a 0x30140018d368233 0x1434488836306fa 0x8441a786990992))) (q (q (w 0x19421882b9039a 0xd3e0ac86a31076 0x3d41a784d5199d 0x9bc66a434f8676) (w 0x197452789b91062 0x1a8c0328ccf1076 0xd3c08c877b0f9e 0xc1208cc33b02b2)) (q (w 0x8245008083038a 0x2f141c1874916ae 0x143426482b9126e 0x14142a68c0a869f) (w 0xafc16185790336 0x14341a7865f0e56 0xd3e07a833b0992 0x5b4317885d18a1)))) (q (q (q (w 0x15ec1418a7904d2 0x191a26ac2bf0586 0x2594566845307ae 0x197c44c8687126e) (w 0xe1426a86590cba 0x2d2460280cf0192 0x20ec1a788311552 0x205c07a86a300ca)) (q (w 0x210c19d811908e2 0x9640ac81cd1006 0x76212cc84f0233 0x16146c5434f942a) (w 0x3ac25f464797c2 0xcec2ff82c3092e 0x22f43b344bf90d2 0xae41758119104a))) (q (q (w 0x17fe4278159039a 0x12fe43d84bf0c59 0x84444f87790889 0x194238862d19aa) (w 0x36a234cc42302b2 0x20c434c8875092e 0x12fc0d2883b149e 0x20942118b4304de)) (q (w 0x1e6c2ff884f0232 0x282a08cc47102b2 0x20c4566841708de 0x964412895b02b2) (w 0xbaa25fc119102e 0x293c69386ed0322 0x6942a789268bff 0x37642d285ff1076)))))) (q (q (q (q (q (w 0x258c1d9841906c6 0x3b425384670706 0x1e6c42180eb01e2 0x11bc03282b9039a) (w 0x213c4ad81590676 0x46440b8259104a 0x195c1614119897e 0x29cc500465790f6)) (q (w 0x66c0d2883b0bfe 0x12fc08c84a70cae 0x7343cd895b04de 0xcec23780650572) (w 0x56412c8825109e 0x2d0c12f8b648233 0x29e46cb82f50422 0x1d9c00180170bde))) (q (q (w 0x87418784a71a4e 0xd440d1819d02d2 0x210c137887b1a36 0x19c4237879b1006) (w 0x46432f8ab50c6a 0x964412884f0676 0x6940ad42f582b2 0x197c37382f51076)) (q (w 0x11bc427833b0232 0x4660ac8259104a 0x3ac2808b631075 0x1d9c0b4898b0e62) (w 0x1e6c06289830562 0x84414382e5104a 0x270c16e415b9062 0x18544bd811301d6)))) (q (q (q (w 0x20c40ad8a130d52 0x205c237815900ca 0x84414382e508e2 0x2a6a12cc1190fca) (w 0x72c3988db91302 0x3ac4298a7d05ba 0xbd600882870f36 0x9840cd8a310e91)) (q (w 0x262c0ed81d714f6 0x260c158876702d2 0x182c3168113018a 0x20ec17a8c6f10ca) (w 0xb9414382590022 0x1f940e6879b0422 0x20940ac80650232 0x29120ebc47108de))) (q (q (w 0x272a12ccc6f10e6 0x126c6ec42f5934a 0x219421b885108ee 0x12fe34186811132) (w 0x258c20c886d1bb1 0x210c1c4884f097e 0x3bc079815905ea 0x20940ac883b04b2)) (q (w 0x11c440b80d108de 0x30a44428d86897f 0x13c029850509f6 0x95c6828cd3038e) (w 0x132428681190fca 0x140623781d7097e 0x2244888a0706f9 0x1d9c28083c1083a))))) (q (q (q (q (w 0x132428684710e92 0xcb225fc1d7097e 0x12fc4188aa902e2 0x11c440b81d701a2) (w 0x171c31741d782b2 0x1143df432d9a36 0x262c12f8a7d14aa 0x260c3a48767025e)) (q (w 0x1e6c196816912ee 0x2c2c108828705ca 0x56413781190fca 0x56c0828730865b) (w 0x166c28a832d018a 0x734585821105ca 0x75c0ac81190fca 0xc8c5ca415b9062))) (q (q (w 0xb941438983065b 0x75c08c87e5039a 0x12fe0ad881702b2 0x159c1f98b31109d) (w 0x1c0c1db896b0be2 0x112c41283630f3a 0x22044ad86ff1682 0x18b431a897b10ba)) (q (w 0x31c0668cd50c5e 0x210c13784bf0f9e 0x20c40eb80651006 0x3140ad881702b2) (w 0xd2c4da88248a03 0x14c422f857905ee 0x22046578d550542 0x18bc31688c311b2)))) (q (q (q (w 0x200c421817119aa 0x9bc03281190fca 0x24cc35c417182b2 0x12fc2cd80e30a2a) (w 0x844172828704ee 0x5640e6884f02e2 0x75c0ad88171062 0x56e28081190fca)) (q (w 0x66c5b4862d10f5 0x214c0b8c2dd0666 0x20ec219882516b2 0xa1c008884f1456) (w 0x1f940ad826f05ca 0xb6a17bc1590232 0x14f20b8c26f02e2 0x15bc0fd831107ba))) (q (q (w 0x1a0437983511396 0x54c1998b690cd2 0x1ae41098083042a 0x2a2c0b8828f051a) (w 0x17ac3a484970932 0x213c41d82550a9e 0x1943cd8803149e 0x75c0ad826f099a)) (q (w 0x2d6417b87cf02b2 0x1d220fdc1190fca 0xc462f584971576 0x64c2a5837509cd) (w 0x14342f982031866 0xb2435c83111076 0x7342c3828f058e 0x7ec5ac82f702b2))))))) (q (q (q (q (q (q (w 0x7ee08c87e502b6 0x14346e381c70be5 0x2da420b8a3485ef 0xc4424b83330972) (w 0xbdc41d854f0bd6 0x7ec3b387e10d72 0x5640eb815b04de 0x213c08c87e516b2)) (q (w 0x7ec4ee876683f7 0x29d20fdc1d702b6 0x117c41243118bc6 0x7ee08c87e503f6) (w 0x31fc1cc8dcb07f9 0xf3435c4399894e 0x32b415e80790732 0x414253896108ce))) (q (q (w 0x1f940eb879b0e92 0x1cc21ccc7670232 0x3146cc83cd85ca 0x3bc07986a687bb) (w 0x95412c85eb05ea 0x22144e2443380ca 0x2c1c4dd809119a6 0xb2416385f31402)) (q (w 0x10cc41d850d149e 0x161c14387cf109e 0xe6441281591086 0x1d240fd881707ba) (w 0x4643f281d702b6 0xb1e4e482568123 0xbdc2f982cb160e 0x14342648a4f1b8e)))) (q (q (q (w 0x10cc172821085ef 0x213c17b883b02e2 0xe6441281591086 0x1d240fd881707ba) (w 0x4643f281d702b6 0x1d9a048c7670122 0x5c617282871776 0x1be421b889708a5)) (q (w 0x182c308889910ca 0x1f3c6cc8a450c1a 0x2440758b5902e2 0x7ec40b8399104a) (w 0x56c0ac880304de 0x212c048c1190fca 0xf04001890e8233 0x566264825716ae))) (q (q (w 0x21620adc2e50b35 0x2e6c27280310306 0xb720b8c4c90e46 0x129c69341d7850e) (w 0x191438e8d1283f7 0xe54509867d11ae 0x106c20c803d09e2 0x21ec2b7811312d6)) (q (w 0x18bc34186f50aea 0x171c297826f0c1a 0x1fb401ec06506d2 0x177c40442f7903e) (w 0x133417b88250652 0x10c458587c308e6 0x35b21cac75d039a 0x66c07587410706))))) (q (q (q (q (w 0x23dc15f896b1182 0x35c33086870d8e 0x2c1435486a501ba 0x20742bd81691426) (w 0xda458184d109b2 0xca42e6852d0996 0xcec58587c30eba 0x1b6c46b8a128733)) (q (w 0xb943ec88270732 0x20942ef83950b26 0x10c42398b0b0f86 0x2cb46cf42f785ee) (w 0x2d8c16c881d0336 0x26740b4898b1b72 0xb9414389830562 0x35146dd43958f0a))) (q (q (w 0x256c1b4852f1296 0x1b6438d885d0dea 0xe6636d88d70f96 0x324032810b09a9) (w 0x9a41248661019e 0x207c4d9806512f6 0xe5441143dd8fda 0x1941b483dd0fb2)) (q (w 0x1d740628b0b0f86 0x1f640788d3e87bb 0x1d741ee8823072a 0x1f0c0328369018a) (w 0xf44bd86611616 0x2c82078c81f0fda 0x208a1eec7991176 0x20c27d83dd0bbe)))) (q (q (q (w 0x1d74194805f04be 0xbdc08980eb0e82 0x2c2c3e18065039a 0x3c44128615099a) (w 0xf7602f875c85ef 0x3c441282f7018a 0x133458587c3039a 0x3441ee87c281e3)) (q (w 0xbde26681cd018a 0xf7607886a91425 0x259217bc82505ee 0xfcc01f85e91aea) (w 0x1a2c3548acd12d6 0x1fb406480cf01e2 0x10ce17b8369103e 0x13141c68b6f10a9))) (q (q (w 0x132e6e98b6c897f 0xb0432e89b906b5 0x15ec41183950fb2 0x2c2c3e18065039a) (w 0x1043ae8433018a 0x1aa43e584bf0996 0xfcc40f82f70dba 0x1a2c4b587ed159a)) (q (w 0x2b641b483dd01e2 0xda417b80f10dba 0x25f41d18a0e81e3 0x14ec6428b5c85ef) (w 0xcdc43589711102 0x22dc37a86f3067a 0x35121cac59f19de 0xf7618983371912)))))) (q (q (q (q (q (w 0x369c2ba83ab04d1 0x1c6c4bd86d70df2 0x255c0b6871f0e32 0x21ba1d5c59f0a5e) (w 0x2d140e382df0b1e 0x4dc3678145027e 0x6d209fc30f0efa 0xfe2298451007e)) (q (w 0x1c4c4bd886510f6 0x1eec09f8adf0e3e 0x321443c8a4900f6 0xf5c39b84c10972) (w 0x1f1c3de8b7d082e 0x1f0c3e6847103c2 0x189c2a687c11b4a 0xeac3e485570c7a))) (q (q (w 0x3244297826f07ba 0x189c524803e828b 0x34241c581b4807f 0xfc2e98c77064a) (w 0x2424589887b15be 0x19844bd886b10ca 0x1bfc37a86f30dee 0x190431e8627028a)) (q (w 0xeac3de87c90aae 0x3244297826f07ba 0xfe3e08da50f86 0x1bd4435834b15bd) (w 0x9bc01f8cef116e 0xfe3e887531922 0x31a42f780d51a5d 0x190425c8609092e)))) (q (q (q (w 0x219437c8b131bd2 0x1c4c38d861512f6 0x25443e184170e3e 0xeac1ee862914c2) (w 0x1ef43e484710fa2 0x1f341378c910a5e 0x2b3201fc03f0f82 0x14bc2ba86f71212)) (q (w 0x36bc36740d59922 0xec03a8079046e 0x17a409a81390c86 0xefc18783130636) (w 0x31457780c91aea 0x171c49787cb1312 0x1dc444c885d10d6 0x324429787bd0f92))) (q (q (w 0xc4c6308434828b 0x134436d839911ae 0x1534121850b0986 0x25ac677819b0706) (w 0x1a0c37a887b04d2 0x194137852f0c5e 0x171c0a289a2836b 0x106c20c8737036a)) (q (w 0x1ef43e4896d01aa 0xfc1378c91099a 0x68427a403f8f8e 0x292c32440d58aa6) (w 0x14ac4208c3907f2 0x2b2c39e8cdf039e 0x1ef43e4859f0756 0x324401f84ed0a5e))))) (q (q (q (q (w 0x14bc5fd85e504de 0x1f44137803f1922 0x14e42458be4807f 0x97412d8150828b) (w 0x2804282815f144a 0x293c286819b08e2 0x1f1432b87530992 0x16c4226803f04de)) (q (w 0x1f1c0e682eb01ea 0x292424b833b0d46 0x57e3dd82110fa2 0x1443e38a0106fd) (w 0x13ec37585db00a6 0x11c425c841f1842 0xc9604180030862 0x30821ccc15f07f5))) (q (q (w 0xc9425c84850a8a 0x125c524432588e2 0x1f043e883250757 0x1eec39b87530732) (w 0xdde1bb844a8733 0xd421f9c4850d9e 0x30a42f587c7027e 0xfcc04180a504c2)) (q (w 0x215c260872d0ce6 0x12a43e8841f00f6 0x125c1cc821110f2 0x4fe39b847103c2) (w 0x1d4c09f83250e6d 0x7644a58d5e827f 0xc6c316869f0932 0x25e451e85eb0626)))) (q (q (q (w 0x1ef43e487c70e66 0xe66108826f0722 0x1abc0ec88c708a1 0x215c396872712f6) (w 0x175c1d785b887e7 0x21ac48489170df2 0x19ac336866f1102 0x167c13783510cd2)) (q (w 0x29cc37643af8422 0x346c0cd81691402 0x194484891703b2 0x106c1b2892c87f7) (w 0x1c9c6ef8c7718c2 0xebc189831b07f6 0x167c1c8839907e6 0x1f0410887bd0f92))) (q (q (w 0x19401f87c504de 0x1faa1ccc13f0fa2 0xc4c63b855518c2 0xd446ef85d710ae) (w 0x19b438c872719e2 0xe646bf43af8b3e 0x4fe3e4813f0f82 0x317c1cccd290fa1)) (q (w 0x83c3e843f38a26 0xfcc3e282110e66 0xfce3e3813f18aa 0xfcc09f8c9b0731) (w 0x306c021439998aa 0x1cdc20b84e51586 0x9bc2b785730a5a 0x10e3d0803f0f8a)))))))) (q (q (q (q (q (w 0xe0c0cd834f08a1 0x86463e85050ba6 0xfec37b80430a9a 0x9bc09f84c90a1a) (w 0x1e84032803f0f8a 0x31dc2dc434f8732 0x15bc37a886b12e2 0xe442f584991042)) (q (w 0xfce2cf833d066e 0x4fc3de87c90fa2 0x11c43e0834f0f8e 0x8441cc87a104de) (w 0x10cc39e87d08867 0xc943a9434f869e 0x17ac39b87c1092e 0x9bc3de87c907e6))) (q (q (w 0x4fc10883990f42 0xc963e887c70e7a 0xb3c4e483c11389 0x153463e8505038e) (w 0xfec37b87530086 0x1f1428684c904de 0x277a219c7a1007e 0x1134219448598c2)) (q (w 0xc94527815f0666 0xe643d0803f0f8a 0x2f6201fc13f069e 0x129c5f5413f9ba6) (w 0x57e3e8803f0f86 0x25f40c783790dd9 0x22cc4b0839712d2 0x129c6998d2718fa)))) (q (q (q (w 0xbac37b80430a9a 0x143452783fb0992 0x1e84137875302be 0xfc3e1846f0ee2) (w 0x62458481708087 0x11bc28985b11a4e 0x13f417b415f8992 0xbde610841f083a)) (q (w 0x12e2192c9b30c81 0x1dc4253815f05ee 0x10c3e886290422 0x1cdc01f87c308de) (w 0x31450f40438ea6 0x1d44c681330d06 0x283c0908d270706 0x12e420b8c2105ee))) (q (q (w 0x1d4c3e28771094e 0x1f0423780430e6e 0xfc3e187d10c52 0x108c4d48444807f) (w 0x57e3fe83a68087 0x162a108c0c91009 0x180a05fc0c1017e 0xcc40bc42f78672)) (q (w 0xd3e6e986c88663 0x2afa01fc03f0f99 0x3c44054399881e 0x10ce1b684d0874f) (w 0x169c141833f05f5 0x109417f80c285f7 0x20c58882130d3a 0x1e240a58089010e))))) (q (q (q (q (w 0x74418182128187 0x2240a380871622 0x51e03d80790f12 0xc0e3f081010d39) (w 0xcfe25184a91621 0x1e4061814702a2 0x4b4097807500f6 0x2c441bf8b988187)) (q (w 0x2f42244147883a 0x29c022837f0d3a 0x4bc03a807b028e 0xd1c043833f029a) (w 0x30c6dc8b1f05fa 0x1ec03c8789025a 0x26e04d8414817b 0x114061c41d10b5))) (q (q (w 0x1874096c69d001e 0x1ec03a80bd010e 0x12404d41478242 0x15c20180a68137) (w 0x94c12d824d0136 0x484007814702a6 0x1ec30e81350d3a 0xcfc04380bd00ea)) (q (w 0x1e43c48a5b00f6 0x11c44174057817a 0x1ec04e833f0972 0x10941a9882e813b) (w 0x29c20e8b1106fe 0x4a403d814d008a 0x15c06c869d0106 0x1ec19f809d00ea)))) (q (q (w 0x27603d833e80af 0x84c34e85ad0249 0x22404380831622 0x1d403d80790f12) (w 0x4b410940bd813a 0xfb40a98121023a 0x1e43c480bd02a2 0x2f604e807500f6)) (w 0x93404d841d014d 0x1e246dc821317ba 0x137 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,25389877416323669033009156),(4,119860593524869),(7,119860593524871),(8,127008962437301),(9,119860593524883),(10,824244503850303620),(12,1333091880732368901),(13,16979255381),(14,99143871148965503710101574),(18,936845489248256133),(24,14228693133),(27,1121514519010779269),(28,59244043621148172366184581),(30,309517050082194515588867760148),(31,1474612),(33,75263823598275124473905284),(37,1139528367697362984),(43,8412674650653580173412),(45,139103724535895),(47,9335079421529151479956),(54,11275468937),(55,71335183677961896652873934),(62,139104865665236),(64,761166616981053492),(70,115465624213971494951698470),(72,16913473660),(73,986372990856986758),(77,310374408907710647366370460787421337411684),(78,8412719686649853878372),(86,572025879065452597),(87,155037179535383),(88,9445872475962495828130),(94,8412571067862150652004),(95,75566202618122520841584795),(96,117661972979867),(97,7637740256174667792519),(101,92915846799445),(105,311994441502579288907440308268),(106,1612345298024521769),(114,626469297182805273467113865372),(120,963825851366547497),(123,9798992004),(124,446468079719961639672241948649217136410628),(132,1491011),(134,572025879065829463),(139,421967749017621098016838501415330152333316),(140,2064508),(141,1022623705040682107958867427347),(145,7342628389138786730116),(147,118761551593651),(157,5792975780109901430917),(159,129672383982181174655238150),(162,563017030409297997),(171,1540300897656692758),(172,623991906020796509971293847720),(173,1121523865061089461),(174,1337602078235050020),(175,4612172463818771497045),(176,1121523316177870989),(177,8523364137141049639047),(178,163),(179,114852565035843692616187925),(184,41875732761690161406468325499800363156),(185,1135045110847455431),(188,10773132750418941878276),(189,9187528014426543669428),(190,10773389486384832880644),(192,574474000741979680196495859848),(197,828761848849604741),(201,810742502202318980),(202,1026915284316102788),(203,11073994836),(204,1076479072627450006),(212,224857241894961),(215,262460819745340580137078677510),(216,10847144907794660253702),(217,126455716831369),(218,69124541326951119009055907090709102633),(228,71939646596776408078729384),(229,1035923583082487942),(231,4686036001307275018281),(232,1126021967331893405),(233,17181909207),(235,828762948898177174),(240,118761551274131),(241,7181353014),(243,1711436584656011315),(244,4612149944718371233828),(246,1040457422299537541),(252,8043735294171023548500),(253,1040450275608117380),(256,1580821747216007212),(258,1121524415219826873),(260,70126220951332925597876375),(261,1139547610224976085),(263,572025879065829446),(264,17614360242809067532587891706348871684),(265,102266259734690),(267,1387137825576951828),(268,1121527164602982526),(269,14020966716627682312237),(273,130870204740245898366582796),(277,3209981195944777252884),(281,466918917576539778911557072679715052404791),(285,13209264929289064030255),(286,1612358492500017239),(287,68726255485013),(288,1396146124410445839),(290,1130507972356915350),(291,1612345298024652847),(292,1819512527802261548),(295,7674620246167789863048),(298,69824827482120),(299,1044962122311254214),(300,3800421139084550152214),(303,99516339626118),(305,1819512527466668073),(308,1333121018059104264),(309,1657384041869320233),(314,12550807720),(315,118761551470739),(316,14021128846212858519629),(328,837769598330101906),(330,216060075130907),(331,2576140874392338483305826174320684),(332,7748727289405614060789395989651518),(338,837771247731761301),(342,1040450275608510671),(349,63144820938417884861338463624692416516),(350,67103315912816914985099409),(354,1616862092596797462),(355,8560329705974331457670),(361,574473397570477072627467960454),(369,101717107875892),(374,9224371949235441213587),(375,4237642542518148006276986089592617838142046249),(378,3800421139085556785172),(379,14352044305545041469484),(380,999899184713875598),(381,15385156547615750807578),(384,69825901232195),(385,68916630855254316833341540),(386,999899184512549006),(388,1153040266292748433),(389,139102583488597),(390,1139534965237276850),(392,6652877963395630028434681800736772),(400,8449455563656137965702),(401,118761551339653),(402,262468980437398880948345544710),(406,4624924244111641252486258747547796),(408,56494238554698649290322470890641629188),(415,125359292514404),(420,16644825292),(423,1580810202880581638),(425,136903493566660),(427,2576170584952838601561957374214188),(429,10921436354321060249608),(430,1135045110847193262),(431,950348591616016516),(432,124804368744580),(435,11275468849),(441,11953940565911115702276),(443,972894631258914949),(446,116561924366468),(447,125358017388676),(448,125358554259588),(456,69824827482160),(458,2576175537922954692967351248764976),(460,15436669071),(463,126458200178887),(464,65289927286972264288927876),(465,126457663250566),(467,963886875268530217),(469,122604070035511),(471,8518926508086523029208359307296816),(472,202317522141225),(476,86321596039229),(477,1121523315305283753),(478,4058770140507771895876),(479,15053020595190753755202),(481,309517049787042102961596702726),(483,180325276237845),(484,3136252770294190866452),(486,1121496924677128340),(487,986377388634980484),(488,7822306793146197016708),(490,11953940565911451246596),(492,307042076661112990063823175724),(494,572025879401029680),(496,126941195970631135958433804),(505,21104030006664844918575517724721012784),(506,8449626707038511014036),(507,202317387915312),(509,15533280033379619045417),(510,936828446482432135),(512,227057674674255),(516,932341889620869256),(535,981902380739747986),(537,1603340847750594565),(541,68726255427637),(544,1134976382108344361),(547,74962182506742967994728631),(551,1026939476592181452),(556,18135842865286575351300104),(559,14430150839),(560,56498437050630548799225315451253964806),(572,8191327264454120448133),(574,1387141674538803220),(576,69823915677937673894011027),(577,38386863039906499495591956),(578,517249969381977045912643056760193598996524),(583,32039965719555534293139522),(584,589329584920792282746161872918),(585,4058747614810637525014),(586,227055460081686),(603,139104932839640),(611,222108194734179),(615,1139547610292068500),(621,1139547610292068540),(624,1139527816062607517),(631,9335097462319832473769),(633,63140865403068533716297291064681062446),(635,3800484181234002763814),(637,120407060562062),(638,120411020517511),(652,139104932765844),(653,4686022490507923087430),(658,202865264607273),(659,1031448570488528965),(660,1121523313090568342),(661,14056914439506230026281),(674,120411020501140),(675,138554371768492),(676,1031444175731146949),(677,138554371571884),(684,1076487318427582614),(685,33551491928950896100589612),(687,463918595073040422),(689,69521425950598187573166215),(690,16040706222),(696,60478508810281),(702,1711436585126035509),(721,4612240021110173220910),(727,138555311210682),(731,1769950940997263366),(734,37783433323425291303231529),(737,981902930293694548),(739,229254953082900),(743,841836707325581754763187863572),(744,155037515333659),(746,1950128461331210262),(749,120411020501188),(750,572025877991907383),(754,1616862093603823717),(755,1769950938648330244),(756,1787965337157812228),(757,69825901346903),(758,15237235799160585879571),(759,1823994134176776196),(760,1842008532686258180),(761,1121523316177617062),(762,15385147558008749203476),(763,4612235508165166727188),(764,14094753694022032130095),(765,4612100396326377136148),(766,11363757328498919055401),(770,2150187974379703077300932383662086),(771,1026918033095172228),(775,486444290798125097),(777,3514649),(778,3547417),(779,8818381432431905480840),(780,3318043),(781,3350811),(782,117110606110867),(783,1319612968828518444),(785,3350821),(787,3252519),(789,3350823),(792,126039962567257065372590100),(793,8560320698774472663204),(795,202318663221295),(796,128452426897000134244352014),(797,124826092160020613624643610),(798,1783483730447679532),(799,14352044320389790793794),(800,1819512527466643500),(801,1842030525603495980),(802,14499618272979467206722),(803,75264192600711142965428359),(804,14942340130748496445506),(806,8412674667698426544285),(807,3121461),(810,7674638246272312606846),(811,2287643989510520619030),(813,3449143),(816,3547447),(817,1932099771653791756),(818,15237560095721850101786),(819,218259904036963),(825,3547457),(826,3252549),(827,69520245214845787398389897),(828,591805464999363113123472277638),(834,180876911181865),(835,3481929),(836,2941257),(838,115461677083684206663426110),(839,16913375373),(840,14610298737421724516418),(841,229256362475570),(842,92917188976725),(843,229254953082933),(845,756685010740740136),(846,1026900988382969956),(848,9445872495206566756540),(849,56630687752233),(853,229261395533844),(855,3449175),(857,2576128491667288936085707345502254),(859,8560329705974398378119),(861,574474000446768720773330813060),(862,1035897189366685737),(863,80273342496894),(864,202317387923517),(866,1035947774888738918),(867,963850593599782998),(869,819735405523927094),(870,229260389679211),(872,80274013601924),(874,118761685901511),(875,3449189),(876,3481957),(879,9187505485982911357012),(881,3449191),(882,3481959),(886,1121523316177797284),(887,574474001701354503711619473574),(888,140754133057740),(892,3481969),(893,138554371514557),(896,262470492369526738817313333252),(898,51177427936563469212387987540404125700),(899,6789217066326523355284),(900,136354073264332),(901,8560329705973257527465),(902,4686036001307274739760),(903,131406002446487),(904,139105000169660),(906,209464347951152),(907,1153060609606844620),(912,3137893),(913,1135037410306138260),(920,828762948898046100),(925,936844941103079560),(934,68915560935096890141343805),(940,125352781979717),(949,1121500773102297223),(951,15053034108739421585474),(953,1878069770868924493),(955,999917878962176135),(959,1261054627659563013),(961,1153060607123431581),(963,76473782494087081736028317),(965,4612077878327904739348),(966,1333091880732508167),(967,1040455772629491847),(968,14020088513048997437500),(970,3210012724991399206932),(972,17181638863),(974,1477228511097069575),(979,229253879201845),(985,14430150864),(997,1531292599561445461),(1001,8781695141208057848015),(1002,846777897163571333),(1008,117110270566547),(1015,140752388219025),(1019,229253879201812),(1020,32039855025580842439712786),(1021,1261054626384470024),(1024,136349240836228),(1026,2150190453584585897409895756611588),(1033,126451018555440),(1040,37782953658532082238308398),(1046,139104932790487),(1051,210015244632123),(1056,1819524075560099884),(1058,6247244631740855176926266120110086),(1060,1657394487230062640),(1064,188023401332823),(1065,855785096552554646),(1066,262470492295739762522475110406),(1067,1720444885033271358),(1068,9297969755651077996684),(1070,3416421),(1071,3023205),(1072,1387155418501308469),(1073,1387155418501275701),(1074,3383639),(1076,3383607),(1077,3416445),(1078,69825901322327),(1080,1720444884832018494),(1083,1787965339640979460),(1085,162730942472230),(1086,17181663440),(1087,1396149973036736534),(1088,3383679),(1089,3137917),(1091,14056914439506230026321),(1092,4686036004056188289104),(1094,1612358492500041815),(1095,4685743240939995267092),(1096,32040039506532928642973762),(1097,3800421139085556629524),(1098,67102135271651103778979985),(1100,3416405),(1101,1441220604396478505),(1102,3449173),(1103,136903627784342),(1104,1720444884831944759),(1105,3137857),(1106,4686036001307274739750),(1107,4686036001305194381350),(1108,1771072098453525004296),(1109,210563859578960),(1110,3984951637365066612804),(1111,1130528865292820684),(1112,262470492037476332793191841836),(1114,846777897163399315),(1115,4686036005155565453360),(1116,423386195205193736),(1118,118211795656861),(1119,1153060609606459549),(1120,1044962122310688903),(1121,3416373),(1122,981897982155833478),(1123,1121523316176773159),(1124,927853683961716870),(1125,633901773084893518285124313237),(1126,70126220964851420994281604),(1127,537330359618613449152261136518),(1128,8781695141206178586793),(1129,138551150108828),(1130,19864559652),(1131,3514709),(1133,1153058409375244457),(1134,9335173953133142679572),(1135,3383655),(1136,1396214294936739878),(1137,950360688727212182),(1138,1139532766213980314),(1139,4686036005155095838768),(1140,139104932765880),(1141,3121509),(1142,1391681012522254396),(1143,37783433282875301464145940),(1144,138555311251631),(1145,3121463),(1146,1396185707164614678),(1147,1396185707164614694),(1148,68725651447861),(1149,1153060608130351317),(1150,76169374120719644240347284),(1151,139104060145843),(1152,1017933926738911410),(1153,1400688211777126460),(1154,77380587557302186171629781),(1155,153937466523655),(1156,3449161),(1157,1400689311288770615),(1158,1153060609606844625),(1159,76170886956420412948971652),(1160,9298203974172413624516),(1161,76170886956420411069636741),(1162,1139514621721690274),(1163,3449129),(1164,1387141674270367780),(1165,11990861078954968186946),(1166,1387141674135879699),(1167,1711436584253612092),(1168,2793801),(1169,1126021967331868829),(1170,9335097462319832735908),(1171,38387896273771049448300582),(1172,1396149973036736550),(1173,1139514621251829917),(1174,414377900331532296),(1175,229254349103172),(1176,1153060608130375884),(1177,1040432681274720391),(1178,3121495),(1179,3514711),(1180,38388006738039069622050836),(1181,3210116313280722427957),(1182,572025879065452585),(1183,9187302802008508219542),(1184,9334881264245931221125),(1185,1396185707164639270),(1186,1139536064413335652),(1187,1387177408264028180),(1188,9445759906315595030628),(1189,186925366026317),(1190,1139510222064353420),(1191,19864559654),(1192,1711437685778587740),(1193,169876023050248),(1194,1261055728110870548),(1195,208915598884909),(1196,1711436586065240109),(1198,633901773121796015282944852148),(1199,4686022494356817502246),(1200,120411020517526),(1202,186923755470933),(1203,851279296895164548),(1204,67102135280663800927461526),(1205,180324605132841),(1207,1026920776303419446),(1208,1878069772278210637),(1209,1130522268155822230),(1210,819754093932625941),(1211,846777897297813668),(1212,4686036001304657494064),(1213,3547433),(1215,3547445),(1216,8449437548707872874653),(1217,1121496924677243028),(1218,100615448461438),(1219,6641584539998488272936),(1220,114861087508179586625601596),(1221,851279847053607069),(1223,626467786025566774630070681732),(1224,1121523864993980597),(1225,3210116312180875141140),(1226,122060287893649),(1227,2924841),(1228,1121499673590669445),(1229,92370050818182),(1230,828761849185280148),(1231,1860056472005361702),(1232,2695449),(1235,8376897636800509402816334543626284),(1237,1121499673590669476),(1238,65894242622850078675615876),(1239,1121500773102297238),(1240,9335097462319832473764),(1241,1824004582758588422),(1243,3394592769463074234388),(1244,3481897),(1246,154487222747158),(1247,3210048751039303434262),(1248,1720444884832018526),(1251,1121523315305259177),(1252,117661570228358),(1253,1477237308465381417),(1254,118761551708181),(1255,8560320698775009263749),(1256,93394205601241853764010037),(1257,63140905975320217807264678207371460649),(1258,1711436586065690677),(1259,103915728519336),(1260,8781695141208057888974),(1261,7674638263315883761806),(1262,1031443076219117701),(1264,1126024165952250003),(1265,180325276221481),(1266,139103657238630),(1267,828762948695810071),(1268,1044962122512515238),(1269,1711436586065633340),(1270,120409140994196),(1271,122055791108238),(1272,16980582615),(1273,1153040266292240468),(1274,113260906021007),(1275,4686036004056188305456),(1276,1720444885033271351),(1277,9445854492903893410006),(1278,1612345298226176079),(1280,1121523316177813670),(1281,1153058409375260841),(1282,1153058409375260853),(1283,936857034120347781),(1284,4686036000206689370148),(1285,14497276112),(1286,8449613206687674122437),(1287,120411020517574),(1289,186923755413524),(1291,6896281737245057883437319374520340),(1292,24696938544),(1293,1139536064345866327),(1294,9335020874733257367686),(1296,999885439006564494),(1297,846777897162416149),(1298,16040648878),(1299,940927525705320017646215143444),(1300,118761685901457),(1301,8449568153646822473861),(1302,139104932921557),(1303,180871139328008),(1305,4058770141607283261478),(1307,999903581216817175),(1308,1031443076219510932),(1309,4058770141607484588068),(1310,1860056472005165118),(1311,228701640138788),(1312,139103723774005),(1313,140751985631440),(1314,1261054628465025046),(1315,140752186966231),(1316,69825297309751),(1317,1711436586065436741),(1318,1040455766186188839),(1319,1121523316177961144),(1320,1400679964164792358),(1321,841876607301413202392781594692),(1322,8523251547150365376687),(1323,936861431831044165),(1324,846777897163235461),(1326,105014636109975),(1327,1035944471051493460),(1328,4686036004055449993264),(1329,1022420481855627428),(1330,180333128056840),(1331,1022418282630906004),(1332,77380587534759446472622237),(1333,9298203974172413665476),(1334,8523224525002509566087),(1335,1720444883556851799),(1336,1612349146651090982),(1338,99143871148965503038455812),(1339,8449437547608159715461),(1340,2150098843603716459575852614696964),(1342,828762948898250902),(1343,950360688592978068),(1344,1153058409173942441),(1345,8560320698775210991749),(1346,1612349146651205670),(1347,180872884330534),(1348,1657394489109307440),(1349,999900284628361366),(1350,846767450192248965),(1351,71335036027438216833499268),(1352,100066832932904),(1353,97318457376933),(1354,1711437685778513980),(1355,101167352012950),(1356,792725353370058887),(1357,116558702747783),(1358,1153060607526084765),(1359,572013783833567273),(1360,623993417214851902772849442952),(1361,1130534363857469606),(1362,1720444885033402430),(1363,1130533264211607716),(1365,14631444606),(1366,70126147164347284642439316),(1367,139102919516317),(1368,118209647976595),(1370,170428463505427),(1371,122115601665565293843791916),(1372,136903627808930),(1374,1040432681274671254),(1376,13208332681418425950249),(1378,972894631594729629),(1379,972894631594729605),(1380,196821105041475),(1381,1612358492500041798),(1383,64381498707634834069553192),(1384,119860593524862),(1385,779215654804922503),(1386,812187196989031196101783388166),(1387,3137817),(1389,1612358492499927091),(1390,208924121587772),(1391,1711437685778587708),(1392,114857251049340193007632444),(1393,8412674679793524318365),(1394,208915598639163),(1395,136353871487108),(1396,846789071945633084276749123606),(1397,9150431836806961201300),(1399,13134568224769045602309),(1400,1139542110049312935),(1401,108210298408848794422067255),(1402,9335097462319832539309),(1403,1153060606586691772),(1404,127558852722851),(1405,114861087508179586625798212),(1406,1153058408301519029),(1407,5963283469650676715366618245554181),(1408,63638818702590038332034387890814468102),(1409,1603340847884836949),(1411,113812205387921),(1412,8560320698774942154901),(1413,55531041890345),(1414,108312969494662),(1416,1026940575633997924),(1417,1333121018260430853),(1418,1842008535035191302),(1419,61147003097276738521830034948630118444),(1421,195720251220053),(1422,1720444884026376251),(1423,105016045478050),(1425,1878070871991222332),(1426,16040845486),(1427,1044961022799651021),(1428,8560329705974935371911),(1431,1715930838434857028),(1432,67798376576661560823769888034120122434),(1433,999917878961037335),(1434,202318662983721),(1435,188022327394323),(1436,1445725307562082351),(1437,626460531585038723286136234129),(1438,1026940575633998021),(1439,125358352932996),(1440,136903627808916),(1442,1040435979809603719),(1443,14462706768234515324934),(1444,3726634162789846163476),(1445,188023401275411),(1446,7047480483959836647565),(1447,564557484106178380711255556244),(1448,4685743240939995267094),(1449,572013783363805206),(1450,767549121592844646420087619588),(1451,70126220951332925597876358),(1453,69823657410009289765077124),(1454,1720444885033402462),(1455,923341288241266833),(1456,936845491261546636),(1459,227056064061447),(1463,1603350193599430733),(1464,55314702657000102192881759),(1466,1396172513025081391),(1467,421967749342159459622661963987299036446724),(1468,13209345994085242626116),(1469,756661368556019752),(1470,202317387923497),(1471,7969876231689610100788),(1473,8377090783557078043459013038497862),(1474,139104932790456),(1475,9335174024063388131496),(1476,227056064118871),(1477,196819494387791),(1478,1720444883556876350),(1480,1049447026616762533),(1481,6198786132583686111272),(1482,68915560935102388437680260),(1483,1139548160047677613),(1484,120410819035284),(1485,1121526065091354820),(1486,824251100920053800),(1487,6678478045741919027240),(1488,9187519006128649724039),(1489,119860794368126),(1490,69520245219352135872135336),(1491,1153058409308528824),(1492,6936846556150277352341345514569732),(1493,1603350193733673028),(1495,118761551708229),(1496,463926292660912148),(1497,227054990180374),(1498,1035925232349929606),(1499,463918595743858696),(1500,14698610896),(1502,14497210513),(1503,4686036001304523235376),(1504,1004389038701052044),(1506,188022327394359),(1507,1126026915805282482),(1508,1387141674270367764),(1509,118761148891286),(1510,4501446939737518915604),(1511,68726255165481),(1512,118761551708293),(1513,65969227100266819955277148344132378645),(1514,1040453574143393927),(1515,15385134050507932082197),(1516,1932092074602184724),(1517,15906668685),(1518,131404458836150),(1519,117110136283262),(1520,9187523510829668032647),(1521,113812205592726),(1523,202324166713454),(1524,126457663250599),(1526,8523224525002509721750),(1527,30528992813381748808515604),(1529,1153057858948612308),(1530,75264155684703895750516887),(1533,4685959440113609506864),(1534,227056064061495),(1535,98967322140813),(1536,1396185707164639254),(1537,8486502191785355755703),(1538,391851655052058632),(1539,14899937361),(1540,1950128461331185702),(1541,1720444884832075831),(1542,1153058409308528856),(1543,1616862088905768998),(1544,837766848812695697),(1545,9445872502350774812829),(1546,999918978540380286),(1547,1135037410843009172),(1550,17181630672),(1551,923324245609709713),(1553,1396185709312139317),(1554,138554371571901),(1555,175926021685289),(1556,16040706225),(1557,886464203846024866999950450725),(1558,3800443658184346230804),(1561,71335183677961894102401192),(1562,2576175536713844248268402881511446),(1563,1040457421293019305),(1564,1711436585126060123),(1565,9187437916045448609949),(1568,9335034403677772824780),(1571,71939609662750368669941926),(1572,1035947775090065607),(1574,1612349146651205719),(1575,56630687752199),(1576,1603336999258464292),(1577,4686036004056054071381),(1579,136354073288849),(1580,136351858475049),(1581,5213195832101848433809075872383144),(1582,233649442463782),(1583,1121523865061089449),(1584,2535563671855448907461402672087084),(1585,16644710605),(1586,140754133106773),(1587,138003005079700),(1589,38085074455495893286748226),(1590,567505785891438668),(1591,188023401275414),(1592,1040450275608510599),(1593,824256600089084054),(1594,14430150852),(1595,2576175536713622981926657091674158),(1596,76170886956420412948643997),(1597,1711436586065559597),(1598,1121527164602982598),(1600,127008090284179),(1601,1720444884026613847),(1602,2576128491667288936085707345477676),(1603,8449590689239293116622),(1605,119860794368133),(1607,1121522215793647785),(1609,484580037223544979833145699940831188074540),(1610,252559716987521837668862312452),(1611,12876304794493026664514),(1612,1612345298024448007),(1614,71939646596753318401589398),(1616,8412679160296561352741),(1617,999917878962077875),(1618,122060287877265),(1619,139104932782264),(1620,9445872504003733766317),(1621,124833028351988749761298454),(1624,8560118009301034123397),(1625,140754468831411),(1626,116558701961237),(1627,130303739011220),(1629,549710667369995814319500083332),(1630,180877045629008),(1631,8707908163811694452869),(1632,67103352950414751847989380),(1633,4686036000205011607600),(1634,846777347407683748),(1635,8560329705974398263431),(1636,1914099667869425712),(1637,1842020080779714564),(1640,1071984270166999079),(1642,10920927384338698674184),(1643,1071984270166999175),(1644,1720444885033345118),(1645,21104030009140724628202379155176013868),(1646,1720444885033345086),(1648,1153058409174180009),(1649,1139528367697477686),(1650,1873557925038669911),(1651,1612349146651090995),(1652,1477237308465479748),(1653,1441220604396478512),(1654,116561924366485),(1655,1657393389731881008),(1656,175930249560109),(1657,202317522141229),(1658,1540282755446136851),(1659,819750800968704151),(1660,815249400095998013),(1661,999908530898452615),(1662,4686036001304657494057),(1663,999903582089298055),(1664,14094924830806597222462),(1665,1477236208819552297),(1666,1121515618052923526),(1667,67103352950426848959185046),(1668,180326148710470),(1669,1603336999258267693),(1671,197369115754501),(1673,1711436585126027349),(1674,1153058409173934249),(1675,886432171481282706975266553959),(1676,32947139713126520442175554),(1677,162730942472228),(1678,7674552679528794226821),(1679,4686036000205011607593),(1681,126457864577158),(1682,1612356293946564646),(1683,8523395679932774629508),(1686,1531274456545263621),(1687,1261055727171174407),(1688,202316515500080),(1690,123625283092460845251313668),(1692,14094852773214035828815),(1693,1720444884026351671),(1694,180325276221445),(1696,591805464999363113123472277637),(1699,2150098842696874520912291057254404),(1700,140751985549457),(1701,208915598762037),(1702,1153057858948612181),(1703,999919526551462030),(1704,123314344715807602564980802),(1705,846783026873813153361846001668),(1706,1387164214124453908),(1708,14905446623357811671084),(1709,208915598770235),(1710,999917328870719671),(1713,202317387915335),(1714,1387137825308483604),(1715,10920963408737201324040),(1716,1720444882952634415),(1717,1026889989977710633),(1718,7305658333200229924999),(1719,5132024103121443089840328007811204),(1720,5132024103121443089840328007811207),(1721,218257487446025),(1722,119688268305299409180672066),(1723,1711436585126035507),(1724,571997517344345888979043000482),(1725,77380587431177754084917405),(1726,1040432131183337622),(1729,9335178526560819060884),(1730,981897982156128310),(1732,3800484193329906098198),(1735,1878069771003273284),(1736,981897982156013608),(1737,59243416400319521383055493),(1741,936845489248239751),(1742,188022327271431),(1743,1603338098971279396),(1744,12618608899682665685014),(1745,1026919677798555669),(1747,1603350193599184932),(1748,1121518367436087458),(1749,15385147566807593812028),(1750,792729751416569992),(1752,16040706239),(1753,9334836216703174738065),(1754,14315123785353289572356),(1755,1031427681043259561),(1756,105015642783906),(1758,2576135922632292076293463875248172),(1759,6267579042081335271672296522612780),(1760,227055460081734),(1764,70126147164364327542497429),(1767,76171477184669074957459511),(1768,9334836222201068494996),(1769,1842018981268070406),(1772,32039855016569794759639046),(1775,1720444884831682607),(1778,1000371018179327176932072439861),(1784,1860056473280561207),(1787,136351724003460),(1790,1400667318572466196),(1793,1121522215793655977),(1794,75264155684703894810968198),(1796,1044962122310992038),(1800,14942254549157745410052),(1807,1715941285405974590)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753263 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cac4b8813f077d 0x10542a685d70e4a 0x167c524841d0932 0x40c40d801b1062) (w 0x83467d830501d6 0x1fc441583f10136 0x20cc6dc87db0666 0x368204dc03b0f12)) (q (w 0x37f42b282330a16 0x4d424380c50b0a 0x83417982fd060e 0x48404e87f11056) (w 0x203400d88310b3e 0x20cc6dc87db00ae 0x2c443c48079017a 0x86c242412580f6))) (q (q (w 0xafc338871d0506 0xf82096cdfd17b2 0x35d429a8435113a 0x374c6ec85e9077e) (w 0x105c09680c9019e 0x84c11b824d014e 0x167c524849b024a 0x14440d801b1062)) (q (w 0x3ac081804500a6 0x2c4423a8121029a 0x1fc4415803b0136 0x15c406807b00e2) (w 0x36e43ed8333013a 0x1e2403c80bd1066 0x1a8c04087ac80a3 0x2a8c176409b9056)))) (q (q (q (w 0x2f74053841d1392 0x1ac5a7831f163e 0x2ec03a807b14ba 0x20ac04d88290196) (w 0x34403a869d0f12 0x26e40d87db1b46 0x1cac2eb82430259 0x26c6fe82c317b2)) (q (w 0x167c52484990936 0x3f440d801b1062 0x27bc08e814d01d6 0x1fc441580510d3a) (w 0x27403a8057101a 0x20cc6dc87db0666 0x1463c48079017a 0x1a742168307090d))) (q (q (w 0x20c0a08b110426 0x2f40288089010e 0x1e403d8075013a 0xc1c49140518f12) (w 0x52404387890426 0xffc6ef88b080af 0x22c204dc8570bae 0x354c229409d84ce)) (q (w 0x227c40d809d0936 0x1abc1a88023105e 0x1c9439386730fee 0x20ac430809b0e5a) (w 0xa8447c848b0fe2 0x20c42ce830f13a2 0x239417681371066 0x2c4423a8057042a))))) (q (q (q (q (w 0x224199811d00a2 0x203405c80c50292 0x15e06b803f01b2 0xbf41098231151d) (w 0x36402b841f026e 0x21c08e80510f12 0x15e08e80510266 0x2c7c052841f067d)) (q (w 0x1e2402b814d026e 0x4ca02bc11d00a2 0x14402b809b8166 0x14404d4057823a) (w 0x5ac1e4409b823a 0x215c3fc86491082 0x219444084511a72 0x275452b84388173))) (q (q (w 0x1eb405c87130d3e 0x12243ed82db05ce 0x167c47c8a49105e 0x206c41983d3083e) (w 0x2dc40684a7067e 0x20c409980c501b2 0x21c4c5892b007e 0x26c0a7814b092e)) (q (w 0x1443f887891056 0xc3c02b811d0156 0x15e028811d026e 0xfbc0748cb70a8d) (w 0x15c0288381083e 0xcfc2d882930862 0x26e253881a80af 0x15e02b88310036)))) (q (q (q (w 0x113a055c6a31051 0x351a05cc42308d6 0x36407b40bb850a 0x128c49140bd81be) (w 0x6ac11d8638824b 0x4b61a082410aba 0x36b209fc3151791 0x3da0a0c1cb176a)) (q (w 0x51e08380ff81fe 0x526023804505bd 0x3812119c00b1a09 0xcc0ee80e90016) (w 0x11c428684c91612 0x2c33c81c88477 0xcc0c980e90406 0x8ec584850d0992))) (q (q (w 0x3724238850d0992 0x11c428684c9089a 0x8ec23787d88477 0x2c2439187548477) (w 0x95c25989c91b52 0x79439c84090152 0x30343ba85f3037e 0x1394114868f0406)) (q (w 0x143426484ef0306 0x152a0f2ca4f05d2 0x132437684e506ea 0x36fc3ec42418a1a) (w 0x23c438f8da912ae 0xa941508bc712fe 0x4242128445018a 0x15340b487df0eea)))))) (q (q (q (q (q (w 0x14342828a25041a 0xc640ee8a010992 0x167c52782e9007e 0xa82121c7e70fca) (w 0x314126c9d50c9e 0x36140378a390a5a 0x1f9418c859f0486 0x5a43f382e9007e)) (q (w 0x7742828a01081a 0x90e264850d149e 0x12040f080e500dd 0x16c3ec8cc701ee) (w 0x2804282840d0486 0xba428684c903ba 0x162a072c1ed149e 0x108c5a080f7016e))) (q (q (w 0x170402d87d9198e 0x7b407284e50482 0xba4606850d0992 0x152a05bc1e5149e) (w 0x1bb427283e90bbe 0x794606850d0992 0x7962ef8c0c81cb 0x255c6df81fb0fb1)) (q (w 0x167c150897f0e3e 0x15340f287e50632 0x5a40c481dd0a0a 0x2dc3eb897501ca) (w 0x42428684c90fce 0xba401f87df0eea 0xbac52740b7949e 0x4e20f2c0b701cb)))) (q (q (q (w 0xfa437682ab054e 0x4e20f6c68f0a96 0xaac0fdc2a70062 0x143426484e309ca) (w 0x33dc2ac4243949e 0x80c0e485f30aca 0x1434264824303da 0x7943aa8a4f016e)) (q (w 0x12a4104830483db 0x36141cd878f011e 0x78422286cb084a 0x1d540708a3913ba) (w 0x7b405b850d0992 0x2de60685df03ca 0x338a0f2c2910619 0x7b605b847108de))) (q (q (w 0xdf427281911865 0x27241e089110a96 0x14142818203038a 0x13920e2c4c90392) (w 0x1d5429684e303f6 0x9bc1fd86f70ade 0x7142a687a30992 0x8ec286847108de)) (q (w 0xbac0f680b7174e 0x14c0a941fb974e 0x36c4682825d0477 0x564121c40d144a) (w 0x14340e281fb0962 0x2dc238846f03da 0x11bc3eb87d90196 0x2de05b87df08e2))))) (q (q (q (q (w 0x10f20f6c50d1199 0x132454141fb9242 0x13244f080f70a1a 0xa965fa8528850b) (w 0xa92179c54b1865 0x6f46478c370dde 0xbf628684c905ce 0x2f1a183c2cf0331)) (q (w 0x1adc586828f0856 0xb1a186c50d0992 0x8bc0c983c10006 0x13245cd86ed1222) (w 0xfec38c42c78a1a 0x5721e4c26f13aa 0x9bc1e48d1b0af2 0x9320aec03f0632))) (q (q (w 0x93618c80d10b3e 0x1bb40b4815d0121 0x5760088b9b0a5a 0x5743d4824d0f71) (w 0x5a4296803f0122 0x2e6c1178193006e 0x291a01bc6ed0022 0x240aec5df08de)) (q (w 0x2e6c11781930a7e 0xdc1cb86ed0022 0x11bc1838a4e806f 0xdc283850304ae) (w 0x2201bc50d0992 0x177c2d7424d86f2 0xfa42c58c33040e 0x93407b837d0856)))) (q (q (q (w 0x293c16489610a92 0xdc00886b7181a 0x140c1cb8505020a 0xc1e23784c90a1a) (w 0xc341018a2512e5 0x143426484e51866 0x80c512430d8022 0xfa42ef82f304ae)) (q (w 0x11bc6068199061a 0x132401b8105060e 0xde05b80110a1a 0xa142c580c102a9) (w 0xb2416584110826 0x17cc2b2835d1742 0x3061018207144a 0x293c26485df05e6))) (q (q (w 0xfa460680110a1a 0x6640608c328333 0x293c60684c90bbe 0x2752060c0110a1a) (w 0x1c3c50041998af2 0x30652780c1059e 0x243a165c011058d 0x162c142842f000a)) (q (w 0xf2c17982070b5e 0x71c16489c90782 0xb2c06085050a06 0x13246068a4f0bbe) (w 0x54a060c0110a1a 0x162c142c2d505a2 0x14103842f0b5e 0x103c205837d05e6))))))) (q (q (q (q (q (q (w 0x341416383c10796 0x71c281801108e2 0x304264850d0a0a 0x10bc1428bc68593) (w 0x243c103800506ba 0xf2c208841305e6 0x141c12b81c30782 0x11c4008850d0992)) (q (w 0x30cc1f482f28387 0xb1c0e18a250406 0xb24008850d0992 0x70e05b80370182) (w 0x1a0c1ad88c70765 0x1eac03287a70c5e 0xa82142c80b06c6 0x18bc3ae88c30772))) (q (q (w 0x5a45ff803303b6 0x19414286ed131e 0x9bc238880b01a2 0x3040e1805b0f56) (w 0xfc28684c9006e 0x2dc17e80b70022 0x1c2c22d82a4806f 0xb9c16c82df0b0e)) (q (w 0x2de2888c5f037a 0x9c03481350e5d 0x3ec09e818106c2 0xb9c2c38bed0202) (w 0x144405b8165163e 0x96c512870b0183 0x1aea09ec511016e 0x4f465881f7008a)))) (q (q (q (w 0x161c5f681bd02ca 0x2dc12d8a250e16 0x48a05bc2e70a22 0xb9c0b280c11962) (w 0x32740298511037a 0x6f405b88d10a0a 0x1f6205bc51105ce 0x11c423787d70196)) (q (w 0x10e2060c0b70fbe 0x2112065c97512de 0x301c1db4123920e 0x112c2298363092e) (w 0x48c06281110216 0x32c3eb84230fb2 0x1f6c3ef81090c6e 0x227448486f9007e))) (q (q (w 0x1c6c30a897f10ca 0x275438f87130e32 0x1f942cf852f0632 0xba42ef87e7007e) (w 0x1f6c28883bb0b2a 0x4f605b80c1006e 0x13420c0c9cd0539 0x1f5c0c0857b175e)) (q (w 0x25fc44e86d70196 0xc644ea871f0e32 0x1f9c3f2859f0a5e 0xba401f85950bbe) (w 0x1f6c060813d0776 0x2de01b8511016e 0xc3c1b18b2f15bd 0x384326844b0fce))))) (q (q (q (q (w 0x3063ed852f0eaa 0x15ba065c2eb08e2 0x1be443d896b149a 0x1c6438d897b1212) (w 0x193418789eb0e3e 0x1e8c070844b06c6 0x4f63aa87db0a5e 0x1e8c01b826f08e2)) (q (w 0x32c2bb84c305d6 0x2bda065c037016e 0x146405c8c750552 0x286c17587d90bbe) (w 0x32c3f28037016e 0x291c6a48d848173 0x1ce43ec846f0612 0x60620f8a0a8197))) (q (q (w 0xab423385850411 0x36120e1c397094a 0x105c34241818302 0x12841c184b912d6) (w 0x14bc0e18181141e 0x32c2ef858f0fca 0x1e8c4b7846f0e72 0x1f5c01b87db016e)) (q (w 0xbaa065c7d90172 0x2c4c03941818526 0x5b438f897b0446 0x22c4300831b12ae) (w 0xf742aa85570c7e 0x14bc137859f072a 0x6c08c84890916 0xdc11f87da80e7)))) (q (q (q (w 0x1f9a0fbc01b0232 0x1f5c06581f700e6 0x1f6c3ef81090172 0x1ce05b87a3006e) (w 0x262405cc0c50e99 0x1d5442e886b0b8e 0x1f7c084852f036a 0x1f6c585803f06d2)) (q (w 0x338a065c4190f46 0x32c3f281f7994e 0x7da065c431006e 0x14bc30741f78862) (w 0x1f6c06581f70fca 0x1cc05b87a3006e 0x304261813c8197 0x9bc23887e70b3e))) (q (q (w 0x2dc3d18bcf007e 0x32c3eb88e90fca 0x1ce01b87db00e6 0x235c36c871d1311) (w 0xc6c32140c18d4a 0xda40608a128197 0x66414e40c18a5e 0xc6431b8122827b)) (q (w 0x2f3c3d287b10a5e 0x1be422f87ab0f72 0x1c7c38d861512fe 0x2b7c3dc4199979e) (w 0x6665e783190332 0x7de20e841f1679 0x215c2298e111081 0x5d40fb84b9092e)))))) (q (q (q (q (q (w 0xd8c3d287b11b4e 0x1b5c389888110ca 0xc6456f87350e32 0x1eac21287b9179e) (w 0x31c5a084450896 0x11c40cc80c5019a 0x6665e7843b0f52 0xff42c3858f1181)) (q (w 0xccc3a18b4505be 0x130441984970906 0x3dc0e383030972 0xf8c1f5847103c2) (w 0x2f44222837f018a 0xc64238826f06a6 0x230430b850483ef 0x238c6be83430b1e))) (q (q (w 0x16240e38101168a 0xcfc25c42098b0a 0x1a7406f83771916 0x11c40f089490412) (w 0x7de0fb84250e86 0x22c44208b3919d5 0x3592104c6490b3e 0x9fc10489570c9e)) (q (w 0xe446ba8667179a 0xc6441982098b3e 0x344137882b0fe2 0x13b447c84890916) (w 0x51c02b8b5a8447 0x41423c405782ca 0x206c02b8147894e 0x1d0c0fb880d0446)))) (q (q (q (w 0x9bc18c820880af 0x206c41984890916 0x34402b846f11f2 0x20ac3d681f7101a) (w 0xdc27681990fe2 0xcb202bc073016e 0xb942388c3b01c2 0xc3c5044199850e)) (q (w 0xb944c182b102d2 0x24cc12f41f7850e 0xa1c3dc81f70413 0x6643d482e50f5a) (w 0x19b448b88d48333 0x262c52a8333184e 0x260c1588169061e 0x8241728165050e))) (q (q (w 0xfc17282870332 0x2dc039803700ae 0xa1c172893280af 0x38c19189828333) (w 0x11c413b819901ee 0x1d6c1b48da68333 0x754317885d0ebe 0x23f40b482d90336)) (q (w 0xa1c17285b11306 0x30436f41d584de 0x75a0fbc75f0eba 0x129c082846709fe) (w 0x3140fb846f1322 0x15c172819903aa 0x1cc4cc830f006e 0x1d7c509875a83ef))))) (q (q (q (q (w 0x66c43d862f1132 0x7dc07380b305ba 0x9bc0cc81d5018a 0xb941438057006e) (w 0x15c05b875100e6 0x1d445e7875e81cf 0xfc02b80b7006e 0x27cc39f405781ce)) (q (w 0x344405846f01cf 0x16c01f85df11ba 0x6640e9881a8333 0x36420ccc05b0bbe) (w 0x1cd418484c1083e 0x664025846f02ba 0x24405b80370bbe 0xc2c3ad415d80ae))) (q (q (w 0xb946538a690333 0x1cc05b803702ba 0x57602b80910bbe 0x12c40d8b0b1015) (w 0x18c41378a3e83a7 0x82c3d5881b1942 0x286c57e80c5007e 0x177c0ae84710a32)) (q (w 0x1cc01b80570122 0x20c0354037816e 0x1ce6e98d5080af 0x1ee205bc6df1015) (w 0x1aac392415d9ad6 0x7de4c5813883ab 0x1afa104c8a310ad 0x1a5441342239182)))) (q (q (q (w 0x10641c5885484b7 0x424032860f180a 0x1224245852f0572 0xa1600d8119047e) (w 0x14343ac88331692 0x1ee44138847006e 0x9bc67742a584b6 0xd8c3768758858f)) (q (w 0x1940ed8c0502d2 0x25ec12d87b904de 0xdc07a84550d6a 0x122463642c9904e) (w 0x5f461c42cb8916 0x98c3fc86211a36 0x2b9406780c91366 0xb2c4db8965086a))) (q (q (w 0x184444c886b1372 0x211c15c81090c1a 0xe2c1c2801b0232 0x25940ac883284c7) (w 0x6c21880370572 0xb0a167c25b104e 0x247c63d834b14f2 0x235c330871d15ca)) (q (w 0x127c2d082cf0d52 0x3246e982cb0d92 0x424131877f12aa 0x6c08c88470572) (w 0xa9401b80f50526 0xe1412d87b90706 0x98e16488270716 0x3242f48d75059d)))))))) (q (q (q (q (q (q (q (w 0x185444c877f12aa 0x98c22986b50d5a 0xb241c183850716 0xae408480f5054a) (w 0x209c00d8119108e 0x98e01b825b0f72 0x5ac2458489134d 0x291411589b70c16)) (q (w 0x6c08c82b90212 0x209c42380d101ea 0x96c3dc8263007e 0x9f44a3425b806e) (w 0x734266815c84c7 0x64c0148654854b 0x5841f483e50dda 0x94412e82f31866))) (q (q (w 0x8640ac8a250406 0xa9441984c90a1a 0x10c401b82b90b62 0x792014c1cd0526) (w 0x14fc6b78ad1000a 0x80c10685611866 0xf046b840058992 0x1324512856516ae)) (q (w 0xae42868219000a 0x57412d8431006e 0xa4c0e68029109e 0xa62ef8594800b) (w 0x5c458484a71af1 0x10ec41987690992 0x1e7c23780290122 0x1444149825b0862)))) (q (q (q (w 0x195a002c0050f72 0x5b453c88770492 0x369c6ad8d750c92 0x2174435892f0f96) (w 0x106420d81b51132 0xf430780cf0192 0x42441987590a5e 0xf613788470572)) (q (w 0x1d2c5cd80310149 0x15bc12e84170a5a 0x30a437b8a250ae6 0xfec0ac81c30a9a) (w 0x213c01e850d0432 0x9bc22684310572 0xdc23789c70f72 0xf612d8005007e))) (q (q (w 0x14b430784170981 0x20cc3b483290b9a 0x1ee401e85df181a 0xfc12d846f138e) (w 0xac1114005800a 0x130462d84b8807b 0x30141c1874b1746 0x16142128a7f00ca)) (q (w 0xae45a08445104e 0x271c3dc8197006e 0x2f7c002881908e2 0x576002881906c6) (w 0x20cc5e7820b109d 0x36a415684a10a92 0x57401f84710f3e 0x5860028819087e))))) (q (q (q (q (w 0x7344198a1b0881 0x209c072c0e502db 0xdc15c81cd02c2 0xfc002881908e2) (w 0x247c14a416182ba 0x6c467a85ed0c4a 0xcd4031805d192a 0x1e5408982c10672)) (q (w 0x1c7c55c882701ea 0x25fc43488650c26 0xc6414e864b0ca6 0x1ee42888a2d109e) (w 0x42427680c502c2 0x1440c879f0572 0xdc0ae803f04fa 0x12e439d8b2482c3))) (q (q (w 0x12443a581719746 0x9f4288803d01ea 0x16145a08827006e 0xfc2228425084e) (w 0x2064238816102ba 0x3943dc403d800a 0x5845a08827007a 0xae4238815d007e)) (q (w 0xf60028819006e 0x14bc42e886b15f5 0x108c236844281cb 0xf4002881902bb) (w 0xf41a9881882c3 0x5c428241e5800a 0x1d2c03381bf0a22 0x37c0b6835f0f72)))) (q (q (q (w 0x10943b4844b16fe 0x1e7c0f28585084e 0x65c01e86ed1032 0x11c40b08827000a) (w 0x22002c0051032 0x244c0f6403d86ee 0x1bca0b0c5110992 0xef42b685771be2)) (q (w 0x303446582ea82e3 0xae42ef851911d2 0x34a0f2c471006e 0x274a069c33b0672) (w 0x42419d88b70aae 0xb0a0f6c26f0572 0xae408482bf0176 0x80c2b281c88433))) (q (q (w 0x14bc1b48daa8447 0xa566858c9284b7 0x1bb2152c36706a1 0x8e41a842ad8c66) (w 0xb261b487a88473 0x13ca165cb1314f1 0x220443582bf1bbe 0xd44334866b10d2)) (q (w 0xcec2cf82b90212 0xb463bf8218859f 0x2e52004c0091359 0x253a16ac4450b12) (w 0xaac37642f39372 0xaac12042fd8896 0x17cc2128203088a 0xb4c1cd80550a92)))))) (q (q (q (q (q (w 0xbf40b282770992 0x9062868029149e 0x31f459484070971 0x1434169824104ae) (w 0x9060b282770992 0xcec39686730549 0x65415a830f1816 0x153461482030146)) (q (w 0x13c02a85051c12 0xdc2c788c104ae 0xfac2608003000a 0x16141bf83c107c6) (w 0x384222844b0b12 0x244002859f0482 0x15600189c703ca 0x9bc43d83130595))) (q (q (w 0x1d7c6788adf0147 0xae408487630ea2 0x25ec4358ab50676 0x1cb439286730cc2) (w 0x125c4fc82a58676 0xdc00281e50122 0x1544e382410972 0x81466b42ab807e)) (q (w 0x15341b184430b0a 0x27e424b859f1816 0x7940488005054a 0x26844f142cb806e) (w 0x105c3a8875d12aa 0xa944fc84970086 0xdc0f28091000a 0x31416581650006)))) (q (q (q (w 0x1541558b3f0896 0xfc4e382410006 0x101c10285028087 0x12e202ac403080a) (w 0x206a102c0370756 0x8143d582ab9a3e 0x1404889c7006e 0xad40048055061e)) (q (w 0x1614212842306ee 0x2b1c07183230b12 0x90413b804301ee 0x10e01f89c703ca) (w 0x2b1c071832314fd 0xb0c179865c80ab 0x175c2a6850b0336 0xe6c2cf833b054a))) (q (q (w 0x9bc16741e581ea 0x292424c849b040b 0x1d44155c2ab01ea 0x155c1e98c768597) (w 0x7942eb800f0ec6 0x42419d82a51492 0x7963ae859f0572 0x109421182cb0ea2)) (q (w 0x1d8c14b42cb8b0a 0xc4c2eb84990936 0x1d7419d82a51492 0x7945318b91042a) (w 0x167c15c8109061e 0x3841658c710556 0x244002859b05aa 0xf4c01b89c7170a))))) (q (q (q (q (w 0x110c3a8837f078a 0x3dc16a80e10596 0x2e14048800500aa 0xdc13b82410086) (w 0x2312021c03f138e 0x217c50c41e5801e 0x2d2413782851636 0x5f4689424186d2)) (q (w 0x25ec38e83bf1a36 0x24b435488d70836 0x17a43108d75086a 0x33c0648dd31366) (w 0xe141c5899300ca 0x19415c8109180a 0xa1615d800484ef 0x2f646fe86710e3a))) (q (q (w 0xa1214bc03701ea 0xdc07a86710cbe 0x1fe424c8004850b 0x3d449b8453178a) (w 0xa12152c82b006e 0xa5c06482a50e3a 0x20ac137827706d6 0x6c01b81190482)) (q (w 0x68c54342418a1a 0xcec00242978f3a 0xdc3308b55054b 0x30e41778c6a8557) (w 0x278c67a82c704f2 0x1ad436e86ff0e3e 0x30141c282ab0d16 0x14bc15c81090002)))) (q (q (q (w 0xdc137829700ca 0x2bbc4cb8b128003 0x6297826f0002 0xb1c10c841901a5) (w 0x356c18d8b1313c6 0x21a44dc86870df2 0x182c308886b1b56 0x13b400089550c1a)) (q (w 0x14bc137803701ea 0x184c43582848003 0xe942ba40d38c1a 0xaac35a86ff178a) (w 0xdb4297803704de 0x68c61a800484f3 0xdb4069895504f2 0x3d415c81090002))) (q (q (w 0x64068811006e 0x1134062805f0331 0x3d4152821881a7 0x26e41348b13006e) (w 0x2554305861110d2 0x9bc000809101a6 0x904408880d01a7 0xfc4e3804300ca)) (q (w 0x862120c50d006e 0x21dc10c42798cb6 0xa5e1d3881a850b 0x6d2009c01303c9) (w 0x147c2aa81ed10d6 0xcec15c8109116e 0x2420dac26f06d2 0x79601b81b5105a))))))) (q (q (q (q (q (q (w 0x352452383090025 0x7960f2800483db 0xa9625289950e85 0x374155c8c90265) (w 0x349c65280510006 0x1d0c0b2875f094e 0x79614b81e5054a 0xc06e80750555)) (q (w 0x1d6c2538d27194a 0x177c18442a582ca 0x311c2a688b70122 0x119c07586570336) (w 0xcec1528397094a 0x1cfc137880d006e 0xa5c00281e583ca 0x14bc62942a58a1a))) (q (q (w 0x96c05c85c68557 0x10c12082a48173 0x358c1d64241807e 0xa9637a86830832) (w 0xaee5238c8b1485 0x1c9415288911141 0x2e4163c2b90212 0x167c15584890916)) (q (w 0x14bc15d858f000a 0x349c0018a1d0122 0x11343a88735094e 0x1ea43d88165006e) (w 0x9043d680430592 0xaee01f89c70a1a 0x1ab41618d9d0361 0x5c405c85570cb2)))) (q (q (q (w 0x12ec31384170b1e 0x177424b8d750972 0x13b40028a911492 0x3d43d882b90212) (w 0x1eb43a8823f0a5e 0x4644e380370a1a 0xb2415d87ab0096 0x143412087a90f5a)) (q (w 0x2e601f89c70086 0x7c34180c901f1 0x31dc504825b0182 0x12e420b81710aae) (w 0xae4084852f028a 0x126424b85dd0b3e 0x3504487401f9492 0x7a07cc4c9038a))) (q (q (w 0x329407c87ad06d2 0x1452484970e6a 0x1eac08c87b10572 0x7e02580370f52) (w 0x3e424b8ca50e7d 0xae440580011492 0x4644e3801f006e 0xfc00280430052)) (q (w 0x1c9c60540018172 0xae40e283fb0a9a 0x9bc08c859f006e 0x9dc1b28c8482e3) (w 0xc4c0ce81711056 0x8140da86570636 0x7c15c810904de 0x177419d80f5138e))))) (q (q (q (q (w 0xa408c8a490932 0x1401b80010086 0xa5a000c0b9007e 0x10c00f800102e2) (w 0xfc0028029138e 0x93437640018172 0x5cc0e4401f8322 0xa2c2158bc711e2)) (q (w 0x258400f80f71976 0xdc15c81c302ca 0x5c62648be1138e 0x5cc2d7820d0391) (w 0x243c14583c5178e 0xae40ac84c901ee 0x88c2a541b1806e 0x64400f84e5078a))) (q (q (w 0x2f840b8845d0362 0xae426481590386 0x79200fc9c7006e 0x271c3a88005089a) (w 0x4cc03a842082e3 0xe20d8c0031192 0xf9c0368139054e 0x12e40d88ca507c6)) (q (w 0x70c253817104be 0x166c4e380370572 0x330200fc003003e 0x3204081801f094e) (w 0x10c05c800102ca 0x7c1d04039807e 0xae40b281c30c8e 0x10c01c89c7006e)))) (q (q (q (w 0x177c000803f0172 0x2242000c0b90b2a 0x1324156401f87fe 0x5cc0ac40398a1a) (w 0x10bc01c82a3178e 0x19e400580f9078a 0xae428684c905d2 0xa9c2e64043806e)) (q (w 0x3102036c9250a7e 0x2c42e485610b52 0x1b41be86ed054e 0x19e4001804315ea) (w 0x2be426480370572 0x16444fd82e90a1a 0x712021c03f0002 0x12c40b081590486))) (q (q (w 0xae40218ba70bbe 0x1434000803f006e 0x236a021c00108de 0x11bc000406d8a22) (w 0x2f146ce80728163 0x1dcc43287cb1426 0x424306860b1132 0xf0c4b240738572)) (q (w 0x2e61c583851426 0x3242f48d75047d 0x4241c58385019e 0x30207cc0370572) (w 0x44c1d4852f0d82 0x2e435286f901f2 0x3d403982b90212 0x8741984073806e)))))) (q (q (q (q (q (w 0x4246d3825b180a 0x1a1c4b5885d0572 0x284c06783690d62 0x3d422a86ad1132) (w 0x33e2039c03700e6 0x2b7413d80c502d2 0x21ac3498a1309ae 0x14741b4889910ba)) (q (w 0x1205cc5210a46 0x147c05c87251816 0x16c401f80730a46 0xc3c5114073806e) (w 0x217412d85c71b4e 0x122416380b986d2 0x14bc2cf82ab0916 0xda43d582e9000a))) (q (q (w 0xdc039881f01e2 0x1b43d54073807e 0x2442ef801b01e2 0x1812036c03f00e6) (w 0xb0c15f8d9d1bbe 0x1964356872519e2 0x1ce19d859f0cd6 0x1c1c39580c517b1)) (q (w 0xa0c32182371bbe 0x19241df84c70d26 0x1cc435897112ae 0x29242ee84990ebe) (w 0xba4002859f0676 0xae408484ed039a 0xdc07a882b007e 0x9e2060c01b0232)))) (q (q (q (w 0x167c19d83af12ae 0x6c08c82b90212 0x9dc1b5800504de 0xdc07a882b04de) (w 0x46443580c10f5a 0x9aa07cc81b0036 0x346c12483a502fa 0xc3c1378c2704ee)) (q (w 0x1d7c02881390c42 0x36743a180c51366 0x1bd4089877f178a 0x19ac306862f0d5a) (w 0x3043d6806501f2 0x20ac07a801b0232 0xae4084806d1036 0x1460588043006e))) (q (q (w 0xfc0e6806501a5 0xdc406880b1022 0x188c4ab817880db 0x134c03983bf10d6) (w 0xae4084857b16de 0x14bc219852f0b3e 0x1ce039885d0af6 0xa542a684c30921)) (q (w 0x2b846ad86371816 0x217443586f90e5a 0xafc32c865d0cc2 0x14bc24d849900e6) (w 0x2442cf833b1492 0x144446d85df000a 0x203407a806d0f52 0x2c402888111016))))) (q (q (q (q (w 0xae408484ed0086 0x4238803f006e 0x2600780088003 0xafc10c85371aed) (w 0xb041998a36801f 0x1c5a021c27d1252 0x1d042e4890d1676 0x6643d387250d1a)) (q (w 0x202c1b481d30f0a 0xcec149805b1036 0x74c28888f70336 0x16c13e85df08e2) (w 0x14601b80010526 0x206c23886971015 0x1964000829300b6 0xa42028c00500a2))) (q (q (w 0x2f1c12b82ff0466 0x31042d4847f0b92 0xdc15c89fb0822 0x1442ef850d0992) (w 0x552036c0010526 0x14c66b804f1b62 0x16a405f82571a0a 0x132401b82b91882)) (q (w 0x414980510a1a 0x3344021405380da 0x10a039c40f081a 0x2804281819b0826) (w 0x218c325886900e6 0xae405f85c9061e 0x202c28684c9006e 0x10e000829300b6)))) (q (q (q (w 0x158428281b905d5 0x14c02185ab0426 0x1e1401b82b900da 0x13242ef8ca9174e) (w 0xa4c02d80510a1a 0x1c9434640438002 0x7741b187f70676 0xe46198b9b0b8a)) (q (w 0x32a400280430a7e 0x34428684c9006e 0x4149805b1016 0x11c402885df174e) (w 0x5ec2cc404388de 0xa4c01b82b90b2a 0x10e2ef80430002 0x1462cf890b1801))) (q (q (w 0x129c029c1651b51 0xc64068893880db 0x42c2ea40738676 0x24e457080b18e3e) (w 0xdc18c833b00e6 0x1400080430122 0x320407b40bf80da 0x143423784c917c2)) (q (w 0x66c604871e8183 0xac2968aa10b72 0x624376803909ca 0xdc13e83190182) (w 0x167c26480010086 0x293c175850d000a 0xae404880bf08de 0x10c0008293006e))))))))) (q (q (q (q (q (q (q (q (w 0x209403980048073 0x202c00080370086 0x2c449c40bf8072 0xdc002833b15be) (w 0x10c41280010632 0x31c58040b18072 0xcec2a689390bae 0xec66b81cd0b3e)) (q (w 0x293c36382eb000a 0x206c264850d13ba 0x2fc23881e10162 0xa4c15c81090632) (w 0x20943ae803704fa 0xe600080430072 0x2c62dc864f1791 0x17b205fc5a1134d))) (q (q (w 0x5bc08b84530ba2 0x19045e986190456 0x219415c81090c7a 0x3d443482c1033a) (w 0x15a448140c184fa 0xc645a88c2300a2 0xdc000859f01ea 0x192a000c0050072)) (q (w 0x4245e480b1017e 0x404840058572 0x17f406040018086 0xba401f403784fa) (w 0x10e4418ade8073 0x21ac6d581670539 0xf5c2ad40519186 0x289a05fc56f0aea)))) (q (q (q (w 0x21ac3fb80c186c6 0x34e396872512fe 0x14bc43581e700a1 0x10ac07e846280a3) (w 0x14cc0ba8a3a81f3 0x29444a140fd84da 0x55619a82f6822f 0x266c03a814105b1)) (q (w 0x26740808b9d1b72 0x43b689830e62 0x5865de854882b3 0x15142cd844b0a2a) (w 0x5620b3c00108e2 0x34401f8159850e 0x5c606281670f52 0x125c25385eb0f55))) (q (q (w 0x13ec04a813282e7 0x6c46c88b9d0242 0x5e65de84b9194a 0x20dc19e86b307e5) (w 0x1eac06985eb0bae 0x1eb40bc846f0b1a 0xfc4c3843b0916 0x2442cf87b10f4a)) (q (w 0x1ee40b9854f0bbe 0x1ea40ac80010f5e 0xd140e540d382ce 0x1a6c14782db05ba) (w 0x1be45f34159973a 0x1e439480a1013e 0xccc6dc804719ba 0x20c2a782db05ba))))) (q (q (q (q (w 0x14540b0835282cf 0x1624143859b01d2 0x2c04184fb02ce 0x1ebc3b68b9d02b2) (w 0x43dc85df0122 0x218404e857282c3 0x1c4c32586f312b2 0xe242f58b830936)) (q (w 0x12e40a384170f56 0x261c0b9848b0912 0xfc3d481410632 0x37406f802d004e) (w 0x1ec43d281610006 0x153c2ef80910b3e 0xb600087b90f5e 0xc6413083f312f1))) (q (q (w 0xfc3d480a90f56 0x37c013846f096a 0x1ec43d2802d01ba 0x43d7854f00ea) (w 0xb40b880d2805b 0xb42ef87b6805b 0x275c09c402d8f72 0xac50380a9010e)) (q (w 0x32fa04ec075006a 0x9c09c41418452 0x1eb40a0824f065e 0x1d413082750e1a) (w 0x5e20a0c03f0632 0x2a401381330286 0x1d404e8141004a 0x83c27587ac8283)))) (q (q (q (w 0xcc09b8389184a 0x6c446487ab006a 0x50420e841f028e 0xb42c882e50b1e) (w 0x1ebc2ef80910f72 0xb603a80030002 0x13a42bf85850249 0x46421d8c250f5a)) (q (w 0xcc01f87a90096 0x4dc06e80df006a 0x107c64588c90362 0xce03a8003083a) (w 0x3402025c49716f5 0x24c20a0c72d0dd2 0x14d400e4147878a 0x5dc5f741618a5e))) (q (q (w 0x1f5401f416786e2 0x18c066811282e7 0x6ac0d6832482f7 0x27c0248d22836b) (w 0x70e1cc807913b6 0xfa0e2c0df159d 0x38401f41c9917a 0x7763a8831903a7)) (q (w 0x17842a780010f5d 0xf343d141e58f72 0x17ea0f3c0eb01ea 0x26bc01f420d8632) (w 0x876145803e8433 0x29fc2cd84df1729 0x11142c4844b00aa 0x54458f809e80ab)))))) (q (q (q (q (q (w 0x8ae4cc803e8447 0x129c4b08ca51b21 0x329404188c88467 0x8de583814f02a6) (w 0x52a070c0e103ed 0x172a095c12b163e 0xd1c2f08d5d0b02 0x4ac09b414b88e6)) (q (w 0x9c34d80b3016a 0x2ce3b680a50142 0x4bc0548227049d 0x2cc022812a816b) (w 0x15c097876d014a 0x27bc5c94057816a 0x3644251809709f6 0x1eb204bc41d083e))) (q (q (w 0x30943d48aa70876 0x259c06c82ed0f6e 0x2e7c34d892b007e 0x25c1118083010e) (w 0x107c20e8d910946 0x15e3b6812f00ae 0x177c23940978ea2 0x2d6557887d0167)) (q (w 0x12f4095c5df1029 0x129c55785c303ef 0x7e620f81f8844f 0x17ac407800108e5) (w 0x12f211fc80b092e 0x20640fc823f0166 0x12d405a40b3844e 0x2ce01f80b3153a)))) (q (q (q (w 0x12f4253823f1031 0x297c24940b58256 0x16c3eb8819101e 0x202c07581010666) (w 0x48455784fb02a2 0x20c05a84af03f2 0x88a05ac0b30526 0x6c44958027010e)) (q (w 0x205407b871100ea 0x7e446485a905da 0x1e0420f841d095e 0x203a05ac1f7016a) (w 0x2064405805b0bd6 0xa4c05a8497094e 0x4ac260405b8166 0x2ce02d84a303f2))) (q (q (w 0x16c059812b0975 0x2ce0bf803e80b7 0xfa05ac2af007d 0x62c01f412b8566) (w 0x62e429803e82ff 0xfa0fbc2b1007d 0xad401f41f985ca 0x89e15b803e8447)) (q (w 0xfa074c29301d1 0x35c01f40dd81ba 0x36e06d803e81af 0xfa11fc2a9007d) (w 0x61401f40e381c6 0x906143803e830b 0xfa121c289007d 0x61c01f424d863e))))) (q (q (q (q (w 0x6360c6803e830f 0xbc20c8c191007d 0xa4c0c9424f8526 0x96e194803e8327) (w 0xfa135c327007d 0x25dc01f4275917e 0x9e64d5803e84ef 0xfa143c731007d)) (q (w 0x262c01f42899282 0xa3e4c1803e8517 0xfa148ca05007d 0x294c01f429594b2) (w 0xa9e48a803e8547 0xfa154ca7d007d 0x298c01f42ab94ee 0xabe533803e855b))) (q (q (w 0xfa158cac5007d 0x2bac01f42b39562 0xade571803e856b 0xfa15dcaf1007d) (w 0x260401f42c78ed6 0xb3e3c1803e8597 0xfa169ccc5007d 0x36dc01f42d5916a)) (q (w 0xba6270803e85cb 0xfa02fc05f007d 0xa4c4ae42eb95ea 0xbbe149885885db) (w 0xfa178c2930d99 0x97c01f42f3955a 0xbde190803e84bf 0xfa17eca2b007d)))) (q (q (q (w 0xa4c39140118022 0xbfe4a6803e8527 0xfa0ebc1d7007d 0x287401f430394fe) (w 0x56e0ad803e860f 0xfa05cc0b9007d 0x15401f41e783ce 0xfe070803e80ab)) (q (w 0x38640a8001101d 0x167c2eb801f10ad 0xc260b582a0803f 0xc2e08080fb0d8d) (w 0x1c9455a8d3b16ed 0xda40b387a70cb2 0x9f43f6881f01a2 0xcec08b81ab098a))) (q (q (w 0x59e23888fa822f 0x133407e81171016 0x45e05688250a9e 0xae44748ce10301) (w 0x206c41180ad104a 0x235c5c585ce8303 0x218c325865311be 0x15dc2d285c9061e)) (q (w 0x1182186c0d10b3a 0x19844bf8899156a 0x1cb439281a5035a 0x3441868871124e) (w 0x207c08b81811016 0xcec2a7827d0fda 0x208c2ef80ad104a 0x20720c0c0ad104a))))))) (q (q (q (q (q (q (w 0x392186c0e10036 0x344c63088b106de 0x321a072c52f10d6 0x139a18fc46b0846) (w 0xc4c0654321855e 0x29e43c685ee8197 0x14dc30f817c8647 0x5d40f4417d8a5e)) (q (w 0x21ac09e4175863a 0x47407b413d9186 0xc9e2bd8ac0864b 0x11a2194c01b0231) (w 0x359a196c4650962 0x160415b432f82d6 0xcc612d81d31b06 0x22044388b1d06ad))) (q (q (w 0x99c13684190836 0x2c0c5fd83bd0da6 0x99e2a784c506d2 0x9041998e1f13a9) (w 0x2a140cd82dd05be 0x14bc2a7859f0bca 0x10e0218cdc8673 0x249c2bc8c0f1a49)) (q (w 0x249c3728d24867f 0xcec4a1854f0cba 0xd1e0d2895e8687 0x36d20afc52f02bd) (w 0xa9c13b415582aa 0x15ec06a870486a7 0xa8414e816b02de 0x109c212800886af)))) (q (q (q (w 0xd7602282e08013 0x108c3bb81c50ea1 0x108c22284a708d6 0x2422241c588d6) (w 0x8f21b0c44b07c6 0x1c7c4ac43658dc2 0xd9e2cf897f1b7e 0x1c9c33086e315e5)) (q (w 0x1e8c5488c0b0e5a 0x153c2cf81c50f56 0xdb63da80010f5e 0x7e402a81d30ea1) (w 0xdbe3da84710f6a 0x1c6c37c8c070ad9 0x126c19e88210b72 0x270441b85d714de))) (q (q (w 0x11c40e287ab0f4a 0x43d7854f0b3e 0xd8425c43718f6a 0x1cd414e8bbd018a) (w 0x1c9c371823d0af6 0xdb41b7836706e2 0x1ebc3d287b10a9e 0x11c40e287ab0002)) (q (w 0x2a4424943618f6a 0x7e40f281e70f46 0x77418c80550976 0x1eac00087af06c2) (w 0x16c43da8471038a 0x12dc04840558f72 0x1563da847100aa 0x1ed4000804b0f5d))))) (q (q (q (q (w 0x12e02a81c50f56 0x36440818d23141d 0x129c65282330972 0x1ed439a846f1452) (w 0x15627685eb0f56 0x9b414d821f0add 0x1040d741c5862e 0x7960c6827883bb)) (q (w 0x9b42b7822106a1 0x15602a87b883cf 0x35a2110c0010f69 0x8843d74233867a) (w 0x37409c405580aa 0x10642b6429b80ea 0x283c27e83a2862f 0x10746c8836188de))) (q (q (w 0x11bc39a84b9083e 0x15411084970f6a 0xdb607a8b528443 0x1ee43da80010f5e) (w 0x4da1b7c2210f56 0x22540908079012e 0x32941be8b9d1b22 0x12ec0168bbd02f2)) (q (w 0xb2a04bc04b0eda 0x34c005889501d2 0xb40b88159173a 0x1cd404b876d0b22) (w 0x125c3da804b0002 0x15c099400b80aa 0x22540908079026e 0x10745ce837d1b22)))) (q (q (q (w 0x2c25e8033083e 0x12c110876d0e6a 0xdbc3d18055092e 0xf2c1b0400b8ea2) (w 0xe640a9402d8002 0x10dc57281b48067 0x15e297826680ab 0x2de40648d731ae9)) (q (w 0x1b9450984350766 0x1ab435888990d0e 0x25e1c484c50652 0xefc3158aff1a69) (w 0x167c24c849b028a 0x11446378b370f72 0xb241c48097178a 0x131419487a50f62))) (q (q (w 0x1ea43da80010f5e 0x1eb411087ab0096 0x12a43f7400b8016 0x25e59984f88097) (w 0x34e38480010d89 0x1f4a0accb1b1055 0xc8c3204171880e 0x1d6a0bcc2b90212)) (q (w 0x16e00d873f00b6 0x31420dac33b104d 0x2d40b488710e42 0x209c38885830b3a) (w 0x131402d880b036a 0x401c88e9061a 0x6d601c88e9128a 0x88644c83690545)))))) (q (q (q (q (q (w 0x1f40da82cf0ec9 0x177c03e41b5836a 0xcc43b242a3836a 0x6d60da85df0546) (w 0x664151c03911d1 0x6d60da825b0eca 0x5020b3c5df02cd 0x213419d8c230cc2)) (q (w 0x59c52088390712 0x45e08b88268283 0x208c00085df103a 0x5060da81411036) (w 0x418685df022d 0x5044a2805b00fa 0x2bdc457405b836a 0x2e1a08bc6a10b92))) (q (q (w 0x50650d88230002 0xa5c00086a30619 0x16c005814100fa 0x41c0e08c728283) (w 0x237c440808c82cf 0xc64028408d8a9e 0xa5e172800a80a3 0x3262164c5a10f21)) (q (w 0xa040b78357100a 0xa74150857b04fe 0xb9612d8198859f 0x6e40c801b104d) (w 0x6341858db905b5 0x1e1412082770456 0x18b2115c2e503f2 0x43c1624277811a)))) (q (q (q (w 0x18b4692835b021f 0x20742a7808d068e 0xb160e6833b0002 0x7e4474822b0a29) (w 0x8ae2ef80010522 0x22546a78c8b0615 0x21c1018785097a 0xd740354291868a)) (q (w 0x284052809d0366 0x1ec20f8cb307de 0xa4425180130a7e 0x1e146098087068a) (w 0x1d043ae804b0002 0x2741c041b38bbe 0x107c29683ef08e2 0x4c51d807b1a92))) (q (q (w 0x6cc40d8ca1028e 0x1d74413854f0096 0x20742ef822b0e82 0x276005826f0002) (w 0x51e0d282c5104d 0x1f640058001103a 0x6ce151809d813a 0x36e2115c2750eb9)) (q (w 0x21c4392822104d6 0x6cc405805b0fb2 0x8ac2ce8a811036 0x440e87850666) (w 0x16e04e8039104e 0xb640db81df06a5 0x6ce01c8a030482 0x1f6401c8a810369))))) (q (q (q (q (w 0x1e1404e805b0366 0x6ce45585d680b7 0x8e202dc5df00b5 0x20dc02081af048e) (w 0x1b843928a851596 0x131407e86970cd6 0x3454474881b1016 0x177c0c087d905ce)) (q (w 0x153c04e81cd103e 0x16c000881d104e 0xf945b04041861e 0x17340098bdb1af6) (w 0x1d043ae8c110096 0x345438885a90b56 0x1040c085df0fb2 0x207404e882700b6))) (q (q (w 0x2a020c7850002 0x380c005405b830e 0x3f60fa800a813b 0xc3c18c80b305a5) (w 0x606000881c8167 0x9040b988d31749 0x3c6078881a830f 0x1d414a813b0261)) (q (w 0x4ee20f81b08263 0x21c06e8025083a 0x3ec080824b01ee 0x96120834505b2) (w 0xa2c07b80dd0261 0x940b280fb0202 0xb640cd88a4804b 0x1d0c0488db9061e)))) (q (q (q (w 0xaac144817f02e6 0x1b443a2800701ba 0x1d2c08080fb0002 0x1e12080250e8e) (w 0x9e43a181691761 0x74c14582cb0e7e 0x2a5c1548db9018a 0x410c82870e8a)) (q (w 0x27a012c0070e8e 0x1340dd8a93169a 0x35c06e80f7008e 0xb74154828b04f2) (w 0x90410c8287152e 0x2002023c025000e 0x36e4145817f05aa 0x1360c58797068a))) (q (q (w 0x2b4c4ed86070169 0xd146dc828b0596 0x20c27d8c570316 0x11c3cb804d0006) (w 0xe1208007004a 0x33f43af830f03c9 0x2443b487610672 0x2a6c0dd88e90016)) (q (w 0x36e43b2828705ba 0x904536800d0666 0x4040c580030202 0xc3c1998cfc800f) (w 0x1d841208173030e 0xaa40e5400d8016 0x242012c24105ba 0x662006c001001a)))))))) (q (q (q (q (q (w 0x3400a404791d2 0x1d6a006c001004a 0x1d7c0408e0308e2 0x2440068389041e) (w 0x1d843b1875d008e 0x22943af400d8002 0x244647819b0166 0x11bc0eb8025127e)) (q (w 0x1d840068105194e 0x1d94000874f0ed2 0x1d92001c003000e 0x52a003c00303f2) (w 0x20c02489db0452 0x1e425e84b907fa 0x2abc3a38c57060e 0x96c0fc84a70392))) (q (q (w 0xc00382070406 0x1f40e98db2801b 0x7e400680158e8e 0x3600382030006) (w 0x4042538cff05c1 0x90402f825f002a 0x145c4d840158406 0x1e1c008818d0afe)) (q (w 0xb8c101800d002a 0x36003800303f2 0x4c122853f0b95 0x27b46e88be30382) (w 0x40412d807d03a6 0xcc403e40159b72 0xbc1924015802a 0x97c17f82b5026a)))) (q (q (q (w 0x59c4b4402584b6 0x940808015094e 0x7e4171800d0482 0x360b280070006) (w 0x37415e80790265 0x41409083cf0126 0x4d200ac4a70566 0x532012c11d01ae)) (q (w 0xfa026c151059a 0x17e1a28db900fe 0x213c4198bab1079 0x29412582e08127) (w 0x17c01f8bc10286 0x21f4009807b183e 0x74c0b28241097a 0x342f080070096))) (q (q (w 0x13202fc00303f2 0x3dc09084a30106 0x17c20f81b10026 0x1c0e987e10096) (w 0x3400181f90bc2 0x134041801480bf 0x7e409084a317e6 0x107c60e8472802b)) (q (w 0x7e400a80131a92 0x1784003804b02ca 0x17c00181f9001a 0xe00181f90e8e) (w 0x272a003caa70b95 0x11c42ed400d8d06 0x136082830a802b 0x11a01ec0df0079))))) (q (q (w 0x25c41944047994e 0x2ce000844680bf 0x4f2045c08b0185 0x14740be40c38632) (w 0x3ee2cf85f881af 0x2f5a047c08f0ac5 0x13146c48b030b66 0x1a1c615800b0102)) (w 0x13340ac86b10dca 0x1ab442e8d9f1126 0x2061b4832918de 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040039),(1,1499188),(2,20771378196846090163780353504804438036),(3,9335115476716328812708),(4,117112150016204),(5,1376296),(6,1873554075673985065),(7,63144617656277685730807278387901677572),(8,127008962437172),(9,14631420108),(10,136903896244420),(12,1333091880732368901),(13,139102583947390),(14,99143871148965503710101574),(15,7748194943147759566609713067475006),(18,103364630306868),(20,139104932921560),(22,16711901399),(24,14228693133),(25,1035949973442117782),(27,8377397775155182643885397886017577),(28,136901614182452),(30,8043753310768690602117),(31,7859096690806410543156),(32,139104932773974),(33,4686036001307274756156),(35,139104932528284),(37,17181565073),(38,100615448461398),(40,1878069770868924469),(41,136904097587413),(42,517285692445210998266949557536554328883239),(43,314474552821523216905173221438),(45,125905154768936),(47,1878068120661958733),(54,16711868629),(55,71335183677961896652873934),(57,572025877857493045),(62,139104865665236),(64,463926292795531286),(69,932341339865022599),(70,1860056472005099558),(71,8486502191235130318983),(72,16913473660),(73,13135216814046437163076),(75,886432171481282662989432143895),(77,125359291662422),(78,1121522215793655848),(81,49183971407716159896934709848512471058),(85,8486529149602854527017),(86,572025879065452597),(87,155037179535383),(88,37783433354932895636430868),(89,8781690635959162945719),(90,846777896962129972),(91,9187505487084369928276),(92,15385413288531457646644),(93,262463237633895815541051154436),(94,117108525670534),(95,7464194160325571712986632149139500),(96,940927525705319978609794261012),(97,1878069771338424340),(101,1842040974185308206),(105,119860593524838),(106,1612345298024521769),(107,37782953514402599168942084),(109,117107988783156),(110,86321663090740),(112,14227914836),(113,117107988668468),(114,69288544843963013175657633678134460460),(115,1153040266292789332),(116,954845044417790005),(120,1026938368556703785),(123,9798992004),(124,122060287959187),(125,14094753694022233456687),(126,8560118003803140194344),(127,968374535333134468),(132,1491011),(134,572025879065829463),(135,1616862092596797449),(139,9445872501803837989052),(140,2064508),(141,1022623705040682107958867427347),(145,51180957174882100489991904106203430932),(146,137453652033693),(147,118761551593651),(149,828760198978109492),(150,1052357243690982082456530075695),(157,7711666850655426977925),(159,11363757331797789548564),(160,139103523487799),(162,563017030409297997),(163,9187442375658234634281),(164,855785096552194183),(170,262473513798528459466831339524),(171,1540300897656692758),(172,195728371441749),(173,1121523865061089332),(174,136903627808964),(175,563006585048891477),(176,99143871261569238558179398),(177,8523364137141049639047),(178,163),(182,8412674633607256907817),(184,1044962122311278799),(186,563006585048571949),(188,49183585923077543432724233529443106820),(189,153935184838661),(192,136903559790678),(194,92919806599220),(200,125905155432500),(201,774711505958502453),(202,1026915284316102788),(203,11073994836),(204,139102583947420),(212,224857241894961),(215,262460819745340580137078677510),(216,7711666876494554235013),(217,4686022494357153251390),(225,8486398587000874836113),(226,13578190807412156809261),(228,118211795460148),(229,1035923583082487942),(231,4686036001307275018281),(232,1126021967331893405),(233,117108525670452),(234,210569697861652),(235,828762947891413044),(238,262464748901864310168371920935),(240,118761551274131),(241,7181353014),(243,1657500592115269677),(244,4612149944718371233828),(246,140751985631377),(251,846777896961998900),(252,136901614297140),(253,1481734860644581396),(256,1580821747216007212),(258,314474552231114794013781467158),(260,1445725307763671102),(261,1139547610224976085),(262,563000536660877332),(263,572025879065829446),(264,17614360242809067532587891706348871684),(265,102266259734690),(267,1387137825576951828),(269,14020966716627682312237),(270,12013690932),(273,846774597487591476),(275,846777896022474804),(281,210015244501039),(283,8191327250710694903953),(285,999908531435061383),(286,1612358492500017239),(287,103916265185332),(288,12282388532),(289,12550823988),(292,1819512527802261548),(294,103916399468596),(295,136351858360373),(298,69824827482120),(299,1044962122311254214),(300,3800421139084550152214),(301,139100905775156),(303,86321663098932),(305,1387177408398270484),(307,314469414886789854731180720190),(308,1333121018059104264),(315,1337638915230122022),(322,8052884167513039563336315427954692),(323,828762946817654836),(325,851275997957562420),(327,1121496923536261172),(329,1135037408762560565),(331,1031427681042202664),(332,7748727289405614060789395989651518),(333,846763051340308532),(338,228705666981956),(339,1139514621251829812),(342,1022420481855488052),(343,1022418281489924148),(344,972894631594532916),(345,118208037281844),(347,8412674679793524121652),(349,1139542110049198132),(350,67103315912816914985099409),(355,1121500773101920308),(356,1711436583985127484),(359,59489200056007330630532099528118837268),(360,6288240255593688089911211581579286),(369,101717107875892),(372,1139527816062410804),(373,9335097462319832473652),(374,633901773121796015282944852021),(375,9297933718607117778997),(376,229260389081141),(377,70126147164345635039248436),(378,3800421139085556785172),(379,8449455563653923258420),(380,999899184713875598),(381,15385156547615750807578),(382,8449568153646620778548),(384,69825901232195),(385,950360687451996212),(386,999899184512549006),(388,11363464594522804396052),(390,1139537163924963430),(392,6652877963395630028434681800736772),(395,202317522370639),(399,1031444175865422030),(400,70126147029240944149037108),(403,13208332666024256495657),(404,8322211925),(406,1157543315828686998),(407,10920963413135516311560),(415,4685968447310246895654),(417,572013781216305190),(419,4686022494356817502249),(420,16644825292),(423,1580810202880581638),(431,950348591616016516),(434,1873567270887506007),(435,6267579042081335271672296522612789),(438,69825901289527),(441,11953940565911115702276),(446,116561924366468),(447,125358017388676),(456,69824827482160),(463,126458200178887),(465,126457663250566),(472,202317522141225),(479,15053020595190753755202),(483,180325276237845),(488,7822306793146197016708),(490,11953940565911451246596),(492,307042076661112990063823175724),(494,572025879401029680),(506,8449626707038511014036),(507,202317387915312),(510,936828446482432135),(512,227057674674255),(516,932341889620869256),(541,68726255427637),(556,18135842865286575351300104),(574,1387141674538803220),(583,32039965719555534293139522),(586,227055460081686),(603,139104932839640),(615,1139547610292068500),(621,1139547610292068540),(635,3800484181234002763814),(637,120407060562062),(652,139104932765844),(653,4686022490507923087430),(658,202865264607273),(659,1031448570488528965),(661,14056914439506230026281),(674,120411020501140),(676,1031444175731146949),(677,138554371571884),(684,1076487318427582614),(687,463918595073040422),(690,16040706222),(696,60478508810281),(702,1711436585126035509),(721,4612240021110173220910),(731,1769950940997263366),(734,37783433323425291303231529),(737,981902930293694548),(739,229254953082900),(743,841836707325581754763187863572),(754,1616862093603823717),(755,1769950938648330244),(756,1787965337157812228),(757,69825901346903),(759,1823994134176776196),(760,1842008532686258180),(762,15385147558008749203476),(763,4612235508165166727188),(777,3514649),(778,3547417),(780,3318043),(781,3350811),(782,117110606110867),(797,124826092160020613624643610),(798,1783483730447679532),(801,1842030525603495980),(802,14499618272979467206722),(804,14942340130748496445506),(811,2287643989510520619030),(816,3547447),(817,1932099771653791756),(818,15237560095721850101786),(819,218259904036963),(825,3547457),(826,3252549),(827,69520245214845787398389897),(835,3481929),(836,2941257),(839,16913375373),(840,14610298737421724516418),(849,56630687752233),(855,3449175),(862,1035897189366685737),(874,118761685901511),(881,3449191),(882,3481959),(888,140754133057740),(892,3481969),(893,138554371514557),(896,262470492369526738817313333252),(898,51177427936563469212387987540404125700),(900,136354073264332),(902,4686036001307274739760),(906,209464347951152),(912,3137893),(940,125352781979717),(951,15053034108739421585474),(953,1878069770868924493),(959,1261054627659563013),(965,4612077878327904739348),(972,17181638863),(979,229253879201845),(985,14430150864),(997,1531292599561445461),(1008,117110270566547),(1019,229253879201812),(1021,1261054626384470024),(1024,136349240836228),(1033,126451018555440),(1040,37782953658532082238308398),(1051,210015244632123),(1056,1819524075560099884),(1060,1657394487230062640),(1064,188023401332823),(1067,1720444885033271358),(1072,1387155418501308469),(1074,3383639),(1076,3383607),(1077,3416445),(1078,69825901322327),(1080,1720444884832018494),(1083,1787965339640979460),(1085,162730942472230),(1087,1396149973036736534),(1088,3383679),(1091,14056914439506230026321),(1092,4686036004056188289104),(1094,1612358492500041815),(1095,4685743240939995267092),(1096,32040039506532928642973762),(1097,3800421139085556629524),(1098,67102135271651103778979985),(1100,3416405),(1101,1441220604396478505),(1103,136903627784342),(1104,1720444884831944759),(1105,3137857),(1106,4686036001307274739750),(1107,4686036001305194381350),(1108,1771072098453525004296),(1110,3984951637365066612804),(1112,262470492037476332793191841836),(1115,4686036005155565453360),(1116,423386195205193736),(1120,1044962122310688903),(1121,3416373),(1127,537330359618613449152261136518),(1135,3383655),(1136,1396214294936739878),(1139,4686036005155095838768),(1140,139104932765880),(1141,3121509),(1142,1391681012522254396),(1143,37783433282875301464145940),(1145,3121463),(1146,1396185707164614678),(1147,1396185707164614694),(1148,68725651447861),(1149,1153060608130351317),(1151,139104060145843),(1152,1017933926738911410),(1154,77380587557302186171629781),(1156,3449161),(1163,3449129),(1164,1387141674270367780),(1165,11990861078954968186946),(1166,1387141674135879699),(1167,1711436584253612092),(1171,38387896273771049448300582),(1173,1139514621251829917),(1175,229254349103172),(1178,3121495),(1179,3514711),(1181,3210116313280722427957),(1182,572025879065452585),(1189,186925366026317),(1192,1711437685778587740),(1193,169876023050248),(1194,1261055728110870548),(1195,208915598884909),(1196,1711436586065240109),(1200,120411020517526),(1207,1026920776303419446),(1208,1878069772278210637),(1212,4686036001304657494064),(1213,3547433),(1215,3547445),(1218,100615448461438),(1231,1860056472005361702),(1240,9335097462319832473764),(1244,3481897),(1246,154487222747158),(1247,3210048751039303434262),(1252,117661570228358),(1253,1477237308465381417),(1255,8560320698775009263749),(1258,1711436586065690677),(1260,8781695141208057888974),(1261,7674638263315883761806),(1262,1031443076219117701),(1265,180325276221481),(1266,139103657238630),(1267,828762948695810071),(1268,1044962122512515238),(1269,1711436586065633340),(1270,120409140994196),(1272,16980582615),(1274,113260906021007),(1275,4686036004056188305456),(1276,1720444885033271351),(1278,1612345298226176079),(1286,8449613206687674122437),(1291,6896281737245057883437319374520340),(1296,999885439006564494),(1302,139104932921557),(1303,180871139328008),(1305,4058770141607283261478),(1308,1031443076219510932),(1309,4058770141607484588068),(1310,1860056472005165118),(1312,139103723774005),(1314,1261054628465025046),(1316,69825297309751),(1317,1711436586065436741),(1327,1035944471051493460),(1328,4686036004055449993264),(1330,180333128056840),(1333,9298203974172413665476),(1335,1720444883556851799),(1336,1612349146651090982),(1338,99143871148965503038455812),(1340,2150098843603716459575852614696964),(1348,1657394489109307440),(1349,999900284628361366),(1350,846767450192248965),(1354,1711437685778513980),(1356,792725353370058887),(1359,572013783833567273),(1362,1720444885033402430),(1365,14631444606),(1367,139102919516317),(1370,170428463505427),(1371,122115601665565293843791916),(1374,1040432681274671254),(1380,196821105041475),(1386,812187196989031196101783388166),(1387,3137817),(1389,1612358492499927091),(1391,1711437685778587708),(1395,136353871487108),(1396,846789071945633084276749123606),(1412,8560320698774942154901),(1413,55531041890345),(1417,1333121018260430853),(1418,1842008535035191302),(1419,61147003097276738521830034948630118444),(1423,105016045478050),(1425,1878070871991222332),(1427,1044961022799651021),(1432,67798376576661560823769888034120122434),(1434,202318662983721),(1443,14462706768234515324934),(1444,3726634162789846163476),(1445,188023401275411),(1448,4685743240939995267094),(1454,1720444885033402462),(1455,923341288241266833),(1456,936845491261546636),(1459,227056064061447),(1464,55314702657000102192881759),(1466,1396172513025081391),(1468,13209345994085242626116),(1470,202317387923497),(1473,8377090783557078043459013038497862),(1476,227056064118871),(1477,196819494387791),(1478,1720444883556876350),(1483,1139548160047677613),(1484,120410819035284),(1489,119860794368126),(1492,6936846556150277352341345514569732),(1493,1603350193733673028),(1497,227054990180374),(1499,463918595743858696),(1500,14698610896),(1502,14497210513),(1503,4686036001304523235376),(1506,188022327394359),(1508,1387141674270367764),(1509,118761148891286),(1510,4501446939737518915604),(1511,68726255165481),(1512,118761551708293),(1514,1040453574143393927),(1516,1932092074602184724),(1518,131404458836150),(1524,126457663250599),(1533,4685959440113609506864),(1534,227056064061495),(1537,8486502191785355755703),(1538,391851655052058632),(1539,14899937361),(1541,1720444884832075831),(1545,9445872502350774812829),(1546,999918978540380286),(1547,1135037410843009172),(1551,923324245609709713),(1553,1396185709312139317),(1554,138554371571901),(1555,175926021685289),(1558,3800443658184346230804),(1572,1035947775090065607),(1574,1612349146651205719),(1575,56630687752199),(1579,136354073288849),(1580,136351858475049),(1582,233649442463782),(1584,2535563671855448907461402672087084),(1585,16644710605),(1586,140754133106773),(1587,138003005079700),(1589,38085074455495893286748226),(1591,188023401275414),(1594,14430150852),(1595,2576175536713622981926657091674158),(1596,76170886956420412948643997),(1601,1720444884026613847),(1602,2576128491667288936085707345477676),(1603,8449590689239293116622),(1611,12876304794493026664514),(1617,999917878962077875),(1619,139104932782264),(1621,124833028351988749761298454),(1626,116558701961237),(1630,180877045629008),(1633,4686036000205011607600),(1636,1914099667869425712),(1637,1842020080779714564),(1642,10920927384338698674184),(1644,1720444885033345118),(1645,21104030009140724628202379155176013868),(1646,1720444885033345086),(1649,1139528367697477686),(1650,1873557925038669911),(1651,1612349146651090995),(1652,1477237308465479748),(1654,116561924366485),(1656,175930249560109),(1657,202317522141229),(1662,4686036001304657494057),(1665,1477236208819552297),(1667,67103352950426848959185046),(1668,180326148710470),(1671,197369115754501),(1675,886432171481282706975266553959),(1676,32947139713126520442175554),(1677,162730942472228),(1678,7674552679528794226821),(1681,126457864577158),(1682,1612356293946564646),(1683,8523395679932774629508),(1686,1531274456545263621),(1687,1261055727171174407),(1688,202316515500080),(1690,123625283092460845251313668),(1693,1720444884026351671),(1694,180325276221445),(1701,208915598762037),(1702,1153057858948612181),(1703,999919526551462030),(1706,1387164214124453908),(1708,14905446623357811671084),(1710,999917328870719671),(1718,7305658333200229924999),(1721,218257487446025),(1722,119688268305299409180672066),(1735,1878069771003273284),(1737,59243416400319521383055493),(1741,936845489248239751),(1747,1603350193599184932),(1748,1121518367436087458),(1752,16040706239),(1753,9334836216703174738065),(1756,105015642783906),(1758,2576135922632292076293463875248172),(1760,227055460081734),(1767,76171477184669074957459511),(1768,9334836222201068494996),(1772,32039855016569794759639046),(1775,1720444884831682607),(1778,1000371018179327176932072439861),(1787,136351724003460),(1790,1400667318572466196),(1796,1044962122310992038)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753263 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a098c2730015 0x143c00541358a26 0x50e173800a827b 0x2a0a5c2710015) (w 0x1a4005415183d6 0x19e033800a80d3 0x2a0b3c1850015 0x6dc005417385c6)) (q (w 0x5fe0dc800a82fb 0x2a0c2c1bf0015 0x60c0054187837a 0x6260c4800a8307) (w 0x2a0c5c1bb0015 0x7c400540398072 0x6d60f7800a831b 0x72a005c1f30015))) (q (q (w 0x7340ca41b7839a 0x64e0e68192832b 0x14520dcc1cd0a2d 0x73403541bb839a) (w 0x6f60e6824e80d7 0x64a0dfc05b09cd 0x70627184e7045e 0x24ea0e5c1870a0d)) (q (w 0x279c27b41cd8712 0x79607a808083bf 0x3140888a6518cd 0x3dc06f81b083d7) (w 0x10240548083083e 0x1a4054409f813e 0x20d203bc0770262 0x202a0f7c83f0002)))) (q (q (q (w 0x3ac5d941f1894e 0x7d603d876483e7 0x107c238837507de 0x69c0118310840f) (w 0x245c5a5887b03b6 0x272c03283890d5e 0x20e4544884c834f 0x69e48481a68433)) (q (w 0x9bc0d386f70431 0x133421882070a5a 0x31d441188390ffe 0x11c43a3847106ea) (w 0x7d60fa8746840f 0x7d210cc07b0e8d 0x315c3a341f588e2 0x8840fa83ee8443))) (q (q (w 0x7d61e2847106ea 0x2252114c551062d 0x8ae3f1849701d6 0x1a4433d84190039) (w 0x18c02e8d730be2 0xc3c0e98138803b 0x8be24785bf0afa 0x10c400e83b50832)) (q (w 0x8ba11cc7ff107e 0x1ffc41f84310452 0x24245a58238845f 0x8bc37986f710ca) (w 0x2dc46e0422f8712 0x44c07580f50fc6 0x1a4433a8a750042 0x2d2c00e82290766))))) (q (q (q (q (w 0x185443289090df2 0x1c7c38987190e36 0x1e5c41f8431045e 0x31ba00ec3890ffe) (w 0x1e5c5e288510456 0x52c5b040218712 0x21ac4ea803f0457 0x742d080210d5a)) (q (w 0x150c42587650e8e 0x7d4296853f0d1e 0x13341e283d30442 0x81c41188390f2e) (w 0x761ba8c7508e2 0x19ec1c183731809 0xec0c285f10a0e 0x31c224842706be))) (q (q (w 0x10c40628111019a 0x15f41fb848e8043 0x1be438f826d0b42 0x25fc18c80050162) (w 0x9f4010829f0ca2 0x208c3cb883f0862 0x2843a340058ffe 0x72c4e48049009e)) (q (w 0x62442580050fc6 0x14b429f868f02d2 0x1bc59381bf09ce 0x13341e983c1027a) (w 0x1626483c506ea 0xa4c55e80df1bed 0x107c03d83ef0a86 0x140de87650e8e)))) (q (q (q (w 0xdd463a88231482 0x64a010c01d08e2 0xfbc116803b805e 0x4fc01b403f89d2) (w 0x2554306860b1186 0x318c01f8293018a 0x212c01087e30eca 0x1324411883f1482)) (q (w 0xdd463a801d000a 0x74c3b2402188e2 0x112462c8302806f 0x23041fe87468093) (w 0x109c0c884dd01ee 0x1a3c01b84490092 0x4426480050a7e 0x31d4238801d0042))) (q (q (w 0x11c410c400586ea 0x1d941ba800507de 0x11c41e2822108e2 0x46013806a800b) (w 0xb7419985870531 0x61c24a80eb05be 0x273a00ec88110ca 0x8609e84c90312)) (q (w 0x762013c03308cd 0x762019c99f0c5a 0x84a01bc26f04ee 0x36f44bc404982fa) (w 0xd9a027ca9513aa 0x2c5c544406b8a9e 0xc5423e406f8a9e 0x2cc466584548163)))))) (q (q (q (q (q (w 0x1b9449b86f30e52 0xe2444686e711be 0x31e2f5849b0a9e 0x37e19e855d1549) (w 0x34ba09fc9530541 0x5f60798393137a 0x186030816f08b1 0x8d20c8c1a50685)) (q (w 0x64e0c180790262 0x72e2a0818309c9 0x5cc0c5810703ad 0x6a60d483be820f) (w 0x3dc13d81670445 0x3ac08182bf04be 0x1a405041d78566 0x27943b040a180ea))) (q (q (w 0x162411141f59076 0x1ec0428012840f 0x4a042cd9b014e 0x214053c41f083a) (w 0x8860cd8a708433 0x64a117c19b0319 0x168405f41938a82 0x55429789eb0afa)) (q (w 0x2fa0aac3350632 0x6d205fc4890b6a 0x2d211ac2d7163e 0x4c405442398486) (w 0xd8c497424580f2 0x19c0818d6c848f 0x88a0c2c39d030a 0x2c2206ec0dd151a)))) (q (q (q (w 0x97c17b424b855a 0x9ae11289da849f 0x34b2138c2431201 0x1a407b40198032) (w 0x70c6ae406980ce 0x147c60581e28387 0x12b415e42738a46 0x6de54c81b684eb)) (q (w 0x150455782750025 0x1a13ac1650a7e 0x15fc01883f50076 0x122003c5cb0272) (w 0xb6c16f8215051a 0x9cc39081588077 0x19c0c58d6c8093 0x56609e84e480cf))) (q (q (w 0x2102139c1350b2d 0xee0b283330076 0x36e4109828d05b5 0x12b4506427782ca) (w 0x11bc2ef80e684f3 0xa260dd802881cf 0x36a40ae82790415 0x300a073c0e702ca)) (q (w 0x33f43eb81f10666 0xc64000844d015a 0x348a0aec81908de 0x341c25c84670316) (w 0x7c4105c143020a 0x422680ad0fae 0x3840ae881908de 0x39e073809100da))))) (q (q (q (q (w 0xaf20aec32b0325 0x59421484ab0386 0x239c20c88208327 0x34c20e1c54f13ee) (w 0x224420c83f90a4a 0x317432841c38386 0x2c9a13cc263034a 0x2fa46248d070b1e)) (q (w 0x258423385850daa 0x12ec0008105113e 0xa36253846f0972 0x9bc39c80d1111d) (w 0xc64146802d014e 0xa46253846f0972 0x1f6c37988df1a2d 0x33f45df83b10666))) (q (q (w 0xa44414826f0a9e 0x12e420b83190002 0x1f9a148c4a708de 0xa34068826f04f2) (w 0x2f3c148883d1066 0x39c4f880910002 0x129c000820a84f3 0x29c39c420b88de)) (q (w 0x129c25c80ad005a 0x1f72146c20b08de 0x4105828d00e6 0x1d2c0168ba28417) (w 0x82c23784a70972 0x39c4f8809104f2 0x6a4420835081cf 0x1c945bc88370c92)))) (q (q (q (w 0x1fdc33586830dc2 0x2abc2e1420b8a9e 0x39c3a388150f66 0x17840f6874684f3) (w 0x39c13c881508d6 0xb7411281b683db 0x36cc47f857f1612 0x2a2c1958079172e)) (q (w 0x1d1c0828275057a 0x13b40c881b90fc6 0x594585882f0862 0x63c11283d08323) (w 0x13fc4d884e30e8e 0x58c16e832d0022 0x304c47f80070b02 0x2a2c1958541172e))) (q (q (w 0x129c0de8105157a 0x142a0b1c1650992 0xc1408f825317ba 0x20c1ce814d02a6) (w 0x3a20c7c4a70206 0x1c09b8035023a 0x1e29f807b007e 0x36cc57380111a39)) (q (w 0x22420a85610ab2 0x63c0038013072e 0x223c187874718ae 0x20e426481630fc6) (w 0x10c42538aaf0322 0x20bc13781bd01a2 0x39c0f681651616 0x2b9c51080f6800f))))))) (q (q (q (q (q (q (w 0x22404780118142 0x3a403b8212806b 0x36cc09b811d023e 0x4c03d822b1256) (w 0x5945578c57006a 0x86403a80f6806b 0x4a01fc0690812 0x315c01f80a900f6)) (q (w 0x129c01a403f80d2 0x1c0f684310e8e 0x129c008403581ce 0x1a412282128023) (w 0x1ec09b811d023e 0x21c044892b0026 0x2abc0c28c570022 0x1c01a874702ca))) (q (q (w 0x13fc535400781ce 0x20c1d182dd19da 0x35742bf85830266 0x10a4092812109f6) (w 0x315c03c804b083e 0x12f454582770e8e 0x20bc21884a7020a 0x223c3f1884b179e)) (q (w 0x3440de85e104de 0x1c425831903da 0x4f4584401181ce 0x60c2bf81330326) (w 0x494090813100f2 0x1f8c62b82bd0852 0x10ec41780730e8e 0x7b421884a7097a)))) (q (q (q (w 0x1c2f080111096 0x39c426816501ce 0x460c382e0800f 0x1e07380070ec9) (w 0xc2201ac54f0365 0x85c38a4073863a 0xc7a03ac53712b2 0x34f203bc4a1094a)) (q (w 0xe1c24e408786d6 0x230c05888b08113 0x2914454860d02d6 0x336a047c06501a2) (w 0x24742f840a18aae 0x31840cf816f0b6a 0x2c443d81db0ade 0x230c4dc86f900e6))) (q (q (w 0x194068860d0c22 0x1ce2458489077e 0x21a054c8ed1791 0x84a073c36b03f6) (w 0x59414540e982ca 0x47e0b288ce820b 0x36e20b1c165054d 0x594609416f82ca)) (q (w 0x6460b28dd0831f 0x349a0c9c1651129 0x59411a419f82ca 0x6ce47c881482cb) (w 0x15f20dbc1350b29 0x1c7c5ba8b8b0b46 0x25fc2bb86590dc2 0x9f413180a90bea))))) (q (q (q (q (w 0x221c44440a98632 0x6e629789510a9e 0x2720f6c8f9101d 0x25fc16741fb8286) (w 0x1b8438f816b1592 0x167c2fa85bb11de 0x14e03b805282d7 0x159412e823b1391)) (q (w 0x5c44ec82571b62 0x12ec593834880ef 0x47460f41718982 0x36601f870901b2) (w 0x153c46f82211705 0x32f468442138712 0x1ca10bc3df07ae 0x122c522808f0aae))) (q (q (w 0x126c28d40738912 0x325c246408f871e 0x17ac10b84770936 0xca441f87ff0712) (w 0x290441c854f1046 0x213400388231096 0x11dc6a6848e8443 0xe242f58217092e)) (q (w 0x20fc3ff88390a9e 0x2ca10bc0071046 0x15b41d6854d0706 0x4942bf8077027a) (w 0x1f8c0258c570012 0x1be461189e30e8e 0x1c6c37886611212 0x27543b2871f0e32)))) (q (q (q (w 0xf4c1ef83db07ae 0x1ffc24b8477091e 0x16c42f0859f107e 0x20540038823109a) (w 0x26404a809e8013 0xccc62b80691a9e 0x242442b89e30e8e 0xd243f086f11102)) (q (w 0x27543b287130e32 0xf4c1ef83db07ae 0x208c52487e30b3e 0x143844095800e) (w 0x27a440081710736 0x61c2648021027a 0x3640a885088043 0x1d1c1c1854d0096))) (q (q (w 0x220400e845116ba 0x20bc56f871310ca 0x16c42f081870042 0x213452487e30fc2) (w 0xfd401782ee803b 0x3dc149837b09d2 0x82444d4021817a 0x71c08082df0666)) (q (w 0x2f3c41784c90042 0x1d943f0801d037a 0x1f8c04a848f08ea 0x1ffc40a80091492) (w 0x1c4118319107e 0x8842d885e1042e 0x16c42f08c65109a 0x1142004c221000e)))))) (q (q (q (q (q (w 0x1abc0038823070a 0x155424d8b5d0e4e 0x208c42682210012 0x6246c94009800e) (w 0x4046fb80bd06f6 0x64a00ec7e100d2 0x1d1c3b2801d02ba 0x1f41b687e3092e)) (q (w 0x212c52088390bd6 0x7642680071046 0xcbc0c981f30c59 0x1bc5448765042a) (w 0x9bc0d387470dee 0xe2419487ff00ca 0xdb43f1849b092e 0x212c52088390bd6))) (q (q (w 0x213400e80071046 0x69c37b401d905e 0x31a010c26f0762 0xe2400e8c4d1a1e) (w 0x20e42a7883f0ffe 0x1c411884b1482 0x290441c886d109a 0x1c411884d1096)) (q (w 0xd040ce8656803b 0x2982017c26501ea 0x7ac05881a91042 0x12f420b80a703a2) (w 0x178441f87ff0eca 0x1c64484897f0b62 0x10040d9888101f6 0x1c7c33987470e26)))) (q (q (q (w 0x1c4118319152a 0x1c404f406f909a 0x298441782610cc6 0x7442bf8077027a) (w 0x1f8425e8069014e 0x1f8c2d885e10eca 0x1c740d986611846 0xc6454a871f0e8e)) (q (w 0x14d442680071046 0x14d420d8b7d0836 0x2a5438d86f900de 0x20ba037c319109a) (w 0x2adc00280cd1aaa 0xcdc2608ba90c92 0xd2442b8c5707a6 0x1ffc03784970946))) (q (q (w 0x25fc2d885e1107e 0x10040d9888110ca 0x2a5438f87470e26 0x213400388230632) (w 0x2f3c2c3801080df 0x1304002882f0166 0xccc1c1814f0692 0x11442a6811501d6)) (q (w 0x19940ab8c5710ae 0x1bc23a84991906 0x16c42f0859f0366 0x1d1c389888110ca) (w 0x1c7c3308c230fc6 0x208c4268319152a 0x7140d74011800e 0x2d9c538857b037a))))) (q (q (q (q (w 0x153c11e8213106e 0x25fc41f80111072 0x3ec38d86f911be 0x1f8c33987131102) (w 0x2a5438f86611846 0x213400e83190012 0x28e2004c0071046 0x150c1f74005800a)) (q (w 0x13240ac401180fe 0x247c49a8c6e803b 0x30c3418d0880df 0x1b0c29a85b70152) (w 0x3d4037849f18d6 0x1be1c48c4f0632 0xfe130803f0e8d 0x1dbc10f80fb0c85))) (q (q (w 0x30c44086710162 0x182c30988c30bea 0xc64089813f0c1a 0x2a5468c85b880e3) (w 0x23cc47a40778b3e 0x1224574407f95be 0x30c10686ad0916 0xb2432440958652)) (q (w 0x1a943948de51296 0x26618c866f0e36 0x27e1a888a31549 0x2da054c49b1041) (w 0x177c0a1827311d2 0x1bf411488b08163 0x16d418a831d0356 0x26fc5ec848b0912)))) (q (q (q (w 0x9f407a8c2d1276 0xdb43b440b38712 0x1d5400087610eba 0x11e04880470286) (w 0x6ec48280a70981 0x11c42ef872f0052 0x2440cc80470002 0x1da2023c009000e)) (q (w 0x2f60008761015a 0x7ec3af820f0ed1 0x31e23880010ec2 0xe2406380bd0ea9) (w 0x43b080070eba 0x7343b040bd8012 0x31e18c875b0002 0x1d438981a9009d))) (q (q (w 0x1ac109849b10c2 0x1da42cf85eb0a9e 0x23e465a848b0912 0x50c18c87630eae) (w 0x1d543ad80010ec2 0x1c3ae80bd018e 0x1da027c0470012 0x1c9c3b4839114de)) (q (w 0x1d8c3ab81a70e32 0x10c4000876104de 0x1c3ae8bcf0632 0x1ae004804f008e) (w 0x12644108cc90131 0x33f419e83370722 0x1da413783190bd6 0x1d8c3ab80010ec2)))))))) (q (q (q (q (q (q (q (w 0x11c027806b0eb6 0x11e00480070eba 0x29d2020c0411049 0x1a440bd8cd50cea) (w 0x106c305862d0d02 0xe445db8bb30932 0x13e03283890bd6 0x11c42ef81b711f5)) (q (w 0x24143cc82ec80d7 0x28b40dd84710bbe 0x24048806b0002 0x1f5c1b6801a80d7) (w 0x11c00089e50162 0x104194806b0122 0x1cfa058c0070012 0x17ac07584970326))) (q (q (w 0x9bc3f48811009e 0x2dc0c782030036 0x44f286a319c6 0x1ac04885df008e) (w 0x1c00480410652 0x292c48d404f8162 0x167c674856d02c2 0x126c24c83890a9e)) (q (w 0x1bcc34087130bd6 0x84c389807680d7 0x98a058c4990936 0x2ecc3258681078e) (w 0x2b407a806f0832 0x5d41ea406f8712 0x5541da83b30cf6 0x24641a68111162a)))) (q (q (q (w 0x1be443f817b04c6 0x18544bf886b0d0e 0x1ad435686b10cc2 0xc6407a8c4f08ae) (w 0x2b441340bd8712 0x240008007103a 0x23cc03b40c7809e 0x292424c849b1846)) (q (w 0xc640008835107a 0x1ba066c2b90212 0x2b415c8109108e 0x1c4a06cc431019a) (w 0x2f2088cd4b1766 0x4241c4811101b2 0x10c406680f50572 0x3360278009018e))) (q (q (w 0x229419e833703b9 0x209c0ba820f0086 0x20743ec81fb1036 0x240008007103e) (w 0x91417740d98632 0x112c053801307d6 0x2ef403480c50a8a 0x220407d87450246)) (q (w 0x1c4c339861512fe 0x20a441e8adf0e3e 0x1fd441a87dd03f6 0x11c40f085b10002) (w 0x33cc0d740fb8632 0x1be427c80df106e 0x1c6c46f888116ce 0x153c1c4807700d6))))) (q (q (q (q (w 0x1ae2f5849b0932 0x1ac41581fb0fbd 0x125c25c84170602 0x1ae1c485eb041e) (w 0x4463f381fb1065 0x22b41b180151555 0x19c3a54015882e 0xe7c01e80f7130a)) (q (w 0x40038bb90952 0x243f3847103c2 0x13141c480150972 0x3ec03581110a5e) (w 0x11c218831901b2 0x13c0048471019a 0x3d45a886bc802b 0x418c826f018e))) (q (q (w 0xf600a8009009e 0x66c033c12705c1 0x125c25180330a92 0x27d42a480668067) (w 0x53c0a982370242 0xccc0268bcb0066 0x194137831919fa 0x209c5e7881b13ba)) (q (w 0x11c4003881d0fb2 0xf40048001008e 0x522019c015009e 0x7041fe816f0b1e) (w 0x1614260807b0022 0x321c05380130a92 0x1d145de808309f6 0x20a44ee80f70202)))) (q (q (q (w 0x11c23881e10fba 0x2f3c01e80090002 0x82008c015009e 0x125c25c84170602) (w 0xff2010c54f0bd6 0x1ec0938d9b0cee 0xccc05380130a92 0x19b4041889b09f6)) (q (w 0x69c5de898501ee 0x5b4403874b13ba 0x10c45e7802104de 0x78421880210fce) (w 0x445e7800108e2 0x11c027803d0066 0xefa008c009002a 0x5dc0778d3513fa))) (q (q (w 0x7a404a86ad0dc2 0x122c18c852f00a2 0x2ca00ac8f90912 0x2f1408486ad05e2) (w 0xce06883890572 0x1d201eca2f0769 0x13e442086e912fe 0x66c2a7859f114e)) (q (w 0x64c026818901fa 0x17403182450bde 0x10641c3803d00b2 0x336456b8112807b) (w 0xf46ba88911ae6 0x23e4244848b01a2 0x379430c811a807b 0x2204335871f106e)))))) (q (q (q (q (q (w 0xa7432588c312fe 0x1224068803d0502 0xf618c854f11f2 0x13ac26183630415) (w 0x4dc09982311612 0x1e41228069023a 0x3ac0c982150306 0x12c425a8827007a)) (q (w 0x1f6406c814304e6 0x12243a08135018e 0x10ec47c881b0916 0x1fb40278319008e) (w 0x24000881d103e 0x1c008880b01a2 0x204403780bc807b 0x136000880f0fd2))) (q (q (w 0x50c40c80b10bd5 0x20443f4804d0fae 0x440048001101e 0x13601e804f0632) (w 0x146068878b0fb9 0xec10a80a1013d 0x35cc03880eb0326 0x2f3413f82810352)) (q (w 0x126c6ba86490cce 0x122424580d10632 0xee2cf843b11f2 0x18c4ac82330e09) (w 0x1c74395865300ba 0x34418c8bd91172 0x754275405d8b3e 0x4dc19982310bb2)))) (q (q (q (w 0x914034811d029e 0x3ac0c9818300f2 0x12d42cf803b00ba 0x7ec2cb883d0962) (w 0x1d1409a80510286 0x1fd441a843b1052 0x339a01dc0d10002 0xd9c04c829d0dca)) (q (w 0x153c04787df00a3 0x42418c80ad0b3e 0x17401987e680bb 0xc64028403381a2) (w 0x167c047854f01a2 0xd643d3836480a3 0x30c1b2405d86aa 0x174028851d0a42))) (q (q (w 0x194c060405181a2 0x3445ec88930e3a 0xed43448a7080bb 0x18e1c484190aa2) (w 0x31ac3d386ad10a1 0x1640cd80631bb2 0x60c0988245031a 0x3ac07780f30326)) (q (w 0x9cc25884b500ba 0x444419874b026a 0xae447c84890916 0x14406880150286) (w 0x30c67240158076 0x5428e851f0a42 0xec0198051100e 0x11c004804d01a2))))) (q (q (q (q (w 0x70a00ac03d009e 0xcf419b848b0912 0x202c4bc80d102d6 0x1c3f6881f103a) (w 0x9bc02783190022 0xce0048001002a 0x1224030870100e5 0x7b406883910916)) (q (w 0xee3fa8835101e 0x69c24c871900ed 0x20443f485eb0722 0x44019803b00a2) (w 0x13c5e7826f0632 0xce0048001002a 0x1e0198007104d 0x15c201dc0011079))) (q (q (w 0x3bc6ec84190aa2 0xe2412c82f51026 0x12240be80d104de 0xec40c88f901a2) (w 0x13c0088033000e 0x1e0048001002a 0x336453780a91511 0x1c4c38d88810df2)) (q (w 0x28f42d280888013 0x153c440833b1816 0x122c244801e8023 0xffc50b40158e5a) (w 0x27b45af80128067 0x3a400382708027 0x96c10382b08077 0xa01ec00703a6)))) (q (q (q (w 0xe404e4047800e 0x7243b2404d800e 0x1460298007009f 0xbf40b18df71515) (w 0x1f8c1208173052e 0x20e42f5836d092e 0x1a40454053800e 0x187408f80130322)) (q (w 0x74c003825b007a 0x6fc17587470eca 0x208c02984c9027a 0x1c02d884b00a2) (w 0xba43b24013909a 0x4c425804718b2 0x8fc26d4013800e 0xf600384cf11d2))) (q (q (w 0x14e003803904e5 0x4e009803d0231 0x139a01ec54f068d 0x16c409e801d0df6) (w 0x166003805b0026 0x255a02ec0a70971 0x186348863d0b42 0xb0c15f819d1ab1)) (q (w 0x87406d812a80c7 0x7402c8c1680cf 0x16c00985b10992 0x208a00ec00703a6) (w 0x19a027c007009e 0xdb44264059800e 0x13c3b2801d1072 0x315c18789ec803b))))))) (q (q (q (q (q (q (w 0x12643788747040a 0x16c452482550bc2 0x1c03281d301ea 0x4c0e98005109a) (w 0x1d94003801d009e 0x1400187e2800b 0x160268003800e 0x14440e87d9028e)) (q (w 0xc23880030002 0x7600381c88027 0x1600184710009 0x172027c0070561) (w 0x1d843a281d30a8a 0x43518a49092e 0xc23880070006 0x12028c0050026))) (q (q (w 0x32aa033c0130d46 0x14441e406b90d2 0x146001800100ce 0x1f7423880210fcd) (w 0x10c4266800500a2 0x11c00980030002 0x1612384e68007 0x14111865911c1)) (q (w 0x160018b09000e 0x4e003824d0471 0x1c001824b044d 0xcec0d2808c8043) (w 0xe409a802080a3 0x102010c00700b6 0x1c05a40678652 0x1c6003812a80df)))) (q (q (q (w 0x88a039c00703ed 0x1c1134075800e 0x1e600381d280ef 0x8fa03dc00701b5) (w 0x1c0714089800e 0x23600382408117 0x96a047c0070485 0x1c1434095800e)) (q (w 0x27600381048133 0xaba050c007051d 0x1c15940a9800e 0x2c600382b6815b) (w 0xb1a059c0070575 0x1c17940b5800e 0x3060038302817b 0xba2061c00702b5))) (q (q (w 0x1c0fc40c7800e 0x346003825e819b 0xa6a05cc0070171 0x1c06b40d9800e) (w 0x36e003832081af 0xe2071c007037d 0x1c02d4039800e 0x3be003816680b7)) (q (w 0x5ca012c0070049 0x1c0eb40f3800e 0x3f6003810681f7 0x372080c007049d) (w 0x1a8c4054007800e 0x302c062803281bb 0x23fc2ce80751142 0x4241e9853f0b96))))) (q (q (q (q (w 0x11bc0264033812a 0x3442c48bd4818b 0x3203bc07700de 0xf62006c05f1496) (w 0x15bc2d281e71a62 0xf433486f30762 0xcec028854f153e 0xe4653405184de)) (q (w 0x173c0d6834e820b 0x14b41f88a33093a 0x2b42e58709007e 0x1d9404a8aaf0066) (w 0x153c41f805b089a 0x16942bb859d171a 0x20e4425833b10e2 0x3140848003102a))) (q (q (w 0x4b40f382008067 0x198446f80110df2 0x1aa434f86a50ce6 0x21c45c685790066) (w 0x153c41f844d1a76 0x46062833b1072 0x864019c08305f1 0x36407d806901ee)) (q (w 0x129c04a8aaf015a 0x1cb433087470eca 0x314425833b0022 0x186c05788f48023) (w 0xefc141831305f6 0x130c293403f9162 0xe1c5c58229075a 0x1c9c37189090832)))) (q (q (q (w 0x152057c7290df2 0x252c057803f0912 0x226443586f903ce 0x1ca40d586730cc2) (w 0x21c4493872d0e4a 0x153c41f81090676 0x4400188150b3e 0x46062805b1072)) (q (w 0x156074808f00e9 0xe5c0bf803b01a5 0xee27685030a0a 0x156059817f00a9) (w 0x15470482510015 0x31442581cb0076 0xfa41be802b1612 0x38c001805b09ca))) (q (q (w 0x2e00884c9027a 0x23dc00286610029 0x66c40a883f0676 0x80c05e8e0904f6) (w 0x2c2d8854b184a 0x2c2427280e307d2 0x31400884c9027a 0x1134084800300b6)) (q (w 0xdc0878d24800b 0xcec0d2854f007a 0x4600281f50017 0xbe4052812900e5) (w 0x20c0818589029a 0x2abc08080a717aa 0x15e447b4015894e 0x21a419d819d1bbe)))))) (q (q (q (q (q (w 0x543a3402b9102 0x40028c59012a 0x4400081190eca 0x5620c88488023) (w 0x3a01dc0ed0ff5 0x18f450b80cf10ee 0x21ac4ab894b18c2 0x19fc56a400f9132)) (q (w 0x5e406580230346 0x309c67881db10f6 0x3c335862f0d06 0x2ad455289f90aaa) (w 0xcec43488810056 0x1942cf803d04de 0x29e46308018801f 0xec43d8015033a))) (q (q (w 0x18b434f86f319e2 0xcec00786690c16 0x27e2007c06504de 0x220431d803f08f6) (w 0x19a4335855510d2 0xf74613809f0a6a 0x7f40ff82830626 0xcec2268109001e)) (q (w 0xf400180e103de 0x1413780110b3e 0x237c04b806a800b 0x21ec2b58086801f) (w 0x1aa4352897b0d0e 0x46067836b0872 0x6608c806700f9 0x208a011c261045d)))) (q (q (q (w 0x37f455a402b8302 0x373a02ac0f50192 0xc035c82300fa 0x8c19f407d800a) (w 0xac2a78bbf0676 0x4bc06d40238072 0x1d1404e822b0062 0x16c001836d0ec2)) (q (w 0x177c25a81190046 0x841878053009a 0x1f400081350072 0xfa011c00500b6) (w 0x21ac4b889570592 0x19a4335855710d2 0xcec2cf8c27013e 0x24f4020403184de))) (q (q (w 0x144186402b8056 0x408484cd0232 0xc002802300fa 0x106c06780e6807f) (w 0xc4c18d8a790916 0xc402a865718ee 0xbc19d826f1492 0x20d4032825501ea)) (q (w 0xac01f86a3101e 0xc011807d0002 0x31e2002c0050212 0x1442640238006) (w 0x8ac09780a88057 0x1d2c04e8023005f 0x14c02684b50ed2 0xe4062801b0042))))) (q (q (q (q (w 0xc02d802b026a 0x2fc21b401b800a 0xb0c678810b0626 0x21a43178899184e) (w 0x1bfc4dc866f0c5a 0x694137887b12f6 0xb041c683268063 0x9c03080eb0bd2)) (q (w 0xec0188333066a 0x252c2a985510022 0x21a446f800f0c26 0x18b431a889910d6) (w 0x244032887b0c5e 0xc40c8109096e 0x441e81a5108e 0xac23784a704de))) (q (q (w 0x209a007c0050036 0xac00080050d7a 0x212002c01b001e 0x36407b81030066) (w 0x1a45578095014e 0x1f8a007c4a7015a 0x1f92008c005018a 0xd2c591401b896e)) (q (w 0x35c6308d1b0c5e 0x9bc59a8a890a6e 0x21ec4ab82108057 0x18544bd886b0226) (w 0x5c01586ff0dea 0x9c075810301ee 0x20dc66e80df0666 0x9bc2a784ed00ca)))) (q (q (q (w 0x301c1d840178b3e 0x129c00b87290df2 0x11bc07c801b0a9e 0x443ef81090fc6) (w 0x1425380030fae 0x1f8a008c0050fce 0x1400887dd0002 0x8c01787388023)) (q (w 0x165c25a8755013a 0x4d401c80210b36 0x443f18ce300b6 0x321200bc0050006) (w 0xc6c18981a100be 0x21c467e80370e4a 0x3463b401b8b3e 0xcdc41080090b72))) (q (q (w 0xe4424c801b067a 0x194137859f0bd6 0x643ef81090fce 0x5c3f180010fba) (w 0x143eb80110fb2 0x3da001c0470006 0x1c2002c07b0116 0x7a004c08b01de)) (q (w 0x3644c87cb0ee6 0x28404c80ef01fd 0x4601c80fd01a2 0x26416e818b0009) (w 0x40c0688074802f 0x1200cc4671946 0x23400b4005816a 0x129c5e8819e802f))))))))) (q (q (q (q (q (q (w 0x1c9200dc46b0846 0x1224245801f0b8e 0x17da00fc2b90212 0x24bc2de862f0146) (w 0x167c076810b003e 0xda419d82b90212 0x21ac10d82d0803f 0x1c9433986610c2a)) (q (w 0x9a405d40218e5a 0x18bc16188f50efe 0x8400686590c1a 0x4242cf8815003e) (w 0xae4032833b107e 0x179c0d28b46801b 0xae40848b1303b2 0x860dd80c2803f))) (q (q (w 0x1d92011c1410fc5 0x9e187807300f2 0x652015c5890161 0x4e40038075045a) (w 0x502003c00300f2 0x1624003402f8006 0xc0a08ce2800f 0x22408b40318122)) (q (w 0x1f6c00588288067 0x2c3b040378006 0x1d843b182668077 0x363a01fc52f0eb6) (w 0x337401a8725074a 0x20c1354035841e 0x1dc07b80a7032a 0x9601280d9155e)))) (q (q (q (w 0x4643a3800f0ec9 0x1d942538024801f 0xcec6138747061e 0x96001800b1072) (w 0x20540d1801f1a05 0x2ad400d887b002a 0x21a448489170df2 0x94334866d0cde)) (q (w 0x3164005883900ca 0x46419d800f04de 0x3e001882f0fc6 0x12f4068813b01ed) (w 0x129c0c280ad0096 0x17843a382671072 0x20bc297883f0b62 0xc00e88150676))) (q (q (w 0x1f8c3b2801d001a 0xc084800f105e 0xa24082400d808e 0xc23780010122) (w 0x560018048801f 0x1d0a00dc06d0019 0x7e001809b00ba 0xc3c233866101f5)) (q (w 0x10c01f83830e5a 0x3840f8820f19ba 0x34007846f0002 0xcec02b40258676) (w 0x1d14253805c807f 0x40128015007e 0x34007846f005a 0xcdc1368c60802b))))) (q (q (q (q (w 0x6e45fd8b8b067a 0x25bc26285e504ce 0x540f187dd0fae 0xb400d801f0a5e) (w 0x34007846f0002 0x20a200ac0030212 0x6e00187db007a 0x19643178b130509)) (q (w 0x155452f863d01ca 0x7bc18d801d0aae 0x2c661803b116e 0x9bc29783dd0676) (w 0xc3c0b480188017 0x129c51d87550706 0x1f742a7820f0e1a 0x9bc00d852f0016))) (q (q (w 0x11bc0008109002a 0x11c006800f0b3e 0x2c01788248017 0x3e0058822801b) (w 0x3c00080351039 0x206c006859f0a5e 0x1f64001833b0016 0xda005c0470016)) (q (w 0x36001882f0002 0x1b8c07a8adb11e9 0x337439687270cc2 0x3401c88e90122) (w 0x1f6c000833b1052 0x36001800b105e 0x2c22680390045 0x23a4011400f8006)))) (q (q (q (w 0xc005844d001e 0x56086800a801f 0x107c5cc81b106fd 0x125c02584bd014e) (w 0x2c03c8a490e8e 0x1f8c2f087650006 0x6e00780390033 0x2b7a00cc00f0031)) (q (w 0x5a41878da711d6 0x1624060836300e6 0x11c403c804f0896 0x46400a8760803f) (w 0x6c00c8001003e 0x3e006800f0232 0x11c428c85df0065 0x1d9200cc00318b2))) (q (q (w 0x3c00c88e9018e 0x13c18780068033 0x464137803b1986 0x31da003c4710002) (w 0x1c3429580d51496 0x13142f28bfb039e 0x1c3ef87dd0a9e 0x14bc2cf81090002)) (q (w 0x9bc00c8119001a 0x1d92003c00f0016 0x330c18780270056 0x46400387e318b2) (w 0x34007826f0032 0x1ac3f140078006 0x36003800b089a 0x3e005844d0061)))))) (q (q (q (q (q (w 0x2c000836d1051 0x155c45b40198006 0xcec1898c770352 0x126424d801503de) (w 0x6a200dc00b1492 0x6c661807f0506 0x29240a2849b0932 0x6400a81ef101e)) (q (w 0x167c000800b01ea 0x1f6c08687dc802b 0x4084800b002a 0xc003800d001e) (w 0x2e4268007808e 0x1bc07b804502c9 0x36079808d00b2 0x1c007c01d0ed1))) (q (q (w 0x3a40098768802b 0x1a40da814b0262 0xe242af874b0336 0x65c02c8015104e) (w 0x43f3883d1032 0x4e003800b0072 0x2c03381050121 0x20ca00cc013002b)) (q (w 0x305200dc0070006 0x209c016846f094e 0x24c369874b17fa 0x42d8883d0eb2) (w 0x4c00c8003000e 0x4e00387e70016 0x24050800d0009 0xe440c8197002e)))) (q (q (q (w 0x1c0058013011a 0x2e22004c015000b 0x191441386c3093e 0xa94244848b0022) (w 0x2e40af87690da6 0x1d64004852f1756 0x211c41e88071066 0x4c00580390002)) (q (w 0x160018007000a 0x244020846f0051 0x1c00788268013 0x340038818801b) (w 0x1af406187e6801b 0x1c00081bb08e2 0x1f5a007c003000a 0x3c07080b701ba))) (q (q (w 0x14005800d089a 0x363c004400d8006 0xda443d81bb0c5e 0x20cc22687e7034a) (w 0x2c1378001107a 0x1c00680050006 0x2c000846f0042 0x3c4004c003000a)) (q (w 0x3e001800d000a 0x3c00580010155 0x32008c0050006 0x4e007801103ca) (w 0x18bc134824900c5 0x17a46ba892f0cb2 0x33c1c2838b0bde 0x1945a48c050192))))) (q (q (w 0x424004806706d2 0x3d40f780110572 0x14007800b0026 0xe240ef4009801a) (w 0x1d6404680cd0102 0x1c00680050fce 0x3c005801b0006 0x2c000883d0012)) (w 0xe 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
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
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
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
  intro h12 h16 h28 h32 h36 h41 h44 h52 h56 h58 h59 h64 h79 h100 h110 h112 h120 h122 h123 h127 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u80 := (R u16 Z777 16)
  have u14 := (R u32 (R u16 (R u12 Z789 12) 16) 32)
  have u8 := (R u32 (R u16 (R u12 Z794 12) 16) 32)
  have u48 := (R u32 (R u16 (R u12 Z796 12) 16) 32)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753263 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4098 u60 60),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 (R Z1059 u5 5) 21),Z1983,Z3372⟩,⟨(R Z296 u69 69),(R u57 Z1245 57),(R u101 Z2316 101),Z3652⟩,⟨(R u79 Z555 79),(R u85 Z1481 85),Z2636,Z3833⟩,⟨Z921,(R Z1762 u100 100),(R u121 Z2940 121),Z3996⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4128,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1085 21),(R (R Z2060 u100 100) u120 120),Z3495⟩,⟨(R Z401 u80 80),(R (R Z1314 u28 28) u58 58),(R u112 Z2409 112),Z3708⟩,⟨(R u79 Z648 79),Z1533,(R u37 (R u21 Z2719 21) 37),Z3880⟩,⟨Z943,(R Z1813 u100 100),(R u57 Z3111 57),Z4017⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4157 u60 60),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1141 21),Z2158,Z3524⟩,⟨(R u65 Z450 65),(R (R Z1365 u28 28) u59 59),(R u112 (R (R Z2487 u80 80) u110 110) 112),Z3749⟩,⟨(R u79 Z764 79),Z1571,Z2797,(R Z3908 u8 8)⟩,⟨Z979,(R u101 Z1889 101),Z3186,Z4039⟩⟩,⟨⟨(R u12 Z155 12),Z1182,(R Z2217 u123 123),Z3579⟩,⟨Z504,(R Z1393 u123 123),Z2586,Z3786⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R u65 Z1704 65) 101),Z2851,(R Z3954 u14 14)⟩,⟨Z1020,Z1931,(R (R (R Z3312 u96 96) u120 120) u127 127),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4102 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1064 85),(R u101 Z1988 101),Z3418⟩,⟨(R u79 Z335 79),(R u121 Z1268 121),Z2335,Z3658⟩,⟨(R Z562 u76 76),(R u85 Z1490 85),(R Z2645 u123 123),Z3841⟩,⟨Z925,(R u36 Z1773 36),(R u121 Z2944 121),Z4002⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4141,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1106 85),(R u121 Z2102 121),Z3505⟩,⟨(R Z405 u80 80),Z1326,(R u112 (R u79 Z2417 79) 112),Z3715⟩,⟨Z702,Z1545,(R u101 (R u85 Z2745 85) 101),Z3884⟩,⟨Z953,(R u36 Z1825 36),(R u121 Z3137 121),Z4023⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4161 u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1154,(R (R Z2168 u110 110) u122 122),Z3543⟩,⟨(R u12 Z463 12),Z1369,(R u121 Z2516 121),Z3757⟩,⟨(R u79 Z770 79),(R u32 Z1608 32),(R Z2802 u120 120),(R Z3916 u8 8)⟩,⟨Z983,(R u101 Z1894 101),(R (R Z3207 u110 110) u122 122),Z4044⟩⟩,⟨⟨Z179,(R u32 Z1193 32),(R Z2222 u123 123),Z3614⟩,⟨(R Z509 u76 76),Z1435,(R Z2592 u122 122),Z3792⟩,⟨Z883,(R u36 Z1726 36),(R u56 Z2863 56),(R (R Z3960 u14 14) u127 127)⟩,⟨Z1029,(R u101 Z1937 101),Z3321,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4118,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1069 85),(R u101 Z1998 101),Z3436⟩,⟨(R u79 Z346 79),Z1282,(R (R Z2353 u14 14) u48 48),Z3665⟩,⟨(R u16 (R u12 Z576 12) 16),(R u32 Z1501 32),Z2682,Z3868⟩,⟨Z929,Z1783,Z3097,Z4007⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4146,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1111 85),Z2117,Z3510⟩,⟨(R Z429 u41 41),(R Z1337 u122 122),(R u112 Z2467 112),Z3721⟩,⟨(R Z718 u80 80),(R Z1550 u96 96),(R u56 Z2765 56),(R Z3898 u8 8)⟩,⟨Z959,(R (R u36 Z1841 36) u52 52),Z3158,Z4028⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1159 85),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3568⟩,⟨(R u12 Z475 12),Z1378,(R (R Z2562 u52 52) u58 58),Z3774⟩,⟨(R (R u79 Z774 79) u80 80),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u56 Z2812 56),(R Z3943 u14 14)⟩,⟨Z992,(R u101 (R Z1904 u69 69) 101),Z3227,(R Z4049 u127 127)⟩⟩,⟨⟨Z247,Z1214,(R u112 Z2261 112),Z3618⟩,⟨(R u12 Z520 12),(R (R Z1446 u76 76) u96 96),Z2613,Z3825⟩,⟨Z898,Z1732,(R u56 (R Z2882 u52 52) 56),Z3984⟩,⟨Z1037,Z1958,Z3327,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4123 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1078 21),(R u56 (R u36 Z2017 36) 56),Z3447⟩,⟨Z389,Z1305,Z2394,Z3674⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u32 Z1513 32),(R (R Z2699 u100 100) u120 120),Z3876⟩,⟨Z934,Z1809,(R (R Z3101 u122 122) u123 123),Z4013⟩⟩,⟨⟨⟨Z87,(R Z4151 u60 60),Z87,Z87⟩,(R u21 Z1130 21),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3517⟩,⟨(R u65 Z441 65),Z1341,(R u112 (R (R Z2483 u80 80) u110 110) 112),Z3737⟩,⟨(R (R Z723 u80 80) u110 110),(R u32 Z1558 32),Z2770,(R Z3902 u8 8)⟩,⟨Z969,(R u37 Z1873 37),(R (R Z3180 u58 58) u64 64),(R Z4033 u127 127)⟩⟩,⟨⟨Z141,(R u85 Z1169 85),(R (R Z2196 u41 41) u59 59),Z3574⟩,⟨Z492,(R Z1389 u123 123),(R (R Z2567 u52 52) u58 58),Z3780⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1678 1) 37),(R u56 Z2816 56),(R Z3948 u14 14)⟩,⟨(R (R Z1014 u28 28) u52 52),(R u37 Z1908 37),(R (R Z3234 u59 59) u64 64),Z4055⟩⟩,⟨⟨Z287,(R (R Z1234 u96 96) u120 120),(R u37 Z2290 37),Z3635⟩,⟨Z532,(R u21 Z1456 21),(R (R Z2619 u52 52) u59 59),Z3829⟩,⟨Z904,Z1757,(R u57 Z2925 57),Z3990⟩,⟨Z1041,(R u37 Z1969 37),Z3335,Z4091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4099,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1060 85),(R u101 Z1985 101),Z3401⟩,⟨(R u79 Z331 79),(R u57 Z1248 57),(R u101 Z2320 101),Z3653⟩,⟨(R u79 Z556 79),(R u85 Z1482 85),(R Z2641 u123 123),Z3835⟩,⟨Z922,Z1765,(R u121 Z2941 121),Z3997⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4130 u60 60),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1102,(R u121 Z2093 121),Z3496⟩,⟨Z402,Z1316,(R u112 (R u79 Z2412 79) 112),Z3710⟩,⟨Z650,Z1536,(R u37 (R u21 Z2720 21) 37),Z3881⟩,⟨Z944,(R Z1814 u100 100),(R u57 Z3112 57),Z4018⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4158,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1142 21),(R (R Z2164 u110 110) u122 122),Z3525⟩,⟨Z455,(R (R Z1366 u28 28) u59 59),Z2488,Z3752⟩,⟨(R u79 Z765 79),(R u79 Z1591 79),Z2798,(R Z3910 u8 8)⟩,⟨Z980,(R u101 Z1890 101),Z3193,Z4040⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u32 Z1187 32),(R Z2219 u123 123),Z3589⟩,⟨Z505,Z1422,(R Z2588 u122 122),Z3787⟩,⟨(R u85 (R u65 Z868 65) 85),Z1712,(R (R Z2854 u120 120) u127 127),(R Z3955 u14 14)⟩,⟨Z1021,(R u101 Z1932 101),Z3317,(R Z4062 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4114,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1065 85),(R u101 Z1995 101),Z3432⟩,⟨Z336,(R u121 Z1271 121),Z2346,Z3660⟩,⟨(R u16 (R u12 Z566 12) 16),(R u85 Z1493 85),(R Z2646 u123 123),Z3854⟩,⟨Z926,(R u36 Z1774 36),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4003⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4142,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1107 85),(R u121 Z2106 121),Z3506⟩,⟨Z406,Z1328,(R u79 Z2421 79),Z3716⟩,⟨Z703,Z1546,(R u101 (R u85 Z2746 85) 101),Z3885⟩,⟨Z954,(R u36 Z1831 36),(R u121 Z3138 121),Z4024⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4165 u60 60),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1156 85),(R (R Z2169 u110 110) u122 122),Z3563⟩,⟨Z469,Z1372,Z2537,Z3763⟩,⟨(R (R u79 Z771 79) u80 80),(R u32 (R u16 Z1609 16) 32),(R Z2803 u120 120),(R (R Z3917 u8 8) u127 127)⟩,⟨Z985,(R u101 Z1895 101),(R (R Z3209 u110 110) u122 122),Z4045⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u56 Z1195 56),(R u112 Z2250 112),Z3615⟩,⟨Z512,(R (R Z1441 u76 76) u96 96),(R Z2593 u122 122),Z3816⟩,⟨Z894,(R u36 Z1727 36),(R u56 Z2869 56),Z3981⟩,⟨Z1033,(R u101 Z1938 101),Z3322,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4119,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z2000 101),Z3437⟩,⟨(R Z349 u69 69),Z1288,(R Z2354 u14 14),Z3666⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R u32 Z1504 32),Z2688,Z3873⟩,⟨Z930,Z1785,Z3098,Z4008⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4147 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1112 85),Z2135,Z3512⟩,⟨(R u65 Z434 65),(R Z1338 u122 122),(R u112 Z2469 112),Z3722⟩,⟨(R (R Z719 u80 80) u110 110),Z1553,(R u56 Z2766 56),(R Z3899 u8 8)⟩,⟨Z960,(R (R (R u36 Z1842 36) u44 44) u52 52),Z3166,Z4029⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1166 85),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3569⟩,⟨Z479,Z1379,(R (R Z2563 u52 52) u58 58),Z3775⟩,⟨(R (R u79 Z775 79) u80 80),Z1659,(R u56 Z2813 56),(R Z3944 u14 14)⟩,⟨(R Z1010 u28 28),Z1905,Z3231,Z4051⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u14 14),Z1220,(R (R Z2273 u76 76) u100 100),Z3619⟩,⟨(R u12 Z521 12),Z1447,(R (R Z2615 u52 52) u59 59),Z3826⟩,⟨Z899,Z1737,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3985⟩,⟨Z1038,(R u37 Z1959 37),Z3328,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4125,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1080 21),(R u56 (R u36 Z2023 36) 56),Z3449⟩,⟨Z392,(R (R Z1310 u28 28) u58 58),Z2399,Z3677⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u32 Z1515 32),Z2700,Z3877⟩,⟨Z936,Z1810,(R (R Z3102 u122 122) u123 123),Z4014⟩⟩,⟨⟨⟨Z88,Z4152,Z88,Z88⟩,(R u21 Z1131 21),(R (R Z2142 u41 41) u58 58),Z3519⟩,⟨(R u65 Z446 65),Z1352,(R u112 (R (R Z2484 u80 80) u110 110) 112),Z3742⟩,⟨(R u79 Z761 79),(R u32 Z1560 32),Z2771,(R Z3904 u8 8)⟩,⟨Z970,(R u37 Z1878 37),(R (R Z3181 u58 58) u64 64),Z4034⟩⟩,⟨⟨(R u12 Z149 12),(R u85 Z1170 85),Z2205,Z3575⟩,⟨Z495,(R Z1390 u123 123),Z2579,Z3782⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1692 65) 101),Z2823,(R Z3950 u14 14)⟩,⟨(R (R Z1015 u28 28) u52 52),(R u37 Z1910 37),(R (R Z3236 u59 59) u64 64),Z4057⟩⟩,⟨⟨Z288,Z1235,(R u37 Z2291 37),Z3641⟩,⟨(R u79 Z550 79),Z1470,Z2626,Z3830⟩,⟨Z906,Z1758,(R u57 Z2927 57),Z3991⟩,⟨(R u21 Z1044 21),(R u37 Z1970 37),Z3337,Z4092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4100,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1061 85),(R u101 Z1986 101),Z3410⟩,⟨Z333,(R u57 Z1251 57),(R u101 Z2322 101),Z3654⟩,⟨(R u79 Z557 79),(R u85 Z1487 85),(R Z2642 u123 123),Z3839⟩,⟨Z923,(R u36 Z1770 36),(R u121 Z2942 121),Z3998⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4131,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1103 85),(R u121 Z2096 121),Z3500⟩,⟨(R Z403 u80 80),Z1317,(R u112 Z2413 112),Z3712⟩,⟨Z651,Z1543,(R u101 (R u85 Z2736 85) 101),Z3882⟩,⟨Z945,(R u36 Z1819 36),(R u57 Z3117 57),Z4020⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4159,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1143 21),(R (R Z2166 u110 110) u122 122),Z3534⟩,⟨Z459,(R Z1367 u59 59),(R u57 Z2490 57),Z3754⟩,⟨(R u79 Z766 79),(R u79 Z1596 79),Z2799,(R Z3911 u8 8)⟩,⟨Z981,(R u101 Z1891 101),(R (R Z3205 u110 110) u122 122),Z4042⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u56 Z1189 56),(R Z2220 u123 123),Z3591⟩,⟨(R Z506 u76 76),Z1424,(R Z2589 u122 122),Z3789⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1723 36),(R (R Z2856 u120 120) u127 127),(R (R Z3958 u14 14) u60 60)⟩,⟨Z1023,(R u101 Z1934 101),Z3318,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4116,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1066 85),(R u101 Z1996 101),Z3433⟩,⟨(R u79 Z343 79),(R u121 Z1274 121),(R Z2350 u48 48),Z3661⟩,⟨(R u12 Z567 12),Z1496,Z2675,Z3861⟩,⟨Z927,(R u36 Z1775 36),Z3095,Z4004⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4143,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1108 85),(R u121 Z2109 121),Z3508⟩,⟨(R u1 Z408 1),Z1331,(R u79 Z2426 79),Z3718⟩,⟨Z705,(R Z1547 u96 96),Z2753,Z3886⟩,⟨Z956,(R (R (R u36 Z1839 36) u44 44) u52 52),(R u121 Z3150 121),Z4026⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4166 u60 60) u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1157 85),Z2170,Z3564⟩,⟨(R u12 Z473 12),Z1373,Z2541,Z3769⟩,⟨(R (R u79 Z772 79) u80 80),(R u32 (R u16 Z1614 16) 32),Z2806,(R Z3941 u14 14)⟩,⟨Z989,(R u101 Z1896 101),(R (R Z3210 u110 110) u122 122),(R Z4047 u60 60)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R u56 (R u32 Z1197 32) 56),Z2252,Z3616⟩,⟨(R u12 Z515 12),(R (R Z1443 u76 76) u96 96),Z2594,Z3817⟩,⟨Z896,(R u36 Z1728 36),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3982⟩,⟨Z1035,(R u101 Z1941 101),Z3323,Z4083⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4121 u60 60),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1076,Z2009,Z3439⟩,⟨Z383,Z1293,(R (R Z2355 u14 14) u48 48),Z3668⟩,⟨Z618,Z1507,(R (R Z2696 u100 100) u120 120),Z3874⟩,⟨Z932,Z1791,(R (R Z3099 u122 122) u123 123),(R Z4011 u60 60)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4148,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1128,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3514⟩,⟨(R u65 Z437 65),(R Z1339 u122 122),(R u112 Z2478 112),Z3724⟩,⟨(R (R Z720 u80 80) u110 110),(R u32 Z1554 32),(R u56 Z2767 56),(R Z3900 u8 8)⟩,⟨Z962,(R (R (R u36 Z1843 36) u44 44) u52 52),Z3178,(R Z4031 u60 60)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1167 85),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3570⟩,⟨(R Z484 u14 14),Z1381,(R (R Z2565 u52 52) u58 58),Z3776⟩,⟨(R u79 Z776 79),(R u37 (R u1 Z1666 1) 37),(R u56 Z2814 56),(R Z3945 u14 14)⟩,⟨(R (R Z1011 u28 28) u52 52),(R u37 Z1906 37),(R (R Z3232 u59 59) u64 64),Z4052⟩⟩,⟨⟨Z284,(R (R Z1230 u96 96) u120 120),Z2276,Z3620⟩,⟨(R u12 Z522 12),(R u21 Z1449 21),(R (R Z2616 u52 52) u59 59),Z3827⟩,⟨Z901,Z1755,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3986⟩,⟨Z1039,(R u37 Z1960 37),Z3331,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4126,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1081 21),(R u112 Z2046 112),Z3488⟩,⟨Z395,(R (R Z1311 u28 28) u58 58),(R (R Z2404 u15 15) u48 48),Z3680⟩,⟨(R u79 Z645 79),Z1518,(R u37 (R u21 Z2710 21) 37),Z3878⟩,⟨Z941,Z1811,Z3105,(R Z4015 u127 127)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4153 u127 127),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1133 21),(R (R Z2143 u44 44) u58 58),Z3521⟩,⟨(R u65 Z447 65),(R (R Z1363 u28 28) u59 59),(R u112 (R (R Z2485 u80 80) u110 110) 112),Z3746⟩,⟨(R u79 Z762 79),(R u32 Z1562 32),Z2778,(R Z3905 u8 8)⟩,⟨Z971,(R u37 Z1882 37),(R Z3183 u58 58),Z4036⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u85 Z1171 85),Z2211,Z3577⟩,⟨Z502,(R Z1391 u123 123),Z2580,Z3783⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1698 65) 101),Z2824,(R Z3951 u14 14)⟩,⟨Z1017,(R u37 Z1911 37),(R Z3237 u59 59),Z4058⟩⟩,⟨⟨Z290,(R u57 Z1239 57),(R Z2299 u41 41),Z3644⟩,⟨(R u79 Z551 79),(R u85 Z1475 85),Z2627,Z3831⟩,⟨Z908,(R Z1760 u100 100),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z3992⟩,⟨(R u21 Z1046 21),(R u37 Z1971 37),Z3339,Z4093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4101 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1062 85),(R u101 Z1987 101),Z3417⟩,⟨(R u79 Z334 79),(R u121 Z1265 121),(R Z2325 u110 110),Z3656⟩,⟨Z558,(R u85 Z1488 85),(R Z2644 u123 123),Z3840⟩,⟨Z924,(R u36 Z1771 36),(R u121 Z2943 121),Z4001⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4132 u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1104 85),(R u121 Z2100 121),Z3501⟩,⟨(R Z404 u80 80),Z1325,(R u112 (R u79 Z2415 79) 112),Z3713⟩,⟨(R Z669 u69 69),Z1544,(R u101 (R u85 Z2742 85) 101),Z3883⟩,⟨Z946,(R u36 Z1822 36),(R u57 Z3118 57),Z4021⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4160 u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1144 21),(R Z2167 u122 122),Z3540⟩,⟨(R u12 Z462 12),Z1368,Z2511,Z3756⟩,⟨(R u79 Z768 79),(R (R Z1601 u96 96) u127 127),(R Z2801 u120 120),(R (R Z3915 u8 8) u60 60)⟩,⟨Z982,(R u101 Z1892 101),(R Z3206 u122 122),Z4043⟩⟩,⟨⟨Z173,(R u56 (R u32 Z1191 32) 56),(R Z2221 u123 123),Z3613⟩,⟨(R Z507 u76 76),Z1429,(R Z2591 u122 122),Z3791⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1724 36),(R u56 Z2862 56),(R Z3959 u14 14)⟩,⟨Z1026,(R u101 Z1935 101),Z3319,(R Z4064 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4117,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1068 85),(R u101 Z1997 101),Z3434⟩,⟨(R u79 Z344 79),(R u121 Z1277 121),(R (R Z2351 u14 14) u48 48),Z3663⟩,⟨(R u16 (R u12 Z570 12) 16),Z1500,Z2677,Z3866⟩,⟨Z928,Z1782,Z3096,Z4006⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4145 u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1109 85),Z2112,Z3509⟩,⟨(R u1 Z417 1),(R Z1336 u122 122),(R u112 Z2466 112),Z3719⟩,⟨Z714,(R Z1548 u96 96),(R u56 Z2764 56),(R (R Z3896 u8 8) u14 14)⟩,⟨Z957,(R (R u36 Z1840 36) u44 44),(R Z3155 u127 127),Z4027⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4167 u127 127),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1158 85),Z2188,Z3566⟩,⟨(R u12 Z474 12),Z1375,Z2548,Z3773⟩,⟨(R (R u79 Z773 79) u80 80),(R u32 (R u16 Z1620 16) 32),(R u56 Z2811 56),(R Z3942 u14 14)⟩,⟨Z990,(R u101 Z1898 101),Z3225,Z4048⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R u56 (R u32 Z1200 32) 56),(R u112 Z2255 112),Z3617⟩,⟨(R u12 Z516 12),(R (R Z1445 u76 76) u96 96),Z2607,Z3823⟩,⟨Z897,Z1729,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3983⟩,⟨Z1036,(R Z1957 u110 110),Z3325,Z4084⟩⟩⟩,⟨⟨⟨⟨Z35,Z4122,Z35,Z35⟩,(R u21 Z1077 21),Z2011,Z3443⟩,⟨Z386,Z1296,Z2382,Z3670⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u32 Z1511 32),(R (R Z2698 u100 100) u120 120),Z3875⟩,⟨Z933,Z1808,(R (R Z3100 u122 122) u123 123),(R Z4012 u60 60)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4149,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1129,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3515⟩,⟨(R u65 Z440 65),(R Z1340 u122 122),(R u112 (R Z2482 u110 110) 112),Z3733⟩,⟨(R (R Z721 u80 80) u110 110),(R u32 Z1557 32),(R u56 Z2768 56),(R Z3901 u8 8)⟩,⟨Z967,(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R Z3179 u58 58) u64 64),Z4032⟩⟩,⟨⟨Z139,(R u85 Z1168 85),(R (R Z2195 u44 44) u59 59),Z3572⟩,⟨Z491,Z1384,(R Z2566 u58 58),Z3778⟩,⟨Z830,(R u37 (R u1 Z1672 1) 37),(R u56 Z2815 56),(R Z3947 u14 14)⟩,⟨(R (R Z1013 u28 28) u52 52),(R u37 Z1907 37),(R (R Z3233 u59 59) u64 64),Z4054⟩⟩,⟨⟨Z285,(R (R Z1233 u96 96) u120 120),(R u37 Z2278 37),Z3632⟩,⟨Z528,(R u21 Z1452 21),(R (R Z2618 u52 52) u59 59),Z3828⟩,⟨Z903,Z1756,(R u57 Z2923 57),Z3989⟩,⟨Z1040,(R u37 Z1961 37),Z3333,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4127,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1083 21),(R u112 Z2052 112),Z3491⟩,⟨(R Z400 u80 80),(R (R Z1312 u28 28) u58 58),(R (R Z2406 u15 15) u48 48),Z3707⟩,⟨(R u79 Z647 79),Z1532,(R u37 (R u21 Z2716 21) 37),Z3879⟩,⟨Z942,(R Z1812 u100 100),(R u57 Z3106 57),(R Z4016 u127 127)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4156 u60 60),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1140 21),Z2152,Z3522⟩,⟨(R u65 Z449 65),(R (R Z1364 u28 28) u59 59),(R u112 (R Z2486 u80 80) 112),Z3747⟩,⟨(R u79 Z763 79),Z1566,Z2796,(R Z3907 u8 8)⟩,⟨Z972,(R u37 (R Z1888 u5 5) 37),(R (R Z3184 u58 58) u64 64),Z4037⟩⟩,⟨⟨(R u36 Z151 36),Z1180,Z2214,Z3578⟩,⟨Z503,(R Z1392 u123 123),Z2583,Z3784⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1703 65) 101),Z2832,(R Z3953 u14 14)⟩,⟨Z1019,(R u37 Z1913 37),(R u112 Z3302 112),Z4059⟩⟩,⟨⟨Z293,(R u57 Z1242 57),(R u101 Z2313 101),Z3651⟩,⟨Z554,(R u85 Z1478 85),Z2630,Z3832⟩,⟨Z920,(R Z1761 u100 100),(R u121 Z2939 121),Z3995⟩,⟨(R u21 Z1050 21),(R u37 Z1972 37),Z3341,(R Z4097 u60 60)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
