import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s2728370 : Store4 := (node (node (node (node (node (lf 286727) (lf 17114325179) (lf 1925347) (lf 16913170556)) (node (lf 761917) (lf 1925325) (lf 8523833403) (lf 761917)) (node (lf 385059) (lf 118761551708356) (lf 3277119) (lf 385059)) (node (lf 1466515) (lf 15101321431) (lf 12080971816) (lf 1466515))) (node (node (lf 4765048839) (lf 1597507) (lf 1957999) (lf 139653010145376)) (node (lf 12953329809) (lf 15906480325) (lf 1139548160517701820) (lf 12953329809)) (node (lf 12685025453) (lf 14564384981) (lf 3342667) (lf 12685025453)) (node (lf 12416622761) (lf 53332622835744) (lf 1736884) (lf 12416622761))) (node (node (lf 11342585993) (lf 125908377247941) (lf 15906513073) (lf 17046683755)) (node (lf 125906229469349) (lf 16040845519) (lf 3187075) (lf 125906229469349)) (node (lf 12819226791) (lf 14967070875) (lf 3285391) (lf 12819226791)) (node (lf 16845856923) (lf 468429893160960036) (lf 126456722931776) (lf 16845856923))) (node (node (lf 945853788618670227) (lf 8486466157489704943750) (lf 2056371) (lf 945853788618670227)) (node (lf 15503515783) (lf 15101206673) (lf 3260711) (lf 15503515783)) (node (lf 12953460911) (lf 139103053717709) (lf 138548129792016) (lf 12953460911)) (node (lf 1135012671898730668) (lf 131407143297191) (lf 876611) (lf 1135012671898730668)))) (node (node (node (lf 1597575) (lf 17114325167) (lf 68726792429613) (lf 126458199326806)) (node (lf 999903581619536014) (lf 1794243) (lf 17114816731) (lf 999903581619536014)) (node (lf 1532077) (lf 52232641372183) (lf 3227973) (lf 1532077)) (node (lf 101167217918116) (lf 140202699612375) (lf 14228455464) (lf 101167217918116))) (node (node (lf 11208417415) (lf 811075) (lf 13503584176538449985582) (lf 136354743648356)) (node (lf 303139) (lf 7449747535) (lf 69827243663423) (lf 303139)) (node (lf 15906218149) (lf 15101272277) (lf 3293521) (lf 15906218149)) (node (lf 16711622825) (lf 1013431976714764448) (lf 15436513382) (lf 16711622825))) (node (node (lf 11745239183) (lf 56630687948871) (lf 130857723101360) (lf 139654889193596)) (node (lf 1026919682631049348) (lf 53331750395921) (lf 3260675) (lf 1026919682631049348)) (node (lf 8781505959783715618958) (lf 6510321755) (lf 3187075) (lf 8781505959783715618958)) (node (lf 68723839311931) (lf 130307497435301) (lf 138551351017536) (lf 68723839311931))) (node (node (lf 1237139) (lf 14564237449) (lf 137454121795762) (lf 1237139)) (node (lf 22542605918217) (lf 6107619411) (lf 3244331) (lf 22542605918217)) (node (lf 106114751766673) (lf 69825498701915) (lf 12885426211) (lf 106114751766673)) (node (lf 1432179870104240174) (lf 130857387475110) (lf 16644595832) (lf 1432179870104240174)))) (node (node (node (lf 11074084997) (lf 35738289045536) (lf 16980484325) (lf 138552827412566)) (node (lf 532513) (lf 5436448837) (lf 68727664902236) (lf 532513)) (node (lf 1417261) (lf 51682885550102) (lf 3227975) (lf 1417261)) (node (lf 12416508055) (lf 14967038159) (lf 11275165736) (lf 12416508055))) (node (node (lf 1140924423) (lf 1859779) (lf 17114718415) (lf 15772467302)) (node (lf 1351717) (lf 7449862223) (lf 69827176415294) (lf 1351717)) (node (lf 4228259887) (lf 1117015867454570708) (lf 3318163) (lf 4228259887)) (node (lf 4228358203) (lf 1859683) (lf 16912908412) (lf 4228358203))) (node (node (lf 6493974569610265067656) (lf 14430101703) (lf 1007699) (lf 6493974569610265067656)) (node (lf 10846892702916925472774) (lf 14027448465) (lf 3211529) (lf 10846892702916925472774)) (node (lf 35737416605737) (lf 8389402717) (lf 12080775184) (lf 35737416605737)) (node (lf 8389140541) (lf 129757741613220) (lf 14362001475) (lf 8389140541))) (node (node (lf 14429642887) (lf 118761216065672) (lf 16711876792) (lf 14429642887)) (node (lf 468400752277372936) (lf 14295916691) (lf 3178801) (lf 468400752277372936)) (node (lf 12953460881) (lf 69825364451415) (lf 14362001443) (lf 12953460881)) (node (lf 12953575599) (lf 66527500754985) (lf 17047249022) (lf 12953575599)))) (node (node (node (lf 4764803079) (lf 869299194305118368) (lf 16980484269) (lf 15033262176)) (node (lf 4362346513) (lf 7315497029) (lf 139104127525053) (lf 4362346513)) (node (lf 4094009381) (lf 972895731106496662) (lf 3195211) (lf 4094009381)) (node (lf 101167016493206) (lf 1843297) (lf 139649252048936) (lf 101167016493206))) (node (node (lf 9731907719) (lf 15369609413) (lf 140203773452463) (lf 16643981419)) (node (lf 99517413531813) (lf 14966989007) (lf 140204511576254) (lf 99517413531813)) (node (lf 7449600047) (lf 6376087635) (lf 3342701) (lf 7449600047)) (node (lf 12685107379) (lf 1876069) (lf 14228652096) (lf 12685107379))) (node (node (lf 7674638256168252833928) (lf 14430036103) (lf 679987) (lf 7674638256168252833928)) (node (lf 11342766215) (lf 15101206733) (lf 3178789) (lf 11342766215)) (node (lf 11215908654132681342992) (lf 139103053766869) (lf 117657408552976) (lf 11215908654132681342992)) (node (lf 106115557138605) (lf 495453140528414758) (lf 15301640259) (lf 106115557138605))) (node (node (lf 2147663880) (lf 745539) (lf 8523849851) (lf 2147663880)) (node (lf 792726454291169416) (lf 8043744303020015894674) (lf 3195187) (lf 792726454291169416)) (node (lf 1482931) (lf 140202833862875) (lf 1925155) (lf 1482931)) (node (lf 140200686117039) (lf 876643) (lf 15436775526) (lf 140200686117039))))) (node (node (node (node (lf 548871) (lf 1564847) (lf 2056427) (lf 17047388286)) (node (lf 14966595735) (lf 1695939) (lf 17114833147) (lf 14966595735)) (node (lf 483375) (lf 120960574963908) (lf 3350935) (lf 483375)) (node (lf 103916265447589) (lf 140202833862863) (lf 105564391079976) (lf 103916265447589))) (node (node (lf 10134560903) (lf 565315) (lf 69826438291535) (lf 126459138850916)) (node (lf 15100813457) (lf 1695823) (lf 139104060407996) (lf 15100813457)) (node (lf 15906250925) (lf 15101272279) (lf 3178833) (lf 15906250925)) (node (lf 16711622837) (lf 53332488618016) (lf 14362771542) (lf 16711622837))) (node (node (lf 112711552868493) (lf 125907840311429) (lf 15973843152) (lf 17047576702)) (node (lf 125906229502117) (lf 8781650092566125265038) (lf 3195139) (lf 125906229502117)) (node (lf 11745419407) (lf 14698569883) (lf 3309935) (lf 11745419407)) (node (lf 9224227824150620029082) (lf 486444291670442020) (lf 12885778496) (lf 9224227824150620029082))) (node (node (lf 1237015) (lf 14564253893) (lf 1859795) (lf 1237015)) (node (lf 1035923583082487942) (lf 1712273) (lf 3326247) (lf 1035923583082487942)) (node (lf 11879702673) (lf 1135030266232520908) (lf 139647641436176) (lf 11879702673)) (node (lf 1564735) (lf 130857387704518) (lf 1925187) (lf 1564735)))) (node (node (node (lf 1597587) (lf 1581121) (lf 68726792233005) (lf 14362173526)) (node (lf 999903581216882830) (lf 1925339) (lf 17114816699) (lf 999903581216882830)) (node (lf 1925293) (lf 51682885648454) (lf 3293509) (lf 1925293)) (node (lf 103366241173668) (lf 14967070935) (lf 117659019165736) (lf 103366241173668))) (node (node (lf 13355901063) (lf 1614019) (lf 17114718439) (lf 138553766936676)) (node (lf 319523) (lf 6375989319) (lf 69826438225983) (lf 319523)) (node (lf 15906349229) (lf 136904298930389) (lf 3162451) (lf 15906349229)) (node (lf 106115288703145) (lf 1013431976714698912) (lf 1474667) (lf 106115288703145))) (node (node (lf 13892722831) (lf 56630687883271) (lf 15973613744) (lf 13892722831)) (node (lf 1368103) (lf 1513254010252525584) (lf 3293443) (lf 1368103)) (node (lf 1450033) (lf 8389369947) (lf 3219847) (lf 1450033)) (node (lf 8389107771) (lf 129757741859012) (lf 139650862661696) (lf 8389107771))) (node (node (lf 14429642899) (lf 14564335753) (lf 2039929) (lf 14429642899)) (node (lf 26940786647049) (lf 1522266157846519874) (lf 3260715) (lf 26940786647049)) (node (lf 12953460909) (lf 53332690001999) (lf 548899) (lf 12953460909)) (node (lf 1432213954964701230) (lf 1071983720075411622) (lf 16912449603) (lf 1432213954964701230)))) (node (node (node (lf 11074117765) (lf 35738154827808) (lf 15906676941) (lf 139652339056726)) (node (lf 794657) (lf 6241787981) (lf 68727664902204) (lf 794657)) (node (lf 3288703013) (lf 122609976533143) (lf 3293511) (lf 3288703013)) (node (lf 12819161239) (lf 17114587351) (lf 15771959336) (lf 12819161239))) (node (node (lf 2751537159) (lf 1613893) (lf 17114718383) (lf 136354877866086)) (node (lf 55528357437477) (lf 7449731087) (lf 69826371108926) (lf 55528357437477)) (node (lf 7449485359) (lf 6376104027) (lf 3178861) (lf 7449485359)) (node (lf 4094124083) (lf 6913040483) (lf 17047126142) (lf 4094124083))) (node (node (lf 7674638247921714299016) (lf 15503843527) (lf 1007667) (lf 7674638247921714299016)) (node (lf 10847144907794593103878) (lf 15101206735) (lf 3162391) (lf 10847144907794593103878)) (node (lf 35737416605713) (lf 8389369933) (lf 105562780467216) (lf 35737416605713)) (node (lf 106115557187765) (lf 1892455) (lf 14362894422) (lf 106115557187765))) (node (node (lf 1761431) (lf 118761216049288) (lf 16711876792) (lf 1761431)) (node (lf 468400752277356552) (lf 14698602707) (lf 3211569) (lf 468400752277356552)) (node (lf 7084346957107568115856) (lf 69825364418639) (lf 15033172003) (lf 7084346957107568115856)) (node (lf 1581247) (lf 66527500738601) (lf 14363033686) (lf 1581247)))) (node (node (node (lf 1543626759) (lf 869299194305052832) (lf 15906480301) (lf 15772418144)) (node (lf 6509830161) (lf 7315628109) (lf 139105000063196) (lf 6509830161)) (node (lf 7315234853) (lf 999917878962077846) (lf 3244363) (lf 7315234853)) (node (lf 104465954029718) (lf 53332690051153) (lf 12886376512) (lf 104465954029718))) (node (node (lf 11342520455) (lf 15369674949) (lf 9372022478413690945710) (lf 16644923512)) (node (lf 95119098552453) (lf 16040730831) (lf 140203706269886) (lf 95119098552453)) (node (lf 11879702695) (lf 14967087323) (lf 3162479) (lf 11879702695)) (node (lf 12685107355) (lf 59930162520101) (lf 117660629778496) (lf 12685107355))) (node (node (lf 10403111059) (lf 15503777927) (lf 67076786634802) (lf 10403111059)) (node (lf 15503532199) (lf 1712333) (lf 3227941) (lf 15503532199)) (node (lf 106114751783081) (lf 123709890928845) (lf 123154966773776) (lf 106114751783081)) (node (lf 139101174472885) (lf 468430992672604198) (lf 15302418532) (lf 139101174472885))) (node (node (lf 12550627475) (lf 12175328519692063703106) (lf 8389615707) (lf 12550627475)) (node (lf 828759099802173576) (lf 121510599237843) (lf 3227955) (lf 828759099802173576)) (node (lf 12550840499) (lf 15101321435) (lf 16643981347) (lf 12550840499)) (node (lf 17114341567) (lf 1007723) (lf 1736811) (lf 17114341567))))) (node (node (node (node (lf 141841429446662) (lf 17114325167) (lf 1941613) (lf 123159664394326)) (node (lf 14966595727) (lf 1794255) (lf 16980599003) (lf 14966595727)) (node (lf 10994736881380318609442) (lf 120960776315076) (lf 3178821) (lf 10994736881380318609442)) (node (lf 846777897163571364) (lf 15101321423) (lf 11274838056) (lf 846777897163571364))) (node (node (lf 11208302727) (lf 581699) (lf 69826438291503) (lf 15301697636)) (node (lf 15101075617) (lf 5436465223) (lf 2089087) (lf 15101075617)) (node (lf 12684992677) (lf 136904298930391) (lf 3211601) (lf 12684992677)) (node (lf 12953526441) (lf 1013431976714764496) (lf 15033860192) (lf 12953526441))) (node (node (lf 112161729912964) (lf 125908377182341) (lf 15973843120) (lf 138555109113976)) (node (lf 125906229436549) (lf 1712209) (lf 3227907) (lf 125906229436549)) (node (lf 16040452263) (lf 1810525) (lf 3342703) (lf 16040452263)) (node (lf 1548349) (lf 486445941139210276) (lf 15772155968) (lf 1548349))) (node (node (lf 5838659591) (lf 14564253833) (lf 1859763) (lf 5838659591)) (node (lf 1384489) (lf 15101206673) (lf 3162411) (lf 1384489)) (node (lf 106114751766697) (lf 1826911) (lf 11274616867) (lf 106114751766697)) (node (lf 69823350956091) (lf 130857387704486) (lf 1597547) (lf 69823350956091)))) (node (node (node (lf 106662426886276) (lf 35738289143856) (lf 13429720636300764741676) (lf 15772336214)) (node (lf 1318945) (lf 1053962173398220994) (lf 16846119099) (lf 1318945)) (node (lf 1532079) (lf 51682885648406) (lf 3342661) (lf 1532079)) (node (lf 103366442524836) (lf 17114587355) (lf 123156577386536) (lf 103366442524836))) (node (node (lf 13356032135) (lf 1630403) (lf 16040911055) (lf 139653278580836)) (node (lf 417827) (lf 7449731143) (lf 69827176546398) (lf 417827)) (node (lf 1433647) (lf 16711885013) (lf 3211615) (lf 1433647)) (node (lf 1116998273120764072) (lf 1013431976446263456) (lf 1925300) (lf 1116998273120764072))) (node (node (lf 13892968591) (lf 12027664488512300269574) (lf 15839396016) (lf 13892968591)) (node (lf 56628003282983) (lf 15101206735) (lf 3326211) (lf 56628003282983)) (node (lf 35737416622121) (lf 68725987057741) (lf 9663963152) (lf 35737416622121)) (node (lf 4362575917) (lf 129757741858980) (lf 1736771) (lf 4362575917))) (node (node (lf 14429642899) (lf 118761216065732) (lf 2040024) (lf 14429642899)) (node (lf 468400752277372964) (lf 14430150867) (lf 3309867) (lf 468400752277372964)) (node (lf 11879686289) (lf 69825498701911) (lf 1597475) (lf 11879686289)) (node (lf 12953575611) (lf 66527500755045) (lf 16913031292) (lf 12953575611)))) (node (node (node (lf 13221798021) (lf 106115557105825) (lf 15906676909) (lf 125359358771296)) (node (lf 4362346513) (lf 7315529805) (lf 68727664771132) (lf 4362346513)) (node (lf 4094042157) (lf 999917878962176198) (lf 3342663) (lf 4094042157)) (node (lf 104465954128038) (lf 17114587343) (lf 136350717116456) (lf 104465954128038))) (node (node (lf 2751602697) (lf 178125984538690) (lf 16040714415) (lf 138553901154406)) (node (lf 1315075283132653602) (lf 4058707078566841466894) (lf 140204511707358) (lf 1315075283132653602)) (node (lf 4228243495) (lf 6241869907) (lf 3195245) (lf 4228243495)) (node (lf 4228341811) (lf 15504023779) (lf 12885450816) (lf 4228341811))) (node (node (lf 7674638256168252850316) (lf 13893165191) (lf 811091) (lf 7674638256168252850316)) (node (lf 11745435815) (lf 123709085573265) (lf 3227927) (lf 11745435815)) (node (lf 35737416572945) (lf 123709890978005) (lf 9664225296) (lf 35737416572945)) (node (lf 139101174472891) (lf 61029808136231) (lf 15033172035) (lf 139101174472891))) (node (node (lf 14429642887) (lf 630851) (lf 16711876792) (lf 14429642887)) (node (lf 6789194545579406164104) (lf 14430134419) (lf 3309873) (lf 6789194545579406164104)) (node (lf 1466419) (lf 12913288357382577635406) (lf 15301640227) (lf 1466419)) (node (lf 17114341567) (lf 893035) (lf 15034122336) (lf 17114341567)))) (node (node (node (lf 2617434119) (lf 869299194036617376) (lf 139104127590573) (lf 136354475212896)) (node (lf 6510092321) (lf 14832771277) (lf 139105000063164) (lf 6510092321)) (node (lf 7315365933) (lf 999917328870719638) (lf 3260747) (lf 7315365933)) (node (lf 104465551376534) (lf 53332690051105) (lf 1474627) (lf 104465551376534))) (node (node (lf 9731907717) (lf 14295801989) (lf 16040960209) (lf 16912449643)) (node (lf 125905692598437) (lf 14966972615) (lf 1148555359906676926) (lf 125905692598437)) (node (lf 12819243183) (lf 16846135515) (lf 3211631) (lf 12819243183)) (node (lf 16845873339) (lf 486445941139456068) (lf 123158187999296) (lf 16845873339))) (node (node (lf 14161207443) (lf 127008023109831) (lf 2056419) (lf 14161207443)) (node (lf 11745419399) (lf 15101206733) (lf 3211559) (lf 11745419399)) (node (lf 11879702697) (lf 139103322218709) (lf 15771762704) (lf 11879702697)) (node (lf 139101174472877) (lf 495453140528185382) (lf 15435874371) (lf 139101174472877))) (node (node (lf 119859250946194) (lf 1695949) (lf 8389615675) (lf 119859250946194)) (node (lf 828759099802157192) (lf 990910679573217476) (lf 3277107) (lf 828759099802157192)) (node (lf 12148170899) (lf 123710025162959) (lf 16912449571) (lf 12148170899)) (node (lf 1564859) (lf 1941739) (lf 1925332) (lf 1564859))))) (node (node (node (node (lf 1597573) (lf 2089151) (lf 68726792429645) (lf 125358687682646)) (node (lf 855771900466610318) (lf 1925327) (lf 16980598971) (lf 855771900466610318)) (node (lf 1433773) (lf 1761367) (lf 3195205) (lf 1433773)) (node (lf 103366442524850) (lf 17114603743) (lf 13087604776) (lf 103366442524850))) (node (node (lf 13355786375) (lf 680003) (lf 13503516619794991923246) (lf 15772450916)) (node (lf 123708011454609) (lf 6376005711) (lf 69827243663455) (lf 123708011454609)) (node (lf 11611185293) (lf 16711885015) (lf 3244369) (lf 11611185293)) (node (lf 16711688377) (lf 8302034753247350751392) (lf 15302295652) (lf 16711688377))) (node (node (lf 9731956871) (lf 1630279) (lf 130857723101360) (lf 139654620758136)) (node (lf 1026915284316102788) (lf 53331750412305) (lf 3252619) (lf 1026915284316102788)) (node (lf 16040583343) (lf 68725987057755) (lf 3252619) (lf 16040583343)) (node (lf 4362575931) (lf 130307497681061) (lf 136352327729216) (lf 4362575931))) (node (node (lf 152837887811590) (lf 14564335813) (lf 1728691) (lf 152837887811590)) (node (lf 26940786663461) (lf 1728595) (lf 3195179) (lf 26940786663461)) (node (lf 11879686313) (lf 53332690034775) (lf 1474595) (lf 11879686313)) (node (lf 69823350956079) (lf 127008761233574) (lf 16643981379) (lf 69823350956079)))) (node (node (node (lf 9463472261) (lf 35738289143840) (lf 13429788191944845393964) (lf 136353804124246)) (node (lf 270353) (lf 1679437) (lf 2072701) (lf 270353)) (node (lf 128655344124076) (lf 47834259308566) (lf 3211591) (lf 128655344124076)) (node (lf 12819308711) (lf 140202699579599) (lf 125355600674856) (lf 12819308711))) (node (node (lf 1122313) (lf 1728707) (lf 16040911023) (lf 15435915366)) (node (lf 811043) (lf 5302181903) (lf 69827176546366) (lf 811043)) (node (lf 3288719399) (lf 16711950553) (lf 3293535) (lf 3288719399)) (node (lf 1531963) (lf 1013430876934635680) (lf 16644472952) (lf 1531963))) (node (node (lf 2951623176328392572936) (lf 12027736546106338197510) (lf 1007715) (lf 2951623176328392572936)) (node (lf 56627600613383) (lf 1712335) (lf 3350935) (lf 56627600613383)) (node (lf 26941189333009) (lf 6510321741) (lf 92368640737296) (lf 26941189333009)) (node (lf 68723839311917) (lf 125909249589412) (lf 1736899) (lf 68723839311917))) (node (node (lf 1237127) (lf 114362498449544) (lf 2039992) (lf 1237127)) (node (lf 468396903785332744) (lf 14698586323) (lf 3326251) (lf 468396903785332744)) (node (lf 12953460905) (lf 69825498701903) (lf 1736739) (lf 12953460905)) (node (lf 140200686117051) (lf 57731273498665) (lf 17046683715) (lf 140200686117051)))) (node (node (node (lf 2617319431) (lf 869299194305118384) (lf 16980484301) (lf 126458870415456)) (node (lf 6510092321) (lf 6241755205) (lf 68726725247036) (lf 6510092321)) (node (lf 7315267629) (lf 999917878962176150) (lf 3162443) (lf 7315267629)) (node (lf 104465954128022) (lf 9371954918371161194702) (lf 138549740404776) (lf 104465954128022))) (node (node (lf 1188972292932182022) (lf 14295867589) (lf 140203773452495) (lf 139653412798566)) (node (lf 1315106069726666786) (lf 14027448519) (lf 140204511707326) (lf 1315106069726666786)) (node (lf 7449468967) (lf 8255152219) (lf 3309933) (lf 7449468967)) (node (lf 12819341499) (lf 1053968771944571074) (lf 13087801408) (lf 12819341499))) (node (node (lf 7674638256168252850312) (lf 15503909063) (lf 811059) (lf 7674638256168252850312)) (node (lf 127005338443943) (lf 14027448465) (lf 3277079) (lf 127005338443943)) (node (lf 11215841098488869093392) (lf 139103322218715) (lf 14228258832) (lf 11215841098488869093392)) (node (lf 139100906021045) (lf 495453140528414790) (lf 15033983072) (lf 139100906021045))) (node (node (lf 270359) (lf 876623) (lf 2056315) (lf 270359)) (node (lf 828759099802173604) (lf 14698569875) (lf 3326257) (lf 828759099802173604)) (node (lf 168229171781666) (lf 123710025195735) (lf 15435874339) (lf 168229171781666)) (node (lf 12953575599) (lf 909419) (lf 15302557796) (lf 12953575599)))) (node (node (node (lf 4764917767) (lf 869298094524989600) (lf 9298226494919463764140) (lf 138553498501216)) (node (lf 53330676293649) (lf 14832738501) (lf 139104999932092) (lf 53330676293649)) (node (lf 11879686309) (lf 123709622509781) (lf 3293515) (lf 11879686309)) (node (lf 12953526453) (lf 53332622934048) (lf 1597620) (lf 12953526453))) (node (node (lf 11342520453) (lf 15369543813) (lf 16040960177) (lf 16913358972)) (node (lf 99517145063557) (lf 16040714439) (lf 3162371) (lf 99517145063557)) (node (lf 16040468655) (lf 16846151899) (lf 3244399) (lf 16040468655)) (node (lf 12550824091) (lf 486445941139456036) (lf 125357211287616) (lf 12550824091))) (node (node (lf 14161240211) (lf 127008023044231) (lf 2056403) (lf 14161240211)) (node (lf 15503581351) (lf 1843409) (lf 3227943) (lf 15503581351)) (node (lf 106114751783057) (lf 139103322218701) (lf 136349106503696) (lf 106114751783057)) (node (lf 139100905971885) (lf 495452590436827174) (lf 15436636262) (lf 139100905971885))) (node (node (lf 761869) (lf 1679555) (lf 8523833435) (lf 761869)) (node (lf 483373) (lf 120960776315090) (lf 3211583) (lf 483373)) (node (lf 1532083) (lf 140202833862871) (lf 17046683683) (lf 1532083)) (node (lf 17114325179) (lf 1958123) (lf 16644735096) (lf 17114325179))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12c2325c179032d 0x7e4087464d88f2 0x114425841ef83de 0x194623283e48c9f) (w 0x194e1c2837b0519 0xc6a32ac4830935 0xc0232bc37d04a2 0x15042704659847a)) (q (w 0x180420885f689c3 0x7b40fb810e8cb7 0x7de1d983d683db 0x127a32ec32d0b41) (w 0x104432a465f8906 0x16642cb858f0cc3 0x19962a585188cc7 0x197a333c2df0749))) (q (q (w 0x7ec25c466983b6 0x19b610381968cd7 0x12b2337c2570631 0x19ce185867188a2) (w 0x127233ac23705f9 0x96418d46778906 0x5960b2810e8cf3 0x128a33dc2370609)) (q (w 0x14c428f467d8822 0x19fe082827b09da 0x662340c433021d 0x5f40c3468381b2) (w 0xabc15986728d0b 0xace0b78216855f 0x13ba339c1db093d 0x1352277c105099e)))) (q (q (q (w 0x47c08744d58a8e 0x17a62f4800c823f 0xfa2343c2590631 0x3540cd468981b6) (w 0x7fe0ff810e8d17 0x12c2346c4050945 0xd7c1d2468f88fe 0x13b627681048d23)) (q (w 0x1a4e20c81670899 0x125234ac3450929 0xd041cb469788f2 0x1a6611d83ce872f) (w 0x9ca34dc48d08d1 0xc2a34ec23705b6 0x199429e469f86da 0x120c25a46a184f6))) (q (q (w 0x75c0ef810e8d47 0x1a9e23084bc8d4b 0x182266c4cf0999 0x101424844cf82fa) (w 0x7f4092810e8d53 0x5e43258189030e 0x1ab60bf84688d57 0x11a2357c17f021d)) (q (w 0x2741cf46b1890a 0xadc20d828c8d67 0xade116844b088a 0x48e22581230885) (w 0x43a20fc443083e 0x68c32e46b58916 0x1ade237865d88da 0x124235cc2c50745))))) (q (q (q (q (w 0x131400246bb88f2 0x7cc0cb44c5898e 0x1af60e28494898f 0x1a6a35fc03500f1) (w 0x13bc2a246c185e6 0x1b1614c84908d87 0x1abe06f86af032d 0x43a363c1790309)) (q (w 0x78c25740d781ae 0x13a627481048d93 0x9ea365c44f0779 0x74c087451b8a36) (w 0x1b3e20883cc8d9b 0xf32368c125030d 0x12fc002441d883a 0x24c1cf44bf8982))) (q (q (w 0x1b4e03183108983 0x1ad236ac2070979 0xe3425e46b58806 0xd941cf46d78912) (w 0x1b6e24184b68db3 0x1b0a36ec1a708dd 0x12c409c842703ca 0xbc03c46c3895a)) (q (w 0x13662a484d88dbf 0xe7a370c32d08e5 0x52c22346e386a2 0x162c1b685988dcb) (w 0xbc40c084688dcf 0x1bae10084bc8dd3 0x11b2376c0db0b05 0xbb418b46ef865a)))) (q (q (q (w 0x7040df84688de3 0x7060aa8212837f 0xdd413d86650a59 0x199624586ea8a5b) (w 0x61c366c1d90d99 0x1bce09281e08dd7 0x11ba37ac405092d 0xcbc23a46f78346)) (q (w 0x1bee197846c8df3 0xc0237ec381074d 0x24410946ff85da 0x1b32381c1d10e03) (w 0x57e10e821902be 0x15a382c1610439 0xed41f347078092 0x1c2e1be83148e13))) (q (q (w 0x1392386c31f0dfd 0x2de08280b709b2 0x136617983770629 0x1c3e03682f50631) (w 0x1c460ed863f0d99 0x87a389c3870971 0x152c283471582d6 0x19fa38bc5250a0f)) (q (w 0x9ca38cc423084a 0xed41f2471b85be 0x1c7e0b086cc8e3b 0xeba38ac1d90e29) (w 0x16b4329472185b2 0x5ac0f646538b3e 0xfaa391c219043e 0xc12392c421048e)))))) (q (q (q (q (q (w 0x6dc3794727868a 0x522379c189030e 0x5a410f47298092 0x57c0fc81ef0d9a) (w 0x37c0ca40a7814e 0x5a60fa819482bf 0xf020fcc31f0de1 0x104424e46f18466)) (q (w 0x5ec09e811e8e57 0x47e10f8187031a 0x12d2382c1ef0e09 0x1334002472d8856) (w 0x1cbe1bf831a899b 0x87c10e81f10d99 0x10cc21580e2843f 0x7fa398c4b7032a))) (q (q (w 0x3140c441ff840a 0x1cd60a281948e67 0x8162418205096e 0x5e432581410331) (w 0x1ce6243810f0e6f 0x62239dc3b307b1 0xdfc18b46d18da2 0x1cf61d983da86ff)) (q (w 0x192a355c7370d55 0x12c161473f83ea 0x5e410286a48e83 0x1d1635a84b68e87) (w 0xc043a3c23b018d 0xb7c13847498312 0x2940f6821c8e97 0x1d3e1ae82fe8e9b)))) (q (q (q (w 0x1d4620982390795 0x1d4e0ee81d5021d 0x1d2a3aac479095d 0x10cc35a474b84b6) (w 0x18d23abc4bb0972 0x1c7c391475983a2 0xff424e421f843e 0x8640c3811f08c2)) (q (w 0x49c063411f83b6 0xffc21d41278026 0x98611682608877 0xbe21dbc231076d) (w 0xc8c32b42f9845e 0x1c7e0cf873e8caf 0x1032207c3f5081d 0x2ac068440d87ea))) (q (q (w 0x34e05580d281a3 0xbaa0bbc0ad02ed 0x89412642eb844e 0x93e112824e849b) (w 0x10a205ac0a90169 0x88c11a442987ee 0x109e1fb8426846b 0xaba085c10b056d)) (q (w 0xfdc38c42af86e6 0x132e2658004856f 0x12261c4c30009 0x139408240058992) (w 0x139627381048993 0x5da082c4eb0209 0x13f40bb44e789f6 0x5de27c817689d7))))) (q (q (q (q (w 0x9ea27cc51704f5 0x147413d44fb8a32 0x145e28f827a89fb 0xbaa13dc52104f5) (w 0x152426942eb8a56 0x14662a4853a89a7 0x13e2264c5490991 0x152417544f98a92)) (q (w 0x14762a5853485d7 0x1392261c54b0985 0x152c0bb44e58a96 0x13ee2a584fa82ef) (w 0x137a26dc54709b5 0x151c28444df8a8e 0x14462a385108a13 0x12273c54709cd))) (q (q (w 0x150408240058a82 0x13f62a084fc820b 0x144a285c5310a15 0x14c429445138a62) (w 0x1486298852e8a3f 0x145a265c5310995 0x140c27145178a62 0x13de28184f689c7)) (q (w 0x32141c2830019 0x8ac006422f845e 0x140e2b6800c8457 0x32294c5e50019) (w 0x8b400642218442 0x8c6118800c845b 0x3213fc27f0019 0x161c00642898512)))) (q (q (q (w 0x14be2ed800c8a57 0x32298c5cf0019 0x17b400645358b6e 0x15062f8800c8a77) (w 0x322a3c5d30019 0x175c00645498bbe 0x362cf800c8a97 0xa32005c00b0519)) (q (w 0x241464007800e 0xa36357819a8013 0x15b616f823b04e5 0x1c004800b0bd1) (w 0x36c1f345878c76 0xde41c180088b3f 0x173e095849e8b6f 0x122c36881e1030d))) (q (q (w 0xa6433f45d388c2 0xefc1e083f5022e 0x176e05f81888baf 0xb4c1d245df82f2) (w 0x17b628282348bcb 0x3b22f8c4830971 0x1b1c0ca80b10196 0x5ec0c3463b82f2)) (q (w 0x1a3e1b4868e8d5f 0x1c6605580a901d9 0x16033800509ad 0x18ee0f9819f0c75) (w 0x5e40cf8073098d 0x1cfe1b4839e898f 0xe7a3adc19f0d8d 0x2c40c5475d868a))))))) (q (q (q (q (q (q (w 0x121c24f475f82f2 0x1d8e0fd85f08ec3 0xd2439f47658726 0x1d9e11a83bc8e7f) (w 0x1da60bc819f030d 0x161a3b5c44f0ecd 0xd8433a429f853e 0x2400585348edb)) (q (w 0x242a0476f800e 0x86a3b8c643000e 0x67c0cb421b83f6 0x1dd626385be8ee7) (w 0x2a405783bf0ae9 0x67c05886c68eef 0x88c11485d90782 0x1dee03a85408ef3))) (q (q (w 0x18f233cc0710cf1 0x1df61fa83fb0926 0xbfa3bfc3fb0921 0x11ec29647818642) (w 0x1a1a3c1c697092a 0x8d41e2468780e2 0x1e1e23e84948f0b 0x1c42f447898396)) (q (w 0x4cc257478b80d6 0x4cc259478d8262 0x5e40c5478f8262 0x1e400e80ee8f23) (w 0x81c2f847938066 0x103c28e84f28f2b 0x1e5e08b829502b2 0x1e6627c8533081d)))) (q (q (q (w 0x1e6e1fa8117052a 0x45c3ccc3f50f31 0x56426484f08f3b 0xb2c27c85228f3f) (w 0x13ec11487668a47 0x1e8616585250a0e 0x103a3d1c2570629 0x133428647a5822e)) (q (w 0x1d9a3d3c223046a 0x14743d287a107f2 0x1e8616585250a0e 0x1ea61768321062d) (w 0x37c394c2030e51 0x17f42fc810f085e 0x75c3d5c7a90aae 0x1e4031879103be))) (q (q (w 0xf141d980b101d6 0x1e841488295077a 0x18c3d447ad8296 0xd40aa80790b72) (w 0xa9c1b283690f5a 0x1ea43ca86028f5b 0x131c3d6836500e6 0x1eb6049839f0746)) (q (w 0xefa3d7c0df0d49 0x139c27447b187f2 0x18da3dac1b50f67 0x1a923d7c6430f5e) (w 0x12ba3dbc3ff028a 0x1cc3d447b9884e 0x85c0ec87568f77 0x14ea3dec19f03ea))))) (q (q (q (q (w 0x19643dfc07500da 0xd9417683210f52 0x24c1cf87ad0c02 0x56427b827a8f5b) (w 0x1e3408a83f5080e 0x1a5c1b4836f0922 0x6cc22d47c188f2 0x15ac2f082290f3e)) (q (w 0x1f043c68115044e 0x1dfa3e0c4790d2e 0xa9c291877f87ea 0x124420383690746) (w 0x139c22d47c388f2 0x15ac11484e90f8b 0x1f043e181c9044e 0x45423c878d0efe))) (q (q (w 0x72c33f47c18d2e 0x13f426b80670002 0x72c3bc85b48397 0x1f0401a815500f2) (w 0xda41d182a70efe 0x1a5c08a81c50f1a 0x72e23c8491080e 0x135e21383b308b5)) (q (w 0x1de605580a901dd 0x102408ac115092d 0x13b428f82ca8f83 0x1e1e0e487868f87) (w 0x1e7a3e3c42b088d 0x1f263e0877f0f12 0xb2c292817708b5 0x14923e5c0ef0776)))) (q (q (q (w 0x149601982cb0986 0x11ec19c84910f96 0x14b6153877f0a5a 0x17bc36680a10435) (w 0x14b42f185b50aaa 0x1b2c248452d8746 0x14b2365c4070522 0x1f240968103025e)) (q (w 0x24c1d186cb0296 0x8d428584f48207 0x2bc08083c102b2 0x1b2c3e081030152) (w 0x1f0a081c0930746 0xe8c36582a70efe 0x1c5c16544f58f0e 0x2bc1e082350a5b))) (q (q (w 0x40c0a684f50152 0xe8c36582a70f82 0xeec22d41038126 0x1244262879309d6) (w 0xdd413c847b0672 0x13b408284e90a42 0x53c3bc877f0f12 0xa9c0e58103006a)) (q (w 0x1eb43e080930746 0x7c1ed41038982 0x4cc097873a803f 0x9e61d983be829f) (w 0xce60cf87110319 0xdd615582b107ad 0x7a1ddc1db0ed1 0xe4c25c401f803a)))))) (q (q (q (q (q (w 0x17242e58483040e 0x1c5e14882348a43 0x1dda3d6c3930c91 0x112a3e0c1010f2e) (w 0xecc1de47c38856 0x1f2e25f85328f93 0x17242e286a50315 0x1b1a19cc1790672)) (q (w 0x170c3e6c19f03b6 0x7d410b47cf8c7a 0x13cc1a784fa8fa3 0x1f3c19c812d02b2) (w 0x1e623e9c0b10226 0x175c1df80ff0536 0xa5c14d83c48f33 0x1f5e262851a8fab))) (q (q (w 0x109c07f81e9095d 0x13dc2a1878d02b2 0x9ec28b844f0a02 0x9e41df83f909fa) (w 0xccc3e987d50f3a 0x1fc02744f786de 0x1e43bc80050036 0xe741cd84f7006a)) (q (w 0x13e19a82ea8037 0x5e403fc0730339 0x1ed415484d685d7 0x146402784b1095a) (w 0x5643cf84f10902 0x1e3c05881130f9e 0x14f42838716809f 0x113c25682a9084e)))) (q (q (q (w 0x13c13c83bf078a 0xe843c787970f82 0x5661768780809f 0x1cdc0cf839b8b72) (w 0xd403c80630672 0x12c422787988673 0x32c0ce81e30d1e 0x18c19c80b101de)) (q (w 0xd416380790ef2 0x1e3c04983a1009e 0x40c1a281790036 0x62c230849e8037) (w 0x14cc2698066809f 0xef40ed868c858f 0x88c11485eb0b6a 0x6e08183450036))) (q (q (w 0x1eaa19cc29b0f39 0x83c255873b0296 0x1e440e281df03ae 0x3ac073807900c6) (w 0xd940aa809d0162 0x79429e87b883af 0x113c1fc867f09f6 0x75c3ea83bf04f2)) (q (w 0xccc1b783390eee 0x6c0a8814d0206 0x1e94277853883af 0xfdc256439d87ea) (w 0x113c25644d387f6 0xd2433f82a90ece 0x7941ce84ef0a1a 0x2a43c881c5041e))))) (q (q (q (q (w 0xa4c0a8814d0162 0x135e269809d0742 0xe7419c81e50d1d 0x9e422786c28673) (w 0xce62698339077e 0x794227839d077d 0xce415484b3095a 0x142c11a43398526)) (q (w 0x1ddc1e087a50a6e 0xa4c26b8339015e 0x27408181d70742 0x75e00d8151029a) (w 0x12bc21383b30ecd 0x14f428481e50902 0xe7627d851b0cfe 0xd14278c1590c01))) (q (q (w 0x79424084b089ef 0xe8426b833889fb 0x40c0eb84f68673 0x1e94163807883af) (w 0x9d41e083bd01d6 0x75c00182230452 0x148200dc01b013a 0x10ac25d41d7898e)) (q (w 0x192431a87ad04eb 0x75e00d81d6858f 0x10ac26bc2e3088d 0x141e12b83e289ef) (w 0xecc00f45098856 0x192410382c6803f 0x142e1768302858f 0x6743d787b70db5)))) (q (q (q (w 0x13c0e2820f03c6 0x1400f82c702f2 0x1e4058834500c6 0x6c081809d01d6) (w 0x1f2c3d2400583ae 0x1f543c987a7078a 0xb1e13c80d281d7 0x40c002809d01d5)) (q (w 0x101424d400583ae 0x15fc3bb80eb8906 0x3ac1de41d78afa 0x88c11485eb0bde) (w 0xd1400d81d7000a 0xaa425640058206 0x1ec200dc36f0742 0x79410740eb87ea))) (q (q (w 0x14660bc877283af 0x12290c0150455 0x562002c10306a2 0x40e00285f7068a) (w 0x1b429783210cb1 0x1ea4346c2ed00ea 0x2741cf83650bee 0x2429747678eea)) (q (w 0x1d9a297c0070016 0x452002c0050206 0x1e4c1634103822e 0x1384059811d01da) (w 0x1c6427f850109ca 0x103c3b5801a822b 0x14cc1a4834f0a2e 0x1c6426484ed0a0a)))))))) (q (q (q (q (q (q (q (w 0x84c0d8811503d6 0x138c28641158422 0x1e4c13c878501a6 0x2cc08e80ed0faa) (w 0x19ba08ac213022a 0x84a163c2ed0642 0xe6a040c0050102 0x8f428544e38a32)) (q (w 0x1b41dd85350b72 0x138e27184f100ea 0x1da21cdc3450735 0xe6c27181f10e22) (w 0x2060408351068a 0x3ca1cdc42b07d1 0x24c04044e38ebe 0x13c60f184b08103))) (q (q (w 0x2c407680cb05d5 0x71410881e30f22 0xbae0ac85b90426 0xbaa285c5c50edd) (w 0x74410942eb800a 0xbae26382ea8e23 0x1d9e27181c50f05 0x1492175c09305d5)) (q (w 0x1438c87110b6a 0xe7c15386cb006a 0x19a292c0810746 0x1e1c09a84e909aa) (w 0x743bf87190422 0x1d9a00ec07901e2 0x2cc3bf801d0b6a 0x1b2c1cf82a701e6)))) (q (q (q (w 0x20400285250746 0x1c5c148852c803b 0xecc26f80d280cf 0x3ac1e0813509d2) (w 0x1d7c108871901da 0xcc01a8067039a 0x8440e281b109c6 0xe8c1cf82a70426)) (q (w 0x1ac038828280cf 0x142c32c82510636 0xbb41b083590642 0xd9403385b90b92) (w 0x2041758005073e 0x1204257401d803a 0x76263801c80e3 0x19da040c4310d45))) (q (q (w 0x72075c1df0832 0x274388401d8126 0x71432f862b05d7 0x672240c09d0426) (w 0x2c11644d58196 0xbac2f8862a89c7 0x12041a2839f06ca 0x1404e821103c6)) (q (w 0x2da175c01d0b7e 0x67406580ed0232 0x18b40f3817900e6 0x8440f181b105d6) (w 0x142df809d0426 0x2de00e85750c4a 0x1c7a0d8c1590bed 0x18ea175c5f70d1a))))) (q (q (q (q (w 0x12061a88697038a 0x149628b85370819 0xbae17584810c59 0x2dc17583bb0c55) (w 0x6c2002c005003a 0xc5200ec00507e6 0x17dc17683210db2 0x188c12b801d068a)) (q (w 0x24c00283f307e2 0x83c0f186da800b 0x197c35281c50866 0x16ec30683510c22) (w 0x1a8c21986a4803b 0x54427a40b78cbe 0xfcc1cf8155029a 0x2dc30881b18e22))) (q (q (w 0x183400e839f06ca 0x75a00ec5bb0ae2 0x54427640b78392 0x79c33f41d7829a) (w 0x84c175c211039e 0x6c28b80b703ae 0x120623c834d068e 0x5440a683f30671)) (q (w 0xfcc3ce839c8673 0xccc1b78151029a 0x45219cc4810672 0xd3c19c821103ce) (w 0x182c2e885710902 0x84208ac3f30b76 0x72c175433983ce 0x15c434b87870d96)))) (q (q (q (w 0xe8c153860b0ba2 0x181c1f9839f06d2 0x37c1f241cb800a 0x1e4435282eb885e) (w 0x2c41d883b30c12 0x1e8414883c5077a 0x184403381550f36 0xe8c15383690396)) (q (w 0x743098115073e 0xfcc2dd85d10c1a 0x6c200ec0050c0e 0x17c208ac5bb0ae2) (w 0x1844075860d03fe 0xd141cf8365022a 0x4560028607003a 0x2c43c884990899))) (q (q (w 0x1e6c3d08291078a 0xa9c2e8814b02aa 0xe7c1b483a3058a 0x18441f985bb068a) (w 0xfcc2dd834500ce 0xd1408a86130396 0x1430385bb003a 0x19a41a88610803b)) (q (w 0x5ac3ab4067868a 0xd9408ac1f50f7a 0x151a033c067073e 0x183400580070012) (w 0x72e0e287688363 0x19c30983510d2e 0x85a033c005003a 0x85a1cec19f03e2)))))) (q (q (q (q (q (w 0x18421e2c19f03e6 0x1400e80670776 0x101c24b40058126 0x19e28081ea803b) (w 0xc5a240c45d0979 0x1b443a444f58f16 0xa7a280c65902fa 0xbfc180834104a2)) (q (w 0x17a403680610e1e 0x19640bc84f50d0e 0x71c107406185da 0xd0606580ee853f) (w 0x18227ac4fd0cfd 0x1430785ff0642 0x1860f78756800b 0x5ac0b081ef0e89))) (q (q (w 0x188e1d983c08a5b 0x18ee19082ed0f45 0xd8a138c25704e1 0x121c24e4285850a) (w 0x1a9420c849c8d1b 0x24290470f821e 0xdbc1b4851a8e23 0x10b412983e886d3)) (q (w 0x1d161a283a28e2f 0x1d26321800b0ee1 0xe8a3afc0730cd9 0x58408747678592) (w 0x3ac0f7476b82d6 0x5c60b8855c8edf 0x966128825909c5 0x1962271c1d1041d)))) (q (q (q (w 0x10041db455d85da 0x1dc623c84ac876f 0x1dce20b83610ca9 0x1dd62198209096d) (w 0x123bcc20302bd 0x1b6403040058dee 0x84a36cc21703b2 0x53c1084781839e)) (q (w 0xdd61ba83a0829f 0xf5a3c1c0210499 0xdd43c2c2a9054a 0x1e2e0a9821286eb) (w 0x1123c9c0d50329 0x3e02a8057001e 0x1161c282cd0759 0xc2a02ac2bd04c1))) (q (q (w 0x104424d42bd86ca 0x14b6215852c8f2f 0x19da3ccc1c50d29 0x10cc3a98217087e) (w 0xf84071443f8db6 0x8621f0c02d028a 0x1bd23cdc71503de 0x8f43a346f5838a)) (q (w 0x1e7e17783028e8f 0x1e8620a80c30799 0x1cd23d1c3b50795 0xbb418c4147828e) (w 0x1e963a383048e6b 0xad23d5c02901c5 0xbb417e42af855e 0x11ce1938472856b))))) (q (q (q (q (w 0x1b9a009c01300a1 0x8ec17e4051898e 0xca43d246e78652 0x1eb609d80e28f4b) (w 0x1ebe1a38367073d 0x40e0e781030425 0x116a3d8c2df0759 0x24c1d147b788f2)) (q (w 0x1ef621984ba8f73 0xf8a3e0c2e50755 0x1f3e21b87cb84a6 0x1f4e11382250d3d) (w 0x1f5621883830975 0x12ea3ecc23b0601 0x8423edc431072a 0x10841eb47dd82aa))) (q (q (w 0x1f8611d83ca8fbf 0x1f8e17683210ed9 0x7443f2c091041d 0x1fa60b7844c8fcf) (w 0x1a323f5c0950425 0xe141d6468d8822 0x1fbe09e84488fdb 0x1fc615c82bb0975)) (q (w 0x1ede11482270f6d 0x112a3f9c45f0935 0x8ec13647f5859e 0x11123fbc251059e) (w 0x25c10747f9886a 0x1fc63f884488ff7 0xc5a15ac23b0569 0x5d40ce42f385e6)))) (q (q (q (w 0x89c0f184a908b6 0x36c2c241758452 0x12a61f683f30bba 0x6223fec0db0331) (w 0x32c1ef47ff82f2 0x119425e819d0842 0x2006114822508ba 0x17ba401c4150799)) (q (w 0xd9423b84a70daa 0x6cc3d944a78842 0x17842b587b5041e 0x8440ba81ea8367) (w 0x138427f80d102a2 0x6cc07f84eb02ee 0x1dc09b80cb0006 0xf5c1ed84a708b6))) (q (q (w 0x18c1148227044a 0x68406087fe8007 0xfb42c285d900ef 0xc3c185800307e2) (w 0x16742e88227044a 0x3fe103819c8007 0x1f4c2ea83290b99 0x1ec0e141378ba2)) (q (w 0x60c08786b50442 0xed434c80c3018a 0x5d610381790bc6 0x52c0aa84f70aa9) (w 0x10143c881c50426 0xfcc1e083bd0162 0x175404e81750bb2 0x3842c285cd0652))))))) (q (q (q (q (q (q (w 0x65c07f81a101be 0x18c09b85ef040e 0x16740bc82290446 0x89418780030bba) (w 0x61a001c5d1044e 0xc8400141378342 0x20042ee40038b9a 0x4a40304175876a)) (q (w 0x8ec2f186990796 0x108435380fe8253 0x5de1ed83d70196 0x17bc0f981750251) (w 0xc2c34f806306ca 0xca42e885d5061e 0x16d411382250642 0xf02094c5cd0006))) (q (q (w 0x1baa0bac2290446 0x178c254819503e2 0x6220d9c19f02f2 0x67c0d981750162) (w 0x4a42ce85d902f2 0x14c2001c0030b6a 0x17f400480070016 0x56e0ad81648253)) (q (w 0x9cc15f802704c1 0xccc13d416584da 0xcac23641758536 0x7ae16887408367) (w 0x1b6a111c2f1099d 0x6dc08742d183fe 0x129e24f849b0256 0x93a254c35b0ce9)))) (q (q (q (w 0xb9c22d44e1854a 0x159403b857489d7 0x140a27bc3f107da 0xcac238455580de) (w 0x15ae0f1820e8657 0x1a5a2f1c1f10f25 0x1d43414675868a 0x1576190855c8d07)) (q (w 0x1a9e1a880930db1 0xbfa36cc0970dc5 0xb9c2b9856f0652 0x1a5c22d834506a2) (w 0x2b4352857d08f2 0x1b8e0e280af0af2 0x80c0cd80690aa9 0x62405f86e301aa))) (q (q (w 0x15560d08179030e 0x1a403785df0a05 0x5e42aa857f0cda 0x1d1c18145558342) (w 0x15f42b78697068a 0xf24093466d8776 0xb8c029844704de 0x55401782470a9a)) (q (w 0x2ac38c80ef07b6 0xf262b280af0152 0x15541e4866d0ad1 0x1bdc2bd84f7038a) (w 0x1b8e06f871c8cdb 0x52c0a383c90ad1 0x6242aa85650e32 0x1a9c2b943c982f2))))) (q (q (q (q (w 0x29e0a58579014e 0x15fc23c84eb0cd9 0xf241dd857d014e 0x41c05681870312) (w 0x1c640a58179028e 0x2a407780350a9a 0x2ac2aa8565015e 0x1ca2053c1430282)) (q (w 0x29c2bb4141828e 0xd42a6814101be 0x2ac38c80ef0296 0x15542b281790152) (w 0x15dc3718574814f 0x51c05383f107e6 0x159437b857b02f2 0x10141df40a78aaa))) (q (q (w 0xb8c37184470aea 0x52c0aa854d085e 0x50605780a90e32 0xfcc2ba842f0dc5) (w 0x1c220a0c5770282 0xf261f9857504ae 0x10a412685110a7d 0x12941ed83d9055a)) (q (w 0x40405780010156 0x159437b857b07e2 0xb8c22540018aaa 0x52c0aa84210a9a) (w 0x2bc055871907b2 0x600085768203 0x15542b284f70201 0x15ec053819f0ad2)))) (q (q (q (w 0x67c2b481410dee 0x159437b857b014e 0x1ac400540a78aaa 0xf2c290823905ea) (w 0xc720a0c411079a 0xb9c275c36500e6 0x15f423c845b095a 0x15fc210842d0282)) (q (w 0x95c28480e107c6 0x2bc2bc80ad0792 0x15dc1f98575076a 0xd14354414187e2) (w 0x8ec37383c98796 0xb9c1b6856f0ae6 0x15fc23c845b095a 0x2bc05684210856))) (q (q (w 0x123400544f7876a 0x30c2098503021e 0x8ec34c83cb018a 0x38405385790ade) (w 0xed41f1825307ca 0xfc42bb83f30aea 0x15542b286f70af6 0xd9436a857e8a07)) (q (w 0xb9c22d830b08f2 0xf8c123850308d2 0xed405780ad09ee 0x5042b883f10aee) (w 0x15542b283f30aea 0x2b60bc86f70af6 0x10441e5823b0add 0x15d41da80ad0afa)))))) (q (q (q (q (q (w 0x15941f8857707e6 0x2b637b857b0aaa 0x29c2bc86cd0ed1 0x2be338830c814f) (w 0x5060a582e30899 0x3bc01a854d0e32 0x159405680a90156 0x10442be45038aaa)) (q (w 0x15be20284790eee 0x10442be84f70895 0x4042bb82e30eee 0x140c20280a70ad2) (w 0xd42a687190296 0x2b405480ab01de 0x1422080c5550aca 0x15bc2bf8001076a))) (q (q (w 0x10143bb81010ae2 0x7442494001815a 0x1ddc208857d0203 0x101400080a70ad2) (w 0xd42a68141015a 0x2a4055871901de 0x605685550aca 0x1f62053c4170ced)) (q (w 0x1b6a054c2ed0642 0xd9425d40ab8856 0x11e41b684ac815b 0x13de17885008283) (w 0x1e6c38a87050d99 0x600085668a03 0x1fd2281c23b0605 0xae41d745098862)))) (q (q (q (w 0x15561b686b28a9b 0x159616f8329075d 0x6c15284510d3d 0x105c16e844c8acf) (w 0xad619082b48ad3 0x177a2b6c3290ad9 0xfb439e456f8342 0x15ce1f6873a8ae3)) (q (w 0x1fda00fc3ed003d 0xfd40ba45758642 0x15de24185d282eb 0x87a2bcc3ed04f1) (w 0x9f4142421f833e 0x15ee14986ca850b 0x132a2bec0b90f99 0x2c38844cb8002))) (q (q (w 0x33c01980ee8aff 0x6a60d4846e8ba7 0x11c2237c51f0a6d 0xb7c1d544718346) (w 0x14be313852e8a3f 0x177e20c81df0945 0x19b616f83290749 0xbfa338c3f30b31)) (q (w 0x103a353c30304c6 0x11541e083bd0236 0x103e2a683a88237 0x1e2a09bc179026d) (w 0x95c26c454d8132 0x11fc1b884ac89b3 0x93e28a824e8d63 0x41b883730cfd))))) (q (q (q (q (w 0x1b2e23183028d67 0xa4e1d08293073d 0xada361c0010d85 0x42eb42b78002) (w 0x12fe00084be8baf 0x1332261c0010985 0x426244cd8002 0x13b600084ec898b)) (q (w 0x13a2277c00109dd 0x426444e98002 0x139600084e48993 0x13d2082c0010209) (w 0x433f44f58002 0x1b5600087b48cff 0x1f5a0ebc00103ad 0x43d346e38002))) (q (q (w 0x13a426f80d08003 0x1c004854a81a3 0xc5a26fc61b0016 0x113230dc2f500da) (w 0x3da375c2df0822 0x1f2008c0fb0022 0x19a03ec05f0686 0x6843634067820a)) (q (w 0xdac1b3851a820b 0x4ce09984268def 0xc12382c1ff0979 0x11940e14709847a) (w 0xb7c221471188ba 0x1f8238cc3fd07fe 0x127238ec40107fa 0x5c2394c3fd0806)))) (q (q (q (w 0x1c742fe4171806a 0x1c7606581948bfb 0x1c722fec5fd0c4d 0xfbc07885ad02f2) (w 0x3c40b8859281e3 0x17f42c981f30296 0x3c40cf85ac81e3 0x6543d5819681e3)) (q (w 0x14643d5819482e3 0x5bc078459382f2 0xcbc0d3847481e3 0x18c28c85ac865f) (w 0xdb41f182470622 0x100c0f984b70c86 0xffc20085070c1a 0x1c6426f80f10c62))) (q (q (w 0x3c614082870516 0x1b4a127c4cd049d 0x18fa140c19d048e 0x84c0e281d10e52) (w 0xa1e07885c50296 0xbfa145c09d0421 0xc0a200c35d05da 0x4741df44038de2)) (q (w 0x78c3f341198232 0x66c0bc81ac88eb 0x81c3894507833a 0x171404882868b5b) (w 0x5e423440f181e2 0x17161c08314850f 0xe8a2fec4790925 0x1112306c09306a2))))))))) (q (q (q (q (q (q (q (q (w 0x3c607883fd07fe 0x164a1fec0cb0ae5 0x108c25643ff833e 0x1324299436f86de) (w 0x33c12585708c4f 0x1c60f28070819f 0x1332318c3230df9 0xd44260463f80ca)) (q (w 0x8760d2821c8c87 0x1b4e0f381e509d9 0xf6210ec1f30439 0xd343b346f1889e) (w 0x2b60f180ac8dfb 0x1c4e09a813907b1 0x3e204fc09f0fb9 0x73436947198192))) (q (q (w 0x1e52394c2130e3b 0xab4214473d870e 0xcdc22d47418ae2 0x1d1e1568770866f) (w 0xc2a3b3c3730616 0xe1c3e044e189c2 0x1e2e20484928eef 0x34a28cc1f30a31)) (q (w 0x34e07780f3025e 0xcc187802101dd 0x11dc25640ef80ca 0x5e407f412f8942) (w 0x11f4249479b8c92 0x75c39482108f4f 0x169439e85b28e53 0xe8a3d9c5b10f57)))) (q (q (q (w 0x73c3c547b5813a 0x1f0616f826c8f17 0x1ce23ebc1c90f4d 0x3841f3473981e2) (w 0x11dc27881968fbb 0xb4607882d089e3 0xf420ffc0f103fd 0x6dc34047e18822)) (q (w 0x1f8409287570d46 0x49607884830e56 0x1a062d987630b35 0x16ca3abc45d0795) (w 0x3c40f747f58f2a 0x43e078810e83df 0xa320f6c0f103d9 0x3c4355428d81e2))) (q (q (w 0x1b3607886cc8d57 0x1c8a20fc0f1083d 0x3c410f472381e2 0x1d36078874c843f) (w 0x1a923a9c0f10ea5 0x3c43a146a581e2 0x1e07880068e87 0x2a004c0f10011)) (q (w 0x3c42db400b81e2 0x1c3e078870e8b6f 0x10fa030c0f100c1 0x3c43b5443f81e2) (w 0x140607885008ed7 0x14b23b7c0f10edd 0x3c412c452d81e2 0x129e07884a684b3))))) (q (q (q (q (w 0x15fa0adc0f102b5 0x3c4382457f81e2 0x35e07880d68e0b 0x32078c77f0c79) (w 0x1bc0cd47f7800e 0x2016005853a9003 0x1c00580090a91 0x201e10381948a93)) (q (w 0x87a404c16f0439 0x243fb480b814a 0x2f4401480d8016 0x7cc05282189007) (w 0x56e0ea815a83e7 0x8660ed876f0565 0xace003800b0a55 0x1a94295c2090f79))) (q (q (w 0x1d0e3a181368edf 0x201600380091009 0x197a407c4330d49 0xc403c476f8ede) (w 0x5740b3810e8063 0x43a07cc0f91023 0x8720fec20303fa 0x56e0f980a502b6)) (q (w 0x7ce1c683950a15 0x8761c6839509bd 0xaca409c2df0895 0x5e43fe42b38012) (w 0x205623281948ffb 0x66c03780690a69 0x4dc35280d50406 0x36440048178ade)))) (q (q (q (w 0x1a4037854a9033 0x41405c81fc9037 0x4e421341058d4a 0x12bc099820c884f) (w 0x8363c6820c8267 0x1d5e3cb84110ead 0x4600880c901ed 0x32603780690bd1)) (q (w 0x3de0bc85e30d99 0xf9205ec0bd0839 0xe142c3441d885e 0x1e3626286f68bc7) (w 0x6340bd80b9021d 0x924188417b830e 0x207e32983aa903b 0x2086209823907a1))) (q (q (w 0x208e1ab835f1019 0x2072106c1e70419 0x1bc29d481d86e6 0x189c206482580d2) (w 0x209e101819c8c4f 0x1b8a414c2db0899 0x43a415c24b0492 0x20be251882d8832)) (q (w 0x5fc418c41d021d 0x20ce0fe819d08ca 0x85a0adc1a502b5 0x6940b7841903da) (w 0x20de0a580f2906b 0x120c25b82c10be1 0x1afe04d86be9073 0x7ba21fc1f5087d)))))) (q (q (q (q (q (w 0x37c41941ef8832 0x20f6216844a9077 0x111241fc33b0b0d 0x14b421580ab03de) (w 0x8fc06283ce83df 0x15fc167844c847f 0xf2c242876b0472 0xfcc30a4239879a)) (q (w 0x117411c457f8b1a 0x8e6208872b0d1a 0xf92338c6710c59 0xfcc2c044398872) (w 0x7b40ca48418b4e 0x7d410285929087 0x7b2102c19f02f2 0x6ac0b782170afa))) (q (q (w 0x8660d582188afb 0x4211cc2390c29 0x1daa008c1a501aa 0x35c21c45938d1a) (w 0xb3c41e40d7821e 0x20f616784428873 0x2116215842d0e91 0x117424382eb105d)) (q (w 0x58c383482f893e 0x1f2e21687ca8e0f 0x9e2423c4170e91 0x10cc168427987de) (w 0x10c441f84b89093 0x106420b82d103fe 0x20fe2418677093e 0x12c425681e5056d)))) (q (q (q (w 0xb341c283a49097 0xa360fe828c859b 0xaca426c21d0f29 0xcc03c484f871a) (w 0x214e1c6854890a3 0xbe2413c0df104d 0x1ab40e1805f0686 0xc8c26c405f82fe)) (q (w 0xbe618f84008387 0x1dda1a1c1a10ff9 0x89412744018146 0x3de0d580f6849f) (w 0x205a26cc73d1099 0x6843a146ad8776 0x1dde112882a8e87 0x1b0a278c46109e1))) (q (q (w 0x68435646c389a6 0x824100870e8d5b 0xd5c1d242098906 0x121c41647fd86f6) (w 0x110a251c49f0946 0xdec2f1416582ca 0x5ce0f581728bc7 0x205e12984390246)) (q (w 0x3ac41f880f05a1 0xe5421b81ea901f 0x20b6012826e9057 0x1fda36fc6df04dd) (w 0xe0c1bc85b70016 0x1fde352817a8b6f 0x20fe2c683f10c2d 0x21362cc83f10c6d))))) (q (q (q (q (w 0x215631683ed0c6d 0x215e2d383ed0b51 0x10840ce81e30965 0x18c1f383e908ca) (w 0xdb434f830d048e 0x52c35c844c8d3f 0x1bc2a048598426 0x1a943b0810e90b7)) (q (w 0x2c00382308ec3 0x5fc06b42318012 0xb541d3485d88ca 0x218611b850a90bf) (w 0x1a061b2836d0d01 0x166c2d281a70655 0x10bc22541a78b42 0x20bc3a982150657))) (q (q (w 0x8561ae82df0aca 0x1e52217c36d09e1 0x173c32a486386ca 0x4ac24d45cf8906) (w 0x10be2178865893e 0x20bc0ee883b0ea5 0x93a41dc063068a 0x53419c4867855a)) (q (w 0x21a604885828673 0x15a435c3b50d31 0x12e02580890572 0x15e1ac83610b0d) (w 0x19b2436c13d021d 0x1132437c5650106 0x130241ac16f106a 0xe344064871868a)))) (q (q (q (w 0xfa4328828090e7 0x193c25681e30842 0xa061b6869f08a2 0x71e0e381cd09d9) (w 0xfa620b87f30ed9 0xfaa140c0db0501 0x91c21081e3102a 0xc3418880af0c9e)) (q (w 0x1146194874e87d7 0x2c115469f88be 0x90612282410012 0x89e11282270615) (w 0xc32122c019049d 0x21bc419424f85ce 0x1a7c417849b0256 0x19b234fc35d01b6))) (q (q (w 0xcc43347f386ca 0xce03c8311015e 0x18c14684f110c9 0x6b42c087f30066) (w 0x166c1e980910d3e 0xa3234fc5a106ba 0x15540318345085e 0xa040d685810066)) (q (w 0x169404e836d07a6 0x2142146c59b0d3e 0xba4291442f80ca 0x1afc18680af055a) (w 0x1692057c36d0622 0xa062d082150502 0xca10ac2150b41 0x1604049839f1076))))))) (q (q (q (q (q (q (w 0xf4c10586810502 0x85614682150b4a 0x1682140c1e503ad 0x85610a828d8dde) (w 0xc34187836b0489 0x1a0611b8302848b 0xe5434fc3611019 0x1cb43ba84a7071a)) (q (w 0x16cc2d084830156 0xd6434f4215842a 0x12cc392830a894f 0x1154185464f8c9e) (w 0x158c16b84488d3f 0xb9c22a84028e4b 0x21c1cb80888807 0x112a025c0490096))) (q (q (w 0x6ac10b408784ce 0xe34295426782de 0x7740ea880d021e 0x7560fd87db03b6) (w 0xd6440682190409 0x7bc3ed81d50cbe 0x6120eac1fb0ee6 0x15f20c2c1ab0172)) (q (w 0x8043ed41dd83b6 0x806387850b03df 0x21e181808705fd 0xae420c81210891) (w 0x1d5c2428240840b 0x1dcc26c42198f2e 0xb4410286a2872f 0xde439642058862)))) (q (q (q (w 0xee40ed823886f3 0x112416b855a8473 0x1d8220cc14b02aa 0x13661ae85df1092) (w 0x15f603188270c6d 0x22a3abc7f30619 0x211c045c04d070a 0x126c3ab806303fa)) (q (w 0x117c17382ef00fa 0x1d84228810d06ba 0x1d5e1ae85df09b2 0xd94123804d0585) (w 0x22a186c30d061e 0x10d4186806303fa 0x126c20b850b05a6 0x117c17382ef00fa))) (q (q (w 0x128a03ec10d06ba 0x8f438c408b8ea6 0xc0c0438269028a 0x522043c10705fe) (w 0x10d40f6804d01aa 0xbbc24d841709be 0x41c0b7808708be 0x1f6a043c1dd0116)) (q (w 0x3ac168410d83f6 0xd641b084de81d7 0x20443fc810e8293 0x104422e8487017a) (w 0x10cc3fe8748817b 0xca416f88130ad2 0xd742ef876102ba 0xd7419482cc83bb))))) (q (q (q (q (w 0x2f605e821883f7 0x9a619482d90749 0x1d8216cc1a50fa1 0xe54429430d8bbe) (w 0x1c3c0f785488947 0x128c3b7852b06b2 0x7be3b984830b52 0x14bc1ac838d0edd)) (q (w 0x8262d382090fb6 0x128e2e583bb0b65 0x41c007c163001d 0x15a61dd85828a93) (w 0x1ca2387c34f0745 0xe842b3873f0a2e 0x13f404b87198526 0x71c109472986da))) (q (q (w 0x15a62b485808ea7 0x1dd625181d50b35 0x1dcc33481f30edd 0x7cc29582008cd3) (w 0x1dcc241866906b2 0x1dd425181d583aa 0xdd431f827a83e7 0x16a41d9873f0403)) (q (w 0x134c3e98215015e 0xfcc1b683a10526 0x9ee2b480930776 0x209c2e083b30401) (w 0xd1418680af00c6 0xa4c1d0839f0e7e 0xdb41f984d30fa6 0x9ec2b4859b02f2)))) (q (q (q (w 0x169a057c1f30126 0x2be05785bf0776 0x2bc2de83bb0b49 0x1e543ed884e815f) (w 0x7ce2cc8773040e 0x80610288730f29 0x39c39d842101d5 0x78c05581ef04f2)) (q (w 0x10141f9820f0426 0x127c10081c50caa 0x3ae04e87730906 0xd1404b8863073d) (w 0x15f418840eb81d6 0x7be15482a503ee 0x145c29181c70381 0xe7c149834903de))) (q (q (w 0x17bc32083f30742 0x15ca0f7c12d012e 0x80613c80e781ce 0xb8c100832b0c6d) (w 0x52c0aa879d0ac6 0x14f40e384290426 0x17bc32084fb0a2e 0xbac31b4201825a)) (q (w 0xa541de83b10766 0x8041a783a30522 0xfcc0f7836b06ce 0x1c4c0e341ef812e) (w 0x148c0aa809f0426 0xef204fc0970a2e 0xecc04f8291052a 0x211440b409f87e6)))))) (q (q (q (q (q (w 0xd9c162809f0c6e 0xe8c3a4836506d6 0xd141ac8361073e 0x5e404b81ef061a) (w 0x3ac32085ef0b66 0x2bc105848f03e6 0x3ae0e6854c813f 0x7be2b385230cfe)) (q (w 0xa4c1a2830d025a 0x25c39f83a1073e 0x13f426987d30b02 0x1f4c38c41f386da) (w 0x7cc1b684fd09a6 0x27e057809f013a 0x7ce04f87730411 0xe84149873f03dd))) (q (q (w 0x4b40f7c36d09fa 0x2742ec8625061a 0x18b41b6875d0b4e 0x2bc04f809d03e6) (w 0x1d4a0f9c397013f 0x194019420183ae 0x13f410084cb019e 0x12ac07385d68067)) (q (w 0xecc109820f03ca 0x71e26581c681cf 0xdcc073c0cf01ce 0xc0a100c03306e2) (w 0x206c2318205847a 0x80430b882705d6 0x1694186812d02f2 0x15fc2c686190baa)))) (q (q (q (w 0x7cc31080af0c2a 0x37c0b94201813e 0x10e438b82530246 0x185a0b9c2cf085a) (w 0xd941b8817301ce 0x52415183390066 0x18642ea820b0402 0x2bc30a857f0b1a)) (q (w 0x24404f81f30c42 0x30c087409f815e 0x1a342c987cd073a 0x1dd40ea85cb03b6) (w 0x39e1628442815f 0x12b421080930742 0xdb4208879708ee 0x2bc1b68871015e))) (q (q (w 0x5ce1b684c0815f 0x1b92057c0af013d 0x7561d08213058a 0x7ce2568421013a) (w 0x84c0a581550e49 0x25c1818241086a 0x123c33185b3061a 0x117c33084110772)) (q (w 0x19f40e28797090a 0x11dc20881f28403 0xdb433e81c50f2e 0x78c3f841f38402) (w 0x10c4109820f0296 0x71420885b3101a 0x83c05681d48403 0x10443a486a50866))))) (q (q (q (q (w 0x10d435240ad838a 0x52c35c844883ab 0x80405681d50426 0xd841ac83450822) (w 0xe8a056c1f3038a 0x30c087843501ce 0x11843a485b30316 0x2b4395868d0cee)) (q (w 0xd641a28411012e 0xd142aa81f306c2 0x2b604f80af03e6 0x2b404f82390b49) (w 0x39e0b1810e815f 0x90421a84190e01 0x12142d286a50606 0x27c208879708be))) (q (q (w 0x2b405785bd0b1a 0xb5c2a44163838a 0x84c04680950ab6 0x1a9421a8419009a) (w 0x58c1b081490b4a 0x163404f8411038a 0x58e05680af0b7a 0x75641f842d1079)) (q (w 0x7ce0f1881b0339 0x2542ad82d7001d 0x1340f98211011a 0x10d420c80ed0196) (w 0x2c406280c3021e 0x5240ea85a50316 0x1a3433e846106c2 0x2bc2de81630e56)))) (q (q (q (w 0x27c20880ad0b1a 0xa2a04ac399001f 0x27e04b82130e3a 0x1902056c5670741) (w 0xdb405640af89a6 0x7340a88212815b 0x73621384ac82c7 0x7561b38349073d)) (q (w 0x7ce12383090dbd 0x18ba100c009045d 0x862055c6410156 0x111416282bb0e8a) (w 0x826208816f0fd2 0x1cac1a281c510b1 0x86620884830cc2 0xc4415283490dc5))) (q (q (w 0x8e61d0839f0526 0x8e437b82c90e1d 0x131426184d1006e 0x22c3498010806f) (w 0xb141a2820902de 0x166c04a83a1073e 0x22e00382008023 0x43c0dc838d08d2)) (q (w 0x17c425b88390866 0xedc3fd86e903c6 0x197c33085cf038a 0xd1424182150ee6) (w 0xda0dcc011073e 0x89c03c83110032 0x145c3c7809e806f 0xa4c11381d503de)))))))) (q (q (q (q (q (q (q (w 0x6e405785b3015a 0x1d8c2e140118022 0xdb41b287f4813f 0x2543a180118022) (w 0x25435680108373 0x78c34586a483df 0x8060d081c50ff6 0x1b1c05c8739093d)) (q (w 0xd1403181a10402 0x7bc057839f006e 0x4404a80e50372 0x7be034885a806f) (w 0x15bc0f78201026d 0xdc1b686ad0372 0x652008c011012a 0x24c008403783fe))) (q (q (w 0x17041f685be8023 0xd941278450812b 0xa020dcc35d0cda 0x24410782130996) (w 0x82605285828403 0xd742b280a50b35 0x8ec0b24239801e 0x1db428541658822)) (q (w 0xc3403e82cd0ffa 0xd7411c85df0776 0x1f6007832905be 0x84c0aa80a30aa1) (w 0x1eac278849f038a 0x16040d681b900c6 0x1594046801108d6 0x82c1ae866d06ca)))) (q (q (q (w 0xca41ae83e88473 0xb343fe82b2849f 0x1ff4019852e84f7 0xce411380af059a) (w 0x1364127827b0eae 0xd940b2807d0472 0xb7c2b2866d011a 0xc1c007835d0652)) (q (w 0x9cc013826c8067 0x1f6037819c804f 0x20d2057c0a50ac9 0x524167844d0932) (w 0xcc2de816f010e 0x56c01940878022 0xb342854149810e 0x93c16f83290ffa))) (q (q (w 0x21e043814906ba 0x1fda0a4c1fb03b9 0x6842b7881b0d16 0x56c101810482b7) (w 0x56e00885a5020b 0x4424781490f65 0x1d820a4c03302b6 0x1a4c32981a10d16)) (q (w 0x93c16f866d00c6 0x5960f1835d0372 0x844210814b1025 0x15941b2808d0966) (w 0x56c1ae81650cda 0x21e04381490066 0x56c1ae80bd0f2d 0x854019c033010e))))) (q (q (q (q (w 0x44082800e810f 0x19403c400f810e 0x1a92008c0910402 0x1e94231804f05d6) (w 0xd742ef83290e9e 0x1f6070807c809f 0xd0a05ec33909d1 0x21c027835d10de)) (q (w 0x43a007c033001e 0x122c17583e30216 0x14b425b845d0912 0x17ea019c1f50856) (w 0x13e0788345056a 0x2ac31e81d10ef9 0xcc32082070b86 0xdfa043c6410c5e))) (q (q (w 0x119c3af40ab80e6 0x182a055c3230156 0x10fc2e1410580e6 0x27410c410b8c82) (w 0x42e320804f0216 0x16ac0bc83fd0331 0xfdc082810b0c4a 0x190404380ab0c32)) (q (w 0x11cc31c40ab8c16 0x14a2055c60b0156 0x41600480070016 0x3c2085c32708d9) (w 0x130a078c63d06a2 0x84126850f0bc2 0xfdc13b83d707b2 0x170a010c08707f2)))) (q (q (q (w 0x164431281a50432 0x3c401083f107da 0x182c320810b0c72 0x27a010c0ab010e) (w 0x3c4010809d0726 0x1862010c60b0c82 0xfc41eb409f8646 0x68c0d086390b22)) (q (w 0x91c2d583f907ee 0x27e30c809f0e5e 0x3c6176831f0629 0x2ac0108073013d) (w 0x8604386410c16 0xfe41fb83f107b1 0x94407885fa810f 0x1b240ce409f8c16))) (q (q (w 0xf7c12b862e8157 0x91c233819d0196 0x78c039831b062e 0x18f41fc83f70eaa) (w 0x52603981f881e3 0x182c010832301e1 0x56e191861a81e3 0x1a0c0ad856f0a51)) (q (w 0x4120adc1790342 0xc32082c35706be 0x12bc0f1819d01be 0x5960bc83f707f6) (w 0x18bc04380cb0155 0x5e41fb83fb02ca 0x4140ad859100e6 0x3c430580210b56)))))) (q (q (q (q (q (w 0xc942364087813e 0xe0430580870c72 0x1d429440878c16 0x1cc0cb409f80da) (w 0xfdc1fd84af03c6 0x27c12c83188157 0x15743f1832106b2 0x13c2fd82ed056a)) (q (w 0x2ac0d08591000a 0x16ac30c81790c16 0xe9a010c021010e 0x217a027c37b06aa) (w 0xa9c34f4087870a 0x74c3b5409f8f0a 0x2ae38a87230e9a 0x16ea078c3570ccd))) (q (q (w 0x17ca082c5b9001e 0x16820adc0f10652 0x65e0ad8165801e 0x6840bc81fd0f25) (w 0x77c01a85890347 0x12141ab849f0d4a 0x6e600780a30aae 0x68c30180110b11)) (q (w 0x77c0e281b90e7a 0x3c35285cd0bf6 0x147c2428357093e 0xd5c0cb8673020a) (w 0x3c4191815b090a 0xb6016819c8023 0x3c61bb832301e1 0x47a008c37b0021)))) (q (q (q (w 0x3c2d74105833e 0xe6408285a1034e 0xc52082c0a50416 0xeec2d0411f84a2) (w 0x56c17c85a282b7 0x1792082c3bb020a 0xc8c08f415b86fa 0x8bc2e2411f86fa)) (q (w 0x24005800704b2 0xb7440641978646 0x1d4036822a8347 0x6e60a88780834f) (w 0x74e081878709d1 0x78203dc07b03c1 0x641ed41bb8376 0x5e00f8079002e))) (q (q (w 0x202200cc0990381 0x3c2fa401f814a 0x6ac366817a8133 0x5960b285a282f7) (w 0x2cc13c811701d9 0x706241872a8167 0x1c820eec2ab0cfd 0x1e0c1eb41e186b6)) (q (w 0xd541d441f987b2 0x80e170863083f7 0x67c38f802902d1 0x1c4c0a7421982f2) (w 0xcb4238414f8766 0x180c113c6470b66 0x1ae035877a8473 0x1c2a139c0a90c05))))) (q (q (q (q (w 0x2154311425d84ba 0x2c433782778c6e 0x8ce119862d05da 0x8ca13dc3650c85) (w 0x162035c01500d6 0x1aa029c053010a 0x9dc316406b8642 0x8e4139806a810b)) (q (w 0xc8430186ff0c06 0x45c109406b8c06 0x2fc0f74233823a 0x33c203800084e7) (w 0x2c431b808504f2 0x3c32482730b32 0x8e403586130c06 0x1b340c340018c5a))) (q (q (w 0x40cf81790ef2 0x406281ee8003 0x14642d940018b66 0xbc418040018002) (w 0x5d62778174810b 0x1922139c09100f1 0x7bc355427783a2 0x16cc05f85b30342)) (q (w 0x194018815684f3 0x13b427284cb09e6 0xc6109820f0262 0x14120abc2790b31) (w 0x3bc2f78235097e 0x1164058806b0c26 0x8e41f984570782 0x192420381570162)))) (q (q (q (w 0x1ac3098603001e 0x24410841578472 0x6d409a806684f3 0x2c432080ed04f2) (w 0x213411d87a2826b 0x6d43f2427981ca 0x103429984c90392 0x180c00786490c82)) (q (w 0x42e5806b0c26 0x13a20e4c1570472 0x72414d878709ce 0x19243208135029a) (w 0x172c0358613001e 0x55c31682790002 0x4d63018239080a 0x274017856d0c41))) (q (q (w 0x4d40a8823301e6 0x172c30180b104f2 0x18b420282390002 0x3042d9413582ae) (w 0x55c31681350b32 0x3c32484530202 0x172c03586130c06 0x9da09ac2390002)) (q (w 0x184c00085cb001e 0x1c04301823900d6 0x19c20abc0010b96 0xb2a0e4c59904f2) (w 0x9de1d1839f054e 0x130c206840301dd 0xbc06940ef8a3a 0x49c22d80590766))))))) (q (q (q (q (q (q (w 0x14dc20683b90806 0x2c407784dd0996 0x72405182e5085e 0xa6c1a884050c42) (w 0x1e1c23e87a7068a 0x5540a8856300ce 0x52c2f786410b32 0x744048820f0262)) (q (w 0x88a02cc00f0c92 0x7bc2a081370376 0x68405c80bf1032 0x74410781e300b2) (w 0x4d42d981570122 0x3c32480010b96 0x8e4301806b0c26 0x166357876a8003))) (q (q (w 0xbca035c1d10fd5 0x95c3e040d386ee 0x49e17882fe81df 0x1a09ac41b1051) (w 0x203209bc25904a2 0x4dc18c415186aa 0xbb43f187a90716 0xb4c0d1415780e6)) (q (w 0x6ee036800c8347 0x72621082df083d 0x16c43b883650f61 0x7840e4830702ca) (w 0xca418381650b42 0xca41d641c98b42 0x5942d8877106ca 0x110c21085a1060e)))) (q (q (q (w 0x1aec1a2881e83df 0xb7c0f784050826 0x5942d880a50392 0x72619785af060e) (w 0x203421981350d69 0x12243b585090896 0xd440b941358916 0x70c11b880c83df)) (q (w 0x3be176825d01de 0xad42ba84a902a1 0xc7c17680ef10ae 0x54619f846881df) (w 0x1042a8809b00f1 0x19bc0318271005e 0xe2c406404185da 0x18ec02082db0572))) (q (q (w 0x10605488571082 0x2a623c83510921 0x1692020c3210081 0x1692020c04101de) (w 0xd1416283a30126 0x166a077c5a50732 0xb7c07741c38f6a 0x59402085a081df)) (q (w 0x2032020c28d0b5e 0x169211cc38b0722 0xa342d7816501e2 0xc8c41183a481e3) (w 0x16bc0b285a505be 0x5642d04259851a 0x56614685af02ca 0x5660ac84a70b41))))) (q (q (q (q (w 0xa342d7816504a2 0x9f41c0825884a3 0xa342d781650b4a 0x16941ae85a084b3) (w 0x3c412c880d02b6 0x16bc0b285a50646 0x19e40dd40f1851a 0x13ac0b2415b8636)) (q (w 0x6ee14685af04a2 0x1684190870902b5 0x154404d839f068a 0x5940ac825103d6) (w 0x56e078828d0b5e 0x143c27d80930525 0x16a4227847f03f2 0x56c210842d095a))) (q (q (w 0x10418385ab0b3a 0x56404085b30546 0x3c414685af02ca 0x16bc0b283910376) (w 0x1682020c159051a 0x16bc020816505da 0xe3c3514041851a 0x73425840818862)) (q (w 0xeb407783a881e3 0x56e1b2887082b3 0xdf40ddc35b1019 0x56e19d815b0b4a) (w 0x56e0ad867b0471 0x56c1768073062d 0x73605183a682b7 0x12e20adc32102b5)))) (q (q (q (w 0xd540dd423983c6 0x8f40d382c68377 0x27e152809e84a3 0x4860db812110d9) (w 0x9662f5800f0b99 0x1e8212ec25b0fb9 0xbdc34d4271876a 0x1f2c1758805021e)) (q (w 0x61c0c884ce84f3 0x104c13c427d82f2 0x97411f853b02f2 0x2a13cc271076a) (w 0xf9c140c2bf0ea2 0x61a145c2f7076a 0x63e0bc81b7031e 0xf3415087cb0015))) (q (q (w 0x17c3258183079e 0xbd4178845f076a 0xf9202fc2f700ba 0xed402f818f0516) (w 0xf9c14083e480bf 0x5e402f8469091a 0x6fc0de827d076a 0x5e41da805f08d2)) (q (w 0x63e0e885b880bf 0xed406f87a1021d 0x4ac0c541b780be 0x6dc41880c3079a) (w 0x17e0bc83b500be 0x17c29883b504b9 0x5060a0854a8257 0x4ae1da823f0255)))))) (q (q (q (q (q (w 0xf8c070823f0459 0x6de02f83b507ca 0x9e413683290281 0x151c1e58411087a) (w 0x8ec4358001045a 0x1084215825d047e 0x17c1da812b036e 0x50612f87dc8257)) (q (w 0x8ac121842d000d 0x65c054854a836f 0xa0c42284110a76 0xf2c062840504fe) (w 0x43c36081b7079e 0xf9c1f180df04e2 0x4ac0a0805f02f2 0x17e0958257076a))) (q (q (w 0x1d6a054c14d00cd 0x37e0f686cd0186 0xaca095c2410795 0x1aa0a0c35506b6) (w 0xa5433f406b82aa 0x84c10784970262 0x13120dbc1030f0e 0xa6c35041bf885e)) (q (w 0x11e434b84930266 0xac423c84950666 0x35a099c7550c9a 0x1ad206bc45d0916) (w 0x4f63e1872d027a 0x11dc22787df0979 0x193409c87708483 0x8761c3821c8273)))) (q (q (q (w 0x6120a4c3810291 0xd6c134418583b2 0x80e05182028487 0x2ca06fc1f101bd) (w 0x1dfc0e940b387de 0x5e1f6801683a7 0x18aa0dbc77f036d 0xde212bc63507da)) (q (w 0x73c2a6425d8912 0x18ac1f98596839f 0x11ec199849484bf 0x44e08983be84d3) (w 0x17e2138c19f1085 0xaac3a34279801e 0xaa4153877084fb 0x5fc401810e8503))) (q (q (w 0x3c2c4428b88ca 0x7ea150c5970523 0x20940cd41fb86f6 0x12241c684b8854b) (w 0xf8441680e28553 0x97c02f85b08557 0x97e2cb83f10c6a 0x1f22158c1790331)) (q (w 0x7440db42b587da 0x1041a885b08573 0x102408c85fc8577 0xafe1c987ba8233) (w 0x5660f085b702b1 0x12ec0d181230279 0x17b2091c42b04ba 0x51c0b8413d89f2))))) (q (q (q (q (w 0x39e0b680e6828f 0x3c20b6c2330bf9 0x145c2a1836d08f2 0xf4c2ce85ab0036) (w 0x16c41a6834708f2 0x24c1b6839f042a 0x132c369401b8b66 0x464057859b02e3)) (q (w 0x16ac37385a71082 0x68e14685af0b3a 0x68c06d86510339 0xb9c22a806300ca) (w 0x1d9c0f184210622 0x16c4326877104fa 0xa8c0dd8373042a 0x7442fe41a38b42))) (q (q (w 0x166c3698517080e 0x12bc08885a7003e 0x1084087828b0d62 0x11940bf8651083a) (w 0x68c23c859d0b56 0x44610a85b101b6 0x8f40bfc2e705f9 0x1a4006830f0652)) (q (w 0x78c0ce807d00c6 0xf941238421095e 0x1f606d85a10b3e 0x124405a82970785) (w 0x13a435984db080e 0x16742d581e503ce 0x166a05ac4790f16 0xec405a825d8fce)))) (q (q (q (w 0x1b0c08880e500fa 0x166c0d185a70f16 0x8542d8847907a6 0x2d41da807c816b) (w 0x44410a85b108f2 0x2bc2d0401f803e 0x10bc100407d8b4a 0x16742d581d10122)) (q (w 0x166c10a85b10b02 0x7e2d2801f00fa 0x8543e583b5083d 0x3bc1ad81bb085a) (w 0x6c2d285a1003e 0x56c2d0401b8b66 0x6c03ec5a3003f 0x60403480fe8037))) (q (q (w 0xe6a057c0db0036 0x2d606d801b04b6 0x3405d803f01f1 0x36c08480af016a) (w 0x91c18885a2801b 0x1c1434483650626 0x21740ce806301ae 0x6c00681ff01b6)) (w 0x1cc2006c01b0856 0xf8c070845d08ca 0x82c0d6842b0736 0x2be006801b051a)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17047003262),(1,14563614787),(2,1026920227353051177),(3,119860593524869),(4,119860593524871),(5,119860593524883),(6,15503622313),(7,139102516093015),(8,139103322202233),(9,53198824209243672341971077),(11,4464575992131244785671),(12,35738154770449),(13,17047543988),(14,563005484933161020),(15,1761460),(16,876630),(19,118761216049287),(22,896320791397974151),(24,2150150839503587091725071140847648),(25,17114652865),(27,1148519071996018854),(32,2072756),(34,123709555335328),(37,42207532655818064223487422742362464392),(39,8302021240249244057760),(40,76773910803985302521897000),(41,8228184702363708260488),(42,1035950524204638342),(43,9335169515514951745656),(44,869298094525030577),(47,15504023733),(48,140202632290476),(51,4649056922773817245740),(53,68723839148049),(56,69826370871355),(59,15369412777),(61,9298023808193461969043),(62,1474646),(63,118210252128422),(64,140204712845519),(66,118761551593619),(67,8302025743848468381841),(69,981900731069595794),(74,8486529200182671515712),(76,1139533859148005463),(79,468430991934496847),(83,140204712763580),(84,311992928832496105195600969769),(85,1013416031379955872),(86,572010484829118496),(87,1040440378325893185),(89,463926289976598566),(91,572025876515348512),(94,980486898419796451687397662752),(100,136349576364152),(103,4464575992130506661895),(104,32038674249289998237229062),(105,1013430327178879126),(111,125907034955957),(115,12483698833),(117,4362444817),(120,13503588686185123004494),(123,106115557138601),(128,68727664902209),(129,563000535318634528),(130,16980385985),(133,2040023),(134,17114456257),(135,12483674284),(137,3984965149814423953453),(138,140202632290485),(140,4686036001857030864941),(141,110016824845891427021455428),(143,123709488251087),(144,12819341489),(145,1148544913673797812),(146,1148557008570138820),(147,120960776315027),(148,119860996194508),(149,8707894651365021622478),(151,76473265944723366846775390),(153,314474552821518694062750154812),(154,1148555907648987316),(155,119861197504711),(156,69827377741871),(158,3911115110478942609474),(160,8302030245798761267240),(163,8818579599613415014568),(164,15101255893),(167,3837386693622905561120),(168,1017936126030790834),(171,139102718189781),(172,9408852906269581148320),(173,14430150836),(175,1040435979876712623),(177,35737148137504),(178,139102583685241),(180,1148524020201046182),(182,4686035980413802225696),(184,38387305779781416484438022),(185,69825498677335),(186,2211045118801780238390740591689772),(187,631416522428970897253002395718),(189,106115020210345),(191,990910679573102675),(194,869294245831614633),(199,116561118470205),(203,1013429777355882700),(211,118210721669252),(212,2039977),(216,981902380337037398),(217,16711950549),(219,2535529008627506978150144409042976),(220,562985690569449504),(221,1013431426489106612),(223,1787976885251416096),(224,140204712960188),(225,864790091011948624),(227,3911007016940053315590),(228,1013416031111077975),(229,12953493565),(230,8302034753247350751377),(231,68723839180817),(233,14610384306913283522592),(234,53332421566496),(235,14905446628855839596585),(238,2150170653798176453410861072367660),(240,1013428677710028960),(245,1071978770998018193),(246,12953575596),(247,69827377766487),(249,7674728292422779461664),(251,495453140528439366),(252,98531513050719486512644174),(253,1013430327178862752),(254,1564844),(255,17114325164),(256,38387305779781416283086854),(257,123709823836305),(258,120960574963845),(260,1013402285940146216),(262,572024227247915055),(268,140200686035079),(269,1148524020469465248),(270,140202699489376),(271,12953493664),(272,80273342496835),(273,959366236768223379),(275,139652271947896),(277,108311694327940),(278,109411205955716),(279,116008275722372),(280,124809201172684),(281,59927746158624),(282,21743894597),(284,140204511576127),(287,125909249466501),(288,77077212210552893074104390),(289,123709958037709),(290,3763572688034862383113),(294,1468220762757849094),(295,139103322153165),(296,127008023158981),(299,9298194966416557285481),(300,68177841807427),(302,105565196886078),(303,1134999473396588649),(304,1035945575865442438),(307,869299194305093801),(308,68725852823612),(312,869294245831606438),(313,4362256392),(314,140203236507838),(315,12396648917279309037584),(316,1139537157682937943),(317,14966300769),(319,112709740839044),(320,69827377635407),(321,113809252466820),(322,138553499295951),(323,137454121795765),(324,120406322233476),(326,2039988),(328,1139503072822353960),(329,53332622811168),(335,35738289135648),(336,756672915240050728),(338,9298014798245025316988),(340,17114554558),(341,72241804161104485893341351),(343,38387453479846891496267846),(344,101167217819798),(345,981897982156013608),(346,544994935452770372),(347,314470321470415540720478142508),(348,309512818435974972918718799904),(349,12080390237),(350,122601385640006),(351,17114521813),(358,123709823844559),(360,140204713033900),(364,1148524020469465257),(390,139102986346670),(411,441403896880578610),(412,571992889958408224),(416,752158315127275528),(436,119688342092277903713206338),(439,572024229798355023),(442,3837386691975785865248),(475,15436906723),(482,106115490029744),(484,8449626720783949602938),(501,69822255232231323395088406),(511,8486371573100229017768),(512,140202833838225),(518,1639370194458083372),(519,1013430876934627488),(532,1648386740299874350),(535,47831507533831),(541,1144045712428351662),(567,2990417),(570,12818817089),(576,1148548762098712766),(608,6510329948),(610,26642759686),(611,14429986997),(613,27179630598),(614,27448066054),(618,104465551245351),(619,130857722839185),(623,1008926177124515936),(624,98531217857769513719308294),(625,68723839320096),(626,1769972931565568044),(628,1783483730447679532),(630,1819512527466643500),(634,21103644601263457654040081686669410348),(635,7969952807730374049939),(637,14499618272979467206722),(640,1148524020201070752),(641,125908847075538),(643,9150449856153273024662),(645,981897982156210240),(648,3252551),(649,3318087),(651,14942340130748496445506),(652,12953493654),(653,14610298737421724516418),(656,108312969494662),(657,32039854998555396720312336),(658,269902968788186869195566759980),(662,140203236270257),(664,116558031536260),(666,864771401797632064),(669,1134987379439861884),(675,963850593599782998),(677,1008886589873487968),(682,572010485164728385),(686,14430150789),(693,105007723020320),(695,12148088965),(696,544992186539229222),(697,544996034964398118),(699,1148555906575171765),(700,544994935452770340),(701,563007134804615245),(703,8412724196295184293984),(707,1117012568181407864),(726,17114808545),(745,468430988847120391),(749,828761849185247365),(753,1117016417612955768),(756,1116972980930379896),(766,69827377856572),(774,8389402704),(785,468430992873914404),(787,32947139744644019507281964),(799,224855966892055),(801,8389402718),(805,104465954152598),(806,69827377741886),(807,69823804758733514997424190),(811,123709488226454),(812,118761551708293),(813,130306355986532),(814,2039993),(816,140204712960220),(818,140203706269883),(821,140204511576257),(822,123709958095061),(826,121504558719036),(829,120960776315085),(830,139103590645948),(832,120960574963917),(834,103366442524819),(835,118761685926023),(839,69825498669118),(840,9335065933273479381197),(842,121504424476732),(843,69827377725500),(844,125909249728676),(846,118761551667336),(850,139100905971886),(851,120960574963911),(852,130300517498972),(853,12349513878),(856,69826371084375),(857,2576128491667288936085707345477676),(859,249),(861,69827377856604),(862,103912238432348),(863,53329065590801),(865,38387896237737305700835372),(866,563017029805252677),(869,124809335447748),(870,106115557138606),(871,139103590695076),(872,101167217918125),(873,14905541226988472623148),(874,477416198540476460),(875,140203706245310),(876,68725987065921),(877,140204713033918),(878,2040001),(880,16711852216),(881,3911115110478942584838),(882,130857723101233),(884,137454121820307),(885,139103590686896),(886,1040437078246555688),(887,2040021),(888,554003234286264358),(889,9298023809293779116210),(890,130304812490844),(891,119687567288493311217205314),(892,16711950520),(893,2040033),(894,563003284902903825),(895,118761685950660),(897,8389140528),(899,936844940499099784),(902,123709488275652),(904,1022421581635739802),(905,468430992672546863),(909,123709555245192),(911,140200686035094),(915,118761551593565),(916,38387305919405099762327593),(921,1031425481885761669),(922,972895731307823254),(923,101167217893526),(925,495453140528439334),(926,17114833121),(928,906210194384828244073138995238),(930,121502545084448),(933,1040455223477338247),(936,15369781453),(938,69827377872958),(940,1135033556780195901),(941,106115490029732),(942,121502545199136),(946,140204712845505),(947,572025877991931983),(948,12953551029),(952,69827377872990),(953,140204712829133),(955,3911173663871906447431),(958,16912310332),(959,8389484636),(964,8389361723),(965,563017030409134125),(966,32040113316027771239546886),(968,12617949348),(970,17114833118),(972,121508719468666),(973,9297974255951700541564),(975,120960977641668),(982,1035925232349929606),(983,563003285842878496),(987,69827377520690),(988,6510313552),(990,140202632265903),(991,1135025313731870844),(992,123709555261636),(994,1787996128852721722),(995,1148547662855405744),(999,140203236540623),(1002,140202833731774),(1003,68726725025851),(1004,125908578640082),(1008,139103590449316),(1011,8389140542),(1014,1013428677374501024),(1015,1071986467646464175),(1021,53330676531260),(1023,12349513892),(1024,104465954029703),(1026,1135026966690889852),(1027,140200082030758),(1029,15101075637),(1031,1148557009844871288),(1037,123155436830816),(1038,572013783364001814),(1040,15369609380),(1042,138548599619708),(1045,1148544912465641617),(1051,797194311400980488),(1055,8486511172590022500448),(1061,2576168108166656024956687278940204),(1062,9371981909726180876393),(1072,8043739796120914100288),(1076,105564390883361)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2728370,get4 s2728370 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2728370 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x2741b281230b49 0x196032842f0622 0xb8c22384050fad 0x1c0c2a8814b03ae) (w 0x16742d584cb00d6 0x16bc0b285b10856 0x342c0801b051a 0x6c057824700ca)) (q (w 0x3600685a30b02 0x117c17382bd0979 0x34019859a80cb 0x9d400d400d8036) (w 0x81c006801b0726 0x1acc425400d8036 0x1c0c0f281e7022e 0x82c2ce85ab04ba))) (q (q (w 0x17f41a5835308f2 0x342d481d10d2e 0x56c0b285b10b46 0x3614685af0b42) (w 0x2742ce82b90385 0xdac10580410b62 0x16cc15f85a306ce 0x3415d85a50b42)) (q (w 0xaec1cf401b8b4a 0x6e2d2809d0036 0x744019c1b70745 0x2340ac40af86a2) (w 0x11dc11c820e816b 0xd140e88495016a 0x2d62d883290cda 0x2ee00d81490b41)))) (q (q (q (w 0x342d980b50b41 0x16bc05d81650036 0x342d98387051a 0xbc4281400d8036) (w 0x16cc09a866a8037 0xd9400f85a306da 0x2341d182c5073e 0x166c02085b106a2)) (q (w 0x1af410d401f801a 0x184335816b08ee 0x166c1b2836d0b66 0x1042d8801f001a) (w 0x1f415d84c10576 0x4340dd83aa803f 0x29416f85a1070e 0x7c2d2800d0b36))) (q (q (w 0x1040e485b28083 0x7c2d2800d0b36 0x25c057400d80fa 0x1060ed8058803f) (w 0x3202cc6cd0019 0xa5c362406183b6 0x6140f682a480fb 0x3c2b781ab02f2)) (q (w 0x2d406a817a816b 0x2ee3668768816b 0x4a06bc17904e1 0x38641280138142) (w 0x13dc05083290095 0x20942cb80350ac2 0xbc0f8819f0a76 0x12c00985608097))))) (q (q (q (q (w 0x2c41a0802f006a 0x50c06e825f0b2e 0x38438f40138276 0xbc09d81430026) (w 0x2c41a080350ac2 0x67c12f81790312 0x2ec08380d70b2e 0x67c3704013860e)) (q (w 0x187a009c0130c8a 0x62400280150e1a 0x18440bc87bf0e66 0x165c0cf80130d56) (w 0x5600785f68027 0x179a025c1bd021d 0x15dc00640038006 0xc1417788608143))) (q (q (w 0x144c12640bb85fe 0x37610f800c81af 0x9b2070c35b0cf5 0xc840ab40ef84aa) (w 0x10bc3c6839e81f3 0x3207fc09b0dfa 0x202c0064109833e 0x38619480e0821b)) (q (w 0x32088c1150019 0x13fc0f44123898e 0x454041871e826b 0x50e0cf81158a02) (w 0xa54165846f0819 0x340e5849482af 0x4a0acc35108f2 0x4e3088601016a)))) (q (q (q (w 0x2d60068159098e 0x1c9a0acc4c70c09 0x7142fa8495047a 0x5e40cf818708f2) (w 0x3dc27b85f482b7 0x67c0ad854b030e 0x1a54281415b82f2 0x6240e280f7018e)) (q (w 0x67c2a5805d0d0a 0x1760bc82710052 0xecc40e813d0781 0x2c430b83530696) (w 0x62430a815f0d2e 0x1ccc0e286cd0afe 0xcc402e81870bb6 0x17540cf830702b6))) (q (q (w 0x7b403184790c32 0x5640bc82710052 0xa40ec81868053 0x14640068179033e) (w 0x43436e80b50c3e 0x14b43d64029801a 0x188202ec21704ce 0x139205ac19f022a)) (q (w 0x10a429e84fb0816 0x11ec1ec83db055a 0x125c24a8789089e 0x2134324863706a2) (w 0x3540a186410bde 0x1b340f6812d02be 0x2d40bc819f0196 0x76413881d9038a)))))) (q (q (q (q (q (w 0x43ad40b582f2 0x5a2063c10d016a 0x31c0fa821900ba 0x67c0868029016a) (w 0xf12014c00d02f2 0x67c01481db0082 0x9e43044029801a 0x2d604c860480bb)) (q (w 0x8d200ac0150c0d 0x31e2bc86230532 0x187a08ac4e50269 0x14006412d8df6) (w 0x2be13480ae800b 0x165a09ac2531055 0x50e2c1813d83a2 0x10020acc1d10b75))) (q (q (w 0x114159415b868a 0x82c10481fb03c2 0x57e23b86a8808b 0x16543b282910b15) (w 0xd442cb41658dba 0x61c006416582ca 0xe7c1b2811082d3 0x5962cc81650126)) (q (w 0xeb41d783830281 0x82416f85890652 0x82c2cc81650b1a 0x1b74014859482cb) (w 0x146028800c82d7 0x50a0b6c16d0da5 0xb74348417b891e 0x10cc3f784b6830b)))) (q (q (q (w 0x5f60be800c830f 0x17ea0cfc2070551 0x320d1c63d001e 0x62400640b98172) (w 0x6ae325800c8313 0x320d6c1d90019 0x634006418b8316 0x2fe05f800c831b)) (q (w 0x320d0c1a10019 0x304006417982f2 0x30e061800c8183 0x32062c0c50019) (w 0x77c00641838306 0x6ee355800c836f 0x320dec71f0019 0x1bcc00641c38da2))) (q (q (w 0x72e352800c8393 0x320ecc7370019 0x1e4400641db878a 0x7a6111800c83bf) (w 0x3203bc0770019 0xffc00641ed8ffe 0x8263cd800c83e3 0x3207bc0f70019)) (q (w 0x8fc0064215901e 0x86e186800c842f 0x32055c0ab0019 0x1a14006421f850e) (w 0x86610c800c8447 0x3202fc05f0019 0x9c400640df81be 0x8fe158800c8473))))) (q (q (q (q (w 0x32009c0130019 0x1a42a3400d8082 0x7140c5404180de 0x1be0df84e880d3) (w 0x1fec0b1833903ca 0xa4c27a418b812e 0x9562f381be849b 0x155a12dc3870cd9)) (q (w 0x1a5c03583450406 0x44e08b81128407 0x97624483890969 0x142a133c05f0009) (w 0xb62138c35b06aa 0x3041e8416f82de 0x99c0fa81f084eb 0x1812133c6050b16))) (q (q (w 0x43413387bd04f6 0x10cc168861103ea 0x16ec0868267020e 0x41c07b816e820f) (w 0x29405540f78b76 0xe7c1b580ae8157 0x2be2c5858d0286 0xd8c11884110255)) (q (w 0x2416780ee820f 0xbf416f810681df 0x9fc141822f04da 0x4ae11d8085045a) (w 0x9e07782db004d 0x3be10b84630cb1 0x3bc11d80270255 0x9c17787d8804f)))) (q (q (q (w 0xb6c1a88804804f 0x1ee41a2879f059e 0x140a077c2c50476 0xf2c0d8846306b2) (w 0x8ec0778411001e 0xb3c16d80270642 0x11040d080fc81df 0xd64083412b87a2)) (q (w 0xbc4177808a820f 0x8ec060812a8117 0x16f2095c02704d6 0xb8c2ad806b0052) (w 0x163419080b50c3e 0x4ac013832901de 0x1a6034849681df 0x2d430f8503068a))) (q (q (w 0x101401383290642 0x1a64232823b04ea 0x30434c412b8182 0x672095c12b08c6) (w 0x9613780250046 0xb0c332804d021d 0x137a026c431072a 0x5be22e84890ea2)) (q (w 0x104c0588837088d 0x6c625e821d1042 0xaac0ce806304e5 0x1340b781b10866) (w 0x163411d802f04ca 0x5e402f80270652 0xac016404d83fe 0x1a9c22e83c88057))))))) (q (q (q (q (q (q (w 0x10c41208065097a 0x91c015826100aa 0x20fc2de804d04de 0xa40bc81ff0c2e) (w 0x1814077823b00be 0x4ac19080b50c3e 0xf42016c0270652 0xb4026c4150186)) (q (w 0x1014080402d8476 0x16f405a861f08f2 0xc8401686210052 0x141a016c0270652) (w 0x31409f881b0556 0xb41e88443089a 0xcb402f802903fa 0x8ec026812b01de))) (q (q (w 0x41a016c0270652 0x49433084430582 0xca411d84110ee6 0xe542404055804e) (w 0x40619e836280cb 0x41e30885550b91 0x110c09f82850875 0xd1435d8405089a)) (q (w 0x77a083c345020e 0x432483d10dea 0x1b92083c345020e 0x32c1ec80ed0842) (w 0xfc402081fd0a0e 0x2c4062858b0762 0x1f84007805d0796 0xa403b81070822)))) (q (q (q (w 0xca4196832100be 0x134013802d01de 0x14440e941078476 0x10841ec81f9019a) (w 0x87a066c3b10902 0xd9406683cb02be 0x2741d1839f054e 0x3dc308860907e2)) (q (w 0x87a066c05f0b16 0xaa41b140f78202 0x15402681ff0652 0x8ec013810701de) (w 0x7cc12041018826 0xfc4049864306ca 0x744092c5830b82 0x4ae1a284970922))) (q (q (w 0xa9c14a83670a49 0x2741d1839f0206 0x55a081c3450efe 0x24c1d1837501fe) (w 0x4941f88495023a 0x4ac08185830b82 0x3fe1d883450efe 0x20941b281f302ed)) (q (w 0x172431a809d073e 0xec406280ff04be 0x33408083cb07a2 0x7fc17d83450772) (w 0xc8402f823b009a 0xb4014800300ee 0xcb4077810700aa 0xac0124003804e))))) (q (q (q (q (w 0xbc411781fd004b 0x3bc3658503042e 0x5e411d804d0006 0x101423280688007) (w 0xc30e835107a2 0x8ec0138329065a 0x5cc323402b8d32 0x26c3a28502805b)) (q (w 0xb6c167855f0116 0xca430e82c505c6 0x1a6013832d0006 0x123c19482fb01ed) (w 0x9400d85e880ef 0x31411d804d03fa 0x9c196800302f2 0xac034875100ee))) (q (q (w 0x584223401b804e 0x37c08481f1028e 0x111a03bc17900be 0x22e0a381950f5a) (w 0x43c283805b0e21 0x110c226813f0f5a 0x942f4808b0306 0x134013832d0006)) (q (w 0x5e402f80c50476 0x1a400d83c700ee 0x1340fe802b0182 0x154016401b8476) (w 0x140c1a28057059e 0x191420883cb08c6 0xca430e823b0036 0xc8419680030c1e)))) (q (q (q (w 0x2bc2cb4003804e 0x16342c180970b0a 0x6e1cc859706a2 0x161442581170e05) (w 0x11e424a85fd0536 0x9e3f382a0804b 0xc2c7878b02e1 0x11e42c285910b12)) (q (w 0x9e013824b0542 0x12542fe823302e9 0x16142c8813d0122 0x7940f38479091e) (w 0xa843b883730057 0xba40bd8024805b 0xb425580270616 0xa843f382a10416))) (q (q (w 0x9e0b6820e804b 0xb616a80a30fd9 0x11e4012802b0d85 0x1f542cc40258542) (w 0x1f9c0e781e3004a 0xa84151816b0b06 0xb42a781490b16 0x54c05b8030804b)) (q (w 0x13c051854f0426 0x50c15085850b22 0x160c0a4858b001e 0x5fc3b3402b808a) (w 0x1254013834b0a2e 0xacc147823708f2 0xa842c285910056 0x3c0a180250282)))))) (q (q (q (q (q (w 0x1142c181490b16 0x114434402785be 0x96c2cc4027804e 0xca40128141004e) (w 0x16340f782a0804b 0x59400d4027804a 0x16340078307004e 0x144321401b804a)) (q (w 0x942c68165094a 0x7c15386d8804f 0xae24a847b0746 0x2740a1802d86a2) (w 0x16342c280270b06 0x165a012c48f004a 0x6c2c5802501f2 0x961ae866c8037))) (q (q (w 0x162400d86ef0b29 0x9e21287548037 0xa042118373055d 0x1160d4801a8063) (w 0x6a026c0fd0035 0x11840b440518182 0x94c21681ea80ab 0x101c03e82b480af)) (q (w 0x1a60df86f680b7 0x14ec00786ef0b0d 0x1de141828904fe 0x1dc2a3822b0dfd) (w 0x1de03b85470642 0x21a020c0730081 0x5e411c407d8146 0x22e1fa8626810f)))) (q (q (q (w 0xc204dc4790419 0xecc00b40318492 0x70c0258054802f 0x59c00d404b88c2) (w 0x2be05c801a80ab 0x6a05cc1a50035 0xec00d40c182ba 0x2fe05f801a8077)) (q (w 0x6a062c1a10035 0x36c00d40cd81aa 0xfe01f801a81ab 0x6a06cc0d90035) (w 0x3ec00d40db81ea 0x37e07280e28037 0x4a2071c09d04a9 0x9fc03b82830512))) (q (q (w 0x39606c853480ef 0xe7c1b58367003d 0x1dc1a88221013a 0x1adc2f4401f8a96) (w 0x3d60a4853081df 0xe8c15382690065 0xd44110839f03a2 0x152c29a809d00ee)) (q (w 0x1f02019c12301ea 0x14d4116801f0652 0x151c077822b0052 0xc5a00fc5310066) (w 0x43a019c31d04c6 0x17ca02ac0550182 0x11c06f40778702 0x78c232864e808f))))) (q (q (q (q (w 0xfac031819b0332 0x2142a540c181aa 0x54409b40858aba 0x152c39a83b70302) (w 0x8dc0d382510066 0xce1768687047a 0x37e17f879902d1 0x1a1c00180330109)) (q (w 0x1440f6403385da 0x21606a801a80a3 0x9a077c29b0115 0x1c4c0ee402783ce) (w 0xadc25781f70ee2 0x21a07ac4790766 0x1660d68059019a 0x126c0e5829d030d))) (q (q (w 0x21e2418417014e 0x65a053c00304ad 0x16e207bc35f06ae 0x1c00f40f9820a) (w 0x11a003c00b0012 0xe1400340098092 0x2e0f083ad03f6 0x8fa023c0af0319)) (q (w 0x12606280d900ea 0x11e06281b7008d 0xaa03ac335066d 0x25c2e68351031e) (w 0x314028402b8b72 0x3ee04b81d480a3 0x36e0c9812101b5 0x12da015c02b0c01)))) (q (q (q (w 0x33439d804b0842 0x5e410381950196 0x1442fb83ed018a 0x974003404b8bf2) (w 0x201a040c081010e 0x21e0bc80c501aa 0x474248404b8096 0x10cc0e540fd892a)) (q (w 0xaa040c1c10102 0xae2fa820b0f2a 0x10cc048875d0435 0xd9430082070db6) (w 0x17d401583650db2 0x12540ad85568057 0x16b423b818f00d6 0x1cf4300804b0416))) (q (q (w 0x20c0de402b8056 0x16e4025c11101ba 0x4342dc402b8056 0x25c0e8802c8107) (w 0x25e15f802a805b 0xc8c32b80d3000d 0x134290871a81a7 0x222026c01f007e)) (q (w 0x732004c1910012 0x4e408a40898bc6 0x2a06ec3710c9a 0x17fa005c2df0652) (w 0x93c2f14025804a 0xec00f4025804a 0xb34003403b807e 0x1b8437c85f4807f)))))))) (q (q (q (q (q (q (q (w 0x17602e863481ff 0x1802080c1050b75 0x40430840f981f2 0x180c00786488203) (w 0x192404b86108207 0x14fc1b480f0820b 0x181404b8620820f 0x26604c861e8223)) (q (w 0x192080c1010c09 0x1fa032c7cf086e 0x68c010407f83fa 0x40400780f8822f) (w 0xac30140b5816a 0xdac04f83a08203 0x16d407a85be813f 0xf4c001810d012a))) (q (q (w 0x4860a485b8823b 0x1a005c0a50015 0x67c10382430faa 0x1cc06940a5870e) (w 0x1d2c11e801e81a7 0x496194803b0e36 0x22a094c3530d75 0x1a5c2fe83530466)) (q (w 0x1e2407e81148117 0xc840a4803281fb 0x1a5c07785fc8067 0xe401e801e81df) (w 0xf605c80aa8073 0x4b432240b98b72 0x40608085fe822b 0xf741b780d703ad)))) (q (q (q (w 0x111c21086f100e2 0x52c0aa855705c6 0x174c03f80cb01da 0x840bc80b10186) (w 0x17e402883f1060e 0x155a010c05f0006 0x1fc09d814509ae 0x7140db81cb0032)) (q (w 0x5e42fa802103be 0xc02880810c06 0x3dc22f811e8043 0x1c6010867d093a) (w 0x155c0ec80a30011 0x1dc00c807300fe 0x6dc0e5820f03c6 0x5e40108071038a))) (q (q (w 0x17c183809100a2 0xc30083b90cb6 0x2435b85fe8013 0x74407740098006) (w 0x2dc19c83b90372 0x14404880090202 0xf6a004c10b0006 0x17ca00cc2250452)) (q (w 0x932004c0090006 0x861b680ad01f6 0x39c07980350aad 0x1b3c22380b10296) (w 0x4bc22e84870842 0xd602880030942 0xb1401a81c50315 0xdb42aa83a1068a))))) (q (q (q (q (w 0xfc404885cd0bf6 0x14402f80030bf2 0x52c0e38212806b 0x196c01a85f50dd6) (w 0xee42e685fb0c02 0x17fc21781010672 0x14404880090006 0x6e40c780ee8013)) (q (w 0x40419c8009016e 0x24410580030772 0x183a004c6b700a2 0xc2dc40358246) (w 0xc2ff80290012 0xec00d40038d6e 0x6e06281ba8013 0xc01dc073000a))) (q (q (w 0x17e05f818880a3 0x66c06681cb02d1 0x3140bc804703fa 0x1c4016861080e3) (w 0x14062805f0082 0xc0bc80510ba2 0x7c03681ba8083 0x5e4062804900be)) (q (w 0x17d401986048093 0xec2dd40338082 0xce00180330b7a 0x88c00f80bf0319) (w 0xd401480328077 0x1402280338066 0xce0858032806b 0xc01980350c09)))) (q (q (q (w 0x8407585228067 0x53c14983a101f6 0x18ac010c09d013e 0xdb400780a70b92) (w 0xd600183d304b2 0x10606280d91001 0x17dc2dc83ed0041 0xc12c836d006a)) (q (w 0x84060805c8043 0xdb41838117018a 0x3640e5803a8043 0x1c201ac0c5019a) (w 0x1460bc805f0192 0xcc0108645018a 0x1b60f780328043 0x1b52010c0450042))) (q (q (w 0x1d418583d50166 0xdb4174868f0d62 0x6fc28d40718766 0x41a03ac09d0526) (w 0x1d423f8071098a 0x10bc05685550526 0x18ac31e85eb0672 0x1c6001809d06da)) (q (w 0x13a203ac09d02c5 0x2f203fc1e703ca 0x1fc03a809d053e 0x3c31c80e300ea) (w 0x1722038c03300e2 0x1c403ac5c7001e 0x1ca2038c0210066 0x1c42dc85fb0b9a)))))) (q (q (q (q (q (w 0x1adc03680330042 0x4e00986448043 0x4c030800d03b5 0xcc01083070212) (w 0x3601086dd00da 0xc31480150c55 0x187432e80fe802b 0x8600680330132)) (q (w 0x74410781e30355 0x5e4062805f1036 0x342de80210122 0x18419c806e80c3) (w 0x18543c58091016e 0x8423c86190baa 0xc019800d0b7a 0xce377861c8043))) (q (q (w 0x8400680290c39 0x17da006c0210dba 0xc303800d0292 0x540d985f68043) (w 0xc0068021060e 0x2dc0e8808a8043 0x74404d80210122 0x4342df40218042)) (q (w 0x86001800d0042 0x180403b818501a5 0x18600683230292 0x31403984750355) (w 0x744101406d80c2 0x184036800d0292 0x48c090800c80c3 0xca401f406180c2)))) (q (q (q (w 0x17cc008835d049e 0x46030800d0c22 0xd140938041003d 0x1a5c194805f03c6) (w 0x3140e885f3041e 0xfe0488179001a 0x13c00380390d39 0xca4051807d024e)) (q (w 0x1a5c2f98559068a 0x4401f815900d6 0x3416f80610b76 0xbc0a580848023) (w 0x18c04880790422 0x3540ca81e30332 0x42017c179018a 0x183a008c00d021a))) (q (q (w 0x18400680110df6 0x44c26584ec8023 0x84107821303ca 0x5c1d981c7007f) (w 0x841f68091029e 0x68c12c802f00ba 0x1f1202ec011060e 0x62030c4e905d2)) (q (w 0x7443be803f01a2 0x123c1d98027002e 0x8405b84790f16 0xca4093801e802f) (w 0x4cc1a281e30082 0x1d6431785dd0d2e 0x244017805f002e 0x174247800d02f2))))) (q (q (q (q (w 0x49c020804c802f 0x84c1a281e30296 0x1d641948697041e 0x5c1f68091005e) (w 0x1742478021001a 0x9c03080f4802f 0x17e41d983ed00b6 0x1734048802f016e)) (q (w 0x11e43c580170bf6 0x5e010801100ba 0x3e405a801300e9 0x4a2009c3070732) (w 0x3940044019880e 0x1e2402a8345024e 0x260bc805f035e 0xca400480dd0239))) (q (q (w 0x4642e18011001a 0x11e401083b300b6 0x2600b800d0156 0x1bb4013c1c90329) (w 0x5c0bc80090b82 0x2600680ab091e 0x4940be82f101bd 0x2ac00480950652)) (q (w 0xc23c8017001a 0x31400b80130172 0x452004c011001a 0x5e006839900a2) (w 0x7c0e1807b03d1 0x10201fc05f0076 0x744064803f0ad6 0x123c0bc809100be)))) (q (q (q (w 0x2406280170416 0x171a00bc0090bfe 0x340048017007a 0x68c0e3820e8013) (w 0x5e048842f04b2 0x68c00b816302e1 0x24419c842f04b2 0x1b543db40178022)) (q (w 0x7443f3877d0402 0x24419c842f091e 0x4401084790f16 0x3200bc009002e) (w 0x4e00b80110026 0x3f2005c00b0b85 0xdc41a5864d0272 0x33c00c86e2807b))) (q (q (w 0xc601080110062 0xc41a5878901b9 0x841f983b30232 0x15c13840318022) (w 0x23c1b28553074e 0x150c0df80f1011a 0x16d400885170a36 0x1704006832905be)) (q (w 0xa8c13880ba807f 0xfa020c00d0652 0x640188041007a 0x34086800b0b6a) (w 0x20c00884790042 0x2400680170026 0x19d407080888017 0x19140e8806b0abe))))))) (q (q (q (q (q (w 0x2416f8329004a 0x2c006810d0b8e 0x3437d800b0bfe 0x2e02c803a8013) (w 0x3600487410ae5 0x1ba2008c36b0db1 0xda009c01f0142 0x4143098047006a)) (q (w 0x5e00480c502f2 0x5c00788250035 0x5e4062805f0092 0x5e40008188802f) (w 0x9a000c009018a 0x123c000801301b2 0xedc105805f002e 0xc062817907a6))) (q (q (w 0x632000c0090202 0x8c0ff80af01b6 0x4c06c8199032a 0x4e062817900be) (w 0xedc00086470202 0xc004820b07a6 0x18dc009802a8003 0xbc0018009076e)) (q (w 0x18ca00bc20b0002 0x400b8647010e 0x1be431040018012 0x11400040178012) (w 0x172c01486468003 0x2a000c0090002 0x21c1db80130432 0xc0008101018a)))) (q (q (q (w 0x172a000c0450012 0x3c0148649005a 0x400485ef000a 0x2e00482270006) (w 0x14c3838043021d 0x103c1d38039000e 0x1e240278345024e 0x52c03380a3035e)) (q (w 0x1ac38181310ac6 0x172c04881b909c6 0xca43208103021a 0x240a4861305be) (w 0x197400b40138002 0x2c31080130c8e 0x15ec034400b8012 0x32009c60d0c86))) (q (q (w 0x3600083f3029e 0x8d41d0811b09c1 0x194003828f0dee 0x3431a842b0dae) (w 0x145429c85450196 0x8240df82070a1a 0x45c21780630c7e 0x541f98005013a)) (q (w 0x24000846b012e 0x3a406340178006 0x3600083f3001a 0x1a04147834504ed) (w 0x4d417386d7000e 0x3431a82450856 0x150c293850d040e 0x132c2b081bf099a))))) (q (q (q (w 0x5400b80790d7e 0x10bc005809708d6 0x4002800f013a 0x138a003c02d0006) (w 0xd443c487030152 0x1c2f082590372 0x40048005013a 0x24c00940078006)) (q (w 0x1d42df85c307e6 0xa423580070b6a 0x1e0018001000a 0x1ddc40d84d50ae1) (w 0xecc22d82e7040a 0xd4c20287c70c2e 0x1e243eb83450696 0xb8c033847d036a))) (q (q (w 0x78c0a5814d0ab6 0x6e4271870300d6 0x44404c85bd0122 0xa400386150c32) (w 0x400481790016 0x85432240078006 0x7428d400d8dde 0x7443d783510022)) (q (w 0x18a42f38639037e 0x404e86ef000a 0x1c005800d0006 0x1bbc02585c68003) (w 0xc00080328007 0x2a000c00b000e 0x402000c001014a 0x480010d6e)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  intro h10 h12 h14 h15 h28 h44 h58 h59 h64 h76 h78 h79 h81 h91 h100 h116 h120 h122 h123 h128 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u9 := (R u14 (R u12 (R u10 Z460 10) 12) 14)
  have u2 := (R u14 (R u12 (R u10 Z470 10) 12) 14)
  have u26 := (R u14 (R u12 (R u10 Z471 10) 12) 14)
  have u42 := (R u14 (R u12 (R u10 Z472 10) 12) 14)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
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
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2728370 := ⟨⟨⟨⟨⟨(R u1 Z10 1),(R u79 Z1595 79),(R u101 (R u85 Z2745 85) 101),(R Z4122 u42 42)⟩,⟨(R u14 (R u10 Z690 10) 14),(R u101 Z1892 101),(R u57 Z3118 57),(R u14 (R u10 Z690 10) 14)⟩,⟨(R u21 Z1049 21),(R (R Z2167 u74 74) u122 122),Z3610,(R u21 Z1049 21)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R u79 Z2415 79),(R Z4017 u26 26),(R u121 (R u91 Z1277 91) 121)⟩⟩,⟨⟨(R u1 Z104 1),Z1659,Z2806,Z4140⟩,⟨(R u79 Z811 79),(R u101 Z1937 101),(R Z3209 u122 122),(R u79 Z811 79)⟩,⟨(R u85 Z1104 85),(R u100 Z2251 100),Z3670,(R u85 Z1104 85)⟩,⟨(R u91 Z1422 91),(R (R (R Z2460 u44 44) u64 64) u176 176),(R (R Z4039 u26 26) u42 42),(R u91 Z1422 91)⟩⟩,⟨⟨(R u100 Z186 100),Z1755,(R u120 Z2901 120),Z4160⟩,⟨Z924,(R u101 Z1998 101),Z3318,Z924⟩,⟨(R u85 Z1166 85),(R u101 Z2317 101),Z3823,(R u85 Z1166 85)⟩,⟨(R u85 Z1493 85),(R (R Z2565 u58 58) u178 178),Z4072,(R u85 Z1493 85)⟩⟩,⟨⟨(R Z455 u74 74),Z1817,(R u121 Z2941 121),(R Z455 u74 74)⟩,⟨(R u91 Z982 91),(R u100 Z2055 100),Z3503,(R u91 Z982 91)⟩,⟨(R u120 Z1217 120),Z2372,Z3916,(R u120 Z1217 120)⟩,⟨(R Z1550 u78 78),Z2639,Z4091,(R Z1550 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u79 Z1599 79),Z2771,Z4126⟩,⟨(R u79 Z775 79),(R u101 Z1898 101),(R u121 Z3143 121),(R u79 Z775 79)⟩,⟨(R u85 Z1062 85),Z2188,Z3635,(R u85 Z1062 85)⟩,⟨(R (R Z1338 u74 74) u122 122),Z2420,(R Z4023 u42 42),(R (R Z1338 u74 74) u122 122)⟩⟩,⟨⟨(R u65 Z128 65),(R u37 (R u1 Z1678 1) 37),(R Z2830 u56 56),Z4145⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1961 37),Z3226,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1109 85),(R u100 Z2260 100),Z3694,(R u85 Z1109 85)⟩,⟨(R u91 Z1429 91),(R Z2484 u128 128),(R Z4043 u26 26),(R u91 Z1429 91)⟩⟩,⟨⟨(R u79 Z334 79),Z1782,(R (R u120 Z2909 120) u128 128),Z4167⟩,⟨(R Z934 u81 81),Z2026,Z3323,(R Z934 u81 81)⟩,⟨Z1180,(R u14 Z2333 14),Z3866,Z1180⟩,⟨Z1504,Z2586,Z4077,Z1504⟩⟩,⟨⟨(R u91 (R u79 Z550 79) 91),(R u100 Z1859 100),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u91 (R u79 Z550 79) 91)⟩,⟨Z992,(R u57 Z2076 57),Z3521,Z992⟩,⟨Z1222,Z2385,Z3987,Z1222⟩,⟨(R (R Z1574 u15 15) u27 27),(R (R Z2645 u116 116) u123 123),Z4098,(R (R Z1574 u15 15) u27 27)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u120 Z2790 120),Z4131⟩,⟨(R u14 (R u12 Z789 12) 14),(R u37 Z1906 37),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u14 (R u12 Z789 12) 14)⟩,⟨Z1076,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3645,Z1076⟩,⟨(R u91 Z1375 91),(R u79 Z2426 79),Z4028,(R u91 Z1375 91)⟩⟩,⟨⟨(R u12 Z146 12),(R u101 (R u65 Z1704 65) 101),(R u120 Z2840 120),Z4149⟩,⟨Z883,(R u37 Z1972 37),(R (R (R Z3234 u59 59) u64 64) u191 191),Z883⟩,⟨(R u21 Z1131 21),(R Z2272 u76 76),Z3756,(R u21 Z1131 21)⟩,⟨(R u21 Z1449 21),Z2488,(R Z4048 u26 26),(R u21 Z1449 21)⟩⟩,⟨⟨Z400,(R u100 Z1796 100),(R u57 Z2924 57),Z400⟩,⟨(R Z957 u27 27),(R u100 Z2044 100),Z3352,(R Z957 u27 27)⟩,⟨Z1193,(R u14 Z2345 14),(R Z3901 u26 26),Z1193⟩,⟨(R u14 Z1516 14),(R (R Z2593 u116 116) u122 122),Z4083,(R u14 Z1516 14)⟩⟩,⟨⟨(R u79 Z556 79),(R (R u100 Z1869 100) u116 116),(R (R (R Z3101 u122 122) u123 123) u128 128),(R u79 Z556 79)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u121 Z2100 121),Z3545,(R (R Z1014 u28 28) u148 148)⟩,⟨(R u120 Z1228 120),Z2394,Z3997,(R u120 Z1228 120)⟩,⟨(R u91 Z1584 91),Z2656,Z4102,(R u91 Z1584 91)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z1655 u128 128),(R u120 Z2794 120),Z4135⟩,⟨(R u12 Z794 12),(R u37 Z1911 37),Z3204,(R u12 Z794 12)⟩,⟨(R u21 Z1081 21),(R Z2220 u123 123),Z3663,(R u21 Z1081 21)⟩,⟨(R (R u91 Z1391 91) u123 123),Z2435,Z4033,(R (R u91 Z1391 91) u123 123)⟩⟩,⟨⟨(R u100 Z174 100),(R u100 Z1750 100),Z2850,Z4156⟩,⟨Z920,(R u101 Z1986 101),(R (R Z3260 u123 123) u128 128),Z920⟩,⟨(R u21 Z1144 21),(R u37 Z2287 37),Z3817,(R u21 Z1144 21)⟩,⟨(R u85 Z1478 85),Z2541,(R Z4068 u42 42),(R u85 Z1478 85)⟩⟩,⟨⟨Z405,(R u100 Z1800 100),(R u57 Z2928 57),Z405⟩,⟨(R u91 Z970 91),(R u100 Z2048 100),Z3488,(R u91 Z970 91)⟩,⟨(R Z1206 u56 56),Z2361,Z3908,(R Z1206 u56 56)⟩,⟨Z1537,(R (R Z2616 u59 59) u179 179),Z4087,Z1537⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u37 Z1882 37),(R u57 Z3106 57),(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨(R Z1038 u116 116),Z2112,Z3555,(R Z1038 u116 116)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2411,Z4006,(R u121 (R u91 Z1265 91) 121)⟩,⟨Z1588,(R u37 (R u21 Z2719 21) 37),(R Z4117 u42 42),Z1588⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u91 (R u79 Z1596 79) 91),(R u101 (R u85 Z2746 85) 101),(R Z4123 u42 42)⟩,⟨(R u79 Z757 79),(R u101 Z1894 101),(R u121 Z3132 121),(R u79 Z757 79)⟩,⟨(R u21 Z1050 21),(R (R Z2168 u74 74) u122 122),Z3613,(R u21 Z1050 21)⟩,⟨Z1325,Z2416,Z4019,Z1325⟩⟩,⟨⟨(R u65 Z116 65),(R u37 (R u1 Z1666 1) 37),Z2823,Z4141⟩,⟨(R u79 Z812 79),Z1958,(R (R Z3210 u122 122) u128 128),(R u79 Z812 79)⟩,⟨(R u85 Z1106 85),(R u100 Z2254 100),Z3689,(R u85 Z1106 85)⟩,⟨(R u91 Z1424 91),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z4040 u26 26),(R u91 Z1424 91)⟩⟩,⟨⟨Z289,Z1757,(R (R u120 (R Z2906 u116 116) 120) u128 128),Z4161⟩,⟨Z927,Z2009,Z3319,Z927⟩,⟨(R u85 Z1167 85),(R u101 Z2320 101),Z3824,(R u85 Z1167 85)⟩,⟨Z1496,(R (R Z2566 u58 58) u178 178),Z4073,Z1496⟩⟩,⟨⟨Z512,(R u100 Z1846 100),(R u121 Z2942 121),Z512⟩,⟨(R Z985 u81 81),(R u120 (R u100 Z2056 100) 120),Z3506,(R Z985 u81 81)⟩,⟨(R u120 Z1218 120),(R Z2379 u78 78),Z3917,(R u120 Z1218 120)⟩,⟨Z1553,(R (R Z2641 u116 116) u123 123),Z4092,Z1553⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1606,Z2773,Z4127⟩,⟨(R u79 Z776 79),(R u101 Z1901 101),(R u121 Z3144 121),(R u79 Z776 79)⟩,⟨(R u85 Z1064 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3639,(R u85 Z1064 85)⟩,⟨(R (R Z1339 u74 74) u122 122),(R u79 Z2421 79),Z4024,(R (R Z1339 u74 74) u122 122)⟩⟩,⟨⟨(R u65 Z129 65),(R u101 (R u65 Z1692 65) 101),(R u120 Z2837 120),Z4146⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1969 37),Z3231,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1111 85),Z2261,Z3697,(R u85 Z1111 85)⟩,⟨Z1431,(R Z2485 u128 128),(R Z4044 u26 26),Z1431⟩⟩,⟨⟨(R u79 Z335 79),Z1785,(R (R u120 (R Z2910 u116 116) 120) u128 128),(R u79 Z335 79)⟩,⟨Z936,(R (R Z2034 u36 36) u56 56),Z3325,Z936⟩,⟨Z1182,(R u14 Z2339 14),Z3868,Z1182⟩,⟨(R u14 Z1510 14),(R (R Z2588 u116 116) u122 122),Z4078,(R u14 Z1510 14)⟩⟩,⟨⟨(R u79 Z551 79),(R u100 Z1862 100),Z3052,(R u79 Z551 79)⟩,⟨Z1001,(R (R Z2086 u9 9) u42 42),Z3522,Z1001⟩,⟨(R u120 Z1223 120),Z2387,Z3989,(R u120 Z1223 120)⟩,⟨(R (R Z1579 u15 15) u27 27),(R Z2646 u123 123),Z4099,(R (R Z1579 u15 15) u27 27)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u120 Z2791 120),Z4132⟩,⟨(R u14 (R u12 Z790 12) 14),(R u37 Z1907 37),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u14 (R u12 Z790 12) 14)⟩,⟨(R u21 Z1077 21),Z2214,Z3649,(R u21 Z1077 21)⟩,⟨(R u91 Z1384 91),(R u79 Z2427 79),Z4029,(R u91 Z1384 91)⟩⟩,⟨⟨(R u12 Z149 12),Z1712,(R u120 Z2841 120),Z4151⟩,⟨Z896,(R u37 Z1974 37),(R (R (R Z3236 u59 59) u64 64) u191 191),Z896⟩,⟨(R u21 Z1133 21),(R u37 Z2278 37),Z3810,(R u21 Z1133 21)⟩,⟨(R u21 Z1452 21),(R u57 Z2490 57),(R Z4049 u26 26),(R u21 Z1452 21)⟩⟩,⟨⟨Z402,(R u100 Z1797 100),(R u57 Z2925 57),Z402⟩,⟨(R Z962 u27 27),(R u120 Z2045 120),Z3422,(R Z962 u27 27)⟩,⟨Z1196,(R u14 Z2349 14),Z3903,Z1196⟩,⟨Z1527,Z2594,Z4084,Z1527⟩⟩,⟨⟨(R u91 (R u79 Z557 79) 91),(R (R u100 Z1870 100) u116 116),(R (R (R Z3102 u116 116) u122 122) u123 123),(R u91 (R u79 Z557 79) 91)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u121 Z2102 121),Z3546,(R (R Z1015 u28 28) u148 148)⟩,⟨Z1229,Z2399,Z3999,Z1229⟩,⟨(R u91 (R u79 Z1585 79) 91),Z2662,(R Z4114 u42 42),(R u91 (R u79 Z1585 79) 91)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1656 u128 128),(R u120 Z2795 120),Z4136⟩,⟨(R u12 Z795 12),(R u37 Z1913 37),(R (R Z3205 u122 122) u128 128),(R u12 Z795 12)⟩,⟨(R u21 Z1083 21),(R Z2221 u123 123),Z3665,(R u21 Z1083 21)⟩,⟨(R (R u91 Z1392 91) u123 123),Z2437,(R Z4035 u26 26),(R (R u91 Z1392 91) u123 123)⟩⟩,⟨⟨(R u100 Z177 100),(R u100 Z1752 100),Z2858,Z4157⟩,⟨Z921,(R u101 Z1987 101),(R (R Z3262 u123 123) u128 128),Z921⟩,⟨(R u85 Z1156 85),(R u101 Z2304 101),Z3818,(R u85 Z1156 85)⟩,⟨(R u85 Z1481 85),Z2548,Z4069,(R u85 Z1481 85)⟩⟩,⟨⟨(R u65 Z443 65),(R u100 Z1801 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u65 Z443 65)⟩,⟨(R u91 Z971 91),(R u120 (R u100 Z2049 100) 120),Z3491,(R u91 Z971 91)⟩,⟨Z1213,Z2366,Z3909,Z1213⟩,⟨Z1539,(R (R Z2618 u59 59) u179 179),Z4088,Z1539⟩⟩,⟨⟨(R u79 Z656 79),(R u37 (R Z1888 u5 5) 37),(R u57 Z3111 57),(R u79 Z656 79)⟩,⟨(R Z1040 u116 116),Z2144,Z3557,(R Z1040 u116 116)⟩,⟨(R u121 Z1268 121),(R u79 Z2412 79),Z4011,(R u121 Z1268 121)⟩,⟨(R u79 Z1589 79),(R u37 (R u21 Z2720 21) 37),(R Z4118 u42 42),(R u79 Z1589 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9),(R u91 Z1597 91),Z2753,Z4124⟩,⟨(R u79 Z759 79),(R u101 Z1895 101),(R u121 Z3137 121),(R u79 Z759 79)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2169 u74 74) u122 122),Z3632,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R Z1336 u122 122),(R u79 Z2417 79),Z4020,(R Z1336 u122 122)⟩⟩,⟨⟨(R u65 Z117 65),(R u37 (R u1 Z1672 1) 37),Z2824,Z4142⟩,⟨(R u79 Z813 79),(R u37 Z1959 37),Z3211,(R u79 Z813 79)⟩,⟨(R u85 Z1107 85),Z2255,Z3690,(R u85 Z1107 85)⟩,⟨(R u91 Z1425 91),(R Z2482 u128 128),(R Z4041 u26 26),(R u91 Z1425 91)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1758,(R (R u120 (R Z2907 u116 116) 120) u128 128),Z4165⟩,⟨Z929,Z2011,Z3321,Z929⟩,⟨(R u85 Z1168 85),Z2329,Z3825,(R u85 Z1168 85)⟩,⟨Z1500,(R (R Z2567 u58 58) u178 178),Z4074,Z1500⟩⟩,⟨⟨(R u12 Z521 12),(R u100 Z1853 100),(R u121 Z2943 121),(R u12 Z521 12)⟩,⟨Z989,(R u120 Z2057 120),Z3517,Z989⟩,⟨Z1219,Z2382,Z3981,Z1219⟩,⟨Z1557,(R (R Z2642 u116 116) u123 123),Z4093,Z1557⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2776 u56 56),Z4128⟩,⟨Z777,(R u101 (R Z1904 u69 69) 101),(R u121 Z3150 121),Z777⟩,⟨(R u85 Z1066 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3641,(R u85 Z1066 85)⟩,⟨(R (R Z1340 u74 74) u122 122),(R u79 Z2424 79),Z4025,(R (R Z1340 u74 74) u122 122)⟩⟩,⟨⟨(R u65 Z130 65),(R u101 (R u65 Z1698 65) 101),(R u120 Z2838 120),Z4147⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1970 37),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u21 (R u1 Z847 1) 21)⟩,⟨Z1129,(R u100 Z2263 100),Z3752,Z1129⟩,⟨(R Z1446 u76 76),(R Z2486 u128 128),(R Z4045 u26 26),(R Z1446 u76 76)⟩⟩,⟨⟨(R u79 Z346 79),(R Z1787 u36 36),(R (R u120 (R Z2911 u116 116) 120) u128 128),(R u79 Z346 79)⟩,⟨Z943,(R u100 Z2042 100),Z3327,Z943⟩,⟨Z1187,Z2343,Z3898,Z1187⟩,⟨(R u14 Z1514 14),(R (R Z2589 u116 116) u122 122),(R Z4081 u42 42),(R u14 Z1514 14)⟩⟩,⟨⟨(R u91 Z554 91),(R (R u100 Z1865 100) u116 116),(R (R (R (R Z3099 u116 116) u122 122) u123 123) u128 128),(R u91 Z554 91)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u121 Z2093 121),Z3524,(R (R Z1011 u28 28) u148 148)⟩,⟨(R u120 Z1224 120),Z2388,Z3990,(R u120 Z1224 120)⟩,⟨(R u79 Z1582 79),Z2649,Z4100,(R u79 Z1582 79)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1646,(R u120 Z2792 120),Z4133⟩,⟨(R u14 Z791 14),(R u37 Z1908 37),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u14 Z791 14)⟩,⟨(R u21 Z1078 21),(R Z2217 u123 123),Z3651,(R u21 Z1078 21)⟩,⟨(R (R u91 Z1389 91) u123 123),(R u79 Z2428 79),Z4031,(R (R u91 Z1389 91) u123 123)⟩⟩,⟨⟨(R u12 Z158 12),(R (R (R Z1734 u2 2) u36 36) u42 42),(R u120 Z2842 120),Z4152⟩,⟨(R (R Z904 u2 2) u26 26),(R Z1983 u167 167),(R (R Z3258 u123 123) u128 128),(R (R Z904 u2 2) u26 26)⟩,⟨(R u21 Z1140 21),(R u37 Z2281 37),Z3811,(R u21 Z1140 21)⟩,⟨(R u21 Z1458 21),(R u121 Z2516 121),Z4065,(R u21 Z1458 21)⟩⟩,⟨⟨Z403,(R u100 Z1798 100),(R u57 Z2926 57),Z403⟩,⟨(R u91 Z967 91),Z2046,Z3425,(R u91 Z967 91)⟩,⟨Z1199,Z2356,Z3904,Z1199⟩,⟨Z1530,Z2613,Z4085,Z1530⟩⟩,⟨⟨(R u91 Z558 91),(R u37 Z1874 37),(R (R (R Z3103 u116 116) u123 123) u128 128),(R u91 Z558 91)⟩,⟨Z1036,(R u121 Z2106 121),Z3550,Z1036⟩,⟨Z1235,(R Z2408 u15 15),Z4001,Z1235⟩,⟨(R u91 Z1586 91),(R u37 (R u21 Z2710 21) 37),(R Z4115 u42 42),(R u91 Z1586 91)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1657 u128 128),Z2797,Z4138⟩,⟨(R u12 Z796 12),(R u101 Z1933 101),(R (R Z3206 u122 122) u128 128),(R u12 Z796 12)⟩,⟨(R u21 Z1085 21),(R Z2222 u123 123),Z3666,(R u21 Z1085 21)⟩,⟨(R (R u91 Z1393 91) u123 123),Z2439,(R Z4036 u26 26),(R (R u91 Z1393 91) u123 123)⟩⟩,⟨⟨(R u100 Z180 100),(R u100 Z1753 100),(R u120 Z2888 120),Z4158⟩,⟨Z922,(R u101 Z1995 101),(R Z3263 u123 123),Z922⟩,⟨(R u85 Z1157 85),(R u101 Z2310 101),Z3820,(R u85 Z1157 85)⟩,⟨(R u85 Z1482 85),(R (R Z2562 u58 58) u178 178),Z4070,(R u85 Z1482 85)⟩⟩,⟨⟨(R u65 Z447 65),Z1808,(R u121 Z2939 121),(R u65 Z447 65)⟩,⟨(R u91 Z979 91),(R u120 Z2051 120),Z3500,(R u91 Z979 91)⟩,⟨(R u120 Z1215 120),Z2367,Z3913,(R u120 Z1215 120)⟩,⟨Z1541,(R (R Z2619 u59 59) u179 179),Z4089,Z1541⟩⟩,⟨⟨(R (R Z669 u69 69) u78 78),(R u101 Z1889 101),(R u57 Z3112 57),(R (R Z669 u69 69) u78 78)⟩,⟨(R Z1041 u116 116),(R Z2164 u122 122),Z3559,(R Z1041 u116 116)⟩,⟨(R u121 Z1271 121),Z2413,Z4013,(R u121 Z1271 121)⟩,⟨(R u91 (R u79 Z1591 79) 91),(R u101 (R u85 Z2736 85) 101),(R Z4119 u42 42),(R u91 (R u79 Z1591 79) 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u91 (R u79 Z1598 79) 91),Z2770,Z4125⟩,⟨(R u79 Z771 79),(R u101 Z1896 101),(R u121 Z3138 121),(R u79 Z771 79)⟩,⟨(R u85 Z1060 85),Z2170,Z3633,(R u85 Z1060 85)⟩,⟨(R (R Z1337 u74 74) u122 122),(R u79 Z2418 79),Z4021,(R (R Z1337 u74 74) u122 122)⟩⟩,⟨⟨(R u65 Z118 65),(R u37 (R u1 Z1677 1) 37),(R Z2829 u56 56),Z4143⟩,⟨Z823,(R u37 Z1960 37),Z3225,Z823⟩,⟨(R u85 Z1108 85),(R u100 Z2257 100),Z3691,(R u85 Z1108 85)⟩,⟨(R u91 Z1427 91),Z2483,(R Z4042 u26 26),(R u91 Z1427 91)⟩⟩,⟨⟨(R u79 Z331 79),Z1765,(R u120 (R Z2908 u116 116) 120),Z4166⟩,⟨(R Z932 u81 81),Z2020,Z3322,(R Z932 u81 81)⟩,⟨(R u85 Z1170 85),Z2332,Z3854,(R u85 Z1170 85)⟩,⟨(R u14 Z1503 14),Z2574,Z4076,(R u14 Z1503 14)⟩⟩,⟨⟨(R (R (R Z538 u9 9) u15 15) u27 27),(R u100 Z1855 100),(R u121 Z2944 121),(R (R (R Z538 u9 9) u15 15) u27 27)⟩,⟨Z990,Z2064,Z3519,Z990⟩,⟨(R u120 Z1221 120),Z2383,(R Z3983 u26 26),(R u120 Z1221 120)⟩,⟨Z1562,(R (R Z2644 u116 116) u123 123),Z4097,Z1562⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2777 u56 56),Z4130⟩,⟨(R u14 (R u12 Z788 12) 14),Z1905,Z3158,(R u14 (R u12 Z788 12) 14)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3644,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨(R u91 Z1372 91),Z2425,Z4026,(R u91 Z1372 91)⟩⟩,⟨⟨Z141,(R u101 (R u65 Z1703 65) 101),(R u120 Z2839 120),Z4148⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1971 37),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1130 21),(R u100 Z2266 100),Z3755,(R u21 Z1130 21)⟩,⟨Z1447,(R Z2487 u128 128),(R Z4047 u26 26),Z1447⟩⟩,⟨⟨(R Z375 u136 136),(R Z1788 u36 36),(R u57 Z2923 57),(R Z375 u136 136)⟩,⟨Z946,(R u120 (R u100 Z2043 100) 120),Z3328,Z946⟩,⟨Z1188,(R u14 Z2344 14),Z3900,Z1188⟩,⟨Z1515,(R (R Z2591 u116 116) u122 122),(R Z4082 u42 42),Z1515⟩⟩,⟨⟨(R u91 (R u79 Z555 79) 91),(R (R u100 Z1867 100) u116 116),(R (R (R (R Z3100 u116 116) u122 122) u123 123) u128 128),(R u91 (R u79 Z555 79) 91)⟩,⟨(R (R Z1013 u28 28) u148 148),(R u121 Z2096 121),Z3525,(R (R Z1013 u28 28) u148 148)⟩,⟨(R u120 Z1226 120),Z2390,(R Z3995 u42 42),(R u120 Z1226 120)⟩,⟨Z1583,Z2651,Z4101,Z1583⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z1654 u128 128),(R u120 Z2793 120),Z4134⟩,⟨(R u14 Z793 14),(R u37 Z1910 37),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u14 Z793 14)⟩,⟨(R u21 Z1080 21),(R Z2219 u123 123),Z3661,(R u21 Z1080 21)⟩,⟨(R (R u91 Z1390 91) u123 123),Z2429,Z4032,(R (R u91 Z1390 91) u123 123)⟩⟩,⟨⟨(R (R Z164 u2 2) u36 36),(R u100 Z1749 100),Z2849,Z4153⟩,⟨(R (R Z908 u2 2) u26 26),(R u101 Z1985 101),(R (R Z3259 u123 123) u128 128),(R (R Z908 u2 2) u26 26)⟩,⟨(R u21 Z1142 21),(R u37 Z2284 37),Z3816,(R u21 Z1142 21)⟩,⟨(R u85 Z1475 85),(R Z2537 u81 81),Z4066,(R u85 Z1475 85)⟩⟩,⟨⟨Z404,(R u100 Z1799 100),(R u57 Z2927 57),Z404⟩,⟨Z969,(R u120 Z2047 120),Z3427,Z969⟩,⟨(R Z1205 u56 56),Z2358,(R Z3907 u42 42),(R Z1205 u56 56)⟩,⟨Z1533,(R (R Z2615 u59 59) u179 179),Z4086,Z1533⟩⟩,⟨⟨(R u12 (R u10 Z566 10) 12),(R u37 Z1880 37),Z3105,(R u12 (R u10 Z566 10) 12)⟩,⟨(R Z1037 u116 116),(R u121 Z2109 121),Z3551,(R Z1037 u116 116)⟩,⟨(R (R (R Z1256 u9 9) u26 26) u27 27),Z2409,Z4003,(R (R (R Z1256 u9 9) u26 26) u27 27)⟩,⟨(R u79 Z1587 79),(R u37 (R u21 Z2716 21) 37),(R Z4116 u42 42),(R u79 Z1587 79)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1658 u128 128),Z2804,Z4139⟩,⟨Z797,(R u101 Z1936 101),(R (R Z3207 u122 122) u128 128),Z797⟩,⟨(R u85 Z1103 85),Z2250,Z3668,(R u85 Z1103 85)⟩,⟨(R u91 Z1421 91),(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z4037 u26 26),(R u91 Z1421 91)⟩⟩,⟨⟨(R u100 Z183 100),(R u100 Z1754 100),(R u120 Z2889 120),Z4159⟩,⟨Z923,(R u101 Z1996 101),Z3317,Z923⟩,⟨(R u85 Z1159 85),(R u101 Z2316 101),Z3821,(R u85 Z1159 85)⟩,⟨(R u85 Z1490 85),(R (R Z2563 u58 58) u178 178),Z4071,(R u85 Z1490 85)⟩⟩,⟨⟨(R u65 Z450 65),Z1811,(R u121 Z2940 121),(R u65 Z450 65)⟩,⟨(R u91 Z980 91),(R u120 (R u100 Z2054 100) 120),Z3501,(R u91 Z980 91)⟩,⟨Z1216,Z2369,Z3915,Z1216⟩,⟨Z1544,(R (R Z2620 u59 59) u179 179),Z4090,Z1544⟩⟩,⟨⟨(R u14 (R u10 Z689 10) 14),(R u101 Z1890 101),(R u57 Z3117 57),(R u14 (R u10 Z689 10) 14)⟩,⟨(R u21 Z1046 21),(R (R Z2166 u74 74) u122 122),Z3608,(R u21 Z1046 21)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2414,Z4015,(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u91 Z1592 91),(R u101 (R u85 Z2742 85) 101),(R Z4121 u42 42),(R u91 Z1592 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
