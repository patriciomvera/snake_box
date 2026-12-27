import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2752834 : Store4 := (node (node (node (node (node (lf 57349) (lf 15906250925) (lf 1810525) (lf 3408201)) (node (lf 918828892453707908) (lf 20804255794) (lf 13208364209366475784230) (lf 3482023)) (node (lf 1286173) (lf 55531042086981) (lf 2056403) (lf 16643981347)) (node (lf 125905692598437) (lf 13893165199) (lf 3326211) (lf 125905692598437))) (node (node (lf 2483101701) (lf 12819243183) (lf 121510330736797) (lf 3490133)) (node (lf 7674638256168252850316) (lf 12819325107) (lf 128108541542568) (lf 3375485)) (node (lf 6936696433977169445004) (lf 56630687883271) (lf 140754200363224) (lf 117659824472116)) (node (lf 88859811084653856798556166) (lf 14698602707) (lf 3473689) (lf 88859811084653856798556166))) (node (node (lf 2617368583) (lf 401449) (lf 1827023) (lf 3375457)) (node (lf 46732801122323) (lf 103916399665309) (lf 8389500973) (lf 9664552976)) (node (lf 12819030159) (lf 1679555) (lf 68726792364093) (lf 126458065109076)) (node (lf 101716168335497) (lf 990910679573217476) (lf 3522857) (lf 101716168335497))) (node (node (lf 2751537157) (lf 29140480991253) (lf 1603336999258325028) (lf 3424615)) (node (lf 117110136283269) (lf 4228358193) (lf 16040911023) (lf 11274616867)) (node (lf 1351843) (lf 14027432077) (lf 17248936127) (lf 15435915366)) (node (lf 1925293) (lf 999917878962176150) (lf 3473719) (lf 1925293)))) (node (node (node (lf 1204357) (lf 12684992653) (lf 6241820749) (lf 3539273)) (node (lf 13892722831) (lf 136901614280873) (lf 127008828350631) (lf 3391859)) (node (lf 88521223397525) (lf 117111747289221) (lf 1728691) (lf 98967321215016)) (node (lf 99517413499013) (lf 14027440332) (lf 3482023) (lf 99517413499013))) (node (node (lf 4630814725) (lf 16040452263) (lf 995415378645057692) (lf 3424599)) (node (lf 10109185075051814354963) (lf 4094124061) (lf 909419) (lf 3473789)) (node (lf 8117414155484147122316) (lf 127008023044231) (lf 2056315) (lf 15772057652)) (node (lf 783718705347707014) (lf 51132995510293) (lf 3522845) (lf 783718705347707014))) (node (node (lf 11208351879) (lf 1466419) (lf 2883678) (lf 3490145)) (node (lf 3556941829) (lf 139100905971885) (lf 110016824868412175078228012) (lf 10940022812)) (node (lf 855771900466610318) (lf 1794255) (lf 1711436585126035516) (lf 138552693194836)) (node (lf 8560081976655523119240) (lf 990910679573102740) (lf 3260715) (lf 8560081976655523119240))) (node (node (lf 92918464454791) (lf 1387137825643986964) (lf 130307497435301) (lf 3309933)) (node (lf 117657878806662) (lf 21475344432) (lf 202317522370608) (lf 1597603)) (node (lf 1351717) (lf 15906611405) (lf 140753462083774) (lf 16643981419)) (node (lf 1532067) (lf 136903762043093) (lf 3350935) (lf 1532067)))) (node (node (node (lf 1335431) (lf 1433647) (lf 6241755165) (lf 3260747)) (node (lf 1187857) (lf 1531963) (lf 1044962122311188646) (lf 3424633)) (node (lf 121506572230797) (lf 1026932878448541828) (lf 3080313) (lf 125355600674856)) (node (lf 8412490009117514285188) (lf 5839167571) (lf 3293453) (lf 8412490009117514285188))) (node (node (lf 13221601413) (lf 1450033) (lf 6376054863) (lf 3178845)) (node (lf 14161191059) (lf 4094074909) (lf 1958123) (lf 10939924496)) (node (lf 12819112091) (lf 22012280900) (lf 2072827) (lf 14362894422)) (node (lf 22542605918217) (lf 1531274456545656852) (lf 3326245) (lf 22542605918217))) (node (node (lf 13356032135) (lf 483379) (lf 13060772241828668530722) (lf 3375461)) (node (lf 46732801122309) (lf 1135011022429913260) (lf 139104127393965) (lf 116558702215196)) (node (lf 999903581619536014) (lf 1679437) (lf 141304224653501) (lf 15772336214)) (node (lf 385069) (lf 188022797295698) (lf 3391797) (lf 385069))) (node (node (lf 9887797121270329483268) (lf 103916265447573) (lf 1062975421309026468) (lf 3260783)) (node (lf 18790645768) (lf 1728707) (lf 1007715) (lf 14362632278)) (node (lf 55528894308389) (lf 7449731143) (lf 3162371) (lf 138555109113976)) (node (lf 3288703013) (lf 1794139) (lf 3473729) (lf 3288703013)))) (node (node (node (lf 873787397950718084) (lf 4228243495) (lf 139103053766869) (lf 3375445)) (node (lf 114910844559501) (lf 12819341499) (lf 128108608659625) (lf 3539321)) (node (lf 121508719763613) (lf 6912925767) (lf 141303956185305) (lf 136350717116456)) (node (lf 6912548903) (lf 5839151123) (lf 3277077) (lf 6912548903))) (node (node (lf 7231862348606289805445) (lf 3288703017) (lf 1827035) (lf 3244383)) (node (lf 1220629) (lf 8389107741) (lf 8389501029) (lf 116557896908816)) (node (lf 14966841505) (lf 22012264456) (lf 2056379) (lf 16644595832)) (node (lf 1333091880732491784) (lf 121510599237829) (lf 3375401) (lf 1333091880732491784))) (node (node (lf 73735) (lf 12550824083) (lf 55531981545509) (lf 3506533)) (node (lf 117110136283283) (lf 516155) (lf 7449927759) (lf 10469859356)) (node (lf 303139) (lf 12249124504285601103884) (lf 1139548160517701820) (lf 15301697636)) (node (lf 10994736881380318609442) (lf 122610110881991) (lf 3522869) (lf 10994736881380318609442))) (node (node (lf 112710479126669) (lf 828761849185206420) (lf 1612349146651181126) (lf 3375473)) (node (lf 14698127515) (lf 6778626117) (lf 811059) (lf 15436374118)) (node (lf 88255274378863047984037892) (lf 16040730831) (lf 3252619) (lf 88255274378863047984037892)) (node (lf 7315234853) (lf 14967087323) (lf 3178821) (lf 7315234853))))) (node (node (node (node (lf 155655) (lf 12684992677) (lf 6241869909) (lf 3424585)) (node (lf 9731956871) (lf 20804157478) (lf 131407277777095) (lf 3506545)) (node (lf 51131384569877) (lf 55531042021381) (lf 2056371) (lf 16644333688)) (node (lf 99517145063557) (lf 16040845519) (lf 3350935) (lf 99517145063557))) (node (node (lf 4630585349) (lf 16040468655) (lf 139103053717661) (lf 3539285)) (node (lf 7674638256168252850312) (lf 9224227824150620029082) (lf 136355080093864) (lf 3391869)) (node (lf 8117288054694580748428) (lf 127008023109831) (lf 140754200363192) (lf 125356405981236)) (node (lf 127005338443943) (lf 14430134419) (lf 3490073) (lf 127005338443943))) (node (node (lf 4765048839) (lf 401425) (lf 23623090268) (lf 3408225)) (node (lf 1946329093) (lf 139100906021045) (lf 68726792429645) (lf 136349106503696)) (node (lf 14966513807) (lf 1794253) (lf 1711436586065690716) (lf 14227955796)) (node (lf 101716168319113) (lf 990910679573217428) (lf 3162411) (lf 101716168319113))) (node (node (lf 139273) (lf 33538661720085) (lf 1603340847750348836) (lf 3457383)) (node (lf 954848892909928580) (lf 175926021685296) (lf 16040714415) (lf 11275624488)) (node (lf 1368227) (lf 14832738501) (lf 140754267521246) (lf 15772467302)) (node (lf 1433763) (lf 972895731106496662) (lf 3506487) (lf 1433763)))) (node (node (node (lf 1335429) (lf 15906349229) (lf 8389369941) (lf 3162443)) (node (lf 11745222791) (lf 12416614568) (lf 131407143297191) (lf 3252619)) (node (lf 86322065875085) (lf 125907840311429) (lf 137454121795762) (lf 13087604776)) (node (lf 125906229502117) (lf 14027440272) (lf 3514795) (lf 125906229502117))) (node (node (lf 9463472261) (lf 16040583343) (lf 1135028616763637916) (lf 3473751)) (node (lf 10134659219) (lf 8389107771) (lf 876643) (lf 3506557)) (node (lf 8117414157133615890572) (lf 963883583311200390) (lf 8389615707) (lf 136351522422836)) (node (lf 1035920284480454790) (lf 1531274456545771588) (lf 3178789) (lf 1035920284480454790))) (node (node (lf 13355835527) (lf 434227) (lf 2883676) (lf 3514795)) (node (lf 5704425477) (lf 139100905971869) (lf 139104127590605) (lf 92369446043676)) (node (lf 999887088542466190) (lf 1925327) (lf 141304224768221) (lf 125358687682646)) (node (lf 8560118005452542083208) (lf 1761367) (lf 3309867) (lf 8560118005452542083208))) (node (node (lf 92918464454789) (lf 1387141674136010772) (lf 1062977070778040516) (lf 3342701)) (node (lf 2293780) (lf 21475328048) (lf 202317522370608) (lf 14227767331)) (node (lf 29140078370853) (lf 15906480269) (lf 137454927200446) (lf 16644923512)) (node (lf 1925307) (lf 14564376788) (lf 3375425) (lf 1925307)))) (node (node (node (lf 1597575) (lf 3288719399) (lf 8389369885) (lf 3293515)) (node (lf 1225005488064806920) (lf 4228358203) (lf 1071984270166769830) (lf 3449251)) (node (lf 121508719730843) (lf 1630279) (lf 3080313) (lf 126455112319016)) (node (lf 1368103) (lf 6107603027) (lf 3326221) (lf 1368103))) (node (node (lf 11074183301) (lf 3288719401) (lf 1576312102422495310) (lf 3244381)) (node (lf 10403111059) (lf 8389107765) (lf 1925347) (lf 92368640737296)) (node (lf 14966595739) (lf 180324605132808) (lf 16980599003) (lf 15302418532)) (node (lf 1333091880732508196) (lf 119311307530437) (lf 3211559) (lf 1333091880732508196))) (node (node (lf 7305658333200028598407) (lf 417811) (lf 15504023779) (lf 3391845)) (node (lf 83418980840616371454885892) (lf 1135011022429913244) (lf 1067481769849749676) (lf 117658213859356)) (node (lf 999903581216882830) (lf 6241755205) (lf 1153060609606910172) (lf 136353804124246)) (node (lf 483373) (lf 188022327492678) (lf 3424565) (lf 483373))) (node (node (lf 86321394720901) (lf 101716973625493) (lf 1062977070777794724) (lf 3285391)) (node (lf 1270064576834273307) (lf 1859779) (lf 1007699) (lf 15301640227)) (node (lf 55528894341157) (lf 7449862223) (lf 3187075) (lf 55528894341157)) (node (lf 4094042157) (lf 6376104027) (lf 3506497) (lf 4094042157)))) (node (node (node (lf 1089541) (lf 7449468967) (lf 121510733455517) (lf 3391829)) (node (lf 6493974569610265067656) (lf 12685107379) (lf 136904835915945) (lf 3187075)) (node (lf 103914386137229) (lf 5839052807) (lf 141303956185273) (lf 138549740404776)) (node (lf 3154436103) (lf 14430150867) (lf 3375385) (lf 3154436103))) (node (node (lf 1105927) (lf 3288703017) (lf 14967038159) (lf 3277151)) (node (lf 1946329107) (lf 68723570810925) (lf 7315693645) (lf 117657408552976)) (node (lf 10403111055) (lf 647245) (lf 16846119099) (lf 16913031292)) (node (lf 97318121824421) (lf 121510599237781) (lf 3424553) (lf 97318121824421))) (node (node (lf 2751537159) (lf 837768498751226002) (lf 59930162274341) (lf 3539301)) (node (lf 99516339626117) (lf 516143) (lf 7449927727) (lf 15771861020)) (node (lf 319523) (lf 14027432133) (lf 1153060608667254972) (lf 15772450916)) (node (lf 1433773) (lf 119311441649815) (lf 3359031) (lf 1433773))) (node (node (lf 95118293049477) (lf 846776247694688404) (lf 1612349146651181094) (lf 3408241)) (node (lf 102814874558611) (lf 6778691653) (lf 679987) (lf 1925155)) (node (lf 88255274414894044026257412) (lf 14027448463) (lf 3260675) (lf 88255274414894044026257412)) (node (lf 7315365933) (lf 16846135515) (lf 3227973) (lf 7315365933))))) (node (node (node (node (lf 1161947396767268868) (lf 11611185293) (lf 8389369947) (lf 3457353)) (node (lf 113809185431687) (lf 20804255782) (lf 128108608413863) (lf 3539313)) (node (lf 10478020865789331144716) (lf 11953940565911115702276) (lf 1859795) (lf 16912449571)) (node (lf 125906229469349) (lf 16040714383) (lf 3416479) (lf 125906229469349))) (node (node (lf 2483200005) (lf 12819226791) (lf 139103053652125) (lf 3359063)) (node (lf 7674638256168252833928) (lf 1548349) (lf 1925227) (lf 3416479)) (node (lf 8117414157133615939732) (lf 118211393151111) (lf 140754200232120) (lf 126455917625396)) (node (lf 127004935774343) (lf 14698569875) (lf 3522841) (lf 127004935774343))) (node (node (lf 11208302727) (lf 97318524493969) (lf 23623090268) (lf 3440993)) (node (lf 3557007381) (lf 139100906021021) (lf 68726792429613) (lf 138548129792016)) (node (lf 14966841495) (lf 1925325) (lf 1711436586065690684) (lf 15772319828)) (node (lf 6789194545579406164104) (lf 972894631594852500) (lf 3195179) (lf 6789194545579406164104))) (node (node (lf 2751602697) (lf 1387141674136125476) (lf 130307766132933) (lf 3506535)) (node (lf 14429642899) (lf 21475344444) (lf 1076488969238724782) (lf 12080021539)) (node (lf 1466531) (lf 15906480325) (lf 140754267521214) (lf 136354877866086)) (node (lf 1532079) (lf 999917878962077846) (lf 3522871) (lf 1532079)))) (node (node (node (lf 1597573) (lf 15906218125) (lf 6241820701) (lf 3195211)) (node (lf 13892706439) (lf 16644513972) (lf 1071984270166999238) (lf 3375481)) (node (lf 103914386186389) (lf 125908377182341) (lf 2039929) (lf 116559507521576)) (node (lf 125906229436549) (lf 14027423888) (lf 3547567) (lf 125906229436549))) (node (node (lf 11074084997) (lf 16040452239) (lf 1826911) (lf 3490135)) (node (lf 10403094675) (lf 68723570860085) (lf 1007723) (lf 3539325)) (node (lf 10805797015) (lf 1035941177349128326) (lf 8389615675) (lf 138550545711156)) (node (lf 1035923583015338118) (lf 1531274456545771540) (lf 3227941) (lf 1035923583015338118))) (node (node (lf 11208417415) (lf 3959857203) (lf 1859683) (lf 3539297)) (node (lf 5704687637) (lf 139100905906333) (lf 139104127590573) (lf 98966515908636)) (node (lf 999903581619568790) (lf 1794243) (lf 139105067180221) (lf 126458199326806)) (node (lf 8560118009301034123400) (lf 52232641470535) (lf 3326251) (lf 8560118009301034123400))) (node (node (lf 92368171745412) (lf 101716973740197) (lf 1062977070778040484) (lf 3211631)) (node (lf 18790645768) (lf 1614019) (lf 24696963120) (lf 14228414548)) (node (lf 55528357437477) (lf 1695823) (lf 17249050873) (lf 16912449643)) (node (lf 1053944579064430754) (lf 16644776150) (lf 3408193) (lf 1053944579064430754)))) (node (node (node (lf 1335443) (lf 4228259887) (lf 68725718556701) (lf 3342667)) (node (lf 97316511015053) (lf 4094124083) (lf 1071983720075411622) (lf 3473785)) (node (lf 103914654638229) (lf 5839118407) (lf 3080313) (lf 11275165736)) (node (lf 3154452519) (lf 5704933395) (lf 3457297) (lf 3154452519))) (node (node (lf 13221666949) (lf 3288719377) (lf 14967070935) (lf 3277149)) (node (lf 12013723795) (lf 4094009373) (lf 2056427) (lf 98965710602256)) (node (lf 10805764239) (lf 180324605132808) (lf 16980598971) (lf 15436636262)) (node (lf 1333088032240467976) (lf 121510330785989) (lf 3227943) (lf 1333088032240467976))) (node (node (lf 1122313) (lf 12550840499) (lf 8634112179769926238370) (lf 3424613)) (node (lf 99516339626131) (lf 1135011022429847708) (lf 1135037413930401964) (lf 125354795368476)) (node (lf 10805813393) (lf 7315497029) (lf 1153060609606910140) (lf 138552827412566)) (node (lf 876589) (lf 188022797295686) (lf 3473717) (lf 876589))) (node (node (lf 95117487743109) (lf 846777897163571364) (lf 1892455) (lf 3309935)) (node (lf 10537361555) (lf 1613893) (lf 1007667) (lf 15302156388)) (node (lf 55528894275589) (lf 14027448519) (lf 3195139) (lf 55528894275589)) (node (lf 7315267629) (lf 6376087635) (lf 3522881) (lf 7315267629)))) (node (node (node (lf 872488965) (lf 7449600047) (lf 139103053766813) (lf 3424597)) (node (lf 7674566190327676371080) (lf 12685107355) (lf 136904835899561) (lf 3219847)) (node (lf 121508719730837) (lf 6912794631) (lf 141303956054201) (lf 13087703092)) (node (lf 6912598055) (lf 14698586323) (lf 3408153) (lf 6912598055))) (node (node (lf 2617319431) (lf 3288702993) (lf 14967038159) (lf 3293535)) (node (lf 3556941843) (lf 68723570810909) (lf 7315693613) (lf 125353990062096)) (node (lf 12819062935) (lf 1486246157188972620) (lf 2072701) (lf 117661971955796)) (node (lf 101716168335525) (lf 119311307415701) (lf 3457321) (lf 101716168335525))) (node (node (lf 2751537157) (lf 1482805) (lf 1603340847750594628) (lf 3359079)) (node (lf 117108525670533) (lf 1564859) (lf 13503516619794991923246) (lf 136349911810076)) (node (lf 417827) (lf 14832771277) (lf 17249034479) (lf 136354743648356)) (node (lf 1417379) (lf 118211661586583) (lf 3408183) (lf 1417379))) (node (node (lf 112711552835717) (lf 846777897163456660) (lf 1612345298024710182) (lf 3441009)) (node (lf 120407060603027) (lf 5704818693) (lf 1666398938913718322) (lf 1335403)) (node (lf 99517413531813) (lf 14966972615) (lf 3293443) (lf 99517413531813)) (node (lf 11879686309) (lf 16846151899) (lf 3293509) (lf 11879686309))))) (node (node (node (node (lf 1106053) (lf 15906218149) (lf 6241869853) (lf 3490121)) (node (lf 11745239183) (lf 170428463464486) (lf 131407143526599) (lf 3359091)) (node (lf 10478164998020038606860) (lf 125908377247941) (lf 1859763) (lf 16912769148)) (node (lf 125905424130181) (lf 8781650092566125265038) (lf 3449251) (lf 125905424130181))) (node (node (lf 4630683653) (lf 11745419407) (lf 1135028616763703500) (lf 3408215)) (node (lf 1204243) (lf 4094124085) (lf 893035) (lf 3441021)) (node (lf 8117414157133615939724) (lf 127007486173319) (lf 136904768684216) (lf 12080472116)) (node (lf 127005338427527) (lf 1744981) (lf 3293467) (lf 127005338427527))) (node (node (lf 13355786375) (lf 97318390276241) (lf 23623090268) (lf 3473761)) (node (lf 5704491029) (lf 103915996946589) (lf 68726792233005) (lf 10469269532)) (node (lf 14966841487) (lf 1695939) (lf 1711436586065559612) (lf 136353669906516)) (node (lf 8560118009301034123428) (lf 990909030104334484) (lf 3244331) (lf 8560118009301034123428))) (node (node (lf 335881) (lf 1387141674136125460) (lf 128108474179749) (lf 3539303)) (node (lf 14429642887) (lf 175926021685296) (lf 24696963180) (lf 12080930868)) (node (lf 1859747) (lf 13758931085) (lf 140754267390142) (lf 138553901154406)) (node (lf 1925295) (lf 999917328870719638) (lf 3277117) (lf 1925295)))) (node (node (node (lf 1204359) (lf 8707709976289488437388) (lf 8389369933) (lf 3244363)) (node (lf 13892968591) (lf 16644513960) (lf 1071984270166999206) (lf 3408249)) (node (lf 103914386186381) (lf 954875284410613892) (lf 3080313) (lf 117659019165736)) (node (lf 6641602578041397330052) (lf 1728595) (lf 3383707) (lf 6641602578041397330052))) (node (node (lf 13221568645) (lf 8781505959783715618958) (lf 6376087639) (lf 3539287)) (node (lf 12013707411) (lf 4094074925) (lf 1941739) (lf 3383707)) (node (lf 10805797007) (lf 4765294601) (lf 13946297033705294348346) (lf 14228676692)) (node (lf 1384489) (lf 1531270608053633044) (lf 3309861) (lf 1384489))) (node (node (lf 13355901063) (lf 3557187603) (lf 6913040483) (lf 3309923)) (node (lf 46732801187861) (lf 851282596235411612) (lf 130307497500845) (lf 13087506460)) (node (lf 999903581619568782) (lf 1053962173398220994) (lf 141304224653533) (lf 14362173526)) (node (lf 8560118009301034107016) (lf 1540282755446358086) (lf 3375413) (lf 8560118009301034107016))) (node (node (lf 9887652997286160605188) (lf 101716973740181) (lf 1044961022799544484) (lf 3244399)) (node (lf 2293768) (lf 1630403) (lf 24696946736) (lf 14362001443)) (node (lf 29139809902597) (lf 6375989319) (lf 17249042680) (lf 16913358972)) (node (lf 1417261) (lf 16644776148) (lf 3440961) (lf 1417261)))) (node (node (node (lf 1597587) (lf 7449485359) (lf 105181121517887267174711324) (lf 3457357)) (node (lf 114908697043081) (lf 4228341787) (lf 136904835916005) (lf 3506553)) (node (lf 121506840682645) (lf 6912860231) (lf 3080313) (lf 15771959336)) (node (lf 2751782919) (lf 6107619411) (lf 3358995) (lf 2751782919))) (node (node (lf 13221798021) (lf 401455) (lf 14967070935) (lf 3211615)) (node (lf 7748434236364146507923) (lf 8389107757) (lf 1941613) (lf 13087408144)) (node (lf 12819112087) (lf 22012280840) (lf 2056411) (lf 1597547)) (node (lf 1333091880732508168) (lf 117112149942421) (lf 3309863) (lf 1333091880732508168))) (node (node (lf 2751537159) (lf 12148170899) (lf 1876069) (lf 3457381)) (node (lf 117108525670547) (lf 1564735) (lf 1957999) (lf 126454307012636)) (node (lf 10805805200) (lf 7315628109) (lf 1153060609606779068) (lf 126459138850916)) (node (lf 876603) (lf 119311441748167) (lf 3506485) (lf 876603))) (node (node (lf 95118293082253) (lf 846777897163571348) (lf 61029808136231) (lf 3342703)) (node (lf 12550643867) (lf 5704884293) (lf 811091) (lf 15435874339)) (node (lf 88253503491431971867082756) (lf 14966989007) (lf 3227907) (lf 88253503491431971867082756)) (node (lf 4094009381) (lf 6376087579) (lf 3547567) (lf 4094009381)))) (node (node (node (lf 1409359877) (lf 11879702695) (lf 139103053717709) (lf 3473749)) (node (lf 7674638247921714299016) (lf 16845873339) (lf 136355080093924) (lf 3309947)) (node (lf 121508719730829) (lf 56630687948871) (lf 136904835801273) (lf 116560312827956)) (node (lf 6912532487) (lf 14295916691) (lf 3424537) (lf 6912532487))) (node (node (lf 4764803079) (lf 401453) (lf 1827031) (lf 3318163)) (node (lf 5704425491) (lf 95509714816837451367415836) (lf 8389501005) (lf 126453501706256)) (node (lf 14966841499) (lf 1695949) (lf 68727732019293) (lf 125358553464916)) (node (lf 101716705222823) (lf 121510330671253) (lf 3506473) (lf 101716705222823))) (node (node (lf 73733) (lf 33538661834789) (lf 1603340847750594596) (lf 3408231)) (node (lf 117110136348821) (lf 1564847) (lf 16040911055) (lf 138548935098396)) (node (lf 811043) (lf 15906513101) (lf 17248936159) (lf 138553766936676)) (node (lf 1532077) (lf 999917878962176198) (lf 3424567) (lf 1532077))) (node (node (lf 112711552966797) (lf 170428463464486) (lf 1612349146650951718) (lf 3457393)) (node (lf 14698373275) (lf 6778560517) (lf 2056419) (lf 1925283)) (node (lf 95119098552453) (lf 16040714439) (lf 3318163) (lf 95119098552453)) (node (lf 12685025453) (lf 9224371956933029675162) (lf 3375433) (lf 12685025453))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf3a297c4ad0a5d 0x10c41e747738632 0x108c36e4775863e 0x1dde15282b10ab2) (w 0x1de62cf86930c89 0x36c0c482c704f9 0x36c0c1827c8313 0x1df61c883d08ef7)) (q (w 0x19ec3bfc6a50ca5 0x163c31283d48f03 0x1e1607787838b36 0x1e1e12580cd04cd) (w 0x18923c4c43b07bd 0x1e362ff878b8d5e 0x166c3c7c6af0bb5 0x92c07582810f23))) (q (q (w 0x1a8a3cac0cd0f27 0x1e6632187978d4a 0x123cdc4450a86 0x134a3cec05700ba) (w 0xd9413d818502fa 0x158a3cfc509076e 0x1e2c2cd47a18a02 0x1e9627d83d08f47)) (q (w 0xf0c01a80d70031 0x92c14047a78782 0x1eae29885528f53 0x4823d6c3910759) (w 0x19ea3d7c0f501aa 0x1ec627385430f2e 0xac43d9c0c504cd 0x6b23dbc4fb0f6b)))) (q (q (q (w 0x15b43d547b9844a 0x1ef6395872d0f77 0x18623dfc44f08f1 0x17b230cc6250d5e) (w 0x1a7430647c18d4a 0x1f1629885568f87 0x13f23e3c6af0c81 0x1482343c58f0d0e)) (q (w 0x1a4c2e947c98ada 0x1f3634e85c48f97 0x1c7c1cd843f07c1 0x1a0431547cf8e42) (w 0x1e3c2e747d18cc6 0x1f56352861a8fa7 0x1f1c31247d78c86 0x1f6632586488f8f))) (q (q (w 0x1f7622487db8be6 0x1f042e842e785ce 0x1f8629885548fbf 0x5f40c2875b03d9) (w 0x1e3c2f547e382c2 0x1f9e0be81ec8fcb 0x9a23f4c5db04fd 0x12dc2ac47eb8496)) (q (w 0x1abc33c47ed8802 0x162c34b47ef8cba 0x11223f8c6490a26 0x18fc30947f38c82) (w 0x1fd60ec833d0b96 0x3643fbc25704ed 0x1fee06c80188ff3 0x17323fec2a50aad))))) (q (q (q (q (w 0x1a3a2e6c1d90b06 0x144c3ffc5d10d4a 0x112a401c7eb1003 0xb2c2ab48058c86) (w 0x202616b82e8900f 0xd3a405c4230785 0xba2406c41b0842 0x7b2407c4490fb6)) (q (w 0x1a942e8481183fa 0x1c0c39c80189027 0x205632585d68e73 0x205e1d782690c42) (w 0x206632b86810c3d 0x112a40dc461075e 0x207e1d8881d8fae 0x148a410c64b0c41))) (q (q (w 0xa2429148238ada 0x209e3498690904b 0x20ae28888298bde 0x1abc32e482d85d2) (w 0x20be29983fe8cbb 0x762418c4fb075d 0x7bc2bf85cb8b96 0xfe41b1834e8aff)) (q (w 0xe9407e83fe9067 0xe963f282e481fb 0x1f962c785db0505 0x1f2e13387cb0d4d) (w 0x31420982bd0a8e 0x203640687a6906b 0x1fea41bc6930d4d 0x12e42a447fb81c2)))) (q (q (q (w 0x20ee3ef82669073 0x1d2a41ec24105d5 0x8c4175483f88da 0xc241fd842a9083) (w 0x210e1e283c3101a 0x20ce1e288330785 0xa12422c46d0e7d 0xba42f5858f0bb6)) (q (w 0x1f063e086a2908f 0x17ba424c54905ca 0xbac425c5bb0d26 0xd9426a484d8366) (w 0xcac1cd880c909f 0x2036028816305de 0x18a2428c2f50661 0x1a4c30146298d26))) (q (q (w 0x158a42ac64510a7 0x1a4c2ef48578a62 0x216634585768bbf 0x135242dc0050b8e) (w 0x2176235846f040e 0x13541008207039d 0x3ee07d812890bf 0x16ea430c2c903d9)) (q (w 0x218e33e85bb8d26 0x2182432c401078d 0x216430742c38586 0x151a42cc33d000a) (w 0x219e22588618f32 0x21723f3c7e704f1 0x92c1324869861a 0x21b6278845e90d7)))))) (q (q (q (q (q (w 0x1fa62ff858f0fd1 0x21be07c841d07fd 0x11b2438c25503d9 0x92c13f48738996) (w 0xb1416681ec90eb 0x16062c18580858b 0x73c2378201109d 0x160e144818508da)) (q (w 0x77c12d85370a15 0xe84187800909aa 0x213e2c1834f10ba 0x21de12c85390a15) (w 0x21e61d584fb04fd 0x194c1d584f708b9 0x11aa43dc5850c36 0x111243ec3ab05ea))) (q (q (w 0x192c316487f8c86 0x1fda441c5e31103 0x1dec00c87f781aa 0x221e0b881b2910b) (w 0x18942c786410889 0x142a445c3cf1113 0x33c1d6488d8a66 0xfac290488f881a)) (q (w 0x1e663cc844a9123 0x1f6c17248938a86 0xacc13347db888a 0x225e1c883ce912b) (w 0x121429083d907d5 0x1f7c1724899874e 0xacc44dc2670fbf 0x11b439180cd0496)))) (q (q (q (w 0x1e642a184b70972 0x6a414481bd0816 0x14a416b82250a46 0x58c44c85630ad2) (w 0x1224245848500a2 0x11ac15987229133 0x150c2a384b70972 0x21864308444913b)) (q (w 0x148244fc3d90ac5 0x1482450c56907b2 0x12e442248a387d2 0x14a43518545096e) (w 0x10fc2f685630b0a 0x228c38f82b305ca 0x8940d48289037a 0x58c29188a105ae))) (q (q (w 0x12e441f48a580a2 0x16143518545096e 0x1c8415982e50bda 0x8940d48289037a) (w 0x158c2b4852905ae 0x2294291832b06fa 0x20fe028816305de 0x17ac2c785db10e9)) (q (w 0x229e15988a585ca 0x1b34454c077013d 0xb9403182b90d6a 0x163c2cd85eb01de) (w 0x70445382850bb6 0x7b40d48289037e 0x15a429c82d7044a 0xe041ba837d0ac6))))) (q (q (q (q (w 0x58c177832b0696 0x20fc1e580510326 0x554051483f8a46 0x122c244883e9157) (w 0x6fc0d4483f890a 0x14e40f641bf843e 0x20fe44c883e915b 0xbac44cc7c10a89)) (q (w 0x9040db48af8566 0xcdc303858b0b7e 0x1c3c459c0671163 0x22de4418282916b) (w 0xacc45cc4c10a89 0x22f632586069177 0x16342d245bf8b7e 0x64c18988b0917f))) (q (q (w 0x10dc1f048b180ce 0x90425c88ae9183 0x231603383369187 0xeaa463c2fb0761) (w 0x31c36648c985f6 0x151c27983ac9197 0x161c2c586a70c42 0x1e1c2e9c5d30bae)) (q (w 0x33420586218566 0x15e42bb8004919b 0x161c30e83ac919f 0x151c13386a709f6) (w 0x11ac3a548d18ba6 0x2342469c4b70972 0x22cc38848d18566 0x235e03380f091ab)))) (q (q (q (w 0x13dc46cc4b908b9 0x161430d86530756 0x236e07b814c8ca7 0x161c2ed861d10f1) (w 0x187635086a70b1e 0x1c8a43cc0670669 0x33446848dd85f6 0x161c301833091a3)) (q (w 0x170246fc44b0c8a 0x16342f245c18b1a 0x112c42a83328bcb 0x238e12b801891c3) (w 0x7b2472c2770ef6 0x3343f548e78346 0x17662c685d891d3 0xc3a42dc85b03b1))) (q (q (w 0x11b4237802f06ca 0x112a475c1850b06 0x18c47048ed90aa 0x87c04f88b30d66) (w 0x142c29c81ed044e 0x95c1a2835b06ce 0x64187806d0746 0xbd401b81850316)) (q (w 0xc4c177846b08da 0x2386028819302c6 0x95c28585291125 0xbbc0c680190746) (w 0x224e25b805102c6 0xd940d481db09a9 0x12bc475889308de 0x1440b182ef11c2))))))) (q (q (q (q (q (q (w 0x174c13348938a7a 0x234415980cd09ea 0x174e20588b30e12 0xeb417a84f31139) (w 0x1614351861b103e 0x2276205844b0c86 0x7b400c82a501f5 0x61c1b4836b0a92)) (q (w 0x11bc42e84b7040e 0xa0a07dc53d08d6 0xbd41d588d189f6 0x2e406386cd01f6) (w 0x176c30d86a3113a 0x1904321858f0b0a 0xbbc46687290896 0x174c205805102c6))) (q (q (w 0x174c0d183130326 0x12140c983131126 0x3ee20583a70912 0x15e42e9c5c703b1) (w 0x1413f857705b6 0x1bcc17e819300b2 0xaac07882fb0eb2 0xe542a1854703f6)) (q (w 0x167c1d684f309f6 0x161c2ed861b0d46 0x190c322858f0b0a 0x102c40f844b0c82) (w 0x224e16b856a8b0f 0xcf244ec4f108b9 0x3ec2c3460f8c1e 0xb1c16081ec8b0f)))) (q (q (q (w 0xa24472c8e511c3 0x9dc0c188e291d7 0x1f042a448e384fa 0xb5c25c88488f83) (w 0x1522424c75b0ad6 0xbec16b84b90c3a 0x212447086d50ad6 0x1f9a30ec2a50816)) (q (w 0x1f9e25a8503053e 0x149c1ec88e30c3a 0x58c17781a30512 0x122c24280510326) (w 0x212629488668c3b 0x1a8c1d584f30a8d 0x19fa477c5850c36 0x23c6323867f8d02))) (q (q (w 0x15aa479c44b09de 0xcda47ac2d7085a 0x23e603388f791da 0x1c4447dc2fb11bd) (w 0xc4c30e840b11f2 0x237a30ec0c70172 0x23342c3861d11ba 0x3ee189840b01f6)) (q (w 0x1d7a2c3c2fb0661 0x23e647d861d8ada 0x227e298889f0a41 0xc4c44f88fb0ebd) (w 0xffa47cc31311f2 0x14dc21c88fd81f2 0x92c3f4858691ff 0x1d7c0d488250e5a))))) (q (q (q (q (w 0x228444f82d7044a 0x1440c981630626 0x1c6a3f4c48b090a 0x334033872d0512) (w 0x16242d080eb01de 0x15407848a18c0a 0x334472872c9203 0x1c6c0d180eb0172)) (q (w 0xbbc3b786df1142 0x16242d0805102c6 0x64c45985870c0a 0x1fa430e856d0626) (w 0x122c24288f9081a 0x11bc1b2884e8b13 0x58c0de81c108da 0xc3c017884e8c3b))) (q (q (w 0x1fa6236846f06ca 0x60400c887703d9 0x149c1eb87e9030e 0x1c6c0d1861d8c3a) (w 0xc4c177876f1166 0x1214028819302c6 0x207a3f4c3230912 0x15b43f4484f881a)) (q (w 0x167243bc3a70b12 0x227a450c5d10d4a 0x12142c487e910ee 0x18022c4c3a70916) (w 0x90444347e98efe 0x221e0aa80a490ef 0x17d4277858d0d09 0xb6016806c8b1b)))) (q (q (q (w 0x1622472c20304ed 0x33413440fb81f6 0x181634086048b13 0x33446548f98b42) (w 0x240e47c80f09197 0xa8a482c5ef05d1 0x18c35942a381ee 0x240c19b490780ce)) (q (w 0x112a484c0671207 0x2436078890b8ef2 0x243e2bc85770f39 0x3ba488c4cd08d9) (w 0x1672489c2850f22 0x10241d549158faa 0x15cc2b88004922f 0x15ce14488848ae3))) (q (q (w 0x18942c7859b01dd 0x1c6a48cc3d3110b 0x23840d182eb0482 0x31c13b86df054a) (w 0x1dbc0b180eb0172 0xa24033871a9237 0x178c14182491236 0x163c2c5859b0bd6)) (q (w 0xc4c1e986250c5a 0x149a316c3910326 0x18b448c491b87d6 0x3ec3aa83910626) (w 0x246634085bc8c5b 0x1e8c1e9491d8b42 0x24861c8891f81d6 0x18b439680cd0626)))))) (q (q (q (q (q (w 0xf4a316c0fb0eaa 0x248e12588b7916e 0x112a492c5d90b11 0x24a62c789278c82) (w 0x102c1e9892b8c4a 0x12d4456492d8722 0x24be4598708915b 0x3aa496c3131259)) (q (w 0x24ce1d68931922a 0x121449ac2891235 0x24b44668721074e 0x234a49bc0fb0c5a) (w 0x1a8c1d8854305ea 0x3ac2ce85850c36 0x10b443f48d38816 0xeb430d856b0b0a))) (q (q (w 0x102c46984f30a52 0x58c49b81a9044a 0x1224245848500a2 0x234e07d862d125a) (w 0x23ae0b188eb0351 0x1d2c25b84f310f9 0x186c41c85490a8e 0x242c077461b8d46)) (q (w 0x15e42bb879d1073 0xadc15581d90b8e 0x1d3c377840b0c36 0x15dc3ce80ee8c37) (w 0xaac0ec85c70af2 0x16742f6883d056e 0x68c387861b0b0a 0x31c36988eb0422)))) (q (q (q (w 0x1c8446980b9017e 0x1bbc3a78751119a 0x121402882ef125a 0x15de31680fb0912) (w 0x17bc2bcc6930b3d 0xba42e3c0eb0b3f 0x18b605c80ea8c37 0x15922bbc56d0aed)) (q (w 0x58c0df479d8a62 0x21f616b8284837f 0x3ec24285771121 0xbbc19540fb874e) (w 0x2246459870c8aef 0x3c4469c8a104d1 0x24de02f80f0925b 0xdf442b49398192))) (q (q (w 0xfaa49dc2ef0656 0x1214290848b113e 0x227c1f4893a913f 0x1214290848b00a2) (w 0x24ee1258282913f 0xf0a44fc56d113d 0x112c49ec0b90802 0x24fe2cd864101d6)) (q (w 0x250603b81550255 0x95c1e3802f0031 0x7fc13c81cf0a12 0x250e3fd88e302fa) (w 0x142c0c1839f0031 0x250c43887fb04f2 0xd241a588eb0856 0x1f9c1f4832b067e))))) (q (q (q (q (w 0x68c14488e30a4e 0x1443fd8489090a 0x6a23f3c2ef02c6 0x238e028887182c6) (w 0x3bc03188ab0d65 0x1894455c58f0b36 0xa0c45585da91d7 0xb5447583d309f6)) (q (w 0x1fec1898279005a 0x140c2b548ab85de 0xdd41c088ab1287 0x1c3c177832b06fa) (w 0x22ac4a182769157 0x76c0f28225043e 0xfa4195837d11c6 0x122c24281930a4e))) (q (q (w 0xbbc0b180510ff6 0xf4a10fc89f0fce 0x23ac2ed88ab91a2 0x24fc215802d0b1e) (w 0x140428183c304f6 0xd241ba837d0ad6 0xbbc387832b067e 0xfec2b5402d8626)) (q (w 0xf0c1e28363069e 0xbbc191839b1066 0x53a419c7170916 0x14041e181190226) (w 0xb41be82d50ad6 0x89c11288330656 0x6a40df81db03ca 0x1c6c41f821f0a3a)))) (q (q (q (w 0x1443fd848b0326 0x227c3f382ef02c6 0x87e186846e805b 0x89e2ed86251155) (w 0xb2312c06701dd 0x167c077402d9162 0x1fee03387e785d6 0x162e2c586490895)) (q (w 0x24a411348338be6 0xf64424856a91a3 0xb9416b88d10e7a 0x1c3414485271066) (w 0xc4c20982b91162 0x1d2424584850326 0x212644f80fb005a 0x58c0d188e10ae5))) (q (q (w 0xbbc42486d11122 0x1d1402881930626 0x2112016c0fb005a 0x99425b84b902d2) (w 0xacc2e786a10a8a 0x248c27982270b1e 0x1d24016871f0496 0x64c2428489113e)) (q (w 0x15122b9c0fb0626 0x32407848458566 0x22460b881b49093 0x1440b182ef0c39) (w 0xb5c452461d8e8a 0x2296294843f0ad6 0x10cc0ec87cd0c6d 0x139c16c83f306e6)))))))) (q (q (q (q (q (q (q (w 0x19ec17284490896 0x1a8c2c285ed0c86 0x22bc2a2823f046e 0x1d0c37582b3114a) (w 0x187439f84b90e7a 0xc8c458870d0346 0x1d2438f85730e7a 0x122424584850326)) (q (w 0x15ce016889f01f6 0x15da30ec0f50249 0x1dc05047cd80a2 0x99c27a8546914b) (w 0x16162c285d10d46 0x1a8e3e683e91019 0x2406b83110789 0x142c0de825b08da))) (q (q (w 0xcac1f4839b0a4e 0x6a4028816305de 0x7ac1a284af096a 0x1440b186a303ce) (w 0x23523e6c489090a 0x12dc0e7846d0972 0x151402a81690462 0x1a84077826505d6)) (q (w 0x163c2cd85cf0bd6 0x2036159824b044e 0x68c309857f1159 0x1bbc3a788b5067a) (w 0x10143d3851d101a 0x14a44338401081e 0xb6c16c856b0a02 0xc4c17788a705ae)))) (q (q (q (w 0x1214028819302c6 0xacc2b984890916 0x1f341be832306da 0x24fa2bfc573005a) (w 0x89c406858f0a3a 0x1b4c491838f09e6 0x12140c983130646 0xcaa3d3c5730912)) (q (w 0x24fa3e6c2ef0796 0xda41e0480d8736 0xb4c03e8309041e 0x14e44568019069e) (w 0xf842b580e50a6e 0x176c14282d7087e 0x68c0de880d0b1e 0xe6c29381bf0516))) (q (q (w 0x1e9c3e686d307d2 0x64c0b182ef0db6 0x227c245848500a2 0x1f62bf8573005a) (w 0x31413387e50b9d 0x92c0c982b300fa 0x168c40a826680fb 0xac406282d381d6)) (q (w 0xc8c35186df0aff 0x227c3b7824b0ae6 0x1cc23683108bb7 0xf1c051809d0376) (w 0x1474200815510be 0x24fc225871b0d8a 0xe041ba88b300c6 0x15436f86a3067e))))) (q (q (q (q (w 0x3ac07787b70172 0x163c2cd85cf0c82 0x1d54491838f044e 0xbbc03e876f0bb6) (w 0x122424281930626 0x112203ec573113e 0x12261ea81bb8f8e 0xf222c7c8f901dd)) (q (w 0x100422545db861a 0x1f3605c83c68f4f 0x24ba406c59d01d5 0xb4189819300fa) (w 0x229e16e856a902b 0x27403b88ad03da 0x112c20986cd02aa 0x3bc02a80630d6a))) (q (q (w 0x89c357859b0c82 0x68c03e87210e5a 0xc4c0b18193102a 0xd2c016889f0916) (w 0xc8c1c0837506fa 0x18c45486c4902b 0x7043db80ef0dbe 0x7b40d4859b0b9e)) (q (w 0x89c29c82250d5e 0x6fc49185630ad2 0x1cb43aa81630326 0xc8c40a883f0a46) (w 0xd2c1be83750702 0x122c24280510626 0xcaa0dfc02d113e 0x210a0e0c2ef1146)))) (q (q (q (w 0x15ac07580190172 0xb5c3e7843f01ca 0x17dc2f985a505ca 0x112c324864d0c96) (w 0xe6c1e581630572 0x1cb4209872907d2 0x1f439486a30d9a 0x227c24582ef0656)) (q (w 0x6fc0e080fb005a 0xb602884850ae6 0x49203ec83305d1 0x207444740fb81f2) (w 0x52a0dfc391081a 0x1f7c13240ad815a 0xcf43e186368383 0xa7416842278866))) (q (q (w 0xcae29c88a6853b 0x192432585f305d5 0xf4a2b9c44b090b 0x18de14385a59106) (w 0x3c2324c7cb0a89 0x6dc2de86810b42 0x1a8e1b2846c8b7b 0xbd41e447c388de)) (q (w 0x1f3e2e382ea8f97 0x1f7e3258607066d 0x203240ac39b0789 0x117a2e8c5d10d4a) (w 0xfa4293480d89f2 0x16f603385bc907f 0x11e2421c067036d 0x229e1e9889f89ee)))))) (q (q (q (q (q (w 0xeb2047c08f029d 0x114c2484415882a 0x1dc09548a9892e 0x22c627081ec915f) (w 0x181e303864b0cc9 0x11f2459c7e90669 0x1a4c33e48b589ee 0x11ec33084e911a3)) (q (w 0x23ae30c83d291ab 0x23e61c883190f5a 0x1952491c78109d1 0x206422e46558d26) (w 0x24a625b85549033 0xeba331c6810cc5 0x1512497c39111ba 0xc4c24a493f8972))) (q (q (w 0x195e34086569287 0x149a4a2c4010791 0x23443014947892e 0x234619c84ef0c07) (w 0x151c348c8370d21 0x22d41e948378a1e 0xf443c5868c916b 0x11824a4c3910a1e)) (q (w 0x135c246494b85ea 0x253e07b8124929b 0x6a6112804d0351 0x1242408c2211021) (w 0x13fc2b24951808e 0x2556283827492a7 0x9e24abc2f50671 0xdac04049598a0e)))) (q (q (q (w 0x16062c0800492b7 0x11ea4aec1e505a9 0x239413c495f889e 0x258626b856a91cb) (w 0x11f22fac5f70be9 0x19824b1c319089e 0x80423646618d26 0x259627f84708d27)) (q (w 0x22b40f682dd0acd 0x25a617d875e92cf 0x6aa0d4c1630351 0x59412d41ab82c6) (w 0x139625884e484b7 0x1152196c2ef0659 0xbb4187445585e6 0xc461768310861f))) (q (q (w 0x134a0d6c1630359 0x12bc26a44d3895e 0x6460b0819089ab 0x1ee20c7c161031d) (w 0x58440847b982c6 0x132625384c89023 0x5da0d0c15b0341 0x12a426e417782b2)) (q (w 0x1146255845089bb 0x5ea0bcc15902f1 0x12bc42f417b82b2 0x1e7e257879e90bf) (w 0x122bec57d0009 0x15ec00245758aea 0x2a62cb80a8800b 0x7622bdc5c303b1))))) (q (q (q (q (w 0x17240ec45978b8a 0x170e305833c83b3 0xcf22e2c60d0679 0x184c19e45c98c22) (w 0xcf630a833c8c17 0x11421acc61706b1 0x1a2427e44518c9e 0x14be34f852e89fb)) (q (w 0x13f2054c6af0151 0x1a042ca44fd8d4a 0xd6634083588b2b 0x16a22d1c64b0b45) (w 0x1a6c2bd45a98bee 0x170e34d85c28af7 0x165a2bac69d0ae9 0x1a742e245978d3a))) (q (q (w 0x16b634585ac8b8b 0x17ea2dac68b0b69 0x19cc33845f78d16 0x1633980048bf7) (w 0x17220ecc67303b1 0x18fc2c845c98ce6 0x169e31f85a68b23 0x18f22fec63f0bf9)) (q (w 0x18fc2be460d8c7e 0x182e31f860a8afb 0x164a2d8c5e90b61 0xd1c00c45938bd2) (w 0xbc61788018868f 0x62176c2ed0031 0xbbc00c45e98e6e 0xbce179801885df)))) (q (q (q (w 0x621a0c3410031 0x1c2c00c434d869a 0x184e39980188c23 0x6230ac72f0031) (w 0x1cc400c46178e76 0x18fe39a80188c7b 0x62325c71d0031 0x1b3c00c464f8d6e)) (q (w 0x5e00b834e8033 0xd3a338c6e9069d 0x4c1a7400d801a 0xd3e37f86708027) (w 0x17a222ac16708a9 0x59c17945e98dfa 0x11460af845085e7 0x184a308c6e30c21))) (q (q (w 0x1bb430a46138dea 0x185e38386168c2b 0x18fa31ec6f10c79 0x1b9c325463f8df2) (w 0x193e358864e8c97 0x160a00cc6c90031 0x12dc2384583893a 0x19ce41582ea8ce3)) (q (w 0x1a06127824d10b5 0x3400980170e71 0x1dfc22f46898ed6 0x230c17584f10bda) (w 0x992345c1710972 0x1a9c2ec8655101a 0x5c425c85450d5a 0x1a6e10585568cab))))))) (q (q (q (q (q (q (w 0x1ffc133469d89a6 0xf1234fc24b0a22 0xf4c198838f05ea 0x144c41482e48d4b) (w 0x1abe25c84ee8d4f 0xc6439246b18486 0xe6418d88ce8d6f 0x154a367c3d107aa)) (q (w 0x195c22f469d8d3a 0x195413284f10baa 0x1dda374c4b902e2 0xacc34546ff896e) (w 0x13d4374468b8482 0x92414046558caa 0x1c2e21f88568dd3 0x12e438ec58d05d5))) (q (q (w 0x13c42a1472f8482 0x1cc63bf879708be 0x1cce1ca839310b1 0x207a39ac40b0895) (w 0x152239bc40d018e 0x24541d8473b8f32 0x1dde20680c701e2 0x11823ccc4bb11e5)) (q (w 0x2e427b827d02d2 0x134a3ffc3b10756 0x1dfc3ff4207840e 0x20c413347ff8faa) (w 0x1492414c8130faa 0x14c42b3482b87d2 0x216e212812690b3 0x13ba461c4bb09cd)))) (q (q (q (w 0xa8a3f6c44b0fda 0x10b42b1491584aa 0x6bc147496b89ae 0x129c25484e892db) (w 0x56c0ac81b292df 0x10dc1d0886e92e3 0x22fc342486f8a66 0xe8c07280b692e7)) (q (w 0x25d606a80f504ae 0x13224bbc8bf01dd 0x3aa334c60b0cd2 0x15c2c04979817e) (w 0x1764bc80ef00ba 0xeaa4bdc2530501 0x10fc42c497d8806 0x260621a868892ff))) (q (q (w 0x13b24c1c4fb0501 0x10fc2b5498589ae 0x1f6429887ec930f 0x145c34a867f0d2e) (w 0x262e03389769313 0x15ac26b84ed0d0a 0x263629882d7087e 0x17cc33f87d90fd9)) (q (w 0x14c44c682e90be2 0x263e29a8556931b 0xafe15f81d90bcd 0x1e622f3c08302a1) (w 0x26343a947998812 0x142cc49899312 0x2061b38080800b 0xf7a4c6c0370621))))) (q (q (q (q (w 0x243c2e94991887e 0x2632487c2db12ee 0x37c1e1498d86ca 0xda42ab49938846) (w 0x265e3018338932b 0x26024ccc0e10785 0x2ec2be4981887a 0x6e422d84ee9337)) (q (w 0x267e033899d8672 0x26864c482a50ce5 0x214c33f899f0eb9 0xbac2f785f10b76) (w 0x26264c482a51342 0x268603382fb0671 0x139a4d1c1970505 0x269e3f089a5896e))) (q (q (w 0x26a2f3c0e70bcd 0x12a427349a980ee 0xdcc27349ab894e 0xbd405c8864935b) (w 0x19c19c80f10896 0x26261208988935f 0x129c25685450ed9 0x13b41b984489363)) (q (w 0x112a4d9c96f067a 0x1e6402e89b30806 0x1a5c3ec88bf0ebe 0x19fc34c85c112e2) (w 0x243a02ec5170d2a 0xba415582b712f2 0x22fc2fa805d05d6 0x25bc34c85c112e2)))) (q (q (q (w 0x17628b86950cfe 0x1743a486af0e7d 0x145c34a867f0482 0xc4188405d9312) (w 0x37c09583c706ce 0x243e25685428f33 0x170434b88bd133d 0x145c34a867f0d32)) (q (w 0x26ce296854692f3 0x22fc02e839b135d 0x1a5c3ec88bd0d32 0x9044bc405d8a2e) (w 0x17602e874b12f3 0x26be07280e70e71 0x1dc43ae84b911e5 0x26d6120898900ba))) (q (q (w 0xf1c17a806711a1 0x1d1c36e839b01be 0x26d4200840b0826 0x1d4c3b884b90482) (w 0x1764c4805d0eba 0x9f2468c0b901e1 0x12ac22f4989851e 0x12c411482c2936b)) (q (w 0x84c14249b782c6 0x129c48749b9842a 0x56c0ac81b4921f 0x26f60f985489377) (w 0x26ea4dfc2ab1365 0x22742a149c180ce 0x1600280d29387 0x257e10b821312bd)))))) (q (q (q (q (q (w 0x27161b7837308f1 0x3bc4e3c8bf0d31 0x159a4e5c5151393 0x113c22e49cd887e) (w 0x2fc05d8416939f 0x183c2e488cf0c6a 0x9ec281855693a3 0x27561f9822693a7)) (q (w 0x145a4ebc35708b9 0xe6c1e349c7938e 0x145c4c5869893b3 0x276e15282e49317) (w 0x12dc2a949dd85ae 0x26d625389b493bf 0x278626281f30a89 0xbb244ec89d0a89))) (q (q (w 0x21b44f049e3806e 0x4c30944c5898a 0x26f24f0c00d002e 0x15bc2b349bd83ea) (w 0x3c448e81b893cb 0x27a645e869693cf 0x27ae1cd80df078d 0x15aa4f1c16113c5)) (q (w 0x12ac22e49ed8a52 0xd8c21549ef894e 0x1de4077442b878a 0x34009863c93e3) (w 0xce24f9c751002e 0x6da4fac44910aa 0x27de16d82e91096 0x27624fcc39b07cd)))) (q (q (q (w 0x193417a88bf11a2 0xb92468c44913ea 0x3c24fdc5790bde 0x1074344459f8b3e) (w 0x181419c49fd884a 0xbfc19a49ff8b42 0x29409a809e9403 0xf141b18310826b)) (q (w 0x2406c8a038786 0x281617a83348013 0xc42503c2cb0db5 0xf141b18a09801a) (w 0x17943334a0b8786 0x226644c82e4941b 0x25f2219c3f30865 0xfa41e143938726))) (q (q (w 0x15b43f0497d8736 0x168430288c4941f 0xfa41ef831301de 0x24740774a118736) (w 0x2162509c1b7123b 0x100443d4a158ada 0x14c45078557096e 0x1a14357874890f7)) (q (w 0x285e16b8977142a 0x16ec429867f133d 0xba24cfc5ef0be2 0x90439f899f142e) (w 0x28662c789a0942f 0x285432687350ebd 0x1cd650c82d712ee 0x3c419c83a90895))))) (q (q (q (q (w 0x17cc2bc88530fb2 0x1cd41744a198bde 0x28441208a171432 0x112239ac06700ba) (w 0x1cd42168a1193e2 0xdd41c4473580ce 0x28662098444942f 0x9d250dc4b50ac5)) (q (w 0x286a50ec16502c2 0x140c13c4a1b8962 0x38e08b80e2943f 0x45e07887790891) (w 0x1de63ff82a511dd 0x62329c40b0ca5 0xa023ffc0df01c2 0xbba510c5eb0f1e))) (q (q (w 0x23c42234a2381b2 0x14ac2a1444789de 0x13043e082ea944b 0x3643ff47c1856e) (w 0x123411488708fff 0x15e448242298922 0x11562598454920b 0xeb2513c5eb05d1)) (q (w 0x6ca3ebc4450fae 0x8ac2724a298332 0x28b642c88571457 0x24a24cac995141d) (w 0xe8c1784929854a 0x28c603c812a945f 0x13bc519c9770d09 0x28d62b687550972)))) (q (q (q (w 0x10b434289850ad1 0xb5c51a8a1112ee 0x174120899f05d2 0x17639a874b00ce) (w 0x1cd606f88e104ed 0x13724c2c0830135 0x18c19c499f8332 0xcc41b78448946b)) (q (w 0x28e602c80ee946f 0xba23f8c7f10895 0x130c22e495f92be 0xc4c1ef4a3b85f2) (w 0x28fe1b28310947b 0x722520c9c50891 0x1ee40e44a4380aa 0xb6c0ce827e8f73))) (q (q (w 0x15f40cf8282948b 0xac0504a478b96 0x8f4175402b8146 0x292621a83de847b) (w 0x144a525c1f902ed 0xb42474a4d8d1e 0xdfc196402d891a 0x1f6434b4a4f8906)) (q (w 0x294e21683ce94a3 0x1ac252ac3190e25 0x12e444e4997932e 0x2966527856294af) (w 0xf424a8c04512a1 0x11223e3c4450f8e 0x296e2878a5194a2 0x23ca52ec4f310c1))))))))) (q (q (q (q (q (q (q (q (w 0xe443e34a5f8486 0x298e26c860a94c3 0x299626c831708f1 0x13b4533c8f10895) (w 0x29ae17d881e94d3 0x29b601b84670321 0xc643b9896b08f1 0x9e4472819094df)) (q (w 0x29ce266855894e3 0xcaa53ac39d078d 0x114c236432b89ae 0x125c229846a94ef) (w 0x184253dc4b714f3 0xb253ec0e101b2 0x148a53fc49708a6 0x1b3c3074a81892e))) (q (q (w 0x236622788d89507 0x10a2542c7d108f9 0x19744534a87867e 0x20641d748a78f16) (w 0x2a2e227845e9513 0x10bc546c3970f8d 0x12fc39d4a8f880a 0x26f41754a91881e)) (q (w 0xeb2549c2b7137b 0x9fa1d6c3f307ea 0x1a321fac15b02ba 0xa042898a958f1e) (w 0x114c2854a978496 0x2a6e12582669533 0x2a761e080350785 0x9f413b825713c5)))) (q (q (q (w 0x2a8606280ea953f 0x9ea54fca9f078d 0x33c1334aa3830a 0x2a9623483c6819f) (w 0xf4a553c4230ab1 0x1e8c0754aa98f16 0xf841be83e29557 0x2abe1f483e0955b)) (q (w 0x2ac61e183630789 0x1182215c42b0785 0xb92559c5d50cae 0x135c23c4a219442) (w 0x2ade24b8520956b 0x210a55cc5f505d1 0x2aee17485ef0b76 0x2af61ef804f07c1))) (q (q (w 0xf9255fc36509a5 0x2af2560c0e7064a 0xf9a561c39b07d2 0x1e042734ac581ce) (w 0x2b1e267818e8f03 0xb23c6c78d07a5 0x18c0774ac989fe 0x158c51585669597)) (q (w 0x2b3619283e69457 0x13f2046c08d02a1 0xe7c1e14acf8496 0x2b4e10684d495a3) (w 0x1ed256ac45308dd 0xaf43d947b58496 0x1ece15b88b8857b 0x135245cc24309d9))))) (q (q (q (q (w 0xe8455e4ad78416 0x2b6e24d852695b3 0x13b256ec8530bdd 0xacc2a44adf8482) (w 0x2b8e33f84ea95c3 0xcc2572c2b304c9 0x1a9a573c62b0c0a 0x10b42244ae9854a)) (q (w 0x2bb619683de95d7 0xb8a460c3a11181 0x15b42924aef85ae 0x117420089de95e3) (w 0x2bce13084fc93bf 0x11ba57ac0510659 0xacc1724af7877a 0x2bee06680ea95f3))) (q (q (w 0x185257ec7a50505 0x1d14009800d002e 0x245616e891495ff 0xf941f08329145d) (w 0xc640d88334945f 0xfcc19e41b192c6 0xdc0c74b0186ae 0x11b423582031607)) (q (w 0x2c1e1a98330960b 0x30606080d10b01 0x14c416f856d1399 0x23be20588ee939b) (w 0xa02056c0ab0159 0x2c263c5878f0f4a 0x154c105829903d9 0x9bc12d4b0b8aae)))) (q (q (q (w 0x1a041334b0d815e 0x29261d08a488d03 0x15f42d689a302f1 0x1522587c5cb0ba6) (w 0xe142724b1183f2 0x2c44132422d845a 0xe163cb88130576 0x2b92588c2fb08c1)) (q (w 0xce2572c15902ba 0x271c0754b138b7e 0x258c3e883d4938f 0x17044e04b158632) (w 0x126c58a86f6962f 0x27ec0754b1582b6 0x19c48e89ba93f7 0x56c18c847c9377))) (q (q (w 0x5645884b1982be 0x197458c4b1182be 0x252e4a583c69633 0xa0a58dc50904f1) (w 0x5740ad8515152a 0x5740ad8282952b 0x179416b8286963b 0x10b44b18667142a)) (q (w 0x148c24d8b150dee 0x148a143c15d02b6 0xa2414386f3093a 0x11ec26b870a850f) (w 0x1bdc58886510cba 0x1bac24e849b0de6 0xa1c377882b0a46 0xa1e144815f02b6)))))) (q (q (q (q (q (w 0x1b82385c18b1221 0xa1e14389bb9376 0xa1c380ca950e01 0x12dc1528558850f) (w 0x112c27786730802 0xf9a588c243152b 0x1c02243c50b090e 0x289a143c2870ada)) (q (w 0x1c1884a278f1e 0x25c443184ec962b 0xa244dd4b1f8482 0x25c43f285b89377) (w 0x1e0422f49718482 0x57c0ac86f30972 0x29da3c0c2870e0a 0x11ec27386f7096e))) (q (q (w 0x1904323865d0cfe 0x20fc375840b0896 0x56c3c08185093a 0x26ec143870502be) (w 0xc3a3c0cb1f0dc2 0x17941414a7786ca 0x2c8e225864d1643 0x56c41f86eb0816)) (q (w 0x26ec143870502ba 0x151421f89ec9377 0xfd427782d705c2 0x195c2f2867b0d52) (w 0x12e422f865b0efe 0x57c0ac849d0de6 0x1e0426b82870e0a 0x25c437043f59376)))) (q (q (q (w 0x56e0ae815b07ea 0x196a1fac2411085 0x56425c845f162e 0x1bcc143870502be) (w 0x196c2f28b1c8f03 0x5640af84b908be 0x160a0afc2870e0a 0x3bc05c805512b2)) (q (w 0x2c742f185a301d6 0x61414482870df6 0x1b820afc15f0de6 0x16e2143c15f163e) (w 0x57c37089c11632 0x1e020adc15b0dde 0x135c0ad86f714fe 0x56e0af86e1050e))) (q (q (w 0x1c020afc40b0f59 0xdfc2bb415b82b6 0x2b922c1c48f050f 0x1b860ad86e51026) (w 0x2c72377c4d709cd 0x2c72370c6e10bba 0x1b940ac88e90fa6 0x176413246f382b6)) (q (w 0xdac10684d28def 0x1e063fe82648df7 0x1e023d6c4090895 0x31436384230a62) (w 0x178c40985a301d6 0x5640ae8b1d0bba 0x1bcc375815b0dca 0xf1a0acc6e10e0a))))) (q (q (q (q (w 0x15b40ac415b8a02 0x9920acc6e10e0a 0x564380415d9002 0x1b1e05c83c482b3) (w 0xc3a370c7a70781 0xdac56946e5806e 0x1bce1cd8aae8dd7 0x2652380c4a71601)) (q (w 0x129c33447058a62 0x13160f884c48cd3 0x21ea3c0c23f0f81 0xcfc1c547c18ada) (w 0xe7c004438b871a 0xe362b687048013 0x38e003800f01c5 0x1c1620184090679))) (q (q (w 0x1f4e0ac80c31335 0x156c4e985011549 0x37c16584230aae 0x14044c683c68ffb) (w 0xb2c40389d30ab6 0x4aa2adc42301be 0x92c59048018df6 0xcbc230487b8332)) (q (w 0x11f40da887b0cb6 0x9a243dc44f0332 0x1074403497182ea 0x1e2c57e45338a66) (w 0x304382498d8f1e 0x3060ac88c9075e 0xc644cac39907a5 0x26ee55982689337)))) (q (q (q (w 0x1e8e07587a30ef9 0x9fe149829504fd 0x119e01b84670621 0x11e24e0c4b90e75) (w 0x27b622789d38632 0x190a4f0c75b13c1 0x1cc625c844b0e62 0xcc2552c31907a5)) (q (w 0xf0c17a838f0f1a 0x214c352478d8792 0xbe425d845c8d4b 0x28341414aaf89ee) (w 0x3845114ab392c6 0x2b4e12982829447 0x5ea572c21b09b9 0x1384249417b83e2))) (q (q (w 0x15762ae850a95fb 0x24fa580c4e10ad5 0x12c44584b1790da 0x15b442b48b1892a) (w 0x84c10d84ec9633 0x13b40fa86688437 0xb7c0474b1d89ce 0x15c60ac8570811f)) (q (w 0x1cca2bac1590ae9 0x5642c0473382b2 0x233e0ac88ce8b03 0x172a2bec1590af9) (w 0x5642e645cb82b2 0x174e0ac85d28b9b 0x165a2bdc1590af5 0x5640ec459782b2))))))) (q (q (q (q (q (q (w 0x1b3e0ac86ce83b3 0xafa3fac1590fe9 0x5644e842bf82b2 0x160ac800493a3) (w 0x2a0a523c159148d 0x5643404a8382b2 0x5660ac8b0e8d03 0x2c3e24d849d0ead)) (q (w 0x2c7e3fa82f908b9 0x2c862be85b70341 0x172a2e4c5c90c69 0x33444d46358afa) (w 0x5e42be85ae964b 0x10bc20187d6964f 0x2ca62c0833c8faf 0x4aa595c3150661))) (q (q (w 0x154a099c1290266 0x3143684b2d8a06 0x4aa598c0cd165f 0x239a599c20d0416) (w 0x2cd624988e782c6 0x2c9a459c8b308b9 0x2c9e1328267004a 0x2cde0ed81e5059d)) (q (w 0x2ce60d283290921 0x2cee218842f0c1d 0x2ca2067c2b1019d 0x3841e34b3d85ee) (w 0x250e0c98942967f 0x2d0625784b50aa9 0xd1423586e508d9 0x1252372c4b3095e)))) (q (q (q (w 0x250c4214b438326 0x2d1625984b1118a 0x6e25a3c2ad0fe9 0x11c2bb45bf8b7e) (w 0x1ba637482749693 0x2d2e24780510919 0x2b125a6c4b30962 0x6645594ac58652)) (q (w 0x2d3e41f86e49567 0x2bb6561839b15d9 0x274a5a8c4c10fe9 0xc641984b5389f2) (w 0x2d3c17a875116ab 0x12cc257849d08d6 0x2d5e2058744969f 0x19f42e088531689))) (q (q (w 0x255a5a2c4ef0d0a 0x2c0c235495780ce 0x12bc0f08b0388da 0x1f8c23641e18966) (w 0x12bc0f581e70eb6 0x260c1e947e38966 0x1e2c34c85e51307 0xb6c3fa4b598d1a)) (q (w 0x12d416b898696b7 0x7ec22f49878962 0x21943984b5d83ee 0x17325afc1690a12) (w 0x1d425b0c2a7055e 0xc8445a4b63887e 0x1d6c25c876e916b 0x19ca5b2c49d0ada))))) (q (q (q (q (w 0x2ae43424b678566 0x6e25b4c4ed1573 0x1e2c5524b6b80ce 0x2dbe2e6867696db) (w 0xbaa5b8c4db0fe9 0x12bc2364b7384c6 0xb5c3ed4b758966 0x2c645bbc565085a)) (q (w 0x10045a082a50962 0x2de625a84af0aa6 0x2d362478b4d10e1 0x1dba5bdc83305c9) (w 0x12c45a64b7996f2 0x1ea20f3c4b303ce 0xb5c2b243a5874a 0xe945a6c4b1096a))) (q (q (w 0x2de414487290566 0x2df61208aba96f3 0x1c5c0f387630332 0x79e2918b4d16f2) (w 0x17943d44b4d8ada 0x13cc5b685ea96f3 0x15ac16b889905ca 0x1d4418c8489085a)) (q (w 0xb43b184b5107e 0x1dbc25c84b30962 0x102c4e04b7f969a 0x2d343b78b7f0e8a) (w 0x9040cc884c96ff 0x1f8c5ba871702d2 0xb43b18b7f0eb6 0x9f2426c4b30962)))) (q (q (q (w 0x37c188827716be 0x115c5a6876f068a 0x112c3298642868b 0x2e062058b5f85f6) (w 0x1c5a5c1cb4d0ede 0x9dc3bd82491566 0x20fc06f83450ea2 0xb43b18b830e8a)) (q (w 0x1b6c15284b30962 0x2d343b7884d0572 0x19c2df88c4868b 0x90441f87510632) (w 0x2dd438b81690dca 0x1d8c1a2875b0fc6 0xd1625984b1005a 0x142c30482490ded))) (q (q (w 0x2dd41d98b4f02d2 0x2dfc3ad846b03c2 0x1ca415988cd0e8a 0x1dbc25784b5068a) (w 0x12c40168763169a 0x111a0f0c5270966 0x15ac3fa842d081e 0x2a3c16b82db09b2)) (q (w 0xadc1558b7d11aa 0x17439782410332 0x129425a82890e2e 0x1d8c227845703c2) (w 0x12e425984b1005a 0xf0a1a2cb4d0ede 0x1e6c2858401161a 0x7ac25a84f3071e)))))) (q (q (q (q (q (w 0x6ec1e841eb8966 0xb5c2b5842d03d6 0x12e425884b5074a 0x7ae46687450566) (w 0x2f43c78a45148d 0x14b42f5817502e6 0x226417281c11136 0x92c0f58751130e)) (q (w 0x12e41a287290566 0x14745a6876f094a 0x12c4016876303c2 0xf420f3c1e70966) (w 0x15ac3a8878b085a 0x210c16b89870b72 0x9040cc838f16fa 0xa2413687170a16))) (q (q (w 0xb43b181e1096a 0x1d6c5ba84b30962 0x2bac2b541e183ce 0x7042eb82d70fb2) (w 0x1ca4159824b04ca 0x1d6c5ba816903c2 0x1dbc25884b503ce 0x5a413541e1969a)) (q (w 0x12c45bb8a2a83cf 0xa940f0849b0696 0x12bc2a984011682 0xe5c5414345896a) (w 0x1d14415875114de 0x139c17d82ff09b2 0x197433f8a3b08ba 0x1904323877f0f16)))) (q (q (q (w 0x113c25284490c86 0xd143b784b90ec6 0x28ac216849d0eb6 0xd2c0f0849b096a) (w 0xece3f789d2868b 0x5a439485e50dd1 0xa9415982e10c9a 0x1cec225873111e6)) (q (w 0x16e606f878c888f 0x12d41d288f50911 0x16e439482b30962 0x111c20084130db6) (w 0x111c5ab875b0632 0x1fa419844478eb6 0x14ac3fa45b988ba 0xf04200879b137e))) (q (q (w 0xbd426c84db047e 0x28ec22e84e709de 0x191c3bf87970cfe 0x2bb421684490c86) (w 0x113c252834b0736 0x2e043a2434b8ec6 0x1dbc22387510696 0x126c3b18af116ca)) (q (w 0xd1428c849d0eb6 0x139a1a2c1e10e2e 0x10b4407434b8cfe 0x15b43ce8b1905ae) (w 0x128425c8b44888f 0x6e22dfc1af08ae 0x193423885c102d2 0x12bc4fa844905ea))))) (q (q (q (q (w 0x11dc27644b38966 0x17c4429867f118a 0xb5c55d82e90bde 0x1d8c259842d0ad6) (w 0x1dbc2df875b092e 0x78425884b5088e 0xd161a280670482 0x111e25e84bb0fe9)) (q (w 0x1f6a259c59f05d5 0x159416b8a1b085a 0x10043f082a50962 0x146c25a84af0aa6) (w 0x2d8a25dc1e1068a 0x1274394875b03d6 0x146c50d851f0512 0x12ec3b781e1068a))) (q (q (w 0x1c5c120880e83d7 0xb5c50d842d03d6 0x7841a2851b0aca 0x9920f0c4b1096a) (w 0x212c0dc41eb82e2 0x12c196434585d6 0x167e17d83ae8977 0x11722dfc0bd148d)) (q (w 0x99236dc4611496 0xbec41446e5849a 0x8e40dc46f7819a 0xd4c225471782da) (w 0x275c225472f8672 0x19c19c473185f2 0x174c0cb88ce8e8b 0x1d8e12084ee8eb7)))) (q (q (q (w 0x1e3629682ad0a89 0x1e6e15b823f05c5 0x1f6e0f08a5b0ed5 0x13b43f1c1f509cd) (w 0x203e20487f48fd3 0xcc2414c31b119d 0x8dc3fa484b85f2 0x22663d38558909b)) (q (w 0x22aa46ac373044d 0x112a455c03f007a 0x10bc21884a513a2 0x1562252c01f0fb6) (w 0x112c2008411140e 0x129247ac4af096a 0x179407580ef1156 0x1a343c58699117e))) (q (q (w 0x145c34b87d911ea 0x12963b781e10ed6 0x261c17282a51131 0x12943a884af096a) (w 0x1a5c3ec86990bea 0x1dbc0f0876b0a2e 0x12be44987a8894b 0x1f6c21684b1096a)) (q (w 0x1a642f284a50e52 0x12960f0876b0a2e 0x684394c5970b65 0x1dae2b785688ea3) (w 0x12c425a856f0ac5 0x129429e87db085a 0x3742ed41e183c2 0x12c6278847a894b)))))))) (q (q (q (q (q (q (q (w 0x13b225ac40f0895 0x67c45a45db843a 0x86410e847a8edf 0x224e19783aa8fb7) (w 0x1f5406784fb111d 0xdcc27640cf8bb2 0x160419083d2911f 0xc044eb83aa916b)) (q (w 0x261e296854491eb 0x1a1a4ebc8bf11ad 0x5ec0db452f8a5e 0xcbc076417b836a) (w 0x1a6445f81b587a6 0xe441d7868d0f16 0x27d628a868f0faa 0x6d61c881b5075d))) (q (q (w 0x1602503c24309dd 0x1fc250dc33d0636 0x3bc01f85810e0a 0x32c34c88bf0e2a) (w 0xf4c1b789f5017e 0x1a343c5877d0722 0x2cea4fac98b0a2a 0x12b442248299052)) (q (w 0x275c34c4a4b894e 0xb7c3ce49d78a2a 0xaac4c34a6f89c2 0x2ace26484e69507) (w 0x2c3625684ab0d0d 0x9aa1b8c37109cd 0x11425a0c16b055e 0x114618a83190c16)))) (q (q (q (w 0xc54228860b0a5d 0x26c4159876c8a5f 0x1b9615686e4968b 0x13ba5a6c2a503cd) (w 0xa94577435586aa 0xd561aa833c95df 0x1fb223fc19908fd 0x13340c74b4f854a)) (q (w 0x40e08182e496af 0x21a20f6c1e103d9 0x784162486983c2 0x23860f088e0858b) (w 0x204242ec1e110b9 0x784161481183c2 0x259e0f089668587 0x4a006c1e10019))) (q (q (w 0x78400b401383c2 0x282e0f08a0a802f 0x1cd2504c1e11411 0x784585473583c2) (w 0x2cd60f08b349617 0x1a1a0f0c1e111cd 0x85c26e468784a2 0x13ba473c4e709de)) (q (w 0x2d8e27384dd0466 0x192a343c52d0d0d 0xb6c2e54b65801a 0x27d60d789f496eb) (w 0x134a5bbc2fb13dd 0x4ac2ac836b1666 0x185a5bec5310596 0x13fc2b14b7f802e))))) (q (q (q (q (w 0x2e161b783309707 0x2d925c3c6191549 0x9e25b2c0170026 0x18425c4c16502c2) (w 0x7b25c5c00d002e 0x1cc01c4b8d85be 0x160401f83d2971f 0x2e461c880bf01de)) (q (w 0x224a5c9c4f504c9 0x3bc1c883d30faa 0x1a343c58699117e 0x2b52449c50f0d1e) (w 0x4c5bf4ad58932 0xabc2e54b7f801a 0xae43654b95854e 0x2e665c98546972f))) (q (q (w 0x11825cdc31b07a5 0xb7c5804b9d889e 0x2e7e26b85689603 0x1a6445f80cb1721) (w 0x1c14287868d0f16 0x224e4e388930862 0x1a9a5c8c2ab0fe9 0x61456a4ba18556)) (q (w 0xb14122809a95ab 0x1cc091812b0276 0x2e8e043809a8277 0x1dc5d2c0f703d9) (w 0x2e9e162812b024a 0x625d4c5ab02f1 0x2eae00680170026 0x23825d6c2c30aad)))) (q (q (q (w 0x13442ac4baf85be 0xabc0b982649763 0x224e44989489767 0x78458084ff1161) (w 0x4c5c5494983da 0x2ed611b882c9717 0x253c0f64bb785b6 0x8640d0494f858a)) (q (w 0x2b4e569897b1773 0x160259ec2fd1679 0x2e6a5ddc0bf0196 0x23d25dec68d0f16) (w 0x23d63bf87d5089e 0x1d8417d8ad50eb1 0x1c5425584a913a6 0x274e17a89f51126))) (q (q (w 0xea44f78aa30eb1 0x274c1d749ef8172 0x150c15289ef13a7 0x1c5439384a70a8a) (w 0x1e5c3bf87d513ea 0x13f4124868d0cba 0xe4425685150d1e 0x1d624f7c8930956)) (q (w 0x26d60b48185136a 0x31c13d82cb0db1 0x27bc3b689d30172 0x924346865d0faa) (w 0x12ac1c884ad09fa 0x1454347877f136a 0x224c4fa87150e4e 0x143c567868e936b)))))) (q (q (q (q (q (w 0x224c25584ad0722 0x160c2484893936a 0x1b724dac49b0b07 0x12e445949d3818e) (w 0x1efc3e88aa49167 0x149a3e8c7250d6e 0x23c427649ef893a 0x135c3e8872293eb)) (q (w 0x4823e8c49b093a 0x15b43e2407b80f6 0x2a8e5a481cc8f8b 0x1b0a567c1811221) (w 0x22b448a4b4980c6 0x229c33c48ad83da 0xe4449883ae922b 0xbec3bc8804977f))) (q (q (w 0x2a141e947798816 0x274c49884149783 0x24ca20ac6dd0722 0x20744644bc393a6) (w 0x2f1e21c8688978b 0x2e45e4c2fb177d 0x1dfc54587649797 0x13bc099867b1602)) (q (w 0x22b4269824306d6 0x5540b4817d0d86 0x12dc5e58b7d04fa 0x103436e82cb0ab2) (w 0x14c422b87030802 0x23d43214bcb9126 0x1d945dd833d0896 0x22b439c8b010076)))) (q (q (q (w 0x9f413b817d04ae 0x10c43bd89330172 0x1f1c165842d085e 0xe442988bcb1786) (w 0x1dee44987710e06 0xa9416589d313f5 0xe445c388c891eb 0x1de63bc877a970f)) (q (w 0x1f542d188810369 0x27923bdc5dd0bc6 0x9e4470850305be 0x1f1c05c842d04fa) (w 0x1c0c1c884151266 0x1d74205853d030a 0x1ba220ac8930ef2 0x10345e146e991ea))) (q (q (w 0x258458e4bcb8dba 0xdbc216867f05ae 0x1e8c20485a10dd2 0x24cc075877b1242) (w 0xb2c13e80b90fae 0x1dc41c885311796 0x224c3ae81851126 0x1d9220ac779082a)) (q (w 0x10b418983191292 0x126c270802c8dd3 0x252647088ac8ef3 0x208432b86ab1385) (w 0x2f2e46484b90c3e 0x17fa5e6c76f0b01 0xe4418c833116da 0x2f461b284d4979f))))) (q (q (q (q (w 0x11b25e9c46f08da 0x17d43424bd594ee 0xe342698a0e97af 0xc6447583ae97b3) (w 0x2f6e2058bc491d7 0x2f3c3b34bdd8722 0x2a925e7c2fb17ba 0x195c52b4bdf9256)) (q (w 0xebc41086ab0c3e 0x126c5e74a5785f6 0xf2c1f584150a4e 0x2f7c5874bcf874e) (w 0x2f3c3af840b0a4e 0xe441e583a707d6 0xfac5784b0f882a 0x10545e7c3cb074e))) (q (q (w 0x82c5e84b0f961e 0x11b401a8a768417 0x127448d4a7788de 0xf2c1d38b0f1237) (w 0x15b44124415882a 0x9540be81ec961f 0x23845e8c27704fa 0x2f8645580ee97bf)) (q (w 0x22d4190819f1509 0x2fc1c8870513a2 0x22d620184090196 0x2a16218831f0911) (w 0x11ea5f1c40b1265 0x2d4223dc4db033a 0x214c19c44db897e 0x1c8a5a8c67d00c6)))) (q (q (q (w 0x1054396839117b6 0x1cac1e583a71236 0xeaa48dc4151126 0x135c4d248199032) (w 0x1caa5edca7f14f2 0x105448d8893179e 0x246e4ef83aa882b 0x2f2a4efc21b1641)) (q (w 0x18645cd4bcb85f6 0x2cec46783911192 0x1f1c5f180cb017e 0x150a30cc3910816) (w 0x206441084f10d56 0x186426183010756 0xa243ae83018816 0x18661c88893082a))) (q (q (w 0x1aae5cd80591109 0xbec5df80cb13a2 0x100c20484310722 0x6ee0dd877c9033) (w 0xa243ae86191032 0x1d745e28893082a 0x224c20a82890722 0x90c48280ee8c33)) (q (w 0x1aac59e481980c6 0x1f1c218881d0756 0x2f8c1d5c0bf0722 0xe442058a8f0d57) (w 0x114c53b827a910b 0xb2c3b282490932 0x1dec5e188f90502 0x1dee0c28391074e))))))) (q (q (q (q (q (q (w 0x1df247cc23705d1 0x181444083311052 0x92414085e10bc6 0x2fc06583a904f6) (w 0x25323bec4090172 0x1d9458e849908a6 0xc4c18c83150cfe 0x1df407589210b42)) (q (w 0x61422b84090806 0x10bc1d5477d9126 0x1dec1d5c3910f8e 0x224c3b888f50efa) (w 0x1df6271856a8ef7 0x142447f86890882 0x248437487a29053 0x794414827b0172))) (q (q (w 0x156426684cb115a 0x100420686dd0596 0x1ba629881850e06 0xeac440c90b01d5) (w 0x1dec16b88930dd2 0xa2430c88850ee2 0x3ba1d5c893082a 0xc3c42e441593fe)) (q (w 0x1ba63bc89668c33 0x27ec2278a851169 0x127415287250e46 0x14c429085570936) (w 0x1004205872d0ada 0x1dee44983ab0e56 0x14842b686ab0e59 0x10bc4648723093a)))) (q (q (q (w 0x1aae1c887c7103a 0x15b43ce87d10a41 0x102c3bd872d05ae 0xe9c1c883eb0d56) (w 0x224c1d5872b0796 0x1aae12a81ec8757 0xa023bdc441178d 0x18ac2f2866316a6)) (q (w 0xb5c26b8aa50c5e 0x11823e8ca151632 0x1dfc27e83af04c2 0x97414642618faa) (w 0x13f602c80ec88c3 0x20760a8822d0ad5 0x1a4e0c086930391 0x6d2442c7a504cd))) (q (q (w 0x175c3c585a31042 0x6d606687870b9e 0x2a222e7c6010b0d 0x11641d748ad85f6) (w 0x2226444877288b3 0x22d627382f514f5 0x12ca46dc2dd11b5 0x48a47ac0630486)) (q (w 0xb6c407490581f2 0xdbc21782af054e 0x1e8c0da87951266 0x6d61c880cd1242) (w 0x16d459d480f8756 0xc8418f8b28929b 0x161c18d80c093ff 0x90c17440c19656))))) (q (q (q (q (w 0xb8e2c682e294f7 0xa022c6c60309cd 0x1f7453d4a898bba 0xb6416d8634967b) (w 0x2dd616c8b7496a7 0x2a925dfc4cd0fc1 0x246a555c3911556 0x1f543bf82610a52)) (q (w 0x246e162855684c3 0x27b421684d71631 0x984313865f112e 0xc641c8844f05f6) (w 0x139c478844884c3 0x21ee32e887a912f 0x205e0b882fb102d 0x196c32885c110f5))) (q (q (w 0x196e227817108be 0x14c42b2838310b1 0xa1e143822890f7 0x206a478c67f09d9) (w 0x5c417d881709f2 0x2f0e1fc8b64902f 0xb7c1618bbf12cd 0x22b43ac4bbf90b2)) (q (w 0x11ac5ab846e915b 0x2f1e026849096af 0x7b40f084e1091d 0x2f8e20e855683c3) (w 0xfaa16ec2dd1719 0x29bc1624b8d8796 0x4e40914be58aae 0x4e63ce8b19027e)))) (q (q (q (w 0x2a2a09fc4e50f39 0x15f45ca49239246 0x2fa61c8893297cf 0x2fae26584250aa5) (w 0x21ec1c68bc30aad 0xbac16b82a5142a 0x45a5e1c53105d2 0x2bbc3ce4bed80ce)) (q (w 0x2bbe25b84d7141e 0xc643b983a915cd 0x2fb21d4c3911112 0xfac55b4ae7819a) (w 0xb5c55c8ade97df 0x10b458c8a1509ae 0x2f9255ccae70482 0x14c437184430802))) (q (q (w 0xe4417d80c095cf 0x191442986430faa 0x2e2c1628be28183 0x29fc5f584df09c2) (w 0x1c5457380c10e22 0x6fc36585310dc6 0x136412687f48183 0x139c1338211047e)) (q (w 0x12dc15282c509de 0x154c2ab85d90cfe 0x1024201862f0c56 0x22243b983a90802) (w 0x1c541c880c10e26 0x6fc36585310dc6 0x137c13087128183 0x10742668b8b0e22)))))) (q (q (q (q (q (w 0xb14585838d141e 0x2c6450a822b12ce 0x6fc36580c1085a 0x30655c86e30a62) (w 0x4fa0dfc28b0a45 0xa64167413f90f6 0xea625b876284c3 0x12ce12080670965)) (q (w 0xecc3b04ab98562 0xece25484ab12de 0x1c4a079c3f701e5 0x15b406043f79556) (w 0x2aae11b8b948183 0x19fc56f8aef0ec5 0x904311861f0bea 0xf2c5f7461f8ada))) (q (q (w 0xea43de4ae78ada 0x222431584010cfe 0x222639286b7079e 0x2b7c33c865d08fd) (w 0x22242168b1909ae 0x11fe29e87250d6e 0xe9c30f8ae7125d 0x304384839108fe)) (q (w 0xb1427081389113 0x155c34e86cd06d6 0x2324200840d0f7a 0xe9c30f8ae70e46) (w 0x15b429886e70a7a 0x222405c839108fe 0x2dc2060c0c10e12 0x1f74175413989b2)))) (q (q (q (w 0x187e0b5826488ff 0x102412f852f0b35 0x2fa44f380f10fae 0x90429e80671212) (w 0x1da41538391102e 0x97e060872b0e32 0x97c06084b30e31 0x30439580cd04bf)) (q (w 0x20601880808183 0x2bb2047c441011d 0x2e245ef452f87d2 0x1f7650e8bd08faf) (w 0x111a26dc4a709b5 0x12a409c4447894e 0x205e0018ad28273 0x4ea414c5031051))) (q (q (w 0xb2c3fb413b8016 0x2a7c0038a3e9113 0x156428483c708d2 0x9f421182770a06) (w 0x156a497c2cb01be 0x12ac228455b8ffa 0x1ff616f882888a3 0x4ea1aac96f06a9)) (q (w 0x1004499413b82aa 0x14c41c885571053 0xa943e7496f8ada 0x20a64148b0a953f) (w 0x25be1208a9f12dd 0x15b45e48bef0e21 0x25be1e583a712de 0x2c6442c822b1051))))) (q (q (q (q (w 0xe4437c87a3085a 0x21f2414c56d0a62 0x10b42cd88590f1e 0x15b40cc87a301d6) (w 0x21f62168bbe8f47 0x25bc1fb87a31051 0x92c58681b487ef 0x1c9c1d547a38722)) (q (w 0x3ac2cd87a31053 0x129c25588ac8f47 0x1e8c1fb44ab901e 0x22b603180f08f47) (w 0x12ae1c8849d0955 0x12ac1d383cb1269 0xd621fbc3f70f46 0x203c12f406f80de))) (q (q (w 0x13a212fc3f70ed2 0x21c0a7435983f6 0x11f6506847c8957 0x25245808a290ec9) (w 0x7bc15a81f70dba 0x246432687ad0fea 0x168445f82d905b6 0x1da4075861b0f9e)) (q (w 0x166a3d1c2410e06 0x2dbc26e49358fca 0x10c421787a292df 0x14c412f8bed085a) (w 0x1da440783f70e32 0x13e445b425f87ee 0x31c36443f79782 0x137c5e289e08f47)))) (q (q (q (w 0xe44530842d10ae 0xfac29084a10ada 0x14cc403838d0802 0x14c41d383cb0596) (w 0xbec20a4a298ada 0x31c36a8a9f80ce 0x2b8c2f84a299452 0xb5c26b82e915a7)) (q (w 0x1f1c2168a1510ae 0x10041c8856d0482 0x1f8425b8531100e 0x21f2571c56d0596) (w 0x2b8c0dd87a30ada 0x1e8e060825f1452 0x1c42514c56d177d 0x201c2008391178a))) (q (q (w 0x1f1a571c56d0a62 0x201c2008ae310fa 0x97c1c880c70d96 0x1b8c2b680c10a62) (w 0x2c4c0dc47a38f46 0x1d74120806705f6 0xb2c4c481690e32 0x97c05c80c113a6)) (q (w 0x27f43fe487d8f46 0x15ac19e84e306a2 0xec0f682df1776 0x10c4217873904aa) (w 0x6ec3fb8277085a 0x21f40c5818d051e 0x2e44e982cb1312 0x1da4060853104be)))))))))) (q (q (q (q (w 0x29ea060c7a30e06 0xb7c3be41bb9066 0x10b458047a38882 0x125c26f802c8fef) (w 0x31c36547fd88a6 0x1e2c2bc8be09067 0x17ac2f7887d8f1e 0x33441480c095c7)) (q (w 0xa245e7425f84be 0x173212fc0c104be 0x1f72414c23f046e 0x203c0604ae78586) (w 0x306449825f0ed2 0x7b212fc58b0d2d 0x2dd24c7c2c3131e 0x5c44964aed8bfa))) (q (q (w 0x1744134492d80ce 0x1e0c075424f849e 0x1e0e1898a0484d3 0x281620c841f1715) (w 0x202a4fac9f50891 0xf22577c0d7073e 0xc3410f8b138066 0x14c434d87aa96df)) (q (w 0xb9455582e88d37 0x1cc06e812a8f57 0x2dc604481509557 0x2e26265830708e1) (w 0x2efe20c841f0d11 0x2eaa5e0c22103d9 0x87a5e2c419083e 0x172a5e4c453030e)))) (q (q (w 0xba25e7c2a9056a 0x9341334bd1846a 0xe64586859697bf 0xa4c0d08b210b66) (w 0x86401088ab03ee 0x1ea414180ed1536 0x179445f85d90f16 0x200c28986990d1a)) (w 0x35c32541f78496 0x17cb 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,25389360799403214108672004),(4,1026939476591943827),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(21,7674638256168252850309),(22,1121527164670107874),(46,125356472975401),(55,70620673229270291016286500107034165252),(61,56825896815999337094086789),(62,6174523440),(64,108313439338637),(70,8191286718314249896071),(71,113811198836890),(84,15237379927543069704211),(86,999887088206897294),(96,16979255381),(103,1950287892530503709),(113,995412076687171719),(121,1270067325613342747),(125,8117553784115428565140),(126,9224371956933029240979),(129,1441203012210237461),(139,6308397064),(153,8228238752157111845004),(154,7674638251220450508936),(156,4095641104608263618604),(157,5131994374424067021061754945863813),(159,1153060608264356014),(172,51509735019689016278429526242910945284),(173,1130524467044843668),(174,544968543817842724),(175,1531292598621872148),(187,10773132750418941878276),(188,10773348923201055662084),(189,732948758531360015135107252228),(196,828761848849604741),(199,810742502202318980),(200,1026915284316102788),(208,10847144907794660253702),(212,105014636109975),(213,126455112851590),(214,126455515504774),(216,886464203846024866999950450725),(218,58279955439669),(221,6174523409),(223,1153058409375236264),(224,279256165802983460),(236,1806001728584532012),(240,70126220951326327857029282),(243,1387199398966370324),(245,11363649245956354228265),(246,102266259734690),(251,4464571480832016187412),(259,130307430383781),(261,138554371514557),(269,24696447015),(271,8560320698775009263749),(275,3911137635074820390988),(276,8560329705973257404550),(278,16040902799),(286,175925887344657),(295,29139474219027),(301,102266662445202),(303,3088476),(304,860291444757594268),(308,51682885550100),(319,170428396429350),(323,72241878051680067519840390),(334,1135011022027194523),(337,9224227824150620029085),(350,1387177408264028189),(351,307041168527758110209454997532),(353,1139514621721690274),(354,1139514621251829917),(361,32988906012692),(366,12819202210),(369,59377789141040),(371,51681207746608),(374,887298196832829572),(375,896305396087570564),(376,950348591616016516),(377,124804368744580),(384,4612163455519065546834),(391,116561924366468),(392,125358017388676),(405,14899699823),(406,126457663250566),(414,1837526928123871308),(416,923326993851793540),(418,270242368673054728),(419,932334193106534532),(421,28522168428),(422,986377388634980484),(423,119860593524899),(426,15054200538293124767792),(428,1657385140105904173),(440,202317387915335),(450,15385147558008279416877),(453,1712272),(454,139104932700348),(457,186923084324932),(466,4161241141),(468,24698003497),(469,761166616981053492),(470,1531276106215890964),(473,126451018555440),(506,19864559654),(507,463918595878469670),(522,557064),(533,76170370389032406965518484),(537,1576312102623821902),(547,4021845121114304888878),(552,3689794720588882346055),(554,15436906723),(556,102762421355449467036540948),(560,16644513845),(563,128106796458149),(573,196819494387759),(574,1400676115538296870),(575,6308724784),(578,23689920560),(579,619042261483807790925434208406),(580,6308945990),(594,8449599696438547423365),(597,8191210148874247422097),(599,1396253339412054069),(600,1612356293946564646),(601,4026867732),(602,23623344205),(605,126457663250575),(610,14021128846212858257453),(612,13429788191944442740780),(617,130307430383788),(618,138554371571884),(621,4612176960270029504558),(622,1648378493358686254),(626,131407076245678),(638,18790645767),(663,9187514498681872752846),(665,1153060607526084765),(685,1153060607123431581),(686,1157556511042060466),(696,213856219611140),(697,6174507056),(698,216055242866692),(699,117661570228358),(700,3449113),(701,1751958533056086060),(702,222652312633348),(703,3557179421),(704,224851335888900),(705,8560329705974331129990),(706,15385147558008749203476),(707,180326685646918),(708,1387155418031472676),(709,3514460),(710,22079717484),(711,2695176),(712,3318029),(713,3350797),(714,3481873),(715,1769972931565568044),(719,1531279404348096532),(721,3514649),(722,170979897262150),(723,3318043),(724,3547421),(726,3252517),(728,3350821),(730,3252519),(732,486444291670458436),(733,3449129),(734,26391030841364),(735,51509735027116656624840287833053896708),(736,3547433),(737,1751958535203831884),(738,1769972933713313868),(739,2629652),(740,1571814550109012044),(741,1819512527466643500),(742,1842030525603495980),(743,228705197269062),(744,2531348),(745,1783483730447679532),(748,3547445),(749,202314367762479),(751,3449143),(754,3547447),(755,8191322747111268819079),(756,80273342496875),(762,3547457),(763,3252549),(765,3285359),(766,3318085),(769,3023177),(770,3481929),(771,2941257),(773,1824016129241759820),(774,3318111),(775,1783483732595425356),(776,756685010740740136),(777,1026900988382969956),(778,954843394345042004),(779,1134987379439861884),(780,76170886956420412948971652),(781,4161142804),(782,8117414157133615890579),(783,11363464594523139973161),(784,563000536660877332),(786,2293801),(788,3449175),(790,2293909),(794,32038674249289996760563716),(795,3210102802481974493222),(798,963850593599782998),(799,1035908187637710950),(804,37783433354932895502188564),(805,810728206269186100),(807,657604719426961424),(809,1878069770868924484),(810,563005482785480745),(811,3481957),(813,486445391383273513),(814,3383655),(816,3449191),(817,3481959),(820,37480722248671019093557292),(824,1031448572636463213),(825,8120664112),(831,3481969),(832,6247244619348885847475056300572676),(835,1860055372158091323),(836,1117012568181407864),(837,68726255165481),(840,3121529),(841,70126147164342885991891080),(845,140754468700333),(846,9445872513899271258316),(847,66524480446484),(849,8560320698774472663204),(850,127252061060280765404340294),(851,8120680508),(853,815249950523097250),(855,202318528946224),(856,202318528946193),(859,1035926876180766772),(867,972894631594852373),(871,1788117074863382532),(877,881501563282706316697627066372),(880,1585385830386122948),(882,1387177408666705956),(884,633900564269799409041410433186),(885,16913375373),(887,24698019948),(889,1121518367436087446),(891,1878056575655444533),(893,15906668685),(895,626473226892672726680956543029),(896,1837528577726980174),(898,1837526928325255246),(901,9335097462319832539309),(907,1333121018059104264),(910,7248248880),(916,1328620168083259436),(919,193536058826760),(920,1603474988169183309),(921,32039670540121858879045636),(922,64382089111547529435299997),(923,5704810525),(924,1116972980930379896),(925,68726725247036),(930,22012264489),(936,262474118076930293647676858374),(941,262460819450183666109136388100),(945,24696946729),(949,1135043461512937662),(951,1612476689999912967),(953,1540287703718486098),(954,1540287703248683087),(955,46733807820808),(956,1121523315976298665),(957,136354408792184),(958,1126021966526398639),(959,3416421),(960,8389361709),(961,180333263233032),(962,51682885550088),(963,169330495422517),(964,972895731106570438),(965,3383639),(966,1711436585125765173),(967,3383607),(968,2547993),(969,4161183764),(970,5704761397),(971,3416445),(972,564567156693471044646867304605),(973,175930249560109),(974,140754468847806),(975,71636714075510014758789289),(976,140753462083795),(977,16778911919),(978,188022797295667),(979,2883805),(980,20804255797),(981,1819630178432172085),(982,23623016525),(983,6936791011218812985484),(984,563017031013466204),(985,208915598884909),(986,20669964317),(987,169330361147421),(988,574473698510493251341944684678),(989,139104932954332),(990,8707854093673298853940),(991,1612349146651205702),(992,126039851868826056583192644),(993,1044961022799618212),(994,139104932823228),(995,51683221233746),(996,139104932921560),(997,990910679572709445),(998,990909030104334357),(999,4026925076),(1000,9335174019656951980114),(1001,222653050953734),(1002,3416405),(1003,6789217066326523355284),(1004,3514721),(1005,1612345298024652847),(1006,6936804533563708219540),(1007,28790276104),(1008,140754468831420),(1009,202317521887277),(1010,27716370470),(1011,4026925064),(1012,24696963117),(1013,169328347742228),(1014,13578389044424064073776),(1015,3023207),(1016,991324),(1017,3375198),(1018,32039854985043497118449708),(1019,137454457053279),(1020,959370087072440467),(1021,4026925097),(1022,136904701681871),(1023,959366236432547868),(1024,71637267518359673010102420),(1025,66524010545172),(1026,3407964),(1027,9445872513898734067869),(1028,21476401200),(1029,9335025395928627650708),(1030,1603340847750209572),(1031,92915846799445),(1032,105015844151461),(1033,3416373),(1034,972895731307806868),(1035,1396277519539568659),(1036,507921),(1037,30528992889958886600376340),(1038,9224407986827613700246),(1039,50583239688212),(1040,3514709),(1041,139104932921528),(1042,1153058409375244457),(1043,3449209),(1044,224857241894961),(1045,1153058408234655928),(1046,8120680496),(1047,9335052421375286984858),(1048,1531270607113969684),(1049,756690505009790997),(1050,563017027187785757),(1051,563017031751532604),(1052,753672),(1053,1445688469291941908),(1054,21475328041),(1055,1121523864994226360),(1056,21476286524),(1057,162730942472230),(1058,1711436586065690677),(1059,4161142822),(1060,153935184723973),(1061,180326685581382),(1062,32039854985043497118474284),(1063,46733807820820),(1064,22013321286),(1065,3449161),(1066,2892105),(1067,140754468847838),(1068,140754468716734),(1069,76472122102460217629556876),(1070,9298203974172413624516),(1071,76171071437359852419358856),(1072,563017029939593276),(1073,3023145),(1074,959382182505381981),(1075,68727664771132),(1076,76170886956420413016080517),(1077,169328817643556),(1078,1603349094557589540),(1079,139102919516317),(1080,95668787273862),(1081,9335097462319832735908),(1082,170428463489062),(1083,1333121018595975206),(1084,180324605132841),(1085,140754468593854),(1086,231474914320391),(1087,27918057564),(1088,753684),(1089,2810167),(1090,103374521194786397276774420),(1091,7674638254518985392264),(1092,1139511872942481555),(1093,423388948346847302),(1094,1139534965237235890),(1095,202316515500080),(1096,10920927384338228887560),(1097,8120885333),(1098,1387177408264028180),(1099,7382859870),(1100,1585406173834477756),(1101,279256165802983444),(1102,114861087508179586625601596),(1103,1612349146651058246),(1104,2531609),(1105,1153058409375523029),(1106,62870636653085369849487502),(1107,1860047126156468294),(1108,1121523316177813670),(1109,1540401502701559815),(1110,18790645777),(1111,66497856833787026402869393),(1112,69823804902881143901438114),(1113,4612140935870520262664),(1114,13577925161566407082053),(1115,391858252256002086),(1116,24696963089),(1117,1711436586065240109),(1118,3514697),(1119,3547417),(1120,120411020517526),(1121,202317522313293),(1122,22012280873),(1123,1531279404817883156),(1124,1531279404817883218),(1125,98966516178965),(1126,8389304373),(1127,218254266122244),(1128,990910129816453128),(1129,1265540635704983572),(1130,4095654618156864553036),(1131,18790817812),(1132,1603350193733673028),(1133,999901932352151702),(1134,1026919676791791668),(1135,6174588996),(1136,851279847053607069),(1137,109413085282471),(1138,828761849185280148),(1139,1657525880748818510),(1140,169330495365156),(1141,3800421139086496530452),(1142,2695260),(1143,1878069769795043388),(1144,28522168368),(1145,7248511024),(1146,4026695697),(1147,6174588936),(1148,21475344431),(1149,55531511914566),(1150,9224371956933029675165),(1151,120960977617053),(1152,18791604244),(1153,4697784328),(1154,8117553768722064375948),(1155,11275468809),(1156,4697956372),(1157,2302044),(1158,6174179336),(1159,208915598762076),(1160,9335097462319832473764),(1161,4161060872),(1162,1661888742552166470),(1163,1531270608053706820),(1164,3481897),(1165,77380587633858429014261917),(1166,2433032),(1167,47834259308564),(1168,47834460635156),(1169,4058770141607484588068),(1170,1950105371452784676),(1171,3375196),(1172,1153060609605869629),(1173,2809948),(1174,454892702778335252),(1175,1139527816062607517),(1176,2793492),(1177,50583239802900),(1178,18858000422),(1179,18790645765),(1180,18790916101),(1181,20804182054),(1182,972894631594008597),(1183,1711436586065633340),(1184,8117414164280441471121),(1185,1071983720074371111),(1186,972894630654935133),(1187,1121523316177961144),(1188,815247201609728157),(1189,881479806750528373025441333284),(1190,1328620170566623308),(1191,626464157218722869561577939092),(1192,1044962122310688903),(1193,140753462124734),(1194,1022420481855627428),(1195,22013321257),(1196,1022418282630906004),(1197,1067447680156934276),(1198,1135011021691650204),(1199,13209309965288424849455),(1200,137453853196399),(1201,1612345298226176038),(1202,1130533264211607716),(1203,1153043562075881634),(1204,1135032458745126981),(1205,140754266480735),(1206,16644513833),(1207,33551602663459632861003820),(1208,11363649242107861958661),(1209,3023129),(1210,118209647976595),(1211,3547144),(1212,8120999977),(1213,20804255763),(1214,1121517267924459668),(1215,140754468659390),(1216,1117015317564457080),(1217,1540401502702059582),(1218,6493974569610130817159),(1219,1711436585125773371),(1220,9150431836806961201300),(1221,991273),(1222,227055460081702),(1223,77380587498728999716487330),(1224,118761685926086),(1225,9335025395928627847325),(1226,188022327394323),(1227,563005483322056712),(1228,8117540287063797440645),(1229,188023401275411),(1230,111233277801779255799259144),(1231,13503516604398070734887),(1232,180326685646889),(1233,170427658084359),(1234,24698003566),(1235,1657465417340780654),(1236,53199119357155448965939336),(1237,3014763),(1238,202317388046415),(1239,1117010915222388856),(1240,208924121587772),(1241,1711436584052031547),(1242,75264155684703894810968198),(1243,1139542110049312935),(1244,20804149295),(1245,30528992813381748808515604),(1246,14020966716625669029933),(1247,208915598639163),(1248,68726255484988),(1249,114861087508179586625798212),(1250,1612345298024915023),(1251,991252),(1252,3088392),(1253,991240),(1254,139104932782255),(1255,1603340847884836932),(1256,2515281262251981704483687591100420),(1257,1116978477548609557),(1258,3911137636724087832652),(1259,8120508436),(1260,990910129817288852),(1261,21476384830),(1262,21476401341),(1263,111224938720502347601068036),(1264,1026940575633997924),(1265,108312969494662),(1266,1135044561695654078),(1267,216195324518236168),(1268,3088713),(1269,8117535783463230546077),(1270,1612349146651205719),(1271,1121522215793655977),(1272,2891784),(1273,981902380337037398),(1274,7382745136),(1275,216198623388811272),(1276,999917329072046230),(1277,4161241108),(1278,9335169515514481582200),(1279,262474421489161483201370275844),(1280,1477236207812411397),(1281,8412688192243149996164),(1282,9335047913926496157736),(1283,24696946705),(1284,1026940575633998021),(1285,68916815471344631917691028),(1286,2941239),(1287,139104932954300),(1288,770056),(1289,26391030841352),(1290,139104932839614),(1291,14027423943),(1292,193522435866653),(1293,262470492369526738817648836612),(1294,103366442524835),(1295,1130504673687797908),(1296,4161241138),(1297,7859209291242790887558),(1298,1711436585126035547),(1299,20871364656),(1300,9335174023513229402274),(1301,1153058958997176526),(1302,1153060608264618190),(1303,69823657410009289765077124),(1304,66498484090639526938181777),(1305,3022856),(1306,22012264465),(1307,193536058843204),(1308,2293767),(1309,1603350193599430733),(1310,999917878962176071),(1311,130307430326404),(1312,1612482187558142031),(1313,8560081976655523119113),(1314,170431214927919),(1315,6287809451552326234636451158573060),(1316,120411020517574),(1317,208915598762037),(1318,3407993),(1319,131407277514886),(1320,3088478),(1321,1540353673946349638),(1322,1035920279111000104),(1323,4612140928724499922964),(1324,9445858993754137485446),(1325,991326),(1326,563001636642512956),(1327,7248510993),(1328,51683221233749),(1329,14942362657544404156492),(1330,196819494387791),(1331,3022940),(1332,7382728752),(1333,55531511914516),(1334,1049447026616762533),(1335,140754468790447),(1336,68915560935102388437680260),(1337,9335178527112722612397),(1338,990912328840544404),(1339,8560320698774942154901),(1340,1121526065091354820),(1341,21475344401),(1342,7859128219301800099880),(1343,136905171460325),(1344,1153058409308528824),(1345,208915598770235),(1346,6912925775),(1347,995415378645082268),(1348,27917795378),(1349,1603340847884836900),(1350,51683221266519),(1351,8389353559),(1352,8389238844),(1353,1711543788650594349),(1354,13578389044424063524912),(1355,8120680501),(1356,1126026915805282482),(1357,169328817643540),(1358,990910679573217413),(1359,6778691625),(1360,18790916125),(1361,574468863360720706075104714918),(1362,188023401275474),(1363,9335178530960543547549),(1364,227054990278726),(1365,66498779238544706290983045),(1366,972895731106570390),(1367,195719848419405),(1368,972894631594926228),(1369,111234605192738378271522860),(1370,1612420065151172678),(1371,1153058409308528856),(1372,29139809837076),(1373,34088082022438),(1374,999917878962176135),(1375,130307430326444),(1376,999917878962151559),(1377,1121518367436087431),(1378,1040453574143393927),(1379,71637304344289428509073540),(1380,1130540411641463015),(1381,2293777),(1382,8191322758109539254407),(1383,9335097462319832473769),(1384,990910679572709523),(1385,176478999117872),(1386,1040457421158785193),(1387,138554371571901),(1388,999919528296767623),(1389,1121523315305283753),(1390,2695489),(1391,24696963113),(1392,1711436585126035509),(1393,21542658055),(1394,1648378493358686247),(1395,76471347307691621823561876),(1396,12684566590),(1397,2883807),(1398,178677753569324),(1399,1139529467276009619),(1400,139104932790456),(1401,126035018141776923609833493),(1402,126457663250599),(1403,70126147164367078200475797),(1404,175930249560117),(1405,18791178293),(1406,1044962120431952038),(1407,981901280825409620),(1408,137454457438383),(1409,71335183677961894102401192),(1410,71335183677961894706446504),(1411,180326148710470),(1412,227055460081726),(1413,77380587633858430155210914),(1414,227056332455986),(1415,1139547610493132969),(1416,13578389044424063524881),(1417,8117540287062857785477),(1418,125358017388679),(1419,114861087508179586625536036),(1420,139104932970718),(1421,950360688592978068),(1422,111225750692527104674349132),(1423,59152836575139768046038293449271525420),(1424,30829305680793252013326340),(1425,6174425126),(1426,382840057213919282),(1427,6247229764068414440926157362839558),(1428,32039854985043494433767428),(1429,180325746073668),(1430,1153060608667254963),(1431,954848888547090453),(1432,116558701961237),(1433,8744747577974843482260),(1434,71939646596761015184359593),(1435,103915929854108),(1436,8560329705974398263431),(1437,1783483732931043404),(1438,6308741137),(1439,8117526774614708363397),(1440,1387137825308483604),(1441,1071983720075411495),(1442,208924121587765),(1443,2535563670948496279323450487980076),(1444,136349106503689),(1445,1071984270166999175),(1446,1387212600152334356),(1447,13578389044424063033392),(1448,24763727889),(1449,3910993494593413103620),(1450,180326819881028),(1451,626467786025566774630070681732),(1452,207263780880446),(1453,32039854985043497454092332),(1454,1603336999258267693),(1455,68726255485013),(1456,1842030525804879918),(1457,13578452015094321233961),(1458,981897982156111924),(1459,68727597342768),(1460,7382482992),(1461,162730942472228),(1462,227056064061522),(1463,70126147164368727669645445),(1464,8191286718314249896081),(1465,1441181021038223381),(1466,222108462866476),(1467,195720251220053),(1468,29058646069),(1469,6174523452),(1470,76472970796814341418229908),(1471,1135026966690889852),(1472,8389435477),(1473,140753462124766),(1474,180326282944580),(1475,463926293131092053),(1476,9335083949870810767524),(1477,981897982156013608),(1478,14564360279),(1479,59243416400319521383055493),(1480,309517049676330112222100832300),(1481,1387176309222187044),(1482,1819512527668027438),(1483,756690507694317608),(1484,114859316620739711664037924),(1485,188022327492615),(1486,1603338098971279396),(1487,140752388079727),(1488,68727597416507),(1489,6494042131851214160008),(1490,783720904035377307),(1491,626464157218677832465591206033),(1492,14315123785353289572356),(1493,981897982155915292),(1494,77380587633858429484122274),(1495,860291444824621213),(1496,9335178522163913654445),(1497,1387164214124494893),(1498,8120680495),(1499,991279),(1500,10847144917140509089798),(1501,224855832305670),(1502,207263780978695),(1503,9335169515514951745656),(1504,860289795288826018),(1505,96723511441683680269336624),(1506,9335047913926496059420),(1507,8560329705973257265287),(1508,8560329707623531487365),(1509,563005484933226578),(1510,123625874464640312400822276),(1511,1819512527667970077),(1512,175926021578769),(1513,9298203974172413362340),(1514,70126147164364328347664516),(1515,3023169),(1516,1139547610224754860),(1517,1657461567574024388),(1518,68726255444053),(1519,1387141674538803220),(1520,1540401515654209543),(1521,9445872513898667016349),(1522,64381941429492603098791988),(1523,32038784961280735921094660),(1525,9445872513899338244253),(1526,6308569108)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752834,get4 s2752834 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752834 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d7230ec0d70c39 0x2fa624c84e7088e 0x8c417081e7038d 0xbac37f84ea83cf) (w 0x15ac26b8be903ce 0x11241f9842d0862 0x204c14685310896 0x17cc2d0867f0b3a)) (q (w 0xb5c45f864d0b46 0x64c3d482db05b2 0x3ac2cd878f0506 0xcca0f3c24b138e) (w 0x684225831b06a6 0x10c42e987f50b6a 0x7c4175428d885e 0x1b3a37fc2af04d6))) (q (q (w 0x68400088ab051a 0x28520d0c5d30b6a 0xa363d482d715d6 0x193414681e70e8d) (w 0x3ac2cd88bf0f1e 0x53a0f3c9c70182 0xde41bb822f174a 0x9440f981a0974b)) (q (w 0x1e2c140828513f6 0x22fc32685a10c0a 0x3ac2cd878f1372 0xb5c57588588343) (w 0x19342b68bc30342 0x3ac2d188bf0be6 0x6bc0f3872b0e4e 0xce20d0c9c708ea)))) (q (q (q (w 0x2fb41b7842f06aa 0x173412080671212 0x2d043d482d905b6 0x204c3c786050cfe) (w 0x3ac2ce859b0b42 0x2d3a0f3c7690e32 0x19341464b418a62 0x3ac2cd878f117e)) (q (w 0x79e4e381a103ce 0x168c2b685f31785 0x271c395824101d6 0x6860d081e70e12) (w 0x174c2be85b5102d 0xa3624d828a83cf 0x6e248dc4231235 0x5c1764b4f96e6))) (q (q (w 0xc34183834f0026 0x5c17883c696e7 0xd3c009800d1412 0xcdc17c8a1a9413) (w 0x1642be4a1b8672 0x16418d87849787 0x1cc07a861497d3 0x1f2a5f7c1250256)) (q (w 0x1f2e033833907da 0x5ae0b8816b02b1 0x19c5f8c91d0371 0x24642f98b4e97e7) (w 0x19c07785a10b46 0x2f8c57f4bf58482 0x5ae125816a97c7 0x2fde2988a6f1235))))) (q (q (q (q (w 0x239e336870111cd 0x15d42c083d10896 0xe3c17a8b2b177a 0xf2c1f6880b0792) (w 0x108c05e80c90172 0x1f6445e868d0f16 0x144c34a867f0d2e 0x15d42c088e69657)) (q (w 0x10c41e1838f177a 0xf2c2258a5b07da 0x1a5433f86970fb2 0x15c10c8be691cf) (w 0x19cc13181b90366 0x239a02bc24105d2 0x2f406480b908ea 0x6ce06286dd0a26))) (q (q (w 0x2eac26f8441095d 0x17940d98419083e 0x31436e85130d32 0xb7c11741b38a62) (w 0x13840d18245010e 0x1052131c155174e 0x1c62257c2f500c6 0x12bc3618bf504c6)) (q (w 0xfb41e48b2b0e06 0x108c05c84750796 0x15a0d9c1a10366 0x17042fa80bd0192) (w 0x2f8459085130d32 0x92c3d482830432 0x1a342f288bf0f16 0x1d0c3a385130d32)))) (q (q (q (w 0x32423a80c10366 0x2d3a02bc1a1017a 0x1b8a0d9c5f50b82 0x2c844c644af97ea) (w 0x2fa422482db0c82 0x259c152842d074a 0x2636298869b0aae 0x2cae26f84411631)) (q (w 0x1b245e28bf51319 0x2f406480c508ea 0x26d4257498d94de 0x2fdc008816302ce) (w 0x2cac2b683cb131a 0x2f8a257c0570342 0x29bc59582c5071a 0x1b442b685310dda))) (q (q (w 0x68406280c1095e 0x239c287405780ae 0x30c05d80b908ea 0x1cac060871f0342) (w 0x10043f844af80ae 0x15c39584af11cf 0x263620f8b64895f 0x2c4438482630d69)) (q (w 0x22f43ec867f0f96 0x14c428786970d2a 0x1b3439584230dce 0x68405c83cb095e) (w 0x68602b80c10e3e 0x10b4131c4d7112d 0x2c2c25b89670f3a 0x1b9c29e87bd0d36)))))) (q (q (q (q (q (w 0x10644c644af8a62 0x14345958a6f095e 0x15c38f81a10ada 0xe5c1e841a18182) (w 0x26361cc83d0895f 0x1fd25a7c155174d 0x90423f4ba78822 0xd6c1bc8012977b)) (q (w 0x2f8e12581ea978b 0x2f9e07588a11535 0x166c409878b1109 0x202a442c0eb0b3a) (w 0x13dc4a54bf98172 0xe74285494b871e 0xf1c057825a97f7 0x28fc1e04bfd8a16))) (q (q (w 0x7aa5ffc553153a 0x7ae125865b1252 0x15fa2c7c58f066d 0x13dc23e457f8496) (w 0x13ec23ec8b70506 0x6644b143f787ee 0x324455857c8cb7 0xb6c16c85cb017a)) (q (w 0x1ea45d989c701de 0x176445f85e50496 0x1454346878b0d32 0x24a61288634916f) (w 0xfda4b1c19907ed 0x2ca2600c1990632 0x2a944cd8a65072e 0x229c16b8b9e9807)))) (q (q (q (w 0x30163468b59173f 0x235a4c7ca6f131d 0xd3c17848d391a6 0x1e2c189898294df) (w 0x64c2cd84930f1e 0xf52603c91301de 0x1a34602878b085a 0x3026208844a980b)) (q (w 0x274243cc31910f1 0x10b42b34c0b8186 0x303e05d88ce981b 0x19ca50eca1d0dcd) (w 0x8fc5ba4c118482 0x412609c2eb05ca 0x22fc06180f1003a 0x1c5445b401d8b52))) (q (q (w 0xfc4a583d28187 0x3ac07780b913a2 0x16b414b801d02ee 0x22fc2088b3b0fea) (w 0x1c2082c42f0862 0x7614b8107003a 0xb9406181050895 0x1dfc34c85f50e2a)) (q (w 0x1f64346878b0d1e 0x8fc5e785130d2e 0x19fc29e8a95046e 0x3024218860b0d2a) (w 0x296c21786970fb2 0x1c638a85130a62 0x19cc17482b516e9 0x144c34c85f50e2a))))) (q (q (q (q (w 0x2f3c00e82e4820b 0x41411b823f0fea 0xcf42c980710802 0x296c218842f0c16) (w 0x1c542988b111812 0x1f6434c85a90bea 0x144c34a867f0d2e 0x37c5be401d8e22)) (q (w 0x30c38440718846 0x2c44359815500e2 0x19fc00e86cb0a62 0x144c34b86950fb2) (w 0x172420b401d8e22 0x136418f87be8187 0x764c5801c820b 0x19fc34b87d91529))) (q (q (w 0xc12083c5170d2a 0xa5e19b833100c2 0x2d8c26e81d10cd1 0x17e433682970632) (w 0x2c7425485c30b8a 0x19fc34b88bd052f 0x17e22c9c5170d2a 0xcac0f645a98ae2)) (q (w 0x2c0425b84cd09ce 0x101c222432b8a62 0x2f3c60945c5885e 0x17d408382370b93) (w 0x1c5430585310d32 0x145c34b87d91812 0x302452d84310b26 0x115c060853d0b8a)))) (q (q (q (w 0x145c34b87d9003a 0x2e4580894e820f 0x26c075871300ee 0x13bc19882310632) (w 0x1cbc1ab835300aa 0x1fc430880c30106 0x5541f68aef094a 0x14c42118b110d66)) (q (w 0x14f437187150d96 0x7428680c10796 0x1f6445e8699117e 0x145c34a867f0d2e) (w 0x10bc218842d020e 0x2d04608401d94b6 0x1a5c3ec801d0482 0x7628b86950cfe))) (q (q (w 0x2f3c083c2db11f1 0x164e30584a59826 0xc122e2c03d119d 0x17e619b83310046) (w 0x2cea334c2d90b2d 0xd4c336c5f90bee 0x22f43f888b78662 0x233a4a5c50f0d2e)) (q (w 0xbfc17c8b3b132a 0x1e2c18c876f0662 0x1a5c45e868d0cba 0x182c5ca8c128edf) (w 0x2a566048592929f 0x30a577c3191809 0x160258ec4e706ae 0x11225a0c0c9017a))))))) (q (q (q (q (q (q (w 0x233c6048b639676 0xf225bec01f0176 0x37c21189930f3e 0x22fc550479f87da) (w 0x252a550c5170d32 0x229c25483190ede 0x2c84528868d0632 0x32405e82db1156)) (q (w 0x3ac3d480ef0506 0x179400e81af0182 0x1a343c58699117e 0x2a9a4a5c24b0a2e) (w 0x1b323cfc2cb0f3e 0x2df248dc6e71236 0x19fc34b87d91356 0x68435b4a518d2a))) (q (q (w 0x2df6346878b07a6 0x1a5c3ec8b1d0895 0x1b644b086950cfe 0x25ec16b8b7d0f3e) (w 0x10bc52880050732 0x7c52d842d0862 0x14f407580ef1156 0x7428680c10796)) (q (w 0x1a6445f85e50a62 0x252c28b868d0f16 0x1e7e3c5899a803b 0x11e627b83cd08f1) (w 0x11aa4a5c9a508d5 0x25861c4835f06b6 0x23fa4d2c7d3179d 0x17c50048ff873a)))) (q (q (q (w 0x3ac3e985c89403 0x15d43e9893694a3 0x29422bac5b30b6e 0x81c13d4b1d97c2) (w 0x24dc2be42078ab2 0x2e44e349378fa6 0x15462a88b0496fb 0x7aa234c46904f5)) (q (w 0x196c33385d90a62 0x1d7438c87650e56 0x170443b41eb803a 0x1cac32d81990cce) (w 0x196e3ae87190eca 0x7ac14584a11045 0x7ac2b6865a83d7 0x2fd448441eb803a))) (q (q (w 0x258c38c465b8632 0xa0243bc319003a 0xb5c27d8479141a 0x2c6450a87d109ae) (w 0x258e18c8489085a 0x17cc2c9487790ee 0x10bc2d182f9141b 0x284407784150862)) (q (w 0x7ac2ad86d700ce 0x21dc38987570ec2 0x7443b87650ada 0x2efc1b684dc83d7) (w 0x8742e685590cee 0xa9415a82a9096e 0xba4175876315be 0x193432385f50cfe))))) (q (q (q (q (w 0x19de29882410ed2 0xbac5e782191085 0x1a142fa85c105d2 0x182c58082c30fda) (w 0x30242168431085e 0x1da423a86770892 0x7429882410e06 0x19f442987ca8cef)) (q (w 0xb2c55384b70ec6 0x14c41e5842301be 0x1f2c33b86dc8f97 0x7ac0d0801d0e32) (w 0x1f2e12e81a08cef 0x181448c82411339 0x10bc14b48778cfe 0x231443b844906de))) (q (q (w 0x181433f864d0e5e 0x14f407785a1117e 0x281214bc0670182 0x1a6c4c7499d9656) (w 0x68414b86e3133a 0x3ba0f5c1eb0cee 0xd9410342978b42 0xf242808509154e)) (q (w 0x24bc165851d1326 0x7aa103c42301be 0x1f9a0f5c6770ada 0xbec32946778482) (w 0x26ec27d881a8ca7 0x144234dc17105f6 0x102c41b46918d22 0x1aa433f89aa9037)))) (q (q (q (w 0x1db420587b08d53 0x12a425684a70ada 0x22fc0d980f08f63 0xe561ca83ae931f) (w 0x27023adc1950eb5 0x5cc09c499d8826 0x1dfc3318a8b13da 0x14ac1e986270c56)) (q (w 0x12e42a2898709e6 0x1a843288a3b0632 0x3243ad82828d43 0x12324ddc24b017a) (w 0x2942471c48f11c6 0xbaa545c0ef00b2 0x59c2854b018486 0x3043904b0582ca))) (q (q (w 0x18c35c4b2b8e3e 0x740608614979f 0x30163bf89ce97eb 0x27c24e7c2fb139d) (w 0x8c1d849f180ce 0x193445f80cb01e2 0x23fa011c6430faa 0xc8c24648ff8836)) (q (w 0x7c0754c1189be 0xc841fb4c1581de 0xadc1a24321833e 0x30542c042398472) (w 0x17bc3c7857912f6 0x2c243f943458bd6 0x30542e280ee8fe7 0x179445f897b050a)))))) (q (q (q (q (q (w 0x10c419e84b50c9a 0x8d42e985cd0fe6 0xb9417482b70556 0xf45944235951e) (w 0x10c460a80ef096a 0x15e43ec897b050a 0x17bc2f9878f1612 0x8d654782350bd6)) (q (w 0x171654989bf0ba5 0x1124225888f13a9 0x26fe29885588fe7 0x2ca622984970919) (w 0xcf230fc2bb0c3d 0xf431a4c17880a 0xa1460a80ef04a2 0x25ec45f8bb50502))) (q (q (w 0x18d628986990bca 0xf7a5dac50907bd 0x6260cc2ef05e2 0x102c209861513d6) (w 0x19ac2644c1b8802 0x125c23744c98b9a 0x307e18c8488983b 0x1a82610c13909cd)) (q (w 0x25ac1ea46a1889e 0x2d1a4b5c78b114e 0xbc42f4b478576 0x1e2c3db8aa490bf) (w 0x3ac2ce859b1026 0xacc0ae4c23818a 0x309602e870e82bb 0x1c7c46e87450e11)))) (q (q (q (w 0x1a6c27b859e984f 0x58c0b384909853 0x10ec21a8b649857 0x1c8400e8b2a985b) (w 0x1bd424b8bd2985f 0x5840ee853d0d16 0x11bc37a4bd382ce 0x30ce2b6813e9863)) (q (w 0x2c1261ac2410c21 0x290c3714c378736 0x13b456f83370462 0x1a5c45e816302c2) (w 0x160a521c6950cfe 0x160e0b381630022 0x30da61cc4b90bf1 0x126437a4c378a62))) (q (q (w 0x30f618b83309877 0xd3a61fc4cb08e1 0x20021a7c4350876 0x200621285590996) (w 0x184a3efc7df0cc9 0x10b41ef4c419382 0x28f62168a3c9887 0x2872622c3750659)) (q (w 0x1f0a623c2a50566 0x2b7a3e1c16702c2 0x89a624c0671466 0x2f644f68707081e) (w 0x19e41f982a50cba 0x13b44fa8a6905d6 0x5430986fd03ba 0x10ca4fac0110016))))) (q (q (q (q (w 0x2e42625cb750c1a 0xa945ec8707081e 0x11241f98c4b05ca 0x19743ec89ed0896) (w 0x1bf40ee86790d06 0x4400580150c26 0x30cc4ee8a0e9723 0x2e4427384b90e0e)) (q (w 0x78c4fa823f046e 0x2c00a863f0c26 0x275422449dd8022 0x1f644f688c30896) (w 0x17c42f9865d0cfe 0x134c461c9dd0bd6 0x18fc272833f06da 0x77424e849b0c26))) (q (q (w 0x78c008800b002a 0x135c62486e30dfa 0x1f6439882269893 0x1a3c34b876f0efe) (w 0x1fc452d850f07e6 0x1c0a3b7c44f0dfa 0xdb4269876f1186 0x115c37e81dd067e)) (q (w 0x1f6457544d388ea 0x277438385f31632 0x1dbe22b84b70972 0x27d423d823f1721) (w 0x1a1433c85f50cba 0x113c22b876f09ce 0x78c23a84d309ca 0x10c4297863c8edf)))) (q (q (q (w 0x161c2248615085a 0x299433288bd0fb2 0x54269876f062e 0x113c23a80110016) (w 0x11b43e184d489a7 0x77424e8b190ccb 0xba23b7c16702c2 0x1f0e12088c515ba)) (q (w 0x19c60b381610ce1 0x15a42b785310ad5 0xb5c21684d71187 0x27d637e822693bb) (w 0x139452185871875 0x1bb44fa836d06de 0x78c2988c370ad6 0x22f452d83f3085a))) (q (q (w 0x2b7c37182d70d2e 0x1a5433f84e706ae 0x2fd431e87f10a2e 0x27d600880150016) (w 0xb6417a8b850fe9 0x1c1c25c86f508e2 0x8dc25b835713ea 0x277427684e7047e)) (q (w 0xfcc37e816702c2 0x1a5c45e87f114b6 0x1ce428b86950cfe 0x277600880150016) (w 0x15044d6c9ad0fe9 0x1a9c37e8ba1081e 0x8fc34a867f07e6 0x1a642fa82e9046e)))))))) (q (q (q (q (q (q (q (w 0x18b413d49f58a2e 0x5943058b950dce 0x290e15286fd02c2 0x30dc30985870dd9) (w 0x2e1427382f50ce2 0x2c00a837306de 0x30dc30a46718022 0x18f43388a430812)) (q (w 0x8dc4fa870717ea 0x22fc45e867f05d2 0x1a5c34a83f30bea 0x145c52d87f10d32) (w 0x4400580150d4e 0x27d661a8b688ce3 0x31242c187d10c7d 0x14c458c8b05071e))) (q (q (w 0x4400580150796 0x134c61847d1885a 0x135c0b381611892 0x30dc516833f061e) (w 0x18f4216856d1632 0x18fc33887030fa2 0x134e008800b002a 0x126c18987c30c21)) (q (w 0x2c00a848f092a 0x1f0e0b381630022 0x2c00a849b13e9 0xf5c58249f58022) (w 0xf5e61585310f92 0x134c3e184d713ea 0x2c00a87d10c7a 0x134e33887030022)))) (q (q (q (w 0x135c4fa83d70b05 0x100446443d78f86 0xc3c23885530c26 0x1394273833f096e) (w 0x78c0b3816109ae 0x1bb4008800b002a 0xd3c4ed838c8fa3 0x18f461b87d11632)) (q (w 0x15b4582838f0ee6 0x19fc1eb863f0a62 0x191c2fa87d50f16 0x112432686430c82) (w 0x44005801509a6 0xba21a7c6710e06 0x2c00a8289186a 0x311c17243d78022))) (q (q (w 0x17d457c86e707ae 0x1c1c33887030c9a 0x1ffc13c43d7869e 0x134e0b0801102ca) (w 0x2be42f5878f0f51 0x1f461a787070ee7 0x1bc4464cc010c21 0x1ffc269897d0512)) (q (w 0x104c20087d10dce 0xf5c225840b0c2a 0x54005834f0e0e 0x134e33887030022) (w 0x160c451839b0ab9 0x1be43e184d713ea 0x112c205861509a6 0x1c0c1a7870707ae))))) (q (q (q (q (w 0x2c0b280150ce2 0x228a1a7c1670022 0x59c0b2802d0aba 0x17437343d78736) (w 0x126c24b861117a6 0x134e008800b002a 0xf5c2698c370e0d 0x1bd21ebc3cb0df2)) (q (w 0x30ac18988fb0cca 0x285438384d30816 0xf2c1eb86ed087e 0xb5c0b3816103ba) (w 0xf5e1a789dd0df2 0x19c14bc877052d 0x125c308861309a7 0x1be41eb8583136a))) (q (q (w 0x58c008800b002a 0x58e1a789dd02ce 0x2c00a82891191 0x248437641678022) (w 0x9e416a80b901be 0x7743738167143a 0xc640f4816102ca 0x17ac3cf88ce82cf)) (q (w 0x163c4a78b3b00be 0xc845478489150a 0x2a4418c86fd05b6 0x30cc38381670566) (w 0x11d41a782d713ba 0xf120b3c1e302c6 0xc4404e814f0216 0x1b8c327876f02aa)))) (q (q (q (w 0x163c02a806700c6 0xc4c622837f0702 0x1b2429783df067e 0x14a41258835087e) (w 0x18541f4839b160a 0x18f46198707119a 0x4400a800b02ce 0x11d41a782d713ba)) (q (w 0x310204ec1e302c6 0x1bb4116840b0ede 0x45408680df029e 0x311c50e827905aa) (w 0x5840b281dd0512 0xb5c619870703d2 0x1b9c0f1816308ea 0xd3c4ee843f013a))) (q (q (w 0x5400581670c7a 0x1cbc3f9409d8022 0x25dc304864d0d0a 0x27430880670482) (w 0x5400581670dfa 0x194c43f400b8022 0x334614409d8816 0x4562028a24821b)) (q (w 0x204c3bf880d12e1 0x9044f3416182ea 0x596513828082c7 0x2dd20b3c68b0c95) (w 0x310a0bacc13056e 0x7762868a5b07de 0x135c0f1c43f1631 0x112c323867f09ce)))))) (q (q (q (q (q (w 0x15b425b85570802 0xbbc0ee8689141e 0xd1c1d3853105e2 0xa94005834d0682) (w 0x2df44ec41dd85ca 0x1e9c00582ed03d3 0xb5628b86970fb2 0xb5434483e91321)) (q (w 0xbc417781dd0c2a 0x2c1a68341068e 0x1a741958a2a83bb 0x1124200842d165a) (w 0x19fc1a083470896 0xbc4285856d0be2 0x1f6429882f30016 0x1ce2195c1dd0be6))) (q (q (w 0x17bc413832b0a26 0x306c22541dd83ba 0x1f6417282b30c96 0x144c34c86970bea) (w 0x77430b800b05da 0x217424e86108657 0x194c17489e10482 0x112c32686430bea)) (q (w 0xd1c17983e90c2a 0xbb460d834d0682 0xbbc4c886170016 0xcac34481dd05e2) (w 0x2c1a0834d068e 0xfa44668614869f 0x27ec363861487af 0xf7c21684450816)))) (q (q (q (w 0xb942f987d907ae 0xbb41a7864b0566 0x77430b82f105de 0xd341a3832b0d12) (w 0x2f0a0eec00b0682 0x2dd407580ef017e 0x8c3268781117e 0x17a41f486150896)) (q (w 0x774005843f1832 0xcac3f887388657 0xcae00582ed1836 0x172c609823f06b1) (w 0x3bc01e80bf0afa 0x19fc1418c1501d6 0x1a542fa85e5117e 0xd3e2f485130d32))) (q (q (w 0xd3c1acc2d50c29 0x15ac39c824909ae 0x185c2988a150a16 0xb6c16c843f0656) (w 0xb5c00582f105e6 0x12fc2a1432b83ba 0xbc41778990869f 0x23341ac44458016)) (q (w 0x192c22283d70e72 0xb5439c43598656 0xb5c1ac8617142a 0x3344e342d583ba) (w 0x192c16a861507af 0x185c50a87390656 0x10fc0ee82d706b2 0xb562b6897e83bb))))) (q (q (q (q (w 0x25ec14080591251 0x15e42ef80ef182a 0xba411f86348657 0x2fc065857c86b3) (w 0x150e1f483c4888b 0x4822fdc5fb0c75 0x2e44a2463b80ee 0xaec0b98b928c7b)) (q (w 0x1ffc1e3464f9176 0x2c8c332c4010826 0x208c2ae86170492 0x126c24685230326) (w 0xbbc17682f3136a 0xeac30a828905e2 0xd041a381dd13e6 0x9742f4800b069a))) (q (q (w 0x1a76170832a8ce3 0x1e0447982130c8a 0x19941fb89c10896 0xbcc42e86130972) (w 0xeac30a82f105da 0x18fc18c825d0bd2 0xd1c0ee89f30ce2 0x185c005834d0682)) (q (w 0x1e2c32e8c028427 0xbe419089270d8f 0x12e422785b905fe 0x127430986650632) (w 0x1854338863f0426 0xd1c0ee89f30756 0x9742f4834d0682 0x185c00582ed05e2)))) (q (q (q (w 0x1b2624e885c8427 0x14c42b6842d1455 0x18fc10986f9983e 0xd1c0ee89f30ce2) (w 0x84e005834d0682 0x8a424b82970c25 0x184403382ef05e6 0x18fa338c00b0426)) (q (w 0x7744f986711802 0x2c1a68341068e 0x1842109c2130c22 0x194c2e74671901e) (w 0x17a434586708b9f 0x7744f980c10c2e 0x2c1a68341068e 0x17d4159883c8ce3))) (q (q (w 0x18fc3088aa50c5e 0xbcc42e8497093a 0x84c325839105da 0x7744f980c10c2e) (w 0x2c1a68341068e 0x1a2c33886128d17 0x1782338c2130c96 0xd2e26b82830696)) (q (w 0x126c0c9848d0496 0x192c0ee82ef136a 0x1b2430984b90426 0x2c17683410a7a) (w 0x2db4350468b85e6 0x7744f9868b0c7e 0x1b24309834d068e 0x2c17683410a7a))))))) (q (q (q (q (q (q (w 0x84c32582b305e6 0x14c40f28bfc8d17 0x1ea421182d71866 0x18bc61185e51756) (w 0xbc417682f307a6 0x68431f83190c96 0x19c430a868b0c2e 0xd1c0ee89f30426)) (q (w 0x1a2e005834d0682 0x2cec46780591205 0x16e417f82f90732 0xc6425c8c1f09ee) (w 0x16420088f68d43 0xcf405c8581078e 0xbe417f8a850d42 0xe6427b85e90b72))) (q (q (w 0x27cc18c84b9072e 0xbcc364861303ba 0x19c430a868b0c2e 0xd041a382ed05e2) (w 0x12322f4c00b069a 0x26d424d81930696 0x184c25c85e90c7e 0xbb417986170d92)) (q (w 0x2c1a081dd05de 0x307a1a5c68b09f6 0x1be431f45e9885a 0x27cc109834b0342) (w 0xd341a0834703ba 0x84c0b3434b8016 0x18fa0b3c34b0c22 0x217431fc4970cb6)))) (q (q (q (w 0xbcc29e816713c2 0x18440ee89f305da 0xd04109864b0696 0x59e005834d068e) (w 0x185c0f5863f16ad 0x18541a5861102ce 0xbcc109864b0ce2 0xd1c0ee89f305da)) (q (w 0x59e005834d0682 0xbc417683ed0dc1 0x1a5c3ec88930c2a 0xd1c0ee89f30a1e) (w 0x1ce4005834d0682 0x13cc1e9416782ce 0xbc629b8bfa8427 0xd062fa88bf14a1))) (q (q (w 0xd1e4bd87a90009 0xd2e22787db12bd 0xd3655884670789 0x1e5c5cc446784fa) (w 0x193432185d90c7f 0x18fe409863e8c97 0x19c640b894d1319 0x93e05e8171049d)) (q (w 0x1a2e18c8aa90ca1 0x112421784311529 0xf1c32687a68d43 0x105407782f5117e) (w 0x19c1208bf08d93 0x10c418a87848dc3 0x1bf62168bec8df3 0x234a0b1c0b902c5))))) (q (q (q (q (w 0xdc58947038496 0x2941bd809a8e0f 0x192e325844a8edf 0x1e7e43588a101dd) (w 0x2da20e0c2b30381 0xc6423e47c38482 0x10c4244447d8332 0x67c49a80ee8fa3)) (q (w 0x85c240419f80b2 0x17840b284f70cc6 0x67452282db0c6e 0x12061cd854282cb) (w 0x304a2a1c0bd1641 0xdf45b946378afa 0xe6c51783e307f2 0x12341c183de8fb7))) (q (q (w 0x1fce5e382288707 0x1ffe033891d1121 0x2036210841b0019 0x7ee0fd81f50ce5) (w 0x48243fc0591395 0x2ee2059c0ab0166 0x572394c2db0e52 0x2f845dc415d8496)) (q (w 0xb6414185970b66 0x4aa448c28105b6 0x307214ec123053a 0x10dc5b948bb88a6) (w 0x234e20d83c29193 0xf0a47dc30d171d 0x190a481c39f01b2 0x9aa067c64d019e)))) (q (q (q (w 0x226a135c1f303e2 0x112a48ec24b018a 0x27c422449218826 0x24a65c18494924f) (w 0x1cb416b85e91429 0x76c4ed8bd88bd3 0x166c0ce8a511236 0x25ac1fb83210bd6)) (q (w 0x14c439385e90d6e 0x115c23a872d0ada 0x17a40d087248bd3 0x22dc60f45e98e5a) (w 0x25ac2ff86410896 0x1c941d387270d6e 0x15b429885e90342 0x127414541a18e5a))) (q (q (w 0x1cb42b6882b1146 0x2ab4072825a8bd3 0x10642858b650542 0x126c5ff8455083e) (w 0x20ac45185310516 0xe6c1f4872d0ada 0x107c5ff482b8bd2 0x285443d843516ca)) (q (w 0xfa41cd85e91056 0x17a6396856d0a62 0x6862f481a10e41 0x28ac120842d05cd) (w 0xb9e19f836314f2 0xd240df849709c9 0x6fe0d782e70852 0xc3c02a80070f71)))))) (q (q (q (q (q (w 0x114c17a83630eee 0x1c2424e8acf08e6 0xb5c13081ff037e 0xa9438f856d0a62) (w 0x1ef40808b3703c6 0x6845958a0f0a1a 0x29e409f41bf8e5a 0x21ec21a8b6506c6)) (q (w 0x15b459b81bf142a 0x14343de81a11656 0x6fe080872d141e 0x2d9421d84e31631) (w 0x1b345f582c5083a 0x14343de8a0f037e 0x2cac2b685310dce 0x259a0dfc72d0342))) (q (q (w 0x30b450a8b190456 0x15b437384cb099a 0x78e39681a11656 0x2c6414c822b03d9) (w 0x98416a42e7942a 0x80c1738c2d084a 0x2cac3738a0f037e 0x14343de872d0342)) (q (w 0x1f0440241bf83c6 0x2c2c16281e38802 0x2caa173c56d0a62 0xd8e39681a1139a) (w 0x1b9c17387370d99 0x6fc38f88dd0e46 0x6fe1b181a10e5a 0x25fa173c7d90cb1)))) (q (q (q (w 0x15b40d08b2b037e 0x242c45641a18e5a 0xd8e2068880837f 0x28bc07380e51831) (w 0x17a6590827e88e7 0xfa41ef83130b1d 0x10b449346598736 0x1c2232cc0670cb2)) (q (w 0x1dde34288bf0c4a 0x1d8a0f9c1f305c9 0xd9442f46038c06 0x1ee60c3846d08de) (w 0x13ba3dec9530059 0xff428547c18476 0x2be05580af07c2 0xfec3ed80b50a15))) (q (q (w 0xe6c05783c3078a 0x2b6419640af88a6 0x16446743fb9492 0x20c0a543fd80be) (w 0x20163d087888fb7 0x20ae1f4839b07bd 0x89a3bac7750fe9 0x245a42fc4490806)) (q (w 0x126459c42f785ee 0xca41f148a388a6 0x12e4602867a87c7 0x3745f248ad8d62) (w 0x1bcc05582ee916f 0xf8a177c82b1586 0x23761cd83e381ce 0x241247ec41b11f9))))) (q (q (q (q (w 0x20c05049058836 0x245e29b8a2a9217 0x215a48dc30d13b1 0x14c42b38b0b0456) (w 0x2e1417a81e8926b 0xf2c3938a5b13aa 0x1a5c45e83510802 0x26b24a2c72b0a2e)) (q (w 0xbbc4be494d846e 0x253e1cd83e9153a 0x1b9c200843f128a 0x15bc3778562928b) (w 0x2b32377c53d0972 0x10fc1cd895381ce 0x1bbc09d872c92bf 0x29c0ee891b0e46))) (q (q (w 0x4041d389c7000a 0x17c02a86950cfe 0x1c2403186b500b2 0x22dc28789c900ce) (w 0x251447f8b6512be 0x100421f894f0e56 0x14f42b7413b8dce 0xdfc58385630186)) (q (w 0xfcc09d83e70626 0xe6c1d3872714b6 0x143c34b88bd0202 0x100421f894f0e56) (w 0x23fc5b2836d0dce 0x89c52d413b928a 0xdb420786ef880a 0x14dc2988b650e5a)))) (q (q (q (w 0x1cac1e587270276 0x1b9c200843f129e 0xf2c113413b928a 0x27c09780a48a6f) (w 0x3fc4df82cf0412 0x139c11883ff096e 0xdcc4478b650712 0x1ad402a853706da)) (q (w 0x19fc52d8b111392 0x1a5c34a85310fb2 0x101c20885170e5a 0x1cac1cd87270826) (w 0x1b9c200843f129e 0x3fe09d86cd128a 0x120209dc3fd0c1d 0x214c07580b910a2))) (q (q (w 0x112c3268645117e 0x1cac415831301fe 0xffe1ec856a8413 0x14de3bf87971139) (w 0x1ad625c84e70cf6 0x1b362298499159d 0x1b9e0188367061d 0xa6614c81ff1781)) (q (w 0x8606480211005 0x135c5a148039092 0x22761208adf036e 0x223245bc0c50da5) (w 0xc2c61f488d8742 0xe24a2c18d001a 0x19c33b495f81b6 0x25de02a89ca92d7))))))))) (q (q (q (q (q (q (q (q (w 0xbc626f82f10025 0x25fe06a80db02cd 0x264638680c10e1d 0x11aa4d6cadf0e35) (w 0x3043a949b596e6 0x2b1c45d49cd8e8e 0x125c2298b73136a 0xdac1b38a7893b7)) (q (w 0x1a642f288aa86d7 0x7824eec68d0f16 0x2e6a4f3c4ff0a72 0xd1a4fac28109f6) (w 0x3ac1428c150086 0x1a6445f85e516b2 0xa045dc828293f7 0x1c94229889c943b))) (q (q (w 0x2b7c613831308ee 0x210c03381af066e 0x170445e867f0482 0x145c34c86970d2a) (w 0x2ad42b54843874e 0xa1244ec52909e2 0x53a2d2c3910b4a 0x12645e44a2581ee)) (q (w 0x23f61ce88fc9487 0x23ea264c4a70991 0xc8c1c148fb81ba 0x201621d88048707) (w 0x1f42400c5311001 0x5545f747d1862a 0xdee1bd8ba49553 0xa722e2c90f0b89)))) (q (q (q (w 0x8f2487c6eb1666 0x340b3423d856e 0x2b1e07c80f5156b 0x114c56a818517a9) (w 0x25760ed895c959b 0x2b3e29583f30a8d 0x3aa56ac3fd01dd 0x3bc02f805913a2)) (q (w 0x2b7620484030816 0x3bc02c8bbb01d5 0x29862058a60960b 0xa0614a82930501) (w 0x2b6a149c0d715a1 0x743a042958512 0x13242734ad18182 0xd3e1a9834e95b7))) (q (q (w 0x53a588c2c5154d 0x2b407a81210532 0x27c64f8844a815b 0x2c4e38d801d0e19) (w 0x1e52591c8930ee1 0xe444754b2b85ae 0x203e3b6880e91d7 0x1052301c6031341)) (q (w 0x13e449249a180ce 0x5c4086869b0c46 0xb6431a410d819a 0x109a0e9c1d703a6) (w 0x75e093814b07f2 0x109e38d8a9f0ebd 0x135c0338a331359 0x2c8c3b3842714fe))))) (q (q (q (q (w 0x300438d44278e36 0x196c3b34623884e 0x188e40786228cb7 0x27aa34dc8cf16c5) (w 0xd5c399480f8846 0x249617d83b10b3e 0x10c421784b50679 0x19c43b49ad8892)) (q (w 0x6844bc872a90ef 0x210e421872a92f3 0x12e40d7877709dd 0x1d8a4bcc24112f2) (w 0x1c7a3b1c1af0eee 0xcda3bbc40b01fe 0x150433b4a33862a 0x29fc26b876314d2))) (q (q (w 0x6844bc82410e46 0x19de600872500ce 0x94615582511441 0xd163ec83451359) (w 0xba442385f30336 0xd142f9419b846e 0x26b41958644868b 0x66c128879b0b9a)) (q (w 0xd12195c7270342 0xcac2f585ef10fa 0x34a195c1a10e4e 0x3ac01e803f0b4a) (w 0x6000800301de 0x166c3c7878b13e9 0xae40ec85990002 0x1e6c17482e5046e)))) (q (q (q (w 0x1ada000c25115c6 0x1e2c4c140d388ea 0x1e0c45d41d98f1e 0x2dac0c981691152) (w 0x19c42985bb036e 0x169628d8a588b33 0x15f42e2817511f1 0x3bc05f805907fa)) (q (w 0x17d445f879701d6 0x16ee225864d0c86 0x16ea2e2c7770341 0x1c9c3b1c44b0046) (w 0x8243bbc71f0b8a 0x82621f81a10a1a 0xbf620582fd0b75 0x1e5c2a482e111e5))) (q (q (w 0x1f3a2ddc44b0c86 0x2e43c1c23f056e 0x100420783c90fea 0x136c17e871f0b76) (w 0x2a3c19582d905b6 0x1c840d087270fa2 0x1ba17ec2f50412 0x15242c8860b056e)) (q (w 0x17d41a0879702ea 0x112c32686430c8e 0x2b2c16d82d909b6 0x1be0778059182a) (w 0x104c20586710009 0x305402c806f081e 0x15e42ef80eb01de 0x2a3c3e887270c52)))))) (q (q (q (q (q (w 0x103c305406f8342 0x17bc32281750896 0x214c5aa806e8683 0xcac3e88a8f0682) (w 0x1c840d087270cee 0x2672104c2fd0412 0x104c2b942fd8572 0x265400245918572)) (q (w 0x16ec19780590826 0x1bc0758c1501de 0xd0426d86290af2 0x1f4454782d905b6) (w 0x68439386770656 0x2b7c2cc867c80df 0x16661208a7f09ae 0xe9c390847500dd))) (q (q (w 0x1c7a037c20907d6 0xfa42e281a116be 0x1d8c38f45bb8412 0x1c9c03783e90b8a) (w 0x237a037c2090342 0x16ec39145c5862e 0x1b6c1cc868a8b77 0x21e419a8a0107fa)) (q (w 0x113c393860f11da 0x130c2dc43358b8a 0x10bc1cb888a8987 0xcf42d883348b73) (w 0x113c39385c50986 0x23da19ac1a10b72 0x183c495899b07fa 0x16e419a82f90fa2)))) (q (q (q (w 0xff42c743358e4e 0x3ac0ba83468987 0x18bc2fa85e5117e 0x104c26180031336) (w 0x1c9c207860f0c16 0xcd60d08335080a 0xcd402f82ff1165 0xe9c3e881a1089e)) (q (w 0x16ec39083eb0d6e 0x1bc39287230412 0x16ee033858e866b 0x3ac11885910009) (w 0x18a42bc81cd1336 0x64c1a0805500be 0xc841fb832b0b1e 0x307c21784310e4e))) (q (q (w 0xe9c2dd8709093a 0x11e41e945bb8342 0x15a4314866109ae 0x147419582d70682) (w 0x10b4218842f0b76 0x8240d08727183e 0x8241e586b707d6 0x1be19a806f0e4a)) (q (w 0x1bc39083e90eed 0x13ba037c1a10412 0x15aa0d0c23f097a 0x826280838f14a6) (w 0xcae38f806f1085 0x1c8419ac0ff0fe1 0xcdc1fe8b3a88f3 0xf5460a89fe8b77))))) (q (q (q (q (w 0x198616d857a8b8b 0x5ea195c32b0e11 0x16b4467819700b6 0x5ee26087c080b7) (w 0x19d42fc831909b9 0x10bc59d860b0bee 0x267c13f45ad8862 0x1fd430589870cea)) (q (w 0x19dc18a88c48cef 0x85c2d68443080a 0xe9c39384ef09ce 0x1a3c3cb86990bca) (w 0x5ec34b87d9117a 0x1cac28986950cfe 0x26342d4417b80de 0x10c42fc89dd00c2))) (q (q (w 0x1a343c583151466 0x3b210bc697117a 0x16c0308339004e 0x263422184050c1e) (w 0x1a642e088bf0e4e 0x1f6445e868d0f16 0x1c2428982170d2e 0xa1202dc06f0e56)) (q (w 0x8cc0ca84ed043a 0xf34228868709b6 0x10bc59d85f70bf2 0x1c9c0bd821700b6) (w 0x1a642f2868d074e 0x1a5433f8697117a 0x1bc384872b0a26 0x144c34b87d9096a)))) (q (q (q (w 0x25e423c806f0e56 0xcac03787090e56 0x1cac19a8c2e80b7 0x16c396406180de) (w 0x1caa02dc32b00c2 0x2b72030c06f0fe2 0x34c4ca40ed946e 0x30544ee80050ce2)) (q (w 0x103c20989cb01d6 0x22fc3c580610816 0x144c34c868d0bca 0x1cb402d81af0e4e) (w 0x1bc39583cb185e 0xe64552867080b7 0x296c39540d38b02 0x3fc030417b80de))) (q (q (w 0x16e38f805b0e42 0x16c030c40b0fe1 0x2aca07fc06f0e56 0x223c1b982fb047e) (w 0x19ac2258add170a 0x19fc07f8b050f5a 0x1a5445f88bd0fb2 0x16c28986990d2e)) (q (w 0x1bc395817b0e4e 0x1be106895a80b7 0x245a022c0450359 0x2e448040ff8692) (w 0xff414085d282f7 0x1ccc1d7420d92f6 0x8761c084ba842f 0x8ce4aa8af704f9))))))) (q (q (q (q (q (q (w 0x1cfa140c40d0e91 0x2da142c01d1126 0x7b4309839d0536 0x224043808313c2) (w 0x7b205bc6f50292 0x21c4f088fd053e 0x1dc37a80890286 0x11044f0414380f2)) (q (w 0x53c14fc8ff0537 0x46c05b8143062b 0x43c0aa807700e6 0x10dc4f040b780f2) (w 0xb7405b410f887a 0xe1a05bc0770dea 0x23c4f04097812e 0xe1a08dc41b0222))) (q (q (w 0x134271822f0132 0x4c09e8099809e 0x21c08d861d0c26 0x1e403980b702aa) (w 0x11c04b414381f2 0x14c1ba80a2812f 0x8941158221012e 0x3e4009814302a2)) (q (w 0x46c30e81250c26 0x2dc039807902aa 0x106c07d4053810e 0x1e414f8052812f) (w 0xb74220814e80a7 0x1bd402981ed01ee 0x25c4f0808900ee 0x14e03c8155016e)))) (q (q (q (w 0x42c03c81550629 0x14c06b86130106 0x1dc37a82dd00e6 0x304530875e80a7) (w 0x1e4087874b085a 0xa8a029c0530e7e 0x14ec07e8259023e 0x20c4f081ed0c26)) (q (w 0x1dc37a8089010e 0x25e029807300f2 0x7b44f080990c25 0x28940a880f901ea) (w 0x55437a8097029e 0x14c039807900ee 0x14e37a807705ba 0x107404bc8cd0ebd))) (q (q (w 0x35c39f80d500b6 0x26441780968133 0x51c04480f513c2 0x16c06b873f0162) (w 0x233402d409981aa 0x1d7c162885a8163 0x35439f80990162 0x14c0aa86f501ae)) (q (w 0x1cfa04cc08701ea 0x3ee21080b7919a 0x3ec4f088ff016d 0x2384162805b0ebe) (w 0x21c04c81210246 0x14c0aa86f50112 0xddc4f0409981ea 0xa641fc80a106ba))))) (q (q (q (q (w 0x3f637a81210246 0x43c0eb80c10e95 0x1cfc0aa814b00a6 0x1094058875e8217) (w 0x52c07e811d0216 0x2c639f815500a6 0xa6404d8055022d 0x35c06a80b1024e)) (q (w 0x52c21680fd0172 0x14c0aa86f50132 0x1ea402d409981ea 0xb742cd82c70f1e) (w 0x2b404d805501de 0x2640a081450166 0x14c0aa86f505ae 0x2b61fc829a8133))) (q (q (w 0x23fc02d81b50e7d 0x22404389e111c2 0x1bd43ac80ad029e 0x12ac47040ad82aa) (w 0x6d43e3805b085a 0x2b4210873f0722 0x10040aa86f50eb2 0x2ac07281230e96)) (q (w 0x26407a805302aa 0xfe407d89e08157 0x238402d8089029a 0x52404382c50ebe) (w 0x2b637a815501ea 0x2b409180d7016d 0x2384162805b0ebe 0x1bd40558149010e)))) (q (q (q (w 0x26407a805302aa 0x1cfc21280968157 0x16c06b808913c2 0x4840a6814907f2) (w 0x2ac05981270f5e 0x14c0aa80f50132 0x25e600875680a7 0x2663aa86230e91)) (q (w 0x59a055c43501fd 0x2cba056c0dd01ae 0x1b42058c05b1196 0x1d32059c40b0826) (w 0xa143a540b795a2 0x11b418384d481f7 0x63c24b84531176 0x3fe027815081fb))) (q (q (w 0xbaa085c4971599 0x22d419c410f95a6 0x125c229802d09ae 0x4762cc870e8237) (w 0x21a4186836914f1 0x47e24b845316de 0x2c9a091c5990e19 0x1c6a092c267017a)) (q (w 0xde41c441438b32 0x51e185800c828b 0x59a0a4c1a315f9 0x27020a5caab0c3a) (w 0x180419c414d8566 0x17c17f80c902c2 0x10b41c783de82c3 0x173c04e8bcb0626)))))) (q (q (q (q (q (w 0xd840a2409d8816 0x137c1918804828b 0x6d617a8864831f 0x19220ebc2b70b99) (w 0x295c15984fb09e6 0x88625c82b3019a 0x25aa142c8e104ed 0x5c45f942998566)) (q (w 0xa6e14c82410ebe 0x2f41fe87d10c1d 0xc8c21e83e6853f 0xc2e25b8a0e8547) (w 0x1b2a067c0cf0895 0x2e437e431585fa 0x163a195c97d129e 0xcd60338927147a))) (q (q (w 0xcd21aec05d00b5 0xa1441943618736 0x9042c842858172 0xebe26986d506ef) (w 0x12e43bf8797162d 0x1146470812a87bf 0x11e620e842515fd 0x180a255c80d1539)) (q (w 0x12ee06086230972 0x188a29dc24b1129 0x3b20afc0c102be 0x1a0c45f88530fb2) (w 0x139c076c6850cfa 0x1722d4c2fb103e 0x173e1e585ad8b32 0x180e12b80d904f5)))) (q (q (q (w 0x20aa257c42f095d 0x270a309c323087a 0x192625c877f0f2e 0x19ae1cd83e90781) (w 0x1e2c30286711435 0x166c2d082f90f1e 0x1f4454780ef082a 0x1f5c4ac87788cef)) (q (w 0x2b5c119468381be 0x114c23688bb060e 0x1e8c1228aa28d0f 0x1f5c4f381a30292) (w 0x2c34180df02fa 0x2b242b5468b8936 0x1a2e144868a8d6f 0x16dc07587911439))) (q (q (w 0x1f44125860b053e 0x12ac50145b780b2 0x1bf62e689ac8deb 0x9944d882eb03e2) (w 0x204c3cb87d90bd6 0xacc2ee85e30f1e 0x211438085468e13 0x1e2c4d882130b9a)) (q (w 0x166c0f884310f2e 0x1e7c3f387850b3a 0x2c8401e804301de 0xb6c16c87090506) (w 0x2f412582b3074a 0x2abc1e945478192 0x1dfc3c7878b02b2 0x7c4218842f0c16))))) (q (q (q (q (w 0x1e14609859d0b36 0x2b8c077879f0fce 0x92c590803d0086 0x151c3b680c9017a) (w 0xe9416c82db035e 0x3bc5e18c12807b 0x178c3c785a30bd6 0x2f4125803d0506)) (q (w 0x6bc2a3876d0192 0xf612e805708ea 0x165414180410125 0x166c2d0857d0f1e) (w 0x18c40c8acb16ea 0x55401d814a8083 0xee3b68b750afa 0x1b12049ca270f51))) (q (q (w 0xee3b6803b0082 0x10626f84410d6d 0x1045bf84210075 0x92c04982d711fe) (w 0xf2c12e80570132 0x1b140aa8a308077 0x1045bf82430842 0x4c4094409391fe)) (q (w 0x1fe210807f0256 0x1b140aa80891351 0xb7403f8b7f0486 0x8c400588ff0126) (w 0x178c2d180ef00aa 0xabc01d82e10f52 0x2e424d803d054a 0xf2c04c80c9017a)))) (q (q (q (w 0x11d40d785470dbe 0xee12e8057018a 0x1b7c1a888ff16fd 0x10c421787b70c16) (w 0x2874021826907a6 0x2dd42cb80410b66 0x6bc23a876d0132 0x97402b83cb0936)) (q (w 0xa0c3c5859d1026 0xb6416d82d70496 0x3ac2cd878f0f52 0x204c2f986ff0a76) (w 0xec075859d0b46 0x22fc32686fc8077 0x17cc17282d905b6 0x614343403d8b46))) (q (q (w 0xf4256893f0eb2 0x1e5c14482950936 0x1d0c37e403d8b3a 0xb9416d82d9007a) (w 0x22fc32685a30be6 0x3ac2ce87d502be 0x173416d819a8127 0x141c3bc4131935a)) (q (w 0xa2406f87d704ee 0x56436c813082b3 0xa9415c82ab171a 0x126c58782950126) (w 0x1e0c07588bf0c9a 0x1e5c2f989bc8127 0x9a615b859d0b46 0x26b420786710b01)))))))) (q (q (q (q (q (q (w 0x1e2c3cb87d90a92 0x17cc571801f0f1e 0xbac3f385eb0bda 0x75415b823f0982) (w 0x4c200fc1af08ea 0x2b8c1a287d905b2 0xb6412841d58be6 0x66c10682e484a3)) (q (w 0x179445f80ef03aa 0x75612881310c9a 0xb6c0f3c1e716e9 0x3bc60a88ab03aa) (w 0x19042f288bf0f16 0x83612881310c9a 0x15ac189842d0911 0x5f4270814913ce))) (q (q (w 0x1b643a186830fae 0x126c00580bb017e 0xf2256c0b90512 0x140ac8c15054a) (w 0x7c24d8b0f0db2 0x16c14a83eb074e 0xae439d403d8796 0x834253803d0826)) (q (w 0xf623a81af003e 0x1640acc31b0b1d 0x83416b84ad007a 0x11d40d7805b003e) (w 0x104c15c8b7a807b 0xc6c34586d88637 0xf2c40c83eb0d82 0x83401e805b052a)))) (q (q (q (w 0x7e00f81af08ea 0x1de44ae850704ed 0xf6144849b161e 0x7e02d801f0125) (w 0x279c18987f70911 0x37c3eb817d0292 0xf2c04c800b0d06 0x24e24d8b0f0512)) (q (w 0x1f740a4c2a51825 0x2e402c803d0fa6 0x17d445f80eb01de 0x3054069403d8512) (w 0x17bc571878f0af2 0x101c2c9833d0bd6 0x18bc326844b1812 0x1f4404986df007a))) (q (q (w 0x16c587801f0eda 0x7e24d81af0076 0x126c22987b90215 0x24e121847e807b) (w 0x2852085c43f08e5 0x6be21a888d0542 0xa8629a82591531 0x2c7a18dc2db12dd)) (q (w 0xd0c4ed447f96ba 0xe74469448985e2 0x12b63d188e0894f 0x142401684df0de9) (w 0x1aac2ae45358a0e 0x1a8c45d454789c2 0x92c0b881c08a93 0x165e43688448b2b))))) (q (q (q (q (w 0x292421a8ad90b49 0x1a0e0d388b08ce3 0x30a345c2fb0e19 0x24d2351c44907e6) (w 0x108c36946ab8ada 0x1b0621f89348d6f 0x1bd604382df029d 0x1bd44a488e10c75)) (q (w 0x252231dc0d501ea 0x48637a812100ee 0x29ba37ec1d90bd5 0x2e5c38d4709801a) (w 0x20f438a8c128e3f 0xe745e2848c8e43 0x12361e183c90a0a 0xdf41bf85a50059))) (q (q (w 0x14141cd8b1b0aee 0x266407087070a02 0x21c21bec90302ce 0x137c2b28495044a) (w 0x8a4184851b001a 0x14141ce83c91636 0x266407087070a02 0x240c0b3837d052a)) (q (w 0xebc18a8710801b 0x8a44d0871a8453 0x37c17a8311071a 0xa5450183c104e2) (w 0x149424b800d000e 0xb1c1608682862b 0x159a160c01111c2 0x9ec536807f0266)))) (q (q (q (w 0xf2418883670582 0x1c6a099c00701be 0xb0638a870f041a 0x3ac3af88770b41) (w 0xbf438d42298452 0x26821bec7110d96 0x8a405c83c905ea 0x7ac612422986fa)) (q (w 0xe6c09982298452 0xa5418a85010a12 0x8a2099c497001a 0x169624b8315852a) (w 0x1a0e501850914e1 0x237434180df0b49 0x1c14a81330a36 0x1692099c497001a))) (q (q (w 0x141450180df07c6 0x125c00680070266 0x2a3c5ad82348267 0x1c6c35982510fa2) (w 0x24641fa42358e2a 0x8d403380ef0b42 0x6440fe81ef013e 0x69c02488e104f6)) (q (w 0x12444a883510326 0x1424282831106ce 0x37c50183c9091a 0xa5461281eb062a) (w 0x4cc00680070022 0x1572024c00d11ba 0x149c29083c304de 0xedc23441a788a6)))))) (q (q (q (q (w 0x9cc45d426f8a12 0xc1c17842738792 0x2ca40d3850904e6 0x4cc293804908a6) (w 0x2dcc1394049801a 0x19c11a4133928e 0x7f40f7809f01de 0x23820c8c27b0322)) (q (w 0x123c18a819109c2 0x144023804b0022 0xd9c1ad83510a0a 0x1c28483b70026) (w 0xf4c31788bf03d6 0xc9c1ce8133184a 0x124189800d0652 0x15920fec295071e))) (q (q (w 0x146c1148191175e 0x18bc45f81fd0906 0x29c461281eb07a6 0xa541db835b06ce) (w 0x12c18980070022 0x14242808329008e 0x4cc0098351071e 0x340248327073a)) (q (w 0xf2406f83148023 0xc9c1ce81330022 0x4600680490652 0x3402483290629) (w 0x12e00883c301be 0x114c24b81a7091d 0x12402880110096 0xca4249400d801a)))) (q (q (q (w 0x1d2c0338c068023 0x3402d40498e22 0xed41df8466801b 0x1460098ab48097) (w 0x34099c40113e1 0x251c14a8af106fa 0x27c41be419180b6 0x30943098050834f)) (q (w 0x69c0f58419083e 0x69e14a84010012 0x11b41da826d1531 0x114c2a5854f14f2) (w 0x16640d341fd892e 0x8fc08582c08453 0x8a438d86cb0b22 0x69c55b81fd023e))) (q (w 0x64414a84750016 0x2dca0c8c05b001a 0x114c24b885d0ffa 0xdc256827a834f) (w 0x13fc2828a03078a 0x37c29a84df005a 0x1fd8016 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,4612163447820806160391),(2,25389360799403214108672004),(4,1026939476591943827),(5,163),(6,9187519001182055604276),(8,8781695141207319298183),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(14,139102516093015),(15,136904701190231),(16,66524010323973),(17,194069977014277),(21,7674638256168252850309),(22,1121527164670107874),(29,1121523312150372405),(30,623997043955529872144346816681),(32,1121523866067919038),(34,126455515504777),(36,589329584920801359771988688958),(37,576946859428473731242563928245),(40,119860593524882),(41,1026907036569444452),(43,1139537711398051893),(45,1474612),(46,125356472975401),(48,8389599317),(55,130302598029444),(56,9335079439122209964189),(61,56825896815999337094086789),(62,6174523440),(63,64382863919840119001161876),(64,108313439338637),(70,8191286718314249896071),(71,113811198836890),(73,6308724753),(75,1035953265332379689),(76,138552828133500),(78,972895725401448533),(84,15237379927543069704211),(85,140752925188311),(86,117108525670534),(87,4685803661178187157829537433280644),(88,116560313417749),(89,116558702551133),(91,1139537163924217958),(96,16979255381),(97,307041169708493863709275947036),(103,50583239565341),(105,8296352372576066525234795949113348),(113,995412076687171719),(118,1661886542857805892),(121,1270067325613342747),(125,1139536064412590180),(126,5111783784083700717107889122377860),(127,8191250689517230866567),(129,1441203012210237461),(130,1612345298226176079),(131,2621487),(133,1040450275608117380),(134,55531041890345),(135,60480387776560),(138,208915598770267),(139,6308397064),(141,13578280955832709193736),(142,9187519006129723342934),(143,76171514154727767864418437),(144,4503160452175312940403766284419217),(145,9187519006129589125204),(146,762601289559132622183368818694),(152,12987070836124900868140),(153,1810473),(154,7674638251220450508936),(156,4095641104608263618604),(157,3911115110478942191625),(159,1153060608264356014),(161,9298280536465791582332),(162,16040730765),(163,1031444175261311109),(164,222122825195626),(165,66498779238544706290983046),(166,68726255484981),(172,5838536711),(173,1130524467044843668),(174,68727597342756),(175,186922815889428),(176,59380406329349),(177,81916368027656),(178,463918595072999471),(179,9798992004),(181,6287809437951726278513988089298948),(186,1819630179707600959),(187,10773132750418941878276),(188,10773348923201055662084),(189,18791702665),(196,828761848849604741),(199,1153048512697131215),(200,9187518998982830555188),(205,563008233376563247),(207,6912622599),(208,24696889389),(211,76171514154727767998636236),(212,105014636109975),(213,126455112851590),(214,126455515504774),(215,9335174021863760912571),(216,886464203846024866999950450725),(217,15975119085003753037832),(218,959382179283705925),(221,6174523409),(223,6174179345),(224,562984041838952484),(233,991291),(234,563008233376563244),(235,15089999660526044921902),(236,227054990180414),(238,118207298977924),(240,70126220951326327857029282),(241,76473745564572881177452612),(243,51509735024642287887993470808529879044),(244,990910129817288825),(245,1139536064345866327),(246,102266259734690),(249,175926021595181),(251,4464571480832016187412),(253,8121065517),(254,5050894465311373122947496552079517),(259,77682819084262887344480413),(260,12618644919139875610694),(261,138554371514557),(262,4612163456068821024808),(265,188024743452742),(267,6896281734222448145957669121867780),(269,24696447015),(270,15436669071),(271,8560320698775009263749),(272,68726255427637),(275,3911137635074820390988),(278,16040902799),(281,574473397238435683150463410340),(284,562974695184695304),(286,175930249420817),(295,55528894308371),(296,1024059),(301,102266662445202),(303,3088476),(304,860291444757594268),(305,16039903326),(308,154489773064237),(309,1387137825576951828),(311,71637304380335269904613557),(319,170428396429350),(320,1135023662652170269),(322,3732411555169747862148260462657557),(323,72241878051680067519840390),(326,1121524415823552692),(329,990910679572783251),(330,1121523315305259177),(331,6778331144),(332,8389042217),(333,138553766354985),(334,623988277361513036796581281932),(335,32039855025575893429035017),(336,9335092958719131476115),(337,1040449725517127830),(350,1387177408264028189),(351,307041168527758110209454997532),(352,9298122875835693498408),(353,1139514621721690274),(354,1139514621251829917),(361,32988906012692),(362,139104932782270),(366,12819202210),(369,59377789141040),(371,2924897),(374,887298196832829572),(375,75263823593770421912248452),(377,124804368744580),(379,186922681647181),(382,8389435421),(384,4612163455519065546834),(389,139104932561005),(391,116561924366468),(397,33551602663459633196646444),(400,6912925703),(405,9187469458837173714985),(406,126457663250566),(410,118761685925929),(414,1837526928123871308),(416,15495828030149601378367),(418,11843372703554908700678),(419,93694850352376715713495044),(421,1612464595372122159),(422,8597155632980245651604),(423,1711436586065436741),(426,15054200538293124767792),(428,175929981485118),(430,125350097354793),(432,118761685950505),(433,5704491028),(437,1121523316177870989),(440,202317387915335),(443,8388943901),(445,4239536171769933726358021562695837),(449,70126220951342823417462991),(450,15385147558008279416877),(453,1712272),(454,139104932700348),(457,186923084324932),(458,1531270607113715731),(466,4161241141),(468,24698003497),(469,761166616981053492),(470,1531276106215890964),(471,125354795573289),(473,126451018555440),(491,8120868917),(495,1878069770868719652),(497,1040450275608510599),(507,56630687875110),(509,8486502193434690511054),(510,26642366473),(511,9224444012877531635902),(522,557064),(531,9297915686063578996821),(533,76170370389032406965518484),(537,1576312102623821902),(546,222656809050118),(547,4021845121114304888878),(552,544748327599101491687795622028),(554,15436906723),(556,102762421355449467036540948),(560,16644513845),(569,8523395679932774629508),(572,9335047913376740253780),(573,196819494387759),(574,56630687711273),(575,59152836575139768046038293449472950318),(576,1121514519011033236),(578,23689920560),(579,619042261483807790925434208406),(580,2776768125545942607994230631449605991073636484),(594,222122824515613),(595,986407079945412756),(597,7969952822025702842501),(598,9224304385893638357149),(599,22951977047),(600,1612356293946564646),(601,4026867732),(602,23623344205),(605,55531176370217),(609,26642792466),(610,14021128846212858257453),(612,37480722248663321169739820),(617,827433),(618,138554371571884),(621,4612176960270029504558),(622,1648378493358686254),(626,131407076245678),(638,18790645767),(663,9187514498681872752846),(665,1153060607526084765),(667,15385147566807593812028),(669,169333179719700),(673,252555787978608090124245843972),(675,636373422033821126421806153890),(676,75264192600718290529656996),(680,636377653311096785366848798888),(685,1153060607123431581),(686,1157556511042060466),(696,213856219611140),(697,6174507056),(698,1328715823648489478),(699,117661570228358),(700,3449113),(701,1751958533056086060),(702,222652312633348),(703,434205),(704,224851335888900),(705,127558852722851),(706,15385147558008749203476),(707,180326685646918),(708,1387155418031472676),(709,3514460),(710,22079717484),(711,573448),(712,8389001245),(713,11806393638217872670749),(714,563005482919698473),(715,114861087508179586625478692),(716,136904701681705),(719,1531279404348096532),(721,3514649),(723,3318043),(724,4058770143256752332820),(726,1121523312955670569),(728,3350821),(730,3252519),(731,262474119257706579542868819977),(732,50583642497094),(733,99135828346033017207701522),(734,26391030841364),(735,51509735027116656624840287833053896708),(736,3547433),(737,1751958535203831884),(738,6937277362911205770398609581899794),(739,2629652),(740,1819630178432040989),(741,1819512527466643500),(742,1842030525603495980),(743,1121523315238150185),(744,2531348),(745,1783483730447679532),(748,3547445),(749,202314367762479),(751,3449143),(754,3547447),(755,8191322747111268819079),(756,6287799535338327721111094260973572),(762,3547457),(763,3252549),(764,12102523333613953056838),(765,3006815),(766,3318085),(769,959370086870974611),(770,3481929),(771,2941257),(773,1824016129241759820),(774,3318111),(775,1783483732595425356),(776,756685010740740136),(777,1121523315238412495),(778,954843394345042004),(779,1134987379439861884),(780,76170886956420412948971652),(781,4161142804),(782,8117526762517664342163),(783,11363757328498919055401),(784,563000536660877332),(785,138546787311701),(786,2293801),(788,3449175),(790,2293909),(794,66527567527980),(795,11806393621721171148804),(797,67102061439637713155416209),(798,972894630654484501),(799,15385147558008749203492),(804,1878069770868981828),(805,563000534983155748),(807,14020912673430744506413),(809,229256563826773),(810,563005482785480745),(811,3481957),(812,136903627808809),(813,9298194909239469056041),(814,3383655),(816,1751958533391728684),(817,3481959),(818,64383048409795003325325405),(820,1769972931901112364),(821,1121517267924459716),(822,812120705995205952547859300422),(824,75567051253922154973683897),(825,8120664112),(827,309517050119155558828463947780),(831,3481969),(832,6247244619348885847475056300572676),(833,564565947767534332578217754756),(835,41875732761690161406490861640885903524),(836,1117012568181407864),(837,954855486757838888),(840,3121273),(841,70126147164342885991891080),(845,106389383227685944030183428),(846,15532635925162337091628),(847,66524480446484),(848,1585442997809111069),(849,871547268268444391609893224476),(850,127252061060280765404340294),(851,8120680508),(852,3121259),(853,1139547609822363810),(855,202318528946224),(856,202318528946193),(858,563010433339392060),(859,9335047914476721061916),(864,1153060607593472162),(867,1022570512784414574521312395268),(868,117112082432008),(870,1139537714687090857),(871,1788117074863382532),(877,881501563282706316697627066372),(880,335908),(882,1387177408666705956),(883,14228693133),(884,633900564269799409041410433186),(885,16913375373),(887,37783396452455692985024588),(889,1121518367436087446),(890,999895335282360465),(891,1878056575655444533),(892,5839118344),(893,15906668685),(894,176477455302718),(895,1441321209106374676),(896,1837528577726980174),(897,29139809894420),(898,1837526928325255246),(900,8043730788922128744582),(901,9335097462319832539309),(907,1333121018059104264),(910,7248248880),(911,1134999475543580712),(912,222122825023548),(916,262474118261451777580300820486),(919,193536058826760),(920,1603474988169183309),(922,64382089111547529435299997),(923,5704810525),(924,1116972980930379896),(925,68726725247036),(930,22012264489),(936,262474118076930293647676858374),(941,32038674240281149647765508),(945,68726591029333),(949,1135043461512937662),(951,7637744768020833730696),(953,8389115957),(954,56826647010265992777535161801512435756),(957,136354408792184),(958,1126021966526398639),(959,3416421),(960,8389361709),(962,51682885550088),(963,169330495422517),(964,972895731106570438),(965,3383639),(966,1711436585125765173),(967,3383607),(969,4161183764),(970,5704761397),(971,3416445),(972,564567156693471044646867304605),(973,175930249560109),(974,140754468847806),(976,140753462083795),(977,16778911919),(978,188022797295667),(979,2883805),(980,20804255797),(981,1819630178432172085),(982,23623016525),(984,141303955152981),(985,208915598884909),(986,20669964317),(989,139104932954332),(990,9445854492903960535230),(991,1612349146651205702),(992,202317387636777),(993,7382482985),(994,139104932823228),(995,51683221233746),(996,139104932921560),(997,139103723774005),(998,990909030104334357),(1000,712783),(1001,222653050953734),(1002,3416405),(1003,6789217066326523355284),(1004,3514721),(1005,8191075029339883053191),(1007,24092655624),(1008,140754468831420),(1009,202317521887277),(1010,27716370470),(1011,4026925064),(1012,24696963117),(1013,169328347742228),(1014,13578389044424064073776),(1015,3023207),(1016,991324),(1017,8560329705973257404567),(1018,32039854985043497118449708),(1020,959370087072440467),(1021,4026925097),(1022,136904701681871),(1023,55528894308390),(1024,9334975842585475784852),(1025,153939748495365),(1027,9445872513898734067869),(1028,21476401200),(1029,9335025395928627650708),(1030,995412629462950021),(1031,9335020892328060952733),(1032,105015844151461),(1033,3416373),(1034,972895731307806868),(1035,1396277519539568659),(1037,563017031751475260),(1038,9224407986827613700246),(1039,50583239688212),(1040,3514709),(1041,139104932921528),(1042,1153058409375244457),(1043,3449209),(1044,224857241894961),(1045,1121518367436087494),(1046,8120680496),(1047,9335052421375286984858),(1048,1531270607113969684),(1049,756690505009790997),(1050,563017027187785757),(1051,563017031751532604),(1052,753672),(1053,1445688469291941908),(1054,21475328041),(1055,1121523864994226360),(1056,21476286524),(1058,1711436586065690677),(1059,4161142822),(1060,153935184723973),(1061,180326685581382),(1062,32039854985043497118474284),(1063,46733807820820),(1064,22013321286),(1065,3449161),(1066,2892105),(1067,140754468847838),(1068,140754468716734),(1071,106389383254713043849429068),(1072,563017029939593276),(1073,3023145),(1075,68727664771132),(1077,169328817643556),(1079,139102919516317),(1081,9335097462319832735908),(1082,170428463489062),(1085,140754468593854),(1087,991239),(1088,753684),(1089,2810167),(1090,423386197755600916),(1091,7674638254518985392264),(1092,1139511872942481555),(1093,423388948346847302),(1095,202316515500080),(1096,6937351691901946762943060154613800),(1097,8120885333),(1099,7382859870),(1100,1585406173834477756),(1101,279256165802983444),(1102,13208868660355175080006),(1103,1612349146651058246),(1104,2531609),(1105,1040457422433755271),(1106,62870636653085369849487502),(1107,1860047126156468294),(1108,1121523316177813670),(1109,1540401502701559815),(1110,563006585048694801),(1111,66497856833787026402869393),(1115,963856087936049173),(1116,24696963089),(1117,1121523316177797284),(1118,3514697),(1119,3547417),(1120,120411020517526),(1121,136355415572670),(1123,1531279404817883156),(1124,8449613206687674122437),(1126,8389304373),(1127,218254266122244),(1128,990910129816453128),(1130,4095654618156864553036),(1131,18790817812),(1132,1603350193733673028),(1133,999901932352151702),(1135,6174588996),(1136,851279847053607069),(1137,8781695141208057561256),(1138,828761849185280148),(1139,1810553),(1140,169330495365156),(1141,463918596079779860),(1143,1878069769795043388),(1144,28522168368),(1145,7248511024),(1146,4026695697),(1147,6174588936),(1149,69218862224589580804358277),(1151,14698586269),(1154,8080633258976881049740),(1155,11275468809),(1156,4697956372),(1157,7674638256168252833927),(1158,6174179336),(1159,76171071383303461140668564),(1160,9335097462319832473764),(1161,4161060872),(1162,1661888742552166470),(1164,3481897),(1165,8449599695888791535749),(1166,34088887427101),(1167,47834259308564),(1168,23623344157),(1169,4058770141607484588068),(1170,6896289168210393001981406527668228),(1171,770089),(1172,9445804949459097403558),(1174,454892702778335252),(1175,1139527816062607517),(1176,2793492),(1177,50583239802900),(1178,1153060607727730850),(1179,1824111782659244038),(1180,18790916101),(1181,20804182054),(1182,972894631594008597),(1183,1711436586065633340),(1184,8117414164280441471121),(1185,1071983720074371111),(1186,76473007717344430653874309),(1188,815247201609728157),(1189,13577848599273029533806),(1190,7464194161232339864679396426522668),(1191,9187478468785342161058),(1192,1044962122310688903),(1193,999917328870793351),(1194,1022420481855627428),(1195,22013321257),(1196,1022418282630906004),(1198,138551150108828),(1199,59244043621148172366184581),(1200,1044961022799651022),(1201,139104931864663),(1202,1130533264211607716),(1203,1153043562075881634),(1204,1135032458745126981),(1206,16644513833),(1207,33551602663459632861003820),(1208,11363649242107861958661),(1209,3023129),(1210,118209647976595),(1211,1122425),(1213,20804255763),(1214,1121517267924459668),(1215,99516339626118),(1216,1117015317564457080),(1218,6493974569610130817159),(1220,9150431836806961201300),(1221,991273),(1222,188022797295635),(1223,1950087778931122184),(1224,1139528367697362984),(1225,9335025395928627847325),(1226,188022327394323),(1227,563005483322056712),(1229,188023401275411),(1230,68726255222813),(1233,170427658084359),(1234,3910984488494408310790),(1235,1657465417340780654),(1237,3014763),(1238,1837662170403127383),(1239,1117010915222388856),(1241,1711436584052031547),(1242,71335183677961896652873934),(1243,1139542110049312935),(1244,20804149295),(1245,93695661991115305863421973),(1247,139104060407996),(1248,68726255484988),(1250,1612345298024915023),(1251,991252),(1252,3088392),(1253,991240),(1254,1139547059529613432),(1255,1603340847884836949),(1256,2515281262251981704483687591100420),(1257,1116978477548609557),(1258,3911137636724087832652),(1259,8120508436),(1260,990910129817288852),(1262,207263780380679),(1263,111224938720502347601068036),(1264,1026940575633997924),(1265,108312969494662),(1266,1135044561695654078),(1268,3088713),(1269,8117535783463230546077),(1270,1612349146651205719),(1271,1121522215793655977),(1272,753705),(1273,981902380337037398),(1275,216198623388811272),(1276,999917329072046230),(1277,1697904893912137756),(1278,9335169515514481582200),(1279,262474421489161483201370275844),(1280,180326685523973),(1281,8412688192243149996164),(1282,9335047913926496157736),(1283,24696946705),(1284,68916889267328125742186644),(1285,68916815471344631917691028),(1286,15790890358139135819805),(1287,139104932954300),(1288,770056),(1289,26391030841352),(1290,139104932839614),(1291,14027423943),(1292,193522435866653),(1294,11438305440068817715206),(1295,1130504673687797908),(1296,4161241138),(1297,7859209291242790887558),(1298,8191210155471317213326),(1300,9335174023513229402274),(1301,1153058958997176526),(1302,1153060608264618190),(1303,69823657410009289765077124),(1304,66498484090639526938181777),(1306,22012264465),(1307,193536058843204),(1308,2293767),(1309,1603350193599430733),(1311,130307430326404),(1312,1612482187558142031),(1313,1040457422299537541),(1314,170431214927919),(1315,6287809451552326234636451158573060),(1316,120411020517574),(1317,208915598762037),(1318,3407993),(1319,131407277514886),(1320,11807177273346980290566),(1322,1035920279111000104),(1325,991326),(1326,563001636642512956),(1327,7248510993),(1329,14942362657544404156492),(1330,196819494387791),(1331,3022940),(1332,7382728752),(1333,55531511914516),(1337,9335178527112722612397),(1338,990912328840544404),(1339,8560320698774942154901),(1340,1121526065091354820),(1341,21475344401),(1342,7859128219301800099880),(1343,136905171460325),(1344,1153058409308528824),(1345,208915598770235),(1346,6912925775),(1347,995415378645082268),(1348,27917795378),(1349,1441305819500363805),(1350,51683221266519),(1351,8389353559),(1352,8389238844),(1353,1711543788650594349),(1354,12987949038052439605277),(1355,8120680501),(1356,1126026915805282482),(1357,169328817643540),(1360,8120606749),(1362,188023401275474),(1363,9335178530960543547549),(1364,544757697290689814531754999892),(1365,66498779238544706290983045),(1366,972895731106570390),(1367,195719848419405),(1368,972894631594926228),(1371,1153058409308528856),(1372,29139809837076),(1373,34088082022438),(1374,999917878962176135),(1375,130307430326444),(1376,999917878962151559),(1377,1121518367436087431),(1378,1040453574143393927),(1379,927853683961716870),(1381,2293777),(1383,1711436584253612092),(1386,26644512786),(1387,138554371571901),(1389,911161349673182033794344271916),(1390,1261066176021831758),(1392,1711436585126035509),(1393,21542658055),(1394,1648378493358686247),(1395,76471347307691621823561876),(1396,12684566590),(1397,2883807),(1398,178677753569324),(1399,207275122548823),(1400,139104932790456),(1401,126035018141776923609833493),(1402,126457663250599),(1404,175930249560117),(1405,18791178293),(1408,21475328017),(1409,71335183677961894102401192),(1410,27449819221),(1411,180326148710470),(1412,227055460081726),(1413,77380587633858430155210914),(1414,227056332455986),(1415,1139547610493132969),(1416,76473782525628771802038429),(1417,6198664521646495924264),(1418,125358017388679),(1420,139104932970718),(1421,950360688592978068),(1422,846847712375011670240518324253),(1424,30829305680793252013326340),(1426,382840057213919282),(1429,12818489397),(1432,116558701961237),(1434,71939646596761015184359593),(1435,103915929854108),(1436,8560329705974398263431),(1437,1783483732931043404),(1438,6308741137),(1439,8117526774614708363397),(1440,224853684822022),(1442,208924121587765),(1443,309517049676330112222100889646),(1444,136349106503689),(1445,1071984270166999175),(1446,1387212600152334356),(1447,76472675441733133644497041),(1448,24763727889),(1449,3910993494593413103620),(1450,180326819881028),(1456,1842030525804879918),(1459,68727597342768),(1460,7382482992),(1461,162730942472228),(1464,8191286718314249896081),(1465,1031444175731146949),(1466,222108462866476),(1467,195720251220053),(1468,29058646069),(1469,6174523452),(1470,1220729),(1472,8389435477),(1474,180326282944580),(1475,463926293131092053),(1476,9335083949870810767524),(1477,981897982156013608),(1481,1387176309222187044),(1482,1819512527668027438),(1485,188022327492615),(1486,1603338098971279396),(1487,124831036608031949542965311),(1489,6494042131851214160008),(1491,262471399174571904334505017373),(1492,14315123785353289572356),(1493,981897982155915292),(1494,77380587633858429484122274),(1496,9335178522163913654445),(1497,1387164214124494893),(1498,999917878962077875),(1499,991279),(1502,6308724777),(1503,9335169515514951745656),(1510,123625874464640312400822276),(1511,116557896908809),(1512,175926021578769),(1515,3023169),(1516,1139547610224754860),(1517,1657461567574024388),(1518,68726255444053),(1519,1387141674538803220),(1521,1387164214594281513),(1523,4026966036),(1524,6308945927),(1526,6308569108),(1528,26391030824968),(1531,9445872503452903686301),(1532,9335025395928627650581),(1535,633901773896604304574244364498),(1536,6912925737),(1539,8781695141198728511496),(1540,23622950941),(1541,2515281262251981704483688128094214),(1542,140754267127903),(1543,1787944996394024964),(1544,1044962122311327951),(1545,222122824515644),(1546,2293765),(1547,15053106172380773466188),(1548,67103352950414751847989380),(1551,6912983127),(1552,111225160365186050079277100),(1553,56630687735837),(1554,1026938374932725846),(1561,1139547610358988974),(1564,99143871261569238558146630),(1566,180326819815492)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752834 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdc0258a1f0959 0x7f428d86830016 0xa540d3800900a2 0x108c06f841b0842) (w 0x14243d18734806f 0x146c01b83c50a02 0x2402881fd0016 0x37c20d8421034e)) (q (w 0x46404740378846 0x140c1a6827b0226 0x1440fe87a30a02 0x108406f81a70012) (w 0x9ea025c4230836 0x158c3d08503069a 0x2c02588e10882 0x14401b84df03fa))) (q (q (w 0x108406f81a70012 0x340c884230836 0x27438d400d80b6 0xf2c02e870d0e22) (w 0x12e02e8710806f 0x23e24b83cb00b9 0x1b2c5c582cb0719 0x14c439b818f0ce2)) (q (w 0x1a2c01b8af10ada 0xf2c025808f0e1a 0x125c02d8295001a 0x26445ee8426811f) (w 0x27c204ec70d0e22 0x44e06084270816 0x19c08982970e7d 0x23c612809d0227)))) (q (q (q (w 0x3402d829508ea 0x5c028408f892e 0x18041b88330813b 0x102c3b141198cf6) (w 0x1c3c4c88427031f 0x64623a87150e1a 0x64423a85990225 0x44e02d8295001a)) (q (w 0x64408985991849 0x44e02d8295001a 0x22ea0c8c7f307c9 0x2304517818d028e) (w 0x181419941a78ffa 0x4d448380ef0b42 0x1bac10082f5005e 0x95c23688bb1832))) (q (q (w 0xf742a3855d0316 0x6440d383130652 0x1ff401689610abe 0x114c29082950016) (w 0x23c0898295006e 0x23c3e4805b001a 0x125c2298548801b 0x137c21d8856806f)) (q (w 0x94c5cd8004811f 0x1674545411389f6 0x151c01641358bda 0x9f44ac8b1b058e) (w 0x5a45f8418b8a46 0x8ec0b68b6a8323 0xe3c60683d082db 0x6d419c41a78a02))))) (q (q (q (q (w 0x181432681a70896 0x166c2d088bf0f16 0xf2c00683eb01de 0x26b420780d2836b) (w 0x7f63c5878f0896 0x191c33f81a10419 0x182c39041a180ce 0x103c15b85eb0453)) (q (w 0x684225813103fa 0x1c6c3888251151e 0x19c02f80590e2a 0x11d454087d1036a) (w 0x8fc26084ea8343 0x1c6c3de82c109ae 0x11d42cd86790c4a 0x7bc10641b58796))) (q (q (w 0x19c38a871b1292 0x37c23a86c900b6 0x1ef4270805b0ab6 0x6d43c581a70b06) (w 0x156c06f81a10a3e 0x16c00683cb07d6 0x4c41a0879a8343 0x19342d185f30af2)) (q (w 0x19fc4d581a7917e 0x12140fe41b58b42 0x1c5402c82b7047e 0x18940778c150582) (w 0x2a3c3e883cb036a 0x24bc23a81b584a2 0x340d0851d07d6 0x1c6a0fec05b0796)))) (q (q (q (w 0x62c0b481fd0dc2 0x24bc28c858301be 0xfac02d81a10a3a 0x8a20c5c00d0796) (w 0x1441608351056e 0x14053804111fe 0x1c5438d8059151e 0x3ac31280ef182a)) (q (w 0x24bc0c585eb0b36 0x68428c851d0fa2 0xe9c080805b08ea 0x10600683cb07d6) (w 0x1460b688630f81 0x5b6497851d0ab5 0x2e2a020c01f0081 0x23c1658533071a))) (q (q (w 0x1c340c7871b0ada 0x16c387871507d2 0x16c2d6818b801a 0x69400841a18082) (w 0x4624d802d05e6 0x37c4bf8b3907d5 0x83627087d683fb 0x39c24341fd83fa)) (q (w 0x37c4bf83eb0abe 0x13fc2838505041a 0x2094144800d03fa 0x8360d0849b00b6) (w 0x36c06a801107d5 0x46006805b01be 0x10b422483df0c85 0xffc2b587550e96)))))) (q (q (q (q (q (w 0x5a459a82a50596 0x2564472827703ca 0x13fc28380110fae 0x104006820d005a) (w 0x68424d805b0512 0x114c0fe8a7e8083 0x126c02d8289001a 0x1f5a020c0410342)) (q (w 0x20942b0801105be 0x10402d849b0512 0xf2c02e818a8023 0x44006805b07d6) (w 0xb94328847e80bb 0x6d425c8a8f04a2 0x1c5438d83450336 0x301c3e8806700b2))) (q (q (w 0x5b461284750092 0xb4226805d07d2 0xb5c006805b14fe 0x272024c0110082) (w 0x2c16e88ff00fe 0x17406f84df00ff 0x16c020822b11c2 0x37c03f40d58016)) (q (w 0x2c02d822b11c2 0x1fe024804109be 0x4416b87c30315 0xf2c024804109ae) (w 0x126006807f07d6 0x2c24189842d1251 0x244c2cd819303b2 0x4c203fc0670c4a)))) (q (q (q (w 0x9441a286410f36 0x1c5438d8001036a 0xfa40b68c2500fe 0x125c28c805d01aa) (w 0x3402d84750092 0x6008804105ae 0x1b7a008c0130e11 0x7ac1d7842f0b26)) (q (w 0x46c49389ab0e5e 0x19c37c800d07d6 0x17cc2d0867f0c0a 0x189445f864d0b46) (w 0x1c5454a40138002 0x22fc32685a30be6 0x1e3c40b83fd01de 0x16d400086cb08ea))) (q (q (w 0x3bc05d83fc8083 0x183c020859b01d6 0x10600086cb0e2a 0x12621784071519) (w 0x1ff42b68a051269 0x1b6c39087110e3e 0x1e941e9842d065e 0x16ac50e84f909f6)) (q (w 0x1642b889370aea 0x3ac0778c150176 0x179445f877f0f16 0x193432186410bea) (w 0x1f4402480411812 0x11d400986e30d96 0x4e00683eb0002 0x16c009811d1849))))) (q (q (q (q (w 0x10602d85cf0027 0xec402582f517b5 0x191c3ea867f118e 0xf2c02d844b0c86) (w 0x436580c7081a 0x4c1f480410e1a 0x40c0754013801a 0x112a020c5eb0b36)) (q (w 0xf2025ca3715ba 0xa2400681850d0e 0x1d2a01ec49b00b6 0x1763aa86d305fa) (w 0xbf43a489690e6d 0x31e0c7873e80ff 0xfa403f87590ebe 0x2c3c00f803d00ba))) (q (q (w 0x402d80130936 0x1b640c7407f801a 0xfa403f86d10dbe 0x2c3c00f803d00ba) (w 0x402d80130936 0xb5c50a4001801a 0xfe404e400d885a 0x14c42b6838d0aae)) (q (w 0xf6158891c8027 0x97402b857f0da5 0x15c3788bf70002 0xfac2b6800104ba) (w 0x1074212809c80af 0x114c36681e080ff 0x208a06ac00b092e 0x4081c25d0516)))) (q (q (q (w 0x27206ac0d5092e 0x97458184cb035e 0x77c24b84530002 0x35422981ae8237) (w 0xe8c150411d80ae 0xdc53c818705da 0x228c08e809d0996 0x2c02b80d50236)) (q (w 0x22844b840d58ffa 0x2a2208dc05f1092 0x92c15382d90dee 0x231c20086c0823b) (w 0x15c3c385d71042 0x4066856d0016 0x155c2008a6a82db 0x15b4298816d054a))) (q (q (w 0x175a0b6c001019a 0xa943c3818b8b16 0xb5c01e419b8802 0x107421a86d5142a) (w 0x1b040cd838d13c2 0x2c06a800102da 0xf602b856d011e 0x1b44158818b04cd)) (q (w 0x97420084790162 0xf42b6808f0496 0x1b04000805707d2 0xf602b800b0ada) (w 0x1ffa02bc0c90235 0xa34292408f832e 0xf4000825d0a42 0xa9c44d403d8ada))))))) (q (q (q (q (q (q (w 0x106420f809c8163 0x46e466873c81ab 0x5b612585d10579 0x2d40ee418b818a) (w 0x15742af8ac30de6 0x114c08f8a7f156e 0x2d61cd83e9007a 0x12aa08fc57f0001)) (q (w 0x65e1cd83e90c26 0x280c06b83e30c2d 0x65c1cd83e9007a 0x137c0a340b5816a) (w 0x1354349848b1492 0x22ec01b846d005e 0x2cac2b540d7830e 0x126c01684ff087e))) (q (q (w 0xf43af810d0e36 0x1f541ca402d8002 0x3ac20a859d07fa 0x13b411b811d0ba6) (w 0x16a440f80ed097a 0x3343b6802d09ae 0xf44b4875f0002 0xb605a803d0e92)) (q (w 0xdc3738ac70251 0xa942008a771176 0x23a43c3844b02d2 0x167445f88130c9a) (w 0x50c45187fd01d6 0x3340168453092e 0x436f80b50e92 0x2334000402d807a)))) (q (q (q (w 0x108400b40b5805a 0x5e0b380af0526 0x2eac4da83690cd5 0x5c00c80af16e6) (w 0xe6c52183830016 0x228c24b845307d2 0x157412c81e0802f 0x662298619099e)) (q (w 0x6040f682590ab9 0x18541d1801908da 0x125c27086ed1146 0x35c00cc03d08a6) (w 0x125c229803d156e 0x100455486b8815f 0x2b5c087873b0486 0xdc23684b709ae))) (q (q (w 0xacc01e818714ee 0x29fc24b84530002 0x70c44386b881af 0xdc1af82310486) (w 0x12dc30c86eb021e 0x135c24b8453007a 0xf6437440ed94fe 0x11b40c081bd1152)) (q (w 0x35c00c8a8101da 0x5c37686d1015e 0x415980b51146 0x29fc24b8453005a) (w 0xa2c41f8122802f 0x412e8497002e 0x2d4a00bc11f016a 0x165404780bd0472))))) (q (q (q (q (w 0x15c033892d02e2 0x1ab42cb40198496 0x9942ea85d90cae 0x28e450e408f8566) (w 0x139c34285e5117e 0x2be294856b09ae 0x3ac07780bd07f9 0x2bc49f86ad117e)) (q (w 0x23c0b985d30b6a 0xb6416d843f0972 0x92c159847505ae 0x6600087430032) (w 0x11243c681151299 0xacc25c8a9105c6 0x17c433f85ed0f2e 0x1d0c57c85f30fb2))) (q (q (w 0x412581c102e6 0x42a00cc73f0032 0x10fc4a7408f832e 0x40a68401015f) (w 0x23c36a40d78016 0xb406b800b07d2 0xb405a80170032 0x5ec4874017823e)) (q (w 0x1aec2d18155014a 0x99411882430bae 0x108425b8169021e 0x27cc4da803706d6) (w 0x1b4c125825d11fe 0x233439e82b3023e 0x114c24b87fd12c2 0xf43aa8a7f09ae)))) (q (q (q (w 0x1f9200cc0170002 0x3bc2c7859b0086 0xdcc1a0402d80b2 0x454273844915f2) (w 0x1e5c33f87d90bd6 0x17842f1878f0bbe 0x412582830bba 0xf43aa84b90e9e)) (q (w 0xde00b80190e96 0x1a1401b821916f1 0x18943a8408f8002 0x1e5c327878d011e) (w 0x1a1433d88bf0bb2 0x1d5425c874f08ea 0x643a5802d007a 0xdc000824b002e))) (q (q (w 0x24b402889ba811f 0x2f413540b58496 0xb405a87511642 0x150c54d40d78496) (w 0x12e406b82ad17c6 0x1d4206bc24b005a 0x1ab43c684c5016a 0x35c2ea85d90cae)) (q (w 0xb6125802d0972 0x1314224837312dd 0x1dfc3cb87d90f1a 0x86c01685dd0bc6) (w 0xdc04784e709de 0x12e40b0874f08ea 0x643a5803d0eaa 0x19da00bc0170002)))))) (q (q (q (q (q (w 0x2a3c12580570b6e 0x5c00f87148033 0x112c3248642805b 0x6201bc40f05f2) (w 0x5c0008475005a 0xf345864019806e 0x163c156859b0eb6 0x1ffc3128927049e)) (q (w 0x64033865500a2 0x92c00b80570972 0x1ca414140198002 0x1e4c075859b0f1e) (w 0xb61258003017a 0x96c454837f0911 0xf400380fd03be 0xa1c007800104ba))) (q (q (w 0x114c00b83cb092e 0x7e00f8016806f 0x3ac225840f053d 0x178c2d187d901de) (w 0x29fc01b81930506 0x7c38887150e1a 0x41258a8f119a 0x2a200cc0170032)) (q (w 0x5ac367839901e6 0x26ec2d3870302de 0x6543c585d30b96 0xde125878f0506) (w 0x5bc05e85811359 0xdc15686e517ce 0xaf430f89a31356 0x204c3c7867f0c9a)))) (q (q (q (w 0x16742cd85a1117e 0x92c00c806701de 0xa0a00cc001002e 0xec38d40378ea2) (w 0x6400b80010b32 0xa6c38d4017807a 0x400c8017003e 0xa2402d4001807a)) (q (w 0x12f40b98922802f 0xb643304019847e 0xee4838336803f 0xf0201ec04d0355) (w 0x12fc2fc405196e6 0xdfc42b40578972 0x16a047c43b0f12 0x26e42ed40a98cca))) (q (q (w 0x3bc4ee80d2816b 0x1a6445f85e5182a 0x2dc2069c68d0f16 0x11642c440d78882) (w 0x1a642ec84f909ee 0x3b6066868f0faa 0xae051802b00d9 0x1b638688930e1d)) (q (w 0x3ce555861d0c21 0x16c11f87cd0d01 0xbd402f805913d6 0x1a9c10a8331066e) (w 0x55407982a50ce6 0xec34c85d90e2a 0x1a5c45e83130802 0xca400087190a2e))))) (q (q (q (q (w 0xac434f40f38736 0x3f605c8a2300b6 0x3f4085c85113b1 0x22f418984010dc6) (w 0x438c85170d2e 0x3ce07986cb0652 0x21bc4ba89450c21 0x11c45a689be81fb)) (q (w 0x85a086c4cb08a6 0x16408682f5146e 0x16c06680f100be 0x21bc2298b8b01fa) (w 0x102c38886cb0e36 0x3cc3868587081a 0x22fc38a83230652 0x1a3c3ea86990bb2))) (q (q (w 0xc4c58384010fb2 0x1c6428b8697117a 0x2bac0a840f38002 0xaa027c083009e) (w 0x13c2bb83750702 0x2be45b382d70462 0x37c42883c88057 0x1b2c0aa802b00b6)) (q (w 0x224c589870d0826 0x1004079870f07da 0xec3ec86990bea 0x1c6428b8697117a) (w 0x2822015c3130002 0x276448d8309120a 0x13e0aa880d00e6 0x438c802b0fe1)))) (q (q (q (w 0x76c16e81508057 0x5544058b4f07b6 0x3ce371839b0846 0x3ca07ec8931625) (w 0xec015821d16fa 0xc4c28b8697117a 0x3ce07e870f0e36 0x200430883251715)) (q (w 0x25d41658989031a 0x271c05c80cd00b6 0x21bc01d81550a1a 0x161c38880fd0e1e) (w 0x22f421680f30e1a 0x1c6c18985170d2e 0x1b2c206844a81e7 0x112c20081e8821b))) (q (q (w 0x1f64079810d0e1a 0x3f438785170d2e 0x1a5c45e833105ea 0x3ce52d83130a2e) (w 0x27ac16b8af900b5 0x5541f683db02a2 0x1c3436582f50792 0x100420584130662)) (q (w 0x143410e80b90fe2 0x22f401d86990bea 0xac07985170d2e 0x296c4e3842d0626) (w 0xee00083ec8057 0x291c3638b070f01 0x69c1a08c1510a6 0x13ec27b8397138a)))))))) (q (q (q (q (q (q (q (w 0xc64552832107aa 0x1c5401d87131336 0x19743c5878f0e1e 0x1e0201dc2db05b2) (w 0x5d4098860b081e 0x168c45f85f30c9a 0x8fc09840f385b2 0xec320867909de)) (q (w 0x2a1426d83cb0e2a 0xee16d82d9151e 0xd0438686290d49 0x2a3c38a818f0632) (w 0x3ac05c803b150a 0x1c545478a8501e6 0x3ce06f805a8077 0x43629e871f0566))) (q (q (w 0x43e38d8715031d 0x8dc340411d8e1a 0x17d42ec82eb04d6 0x45c326805f00b2) (w 0x1c54297842d0892 0x43405c833f0002 0x47e1f4839b1562 0x16c070843f05dd)) (q (w 0xfa41cd8ab1023e 0x47e38d86e3023a 0x1fd432684311431 0x18b402488bf04d2) (w 0xb94175821505b2 0x37c36584130b8e 0x1c3c38a80b9021a 0x26342e2412380b6)))) (q (q (q (w 0x193432088bf0f16 0xd4454787150892 0x4c638780010e26 0x304a0a1c00114a9) (w 0x4aa0a3c7150e3e 0x241c03c81550292 0x51c21087150b1e 0x2a3c38a84310c16)) (q (w 0xd4409181310286 0x48e08f870f0e36 0x1f44098c99b0275 0x1e2c2bc8a8f01de) (w 0x1c5409185eb0bde 0x47c38783510e36 0x183a091c0010e26 0xd4438a87d10986))) (q (q (w 0x4389899b0632 0x50e20285b88277 0x4ea0a3c4310891 0x438983190286) (w 0x3ac14f80ee8277 0x50c09d862f117e 0x1c4c1a887150632 0x8543ba413b8002)) (q (w 0x2be417584fb049a 0x17cc13386ff080a 0x168c40985850f16 0x526159859d0b36) (w 0x1c3c38d813b0245 0x22fc56a4123823e 0x27fc59d83d30c5e 0x2a3c3e380cb017e))))) (q (q (q (q (w 0x1c4c1a887151266 0x1c6c20583910002 0x47c38781230e1a 0x1c3c498815e817f) (w 0xb5c32f889c8197 0x92c5108585106a 0xc4c06e805b0d96 0x20ac177840114fa)) (q (w 0x1b8c21f894f1586 0x43405c80010e26 0x47e38d810f0e1a 0x4260a9810902a1) (w 0x48e45f864d1241 0x16740a4840f0b09 0x37c09186ca8277 0x1c4c38a813b00b6))) (q (q (w 0x1c34086870f0002 0x2e407580b90196 0xfea065c71b023e 0x2e2a086c349086a) (w 0x48e1fc811f887a 0x48c415831311bd 0x100424082f5017e 0x48e065811d12fa)) (q (w 0x222a0a9c25700b5 0xa7c3c2415f94ba 0x5240784161910a 0x57c20781608293) (w 0x21820afc3190286 0xdea0b0c52b080a 0x26c0518077007a 0xbac16b823101ae)))) (q (q (q (w 0x266c31785f505ca 0x1c4c371805507fa 0xc642c780890002 0x163a01ec0010e26) (w 0x43898319120e 0xf206bc1230e1e 0x23fc5c580d702aa 0x2fc38a87d10c1e)) (q (w 0x103c20281230e1e 0x102c38684130d96 0x250406b403d8e36 0x1f443fa82111292) (w 0xacc15b82ab00b6 0x1b8c38a803d054a 0x100406581230e1e 0x104c365840f080a))) (q (q (w 0xec0ea403d8e36 0x438987150f02 0x48c387871b007a 0xf637e82e48077) (w 0x1d0a05fc0df08a1 0x2e4a065c76d003a 0x7ec175884503e2 0xb1c02d40d7855e)) (q (w 0x5ae0be805a81bf 0x16a0b7c27500b5 0x62402d417184f2 0x5d613b805a82e7) (w 0x16a0bdc27b00b5 0x36c02d417d84fa 0x36606c805a81b7 0x16a0c4c27100b5)))))) (q (q (q (q (q (w 0x60c02d40e181c2 0x63612e82ce8307 0x16a0cbc26d00b5 0x61402d419b84aa) (w 0x68612e82d0830b 0x16a0d3c2cb00b5 0x201c02d41ab8592 0x6d6470805a835f)) (q (w 0x16a0dec2c300b5 0x256402d41c192aa 0x7564c9805a8387 0x16a0eec97500b5) (w 0x262402d41df93d6 0x7a63cc805a83c3 0x16a004c00900b5 0x156c02d41eb936e))) (q (q (w 0x7f6511805a83f7 0x2cda106cb3f00b5 0x252402d421184ba 0x866497805a842f) (w 0x16a114ca2900b5 0x222402d42358e16 0x8ee12e82608473 0x16a127cae700b5)) (q (w 0x9742a8407180e2 0x95e5d6805a84ab 0xa72103c20700b5 0x1fe402d425984ba) (w 0x9764af805a84b7 0x16a130c97f00b5 0x203c02d4267943e 0x8ce119805a84d3)))) (q (q (q (w 0x16a135c60300b5 0x18ec02d426d850a 0x486090805a84e3 0x16a137c26f00b5) (w 0x20c44b8405b817e 0x43a040bf8606 0x250c19b42738e8e 0x108404e41b7836e)) (q (w 0x8c52342758836 0x9cc060874c8047 0x14e40cd850a84ef 0x6d4457821684f3) (w 0x9f60e1846e84f7 0x6d20ebc2ab03ad 0x2942090c1210dea 0x22fc0778059020e))) (q (q (w 0xa16225864d0bea 0x188a143cbcf1395 0x1adc3aa42898182 0x1aea145c2b30562) (w 0x7c5d4428d915a 0x1fc3d182c4852b 0x12dc29885530aaa 0xa6e1218b68852f)) (q (w 0x2e9a14ec9210d95 0xe74008429f880e 0x227c1e74011873e 0x136418f878b0cba) (w 0x1f6414e42a18862 0x1c6414ec5130d2e 0xac6080871b0076 0x144c34b87d9028d))))) (q (q (q (q (w 0x2f45238750857b 0x74c125893b01ae 0xc6444841d3976e 0x103c069833c8583) (w 0x94c4ca82c11526 0x3bc02c81d3000a 0xe9c38a80eb182a 0x22fc2f285f501fa)) (q (w 0x1a3c3cb86990bb2 0xac4289868d0f16 0x296c21782bd003a 0x1c041b78c3881a7) (w 0xacc4228837081e 0x174c2fb85cd0892 0x14a44f240fd842a 0x1c54224842d01fa))) (q (q (w 0xbac16b853d0a1a 0xb6406b8af90566 0x17d445e87d915f2 0x204c28986990d2e) (w 0x47a07ec3a7149a 0x1084518411f886e 0xb74073808c842b 0x4ac0ef820513c6)) (q (w 0x1b8c0f087f10802 0x3f40ee80f30a1a 0x2e2c069870f023e 0xb74271876a811b) (w 0x1c3c08f850d0dc6 0x37c0da8b8b01a6 0x3f429e86e3011a 0x28451a86b2811b)))) (q (q (q (w 0x22c34b8231117a 0x16c15285170ce6 0xd9c1ad81e90c22 0x77c17a83070612) (w 0xe6c371808d0842 0x34c38780fd03ba 0x145c4f48a3480b7 0x1c3c0ef82f50117)) (q (w 0x55435988e701a6 0x1aca02dc0fd00b6 0x39c3ed408b8116 0x22c0aa804f0c22) (w 0x10dc07c8a7505ea 0x77402d83490836 0x3f407980d30e1e 0x18d202dc691053a))) (q (q (w 0x8fc26b856b05ae 0x30c1ab84ef09ce 0x2e41e382f5170a 0xfcc45e867f138e) (w 0x1fc421686970d2a 0x1c542988a5b0a1e 0x108c080839b074e 0x34c387805b0e36)) (q (w 0x23617a8b848117 0x2e44e880a1878e 0x272402f805901d6 0x104420388bf117a) (w 0x296c34c86970802 0xe6c38a850f0fe2 0x1b2c02d80d30e1e 0xa14365405b8116))))))) (q (q (q (q (q (q (w 0x10fc4a784010846 0x16c38c86e30e2a 0x22e02d87190246 0x15b449a84010509) (w 0x1c6401d86e30e2a 0x108c35540d380b6 0x1b8c01d80d30d96 0x1c4a069c05b0e32)) (q (w 0x16c38c8001183e 0x34c216808b0e1e 0x9940fc84e880b7 0x20b2045c2af047e) (w 0x132c5c540d383e6 0x26443dd843b086a 0x296c38c803b0d56 0x1c6207ec05b0dc6))) (q (q (w 0x102c000811f8fe2 0x48e02d870d0e36 0x12dc4df82550379 0x143c34a867f09ce) (w 0x1b8c26b84e1126a 0x1c6422980fd085a 0x238a091c1230002 0x3f421688c3044a)) (q (w 0x48c229848f0002 0x2ed413689c68247 0x1c3437183ef051e 0x120c270871900b6) (w 0x409180fd085a 0xf940d484948247 0x16c46183ef0056 0x1c6422980fd085a)))) (q (q (q (w 0x22fc57d81230002 0x16c38685170d32 0x252a015c0010e32 0x12c2091c2f5089a) (w 0x1f8c44741a98436 0x100c204822683d3 0x47602d811c83e7 0x10b408e86ab023d)) (q (w 0x1c540f986e301fa 0x16c38683cb01fa 0x29940918b84823b 0x1a5432e88bd0cfe) (w 0x1c64287868d0d2e 0x10b437186ab0946 0x3f41b9802b0e26 0x16c386810f023a))) (q (q (w 0x1b602d806d0057 0x2644036803b0e31 0x223a015c05b0056 0x15ec2e18443046e) (w 0x19fc17b81790b56 0x14b43ea863f0fb2 0x1a5c34a84f30a56 0x115c289881b0d1e)) (q (w 0x1b631080d10566 0x1b434784f50709 0x1b615985131036 0x1c6407ec8e70055) (w 0x139a087c53d0076 0x2c6425b84d714ce 0x10ec07e8719141e 0x107421281a71716))))) (q (q (q (q (w 0x1c3c38d802b0802 0x16c386810f0512 0xcfc21f8a2c81fb 0x16c00080ab0852) (w 0x1c3c38d802b0ada 0x16c386810f0512 0xac200811f01fa 0x16c067870c81fb)) (q (w 0x139c162830a819f 0x285458c84d70456 0x209c33f850f0e32 0x10ec3d386450c8e) (w 0x1b2c20e84251716 0x100437180fd019e 0xa24387871b0056 0xae02d870d021e))) (q (q (w 0x18fa067c3ef07c9 0xacc57088ef08b6 0x226207ec7970816 0x28dc492410f834e) (w 0xcc401f80cd0faa 0xfc06880be807f 0x1c6c298810f0672 0x1a2c38a84b70972)) (q (w 0x1a3c3ea86990bb2 0x145c34b87d9117a 0xac388805b0e1a 0xfc076845c807f) (w 0x145c347877f0d16 0xac388805b0e1a 0x1c6c0d381e0817f 0x167c05c80bf0ca6)))) (q (q (q (w 0x117423184f702d2 0x1a3c3ea877f007e 0x1a2c386850d0a2e 0xfe015871100b6) (w 0xec0d381e30f89 0x1c6401587110d16 0x2fe02d870d007e 0x128405f81030075)) (q (w 0xac01f87190002 0x16c419870c8077 0x2a1c355403f8076 0x42b680ab145a) (w 0x1a2c01f884e817f 0x16c386802b0e22 0x1d62015c03b0d96 0x2edc528403b96ee))) (q (q (w 0xb6c334403f90fe 0xc50e87a90b66 0x8442ab405b8496 0x1ce2068c531027e) (w 0x26c015806b00d2 0x13a076c2310482 0x7c2d5404f81ba 0x2cc14086de8207)) (q (w 0x11dc47885a0821f 0x19c48485bd01e2 0x3450840f18482 0x66412080671576) (w 0x3601580010e9a 0x1bc40c68297112d 0x159426b81e503b6 0x10b40008c330a62)))))) (q (q (q (q (q (w 0x15b443d8a150026 0x8a08ec2d70027 0x179439e897b148a 0x2dec32682a70516) (w 0x7bc12584010896 0x4c16f82dd1616 0x43a686f10e9e 0x4e08e856d0a62)) (q (w 0x10b43dd84b7112d 0x159450a80d509ae 0xfac298887b0047 0x4c00b856d0a4a) (w 0xeec127411d801a 0xfac08e82df04ae 0x15b400980170a4a 0x3600686f10a62))) (q (q (w 0xaa009c0cd05a5 0x614015411d839e 0x100c20488d4823f 0x48e14d81bb167a) (w 0xaa09fc50302e9 0x72c015418593de 0x6ee06d817a831b 0x72e21a843b0139)) (q (w 0xdcc11b82fb15b5 0x89c153888f146e 0x224c22486ff0d3e 0x19fc45e85d90bea) (w 0x1f6434c80cd0d2a 0x15620e7c50f0d2e 0x108c23c41e192ca 0x796567816083c7)))) (q (q (q (w 0x2b02065c2890195 0x2dc13b41f3887a 0x7ee10381fa83f3 0x52a102c4a912dd) (w 0x12a418d414b82aa 0x5600a8270840f 0x482108c0011185 0x55413d412182aa)) (q (w 0x7d60fa884c8437 0x2e1c4e7853f15e5 0x6c401583ab089e 0xec31586630c0a) (w 0x1dfc5ce88eb08ae 0xa241c88aa50c4e 0x91c01541b185f6 0x5fe0bf802a844b))) (q (q (w 0xaa0b5c16b0055 0x1264015422b893a 0x916122802a848f 0xaa035c06b0055) (w 0x60c015406980d2 0x68e0d1802a8307 0xaa0d2c1a50055 0x61c01541818302)) (q (w 0x5e00b802a830f 0xaa0e3c1c70055 0x73401541c5838a 0xae0e4802a839b) (w 0x27e209dc2b30275 0x47c23741c9887e 0x6b60d6802a849f 0x95620784c70e75))))) (q (q (q (q (w 0x14e36a80530d79 0x10c18c89391641 0x89403580a48087 0x1384108426580ea) (w 0x37c03d426d85be 0x36c09b82dd027a 0x99c3d1821680f7 0x1d8206dc0db02e6)) (q (w 0x26fa06fc7690002 0x20ec609413d8752 0xc2406e83c682e7 0xcfc4fe87470736) (w 0x99e26c84e681bb 0x7e2138c3770db9 0x9de1e587cb003a 0xf220bcc02502f1))) (q (q (w 0x87a13dc421060e 0x87e1238453030e 0x1faa140c30d1029 0x2f7a013c029004e) (w 0xdbc1e84285855a 0x1a44c2428b87a6 0xa5e1128077051f 0xe00180bd0d01)) (q (w 0x33a14ec99b07f9 0xaa067c32d13f2 0x30043b342b1808e 0x28c0a2809a857b) (w 0x135c11684ed0462 0x13340c0846c8583 0xb0e2be87aa8303 0x1eb406683ad039d)))) (q (q (q (w 0x30a0e7c73d14b6 0x2a8418c842f160e 0x3041508a5b0896 0x1f54346853d039e) (w 0x1a5c3ec88bd0d1e 0x30605b89ab0a2e 0x102c07e806d0e95 0x1b6287868f1126)) (q (w 0x145c34a867f0181 0x1b6036873c8183 0x11244cd8a910b75 0x1b444987410632) (w 0x26ac06080990566 0x1f6445e868d0f16 0x145c34a867f0d2e 0x306414833c80db))) (q (q (w 0x2ba207ec0250529 0x12dc26489bf05b2 0xdcc0f482fb09ce 0xfcc2008227146e) (w 0x1eb452d8bb70fe2 0x19fc34b87d9117a 0x73e44985170d2a 0xb1e2b589770581)) (q (w 0x14ea164c97b0585 0xb1c298874903a6 0xa1c0aa82c905ae 0x21fc40186d1087e) (w 0x17942fa83d70f6a 0x1e5c34c85d9117e 0x1a5433f89ab0d1e 0x158a036c06d0a22))))))))) (q (q (q (q (q (q (q (q (w 0x47c0aa82c112ca 0x15425b856f0dbe 0x139c0e7875f0d8a 0xbd417d8243066e) (w 0x28dc447836f06e6 0x22f4036850d044e 0x224c34a867f1356 0x296c1f9842d0f5a)) (q (w 0x1a5c3ec844b081a 0x19fc4d5818f0a2e 0x1efa036c5170d2a 0xd5c26487f506de) (w 0x15ac26b84e70fd2 0x10b416b82d905b6 0x19741ac81d387e6 0x296c34a867f0d1a))) (q (q (w 0x14c428b86990bea 0x17f460942878e92 0xdbc13380570a82 0x103c2b78aef044e) (w 0x296c1f982870a7a 0x26ac03687410fe2 0x1a542fa88bd0cfe 0x143428b86990d2e)) (q (w 0x2ce059825e80db 0x272143c50902f5 0x242c0518079010a 0x28e53284da810b) (w 0x8601380210671 0x2d5419b834f0261 0x9e3c583190542 0x21d411281930389)))) (q (q (q (w 0x4c600582d705ba 0x1a7c16c823f0b7d 0x92c2f286a70ce6 0x1a6445f8803176e) (w 0xd7c1c442c18a22 0x1dc052876f041e 0x223c16c8206841f 0xb1e112820e840f)) (q (w 0x1a642ec802113bd 0x1a5433f8697117a 0x13845a542cb8a26 0x1dfc01d81ce859f) (w 0x91c168c50f0d1e 0xb8c4b4804a85c7 0x1dfc45e87d90076 0x1a643478697117e))) (q (q (w 0x7b201dc2470a1e 0x10d41d0827904da 0x6046088873013a 0xb440058453023e) (w 0x12e03683d70076 0xbd44b48453049d 0x102445e8227170a 0x1fc434b8a5b0806)) (q (w 0xec025876d0a2a 0xee1e583d700da 0x55403b82250149 0xee030803a8097) (w 0xa2404c874f039d 0xc3a01dc0610076 0x11b42358351030e 0x139c11b84b70992))))) (q (q (q (q (w 0xa4426b808b09da 0x9b416e81ed0422 0x1a542ec867f087e 0x60412585130d32) (w 0x2c22b8453048e 0x18601d874900da 0x29ec22482071171 0xb42be40a58486)) (q (w 0x21fc16482d916ea 0x11d412580211766 0x17d439f874300da 0x22f434c85d90bca) (w 0xec03085170d2e 0x16c43f8636805b 0x10fc136896703de 0x1d0c03684750016))) (q (q (w 0x14ec01285e50bea 0x57428986990bb2 0xacc286853d0ade 0x9da016c03b005a) (w 0xb439e806d08ea 0x12e40bc405b8076 0x173454186e5050a 0x26b406b82370b62)) (q (w 0x1a642ec85f50ce6 0x1a5c3ec868f0f2e 0x16c04c82b30a26 0xec3a1802d0e7a) (w 0x16d440b88ce805b 0x12d459d8a5a80b7 0x35e10781ec80c3 0xdcc26e85fb0865)))) (q (q (q (w 0x8dc25b84e702bb 0x9b40de87ed137e 0x100421687d90cfe 0x1fc452d86970d2a) (w 0x1b423a800b0a1e 0x5e601685310796 0x1cc12e80350435 0x11cc20086b900d6)) (q (w 0x14341f787f1014a 0x7bc01d806d08ea 0xb4005821702d6 0x17d43ec867f04da) (w 0x1a6434b8695087e 0x5e43a485130166 0xda01ac03b00da 0x27745db82d9047e))) (q (q (w 0x3bc4fd87ed0226 0x1b440d389c7182a 0x1e2c3ec867f0d42 0x1a542fa85e5117e) (w 0x143c34c868d0d2e 0x14c423a873d0e86 0xec01a806d005a 0x21fc02d8060805b)) (q (w 0x22fc2f28743182a 0x144c34b87d90d32 0x91411740378e7a 0x68c16f8061810e) (w 0x11d401b40a589c2 0xb43a4803500da 0x2ec404e402d8076 0xfbc55e403580fe)))))) (q (q (q (q (q (w 0x70453b403782ce 0xb64c5802c8077 0x1b621c80f90241 0x3aa059c2ad1365) (w 0x2f416140f9888a 0x135c2b589c705ae 0x1a642fa835709ce 0x17c02c86950cfe)) (q (w 0x7a089c5131392 0x105c4478631047e 0x21fc08982c90186 0x296c3f883f30f6a) (w 0x14c429e802d074e 0x1a5433f85e50bea 0x176434b88bd0042 0x19fc4d585130d32))) (q (q (w 0x52a089c5130d2a 0xe6c3d182c512a6 0x44a090c4230a62 0x11dc13f4113887e) (w 0x2a5406182bf160e 0x26fc25b826709ce 0x34c17482a5046e 0x10041f981d30d4e)) (q (w 0x14f41d38a5b0fe2 0x17942fa802d0a62 0x22f4346865d0d32 0x1a5433f86970fb2) (w 0x1fa40f341798a2e 0xb6416d856b09ae 0x17a42e541a385ae 0xba4069857d046e)))) (q (q (q (w 0x17c0d1897b0d4e 0x14c40bc89c900b2 0x19fc34c85e50bea 0x44c0bcc5170d2a) (w 0x19fc4d5850d0ade 0x44e21f85170d2a 0xde416e82251149 0x28ac2b385630112)) (q (w 0x1ac0b341c18016 0xc2be41cf80d2 0x13b404582e116ea 0x2edc16b856909ae) (w 0x17942fa824b0592 0x1a5433f86990bb2 0xe52d842d0a2e 0x299418b844f0bf1))) (q (q (w 0xd5c5ba82270bfa 0x15a426b84e70fd2 0x22e21683f305ae 0x10cc155833b082d) (w 0x18cc31c85d30b92 0x34c1fe857d046e 0xe9c4bd86a705d2 0x16452d83f3005a)) (q (w 0x1a642f285f500be 0x17f42fc40d38a2e 0x89c5ba84b906de 0x135c25a87b309ce) (w 0x159c2b487670a52 0x5e406982d70116 0x272402c805f0006 0x1fc452d83f3085a))))) (q (q (q (q (w 0x44c01683cb074e 0x1a3432e868f0f2e 0x26ac34b87d9117a 0x22e28b86950cfe) (w 0xb740da816b058d 0x97a069c00b05be 0x1e414741138826 0x5e6027809d02ce)) (q (w 0x13657a804d07cd 0xcb20bcc15502f1 0x23ea07fc21d01fe 0x7f40854187830e) (w 0x52a085c00b0626 0x68c16441d3858a 0x19fc2f285f510fe 0x1a5c45e80210d2a))) (q (q (w 0x11d428b86990bb2 0x1a5433f89ab0a62 0xa0f3c08b0a2e 0x1a5c45e802110fe) (w 0x15bc28b86990bb2 0x1a3c3cb8b450a1a 0x79e0f380038a2e 0x1a5c3ec86a30fe1)) (q (w 0x8dc0ae41fd8a2e 0x112c52d84ef09ce 0x994097809e82bb 0xbd41068166825f) (w 0x89c1f38b8501ca 0x10041f983570216 0xf2c2258a5b02ba 0x1f6445e81e708ea)))) (q (q (q (w 0x26ac1cd8ac50d2e 0x22c28b86950cfe 0x89404d408b805a 0x59c1c5806b00ea) (w 0x50416e80e5070e 0xf9c26f8953026e 0x89a035c00b0646 0x262c045408d811a)) (q (w 0x26e56281d28117 0x39603381b313ad 0x22a085c88f044d 0x2dcc4ec408b887e) (w 0x2c612680b0826f 0x176407c86ff16e9 0x193402c85f5117e 0x5060668449022e))) (q (q (w 0x3343c982d705a9 0x22fc07c87aa82bb 0x45c32680590bea 0x35a08bc0cd0892) (w 0x73c0768033010e 0xa3c07a80f702ce 0x1e4118812b024e 0xdb41b9868916d2)) (q (w 0x21bc0aa8117044e 0x226c15281230d86 0x1da4066824b0796 0x1004201840902ba) (w 0xb8416940d78016 0x3e45ca40ed8496 0x17d445f82eb09fa 0xdcc07684ed0d0a))))))) (q (q (q (q (q (q (w 0x35c16d8141044e 0xf2c066815d0ed2 0x186a06bc4090806 0x2c420484030182) (w 0x22fc57d40b1819a 0x4c17084ed0d0a 0x2d840b940138496 0x102420187050c16)) (q (w 0x2d2446840ed8496 0x1b0c118817881ef 0x1d7207cc29b16d2 0x7c0848019026e) (w 0x87400780f905ae 0x3744d789f9019e 0x136421f88ff013a 0xdb43a387690eca))) (q (q (w 0x28fc4ec400f8c62 0x2c4405680dd0996 0x23fc1368ac5013a 0x14c41cd800f087e) (w 0x105c005836d0e8e 0x40429e84010186 0x281a007c0d70ed2 0x27409086c316a2)) (q (w 0xd5c005898111fe 0x1d1c007835106a6 0x2044098400f81ae 0x207446d8069051e) (w 0x2744d78079019e 0x10fc0908155009e 0x66005853108c2 0x3dc224864d0bca)))) (q (q (q (w 0x29404d401f8e8e 0x1e6005839b087e 0xfcc3a380f7003e 0x35c200800f07e2) (w 0x2c21f86aa801f 0x3e0078401003f 0x26e007857f0db9 0x72c06884d10475)) (q (w 0x1eec35587c50ada 0x3c200800b0002 0x1ad43ae400f8136 0x56c09b809b85ea) (w 0x15a42b384d709be 0x139c1b980c081a3 0x12e43c686af0892 0x1d743cb867f0fb2))) (q (q (w 0x4dc2f685f10be6 0x34416b806b15f2 0xacc3b48ac5015a 0x1ae21f88ff0736) (w 0x11c24f82230399 0x33c09b84e515ea 0x23fc0e4810906fe 0x56a068c22d087e)) (q (w 0x26bc056891b0136 0x159c26b80d101ce 0x1dca04dc43f0ad2 0x1184035809b05ae) (w 0x91c236406b8566 0x15bc03587468137 0x104c20784050dba 0x3c20087710816))))) (q (q (q (q (w 0x100400580ae80d7 0x8fc01285be815f 0x2914435853b05b2 0x17942ec8af905d6) (w 0x9612582b30bea 0x12dc39f822b08d5 0x99c226844f05ea 0x112411389c5146e)) (q (w 0x182432686670d0a 0x103c1e580250e86 0x102c3a18273080a 0x148a068c06b015e) (w 0x4c3ca40d78456 0x4a06ec2a70272 0x92c592817314c6 0xabc06e4013819a))) (q (q (w 0x43b3876d0026 0x3443a484090806 0x3e007806b015e 0x10f446440138532) (w 0x2be0d9864c80d7 0x55410a80b917d9 0x26045de82a501ee 0x1004007842d0dba)) (q (w 0x1d144c7860881a3 0x2b412089d905ea 0x1d940688ac500ce 0x1b741cd800f0802) (w 0x2764304895681a3 0x90407880b90366 0x34400780670802 0x3440628ab881a3)))) (q (q (q (w 0xa9409e40d1801e 0x168c33f85f3107a 0x1d1c06688d70b42 0x3c009877101a2) (w 0x33407840d18802 0x2c40e88b7481bb 0x1024201860b01da 0x10fc13640b1819a)) (q (w 0x191c33f813c81cf 0x3b65de8449054a 0x2c207cc00b0655 0x3344848bed06de) (w 0x3c20080f904e6 0x2c606880010ec2 0x2e44be801f0e91 0x3c406880130802))) (q (q (w 0x3c06e80b1001e 0xcc107400f8162 0xa3c07a81cf02ce 0x76c0aa8b4f024e) (w 0x2c03b8225059a 0xb7404381088027 0x55446d825903da 0x1cc0b340338016)) (q (w 0x21e1228ba280e7 0x1eec35584cb0395 0xa418240b18016 0x246430281b681a3) (w 0x4e40d487f481bb 0x130432e867f14ca 0x191c278852b0a5a 0x2a44433873b0c82)))))) (q (q (q (q (q (w 0x308207ac7690896 0x31444040f9822a 0x2b2c36140c5801e 0x426225864d117e) (w 0x108c43780790031 0x112c32685e50212 0x3c44080cd0e8e 0x192c14a8af88033)) (q (w 0x1dc4159814d0f02 0x17d444080c90032 0x1da4007844b0c9a 0x243200cc0c50dba) (w 0x2bc225407980ce 0x64120807900ce 0x2c0f64019801e 0x31600581b480f3))) (q (q (w 0x259a084c00b0379 0x2c10b41158016 0x4860058228822f 0x95a091c00b169d) (w 0x2c17741278016 0x4c600582dc8257 0x1aaa09cc00b0435 0x2c05f413d8016)) (q (w 0x36e00580da817f 0x1b203dc00b00f5 0x354028400b8016 0x1461cd8aad1182) (w 0x1b65ff808f01a9 0x29a432384d701b9 0x23e12080650896 0x220206ec0cd1101)))) (q (q (q (w 0xa944d34141801e 0xb5c42b82e509ae 0x17d433f887b0876 0x7c326864703c6) (w 0xbaa00fc56d0896 0x7942788a6503ea 0xacc5708a9110ce 0x17d43cb865d0166)) (q (w 0x112c32686430c82 0x3343a180010e82 0x33400f87490167 0xfa400781411662) (w 0x904057414d8032 0x19c3a0844b01e2 0x3c62668130815f 0x19c05780cd1219))) (q (q (w 0x20243ce40af8002 0x29a432684d70bea 0x8ac290415b8896 0x14c41cd806c82bb) (w 0x2cc4066801e80db 0x15b40ae806d0282 0x7e0a68019001e 0x1b619883130f11)) (q (w 0x2e41e282f516e6 0x112c32288531102 0x2cc44040cd8736 0x334059c0dd0e92) (w 0x40a6810d001e 0x3e2066c01f0032 0x1dfc3cb867f1476 0x190c32382ad0576))))) (q (q (q (q (w 0x12e4227844b1382 0x282c17a806c81bb 0x214c44080b9078a 0x4341cd844b0c8a) (w 0x3c06680b30002 0x7e00f814d0032 0x161431f80fd05c9 0x112c32686430bea)) (q (w 0x2ba036c2b30f02 0x64007801f06c2 0x11408e400f829a 0x23343b34019838e) (w 0x1634583401f8e82 0x34419c404586ae 0x19f42e088530372 0x562057c4ed0d0a))) (q (q (w 0xcf405e8b4107fa 0x2d1c3e88b3b17ce 0x2ce218842f081e 0x30430783fd0fcd) (w 0x2f9c05e8a910fa2 0x1dc41598251151e 0x3c3a987690f96 0x8245fc80ea819b)) (q (w 0x17fc26b88bf0f16 0x30c58380450c12 0x135c03040458512 0x190405c88a70246) (w 0x4c4022844b1102 0x2d240c984230026 0x163c21783f70dba 0x307c23e83191846)))) (q (q (q (w 0x2a14125876907da 0x1dc44e687530eca 0x26b2009c0cd001e 0x199c06480bd179a) (w 0x945f3862f0c9a 0x1d9400980458566 0x3c3a98769019a 0xcf45a088848027)) (q (w 0x26a030cbe90fa2 0x4ec075409b88a6 0x163c19e80591682 0x30e18c81430fa2) (w 0xcf41fe8b410291 0xc640a184311676 0x3462fa8c12819b 0x1dbc01c83090711))) (q (q (w 0x894132807502fe 0x44b186d68073 0x15fc009800f001a 0x22dc0b6875480eb) (w 0x62c3b340f9801e 0x3e400980011846 0x37403640f980ea 0x300436c8c1f0166)) (q (w 0x1b5c18c83f7033a 0x4c00786d30002 0x270403640b38dbe 0x1d407c80b280db) (w 0x36006875480eb 0xb9416b82630f39 0x12dc224864d0bea 0x4f43dd82a5085a)))))))) (q (q (q (q (q (w 0x1d9c211856d0f8a 0x344b180b38002 0x3760098075001e 0x21c2b481450109) (w 0x454098814b048a 0x3e60aa88ff0342 0x274056835b078d 0x12c112876f051e)) (q (w 0x140429c80f900ee 0x12e0aa88ff0382 0x21c0428145045d 0x4c45128079048a) (w 0x55414b808302aa 0xc401c803280ef 0xa4c0b380e90792 0x2892018c0ad02aa))) (q (q (w 0x80c12c81a1012a 0x147416b818d039a 0xa9401883a50a32 0x12c03b80ad0296) (w 0x18c47f86c502aa 0x163c0c9842d00aa 0xc6400083f7183e 0x1d4007800d0166)) (q (w 0x1dba018c01301ba 0xb5c118814f0222 0xd54220808902aa 0xcc42be85810f56) (w 0x214c33f86c51336 0x17c03185f50f16 0x1914323805500b2 0x16e41b6864d0c82)))) (q (q (q (w 0x100413a844b11ee 0x3743b683190062 0x4c00680750166 0x37432d4031801e) (w 0x3c009800d0002 0x258c0fc40318062 0x3414487490002 0xc6018800f0026)) (q (w 0x1dca019c0630b1d 0x99c0f4805715da 0x1014113831709b2 0x9403686090d0a) (w 0x12e1598a910e9e 0x1e5c33f81e50215 0x90c58085ed0be2 0x4025874c80af))) (q (q (w 0x4c0078031074e 0x1124012864c8097 0x43a7874d0096 0x9600780310026) (w 0x2f9c6098ae31681 0x2a44305833d0566 0xacc00980010ec2 0x94218842f0062)) (q (w 0x17e3548a4a8097 0xc41598a910186 0x182025c0250096 0x9400980010ec2) (w 0xacc02581611522 0xacc0af40618062 0x12c60f806080db 0x1fbc1334025804a))))) (q (q (q (q (w 0x174a030c1050097 0x2f446780cd04aa 0x67c0b282510192 0x1d6159824b17ce) (w 0x9601282990061 0xc642fc80d10c11 0x2cec2fb860b0566 0xacc218842f1522)) (q (w 0x7c466805f183e 0x1b202fc0010a7a 0x17c110874300ea 0x4c000801f0632) (w 0xc4012811b0a7a 0x2e7c0ec400f801e 0x7e02c83368027 0x9040724025863a))) (q (q (w 0x68a018c5150d32 0x179452d887f085a 0x8429886950cfe 0x1a642ec8697117a) (w 0x17e0078a970a1e 0x2d41658043003d 0x2a5c0fb80bd0506 0x22c02f87550496)) (q (w 0x22f434c88bf0bca 0x143c34a867f0d2e 0x1a5433f89ab001e 0xa00fc00f0a1e) (w 0xe00f800f0a7a 0x112a00fc0b70ecd 0xce417a89d70c7a 0x3c01880028087)))) (q (q (w 0xa9417087ec8007 0x8429882c10592 0x17942fa808b0eaa 0x1a5433f86990bb2) (w 0x1a5c3ec88bd004a 0x7f2010c00f0a1e 0xc64150857f160e 0x1f6422588bd0d1a)) (w 0x84007850f0d2e 0x19fc4d5802d074e 0x3c001850f0d2a 0x43))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,835637),(2,25389360799403214108672004),(4,1026939476591665204),(5,986374639990218804),(6,136903559970902),(7,983093),(8,117112150016204),(9,15238163648441400090694),(10,8191075030988949168180),(11,136901613223976),(12,70126183868681498664402984),(14,139102516093015),(15,1035945570361876582),(16,1015861),(17,77380587633874374550470846),(18,22012551175),(19,8377576099874526218014593397768279),(21,8560081975006121230376),(22,1736825),(25,573457),(26,76473782444560131158286493),(27,74961592138866218083958916),(28,527414748680895045874461220904),(29,574473397053855650222317936692),(30,47833453936700),(31,1441305820507488285),(32,226505636954141),(33,106397574163094346460897288),(34,563008234450509877),(36,6107619357),(37,197369585786959),(38,69521425950599287017889927),(39,7933059331675972051077),(40,9335083944373386911894),(41,1026901535856230416),(43,37782843000590036835467281),(45,14648110966487646257156),(46,1135032464785506390),(48,486445391383552079),(52,79723788034088),(53,1031446924644491461),(55,130302598029444),(56,9335079439120800653364),(57,707145415577936006),(59,549711270024904016682021871656),(60,12483674284),(61,860273850625073204),(62,6174523440),(63,139103053660317),(64,108313439338637),(67,6457081081462711713832),(69,1761401),(70,99139185702998427233337420),(71,1040455764910874641),(73,6308724753),(75,1035953265332379689),(76,138552828133500),(77,1062976521021718568),(78,14631420108),(80,99140034735174203812339791),(81,886402851082049366701893959726),(82,127005338247208),(84,64383048409769164197830708),(85,140752925188311),(87,802218394606692979332209778696),(88,1139547610292125911),(95,9335174019664469196956),(96,3911115110478942519345),(98,103915527053364),(99,1026937271662493796),(101,68177841971287),(103,74961887318298243827417222),(105,57732111551846995366150184),(106,139103053717710),(107,1153058409173942312),(108,117107988783156),(109,7637780799017681199156),(111,8053940326),(112,117107988668468),(113,995412076687171719),(115,15503909039),(118,139102985633833),(120,139104127590591),(121,117108525670452),(122,9150148076490969546812),(123,74961518351890468572168286),(125,1139536064412590180),(127,8486502186286723874976),(129,161085567524908),(131,2621487),(132,139100905914420),(134,126458535805143),(135,138552693456989),(137,25301065757),(139,95669055627316),(140,228705666981956),(142,8560118009300698333224),(143,125905154768936),(144,1139547610292142132),(146,762601289559132622183368818694),(147,9445872513898734010420),(149,9187478466036428349572),(151,4219177004745136744132275436822568),(152,1564844),(153,1810473),(154,228705532493853),(155,69219120722232883017269396),(156,8117351105088961257524),(159,1130506872912248884),(163,23623032911),(169,12013690932),(173,140754467651632),(177,81916368027656),(179,9798992004),(181,95118829191208),(183,846777896962129972),(184,828760198978109492),(186,846777896961998900),(187,10773132750418941878276),(189,846774597487591476),(190,846777896022474804),(192,9335097462319832473640),(193,90718635196456),(194,1121522215793655848),(195,69218862193057785738993704),(196,103916265185332),(198,8560118003803140194344),(199,8389476437),(200,90712930852872),(203,101716839407668),(205,12550823988),(207,6912622599),(210,127004801294376),(211,139100905775156),(213,139100905906228),(214,574473697957081919180745261096),(215,9445872513898733871156),(216,56631627538517),(221,6936777502618954014772),(223,6174179345),(225,1022418281489924148),(226,6789194543930004275240),(228,118211795796118),(229,14967038156),(231,80274080735272),(234,9335025395928627650612),(235,1842040974185308206),(236,227054990180414),(238,118208037281844),(239,8117535783463230349364),(240,76473265985273360310304932),(241,1139532215585316948),(245,1139542110049198132),(249,118761685901447),(253,9335174022962869411892),(258,4095636594410358423596),(260,12618644919139875610694),(261,138554371514557),(264,130857387671742),(265,188024743452742),(266,64382863906313925882445969),(268,1139527816062410804),(270,15436669071),(271,1040457422299242536),(275,3911137635074820390988),(277,136904835899432),(278,16040902799),(281,574473397238435683150463270964),(282,9335097462319832473652),(284,1139511871331786804),(286,175930249420817),(290,97318524297256),(291,128108608659496),(295,8560320698773867495464),(296,1024059),(301,959370087072161844),(304,86321663098932),(307,202317388111951),(308,9335020892328060756020),(309,959370085729984564),(310,15503966383),(311,71637304380335269904613428),(312,1116978477884440617),(313,116556286443604),(314,121510330744989),(316,124258908332084),(317,8449581680390233628820),(318,70126147029240944149037108),(320,8449581681490282053765),(323,950362886475251764),(324,8322211925),(325,188022327492687),(326,64682844574682474246488132),(334,1788117075467362313),(335,32039965665498042965786653),(337,1040449725517127830),(344,70125040134514633423773736),(350,1135033558256771113),(355,465517746864254034512383639592),(359,1044962122311000199),(371,2924897),(379,186922681647181),(382,8389435421),(384,4612163455519065546834),(400,6912925703),(410,118761685925929),(414,1837526928123871308),(419,93694850352376715713495044),(421,1612464595372122159),(422,8597155632980245651604),(430,125350097354793),(432,118761685950505),(433,5704491028),(454,139104932700348),(457,186923084324932),(473,126451018555440),(495,1878069770868719652),(507,56630687875110),(511,9224444012877531635902),(522,557064),(533,76170370389032406965518484),(537,1576312102623821902),(547,4021845121114304888878),(554,15436906723),(573,196819494387759),(594,222122824515613),(595,986407079945412756),(599,22951977047),(601,4026867732),(602,23623344205),(605,55531176370217),(617,827433),(618,138554371571884),(622,1648378493358686254),(626,131407076245678),(638,18790645767),(667,15385147566807593812028),(697,6174507056),(701,1751958533056086060),(709,3514460),(711,573448),(712,8389001245),(713,11806393638217872670749),(721,3514649),(734,26391030841364),(740,1819630178432040989),(742,1842030525603495980),(745,1783483730447679532),(748,3547445),(754,3547447),(755,8191322747111268819079),(762,3547457),(763,3252549),(764,12102523333613953056838),(766,3318085),(770,3481929),(771,2941257),(773,1824016129241759820),(774,3318111),(775,1783483732595425356),(786,2293801),(812,136903627808809),(814,3383655),(822,812120705995205952547859300422),(831,3481969),(836,1117012568181407864),(845,106389383227685944030183428),(846,15532635925162337091628),(855,202318528946224),(856,202318528946193),(877,881501563282706316697627066372),(887,37783396452455692985024588),(892,5839118344),(893,15906668685),(907,1333121018059104264),(910,7248248880),(919,193536058826760),(920,1603474988169183309),(924,1116972980930379896),(957,136354408792184),(958,1126021966526398639),(959,3416421),(960,8389361709),(965,3383639),(971,3416445),(977,16778911919),(982,23623016525),(984,141303955152981),(985,208915598884909),(991,1612349146651205702),(1000,712783),(1001,222653050953734),(1002,3416405),(1004,3514721),(1007,24092655624),(1008,140754468831420),(1012,24696963117),(1014,13578389044424064073776),(1016,991324),(1018,32039854985043497118449708),(1021,4026925097),(1038,9224407986827613700246),(1041,139104932921528),(1047,9335052421375286984858),(1052,753672),(1054,21475328041),(1055,1121523864994226360),(1056,21476286524),(1059,4161142822),(1061,180326685581382),(1063,46733807820820),(1065,3449161),(1066,2892105),(1068,140754468716734),(1071,106389383254713043849429068),(1079,139102919516317),(1081,9335097462319832735908),(1085,140754468593854),(1087,991239),(1088,753684),(1089,2810167),(1095,202316515500080),(1097,8120885333),(1109,1540401502701559815),(1118,3514697),(1119,3547417),(1132,1603350193733673028),(1145,7248511024),(1146,4026695697),(1151,14698586269),(1156,4697956372),(1158,6174179336),(1160,9335097462319832473764),(1162,1661888742552166470),(1164,3481897),(1165,8449599695888791535749),(1167,47834259308564),(1168,23623344157),(1171,770089),(1182,972894631594008597),(1192,1044962122310688903),(1193,999917328870793351),(1198,138551150108828),(1204,1135032458745126981),(1206,16644513833),(1209,3023129),(1221,991273),(1227,563005483322056712),(1229,188023401275411),(1230,68726255222813),(1234,3910984488494408310790),(1237,3014763),(1238,1837662170403127383),(1239,1117010915222388856),(1247,139104060407996),(1248,68726255484988),(1250,1612345298024915023),(1251,991252),(1253,991240),(1254,1139547059529613432),(1257,1116978477548609557),(1258,3911137636724087832652),(1260,990910129817288852),(1262,207263780380679),(1270,1612349146651205719),(1272,753705),(1275,216198623388811272),(1277,1697904893912137756),(1280,180326685523973),(1281,8412688192243149996164),(1283,24696946705),(1285,68916815471344631917691028),(1286,15790890358139135819805),(1288,770056),(1289,26391030841352),(1291,14027423943),(1309,1603350193599430733),(1311,130307430326404),(1312,1612482187558142031),(1314,170431214927919),(1319,131407277514886),(1320,11807177273346980290566),(1325,991326),(1327,7248510993),(1330,196819494387791),(1337,9335178527112722612397),(1341,21475344401),(1351,8389353559),(1356,1126026915805282482),(1363,9335178530960543547549),(1367,195719848419405),(1374,999917878962176135),(1375,130307430326444),(1378,1040453574143393927),(1379,927853683961716870),(1381,2293777),(1387,138554371571901),(1393,21542658055),(1394,1648378493358686247),(1399,207275122548823),(1400,139104932790456),(1408,21475328017),(1410,27449819221),(1412,227055460081726),(1414,227056332455986),(1418,125358017388679),(1422,846847712375011670240518324253),(1424,30829305680793252013326340),(1444,136349106503689),(1450,180326819881028),(1460,7382482992),(1465,1031444175731146949),(1472,8389435477),(1476,9335083949870810767524),(1498,999917878962077875),(1499,991279),(1502,6308724777),(1503,9335169515514951745656),(1512,175926021578769),(1515,3023169),(1516,1139547610224754860),(1536,6912925737),(1540,23622950941),(1541,2515281262251981704483688128094214),(1543,1787944996394024964),(1545,222122824515644),(1546,2293765),(1547,15053106172380773466188),(1551,6912983127),(1566,180326819815492)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752834 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1efc27c85410249 0x136453282670fd2 0x112c2028227062e 0x1a642ec84b514b6) (w 0x26ac3ec868d0cba 0x22f401286950cfe 0x114007850f0d2e 0x1a5433f89ab0042)) (q (w 0xe00780030a1e 0x1a5c3ec88bd0085 0xc007850f00ce 0x143404583ed005a) (w 0x2b140b34003801e 0x86045874c801f 0x1d3a012c08b0ea9 0x22c3a540318116))) (q (q (w 0x1ac4a981668087 0x1161cd8b731236 0x1b4a02fc0cb0e9d 0x103c60b406d8116) (w 0x2162538b7280eb 0x22600181a7154d 0x23cc15a82a9053d 0x137c00840958e3a)) (q (w 0x4c403c821104f2 0x4244df8a730996 0x14c4076842d04da 0x145a008c00308a6) (w 0x94286856f15de 0x271c137893c815b 0xd941f68ad70fe2 0x114c123809b049e)))) (q (q (q (w 0x143408f80ad003e 0x262c00180250796 0x6944a8802a803f 0x9ac2a68a98804b) (w 0x1722015c00302a6 0xdbc11b85f90bfa 0x2b66048593111e 0x3cc0d3828703a9)) (q (w 0x2b436940b38006 0xfb422483f30166 0x7428683a70fe2 0x1f6445e86990bea) (w 0x143c34a867f0d2e 0x7c001811f08ae 0x9a200ec08b00be 0x21bc21180f3008a))) (q (q (w 0x3a00fc00304d6 0x3e1cd830d00d6 0x2af202fc09f02ad 0x59c1cd83bd00d6) (w 0x1ae00180d901c2 0x59c06a83bb03e5 0x27e00180d901c2 0x61200ec98b0039)) (q (w 0xd84056c003002e 0x743b880b587d2 0x2f61f480ac816f 0x1444d780e10501) (w 0x47c00f40518006 0x3c43f0401f8006 0xac40e440c390b2 0x26bc39c804d0446))))) (q (q (q (q (w 0x246c3d1856b08ca 0x153c03c813113b2 0x2f408f839b099a 0x26fa026c0030a62) (w 0x30c02684710772 0x66c5c481cb00a2 0x47c135817b0a0e 0x17a026c003017a)) (q (w 0x285c07f84e50446 0x4c41ff821d008e 0x29cc0e484cb00de 0x27c4d7895303c2) (w 0x1ce421f805100d6 0x9ac00f804d01c2 0x2dc298811f0736 0x7e001801d017a))) (q (q (w 0x2074067804700bd 0x2044d783890392 0x4dc4ec891b0686 0x15ac11680bd003a) (w 0x1b0a023c43f0262 0x23d439c81c500d2 0x2e406c80e10312 0x2efc0f58223008e)) (q (w 0x10fc09887a30ad6 0xa940d381ab0212 0x74298811f003e 0x7e00180b7017a) (w 0xac03c82cf0e71 0x26c10f82791222 0x7400f8453048e 0x2f408f80b70736)))) (q (q (q (w 0x25b410c401f8006 0x664509402b8006 0x1d94023c24100ce 0xc0c8817c809b) (w 0xdbc0ca829e80a3 0x16f448682a9056a 0x284412084b31212 0x39c084405f80ce)) (q (w 0x25b402f80b900a2 0x90401586dd009a 0x740338769016e 0x7c32c8003003e) (w 0x112c42a8b54803f 0xf0c1e2840105ea 0x1a243d181088057 0x14141ce817b1712))) (q (q (w 0xc298802b0a12 0x168c2088a0c8057 0x2e4026c0eb1102 0x307c218842f0056) (w 0x47c05986dd0ed2 0x66c0bd402b8006 0x2e4136810900f2 0x1f44024804d0ef6)) (q (w 0x114c1238b89046a 0x2cc36e802b0eca 0x7c3a9876907da 0xc00e811f0ee2) (w 0x1d9409980108057 0x1dc400f87531802 0x632008c02b003a 0xfdc2c7819300aa)))))) (q (q (q (q (q (w 0x47c00087670632 0x34001822b002e 0x3200ec011003e 0x44000801f057a) (w 0x5c06b401d803a 0x10b4090401f8006 0x742b6801f124e 0x11ba008c0030022)) (q (w 0x14f4123809b0416 0x76001811f0022 0x2bc57289f709b9 0x183c30585f70cea) (w 0x23c37c840f080a 0x1eca00fc24100ca 0xae30785d30a56 0x74127826b001d))) (q (q (w 0x101404681de801f 0x1fc452d84b50802 0x24840368031117a 0xc28986970fb2) (w 0x89c1b6808480cb 0x100420283ed0792 0x1fc40328a5b096a 0xc4490806d01e6)) (q (w 0x4428986970fb2 0x75c60940658006 0x2c3414589ad0c16 0x22ac00282530732) (w 0x2edc25a89cb182a 0x17942fa811301d6 0x1a5c3ec8699117e 0x144c346878b095e)))) (q (q (q (w 0x441d380698006 0x34c0a8406580ca 0x10fc0aa89af0106 0x140c380a70e72) (w 0x305402a80591692 0x1b741d380ef01d6 0x112002c00300ca 0x112c20081df03ba)) (q (w 0x2ac00288bf0c9a 0x3cc008853d0ade 0x1600180650dba 0x47c2298247001d) (w 0xae407a400f8006 0x1d9400280458826 0x1d4c0328011001e 0x12d4336400580ca))) (q (q (w 0x10b400985ff0c82 0x1da43b28319183e 0x8040128738801f 0x93c1b284d504d6) (w 0x91c04d821f003a 0x115c2b7800f08a6 0x47c008853d074e 0x160018065000a)) (q (w 0x174c1a388830539 0xadc0778c1501d6 0x9440ec803d0b36 0x28c2a2400f8632) (w 0x13cc27b83970cba 0x944075891f0b36 0x312009c2b90632 0x11c3b2805101ce))))) (q (q (q (q (w 0x3cc033824112da 0xc03286dd000a 0x442098838803b 0x1d4c00e800500ce) (w 0x4e4361401d80ca 0x27c400f826d0802 0xc60087650ed2 0x115c1f6827b0ef6)) (q (w 0x114c1e58011074e 0x1400e8c010eca 0x9c400180f300ca 0x16008800500ca) (w 0x1e2c4298213004d 0x190c32086450f2e 0x7618c80491242 0x2b5a00fc0b50009))) (q (q (w 0x12012c46d060e 0x1d340238027815a 0x1460028001003e 0x14f413e81c30049) (w 0x62012c0030022 0x1964ae85910462 0x8cc01280f30da6 0x14f408f80170456)) (q (w 0x1402880010022 0x1d340238003003e 0x7e0028001003e 0x168c00c85f31081) (w 0x2e407980eb12ba 0x4008853d004a 0x9c08f8233054a 0xc00280170456)))) (q (q (q (w 0x9e00f8c01004b 0x14603a81d70e39 0x1f445098541032a 0x7c03389f10ff6) (w 0x94120850d01be 0x160088005004e 0x6ec01b4011805a 0x77400285070a0a)) (q (w 0x1df404e401f8006 0x14c44378131022e 0x21cc0c080258006 0x1d4c0d3843f003e) (w 0x143a382890ee2 0x9200fc003023e 0x26fc26684cb087e 0x1d1c14487530802))) (q (q (w 0xc3b881a7000a 0x293c03d856a804b 0xf845da8037157a 0x140c284843f003e) (w 0x9444080b902f6 0x1dc41f781a703ba 0x143a382890ea6 0x7e0018011023e)) (q (w 0x7c36e89d306c5 0x7e00880050e8e 0x5bc0ba816902c5 0xfbc0d383350a12) (w 0x1d1c14487530ee2 0x7c4b68067000a 0x17a012c0030022 0x1d1c01286dd13a6))))))) (q (q (q (q (q (q (w 0x4400f8769000a 0x443a38769031e 0xec0be4011800a 0x56a00fc003000a) (w 0x962b680b10802 0x47c00b822b003d 0x73c08e401f8006 0x3141f5824503ba)) (q (w 0x5c115801f0a4e 0x9e0018005023e 0x15a01bc2890019 0x17cc2c58093081e) (w 0xa9401386b91602 0x149c1f583cb003e 0x5c41187490e86 0xee00180050456))) (q (q (w 0x1d2401d80650da1 0x47c00280011046 0x4400f822b002e 0x70c236403b8006) (w 0x23d438e80b9096e 0xa9401386c50486 0x5c08f801f034e 0x1ec40c780030456)) (q (w 0x4411580170a46 0x15ca013c0030076 0x43c4ae80190462 0x7c15280271046) (w 0x408f80170456 0x6600180050022 0x6200fc43f017d 0x8ac4114019808e)))) (q (q (q (w 0x37c0c78767002e 0x400287410a1a 0x90401240278006 0x63c3b38037004e) (w 0x1400c80df0e82 0x16008850d0002 0x5c2008c00302dd 0xc0ba40198006)) (q (w 0x9e001817c804b 0x36201dc00301e5 0xc07040478006 0x17e001817680af) (w 0x66a032c003032d 0xc0d3406b8006 0x1ee00181ae80df 0x422040c0030189))) (q (q (w 0xc0ee40838006 0x260018008810b 0x45a046c00306b9 0xc11c408f8006) (w 0x1c600180708127 0x7ea04dc003024d 0xc054409f8006 0x29e001825a8147)) (q (w 0x9a2054c0030db5 0xc10c40ab8006 0x560018014815b 0x4e2057c00304c1) (w 0xc00b40b18006 0x2ce001813e802f 0x5aa05ac0030305 0xc06d40b78006))))) (q (q (q (q (w 0x2fe00180d2817b 0x2732001c0030015 0x1d1a005c099006e 0xb40054099805a) (w 0x11c02b81668017 0x30e05a8026808f 0x15c06140c582ce 0x2bc06240c382ce)) (q (w 0x31605a8166815f 0xbda053c0a70185 0xb9c25a40c3955e 0x1d6406340c99476) (w 0x2dc01340c7800a 0x1d7407d875e819b 0x269407540cf800a 0xf4190859b033a))) (q (q (w 0xf618c81d907ee 0x17a068c4fd14a1 0x33a069c57b0b56 0xb404583a700d2) (w 0x10e002875d0086 0xbd42008209078d 0x27b45aa844b09ae 0x1e2c32e88530fb2)) (q (w 0xc642f585ef0be6 0x1fc206ac2eb019f 0x29043988a5b13aa 0x1974347877f089e) (w 0x144434b87d90d1a 0x212c34d40d78062 0xc8418c899b1402 0x1a343c580d70196)))) (q (q (q (w 0x144434b87d9117a 0x8040d640cb8086 0x2afc003802f03b6 0x2ac0448065147e) (w 0x1122032c005015a 0x22fc326844b0866 0x183423d8a6514a2 0x291406840d7894a)) (q (w 0x35c33385e5117e 0x3460cf84a50fa6 0x11246048407044d 0x19743ec8a650896) (w 0x1b7406885eb0be6 0x142c24f824900ca 0x113c23a84550736 0x1dc429887690086))) (q (q (w 0x19600280cb0ea6 0x34622587ad10bd 0x2c1406183930679 0x190c45f87d50efe) (w 0x30e17d80d10c9a 0x30c53286071879 0x26417d80d1889e 0x32c3b4804300ca)) (q (w 0x12943e9804c80cb 0x140aa807081af 0xb5c05c80ce81b3 0x1b7401e80d7009a) (w 0x10bc01986c301b2 0xc6419087d1183e 0x1dc403283cb139a 0x19602180cb0ed2)))))) (q (q (q (q (q (w 0x290451d86ef0fe1 0x1dfc0188065089e 0x1f64346865d0d1e 0x32e02185110d2e) (w 0x36615582d905c9 0x271206dc2db17a1 0x1d407b83170fbe 0x2b2a03ac7690802)) (q (w 0x1d4225864d117e 0x24411e80db0b9a 0x18e03180d90ed2 0x13c01c84e3011d) (w 0x2fc2f3856902ce 0x10fc01d81cf02aa 0x2f5c0314039810a 0x26401c86c3140e))) (q (q (w 0x113c25c818f0ade 0x1d4c3b480650a7a 0x1b72027c0430196 0x32c032804f008a) (w 0x1944498068808b 0xf4007404f808a 0xfdc0ce83210362 0x8fc06a400f8632)) (q (w 0x3243e887f5056e 0xfdc0ce844f151e 0x3c16b82510632 0x26401d80650ed2) (w 0x11402780430362 0x4c0148c0e801f 0xf7c29b8a3b0056 0x4d4030877f0f2e)))) (q (q (q (w 0x3c36e82b90972 0xc843b4844f04a2 0x11418c83f7033a 0x3e027804300ca) (w 0xb1a009c0a50161 0x2940478081016e 0x2b2c35d8155039e 0xb403683ed0012)) (q (w 0x14045800f0042 0x1a642fa88bf007e 0x1fa2004c0310a22 0x16c33785d309ba) (w 0x27ec5db8c1505b2 0x17944d5887f028e 0x1a5c3ec8699117e 0x3c28986950cfe))) (q (q (w 0x86004802d074e 0xcbc054875914a1 0xa0c27c84fb07a6 0x27743e98b210b5e) (w 0x3bc5db8c150176 0x17d4007802101d6 0x1dfc34c88bf0bca 0x144c346878b0d1e)) (q (w 0x2b1a004c0050012 0x4a4003812d0546 0x1bc37d8a3f06ca 0x1c421180ab0112) (w 0xe6c00787650a62 0x1400487530076 0x265c17a80a2800f 0xe43618b4914be))))) (q (q (q (q (w 0x15bc25c843f158a 0x1d741cd80070ee2 0x243a9800f0eca 0xd40474007800a) (w 0x30c073886f06da 0x2e043b8853100de 0x1d4c3b2875d0ed2 0x3c004800704e6)) (q (w 0x40c53d4007800a 0x4bc23186c300be 0x2741c4877f105e 0x7bc100801b005e) (w 0x28fc1b2836d0232 0x12dc37d82f5157e 0x101c2ac83c70b26 0x14c43ae84010822))) (q (q (w 0x2b1402380e70106 0x1b743b8843f0736 0x3c3b28769000e 0x6e00280090ea6) (w 0x220407780590fa5 0x6c225864d117e 0x1c36e8769094a 0x284113401b8012)) (q (w 0x112c2248401080e 0x17cc42987d91812 0x2b14023801b0bde 0x1d943b4839b087e) (w 0x1d4c00386dd001e 0xbec427401b8012 0x1d7400d827313a6 0x2400386dd001e)))) (q (q (q (w 0x26743ae401b800a 0x6c00286dd0572 0x102003c009000e 0x1e2c58e401b9612) (w 0x19042fa85e5117e 0x2b8c60540218c9a 0xb6c01084488053 0xa4026401b8036)) (q (w 0x104400d84310b26 0x8dc010401b8092 0x1052014c44b00fa 0xf2400982f51692) (w 0x8dc34e40138076 0x12e44e0878111e6 0x1dc2015c44b0c8a 0x4c200802b0846))) (q (q (w 0x3c3b2875d0ed2 0x1c1e583ed0012 0xb6c0104013800a 0xbf400d844b0052) (w 0x1d743b480130dba 0x4e00280070012 0xf2c00583910601 0x1d74003801304e6)) (q (w 0x1400780090ed2 0x1ac44b98aca800f 0x5c0668bd88013 0x1e8c011400b800a) (w 0x3e2b6853105be 0x20c04d83bb0015 0x2f4505400f801e 0x4e1a68a030856)))))))) (q (q (q (q (q (w 0x1e41e387a304e9 0x9405b850900d6 0x8600b80b3004e 0x14200dc01b1101) (w 0xe6c00940238182 0x41f4810d107e 0x10fc0954013800a 0x1e2009c01300ae)) (q (w 0x71403581ff048a 0x6600b8019004e 0x55403b801502cd 0x33c06b86df0006) (w 0x6405b80b50262 0x1f44190876d0ebe 0x15460f842f085a 0x1b141fb81930b1e))) (q (q (w 0x43b383190066 0x1c00b8013001a 0x6c36f4003800a 0x3400180b90076) (w 0x1c00b876d0026 0x2bc42b6800e8007 0x1c00b80030a62 0x1ae402a80be8007)) (q (w 0x2e40df890d10f6 0x2bc20080e303c6 0x1bc049807b0016 0x15b429883eb003e) (w 0x1c00b874915e2 0x2c5401040038006 0xec00b80a7042a 0x4a005c00502aa)))) (q (q (q (w 0x1c00b80030a7a 0x2c17a828c801b 0x43a6874b0042 0x3e002803b000e) (w 0x944060804b14c9 0xa944e0871d080a 0x12e422780c9001e 0x1d2c3a7874d00ba)) (q (w 0x1c00180010a7a 0x312006c005001a 0x1af402a801900ee 0x163c216819300a6) (w 0x307c47f83f70066 0x40400087570632 0x8c015400f800a 0x26aa009c4b904a2))) (q (q (w 0x67400984a9122a 0x113c18c80c907ee 0x4e0018a8f0fa2 0x103c15280c10e39) (w 0x1d8435f802b0016 0x3c25c80090026 0x2a3c3e880070002 0x2e001800d04a2)) (q (w 0x1d643ab801d0da9 0x4c36b400f800a 0x1c000800f05fa 0xec005400f8006) (w 0x1ca005c00d001e 0x73c16f80870bce 0x100435c80b102aa 0x10fc042802b0012))))) (q (q (q (q (w 0xc17e86d10e86 0x1d0439f80130e7a 0x1400580070002 0xbfc0f880d28013) (w 0x236422f834b0d5e 0x1dfc32e867f0be6 0x16742cd85a10b46 0x2405c825101d6)) (q (w 0x43a0844f0e86 0x2c001873f0972 0x254a001c005000e 0x2dc0e580110a12) (w 0x2f641c680af00fe 0x5c037809300f6 0x14003856d0a62 0x25a40684009803e))) (q (q (w 0xa243b3875f0eda 0xe9c0008009000a 0x1e0038003006e 0x1c1d38b81018d) (w 0x41c3fa40038006 0x17cc32687170e5e 0x168c45f89190c0a 0x2a3c06f87570b42)) (q (w 0x300431286f904a2 0x14001808d00ce 0xc600808c800f 0x260168273000a) (w 0x252005c98b0005 0x3004001400d888e 0x211c0ca8204801f 0x46001824116d2)))) (q (q (q (w 0x12400882db0019 0x90415482b50fa2 0x1fb2006c003001e 0x9b433f87d90106) (w 0x20f421685f10be6 0x3c3b2800d177a 0xc3b485310482 0x1dc404680ad0dba)) (q (w 0xc4b6800b0eba 0x14046400f800a 0x3436b40118006 0xecc60087570ff6) (w 0x27c00280030482 0x3c0008011057a 0xa006c0050006 0x2c002875d09a6))) (q (w 0x143400080068017 0x1e004800d0016 0x440058001012d 0x4425d8003000a) (w 0x70006 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h11 h12 h16 h27 h28 h32 h33 h36 h40 h44 h48 h52 h56 h58 h59 h64 h79 h100 h112 h122 h123 h127
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752834 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1106 85),Z2329,Z3653⟩,⟨(R Z298 u69 69),(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),(R Z2620 u59 59),Z3830⟩,⟨Z671,Z1729,(R u121 Z2940 121),Z4011⟩,⟨Z922,(R u101 Z1997 101),Z3327,Z922⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1157 85),Z2373,Z3713⟩,⟨Z403,(R u85 Z1484 85),(R (R Z2696 u100 100) u120 120),Z3873⟩,⟨Z718,Z1785,(R (R Z3099 u122 122) u123 123),Z4040⟩,⟨Z959,(R u121 Z2102 121),Z3436,Z959⟩⟩,⟨⟨(R u1 Z100 1),(R u56 (R u32 Z1200 32) 56),(R u127 (R u79 Z2428 79) 127),Z3758⟩,⟨Z469,Z1532,(R u56 Z2768 56),Z3912⟩,⟨(R u79 Z767 79),(R u101 Z1890 101),Z3178,Z4117⟩,⟨Z1023,(R Z2164 u122 122),Z3515,Z1023⟩⟩,⟨⟨(R u36 Z157 36),Z1296,(R (R Z2565 u52 52) u58 58),Z3787⟩,⟨Z505,(R u32 Z1608 32),(R u127 Z2850 127),Z3981⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1935 101),(R u127 Z3246 127),Z4148⟩,⟨(R u85 Z1064 85),(R Z2219 u123 123),Z3577,(R u85 Z1064 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1110 85),(R u48 Z2340 48),Z3660⟩,⟨(R u79 Z335 79),Z1435,Z2636,Z3835⟩,⟨Z698,Z1756,(R u121 Z2944 121),Z4017⟩,⟨Z926,(R (R (R Z2058 u100 100) u112 112) u120 120),Z3335,Z926⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1168 85),(R Z2377 u112 112),Z3719⟩,⟨(R Z429 u11 11),(R u32 Z1503 32),(R u37 (R u21 Z2716 21) 37),Z3877⟩,⟨Z722,Z1811,Z3105,Z4045⟩,⟨(R Z983 u91 91),Z2135,Z3458,(R Z983 u91 91)⟩⟩,⟨⟨(R u65 Z126 65),Z1235,(R (R u48 (R (R (R Z2460 u16 16) u40 40) u44 44) 48) u64 64),Z3762⟩,⟨(R u12 Z473 12),Z1544,Z2778,Z3942⟩,⟨(R u79 Z771 79),(R u101 Z1895 101),(R (R Z3184 u58 58) u64 64),Z4122⟩,⟨Z1038,(R Z2169 u122 122),Z3522,Z1038⟩⟩,⟨⟨Z173,(R (R Z1312 u28 28) u58 58),Z2586,Z3816⟩,⟨(R (R Z562 u76 76) u91 91),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3992⟩,⟨Z883,(R u101 Z1939 101),(R u127 (R Z3262 u123 123) 127),Z4156⟩,⟨(R u85 Z1069 85),Z2252,Z3613,(R u85 Z1069 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1129,(R u48 Z2344 48),Z3666⟩,⟨Z353,Z1447,(R Z2644 u123 123),Z3860⟩,⟨Z706,(R Z1761 u100 100),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4026⟩,⟨Z932,(R u57 Z2067 57),Z3378,Z932⟩⟩,⟨⟨(R u65 Z68 65),Z1182,(R u48 Z2387 48),Z3742⟩,⟨(R u65 Z441 65),(R u32 Z1512 32),(R u101 (R u85 Z2742 85) 101),Z3899⟩,⟨(R u79 Z753 79),(R (R (R (R u36 Z1839 36) u40 40) u44 44) u52 52),(R u127 (R u121 Z3132 121) 127),Z4084⟩,⟨Z992,(R (R Z2143 u44 44) u58 58),Z3496,Z992⟩⟩,⟨⟨(R u65 Z130 65),(R u57 (R u27 Z1248 27) 57),(R Z2511 u33 33),Z3775⟩,⟨Z479,(R Z1548 u96 96),Z2799,Z3950⟩,⟨(R u79 Z775 79),Z1905,Z3199,Z4128⟩,⟨(R u21 Z1044 21),(R (R (R Z2193 u11 11) u44 44) u59 59),Z3564,(R u21 Z1044 21)⟩⟩,⟨⟨(R Z270 u5 5),Z1326,(R Z2592 u122 122),Z3822⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R u101 (R u65 Z1703 65) 101),(R u57 Z2923 57),Z3998⟩,⟨Z898,(R u37 Z1970 37),Z3317,Z4165⟩,⟨(R u21 Z1077 21),Z2276,Z3617,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1140 21),Z2361,Z3707⟩,⟨Z395,(R u85 Z1475 85),Z2677,Z3864⟩,⟨Z713,(R u36 Z1773 36),Z3095,Z4031⟩,⟨(R u27 Z945 27),(R u57 Z2080 57),Z3417,(R u27 Z945 27)⟩⟩,⟨⟨Z87,(R u32 Z1193 32),(R u127 (R u79 Z2424 79) 127),Z3753⟩,⟨Z459,(R u32 Z1516 32),(R u56 Z2764 56),Z3907⟩,⟨(R u79 Z760 79),(R (R (R (R u36 Z1844 36) u40 40) u44 44) u52 52),(R u127 (R u121 Z3144 121) 127),Z4098⟩,⟨(R (R Z1015 u28 28) u52 52),Z2154,Z3508,(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u121 Z1280 121),Z2551,Z3782⟩,⟨Z495,(R u32 (R u27 Z1554 27) 32),(R u56 Z2812 56),Z3955⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1931 u40 40),(R Z3209 u122 122),Z4142⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2201,Z3570,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z288,(R Z1338 u122 122),(R (R Z2615 u52 52) u59 59),Z3826⟩,⟨(R u79 Z648 79),(R u36 Z1724 36),(R u57 Z2927 57),Z4004⟩,⟨Z906,(R u101 Z1987 101),Z3322,Z906⟩,⟨(R u21 Z1083 21),(R u101 Z2304 101),Z3632,(R u21 Z1083 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1107 85),(R u48 Z2330 48),Z3654⟩,⟨(R u79 Z331 79),(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),Z2626,Z3831⟩,⟨Z690,Z1732,(R u121 Z2941 121),Z4012⟩,⟨Z923,(R u101 Z1998 101),Z3328,Z923⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1159 85),Z2374,Z3715⟩,⟨Z404,Z1496,(R (R Z2698 u100 100) u120 120),Z3874⟩,⟨Z719,Z1808,(R (R Z3100 u122 122) u123 123),Z4042⟩,⟨Z969,(R u121 Z2106 121),Z3437,Z969⟩⟩,⟨⟨(R u1 Z104 1),(R u56 (R u32 Z1202 32) 56),(R (R u48 (R (R Z2456 u40 40) u44 44) 48) u64 64),Z3759⟩,⟨(R u12 Z470 12),Z1533,Z2770,Z3915⟩,⟨(R u79 Z768 79),(R u101 Z1891 101),(R (R Z3179 u58 58) u64 64),Z4118⟩,⟨Z1029,(R Z2166 u122 122),Z3517,Z1029⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1305,(R (R Z2567 u52 52) u58 58),Z3789⟩,⟨(R Z507 u76 76),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u127 Z2852 127),Z3982⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1936 101),(R u127 (R Z3258 u123 123) 127),Z4149⟩,⟨(R u85 Z1065 85),(R Z2220 u123 123),Z3578,(R u85 Z1065 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1111 85),(R u48 Z2341 48),Z3661⟩,⟨(R u79 Z343 79),(R (R (R Z1441 u76 76) u91 91) u96 96),Z2639,Z3854⟩,⟨Z702,Z1757,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4021⟩,⟨Z927,(R (R (R Z2062 u100 100) u112 112) u120 120),Z3337,Z927⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1170 85),(R Z2379 u112 112),Z3721⟩,⟨(R u65 Z434 65),(R u32 Z1504 32),(R u37 (R u21 Z2719 21) 37),Z3878⟩,⟨Z723,(R Z1813 u100 100),(R u57 Z3111 57),Z4047⟩,⟨(R Z986 u91 91),(R (R Z2138 u44 44) u58 58),Z3488,(R Z986 u91 91)⟩⟩,⟨⟨(R u65 Z127 65),(R u57 (R u27 Z1239 27) 57),(R (R u48 (R (R (R Z2461 u16 16) u40 40) u44 44) 48) u64 64),Z3763⟩,⟨(R u12 Z474 12),Z1545,Z2796,Z3943⟩,⟨(R u79 Z772 79),(R u101 Z1896 101),Z3187,Z4125⟩,⟨Z1039,Z2170,Z3524,Z1039⟩⟩,⟨⟨Z179,(R (R Z1314 u28 28) u58 58),(R Z2588 u122 122),Z3817⟩,⟨(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R (R u56 (R Z2883 u40 40) 56) u64 64),Z3995⟩,⟨Z894,(R u101 Z1941 101),(R u127 (R Z3263 u123 123) 127),Z4157⟩,⟨(R u85 Z1073 85),(R (R (R Z2271 u76 76) u100 100) u112 112),Z3614,(R u85 Z1073 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1130 21),(R u48 Z2345 48),Z3668⟩,⟨(R (R Z378 u16 16) u40 40),(R u21 Z1449 21),(R Z2645 u123 123),Z3861⟩,⟨Z707,Z1765,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4027⟩,⟨Z936,(R u57 Z2070 57),Z3380,Z936⟩⟩,⟨⟨(R u65 Z69 65),(R u56 Z1189 56),(R (R Z2408 u15 15) u63 63),Z3745⟩,⟨(R u65 Z443 65),(R u32 Z1513 32),(R u101 (R u85 Z2745 85) 101),Z3900⟩,⟨(R u79 Z754 79),(R (R (R u36 Z1840 36) u40 40) u44 44),(R u121 Z3137 121),Z4088⟩,⟨(R (R Z1011 u28 28) u52 52),Z2145,Z3500,(R (R Z1011 u28 28) u52 52)⟩⟩,⟨⟨Z139,(R u57 (R u27 Z1251 27) 57),(R u121 Z2516 121),Z3776⟩,⟨Z484,(R Z1549 u96 96),(R Z2802 u120 120),Z3951⟩,⟨(R u79 Z776 79),(R u37 Z1910 37),(R Z3205 u122 122),Z4130⟩,⟨(R u21 Z1046 21),(R (R (R Z2194 u11 11) u44 44) u59 59),Z3566,(R u21 Z1046 21)⟩⟩,⟨⟨Z284,Z1328,(R Z2593 u122 122),Z3823⟩,⟨(R (R Z642 u5 5) u15 15),(R u101 (R u65 Z1704 65) 101),(R u57 Z2924 57),Z4001⟩,⟨Z901,(R u37 Z1972 37),Z3318,Z901⟩,⟨(R u21 Z1078 21),(R u37 Z2278 37),Z3618,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1142 21),Z2362,Z3708⟩,⟨Z400,(R u85 Z1478 85),Z2682,Z3866⟩,⟨Z714,(R u36 Z1774 36),Z3096,Z4032⟩,⟨(R u27 Z953 27),(R u121 Z2093 121),Z3432,(R u27 Z953 27)⟩⟩,⟨⟨Z88,(R u56 Z1195 56),(R u127 Z2425 127),Z3754⟩,⟨(R u12 Z460 12),Z1518,(R u56 Z2765 56),Z3908⟩,⟨(R u79 Z761 79),(R u37 Z1873 37),(R u121 Z3150 121),Z4100⟩,⟨Z1016,Z2156,Z3510,Z1016⟩⟩,⟨⟨(R u36 Z151 36),(R Z1282 u91 91),Z2560,Z3783⟩,⟨Z502,(R u32 (R u27 Z1558 27) 32),(R u56 Z2813 56),Z3956⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1932 101),(R Z3210 u122 122),Z4143⟩,⟨(R u85 Z1060 85),Z2205,Z3572,(R u85 Z1060 85)⟩⟩,⟨⟨Z290,(R Z1339 u122 122),(R (R Z2616 u52 52) u59 59),Z3827⟩,⟨Z650,(R u36 Z1726 36),(R u57 Z2928 57),Z4006⟩,⟨Z908,(R u101 Z1988 101),Z3323,Z908⟩,⟨(R u21 Z1085 21),(R u101 Z2310 101),Z3635,(R u21 Z1085 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u85 Z1108 85),(R u48 Z2332 48),Z3656⟩,⟨Z333,(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),Z2630,Z3832⟩,⟨(R Z692 u16 16),(R Z1737 u33 33),(R u121 Z2942 121),Z4013⟩,⟨Z924,(R u101 Z2000 101),Z3331,Z924⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1166 85),Z2375,Z3716⟩,⟨Z405,Z1500,Z2700,Z3875⟩,⟨Z720,Z1809,(R (R Z3101 u122 122) u123 123),Z4043⟩,⟨Z972,(R u121 Z2109 121),Z3439,Z972⟩⟩,⟨⟨(R u65 Z117 65),Z1214,(R (R u48 (R (R Z2458 u16 16) u44 44) 48) u64 64),Z3760⟩,⟨(R u12 Z471 12),Z1536,Z2771,Z3916⟩,⟨(R u79 Z769 79),(R u101 Z1892 101),(R (R Z3180 u58 58) u64 64),Z4119⟩,⟨Z1036,(R Z2167 u122 122),Z3519,Z1036⟩⟩,⟨⟨(R u36 Z160 36),(R (R Z1310 u28 28) u58 58),Z2579,Z3791⟩,⟨(R u79 Z551 79),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R Z2855 u120 120),Z3983⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1937 101),(R u127 (R Z3259 u123 123) 127),Z4151⟩,⟨(R u85 Z1066 85),(R Z2221 u123 123),Z3579,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1112 85),(R u48 Z2342 48),Z3663⟩,⟨(R u79 Z344 79),(R (R (R Z1443 u76 76) u91 91) u96 96),(R Z2641 u123 123),Z3858⟩,⟨Z703,Z1758,Z3052,Z4023⟩,⟨Z929,(R (R (R Z2063 u100 100) u112 112) u120 120),Z3339,Z929⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1171 85),Z2382,Z3722⟩,⟨(R u65 Z437 65),Z1507,(R u37 (R u21 Z2720 21) 37),Z3879⟩,⟨(R u79 Z751 79),(R Z1814 u100 100),(R u57 Z3112 57),Z4048⟩,⟨(R Z988 u91 91),(R (R Z2140 u44 44) u58 58),Z3491,(R Z988 u91 91)⟩⟩,⟨⟨(R u65 Z128 65),(R u57 Z1242 57),Z2488,Z3764⟩,⟨(R u12 Z475 12),Z1546,Z2797,Z3944⟩,⟨(R u79 Z773 79),(R u101 Z1898 101),Z3193,Z4126⟩,⟨Z1040,Z2181,Z3525,Z1040⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1316,(R Z2589 u122 122),Z3820⟩,⟨(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),(R u101 (R u65 Z1692 65) 101),(R (R u56 (R (R Z2884 u40 40) u52 52) 56) u64 64),Z3996⟩,⟨Z896,Z1958,(R u127 Z3291 127),Z4158⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R (R Z2274 u76 76) u100 100) u112 112),Z3615,(R u85 (R Z1075 u69 69) 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1131 21),Z2348,Z3670⟩,⟨Z382,(R u21 Z1452 21),(R Z2646 u123 123),Z3862⟩,⟨Z709,(R u36 Z1770 36),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4028⟩,⟨(R u27 Z941 27),(R u57 Z2074 57),Z3395,(R u27 Z941 27)⟩⟩,⟨⟨(R u65 Z70 65),(R u32 Z1190 32),(R u127 Z2420 127),Z3746⟩,⟨(R u65 Z446 65),(R u32 Z1514 32),(R u101 (R u85 Z2746 85) 101),Z3901⟩,⟨(R u79 Z755 79),(R (R (R u36 Z1842 36) u44 44) u52 52),(R u121 Z3138 121),Z4090⟩,⟨(R (R Z1013 u28 28) u52 52),Z2148,Z3501,(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨Z141,(R u121 Z1268 121),Z2537,Z3778⟩,⟨Z491,(R Z1550 u96 96),(R Z2803 u120 120),Z3953⟩,⟨(R u79 Z805 79),(R u37 Z1911 37),(R Z3206 u122 122),Z4131⟩,⟨(R u21 Z1048 21),(R (R (R Z2195 u11 11) u44 44) u59 59),Z3568,(R u21 Z1048 21)⟩⟩,⟨⟨Z285,(R Z1336 u122 122),Z2594,Z3824⟩,⟨(R u79 Z645 79),Z1712,(R u57 Z2925 57),Z4002⟩,⟨Z903,(R u101 Z1985 101),Z3319,Z903⟩,⟨(R u21 Z1080 21),(R u37 Z2287 37),Z3619,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u21 Z1144 21),Z2365,Z3710⟩,⟨Z401,(R u85 Z1481 85),Z2688,Z3868⟩,⟨Z716,(R u36 Z1775 36),Z3097,Z4037⟩,⟨(R u27 Z954 27),(R u121 Z2096 121),Z3433,(R u27 Z954 27)⟩⟩,⟨⟨(R u1 Z91 1),(R u32 Z1196 32),(R u79 Z2426 79),Z3755⟩,⟨(R u12 Z462 12),Z1519,(R u56 Z2766 56),Z3910⟩,⟨(R u79 Z762 79),(R u37 (R (R Z1888 u5 5) u33 33) 37),Z3158,Z4114⟩,⟨Z1017,Z2158,Z3512,Z1017⟩⟩,⟨⟨(R u12 Z155 12),Z1288,(R (R Z2562 u52 52) u58 58),Z3784⟩,⟨Z503,(R u127 (R u79 Z1595 79) 127),(R Z2832 u63 63),Z3958⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1933 101),(R u127 Z3239 127),Z4145⟩,⟨(R u85 Z1061 85),Z2211,Z3574,(R u85 Z1061 85)⟩⟩,⟨⟨Z292,(R Z1340 u122 122),(R (R Z2618 u52 52) u59 59),Z3828⟩,⟨Z651,(R u36 Z1727 36),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4007⟩,⟨Z920,(R u101 Z1995 101),Z3325,Z920⟩,⟨(R u85 Z1103 85),(R u101 Z2316 101),Z3639,(R u85 Z1103 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1109 85),(R u48 Z2333 48),Z3658⟩,⟨(R u79 Z334 79),(R (R u27 (R Z1367 u11 11) 27) u59 59),Z2632,Z3833⟩,⟨(R Z695 u16 16),Z1755,(R u121 Z2943 121),Z4014⟩,⟨Z925,Z2009,Z3333,Z925⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1167 85),(R Z2376 u112 112),Z3718⟩,⟨Z406,(R u32 Z1501 32),(R u37 (R u21 Z2710 21) 37),Z3876⟩,⟨Z721,Z1810,(R (R Z3102 u122 122) u123 123),Z4044⟩,⟨Z981,Z2117,Z3447,Z981⟩⟩,⟨⟨(R u65 Z118 65),Z1220,(R (R u48 (R (R Z2459 u16 16) u40 40) 48) u64 64),Z3761⟩,⟨(R u12 Z472 12),Z1543,Z2773,Z3941⟩,⟨(R u79 Z770 79),(R u101 Z1894 101),(R (R Z3181 u58 58) u64 64),Z4121⟩,⟨Z1037,(R Z2168 u122 122),Z3521,Z1037⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R (R Z1311 u28 28) u58 58),Z2583,Z3792⟩,⟨(R u79 Z556 79),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u56 (R (R Z2880 u40 40) u52 52) 56) u64 64),Z3984⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1938 101),(R u127 (R Z3260 u123 123) 127),Z4152⟩,⟨(R u85 Z1068 85),(R Z2222 u123 123),Z3602,(R u85 Z1068 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1128,(R u48 Z2343 48),Z3665⟩,⟨(R u79 Z346 79),(R (R (R Z1445 u76 76) u91 91) u96 96),(R Z2642 u123 123),Z3859⟩,⟨Z705,(R Z1760 u100 100),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4024⟩,⟨Z930,Z2064,Z3341,Z930⟩⟩,⟨⟨(R u65 Z65 65),Z1180,(R u48 Z2383 48),Z3724⟩,⟨(R u65 Z440 65),(R u32 Z1511 32),(R u101 (R u85 Z2736 85) 101),Z3881⟩,⟨(R u79 Z752 79),(R u36 Z1822 36),(R Z3129 u63 63),Z4082⟩,⟨Z989,(R (R Z2141 u44 44) u58 58),Z3495,Z989⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z1245 57),(R u57 Z2490 57),Z3773⟩,⟨Z478,(R Z1547 u96 96),Z2798,Z3948⟩,⟨(R u79 Z774 79),(R u101 (R Z1904 u69 69) 101),Z3198,Z4127⟩,⟨Z1041,(R (R Z2191 u44 44) u59 59),Z3563,Z1041⟩⟩,⟨⟨(R Z268 u5 5),Z1317,(R Z2591 u122 122),Z3821⟩,⟨(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44),(R u101 (R u65 Z1698 65) 101),(R (R u56 (R (R Z2885 u40 40) u52 52) 56) u64 64),Z3997⟩,⟨Z897,(R u37 Z1969 37),(R (R (R Z3316 u96 96) u112 112) u120 120),Z4159⟩,⟨Z1076,(R (R (R Z2275 u76 76) u100 100) u112 112),Z3616,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1133 21),Z2354,Z3675⟩,⟨Z392,(R u21 Z1461 21),Z2675,Z3863⟩,⟨Z710,(R u36 Z1771 36),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4029⟩,⟨(R u27 Z944 27),(R u57 Z2076 57),Z3401,(R u27 Z944 27)⟩⟩,⟨⟨(R u65 Z71 65),(R u56 (R u32 Z1191 32) 56),(R u79 Z2421 79),Z3752⟩,⟨Z455,(R u32 Z1515 32),Z2753,Z3905⟩,⟨(R u79 Z756 79),(R (R (R (R u36 Z1843 36) u40 40) u44 44) u52 52),(R u127 (R u121 Z3143 121) 127),Z4093⟩,⟨(R (R Z1014 u28 28) u52 52),Z2152,Z3505,(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨(R u12 Z149 12),(R u121 Z1271 121),Z2541,Z3780⟩,⟨Z492,Z1553,Z2806,Z3954⟩,⟨(R (R (R Z829 u76 76) u96 96) u112 112),(R u37 Z1913 37),(R Z3207 u122 122),Z4141⟩,⟨(R u21 Z1057 21),Z2198,Z3569,(R u21 Z1057 21)⟩⟩,⟨⟨Z287,(R Z1337 u122 122),Z2613,Z3825⟩,⟨(R u79 Z647 79),(R u36 Z1723 36),(R u57 Z2926 57),Z4003⟩,⟨Z904,(R u101 Z1986 101),Z3321,Z904⟩,⟨(R u21 Z1081 21),(R u37 Z2291 37),Z3620,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1156 85),Z2372,Z3712⟩,⟨Z402,(R u85 Z1482 85),(R (R Z2694 u100 100) u120 120),Z3871⟩,⟨Z717,Z1782,Z3098,Z4039⟩,⟨(R u27 Z956 27),(R u121 Z2100 121),Z3434,(R u27 Z956 27)⟩⟩,⟨⟨(R u1 Z92 1),(R u56 (R u32 Z1197 32) 56),(R u127 (R u79 Z2427 79) 127),Z3756⟩,⟨(R u12 Z463 12),Z1525,(R u56 Z2767 56),Z3911⟩,⟨(R u79 Z766 79),(R u101 Z1889 101),Z3166,Z4116⟩,⟨Z1020,Z2161,Z3514,Z1020⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1293,(R (R Z2563 u52 52) u58 58),Z3786⟩,⟨Z504,(R u127 (R u79 Z1599 79) 127),(R u127 Z2849 127),Z3959⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1934 101),(R u127 Z3245 127),Z4146⟩,⟨(R u85 Z1062 85),(R Z2217 u123 123),Z3575,(R u85 Z1062 85)⟩⟩,⟨⟨Z293,(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R Z2619 u52 52) u59 59),Z3829⟩,⟨(R u79 Z660 79),(R u36 Z1728 36),(R u121 Z2939 121),Z4008⟩,⟨Z921,(R u101 Z1996 101),Z3326,Z921⟩,⟨(R u85 Z1104 85),Z2325,Z3652,(R u85 Z1104 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
