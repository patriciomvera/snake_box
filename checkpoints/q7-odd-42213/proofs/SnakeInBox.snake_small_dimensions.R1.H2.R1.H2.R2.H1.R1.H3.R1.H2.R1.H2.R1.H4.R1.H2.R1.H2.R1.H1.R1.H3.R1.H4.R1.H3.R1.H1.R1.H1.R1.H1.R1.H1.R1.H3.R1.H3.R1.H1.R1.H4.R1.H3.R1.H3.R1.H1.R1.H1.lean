import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s2752600 : Store4 := (node (node (node (node (node (lf 57349) (lf 3154436111) (lf 51132995510293) (lf 3227941)) (node (lf 13758472325) (lf 34638307680295) (lf 12913153249393756520526) (lf 3342715)) (node (lf 1556634) (lf 565315) (lf 1925227) (lf 12080611380)) (node (lf 1384489) (lf 1679437) (lf 1153058409375531192) (lf 15435956326))) (node (node (lf 873787397950718084) (lf 1450033) (lf 47834259308566) (lf 3227955)) (node (lf 936845489248256136) (lf 12416622761) (lf 1153045214430691536) (lf 11274616867)) (node (lf 29140078370853) (lf 97926681115943859833552900) (lf 68726792429613) (lf 14362894422)) (node (lf 128104447385737) (lf 1695823) (lf 68726725247036) (lf 128104447385737))) (node (node (lf 1543577607) (lf 97318457409680) (lf 16711950553) (lf 3260747)) (node (lf 1243039680132456466) (lf 9224227824150620029082) (lf 55531914428452) (lf 1925283)) (node (lf 99517413499013) (lf 98531217821735768159698950) (lf 1076488969238724782) (lf 117661971955796)) (node (lf 1433773) (lf 7583965263) (lf 3252619) (lf 1433773))) (node (node (lf 2751602697) (lf 33538661834789) (lf 68725987057749) (lf 3228003)) (node (lf 1532059) (lf 1432179320012849198) (lf 131407277777063) (lf 15771959336)) (node (lf 88858040197222780681601030) (lf 5369266184) (lf 2056419) (lf 14362312790)) (node (lf 11879686309) (lf 123159329751184) (lf 3326229) (lf 11879686309)))) (node (node (node (lf 548871) (lf 4058562945784431820814) (lf 50583239688212) (lf 3162407)) (node (lf 113809185431687) (lf 34088551858198) (lf 53332690051153) (lf 100065222246416)) (node (lf 6509830161) (lf 1614019) (lf 1007723) (lf 117659958689846)) (node (lf 26391030841380) (lf 6241755205) (lf 8255135803) (lf 1925232))) (node (node (lf 4630585349) (lf 62125695688721) (lf 118761685926086) (lf 3277119)) (node (lf 3422724115) (lf 1116994424628740264) (lf 140752589619408) (lf 12214255651)) (node (lf 55528088969221) (lf 125908377182341) (lf 130307497500845) (lf 15302418532)) (node (lf 128105521160329) (lf 6375989319) (lf 17181917422) (lf 128105521160329))) (node (node (lf 4764917767) (lf 3557187603) (lf 8255152219) (lf 3293521)) (node (lf 1252047976952643590) (lf 68723570860085) (lf 1044961022799544484) (lf 1015843)) (node (lf 6641602578041397330052) (lf 127008023044231) (lf 62129722499121) (lf 14227955796)) (node (lf 1433763) (lf 7583965261) (lf 3326211) (lf 1433763))) (node (node (lf 11342520455) (lf 32988906012708) (lf 12839492374438441861196) (lf 3195245)) (node (lf 14698111123) (lf 12819292335) (lf 1071984270166999206) (lf 100067638165556)) (node (lf 96218610196615) (lf 745551) (lf 1859763) (lf 15772418144)) (node (lf 12684992677) (lf 6107603027) (lf 3277079) (lf 12684992677)))) (node (node (node (lf 1204357) (lf 16040468655) (lf 118761551708356) (lf 3309863)) (node (lf 13892706439) (lf 101167352135846) (lf 53332622934096) (lf 123154966773776)) (node (lf 319523) (lf 1613893) (lf 2056427) (lf 12214689846)) (node (lf 97318121824421) (lf 14832771277) (lf 16846119099) (lf 1925244))) (node (node (lf 2508919334607006007301) (lf 62125695672337) (lf 136903762043093) (lf 3178821)) (node (lf 3025491222364862709779) (lf 4228341811) (lf 15504023779) (lf 1597603)) (node (lf 88253503491431971867082756) (lf 5839118407) (lf 62129856897071) (lf 1597547)) (node (lf 8560118005452542083208) (lf 16040730831) (lf 16779165886) (lf 8560118005452542083208))) (node (node (lf 13355786375) (lf 12282405043) (lf 14832853147) (lf 3342685)) (node (lf 1769656) (lf 68723570810925) (lf 56631493189671) (lf 11274838056)) (node (lf 30239724216359) (lf 5436399685) (lf 62129655382064) (lf 14228095060)) (node (lf 1053944579064430754) (lf 6510223377) (lf 3260681) (lf 1053944579064430754))) (node (node (lf 11342585993) (lf 103916265447603) (lf 14832853205) (lf 3211631)) (node (lf 14832607373) (lf 4228358177) (lf 136904835916005) (lf 117659824472116)) (node (lf 127004935774343) (lf 1679555) (lf 141303956185305) (lf 126459138850916)) (node (lf 15906349229) (lf 14430150867) (lf 3326235) (lf 15906349229)))) (node (node (node (lf 1335431) (lf 12819226767) (lf 52232641470535) (lf 3244331)) (node (lf 114908697059465) (lf 12416639157) (lf 123709890961617) (lf 15771762704)) (node (lf 1368227) (lf 5704818693) (lf 62129722662957) (lf 12214829110)) (node (lf 101716168335497) (lf 13758931085) (lf 68726792364093) (lf 101716168335497))) (node (node (lf 13221601413) (lf 7583703057) (lf 16711885015) (lf 3211591)) (node (lf 46732801122323) (lf 12819341499) (lf 55531981545509) (lf 15302156388)) (node (lf 95119098552453) (lf 5839052807) (lf 16040911055) (lf 16643981379)) (node (lf 483373) (lf 16040714383) (lf 3187075) (lf 483373))) (node (node (lf 891803995215036551) (lf 12282388627) (lf 53332555817045) (lf 3293535)) (node (lf 1269787) (lf 103916332548268) (lf 56631426072614) (lf 123156577386536)) (node (lf 56628540153895) (lf 5369282628) (lf 811091) (lf 14362173526)) (node (lf 7315267629) (lf 123709085573265) (lf 3195157) (lf 7315267629))) (node (node (lf 112709673787525) (lf 101167217918116) (lf 14832804045) (lf 3252619)) (node (lf 14765490316) (lf 4161241120) (lf 136355080093924) (lf 12080472116)) (node (lf 6715398561535624495238) (lf 1794255) (lf 140754200363224) (lf 136354743648356)) (node (lf 3288719399) (lf 14430134419) (lf 3293473) (lf 3288719399))))) (node (node (node (node (lf 155653) (lf 7449468967) (lf 50583239802948) (lf 3260709)) (node (lf 13758734477) (lf 30239992635415) (lf 1576312652513886286) (lf 10939924496)) (node (lf 12751945870) (lf 581699) (lf 893035) (lf 12214362166)) (node (lf 26940786663461) (lf 5436448837) (lf 2056315) (lf 136354877866086))) (node (node (lf 1089541) (lf 3288719401) (lf 51682885550102) (lf 3277107)) (node (lf 936845489248239752) (lf 136901614280873) (lf 123709823844560) (lf 11275624488)) (node (lf 55528357437477) (lf 125908377247941) (lf 110016382146554406048989228) (lf 15033172035)) (node (lf 101716705222793) (lf 5436465223) (lf 17249034479) (lf 101716705222793))) (node (node (lf 2617319431) (lf 1466419) (lf 1117015867454570708) (lf 3293515)) (node (lf 47832446984211) (lf 1548349) (lf 59380406452260) (lf 917539)) (node (lf 125906229502117) (lf 127008023109831) (lf 62129856946257) (lf 123159530176596)) (node (lf 1417379) (lf 62128917192783) (lf 3260675) (lf 1417379))) (node (node (lf 9740061023700435124228) (lf 33538661834773) (lf 68725987057741) (lf 3309923)) (node (lf 1794203) (lf 12819325111) (lf 128108608413863) (lf 11275206696)) (node (lf 88859811084653856798556166) (lf 647245) (lf 2056403) (lf 125359358771296)) (node (lf 12685025453) (lf 123159329734800) (lf 3162391) (lf 12685025453)))) (node (node (node (lf 548883) (lf 11879702695) (lf 121510599237829) (lf 3211559)) (node (lf 11745239183) (lf 30239925518358) (lf 53332690051105) (lf 13087408144)) (node (lf 158336117121040) (lf 1630403) (lf 1941739) (lf 123157516910646)) (node (lf 22542538801160) (lf 7315497029) (lf 13946297033705294348346) (lf 16643981419))) (node (node (lf 2483200005) (lf 3288703017) (lf 14497276102) (lf 3309887)) (node (lf 5570207763) (lf 4228358203) (lf 1859683) (lf 12215148598)) (node (lf 29140078338053) (lf 954875284410613892) (lf 130307833036972) (lf 15435874371)) (node (lf 6789194545579406164104) (lf 7449731143) (lf 140754267521214) (lf 6789194545579406164104))) (node (node (lf 4765048839) (lf 3959873587) (lf 6376087635) (lf 3178845)) (node (lf 14564139145) (lf 4094074925) (lf 1062975421309026468) (lf 1335420)) (node (lf 8412526040113757855906) (lf 1035945575865442498) (lf 62129789829200) (lf 15772319828)) (node (lf 1532079) (lf 62128917192781) (lf 3350935) (lf 1532079))) (node (node (lf 9731907717) (lf 32988906012692) (lf 12839492372788973043788) (lf 3244397)) (node (lf 12684845197) (lf 12819292335) (lf 1044962122311188646) (lf 12080144436)) (node (lf 127005338443943) (lf 745539) (lf 1728691) (lf 15033303136)) (node (lf 11611185293) (lf 5704933395) (lf 3293463) (lf 11611185293)))) (node (node (node (lf 1335429) (lf 12819226791) (lf 120960574963908) (lf 3326247)) (node (lf 13892968591) (lf 104465954168998) (lf 53332622934048) (lf 125353990062096)) (node (lf 417827) (lf 5704884293) (lf 1941613) (lf 15772074038)) (node (lf 92919941079177) (lf 15906513101) (lf 68727732019293) (lf 16643981424))) (node (node (lf 11074084997) (lf 3288670225) (lf 14564384981) (lf 3227973)) (node (lf 12013756563) (lf 4228341787) (lf 1876069) (lf 14228414548)) (node (lf 88255274378863047984037892) (lf 6912860231) (lf 13503521126143666995278) (lf 1925315)) (node (lf 8560118009301034123400) (lf 14027448463) (lf 17249018081) (lf 8560118009301034123400))) (node (node (lf 11208351879) (lf 12550840499) (lf 14698569883) (lf 3211615)) (node (lf 14497022088) (lf 11658900734477227950124) (lf 61029808136231) (lf 13087604776)) (node (lf 25841275035655) (lf 4765294601) (lf 1007715) (lf 123159664394326)) (node (lf 1417261) (lf 7583965201) (lf 3293449) (lf 1417261))) (node (node (lf 756683911430455428) (lf 103916265447589) (lf 123709890928845) (lf 3285391)) (node (lf 12617728140) (lf 4228259873) (lf 128108608659625) (lf 123157382692916)) (node (lf 127005875364007) (lf 1794253) (lf 141303956185273) (lf 15301697636)) (node (lf 15906218125) (lf 14698586323) (lf 3178785) (lf 15906218125)))) (node (node (node (lf 1597575) (lf 16040583343) (lf 52232641372183) (lf 3260715)) (node (lf 792713258540826760) (lf 12416639145) (lf 141302345474265) (lf 9664593936)) (node (lf 1466531) (lf 6778560517) (lf 68727060930637) (lf 14227767363)) (node (lf 128105521160359) (lf 15906611405) (lf 68727664902236) (lf 128105521160359))) (node (node (lf 13221798021) (lf 97318524493969) (lf 136904298930389) (lf 3162443)) (node (lf 46732801122309) (lf 12685107379) (lf 59930162274341) (lf 15436374118)) (node (lf 125905692598437) (lf 6912794631) (lf 16040911023) (lf 16644595832)) (node (lf 483375) (lf 1071971074416623758) (lf 3195139) (lf 483375))) (node (node (lf 1122313) (lf 12550824083) (lf 68725987057755) (lf 3318163)) (node (lf 155037179535378) (lf 1564735) (lf 60480052314150) (lf 125355600674856)) (node (lf 56627600613383) (lf 43985163288584) (lf 811059) (lf 15772336214)) (node (lf 4094009381) (lf 123709085556881) (lf 3227925) (lf 4094009381))) (node (node (lf 11611021453) (lf 103366241173668) (lf 1008927827197329612) (lf 3187075)) (node (lf 12819062927) (lf 4161142816) (lf 128108541542568) (lf 15772057652)) (node (lf 8486322024707362447522) (lf 1925327) (lf 140754200363192) (lf 15301836900)) (node (lf 4228259887) (lf 14698569875) (lf 3326241) (lf 4228259887))))) (node (node (node (node (lf 548869) (lf 4228243471) (lf 50583239802900) (lf 3309861)) (node (lf 918828891648401540) (lf 34638307581975) (lf 1576312102422495310) (lf 92368640737296)) (node (lf 1556622) (lf 680003) (lf 909419) (lf 13087719478)) (node (lf 22542605918217) (lf 6241787981) (lf 8389615707) (lf 15436054630))) (node (node (lf 1409359877) (lf 62125695688745) (lf 118761685926086) (lf 3309875)) (node (lf 1204243) (lf 16711622837) (lf 140752589652184) (lf 12080021539)) (node (lf 29139809902597) (lf 117111747289221) (lf 110016824881924623630434348) (lf 15033983072)) (node (lf 128105521225897) (lf 6376005711) (lf 17248936127) (lf 128105521225897))) (node (node (lf 4764803079) (lf 3691421747) (lf 6376104027) (lf 3342667)) (node (lf 47832446984199) (lf 4094124085) (lf 1062977070778040516) (lf 1335408)) (node (lf 125905692565637) (lf 118211393151111) (lf 62129856946225) (lf 125358553464916)) (node (lf 1532077) (lf 53331750412305) (lf 3293443) (lf 1532077))) (node (node (lf 9731907719) (lf 29140480991253) (lf 68725718556749) (lf 3342691)) (node (lf 12550627475) (lf 12819325111) (lf 131407143297191) (lf 136350717116456)) (node (lf 88859811120685952352403462) (lf 745549) (lf 2056371) (lf 126458870415456)) (node (lf 11879686285) (lf 1728595) (lf 3211543) (lf 11879686285)))) (node (node (node (lf 9518817198302440767492) (lf 12819243183) (lf 990910679573217476) (lf 3227943)) (node (lf 13892722831) (lf 34088551759894) (lf 53332689952801) (lf 116557896908816)) (node (lf 1335331) (lf 1728707) (lf 1958123) (lf 125356540198966)) (node (lf 26391030841352) (lf 7315628109) (lf 2056411) (lf 16644923512))) (node (node (lf 4630683653) (lf 62125695672361) (lf 14430126278) (lf 3326271)) (node (lf 1812127763) (lf 4094124083) (lf 6913040483) (lf 1597475)) (node (lf 55528894341157) (lf 1026932878448541828) (lf 1957999) (lf 15436636262)) (node (lf 8560118009301034123428) (lf 7449862223) (lf 17181917374) (lf 8560118009301034123428))) (node (node (lf 9597689991) (lf 3691405331) (lf 8255168603) (lf 3244381)) (node (lf 1507464) (lf 8389107765) (lf 1062977070777794724) (lf 98967321215016)) (node (lf 8412490009117514285188) (lf 963883583311200390) (lf 62129789829168) (lf 14227996756)) (node (lf 1925295) (lf 53331750395921) (lf 3178761) (lf 1925295))) (node (node (lf 92918464454789) (lf 29140413874196) (lf 123709890978005) (lf 3309933)) (node (lf 14832328845) (lf 1564855) (lf 1071984270166769830) (lf 13087703092)) (node (lf 100616656707719) (lf 12175328519692063703106) (lf 137454121795762) (lf 136354475212896)) (node (lf 15906218149) (lf 6107619411) (lf 3162395) (lf 15906218149)))) (node (node (node (lf 1597573) (lf 11745419407) (lf 120960776315076) (lf 3162411)) (node (lf 927837190414786694) (lf 104465887019174) (lf 53332622835744) (lf 126453501706256)) (node (lf 811043) (lf 6778626117) (lf 68727060930661) (lf 12214730806)) (node (lf 101716705222823) (lf 14832738501) (lf 68727732019261) (lf 1015920))) (node (node (lf 13221568645) (lf 7583703081) (lf 136904298930391) (lf 3293509)) (node (lf 14161240211) (lf 8254906427) (lf 59930162520133) (lf 14362632278)) (node (lf 88255274414894044026257412) (lf 5302181895) (lf 13503521126143666798638) (lf 917571)) (node (lf 8560118009301034107016) (lf 16040714439) (lf 17249009888) (lf 8560118009301034107016))) (node (node (lf 13355835527) (lf 12148170899) (lf 1126020867820241050) (lf 3244383)) (node (lf 14497022088) (lf 12685107381) (lf 60480052543558) (lf 116559507521576)) (node (lf 56628003282983) (lf 5436399625) (lf 1007699) (lf 125358687682646)) (node (lf 3288703013) (lf 62128917192721) (lf 3293453) (lf 3288703013))) (node (node (lf 1207006484530069517) (lf 846777897163571364) (lf 15101305045) (lf 3309935)) (node (lf 14765211788) (lf 4094042145) (lf 136904835915945) (lf 125356405981236)) (node (lf 127005338427527) (lf 1925325) (lf 141303956054201) (lf 15772450916)) (node (lf 8707709976289488437388) (lf 14295916691) (lf 3211553) (lf 8707709976289488437388)))) (node (node (node (lf 1335443) (lf 16040452239) (lf 51682885648454) (lf 3309867)) (node (lf 936828446616682632) (lf 136901614297257) (lf 141302345474257) (lf 136349106503696)) (node (lf 1859747) (lf 55531042086981) (lf 68727060930605) (lf 14228676692)) (node (lf 128104984289445) (lf 15906480269) (lf 68727664902204) (lf 128104984289445))) (node (node (lf 882795696314450053) (lf 97318390276241) (lf 15101272277) (lf 3195211)) (node (lf 1243022085866012676) (lf 12685107355) (lf 59380406698052) (lf 1925155)) (node (lf 125906229469349) (lf 56630687948871) (lf 131407143362735) (lf 1015875)) (node (lf 876603) (lf 1712209) (lf 3219847) (lf 876603))) (node (node (lf 2751537159) (lf 6863008549520194945170) (lf 68725718605909) (lf 3342687)) (node (lf 155037179789339) (lf 4228341815) (lf 495452590436827174) (lf 126455112319016)) (node (lf 56628540203047) (lf 4698177544) (lf 679987) (lf 14362214486)) (node (lf 7315234853) (lf 123159329751244) (lf 3277077) (lf 7315234853))) (node (node (lf 13758505101) (lf 103366442524836) (lf 53332690034775) (lf 3219847)) (node (lf 12751945870) (lf 4026925088) (lf 136355080093864) (lf 12080513076)) (node (lf 8486285992611741450374) (lf 1794243) (lf 140754200232120) (lf 15435915366)) (node (lf 7449485359) (lf 8043744303020015894674) (lf 3178789) (lf 7449485359))))) (node (node (node (node (lf 155655) (lf 7449600047) (lf 46734747664404) (lf 3326245)) (node (lf 9731956871) (lf 34088551858214) (lf 1843297) (lf 98965710602256)) (node (lf 12751945870) (lf 811075) (lf 876643) (lf 116560447045686)) (node (lf 26940786663433) (lf 7315529805) (lf 8389615675) (lf 917611))) (node (node (lf 2483101701) (lf 7583703087) (lf 14497276114) (lf 3326269)) (node (lf 1543675923) (lf 16711622825) (lf 140752589652176) (lf 12080930868)) (node (lf 55528894308389) (lf 125907840311429) (lf 110016824868412175078228012) (lf 15301640259)) (node (lf 128104984289417) (lf 7449747535) (lf 16846282943) (lf 128104984289417))) (node (node (lf 2617434119) (lf 3959857203) (lf 6241869907) (lf 3178833)) (node (lf 1252030384766599174) (lf 8389107771) (lf 1062977070778040484) (lf 16644333688)) (node (lf 125906229436549) (lf 127007486173319) (lf 62129856716849) (lf 126458065109076)) (node (lf 1925293) (lf 6510223437) (lf 3318163) (lf 1925293))) (node (node (lf 92918464454791) (lf 33538661720085) (lf 12839366271999406669900) (lf 3178861)) (node (lf 14698111123) (lf 1564859) (lf 1071984270166999238) (lf 11275305000)) (node (lf 100617059377319) (lf 647235) (lf 1859795) (lf 15033262176)) (node (lf 15906250925) (lf 5839167571) (lf 3227927) (lf 15906250925)))) (node (node (node (lf 1106053) (lf 11879702671) (lf 120960776315090) (lf 3260711)) (node (lf 11745222791) (lf 104465954169010) (lf 53332555735073) (lf 117657408552976)) (node (lf 303139) (lf 1859779) (lf 1925347) (lf 126456051843126)) (node (lf 26391030824968) (lf 14027432133) (lf 2056379) (lf 1015915))) (node (node (lf 4630814725) (lf 7583703085) (lf 123709622509781) (lf 3350935)) (node (lf 3422740499) (lf 8254890043) (lf 106993846205060452603936802) (lf 1335363)) (node (lf 55528894275589) (lf 1630279) (lf 62129856897103) (lf 1925187)) (node (lf 8560081976655523119240) (lf 14027448519) (lf 17181819070) (lf 8560081976655523119240))) (node (node (lf 11208302727) (lf 92484965266054652776169490) (lf 14832853203) (lf 3277149)) (node (lf 1769608) (lf 8389107757) (lf 1892455) (lf 100066832859176)) (node (lf 1368103) (lf 1035941177349128326) (lf 62129789599792) (lf 136353669906516)) (node (lf 1925307) (lf 7584096337) (lf 3211529) (lf 1925307))) (node (node (lf 11342520453) (lf 32988905898004) (lf 15101305051) (lf 3342701)) (node (lf 14832607387) (lf 1564847) (lf 1071983720075411622) (lf 116560312827956)) (node (lf 127005875314855) (lf 1695949) (lf 2039929) (lf 15033401440)) (node (lf 12684992653) (lf 5839151123) (lf 3195163) (lf 12684992653)))) (node (node (node (lf 1204359) (lf 16040452263) (lf 1761367) (lf 3195179)) (node (lf 1187857) (lf 101717107974313) (lf 53332488618016) (lf 9664552976)) (node (lf 1351843) (lf 6778691653) (lf 62129722662989) (lf 136351656640566)) (node (lf 97318121824393) (lf 15906480325) (lf 68727731888189) (lf 16644014200))) (node (node (lf 11074117765) (lf 62125695639569) (lf 15101272279) (lf 3342661)) (node (lf 115460667555987) (lf 4501284810151336230938) (lf 59930162520101) (lf 15033720928)) (node (lf 99517413531813) (lf 6912925767) (lf 13503516619794991923246) (lf 1597552)) (node (lf 385069) (lf 13893165199) (lf 3162371) (lf 385069))) (node (node (lf 13356032135) (lf 12550856883) (lf 1810525) (lf 3277151)) (node (lf 14497022088) (lf 12685058221) (lf 60480052543526) (lf 117659019165736)) (node (lf 30239321546759) (lf 5436383241) (lf 1007667) (lf 126458199326806)) (node (lf 4094042157) (lf 101553901350691461298487312) (lf 3178773) (lf 4094042157))) (node (node (lf 9731940485) (lf 103366442524850) (lf 15101305037) (lf 3342703)) (node (lf 14765490330) (lf 4161241136) (lf 136904835899561) (lf 126455917625396)) (node (lf 127005875298439) (lf 1695939) (lf 136904835801273) (lf 15301738596)) (node (lf 1433647) (lf 14698602707) (lf 3244321) (lf 1433647)))) (node (node (node (lf 1597587) (lf 8781505959783715618958) (lf 51682885648406) (lf 3326251)) (node (lf 936845489248256140) (lf 16711622839) (lf 141302345441489) (lf 9664692240)) (node (lf 1351717) (lf 55531042021381) (lf 68726792429645) (lf 14362001475)) (node (lf 128105521160357) (lf 8707854109071898083468) (lf 68727664771132) (lf 128105521160357))) (node (node (lf 1105927) (lf 97318457409704) (lf 16711885013) (lf 3244363)) (node (lf 1243039678052057092) (lf 12550824091) (lf 59380406698020) (lf 1335403)) (node (lf 125905424130181) (lf 56630687883271) (lf 16040714415) (lf 1597564)) (node (lf 10994736881380318609442) (lf 6510223439) (lf 3227907) (lf 10994736881380318609442))) (node (node (lf 2751537157) (lf 1482805) (lf 53332555767885) (lf 3162467)) (node (lf 1269907) (lf 4228309039) (lf 131407277777095) (lf 11275165736)) (node (lf 56628540137479) (lf 5369282568) (lf 67076786634802) (lf 136353804124246)) (node (lf 7315365933) (lf 114912791199888) (lf 3293461) (lf 7315365933))) (node (node (lf 11610988677) (lf 1499191) (lf 53332690001999) (lf 3309947)) (node (lf 1261710) (lf 1597507) (lf 136355080077480) (lf 136351522422836)) (node (lf 8486322024707295297670) (lf 1053962173398220994) (lf 136904768684216) (lf 15772467302)) (node (lf 4228243495) (lf 1744981) (lf 3195173) (lf 4228243495))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10722c5c5090b15 0x11fc20e4799866e 0xb5c13e479b867a 0x944147479d8282) (w 0x1e861f3841e8f3f 0x1e8e0f481eb01e5 0x1e962cd85550805 0x1e9e28a83170985)) (q (w 0xd723d4c3990109 0xcdc21147ab866e 0x1ebe10e80948f5b 0x16a23d8c56909d1) (w 0x155c14447b38ac6 0x1ede2b1840e8f6b 0x10123dcc2450511 0x37c07947bb87ce))) (q (q (w 0x183e339860e8f7b 0x10723dfc4ad09a9 0x19f431e47c187ce 0xa8415286e48f87) (w 0x1f1e17682928f8b 0xa3a3e4c5590981 0xa9c37f47cb85da 0x17ba3e2c7c50d9a)) (q (w 0x179406345ef8cfa 0x1f3e2f280c88f9b 0x8061028201050d 0x17aa102c24504d9) (w 0x196c32145c78b8e 0x17ae0df836d0c3a 0x9f23e8c25504ed 0x172c30f47d3826e)))) (q (q (q (w 0x964147461f837e 0x1f5e2ad84c08fab 0x1f6636b82a10de1 0x1f6e366829b0dd1) (w 0x1f6c15082990d9d 0x179c33c86548fb7 0x1f760f081d08bcf 0x1cee363873b0041)) (q (w 0x1f7e36f829b0e21 0x7423f0c3e7080d 0x15ac14842e585ca 0x1f962ae84068fc7) (w 0x115230ec61d037d 0x1aaa3f3c3fb01ce 0x1fa608c811b0522 0x9aa3f5c5150b41))) (q (q (w 0x158c2d847ed848a 0x1bba3f8c4270fdf 0xa9437447f3854a 0x49c13447f5853e) (w 0x1fe61cb852a8fef 0x1fee1b687c30ce1 0x16fa3fec31106b1 0x3430c87ff8cf2)) (q (w 0x13240f6852a9003 0x7b40da4803898a 0x104a0f6c52b03ce 0x1ffc31f480588ae) (w 0x1f323ffc36d001a 0x16f600685bb0b7a 0x9a2403c3291005 0x154c25f4809848a))))) (q (q (q (q (w 0x203612882789017 0xa1a407c2c304ed 0x91414348118ab6 0x205609384c09027) (w 0x2da2e4c5cb0b91 0x79c3fc45cb84aa 0x4f426381b50992 0x156425e47f98546)) (q (w 0x74240cc403102f 0x9e413b82e303d2 0x15b2171c2510f3e 0x49c0c4481b84ae) (w 0x207e12b81d0903b 0x1c52410c2cd04d5 0x125a411c70d0a2a 0x6540bc4825879e))) (q (q (w 0x163c0e848278416 0x20ae16682fc9053 0xd7a416c2350319 0x14742ce482f879e) (w 0x1022419c2cd1063 0xc5c2014835862e 0x17042df800c906f 0x1706166859e8b7f)) (q (w 0x1bd241cc0e10201 0xc5c386483b862e 0x20fe1c5859a907b 0x742420c25104e9) (w 0x20040df484382d6 0x21060a188409003 0xd62422c3d1092d 0x18640df4847879e)))) (q (q (q (w 0x21262a984bc8c33 0x74231fc63f06d9 0x167a16ac2d705aa 0x2136201884b8aaa) (w 0x1152427c31706b1 0x131a22ac58d01c6 0x7a40a548518a52 0x7a413b414b84e6)) (q (w 0x2ce059825c84e7 0xb02429c07701f1 0x117c20142c181c2 0x16e42db800c90ab) (w 0x16e617685b08b6f 0x124a414c5111051 0xc44201485788c2 0x209e08c882690b3))) (q (q (w 0xa2a42dc30b0699 0x1574145485d848a 0x218619484c890bf 0x3da431c2cd0b39) (w 0x8f4051486581be 0x1ec04f486780f6 0x21ae2ab859e90d3 0x19ec2f6486d84d6)) (q (w 0x21be19484148bdb 0x15b2438c48906b1 0x2da439c3f504b2 0xb9c2d8487581be) (w 0x21e621c857e90ef 0x27243dc05d105d 0x10fc2bf487d80d6 0x220607180f690ff)))))) (q (q (q (q (q (w 0xbf2441c0df01f9 0x16c1af4885846a 0x222628a859a910f 0x109a445c2a710fd) (w 0x8cc17e488d87e2 0x224602d80cc911f 0x12141b687c30ca5 0x1f0e03b887c890b)) (q (w 0x78c449c2bd05b1 0x163c43b489581ea 0x37c037802090ef 0x5e415380ff019a) (w 0xc2c02b821305da 0xd341db81050232 0x2521a6c0570616 0x37c07f4897842a))) (q (q (w 0x226e23088249133 0x1fc244ec2db0209 0xa7c15381790426 0x15c21c81190afe) (w 0xd3627284e3069a 0x125a3f8c2a50afd 0x22861ea889f8212 0x167a451c5130b41)) (q (w 0xa9c2bd48a58b06 0x22a61cb84c6914f 0x128a455c3110829 0xf4c2a848ad875e) (w 0x22c61f88410915f 0x12fa459c29f051d 0x135245ac26d0ab6 0x22e621088b78ab2)))) (q (q (q (w 0x13aa45dc3d306bd 0x22fe27888bd8962 0x742460c07b01f1 0xfdc21248c38a76) (w 0x231e18884ca918b 0xa42464c4ad09ad 0x47c13e48cb80ae 0x233e0f580f8919b)) (q (w 0x5f2468c55909b1 0x15ac3f1828f0426 0x23560ac84da91a7 0x235e06b803304f1) (w 0x135246cc52d09b5 0x11bc25248db8aa6 0x237e28a859c91bb 0x130a470c32f09dd))) (q (q (w 0x13c42bf48e38a2a 0x239e1e9836091cb 0x234421048e980c2 0x10be217888c91d7) (w 0x1d5a476c03304f9 0x1082477c74707ce 0x8343ee48f1866e 0x23ce02884ea8fbb)) (q (w 0x9e213ac56904e9 0x172400648f58ad2 0x23de03083608b93 0xb9247cc33709b5) (w 0x14b42d542e585d6 0x84c14848fb85b6 0x9e247ec2510f3e 0xb0c466427384e6))))) (q (q (q (q (w 0x23fe29685b0919b 0x240611a82330d35 0xba414982150209 0x2416172879e9207) (w 0x1362483c03701f1 0x242e19b8909895a 0xb8a486c1e1047d 0x9fc3f442e391fa)) (q (w 0x243e25884e691fb 0x16b2488c0350821 0x160c144891385b6 0x9443e549158aae) (w 0x24662b084ca922f 0x20a40e882e70b59 0x247618b877a9237 0x247e01b81eb0299))) (q (q (w 0x1ea23d7c3b90f5d 0x14c44b47a98072 0x247e08b891e912f 0x9720bdc11902f5) (w 0x14342a0425d8236 0xd2e185834a8a83 0xff21a7c30b069d 0xc2419543fd861a)) (q (w 0xcb6184832c8657 0x5fa0bcc11902f1 0x4640be417f8232 0x14ae285852a82fb) (w 0x5220a6c1170299 0x45c0a54149822e 0x2ce15f80b28297 0x22c215fc299122d)))) (q (q (q (w 0x45c3ee48b18866 0x149e28185268fbb 0x148a292c5030a49 0x4440b045238a06) (w 0x596088816482c3 0x93a0b1c11102c5 0xc04190424f8226 0xd0618183408643)) (q (w 0x14d2098c10f0261 0x141429b45358a0a 0x14ce28285328a6f 0x4ca257c507095d) (w 0x43c09a4133821e 0x7b628581ec826b 0x322e2c5c50019 0x170c00645bb8b76))) (q (q (w 0x170e30a81be801b 0x6fa30ac617037d 0x188412741bf8c36 0x186e311824e8c2f) (w 0xdb2127c625049d 0x18f41b646218c76 0x1896320836c8c47 0xdb231dc64306d9)) (q (w 0x1984257436d8c8a 0x190633284ae8c7b 0x12ba321c663095d 0x1a042c544af8cbe) (w 0x162e33f858a8c8b 0x18222f1c67b0bc5 0x19ec2e146098cf6 0x188633d86208b87))))))) (q (q (q (q (q (q (w 0x1762257c67b095d 0x19f42ff45d98cfa 0x197e33e86688bff 0x18522ddc67d0b75) (w 0x19f431146158cfa 0x176e33c85da8c47 0x1832300c6790c01 0x19e4319460d8cf2)) (q (w 0x185e33c86168c67 0x180a31ec6790c79 0x19cc2e846038ce6 0x36339800c8ba3) (w 0x18920dfc673037d 0x196c2e946258ce6 0x175632d85d48ba7 0x17e22efc65b0bbd))) (q (q (w 0x196c31a45f98cb6 0x192632d86488c6b 0x171232cc65b0cb1 0x196c31d45c58cb6) (w 0x18b6317862c8c77 0x17c2303c62f0c0d 0x18bc30945f18c5e 0x178631785e08c27)) (q (w 0x17ea313c62f0c4d 0x1ccc01045fb8c5e 0xdde1bb80208c5f 0x82186c30d0041) (w 0x1ab401043098612 0x198639880208cb7 0x8217fc2ff0041 0xc3c010430b8616)))) (q (q (q (w 0xdc61b88020861f 0x821bec37d0041 0x1ca401046638da6 0x19a638e80208ccb) (w 0x82339c73f0041 0x1c8401046798e6e 0x19f638280208cf7 0x8233fc72d0041)) (q (w 0x1bb401046818e4a 0x8634580208d5b 0xdfa00fc01f06fd 0x541bf468b8d62) (w 0x6e00d837e802b 0x18ba1bfc6c10d15 0x46c059462f8d82 0x196e086865a8167))) (q (q (w 0xbfa330c6bf0cc1 0x47418742ff8d5e 0x190608a8640861f 0x12ba321c1150c85) (w 0x45431e44af822a 0x18f63518662822b 0x19a2331c6b90cc9 0x1b2c33946658d66)) (q (w 0x19ce36286788cd3 0x19f233cc6b50cf5 0x1aec33f467b8d56 0x19fe35b86808cfb) (w 0x82340c6a70d59 0x13dc3fc40218d06 0x1a2e09388b48d07 0x1684356c5130995))))) (q (q (q (q (w 0x49c3eb82688d63 0x92412388008d83 0x9bc13581250da7 0x9cc019814c8ddb) (w 0x7c39d470584f2 0x1c763c680150036 0xa3a390c16f09d5 0x1454457472585ca)) (q (w 0xcdc37b47298472 0xfbc19c85be8e5b 0xbea398c41f0846 0xfd418447338472) (w 0x104a39bc415081e 0x155c3fb473f8622 0x86404d478d91be 0xf3c2a847d7841a))) (q (q (w 0x9f448f80f88ff3 0x12fc2a9859a916b 0xfac1f487fe9243 0x248e1e783608fff) (w 0x156413e811f0981 0x1f9413549258806 0x5540ad8800924f 0x47c0a781889253)) (q (w 0xf0c1e5836c9257 0x2b605680da8797 0xb02496c1591191 0xa140c6492f84a6) (w 0x24ce29685a89263 0x24d628185050a99 0x24de088810f0311 0x37c12a83f9016d)))) (q (q (q (w 0x24ee01f830e9273 0x24f631d866d0a4d 0x100a49fc24d0511 0x21c082494188b2) (w 0x25160ac84d89287 0x251e0c784bb0aa1 0x152a4a4c1570515 0x1ec04d494b8a26)) (q (w 0x12f24a7c087129b 0x16743c749518a2a 0xcb24a9c5030a12 0x3e420983990072) (w 0x255e284859a92ab 0x167a4acc24b0abd 0xc04201495b8b0e 0x199c292495d860a))) (q (q (w 0x7644afc5030c42 0x258e01684c292c3 0x1492323c6210c8d 0x141c25f496583b2) (w 0xac430b861892cf 0x185e2ad84d88563 0x25a60fd81f90519 0x16824abc50312ad)) (q (w 0xc7440c496b83ae 0xb1c4ad496d8a3e 0xe0c424859a92df 0x12426c49718a3e) (w 0x25d625684be92e7 0x25de1d483ad09a9 0xa1a4b9c04712e5 0x12b425e497985b6)))))) (q (q (q (q (q (w 0x258e094896292f7 0x25f61c4838d0985 0x140c4b2861f0cdd 0x26061c684bc92ff) (w 0x16724b3c50312cd 0x157a4c1c52103ae 0x167225bc593096e 0xefc1af49859092)) (q (w 0x14844058982930f 0x2626015818a9307 0x5400f801b0cc5 0x25ae0ec896a9317) (w 0x16c24c6c5b50b59 0x141c25e498f8b06 0xe5401e49918a06 0xe0c1c387a49327))) (q (q (w 0x18ec3368522932b 0x26662c2859e932f 0x266e111822b0c39 0x7c00a801b0cf1) (w 0xb8417c499d8eb6 0x268631482e0933f 0x100a4d1c5610b61 0xeac26c49a587d2)) (q (w 0x269e0ac84ad125a 0x103c20883950659 0xd724d5c0111353 0x54c0c649ad8622) (w 0x26c600a832c935f 0x103a4a0c3e91281 0x1542218c3f10862 0xed42d849b38a2a)))) (q (q (q (w 0x26de1d783dc936b 0x12521e6c3cd092d 0x14442d449b987a2 0x159413c49bb8a1a) (w 0x26fe197842c937b 0x21324e0c4610e31 0x2062492c9250586 0x19ca4e1c4610a2a)) (q (w 0x27163c4801f0036 0xbf24e3c5850b35 0x85c0bc49c9859e 0x15024e5c4eb09ce) (w 0xfe4186421b8436 0x273e03e80f8939b 0x16aa4e8c45b0909 0x21c04d49d385de))) (q (q (w 0x275e0ac853693ab 0xefc1ac83a90929 0xc5428f84bc93b3 0xc0c180835893b7) (w 0x277e4bb849493bb 0xa1a4f0c05b035d 0xa2a4f1c2df02ba 0xe8c26a49e582be)) (q (w 0x277e4ef89e7874e 0x14d24f4c32f06b1 0x77409849eb8ce2 0x16c429684d693db) (w 0x27be2cf85830aa6 0xd36273834d09d1 0x27c626f83b5069d 0x15324f9c5b30af9))))) (q (q (q (q (w 0x8e445749f58a2a 0x249618b892493ef 0x216a4fcc5151309 0x27c42d449fb875e) (w 0x27fe18b835c93fb 0x1332500c437084d 0x13c4794a038a26 0x27ce22089f291e7)) (q (w 0x2816148804f01a5 0x1faa503c2cd13f1 0xf3c24a4a09859a 0x283603580d69417) (w 0x109a507c3d50aa1 0x19406a4a1187f2 0x28563d785b09427 0x285e13c82730299))) (q (q (w 0x1e6250ac5651429 0x17841b648d191a2 0xf9c3cc4a19877e 0x287603580cc9437) (w 0x287e27884b10989 0x5e4045820b0135 0x288e0bb88be9443 0x289627884b10699)) (q (w 0xd7a513c4f10af5 0xc5c2604a29866e 0x28b6105817c9457 0x101a420c2d71081) (w 0x118c4124817902e 0xb3c4b582fc945f 0x1114225840492d7 0x44408982868897)))) (q (q (q (w 0x28c6258856c8223 0x412519c2cd0f19 0x103a51ac5af043a 0xc0c4234a37887a) (w 0x41251cc7350602 0x4f413e4a3b8126 0x10cc2134a3d8542 0x28e43914a3f87e2)) (q (w 0x16c1de835a9483 0xc0418180cf0946 0xd72521c43706b7 0x2916180830300b6) (w 0x1cd42e883d300c5 0x141b384830cae 0x1746243836b0012 0x120c32985d90179))) (q (q (w 0xdac005800506ce 0x604154825f090e 0xc0c1ae89dd0ba2 0xd62002c56f0602) (w 0x1406645d1877a 0x1c6c18087e1148a 0xc0c20e835b087a 0x2904521871f060a)) (q (w 0xd6e22b895c800b 0x141ad84750e35 0x12a41d98104800b 0x277629c84ee86b7) (w 0x290e18383031289 0x332522c2a504ed 0xe542084a4780e2 0x20543754a49881e)))))))) (q (q (q (q (q (q (q (w 0x293616682f89497 0x237a527c23305f5 0x13c42bc4a51859a 0xef422b84a294a7) (w 0x295e239841494ab 0x10aa52cc5b30af1 0x165425e4345868a 0x29762b0834c94b7)) (q (w 0x16b252fc2a70da1 0x109a10dc5a90436 0x4f413c4a618ac6 0x29961fa840e94c7) (w 0x1322533c1f30a55 0x16c0674a698962 0xc04181835d14d7 0x29be1d885ae94db))) (q (q (w 0x128a418c2cf1061 0xa945254a7188ee 0x290c39584f10e4e 0x1ce438183070602) (w 0x1ce42be8a5f000a 0x1439c8579000a 0x8e41e9854e8e07 0x1cae152857c8e4f)) (q (w 0x1c0a521c1f10a55 0x1c0e00287390b66 0x15fa525c3f7084d 0x11043814a5f89ea) (w 0x153a002c0050e72 0xb342d04703846a 0xc14181841c94e7 0x29de166826894eb)))) (q (q (q (w 0x15fa53cc2db0201 0x29ee27a8439054e 0x290253ec11f0999 0x11842014005800a) (w 0x29fe14f857e9483 0x352540c14f0319 0xbb414a4a8380b6 0x120c2f380c6950b)) (q (w 0xdac005800906ce 0x108420e800504fe 0x10dc38f83050606 0x2651c8a6d0e46) (w 0x34a005c16f0521 0xa7c43f40d3806a 0xd9e11082f68607 0x5221b5c60d02c9))) (q (q (w 0x39c05b45e783d6 0xf5c324861081cf 0x5400f86648c93 0x24ba51cc74b0036) (w 0xd244e6492f85ce 0x20024e6c42b084e 0x278c14582dd014e 0xf9c2104a6d850e)) (q (w 0xe34222836c950f 0x2a2e01d81489513 0x135426c820302c1 0x1c862588720951b) (w 0x2a3e05c80bb0b91 0x742548c4611099 0x544e24a938572 0x1b4c13549c58f12))))) (q (q (q (q (w 0x2a56168859e8da7 0x124254bc44301a1 0xbc2de4a9986a2 0x9ac13782450492) (w 0x10dc21545bd8802 0x2a7629484ca9537 0x4ca390c4f30e41 0x171430080c51292)) (q (w 0x168254fc61d0c32 0xee42a04aa183ba 0x2a841344aa3843a 0x72c16c4aa185a2) (w 0x12c21041cb8382 0x29da552c0c50516 0x342087c10f0226 0x43417141138872))) (q (q (w 0x43c352410d8d7a 0xb8e1f388f0821f 0x1042352c235126d 0xa6408646bd887e) (w 0x24de2b58278821b 0x16ba352c6a50d85 0xf3c2a746c38a5a 0x2aa61cb832a954f)) (q (w 0x16c4555c5630859 0x2abe1528878955b 0x27ca558c5b30af5 0x11843dd4ab3854a) (w 0x2ade06f85ca956b 0x148c2ce4ab987ea 0x2af61508a469577 0x33403780690cb5)))) (q (q (q (w 0x1a9435080df0542 0x1aa408882db0202 0x1fec29a410d821a 0x196e1da885a8223) (w 0x1a406646a189d2 0x436086810e8d4b 0x15fa087c4410b01 0x105c54b46a9853a)) (q (w 0x110c06747fb87fe 0x104a55fc3ff082e 0xe142a84ac18ac6 0x4343644ac3871a) (w 0x1b261978886821b 0xd82443c03b0655 0xc1c3214ac580b6 0x45618381148c87))) (q (q (w 0x12ba320c3070c81 0xe7453344af860e 0x2a262818a8894cf 0x21fa563c2a114c5) (w 0xa6c3524ac9854a 0x25b6232896c9597 0x260a49ec5031279 0x8bc4e4498383aa)) (q (w 0xf8c1b783e0959b 0xf8e12a8ac687c3 0x25c24d5c3f51355 0x11944ca4971870a) (w 0x116422f836c932b 0x20562568814958f 0xaac05389731001 0x624136826903f6)))))) (q (q (q (q (q (w 0x56412288130516 0x75c1344801821a 0x56412288010312 0x75c012826c83af) (w 0x75e13f8005048a 0x20da400c12f04d9 0xa742bd4acf87ce 0x2b4e0ac828a95a3)) (q (w 0x20dc2038a8f158d 0xab41434ad5821a 0x204426b4ad78556 0x2b6619b84d49023) (w 0xf9439f4adb895a 0x262a39fc41d06b2 0xafc38c498b8eea 0x9da56fc70115bb))) (q (q (w 0x5b40d84ae18542 0x194c2414ae380d2 0x145c25e4ae58c46 0x10b2573c559062a) (w 0x9341454ae987ee 0x20fc2014aeb8186 0x80c29b4aed88ca 0x16dc2eb80bc95df)) (q (w 0xa8454b4af1821a 0x1f041d2835e95e7 0x75409a4af58662 0x2be629d84ec95ef) (w 0x1a6a57dc5a30ad9 0x16c257ec3cf07a2 0x202c46f4aff8a76 0x1434461480b8a2a)))) (q (q (q (w 0x77429248c389de 0x14962ac84c1097a 0x2bc2580c4610921 0x153a581c0c3018a) (w 0x24f2582c1f90406 0x2c1e2a5854f03b2 0x2a4a584c2cf0b3d 0x3d407b821903de)) (q (w 0x3220f7c10101fe 0x8661448287008e 0x10aa549c0570855 0xf6400a4b0b80a2) (w 0x159c2094b0d87b6 0x1bb608686ec961f 0x16da494c10d1251 0x43400645b7821a))) (q (q (w 0x16ee08685ba801b 0x17223ffc10d0ffd 0x4342df45c9821a 0x171608685c48b7f) (w 0x187a30ec10d0c39 0x43430c461f821a 0x170e08685c28c33 0x6fa30ac10d0c29)) (q (w 0x43439841bf821a 0x17ae08685ea8e63 0x266a158c10d0561 0x4344bf499b821a) (w 0x29b60868a6c92ff 0x1b4a2dec10d0b79 0x43454746d3821a 0x4360868a9e951f))))) (q (q (q (q (w 0x1d7a354c4f70d51 0x12f254fc43f0866 0x1a22588c5eb062a 0x10e43a04b1380e2) (w 0x2c5e21f874c962b 0x2c662e2861102c5 0x193a58dc29b0e31 0x171430e4b1d8c4a)) (q (w 0x15bc54f8b14963f 0x2c8603881aa962b 0x1732591c3d10d3d 0x171430245cd8b6e) (w 0x582593c133164b 0x19fa0b0c6190c1a 0x1da400f80150036 0x2cae2e4836c9653))) (q (q (w 0xbe417e82dd1335 0x2cbe1988358965b 0x7c407c4b31877e 0x4644214b3383e6) (w 0x2cd658580ce9087 0x2cde310864b08cd 0x9a4135802b164d 0x2cee198841c9673)) (q (w 0xcdc19c8a8f0c81 0x1f362dd87cc967b 0x9a24d0c1bf1341 0x29c5784b3f825a) (w 0x11fc23e863e9683 0x1c940b3881e9687 0xe4c251481f8526 0xc4c5954b458736)))) (q (q (q (w 0x23860a788e0968f 0xdd42628887098d 0x216a443c50f0a16 0x170c3184b4980a2) (w 0x2d36093818e9697 0x2d3e274805709cd 0x231a5a8c1591025 0x14742f548c7823e)) (q (w 0x2d560ac818c96a7 0x13125abc33706b1 0x71c545c4c71516 0x107a5acc50f0a16) (w 0x1540824b5b8186 0x2d7e029810496bb 0x2d8628685110b71 0x1bec0938b590ee9))) (q (q (w 0xb343c84b638532 0x2d9e3e6842096cb 0x2da60e681c7047d 0x2dae16d822105f5) (w 0xb6c17b82c304f9 0x88428685110b62 0x13a45b48191032a 0xbda0c8c50f0a1a)) (q (w 0x2db6110819596ca 0x143428882db0b61 0x6445b686fa96df 0x69c066419196de) (w 0x6465b48191034a 0x2b620d3c7e3084d 0xb0c5704b698aa6 0xccc4f3835896db))))))) (q (q (q (q (q (q (w 0x2dce16f85ea96e3 0x2dd628685110b61 0x2d945bbcb6f05ed 0x8845bb4b798442) (w 0x1bec15080cc96ef 0x1a43174b7b96f2 0x9545bd81a311da 0x1bec5bb82c316da)) (q (w 0x77c25f41a396f2 0x1c434c41db83b6 0x2dde16682f696db 0x143428885b30b51) (w 0x2df6443877496f7 0x2dfe16282cb0c3d 0x24a612382491251 0x2e0616382cf0bd5))) (q (q (w 0x2d961288b650df5 0x2d8e3708b630525 0x90c5b282690df5 0x2d8c14982950532) (w 0x1f3a5b1c1a305da 0x93426c85bb066e 0xb6c14682870ab6 0x1c4c0c8877f0e5e)) (q (w 0x234619b88d08f9f 0x17402f87cf0b61 0x2d8c3898159031a 0x1b84110850d0a22) (w 0x1f3e0d181910efe 0x2d8e19f80c511d5 0x1e425b2c15911a1 0x2e0e27b87750a2a)))) (q (q (q (w 0x90411f81a5148d 0x6960e381cd0f9e 0x166a3e7c6010c31 0x3425c2c58508ba) (w 0x185c1434b87887a 0x2e43e6461782b2 0x13c0cb817c9713 0x2e3630f86769717)) (q (w 0x17aa5c7c11f04d1 0xa640664b918a62 0x7340c881a51716 0x2de437d81a302f6) (w 0x6460d28191039a 0x1dd428a812712e9 0x68e37086fb16b2 0xf3c19b884f0ee9))) (q (q (w 0x1dfc43c875b110e 0x1e24287850d069a 0x1e220d2c87f0e96 0x69415382a50346) (w 0x143c286834d0efe 0x16cc3b441a38f22 0x2b620d1c9bb0346 0x12420d2c7990ab2)) (q (w 0xdec10d41cd879e 0x21e628881a309ea 0x12f2443c3e70805 0x2db406b4b59862e) (w 0x2db61e784970212 0x1d2c5b684570829 0x1b8425e8311062e 0x2db63ba8789095a))))) (q (q (q (q (w 0x1da24e1c3171385 0x1dfc2d98b8316da 0x15c43c484f709ea 0x21e60d186e110f2) (w 0x242a5b6c55d0f31 0x90c1434b7982b2 0x8d44d987909707 0x21e63c483cf10f2)) (q (w 0x16c4dd857101a9 0x1d6c19b8789105e 0x1dd4278877f0226 0x1da243cc1a310f2) (w 0x65243cc87916f6 0xa9437086fb046a 0x16ac16d8789054e 0x21e42b9850d0a22))) (q (q (w 0x1541a741958346 0x21e611a82f68347 0x132a5bdc317080d 0x116c2484b8b823e) (w 0x249623089249727 0x27b626089ed0979 0x26925cac24704d1 0x2c7a5cbc31708ba)) (q (w 0x199a5ccc02b014e 0x191c1eb4b9b8b86 0x191e12c887487af 0xc7c2604b9d87ea) (w 0xcfc4844b9f8252 0xe2424b490982b6 0x16fa5d0c3c706c2 0x15425d1c61902ae)))) (q (q (q (w 0x2c141464ba5846a 0x1614222859a974f 0x125422d83ca9753 0xb242ce4bab8926) (w 0xa5c3cf4bad8b0e 0x12b418b89508f3f 0x2ebe11782f692a3 0x7642a54bb1859e)) (q (w 0x36e06d82b69767 0x17aa5dac45f092d 0xacc06e4bb7844e 0x58c30a860a81bb) (w 0x2ee644b81048567 0x63406280270b7d 0xa345ddcaeb0312 0x2bb61f38aec977b))) (q (q (w 0x33a5dfc0350829 0x1ea43178bc180ca 0x3dc07c80df0072 0x2f0e0e38475082a) (w 0x1e225e2c14f09b5 0x16c0c68bc7846a 0x2df25e4c6e1029e 0x6543bf84fd12a2)) (q (w 0x1dd25bec7890e96 0x1ea439480370996 0x3ec0508699010a 0x16c416180f701f2) (w 0x1e2411a8b6f05ee 0x14440e3849f0936 0x143c28583750a1a 0x21606586e10322)))))) (q (q (q (q (q (w 0x3345e48b4909dd 0x14344dd808516fa 0x10f420b850f06f6 0x1ca43c440858f22) (w 0x1a6431783e30eea 0x646034807100de 0x1e4404282a1019a 0xd744638774810b)) (q (w 0x56419b890b0316 0x14345a484ef0efe 0x105c287850b06f6 0xafc3898bc900b6) (w 0x1da404280cf0dc2 0xa840c880d686eb 0x1da4042879106ea 0x1e2411c810a810b))) (q (q (w 0x16c416d82f705f2 0x16fc2fb850d0a22 0x1fb455280b90176 0xb345b08713048a) (w 0x21437d872f0f22 0x10f43a5819187ce 0x29542a843758ed2 0xdee0ee8aa103aa)) (q (w 0x2ce430c858711bd 0x9a4397850106f6 0xa240fc80470b7e 0xac39782f71026) (w 0xb343f6824504d2 0x6445e1874a86f7 0x1da40e781c705b2 0x18ba042c375010a)))) (q (q (q (w 0x2cd4067827b0066 0x1b845e382f70586 0x15ac1fc80d10542 0x2dd416d8437084e) (w 0xb345e382f68323 0x1b8414d80d0838f 0x10dc0c886fb038e 0x73e3c88b7505b6)) (q (w 0x1c4c3f680b906f5 0x1bec16681c7039e 0x2dd416d87910322 0x10dc51f874b0f12) (w 0x2163b480850eb6 0x2baa0c8c55309ad 0x1841af41c782b2 0xdd603780cc839f))) (q (q (w 0x65424385b51375 0x118441b4085810a 0xdee23183cc832b 0x16fa1e6c2dd0bd5) (w 0xb7430c4501818a 0xbdc0c188128a17 0x143e22180d48a1b 0x135a288c15f16c5)) (q (w 0x9a2317c1ff040e 0x91417b88130306 0x86400685e88d33 0x1bee02d89ac8dc3) (w 0x62a389c3190811 0x75e09384ad03ae 0x1cbe41b83170f91 0x16fa3a5c109149d))))) (q (q (q (q (w 0x48c30e475b8176 0xe942a747698c76 0x1245a04775875a 0x241f387a1083a) (w 0x1e26094818e8eff 0xea42104791804a 0x231e06285c88f93 0xcfc0c68041150d)) (q (w 0x2604201415b82b6 0x11242af433f863a 0x189432784689303 0x193e1b484688c4b) (w 0x26624d6c3e716f5 0x141459549bb88ba 0x24b60ac892d15d6 0x62c0c781f902c9))) (q (q (w 0x2956025818a949f 0x2aea5b0c64b08d1 0x17ac3338abb8b0e 0x2a125b1c45d0c42) (w 0x2dd638c8b6f84a2 0x5925bec5870b39 0x2bdc09a818d036e 0x2d8c5b04bc3949e)) (q (w 0x152c3c34b618c42 0x2aee1638aba96c7 0x157a5e3c38b0805 0x18145e14bc98b16) (w 0x2f2e2dd85c50c16 0x2f360c58af70319 0x2f3e281850910c5 0x9ba127c5c5049d)))) (q (q (q (w 0x23225e8c2cb025a 0xb5c45a41838306 0x17f43068bc29193 0x2f325e9c6210c7e) (w 0x2f0a5eac55f0506 0x12bc32085fd0c26 0x2f6615f870a97af 0x2f5c2af844917a5)) (q (w 0x2f525e9cbcb015e 0xdb432086050892 0x2f4c06185c90b8a 0xf9c1988353066e) (w 0x2f4e02483890012 0x2f4a5eac5c7018d 0xf9c20e87a10632 0x17ac1638b6097a7))) (q (q (w 0xb1c5be4b6188ba 0x197c55d861497b7 0xcf4527860b0cbf 0x7e4115823516c2) (w 0xa4017818f0316 0xcc45954abb8712 0x2f4c2034bdd8632 0x26b64d683e7080a)) (q (w 0x1e1c49ac2351269 0x18624d6c9ad17a7 0xafc38a436b86d6 0x2f86157855e97bf) (w 0x63a4c4c0251311 0x1c625f1c0250056 0x2f544cd4be58532 0x21c032805897ab))))))))) (q (q (q (q (q (q (q (q (w 0x2dbe0a78b6e97cf 0xf5e19883d706c1 0x119422e8b6f0e22 0x8cc11a814f16ea) (w 0x940158be30316 0x107420080090efe 0x141c2af4b6f87ce 0x11741eb8b758a12)) (q (w 0x8d4141879508ca 0xac5f1818b0466 0x1004004877f004a 0x2dbc1f3841d0f42) (w 0x2dbe11a8bde87af 0x2fa61d183ab0a95 0x2fae09082cb04dd 0x2f2a5c4c0bb1711))) (q (q (w 0x1f325e5c02d062e 0x2fbe0248bed8012 0x2fc61a98337149d 0x2e2600480491711) (w 0x1f325f9c08700b1 0x2fd60248009024a 0x2fbc0148bd5031d 0x1245fa826d048e)) (q (w 0x1e841f3841d080e 0x634582879497ab 0x88c166835306a2 0x192c198862097df) (w 0x4525fac38908d2 0x2fbc2af8619066e 0xb141668bf50892 0x484093800907ce)))) (q (q (q (w 0xcdc31d864297df 0x165c2af8bf78662 0x2f225fcc38917ea 0x2fee1988bf70c76) (w 0x9241368bef04d5 0x1074202840717aa 0xb343c74bd587ce 0x2f4c5ea4bef92a6)) (q (w 0x117431f4bd5935a 0xb245ca4bfd88ca 0xcdc1a98bca972b 0x193e1b1864e9797) (w 0xf9c20e8b8917a9 0xe143244bff8f42 0xd845278233046a 0x1dfc012802b17c6))) (q (q (w 0xcc419b8bcb0806 0x2fb2324c00907ce 0x29c3244c01814e 0xf9c20e804917aa) (w 0x2602324cbff0f42 0x49c1c48bdd0c86 0x2dd41028405080e 0x2f5619b83e7048a)) (q (w 0xe14409818506c1 0x1124322846905ba 0xf9c0938b3d0abe 0x2ffe2008651048a) (w 0x300e0c481510c31 0xb7c0a882010411 0x2f742c4810d1336 0x2cf4201855f0626))))) (q (q (q (q (w 0xcdc2998bd517fe 0x17141f38b750662 0x49c12285c90cee 0x56453642018242) (w 0x112415786448413 0x2ec09282048893 0x14cc2e28bd48a67 0xbdc1a989308b13)) (q (w 0x99c5ff82350806 0x14cc2e483e70402 0x80606180c50b12 0xb2c162899b1805) (w 0xdb2498c24504d2 0x26ec5fe85a1178e 0x2dd449882670402 0x16fc2e483e7048a))) (q (q (w 0x3142c485330b8a 0x204a100c3310186 0xb7c30c4589830a 0x8cc2af82f7056a) (w 0x2cb4104810b0c86 0x2449882cd0242 0x2f1e2fb824516ea 0x8025eac38b0b41)) (q (w 0x1dfc4d642018012 0x1e841f3841d0402 0xf5c37e4bff8c92 0xb45f18403046a) (w 0x107410089ad17fe 0x8061f386490f42 0x9841628b7517f5 0x63c24884590b7a)))) (q (q (q (w 0x241a983510626 0x9861f3841d0092 0x101c5478bd3158d 0x12400482610806) (w 0xf9c20e83310f42 0x125417a85bc84c3 0xf5e024800906a2 0x101c5478787158d)) (q (w 0x12400483e707ae 0x2a6420143d78662 0xf9c11a83d70c93 0x2fec5f0826a87af) (w 0xf9c5fb8bdd0492 0x2b1c54784071533 0xcc41f3845908be 0x10741eb826097c3))) (q (q (w 0x1922130c3e70f42 0xf9c20e826108c2 0xabc59642618402 0x2fdc31d848f0abe) (w 0x2dd4198836117f6 0x8d437e8b6f0506 0xac0c7818b083a 0xf9c3d0877f004a)) (q (w 0x118422f84590012 0x9844d684010402 0x100c016877e855f 0x26b415783d787ce) (w 0x24c43e6426184c2 0x107402485c50b7e 0x2e400487a107ce 0x49c4b38b7b0176)))))) (q (q (q (q (q (w 0x1252157c26107ce 0xa1405682b705ea 0x199c2f6860902ca 0x25844b2897f0746) (w 0x8d40ec81f90092 0x62c2ad8553095a 0xac3c88b9f12c6 0x116422f877f004a)) (q (w 0x26b413082010012 0xf9c20e87a1055e 0x2b615789ad07ae 0x804056846107ad) (w 0x2a62056c2af135a 0x1041af41658672 0xc4c19c8bdc8403 0x4141dc85b084c3))) (q (q (w 0x17b60228a54855f 0x62a304c08301f1 0x17b421080470082 0x194c24484828bdb) (w 0xe2449e86230aa2 0x1014203844b17d6 0x1dfe11a8775126a 0x18924b0c38b0aa1)) (q (w 0xdc2f3497f9586 0x108402387cc8bcf 0x26b61ab8351031a 0x25fe3ba844512fd) (w 0x159414a83571501 0x15442a6852d0b62 0x132c495829494ab 0x1c0a495c5610aca)))) (q (q (q (w 0x24ac2d8852d135a 0x8d40048a550a26 0x1dec38c82ed0622 0x241f3897f0806) (w 0x24ae05c80bb046a 0x25861e5896106d9 0x12342a8838b1279 0x17b4090826705fa)) (q (w 0x1dd449a8961151e 0x11f41f3877f046a 0xbf413385ec927b 0x100c563848b151e) (w 0x8d43ba8935127a 0x1dfc49583e70efe 0x2b400483e7126a 0x9242e4477f8f2a))) (q (q (w 0x1a2c136831f1512 0x1a2e0938405080e 0x924495c3a916cd 0x101c136868b063e) (w 0x1a2e093800907ce 0x25f42228b4308d1 0x16fc32883170806 0x1a2c05d80b9151e)) (q (w 0x1dfc09389670bda 0x1dfe056800907ce 0x192c21080c30b6d 0x11a61c4846917ea) (w 0x1082058c0c30161 0x16fc0b2864b8186 0x112c1c484691686 0x2dd42998405080e))))) (q (q (q (q (w 0x5961f38245154a 0xe9416e858906bd 0x197424186450752 0x824320855f089a) (w 0x2a3c5ba89310242 0x59405c85bf0b8a 0x241f38245154a 0xad432242098a66)) (q (w 0x204c26d86410abe 0x82405642b5848a 0xc4c20142098efe 0x2a3c23f8ac708d3) (w 0x2e42df8b751686 0x914552853302ca 0x2b4004820907ce 0x16fc49841658efe))) (q (q (w 0x49c10280b90b8a 0x14cc5ba8aa502ca 0x241f3877f048a 0xdb43ba852282cb) (w 0x172411186670413 0x4945f586ed0b6e 0x1626135824904de 0x17ac02e899b135d)) (q (w 0x88c2e146458c76 0x11c291818d0cce 0xeb421087030082 0x191632283a9074a) (w 0x155c123859d0b12 0xb345f5826b12a6 0x136c0c2835e8b13 0x11942c446678c82)))) (q (q (q (w 0xf9c00484050896 0x1f345f884208b13 0x9942f685bb0c16 0x2405c80bb07ce) (w 0x16fc4958bfc8ddb 0x2e405d83e70bda 0x100c4a9877f8012 0xf9c13282630dda)) (q (w 0xe2c10442638b12 0x266c4dd8aa10b42 0xf9c5ba82cd12de 0x11342af42098cde) (w 0x822495cb3d0ddb 0x2ec0048a8f0b8a 0x162420082630172 0x16841c586449263))) (q (q (w 0x99c1f3896f1376 0x100449885ed0242 0x16241f3826316ea 0x191600480ad02ca) (w 0x17a41d480c70841 0xf9c547800d06da 0x3605c80bb0012 0x24c619c805d06b9)) (q (w 0x1194222846115c9 0x18a4085899e927b 0x258630e81bf0bf2 0x19ae29181150cd5) (w 0x25842c38b7d0abe 0x63426d82330446 0x10843818041008e 0x24f41d483a5075a))))))) (q (q (q (q (q (q (w 0x11841f38b750012 0x19ac2ce493d88ca 0x24f4006466b8abe 0x11943bf812104ce) (w 0x2dd43228403088a 0x594056858904c6 0x1dfc41b426387ce 0x49c4b385ed0d16)) (q (w 0x59405683e704c6 0xeb42e4866684c7 0x108457280c3074a 0x11942cb8bf90abe) (w 0x814225826b08c2 0x2dd42998405080e 0x16261f38245154a 0x16fc2e28461178d))) (q (q (w 0x91455285890172 0x1916299800907ce 0x171432282090805 0x242c480b9151e) (w 0x2a942998165015a 0x82613183e7048a 0x54440e81fb1025 0xb2416885c50c3a)) (q (w 0x49c10282690172 0x14cc5ba8aa50412 0xf9c0b28263048a 0xd4c5e141658012) (w 0x293a104c42111e2 0x8d44bf42638c1e 0x19160b28ade8b13 0xea41d282010841)))) (q (q (q (w 0x2f3402384208ccf 0x181419c868b80ba 0x1dfe00086670c76 0x29c30286110411) (w 0x1f345e584208413 0x24f6016800907ce 0xc4c3bf863b0412 0x82600483e7005a)) (q (w 0x93c406811f0bd9 0x6f45ba82990152 0x30c49f41bd8012 0xbc014818a849f) (w 0x1e52406caeb0b92 0x2b941d283ad0e06 0x112c1c4893f8f1e 0x241f38405080e))) (q (q (w 0x8d45f18af092ff 0x941b0499f8012 0x10840228bcc935b 0x17fc2dd80c502ae) (w 0x63c2898b8a935f 0x16ba52ac2350aa2 0x1364296855b12f2 0x162254cc15911aa)) (q (w 0xe941ac4589926a 0xd4c52a87949587 0x1dec258831106a2 0xd44478878486a3) (w 0x1e521a8c3e70836 0x108406280a7133e 0x19144bf83e706a2 0x1e521a8c0ad02ca))))) (q (q (q (q (w 0xf9c1a884030b12 0x7421a8c0ad0012 0x21440341d1810a 0x1a0e04286828b13) (w 0x200a16ac08505a9 0x2143ee4803810a 0xb9604282e48fbb 0x2412403c0851235)) (q (w 0x2143924905810a 0x5604280148e4b 0x7a00dc0850035 0x2144d8401f810a) (w 0x25fe0428b0c9237 0x210a0f7c08503dd 0x21440f4843810a 0x2bac4c480bc810b))) (q (q (w 0x267e0048af0903f 0x255c3c749b1805a 0x1774301813494ab 0x2cf60ee8134961b) (w 0x12bc2af82ad0c35 0x26ec59e85fd0c06 0x255c104844d1752 0x1c01684010c8a)) (q (w 0x2b40b286670bda 0xd4c5eb44af87ce 0x29c05484210abe 0xb40b283e7127a) (w 0x5940568209089a 0x6f4388461b895e 0x30043e441bd8df2 0x6f405684af0c36)))) (q (q (q (w 0x12be1f38165005a 0x188430183a90d15 0x2f40de85d70bba 0x6f600480070002) (w 0x256230dcb3d0311 0x29c05e468b8b0e 0x241b685e111e2 0x180c57b47c9805a)) (q (w 0x2bc42ee85ed02b6 0x240b283e7017a 0x17765ec86f282b7 0x1a02301c00904c1) (w 0x594104493d802a 0x2954056847d08fe 0x8261f38a4108c2 0x26c20e3c1c702b5))) (q (q (w 0x2566127828d02ae 0xb3c0c78b3d0b41 0x17ac300899b06a6 0x11f423f8b430c76) (w 0xbc42d0435392de 0xd4c1c1838b092e 0x2c0c210895905be 0x290452a802d0412)) (q (w 0x59405683e708c2 0x2c3405e42098012 0x23c21a9c0070bda 0xb4257815b014e) (w 0x2b920adc3e70806 0x2d04257c4210752 0x824004816507ce 0x26c623280ad088a)))))) (q (q (q (q (q (w 0x1796063865f0bc9 0x8d45b083a90842 0xc5f182230456 0x111423281bd1362) (w 0x59405683e702b6 0x203a0adc2090012 0x1c444a982430532 0x56c0dec6f916ea)) (q (w 0x120a0adc16507ce 0x186432b81150dda 0x2a45758151037e 0x10841d4835315e2) (w 0x2b921a9c0091606 0xb3c4dd85a10716 0x71c4b7820906a6 0xb458184210752))) (q (q (w 0x56c00481650806 0x12ba0e3c0ad07ce 0x240b283e71606 0x2b4222815b0412) (w 0x157a1a9c1c708ca 0xb1c2cb8619022a 0x42c2fc899a822b 0x45433582f90b0e)) (q (w 0x1084141c283050a 0x8d40ac8b610752 0x2624111822b0466 0x71c232835317c6) (w 0x82400480ad07ce 0xbea0adcbd302b6 0x1840ff81c78216 0x181c2fd81350312)))) (q (q (q (w 0x2f5c08a86410446 0x4562cb855f059e 0xd7c0308187038d 0x6fc2fc862905c2) (w 0x45426d81550c3a 0xeb421087cd015e 0x1dfc57283a9074a 0x45616782c70012)) (q (w 0x556111823312c1 0x18142fc80610215 0x71e0c4818d026a 0xbf40e381ff06d5) (w 0x19ac2c3815505ee 0x61c08582fc82ab 0x19bc2fd835f00c2 0x136c2a9859d0a46))) (q (q (w 0x42a0aac15509aa 0xb8431585f9039e 0x6dc11582f705fa 0x1f3405781550372) (w 0xe941d684210e06 0x243bf8ae50752 0x2b42258165022a 0x56c2028465156a)) (q (w 0x8d42f240af87ce 0x63c21082230456 0xc01780291576 0x1194203877f156a) (w 0x5940ad844b080a 0x2bc1f38009015a 0x2be0b283e7037a 0xb3c08ac2df0c39))))) (q (q (q (q (w 0x42c4cd8b2d05f6 0x17d432180610d16 0x1dfc4d785c515ea 0x30c1d688d502ca) (w 0x112c57283a90842 0x56c2028465156a 0x2bc1f380ad0012 0x8ac119828282ab)) (q (w 0xa40c7818b0446 0x23543818155005e 0xea41d283ad0842 0x2ad4225840715ca) (w 0x2bc1f3840508ca 0x2be00480ad02b6 0x198404782ef0209 0x9ec0a1814703a2))) (q (q (w 0xb0c07b80e101be 0x2dd43b989530486 0x115c05786bf0df2 0x5941f3815b080a) (w 0x180c0548bfa815f 0x2c0c4ac82dd0842 0x100c3c78009005a 0x2b423e83e7080a)) (q (w 0x2bc322816506a2 0x5561f384030626 0x5645778b070f29 0x56e3c7863b0cea) (w 0x207c203877f1019 0x117c56385e102b6 0x11fc23e81550912 0x2bc322878f06a2)))) (q (q (q (w 0x240b280ad07ce 0x6340208420815f 0x248446685a082ab 0x61e56780ae82b7) (w 0x293a0dec0410319 0x940158b9f095a 0x6520e3c0bd0002 0x82605781cf87ce)) (q (w 0x552141c0a7095d 0x170c4cd83a902a6 0x2bc42eb85df0c42 0x2ba0a9c009017a) (w 0x11141414155862e 0x176c30681c68507 0x9413185e8838f 0x242f68af1018e))) (q (q (w 0x42c15882f8818f 0x6344c28233096e 0x11c02081bb058e 0xac0918af102a6) (w 0xeb421087bf018e 0x71c2fb8bfd0752 0xf9c0aa84070506 0x2bc4b6800902ca)) (q (w 0x2b40c384450412 0x254c14c88cc818f 0x31c37c871112ce 0x12ba063c0af02ca) (w 0x25b400483e70186 0x111423080af018e 0x2b9405641bb815a 0x71e057896d0012)))))))) (q (q (q (q (q (q (q (w 0x17d42f780db0c29 0x108414282f90216 0x88c11981c70752 0x156c57887911312) (w 0x240b284c10bda 0x6ec056844508c2 0x31c1f38155080e 0x166405785210b26)) (q (w 0x92c0a940db830e 0x148406d802b096e 0x2b4222896d02ca 0x55420381870376) (w 0x31e05780c707ce 0x258c16382cf02a5 0x55420380c7130a 0xf9c0c384450376))) (q (q (w 0x2bc4b68165015a 0x36e18b8990818f 0x24b2063c0af018e 0x269c484833f173e) (w 0x2bc00483e7095a 0x6ee063864482a7 0x71e3c8896512c5 0xb7426181df05a5)) (q (w 0x2f41b0824f030a 0x207c5778703038e 0x19d45968155080e 0x18ec2f086270cda) (w 0x1224245845f158e 0x11f40dd8153030e 0x59405683e708fe 0x54e06380af0012)))) (q (q (q (w 0x55600a801f0cf5 0x19a20e3c11704f1 0x6fc32b4209803e 0xa2424182df05ba) (w 0x48c203855b1606 0x25f418e833f0252 0x240b283e70c4a 0x6ec0a980c7015e)) (q (w 0x24fa0b2c0ad088a 0x61c222816506c6 0x54c0638009015a 0x7c00d867c815b) (w 0x36c05640c7802a 0x14540ad40ad815e 0x36e1228aa4815f 0x2a3a0a9c3a91585))) (q (q (w 0x6c49e415b81b6 0x46c0e34165803e 0x6ee5508b38830f 0x9f447a82c30d61) (w 0xbb404241bf827a 0x71e2b285ac810b 0xa0e17682638f96 0x1f2c5238a150209)) (q (w 0x120a158cacb05da 0x18f2169c36306ca 0x74219fc015003e 0xf9c0ad435185de) (w 0x16fc062896882b7 0xd4e16f824f05f6 0xdae4b7896b0c39 0x25cc54644af86a6))))) (q (q (q (q (w 0xb7c3e48162896f 0x2f4003824f15d6 0x11fc5a185db0c1a 0xf22c9c02d08fa) (w 0x12ec099459780ee 0x2d0c1348aa10c02 0x16842cf838b0aae 0x179637386cd059a)) (q (w 0xdac17e81fb05f1 0x17a63748719059a 0x56c1a9836b0e01 0x100c016895d0bd2) (w 0x18ec15887bb07ce 0xe0c2468b4306da 0xb42f2847d08fe 0xf9c201895d0f76))) (q (q (w 0x1c42874353815a 0x164a1b5c3ff0d12 0xdb41b5850f82b6 0x11fc243856f082e) (w 0xf9c201895d08fa 0x29cc38c436b8212 0xbc43da45e98dd2 0x2c0c2f7caed0b42)) (q (w 0xe2c016895d0e02 0x1ed2301c3e70806 0x125c2d082f11606 0x164c1c1838b15da) (w 0xa843ed86e70b27 0x100c016895d04be 0x15bc2da460d87ce 0x1b3a313c4870c4b)))) (q (q (q (w 0x2b437382830b26 0xf9c201802d12ba 0x2bca2c9c6270f76 0x121c2b7841707fe) (w 0x1c322c9c25f0b26 0x17ba0dfc719037e 0x17be1f384030716 0x4cc314c55704d1)) (q (w 0xb3428a851d0b3e 0x1ba438c85e90e2a 0xdac2f2450f8a1e 0xf9c201895d005a) (w 0x29cc523869e86d7 0xdac1c585e90c06 0x17941a984970212 0x25743dd802d0b26))) (q (q (w 0xa0c05683e70806 0x2b430643538c4e 0x1804287436b8f76 0x11fc0568b4306da) (w 0x100c016895d08fa 0xc4c1b587bb07ce 0xdae1a983e70806 0x143e1b5829906a5)) (q (w 0x143c2f2829b06a5 0x100c4ae802d06d6 0xd4e05683e70f76 0x2b43678317037d) (w 0x6fe1f384030622 0xdae066805b15e9 0x143e1d48b030841 0xf9c201802d04be)))))) (q (q (q (q (q (w 0xb7c14645938f76 0x2bc42eb804b0b86 0x187c32045e5817a 0x157c16f84b509a2) (w 0x1794054824f15d6 0x2ea45848b030842 0x164c25acae5089a 0x141a9896f037e)) (q (w 0xf9c201802d04be 0x2c0c47841bf8f76 0x23d426484f30f0a 0x1b9c38c891d027a) (w 0x97c00280ad037e 0xf9c201802d0622 0x196425741bf8f76 0x2c0c24185ef0caa))) (q (q (w 0x100c1b28363005a 0xf9c234436587ce 0xb428741bf837e 0x12d43dd83e70806) (w 0xd4c05687db08d3 0x100c016825f000a 0x25bc0df87bb07ce 0x12be1f384030626)) (q (w 0x1b9a25ac4f314d1 0x12bc0df80ad0542 0x5400d8208837f 0x1354279870e8413) (w 0x1c341d483ad099a 0x9a408f84bb15ca 0x167c4dd85570aa6 0x1ba42f482cd0a26)))) (q (q (q (w 0x141a980ad0d9e 0xf9c0df84030622 0x9a425d8b38895f 0x91453982cd1542) (w 0x100c20280b901b6 0x2b4257846907ce 0x100c016800506a6 0x11a64b783e7080a)) (q (w 0xe2c2f48a7306c9 0x1014002835308d2 0xd961f381bf0806 0x9a459c81d505ed) (w 0x157c0ae864288d3 0xb14165858b0c32 0x12cc15a828508d2 0xea41d68421123a))) (q (q (w 0x16fc05683e715ca 0x197412282d30b8a 0xb7c268816282bb 0xad620d82890516) (w 0x136c08588af0a69 0x7540ee828505fa 0x9141348b3908d2 0xb14165861c895f)) (q (w 0x190c4f184af09a3 0xad4210891d0966 0x5741b4844d0abe 0x16fc2e285f70c22) (w 0x56c06d82450cee 0xd9438c87010172 0xb40028353015a 0xf9c0df84050806))))) (q (q (q (q (w 0x167a0dfc2bf02bb 0x199c57243658c52 0xb341c589bb001a 0x257413f86cd14e6) (w 0x1eec1f38403037e 0x36056835302ba 0x340dfc29b0561 0x2c6c158400d82ba)) (q (w 0x9fc00683538dce 0x2f22006c0ad02ba 0x93c21082b505ba 0x2f458180070152) (w 0xce4210415d8012 0x2a8c08242b5818a 0x12be1778a3486d3 0x2bfa287c2ef0b5d))) (q (q (w 0x15bc55f458b85de 0x314478459380e2 0x2bd411c80628bcb 0x201a2f4c0ad0eea) (w 0x1f6c15845ef895e 0x35a301c27f0d9a 0x2bcc373460d80e2 0x2b42b7841707fe)) (q (w 0x189e0068461090e 0xe94315c89106bd 0x2b7c2328ae50752 0x1f6c002800d088a) (w 0x572321c627015a 0x17643078407135a 0xe2432986570cb2 0x2b942418465070a)))) (q (q (q (w 0x3422280ad07ce 0x5763138643000a 0x1b8a2ecc40106b1 0xc642dd85cf0bd2) (w 0xe9405685d90fc2 0xea454380c3018a 0x1764150836a8bb3 0x190c002800d02ba)) (q (w 0x176609e84b482bb 0x183e48288411191 0x189e57283a9150d 0xbac17282d50fa5) (w 0x57615f815c8c87 0xa640c386430f3d 0x118422286268c87 0x1bf2313c00d08ca))) (q (q (w 0xa42dd85cf0bd2 0x30c5728af502a6 0x11141f38627056a 0x3423084650dd6) (w 0x22c04d45e982ba 0x19162228ae48c4f 0x17a60ae85e90e01 0x17a437480ad0c05)) (q (w 0x1194322415d82ba 0x3423087230bd3 0x36c2de81528c07 0x108423082cd0e46) (w 0x1c2a322c3e70752 0x1b643018645037e 0x57400680ad08c2 0x93c06e80b08c07))))))) (q (q (q (q (q (q (w 0x9b4203802f0b7e 0xf9c06d824502b6 0x81c17040b18be2 0x1ccc17e854f0556) (w 0x164c36740dd8472 0x1c5406e8689015a 0x2c4244848b0c5a 0x11fc563845f0c7e)) (q (w 0x34222815d0012 0x117c31f80b106a6 0x574004847f158e 0x2b4301800d088a) (w 0x101a06ec6030ede 0x120c1c4865d151e 0x19320adc44515ca 0x56c32786510162))) (q (q (w 0x2c61f380db088a 0x54a0adc5fd0265 0x8042de42ab8802 0xe9421082ab080e) (w 0x11141f38ae50752 0x119406e8009090e 0xaae0ae82cd001a 0xaac1a942e18e32)) (q (w 0x1b9a170c0ad05c2 0xaac0584353815a 0x1406e8487001a 0x360ae82e104fe) (w 0x157a058c31717c1 0x3762e484b90892 0x2f8419880b115a9 0x372058c46107ce)))) (q (q (q (w 0x101c136826b1002 0xf9c324841c81bb 0xaae2b787fa82bb 0x105c3738af30e01) (w 0x2b4230856f090e 0x2c41ff800d02ba 0x1e8420e804902ba 0x2c600683e70012)) (q (w 0x101a0aec0df03dd 0xf5c20242e197ba 0x2bcc36c43d787ce 0x11262b7841707fe) (w 0x1c5406683d31625 0x1b3a25cc64306c2 0x9425c85938c1e 0x12400484011682))) (q (q (w 0x2b43ed87e908ae 0x164e3f485928973 0xb5429d84f309cd 0x4f451e870f11ea) (w 0xcbc321883d066e 0x101c05685930fd2 0x2b41f387db0972 0xf4c37144b988ae)) (q (w 0x8c31e80650d0a 0x2ff42df826106c2 0x3341b580df00b6 0x2405686a303de) (w 0x19ca1b5c45d08ae 0x334034806f02ba 0xf8c0104593830e 0x1a4038806f0d26))))) (q (q (q (q (w 0x164c47188e70b7b 0x242008b410056 0x33402d84570092 0x12400483e705c2) (w 0x12e4061845d08ca 0x12e4061804906d6 0x2845b5810485c3 0x239c0858685010e)) (q (w 0xef425180cb0dc6 0x8c012863d06c2 0xdb43f085bf0bf6 0x37c198826117fa) (w 0xb8415086a303de 0x2b422484b90186 0xf9c20e80490012 0x117423284570f42))) (q (q (w 0x96434042e187ae 0x334396806f0016 0x1b343ed86e91596 0x112606f868086d7) (w 0x21c34388e70df9 0x1a04034817100b2 0x1f842df8023004a 0x37c198826117fa)) (q (w 0xcbc00481ef0e5a 0x2b4366845d08ae 0xb841b580c30d4e 0x1e8420e804907ae) (w 0x1322170c0ad07ce 0xcdc47a878509e6 0xdae188891d027a 0x100c20e86e70542)))) (q (q (q (w 0x2c417080ad07ce 0x2c41708701001a 0x239c2c943d7801a 0xdac066869f00b6) (w 0x115c37382a1157a 0xb841f3841d015a 0x1c041eb800d0162 0xb86058800d05c2)) (q (w 0x9ac203824904c1 0x2cfa1b5c9bb07ce 0x14b439343d78596 0x1d9434884ed0ed6) (w 0xcdc0d480710332 0x105c1ff8443019e 0xcbc05686d90ade 0x341f3841d0556))) (q (q (w 0x1c843c240b18162 0x20401e4199923a 0x9845fe84028557 0x2ec2df83e70662) (w 0xb344dd836b0172 0x230a1b5c0490012 0x744421858b0ac2 0x2bbc16f88128973)) (q (w 0x219c25c45938a6e 0x127c24d81ef01c2 0x1c9c34f8071019e 0x8222f8c6cb0f2a) (w 0x1c9c34f83d907b6 0x129c0f780e30f2a 0x4ec25a45fb8d96 0x115c2018311123a)))))) (q (q (q (q (q (w 0x17c425788070bf6 0xcc43c285930d96 0x19dc19783e7066e 0x1b9c0048049151e) (w 0x10745c480ad06d6 0x343d080b107ce 0x6c19f40b185c2 0x10741b58352867f)) (q (w 0xb8400687a107ce 0x55600d8154896b 0xcbc19b81990e31 0xdac25a83e7080e) (w 0x2c400687a1083a 0x2c9a0ccc2e107ce 0x9ac06e802f0596 0x66412280c3040a))) (q (q (w 0xdac0588405080e 0x243d0841d0092 0x3405683e705c2 0x126128800a801b) (w 0x2c616f822705f5 0x2bac12781ff02c5 0x5a403481aa81bb 0xb8618c8b468333)) (q (w 0xe141ac43018602 0x12d600e815c86d7 0x7422c9c1dd04d1 0x17ee17285f19072) (w 0x53c0b784d70ef9 0x1dca301c5070a0a 0x17643b9460f96b2 0x141456c877d062e)))) (q (q (q (w 0x2b400686df0a0e 0x298c3b9462d8622 0x157c121862d1322 0x2b436f85070a12) (w 0xa8400686f907ce 0x3405686df0df2 0x180c12182908c5b 0x14242af82450e22)) (q (w 0x1b7c316850707ce 0x2b43ef800d015a 0xf9c284855f048a 0x36006862d0a0e) (w 0x13d4056c6a109d5 0x18b627b8ab08c07 0x1302321c4f70afd 0x40a260c77b123a))) (q (q (w 0x118420246459546 0x193627a857a8c93 0xac414e82970dfd 0x1ca43c942b1801a) (w 0x1c72327ca470d3a 0x34327465788de 0xf641ed871c8c9f 0x744414892e8cbf)) (q (w 0x19ae08488448ccf 0x193e327800d0f2d 0x1bc10b82110355 0x1a94177873b0b62) (w 0x9f413c82d50aca 0x1de409e86c707c6 0x1bc39d46a1801a 0x1a82358c6a5019a))))) (q (q (q (q (w 0x19c4a7464f8c9e 0xb8606182e08d43 0x2222376c9f30c9d 0x14ec1a647219092) (w 0x25ec3b2477f89ea 0xc5c3b585150efe 0xb0c47a83171522 0x193c0c3827d05aa)) (q (w 0x6543d3876a8f23 0xb54333479f87ce 0x1e4408f879e8ccf 0x14442e447918dda) (w 0x19a23cfc79b06da 0xb523dac06f00d2 0x1eee13e88f50efe 0xb540e8825315c1))) (q (q (w 0x1dfc25584c08f93 0x1eec08f81370f92 0x1e541e78b570f0a 0x1dbc259891d0d96) (w 0x130632786ed0f22 0x132426383970a55 0x16c23c8c4f70ddb 0x6d23ddc211041a)) (q (w 0x84c06b85ab0ae2 0x198c03781ab042e 0x9542b287bb0332 0x61c13e82d504f2) (w 0x9f447a82d70f22 0x33444f85bc8333 0x1d8c2308777079e 0x193c4f98199027a)))) (q (q (q (w 0x2aa426341998982 0x1e4616a827c8b7b 0x1ed40da81b10416 0x1dec27b813d07c6) (w 0x193c26081990d96 0xd6423e82e08333 0xcdc3cc879b11e2 0x6b2170c3e7056a)) (q (w 0x742260c16b0476 0x9dc13e8253026e 0x8f4350464f85aa 0x1eee28d8b528d43) (w 0x20ec37a897b0ded 0x13d42d985808f93 0x110437e85150f92 0x1bd400686ff0de6))) (q (q (w 0x66437a83e7032a 0x11bc23b801e832b 0x6640ca87008b03 0x1f262308886832b) (w 0x3142df8b430f81 0x1bdc39682e30186 0x287c296894a8f9b 0xc4c18c87cd144a)) (w 0x1bf41e787c90622 0x1ba400289f30de6 0x1bfc0ca87010562 0xcac00d0332)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(4,67),(5,1040432681274720425),(6,8120885333),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(36,1040432681274745001),(66,828762948294221986),(86,8560329705974331129990),(87,6789217039384729919580),(88,62126098341920),(89,100067639189659),(99,1035947774888738918),(105,118760477753477),(109,391858251249393671),(110,88859811269309687924940806),(115,120410617561235),(134,1182075622925584638699248678375628351238979588),(135,1153058409375604920),(136,277332120402534598015944507438),(137,16711868600),(138,14905446627756328017964),(152,10773132750418941878276),(153,10773348923201055662084),(154,10773348927599370608644),(164,810742502202318980),(165,1026924631305814181),(166,1026915284316102788),(169,6375989316),(170,981897982156128310),(173,14315123785353289572356),(174,14765277331),(176,262460819745340580137078677510),(177,10847144907794660253702),(178,981897982156111924),(188,819750800968704134),(189,1035927981531660455),(190,1035923583082487942),(191,1035927981531652230),(193,4058747622506346389541),(195,12349513891),(200,67627347927078),(202,6789162985742096048180),(209,126457663250575),(210,60480052510807),(211,972895729361543334),(221,20771215902900592399545999120702521350),(222,216195324652478471),(223,1499305),(227,17181425843),(229,12685050031),(230,62128917299292),(231,563005485268787285),(232,102266259734690),(235,32040334703960659788636198),(237,55531914371117),(246,8744801638214412869768),(247,14765277338),(256,43985162919943),(258,30240126828564),(260,119860593524860),(268,10256777048639016419346),(269,140754267455694),(295,47832917008403),(302,837769598330101906),(304,262470492369558261266127536146),(305,140750240546999),(313,101167217918125),(314,1022420481855627428),(321,17181376695),(341,923345686757441669),(343,16778911934),(345,262474118076930293647676858374),(346,47834259185671),(351,1499317),(352,1126004373065261234),(361,192420978090061),(362,103915996954786),(368,262474421747415905181710696503),(369,56630687997974),(370,105015642783906),(383,80273342496835),(384,32039855016569794759639046),(385,136904768659639),(388,887298196832829572),(389,896305396087570564),(390,950348591616016516),(391,124804368744580),(400,11953940565911115702276),(405,116561924366468),(406,125358017388676),(415,981897982156013608),(416,12027736550504854511622),(418,118761685901447),(421,126458200178887),(422,1121527164670107874),(423,126457663250566),(424,105015844110498),(425,92367298945109),(429,1153045214162182334),(434,563000534983155748),(435,11878776892),(436,16040902846),(437,51132458647620),(438,15053020595190753755202),(440,923326993851793540),(442,12349415557),(443,932334193106534532),(445,563003284902903825),(446,986377388634980484),(447,119860593524899),(485,123314603042287727034376258),(486,2150158270771006118244576951386156),(491,55528894382125),(496,15034097808),(497,125906229469331),(510,981902380739747986),(535,15101255893),(536,136903963369685),(548,810733154071511092),(549,52232909922324),(554,14765744338),(564,2028404387190916764624879892971526),(578,32040039506532928642973762),(599,2097327),(602,1802387),(603,88859848212345678522023959),(604,8523287577046157697186),(608,70126220762169095992148113),(616,1819512527668027438),(640,119989097627488584571437060),(645,14610298722576773791788),(646,2287666511357753499685),(647,17181819055),(648,56630687752199),(657,13429734148748914294828),(658,110016824881920224040419396),(659,13429788191944442740780),(661,15906472108),(665,382836208453361669),(666,1648379043718479918),(667,1648378493358686254),(672,131407076245678),(704,123709890871443),(708,8560320698775009591429),(709,16779108527),(713,490925348289396781),(715,882795696649994373),(731,1751936540138848260),(732,16779165879),(733,1769950938648330244),(734,70126147164364328347664516),(735,1787965337157812228),(736,68727664771125),(737,1751958533056086060),(738,1823994134176776196),(739,3318039),(740,1842008532686258180),(741,115460868882579),(742,1193490186344906756),(744,14026326084),(745,3318025),(746,3318029),(748,1040457421158785193),(749,3252501),(750,123151745204276),(751,3318037),(752,3350805),(753,3186967),(754,463918595878346759),(755,98967322140813),(756,309517049897767611647740461122),(757,262470492037476332793191841836),(758,391858250309730311),(759,17181278370),(760,104465282990242),(764,3318049),(765,100616992293026),(767,3219749),(768,3252517),(769,75264155684703894810968198),(771,3350821),(772,120960037912749),(774,118759605215377),(775,1026880095849824341),(777,3350823),(778,1769972931565568044),(779,463909248687333417),(780,1783483730447679532),(781,722989929860829607499663720452),(782,1819512527466643500),(783,1842030525603495980),(784,14352044320389790793794),(785,14499618272979467206722),(786,17248813177),(787,792729751416569992),(788,67623992074276),(789,12348686406),(790,1121522216397635753),(791,56631426015279),(793,3252549),(794,3318085),(797,14942340130748496445506),(798,756685010740740136),(799,14610298737421724516418),(800,224307217989731),(801,1121522215793655977),(802,131407076114586),(803,14094360723),(804,563003285440184340),(805,391858252256043027),(806,1153058409308160169),(807,828761848916811938),(811,9150598491985956929656),(812,3318111),(813,131406002446470),(815,9150598490336890331256),(816,80273342496875),(817,1026900988382969956),(818,954843394345042004),(819,99517480665250),(820,80273342496892),(821,6510313489),(825,80273342496880),(828,963850593599782998),(829,819735405523927094),(830,1035908187637710950),(831,1008886589873487968),(832,810728206269186100),(833,9187509997278986576008),(837,563003834994483255),(844,279256165937225769),(848,95119098388615),(850,12349415559),(852,1121522215793647785),(854,1031448572636463213),(856,1116993874000232568),(862,136903493566660),(864,454900949786730537),(865,17181425775),(868,13355786320),(873,2150098844208105591415719610859524),(880,212945636320753039272520499204),(886,1044961022799347876),(893,13221568582),(897,62129789599785),(898,8412544059460740776073),(905,50583239294981),(910,1117012568181407864),(912,4612194984565687418948),(914,828762948696899746),(915,7584202769),(916,68727060865041),(917,140754200232117),(918,1035926876180766772),(919,55531511914532),(920,14647138180723541983236),(921,62126567981073),(923,8117540287060575830148),(925,1116972980930379896),(927,8117526710835718258758),(933,53330475032593),(941,119989023840511190087385094),(948,17614319690372888063741565640026431525),(954,62128782958640),(959,1121523315976298665),(964,454889953395015685),(966,4612194980714644938793),(968,828761848916770978),(972,56631157776466),(973,463924093772251215),(974,101167217877125),(975,144296839352540226358780054595468219531268),(976,51682885672982),(977,11611185306),(978,563009333223923780),(979,563012082606972964),(980,108313439240333),(981,56630687858696),(982,56631157776406),(983,131401304367238),(984,1071984270166614182),(985,17181819091),(986,92918531563644),(987,138003475005653),(988,34088551882774),(989,2535581007852476998544656895000622),(990,12617670796),(991,60480052568134),(992,51682885673030),(993,114358941237381),(994,101712879058984),(995,12349530278),(996,563003285574426692),(997,12349530290),(999,1319612968828518444),(1000,103366442524819),(1002,104465954168979),(1003,860283745827127432),(1004,963872030854643752),(1005,101708449873960),(1006,105015844151461),(1007,101712006660136),(1009,116010826260646),(1010,46733808001044),(1011,137453719216275),(1012,12349366326),(1013,563012082607030332),(1014,32989040254996),(1015,15973638334),(1016,136904768684213),(1017,1121512867863625780),(1018,136901613240372),(1019,454896551270432809),(1020,62129655521328),(1022,13221101638),(1023,262468981064678267941168398340),(1024,454892702778163205),(1025,1044961022799610052),(1026,117112082825309),(1027,140749166706850),(1028,32989040255012),(1029,563012082606768164),(1031,101167217918013),(1032,495452588020785190),(1033,34088551882790),(1034,463926291520200745),(1035,486444290798026772),(1036,486444291267928132),(1037,1126024165750956215),(1038,454892702644117542),(1040,68723033915412),(1041,1026920778988101686),(1042,62128917282848),(1043,833265998501306502),(1044,138000387637410),(1045,68723033899040),(1046,62125158744072),(1047,62128917102600),(1048,68727664943149),(1049,563017031214342189),(1050,55531511914516),(1051,55531511914578),(1052,1556667),(1053,1026919676791791668),(1054,1026920776303419446),(1055,563017029805252677),(1059,62128917102660),(1060,67627213692996),(1061,68725651431484),(1062,563000536661000252),(1063,55531042111558),(1064,8560320698774472466596),(1065,120958896709765),(1066,436895898602676292),(1067,563003286044188704),(1068,108308070047826),(1069,117661570228358),(1070,30240126844950),(1071,45633423851542),(1072,8560320698775009263749),(1073,68727664902197),(1074,14765490323),(1076,936845491127328910),(1077,68725651243059),(1078,563000534983155732),(1079,1031445275444158597),(1080,436901396898955332),(1081,1126024165952250003),(1082,14094319763),(1083,1949883),(1084,62126568210473),(1085,508960088904769543),(1086,936828446616682629),(1087,136904768659640),(1088,14765744316),(1089,12751888526),(1090,62126433837088),(1091,50583374045252),(1092,563017031214735452),(1093,136904768659625),(1094,14497276117),(1095,32988100558865),(1096,1507337),(1097,103915929829531),(1098,990895833951379596),(1099,113260906021007),(1100,1204366),(1101,563012082338537504),(1102,1163327),(1103,53332488618001),(1104,62128917282833),(1105,130300517253180),(1106,137997098647612),(1107,140754200363177),(1108,8560320698774472663204),(1109,120960776314949),(1110,1013430876934627527),(1111,62129655119889),(1112,14430150852),(1113,136901949841586),(1114,8412706192896019570856),(1115,60480052420678),(1116,495452589698629654),(1117,62127104729096),(1118,1044962122512515238),(1119,1121523316177813670),(1120,120958896939153),(1121,69823804902881143901438114),(1122,120411020517574),(1123,123615875086332472095555588),(1125,896317493198864519),(1126,101167216959525),(1127,120958896939173),(1128,56631157776422),(1129,69521019982603231002116230),(1130,495452588557656105),(1131,972878686729945221),(1132,131398552305702),(1133,67627347927110),(1134,140752589643992),(1135,563017031214735420),(1136,1071983720074371111),(1137,563012082606833700),(1138,1121523316177961144),(1139,62126970511368),(1140,62126970707985),(1141,463918595072901142),(1142,846777897163235461),(1143,1035945576267300947),(1144,56630687973398),(1145,1044962122310688903),(1146,124806919266468),(1147,43985028849681),(1148,60480052453414),(1149,140754266480703),(1150,12349530275),(1151,16778772591),(1152,9664077865),(1153,12349530287),(1155,120958896873605),(1157,56631627538470),(1158,97318457376933),(1159,1071984270167023814),(1160,972894631594369157),(1161,17181917247),(1162,140745743196182),(1163,12349530293),(1164,1130533264211607716),(1165,1026940575633998021),(1166,125352647761989),(1167,125355601207437),(1168,563009333827960868),(1169,62128917086216),(1170,6789217039383924580437),(1171,382843355748802580),(1172,2150190453584401461496005454520324),(1173,136128733196740032453177493059399741489173),(1176,47833319546887),(1177,17181917295),(1178,7584178217),(1179,116010826244260),(1180,14429888659),(1181,124804368728071),(1184,53332421550148),(1185,12751872135),(1186,463924642386993193),(1187,34155881006742070077235208),(1188,247725470047715335),(1189,130299712094288),(1190,792728651904958600),(1192,563012082741321813),(1194,1026941675615436988),(1195,8389484636),(1197,68725651243067),(1199,307042983687519092713074475052),(1205,68725651120160),(1206,68726255427661),(1207,8389361723),(1208,68726255394893),(1209,56631425687559),(1210,59380540940324),(1211,56631426277455),(1212,105007051849766),(1213,59380540940356),(1215,1013429776952729733),(1216,441403896880578610),(1217,68726255132717),(1218,563009333827764284),(1219,53331616120840),(1220,22542538678277),(1221,1026940575633997924),(1222,137455598305470),(1223,15973466235),(1225,8154384208672582598789),(1226,68725181653069),(1227,2271899778577775274351287710793772),(1228,68725651497020),(1229,1819512527466668073),(1230,981902380337037398),(1231,234198726703366148),(1232,3910993502292410744876),(1233,15973769406),(1234,50583642480708),(1236,1026939476592181380),(1237,125358822826131),(1241,563012082606932016),(1242,137452846637246),(1243,123159329734855),(1244,53332622442513),(1245,68725584339004),(1246,138001058799780),(1247,14430126151),(1248,819708464737198134),(1249,563012082607071317),(1250,119860593524848),(1251,68726725247067),(1252,68722698330144),(1253,70126220951332925597876358),(1254,1040450275608117380),(1255,120960037912721),(1256,2535563673064743729522496907083842),(1257,140754267521199),(1258,792713258406576263),(1259,110620808023233943598080039),(1260,53331616104480),(1261,68726255534157),(1262,1040455772629680294),(1263,463924644199129120),(1264,8560081976655523119113),(1265,56628540227631),(1266,463901001544548359),(1267,56631426162767),(1268,13355319364),(1269,1765472634030112814),(1270,88255311515560969450618884),(1271,7010325754594074263590),(1272,131407277514886),(1273,16711950520),(1274,563012083211083824),(1275,7584186385),(1276,563012082606833724),(1277,117661771554950),(1278,1153058959198314630),(1279,55531042029576),(1280,15101255890),(1281,1044961020786016365),(1282,972878686864162951),(1283,563012082606833717),(1284,563012082607030325),(1285,62128917299232),(1286,118759605018757),(1287,508966138030718993),(1288,14497276051),(1289,118759605018759),(1291,8412544059460740776068),(1292,83722024154955344087973954),(1293,56631157776469),(1294,12349218949),(1295,1121526065091354820),(1296,55012323650655255618715782),(1297,9187519006128649724039),(1298,136905171460325),(1299,1153058409308528824),(1300,56630687957000),(1301,55531914567716),(1302,1035925232349929606),(1303,563012082338471968),(1304,1126026915805282482),(1305,563012082606710825),(1307,123709823819986),(1308,981901280825409620),(1309,13893091503),(1311,1761493),(1313,15906472125),(1314,136901815607474),(1315,12349415569),(1316,118761551708365),(1317,14698610903),(1318,68723637919776),(1320,563017031214735413),(1321,1153058409308528856),(1322,876636),(1323,1013428677710028996),(1324,136904768757976),(1325,4612240016713468903485),(1326,1130540411641463015),(1327,1121523315305283753),(1328,16846094551),(1330,120960776315027),(1331,1941645),(1333,1769481),(1334,17614360195764021198591594200123359236),(1335,140751515803838),(1336,123709555343565),(1337,68726725247029),(1338,6308945987),(1339,68723033915428),(1340,1261631),(1341,136904701567145),(1342,1062977070777794597),(1343,136904768684215),(1344,91812442480648),(1345,14497021961),(1346,12282380454),(1348,15053034108739421585474),(1349,71335183677961894102401192),(1351,15089819494550180372486),(1352,563003285440069692),(1353,118761685573767),(1354,563017029805056045),(1355,1117015867253227704),(1356,1152978134153748521),(1357,15101255878),(1358,8449626711987856973988),(1359,119311306784854),(1360,563000534513369133),(1361,16040902799),(1362,391858251249369095),(1363,62129789739056),(1365,16846086342),(1366,130856313733310),(1367,136904768676021),(1369,16711950517),(1370,563003285574426644),(1371,14094344339),(1372,14295670931),(1376,138003474981060),(1378,9194569796),(1379,123314344747336099095494722),(1380,136904768659637),(1382,68727060406304),(1383,55531511930965),(1384,1153058409375260841),(1385,463901001544704022),(1387,33539064520742),(1388,60480052543575),(1389,60480052568151),(1390,12147720246),(1393,8560118013149324804231),(1394,32040076422541273222185026),(1395,62129185644621),(1396,14698602694),(1397,47832447107091),(1399,1648378493358686247),(1404,1044962120431952038),(1405,1157556511042060466),(1406,9664471121),(1408,563003286044188752),(1410,62127776063527),(1413,118761685328007),(1415,124809335447748),(1416,17946728128607861300258957993254961196),(1418,136903760986196),(1419,136903761199188),(1420,252559716987521837668862312452),(1422,12876304794493026664514),(1423,262463237744553761983627837444),(1424,6789194545579406164113),(1425,79173159493713),(1426,1319590975911280644),(1428,1008926177124515936),(1429,262470492037476332790507159556),(1431,47834125164612),(1432,53332153065540),(1433,15906603181),(1434,14497276039),(1435,262472305979671137239970709570),(1436,2028404386586195586886435954900998),(1437,51682885648463),(1438,10773389486384832880644),(1440,2435204417556077133828),(1441,119687567288493311217205314),(1442,130307229155533),(1444,117661570228361),(1445,1463728156904374316),(1446,454892702644117512),(1447,1071984270166999175),(1448,463904850171043881),(1450,463901001410486280),(1451,56630687957060),(1453,423386199232012307),(1454,13356220551),(1455,12752052359),(1457,60480388161616),(1458,463922444504588329),(1460,67627347927127),(1462,56631157776435),(1464,56631426146372),(1465,2150158270771006118244577152786476),(1467,68723637919792),(1468,463926292795285545),(1469,55531042127892),(1470,68726724984891),(1471,1842030525804879918),(1472,309517049676330112222436499502),(1473,98410451886118),(1474,68726725238869),(1475,15101239480),(1478,1652879341253935148),(1479,90713736257586),(1480,18777597050402363529304283675741339692),(1481,563003286044237904),(1482,68723436593188),(1483,68726255476821),(1484,2150098843603384418180325745795078),(1485,1643872141999194156),(1486,14295687315),(1488,53331481591816),(1489,17613609726801645310645872814238875652),(1490,62129655382057),(1491,4169324482717100138518),(1492,68726725271643),(1493,1010196855158174857030877593632),(1494,68726724976693),(1495,62126568210477),(1496,68727060545581),(1497,508967236401504301),(1498,436895898468458528),(1499,2292174755704676234238832587186220),(1500,113262449713296),(1501,982950687764386498554651525143),(1502,982950687764418027600803602470),(1503,990910679572619397),(1504,14496702599),(1506,91816603738182),(1510,88255274414892394825711620),(1511,8389484597),(1512,55528894341140),(1513,876585),(1514,563000536124137532),(1517,8389492795),(1519,12147621942),(1521,26391030702085),(1522,101716973289526),(1523,108862792409223),(1524,62129655373895),(1525,29140078370836),(1526,243207025469734916),(1527,876597),(1529,891803995416363143),(1531,262473515126851682402793218114),(1534,119688268305299409180672066),(1536,243207025671061508)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752600,get4 s2752600 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752600 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f120ccc1090d0d 0x65600681950302 0xac62a883a70a99 0x16c23e6c07f0079) (w 0xcac40147d38a7e 0x195e23b86568fc3 0x1daa3fdc25303a1 0x212446f480d93e6)) (q (w 0xb3440fc515062e 0x343c981951083 0x343cb87791087 0xc4450148458b66) (w 0x41455185b090cf 0x241606f873a9193 0x344358849b02b9 0x1952358c00d0d8e))) (q (q (w 0xad419884830b7e 0x24ac1f384210f42 0x2e405d84210f42 0xb3412283e704d6) (w 0x340ca84b30e72 0xdb41e08b2e8cab 0x9ac0ca8a8f0802 0x914166846508ba)) (q (w 0x98442647a1832a 0x1a72130c00d0e72 0x242602c80870e4e 0x1cec155c3270555) (w 0x66c279834b1212 0x24220cdc1a9033e 0x1a43c1834b178a 0x13ac2d28b5c9213)))) (q (q (q (w 0x2424258817109d2 0x1bc09f82aa9213 0x1c740cd89090e76 0x195c0f7815d01c6) (w 0x121c24183ad0742 0x9843e087930d8e 0x21b4547865d082e 0x195406280c30f42)) (q (w 0xb3424386b10f26 0x26640ca800d0e72 0x1e4c32a80c50f42 0x1c5c1668739090e) (w 0x1e5c0df800d032a 0x249a0aec845001a 0x16cc0ae419b805e 0x6fe18b8a9082bb))) (q (q (w 0x1a72130c3111521 0x110c06780710cd6 0x343b6841707fe 0x120e0ae85b48557) (w 0x19763b188410ed5 0x6540dfc2cd037d 0xa4c2d287b08d63 0x652005c16f0016)) (q (w 0x19ac349465d8cba 0x118415386b1148e 0x1f06241815d0cba 0x213a005c4f50015) (w 0x2c3c283cf066e 0x1dec0ae876f0f2a 0x211624182a70f82 0x24265478b31158d))))) (q (q (q (q (w 0x101a495c2dd16e5 0xf9c18b82b51212 0x20dc0ca87190e7a 0x1dbc422890987ce) (w 0x1f063e0877b02ba 0x7b61cb806f03d9 0x96426484c70612 0x4ec3e58ae30ad2)) (q (w 0xa7427b87e9010a 0x21613f84830f82 0x1a44422c05b1175 0x1322496ca47019a) (w 0x12c430183110326 0xcdc3d087650806 0x1a9449680cd0672 0xf9c20b82a70ed6))) (q (q (w 0x120c0ae870b09ee 0x64e04280050f82 0x6c40bfc20b02fd 0x227c34446a5836a) (w 0x28c2496c461148e 0x2cc07180df07fa 0x24be2d185a50202 0xa9c38a83cf1259)) (q (w 0x24f63358694925b 0x60417180c50375 0xb3443680b9048a 0x291c49e8461032a) (w 0x24bc51242e388c2 0xffc49682e3125f 0x654259825f082e 0x2140c982a7000a)))) (q (q (q (w 0xb820c9c7c10906 0x24ba170c73d079e 0x1f0412f841707fe 0x120e0ca80850906) (w 0x120c3c282e10f29 0x5743b780850e32 0x11742f540858326 0x2e6c291415d88ca)) (q (w 0x21414d82828327 0x120e279890e85c3 0x6ea3e0c2e71071 0x195406180c50f42) (w 0xb340c088430ef2 0x1e4c0ca8739048a 0x1e5c1708717001a 0x121c15541bb801a))) (q (q (w 0x343cb81bb08c2 0x6ec15389f28377 0x195607180f48557 0x19723d0c2ed1165) (w 0x229a32ec6b10966 0x20e63b186b189ee 0x1c32421c4f70af5 0xa9c17146b18d62)) (q (w 0x20e435880050376 0xb8e04281bb0cba 0xb8c326c2a70c99 0xb8415580850376) (w 0xaac484876e85c7 0x1dea155c2e305c2 0x21415382ab1086 0x26e2042c2e30376)))))) (q (q (q (q (q (w 0x42439941bb8212 0xb8617a84968557 0xb8e11e823b03a1 0x173a32ec7cf0265) (w 0xb7c58f46b18bfe 0x216c277473385ba 0x210e11c8a0e9073 0x12a208ac2dd0229)) (q (w 0xbd42a848a78882 0x1d9451387629213 0x24b61e888f6921f 0x52232dc65b1395) (w 0x23c0e8493d83d2 0x38c041871c927f 0x5224a7c0f701f2 0xb9c1a84953801e))) (q (q (w 0xd4614f857c85cf 0x8fa4acc1f301e5 0x83e051809d041e 0x3421e2c3c50929) (w 0x3c32d495d853e 0x258e296870292c3 0xb6c5a84965944a 0x25a611a8aa692cf)) (q (w 0x25f6512852d154d 0x16e24c8c52f1721 0x9a24d3c2ed06d2 0x114c1fe49ad8242) (w 0x1740c640b5816a 0x26be032873a88a7 0x24c047821d1071 0x12614b8048811f)))) (q (q (q (w 0x2d0214bc3050ffd 0xa7400543058012 0xa760c3864e8017 0x1eea183c30717ed) (w 0x14144c8464f8a06 0x23e10a808e8f77 0x34206ec00701b9 0x141c18347ff886e)) (q (w 0x264611a897c860f 0x2caa4d8c3af09cd 0x6524dcc3c900be 0xa9c0874a038df2) (w 0x283e2b28294821f 0x26e61ac89b906b9 0x26e250acb8d0a6d 0x38c0804a358602))) (q (q (w 0x290619b882e947b 0x143e363850f0ccd 0x33a3e9c2ef0fa5 0x14e41a64a4f80d6) (w 0x622531c4b109e2 0x183a534c159046a 0xcaa307c5030a0e 0x18d408a4a87871e)) (q (w 0x21d61fa8874951b 0x2f44137812f0da5 0x2ac61ec84a29553 0x154255dc08d0209) (w 0x74255ec1dd03aa 0x1344554420d841a 0xfb4573863e957f 0x9aa398c41f0e62))))) (q (q (q (q (w 0xf6451c4ac3848e 0x2b561e78ba49597 0x108a56fc2cb0fd9 0x2b86062828b0096) (w 0xdfc00d801f0611 0x2c3a571c3290646 0x18c41904aed8622 0x49c090810c95e3)) (q (w 0x13d40058ad0821b 0x14122810c8017 0xfb420f410d84fe 0x16dc2eb80be95a3) (w 0xac1344af38012 0xfbc5ad4af595e6 0x30041f7841e95ef 0x25fc2514aff95e6))) (q (q (w 0x8d411c86849607 0x13bc1dc8058960f 0x1840c64b09868e 0x2c4e043809c961b) (w 0x1b024a4c0c51291 0xa9c52f48ab9156 0x2c7e12287f69637 0xdfc593c3f30ad9)) (q (w 0x13ba595c11b023a 0x14f40ba8b2d868e 0x2cbe1bf830c8a7b 0x75a59fc55d11e1) (w 0x60c4ba41d782b2 0xaf615e80fc8307 0x8fa5a0caf715e5 0x15543cc4b4783c6)))) (q (q (q (w 0x2d66013813496a7 0x2d5430c81890c02 0x4525adc53102b2 0x2d8617e82f9045e) (w 0x332235cb1d08d5 0x2bdc4634b1d80ca 0xcf43df48c794ea 0x2f7c37e47bf8a5e)) (q (w 0x2dae1f7842096cf 0x132c26684b109f9 0x63c1888513023e 0x8dc03088f70aa2) (w 0x16de2db863091ef 0x291a57acaf50fd9 0xcc43984b6f8536 0x46459080208e63))) (q (q (w 0x740098019022e 0x140606185009643 0x2dce2828adb0ef9 0xa2c16f82dd0565) (w 0x14145b14b758f72 0x80c4f54b638a06 0x2dcc56d890b0c46 0xd64014832093d7)) (q (w 0x18cc5a14b7386be 0x14045b54b8996e6 0xc6c18a8b430b7e 0x2dae19b851106b2) (w 0x10e15a804310bd 0x173c2dd83ef0c95 0xd641af802900c6 0x192e00483370a22))))))) (q (q (q (q (q (q (w 0x217e31d84d116c1 0x131257ac24515e9 0xe3c262494b9296 0x2e361ee8b8b8726) (w 0xa5222ac3f308a9 0x14044f24b91809e 0xb7408a86190b8a 0x22e414284da9737)) (q (w 0x1cc639884229173 0xa52018c1290061 0x1944ea4b9f82ee 0x2f160538af29787) (w 0x2f1e0a383290995 0xf3c11a89471245 0x18541628268928f 0x58c58c860b025e))) (q (q (w 0x93c14480c507ae 0x1502097c2451026 0x10b410b84e5076a 0x16b42d78563141e) (w 0x1146228847a82c7 0x3e407983910932 0x2f4c36f4b198146 0x2d8a024c77d0092)) (q (w 0x15ea3bec787079e 0x15ee3d882930b4a 0x28aa3d8c43914fd 0x12437c4b63824e) (w 0x1372024c71117de 0x137619781a7029e 0x167a5e4c5070a0a 0x2f4c3ef4bcb88c2)))) (q (q (q (w 0x10dc5e48a9a8fbf 0x141426e842a9793 0x118452a44dd8a0e 0x1d9c26e84330e92) (w 0x1243ef878f1792 0x223a024c7590e22 0x1f7e16184dd8212 0x141e283850509ad)) (q (w 0x2e8a447c3e50859 0x2ff45794ba382a2 0x9a25e4c0090b7e 0x148a5e8c245021a) (w 0x156420e4bd78716 0x5e24f3c9e7074a 0x5e627484e700ae 0xa525ecc319080d))) (q (q (w 0xc5c4bd4bdd80ae 0x2f862b384ee97bf 0x2fc61d7801b069d 0x11525fac58d08f5) (w 0xd0c273445588e2 0x45417b4bf78a72 0x26b616889ac97f3 0xdb257fcb4115fd)) (q (w 0x27c42124b4188b6 0x16b42d785630af2 0x10d42d982f705b6 0x2ff651f866497f7) (w 0x149a47bc3d311ed 0x1e82293c61f0cde 0x13c42644bff84a2 0x1bbc51987509807))))) (q (q (q (q (w 0xa7c472874517fe 0x15fc27a86d50e9a 0x25943a2457f853e 0xf3c5ff86ef1466) (w 0x1d0c3a8800b0daa 0x15fe3a6857f0882 0x25962c385850c9d 0x1d0419b8a83105d)) (q (w 0x27cc2b58743084e 0x15fc3a3829f0f42 0x23fc553457f8e9a 0x1992602c23511ff) (w 0x301436a816d06ea 0x1e84176856504b2 0x11043a1874d053e 0x15fe14f87c70afe))) (q (q (w 0x2dea602c9db0bd5 0xdfa5b1cb630ab2 0x4642774c0788de 0x1c41204c09823a) (w 0x640e181ad0d4a 0x7260e48119022e 0x1c9c59082210a99 0x190c35c42418a2a)) (q (w 0x1ada120c4390482 0x18f411a89f3154e 0x7400c80130482 0x6400986730d96) (w 0x2a0c0c64241803a 0x1ae4472867d02b2 0x4c00e8a33046a 0x1fe435b46438032)))) (q (q (q (w 0x1454166801917f6 0x88411c8b2097f7 0x72427b86b89643 0x1a8c59084cf17f6) (w 0x19ec36586c50c86 0x10e40c3868111fa 0x2fee00c8013003a 0x2fec35d84f509d1)) (q (w 0x14b436286430d46 0x19ec36586810482 0x47408c88fd030e 0x7400c80130872) (w 0x1ae427886ec8483 0x47408b81c31466 0x1aec321c6cb0d8a 0xa9434082a70c7a))) (q (q (w 0x7400980190482 0x16a44f8842a8ddb 0x10e42b984270ac6 0x132435c4bfb8032) (w 0x1b141b78a330656 0x4c51f842b069e 0x10e408e81170032 0x1bb426786cb17f6)) (q (w 0xa9c152863d0d02 0x64009801d0482 0x61e15281868483 0x2022376c9770f31) (w 0x2d443404bfb859a 0x4c00e86c7030e 0x1b0c26d4c0b8032 0x118c2cd4c0d866e)))))) (q (q (q (q (q (w 0x11f402f864f0f3e 0x156435b8799105e 0x13642d9852f0aa6 0xcdc6068aeb09b6) (w 0xb6c16f82dd0d96 0x1afc35781591816 0x1b1c12086b50d8a 0x1fe628a87f88f3f)) (q (w 0x1fe435b85b30b5d 0x1b2c16d8adb0a5a 0x2ddc3654c0b8d8a 0x72427b86631816) (w 0x1e7c35182a71642 0x1a0412086b504fe 0x7426786c5030e 0x72636380130032))) (q (q (w 0x46c0e487a10cf5 0x7400980190d8e 0x46400c86028393 0x190c31e479f823a) (w 0x1a040e486bb0f3e 0x743638241030e 0x23f20c3c0190026 0xf6c53841c98532)) (q (w 0x190e23b8c068483 0x213c29584cd0d71 0x128c1de83db150e 0x45c0e184370c86) (w 0x842758343065e 0x14b436286b30e4e 0x7408c811d09d2 0x1ae2010c0190026)))) (q (q (q (w 0x270c2a5835910ce 0x8435b8117079e 0x1acc36284eb065e 0x46408e84e90a5a) (w 0x11b4571832c8043 0x4c20784111492 0x1a8a359c43307e2 0x1c0c1af822113c2)) (q (w 0x46408b83cf154e 0x1b1c35986b68d8f 0xd0c29680210d8a 0x46427584e9065e) (w 0x8635d86cb023a 0x47408c80190159 0x1a9a010c6bb0042 0x1ace16182cd04f6))) (q (q (w 0x1b12363c1170236 0x19ec14381f90c9e 0x16c416d82f70b72 0x16842ab85830b0a) (w 0x1b2c357896f0b3e 0x1e7e0098019003a 0x219e1f684450839 0x2eda1b5c38906d5)) (q (w 0x13cc33186c51306 0x4c00e899b0d46 0x1afc357863b0032 0x14542a48b7291fb) (w 0x23f45be86730a93 0x18cc00686c705ee 0x219c357836b0c7e 0x47435d84ef065e))))) (q (q (q (q (w 0x7400c86cb0232 0x1e7c44e86bf0026 0x47408c84ef076e 0xe8436586c70d76) (w 0x46435a88390042 0x1e7e00c86bb023a 0x6400e801317f9 0x160c359859e9073)) (q (w 0x16a2359c1170236 0x121c23086b30b6a 0x1ace3cf88390ade 0x2a1c42784cb0d71) (w 0x2d1432184a3077a 0x1adc21b8a4b06fe 0xcbc08e81170d66 0x30241a1883907fe))) (q (q (w 0x1b2c009879f0d76 0x145427986b88c87 0x1ace381854b0d46 0x2a6c36286b7079e) (w 0x644f886cb0a5a 0x1e7e35d80210c86 0x2b8c191858d1655 0x8d42a685130996)) (q (w 0x4c00e84f30c7a 0x227608e81170032 0x15345be858511f9 0x2274331851511be) (w 0x1b1435983c90782 0x64009801d0a72 0x1b2c33286c70a5a 0x190c3cf86b5001a)))) (q (q (q (w 0x64009801d0042 0x10ac33c40218d76 0x190e00c801d0026 0x1ace20a84570b41) (w 0x1aee08e8117098d 0x6436585150ce5 0x12da3cfc013003a 0x18fc30881230a02)) (q (w 0x10741d6863b0bd6 0xc6c2aa858511e2 0x25ec2ce8b7d097e 0x242c4ed82030f3e) (w 0x1afc35784ad15b6 0x184636586c7066e 0x13243cfc3230a55 0x70c30886b90d76))) (q (q (w 0x34332811d022e 0x70e009801d0032 0x14d45b983cf15c9 0x18ec31086750c62) (w 0x136420e8203075a 0x15542c2836b15b2 0x1abc2ce85a10aa6 0x1b2c00683370d7e)) (q (w 0x1aee2a186728c23 0x122435b843d0945 0x15642cf841d08ae 0xd641de84d50aa6) (w 0x184428984cb0622 0x1ae408e81170d8e 0x64365800d0cca 0x1aec19b8013003a)))))))) (q (q (q (q (q (q (q (w 0x144c265831106b2 0x47408b86b90c22 0x8436586c7066e 0x64009801d030e) (w 0x47425984f8823b 0x84267856f0386 0x12ec359411d830e 0x292419641c38622)) (q (w 0x7441c86788c23 0xc12359c0190026 0x154c016828b12e6 0x167c54884050aae) (w 0xbda35dc4611096 0x8d43818b5b05ba 0xef436285151062 0x16742cf84570946))) (q (q (w 0xcbc32146bf8d7e 0x56435f855309b2 0x740098679086e 0x92c2f546438032) (w 0x1aec32186b68d7f 0xa8431e81590d96 0x46c13d82790586 0x4743598021022e)) (q (w 0x4c33d86a7030e 0x1a9c0e4801d0032 0x46c08c8a84822f 0x46e3dd8aa68233) (w 0x91405c80bb0dc1 0x190e16686ca8393 0xa1c0af81c90fda 0x91435980210d5e)))) (q (q (q (w 0x45c08c82db0cf6 0x4c00e8187023a 0xd3c55546bb8032 0x7400986791192) (w 0x57c0e446c58032 0x133c36246c79026 0x8408e86bb06de 0xee455646bb830e)) (q (w 0xd3c57446c5876e 0x4121bfc01906fe 0xb6c1bf86c58d8a 0x1abc36387ec86ff) (w 0x19ec35d837f0d66 0x47433c81170232 0x740c38021099e 0x1d6a009c0190026))) (q (q (w 0x190c00940198172 0xfac2024013822e 0x45e1d7834e8043 0x4662898ae30995) (w 0x476189851b0f49 0x166a0c3c45b138d 0x11d420a437f8d5a 0x190e2788a58880b)) (q (w 0x86a356c3910949 0xe3c05146af8b1a 0x1292359c32b0732 0x10042d046bb88ea) (w 0xc34185842c8d8f 0x119408e46e18026 0x119603d80f2823b 0x18a23adc4750819))))) (q (q (q (q (w 0x20e641982d1025a 0x129244ec90302f9 0x1af433248fd8b66 0xc3412f8661032a) (w 0xddc370899d0612 0x656009837d06e2 0x240e18683090d79 0x27cc59449838026)) (q (w 0x145450f898a9337 0x2acc59449c78a26 0x19a44e3859b08c2 0xddc4c186650612) (w 0x2124009837d06e2 0x272c2788663062e 0xc2c184830f138e 0xdc41be8669032a))) (q (q (w 0x260c332801306ee 0x11844cd4195857e 0x260c33282a50cd2 0x4c1be837706e2) (w 0x30c18084028617 0x11fc23e88f1018a 0x19845598b290f32 0xc2c15f867b07ce)) (q (w 0x19944ce81950cfa 0xddc1be86e11306 0x28d20cac01306e2 0x1702185c0c50186) (w 0x19a40ca86810b0a 0xcdc29788d48b83 0xddc1be86e1133a 0xc2a424c01306e2)))) (q (q (q (w 0xcdc17f86610b82 0xdc4370899d1092 0x17a4009837d06ee 0x19a417f86611092) (w 0x267419b83e7083a 0xdf41b883770dc2 0x21431e45c18026 0x267433085c10bd3)) (q (w 0xdf41b883770dc2 0x14ac26545c18026 0x7a446748498292 0x260e59984cb119f) (w 0x27ca4cdc44106a1 0x170433d89c7853e 0xdf41b883771652 0x283c2dc45c18026))) (q (q (w 0x15040be82ed13c3 0x212418581c10cf6 0xc3c40184f70c7a 0x65418482ff0cc2) (w 0x11f423f8337099e 0x1b844ce83e70f32 0x4c1be837106ee 0x254433145c18b82)) (q (w 0x17a22e0c6690b82 0x267433486611466 0xdf41b883770dc2 0x65434085e98026) (w 0x262c27888028cf7 0xc3c2e0867d0cf6 0xdf41b883770612 0x23c433e45c18026)))))) (q (q (q (q (q (w 0xc24187880309e2 0xddc370899d07ce 0x1704009837d06e2 0x17042f486628b83) (w 0x222a0cac1950d02 0x240c33245c189ea 0x10720cac013032a 0x10522f4c3ed1752)) (q (w 0x115c22d8b29087a 0x1d6e21e875a8cf7 0x21261e7847d0921 0xc2433d875b1652) (w 0x19a40068665061a 0xdc41bb86e1133a 0x65439d801306fa 0x89458281888cf7))) (q (q (w 0x13cc156863d0c9e 0x1064183867d0abe 0x18cc08f8b73066e 0x11fc5a188030996) (w 0x12444c585130a36 0xc3c444859f0b36 0x3418482ff0cc2 0xddc370899d0cd2)) (q (w 0x1cec009837d06e2 0x20141e7867b032a 0x34332830d0612 0xdc41bb86e1133a) (w 0x65439d801306fa 0x2ca421e840c855b 0x34332830d055a 0x1b844ce81950e76)))) (q (q (q (w 0xc241be837106ee 0xab459484750026 0x1b844ce800d0cca 0x4c1be837106ee) (w 0x132a156c1950e76 0x144c28a898b171e 0x155c184830f0b42 0xdc41bb8669055a)) (q (w 0x19a4166801306fa 0x101621e84048cc3 0x199a33dc5951211 0x262c0fb84cb0286) (w 0x1684289851512ca 0x125c248847f0cf6 0x104421e8b29079e 0xbfc18786610d02))) (q (q (w 0x34332830d0612 0x65439d8669055a 0xdc41bb86e1133a 0x1994402801306fa) (w 0x26740ca873b001a 0xdf41b883770dc2 0x6560098309061a 0x2c9a156c5550841)) (q (w 0x155441b42ff8b1a 0x2ec09943098b36 0xb14123826904d6 0x1ac0328678861f) (w 0x1a4037867886e3 0x199643587f68cc3 0x184621f86110d79 0x217233dc463092d))))) (q (q (q (q (w 0xecc04d467d82b2 0x8d45bb46bd8146 0x1d6e2ab88de8dc3 0x52402c51512e9) (w 0x1092435c47908e2 0x76417e49038686 0xfd420841d983be 0x242606f80f483bf)) (q (w 0x224e07a889301f1 0x300a190c3830641 0x11c420743838962 0x28d62a98a5a93e3) (w 0x342524c3290b2d 0x296e14f8a59887e 0x1042538c7a30291 0xc8c52b40d381a6))) (q (q (w 0x2a1e41b86f494af 0x1a1a35dc4410d75 0x229c1ec883b11d2 0x1bf423b846f02ca) (w 0x1bbc2b789f30f8a 0x1aee22084a50d76 0x2ab61ed83d902c9 0x2ab2559c2351619)) (q (w 0x564559868711ba 0x1ba44538a530dee 0x43a1a8c44106a2 0xde43574ab389ee) (w 0x2acc1a886cc8d5f 0x17d408543518dfa 0x15ac5004ab38c2a 0xd462d98350960b)))) (q (q (q (w 0x1aea590c85b1395 0x152a1a8c3510b66 0xd4437946bb8a2a 0x131c0f684c8964f) (w 0x92c5d141ed827e 0x2cae01785c49653 0x5925c7c3cf0a95 0x8b42a84bb781c6)) (q (w 0x13a402b8826845b 0x158c2d6405789ce 0x2ff612d80b6904f 0x1bba601c0111399) (w 0x10dc21e86f1001a 0x19444c8680980f 0x1bc204cc09900d6 0x113c377800d1402))) (q (q (w 0x30261c8816508da 0x154425d88f70de9 0x8dc030818f11ce 0x12ee37e856f0d9a) (w 0x161c11482311809 0x22242a885530b0a 0x120c37a42298a2a 0xef437c86eb0452)) (q (w 0x1a1c1d783b10742 0xf6434384bb07b2 0x1bf422b83bd1812 0x253425c42298e02) (w 0x3b407f423185c6 0x102c5e08a2081db 0xbb43ee84cb09de 0x16a453786f50ac2))))))) (q (q (q (q (q (q (w 0x15442da85130a2a 0x8c4076809b0442 0x15bc1de86a710ee 0xf8404c83b30762) (w 0x26dc1ee837908f6 0x1c0437e83910452 0x8c632285b08453 0xec4241c7b30849)) (q (w 0x1274237816517e2 0x109224ec2290722 0x26dc1bc847b07e2 0x10961c8849d07ba) (w 0xf741bc843308f5 0x10961c884250932 0x1c0a24cca6f02c9 0x192c5b5822116b6))) (q (q (w 0x3b416d809b1762 0x2640b283b314de 0x227c2da868708aa 0x1be437584870922) (w 0x1bbc2b78391077a 0x25bc21286f1001a 0x1c0422b82290dee 0x11d437940ed8dd2)) (q (w 0x1bc400686ef01da 0x11d437740ed884a 0x8a621286f1001a 0x16d423882ed0931) (w 0x15bc1c880ed0452 0x1094378800d0dde 0x2c9c37f40ed8dfa 0xebc241422981da)))) (q (q (q (w 0xe441ee44258762 0x120e1bc8229090e 0x292a24cca030d99 0x264067449d8872) (w 0x121c241847b087e 0x3b437f83910452 0x115c1de889e8133 0x26434340ed8452)) (q (w 0xb842d0409981da 0x173403140ed8aa2 0x8a61ac835f0052 0xada170c97313c9) (w 0x2041cf424b8496 0x41407087dc856f 0xc4c42a448381fe 0x12ee0328b128973))) (q (q (w 0x10a22e6c3bf0921 0x25bc30a44298692 0x10363fe840c8c8b 0x195242ac1390079) (w 0x2345db465588e2 0x74243bc1050202 0x21c045868110aa 0xb8c051809b071e)) (q (w 0x1f435380f501c2 0x27e043809e90ab 0x279601c83990655 0x205e18b8515102d) (w 0x279a501c2a70dcd 0x78c10649e78746 0xfbc4dc420d8572 0x155c4d649b987da))))) (q (q (q (q (w 0x133c4f54b5b9062 0x26d64da885a93d7 0x1e61928079073d 0x2dae3a8800d0ec1) (w 0x132a339c1950ce5 0x230a5dbc147064e 0x20b43ae48c38b1e 0x50c54e4c058dae)) (q (w 0x14e417f801a953b 0x302657184c485ff 0xa7c278857b1195 0x301c37f457b82ee) (w 0x1bfc00686f09197 0xd1c4ee4c078dde 0xe6450f49dd82ee 0xc5c40c439d873a))) (q (q (w 0x11b4239833e9033 0x1f7612b87dc88e7 0x16840fd83870bd5 0x25ac4b782fd05f2) (w 0x9dc12a819483f7 0x40a4b5c27d028e 0x10f40674c0b81c2 0x232e1a888ca981b)) (q (w 0x1292293c5030a4d 0x15844614c0f886e 0x17be00985ee9187 0x1cc25ecc0bb17b1) (w 0x240e4473194ea 0x7ee4ab81fa8393 0x29f247bc18111ed 0x100453983650a26)))) (q (q (q (w 0x3e253ac2cd0622 0x29f62f3889303d2 0x299e5338b331125 0x13a2608c7a91125) (w 0x304e2b088290416 0x37c60ac0150ce5 0x4f42de4c1781c6 0x167a2dec4b10bb2)) (q (w 0x2ed22ecc585088a 0x7a401e4bb5878e 0xe441c7889301f2 0x11d421d88fc9833) (w 0xa8e1518a5e9837 0x40a08bcb35022d 0x136a60ec0f3041a 0xd7226dc1ff040e))) (q (q (w 0x209a190c35f0642 0x15bc54d842d0b6a 0x11f423f846a904f 0x42424a8497183f) (w 0x1d44606876f1646 0xe044138761010a 0x2d74048801b0d3e 0x41439e878f010e)) (q (w 0x16d42d74827947a 0xc9448d83b91843 0x1fc09c803d0652 0x1e3c04287510ade) (w 0x20423c88928273 0x4e40e880930412 0x1e3c0428751181a 0x28f407081050d96)))))) (q (q (q (q (q (w 0x33441386690542 0x227a049c10101be 0x224c34f8b2308ae 0x28a09cc1c10116) (w 0x306409c809505c6 0x10dc104876f0102 0x19a404987610d8a 0x37c08286cb104e)) (q (w 0x28f408080e1019e 0x2daa040c0cd0542 0x1e5a049c43d086e 0x1ed406682a70102) (w 0x822040c10101be 0x16b4252858d0722 0x110416d835b0952 0x2d4427787848273))) (q (q (w 0x82450183b1075e 0x209e2b0858d13e6 0x16a41d888dd0411 0x12a42528391104e) (w 0x4e4409814f0882 0x209e39587008273 0x21244fc4250951 0x24741b0491b8f1e)) (q (w 0x308e16d8a6e96d7 0x16cc2208139104d 0x4e64f9829f0e32 0x1e52413c5650f95) (w 0xb6c4c64c25846a 0x23b43ef869e984f 0x1f7e37380cd00d6 0x19a407083fb0b95)))) (q (q (q (w 0x23404381d10412 0x1f403d86cb0116 0x3f617780fc87f7 0x412075c08b01d6) (w 0xb5404580eb0fae 0x3ae1c880f90d96 0x83413d85650b51 0xec42da81050906)) (q (w 0x3072241c6cb0412 0xaa4075848301c6 0x9fc2b786cb019a 0x3ae04e809b090e) (w 0x74410481411325 0x3e433480e101c6 0x1b2c16a87bd01e6 0x1ef607d80808907))) (q (q (w 0xe44051820d0201 0x1f5e07980f50d96 0x204c023800d0391 0x1d4404082db0f72) (w 0x1fb43eb82090caa 0xaa43de80f30586 0x22c06684830e02 0x9fc2b78087011a)) (q (w 0x202453c850c8103 0x3cc16182d50e02 0x1c433486e701be 0x22c365808100d6) (w 0x9644594081810e 0x1ef64f18b9a8907 0x1c1448f8a2115f1 0x163407182308e0b))))) (q (q (q (q (w 0x1f5e2c685ac8463 0x224a1a9c91b06a5 0x287c26389e50276 0x307a459c4b114ce) (w 0x42424a84971742 0x1cf43c7869f1646 0x19455c866891db 0x23b602d83ff11da)) (q (w 0x19a2021c0410085 0x285a334c06b00ca 0x184647286110ad6 0x246e202831111d1) (w 0x247e3ca82a10dce 0xb9c161814304f5 0x2b8c55d82db05ee 0x9540ef85cb01d2))) (q (q (w 0x1a7c33489ab07ea 0x1b2c3ca8235123e 0x24c06782a10dce 0x28da049c2a50f2e) (w 0x1dba074c3f308da 0x2e1c3b740938126 0x111423540938126 0xd7c24b8ba10752)) (q (w 0x1a7c5918109092a 0x33c02d8ab90cd2 0x24c1ff873d0f1e 0x20604080ea83bf) (w 0x1ec1fd82e70209 0x1a7c040c08100ee 0x14b461040eb8e96 0xb6c2438795154e)))) (q (q (q (w 0x1b2c07586e7184a 0x1b9c0498be50196 0x77c21f87970542 0xfee47680cc81d7) (w 0x3ac21987610fbe 0xfea236c1df0126 0x10cc3b0809306ea 0x24e23680eb03be)) (q (w 0x2daa075c9390cd1 0x1c43da8b2307c6 0x334049875100b6 0x1ffc3b741df8542) (w 0xa841a9876103be 0x1dea0efc0930ea2 0x1b2c04043758962 0x1d2c040c69f03be))) (q (q (w 0x3ac0ef86e715ba 0xd4c3b0874b0d3e 0x24c3a881df0dce 0x16c030808081d7) (w 0x199a040c1df0dce 0x159c2d88a9d043a 0x876197842d0ac6 0x24721fdc3cf0f29)) (q (w 0xd841af8311043a 0xfec51e80810412 0x1d8436586c5020a 0x24c3a88add06a6) (w 0x2063b780eb05b6 0x2d52075c4371421 0x1e5402d8be5046a 0xd0c3c280cf01a2))))))))) (q (q (q (q (q (q (q (q (w 0x10dc21581df0dce 0x1d441a987610102 0x2edc3bd421d8126 0x16c334807313fe) (w 0x3ac0ef80cf166a 0x10ac19784270ace 0x292c10e8209168a 0x1d441a98761086e)) (q (w 0x342039c0810126 0x1cc3cb8439054a 0x24c3a883530ec2 0x2dec1c6829680e7) (w 0x2f7c040c3170812 0xc603a80308127 0x11f41b683cb0cf5 0x44203acbab08fe))) (q (q (w 0x4464f383cf078e 0xfb456c82030e7e 0x1be43cc88d10ab2 0x77e19b86ef0dd6) (w 0x12fa104ca3f0ddd 0x154c2c282070ed2 0xe9c5be88df05ee 0x2e944b8823513ea)) (q (w 0x2a04276421d8a2a 0x63214bc32f06aa 0x22241018a3506ae 0xa5c2f48b370bd6) (w 0x87416382cf09fe 0x14b41d38971079e 0x28fc37889f5174a 0x12cc37586f90dde)))) (q (q (q (w 0x1c0437b85150302 0x273214bc56f046a 0x1a1c37988531196 0xb0c474845708c2) (w 0x1a9c40f83171032 0x15bc1ff8c070a2a 0xa5e37b82970e02 0x2c9c11a87f90e01)) (q (w 0x27d214bc2970dfe 0x1bca0c1c5150306 0x2e140c386ef080a 0x2e940c189710f76) (w 0x87418882c7059e 0x145437586f912f6 0x8220c1c701052e 0xcc44c3418788c2))) (q (q (w 0x87619284148413 0x1c0214bc57313f9 0x61e1a886f3030e 0xc340358199092d) (w 0x61c35384271422 0xf3c58583510de6 0x1bf406783510de6 0xdbc1bc847a830f)) (q (w 0xc2c1268ad28333 0x221c23f847d0602 0x1be437b872d0f32 0xf9c38084610dd6) (w 0x2512185c3510de6 0x1cb441743558ab6 0x61c37883510de6 0x23cc4e5435794d6))))) (q (q (q (q (w 0x25f41ab43799692 0x1bd411a83510de6 0x1bf42b787c50306 0x2c6c396835e86af) (w 0x1bf40c183cf0d9a 0x1bcc0c386f114d6 0x20ba1e5c6f506a2 0x1cb41a886f314d6)) (q (w 0x1bc41ab83cb11ca 0xc2a0c3c6fd030e 0xd44379872d10f6 0x10fc37784390de2) (w 0x1bcc11a897d030e 0xf9c54386fd06a2 0x1bc421f86ef08c2 0xd4437981870872))) (q (q (w 0x26d44e5430b8e02 0xbb42b288fe86af 0x1ba437e82350f42 0xc2e1a886f30616) (w 0x2ce05a80b30ad9 0x1bc4377830b0931 0x2d60c38439087e 0x1a020c3c3431535)) (q (w 0x17fc30d430b82ee 0xf2e0b787c686a3 0x9fc1e581810fb5 0x1b340c186fc8797) (w 0x20a440d43fb8796 0x17c5f6440983a2 0x24c44dc835d0842 0x200c3408311014a)))) (q (q (q (w 0x216c1b783a10b12 0x139c274832f02ee 0x12c436686eb0df2 0x1bf41e5827f180e) (w 0x2782210c0b50de2 0xfec37a842109c6 0x51422b837e8843 0x158c2c188290826)) (q (w 0xdfe35383290b62 0x17c02e8b250269 0x74c11a8189031a 0x1a0405283f50812) (w 0x53c0b9817706fe 0x1a9c37e842109de 0x12c438086cd0dd6 0x1bd405a83cb180e))) (q (q (w 0x14a4604413587f6 0x21cc2c6816506ff 0x12c40bb84e10d02 0x250c34343cb8a72) (w 0x283c43987270d02 0x12c435384090796 0x14b41fd86f5180e 0x2d409a86fd0a76)) (q (w 0xfd418582948797 0x2d460383cb0ad6 0xf3c46586f28617 0x144c1cd854b10de) (w 0xa521e5c329098a 0xfcc0b283cb09c2 0x1bf429684b10ad6 0x2d41fd86f5180e)))))) (q (q (q (q (q (w 0xf2e09a85390616 0x132c3798513171d 0x102420881451196 0x1bf418583290796) (w 0x301c09a852d0a76 0x1a9c1fd86f50962 0x13942d84135816a 0x16d40b1430b885a)) (q (w 0x2d409a84870797 0x16c4272829487f7 0x2a6c21385630ad6 0x4d41fd86f31196) (w 0x158c4d3413585da 0xf2a1fdc1351402 0x301c1fd83cb85da 0x104a1fdc3ff016a))) (q (q (w 0xd64188887708f2 0x19ac37e8687079e 0x1bc409a872d05da 0x10861fd86ef147e) (w 0x104c0ef831110e1 0x1bdc396842108ae 0x1bbc51f86f1026a 0x279c1b641df87f6)) (q (w 0x7ee0fd84968843 0x10320efc1df0de5 0x1bc419b84a3077a 0xfec3778a3f087a) (w 0x11d409a86f703be 0x77e0ef83fb0dde 0x2a142dc814f11b1 0x158c09a86f7066e)))) (q (q (q (w 0x77c1f886f10ad6 0x136209ac3fb0dde 0x77e1f28559137e 0x18aa1fdc2df0b85) (w 0x14b43d9842d065e 0x16d411a83cf154e 0xaa405a86f30dfa 0x2d409a86cd180e)) (q (w 0x55c02e8bcc881b 0x1ba437586010b7e 0xbc0c74157826a 0x1474116446d8052) (w 0x2dcc19b8536845b 0x2d0c31d86330cea 0x2b5a24cc47f08fa 0x18ec5be867513ae))) (q (q (w 0xcc439f44ed8bd6 0x124422b845b09da 0x15442a581fd0932 0x8b41ff86eb0df2) (w 0x126609a86e9079e 0x10c02f8af70b6d 0xcc4104847f16e6 0x179c49e80f88087)) (q (w 0x248c25883110996 0x2dcc011805f0e5a 0x116c31f863302ae 0x1be457b849108ae) (w 0x1b341e780430dea 0x55e37581350dd2 0x54455382070519 0x106c345864f044a))))) (q (q (q (q (w 0x18cc5b98419060e 0x10c0ab847d1686 0x1bac37c84990a26 0x4d436686e907fe) (w 0x146c0764043879e 0x10e1e7804308c6 0x60c0218a3f0de1 0x103436686f30dfa)) (q (w 0x11fc24840438e02 0x1bcc37e80ed8786 0x1f4484885482af 0x1154343816500e2) (w 0x118424a86ef0212 0x1bf40ab83c308ae 0x11fc38083a10086 0x2e045b041578de6))) (q (q (w 0x116c231863b0162 0x1bac09a86e90dfa 0x55c38086f30df2 0x1a8422480f48307) (w 0x16d434385ef00f6 0x1bcc22b80430212 0x17240118183016a 0x116c231836d0672)) (q (w 0x2bdc37c81570dd6 0x122c09a86e90e02 0x231a011c6f30306 0x108c1ac835f0052) (w 0xdb409a86e90046 0x1be4380845b08c6 0x123c24581570dd6 0x193a011c6f30306)))) (q (q (q (w 0x2e9c327418385be 0x24542cf859b05e2 0x106c114420992de 0x11f410480c50186) (w 0xf3c3358491092e 0x4d437486eb0b6a 0x2d438080430302 0x1bf401181570de6)) (q (w 0x2dec197888e8047 0x11843804135909e 0x28fc37783cf092e 0x1bf437980230de2) (w 0xf7460c86808047 0x26c04c83b3096a 0x17bc03d86a10146 0xb8c03880b50b6a))) (q (q (w 0x1bcc08486870f82 0x8e02186a70046 0x16c60640439196 0x1054188836102af) (w 0x8c378800d0dde 0x2641de80b50dfe 0x82623a84a28133 0x8c378800d0dde)) (q (w 0x10f405a86ff0132 0x1bfc378800d0dde 0x33a04cc023016a 0x1ffc4e682a900de) (w 0x33c0d484fc844b 0x20ec1a1880301a2 0x11dc20181650622 0x2d421786ef08ae))))))) (q (q (q (q (q (q (w 0x159c1f28a4b0856 0x8c04c8043084e 0x3540cf86cc816b 0x16c03084c50996) (w 0x1a1c5a2838f0dea 0x2ab40b2884f06be 0x2d425188ad077a 0x10ac5258567065e)) (q (w 0x10bc3778043084e 0x68a011c0230132 0x5643204043876e 0x29c055828b0abe) (w 0x2d61c4883e8133 0x33c06880710551 0x198c041890882cb 0x1c40348c11065a))) (q (q (w 0x33c06880350552 0x1d1421e840508ea 0x97c2b7827f001a 0x1bc06f8376833f) (w 0x10c154834f01fe 0x89406780d1166a 0x67c3aa8a9b086e 0x97c2b7827f0d72)) (q (w 0x15bc613850c833f 0x170c16f82188347 0x68c09985fd0bc6 0x160c5fd8773082e) (w 0x9145508bcb0b0e 0x1d520d1c76308c2 0x2e405d81a3001a 0x2642c1898c8347)))) (q (q (q (w 0xb7c16e8af30c3e 0x14344d6894905b6 0xac122856f0ee6 0x142a04cc7ed1012) (w 0x177c05f824f05be 0xac09986050c02 0x8665708afe8353 0x2a840ea82fd0916)) (q (w 0x1dcc0d180990352 0x1fb4404802b048a 0x2663bd819f0ec6 0x1fb40d18a3f0e89) (w 0x30620cfc2cd033e 0x234045898b05aa 0x1dc35c80a30136 0x29bc192898a8347))) (q (q (w 0x52c10785b5007a 0x68c17181e3041a 0x195407a80e1019a 0x10f435c807710a6) (w 0x4120a5c0cf087e 0x198c043809b041a 0x1ae407c80f501be 0x1ae417341a38296)) (q (w 0x3dc15d80b6841f 0xfcc071837d03a2 0x4144c5808b010e 0x1ec03e820f1576) (w 0x3de35c814b0346 0x11c4440414b80ca 0x96c07882c08347 0x74433185910fce))))) (q (q (q (q (w 0x23404580871316 0x1dc03e807b0d72 0x3c603d820f020a 0x83e36d86e10eed) (w 0x8a61c880a300e2 0x67e24e819f0ef1 0x1de410782a7148d 0x262c0cf87550132)) (q (w 0x1dec176870d0452 0xb0c16a820d0046 0x23404580f301ea 0xb6c06f80f10d72) (w 0x40204cc0df01fe 0x2c0204cc09901be 0x934594419f879e 0x94414c8278841f))) (q (q (w 0x1d841a987508453 0x5f4516862684b7 0x26740068a388577 0xb8e02782928583) (w 0xc1e3ab800d0e8d 0x9ba073c25901cd 0x1104385432d83ba 0xe0c3cf84c68673)) (q (w 0x23921bbc4f10962 0x5241bb437d854e 0xb344518a8a86ef 0x7c44ac43b38046) (w 0xecc1dbc7a3098e 0x1c6438380b308c2 0xdfe1bf81548767 0x2bec12e801706ad)))) (q (q (q (w 0x12c40e2837f07e6 0x21ba1abc5a50b46 0x2a2c1bb852b0736 0x298c2d183b306ae) (w 0x12c41a6837d14a6 0x294c2d9870b09e2 0xdfe12f87f486af 0x23921abc8e506ae)) (q (w 0x97457d437f86fe 0xdfc0e081c502f2 0xe5c0aa83f70a56 0x445298383098e) (w 0x13c400789cb0686 0x5561ab837d0962 0x1c5432189690e15 0xdfe1be852d0d9e))) (q (q (w 0xdfc0bc81cb01f1 0xdc545852b0736 0x12c40aa8147028a 0x27320aac37d09e2) (w 0x5561ab81550d56 0x51c54543398672 0x200c295832b098e 0x7040ba885b06de)) (q (w 0x12c40bc84e909ce 0xd5e1538a2682eb 0x287a1bec2cd1521 0x8c16682611146) (w 0xce438c84610b7a 0x5541ab857503da 0xd5e38384f10962 0xd5a1bfc4f10b79)))))) (q (q (q (q (q (w 0x1b3a0aac155087e 0xce438a81551322 0xc0c21c825a82ab 0x5dc149433994fe) (w 0xd5e13084c482ef 0xca41d9c39b143d 0x13c4258886f0b12 0xf962788a7e8787)) (q (w 0xa3a201c57b1445 0xd3414f8a270b4a 0x19cc12c84f10962 0x14ac54544038806) (w 0x106621c83e4881b 0x14a4204843f07f9 0x13ac0b98327143e 0x13c4007836f10b6))) (q (q (w 0x10641b980130962 0x461f284030022 0xc4419c837d0afd 0x8c00888030b12) (w 0x100c27884b1057e 0xc9c00a401182aa 0xce62ab886282e7 0x1f821bec1390edd)) (q (w 0xe6c5334403802a 0x12c415f8a1f1006 0x1f54339440989e2 0x2c6447486908833) (w 0x103426381e703e2 0x1064193803b006a 0x5dc204831113ca 0x1b643b5834d0b4a)))) (q (q (q (w 0xa7c2208303144e 0xf9415f84f10962 0x55400581550022 0x1c1c04287088023) (w 0x13d4388888b0872 0x1c62005cb1b0016 0x2c36787151466 0x109a0aac0110e1a)) (q (w 0x1fd20bbc3f1087e 0x73c1a9415582aa 0x285a1f2c0110e1a 0x27cc385440984aa) (w 0x1c221f2c15507ca 0x10360aa83e50ffe 0x10343858a831245 0xf943848439107a))) (q (q (w 0xf960aa80110e2a 0x1842069c0d31351 0x15ac519802311ae 0x1c3421f871901a6) (w 0x1c5400586cf0022 0x5560aa83e50e0e 0xb3c30f43e5938e 0xce619c826a881b)) (q (w 0x106645584570cc9 0x1fda20dc7a102a9 0x1e5420d8243059a 0x2ffc01186e30eee) (w 0x106e008800b02aa 0x1ec421584e3034d 0xa7c0aa44238872 0x108e0aa8423085f))))) (q (q (q (q (w 0x652224ca330ec1 0x1a4c58e8a1d0132 0x6563bd82cd09ba 0x49c11a8891031d) (w 0x4420d842f032a 0x126652d8154832b 0x1b9c24c81cf0da9 0x440ca86db0dae)) (q (w 0x8a0cac4230016 0x10bc0ca8423922e 0x47c405419582aa 0x1266519837c885f) (w 0x1d8c48b80230db2 0x4400581550836 0x55414f819507ca 0x4616a80f88017))) (q (q (w 0x27d20aac2cd0831 0x26542f54195846a 0x1066122882087cb 0x3ca20dcab506a5) (w 0x19418644e388a2 0x2b42186c0cf149e 0x145439044eb88fa 0x13be152802289db)) (q (w 0x872285ca5d0b61 0x142a10ec01510d6 0x11e4304450b8a72 0x14de046894c8a1b) (w 0x21203ac61f00e9 0x7b41bf457b8f0e 0x1d321bfc4f50962 0x13d42bd85899116)))) (q (q (q (w 0x164609781a88af7 0x1411782f3044e 0x37405f45b784fe 0x168206ec6130bc2) (w 0x16f616684630a36 0x11f42de80dd06d9 0xac13f800508fe 0xb34122826b04d2)) (q (w 0x4be0fc812e81bb 0x454062802b0b89 0x2bac134826b07ae 0x9fc00288130516) (w 0xb343a281f9848a 0x9fc0a7892f0e92 0x193458a843904be 0xa2e27a888b0016))) (q (q (w 0x168c02a80b3020d 0x289445f86030b4a 0x10e4005827f0962 0x154202ac4f51116) (w 0x9a41358a0b0b6e 0xf3c166824501ba 0xa2c02a87450a2a 0x97c0c084cf162a)) (q (w 0x1d0c2c487490016 0x13d4445864d0b66 0x10ba02ac2a714be 0x1dfc2b488f5101e) (w 0x1d142bd8023053a 0x8c1518b15054e 0x8c153837f00aa 0x15627a888b00aa)))))))) (q (q (q (q (q (q (w 0x15602a85c10ea1 0x2ce3a98767010a 0x2cc27a85b3021d 0x11844ab80848167) (w 0x7b2042c0b300aa 0x37641b87550962 0x1f8445982610765 0x20dc06e87550962)) (q (w 0x8c16683ff09ea 0x118442540dd88c2 0xa9c01182cd01ba 0x1a3c260879081bb) (w 0x1d543d388a1023e 0xa9c1ff875d06fe 0x21406e84f508c2 0x216059801300aa))) (q (q (w 0x96a059c0470391 0x15602a83ff010a 0x91414480b3050d 0x15653d8054810b) (w 0xa32059c2df1429 0x9fc0028289041e 0x110435688a681bb 0x43e29c85ae820f)) (q (w 0x271419f8a331315 0x1cac011837d020e 0x16cc3eb8a53021e 0x8a0f6c2db0882) (w 0x1cac3b587630932 0x1a42107c6d914a6 0x2e341ce8b130e4e 0x100c1bc8b210a5a)))) (q (q (q (w 0x12c4278817514c6 0x2c13f8a330ec6 0x5d636c876b06fa 0x115c45a82c31309) (w 0x243c18b88370a2a 0x5d401182a5144e 0x1d0c1f3837d0ed6 0x83c21c843f0ea6)) (q (w 0x7b416d84cf0fae 0x1c1447a420f80aa 0x2c8442d82d50ad2 0x23a43488b1d116a) (w 0x1d8c18b883708ae 0x9863a983e70db2 0xa2e5ae8b5f117d 0x9fc13084b11642))) (q (q (w 0x1d0c285876b0016 0x8c51e817484c3 0x15c421f857504c2 0x7b410782db0872) (w 0x33a0bac0550026 0x293c3d7420f86f2 0x2734082800f04c3 0x13c45318a25041e)) (q (w 0xb343c687630962 0xdf400586d904fe 0x102433f420f8ed6 0x1d8c394876a853b) (w 0x2834509829c8547 0x239414ec2a30d22 0x5d41078023054a 0x15416d81ed06fa))))) (q (q (q (q (w 0xa7401141758026 0x1b643b587631466 0x1d8a0f6c37d11ca 0x8c36c876b0932) (w 0x83a14ec1ed054a 0xa745298a250b4a 0x7b60f682a50046 0x83e36c88790ed5)) (q (w 0xc642fc88e90215 0xa1c0a88ba30c3a 0xb3c13f8005049e 0x90c11a82fb058e) (w 0xb340118a450ed6 0x1d0c1be820f0586 0x7b421c843f0ea6 0x1b643b381750026))) (q (q (w 0x2c420f6c00b00aa 0xb3434c41db83b6 0x2c0ba837d041f 0x203214ec0550dc6) (w 0xa7614e8023054a 0x9ac11380471731 0x2ec4409828904d2 0x91413f800505ee)) (q (w 0x1b6c5288587059a 0x1cac0118a530dbe 0x1b8400584410b66 0xa742d9872b0046) (w 0x110402a817506fa 0x71412e417583da 0x1fc4294895283db 0x287c1c188031642)))) (q (q (q (w 0x9fc25884f114c6 0x13c5f0429d8016 0xde61f989f08547 0x14544c281c31015) (w 0xdfe32d8a248387 0x114204cc0990ce5 0x3e4079803d072a 0x28c0458b47121a)) (q (w 0x12ec04c806b0f86 0x13c41bf439d890e 0x154005827f0962 0x5d402a839d06ff) (w 0x23410e439d8976 0x10fc04c83790f86 0xdfe25d839d06fe 0x28410881e5047d))) (q (q (w 0x289432d88f3010e 0x2c13f84b109e2 0x7961bf80f100aa 0xddc0f6c1ed05fd) (w 0x9fc1c1832b1592 0x13c425880550016 0x8a11fc017144a 0x47c005814317f6)) (q (w 0xa9443f87e085ff 0x15411f82ff0292 0x2bea11fc4f10962 0x21fc1fe853b0ff6) (w 0x1540a482a5144e 0x289427884b10026 0x169c14542ff86e6 0x97460483fd1462)))))) (q (q (q (q (q (w 0xbfc0e285290286 0x13c4258800b04fe 0xdcc1b78017144a 0x7144548382838b) (w 0x2c13f865b047e 0x289427884b100aa 0x12c42788a2512c2 0x71602a800b04fe)) (q (w 0x2c13f865b0699 0xb1c19880b2847f 0x1374566882f0556 0x1ddc12ec061154e) (w 0x4241198773099e 0x7940e286db0d26 0x7160ba800b00aa 0x796119810904b9))) (q (q (w 0x5d4243809707c1 0x3dc0358098812f 0x283430840f78296 0x166a0a5c43f054a) (w 0xb742d8864f0b06 0x11f437082db05be 0x2c13f80050922 0x8c0ba80550db6)) (q (w 0x262c1d083b10296 0x3dc32a845708f2 0x1a4c0788055077a 0x6dc5e840f7812e) (w 0x2524399414b8372 0x91413f80050d32 0x21b405c80bb0296 0x6de2308773059a)))) (q (q (q (w 0x26d42d5857115f1 0x27ec461425d8a76 0x2884173866704ba 0x264035879d141a) (w 0x6dc01182a5163a 0x9fc07880f70e8a 0x1b6c00981750016 0x71404b869300aa)) (q (w 0xec45c640978eee 0x25c25884f1144a 0x25e0ba8487038a 0x8d40ba897d0ea9) (w 0x15404b86d70eba 0x1d7428a8ad4812f 0x25c0ba80550dae 0x3c40e7817481e3))) (q (q (w 0x2b540ba40f7812e 0x1d320dbc0970a2a 0x34421f81b7039e 0x6de078809702ea) (w 0x6dc0e78a590da9 0x3c404b817500aa 0x1b5421f81c281e3 0x25c02a8a3301ee)) (q (w 0x3c41528023059a 0x6de08a828881ef 0x1b8c0058b1f012d 0xa9401182cd00aa) (w 0x273204bc0f701e2 0x25c21c80f18026 0x716089809681ef 0xd342d282610209))))) (q (q (q (q (w 0x109c2b3800f0ae6 0x15e212ec0970872 0x3c0e2825d052e 0x10e421584270ac6) (w 0x1dec04bc0f7012e 0x280c4b4879481ef 0x3dc51288e50a5a 0x3de04b81750872)) (q (w 0xddc191801703d9 0x96c1e1829d047e 0x154005827f0fe2 0x289427884b1012e) (w 0x5e21f825a8017 0x3dc3bd80970016 0x16c4a3400b812e 0x2c3ca86e7019e))) (q (q (w 0x2e0ba8055012e 0x5a02ac3170da9 0x2e04b800b0872 0x119200bc08b01f9) (w 0x37c00b866705aa 0x3cc03d8666812f 0x5459740f7802e 0x5d600d8c1481fb)) (q (w 0x71623b858108de 0x128a00fc01f02e9 0x2334471417587b6 0x2e4a0f6c317103e) (w 0x6c07e423f88fa 0x97616282b28037 0x1672130c62115e1 0x9aa145c2d10b26)))) (q (q (w 0x1eea14bc9850d8e 0xa762a68551070a 0xa5a152c47514c9 0xfea14bc5150eb6) (w 0x17f45bb82ff85ba 0x9a4135802b0266 0x74c18b8245059a 0x1a1417388870472)) (w 0xcfc1ec8a6f0dc6 0x1294254810708ae 0x121c1be86a30dbe 0x83c44111ba)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1491011),(4,67),(5,2040039),(6,8120885333),(8,990891435502092428),(9,163),(10,119860593524869),(11,11745312913),(12,14647097636781151133702),(13,981900731069595794),(15,14631420108),(16,50583239294995),(17,1474612),(24,44531186570352089894799742739761135621),(33,15436669071),(36,7181353014),(42,954855486757838888),(43,71939646596776408280121521),(57,1482876),(58,20771479608897131142536902682169671712),(60,71334740884036637108084869),(64,269902968825057839341090422788),(66,3173222820734921252885),(71,1040455773099253903),(73,262474421894980846719814647812),(75,99516675154065),(76,1026900438627156068),(79,936845489248239751),(86,8560329705974331129990),(87,6789217039384729919580),(88,62126098341920),(89,274854729019061315146927759404),(90,68727664648261),(99,1035947774888738918),(105,1026939476592181432),(109,391858251249393671),(110,32038821863774984626946052),(115,120410617602195),(116,15101288661),(117,15101255827),(118,508960090381541455),(120,127008090284164),(123,846776246620864657),(126,8043730788922128744582),(131,5192913420682667599098954096484392),(134,17614035657403322253988199937570127876),(135,140752992198846),(136,2251609940427082846475225064292398),(137,16711868600),(138,1819512527802261548),(139,1035946675981131975),(140,69219342083160667550154861),(141,2292167330180503428140553277407276),(142,68727060734029),(151,144296673280162957671068393711234342780967),(152,10773132750418941878276),(153,10773348923201055662084),(154,968329450926768148),(156,16711950460),(164,810742502202318980),(165,2150150837689829395889308769075204),(166,1026915284316102788),(169,6375989316),(170,7969952775289411379241),(171,15101239305),(173,14315123785353289572356),(174,2535563671855448907461402672087084),(176,262460819745340580137078677510),(177,140751918317751),(178,1117011467058970769),(185,1031444175261311109),(186,1013430876934611089),(187,16711868629),(188,71939646596776408078729384),(189,1035927981531660455),(190,1035923583082487942),(191,1035927981732978822),(193,2535581007851886648684505389809719),(195,127008694264015),(200,67627347927078),(201,277331515939669825596911108140),(202,563012083211083817),(204,123160135106767),(205,3136216737647807332357),(207,563012082338611285),(209,14698586300),(210,60480052510807),(211,972895729361543334),(212,2150183032292170018338127661539349),(219,14905446623357744545814),(221,6510329873),(222,216195324652478471),(223,563005485268770869),(225,7969952775290217078844),(226,15101305038),(227,17181425843),(228,25995041347460474903633926),(229,12685050031),(230,62128917299292),(231,563005485268787285),(232,102266259734690),(235,3911173669917072728105),(236,7315234848),(237,17946728128607861300258957993456386094),(239,118204412878886),(242,2535581006945635091411239793139729),(246,6789217039384729919573),(247,14765277338),(252,32040260853936719080628262),(253,309514329667076999896671682592),(256,43985162919943),(258,30240126828564),(260,123709555384528),(262,105016045478050),(263,562984041973194793),(268,28412966872745219692077060),(269,140754267455694),(270,981903480318443653),(274,614088083253639090083330424994),(276,12282405028),(278,563012081197359145),(280,15436832958),(287,563003285842878544),(288,123709555318929),(293,4501284810151336271898),(295,47832917008403),(301,14363033724),(302,2150187976193165593699170983927814),(304,2150183033198864486649485104529412),(305,140750240546999),(313,101167217918125),(314,1022420481855627428),(321,17181376695),(325,563017027187785773),(331,4612194980716322717749),(334,2292179711394395754880083071205420),(337,8781690626611434561671),(338,123709555384467),(341,62128917037073),(342,67625804152854),(343,16778911934),(344,62129655373872),(345,262474118076930293647676858374),(346,47834259185671),(347,8707854109071898083461),(349,69519433486030805715189894),(350,104466289746062),(351,1499317),(352,8043744303019680432249),(361,192420978090061),(362,103915996954786),(368,463924641380319239),(369,855785096552194183),(370,105015642783906),(371,12819202210),(383,1751958533391704108),(384,32039855016569794759639046),(385,136904768659639),(386,234199826416320516),(387,1035945576267456614),(388,563009333827960917),(389,9224412486580292796583),(390,972893528861589649),(391,88255274563521079140515880),(400,11953940565910712549380),(405,116561924366468),(406,490925348289355796),(412,563009331076177940),(415,981897982156013608),(416,12027736550504854511622),(418,118761685901447),(421,126458200178887),(423,126457663250566),(424,973053817796476423029286813700),(425,8322211925),(426,463909248217538601),(427,584377824689863806245266956348),(429,1153045214162182334),(434,563000534983155748),(435,11878776892),(436,16040902846),(437,6241755206),(438,15053020595190753755202),(440,963850594338021462),(442,127008827736164),(444,14698610901),(445,563003284902903825),(446,16711123040),(475,1044961022799356058),(482,436900846203306001),(485,136354475991223),(486,2150158270771006118244576951386156),(491,55528894382125),(497,125906229469331),(498,20771337592412197324946041076980236332),(514,15101239492),(518,15089999660526044921902),(524,68723168157716),(525,53332153114644),(528,1010191112391524742975638306882),(529,12349530164),(530,1153040266292764879),(532,1040450275608510599),(536,136903963369685),(548,7895715425836689956905),(549,52232909922324),(552,1008927826794610843),(553,26391030841351),(554,1794261),(564,2028404387190916764624879892971526),(565,307041169708493863709275947074),(566,37936372719621),(569,8302030245798761267240),(577,136901949841555),(578,32040039506532928642973762),(590,16711901399),(599,2097327),(602,1802387),(603,88859848212345678522023959),(604,53332018872397),(605,114358941220999),(616,1819512527668027438),(621,56629546967087),(622,53330340814865),(625,8265136757101452296332),(629,53332421566486),(630,563012082607030340),(631,16711622708),(640,14647106643980540108804),(643,7181492262),(646,117111747215533),(647,9445849989300910129272),(648,56630687752199),(657,13429734148748914294828),(658,110016824881920224040419396),(659,37480722248663321169739820),(661,15906472108),(665,382836208453361669),(666,1648379043718479918),(667,932341891499958408),(670,1040455772629491847),(672,131407076245678),(676,802222928558244474498673328177),(703,136903426236500),(709,16779108527),(712,9683585803754578816114512270864350329390879776789),(715,882795696649994373),(732,16779165879),(733,1769950938648330244),(735,1787965337157812228),(737,1751958533056086060),(738,1823994134176776196),(739,3318039),(742,53332622934095),(744,14026326084),(745,3318025),(746,3318029),(748,68725852823612),(749,3252501),(750,123151745204276),(751,3318037),(752,3350805),(754,463918595878346759),(756,563009333156831302),(757,262470492037476332793191841836),(758,391858250309730311),(759,2097324),(760,104465282990242),(765,100616992293026),(767,3219749),(768,3252517),(771,3350821),(774,118759605215377),(775,15301697621),(778,1769972931565568044),(779,463909248687333417),(780,1783483730447679532),(782,1819512527466643500),(783,1842030525603495980),(784,14352044320389790793794),(785,14499618272979467206722),(786,17248813177),(788,67623992074276),(790,1121522216397635753),(791,56631426015279),(794,3318085),(797,14942340130748496445506),(798,756685010740740136),(799,14610298737421724516418),(800,224307217989731),(802,14499703850169419546668),(803,14094360723),(804,563003285440184340),(805,3800421136335905292304),(807,309519165997544756919495245870),(811,1117016417478754424),(812,3318111),(814,262473513614020486333089488900),(815,9150598490336890331256),(816,963863238788849750),(819,99517480665250),(820,80274080735356),(821,6510313489),(825,9798992004),(828,963850593599782998),(830,463901001746030614),(833,9187509997278986576008),(844,279256165937225769),(850,574473698252265855907775185030),(852,1121522215793647785),(855,17181753563),(856,2400521),(857,7822306793146197016708),(861,563012083211083856),(862,932341889620869256),(863,2150158270771006118240178636439596),(864,454900949786730537),(865,17181425775),(866,14430101694),(868,13355786320),(873,2150098844208105591415719610859524),(880,563012079989465129),(886,463924643528065103),(893,13221568582),(897,62129789599785),(905,50583239294981),(910,1117012568181407864),(914,828762948696899746),(915,7584202769),(916,68727060865041),(919,55531511914532),(920,34156065568772145859969028),(921,262463237929061735117369688068),(923,8117540287060575830148),(925,1116972980930379896),(927,8117526710835718258758),(933,53330475032593),(954,62128782958640),(958,876641),(964,454889953395015685),(968,828761848916770978),(972,56631157776466),(973,463924093772251215),(974,101167217877125),(976,16711606450),(978,563009333223923780),(980,108313439240333),(981,56630687858696),(982,56631157776406),(984,136904768676023),(985,17181819091),(987,138003475005653),(988,34088551882774),(989,279808000370424893023302664236),(990,17614360247760827874246398087079804932),(991,508963389520404559),(992,187),(993,114358941237381),(994,101712879058984),(995,12349530278),(996,563003285574426692),(997,12349530290),(998,882800645727387781),(999,1319612968828518444),(1000,103366442524819),(1001,16778911919),(1003,17181663422),(1004,963872030854643752),(1005,101708449873960),(1006,860288146155643045),(1009,116010826260646),(1010,46733808001044),(1012,12349366326),(1013,563012082607030332),(1014,32989040254996),(1015,15973638334),(1016,136904768684213),(1017,1121512867863625780),(1018,136901613240372),(1019,454896551270432809),(1022,13221101638),(1023,15101255864),(1024,454892702778163205),(1025,1044961022799610052),(1026,563012082741321764),(1027,140749166706850),(1028,32989040255012),(1029,563012082606768164),(1030,136901546606688),(1032,495452588020785190),(1033,34088551882790),(1034,463926291520200745),(1035,563012082606972948),(1036,59380406648917),(1038,454892702644117542),(1039,563012082606972988),(1041,1026920778988101686),(1042,62128917282848),(1043,16845832375),(1044,138000387637410),(1045,68723033899040),(1046,62125158744072),(1047,62128917102600),(1048,68727664943149),(1049,563017031214342189),(1050,55531511914516),(1051,55531511914578),(1052,563012082606710829),(1054,1026920776303419446),(1056,563012082606972981),(1057,62129655521297),(1058,75324130377745),(1059,62128917102660),(1060,508960090381574231),(1061,68725651431484),(1062,563000536661000252),(1063,55531042111558),(1064,8560320698774472466596),(1065,120958896709765),(1067,563003286044188704),(1068,108308070047826),(1070,30240126844950),(1071,18777495598732707710884514905230524448),(1072,8560320698775009263749),(1073,68727664902197),(1074,14765490323),(1075,51133398310982),(1076,936845491127328910),(1078,563000534983155732),(1079,1031445275444158597),(1082,14295646355),(1084,62126568210473),(1086,936828446616682629),(1087,136904768659640),(1089,12751888526),(1090,62126433837088),(1091,50583374045252),(1093,136904768659625),(1094,14497276117),(1096,1507337),(1097,120958360060044),(1098,990895833951379596),(1099,113260906021007),(1100,1204366),(1101,563012082338537504),(1102,8486331036854419513478),(1103,1153045214162247887),(1104,62128917282833),(1105,130300517253180),(1106,137997098647612),(1110,1013430876934627527),(1111,62129655119889),(1112,14430150852),(1115,60480052420678),(1116,4058747614811174461495),(1117,62127104729096),(1118,1044962122512515238),(1120,120958896939153),(1122,120411020517574),(1124,16779100350),(1127,14765367461),(1129,69521019982603231002116230),(1130,495452588557656105),(1133,67627347927110),(1135,563017031214735420),(1136,1071983720074371111),(1137,563012082606833700),(1139,62126970511368),(1140,62126970707985),(1141,463918595072901142),(1143,1035945576267300947),(1144,56630687973398),(1145,1044962122310688903),(1146,124806919266468),(1147,1117018609252900881),(1148,60480052453414),(1149,140754266480703),(1150,136904298954968),(1151,1126004368031359024),(1152,9664077865),(1153,1040450275608510671),(1154,1116977928732704888),(1155,120958896873605),(1157,56631627538470),(1160,972894631594369157),(1161,17181917247),(1164,1130533264211607716),(1165,1013427021730357265),(1168,563009333827960868),(1169,62128917086216),(1170,6789217039383924580437),(1171,382843355748802580),(1172,2150190453584401461496005454520324),(1173,262470492037476332793527459884),(1174,53330877685777),(1177,17181917295),(1178,7584178217),(1179,116010826244260),(1180,14429888659),(1181,124804368728071),(1183,837764099563708551),(1184,53332421550148),(1185,12751872135),(1186,463924642386993193),(1188,391843407506776071),(1189,70126147164355526617055312),(1191,9150575965740274655352),(1192,563012082741321813),(1194,1026941675615436988),(1195,8389484636),(1197,68725651243067),(1198,16711876791),(1199,307042983687519092713074475052),(1201,131399223476265),(1202,37783470270965980770877486),(1203,860244157368016937),(1205,8449455563656137850993),(1206,68726255427661),(1207,8389361723),(1208,68726255394893),(1209,56631425687559),(1210,59380540940324),(1211,56631426277455),(1212,105007051849766),(1213,59380540940356),(1215,1013429776952729733),(1216,441403896880578610),(1217,1031448574247338157),(1218,563009333827764284),(1220,22542538678277),(1222,137455598305470),(1223,15973466235),(1227,2271899778577775274351287710793772),(1228,68725651497020),(1229,140754200305847),(1231,234198726703366148),(1232,3910993502292410744876),(1233,15973769406),(1234,50583642480708),(1235,16779100343),(1236,1026939476592181380),(1238,562979093835259945),(1239,9150242665829321703544),(1240,8781695141208057848015),(1241,563012082606932016),(1243,123159329734855),(1245,68725584339004),(1246,138001058799780),(1248,819708464737198134),(1249,563012082607071317),(1252,68722698330144),(1254,1040450275608117380),(1255,120960037912721),(1256,2535563673064743729522496907083842),(1257,140754267521199),(1258,792713258406576263),(1260,53331616104480),(1261,68726255534157),(1262,1040455772629557383),(1263,463924644199129120),(1265,56628540227631),(1266,14228693133),(1267,56630687965263),(1268,13355319364),(1269,277329702366427932968436203586),(1270,88255311515560969450618884),(1271,7010325754594074263590),(1273,16711950520),(1275,7584186385),(1276,563012082606833724),(1279,55531042029576),(1280,15101255890),(1281,136901613813800),(1282,972878686864162951),(1283,563012082606833717),(1284,563012082607030325),(1285,62128917299232),(1286,118759605018757),(1287,138001461469350),(1288,14497276051),(1290,33551602663459632861003820),(1292,83722024154955344087973954),(1293,56631157776469),(1294,12349218949),(1300,56630687957000),(1301,55531914567716),(1303,563012082338471968),(1305,563012082606710825),(1307,123709823819986),(1309,13893091503),(1310,1794238),(1311,1761493),(1312,508963389251969032),(1313,15906472125),(1316,8449568142649289932933),(1317,14698610903),(1318,68723637919776),(1319,14496702597),(1322,876636),(1323,1031448024223228109),(1324,16711852216),(1325,16711852215),(1328,16846094551),(1330,120960776315027),(1331,15906603188),(1332,508963386433019940),(1333,1769481),(1334,17614360195764021198591594200123359236),(1335,140751515803838),(1336,810740302977646724),(1337,68726725247029),(1338,70126146709430938404036629),(1339,68723033915428),(1342,120958360027301),(1343,136904768684215),(1344,91812442480648),(1346,12282380454),(1348,15053034108739421585474),(1350,1463728157239992364),(1351,15089819494550180372486),(1352,563003285440069692),(1353,118761685573767),(1354,563017029805056045),(1355,1117015867253227704),(1356,1152978134153748521),(1357,15101255878),(1358,8449626711987857039533),(1359,119311306784854),(1360,563000534513369133),(1361,16040902799),(1362,391858251249369095),(1363,62129789739056),(1364,262473816140686350512724017158),(1365,16846086342),(1367,136904768676021),(1368,1013430876934627473),(1369,32040076255883895471611920),(1371,14094344339),(1373,13893091473),(1374,62127776047141),(1375,1000287592003346619396503273478),(1376,138003474981060),(1377,32989308690452),(1378,9194569796),(1379,123314344747336099095494722),(1381,68010121088617062100770900),(1383,55531511930965),(1385,463901001544704022),(1388,60480052543575),(1389,60480052568151),(1391,30240126902292),(1393,1031444175731146949),(1394,32040076422541273222185026),(1395,62129185644621),(1396,14698602694),(1397,47832447107091),(1398,124809335447621),(1399,1648378493358686247),(1401,378313914779222020),(1402,3099323250600973582342),(1403,51682885427219),(1406,9664471121),(1409,8302025744948583866501),(1410,15101255859),(1411,92368641335345),(1412,8523413689380193239175),(1414,26391030841361),(1415,124809335447748),(1417,936828446482432135),(1418,136903760986196),(1419,136903761199188),(1422,12349218951),(1423,454896551404675113),(1429,14942173484365392265222),(1430,8781690634858375987335),(1432,53332153065540),(1433,15906603181),(1434,14497276039),(1435,262472305979671137239970709570),(1436,2028404386586195586886435954900998),(1437,51682885648463),(1438,10773389486384832880644),(1439,56630687719446),(1440,1010196854899879905402200621122),(1441,119687567288493311217205314),(1442,130307229155533),(1445,1463728156904374316),(1446,454892702644117512),(1447,1071984270166999175),(1448,463904850171043881),(1449,67626878091351),(1450,463901001410486280),(1451,56630687957060),(1452,10773348927599370608649),(1453,563012079385419817),(1455,12752052359),(1457,454910295165706260),(1458,463922444504588329),(1459,7516635188),(1460,67627347927127),(1462,56631157776435),(1463,12282306705),(1464,56631426146372),(1465,11953940565911384195142),(1466,2150187974379776882291625731211270),(1467,68723637919792),(1468,463926292795285545),(1471,1842030525804879918),(1473,98410451886118),(1474,68726725238869),(1475,15101239480),(1476,17614299425299583302709274226899599426),(1477,1044961022799651021),(1480,855784546460835975),(1481,563003286044237904),(1482,68723436593188),(1483,68726255476821),(1486,14295687315),(1487,1040435979809603719),(1489,2150098843603716459575852614696964),(1490,62129655382057),(1492,68726725271643),(1494,68726724976693),(1495,62126568210477),(1496,68727060545581),(1497,508967236401504301),(1498,53332018831392),(1499,8707894651364148945029),(1500,113262449713296),(1501,982950687764386498554651525143),(1502,982950687764418027600803602470),(1503,990910679572619397),(1504,14496702599),(1505,96766755176583),(1506,378315014492176388),(1507,8707894651364685815941),(1508,309517049787010546424902369284),(1509,563017030140862524),(1511,8389484597),(1513,876585),(1514,563000536124137532),(1515,13429734148748914237484),(1516,46734747541509),(1517,8389492795),(1518,896320791733747847),(1521,26391030702085),(1523,108862792409223),(1524,62129655373895),(1525,29140078370836),(1527,876597),(1528,1035947775090065607),(1529,891803995416363143),(1530,1130526666605101260),(1531,1044962122311327951),(1532,14905446626106859192364),(1533,68723168157732),(1534,115461271535763),(1536,243207025671061508),(1537,1040450275608117395),(1538,963862685005692936),(1540,71335183677961896652873934),(1541,12752216206),(1542,15101239432),(1543,140752589652183),(1545,75868876875959185482023074),(1547,113263389139078),(1548,7711662359699646382213),(1549,16711950549),(1552,136355415589054),(1553,140751515803711)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752600 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16cc083899b0d9d 0xd363e280d0820f 0x41e220856f020e 0x2dca1b9c00b0d5d) (w 0x10421bbc5150a36 0xfe431e437f8ac6 0x1b5400686d68707 0x214c432863c873b)) (q (w 0xf0e27686da8767 0xf86166862910c5 0x10ac1a7cb35069d 0xfee21c836f0016) (w 0xff602d843f019d 0x11e420a83110f55 0x10fc00586dd07fa 0x1e621fec3fb0dae))) (q (q (w 0x1b3c2f280191686 0x1b7c36880d1053e 0xf9c1c0800b0dba 0x1b5c23082cd10da) (w 0xff436a86e707f6 0x15dc3e386ce8807 0x1b6c59c8a750bca 0x20dc2d0826503ba)) (q (w 0xf9c3688a9106ca 0x1184166886d0172 0x5f4132c00b0dba 0x18f406f80f30396) (w 0x97c084868500fa 0x1b9c1fe86d50016 0x5ea0e5c3fb0dae 0x2fcc14f809b0416)))) (q (q (q (w 0x72c0328b1d010e 0xd2c084868500fa 0xfec005836f0806 0x1ac15d82648397) (w 0x2c20181cb001e 0xff436a83fb0dae 0x424342807d0dce 0x72e0a3803c801f)) (q (w 0x2b3c04e86db071e 0x1ac3ce86670116 0x18f2105c07d0d46 0x1184351820b012e) (w 0x8c3e2820b963a 0x1b9c0848685001e 0x1b541fd86d70ade 0x179400c400f87fa))) (q (q (w 0x9961f388571686 0xfc14f889d0f8d 0x21b413280190d9e 0x1b7436f86d1059a) (w 0x19aa132c4610016 0x82c34242bb88c2 0x8c2b787c50576 0x1b7c3688b4304ca)) (q (w 0x1b9c23084930702 0x1b5c1fe86d5001e 0xb34436400f87f6 0x293c33586848417) (w 0xcfc50883450c7a 0x3c3738461093a 0x5de0bb86d50872 0x296212ac2550045))))) (q (q (q (q (w 0x2812132c56f0f8a 0x1ff420a42bb853e 0xcdc23086d508ae 0xf3c21f800b0dba) (w 0xd2e23086d50dc6 0xde21b7c2db1499 0xd2c36b43fb887e 0x26a1a5c6e702ee)) (q (w 0x18f45df8039112a 0x12d420a83b304be 0x1a1421f8bc104ca 0x3bc07f40398212) (w 0x37c527863c81df 0x2f0403d80ef01e6 0x1a1421f808d0072 0x22943e940398212))) (q (q (w 0xe41738c0b03a2 0x2341a586a3059a 0xd3408486850dce 0x12ea01cc56f087e) (w 0x5ec03d8bf3075e 0x41414f82ef05ce 0x1a8c31e8b1d00ca 0x424342808d0016)) (q (w 0xc440e586da81df 0x78c4498887039e 0x1ac03b88530136 0x1b540cc84b501de) (w 0x1b5c243808d0072 0x1a141a586e702ee 0x83404d40398212 0xae411840ef8206)))) (q (q (q (w 0x40e00586a303a2 0x7a401e83110f91 0x3cc077808b0206 0x1a14351806b00ee) (w 0x2d0a077c6d701c6 0x1b6c50d85a10a3e 0x3cc0f8832b0996 0x82c173801900f6)) (q (w 0x29c42b485e5059a 0x2adc05b86cf0046 0x21c227863d01ce 0x3bc51e80ff03de) (w 0x1b7c36886d507ce 0x1a1400586dd0d46 0x1b5c19f80e30212 0x1b9c01c833f07f6))) (q (q (w 0x3e1a58177001e 0x3c24b83cf0dc5 0x21c60b400f8696 0x2aec08081050482) (w 0x1e4043863c8073 0xb640f181f110d2 0x3d407c80df01c2 0xbb43eb407980fa)) (q (w 0x218c0ea8628816f 0x39e16581d905fa 0x8a077c3db1595 0x50401140f385ae) (w 0x4de09b80228207 0x8a0a0c2790045 0x9dc01141778f3a 0x7a613d80228397)))))) (q (q (q (q (q (w 0x8a118c27d0045 0xa6401142418542 0x946128802284cb 0x8a138c2710045) (w 0x4f4011425384a6 0x50e0a18022827b 0xaa20a3c1470045 0x97c0a4427784be)) (q (w 0x9e634180228293 0x8a13dc2d50045 0xafc011427d8fe2 0x9ce13980228533) (w 0x8a13ac2750045 0x24e401142a191ea 0xae61f180228553 0x8a15fc9250045))) (q (q (w 0x199c01140af815e 0xb5e3e8802285ab 0x8a16cc7910045 0x2f1c011434b8a1e) (w 0xece5578022869b 0x29f21f1c25f1125 0x2edc01143fb84be 0x100e54e802287fb)) (q (w 0x8a204c25f1831 0x97c533441192d6 0x1ce0398022885f 0x8a227c9bd0045) (w 0x8a40114465926e 0x89612f82248453 0x8a0b2c25f02c9 0x3dc0114097812e)))) (q (q (q (w 0x7b60f6802281ef 0x1e2008c0110045 0x1f94400402384be 0x2c3a34079863e) (w 0x10dc525425f8e9e 0x2ec0cd826e863f 0x12662b788f68337 0x12760c688e106bd)) (q (w 0x11c62388479003d 0x15b2260cb7f1511 0x17aa129c58f04a6 0x2e9410383a712e2) (w 0x13b21d3c515032a 0x2e140ae85eb063a 0x230416a431d8a2a 0xb1c20644ed84f6))) (q (q (w 0x3dc00b827a881b 0x2e8c22985c481ef 0x14743e78b3c88a7 0x4b440244f18a2a) (w 0x142e412879289eb 0x892287cb050529 0x1202112c4370016 0x1e22240c6230ca6)) (q (w 0x23dc3ae457180be 0x11243ae45758ade 0xe361c685228aef 0x15ee30687290d1d) (w 0x15de3aa85770dad 0x1d7415384410af5 0x1d7c3aa85770ec2 0x15ee27789f28aef))))) (q (q (q (q (w 0x12922bbc75f0aee 0x2d4416d835b038a 0x27cc277800b0eae 0x11044cd87090dae) (w 0x18b21adc75f0b66 0x1d7c2bb835b054e 0xc2628a830886b7 0x78c10682bd03a1)) (q (w 0x6c4029827502d2 0x19843528279036a 0x1d5427b82b9027a 0x2c35a84610612) (w 0xd6c3a982a704fe 0x2c5406840538ebe 0x1d7c153875d00a6 0x8361fa89a880a7))) (q (q (w 0x13dc3ae81c30ea9 0x1d7c3a08b151116 0x282213ac053059a 0x9e61ad875308c2) (w 0x56a15ec46114e5 0x214404815b85fe 0xaf428e83098176 0x6043ac82790416)) (q (w 0x9d42308053059a 0x1d843ae835b0ea6 0x9d611c8aa680a7 0x1d744e18a5b0e81) (w 0x1aa43aa835b0ea6 0x1d843af80530e12 0x14c5b7870884f3 0x1d4c230876080a7)))) (q (q (q (w 0x1d7c13c8b1506b6 0x1a3c1e88109092e 0x14e1ad875300a6 0x2c7446986470cf1) (w 0x2874029800b0d6a 0x2a4213cc75f053e 0x118410582cd14ea 0x167c2c2811a8aef)) (q (w 0xaf428e851b12de 0x1d4c38f8b1508c2 0x1d5c3b082cd06b6 0x1d7411a875f0016) (w 0x20ba08dc0530dae 0x5645358a6d0676 0x1fb44d6823517c6 0x1d4c38f87590236))) (q (q (w 0x1d5c3b082cd06b6 0x1d74122875f0016 0x1a3a08dc0530dae 0x46c38484dd04f2) (w 0xd6c3a98761059a 0x34208dc0530dae 0x16c602427989de 0x2c3ab86d702b2)) (q (w 0x3343af80530e12 0x108c08d875f09de 0x14e3af811b09de 0x16842c385150cb9) (w 0x21d208dc59f1542 0x1984066435b84aa 0x8d43ae42b98572 0x9540a0811f031e))))))) (q (q (q (q (q (q (w 0x1b5c066805b06e2 0x15d4347418f8572 0xae436b8053031e 0x2eb4093838c831f) (w 0xf20dcc1b9172a 0x7ce0a284cb03e6 0xae616684750edd 0x6e1fa83f30035)) (q (w 0x236a1c6c8a30999 0xfce2d0859f0a86 0x14bc19e88b70839 0x12bc276433d88fe) (w 0x108e23a8ab0883b 0x1014188815711cd 0x55e21186850dc6 0x10541c7801b081d))) (q (q (w 0x128a00dc15708e6 0x10f400d815708e6 0x3cc08181e88037 0x108e0a181e882af) (w 0x94435182730e49 0x2e0a239c6cf0fb6 0x7845f981e9029e 0x2aec04d83af05b6)) (q (w 0x23431e80650976 0x292418883c283c3 0x78403581030b2e 0x25c276807b08ae) (w 0x11cc37382d50dc6 0x1d20f0c6a304f6 0xaac08482df05ba 0x13b40f0847080eb)))) (q (q (q (w 0xb540e980750d0a 0x1b9c36886a30dbe 0x1b8c00d86d908e6 0x6c2b785b5095e) (w 0xb6c1b3886880eb 0x7860468abb0bde 0x1fb4113859117f5 0x2ec417b86cf0c96)) (q (w 0xef453782db05da 0x1b4436f801f03c2 0x1a1437186e7059a 0x1f4035840883c3) (w 0xd9c5e1863c86cf 0xf8c0f180df0046 0x11e403e80f901ea 0x1d41ff868503c2))) (q (q (w 0x6c2b785b508aa 0x8e4084882a8047 0x1b6437386e30046 0x273a011c0750036) (w 0x28fc36b407588f2 0x3c36c40238046 0x6e01186e50036 0x1532011c24f08d1)) (q (w 0xb2c117826903ba 0x124423086e683bb 0x6c36a86e3079e 0x1094530821a83c3) (w 0x109a1d7c4350942 0x128c27e8b8b0ace 0x5744cc43c3886e 0x16cc1e144098bd6))))) (q (q (q (q (w 0x133c0f086d9181e 0xc7c5f8842a8787 0x133c1e184370946 0x1b9218fc1e10db2) (w 0x6c36a800d020e 0xc7c1e1c6d7020f 0x25fa0f0c1e10db2 0x1a8c4e684a31496)) (q (w 0x67c36c839d086e 0x1b7400586e50dc6 0xc7e00d86d503c2 0x2ac45258175067d) (w 0xff407e4175886e 0x8941a4834307ee 0x3ac54d8a01139a 0x10dc25886a304fe))) (q (q (w 0x6c00586e5073a 0xb6c5dc850e81fb 0x1b3c14c818716ee 0xf4c2a8851301fa) (w 0xe7418f8685160e 0x1b94371819f0db2 0x1b540f086dd0016 0xd5a07ec6e70036)) (q (w 0x125c2a582f50a26 0x12c437183cf154e 0x6c36a86e708c2 0x15dc14c41e18a5a) (w 0xc7e00d86d50dce 0x1b8a1abc98f0b35 0x144c2628311108e 0xc7c0bc821306ae)))) (q (q (q (w 0x78427384e9065e 0x1b5437384610962 0xf042a541798036 0x10bc1fd84c683c3) (w 0xc442e842138962 0x51c264831f8946 0x10dc21589cd065e 0x1a8c0bc86d90426)) (q (w 0x231458141798962 0x84e3518437139a 0x94c1fc8be70c79 0xff4201835783a2) (w 0x144c35183dd071e 0x132c0a1835687f7 0x1b641e7854b0a26 0x14b439386850426))) (q (q (w 0x137c270853b0dc6 0xd5e0bc86a30962 0xd5c1888ac50d65 0x1b645538221079e) (w 0x137c39386850426 0x14b400d81790dc6 0x132c4f280a286af 0x8841ab814700d6)) (q (w 0x152c55383fb0a26 0x1a1410986d9079e 0x1b8c00d852d0e4e 0x137c270853b0a72) (w 0x13b20bcc4b102f2 0x1a8c2438c2105de 0x293c4e642138016 0x1a8c10986d9086e)))))) (q (q (q (q (q (w 0xaac16d8c208427 0xf7a1abc00b090e 0x2734251834307fa 0xd5c36c84371536) (w 0x2c1c1e985510a26 0x1a8c0bc82130d0a 0x1b620bcc6e30962 0x1c9c29683570ffe)) (q (w 0xe0c21642138dc6 0x2c7406686c9143a 0x1ffc36c86e3079e 0x5e413b82130d0a) (w 0xbb40b141798016 0x5e40ba83ca82c7 0x158c2dc41758016 0x14b41ab86d91402))) (q (q (w 0x5e40ba86850e4e 0x2ecc3ba41758dc6 0x13f42bb4179874a 0x6c36a800f0dce) (w 0x84c2da841c8427 0x3c230866b0d0a 0x121c0ba86a30dce 0x1312109c01b0daa)) (q (w 0x1b9c2cd851309fa 0x252a1abc1750ade 0x15bc1d286e309fa 0xea41d684d50956) (w 0x1b7407e81530622 0x16cc1d7438382ea 0xea610986d902ea 0x2a44cf80eb1275)))) (q (q (q (w 0x133425581470abe 0xc4418c851306ae 0x112c4d28b8514ea 0x12041f48445089a) (w 0xe0c37184fd023a 0x1b6437383a90dca 0x1b7c20b81750426 0x3f400d86d50da2)) (q (w 0x3f600d839d0153 0x1b9400783c30db1 0x1332054c0a901fa 0x26941668311028e) (w 0x144c28e864f0812 0x2c1c39388af0a62 0x25bc36886df0d0a 0x1b5408e80a908ae))) (q (q (w 0x1b7427e8a4f0036 0x3ac31e83a10dce 0x227c2d986e3068a 0x2a423b846f067e) (w 0x61c08386d7086e 0x11bc19f81070dae 0x1ee207ec0a908ee 0xc22083c813008e)) (q (w 0xb3410582451542 0x1244113877482eb 0x188433783bf0a46 0x4cc2fe86070b86) (w 0x161c1b284b914e6 0x12cc5e585550b0a 0x84e10580bb059a 0x84c184c5571541))))) (q (q (q (q (w 0x1b7c109c2cd1796 0x115c00d86d50da2 0xc6607e86d90152 0x16d419fc1430bdd) (w 0x168418885130996 0x115c36a800f1522 0x6c07e80a90db2 0x132a1a2c3190962)) (q (w 0xbd42a88513067e 0x1b8c2da83cf092e 0x2a436c8457001e 0xd1418c84b101fa) (w 0x27941ca84e28633 0xd141618319067f 0xc6600d80fd0152 0x2fd41cd83950989))) (q (q (w 0x16d427e821b0ac2 0x6c05481990632 0x1b9c07e86d9001e 0x3f60dd80628153) (w 0x16ec31f85cf02a6 0x153a10dc0b90032 0x249c1d589d905ea 0x86c1e783590102)) (q (w 0xd6402285171282 0x2ec03c4081879e 0x1b6c28a86e680f3 0x27a4215421b8152) (w 0x115c21b84a3077a 0x1b5402a821b1032 0x15605486db0036 0x15436c89c30dcd)))) (q (q (q (w 0x2a436d801b0daa 0x54c2e640558dc6 0x9c1a089fe8153 0x181c31c89ed0002) (w 0x28ac1f4836d0c46 0xe8c4ff41538ab2 0x1541e1421b86c2 0x3c1ce86e48633)) (q (w 0x6c02a83190db2 0x1c7400580c6801f 0x1561d889b08037 0x9fc00284530c39) (w 0x1c0538b74818f 0xfbc4784319848a 0x9fc00287bd050a 0xd041278af28683))) (q (q (w 0xb7406343458a22 0xcdc54c40c785be 0xe0e25a873a86af 0x64400c804b09a9) (w 0x167c43686190aa6 0x267a025c2cd12de 0xd841ac8025008a 0xe564e087068323)) (q (w 0x2c3cb846104bd 0xcfc07c439d899e 0x1c1c00687088747 0xebe00687528753) (w 0x1c221d8c56f00a5 0x3a1e1c18f04ca 0x4f400741b5836a 0xfa612a8140827b)))))))) (q (q (q (q (q (q (q (w 0x11ea1f7cb3500a5 0x13b40718b130722 0x17bc25780f700f6 0x142c084869d00ca) (w 0x1d3c00984610b6a 0x10dc21980730eda 0xd4a1f7c05307de 0x250c39d43fb8f92)) (q (w 0x22bc28a87628813 0x1d3a11bc2370932 0x1a4007441d8afe 0x109621c8a1080d3) (w 0x11363858b1f0ec5 0x204a0d8c1b1001d 0x21c482412f825e 0x11ce0158bc488a7))) (q (q (w 0x1a3223bc7b9020e 0x1206347869d001a 0x1ac00a838f0079 0xc3a00ac10310fa) (w 0x17ac3038a8f157e 0x1145f48ac70c76 0x116422f892306b2 0x1544117854b03fa)) (q (w 0x262418241fd879e 0x99c203422f851a 0x454261852505f2 0x276431d895f0cda) (w 0xf5c18b8941176a 0x16cc1b94267848a 0xdce0358596861f 0x64a1c7c5051429)))) (q (q (q (w 0x2c4c641938a06 0x11662818996880f 0x25a059c5050165 0x2c610401d803a) (w 0x117e1668338812f 0x432250c50309e1 0x146c2a4410d824a 0x9fc3f48724824b)) (q (w 0xa9e153800e8987 0x3a11ec23d001d 0x13dc0074137826e 0x137e279800e89ab) (w 0x3a11dc23b001d 0x6740074197832e 0x1c6038800e833b 0x3a037c06f001d))) (q (q (w 0x19c007406d80da 0xa6e14d800e80cf 0x3a0b3c167001d 0x5ac007416982d2) (w 0x5c60b8800e82d7 0x3a0b7c16f001d 0x4fc007413b8276 0x6860d0800e827f)) (q (w 0x3a0b6c16d001d 0x6b400742418482 0x6ae0d5800e835b 0x3a0d9c1b3001d) (w 0x6040bd400f835e 0x5f60c0817c82f7 0x5220a6c1810299 0x60427f41498302))))) (q (q (q (q (w 0x13860c084fc835f 0x9da271c18109f5 0x4f426441818302 0xb42f68af284ef) (w 0x1b04137855d0492 0x72a093c1270fee 0x6420e5c25104ca 0x4a405580bd1432)) (q (w 0x1cbc5cb8835106e 0x2f64b68461062e 0x125c1d285d903f5 0xa6c14841298926) (w 0xbb43628bb88323 0x280420341fb950a 0xbb414a8a0f0ad6 0x16c42728a9a8493))) (q (q (w 0x139404b426f880e 0x9bc2b18a01085a 0x55a124c2ed0492 0x14ec04b41578aca) (w 0x1f4c16a43a585de 0x4ca0bbc177089e 0x170c06485fd0006 0x134416282cb0b8e)) (q (w 0xa240af826b04da 0xe1228287010a 0x4142b180430859 0x21c0be40c99192) (w 0x78629781e082bf 0x7a2136c4650825 0xcdc47544938486 0x139e58784ca89cb)))) (q (q (q (w 0x9ac278c02b0265 0x18541648247172a 0xb2c5d744f38bfe 0x1d8c4fc876a8597) (w 0x3960728bfc89ef 0xa9a0c8c16f0321 0x2c2be857909c6 0xbac549817c89f7)) (q (w 0x1ec4148828f09aa 0x322147c00b053e 0x34427784fd92ce 0x109c2b5828f0e16) (w 0x13fe3b6800b0eca 0x140e28d863b17f1 0x141623c83230829 0x15ac1fa82bb0ce5))) (q (q (w 0x156c4bc85b08577 0x56446a89450a5a 0x12c409f88608a17 0xca4458450f89be) (w 0x6d40bf81b08a2f 0xa443ee81b282ff 0x59c0e842918526 0x1c9417282570526)) (q (w 0x95e15380cc82cf 0x16c03888bb0d21 0x3340058765066e 0x19ca172c2a70ed6) (w 0x41406f80e1127e 0xe1457240e18202 0x149621f82788a47 0xb3420c84731011)))))) (q (q (q (q (q (w 0x2b4c062876f07fe 0x2c3b28525048a 0x154c418452585ca 0xa1c3de815909b2) (w 0x30c1a98159066e 0x17c0c644d995a6 0x15241aa84d88a93 0x1dac19b8159046a)) (q (w 0x1d9c39185250e86 0xd56005876505ca 0xb8c06644d98bba 0x1b8416d829302fa) (w 0x53c448818c85c7 0x8d417182eb0526 0x2c3a1835309b2 0xd54385829f0ed6))) (q (q (w 0x1c2c14f8a5905ca 0x2cfc56942e386aa 0x544249828685cb 0x622175c2310482) (w 0x47c09b822302a2 0xb7c17582d506ab 0x72c38581f70d6e 0x72e0fb86b704f6)) (q (w 0x93c4f1812f08d1 0x91434c810705ee 0x89c3b5412f85be 0x19cc03780cc844f) (w 0x5b63e5816d04b2 0x89c17b82db0526 0x462113c2cd0536 0x1dac2da854d016e)))) (q (q (q (w 0x2aec47c87650962 0x1d0c08f80610d22 0x20743b1800d0312 0xb6c0ff8207031a) (w 0x1c2c113822305ee 0x1c8c0e582cd025e 0xb8c3b6876f0ece 0xbc01682048233)) (q (w 0x72e1648ac2805b 0x53c0b784e50ec9 0x6841f4867283ff 0xd020d0c06900de) (w 0x1d9c55942278502 0xb344428b5b0232 0x1dbc3b5876311ee 0x2b8c273425985c6))) (q (q (w 0xb7438580b71576 0xb6c2da851304b2 0x1d0c47b86910dc2 0x1db43b5876f001a) (w 0x115c08f876305c6 0xf242c28b36816f 0x2dc5d2859d0562 0x3411a87670e46)) (q (w 0x1db43b782cd0ed6 0x1dd459d40b785c6 0x212c539859f12ca 0x2e5412c4281859a) (w 0x1c8c11a8281016e 0x2de3b7876b0232 0x2e545fd89a116ed 0x22f212cc3e10a3a))))) (q (q (q (q (w 0x1d940b7828189be 0x340928ad9065e 0x1514171876d0ede 0x187c31b82590ed6) (w 0x2e54385855b0a3a 0x1d9c5fd8a7707c2 0x4963b7876b0232 0x12dc2a285530b39)) (q (w 0x1d940ff833711f2 0x6d40d584df029e 0x8843b7870b0536 0x1dac11c869100e2) (w 0xbfc0838022836b 0x106401581330bfa 0x13cc30581b5048a 0x4643b3872303aa))) (q (q (w 0x49408f876f059a 0x17ba011c763016e 0x1064015815b03a6 0x2dc09285b50ece) (w 0x1dbc0118b770ec6 0xa6c131412585c6 0x2ddc16d81250e16 0x16d43b780b70046)) (q (w 0x3cc118402385c6 0x6b205bc13d0482 0x84410b81ab0342 0x2dc17381d10b56) (w 0x119422782a104a6 0x16d435b813d0482 0x2de3b1802305c6 0x17ba092c0cb0139)))) (q (q (q (w 0x7a2099c2e30b6a 0xbec16182db038e 0x2aca0d6c235110a 0x244c17b41b5858e) (w 0x4643b38565036a 0x50c0d681d3046a 0x2dc3b188f70266 0x1dbc3b585b50046)) (q (w 0x9ec0f440b785c6 0x4cc0e08143016e 0x8e35b87630046 0x90443c8123074d) (w 0x47c188845704da 0x202c27b85a10b0a 0x12cc3b3872311be 0x2de3b5851517b6))) (q (q (w 0x14444bd8b2b12e9 0x93c2a682b1071e 0xb3c17882f50c3a 0x1d0a099c51517b6) (w 0x1dbc011800d016e 0xaca05bc2e30eda 0x2aa40fc8839068a 0xbc55280b71466)) (q (w 0x202c27b85570aaa 0x4643b3872311be 0x14545ed800d0966 0x1db43b7876b0046) (w 0x23ec17d402f85c6 0x9042b28235032a 0x1cc205bc23103d2 0x119c5d4831b0a02))))))) (q (q (q (q (q (q (w 0x47c47189210712 0x4cc30c8651016e 0xb0c16682cf081a 0x4643b38723005e) (w 0x14545ed800d0b6a 0x1db43b7876b0046 0x2de2ee802f85c6 0x1efc3b2816f0f8d)) (q (w 0xa6c1c485850bd6 0x281c53988631072 0x1d9c39180b71466 0x8c28a8bdb0232) (w 0xbc385876f0ed6 0xbe03389d48047 0x12fa05bc2910361 0x204208cc521025a))) (q (q (w 0x8cc5aa413382b2 0x4ec428419580c2 0x163c00f853b03a2 0x4c2d687d70b5e) (w 0xc9c48c41ad8962 0x7a0a2c529028a 0x57a0e3c10f0fae 0x1bc339415f8116)) (q (w 0x1c32108c06903ff 0x1c541ca89c30426 0xa0a129c7070e32 0x94e12982598536) (w 0x105c02480090c4a 0x12412c870a8093 0x84c3aa40498c4a 0x84e0068461037e)))) (q (q (q (w 0x96c5e7800904a5 0x966011875284a7 0x126312804904a6 0x1c3409e84af05b1) (w 0x4c38387151386 0x12403982410c4a 0x12602482990e16 0x100429382c50fd9)) (q (w 0x14bc0f08179095a 0x111442f89df13b2 0x141e78a0b092e 0x9144f18bb504fe) (w 0xc269884e82f3 0xbd41788aa71026 0x78612289e3079e 0x94e06482db0005))) (q (q (w 0x144f1817904ce 0x1df420b824504fe 0x41c12e82f882f3 0x32416d82cb1026) (w 0x1df40bc87810162 0x1e45b8809282f3 0x278c00184ad062e 0x56a049c085048a)) (q (w 0x6fc20c8a4d0056 0x1df40bc8bfb01ce 0x97616d808482f3 0x1e140f080c90fda) (w 0x5e43be84170f2a 0x6fc230817482f3 0x1df420b817902eb 0x78616d80c882f3))))) (q (q (q (q (w 0x1d445fd841908ee 0x24a0bcc04902f2 0x105c06482db020e 0x5e43a187650ece) (w 0x84c12d41798092 0x84e3be827f000a 0x27dc33584c105f9 0x192c08482390376)) (q (w 0x1d0419e89e3079e 0x1df410987470e9a 0x964122827f000a 0x13e2024c04902f2) (w 0x5e60d581b3027a 0x12bc09bc13705b1 0x16d412080130bde 0x1c406641ab8ade))) (q (q (w 0x6aa109c68d0367 0x24642d440498092 0x16b42c18bca8357 0x16b2131c2db05e2) (w 0x1184094426794c2 0x6cc3494129859a 0x2a4416183a284db 0x2602141c31113ca)) (q (w 0xa46122846b088e 0x352149c3130325 0x84421b87190536 0xb16024825b01d6) (w 0x34259878f04a5 0x24a129c24513c6 0x12b417080c905b6 0x34129860f0ef6)))) (q (q (q (w 0x1e14162825b048a 0x94e10880ce8127 0x269a162c0eb086e 0x2f22165c29b104e) (w 0x7742a9852f05c2 0x2e4001815b1066 0x2fec20c89e30236 0xa5c16583a9048a)) (q (w 0x2f3c162875d060e 0x12400682cd0336 0x146c3dd40038126 0x9040c7404b8096) (w 0x63e00180728127 0x10dc59a81ff01ad 0xc0eec0eb0482 0x22400f41ff8092))) (q (q (w 0x22604f80a100fa 0x27e1ed83d9003d 0x14bc1e640898112 0x1c9c17b851d040e) (w 0x1d52103c23913ee 0x1d7418389510126 0xc006818f03fe 0x63e16280488007)) (q (w 0x279c5728af71791 0x219c1b582070c96 0x2024097802b0236 0x1c1c12285110fda) (w 0x1d2424387510596 0x1d1c3a083370e36 0xb343a841ff8e9a 0x147454641ff83fe)))))) (q (q (q (q (q (w 0x81e1e989f706ee 0x219c2ce8ae516a5 0x192c1e483f30a86 0x1d2445c852f040e) (w 0x23e214bc3370e36 0x1c42a38179029e 0x88411c868d0c96 0x1c1c120829705ee)) (q (w 0x1d34243856f0532 0x1240ff87510e8e 0x5e6001818f0e82 0x145429885e903b5) (w 0xcdc56d87bf095a 0x4f4120823083b7 0xb1c16181db0e8a 0x1d040ff875102f2))) (q (q (w 0x1c6c3a3874d031e 0xe02480030e92 0x126120813705a9 0x248c01380250409) (w 0x15dc3864025805a 0x64c22f402d837e 0x2aec00f41378396 0x122c5504179947a)) (q (w 0x147c539418f81ce 0x1f404682c08397 0x8620edc0a30142 0xac12281a9031e) (w 0x15420c7c41917f6 0x7fe5c282b107ca 0xa5e42683110719 0x20604081fd1031)))) (q (q (q (w 0x1c3441e80791246 0x1438887150e16 0x7d41c983dc80f3 0x7d603d80a30d7a) (w 0x11405c87330109 0xc5c42781351246 0x2ca022c417004a 0x11209ac77505ba)) (q (w 0xf3c02241fd87ae 0x183c20b81750ef6 0x201c0e981750f2a 0x137c3078417074a) (w 0xb2e420876e808b 0x189402287630ed6 0x2041b0404589be 0x9601283cf062e))) (q (q (w 0x1426f804500f1 0xb60168718808b 0xb0c0fa40798e16 0x21434f87ed00e2) (w 0x201c16d813b0556 0xe942b785b5035a 0x65c06640818aee 0x2a9c29684e900ae)) (q (w 0x20411080030962 0x12c45fb8079082e 0x15e0018013008a 0x11402b85770f29) (w 0x7f202bc0030026 0x1dec040c3cf048a 0x21620b860f02ea 0x183c04281750f29))))) (q (q (q (q (w 0x1e420b800500ae 0x15e0018013008a 0x1dbc0d6825d0831 0x15bc2588bf70b6a) (w 0xb2c3b14085882e 0x1e402b876b010a 0x1160018013008a 0xc26f857704b5)) (q (w 0x943aa4057808a 0x15c307800d0eba 0x11412c83a9000a 0x5bc14d87c6804b) (w 0x9202bc003008b 0x2ce2012c003008a 0x4c1124079820e 0x1e2042c0250006))) (q (q (w 0xf8c0e9807982b6 0x115c21784cd13ca 0x47c0cd82970172 0x96c5fd82cd0832) (w 0x1400184b309be 0xea4122800d0eb2 0x210412d4107810a 0x1d7408381758eaa)) (q (w 0x352042c00d010a 0xa6c0d340d58422 0xc0b78107886e 0x2da012c025010a) (w 0x137c05688f30536 0xc0cbc16f0962 0x214012875d02ea 0x2160398025801a)))) (q (q (q (w 0x5d638582bf0e19 0x8c20c8c2510321 0x131c26483971486 0x66e25884df027a) (w 0xc120819102ea 0x1e920bac085004a 0x131c26485130622 0x18a0c8c4b1027a)) (q (w 0x146439381310d62 0x213c5f483350756 0xc5c10d83c1004e 0x20dc3978ae702a6) (w 0x8f40514063862e 0x137c0c8413180f6 0x904057826c8323 0x54a057c4611142))) (q (q (w 0x25b441b83170152 0x1420b80af0eee 0x6442308a5504fe 0x11840128003099e) (w 0x13b2054c08502ea 0x27dc29586910382 0x9dc289839708ae 0x137c09e84c70322)) (q (w 0x9400180130962 0x2be054876b010a 0x2bc3b1824103d9 0x2a43b58085004a) (w 0x1d52054c25b010b 0x34307875d00c6 0x133c14c80050322 0x9400180a908c2))))))))) (q (q (q (q (q (q (q (q (w 0x18e04283af010a 0x53c14382db0615 0x3c12185650ad6 0x7c4195803503d2) (w 0x13241cb852b03ce 0x12c426f813d098e 0x940ee400f8006 0x115c599406380c6)) (q (w 0x13241cb852b0322 0x12c426f813d098e 0x21612d80250006 0x1d5401287d903d9) (w 0x18c12d875d010a 0x18e3a88025801a 0xaac0dd813504e9 0x8f429b40858472))) (q (q (w 0x11dc17f85d68153 0xc64057c02b017e 0xe9440381d3026b 0x1d2400184cf0026) (w 0x58c3838bfb0832 0x94031856f0b6a 0x4c17385f080c7 0xb740ec80b282a7)) (q (w 0x210c13a84950eea 0x42411c83d50556 0x63c096813482eb 0x1c1c5fd87ed025b) (w 0x1d0412d82cd00ae 0x1d2400184cf00c6 0x1062031c0250e86 0x2da096cbfb025a)))) (q (q (q (w 0x137c45e80ad00a2 0x84a05bc16f0962 0x1d4405b87450e52 0x1d34031829b020e) (w 0x2de001816f004a 0xaca031c2c500c5 0x7e45d6855501b6 0xb3428a883911be)) (q (w 0x74c4f283e281b7 0x1d2421781a9099a 0x46c22b8745023e 0x4bc3a684190056) (w 0x1c6c3a08749059a 0x137c122875114ee 0xb3409780db0e8a 0x1d3438d8749099e))) (q (q (w 0xc03187410ea2 0x18e01280b70e0e 0x12205bc4df0359 0x18c0018013074a) (w 0x22c11d821e81b7 0x41e29d816b05de 0x90421b8a0d01e1 0x1d143a687290d1a)) (q (w 0x15c3838751001e 0x94001806301b6 0x23c0ce821e801f 0x162c4d184e9089e) (w 0x12429d816b05de 0xe5c52140258482 0xc009802480af 0x1c52007c00f00c6))))) (q (q (q (q (w 0x58c0164025934e 0xb62b785b509c2 0x1b843ab862f1341 0x343ae4063801a) (w 0x154c2c3806301b7 0xd942cf81210a12 0xb412d8461059a 0x58c1d7402d801e)) (q (w 0x15bc2da802d0e16 0xcbc55585ac805b 0x18e5a88a9905b6 0xb3437082631109) (w 0x16d401680630f0a 0x12a08dc00f0ade 0x26ec15e89e312de 0x1d5c23082cd135a))) (q (q (w 0x914006811b04b6 0xb45e9827f000a 0xa4c426404b801e 0xb344d682bd05ba) (w 0x75c4f18b5108c2 0x91402587810f2a 0x12e007802d17a6 0x46e11a889116a9)) (q (w 0x60402587650ed6 0x3c2b7802d04fe 0x283c0af8896805b 0x12e4d386c5020a) (w 0x10ac2b1832f0a15 0x2e4010415f884e 0x12e176804a8043 0x5f20b1c00f0e32)))) (q (q (q (w 0x2f742d88295042e 0x58c0f086e082df 0x58e00784fd001e 0x57c50085630049) (w 0xb40078163086e 0xb6c3708784804b 0x28042b1856b02de 0x60406841639536)) (q (w 0x15bc0b18191886e 0xb400780250f02 0x2d7c10a817c804b 0xb64d38a0f020a) (w 0x96c370800f05b6 0x3c012800d0eba 0x96a0b1c0250752 0x9c0908a6d0832))) (q (q (w 0x19f45aa8a690082 0x8d40b1824502b2 0xc1c3ae871f0eb2 0x96007800d004a) (w 0x16d409482630dc1 0x1c6438580090ade 0x624101838e82c7 0x3a0cecaa70eea)) (q (w 0x924012416382c6 0x64369416382c6 0x7240c28204834f 0x127416d805d1026) (w 0x1dec29684b1012e 0x9404083cf154e 0x8d45e98009082e 0x2063b7800f02c6)))))) (q (q (q (q (q (w 0x1b8405c80bb018d 0x9140408419135a 0x3c0b1823517a6 0xb242c38bca8103) (w 0x4a42da826282c7 0x4a640980090ade 0x4a20d6c0810f29 0x14cc0b18aa11746)) (q (w 0x841e58715048a 0x1e1c39a800f0ade 0x2043b581ad08c2 0x20613782948043) (w 0x28042b1856b05da 0x84012856f0322 0x6f442e4021801e 0x6042b78a968253))) (q (q (w 0xb6c2c188fe82c7 0x8d416686e10b3e 0x843a9825b08c2 0x76a0d6c00f001a) (w 0x1c9c1de848106e2 0x19ca0dec56f0e06 0x16e42b28145173e 0x3e40f181bd0a5a)) (q (w 0x28f40e282c10106 0x23c2fd810101be 0x41422487550962 0x6b4009802505da) (w 0x96010800f001a 0x9455d85750901 0xbb422487550ade 0x960078021001a)))) (q (q (q (w 0x2e8c30c8129034d 0x2d6c34c82dd05be 0xea43f680b90176 0x1c7c12d82cd004a) (w 0x8400682350eb2 0x8601080db001e 0x12ec339402580e6 0x66423d80150722)) (q (w 0x3dc27680c901f6 0x4c34482a900f6 0x131430b8770802b 0x16a42168561065e) (w 0x2e9429685130f66 0x8d44e183cf154e 0x66625081fe8253 0x29a45aa8531004e))) (q (q (w 0x4ce5d882350266 0x5427082830251 0x1abc08484af0bde 0x16d444d829904c6) (w 0x3c01080250ade 0x4a644d8024802b 0x47c23d839b0355 0x674276870d0a5a)) (q (w 0x67c1e7822d154e 0x3dc1d280e31386 0x4244b786890506 0x118400982350532) (w 0x104182419d899e 0x26240d3c18d051a 0x146c24281510896 0x2e9424883ad071e))))) (q (q (q (q (w 0x8d400484610e06 0x6ae1318bb1079e 0x11844ab841712de 0x842b785b5033a) (w 0x542678025001e 0xb1c0cc40158252 0x8d444280b1059e 0x21e416381328253)) (q (w 0x27bc22e829c8267 0xb7c2f784a103a6 0x4cc16d82f105ba 0x29a45aa80270252) (w 0x8d414c870b02b2 0x1d9c391856f0b6a 0x6762b783ca8333 0x7a20d6c12914d1))) (q (q (w 0x6643b241bd920e 0x54012800f0042 0x20a421187628333 0x101c28a853b0aca) (w 0xb1c16d81ff012e 0x221417d82c3059e 0x1d9c39180130162 0x7260078021046a)) (q (w 0x21e414381510369 0x90c2b2840705b6 0xd5432241d78ece 0x42c0f484570bea) (w 0x74c3b3827b09da 0x74c11b81d70d22 0x16d40e483a50bde 0x9401080130ade)))) (q (q (q (w 0x540ce870b0332 0x240c00f4015801e 0x1a22012c5630b1a 0xcbc18680cf108a) (w 0x3ac0098a9b1402 0x8400a84370532 0x1a5419788448333 0x109c215830d019e)) (q (w 0x4c007819902be 0x66600a80eb086e 0xcc0f4858b04f5 0x109c06785630ad6) (w 0x3ac21b8b350ce6 0x8400981990393 0x3cc2114015802a 0x10ac2b1816e8333))) (q (q (w 0x845b3416f884e 0xcec11741d7802a 0x77c54c82db0c92 0x1e540ac876b0192) (w 0x7662b785b50f02 0x3dc276840308a1 0x19ac3bb869b0962 0x1e5423080bd0506)) (q (w 0x4c1d287c103a2 0x7643b587870e6a 0x84007801503ae 0x75e0108298817b) (w 0x7663c0843702bd 0x1c540ec80130391 0x8400a80bd03ae 0xa643844015801e))))))) (q (q (q (q (q (q (w 0x2f600a8021001a 0xbc416f84a10b41 0x1184094813312de 0x29a411a8b55004e) (w 0x1d6438f802104b6 0x2f400680150ea6 0x3400a8757001e 0x25bc00681aa8253)) (q (w 0x96c2da889b08c2 0x133c3ac80210ade 0x5405e87530252 0x6b2094c00f001a) (w 0x8d45348b55004e 0x6ae5f187128267 0x6b612683eb0abd 0x19040d681ab018d))) (q (q (w 0x14542cc85950266 0x103416782c703fe 0x1c7c05882fd05f6 0x2f400682350eb2) (w 0x54010825b001e 0x188c1e0822c8163 0x126408585f50c2a 0x207c16e82df0eaa)) (q (w 0x1d6438f88791376 0x622063c11d001a 0x544300818d16b2 0x2e1415881ff0c7e) (w 0x15c40d388168267 0x4740ff813302a2 0x5441a885f4823b 0x6ac24c81b50216)))) (q (q (q (w 0x47428a85990eaa 0x31c17882cf058e 0x8d400687590e3e 0x121c010825b0162) (w 0x3c00a8129017a 0x1d4400ac01501b6 0x540ce87068043 0xb6c040816e8163)) (q (w 0x158c2b587510dc2 0x1d3421b82991402 0x5400787070162 0x1904055855e8103) (w 0x16b430f80bf0b06 0xb7416f8be30bbe 0x1064031811505b6 0x28cc1228b5b0dc2))) (q (q (w 0x15940cc4063846a 0x1d1405ec5a90163 0xf3c55389b30a5a 0x1d24031874d0bde) (w 0x543a68081046a 0x15bc01085b5001e 0x642031c0150e86 0x3c031827f0ade)) (q (w 0x7243a340c78102 0x18c21b801302be 0x3c00a8081018e 0x2063618aa680c7) (w 0x1d342b785b5046a 0x1c1c176800f0e86 0x15bc0b140c7802a 0x31c13f8063001e))))) (q (q (q (q (w 0xe2c5a140c78532 0xf3c5b28b57174a 0x2d5457580270b7e 0x8d40ac851114d2) (w 0x12c4535849c804f 0x26cc3a3852d0e8a 0xf3c1ab8aa70886 0x1c1c2b785b50e82)) (q (w 0x1d340108235018e 0x18c00a8743001e 0x36e07180f6818f 0x14a43398173073d) (w 0x5e407780870936 0x1a3403d80391576 0x4c04784990bf6 0x28f400a80630e9a))) (q (q (w 0x12c408080df020a 0xe600780c7005a 0x1a340a280870ce5 0x126440385ad038e) (w 0xb4258808f0072 0x4c080810501be 0x1b8416d8a330e8a 0x8400a874d00c6)) (q (w 0xe600a8707001e 0xb4c2ec877515c9 0x454086865915ee 0x1b845fd812f05ba) (w 0xe412289ad059a 0x84243871b0e92 0x1d340318741018e 0x1d3411a800f002a)))) (q (q (q (w 0xa6401cc00f002a 0x14741d580b281ef 0x27dc3938207032a 0x3dc383874905ba) (w 0x54007874d0042 0x1684291841e821b 0x15542c28ba50562 0x8d416788310a3a)) (q (w 0x4a623688e8823b 0x1d240948ba31619 0xbdc12782c70e36 0x3dc383810d1762) (w 0x18c3a08021046a 0x43600a800f0e9a 0x19ca094c2851775 0x2340e2412f9286))) (q (q (w 0xb0c09787c310a6 0x7406d888501de 0x121c3a680130216 0x1d2417f85f30d1a) (w 0xb6c08680c7001e 0x5407b87070072 0x4a41c2863e8073 0x16145d282b10b42)) (q (w 0xb3c418851d023a 0x8d424387490072 0x31c01080f70e0e 0x1c6c3a680630e82) (w 0x17da01cc00f002a 0x6d40858151177a 0xe45d882fb05ee 0x8d407b8707021a)))))) (q (q (q (q (q (w 0x84243871b0e92 0x1d340318741018e 0x1682007c00f002a 0x562308a9117ae) (w 0x26b2010c0650ce5 0xb244ad4039848a 0x31e06f867280c7 0xf12077c22b1391)) (q (w 0x4a4275863b08fe 0xb1c16f81150c32 0x8cc26e874b06f6 0x2fea077c10901de) (w 0x28fc00740f788ee 0xb6c17980808217 0x3de07b84188103 0x19e033806d0ce5))) (q (q (w 0x1b4a036c63516e5 0x4d420c410d89a2 0x178431b411d97f6 0x40406f82108253) (w 0x35621280d4825f 0x51621c8133854e 0x1dc03d82e701c1 0x2a7c20741518026)) (q (w 0x115c0b1c3f1082e 0x5be3cb84610e9e 0x131a0c4c6bb0ef1 0x58c3a7419189be) (w 0x280c21c80d482c7 0x105c58a813281ab 0x5bc06a846102de 0x6760af839481ab)))) (q (q (q (w 0x2c54218825f083a 0x115c20b846102c6 0x2874339416381aa 0xbbc06441a7963a) (w 0x6b621c895c8357 0x5bc00581630f09 0x71e2bf8706836b 0x72622b84310ea1)) (q (w 0x2c27183030e19 0x5bc0b181c883af 0x1a7c33480ce8393 0x100421c8425125a) (w 0x15ac21341d996c6 0x6740edc439051e 0x7641ff877b0872 0x5bc0b180d50392))) (q (q (w 0x13fc22640d5836a 0x4cc21c82cd035a 0x4ce06a837d0872 0x2c54d88ad069d) (w 0x4ce0998457086a 0x1af404480770ce5 0x1f400f407780ce 0x19c32f80770146)) (q (w 0x109c2b581fa80cf 0x1dc112811680ef 0x2a6c2518a4b0cbe 0x115c03bc013086e) (w 0x22606a81330eda 0x3563ca84610e99 0x45e3c284610e8d 0x9ea099c01303a1))))) (q (q (q (q (w 0x4c40341638026 0x67600981ee82df 0xb620d6c01305a9 0x4c2fd41b58026) (w 0x7460098c028393 0x304a0ecc01305cd 0x4c18641dd8026 0x46009801083bf)) (q (w 0x13b20f0c0130e6d 0x4c07041e78026 0x126009804881c3 0x59a0bbc01302ed) (w 0x4c06d41678026 0xe44574871c8027 0x36e04d80a30086 0x37c216804301fd))) (q (q (w 0x3ec0ce41ef87f2 0x8f435e80db0136 0x844155869d02a2 0x32416d81d903de) (w 0x1c5a04dc76d0f26 0x32416d82ed16a2 0x26e04d80c98f06 0x36e21383f903bd)) (q (w 0x3ee58e8a1d0e75 0x8420f7c437019d 0x2a6c0f780431132 0x2c22021c0c90136) (w 0xa043bc409b82e2 0x3261a481711386 0xf741b383910705 0x8f40a881310d7a)))) (q (q (q (w 0x1fac0ad82688263 0x5c612282cd0556 0x5c434e80710261 0x1c5c0e9820b0176) (w 0x2241d283cb02de 0x1e5c06485b50f16 0x1db43c984330e9e 0x1bc06740c98086)) (q (w 0x32602180c901e2 0xfe4216832f06bd 0x60406680fb00b6 0x1c5a07dc3cf04fe) (w 0x19ac34e80fb0796 0x324044876d0f26 0x2a6c1a186568193 0x10e064804300ee))) (q (q (w 0x36c34a4077828a 0x1d943c282cd09ba 0x326005843902be 0x19ac02580db0d11) (w 0x12e00584390192 0x1c2c51981db0ec5 0x12e064804b0ede 0x99c16d86e10271)) (q (w 0x12e21c804b0b66 0x29fa064c15f0f01 0x10e400581db09c6 0x10e400580c881b7) (w 0x22402580db0e2a 0xf8a021c0770086 0xca42658983006e 0x295a01bc673085e)))))))) (q (q (q (q (q (q (w 0x14a41cf404b887a 0x12c40c840778106 0xdc4ee871c8107 0xde23a84b10096) (w 0x88411c80670d39 0x158404740678f26 0x84406640898b16 0x36e18088868193)) (q (w 0x3ee25a88530811 0x4140808a4f08a5 0x5c62b282ae828b 0x64614d8b9d0191) (w 0x1f1a0edc06b135d 0x6220b6c29b02da 0x11c438e84130646 0x125c1ce818988aa))) (q (q (w 0xda420385390ac6 0x1e4c1e785af0a5a 0xdbc3cb84870b6a 0xc9433941ef8f2e) (w 0x1c7420384b51582 0x21c0468aa308e2 0x16d42d78455020a 0x21c2218144810f)) (q (w 0x4c2043c043090e 0x76403d823d005e 0x42434e8071010e 0x372017c48703de) (w 0x8b4281407b8a02 0xf3c23e847f174a 0x83a043c2cd046a 0x1e5c24385b50102)))) (q (q (q (w 0x7bc3c9802f0e2e 0x158c0c4844281bb 0x16bc2d681450a5a 0x42434e82ed1576) (w 0x16d416680dd110a 0x1e4c1e7802f0f2e 0x94a017c4870086 0x11d421e80dd896a)) (q (w 0xbc0c4c76d0263 0x29bc05b854083df 0x19c5bb82db0b5e 0x12d4257819d01c6) (w 0x10c3af8353094e 0xbc3b681ef0e9e 0x7c640f8778816f 0xd4c1668793016e))) (q (q (w 0x7bc3a780430ebe 0x1ee40628468816f 0x7d61a982cd048a 0x19c2e281d317f1) (w 0x302c44185e50266 0x43c29f83b90f06 0x2ec0fa82db0b5e 0x11bc43688370172)) (q (w 0xf9c05b8457038a 0x1e2c017876d0e72 0x10c3af8353059a 0x2de0f7874f0e2e) (w 0x674071806716ed 0x1db405b849b096a 0x10c3af8353005e 0x2162033c1ef0e9e))))) (q (q (q (q (w 0x1fc0e9803d02ba 0x28ec3398133027e 0xb7c16d83a10122 0x1dc070403d85ba) (w 0x6420c4077856e 0x1cec0e9803f0c32 0x1dc4f2817307c6 0x28f4082803d0e3a)) (q (w 0x12d410883e70f82 0xb6c21782dd05be 0x1e2c39c849f00ce 0x1c5c3a7875f06a6) (w 0xbc3b680b70936 0xd4a01ec04303de 0x7c43c9403f8832 0x10c3af8353059a))) (q (q (w 0x19c01e80dc80cf 0x33a03bc1ef0e9e 0x2e40fa82db025e 0xf403b845710da) (w 0xd4c16680670966 0x1d7c39c81ef0e9e 0xf60b680430e2e 0x1272033c1c5129d)) (q (w 0x22404a40778a72 0x2e1c3b6404d809a 0x25601e8181005e 0x2e42e2814b17f1) (w 0x2f6416682b5007e 0x2543a783e706a6 0x1e2c39c8793046a 0x1c5c021803d0ebe)))) (q (q (q (w 0xde401b89a6807f 0x1e5c5198779054a 0x1d3c21e84750f6e 0xfc01e802f0eda) (w 0x2a0450740378f26 0x258c2dc409580c2 0x8d434e83d3012a 0x78c051409585da)) (q (w 0x197c0ed815101f6 0x40406f8a3d012a 0x126c087409585da 0xb43c98095038a) (w 0x134067409585da 0xf4c03b82ed020a 0x2540a2869d00c2 0x41425880890392))) (q (q (w 0x1de411a82ed005a 0xfc017876d1466 0x1d7c01b83530f26 0x103a016c03d0086) (w 0xbe21e82a503be 0x1b8201bc2a713e5 0x280c52c403d9846 0x2fac086403f805a)) (q (w 0x17c2988af30b8a 0x3145aa80c3154e 0x1c62026c009046a 0x1e1421f867d12ba) (w 0x296c38c40778016 0x1e141a98077009a 0xfc12c878f0016 0x1d44021802d0762)))))) (q (q (q (q (w 0x10c01683b106a6 0x1de15380d0807f 0x29fc15d886f09c5 0xfc3ca40958016) (w 0x1da01fc02d0272 0xcdc5c440a3887e 0x2ee28d8a72816f 0x2da062c43f0059)) (q (w 0x2e2205bc3cf145e 0xf3c05b848b0176 0xb205bc009066e 0x13456940a38146) (w 0x146c5d2404d848a 0x28cc19b83cf1712 0x2574043870e8177 0x60a043c00b0012))) (q (q (w 0x1c3c1078ba505ba 0xe840438b9314b6 0xde41e78505003e 0x28cc004800b0ee2) (w 0x19cc5e08688810f 0x2994207886f012a 0x2ec0dd81cd08ae 0x28cc004804d03ae)) (q (w 0x14c0628bcf010e 0x964051802d007e 0x1da043c3ff0086 0x21c01683ff162e) (w 0x293c06380fe80ef 0x28a457e8bc1011a 0x33c282805b003e 0x1c5204acb790eee)))) (q (q (w 0x1e0403b809512ba 0x10c12c80530016 0xb40438b1706f2 0x233c0a4407787fe) (w 0x21bc2528573098e 0x10ec23a840f0ace 0x21c2d984fa810f 0x11d421d8b87085e)) (q (w 0x1de03b802d0146 0x21e3b281cf0e8d 0x21c3b884d50aed 0x1dc016800b0e8e) (w 0x10c0298259007e 0x10f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,126458065264680),(2,1491011),(4,67),(5,2040039),(6,8120885333),(7,1736825),(8,120957957144628),(9,14698029108),(10,901258131664140883093967306796),(11,11745312913),(12,14647097636781151133702),(13,981897982155620454),(14,9866190900),(15,14631420108),(16,80274080735364),(17,15033172055),(18,1130530514560278732),(19,279806489213181905981539803177),(22,16643981365),(23,123709823819921),(24,44531186570352089894799742739761135621),(27,16711950376),(28,562980193548214313),(30,77378964126672927699935273),(31,8322482229),(33,14429388853),(34,15503646760),(36,11677368360),(37,125909182619853),(38,2292174759634386173810669672374313),(41,14362280022),(42,1044962122311278799),(43,15906414781),(49,68725651234869),(51,9150598483738411507832),(52,9195020328),(54,14942313105852331556934),(55,9195003944),(56,9731907624),(57,1015860),(58,117111747215505),(59,14295171125),(60,1182075619436239447877977903349492772235264004),(61,8052379082234613485014668005416964),(64,1152983633523892257),(65,1062976521021718568),(66,4169423581150355750929),(67,1008872294074196008),(68,127007955738767),(71,1040455773099253903),(73,1031441968183803944),(75,130857387688126),(76,1026900438627156068),(77,8523413689378179964968),(79,123709689569425),(84,932340240353394728),(86,8560329705974331129990),(87,262468677800093088571323490322),(88,138004078633012),(89,33551454981412405790564396),(90,68727664648261),(91,20771479608898945011021302474545463349),(94,1153052361859899444),(100,12349227048),(105,1026939476592181432),(106,116555749531741),(109,262471096943157547919411920902),(114,14094393491),(115,68723033874464),(116,15101288661),(117,15101255827),(118,508960090381541455),(119,309517049934625056152720056337),(120,127008090284164),(121,12684992564),(123,562996137070878773),(126,79792683186276180993032196),(129,95118829854772),(131,127005338247208),(133,1761401),(136,2251609940427082846475225064292398),(137,16711868600),(138,1819512527802261548),(139,1035944469373657181),(140,563005485335617581),(141,828724460755804201),(142,309517050119078980043485315112),(146,8006823778426995982476),(147,3726634162240425992233),(148,2662677),(150,2535563674575974763994379394129960),(152,15101239336),(153,12483674284),(154,2150187983144562874984780968271893),(155,309518863433985395795408814100),(157,125905692565544),(158,125905154768936),(160,101167016476724),(161,125905692565556),(163,125905155432500),(166,1026915284114505769),(168,1187981),(169,1425580),(170,7969952775289411379241),(171,138000320208948),(173,262473513798528459466831339524),(175,972895723924676649),(176,262460819745340580137078677510),(177,12685000756),(178,1117011467058683957),(179,101167352086568),(180,96218475716648),(181,127005338427432),(182,1499176),(183,17181294764),(184,13893091507),(185,1031444175261311109),(186,508962839495893009),(187,932346288942391348),(188,13691764881),(189,1035927981531652137),(190,1035923583015108649),(191,574473698252265853157117050920),(192,1116994424627699753),(195,127008694264015),(196,1117009813630091304),(199,2535563673971511854187064806776872),(200,14295687208),(201,33853944789819433645621292),(202,56628540153873),(203,1040457422366761000),(204,125906028175412),(205,1040457420352421928),(207,563012082338611285),(208,1049439877441421352),(209,14698586300),(210,60480052510807),(211,12349227153),(212,2150183032292170018338127661539349),(213,15436800175),(214,11678351412),(215,136355080077353),(216,8560118003803140194344),(217,12349218856),(218,101166748041268),(219,14905446623357744545814),(220,110016861775403971802210345),(221,6510329873),(222,990895284060987444),(223,563005485268770869),(225,7969952775290217078844),(226,15101305038),(227,136903425425462),(229,563005484933161013),(230,62128917299292),(231,563005485268787285),(232,127008090284179),(236,1564844),(237,1116972981668618360),(238,9261337509272361509036),(239,118761416966289),(240,990910679572594820),(242,2535581006945635091411239793139729),(243,120957957185588),(244,103366039732276),(246,6788964831207721967668),(249,8449626707038510841989),(256,43985162919943),(259,309519165886837266481225850897),(260,123709555384528),(261,68725651185684),(262,1026939476591665284),(263,562984041973194793),(264,9799016488),(268,28412966872745219692077060),(270,981903480318443653),(275,262474421378372920821372215300),(276,12282265652),(278,563012081197359145),(280,103366442385460),(287,563003285842878544),(288,12415565864),(293,4501284810151336271898),(295,47832917008403),(296,12282388532),(297,14496710696),(298,12013690932),(299,16711221288),(300,15034138720),(301,14363033724),(303,116556286443604),(304,2150183033198864486649485104529412),(306,12416639028),(312,103916265431092),(313,101167016550452),(316,16711876660),(318,136904768684084),(325,563017027187785773),(328,20605184112748541431718848791532986421),(332,1499188),(336,124806919127092),(337,8781690626611434561671),(338,123709555384467),(339,16711622696),(340,14429610036),(342,67625804152854),(346,47834259185671),(348,995412622080188469),(350,563009333559468085),(351,6788964824610383765556),(354,15101255720),(363,103366442246196),(370,463918594066292758),(384,32039855016569794759639046),(387,1035945576267456614),(388,563017579560869933),(391,16711950555),(396,262474117966281354402810994707),(398,20771479608898339994623588610886451244),(399,1013430876934545478),(400,11953940565910712549380),(406,490925348289355796),(412,563009331076177940),(414,508963389251969103),(415,1008927826794553532),(421,9445849989300305723444),(422,8707894651364685422644),(425,8322211925),(429,14295392308),(434,563000534983155748),(437,6241755206),(438,15053020595190753755202),(440,963850594338021462),(441,107763146563717),(442,127008827736164),(443,97927603583770077453484102),(446,16711123040),(447,138003206545604),(466,15503982767),(472,16711860310),(473,136904768675892),(475,1044961022799356058),(481,1031441968183820340),(491,55528894382125),(497,120957822926901),(500,101166076813364),(503,1116966932676526132),(509,53332153114692),(510,8707894651364148551732),(513,8449626711987856973876),(514,15101239492),(515,137454457454782),(518,1842040974185308206),(520,8449455563652983562292),(524,68723168157716),(525,53332153114644),(528,1010191112391524742975638306882),(532,1040450275608510599),(551,138001058660404),(554,1794261),(556,277331515718263861816842534956),(562,116010826104884),(566,37936372719621),(568,14832804046),(569,378322711207911430),(576,1117010369560313872),(577,136901949841555),(590,71939609680689989180268552),(599,2097327),(602,1802387),(604,53332018872397),(605,114358941220999),(609,101167352135852),(618,136904835899432),(621,56629546967087),(622,53330340814865),(623,128108608659496),(624,136355080093737),(625,128108541542441),(629,53332421566486),(631,16711622708),(632,10773348923201055662101),(634,4612194981816908029997),(640,14647106643980540108804),(643,7181492262),(646,117111747215533),(647,1040457422299242536),(648,56630687752199),(651,125908511531141),(661,15906472108),(666,1648379043718479918),(670,1040455772629491847),(701,16711950388),(703,136903426236500),(709,16779108527),(745,3318025),(746,3318029),(749,3252501),(754,463918595878346759),(756,563009333156831302),(757,262470492037476332793191841836),(759,2097324),(768,3252517),(779,463909248687333417),(780,1783483730447679532),(782,1819512527466643500),(783,1842030525603495980),(784,14352044320389790793794),(785,14499618272979467206722),(794,3318085),(797,14942340130748496445506),(799,14610298737421724516418),(803,14094360723),(805,3800421136335905292304),(821,6510313489),(825,9798992004),(828,963850593599782998),(863,2150158270771006118240178636439596),(880,563012079989465129),(886,463924643528065103),(893,13221568582),(897,62129789599785),(910,1117012568181407864),(915,7584202769),(916,68727060865041),(927,8117526710835718258758),(958,876641),(972,56631157776466),(973,463924093772251215),(976,16711606450),(980,108313439240333),(982,56631157776406),(987,138003475005653),(991,508963389520404559),(994,101712879058984),(998,882800645727387781),(1001,16778911919),(1005,101708449873960),(1009,116010826260646),(1014,32989040254996),(1015,15973638334),(1017,1121512867863625780),(1018,136901613240372),(1019,454896551270432809),(1025,1044961022799610052),(1028,32989040255012),(1029,563012082606768164),(1030,136901546606688),(1034,463926291520200745),(1041,1026920778988101686),(1042,62128917282848),(1046,62125158744072),(1051,55531511914578),(1060,508960090381574231),(1061,68725651431484),(1065,120958896709765),(1070,30240126844950),(1074,14765490323),(1075,51133398310982),(1078,563000534983155732),(1079,1031445275444158597),(1084,62126568210473),(1087,136904768659640),(1089,12751888526),(1090,62126433837088),(1091,50583374045252),(1094,14497276117),(1124,16779100350),(1135,563017031214735420),(1139,62126970511368),(1140,62126970707985),(1143,1035945576267300947),(1144,56630687973398),(1147,1117018609252900881),(1148,60480052453414),(1150,136904298954968),(1152,9664077865),(1157,56631627538470),(1160,972894631594369157),(1165,1013427021730357265),(1168,563009333827960868),(1169,62128917086216),(1172,2150190453584401461496005454520324),(1173,262470492037476332793527459884),(1174,53330877685777),(1177,17181917295),(1178,7584178217),(1186,463924642386993193),(1188,391843407506776071),(1191,9150575965740274655352),(1194,1026941675615436988),(1209,56631425687559),(1210,59380540940324),(1211,56631426277455),(1217,1031448574247338157),(1218,563009333827764284),(1229,140754200305847),(1233,15973769406),(1236,1026939476592181380),(1241,563012082606932016),(1243,123159329734855),(1245,68725584339004),(1249,563012082607071317),(1256,2535563673064743729522496907083842),(1257,140754267521199),(1261,68726255534157),(1263,463924644199129120),(1265,56628540227631),(1267,56630687965263),(1269,277329702366427932968436203586),(1273,16711950520),(1275,7584186385),(1293,56631157776469),(1294,12349218949),(1307,123709823819986),(1309,13893091503),(1311,1761493),(1312,508963389251969032),(1316,8449568142649289932933),(1319,14496702597),(1323,1031448024223228109),(1333,1769481),(1334,17614360195764021198591594200123359236),(1337,68726725247029),(1339,68723033915428),(1346,12282380454),(1351,15089819494550180372486),(1352,563003285440069692),(1354,563017029805056045),(1359,119311306784854),(1360,563000534513369133),(1363,62129789739056),(1374,62127776047141),(1376,138003474981060),(1383,55531511930965),(1389,60480052568151),(1391,30240126902292),(1393,1031444175731146949),(1398,124809335447621),(1399,1648378493358686247),(1402,3099323250600973582342),(1412,8523413689380193239175),(1415,124809335447748),(1417,936828446482432135),(1418,136903760986196),(1422,12349218951),(1423,454896551404675113),(1430,8781690634858375987335),(1432,53332153065540),(1434,14497276039),(1436,2028404386586195586886435954900998),(1440,1010196854899879905402200621122),(1441,119687567288493311217205314),(1442,130307229155533),(1445,1463728156904374316),(1446,454892702644117512),(1447,1071984270166999175),(1450,463901001410486280),(1451,56630687957060),(1458,463922444504588329),(1459,7516635188),(1460,67627347927127),(1462,56631157776435),(1465,11953940565911384195142),(1468,463926292795285545),(1471,1842030525804879918),(1475,15101239480),(1476,17614299425299583302709274226899599426),(1480,855784546460835975),(1481,563003286044237904),(1490,62129655382057),(1494,68726724976693),(1504,14496702599),(1508,309517049787010546424902369284),(1511,8389484597),(1514,563000536124137532),(1517,8389492795),(1521,26391030702085),(1527,876597),(1529,891803995416363143),(1533,68723168157732),(1536,243207025671061508),(1540,71335183677961896652873934),(1542,15101239432),(1549,16711950549)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752600 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2dcc318833d0c41 0x2dc0e68b9308c6 0x2561e783370012 0x106c547820111e1) (w 0xc4c23e847f06da 0xf9c23088870f32 0xcdc1e78bcf012a 0x14c12c803f0012)) (q (w 0x6da04ac0870086 0x18ec122850109ea 0xc6c18a87070c7e 0x1efc25e823f0afe) (w 0x1dc01683cf1386 0xfc5e784ad0a2a 0x9640048087012a 0x67a043c04300a6))) (q (q (w 0x641fd83131686 0x5f43f14019856a 0x19cc241864705d2 0x1c3c14f8a1d163a) (w 0x82c26e86950032 0x1dc08b874711de 0x10c0298009059a 0xfc016800b179e)) (q (w 0x1dc02681c68033 0x6401f802d179e 0x20b204ac04300a6 0x11f406d8041008e) (w 0x1e643cd88f10172 0x2541f384610416 0xfc5e7804300a6 0x10c12c80870032)))) (q (q (q (w 0x6fc55080148033 0x9142f28a8f0cde 0x59a00ac2cd07ce 0x1ddc26a84cd0276) (w 0xaf41888513106e 0x82c00a87151522 0x35439a800b0f02 0x10c3ae874d07ce)) (q (w 0x1dac01682a7059a 0x5600c8077007e 0x48422c847f1435 0xd9425c82bd1376) (w 0x1e0456782cd07ce 0x35439a802d0016 0x1dac021875d0e9a 0x5400c8077007e))) (q (q (w 0x5401b802c802b 0x12a401e81c48033 0xf62d9844111fa 0xb2021c09f0951) (w 0xfc00c8015007a 0x266c5aa87148033 0x10c34d890100c2 0x110401b85b3061e)) (q (w 0x2c00a80190f02 0x12245c44015805a 0xa24275892a8033 0xde1068672805b) (w 0xf623e847f13d5 0x2dca01fc45b1091 0x42c3ab40438662 0x1de0858708808f))))) (q (q (q (q (w 0x1d4a043c10b0ec1 0x42c3ac40958216 0xb4419683388147 0x15543768bc8816f) (w 0x2a84145812b0aa6 0x144456f88090186 0x2bd205cc2d1048a 0xac5368227049e)) (q (w 0x914288841917f6 0xb3400a800d0012 0x212c1b580188177 0x3419b87ad11e2) (w 0x645b640c5802a 0xcdc436826b018f 0xd9206dc015001a 0xcdc2398b39018e))) (q (q (w 0x36c0538015001a 0xd6206ec009018a 0x3861e3846317aa 0x91405c82ad0515) (w 0x17a421040b9866e 0x54006819316e6 0x38e30f8637066e 0x116433689e700d9)) (q (w 0x2eb41b588670372 0xcdc00a800d00c6 0x88c26d82f680c7 0x167c29a8b6880db) (w 0x187c1b1836b0cee 0x18e19b806301c6 0x242c3fb831b1251 0x1fb2031c063102a)))) (q (q (q (w 0x1d52071c80909e2 0x42c3ae40fb8216 0x4062318b4081ff 0x4da086c3091529) (w 0xb340e140b7816e 0x4860858014821f 0x43a095c0ff0029 0x3c3aa8761087a)) (q (w 0x4840958259002a 0x74c18c8078821f 0x47c01580830a56 0xb343f68a571012) (w 0x91421e84b30012 0x65c384876100f3 0x543ac8757001e 0x25400a810b021e))) (q (q (w 0x1bc106410f802a 0x3c21e80cf0422 0x4be00a810f0046 0x16c34f831111cd) (w 0x295c06781651006 0x16c4738688826f 0x542b780cf02ca 0x1c5452b88030622)) (q (w 0x65c21e84b109be 0x43c20b812f0046 0x59402a83de8273 0xc8c2d084570946) (w 0x47c04184c90a26 0x15bc3ca82cd17f6 0x5421e84b109be 0x1e202ac417032e)))))) (q (q (q (q (q (w 0x8c097813917de 0x4e402a8137021e 0x137c20b856f032e 0x10f409780150962) (w 0x54007810f0046 0x154098830680ab 0x43c0118417002a 0x54022807680ab)) (q (w 0x3941db813280ef 0x2b41fa80df02d6 0x137c258850f0ce6 0x152c2898c0880f3) (w 0x1e45a7852d0a72 0x12c438a83cf08aa 0x65c267805509be 0x24ca03bc077082e))) (q (q (w 0xf3c46f854b0b06 0x15bc38a88230b6a 0x1c64166870d090e 0x133c02a8077002a) (w 0x2af40d44045808a 0x2fbc0c78795079e 0x1de122826b04d2 0x1c403c809b003d)) (q (w 0xb0c34f807508aa 0x63c3ca807702ea 0x105c1ff84b30962 0x133c02a8bef008a) (w 0x1e6096805480ef 0xf5c134813504d5 0x2a40b7409b848a 0x1c40838075003e)))) (q (q (q (w 0x16d43ca80850d3e 0x133c02a84870ade 0xb0c22a8045002a 0x1e43bd83d70136) (w 0xffc2678bef00ee 0x14aa038c045048a 0x20c0ad832303a6 0x47c01580f70992)) (q (w 0x28c1ff8bfb0832 0x12cc00a804500e2 0x1c404384df0962 0x4740434077802a) (w 0x28c03b80fb07ae 0x9141ff84cf00e2 0x9aa022c015008a 0x862038c26908e6))) (q (q (w 0x91413582690056 0x54022800e80ef 0x18ec08081ca808b 0x45423f847d0c3e) (w 0xb3407b807705ba 0x244f1818f07ae 0xffc5f78079048a 0xbf40ea80e280f3)) (q (w 0xdb43008b7f1012 0x12341e3803d1686 0x9144f18009079e 0xa42042c47d08fe) (w 0x19ac1c48019095a 0x11fc042864b06b2 0x192a00cc3370012 0x6940dd83ed0222))))) (q (q (q (q (w 0x1e144f180190f32 0x1140048bef00f2 0x2ea00cc24507fe 0x1e65f780550172) (w 0xb0c15c886504a5 0x11cc1444085887a 0x21e404824504d6 0x82204dc22714d9)) (q (w 0x1e5404d8abd077a 0x9ac404802b010e 0x2fbc03c8511010a 0x15412283ff0012) (w 0x6600c8259087a 0xefc4bb80fd06bd 0x157c2c285eb0666 0x1c05584ad13b6))) (q (q (w 0x1874057815b0ba6 0x2fec015824513c6 0x2407b82dd0832 0x123c55e80fe800f) (w 0x2fec0038aa101ce 0x11c3ac824507fe 0x1d8400a80450032 0x4c43a940078032)) (q (w 0x1c3a003c019000e 0xf200cc0450322 0x243d682ad11be 0x91c0b0402b866e) (w 0x80c015897300e2 0x46456d890b13b6 0xae16683ff095a 0x1041908129017d)))) (q (q (q (w 0x432000c0a70002 0x406e8071018e 0xcdc06280e101b6 0xb341ff802b0012) (w 0xae003801917de 0x10f42028475063d 0x640158259066e 0x5b438c4019800e)) (q (w 0x1c2200cc0070032 0xc00c80070322 0x540858015008a 0x2d341ba849c8007) (w 0x1e1429680cd00b6 0x1d841e7804d154e 0xffc00182350f1e 0x1c640c087950242))) (q (q (w 0x1e00a80030ade 0x48400ccb8704b1 0xc2b78181000e 0x292433c4007802a) (w 0x2c7405780a506e2 0x20243478755023e 0xb3420c84dd163e 0xe45e783ff0242)) (q (w 0xe2c1b0402b8006 0xb40c28a73070e 0x187c23f885d0202 0xb7c16e807708e6) (w 0x83c166841914ee 0x9144a480390012 0x6041ff802b0006 0x1c001856f179e))))))) (q (q (q (q (q (q (w 0x49c001402b802a 0x22142da80808073 0xb3438a803d8dc2 0xc2b784870056) (w 0x60400c8015000e 0x5400181210ade 0x1d82003c015001e 0x20437040198242)) (q (w 0xb3401e402b910a 0x6400a80030ade 0x106095812104b2 0x2a12022c1550005) (w 0x15ac33c8c0d009e 0x1d54194840f054a 0x101423a843d008a 0x48400380410032))) (q (q (w 0x7a00cc015001e 0x16ba020c1a300ea 0x16d4553852d05da 0x1c090856f04b2) (w 0x1160018235002a 0x101418888e90005 0xbe23a802e809b 0x1e54022804d0d3e)) (q (w 0x16d4015869a808b 0x11416684dd0ade 0x54001812104b2 0x2f8c0008c008057) (w 0x38403180b70456 0x9fc19b80c500da 0x24166800d000e 0x600a80030032)))) (q (q (q (w 0xc8c03e898307c5 0x12c4176817908f2 0x11425980010f02 0x2fbc003812104b2) (w 0xe43bb40018056 0x114166800d0002 0x96401e80150032 0x5400181210ade)) (q (w 0xbda000c045059a 0x13c14a82db1202 0x19cc017856b181a 0x11d41528329081e) (w 0xb340018007080a 0x1ddc000843d008a 0x114001843d02aa 0x2e4460640198002))) (q (q (w 0xa9420786730ad6 0x11d4202843d0652 0xc48d80188057 0x293c04c402f8002) (w 0xac01786931782 0x421e8155000e 0x11400c86e105b6 0x600a800f0006)) (q (w 0x6640d6400380e6 0x562b587d3000f 0x19ca00cc0010125 0x10cc1f8842903a2) (w 0x41ad402b8a2e 0x40a38a48805f 0x20c02b84c88073 0xf6000813d09be))))) (q (q (q (q (w 0x1f4c57184710825 0x113c232804908aa 0x1160008241027a 0x14b42d480b10bdd) (w 0x121c55385b5009b 0x13e00080ff046a 0x3fc11a8a6b16a9 0xd3459681e080ab)) (q (w 0x6342898475029e 0x12c411a806113ee 0x10f452b801f0a72 0x82202bc00101d2) (w 0x15c3478063813e 0x3a402a80470056 0x3fc0278095087a 0x2b0429d89d28057))) (q (q (w 0x104571847102c6 0x762023c00108aa 0x14e404b85a90162 0x1034070404f808e) (w 0x14d433886770c46 0x11fc23e861705be 0x2d9419b850711f2 0x15613f800502b2)) (q (w 0x9e13f8005004e 0x2b8c2388b0f1811 0xa1c121819880af 0x19d408a81d915de) (w 0x15c1d0863b0b5e 0x2e9429685130a36 0xfc22a8aa7045a 0x13843c08235079e)))) (q (q (q (w 0x1df413f80050006 0x13c34d40578002 0x45403d404f8002 0x248c31f863b00be) (w 0x1b613f80051662 0x3b419884570e7d 0x1b4236826108fe 0xfc1168ba50a36)) (q (w 0x15c0278235079e 0xffc25980ef004e 0x121c2da827f000a 0xc022802b0efa) (w 0x15ac29e8006804f 0x11d451b886f03c2 0x3a421e8a57003e 0x33a003c0010962))) (q (q (w 0x251425588030df6 0x13e267833709c2 0x1e0447b80630d29 0x15c003802280af) (w 0x3a421e8a57009e 0x11401580270046 0x14c54f888c800f 0x1d44db8bf2804f)) (q (w 0x5440b1817b1626 0xbc3398001095e 0x2d5434e805b0072 0x16d413f84cf032a) (w 0xd2a015c793046a 0x1a740238539017a 0x1e4c015878303ca 0x1e2c00182590b6a)))))) (q (q (q (q (q (w 0x52015c001082e 0x10f423a8a370f6e 0x3a4025871d0002 0x11400380270056) (w 0xddc1638b4a800f 0x81c17b85310a3a 0xf4c11c872713ee 0x2e242a980b4802b)) (q (w 0xcdc5b28b57128a 0x9e1e7827f000a 0x2cc28d86350085 0x8b43818ba5022a) (w 0xa4130402b85ba 0xcdc1af8b5701c2 0x1c3c1e7833d007e 0xb0c388803d0e2a))) (q (q (w 0x8a411882a104b2 0xffc25987db0262 0x24000813d0006 0xf0a00cca3f0032) (w 0xa60038a3f0002 0x16d41e7804d0e05 0x96400080070e2a 0x1c0148019082e)) (q (w 0xcdc29e870e8033 0x16c3d4835d0022 0x159c18880cf03be 0x7842b581990002) (w 0x11d41528329146e 0x10f452b801f080a 0x1c00c800101d2 0x50c26140078052)))) (q (q (q (w 0x4128822904ca 0x9945c34007800e 0x41d940198002 0x413c80068053) (w 0x902003c007087e 0x1bc0bf40398002 0x5a40da403d8ce6 0xf601e80690362)) (q (w 0x1c007403f8002 0x116007875e8087 0xed40f9833f129d 0x109c21686730196) (w 0x15a42b583ef0b52 0x66407981b50aca 0xaa42f784af0286 0x16d4000875f000e))) (q (q (w 0x35a023c043090e 0x110c0cd803f0342 0x105c09e87c507d2 0xfe0008487000e) (w 0x11f402e80c30601 0x2d54172888708fe 0xd4c23083e70f32 0x11ec19f84028097)) (q (w 0x1c0b181ad03ce 0x1a741d280010026 0x12c3c184b10cd6 0x11843c9803f046a) (w 0x1d3c3c5871706a6 0x11c24380070086 0x37c00b8162807f 0x5e00081a705ae))))) (q (q (q (q (w 0x4f426a83e90079 0xfc00584ef007b 0x5c34d40478002 0x1c06a84ef0cd6) (w 0xf2026c001007e 0x1c01f87f30016 0x97c3f9811b0002 0xfc026856f000e)) (q (w 0x2094026403d8002 0xf4027c00308c2 0x4277811280af 0xdcc0bb817280bb) (w 0x18e0008013028e 0x22c03188830ce5 0x1044079816303b2 0x1a52031c001163a))) (q (q (w 0x14c03186970096 0x13bc023823500ba 0x13401f856f0016 0x401e80570212) (w 0x1c0278706807b 0x18c3444047807a 0xf43fa80470212 0xf6000804d007e)) (q (w 0x1d3a01fc3530761 0x40794047801e 0x13600081028097 0x7a2027c0010281) (w 0x412a40578002 0x18e00080c080bb 0x9c2038c00104a1 0x40a140738002)))) (q (q (q (w 0x1de000814680eb 0x9f203cc00102c5 0x414c407b8002 0x206000827280fb) (w 0x2d9a041c001057d 0x40da40858002 0x22e00083fc810f 0x42049c001089d)) (q (w 0x42bd40118002 0x26600084ee812f 0x7b200ec0010039 0x40f3409b8002) (w 0x29e000813c814b 0xfa2054c00105ad 0x40d040ab8002 0x1260008048815b))) (q (q (w 0x66a057c00102ad 0x40cc40b18002 0x2d600081bc8167 0x82000c0010025) (w 0x2032009c0cf149e 0xf402187930132 0x2de04a876c8043 0x2e621b885301e1)) (q (w 0x1e5a058c0390161 0x17433940bb86fa 0x2f616280b680bb 0x21c04982ef1191) (w 0x24e0588039014e 0x15a011c023016d 0x109c0d5856b00f2 0x3ac59a867300ee)))))))) (q (q (q (q (q (q (w 0xf40118437099e 0x34403980b8814f 0xfdc251856d07be 0x940c3801b038a) (w 0x2d14045401b886e 0x10dc07884b10036 0x8c02180a70f06 0x6e0038045007a)) (q (w 0xdca012c06116a9 0x19cc046807702e6 0x5440ed84bb013a 0x1204000801d013e) (w 0x1c20b8235004a 0x8447b8092804b 0x105c47b84808087 0x1c00d80930042))) (q (q (w 0x1cc00e801280e7 0x2cc0b88066803b 0x414047815300f2 0x54409240738962) (w 0x1204043808d07b2 0x10c03a804b00ce 0x7403981d905de 0x8404980250f06)) (q (w 0xf40068023082e 0x3600380470036 0x2c3b2843902bd 0x25c01e8093001a) (w 0x25c12c401b801a 0x3600d800d007a 0x1c00780970e2d 0x1f401e800d0e16)))) (q (q (q (w 0x10cc1f880d2800f 0xa2006c039000e 0xc200dc00b09c6 0x1754031805f0636) (w 0x186430e85db0a02 0x53200ec0c30012 0x1c3bd40218102 0x1c03e870c804b)) (q (w 0x15c0f5814c8063 0xf600380f9016a 0xf2021c05f0a01 0x13a01ec9550ad6) (w 0x15a010c0070042 0xe404d40338066 0xcdc00a864a8097 0x1ddc5c38763079e))) (q (q (w 0x3c1ff87730072 0x1c3bc80fb004a 0x274200ac0070e1a 0x42433581bb13be) (w 0x940d9868e804b 0x20c4ed8047001a 0xe400184ad000a 0x3a002c0150146)) (q (w 0xe40028095170e 0x340418046800b 0x1d7c01c80150006 0x143af80bd000a) (w 0x5601c80d0800b 0x9601c802f0191 0x105c24380d10886 0x12d2002c0050072))))) (q (q (q (q (w 0x12433984af0936 0x54066806f00d2 0x1f401c80050046 0x561d28048800b) (w 0x1d7a012c025001d 0x270c3cb400d801a 0x1412f87930ef2 0x2f4012800d000e)) (q (w 0x1e0a006c0250ebe 0x942438005002a 0x1e4a00ac0250312 0x3420b825b0096) (w 0x9400a825f0ef2 0x95c002c007000a 0x1d344058744801b 0x2b3c3bb4015800e))) (q (q (w 0x29043b84025800e 0x542308025039e 0x96400182c3023e 0x21fc05480ab00a6) (w 0x1a405686730052 0x27cc006805b00de 0x14153856f0016 0x1f4c2384005800e)) (q (w 0x102006c37f082a 0x174010401580f2 0x14065806b00ca 0x115c576849c8043) (w 0x19ac1e88233125a 0xa8a012c00500c2 0x1c01b89a900a2 0x3403c80328053)))) (q (q (q (w 0xa448880350ad6 0xb74125400d819e 0x148406c801d0b0e 0x1e44c280f503ee) (w 0x255418883990586 0x141c080030826 0x76238801f000e 0xb2014c0910209)) (q (w 0x2cc40fb85210d7e 0xc441618079130a 0x104c4aa838109d6 0xa4238801f003a) (w 0x115400480030fde 0x1c0178673004a 0xa1c0a78b08803b 0x14341218569003e))) (q (q (w 0xbbc0ec807900ae 0xbc339801d05b6 0x23c0a9401d88aa 0x101c4d180af020a) (w 0x1f342058010803f 0x7c17781d900fe 0x8c006810b003a 0x10c31f401d8ade)) (q (w 0x53c11f818b051a 0xeec02c82db077a 0xd1c04880290a3e 0x115c23889210742) (w 0x7040f586730022 0x1408f814d005e 0x2b042d84011800e 0x7e02681d90076)))))) (q (q (q (q (q (w 0x76400f8a3b08e1 0x74008804d02a6 0xc004856f0046 0x14003803c8023) (w 0x1ec00584e2803b 0x1c07f8a9f0f26 0x14e410e401f800a 0x11545e0800d006e)) (q (w 0x14ec00a400d800e 0x8400840158a72 0x1e0434d800d002a 0x1cd43ca805501de) (w 0x1d3400f87770f0e 0x3600380050ed6 0x2c04c84e310fd 0x1d3400687930023))) (q (q (w 0x360428005000e 0x1e200ac097008d 0x11d400e87b70b16 0x10f45bc87810043) (w 0x1c0028777003e 0x343a680190e2a 0x1c07d8778801b 0xf3c11a89b30033)) (q (w 0x98200fc0050046 0x21e4236859901da 0x9c28d802b00da 0x8b44d985510e1a) (w 0xf3c11a823f126a 0x7c0038005001a 0x3401180030012 0x8d44d980308013)))) (q (q (q (w 0x9fc002800d079e 0x4400180230012 0x18fa004c007000a 0x17c280823f0f7e) (w 0x1d445aa82e513b6 0x1d2411a807b162a 0x3c12f84ad0e36 0x138c3a183cf0e8a)) (q (w 0x3400480470016 0x11c0e38007000a 0x11d400e40098012 0x4621e81c30586) (w 0x2402380030032 0xef45ab4019801a 0x8425183110ee2 0x1c21e8475080a))) (q (q (w 0x6600c8009008e 0x3400c80110005 0x52006c0470012 0x2600680091836) (w 0x270c004400d87fe 0x3c3bc87930006 0x3c3b68007001a 0x48c18e4003801a)) (q (w 0x135c298852f12ea 0x1428a84ad02b2 0x4628a8bdb0012 0x4e07584370025) (w 0x1de400987290d39 0x3c24380bb0f26 0x4e0018007001a 0x162c04481dd0141))))) (q (q (q (w 0x76c04f81c10a76 0x115c25a8001014a 0x443c183e7106e 0x23a4240878b0e72) (w 0x3c3bc831704b6 0x14004800d008a 0x1c5c0d78793000e 0x14009800f0006)) (q (w 0x603e800d000e 0xe00380050036 0x65404c80170d25 0x2b3c00380050002) (w 0x15bc029825908c2 0x240008003007e 0x23bc08b8836800b 0x2c00287650ee2))) (q (w 0x3400480010006 0x1c43d04005800e 0x118456780070e1a 0xfc2b7805304b2) (w 0x2400280010006 0xc04b80008007 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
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
  intro h12 h28 h32 h36 h44 h52 h58 h59 h64 h74 h75 h76 h78 h79 h100 h111 h120 h122 h123 h126 h127 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u80 := (R u79 (R u78 (R u76 Z804 76) 78) 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2752600 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1141 21),Z2135,Z3491⟩,⟨(R u78 Z291 78),Z1352,(R Z2403 u63 63),Z3872⟩,⟨(R (R (R u79 (R Z773 u75 75) 79) u80 80) u111 111),(R u37 (R u1 Z1666 1) 37),Z2700,(R Z4048 u126 126)⟩,⟨Z989,Z1905,(R Z3104 u122 122),(R Z4150 u120 120)⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),Z1182,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3557⟩,⟨(R Z404 u80 80),(R u76 Z1434 76),(R Z2482 u111 111),Z3981⟩,⟨Z894,Z1737,Z2771,Z4084⟩,⟨Z1031,Z1958,(R (R (R Z3184 u58 58) u64 64) u190 190),Z1031⟩⟩,⟨⟨(R u1 Z90 1),(R (R Z1232 u96 96) u120 120),(R u76 Z2268 76),Z3666⟩,⟨(R (R Z482 u12 12) u14 14),Z1496,(R (R (R Z2565 u52 52) u58 58) u178 178),Z4008⟩,⟨Z926,Z1791,(R Z2855 u120 120),Z4114⟩,⟨(R u85 Z1060 85),(R u36 Z2017 36),Z3322,(R u85 Z1060 85)⟩⟩,⟨⟨(R u36 Z160 36),Z1293,Z2341,Z3769⟩,⟨(R u79 (R u78 Z647 78) 79),(R (R Z1579 u15 15) u63 63),Z2627,Z4029⟩,⟨Z957,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R u121 Z2939 121),(R Z4131 u126 126)⟩,⟨(R u85 Z1103 85),(R (R Z2062 u100 100) u120 120),Z3420,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),(R Z1154 u151 151),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3498⟩,⟨Z333,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2437,Z3902⟩,⟨(R u32 Z797 32),(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2720 21) 37),Z4055⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1910 37),(R u57 Z3124 57),(R Z4155 u120 120)⟩⟩,⟨⟨(R u1 Z39 1),Z1192,(R (R Z2220 u75 75) u123 123),Z3610⟩,⟨(R u1 Z414 1),(R Z1442 u96 96),(R (R Z2486 u80 80) u111 111),Z3985⟩,⟨Z899,Z1758,Z2798,Z4088⟩,⟨Z1035,(R u37 Z1969 37),(R u127 (R (R Z3258 u111 111) u123 123) 127),Z1035⟩⟩,⟨⟨(R u1 Z103 1),(R u57 Z1245 57),(R u37 Z2284 37),Z3694⟩,⟨(R (R Z534 u12 12) u15 15),Z1507,(R Z2591 u122 122),(R Z4013 u126 126)⟩,⟨Z930,Z1811,Z2875,Z4118⟩,⟨(R u85 Z1065 85),(R u36 Z2023 36),Z3327,(R u85 Z1065 85)⟩⟩,⟨⟨(R u76 Z175 76),(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2353 u14 14),Z3811⟩,⟨(R u79 Z657 79),(R u79 Z1596 79),(R Z2642 u123 123),Z4034⟩,⟨Z968,(R u37 Z1879 37),(R u121 Z2943 121),Z4136⟩,⟨(R u85 Z1107 85),(R u57 Z2070 57),Z3427,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1159 85),(R (R Z2167 u74 74) u122 122),Z3505⟩,⟨(R u79 Z344 79),(R (R Z1391 u75 75) u123 123),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3909⟩,⟨(R u21 (R u1 Z842 1) 21),Z1712,(R u101 (R u85 Z2746 85) 101),Z4059⟩,⟨Z1016,(R u101 Z1933 101),(R u121 Z3150 121),(R Z4159 u126 126)⟩⟩,⟨⟨(R Z61 u130 130),Z1198,Z2252,Z3632⟩,⟨(R Z429 u137 137),(R u21 Z1458 21),(R u121 Z2516 121),Z3992⟩,⟨Z904,(R u36 Z1770 36),Z2813,Z4093⟩,⟨Z1039,(R u101 Z1987 101),(R u127 (R (R Z3263 u111 111) u123 123) 127),Z1039⟩⟩,⟨⟨(R u65 Z118 65),(R u121 Z1265 121),(R u101 Z2311 101),Z3749⟩,⟨(R (R u76 (R (R Z614 u74 74) u75 75) 76) u80 80),Z1518,Z2610,Z4020⟩,⟨Z941,(R u36 Z1819 36),(R (R (R Z2885 u52 52) u64 64) u184 184),(R Z4122 u126 126)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u36 Z2029 36),Z3355,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u76 Z184 76),Z1315,(R u78 Z2362 78),Z3820⟩,⟨(R u78 Z717 78),(R u32 Z1609 32),Z2675,Z4040⟩,⟨Z972,(R u101 Z1890 101),Z3095,Z4141⟩,⟨(R u85 Z1111 85),(R u121 Z2093 121),Z3449,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1169 85),Z2181,Z3521⟩,⟨Z386,(R u76 Z1423 76),Z2472,Z3913⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1727 36),Z2766,(R Z4063 u126 126)⟩,⟨Z1023,(R u101 Z1938 101),Z3178,Z1023⟩⟩,⟨⟨(R u65 Z68 65),(R u32 Z1202 32),(R u76 Z2259 76),Z3644⟩,⟨Z469,(R u85 Z1475 85),Z2551,Z4002⟩,⟨Z921,(R u36 Z1774 36),(R u127 Z2849 127),Z4097⟩,⟨(R u21 Z1046 21),(R u101 Z2000 101),Z3318,(R u21 Z1046 21)⟩⟩,⟨⟨(R Z139 u75 75),(R u121 Z1277 121),Z2330,Z3755⟩,⟨Z618,(R (R Z1548 u96 96) u126 126),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4025⟩,⟨Z945,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R u57 Z2926 57),Z4127⟩,⟨(R u21 Z1080 21),Z2046,Z3413,(R u21 Z1080 21)⟩⟩,⟨⟨Z286,(R (R Z1338 u74 74) u122 122),(R u78 Z2373 78),Z3854⟩,⟨(R (R u78 (R Z723 u74 74) 78) u80 80),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R (R Z2694 u100 100) u120 120),Z4044⟩,⟨Z983,(R u101 Z1895 101),(R (R Z3099 u122 122) u123 123),Z4145⟩,⟨(R u21 Z1130 21),(R u121 Z2106 121),Z3473,(R u21 Z1130 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1142 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3493⟩,⟨(R u78 Z293 78),Z1355,(R (R Z2406 u15 15) u63 63),Z3899⟩,⟨(R (R (R u79 Z774 79) u80 80) u111 111),(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2710 21) 37),Z4051⟩,⟨Z990,(R u37 Z1906 37),Z3105,Z4151⟩⟩,⟨⟨Z35,(R u32 Z1187 32),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3559⟩,⟨(R Z405 u80 80),Z1435,(R (R Z2483 u80 80) u111 111),Z3982⟩,⟨Z896,Z1755,Z2776,Z4085⟩,⟨Z1032,(R u37 Z1959 37),(R u127 Z3239 127),Z1032⟩⟩,⟨⟨(R u1 Z91 1),Z1235,(R Z2270 u100 100),Z3668⟩,⟨Z528,Z1500,(R (R (R Z2567 u52 52) u58 58) u178 178),(R Z4009 u120 120)⟩,⟨Z927,Z1808,Z2862,Z4115⟩,⟨(R u85 Z1061 85),Z2019,Z3323,(R u85 Z1061 85)⟩⟩,⟨⟨(R Z162 u12 12),Z1294,Z2343,Z3773⟩,⟨(R u79 (R u78 Z648 78) 79),(R u79 Z1591 79),Z2630,(R Z4030 u120 120)⟩,⟨Z959,(R u37 Z1873 37),(R u121 Z2940 121),Z4133⟩,⟨(R u85 Z1104 85),(R (R Z2063 u100 100) u120 120),Z3422,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u85 Z1156 85),Z2154,Z3500⟩,⟨(R u79 Z334 79),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2439,Z3905⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2736 85) 101),Z4056⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1911 37),(R Z3129 u63 63),Z4156⟩⟩,⟨⟨(R u1 Z43 1),(R u32 Z1193 32),(R (R (R Z2221 u75 75) u111 111) u123 123),Z3611⟩,⟨(R u1 Z415 1),(R u21 Z1449 21),Z2488,Z3986⟩,⟨Z900,(R Z1760 u100 100),(R (R Z2803 u120 120) u126 126),Z4089⟩,⟨Z1036,(R u37 Z1970 37),(R u127 (R Z3259 u123 123) 127),Z1036⟩⟩,⟨⟨(R u1 Z104 1),(R u57 Z1248 57),(R u37 Z2287 37),Z3742⟩,⟨(R u76 Z611 76),(R u32 Z1511 32),(R Z2592 u122 122),(R Z4014 u126 126)⟩,⟨Z931,(R Z1812 u100 100),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4119⟩,⟨(R u85 Z1066 85),Z2025,Z3328,(R u85 Z1066 85)⟩⟩,⟨⟨(R u76 Z178 76),(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2354 u14 14),Z3813⟩,⟨(R u78 Z705 78),(R u127 Z1597 127),(R Z2644 u123 123),Z4036⟩,⟨Z969,(R u37 Z1882 37),(R u121 Z2944 121),(R Z4137 u120 120)⟩,⟨(R u85 Z1108 85),(R u57 Z2074 57),Z3428,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1166 85),(R (R Z2168 u74 74) u122 122),Z3506⟩,⟨(R u79 Z346 79),(R (R Z1392 u75 75) u123 123),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3910⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1723 36),Z2753,Z4060⟩,⟨Z1018,(R u101 Z1934 101),Z3166,(R Z4162 u120 120)⟩⟩,⟨⟨(R u65 Z64 65),(R u32 Z1199 32),(R u76 Z2253 76),Z3635⟩,⟨(R u65 Z449 65),(R u21 Z1461 21),Z2541,Z3996⟩,⟨Z906,(R u36 Z1771 36),(R Z2827 u63 63),Z4094⟩,⟨Z1040,(R u101 Z1988 101),(R u127 Z3296 127),Z1040⟩⟩,⟨⟨(R u65 Z126 65),(R u121 Z1268 121),(R u101 Z2320 101),Z3752⟩,⟨(R u76 (R (R Z615 u74 74) u75 75) 76),(R Z1525 u14 14),Z2613,Z4021⟩,⟨Z942,(R u36 Z1822 36),(R u57 Z2923 57),Z4124⟩,⟨Z1076,(R u36 Z2030 36),Z3357,Z1076⟩⟩,⟨⟨(R Z190 u100 100),Z1325,Z2366,Z3823⟩,⟨(R (R u78 (R Z718 u74 74) 78) u80 80),(R u32 Z1614 32),Z2677,Z4041⟩,⟨Z980,(R u101 Z1891 101),Z3096,Z4142⟩,⟨(R u85 Z1112 85),(R u121 Z2096 121),Z3469,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1170 85),Z2188,Z3522⟩,⟨(R Z400 u80 80),(R u76 Z1428 76),Z2473,(R Z3914 u120 120)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1728 36),Z2767,Z4081⟩,⟨Z1024,(R u101 Z1939 101),(R (R (R Z3179 u58 58) u64 64) u190 190),Z1024⟩⟩,⟨⟨(R u65 Z71 65),Z1214,Z2261,Z3661⟩,⟨Z479,(R u85 Z1478 85),Z2560,Z4004⟩,⟨Z922,(R u36 Z1775 36),(R u127 Z2850 127),Z4098⟩,⟨(R u21 Z1050 21),(R Z2009 u111 111),Z3319,(R u21 Z1050 21)⟩⟩,⟨⟨Z141,(R u121 Z1280 121),Z2332,Z3756⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1553,(R (R (R Z2619 u52 52) u59 59) u179 179),Z4026⟩,⟨Z946,(R (R (R u36 Z1840 36) u44 44) u164 164),(R u57 Z2927 57),Z4128⟩,⟨(R u21 Z1081 21),Z2052,Z3415,(R u21 Z1081 21)⟩⟩,⟨⟨(R u78 Z287 78),(R (R Z1339 u74 74) u122 122),(R Z2376 u126 126),Z3866⟩,⟨(R u79 Z764 79),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R (R Z2696 u100 100) u120 120),Z4045⟩,⟨Z984,(R u101 Z1896 101),(R (R Z3100 u122 122) u123 123),(R Z4146 u126 126)⟩,⟨(R u21 Z1131 21),(R u121 Z2109 121),Z3475,(R u21 Z1131 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u21 Z1143 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3495⟩,⟨(R Z296 u69 69),Z1358,(R (R Z2408 u15 15) u63 63),Z3900⟩,⟨(R (R (R u79 (R Z775 u75 75) 79) u80 80) u111 111),(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2716 21) 37),Z4052⟩,⟨Z992,(R u37 Z1907 37),(R u57 Z3111 57),(R Z4152 u126 126)⟩⟩,⟨⟨(R u1 Z37 1),Z1189,(R (R Z2217 u111 111) u123 123),Z3560⟩,⟨Z406,(R u76 Z1436 76),(R (R Z2484 u80 80) u111 111),Z3983⟩,⟨Z897,Z1756,Z2777,Z4086⟩,⟨Z1033,(R u37 Z1960 37),(R u127 Z3246 127),Z1033⟩⟩,⟨⟨(R u1 Z92 1),(R u57 Z1239 57),(R u37 Z2278 37),Z3670⟩,⟨Z532,(R u32 Z1501 32),(R Z2588 u122 122),(R Z4010 u120 120)⟩,⟨Z928,Z1809,Z2863,Z4116⟩,⟨(R u85 Z1062 85),Z2020,Z3325,(R u85 Z1062 85)⟩⟩,⟨⟨(R u76 Z172 76),Z1296,Z2346,Z3774⟩,⟨(R u78 Z650 78),(R u127 Z1592 127),Z2639,Z4031⟩,⟨Z962,(R u37 Z1875 37),(R u121 Z2941 121),Z4134⟩,⟨(R u85 Z1105 85),Z2064,Z3424,(R u85 Z1105 85)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1157 85),(R Z2164 u122 122),Z3501⟩,⟨(R u79 Z335 79),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2444,Z3907⟩,⟨Z830,(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2742 85) 101),Z4057⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1913 37),(R u127 (R u121 Z3143 121) 127),Z4157⟩⟩,⟨⟨(R u1 Z44 1),Z1195,(R (R (R Z2222 u75 75) u111 111) u123 123),Z3612⟩,⟨(R u1 Z417 1),(R u21 Z1452 21),(R u57 Z2490 57),Z3990⟩,⟨Z901,(R Z1761 u100 100),Z2806,Z4090⟩,⟨Z1037,(R u37 Z1972 37),(R u127 (R (R Z3260 u111 111) u123 123) 127),Z1037⟩⟩,⟨⟨(R u65 Z115 65),(R u57 Z1251 57),(R u37 Z2290 37),Z3745⟩,⟨(R (R u76 (R (R Z612 u74 74) u75 75) 76) u80 80),(R u32 Z1513 32),(R Z2593 u122 122),Z4017⟩,⟨Z932,(R Z1813 u100 100),(R (R (R Z2881 u52 52) u64 64) u184 184),(R Z4120 u120 120)⟩,⟨(R u85 Z1068 85),Z2026,Z3351,(R u85 Z1068 85)⟩⟩,⟨⟨Z179,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2356,Z3816⟩,⟨(R u78 Z706 78),(R u127 (R u79 Z1598 79) 127),(R Z2645 u123 123),Z4037⟩,⟨Z970,(R u37 (R Z1888 u5 5) 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4138⟩,⟨(R u85 Z1109 85),(R u57 Z2076 57),Z3441,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1167 85),(R (R Z2169 u74 74) u122 122),Z3517⟩,⟨(R Z349 u69 69),(R (R Z1393 u75 75) u123 123),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3911⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1724 36),Z2764,(R Z4061 u120 120)⟩,⟨Z1020,(R u101 Z1936 101),Z3167,(R (R Z4163 u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z65 65),(R u32 Z1200 32),Z2255,Z3639⟩,⟨(R u65 Z450 65),(R u21 Z1462 21),Z2547,Z3998⟩,⟨Z908,(R u36 Z1772 36),(R Z2830 u63 63),(R Z4095 u120 120)⟩,⟨Z1041,(R u101 Z1996 101),(R (R (R Z3316 u96 96) u120 120) u126 126),Z1041⟩⟩,⟨⟨(R u65 Z127 65),(R u121 Z1271 121),(R Z2325 u111 111),Z3753⟩,⟨(R (R u76 (R Z616 u75 75) 76) u80 80),(R u78 Z1532 78),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4023⟩,⟨Z943,(R u36 Z1825 36),(R u57 Z2924 57),Z4125⟩,⟨(R u21 Z1077 21),Z2031,Z3378,(R u21 Z1077 21)⟩⟩,⟨⟨(R (R Z271 u5 5) u14 14),(R Z1336 u122 122),(R u78 Z2368 78),Z3824⟩,⟨(R (R u78 (R Z719 u74 74) 78) u80 80),(R u32 Z1620 32),Z2682,Z4042⟩,⟨Z981,(R u101 Z1892 101),Z3097,Z4143⟩,⟨Z1128,(R u121 Z2100 121),Z3470,Z1128⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1171 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3524⟩,⟨(R Z401 u80 80),Z1429,Z2475,Z3915⟩,⟨(R u85 (R u65 Z875 65) 85),Z1729,Z2768,Z4082⟩,⟨Z1028,(R u101 Z1941 101),(R (R (R Z3180 u58 58) u64 64) u190 190),Z1028⟩⟩,⟨⟨(R Z87 u74 74),Z1220,(R u76 Z2262 76),Z3663⟩,⟨(R (R Z480 u12 12) u14 14),(R u85 Z1481 85),(R (R (R Z2562 u52 52) u58 58) u178 178),Z4006⟩,⟨Z924,Z1782,Z2851,(R Z4099 u126 126)⟩,⟨(R u21 Z1057 21),Z2011,Z3320,(R u21 Z1057 21)⟩⟩,⟨⟨(R u36 Z151 36),Z1282,Z2335,Z3757⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u32 Z1554 32),(R (R Z2620 u59 59) u179 179),Z4027⟩,⟨Z954,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R u57 Z2928 57),(R Z4129 u120 120)⟩,⟨(R u21 Z1083 21),(R (R Z2058 u100 100) u120 120),Z3417,(R u21 Z1083 21)⟩⟩,⟨⟨(R u78 Z288 78),(R (R Z1340 u74 74) u122 122),Z2383,Z3868⟩,⟨(R (R u79 (R Z771 u75 75) 79) u80 80),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R (R Z2698 u100 100) u120 120),(R Z4046 u120 120)⟩,⟨Z985,(R u101 Z1898 101),(R (R Z3101 u122 122) u123 123),Z4148⟩,⟨(R u21 Z1133 21),Z2112,Z3488,(R u21 Z1133 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1144 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3496⟩,⟨(R u79 Z331 79),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2435,Z3901⟩,⟨(R (R u79 (R Z776 u75 75) 79) u111 111),(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2719 21) 37),Z4054⟩,⟨Z995,(R u37 Z1908 37),(R u57 Z3112 57),(R Z4154 u120 120)⟩⟩,⟨⟨(R u1 Z38 1),(R u32 Z1191 32),(R (R (R Z2219 u75 75) u111 111) u123 123),Z3604⟩,⟨(R u1 Z408 1),(R u76 Z1440 76),(R (R Z2485 u80 80) u111 111),Z3984⟩,⟨Z898,Z1757,Z2778,Z4087⟩,⟨Z1034,(R u37 Z1961 37),(R u127 Z3252 127),Z1034⟩⟩,⟨⟨(R u1 Z102 1),(R u57 Z1242 57),(R u37 Z2281 37),Z3689⟩,⟨(R (R Z533 u12 12) u15 15),(R u32 Z1504 32),(R Z2589 u122 122),Z4012⟩,⟨Z929,Z1810,Z2869,Z4117⟩,⟨(R u85 Z1064 85),(R u36 Z2022 36),Z3326,(R u85 Z1064 85)⟩⟩,⟨⟨Z173,Z1305,(R Z2351 u14 14),Z3810⟩,⟨(R u78 Z651 78),(R u127 (R u79 Z1595 79) 127),(R Z2641 u123 123),(R Z4032 u126 126)⟩,⟨Z967,(R u37 Z1878 37),(R u121 Z2942 121),Z4135⟩,⟨(R u85 Z1106 85),(R u57 Z2067 57),Z3425,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1158 85),(R (R Z2166 u74 74) u122 122),Z3503⟩,⟨(R u79 Z343 79),(R (R Z1390 u75 75) u123 123),Z2450,Z3908⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2745 85) 101),Z4058⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1932 101),(R u127 (R u121 Z3144 121) 127),(R Z4158 u126 126)⟩⟩,⟨⟨(R u1 Z45 1),(R u32 Z1197 32),Z2250,Z3613⟩,⟨(R u1 Z420 1),(R u21 Z1456 21),Z2511,Z3991⟩,⟨Z903,Z1765,Z2812,Z4092⟩,⟨Z1038,(R u101 Z1985 101),(R u127 (R (R Z3262 u111 111) u123 123) 127),Z1038⟩⟩,⟨⟨(R u65 Z117 65),Z1256,(R u101 Z2307 101),Z3746⟩,⟨(R (R u76 (R (R Z613 u74 74) u75 75) 76) u80 80),(R u32 Z1515 32),Z2594,Z4018⟩,⟨Z936,(R Z1814 u100 100),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4121⟩,⟨(R u85 Z1073 85),(R u36 Z2028 36),Z3352,(R u85 Z1073 85)⟩⟩,⟨⟨(R u76 Z181 76),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u78 Z2359 78),Z3817⟩,⟨(R u78 Z707 78),(R u127 (R u79 Z1599 79) 127),(R Z2646 u123 123),Z4039⟩,⟨Z971,(R u101 Z1889 101),Z3052,(R Z4139 u126 126)⟩,⟨(R u85 Z1110 85),(R u57 Z2080 57),Z3443,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1168 85),Z2170,Z3519⟩,⟨Z353,Z1422,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3912⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1726 36),Z2765,Z4062⟩,⟨Z1021,(R u101 Z1937 101),Z3168,(R Z4165 u126 126)⟩⟩,⟨⟨(R u65 Z67 65),Z1201,(R u76 Z2256 76),Z3641⟩,⟨(R (R Z455 u74 74) u75 75),(R Z1470 u157 157),Z2548,Z4000⟩,⟨Z920,(R u36 Z1773 36),(R Z2832 u63 63),(R Z4096 u120 120)⟩,⟨(R u21 Z1044 21),(R u101 Z1997 101),Z3317,(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u121 Z1274 121),Z2329,Z3754⟩,⟨(R (R u76 (R Z617 u74 74) 76) u80 80),(R u78 Z1543 78),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4024⟩,⟨Z944,(R u36 Z1831 36),(R u57 Z2925 57),Z4126⟩,⟨(R u21 Z1078 21),Z2035,Z3412,(R u21 Z1078 21)⟩⟩,⟨⟨(R u78 Z284 78),(R (R Z1337 u74 74) u122 122),(R u78 Z2370 78),Z3825⟩,⟨(R (R u78 (R Z720 u74 74) 78) u80 80),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2688,Z4043⟩,⟨Z982,(R u101 Z1894 101),Z3098,(R Z4144 u120 120)⟩,⟨Z1129,(R u121 Z2102 121),Z3471,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1180,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3525⟩,⟨(R Z403 u80 80),(R u76 Z1430 76),Z2478,(R Z3916 u126 126)⟩,⟨Z883,Z1732,Z2770,Z4083⟩,⟨Z1030,Z1957,(R (R (R Z3181 u58 58) u64 64) u190 190),Z1030⟩⟩,⟨⟨Z88,(R (R Z1230 u96 96) u120 120),(R u76 Z2265 76),Z3665⟩,⟨(R (R Z481 u12 12) u14 14),(R u85 Z1490 85),(R (R (R Z2563 u52 52) u58 58) u178 178),Z4007⟩,⟨Z925,Z1785,(R u127 Z2852 127),(R Z4100 u126 126)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u36 Z2016 36),Z3321,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u36 Z157 36),Z1288,Z2340,Z3765⟩,⟨(R u79 (R u78 Z645 78) 79),(R u32 Z1558 32),Z2626,Z4028⟩,⟨Z956,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4130⟩,⟨(R u21 Z1085 21),(R (R Z2060 u100 100) u120 120),Z3418,(R u21 Z1085 21)⟩⟩,⟨⟨(R u78 Z290 78),Z1341,Z2387,Z3871⟩,⟨(R (R (R u79 (R Z772 u75 75) 79) u80 80) u111 111),Z1659,(R (R Z2699 u100 100) u120 120),Z4047⟩,⟨Z988,(R u101 (R Z1904 u69 69) 101),(R (R Z3102 u122 122) u123 123),Z4149⟩,⟨(R u21 Z1140 21),Z2117,Z3489,(R u21 Z1140 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
