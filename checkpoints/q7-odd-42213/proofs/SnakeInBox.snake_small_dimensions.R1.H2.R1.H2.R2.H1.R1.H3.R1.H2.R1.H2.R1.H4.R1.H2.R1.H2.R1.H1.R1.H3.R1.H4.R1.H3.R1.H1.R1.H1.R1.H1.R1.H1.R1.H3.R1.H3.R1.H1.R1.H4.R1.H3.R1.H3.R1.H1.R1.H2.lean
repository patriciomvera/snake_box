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
private def s2751668 : Store4 := (node (node (node (node (node (lf 57349) (lf 3959873587) (lf 15101305037) (lf 98967321215016)) (node (lf 927837190414786694) (lf 1548469) (lf 893035) (lf 14362173526)) (node (lf 55528088969221) (lf 5369282628) (lf 2105569) (lf 55528088969221)) (node (lf 483373) (lf 114912791199888) (lf 3178845) (lf 483373))) (node (node (lf 1409359877) (lf 103916265447603) (lf 53332622835744) (lf 116560312827956)) (node (lf 115460667555987) (lf 4094042145) (lf 1957999) (lf 15772467302)) (node (lf 30239724216359) (lf 1794243) (lf 3227913) (lf 30239724216359)) (node (lf 12685025453) (lf 50583239802948) (lf 3260781) (lf 12685025453))) (node (node (lf 4765048839) (lf 104465954169010) (lf 55531914428452) (lf 12214689846)) (node (lf 1269907) (lf 6778691653) (lf 1007715) (lf 1269907)) (node (lf 127005338427527) (lf 13758931085) (lf 3211553) (lf 127005338427527)) (node (lf 7449600047) (lf 14497276114) (lf 98965710602256) (lf 7449600047))) (node (node (lf 92918464454789) (lf 4228341811) (lf 131407277777063) (lf 1925315)) (node (lf 1556622) (lf 6912925767) (lf 8255135803) (lf 1556622)) (node (lf 128104984289447) (lf 1071971074416623758) (lf 3309867) (lf 128104984289447)) (node (lf 3288703017) (lf 6376087635) (lf 12215148598) (lf 3288703017)))) (node (node (node (lf 548871) (lf 12550840499) (lf 1810637) (lf 116559507521576)) (node (lf 936828446616682632) (lf 4228309039) (lf 1941739) (lf 125359358771296)) (node (lf 88255274378863047984037892) (lf 5369266184) (lf 3187075) (lf 88255274378863047984037892)) (node (lf 1925293) (lf 5839167571) (lf 3211615) (lf 1925293))) (node (node (lf 4630683653) (lf 101167217918116) (lf 140752589652176) (lf 126455917625396)) (node (lf 1243039678052057092) (lf 4026925088) (lf 13503521126143666798638) (lf 1925232)) (node (lf 56628540203047) (lf 6241787981) (lf 3178765) (lf 56628540203047)) (node (lf 15906218149) (lf 120960776315090) (lf 3244399) (lf 15906218149))) (node (node (lf 13355835527) (lf 12416639157) (lf 1062977070778040516) (lf 14227767363)) (node (lf 12684845197) (lf 55531042021381) (lf 67076786634802) (lf 12684845197)) (node (lf 8486322024707295297670) (lf 5436465223) (lf 3309861) (lf 8486322024707295297670)) (node (lf 16040468655) (lf 136903762043093) (lf 117657408552976) (lf 16040468655))) (node (node (lf 9731940485) (lf 12819341499) (lf 1071984270166999206) (lf 16644595832)) (node (lf 303139) (lf 56630687883271) (lf 17248788669) (lf 303139)) (node (lf 101716705222821) (lf 62128917192783) (lf 3326269) (lf 101716705222821)) (node (lf 62125695639569) (lf 53332555817045) (lf 14228414548) (lf 62125695639569)))) (node (node (node (lf 1335429) (lf 12550824083) (lf 1576312102422495310) (lf 126455112319016)) (node (lf 1204243) (lf 1564859) (lf 62129722662989) (lf 15033303136)) (node (lf 99517145063557) (lf 745551) (lf 3252619) (lf 99517145063557)) (node (lf 1053944579064430754) (lf 5839151123) (lf 3318163) (lf 1053944579064430754))) (node (node (lf 13221798021) (lf 34638307680295) (lf 6913040483) (lf 136351522422836)) (node (lf 1252047976952643590) (lf 811075) (lf 131407143362735) (lf 1252047976952643590)) (node (lf 88859811120685952352403462) (lf 7315628109) (lf 3326229) (lf 88859811120685952352403462)) (node (lf 8707709976289488437388) (lf 1761367) (lf 3252619) (lf 8707709976289488437388))) (node (node (lf 2751537159) (lf 12416622761) (lf 1062977070777794724) (lf 15033172035)) (node (lf 14765490330) (lf 125908377182341) (lf 15168323762) (lf 14765490330)) (node (lf 26391030841380) (lf 7449731143) (lf 3227943) (lf 26391030841380)) (node (lf 12819226767) (lf 15101272277) (lf 15771762704) (lf 12819226767))) (node (node (lf 13758734477) (lf 1548349) (lf 136904835916005) (lf 126458065109076)) (node (lf 1351843) (lf 127007486173319) (lf 15839494332) (lf 1351843)) (node (lf 128105521225897) (lf 7584096337) (lf 3211591) (lf 128105521225897)) (node (lf 97318457409704) (lf 15101305051) (lf 15302156388) (lf 97318457409704)))) (node (node (node (lf 1335443) (lf 32988906012708) (lf 53332689952801) (lf 136350717116456)) (node (lf 1812127763) (lf 1564847) (lf 15906676941) (lf 15772450916)) (node (lf 125906229502117) (lf 1679555) (lf 3326211) (lf 125906229502117)) (node (lf 4094009381) (lf 14698602707) (lf 3309923) (lf 4094009381))) (node (node (lf 2617319431) (lf 34088551858198) (lf 59930162520101) (lf 117659958689846)) (node (lf 1769656) (lf 1859779) (lf 62129789829200) (lf 1769656)) (node (lf 100616656707719) (lf 15906513101) (lf 3293463) (lf 100616656707719)) (node (lf 4228243495) (lf 47834259308566) (lf 3342715) (lf 4228243495))) (node (node (lf 9731907719) (lf 1531963) (lf 60480052543526) (lf 15435874371)) (node (lf 12751945870) (lf 1630279) (lf 140754200363192) (lf 12751945870)) (node (lf 97318121824421) (lf 14027448463) (lf 3162411) (lf 97318121824421)) (node (lf 1450033) (lf 1794139) (lf 11275624488) (lf 1450033))) (node (node (lf 11745239183) (lf 12685107381) (lf 128108541542568) (lf 136353669906516)) (node (lf 1351717) (lf 1035945575395639430) (lf 17181819070) (lf 1351717)) (node (lf 8560081976655523119240) (lf 101553901350691461298487312) (lf 3260747) (lf 8560081976655523119240)) (node (lf 1466419) (lf 1810651) (lf 1925283) (lf 1466419))))) (node (node (node (node (lf 155653) (lf 3691405331) (lf 1843421) (lf 100066832859176)) (node (lf 2951695242168969052168) (lf 1548461) (lf 909419) (lf 15772336214)) (node (lf 55528894341157) (lf 43985163288584) (lf 17249018081) (lf 55528894341157)) (node (lf 876603) (lf 123159329751184) (lf 3244381) (lf 876603))) (node (node (lf 2483101701) (lf 101716973740197) (lf 53332488618016) (lf 117659824472116)) (node (lf 46732801122323) (lf 4161241136) (lf 62129856897103) (lf 15435956326)) (node (lf 30239321546759) (lf 1053962173398220994) (lf 3260681) (lf 30239321546759)) (node (lf 15906250925) (lf 50583239802900) (lf 3309933) (lf 15906250925))) (node (node (lf 11208302727) (lf 101167352135846) (lf 59380406452260) (lf 15772074038)) (node (lf 1532059) (lf 5704818693) (lf 811091) (lf 1532059)) (node (lf 6715398561535624495238) (lf 15906611405) (lf 3178789) (lf 6715398561535624495238)) (node (lf 4058562945784431820814) (lf 118761685926086) (lf 100065222246416) (lf 4058562945784431820814))) (node (node (lf 11342520453) (lf 4228341787) (lf 128108608413863) (lf 917571)) (node (lf 6509830161) (lf 5839052807) (lf 1702428286225432634) (lf 6509830161)) (node (lf 101716168335497) (lf 1712209) (lf 3326251) (lf 101716168335497)) (node (lf 7583703085) (lf 8255168603) (lf 1597475) (lf 7583703085)))) (node (node (node (lf 548883) (lf 12148170899) (lf 53332690034775) (lf 117659019165736)) (node (lf 936845489248256140) (lf 1432179320012849198) (lf 1958123) (lf 126458870415456)) (node (lf 88255274414894044026257412) (lf 647245) (lf 3195139) (lf 88255274414894044026257412)) (node (lf 1532079) (lf 6107603027) (lf 3244383) (lf 1532079))) (node (node (lf 4630814725) (lf 103366241173668) (lf 140752589619408) (lf 12080472116)) (node (lf 47832446984211) (lf 565315) (lf 13503516619794991923246) (lf 16643981419)) (node (lf 56628540137479) (lf 7315529805) (lf 3178773) (lf 56628540137479)) (node (lf 12684992653) (lf 118761551708356) (lf 3285391) (lf 12684992653))) (node (node (lf 13356032135) (lf 12416639145) (lf 1062977070778040484) (lf 14228676692)) (node (lf 14832328845) (lf 97926681115943859833552900) (lf 1859795) (lf 14832328845)) (node (lf 1384489) (lf 6376005711) (lf 3326245) (lf 1384489)) (node (lf 12819226791) (lf 14564384981) (lf 123154966773776) (lf 12819226791))) (node (node (lf 11611021453) (lf 12819325083) (lf 1044962122311188646) (lf 117661971955796)) (node (lf 319523) (lf 98531217821735768159698950) (lf 17181802716) (lf 319523)) (node (lf 128105521160357) (lf 6510223437) (lf 3326271) (lf 128105521160357)) (node (lf 7583703057) (lf 53332555767885) (lf 14362632278) (lf 7583703057)))) (node (node (node (lf 1597573) (lf 1482805) (lf 1843297) (lf 11275165736)) (node (lf 1543675923) (lf 12819292335) (lf 62129722662957) (lf 136354475212896)) (node (lf 125906229469349) (lf 745539) (lf 3260675) (lf 125906229469349)) (node (lf 1417261) (lf 14430150867) (lf 3342687) (lf 1417261))) (node (node (lf 882795696314450053) (lf 30239992635415) (lf 106993846205060452603936802) (lf 12214362166)) (node (lf 14564139145) (lf 1614019) (lf 16040714415) (lf 14564139145)) (node (lf 100617059377319) (lf 3984911095072614285324) (lf 3211543) (lf 100617059377319)) (node (lf 1433647) (lf 52232641372183) (lf 3187075) (lf 1433647))) (node (node (lf 2751537157) (lf 16711622837) (lf 1892455) (lf 15033983072)) (node (lf 120958896783500) (lf 1026937276964839618) (lf 2039929) (lf 120958896783500)) (node (lf 22542538801160) (lf 7449862223) (lf 3260711) (lf 22542538801160)) (node (lf 16040583343) (lf 16711885013) (lf 9664593936) (lf 16040583343))) (node (node (lf 918828891648401540) (lf 4094124085) (lf 128108608659625) (lf 14227955796)) (node (lf 1368227) (lf 127008023044231) (lf 140753327849660) (lf 1368227)) (node (lf 128104984289417) (lf 6510223377) (lf 3162443) (lf 128104984289417)) (node (lf 97318457409680) (lf 15101305051) (lf 15436374118) (lf 97318457409680)))) (node (node (node (lf 1597587) (lf 32988906012692) (lf 53332555735073) (lf 100067638165556)) (node (lf 3422740499) (lf 4228358193) (lf 15906676909) (lf 15301738596)) (node (lf 125906229436549) (lf 1925325) (lf 3350935) (lf 125906229436549)) (node (lf 7315234853) (lf 14430134419) (lf 3342691) (lf 7315234853))) (node (node (lf 4764803079) (lf 30239925518358) (lf 59930162274341) (lf 123157516910646)) (node (lf 14497022088) (lf 1613893) (lf 62129789829168) (lf 14497022088)) (node (lf 127005875314855) (lf 14027432077) (lf 3162395) (lf 127005875314855)) (node (lf 3154436111) (lf 51682885550102) (lf 9663963152) (lf 3154436111))) (node (node (lf 92918464454791) (lf 4228358203) (lf 56631426072614) (lf 15436636262)) (node (lf 1261710) (lf 5839118407) (lf 140754200232120) (lf 1261710)) (node (lf 128104447402149) (lf 16040714439) (lf 3195179) (lf 128104447402149)) (node (lf 3288719401) (lf 6376104027) (lf 12080021539) (lf 3288719401))) (node (node (lf 13892722831) (lf 1548475) (lf 136355080093864) (lf 123159664394326)) (node (lf 29140078370853) (lf 5436399685) (lf 2097342) (lf 29140078370853)) (node (lf 8560118005452542083208) (lf 123709085573265) (lf 3293515) (lf 8560118005452542083208)) (node (lf 3691421747) (lf 15101305045) (lf 917539) (lf 3691421747))))) (node (node (node (node (lf 548869) (lf 92484965266054652776169490) (lf 14832804045) (lf 11274838056)) (node (lf 79724190736521) (lf 1564735) (lf 876643) (lf 14362214486)) (node (lf 55528894275589) (lf 4698177544) (lf 17249018081) (lf 55528894275589)) (node (lf 10994736881380318609442) (lf 123159329734800) (lf 3277149) (lf 10994736881380318609442))) (node (node (lf 4630585349) (lf 846777897163571364) (lf 123709823844560) (lf 123157382692916)) (node (lf 46732801122309) (lf 4161241120) (lf 62129856897071) (lf 136354877866086)) (node (lf 56628540153895) (lf 1679437) (lf 3293449) (lf 56628540153895)) (node (lf 12684992677) (lf 46734747664404) (lf 3342701) (lf 12684992677))) (node (node (lf 13355786375) (lf 104465954168998) (lf 130307766132933) (lf 12214730806)) (node (lf 1794203) (lf 6778560517) (lf 811059) (lf 1794203)) (node (lf 8486322024707362447522) (lf 15906480269) (lf 3195173) (lf 8486322024707362447522)) (node (lf 11879702695) (lf 14497276102) (lf 13087408144) (lf 11879702695))) (node (node (lf 11342585993) (lf 8254906427) (lf 131407143297191) (lf 1597552)) (node (lf 158336117121040) (lf 6912794631) (lf 17248919773) (lf 158336117121040)) (node (lf 128105521160359) (lf 6510223439) (lf 3309875) (lf 128105521160359)) (node (lf 3288670225) (lf 120960977617050) (lf 1335363) (lf 3288670225)))) (node (node (node (lf 9518817198302440767492) (lf 12550856883) (lf 53332690001999) (lf 123156577386536)) (node (lf 936845489248256136) (lf 12819325111) (lf 1925347) (lf 15033262176)) (node (lf 99517413531813) (lf 745549) (lf 3219847) (lf 99517413531813)) (node (lf 1925295) (lf 5704933395) (lf 3277151) (lf 1925295))) (node (node (lf 11074084997) (lf 103366442524836) (lf 1153045214430691536) (lf 15772057652)) (node (lf 47832446984199) (lf 581699) (lf 16040911055) (lf 16644923512)) (node (lf 88858040197222780681601030) (lf 6241755205) (lf 3195157) (lf 88858040197222780681601030)) (node (lf 15906349229) (lf 120960574963908) (lf 3309935) (lf 15906349229))) (node (node (lf 891803995215036551) (lf 136901614297257) (lf 1044961022799544484) (lf 14362001475)) (node (lf 12617728140) (lf 125908377247941) (lf 1859763) (lf 12617728140)) (node (lf 26940786663461) (lf 7449747535) (lf 3162407) (lf 26940786663461)) (node (lf 11745419407) (lf 15101272279) (lf 125353990062096) (lf 11745419407))) (node (node (lf 13758505101) (lf 12550824091) (lf 1071984270166769830) (lf 123159530176596)) (node (lf 417827) (lf 127008023109831) (lf 17181802684) (lf 417827)) (node (lf 128104447385737) (lf 7583965261) (lf 3350935) (lf 128104447385737)) (node (lf 97318524493969) (lf 1567305453124927564) (lf 15033172003) (lf 97318524493969)))) (node (node (node (lf 1335431) (lf 33538661834789) (lf 53332690051153) (lf 15771959336)) (node (lf 3422724115) (lf 12819292335) (lf 13429734148749316948012) (lf 126459138850916)) (node (lf 125905424130181) (lf 12175328519692063703106) (lf 3293443) (lf 125905424130181)) (node (lf 3288703013) (lf 14698586323) (lf 3162467) (lf 3288703013))) (node (node (lf 1105927) (lf 34638307581975) (lf 15504023779) (lf 13087719478)) (node (lf 1507464) (lf 1630403) (lf 1076488969238724782) (lf 1507464)) (node (lf 96218610196615) (lf 14027432133) (lf 3227927) (lf 96218610196615)) (node (lf 3288719399) (lf 51682885648454) (lf 3219847) (lf 3288719399))) (node (node (lf 2751602697) (lf 16711622825) (lf 56631493189671) (lf 15301640259)) (node (lf 14765490316) (lf 954875284410613892) (lf 141303956185305) (lf 14765490316)) (node (lf 26391030841352) (lf 14027448519) (lf 3309863) (lf 26391030841352)) (node (lf 16040452239) (lf 16711950553) (lf 136349106503696) (lf 16040452239))) (node (node (lf 1171471) (lf 4094074925) (lf 136904835915945) (lf 15772319828)) (node (lf 1466531) (lf 963883583311200390) (lf 17248936127) (lf 1466531)) (node (lf 128105521160329) (lf 7583965201) (lf 3195211) (lf 128105521160329)) (node (lf 97318457376912) (lf 14832853205) (lf 1925155) (lf 97318457376912)))) (node (node (node (lf 873787397950718084) (lf 29140413874196) (lf 53332622934096) (lf 12080144436)) (node (lf 5570224147) (lf 4228358177) (lf 130307497500845) (lf 136354743648356)) (node (lf 6641602578041397330052) (lf 1695939) (lf 3178761) (lf 6641602578041397330052)) (node (lf 7315365933) (lf 1744981) (lf 3178861) (lf 7315365933))) (node (node (lf 2617434119) (lf 34088551759894) (lf 59380406698052) (lf 125356540198966)) (node (lf 155037179535378) (lf 5704884293) (lf 62129789599792) (lf 155037179535378)) (node (lf 127004935774343) (lf 14832738501) (lf 3326235) (lf 127004935774343)) (node (lf 7449468967) (lf 119311441748167) (lf 10939924496) (lf 7449468967))) (node (node (lf 11342520455) (lf 4094124083) (lf 60480052314150) (lf 1925187)) (node (lf 1556634) (lf 6912860231) (lf 136904768684216) (lf 1556634)) (node (lf 101716705222823) (lf 13893165199) (lf 3244331) (lf 101716705222823)) (node (lf 62125695688745) (lf 6241869907) (lf 12080930868) (lf 62125695688745))) (node (node (lf 11745222791) (lf 12685058221) (lf 136355080077480) (lf 125358687682646)) (node (lf 29139809902597) (lf 4765294601) (lf 1949886) (lf 29139809902597)) (node (lf 8560118009301034107016) (lf 123709085556881) (lf 3342667) (lf 8560118009301034107016)) (node (lf 3959857203) (lf 15101305045) (lf 1335408) (lf 3959857203))))) (node (node (node (node (lf 155655) (lf 12282405043) (lf 1810645) (lf 13087604776)) (node (lf 792713258540826760) (lf 4228341815) (lf 1007723) (lf 136353804124246)) (node (lf 88253503491431971867082756) (lf 5369282568) (lf 3162371) (lf 88253503491431971867082756)) (node (lf 1433773) (lf 1728595) (lf 3342685) (lf 1433773))) (node (node (lf 2483200005) (lf 103366442524850) (lf 140752589652184) (lf 125356405981236)) (node (lf 1243022085866012676) (lf 4161142816) (lf 13503521126143666995278) (lf 917611)) (node (lf 56627600613383) (lf 5436448837) (lf 3326217) (lf 56627600613383)) (node (lf 11611185293) (lf 50583239688212) (lf 3211631) (lf 11611185293))) (node (node (lf 11208351879) (lf 104465887019174) (lf 130307497435301) (lf 136351656640566)) (node (lf 12550627475) (lf 55531042086981) (lf 679987) (lf 12550627475)) (node (lf 8486285992611741450374) (lf 1695823) (lf 3227941) (lf 8486285992611741450374)) (node (lf 12819243183) (lf 14430126278) (lf 116557896908816) (lf 12819243183))) (node (node (lf 1206988890464952324) (lf 4501284810151336230938) (lf 1071984270166999238) (lf 16643981379)) (node (lf 1335331) (lf 56630687948871) (lf 17248919741) (lf 1335331)) (node (lf 128104447402121) (lf 7583965263) (lf 3277117) (lf 128104447402121)) (node (lf 7583703081) (lf 1810525) (lf 1597603) (lf 7583703081)))) (node (node (node (lf 1106053) (lf 12282388627) (lf 1576312652513886286) (lf 125355600674856)) (node (lf 936845489248239752) (lf 12819325111) (lf 1941613) (lf 15772418144)) (node (lf 125905692598437) (lf 647235) (lf 3227907) (lf 125905692598437)) (node (lf 1925307) (lf 6107619411) (lf 3293535) (lf 1925307))) (node (node (lf 13221601413) (lf 1499191) (lf 1859683) (lf 12080513076)) (node (lf 1252030384766599174) (lf 680003) (lf 16040911023) (lf 16643981424)) (node (lf 88859811084653856798556166) (lf 7315497029) (lf 3227925) (lf 88859811084653856798556166)) (node (lf 15906218125) (lf 120960776315076) (lf 3342703) (lf 15906218125))) (node (node (lf 1122313) (lf 16711622839) (lf 1062975421309026468) (lf 14362894422)) (node (lf 14765211788) (lf 125907840311429) (lf 1728691) (lf 14765211788)) (node (lf 22542605918217) (lf 6375989319) (lf 3211559) (lf 22542605918217)) (node (lf 16040452263) (lf 16711885015) (lf 126453501706256) (lf 16040452263))) (node (node (lf 11610988677) (lf 855787295844221082) (lf 1071983720075411622) (lf 125358553464916)) (node (lf 811043) (lf 118211393151111) (lf 17181671612) (lf 811043)) (node (lf 101716705222793) (lf 62128917192781) (lf 3227973) (lf 101716705222793)) (node (lf 97318390276241) (lf 1567303803656110156) (lf 15033720928) (lf 97318390276241)))) (node (node (node (lf 1597575) (lf 33538661720085) (lf 53332690051105) (lf 11275206696)) (node (lf 5570207763) (lf 1564855) (lf 13429720636300764741676) (lf 15301697636)) (node (lf 99517413499013) (lf 1695949) (lf 3318163) (lf 99517413499013)) (node (lf 7315267629) (lf 14295916691) (lf 3228003) (lf 7315267629))) (node (node (lf 1543577607) (lf 34088551858214) (lf 1876069) (lf 116560447045686)) (node (lf 1769608) (lf 1728707) (lf 62129856716849) (lf 1769608)) (node (lf 127005338443943) (lf 14832771277) (lf 3277079) (lf 127005338443943)) (node (lf 7449485359) (lf 51682885648406) (lf 3309947) (lf 7449485359))) (node (node (lf 9740061023700435124228) (lf 1116994424628740264) (lf 60480052543558) (lf 15302418532)) (node (lf 12819062927) (lf 1026932878448541828) (lf 140754200363224) (lf 12819062927)) (node (lf 26391030824968) (lf 16040730831) (lf 3326247) (lf 26391030824968)) (node (lf 8781505959783715618958) (lf 1117015867454570708) (lf 11274616867) (lf 8781505959783715618958))) (node (node (lf 9731956871) (lf 1423171021246464044) (lf 136904835899561) (lf 14227996756)) (node (lf 1859747) (lf 1035941177349128326) (lf 2097390) (lf 1859747)) (node (lf 6789194545579406164104) (lf 62128917192721) (lf 3244363) (lf 6789194545579406164104)) (node (lf 97318323159184) (lf 14832853205) (lf 1335403) (lf 97318323159184)))) (node (node (node (lf 1089541) (lf 32988905898004) (lf 53332622934048) (lf 13087703092)) (node (lf 3025491222364862709779) (lf 4228259873) (lf 1067481769849749676) (lf 15435915366)) (node (lf 1368103) (lf 1925327) (lf 3211529) (lf 1368103)) (node (lf 11879686309) (lf 51132995510293) (lf 3195245) (lf 11879686309))) (node (node (lf 4764917767) (lf 855785096552530086) (lf 59380406698020) (lf 126456051843126)) (node (lf 155037179789339) (lf 6778626117) (lf 62129655382064) (lf 155037179789339)) (node (lf 127005875364007) (lf 15906480325) (lf 3178785) (lf 127005875364007)) (node (lf 4228243471) (lf 118761685926086) (lf 92368640737296) (lf 4228243471))) (node (node (lf 9731907717) (lf 8254890043) (lf 131407277777095) (lf 1597547)) (node (lf 12751945870) (lf 5302181895) (lf 1153058409375531192) (lf 12751945870)) (node (lf 97318121824393) (lf 16040714383) (lf 3260715) (lf 97318121824393)) (node (lf 7583703087) (lf 8255152219) (lf 12214255651) (lf 7583703087))) (node (node (lf 13892968591) (lf 12685058221) (lf 1925227) (lf 126458199326806)) (node (lf 55528894308389) (lf 5436399625) (lf 2105593) (lf 55528894308389)) (node (lf 385069) (lf 123159329751244) (lf 3293521) (lf 385069)) (node (lf 3557187603) (lf 15101305037) (lf 16644333688) (lf 3557187603))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xed2271c48709c5 0x10341da46b185c2 0x101c27846b385ce 0x90235bc2710d6b) (w 0x44411646b9840e 0x1af61c483b68d77 0x1afe0d281a70199 0x202360c2e10775)) (q (w 0x133423446c383aa 0x1b1e26383b68d8b 0xe8a364c1fb0471 0x30406646cb8712) (w 0x154e2d585528d9b 0x1b3e31884ff09d5 0xed2368c43108ad 0x16d42ba46d38712))) (q (q (w 0x16862d585a08dab 0x1b5e12882530c31 0x91236cc4ff09ad 0x130c22046db852e) (w 0x1b7e14b82408dbb 0x1b5c30082550c61 0x1b8609e804c8daf 0x2ba371c50109dd)) (q (w 0x14cc05846e58a66 0x6fc0dd82368dcf 0x6fe0fd821c8377 0xf9c374c48f09e1) (w 0x145e28b85388dd7 0x15ea29cc11f046d 0x61418a85610b22 0x1bbe10582268ddb)))) (q (q (q (w 0xf9c378c27109dd 0x61428d85628de7 0x1bd609c82448ac7 0x13ba37bc4c50881) (w 0x101c1d446f98502 0x1804125861a8df7 0x94412486028dfb 0x16c42c546fd8dfa)) (q (w 0x19a400e45358a6a 0x92c32046698bfe 0x95432346ff8c26 0xe241d247018496) (w 0x1c1614082268e07 0x1362383c28f0321 0x3cc0bd470989fe 0x133c121470b81e2))) (q (q (w 0x1c3e26383a48e1b 0x10b22b0c5610309 0x100c37c47118806 0x3d412185e08df3) (w 0x81c382471381e6 0x1c560fd821a8e0b 0x188238bc1e7054d 0x94c30d471984a6)) (q (w 0x3fc10c471b849e 0xc5436a85a68e3b 0x1c8615d83008e3f 0x1574391c5b10a1d) (w 0x9fc0c84725801a 0x133c27483ac8e4f 0x12fa394c229045a 0x9e4393472b891e))))) (q (q (q (q (w 0x3439185768e4f 0x14343724723862a 0x862286c00d0a16 0x81c114472d83f6) (w 0x3141fc83e48e5f 0x1cce24c844a8e63 0x8da39ac271044d 0xa0c0c8473783f6)) (q (w 0x3fc220473984f6 0x146628d85188e77 0x146e1d084c30879 0x89c14681a50321) (w 0xa3610386b90452 0x54239ec20d09a1 0x8340c8473f81fe 0x1d0e1b884228e83))) (q (q (w 0xc1a3a2c1e702a9 0xb041d3474786e2 0x1d2e16083a08e93 0x143e288850f0019) (w 0x189a288c0c301b9 0xb0431e474d8582 0x1d4609b81908e9f 0x108a392c7250309)) (q (w 0xdc4180475386e6 0x15762ae81848eab 0xc022bbc5770629 0x3141f247578582) (w 0x1d661b8875687cb 0x3523adc1e70e7d 0x30c137475d80d2 0x1d7e1bf808e84df)))) (q (q (q (w 0xe823b0c49b0895 0x141c006476387d6 0xa5c27e45078a12 0x1d9615a82f48a13) (w 0x11323b3c4c70475 0x304068476985a2 0x22e035808a8ed7 0x134229dc5b30a75)) (q (w 0x2823b6c397041e 0xa4427e476f8182 0x234036837e8ee3 0x1443a34773810e) (w 0x1dde02f80888eeb 0x13da3bcc3d309b9 0x314068477b89fe 0x1dfe06080d88efb))) (q (q (w 0xc1a3c0c1e70551 0x9543bc4783809e 0x9b613684d08ef3 0x2d23c2c1e50551) (w 0x1b542c44787809e 0x1dda36ac411062a 0xa3c27e477780d2 0xa3e079818b0286)) (q (w 0x2d406080630039 0xa5c0a1825501b6 0x3cc15a804b0396 0xad417a835d01c2) (w 0x73404042f58096 0x1e2606080da8103 0x9540a181cb09f9 0xf3c07984dd049e)))))) (q (q (q (q (q (w 0x119423182f50096 0xddc071842285eb 0x1e361e784d68f17 0x12fa3c7c3550849) (w 0xe4c1d5479186ea 0x1e5612782408f27 0x1e5e10e84c5087d 0xee43ccc4c308ad)) (q (w 0x1e761ba83068f37 0x2323cfc07f01bd 0x1ac06a47a180f2 0x1e9625781908f47) (w 0x11621dfc399077d 0x130c22d47a78862 0x1eae21a84688f53 0x13b23d6c12508b9))) (q (q (w 0xfcc21347af891e 0x128416c846e8f63 0x1ed61ba83088f67 0x1ea41dc47b780aa) (w 0x1ee6016822c8f53 0x1a123ddc0c301a1 0xb841dc47bd85c2 0x1f0626682248f7f)) (q (w 0x323e1c4cd0451 0x68c22745198a32 0x1f1e02a83088f8b 0x3823e4c2e108b9) (w 0xa5438347cb80f2 0x1ae40e582428e0f 0x128427e47cd840e 0x116a3e8c2850f9f)))) (q (q (q (w 0x1f5617087d38862 0xa323ebc19f03e1 0x11c043428d8f9a 0x8bc38947cd8086) (w 0x1f6614284fa8e27 0x1f6e0c8829109f5 0x202361c35f0d85 0x3cc0a24081808e)) (q (w 0x12d624584b4828b 0xb4a17bc2b505ed 0xacc16a42d38566 0xb5e15982d685ab) (w 0x5220a1c0f30285 0x3cc0a3414981e6 0xbe615a82f8828f 0x47224fc489093d))) (q (q (w 0x924382411d81e2 0x125e24084968fbb 0x4b224ac4810929 0x3ac098412d81d6) (w 0x4be075812e8263 0xb2a102c0ed0409 0xab417542cb8556 0x41e074810685d7)) (q (w 0x12aa254c4830951 0x120c25344ab8906 0x10ce2428432894f 0x42a084c0e90211) (w 0x1454006410b81d2 0x142e285800c8a2b 0x612006c5130019 0x156c0c245138ab2))))) (q (q (q (q (w 0x6162af81848ab3 0xc52102c5650409 0x15d418a455b8ae6 0x15962bc83148abf) (w 0xc522b9c57b0629 0x165c21943158afa 0x15e62cd84328aeb 0x10ca2bdc5990865)) (q (w 0x16e427144338b2a 0x138e2db84e28afb 0x144a2a6c5b30a99 0x16cc2ad45138b66) (w 0x10ce2d984328ab7 0x1512296c5b50a59 0x16d42cf45458b6a 0x142e2da850a8b2b))) (q (q (w 0x157a2acc5b50ab1 0x16c4290455f8b6a 0x14be2d8852e8a43 0x15422a3c5b10a8d) (w 0x16c42b745518b62 0x15d62d885748adf 0x32291c5ab0a45 0x16ac0c2400d8b56)) (q (w 0x15962d58564830b 0x15fa292c5910a49 0x16442c7457f8b22 0x14562c885148b1f) (w 0x15aa2b9c5910ae5 0x15b42a5456b8ada 0x14f62b6853c8a97 0x149a2abc56d0aad)))) (q (q (q (w 0x15b429845278ada 0x15a62b685688a63 0x722b6c6610039 0xadc00e431d863a) (w 0xace159801c856f 0x722c8c5e30039 0xad400e45978cbe 0xae615c801c856b)) (q (w 0x7218cc3190039 0x181c00e43218642 0x166e32b801c8b33 0x722cfc64b0039) (w 0x193c00e45ab8cca 0x16ce31a801c8b63 0x722dac65b0039 0x187c00e45b78ca6))) (q (q (w 0x762e2801c8b73 0xc8a00dc01b0645 0x4c19145c58bce 0x5e00b83228027) (w 0x15b2191c5f90b89 0x39c2c8456d8bf2 0x165e2fb85968b23 0x15e215cc0f70571)) (q (w 0x3bc2bd457981de 0x10ce07784328af7 0x1662077c0ef0ae9 0x17c42cd45758bb2) (w 0x166e2f4859e8b33 0x16c22cfc5fd0b55 0x17842d945ab8bd6 0x16ce2f985b48b63))))))) (q (q (q (q (q (q (w 0x16e22dac5ef0b6d 0x16f400e45b78bba 0x16e607f8796803b 0x8622dec0ff0885) (w 0x1c922e2c0ff0dee 0x19a22f1c1ff03fa 0x1ab400980170036 0x181e09d846a8bcf)) (q (w 0x187e24f81ad09dd 0x18d627583af067e 0x18a2325c7070481 0x7ac153464f85c2) (w 0x187e30f84ea8ca7 0x21a32bc2bb0759 0x12fa32dc1c703a2 0xe2c391465f86e2))) (q (q (w 0xdc41844661871a 0x8b407c84408ccb 0x86a356c3a10986 0x82411346f78e1e) (w 0xda41b783148e47 0x26604c80bc86d3 0x1e9a05ec4910971 0x1bac25f4797824a)) (q (w 0x1f861b887df8846 0x5523f1c20904dd 0x128427b47e5846a 0x120424184ba8fcf) (w 0x3ac07481508fd3 0x1cc61cc87308fd7 0x304105839b0141 0x15cc2d184968fdb)))) (q (q (q (w 0x1fc610182388fdf 0x127a3f9c3e90741 0x6142b347f58686 0x1dc070418584ee) (w 0x1fde092845a8acf 0x12fa3fcc34309dd 0x8ea21dc1570876 0xf9c1d147fb8246)) (q (w 0x123c25c47fd89e2 0x200603580868fff 0xdbc211480380ee 0x120424184b8900b) (w 0x202610084c8900f 0x202e15782ab0741 0x12042ad859d0929 0x110a407c197101b))) (q (q (w 0x65c24a48118052 0x205614b84fa9027 0x146a40bc485087d 0x10c421f4819858e) (w 0xe9c1638660887f 0x115a40dc80b0746 0x8da40ec34f06a6 0x10c421e481f850a)) (q (w 0x204608088109043 0x208e19683310885 0x120440985630b49 0x209e198843c904b) (w 0x13aa414c2710549 0x120440b482b891e 0x20b601882b2902f 0x1662417c02702a5))))) (q (q (q (q (w 0x20c6009801b002e 0x10f2416c0f11059 0x1582419c481090a 0x16aa41ac1db03c2) (w 0x1a0c00d8013002e 0x1e5c1a8845a906f 0xb5a41cc1250862 0xf6c208483b8026)) (q (w 0x1fce1c587f2907b 0xf241d4483f8ae6 0x13fc27643c98726 0x123c1f3851a9083) (w 0xdfa421c84109de 0xdcc210484586aa 0x3d40788224908f 0x212e24584f69093))) (q (q (w 0x167a426c2d9078d 0x213e354801b002e 0x11ac23381cf0285 0x214e20480d490a3) (w 0x13ec27b81d30969 0x1fe63fc884090ab 0xada3d7c2710f5d 0x1dc04348578736)) (q (w 0xc041a7842090b3 0xcfc16b485b86ca 0xab4155830085af 0x207640e842090bb) (w 0x217e1448129046d 0xd361a6834908ad 0xb64180481d903a 0x218e0cd810690c3)))) (q (q (q (w 0xbd623382f508d1 0x219622f835b05ed 0x1e42433c50509b5 0xf54433486983d6) (w 0x1116222861e90d7 0xf02436c2c10609 0xdc4210486f879a 0x21ce1cd83c090e3)) (q (w 0x21d625182dd08ad 0x13c243bc6c309f9 0x12843b848798936 0x21f602f80b490f7) (w 0xe8a43fc2c10881 0x8da1f0c3db07c2 0x1342440c0eb01da 0x82c4164883886a))) (q (q (w 0x20b61d6822d044e 0x1414442c3d5084d 0x22261e883a8910f 0x198c15582ad0ea9) (w 0x944089822c8eab 0x202612f88089117 0x22361c983cb0781 0xc0a447c7550ca1)) (q (w 0x2dc212804f06c6 0xf34181c2ab055a 0xab402783049123 0xdd402b48938556) (w 0x103c2c686630a46 0xc4c0048005061e 0x14b405345238826 0x14187840f0b12)))))) (q (q (q (q (q (w 0x84c20983130016 0x2174291814b04ae 0x134c15582ad060a 0xaac3818893016a) (w 0xed418183d10c92 0x224432682af055a 0xf9c4054005911e 0xc0c1fe86488607)) (q (w 0xd640704005800a 0x6a408e43038856 0xac415687f68a47 0x217624c84f09017) (w 0x221a448c29909f5 0x10141e448878806 0x225603280b49127 0x187244bc4ff09f5))) (q (q (w 0x79415348998e76 0x227623884d69137 0x113244fc50309ad 0x1812399c73305aa) (w 0x44c11448a184aa 0xea61cb83a89147 0x2da452c4350899 0xab418288a7809e)) (q (w 0x94c44c48a98556 0x202c32c84710caa 0x199c31982b10556 0x199c26d88a1000a) (w 0x1433384d7000a 0x7ac1ba84bc8c67 0x196612984da8cab 0x1433385030c65)))) (q (q (q (w 0x202e1cc83c08c67 0x18ca44cc47509b9 0x16002866707aa 0xed2319c1e70979) (w 0x223a450c2af055a 0x93c26e4005800a 0x11342918448911f 0x1c5a455c4cb0a47)) (q (w 0x13c05d4717850a 0x1cae39584f0915b 0x133c457c297048d 0x103c29a80ae9163) (w 0xc4c0058009061e 0xee41da8005045e 0xf3432682af055a 0x263aa88a90ca2))) (q (q (w 0x136a005c4ff09b5 0xf9c41542ad87a6 0x1404275430f887a 0x4ec121431387f6) (w 0xde42bf85548a6b 0x15fe363823a86f3 0x5c009801b0b35 0xa443f147558cea)) (q (w 0xf0417988568fc7 0x1dc3704857878a 0x24c39246e185e6 0x8dc42f823b050e) (w 0x44c10482248e4b 0x22a61c483b8844b 0x22ce19883db0629 0x69408ec0310239))))) (q (q (q (q (w 0x181a0d2c44b0892 0x29428c4607886a 0x140427d48b58146 0x22e61348190916f) (w 0x22ee27784eb035a 0x213e3548013109d 0x2e22f1c5e30435 0xbec20e48bd87ae)) (q (w 0x7fc015850c917f 0xe7c10d821f03f6 0x23061e683c48a1b 0x181a24ec49d089d) (w 0x1fec084460788e6 0x157428a8547015a 0xf8c2be47fb8ac2 0x7541af84b49187))) (q (q (w 0x8ec02083b8896b 0xf3c05c48c5815a 0x17d4073828c918f 0x17d60f387ea81cf) (w 0xeaa3f5c2d90775 0x4fc3d543ab87a6 0x39e12480e68f57 0x1d82464c5f50bf5)) (q (w 0x9c427848cb8232 0xaa4466c3e7091e 0x38c467c423097e 0x1b821bbc1eb06ee) (w 0xdc425e46e180b6 0x234e28184d891a3 0x164246ac2511129 0x94405a806300ba)))) (q (q (q (w 0x37446485d70182 0x39c2ef8881050a 0x16461ad876481cf 0x17405a488188d2) (w 0x137e1ea84de9193 0x235e1a281af093d 0x3a407686f10431 0x100c28080e70bb6)) (q (w 0xe741d888bc8de3 0x236e1eb80b691b3 0x201246ec39d0762 0x93c435480587d6) (w 0x1e860f687a091bf 0xca41f748e180ca 0xcc419484be91c7 0x836106826e91cb))) (q (q (w 0xb52137c2d90f05 0x13c18440318062 0xa6c14e87de8f07 0x2d412585df0e6e) (w 0x175c1bb85bb00ca 0xdc410c82710bea 0x3a407680eb0bf6 0x1bc42f680e70bb6)) (q (w 0x3a6158857a81cf 0x15e2075c2b101dd 0xac421940ed8562 0xac624088b281df) (w 0x2322219c2511145 0x12043f745798496 0x16ee27f88428af7 0x7d60fa818703ed)))))))) (q (q (q (q (q (q (q (w 0x7de1c283170705 0x1fe218bc20b0865 0x3fc0df438389fe 0xfa41f58314870b) (w 0x175e218873a8867 0x8722edc8d701a9 0xe243a545df820a 0x17d628084f68bdb)) (q (w 0x10ca2fdc24d09b1 0x39c3a583a5116a 0x96c12e82368de3 0x1fbe17084568e77) (w 0xe1c32b47f98862 0x20c232bc3b50602 0xe409648318d32 0x210e1288226825b))) (q (q (w 0x22ce2af8589081d 0x130c15f84910879 0x23a61cc83c691cf 0x23ae05582030475) (w 0x29a476c1bd0955 0x23be07385070a56 0xc1a478c2511179 0x23ce16d86d30696)) (q (w 0x11b247ac1950215 0xdcc2e948f7895e 0x12bc27e48f986e2 0x11bc24587a491f7) (w 0x10f40cd84948f4b 0x23ba47ec4c30882 0x13c247fc0ab015a 0x6f425e49018806)))) (q (q (q (w 0x65c2bd4903836a 0x1e7a482c4b9097a 0x6ac45c479f8532 0x36c06780d103a2) (w 0xf405841ab81ba 0xf120e8c239046e 0xdec00948b9808a 0x140440a490786fa)) (q (w 0x1084194841e9213 0x141e07385069217 0x142a006c0e70019 0x39c330450b81ce) (w 0x146607385188cc3 0x1452287c0e70a1d 0x39c2b0451581ce 0x158e07385628ac3))) (q (q (w 0x144a2aec0e70ab9 0x39c2ac451381ce 0x206e073881a8ab3 0x20d2376c0e70dd9) (w 0x39c0c2483581ce 0x20960738824830b 0x1432392c0e70e49 0x39c2f1450d81ce)) (q (w 0x22d607388b48bc7 0x1a1a073c0e70ff5 0x1a523fdc3d30796 0x19aa486c47508ee) (w 0xf4c33b490f879e 0x14542aa812e9223 0x24562b285849227 0x14542b048e391c6))))) (q (q (q (q (w 0x134c3fd890e922f 0x24660328176921f 0x246e08485150a91 0x6c00980170b69) (w 0x146418a491d8d1e 0xaa41438834923f 0xb6c1804921854a 0x6b406a492386ca)) (q (w 0x3cc3a84925835e 0x22e645c80b68ea3 0x86410d80271235 0xb8c45a80ec9237) (w 0x142c372492785c2 0x24a608182188dcb 0x15da495c09311dd 0x1d02496c40d0816))) (q (q (w 0x4ce122864b0266 0xd0e1a183390849 0x112a325c2bd123d 0x122418d84490062) (w 0x47c2374031891a 0x24be07f81568e83 0x24c6234804b08cd 0x1cda499c48d0916)) (q (w 0x8fc3214935824a 0x24de0928154847f 0x624225811d0891 0xeda08ec48d0912) (w 0x12407049398156 0x11e02380e09277 0x142249ec2c10d31 0x47434c493f8916)))) (q (q (q (w 0x2506124862d01fe 0x7c24a1c6e50771 0x2d24a2c18d0312 0x1d924a3c94502e2) (w 0x251c233888d1266 0x122c07185d100ca 0x24ce4a2848d063e 0x13f414281d9054d)) (q (w 0x1a3c49989478916 0x1cdc46a862c9267 0xa1414b811f0c86 0x123424584fd08d2) (w 0x25144a380e30ba2 0xdc443087a4928f 0x58434c86a90582 0x24cc33a894708e6))) (q (q (w 0x12340c785f90312 0x18b2430c68f128a 0x9c44804933845a 0x25160ec84890546) (w 0x122c4a3c28509f9 0x25244a288609293 0x1c3638683c090c3 0x210a4a2c24b0489)) (q (w 0x122435b484384e2 0x7e40fd823e9297 0x112c07c81690432 0x123424482a3050a) (w 0x252c018416983b2 0x21d42ad403182d2 0x104c1f686a90b02 0x23420b4c65d08fe)))))) (q (q (q (q (q (w 0x11fc376880d094a 0x218435081d90cba 0xb741a68300847f 0x5a4347823f069b) (w 0xcc443086a10862 0x85c1d283a70716 0x1a842188441087a 0x19d4139827510c2)) (q (w 0x19d416081699296 0xc601886991296 0xc411fc9490545 0x76411f403183b2) (w 0x253612880b490eb 0x15b24a7c0310c5a 0x253c0b787b900ba 0x21d413888430416))) (q (q (w 0x158a018c0310c5a 0x175a0b7c27304ea 0x252c34c86750582 0x1a84103862d023a) (w 0x91208ec61510c2 0x18b22ebc6151282 0x9240fc811d0432 0xa5c2eb8245048e)) (q (w 0xb84373411d8062 0x1314101845b0a16 0x1974142823d046e 0x13f432188610d42) (w 0x4940aa805100a6 0x764245811d0c86 0xc443086a10c2a 0xba405687a88063)))) (q (q (q (w 0x7c40b88894823b 0x6240c6803103e6 0x7ce1e880b88063 0x51a2ebc0a30dc9) (w 0xf0a0a3c04302be 0xbdc1e3415f8096 0x2184018831f02be 0x190a0afc3cb0726)) (q (w 0x122c49f84fd103e 0x112a1e1c031023e 0xf0a0b0c16102b2 0xc408f845b098a) (w 0xf0e43086a105c2 0xc4246848902c1 0x57c1e1868282c3 0xf0e2b185ae82bf))) (q (q (w 0x6340c4814b03e1 0x7c40b0861483e3 0x1a0a0f8c69902c3 0x1f4c16c82e11182) (w 0x1a84018811f03e2 0x113a0f8c68f10c2 0x5a434c43cb85aa 0x38c02b416982c2)) (q (w 0x142c15483090a3e 0x19841c6816906d6 0xb9422086f1020a 0x197423f814b0582) (w 0x10c40af867503b2 0x7c43e987a706a2 0x218435081610d32 0x1cfc30a8031023e))))) (q (q (q (q (w 0x1a64018811f03b2 0x574499815f82c2 0x18b4140803102b2 0x92405a415982be) (w 0x6344308031028e 0x57c3168159028a 0xc60188861031a 0x10fa0a2c48b0ef5)) (q (w 0xdc420e414781fe 0x576160843c82b3 0x8da0afc1250fa9 0xf9c2f6416183f2) (w 0x63613882a282d3 0xbda0f8c1250f91 0x79c151443f8092 0x1cfe16083a48dcf))) (q (q (w 0x10f23d3c0f9089d 0x8da3d4c44110c6 0x145441a47b98402 0x1dbe107876e8f93) (w 0xb242204843872e 0xba43e948618202 0xcb421142e9824e 0x108a3e9c36b0612)) (q (w 0x218e1b582bf104e 0x21d62ae81230a1d 0x1a82499c1e7097d 0x14044254941824a) (w 0x253e0f182a29097 0x1a624a8c1970971 0x1b0435049538eb2 0x25561f584228d83)))) (q (q (q (w 0x255e2468489089d 0x153a05fc263017d 0x382131c12f0ab2 0x79c0c640818102) (w 0x256602c80b6831b 0x2d2347c84b0d1d 0x48c477484b80c6 0x23fc11c823d0406)) (q (w 0xe2436583a10052 0x13c41f386b50cea 0x79c4a482a304e2 0x24fc321865d0912) (w 0x1fac3d241238d52 0x17e40c4811f046a 0x17423f5c48d031e 0x48c1bb861511aa))) (q (q (w 0x1d7a091c68f0c5a 0x48c354495b80d2 0x104c4a588bc8247 0xec411f868f028a) (w 0x79c49f821304ae 0x51435481230c2a 0x2576056850e847f 0x1b022bfc8eb0afe)) (q (w 0x24fc32182350fd6 0x78c0cd865e8d83 0x1b042bf855d0cbf 0x197423f82870512) (w 0x1a3c10d8219004e 0x48c49f864303f6 0x124416383328aff 0x13842bb843306d2))))))) (q (q (q (q (q (q (w 0x10c41c484c90d66 0x158409780670152 0x143c2a785290a56 0x142c28385190a2a) (w 0x77c05680ab1236 0x1cdc11c81e303d6 0x197423f857f0546 0x864013823f0296)) (q (w 0x190c0fd868f0436 0x19e3548123127e 0x10cc28a80a50745 0x217c35985630ac2) (w 0x7ec347865d08fe 0xf5c05d43338712 0x1e94233816502ce 0xb6405583330d42))) (q (q (w 0xe2436986bd118a 0x252c13a82730cea 0x17e4245818900ce 0xec4209848d031e) (w 0x48c49f864303f6 0x19e11f81450d1e 0x66c1548419097d 0x4ac08e416783c6)) (q (w 0x124440c80a88313 0x141c48d892d0a56 0x105c05680ab0a1e 0x59c4a482a50472) (w 0x52c32e847f0d52 0x8640138067047e 0x190c0fd868f0436 0x1bb20b3c123127e)))) (q (q (q (w 0x11fc144829d100a 0x254a0c7c68f0cba 0xccc350846908e6 0x8e408f80ab0766) (w 0x1234245818f0e6e 0x1a3c205840d03f6 0x252c33a827304ea 0x19d41c488c50d52)) (q (w 0x190c0fd81671296 0x19c11f8123127e 0x17c3f6856c80cf 0x38c05a85d10086) (w 0x53410c41238d1e 0x5360fd82a30e6e 0x59e0e8800d0a6d 0x86401e8093004e))) (q (q (w 0x7ec38a86c90e6e 0x1744032894d0c5a 0x1a3c32e82a501c6 0x1aa20c7c0671292) (w 0x1a8423782d90e8e 0x1234245811f024a 0x24f4184423f8d1e 0x17442b68373062e)) (q (w 0x13c031806500ba 0xe1c3fe43338d1e 0xe6c3b7448b8912 0x29416183a68a53) (w 0x14cc068850b07ce 0x24432e80b10182 0x174403b87728123 0x104c018831f01c6))))) (q (q (q (q (w 0xb04356457f8d1e 0x48c39a82a48bf3 0x92435c8243050a 0x48e0338683040e) (w 0x81e03387ed0d05 0xe9c34c82bb12ad 0x8dc01e892b0e92 0x19740fc82230472)) (q (w 0xb0436e42238c5a 0x46c34c86a18e96 0x7c111822b01f2 0x122431684f107ce) (w 0xbcc4a082368447 0x123426883c703f2 0x1fc2246c0670d06 0xe8416188ef1256))) (q (q (w 0xf9c32e83870916 0xe82244c48909e2 0x1224246448b85fa 0x81c111856d006a) (w 0x48c321862d1292 0x18b2103c6150c5a 0x1e1c11f42238502 0x14402987c8847f)) (q (w 0x54c0a882010406 0x8b407c823f046e 0x81c4a4865d08fe 0x18b409186430446) (w 0x133c1e341238c2a 0x1a0c023893b048e 0x17c3af404780ce 0xc418f831b00d2)))) (q (q (q (w 0x14a42b6868f0826 0x226a103c0670d06 0xa5c023422381c6 0x252411185d1040e) (w 0x1cda023c68f0c2a 0x190c12b8949047e 0x18540918213008e 0x223433a4047828a)) (q (w 0x19c34180470247 0x94419980b4808f 0xc6c4ad4145808e 0x1a3c2098031063e) (w 0x194c354403180c6 0x15b401885d101c6 0x1cdc01e82710122 0x190c0c789490d92))) (q (q (w 0x18b4023868f127e 0x422018c067028a 0x28c1d281bf0582 0x150c0e88003013a) (w 0x6d42ac85130a66 0xc402e857f054e 0x9d413986c90e6e 0x190c0c7894903f6)) (q (w 0x11fc0a2862d127e 0x48c023814b00ce 0x143a018c0670d06 0xd2c25e4047814a) (w 0x1dc2df406786a6 0xed401f892a8123 0x27600483890d7a 0x406010810102ad)))))) (q (q (q (q (q (w 0xe82091c0ad0a31 0x13220a2c2c7104e 0x16141f6418f87be 0xc441f642078aca) (w 0xb1e1c4873e847f 0x1e5c4758483123d 0x984102431b824a 0x55c0da8130863f)) (q (w 0x1040a9433382a6 0x42c0c0820488ff 0x5540bf81308913 0x42e19988f50216) (w 0x13220bfc4b90d4d 0x1524085448d89c6 0x14a628585150a9e 0x14ce0a988f502a9))) (q (q (w 0x159630d89090c49 0x87a2b6c5150409 0x13e2081c2750206 0x18ba2bfc4af0532) (w 0x154408545d18c66 0x18562ad85770a86 0x18b626482330a65 0x3b42a185570215)) (q (w 0x1f7431d40ef81de 0x13241ef86148c87 0x3be294809b01de 0x3b42a483df0c59) (w 0x2ac28c8515062a 0xb6c17e82e101de 0xfc19680090712 0x185628b80ae81df)))) (q (q (q (w 0xed435e82c301dd 0xb6c48f40ef8712 0x3bc1d2462d8586 0x3be16383890746) (w 0x1a9c32ec1e70fd1 0x1912077c0ef0ceb 0x97c26446838fba 0x1a66010882e8d1f)) (q (w 0x1aa6010802702ad 0x13230ac6151069 0x1be2356c07700b2 0x1ae631d86b38a02) (w 0xa04360c6e30d21 0x121c24284c88da7 0x1aa40f386d28dbb 0x1f2a39ac3e7013a))) (q (q (w 0x79c341475f8532 0xd241a884b88edf 0x3ec13a821e8f93 0x175e05285d68fd7) (w 0x14a601482c10a51 0x16e410f819d0929 0x24372449581fe 0xfc2eb47fd807e)) (q (w 0x1dc02645d78012 0x17f439c86c09033 0x242434446c18062 0x3f437248278c7a) (w 0x55a417c03f0012 0x7f43fe80250c2a 0xe9401f882f043a 0x185635e8389076a))))) (q (q (q (q (w 0x1b023fec5010d21 0x113c24782fb097e 0x10bc15d83e7104e 0x3e41c483df0992) (w 0x76e0ed81b301fe 0xfb42c082db0ab5 0xb8407546c1865a 0xf7c0ed84c90aba)) (q (w 0x241c482730d82 0x3a2075c0fb01fe 0x76e16d82e10ae6 0xb6c0ed85730919) (w 0x874075821a905f 0xe8c1d2861503fe 0x3bc33a8389076a 0x1856198849681d7))) (q (q (w 0x14a244dc4030d11 0x8fa294c2e105fa 0x175c075423f8616 0x23d635e8389076a) (w 0x7940f3832906f1 0x9c35483090666 0x14a41d0809d0042 0x241c482db05c2)) (q (w 0xed401f80eb0126 0x3ae47a86bd0712 0xcb431680e9031d 0x6fc1d183a501fe) (w 0xb841c481fb0dba 0x1cdc0a7830883cb 0x15f41f682870652 0x3fc49384c907be)))) (q (q (q (w 0xe7c2c381fb0712 0x544090855c86f3 0x4840dd81c291eb 0x138407388350512) (w 0xe8426482bd0c5a 0x129c0f28379124e 0xe2436e82db05c2 0x7ec28c85af0a2a)) (q (w 0x1c920ddc0fb01fe 0x3f40df41c3824a 0x14540f240fd814a 0xbf43f241e581fa) (w 0xde40f383a10546 0x14641c481bb042e 0x2ac05681e501fa 0x9cc41a88f48377))) (q (q (w 0x7960fd821904ea 0xe240fd86dd0376 0x2b407e85150a1e 0x53c39b41bb8156) (w 0x129e17e815686f3 0x3ba0ddc0090375 0xe241da81bb013a 0x18ba270c0eb0d7a)) (q (w 0x1aa41d081e70e6a 0x6ec07784e10052 0xe2407586bd076a 0x9cc36e882e81d7) (w 0x10741f4850d042a 0xbf417d82bd02ae 0xe241da803f0012 0x22d433a84328377))))))))) (q (q (q (q (q (q (q (q (w 0x240dd83a1074a 0xed416d86bd007e 0xa8428641bb8712 0xfc00482fb0842) (w 0x22d43538432842b 0x241c48215074a 0xe8210ac2db007e 0x79c10a84e1917e)) (q (w 0x1a3c10d42158712 0x76c31681ff105e 0x22d41d2868f8712 0xe241f483eb0866) (w 0x8540dd472585b6 0x3ac1c486bd076a 0x132412f89208377 0x20bc0ed85730836))) (q (q (w 0x8cc36e82db0612 0xed40f3862f0ede 0x84013815702a6 0x241c486bd013a) (w 0xe7c07583eb07d2 0x2720edc1bb01de 0x8561c483a10052 0x6ee0dd80ef03b6)) (q (w 0x145428781e50dc9 0x1af41c483b5007e 0x1cfc05280a30012 0x6ec1c480ff102e) (w 0x99c150842083b7 0x153409882350132 0x20941a4859d0a76 0x6d401f880f1026)))) (q (q (q (w 0x130421881e7032e 0x21844088153098a 0x27401080270202 0x3ac00483e907d6) (w 0x1af40ed80ef0376 0x3bc10a8389076a 0x1c1c27d409983b6 0x13ac2fe86450936)) (q (w 0x1a3a04ec7fd0062 0x1ce442e40eb85c6 0xd7c25a84af109e 0x37407084fd018a) (w 0x1a6c2fe8645052e 0xdc18340ef8062 0xaf4171862c832f 0x3841af84fc836b))) (q (q (w 0x76e40a863a8377 0x35210ac03b08fd 0x213c204823380e2 0x12bc1af87390322) (w 0x13f406280c3096a 0x191414b80dd01c2 0x54a133c0310bfa 0x8541dc803d006e)) (q (w 0x162420a840e842b 0xcb42bd855f097e 0xe8c1d283e10fd6 0x106e0f380670cba) (w 0xc9c23fc32f097d 0x14ee47282068983 0x10a41b1882b097d 0x18b6201854d83ce))))) (q (q (q (q (w 0x1ce4374468f83b6 0x128425a84af0976 0x17bc14b84fd01c2 0x1cd601885010c76) (w 0x13f4070835f1239 0x140431d82970812 0x79c1ec868f0e6a 0x1624260855e8d1f)) (q (w 0x19c004868f081e 0xf6c29d44c183ce 0x13041d0453b80ce 0x79c00483890a76) (w 0xda423f83148983 0x12fc197857a86d3 0x3ec10b82a90832 0x19741b488b5042a))) (q (q (w 0xe2420d81e700ce 0x85c10a447f8816 0x10cc20b88b50552 0x19c32e847f0742) (w 0x13041c4841b03ce 0x99c04c80090cba 0x106e028830684cf 0xb2415881ff0a31)) (q (w 0xe8c1d285b9043a 0xd3c4a1447f81fe 0x87423f82c903fe 0x3fc0048389074a) (w 0xf6c49683ec88ff 0x161c16083a11046 0x29405188b50a1e 0x3fc40b821508fe)))) (q (q (q (w 0x264004838904ce 0xee4055850684cf 0xcb41f686c10b02 0x27e055809e88ff) (w 0x3ac260c0ab0771 0xcb423f892d0a1e 0x3f41d183a507c2 0xe240fd88c50dba)) (q (w 0xa1c1bc830681d7 0x103c2be834f0696 0x3b426483e30b26 0x1b740f280fb0386) (w 0x28c2878515116a 0xe240fd88c501d6 0x99c04c80fd0012 0x10cc15e83a081db))) (q (q (w 0x1b7449688b5081a 0x3f407580a30a1e 0x3b41c481fb118a 0x3ae13380990012) (w 0x28c28a850f03c9 0x231407580ff037e 0x99c0fd80fd0dba 0xee2075c0090712)) (q (w 0xc5429b834f015e 0x241c488b5001a 0x42a006c0a3014a 0x3b61dc87bf05fa) (w 0x22ca07ec5190136 0x105c152410b8012 0x81418f825d0216 0x15242aa80fd0006)))))) (q (q (q (q (q (w 0xf840048573062a 0xe241d183a5065a 0x942a9833281fb 0x2bc37285370056) (w 0xd4c1dc84570136 0x131400480fd069e 0x122204dc389074a 0xd2c20d40af8a92)) (q (w 0x8540578573069e 0xcb404d80070002 0xe241d183a507c2 0x26e07580990012) (w 0x3ac31587dd0c81 0xcb4459409b8136 0x3f60f3853a815f 0xd4c41386330139))) (q (q (w 0xf9c00480af0696 0x2641f0809b0dba 0x26e1c483a3074a 0xd3c1a581970771) (w 0x14cc01e83b8813b 0x15cc2a482e300a2 0x233a04ec001013a 0x105420b80ef03ce)) (q (w 0xe241d180af87ce 0x3b204dc0990136 0x3b604985490aaa 0xe2437285290771) (w 0x190a077c0290012 0x3ba085c5650d66 0xaf404e857301da 0x3b600483890052)))) (q (q (q (w 0x15b439780f90429 0x60c36e8249012a 0x3be1c480ed0012 0x42a0c1c64101d9) (w 0x3b41d0410b81d6 0x12843178633082a 0x18ac30d829709fa 0x3b6205840d0712)) (q (w 0xa4205840d01dd 0x3be205840d0306 0xe2407780af0741 0x26404d810b01da) (w 0x14042a6409b81d6 0xf9c057c6250c5e 0x17d2076c3890746 0x1a8c39380ef895e))) (q (q (w 0x1a4401884ef0bfa 0x79c033410b8ffa 0xd3c1a987ad0216 0x42c33a88b28217) (w 0x60e05587f08217 0x1464015802502a5 0x42c076419791d6 0xe9419683e707c2)) (q (w 0x3b600483890746 0x2ba085c0210611 0x2be07586250806 0x12fc0ab848f0f4d) (w 0x1a2c21a869103ce 0x1efc17e86b30d12 0xaec1c483b305f6 0xee407588fe8387))))) (q (q (q (q (w 0x70c01480090712 0x3ac04d80ed0132 0x3f2076c0af0132 0xe841f386d30cba) (w 0xc0207ec3890012 0x3b407e41c38696 0x642057c0af0132 0xc414640ed8062)) (q (w 0x646018873881fb 0x1c1a0f2c0310e4d 0xc43ed42058062 0x4e018801284cf) (w 0x6a00bc031002d 0xc441d401b8062 0xbee01888ba851b 0x6aa18fc031120d))) (q (q (w 0xc43a841ab8062 0xc601881328667 0x12e425f81b70955 0x7c624181f08267) (w 0xde64758699014d 0xa41f0c00911dd 0x106c15e809c8837 0x102c00480eb0712)) (q (w 0x20ba22bc0af0132 0x60c1dc8287057a 0x115c055847f812a 0x102c04d80090712) (w 0x132222bc099015e 0x20d427182a70462 0x24841bc82319012 0x10cc2b9853101d2)))) (q (q (q (w 0x115c1d0841707d6 0x103400480eb0712 0x26c05786750816 0x8c40cb44578132) (w 0x15cc04e80e91242 0xe9420b83eb0866 0xe2433a84570746 0x103404d800901d6)) (q (w 0x27605780990816 0x8c6004869911dd 0xfac0cb81f10629 0x47411883a3074a) (w 0x102c04e812511d6 0xe2404d80af081a 0x26e00480eb0132 0x14c43df8093014d))) (q (q (w 0x2760148009062a 0x16da057c6430c49 0x8d40a8411d8026 0x7c61448560832f) (w 0x26a118c5ed0135 0xb0441944578582 0x514430831a8913 0xe24218883905d2)) (q (w 0x127a0a2c09b0012 0x3542788345124a 0x12842e842e98502 0xba430d829709fa) (w 0x3ac11883e7082a 0xc6e04c809b086e 0x40608088131021 0x110c0cec19d04ed))))))) (q (q (q (q (q (q (w 0xc240c1814f050e 0x23b43198101014e 0x248422b83a506f2 0x14c42b485a30b5a) (w 0x105c1f584330ae6 0xc6c0a28231082a 0x2641c4840d0816 0x26604d800901d6)) (q (w 0x406009801b0b61 0x16ca0a2c0f10451 0x53e009801b002e 0x9de31283e705d1) (w 0x10a418dc3390c3d 0x9dc1bcc50109d6 0x8c41f384370132 0x26c24480eb0136))) (q (q (w 0x26e0fd88c48133 0x22d2075c34f0385 0x5c08e41c38136 0x3d40a2411d8036) (w 0xc614b8030828b 0xa5c44a887701c1 0x129422e42318af2 0x9de49380e90252)) (q (w 0xc36185830d081d 0x115e009801b0ae9 0x1fd2244c29901d9 0x8b427684ef021a) (w 0xe240e144e39116 0xa2404e812e8387 0x29c003818311d6 0x1034496852f0aa2)))) (q (q (q (w 0xca04ec0290816 0x13c479403380d2 0x11cc4524529816a 0x246c0ca82a28a63) (w 0x115409745338432 0xecc11c823b0512 0x3943c884a888ab 0x66c11a82a908ba)) (q (w 0x86448d8533032a 0x9d42b0445d83f6 0x92c11844a984e6 0x1154143848c8a6f) (w 0x1c04a81830772 0x25600480a711fe 0x60c11e80410835 0x27419784bf053e))) (q (q (w 0xee430b87430832 0xa4004821311fe 0x26436583890742 0x2b417183b8813b) (w 0x26404e8602814f 0x18f4140888a813b 0x84c47f847e847b 0x1b2c1d080290012)) (q (w 0x23fc1dc81b50712 0xe8401480090426 0x27411e86cb0712 0x79204ec40b0bda) (w 0x514445823d9122 0x106e25a80e0865f 0x99c23fc49b09d9 0x1404246c89103ca))))) (q (q (q (q (w 0x264359860c8a93 0x1f0c273844e8a9b 0x944089888b065e 0x140411e84e2865f) (w 0x514197868909c7 0xe8415d854d04a2 0x1f741c4809d0bda 0x1ac036849e813b)) (q (w 0x23ea197c0d509e2 0x134c46e454d8532 0xddc2e1856180ca 0x191404c86030826) (w 0x15440e180948acb 0x24b42b983150a5e 0xaf4205840d0712 0xe8401480050132))) (q (q (w 0x15962b283890746 0x13ac24787e70971 0x100c21483630c8a 0x15b62b2863b0a02) (w 0x15e627788910321 0x17c444d857b8a02 0x16b62b285ed0d12 0x193c21a83330f49)) (q (w 0xee413d828305b2 0x177420188ff09de 0x7ac02b43338a02 0x16ce04c806711e6) (w 0x26430083330c49 0xe8c1d08029000a 0x15b42b28389013a 0x9d42ae43338b5a)))) (q (q (q (w 0x9dc1dc845d04e6 0xf8c264845501d2 0x16bc04c85b31166 0x70c2c9830d0a1e) (w 0x141c29f851d03f6 0xe2404d85150aaa 0xa6445b40e98146 0x9ec14185fd01da)) (q (w 0x1ff4348840309de 0x16b421b833301d2 0xa400285650ada 0x3a61c483a30742) (w 0x8c213bc5370c2d 0x8c611786010dfa 0x644009806910a5 0x22f412585d90aea))) (q (q (w 0x9ee1af81d50d86 0xd400b83250019 0xe7406080c504f6 0x13f41af822f0762) (w 0x104c14b80dd01c2 0x134c36582310816 0x644277400d8132 0x26429b860c861b)) (q (w 0x3a404e800d1212 0x2760108664801b 0x30c2df875f01d9 0x14e40eb40e986ee) (w 0xa6403c8201050e 0x77c2df85630942 0x78c25c80ed03b2 0x185c06187df06ee)))))) (q (q (q (q (q (w 0x249444585d90c06 0x13c406882e9091e 0x26400284330502 0x105c20a840d07ce) (w 0x1ae4100c7dd001a 0xe9408580948667 0x16342c7852d0aa6 0x103c194832d0b12)) (q (w 0xf6c04c83891166 0x8041998005001a 0x42e1cf8300812b 0x142c28f85b30c2d) (w 0x26408587030586 0x22a405580ad0696 0x944294410b869e 0x1400680950216))) (q (q (w 0x44c29840958666 0x2563ee80948217 0xaa425f82870339 0x21a0cec1eb0ca6) (w 0x1e4043420183da 0xe7403188da8653 0x26430084d30762 0x2543174333812a)) (q (w 0x6443d180ec869f 0x170403b80e10532 0xccc2db834f033a 0x15a40d580c30182) (w 0x103420a84170866 0x187400683e70c4a 0xc320cec0950bba 0x15ec0ce430d8a02)))) (q (q (q (w 0x2542ee800d07ce 0x186c04c8230833b 0x27a04ac095033a 0xac2878183017e) (w 0x7ec0e1821d074a 0x27e29e83890136 0x12f412d81c10515 0x2fe0f586530552)) (q (w 0x67604c85610c05 0x1ac0e1c0c301d9 0x8c60c880d501a2 0x191405f819d0b85) (w 0x27c20a84170ad6 0x103421983eb0aee 0x341ed80950012 0x314048827a833b))) (q (q (w 0x38427e80bf0182 0x176414b82770356 0xec41ce853709a6 0x15ac20b841507ce) (w 0xfac2bb809f033a 0x254004840d0866 0x24604c800d07b6 0x26430685370c75)) (q (w 0x22d41d240bf8122 0x22cc207832d0b26 0x27c2c1419d87b6 0xf6c0ce823f0b0e) (w 0x2404dc3890136 0x2540068091017e 0x27e2a181088123 0x78c2d086150971))))) (q (q (q (q (w 0x81c29d858506a6 0xcb432282c107da 0x3bc31f40bf87b6 0x2fc18082e1061a) (w 0x1784280842906c6 0x244004841307ce 0x2fe0488909001a 0x244209809b0019)) (q (w 0x25405f822f000a 0x13c41a28072801b 0x354116810d065e 0x24614086bb1116) (w 0xb04392409584a2 0xe2439282db0de2 0xe2427083b48137 0x81e26988d8817f))) (q (q (w 0x185a12dc6fd0826 0x13c4068892501d2 0x3a62ec86010502 0x9de20984d311e1) (w 0x18ba0dac1b50749 0xf9c04c80e904ee 0xe741d8800d017e 0x4d403e804c81d3)) (q (w 0xe7c04e88ee84ef 0xe241da803f0012 0x26405f825b0156 0x2407481b50d7a) (w 0x2ac1f48389076a 0x3435e80bf04b6 0xfc05f809b0132 0xe2400486bd076a)))) (q (q (q (w 0x3040d5409b801a 0xe74478860c813b 0x7205fc4d30762 0x19403185cd062e) (w 0x26405f40e980ba 0x1d2c2a4860e817f 0x51427141b58bb2 0xe2405f81b504a2)) (q (w 0xed20dac09b0132 0x126c22784350c9e 0xe8415d874d021e 0x99c04c86010712) (w 0x177431285011122 0x6d6006809b036a 0x2fe04d86b3017d 0x189212dc8910619))) (q (q (w 0xf9c05f85dd0af6 0x24a205fc09b036a 0x128432a41b584ea 0x1a2c2e5846d0d22) (w 0xb840ba806502c6 0xec41ce83d7016e 0xb6404c860d09a6 0x341c483b5040e)) (q (w 0x9c437141638136 0x96e201825a840f 0xc3213dc20f0a69 0x140412d40ef81de) (w 0x23b4144873684b7 0x100c07743338956 0xa9432a80e4868b 0x13ec138859f050a)))))))) (q (q (q (q (q (q (q (w 0x64008801509de 0xb8416d833304b6 0x22d42d785010806 0xfc052850b0a82) (w 0xed42eb80a30012 0x3435e81630712 0x115a04dc09b017e 0x5c08040e5802e)) (q (w 0x24103850c8203 0xe941d1803f07ce 0x3435e83b50712 0x2fc1c4809b02c6) (w 0x26e25284bc801b 0x2fe14481df054d 0x6440b1c7bb01d9 0x60c0dc812e840f))) (q (q (w 0x1740bb434f91d6 0xb0c325435f826a 0x2721f6c2ab07c7 0xdc18244158032) (w 0x3b201bc2e30772 0x10a610284178a22 0x87410d81990211 0x4ec22c869e8333)) (q (w 0x11562428483023e 0x1a5a0aec15d0d2d 0x1fbc34f82c10216 0x3430984850906) (w 0x1a5a085c2bb0132 0x7e408588331146 0x184c24284870992 0x3431583890132)))) (q (q (q (w 0x264309862b04a2 0x7e4121410b801a 0x13240fd864108aa 0x42c2428389090e) (w 0x1bfc00680990c26 0x121c26481fb0132 0x3408584850712 0x266440846a801b)) (q (w 0x11dc469410b88ea 0x84014866483f3 0x115623a84d88487 0x179a22bc3f30bcd) (w 0x3b222ec37b06fa 0x38c3a9446d8fc6 0x1a4c1f3837889c3 0x138e2f6800d086e))) (q (q (w 0xe741d8841311e1 0x7240bb44e389c6 0x19a427e8063039e 0x8b40f288c90532) (w 0x1a7408985ff062e 0x18c3344177801a 0x5da0e7c8c9016a 0x16c401417789c6)) (q (w 0x1436140822c89c7 0x8943e0876101d9 0x5ec0be81c503ca 0x8f611e822c844b) (w 0x8b2236c1e508d9 0x51411e451d83ca 0x13ac19c842c847b 0x127c42045298c3e))))) (q (q (q (q (w 0xa6444b449f8706 0x3c424f81e50a5b 0x14e60bb850d021a 0x896089870b0449) (w 0x18c02e82b90e65 0x11dc0898317044a 0x5de0bb839d0a72 0x3b20d9c1b301d9)) (q (w 0x89c1168209021a 0xae60f784e2844b 0x4a6252812908b1 0x11661f984010035) (w 0x340bb886b0c61 0x18bc327875889c7 0x3431884ff08aa 0x5dc31384e30c4a))) (q (q (w 0x138c23b870889c7 0x5de0bb800d0c62 0x1b5a187c30f0741 0x5de00681770296) (w 0x642271c4b309f9 0x12b42fa453983a6 0x1a740b483788a77 0x115e20084568a7b)) (q (w 0x47229fc86b0d21 0x73a2a0c3f107fe 0x13f204ec5ff013a 0x8ea0e7c0e1096a) (w 0x13d43624549823e 0x11d409d8535048a 0x22d44918432848b 0xb0405383a509eb)))) (q (q (q (w 0x14d61c4874b0712 0x5222a9c04f0f39 0xa442884149838a 0xa4e14982468a23) (w 0x13622aac2970f29 0x95422a456188ee 0x15a62a8892c8acb 0x22f22b6c0e3108d)) (q (w 0x160e1d8839d0a02 0x1a4a2c2c0e30ca5 0x17522c4c00d0a02 0x14d22c6c0650ada) (w 0x163405b45358cce 0xf8c27a83a08b1b 0x28c205840d0712 0x13d60bb8389014e))) (q (q (w 0x1efc4968551069d 0x29c38182bd07c6 0x34333814b0712 0xe922d0c40b081a) (w 0x168405680ab07c6 0x199c206840b09ea 0x16321f1c00d0712 0x104c1eb83e3001a)) (q (w 0x1c041d8839d0b12 0x3b21f1c00d0b06 0x147a2c1c1ef03da 0x92c04e45458a8a) (w 0x8fc0ce409d8806 0x199c0bb83890e96 0x29c45a8587001a 0x5dc1c4809d0c8e)))))) (q (q (q (q (q (w 0xb1c00686930cce 0x205429a8646813b 0x6760bb800d07c6 0x8fe1438289122d) (w 0x11ba04ec19d0139 0x17fc12d419d8eca 0x1a4a163c00d0d26 0xf5c2c645359212)) (q (w 0x7c22c4c413073a 0xec42c441f1850e 0x27604e82c7001a 0x352163c4030619) (w 0x11fc076430d84e2 0x17fc44885110322 0x3404e869d07c6 0x10aa1f1c4ff013b))) (q (q (w 0x10c4187447f87aa 0x18fa187c3890582 0x18f22c4c8150aca 0x205412a8561061e) (w 0x16261f1809d0b12 0x95443584550d15 0x21ac2b086888b1b 0x16362c6830f04aa)) (q (w 0x14b416081910b75 0x14b612a84550be6 0x954296890d0e11 0x1ac2296c09d07c6) (w 0xe24117800509ea 0xf8c2c4852d0b1a 0x1bcc10d44f5813a 0x7ec1c484f50746)))) (q (q (q (w 0x5de0bb83e30b12 0x21421f1c3730f8d 0x1f407644f58b22 0x16261fc84ee8a5b) (w 0x35406280710bcd 0x834076458d81a2 0x1d2c1f384ee841b 0xa4614884888b23)) (q (w 0x332244c24f09b5 0x15fc0c841af835e 0x1686090875a89b7 0x8322d6c24f0171) (w 0x836278849b040a 0x16ce24c840909d5 0x24d22dcc4a10c65 0x126c34d45d1850a))) (q (q (w 0x99c14185911082 0xe242fe88970532 0x16e62dc877a8baf 0x16e22f6c49b04cd) (w 0x175e2eb85b986e2 0x183c256830f0c21 0x21041fc849b01ca 0x99c0c882fb0706)) (q (w 0x17643bd889703a6 0xb5445545d78bae 0x11c407a80111106 0x6442c4891c8c3b) (w 0x12b42d9861d058e 0x11c421a82f5095e 0x17bc26d8590858f 0x10b22c4c3890d12))))) (q (q (q (q (w 0x13ac30f833907aa 0xe7416385890806 0x49c0aa42c78bae 0x100c442412780a2) (w 0x21042f68688885b 0x215425981910b22 0x10b41c485ef0ef6 0x13aa163c5d7058e)) (q (w 0x123c499431b8636 0xa4e09f8292885b 0xb1a2c4c2d50a45 0xd5c2a042c789fe) (w 0x13fc1bc842b0ef6 0x118436d437987aa 0x1eaa2a0c29709f2 0x106c2844591895e))) (q (q (w 0x126c0b1441b852e 0x1bc1e545d789e2 0x19a20d3c071034e 0x128428443cb80b2) (w 0x79c29a88d10bdb 0x96c45e45358d5e 0xec41ce853504ae 0xb1e16386190bfe)) (q (w 0x1fc03e81d50339 0x67612586f480fb 0xc2157c2af0cc1 0x93412240318496) (w 0x8964248224848b 0xd3a03ec1cd00f9 0xaac1b441cd800e 0xaae14086ee849b)))) (q (q (q (w 0x111c416800f05ad 0x89c27884cf075a 0xb5e140822d080e 0x8321a7c3cd0171) (w 0x1fa4126420d8322 0xdb4029891e849b 0xdb612a84de86d3 0x10a219ec33d09d5)) (q (w 0xc1226fc2050f96 0x12aa182c30106d2 0x21406d43698786 0x17c33486cd0182) (w 0x175414080b700b2 0xfb4182408581c6 0x21c41d9840d0816 0xec420983d7010a))) (q (q (w 0x2ac33386ab073a 0xa043954085815a 0x17fc246853c860b 0x31406e43c38a02) (w 0x9e613c87228a6b 0x3b427681a90459 0x11e42bf814503ca 0x94c27f84d904f2)) (q (w 0x187627f848c8a7b 0xb1c12981450a7a 0x18ae14c84e28c3f 0xb1c34e816905d1) (w 0x92407e41698c3e 0x17c05b40fd8bfe 0x6c416a81f50493 0x139408c81a7089e))))))) (q (q (q (q (q (q (w 0x1534182846d0812 0xec41eb8371091a 0x1abc0f385ff073a 0xb1c140861f0c32) (w 0xee20b4c169086a 0x1a941c482e1010a 0x1abc07e864702d2 0x21630f82c70c32)) (q (w 0xb1c042853d0d25 0x1a4c2f782c70c3a 0xb1c30f83c3010a 0x1a7c1878696810b) (w 0x95422a856102ee 0x57207ec08509fe 0x8920aec481090a 0x274042416983ca))) (q (q (w 0x21600680fd0d56 0x27612584cd0481 0x178a07ec0e30b99 0x40e081821f020a) (w 0x12fa0d3c07b01c1 0x3b20fac19b032a 0x1bc0d941c7838e 0x34406a84a90186)) (q (w 0x40a00fc01f0a2a 0x32404341038952 0x89602d88188367 0x90613882a10e55) (w 0x2b411d80410775 0x5c00d82b28083 0x2b616882cd0646 0x166a163c2d10565)))) (q (q (q (w 0x34406a80690182 0x101c1ca83e481a3 0x3fc07d80e6860b 0x11d412285fa81cf) (w 0xc3e1428828848b 0x39a1c4c407065d 0x39e117800503f6 0x7b403c829903ad)) (q (w 0x75e11884af026e 0x24283852b0151 0xeee1c88938872b 0x75a1e1c2e30ee9) (w 0xc7c21243e5880e 0x79c0f585be863f 0x9ee125827a88ab 0x552242c0510a29))) (q (q (w 0x1dc044415580aa 0xf441fd8426891b 0x158612a88988a7b 0xab22f1c1fb0e39) (w 0x1ebc38e45fb84aa 0x11aa30ec1fb028e 0x101448e45498a92 0xbe41b0440587ea)) (q (w 0xd861e8842685f3 0xa441a82150a29 0x87c26381fd03fe 0x3fc40b871d0b8a) (w 0x145602c85b6842b 0x198c34d82150c5d 0x78c0f8421583ce 0x64230fc2a9054a))))) (q (q (q (q (w 0x101c2ec832f0ebe 0x190e30b83770b7e 0xfba325c40705d1 0x1a3e4118661922a) (w 0x199234cc0590169 0x1ad2359c053058a 0xe5235cc4070bb6 0xeec09146bb83fe)) (q (w 0x1b1c02041239142 0xeec45085190246 0x128c17386d08247 0x3fc25385c48d7b) (w 0x192c138862f042a 0x10e40a842158d72 0x48c13081310992 0x169c2d785590aae))) (q (q (w 0xfc35982e10956 0x124c0e083b5076e 0x90431989330546 0xf7c1da821503ce) (w 0x240428661071e 0xfe20e83e70842 0x48e2de864b0c5d 0xfc198832d1266)) (q (w 0x1c7201fc675083a 0x18bc13883b5098e 0x101c17486b9042a 0xfe321803f06e2) (w 0xdbc19583270245 0x4c610a86568247 0x1acc1da83910a31 0x4c431983510786)))) (q (q (q (w 0x10741f383ef0b0e 0xc441858009010a 0xfe321803f06ca 0x2a2098c6830c5d) (w 0x125438e82c503fe 0x192c138862f0b8a 0x251c15141ff8d72 0x101c10ac4a10482)) (q (w 0x16740ff81e70c66 0x19842ad852f0846 0x10340048085125a 0x190c01f86750816) (w 0x9c415f85c484c3 0x101c174862f0d72 0xc9c2488932864f 0x7fa130c64304c2))) (q (q (w 0x156c297859d06e2 0x10340048085125a 0x98432186750816 0x190c1308123007e) (w 0x48e1c883b8807f 0x7fe3c082710fc1 0x8c4250829909f9 0x79c2f8840711a2)) (q (w 0x1a6c1bb85cd0c86 0x10d423d403f807e 0x123c07c844f08a2 0x1f1c25f81570576) (w 0x3b20f4c1e900aa 0x123c24d84b910f6 0x5042cf42618a9a 0x1f406087a50eee)))))) (q (q (q (q (q (w 0x8c40d581870316 0x1ac416c86a3086a 0x238c2e9838f076a 0x242c1b1837306ca) (w 0x2141d8841f0842 0x101c35385fd0012 0xcae3af8230864f 0x17f41b983658ba6)) (q (w 0x8c42a686a286df 0x15418085d305c2 0x108c33087d3065a 0xc9c206840b06de) (w 0x185c2fe86a7080e 0xc9e004803f010a 0x153430843b990e2 0x16fc17082310787))) (q (q (w 0xcb449983010bb2 0x24121efc3e70662 0x108c1ef86610906 0x102c004808506e2) (w 0xc9c1bb83b9081a 0xf0a193c03f086e 0x185c1b8865705c2 0x17642df84070462)) (q (w 0x141a1dcc32701c6 0xc1c012839100a2 0xb6c4918581076a 0xdba16dc66107de) (w 0x17c2cf436f880e 0x7140d587730182 0x10d43d2862b0282 0x195c16c87bd0d46)))) (q (q (q (w 0x61c0c5807906de 0x17f42e984070462 0x38c01f84130762 0x65c1454141864e) (w 0x15ac30a81810336 0x12ac2d385af0b2a 0xe3c0e083b70d62 0x90416d82a30622)) (q (w 0x107449983e70662 0x24042837111a2 0xee40a0865d03ce 0xfe193803f086e) (w 0x101c2ec832b0b7d 0x6062fe83648283 0x6040f382150c65 0xfc20c84070282))) (q (q (w 0x5a201fc32701c6 0x2384118414184a2 0x17f40a0862e8303 0x17f40c085d28283) (w 0xd8c01f887106e6 0x60620f83e70842 0x19142e9824b1129 0x65e43883730317)) (q (w 0x7b404380c90355 0x194118838900f2 0x17f407184070ba6 0x85612183948193) (w 0x10741f382410e29 0x17040eb864e8487 0x90c145c0950bba 0x21432b82e3042a))))) (q (q (q (w 0xdc420e83e70776 0x604071803f0192 0x170c0eb863e85b7 0xc4601f824b0bc2) (w 0x173c13d884b0039 0x38c46488950b86 0xfc32b82e10622 0x38c1b8841d07ce)) (q (w 0x60401f82db0192 0x195c17086a284f7 0x174c203836f03ae 0x85412142db8bfa) (w 0x7ec02082db06e2 0x38c01f83bb010a 0x101c04a40418302 0x195a121c62f042b))) (q (q (w 0xdc420e83e70516 0x60407180410486 0x22542e74041807e 0x65e0cb84208303) (w 0x178431f83e50b85 0x92c303818085b7 0x195c16c82e105b6 0x62c1b8841d07ce)) (w 0xfc020819701c6 0x4184f6 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(4,67),(5,16711876792),(6,8120885333),(9,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(15,36557583378223446441866806468819435526),(24,100616858050722),(25,882795696649994373),(27,47834259292167),(31,117109263442007),(32,117104498688087),(35,119989023840511190087385094),(51,62128782958640),(62,1040455773099253903),(64,113262449713296),(66,712789),(69,936845491127328910),(72,120958628569257),(74,14765433001),(76,8560329705974331129990),(77,508963388110798895),(78,124807321936041),(79,14315123785353289572356),(83,47834259185671),(86,1031444175731146949),(87,123151745204276),(94,508967237811044429),(95,62126098341920),(100,8412674657248434987041),(104,8117522258917030150228),(114,981897982156013608),(115,17614035657403322253988199937570127876),(116,815244450481340432),(117,6375989316),(118,102266259734690),(119,127008694304930),(126,1026899886589354017),(128,981897982156128310),(129,1000287592003346619396503273478),(131,10773132750418941878276),(132,10773348923201055662084),(133,75264155684703894810968198),(142,981897982156111924),(145,47833453608979),(147,56628070391815),(148,508963389318815791),(150,10846928735012546469897),(151,10847144907794660253702),(152,7516635188),(153,13503525628093758308430),(160,95668853932084),(161,819750800968704134),(162,12349513891),(163,486445391383273513),(164,1035927981732978822),(166,279256165937225769),(167,1035947774888738918),(170,26391030841361),(172,62128917299292),(174,15301697621),(175,463926292795285545),(176,98410451886118),(177,990895283792871586),(179,212945636320753039272520499204),(180,828761848916811938),(183,1842030525804879918),(187,92915846799445),(191,60480388161616),(193,47832917008403),(194,3910984495093021786156),(196,56630687752199),(198,103911432634409),(199,441403896880578610),(200,12685000866),(204,88255274419400942389723140),(206,104465886945415),(210,71335183677961894706446504),(211,13893091473),(213,14765277338),(215,130304745775258),(217,6973661978618510819464),(218,55528894382125),(221,1695934),(223,30240126828564),(225,95669055668379),(227,860289795288826018),(230,10847144930335655264275),(231,1884350),(232,10256777048639016419346),(235,1040452471544365201),(237,140752521527350),(242,103915996954786),(244,74961850181559632980680721),(248,1819512527802261548),(249,15101239480),(250,62127776047141),(251,15034097808),(252,1121522216397635753),(255,508960087428374560),(256,6457121613859492298888),(258,105015642783906),(259,120957957406882),(262,1031445273229246626),(266,14295670953),(273,53330475032593),(274,891805646093164679),(280,120957957324945),(281,120960037912749),(286,140749837869220),(287,262463237929061735117369688068),(288,990854045797687329),(289,117109330673716),(290,136904701305001),(292,14496702597),(294,123314603001751481291939888),(301,1843362),(304,8744797148357203992656),(305,262474118076930293647676858374),(307,140749166706850),(310,124258908332187),(311,13355786320),(315,891808944829300871),(316,12550865077),(325,8117328548602749288464),(326,1026940575633998021),(327,1071959526927032454),(328,12819202210),(329,127005875388591),(341,12349513875),(342,140754200207544),(343,32039670540121858879045636),(344,15053034108739421585474),(345,887298196832829572),(346,896305396087570564),(347,950348591616016516),(348,95119098388615),(355,8449568160792372723846),(357,11953940565911115702276),(361,125358554316997),(362,116561924366468),(363,14295695541),(372,15302623413),(373,12027736550504854511622),(378,1121527164670107874),(379,126457663250566),(380,71939572733229025648033926),(381,1153042463705120930),(385,1153045214162182334),(386,1794261),(390,14765097021),(391,12819341344),(393,15839535317),(394,15053020595190753755202),(395,125906229469331),(396,923326993851793540),(397,140752790978769),(398,932334193106534532),(399,8302025744948583866501),(400,986377388634980484),(401,119860593524899),(404,792729751416569992),(407,125359091056785),(409,13503516617594357866549),(414,140753327726789),(417,130307229155533),(418,15503990946),(422,56631426146372),(423,15101255864),(431,6789194548878142374023),(432,140752589652181),(436,33551602663459632861003820),(438,1153058409375604905),(439,117105505345617),(443,7584096273),(444,1121521666641788980),(449,16711786684),(450,454893802491289620),(458,378313914779222020),(468,120960776315027),(469,136903493566660),(479,120411020517574),(484,136903963369685),(485,9150242665829321703544),(496,234198726703366148),(497,53330877685777),(498,1040448623253667985),(502,32039855016569794759639046),(514,1008927826861736032),(522,1802387),(523,104465282990242),(525,1884343),(532,100616992293026),(534,130299711848489),(537,123314344747336099095494722),(541,34155881006742070077235208),(543,126457663250575),(546,9445800446958847492293),(554,92368641335345),(555,1117016417478754424),(556,123709890871443),(558,9150598490336890331256),(566,99517480665250),(575,140754200305872),(578,14942159959821339664388),(580,140754200232119),(581,414377900465774601),(582,936828446482432135),(587,1639370194458083372),(590,8449626711987856973988),(591,136904500019372),(596,1819512527668027438),(597,1648378493358686254),(602,16040902799),(608,391858252256043027),(621,140752992051362),(623,100616857993361),(624,6510313489),(625,13893091503),(634,591805464999363113123472277638),(644,1949879),(645,1769950938648330244),(646,12349513892),(647,1787965337157812228),(648,187),(649,1751958533056086060),(650,6641485471804822683700),(651,3318039),(653,486444291267928132),(654,828761848916770978),(656,3252489),(657,70126147164355531113824388),(658,3318025),(659,3350793),(660,1153046864033710296),(662,837764099563708551),(664,1040457421158686884),(665,2028404387190916764624879892971526),(666,1794238),(667,1499305),(668,131404458860706),(669,15503990991),(670,17181712597),(671,136901546606688),(672,1153049613215137975),(674,2400521),(675,3252517),(676,70126220951332917074083862),(677,3350821),(678,1892527),(680,3252519),(681,75324130377745),(682,16711606450),(684,1769972931565568044),(686,1783483730447679532),(687,14499618272979467206722),(688,136904701575337),(689,1842030525603495980),(690,140754200354985),(691,12751872135),(692,89162190343223924555874370),(694,6510329873),(695,3252549),(697,14942340130748496445506),(698,756685010740740136),(699,14610298737421724516418),(700,17181671586),(701,15101296802),(702,224308627193914),(703,17181761711),(705,837766848812695697),(706,62128917037073),(708,574473397570472581673432449156),(710,9150575965740274655352),(711,3318111),(712,1044962122512392367),(715,80273342496875),(716,1026900988382969956),(717,954843394345042004),(720,4169419054460850004009),(725,963850593599782998),(726,16711876791),(728,819735405523927094),(729,17181745357),(730,1008886589873487968),(731,810728206269186100),(732,136896781754409),(733,1121499668086956100),(734,486444289657053225),(738,454900949786730537),(744,860244157368016937),(747,1031445273564790946),(749,130307430514876),(751,454892702778163205),(753,454896551404675113),(755,1117012568181407864),(758,1499247),(762,1949921),(764,6936804533558808641621),(765,140754200207529),(782,9445196892029938212905),(783,14905478176593353826336),(789,1695919),(790,140752588775465),(793,62129789599785),(794,1153046863698133205),(805,15302566069),(809,62126567981073),(810,7584202769),(812,140754200232117),(813,860283745827127432),(815,62128916897829),(816,32039965719555534293139522),(818,62128917086216),(820,1116972980930379896),(826,876585),(839,262473817136945655526439010340),(844,12349218951),(848,55531511914532),(852,26391030702085),(854,108862792409223),(856,56631157776466),(857,508962289739964421),(858,15839436988),(859,15839436861),(860,15302566076),(861,3099291723202411151364),(862,508963389520404559),(863,11611185306),(866,1071984270166614182),(868,34088551882774),(871,1062970470419071028),(874,32040039506532928642973762),(875,101712879058984),(876,16712007896),(877,12349530278),(879,12349530290),(880,1040449722765156487),(883,62126568210473),(884,14765490285),(885,12617359453),(886,262470492037476332793191841836),(891,382843355748802580),(892,17181712565),(893,14497259730),(894,101708449873960),(898,12349530293),(900,16712007864),(902,972895729361543334),(903,46733808001044),(904,140752589619408),(905,12349530275),(906,32989040254996),(907,105010944090144),(908,1121512867863625780),(909,136901613240372),(910,454896551270432809),(911,13540387581146570522690),(912,13221101638),(916,9482585828371828482212),(918,32989040255012),(920,1794263),(923,34088551882790),(925,33539064520742),(926,124258908332215),(927,55531042127892),(928,1071983720075411495),(930,62125158744072),(931,62128917102600),(932,55531511914516),(933,55531511914578),(934,1026919676791791668),(935,1026920776303419446),(938,981901280825409620),(939,55531042111558),(941,508962286787174438),(942,120958896709765),(943,1433745),(945,436895898602676292),(947,45633423851542),(948,8560320698775009263749),(949,14765490323),(950,124259109626003),(952,1949883),(953,8265069183311872639112),(954,508960088904769543),(955,114358941237381),(956,136904768659625),(957,2040046),(958,14765744316),(959,12751888526),(961,9194569796),(962,32988100558865),(963,1507337),(964,1204366),(965,62128917282833),(966,140754200363223),(967,1013430876934627527),(968,62129655119889),(969,118761685950660),(971,495452590638030889),(972,60480052420678),(973,495452589698629654),(974,62127104729096),(975,13892968602),(976,936844941103079560),(977,120958896939153),(978,69823804902881143901438114),(980,88255311515560969450618884),(982,495452588557656105),(984,140752589643992),(985,1040455769877504071),(986,62126970511368),(987,62126970707985),(988,34088820334630),(991,56630687973398),(994,8449626707038779580580),(996,62129655373895),(998,792725353370058887),(999,1556591),(1000,909375),(1001,53331481591816),(1002,56631627538470),(1003,97318457376933),(1004,2097215),(1006,1499317),(1011,2097263),(1014,14429888659),(1017,53332421550148),(1019,463924642386993193),(1020,60480052568151),(1021,119311306784854),(1023,130299712094288),(1024,792728651904958600),(1026,508960089911697440),(1027,7584178256),(1029,14698610903),(1030,33853944744784538091667500),(1034,2097335),(1036,891803995416363143),(1037,262473817100029646078455365636),(1038,463924644199129120),(1039,105007051849766),(1040,59380540940356),(1044,12684083232),(1048,1026940575633997924),(1050,1819512527466668073),(1051,981902380337037398),(1054,1576312102623821902),(1055,1002763471934429009495454154818),(1056,16712040636),(1057,14295687315),(1058,123159329734855),(1061,12349415557),(1062,14430126151),(1066,17181753550),(1067,1040450275608117380),(1068,792713258406576263),(1069,53331616104480),(1071,56628540227631),(1073,454917444944371744),(1074,131407277514886),(1075,136904298922168),(1076,7584186385),(1077,16711950520),(1078,55531042029576),(1079,15101255890),(1080,62128917299232),(1081,14497276051),(1082,17613609726801645310645872814238875652),(1084,125908846870701),(1086,12349218949),(1087,55531914567716),(1091,2040033),(1092,123709823819986),(1094,1761493),(1095,136904768684215),(1097,136903627808973),(1099,2039998),(1102,1153058409308528856),(1103,136904768757976),(1107,1769481),(1110,14497021961),(1111,12282380454),(1112,14161469606),(1114,15089819494550180372486),(1115,1843390),(1116,14497276039),(1118,1117015867253227704),(1120,15101255878),(1121,224308627234874),(1123,16711868600),(1124,12349415559),(1125,1044961022799421613),(1126,7315628093),(1128,62129789739056),(1130,12148088977),(1131,15906668685),(1135,16711950519),(1136,114360954724497),(1139,62129185644621),(1140,14698602694),(1141,47832447107091),(1142,1648378493358686247),(1147,1044962120431952038),(1148,9664471121),(1150,13429734144349726933060),(1152,15839535292),(1153,62127776063527),(1154,279807698028289527123580387394),(1156,1843383),(1159,136903760986196),(1160,136903761199188),(1161,252559716987521837668862312452),(1164,6789194545579406164113),(1166,1008926177124515936),(1170,15906603181),(1174,119687567288493311217205314),(1175,454892702644117512),(1176,1071984270166999175),(1177,62129655382057),(1178,463904850171043881),(1179,463901001410486280),(1186,104465886945446),(1187,1949759),(1191,62126568210477),(1192,508967236401504301),(1194,436895898468458528),(1196,14496702599),(1198,119989097627488584571437060)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751668,get4 s2751668 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751668 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c407989190039 0x60600c8011002a 0x1a7a055c0ab12b9 0x98a0c5c4830ff2) (w 0x1b2411d8289050e 0xc0401b83b3032f 0x218c15f84c30862 0x102c20681b50cc2)) (q (w 0x1a5201bc42303f6 0xcb41f2830105c2 0x1a6c1bb86610b9a 0x52c04280370be2) (w 0x102c2068009007e 0x5fa01bc4230082 0xdc0bfc4810906 0x9ee1b8836e806f))) (q (q (w 0x14940f84037806e 0xecc0f180570472 0x131418084bf014e 0xafc19888e70046) (w 0x1a3c33087d310c6 0x102c2068009010a 0xddc40383710846 0xdc0a5824306e2)) (q (w 0x189a16dc03f0082 0xfc16d8311842a 0x941654037806e 0x8ea165c3070602) (w 0xb2c1d982e111da 0x157c2b785a7120a 0xdc4205840d125a 0x10d4239846a85b7)))) (q (q (q (w 0xb8411d86a3023e 0xcb418082d90766 0x102c20686a70cc2 0x1562193c42303f6) (w 0x12ac36485a7050e 0x77c0f183b305c2 0xcb425c84bf0602 0x7ec20682db0662)) (q (w 0x10dc2118327100e 0xdc004808504f6 0x1c8213dc03f0082 0x8f4351872905c2) (w 0x50408982510a9a 0xa2c180423d8c5e 0x240428661065a 0xddc403842307ce))) (q (q (w 0x102c01b827b047a 0x8f601f8041081a 0x5042e980e90f41 0xd8c1b883730c5e) (w 0xdc21b827b047a 0x15a40964037807e 0x10c4252830710c6 0xdc417087f90faa)) (q (w 0x4ec3fc86a281d3 0xa5c28489450942 0x18fa096c6450d36 0x240c580e90836) (w 0x178411885c281d3 0x124425c85ed0283 0x19841b8842307ce 0x52c04280e90a9a))))) (q (q (q (q (w 0x102c2068009007e 0x108c1bb80370082 0x18f2074c371100e 0xfc09680e90a6e) (w 0x15bc49640e9806e 0x4b6180832d0596 0x274227876d058d 0xa5c087849b033a)) (q (w 0x62e2fe86450062 0x14dc31f854d0281 0x201c1f3812d05c2 0x2404283770846) (w 0x1040c58371086e 0xde01f803701d2 0x24b428780ab0245 0x62418082c5057e))) (q (q (w 0x2f42af40e985c2 0x4bc27e854f0942 0x8ec11c81b9050a 0x2f640383b305c6) (w 0x15cc05581f10d91 0xc0416282bf125a 0x32440380e9017a 0x2401f814b036a)) (q (w 0xdc20c840b081a 0x1e7a064c1fb0082 0x20c403c81ed0366 0xc1435c80650462) (w 0xc9407185cd080e 0x1a5c2f8869b05b6 0xfc04281fb0192 0x32601b80410012)))) (q (q (q (w 0xb1418480230881 0xb8c05e850f098a 0x1d9a05ec551039a 0x15c05580a70072) (w 0x2f41808307058a 0x4ca053c0090a42 0x29c2d4892d0922 0x52c121880701d2)) (q (w 0x1064205840d0012 0xdc071803f0082 0xfc06483110192 0x2f61c884c0814f) (w 0x3261708189072a 0x15c28f80bd0a15 0xb641d98548817b 0x15c2a2819881d3))) (q (q (w 0xc0418380250192 0x48e0fd82e10312 0x8c40a78299034d 0xb6c2038305064a) (w 0x1a8c2f985cf0d3e 0x174a096c009010a 0x1124078826107ca 0x3a418082bb0a62)) (q (w 0x48c096843508e6 0x52c04281fb01c6 0x10401b8419007e 0x2f2053c0a7086e) (w 0x6241808307004a 0x18a2012c00905c2 0x2542ee85c103ae 0x29c0718025080e)))))) (q (q (q (q (q (w 0xdc20c803f0296 0x7543b940418082 0x1d7c0a040958966 0x38c20385370b86) (w 0xde0208037007e 0xfe2b984a90c3d 0xa24143805301cd 0x24d449b88eb02a2)) (q (w 0x106c31d4041824a 0x1a440f38041014f 0x189401b868d0d16 0x18ea020c0370c1a) (w 0x1a240af87f90bda 0x1ec05640bd8d16 0x103c14280e107b2 0x162c11b86b1089a))) (q (q (w 0x130c21780f90b96 0x154029850f098a 0x23ac22d81510946 0x4943d689370312) (w 0x2bc0f382e10ca2 0x10405e8213006e 0xdc345860d0d22 0x14f4020c4d308f6)) (q (w 0x14a2020c0410a02 0x92029c3fb0a02 0xc52056c1eb096e 0x1efc2b1838f11ce) (w 0x1ae2057c235050e 0x2bc15180bd84e2 0x243fc87d5015a 0x1a4409486bd0d1a)))) (q (q (q (w 0x1a240fd81b50862 0x1892056c14b006e 0x2b601b80ad042a 0xdc34485ed0ff1) (w 0x10401b80ad0c76 0x14e1e88052815b 0x9c06440ad815a 0x2be0fd87150432)) (q (w 0x81c1b188e10b95 0x123c24d84bf0f22 0x2bc138829b0d6a 0xdc2f78085080e) (w 0x113c16885b4815f 0x274087849b0eda 0xc60ce85ef0062 0xdc14280af0c76))) (q (q (w 0x89442287a0813b 0x1cc2da820700ca 0x1dac06a84990936 0x9c420386b5003e) (w 0x60c0c4811f0a66 0x10dc0a581fb0e6e 0x7e01b85ef0d1a 0x7c31d82970061)) (q (w 0xdc0048691013a 0xd8200fc041015a 0x7c018c3fb0a02 0x16d40e4835e803f) (w 0x10141d682d109fa 0x5a426782990c56 0xc5c08982510452 0x2b400f85ef0c4a))))) (q (q (q (q (w 0x7e01880370082 0x7c01b80310d15 0x1ae42a68190803f 0x14c00f80370bde) (w 0x15340c885d68083 0x7c02085ef013b 0x69200fc407006e 0x24c1ca403789ce)) (q (w 0x2b62a6820c8083 0x7a057c4470455 0xf4c36c401f8062 0x18640af86a48193) (w 0x39e064801f0d3a 0x32400f841b0c8d 0x1c72064c47901ce 0x191c0fd86b904e2))) (q (q (w 0xa4a073c01f0d3a 0x644257813f0d8a 0x192c31880e70d72 0x18642ff80c908fa) (w 0x10ec33240c9803e 0x18d2073c37103ce 0x13fc20380c907a6 0x9cc10c40c98192)) (q (w 0x244c2a781050ab2 0x5fa074c1b5025e 0x223a082c6a706e2 0x3fc43f4123879e) (w 0x5c00985968253 0x21cc40582fb07fe 0xd6c14a84fb0bee 0xf142fa850109f6)))) (q (q (q (w 0x1904082868d079a 0x38c3c2412d8d02 0x4ce1c383c6825f 0x50a090c12110e9) (w 0x12e23484670096 0x4fe07a80f709a1 0x50631080850c45 0x57e00f80850b35)) (q (w 0x1d520b4c2c11041 0xbda0bfc837010a 0x119a0c1c355002e 0x166a0c4c4ad05da) (w 0x21431b418b911a 0xdd40f4419d8c72 0x158c2d28496834b 0x6e627f85648367))) (q (q (w 0x15020e4c24f0e11 0x93c2d681c909aa 0xb844568746839b 0x133c33683c10cd6) (w 0x19c4127855510d6 0x23420e6c677039a 0x7a60f381d58f9e 0x182409c884b0b35)) (q (w 0x155414b820f03d2 0xf543368677049e 0x73612786db039a 0x19b2106c7e70f35) (w 0x1cfa10ac085003e 0x502094c1290986 0x11ba112c623003e 0x60211ac0f701e6))))))) (q (q (q (q (q (q (w 0xf120c0c1d903d6 0xf3c36c877b10ca 0x94c0a2423d802a 0x51449a85b6828b) (w 0x5400880190bfe 0x5141428896828b 0x17ec2cd41458bfe 0x5142ec808509fe)) (q (w 0x5400c823d0bd6 0x16c20a2c5ff0022 0x17fc07a81450aaa 0x51600c8011002a) (w 0x3dc07980150215 0x90e23886d88217 0x2142cd83d30192 0x17ac0a285f30216))) (q (q (w 0x4400c85ff047a 0x92c389410b802a 0x4fe1c9813e828b 0x17bc28083cd0e21) (w 0x12f411ec8d106c6 0x3c4032817903b2 0x740af85ab01e6 0x5400880190caa)) (q (w 0x79c11e8632803b 0x57c2d5801d0aea 0x17f400a80190022 0x3dc07984690942) (w 0x540af401d8be6 0x5e62f580110032 0x5400c80110315 0x113c21685748317)))) (q (q (q (w 0x1d5c15d85f108e6 0x17bc2fe83710602 0xb6407b80f10bea 0x742f982350316) (w 0x5e40088019002a 0xf404980e881ef 0x7ec11b87150d92 0xba42d885990b6e)) (q (w 0x17641f3814508e6 0x18cc20e81df0542 0x641b888d110e2 0x17dc2f280150022) (w 0xcdc19140e98be6 0xf343d8842b084e 0x3ac36a41798a02 0xec42fb85e501d2))) (q (q (w 0x17cc23985990922 0xdc431985d90972 0x3a600c8011002a 0x3a414f885b007d) (w 0xb0424885b70fe6 0x6042d8859904a2 0x77c2ec814508e6 0xdc446886330972)) (q (w 0x17f42f481790bde 0x17dc2f284ad027e 0x5425080190022 0x762f9801d01ee) (w 0x6400e815f0bd5 0x42a00ec0150022 0x54008801902be 0x640c585aa81d3))))) (q (q (q (q (w 0x8aa07bc0150022 0x177407880f50502 0x3d407988ae81e3 0x13c424c85da81e7) (w 0x2940b340f58812 0x3d209fc1fb0146 0x4ac09f871504e2 0x3dc00e85e5046e)) (q (w 0x3cc14285b103f6 0x6408580e901e2 0x4fa0a2c0150022 0x73a0b3c7370256) (w 0x42c00e814508a6 0xc8c17b88e8828b 0x5e614281bb002a 0x3dc2f281670e29))) (q (q (w 0x3cc2d8814502f2 0x114c07485ab01e2 0x4400c810b003a 0x1cc41914167802a) (w 0x6043c783c48303 0x11a0c5c3cd0806 0x5140c040478146 0x4400c80e90b56)) (q (w 0x206c0cc4181802a 0x4ac0e8813f0006 0x12a428b89350e6e 0x1794219855d0a8e) (w 0x6041a385f70ac6 0x742d881fb10be 0x9d4079818b0bde 0x514078816704e6)))) (q (q (q (w 0x42c07480f70b56 0x5e400a80110032 0x114c07485ab028a 0x4400c810b003a) (w 0xd5417b4011802a 0xd0419a808e802b 0xad41e3401d85aa 0x1dea074c011056e)) (q (w 0x95446340f18942 0x3de03580cc81e7 0x4415b82b30755 0x516074817e8217) (w 0x4418e83190642 0xf54244410b8216 0x5e60cf87c482cf 0x20dc085815f0cd1))) (q (q (w 0xc8418c831d01d2 0x14043d8410b8022 0x86c052810882bf 0x5fe13981fd0432) (w 0x60602f80590b55 0x62e02e80630b55 0x13ac19f844509ad 0xd640434199875e)) (q (w 0xd6c1e241d1811e 0x8d61e980b883fb 0xdec08e423d849e 0x79c0aa426186fa) (w 0x17043d8826082ab 0x2274314812502aa 0xf54244861b08fe 0x98623b836c82ab)))))) (q (q (q (q (q (w 0x18bc13081550c01 0x9861ea889e82ab 0x5561bc850302a9 0x1b5a078c0f10f2d) (w 0x55415686250b72 0x9ee31784ff09a6 0xfe408e84b30ef5 0x1b3c42085b30322)) (q (w 0xa2e27f85dd09a6 0x225c3bd81d304cd 0xa2c27f85dd0936 0x9ec079814083a7) (w 0x18a422f83c481e7 0x1e34300861b01e2 0x74c31384ff0282 0xa5c1e7877b04f6))) (q (q (w 0x3c6079827b0282 0x13ea079c3f90239 0x332078c4ff01e2 0x84405041418186) (w 0x188c00686208143 0x14520e9c3cd07a2 0x5e42278087005a 0x132c1d082bb0e9a)) (q (w 0x3b406080cb070e 0x18ac06d83c70c42 0x16142e0888d0ee2 0x139427e862f050a) (w 0xd5c1f385dd09ee 0x5e6112835906aa 0xd540bc88c10c49 0xcdc0794179844a)))) (q (q (q (w 0x3c431840f382f2 0xc3c27840f381e6 0x5e621183e709fa 0x1232108c2bd0ec5) (w 0x3cc213426780b2 0x70c06d427b8856 0x70e03b82b904ee 0xb52135c26b038d)) (q (w 0x71a017c02f0682 0x113a0d0c2690342 0x8aa0e3c11b059e 0x1a12134c11904fe) (w 0x127213bc60b0e8a 0x214305427f8232 0x74c318428b8c12 0x18c4006862283a7))) (q (q (w 0x21434342938c42 0xb0428d429b8cf2 0x5560aa81d2855b 0x4fa0d9c4810365) (w 0x52c0d2413f8012 0x74e0088204834b 0x19ba102c0130215 0x2552159c67d010a)) (q (w 0x7c33842b586d6 0x6cc25c42bd810a 0xb2e45c8014858f 0x37a168c1910d69) (w 0x37e06080cd0342 0x3c20d0c3e70619 0x99446142db8cb2 0x36614c80d885c7))))) (q (q (q (q (w 0xfb217bc5a10951 0xe9c1d1838b071a 0xc3e1e68872861b 0xaba188c2530171) (w 0xb041d3873f0662 0x89218cc169055f 0x1441f0431d911a 0xbb44604051871a)) (q (w 0xc8e09d86da8643 0x8bc191814b0df9 0xc9e39e80ec8647 0xcae07882250c61) (w 0xc8c30081e90c5d 0x13f423282468647 0x55446083c1099e 0xa5c19583230c4a))) (q (q (w 0xcae14188788647 0x16da191c3230835 0x213422d4331882a 0x144a19fc3870986) (w 0x37c04543418512 0x99c08e80e900f6 0x21f403580f30812 0xa8c39882910482)) (q (w 0x123c0bc84fd050a 0x23442e089330942 0x79c2ee837706e2 0xa4c12b86250c5e) (w 0x37e07883230c02 0x18c2074c7870cc9 0x37e06f80f1063a 0x3c431883b10449)))) (q (q (q (w 0x15b40eb85c081e3 0x18bc1b8841d07ce 0x3ce31280df0bba 0xae41f3875d0661) (w 0xdc4148841d0506 0x37c2ee862f039e 0x18942b685c101e6 0x194c3e8865481e7)) (q (w 0x1cfc16c813282f3 0x19c12641338eae 0xb0c02b81d90a4e 0x12418083070ee6) (w 0xd41b882d905de 0xef40e185b6806b 0x3c431185dd0736 0xcc2024c0df00ca))) (q (q (w 0x2dc02483c7006a 0xf9c31780f30296 0x2234310862507d2 0x170403280f10c46) (w 0x25427e403581be 0x1a40c881ed0cb6 0x170403280350eba 0xdc421183e702f2)) (q (w 0x18bc31280df0bba 0x1260c88232806b 0x1e4204809581da 0x160c0328773023a) (w 0x177407185c10a22 0x3c4311873101be 0xa42078c625006a 0x1ec0dd808700d6)))))))) (q (q (q (q (q (q (q (w 0x194288858301e2 0x18942ee80e30b82 0x55401ac03501be 0x2da06fc03504f6) (w 0xd3c42b825700c6 0xd428080de81e3 0x37e1ae843e806b 0x3ce1f883ff106d)) (q (w 0xb8a08ec2f30f49 0x19ba0aac2650ac6 0x95a0bcc01f001a 0x75e05b80b900ca) (w 0x12f2112c3f70ef9 0x19fa126c3010f66 0x85433d4265857a 0x5e60bc867c84f7))) (q (q (w 0x1afc22581ad035d 0x6be1e98242835b 0x90c0d783cf0339 0xa4e1ab837e835f) (w 0x6be0d784710391 0x18e20e4c2cf0025 0x1de41e7863702ee 0x158412284750c82)) (q (w 0x91619d829282ef 0xa4e0d781770191 0xae61c983d30781 0x18e215ec4ad09ed) (w 0x13ca149c2930572 0x229c0ab42b98806 0x180c0f3863d01fe 0x5dc0d7871b079e)))) (q (q (q (w 0x18dc04286390c8a 0xd3c31c42c38526 0x1992167c2c3010a 0x1d3c167863b115a) (w 0x19140428639079e 0x18da161c2c3035e 0x19da149c2c30526 0x6bc0bb80850192)) (q (w 0xf14231870c8587 0xa4c091c3cf0246 0xa4c12782c30d0a 0xb3e12782928587) (w 0x48a171c2ed078d 0x732091c293059e 0x19f211ec293047a 0x1e1c0ab4307810a))) (q (q (w 0x8f418380ff03ce 0x6bc16182cf0246 0x182c064828a847b 0x48c0bb81af047a) (w 0x5de38280348247 0x48e14982cf0246 0x6be1fc84090ea9 0x2dc1248059056d)) (q (w 0xa4e1298034847b 0x4fa161c07b1001 0x7ec11c8237007a 0xb3e1448368827f) (w 0x19ec183c0850cd9 0x247218ec3cf07a6 0xe0c1fc877b095a 0x15fc17d871d04e2))))) (q (q (q (q (w 0x183434484ff09f6 0x2c129803503f6 0x4418e82430246 0x6c0a242fb8372) (w 0xffc1fd8013002e 0x57c29d85050af2 0x4e17d801107aa 0x48c11784f505e9)) (q (w 0xbd60088856828b 0x20c43ec818d0705 0x183c27f880b057a 0x90c1e781b90d36) (w 0x126419e418d879e 0x1c2412985890a46 0xf4c0a2800f09fe 0x6e421a84710486))) (q (q (w 0x214064866e828b 0x6e40c681450cfa 0x51617683c48193 0x28c052848505ed) (w 0x3fc094871d02ae 0x636117800503f6 0x15e2121c2c10c11 0xf8c2e9425389fe)) (q (w 0xbdc02f885685ef 0x4c30b86770582 0xbde06481b90022 0xbee06481e7125d) (w 0xdc417d82430611 0xbdc06481b90026 0xc4405b8035009e 0xfd40a2828c8027)))) (q (q (q (w 0x4c3c983c91126 0xb6a009c0c9086e 0x229c17d414589fe 0x2e2146c0850cee) (w 0xa2c042828d0e32 0x16ea146c1b90026 0x6340a242db89b6 0x1a04342866b03ce)) (q (w 0x48c0dc828b051a 0x662009c0130192 0x4e00984ff080e 0x3b442081a90a19) (w 0x1c6413c857f03ca 0x21427f8011006a 0x6ba091c01307a6 0x13bc46b81a303a2))) (q (q (w 0x15fc0c88841093e 0xbec02780550b8e 0xa2c06484370022 0xf3c04284ff0372) (w 0x2444091801307a6 0xb6a091c013010a 0x243c16084ff0022 0x4e00981230192)) (q (w 0x3da064c07901b1 0x304064846d03ca 0x334035846c81b3 0x133c05740cd8192) (w 0x3de00b8204815f 0x48e200845907e6 0x61200dc01b01ed 0x3cc07740f78e76)))))) (q (q (q (q (q (w 0x102400d40ef8a76 0xa1c1a040f387f2 0x68e1cd8574831b 0x22c04380450029) (w 0xf02022c0df00d6 0x16fc1e78873047a 0xd2045c5d901c6 0x7c33941a98416)) (q (w 0x81613e80348373 0xd208bc1170069 0x8a401a410d821a 0x89e11380348417) (w 0xd2114c22b0069 0x94401a422b845a 0x4460888034845b 0xd2110c2210069))) (q (q (w 0x44c01a42098412 0x46608c80348227 0x95a08dc11b0069 0xa0401a42518426) (w 0x7960f2803484af 0xd213cc7dd0069 0x1be401a427d8fda 0xa3618b80348503)) (q (w 0xd216dc8d50069 0x24401a42f788da 0xba617480348123 0xd217dc51d0069) (w 0xb5c01a43118a1a 0xc5e465803485af 0xda155c2ab0069 0x71c01a40378426)))) (q (q (q (w 0x9fe13f8034838f 0x3c2134c2690069 0x84c0eb40f18426 0x84e2fc803483af) (w 0xd206cc0d90069 0x2bc01a40cd819a 0xb2438785de806b 0x19e40098670815f)) (q (w 0xac60b782b08593 0xc7616480850cfd 0xbda191c20909a1 0x792198c1e50f46) (w 0x3c2064c0cd0192 0x1a12066c3cd0026 0xae2078c4d3034a 0x51c24785e304e2))) (q (q (w 0x51c46f8638828f 0x4c33f860b0a0a 0x95443341478cfa 0x51e34383d5028e) (w 0x1a1c0a3829310d5 0xc0c0918426828f 0x4c33f8935050a 0x18e4305886b0526)) (q (w 0x1a1c28183d502ce 0x59c12a81f882cf 0x27a0a3c687028e 0x4fc396809f831a) (w 0x18ac0c84167814a 0x7e627584ed01e6 0x1a1c00981690cfd 0xae424781f88573))))) (q (q (q (q (w 0x1c2427f84770cfa 0xae634382550bd6 0x2a181c1eb11a1 0xae4487868704aa) (w 0xa5c44b400b8d0e 0x234433d42b98d0e 0x182c34281e7028e 0x174427c41478016)) (q (w 0x4c33f81470942 0xae431c800b0c16 0x9da0a3c68709fe 0x19fc3058125009e) (w 0x1a1c00586390026 0x51c3438293016a 0x1a1c0a3829302ee 0x51e12b82268017))) (q (q (w 0x12f40de81c10e6d 0x62c05a41bd83ba 0x79c342418b851a 0x6a410580f902ae) (w 0x182c05a804f0302 0x3c42e441c18316 0x62c305800b0382 0x26e0ee809a81e3)) (q (w 0xed20c5c3fb04f5 0x103425182e70f32 0x8a408f81608383 0xd54142819f1032) (w 0x16413381a7010e 0x15d20b0c07b0aea 0xa5c128887d0d32 0x2234305419f8182)))) (q (q (q (w 0x101c12941dd803e 0x7760ee86190bb2 0x78c10c819b0975 0xdc4481419b84ea) (w 0x73c195829084ef 0x18342ec857a84f7 0x13c414184de851b 0xb9e24d84de8573)) (q (w 0x123c278803703c9 0x15e430b83710972 0x10d42ec84a1095e 0x126c01b84f08657) (w 0x72c02580ed04f2 0x17642bc828f09fa 0xcac21a84691262 0x12e1b384b8806f))) (q (q (w 0xc7a01bc0370519 0x17641e68857077e 0xe6c3568574851b 0x9fc147c0ed0646) (w 0x17641bf8335038e 0x464147427f891e 0xdc425c848f089e 0x19542df828d0c1a)) (q (w 0x118425786170942 0xdc2ec843508be 0xaec3c1801c851f 0x23440ec8371051e) (w 0x19542df828d0c1a 0x77401b861708be 0xbc047401d8942 0x7408d805f089e))))))) (q (q (q (q (q (q (w 0x234413f848f03b2 0xa3430683710972 0x77425086550b7e 0x118425784ad0c2e) (w 0x7621a803708be 0x176427e82990661 0xde4a38584805f 0x109417681c70701)) (q (w 0x18341e688c110ae 0xdd425f848f006e 0x7401785bf08aa 0x7630b84350bb2) (w 0x128401b834f0c19 0xf1a017c6170caa 0x2d4137887d0346 0x183430b83710d32))) (q (q (w 0x94401785bf069e 0x2b200ec013003a 0x11ba00ec01d0bb2 0x2544033402f8396) (w 0x7413d40378696 0x760ee828b0bb2 0xf436441a38806 0x21141e3403d8e6e)) (q (w 0x5841348777099e 0x18ac06482f70196 0x16fc301807b04fa 0x176421180e304f2) (w 0x1024072825707ce 0x214305801d07f2 0x185c1b881dd0c12 0x67a065c1a30c1a)))) (q (q (q (w 0x1ec07080db0116 0xf9c27084230b7e 0x1024072861706e2 0x183400e80cb07f2) (w 0x1824042860b0346 0x11c186401d83ba 0x9c1c683e08117 0x1d2c35083010076)) (q (w 0xf9c1b886650e92 0x95c48084f10c1a 0x183c0ee82430c12 0x15b402b40cb803a) (w 0x142c2bb851f01d6 0x12f2023c0a3008e 0x1bdc1a8885b0542 0x11c1b88301055e))) (q (q (w 0x13ca072c4910fe6 0x14042fa88b70a72 0xec07240eb8806 0x2ba072c3710602) (w 0x199407280a5814a 0x123c06580eb0c1a 0x90c30285d90c26 0x7430781dd0c12)) (q (w 0xc0401d8046815f 0xdc43f9866507d6 0x11c1a2860c808f 0xab430285d90c26) (w 0x1cfc01381690c22 0x2bc221843d0986 0x183c0ee86090486 0xab41f382e9003a))))) (q (q (q (q (w 0x183c0ee8609015e 0x21b200ec617003a 0x1ea4000802305d6 0xc542af854b0ae2) (w 0x6261887f0716 0x11e184834910d9 0x2be2f38013029d 0x7ec0038093032d)) (q (w 0x32e008825a800f 0x74030805b0cd1 0x1860ec81e7010e 0x3ae31b800d0c71) (w 0x17220a7c00d0cf5 0x2a0b0c5c7010a 0x1e4100416989a6 0x5f60be801c832f))) (q (q (w 0x720cfc4cd044d 0x6a410541138226 0x6a645c800a8347 0x133c3e687d70451) (w 0xa441e3804d00d6 0x179c07082ef0c56 0x1cc416d805900ee 0x4407185d501ea)) (q (w 0x7438b80e0809b 0x20a03bc2db00ee 0x161414280e100ea 0x7ac1b8801d00aa) (w 0x1d411688c880eb 0x13435780770baa 0x2c0d483cd0d26 0x1d62b38668809b)))) (q (q (q (w 0x21ca02ec05d0039 0x5ec00e4077879e 0xf401380408107 0x342e340418d92) (w 0x6720bdc5c90baa 0x2420d4c639003e 0x123c499801d0dfa 0x5fa048c25709e2)) (q (w 0x1bb42a588b50206 0xec3e484330ae6 0xfa41f586650602 0x12fc0f184b9036e) (w 0x152c0bf410386e2 0xfa41f584330dda 0x21f434c85b082ff 0x20620dbc41504a2))) (q (q (w 0x38408081cb05de 0x16c403c806d00b2 0x95c3ae823101aa 0x178420a8253036e) (w 0x1b40c141b78e62 0x1b840e181970f42 0x8c402c8731036e 0xf4c32341838bc2)) (q (w 0x2dc0c1819d0352 0xea411e418380b2 0x6a432383d30df6 0x8c20cec5e1033a) (w 0x16c40328069032e 0x60c0ce8415036e 0xfe408041838bc2 0xc32080c1830812)))))) (q (q (q (q (q (w 0x6ba0cbc13f007a 0x85c1d2419d880e 0x7c422188fd054a 0x216c2b9880d0b46) (w 0x6d416087f3056a 0x2140dc41af83f6 0x6e6132831c836f 0xca0aac48702a9)) (q (w 0x4c42a403380be 0x72e24183688387 0x3620eec483059d 0x440fc40198032) (w 0x78e12a801c81b3 0x720f7c1ef0039 0x11dc00e410d821a 0x806239801c83f3))) (q (q (w 0x720b9c1730039 0x5c400e41ed83da 0x196032801c82e3 0x72031c0630039) (w 0x44400e405b80b6 0x82e125801c8223 0x720bac1750039 0x59400e416b82d6)) (q (w 0x4d609a801c82cb 0x7209bc1370039 0x4ec00e413d827a 0x43e087801c8277) (w 0x7208ac1150039 0x56c00e416d82da 0x4e609c801c82b7 0x50a00ec22d0039)))) (q (q (q (w 0x52c23e41438296 0x89e0a5847a842f 0x942116c14b08f1 0x78c26e414b8296) (w 0x6ec0404243879e 0x1712040c8af052e 0x3fc16086a10342 0x171446685bc8343)) (q (w 0x92e07f82c10d42 0x422128c7fb0cf2 0x144c05885430006 0x12a413982750a2e) (w 0x8e4095821b043a 0xe0fd8237027e 0x42a025c4a30095 0x9d44a740b180ba))) (q (q (w 0x28606380a08213 0x90a063c5d1039d 0x7f427b412b83f2 0x174444b41c38386) (w 0x13f210ec0130d16 0x1fdc25084c5103e 0x1da211bc1250f5a 0x8e61008435022a)) (q (w 0x20a115c1110455 0x2d20a4c17d0292 0x1e742e5417d83c6 0x1a2c170804f00ca) (w 0x78c34880b50026 0x30c296810a809f 0x30e06e80e10182 0x8740a2c3d30289))))) (q (q (q (q (w 0xc1a027c307009e 0x13c31d824f046a 0x42c03180b4809f 0x4e636f8139041e) (w 0xa60158029037d 0x18c0b681a30215 0x7c43dc402b80ba 0x2220b6c1e1106a)) (q (w 0x85434940b38166 0x16c42c404f809e 0x7c6091857883c3 0x21a10ac011057a) (w 0x12f40ec808d048a 0x6c2046c4a1096a 0x1394087806b03de 0x73c0c1829109d2))) (q (q (w 0x18ec32283770b86 0x39418441d98022 0xdc431e8821014a 0x18dc32281d90e9e) (w 0x7661d8812d0c76 0x43e24d810f0895 0x87602e80630215 0x106c00481d90c7d)) (q (w 0x2ec107821c83b3 0xf5c0d4820b0dbe 0x18f20ecc4d303b2 0x24408983e70426) (w 0x19141b882570622 0x5dc00e863b0c6e 0x232048c1d9003a 0xa142c285c300ca)))) (q (q (q (w 0x19141b884fb09ee 0x76c04888150122 0x13c33d408d8122 0x6cc13987148123) (w 0x12c01b8431073e 0xfc40e885b0946 0xdc4438842307b6 0x217c15a822f000a)) (q (w 0xd3418c417783f6 0xc21882c1014a 0xe09f81fb10be 0xc351827704c5) (w 0x4fc0c9871504e6 0xa141488737007a 0x4141d88011039e 0x76e14281ce83b3))) (q (q (w 0xc2c208420f854a 0x5bc2c3859307de 0x21c421183db041e 0x83e33b83710762) (w 0x74440c819d01a1 0x1cdc0358045023e 0xa4403281ef0506 0x38c0e785c7050a)) (q (w 0x764338885f041e 0x23408281fb0022 0xa1401e8002808b 0x1a2c34683b1039e) (w 0xe04680450cda 0x5dc07181d702c1 0x134c006867f0d0a 0xaa201ec105045e))))))))) (q (q (q (q (q (q (q (q (w 0x15b443484e10562 0xdc401280e303d6 0x19dc33581c110be 0x14082803d0ce2) (w 0xf5c04881fb045e 0xe04684d30006 0x6cc27882871051 0xdc16084b9091e)) (q (w 0xf9c36a885b06a6 0x21c405f842307b6 0x341178005056a 0xa7c0ea402586e2) (w 0x4341884037850a 0x7400881cf0522 0x11608682fa807b 0xf2046c0650169))) (q (q (w 0x4042e140038006 0xaa40ca8166807b 0x346006872d0e2a 0x4060dd85350035) (w 0xa082c3dd031d 0x87405b40038196 0x58618783cd023f 0x6a078c01d01e1)) (q (w 0x19f20b3c37d06f6 0x11417b417781e2 0x840df4045803a 0xa601486650046) (w 0x6a0c7c0850d09 0x13c20cac535034e 0xfa436a83530ffe 0x133411441bf87ce)))) (q (q (q (w 0x40c15641c18896 0x29433280e581ca 0x191431d863d0e9e 0x108a052c0050c82) (w 0x40e4028421037e 0x38c2e682c101d1 0x23e40ae83b10206 0x174c07181ae81d3)) (q (w 0x64407441038d36 0x5742a6808d0206 0x172c3c387b481d3 0x1a2434882c1011a) (w 0xd4c163408d81d2 0x2fc068817f04e6 0x2fe40284210846 0x7440d8833906fd))) (q (q (w 0x2fa068c06b011e 0x8fc09f40bf81fa 0x4cc332803b0146 0xec401482c10eae) (w 0x19c14381dc8077 0x57401d80be80cf 0x64c06888f90206 0x5740c8851101da)) (q (w 0x132c1e3403b8a9a 0x1d5c12682d90147 0x3442e5837503d6 0x1534288819101da) (w 0xec34486910582 0x2340b5816502ea 0x394184403b8402 0x23601483710582))))) (q (q (q (q (w 0xec0b881730169 0xee0028201014a 0x12e410881df0365 0x12841c3819b11a2) (w 0x37427e825904da 0x7ec087829101da 0xdc42a68435086e 0x3cc119801a814b)) (q (w 0x3b40c88731017f 0x28a068c54d0a22 0x344051c18905da 0xee00180110076) (w 0x3ac00882010149 0x29601d8003031e 0x34342808d0cf9 0x3ac00280a502ba))) (q (q (w 0x1b6a002c03b0122 0xc01dc13b0416 0xc9c2678246811b 0x164421a810f03a6) (w 0x12052c13b0402 0x852002c0030076 0x32c00240d18a02 0x2ee10e80ba800b)) (q (w 0x4340ad811d0215 0xc44115819f0412 0x7412b81470556 0x37600280110006) (w 0x42c07684af1261 0x8ac0cf8209021a 0x95c0a382ab0622 0xc00880dd003a)))) (q (q (q (w 0x151402b40dd800a 0xd442498655020e 0x8c3ab87c905be 0x8e160804706ce) (w 0x1f240ef871f0955 0x13c424784bf0972 0x2023c3e707d6 0x1d2c35088e70046)) (q (w 0x7bc04740018582 0x95c023402380d6 0x1934000875707d2 0x5dc34283710d02) (w 0x140018453010a 0x606e814f01ba 0x2062002c50103e1 0x11e179813d00b6))) (q (q (w 0x34001801101dd 0xb52000c0dd0002 0x112c2248325022a 0x12e40ef848f0366) (w 0x964250819b11a2 0x153414880ed09fa 0x43c31b81fb06e2 0x10dc21a8201014a)) (q (w 0x19dc33680030022 0x19c18140578002 0x16e0f585850ada 0x3b40ce81ef0585) (w 0x4403285110462 0x153402d85c70002 0x23431b81fb036a 0x19dc336800308a6)))))) (q (q (q (q (q (w 0x600080570cde 0x2a4020818d0a55 0x1e0038057804e 0x16e0088291082d) (w 0x600080d10005 0xc008854d0089 0x10cc04540018002 0x26c251816f0aba)) (q (w 0x79c4688371024e 0x142431f404584e6 0xa143738109008a 0x24042812d09fa) (w 0x260f388d10942 0x29c004841b0c89 0x3434240098002 0x24d414281e8808b))) (q (q (w 0x6cc18581ca80cf 0x1b9c084838504e6 0x128427e8285027e 0xdc446884bf037a) (w 0x240f3808500ce 0x31c35140678002 0x19e004800100ce 0x2403380c70d15)) (q (w 0x1e1c49b40098002 0xb943ba406783ce 0xf1416c82368117 0x4412d8008811b) (w 0xf340a580b88013 0x29e280862c814b 0xf1c1cd8699056d 0x170c01e887d05da)))) (q (q (q (w 0x128427e82850b0a 0x134c0a581e711a2 0x18ec00080090022 0x128437484ba8153) (w 0x3cc11840c789fa 0x12bc46886550b96 0xa1427e84a1095a 0x31a06ec1e70dce)) (q (w 0x9c414b81bb01e6 0x2400880dd01cb 0x2a600081e70152 0x13f406384ad01e5) (w 0x132c3a08736818f 0xbb40dd83c7050a 0x9c407680bf095a 0x3742a687310a22))) (q (q (w 0x2a400080090022 0x1c40d0869a8153 0x3cc0808429015a 0xa5c284854d095a) (w 0x2a400480010022 0xd1c142819680e3 0xf9c20480f30202 0x1ac0d040ad8762)) (q (w 0x2b443c869b0206 0x1534288819101da 0x400880710c8a 0x1a4435386630012) (w 0x34400440718152 0x124214407180e2 0xa5c0dd80f30a9a 0xa5c29a81bb0036))))) (q (q (q (q (w 0x22f2004c0090022 0x24024c14b09a6 0x26000807109a6 0x11400480a70001) (w 0xc5c31e400980e2 0x25c264874b085e 0x6141f0825d04be 0xdc4186809b0d52)) (q (w 0x89c0c183e70116 0x1b9c0c9803d068e 0x170c0e782850522 0x134c31f863b06ee) (w 0x19d40f380090022 0x76c373403d8002 0x9614e802480e3 0xa4408c849b0381))) (q (q (w 0x89c0388271039e 0x24000801109a6 0x8dc19f848a8117 0x142053c937024a) (w 0x39c3a4874b0d66 0x9041f380a70d2a 0x9415381e706e2 0x79c13c803d00e2)) (q (w 0x22c00480010cea 0x29c3758932804b 0x8dc038827105fe 0xf4012868b126e) (w 0x2400081e704f2 0x85c2678268804b 0x6c17680a3078e 0x79439880f505ee)))) (q (q (q (w 0x94028c54d007b 0x4004801109a6 0x2dc2a985c2804b 0x230443782d9047a) (w 0xf3413c830f0022 0x154a038c009004a 0x8f405b85cf05b2 0x1c404683c1078a)) (q (w 0xc3c1e680110002 0x15340f24071804a 0x2dc267802d0452 0xf3445c810b0782) (w 0x44038802d861e 0xa02012c0250012 0x2409840718a02 0xbf441f408b804a))) (q (q (w 0x3e40a8815302da 0xb741e384cf0452 0xcfc11b821105b2 0x49434886a70cc6) (w 0x142051c6a304ae 0x22c051801109a6 0x1460048001004a 0x232045c00904f1)) (q (w 0xb2051c6a3079a 0x22c32280a30022 0x4004802500a2 0x640c080b6804b) (w 0xddc2e484d307ae 0x94006867b0012 0x144004807080a3 0x31a004c025008a))))))) (q (q (q (q (q (q (w 0xa1426f81cf0506 0x4409786e70b8e 0x2433b81e70cda 0x19dc0f380e50002) (w 0x2431b80010012 0x17d40fe8004804b 0x160128011079a 0x24c1858385092d)) (q (w 0x5bc09081cb0b4a 0x1b2439b810904e6 0x13f41428935029a 0x23440de89330942) (w 0x192433983710052 0x14000867703ce 0x79c0ff40298012 0x11600480010cee))) (q (q (w 0x19c4092809b01ed 0xa44373803d0326 0x6541b880370532 0x171c022825701ea) (w 0x19cc00884d306ee 0xa40008677000a 0x292014c0090cda 0x4014822f09a6)) (q (w 0xb43384037800a 0xa41e68011011a 0x40048005006e 0x42698048800b) (w 0x6012822f000a 0x256400c82490215 0xddc2e384d307ae 0x19dc002866d0002)))) (q (q (q (w 0x31406440018012 0x60658000800b 0x2610180930475 0x2012c0590215) (w 0x441734029911a 0xde0088252805b 0xf3c0f180770175 0x18403c8230807b)) (q (w 0x7bc13540458022 0x42c02381e1039e 0x1054138875d01a6 0xa4406140478022) (w 0x126008806900d6 0x12402280470545 0xf9c2c285d5082a 0x2540804045807a))) (q (q (w 0xa140e7854d0a22 0x11600883e7008a 0xf6022803d0d5d 0x1362022c3e7006d) (w 0x223433c404783f2 0x1a6443e810a80a3 0xae4067814b0182 0x166008849900da)) (q (w 0x38417684b1005d 0x8c403c80590bce 0x1a7400884350e62 0xe7c1f185d50496) (w 0xbe01e805107ce 0x27202cc8710d5d 0x4a434e80618022 0x14401e83e7005e))))) (q (q (q (q (w 0xa640e7402f8d4a 0xf8c2ea823100d3 0xf422983e7073e 0x1ae0088051005e) (w 0x4a434e801104f5 0x114c02883e700d6 0xbe022802f007a 0x8c201ec1cd0c6d)) (q (w 0x6a028c011030e 0x133c040406b8932 0x334165406d8782 0x1094405845d00da) (w 0x1b600883cd1182 0xbc022869307ce 0x37c00a8088805f 0x1160f68328802b))) (q (q (w 0x3b2038c01102c5 0x440c840778022 0x22e00881aa8103 0xbea049c01105ed) (w 0x4410340958022 0x27600882308137 0xb42051c0110521 0x4415c40a58022)) (q (w 0x160088004814f 0x37c19b88e90bcd 0x36a008c087011e 0xe6c06083c701be) (w 0x21c06b808a8153 0x1240f781d10022 0x2a410e85850baa 0x1abc0e782850146)))) (q (q (q (w 0x24d432340118d26 0x1a940e78285052e 0x19a2008c0110117 0x2da054c69910fa) (w 0x1e2410e40ad879a 0x4446080ad01be 0x50403b40118116 0x3ca022c0450102)) (q (w 0x8c0f7808706b2 0x144403b8049013a 0x6ec204858c8047 0x19401140878202) (w 0x21c14285850baa 0x1534288808100ee 0x8e35786930022 0x11bc0a180430169))) (q (q (w 0x153407984ad05da 0x10d4117814b00c2 0x441d882510d3a 0x102414b81948087) (w 0x10c323802d014e 0x94434e84e10baa 0xb601786930762 0x10e008824905e9)) (q (w 0x1abc021878b0ba9 0x8c0168693005e 0x230417684568047 0x46011801100da) (w 0x70a011c49b0145 0x44016c3cf09fe 0x126424d80728023 0x10543ae8074805f)))))) (q (q (q (q (q (w 0x17e02f83ca8087 0x1b6a036c4070139 0x179a039c20b0272 0x7ac19285d5034e) (w 0x199c30f82a90ae6 0x12cc17c40758d56 0x26c007823900fe 0x249401785e703ee)) (q (w 0x35435c80f50086 0x104c03a82710d6e 0xc14203840d0816 0x4414d86870d5e) (w 0xa6449280a4801f 0xa6c203800f0146 0x112007c6470022 0xa6c20380510092))) (q (q (w 0xbe07185d500ca 0xbc02c8011001e 0x1eda007c0730022 0xa2401f8423065a) (w 0xdc435586670446 0x164206840b0d5e 0xbe0088687001e 0x105401780a90ba9)) (q (w 0x191c0a5829b080e 0x1dfa017c011001e 0x1b4054829900f2 0x52c01780e30baa) (w 0x3e008829b001e 0x153403080810d71 0xa6c00784070836 0x105408f400f8022)))) (q (q (q (w 0x1632017c3fd07a2 0xc433c403f8246 0x1a1c042800f0d26 0x204277400f8022) (w 0x101c01b403183da 0x10e27f820c806f 0x10a01bc037001d 0x5a400981b905c2)) (q (w 0x23a021c00f0022 0x171c18d80650062 0x24b40ac856d07ce 0x10f415f82c50156) (w 0xacc24788d70862 0x10c27f804701b2 0x19cc00981b903c6 0x5a4042803d0c92))) (q (q (w 0x225a018c00f0022 0x36430e82b30046 0x19b401e803109fe 0x21400980370372) (w 0x8e008800f02d2 0x101c48884ff0331 0x5a404280230cee 0x3c4438011001e)) (q (w 0x46014867e801f 0x19ea011c0290c71 0xa434040318052 0xf6014867c806f) (w 0x1a02021c0290d09 0xa40074045836e 0x146021800e808f 0x24400780530001))))) (q (q (q (q (w 0x57c0354053808e 0x41e883130a76 0xa4029800f0cfe 0x14e0078031001e) (w 0x14c02cc01f001d 0x8a029c00f0002 0x1da011c00f0076 0x30409b80a1035a)) (q (w 0x8e40858099072e 0x6a2030c201086a 0xec011800f0762 0x864003821a8047) (w 0x1a01dc1fb036a 0x86c021837103ea 0x14c01b81fb0432 0x23da003c00f08a6))) (q (q (w 0x89409e801705e2 0x101c030809b01ea 0xe740038271111a 0x80402c810f0046) (w 0xdc01d4007886a 0x3c229839d0046 0x164003803d017a 0x1e0078001001e)) (q (w 0x904438883d0845 0x10c24783710096 0x101c25484f10b1e 0x7ec42f868104e2) (w 0x5640214017801e 0x13242be8155020a 0x27c04b85630862 0xe740208057050e)))) (q (q (q (w 0x1cb4013885f0d02 0x4400b81fb0436 0x4602c800f000e 0x9d4396865f0085) (w 0x4600780590022 0x164008802f0cf5 0x4403981a88023 0x3c0038003001e)) (q (w 0x10a001c00f0052 0xcca003c00f003e 0x6cc2d381250616 0x15c14385590012) (w 0x178c396814d01f6 0x123c27882710e2a 0xdc44688933037a 0x11400381e7080e))) (q (q (w 0xc02381a9073a 0x7cc0484007801e 0x134c0a58007008e 0x3c000800f0006) (w 0xeb40e288b0800f 0x1e40c082cd0ee6 0xa544218195034e 0xdc4499848f014a)) (q (w 0x1c1bb85c9080e 0x2602380910006 0x87c01080390d75 0x1d6c13881570432) (w 0x240bc832f01fe 0x24420383770b92 0x3c023866b03ce 0x1c48480510006)))))))) (q (q (q (q (q (w 0xc1ce80008007 0x4007801f001e 0x95c35a4003801e 0x24cc24780078006) (w 0x2600f868506e2 0xc00382570069 0x62c44483d1075e 0x7c07880090122)) (q (w 0x1c2004c003111a 0x3d42f3849b0c56 0xc14003840704ae 0x2400181450006) (w 0x26001801c800f 0x3e08580630291 0x17404181350129 0x44c188400f801e))) (q (q (w 0x2008c0090006 0x43434017800e 0xb8c02f8014803b 0x1bc26785d5078e) (w 0xa1405182290446 0x42c00d81010236 0x1cc413e804d01ea 0x5c001868704ae)) (q (w 0x5c14d40118022 0x4600883b1000e 0x28c04984e30035 0x19da00ac0030e62) (w 0xa4c463401b800e 0x6c00fc0850016 0x6e001801109a6 0x44c0fc81a3001d)))) (q (q (q (w 0x1c00887190026 0xb2438c80670006 0x4400d84d3000e 0x134c00f400f8006) (w 0x3e001800f0022 0x134c01680850015 0x1c31b80110017 0x2140b4400f801e)) (q (w 0x6e00086788023 0x45a00fc0030409 0xc11440218006 0x9e00182208047) (w 0x46a014c0030231 0xc12b402d8006 0xd60018718805f 0x9f201bc00304f1))) (q (q (w 0xc17440398006 0xf600180948077 0x71a020c0030621 0xc16b40438006) (w 0x11e0018292808b 0x44200cc0030031 0xc026404b8006 0xae001802a809b)) (q (w 0x92001c0030009 0x982002c0b70492 0x11c29f402583f2 0x11e00780170d5e) (w 0xbd2018c0310d25 0xa6a028c3cd0eba 0x58401840118022 0x21400b8687001e))))) (q (q (q (q (w 0x242029c0070036 0x14c007812b004a 0xc60278030804b 0x1a426780810045) (w 0x22e4085802d0782 0xc41e68453061e 0x9c0284023801e 0x109426883810172)) (q (w 0xc8405781230732 0xd0c0214027879a 0xf3417a8435004e 0xc400b80230d4a) (w 0x5e003801d001e 0xca00ec055126d 0x42c03d802d0392 0x12402f82670112))) (q (q (w 0x5ec001801902ce 0x1c1d881e7003a 0x11c0d280248007 0xec40d2817a803b) (w 0x1c00b8025008e 0x8c00c80048047 0x2040dd803e800b 0x10d4070807d00b6)) (q (w 0xdec02480b28033 0xfc0bd803d00f6 0xa6400e8029003e 0x1a9400280190146) (w 0xec402380250006 0x5c007800d0062 0x232001c0070036 0xc009868b079e)))) (q (q (q (w 0xc443800f004a 0x3c4438090800b 0x191a001c0050006 0x18ec0038001110e) (w 0xe01b800f0006 0x2d2002c0010021 0x10401c804b0162 0x2402240078012)) (q (w 0x6c00380048013 0x1e0be80058012 0x78c003802b0e11 0x101c01d4005800a) (w 0xd438440078006 0x1c00d8013045a 0x1752002c003000a 0xa1401085850066))) (q (w 0x42c1698101002a 0xe4017804d01ea 0x1c00180010d0e 0x1a4c00380010d5e) (w 0x1404280070002 0x2800b0196 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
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
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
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
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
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
  have u125 := (R u127 (R u126 (R u121 Z3132 121) 126) 127)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2751668 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u57 Z1248 57),(R u78 Z2370 78),Z4017⟩,⟨(R Z349 u69 69),(R u126 (R u78 Z1545 78) 126),(R u37 (R u21 Z2710 21) 37),Z4127⟩,⟨Z899,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R u127 (R u126 Z3293 126) 127),Z899⟩,⟨(R u21 Z1046 21),(R (R Z2060 u100 100) u120 120),Z3742,(R u21 Z1046 21)⟩⟩,⟨⟨(R u1 Z37 1),Z1315,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4039⟩,⟨(R (R Z455 u74 74) u75 75),(R u32 Z1620 32),Z2806,Z4149⟩,⟨Z941,(R u101 Z1898 101),Z3353,Z941⟩,⟨(R u85 Z1104 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3814,(R u85 Z1104 85)⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1390 u75 75) u123 123),(R (R (R Z2565 u52 52) u58 58) u178 178),Z4059⟩,⟨(R u79 (R u78 Z645 78) 79),(R u36 Z1726 36),(R u57 Z2923 57),(R u79 (R u78 Z645 78) 79)⟩,⟨Z981,(R u101 Z1938 101),Z3470,Z981⟩,⟨(R u21 Z1144 21),(R (R (R Z2219 u75 75) u111 111) u123 123),Z3901,(R u21 Z1144 21)⟩⟩,⟨⟨Z179,(R u21 Z1458 21),Z2627,Z4094⟩,⟨(R (R (R u79 (R Z775 u75 75) 79) u80 80) u111 111),(R u36 Z1773 36),(R u57 Z3124 57),(R (R (R u79 (R Z775 u75 75) 79) u80 80) u111 111)⟩,⟨Z1022,(R Z2009 u111 111),Z3524,Z1022⟩,⟨(R u32 Z1193 32),(R u37 Z2287 37),Z3986,(R u32 Z1193 32)⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),(R u121 Z1268 121),(R u126 (R u78 Z2375 78) 126),Z4023⟩,⟨(R Z401 u80 80),(R u32 Z1558 32),(R u101 (R u85 Z2736 85) 101),Z4133⟩,⟨Z906,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z3318,Z906⟩,⟨(R u85 Z1064 85),(R u57 Z2067 57),Z3752,(R u85 Z1064 85)⟩⟩,⟨⟨(R u1 Z44 1),(R (R Z1338 u74 74) u122 122),(R (R Z2485 u80 80) u111 111),Z4043⟩,⟨(R (R Z481 u12 12) u14 14),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R Z2830 u63 63),(R Z4155 u120 120)⟩,⟨Z954,(R u37 Z1907 37),Z3372,Z954⟩,⟨(R u85 Z1109 85),(R (R Z2166 u74 74) u122 122),Z3821,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z127 65),(R u76 Z1423 76),(R Z2588 u122 122),Z4081⟩,⟨(R u78 Z705 78),Z1732,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u78 Z705 78)⟩,⟨Z988,(R u37 Z1959 37),Z3495,Z988⟩,⟨(R u85 Z1159 85),Z2252,Z3908,(R u85 Z1159 85)⟩⟩,⟨⟨(R u78 Z284 78),(R u85 Z1475 85),(R Z2642 u123 123),Z4098⟩,⟨(R u21 (R u1 Z836 1) 21),Z1785,(R u126 Z3200 126),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1026,Z2019,Z3604,Z1026⟩,⟨Z1201,Z2330,Z3996,Z1201⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u121 Z1280 121),(R (R Z2408 u15 15) u63 63),Z4027⟩,⟨Z406,(R u127 (R u79 Z1595 79) 127),Z2765,(R Z4137 u120 120)⟩,⟨Z923,(R u37 Z1879 37),Z3322,Z923⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u57 Z2080 57),Z3756,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1352,(R u57 Z2490 57),Z4047⟩,⟨(R (R Z534 u12 12) u15 15),(R u37 (R u1 Z1678 1) 37),Z2851,(R (R Z534 u12 12) u15 15)⟩,⟨Z962,(R u37 Z1913 37),Z3420,Z962⟩,⟨Z1128,Z2170,Z3854,Z1128⟩⟩,⟨⟨(R u36 Z151 36),(R u76 Z1434 76),(R Z2593 u122 122),Z4085⟩,⟨(R (R u78 (R Z720 u74 74) 78) u80 80),Z1758,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R (R u78 (R Z720 u74 74) 78) u80 80)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1970 37),Z3501,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R u85 Z1169 85),(R u76 Z2262 76),Z3913,(R u85 Z1169 85)⟩⟩,⟨⟨(R u78 Z293 78),Z1500,Z2675,Z4117⟩,⟨(R u85 (R u65 Z862 65) 85),Z1810,(R u126 (R (R Z3209 u122 122) u125 125) 126),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1033,(R u36 Z2028 36),Z3644,Z1033⟩,⟨(R (R Z1230 u96 96) u120 120),(R u126 Z2358 126),Z4002,(R (R Z1230 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2444,Z4031⟩,⟨(R u1 Z417 1),(R u127 (R u79 Z1599 79) 127),(R u126 Z2796 126),Z4143⟩,⟨Z927,(R u101 Z1890 101),Z3327,Z927⟩,⟨(R u21 Z1081 21),(R u121 Z2102 121),Z3773,(R u21 Z1081 21)⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2548,Z4055⟩,⟨(R (R u76 (R (R Z614 u74 74) u75 75) 76) u80 80),(R u101 (R u65 Z1704 65) 101),(R (R (R Z2880 u52 52) u64 64) u184 184),(R (R u76 (R (R Z614 u74 74) u75 75) 76) u80 80)⟩,⟨Z970,(R u101 Z1934 101),Z3428,Z970⟩,⟨(R u21 Z1140 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3872,(R u21 Z1140 21)⟩⟩,⟨⟨(R u76 Z172 76),Z1447,(R (R (R Z2616 u52 52) u59 59) u179 179),Z4089⟩,⟨(R (R u79 (R Z771 u75 75) 79) u80 80),Z1765,(R (R Z3100 u122 122) u123 123),(R (R u79 (R Z771 u75 75) 79) u80 80)⟩,⟨Z1016,(R u101 Z1988 101),Z3517,Z1016⟩,⟨Z1182,Z2276,Z3982,Z1182⟩⟩,⟨⟨(R u79 Z334 79),(R u126 Z1533 126),(R (R Z2696 u100 100) u120 120),Z4121⟩,⟨Z883,(R Z1815 u100 100),(R u127 (R (R Z3259 u123 123) u125 125) 127),Z883⟩,⟨Z1038,Z2035,Z3666,Z1038⟩,⟨Z1235,(R u126 (R u78 Z2365 78) 126),Z4008,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z1251 57),(R u126 (R u78 Z2371 78) 126),Z4018⟩,⟨(R Z378 u136 136),(R u126 (R u78 Z1546 78) 126),(R u37 (R u21 Z2716 21) 37),Z4128⟩,⟨Z901,(R (R (R u36 Z1840 36) u44 44) u164 164),(R u127 Z3296 127),Z901⟩,⟨(R u21 Z1057 21),(R (R Z2062 u100 100) u120 120),Z3745,(R u21 Z1057 21)⟩⟩,⟨⟨(R u1 Z38 1),Z1316,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4040⟩,⟨Z469,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2812,(R Z4150 u120 120)⟩,⟨Z944,(R u101 (R Z1904 u69 69) 101),Z3355,Z944⟩,⟨(R u85 Z1106 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3816,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1391 u75 75) u123 123),(R (R (R Z2567 u52 52) u58 58) u178 178),Z4060⟩,⟨(R u79 (R u78 Z647 78) 79),(R u36 Z1727 36),(R u57 Z2926 57),(R u79 (R u78 Z647 78) 79)⟩,⟨Z983,(R u101 Z1939 101),Z3488,Z983⟩,⟨(R Z1154 u151 151),(R (R Z2220 u75 75) u123 123),Z3902,(R Z1154 u151 151)⟩⟩,⟨⟨(R u76 Z181 76),(R u21 Z1461 21),Z2630,(R Z4095 u120 120)⟩,⟨(R u32 Z797 32),(R u36 Z1774 36),(R (R Z3129 u62 62) u63 63),(R u32 Z797 32)⟩,⟨Z1023,Z2011,Z3525,Z1023⟩,⟨(R u32 Z1197 32),(R u37 Z2290 37),Z3990,(R u32 Z1197 32)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u121 Z1271 121),Z2383,Z4024⟩,⟨(R Z403 u80 80),(R (R Z1579 u15 15) u63 63),(R u101 (R u85 Z2742 85) 101),Z4134⟩,⟨Z908,(R u37 Z1873 37),Z3319,Z908⟩,⟨(R u85 Z1066 85),(R u57 Z2070 57),Z3753,(R u85 Z1066 85)⟩⟩,⟨⟨(R u1 Z45 1),(R (R Z1339 u74 74) u122 122),(R (R Z2486 u80 80) u111 111),Z4044⟩,⟨Z528,(R u37 (R u1 Z1666 1) 37),(R Z2832 u63 63),Z4156⟩,⟨Z956,(R u37 Z1908 37),Z3412,Z956⟩,⟨(R u85 Z1110 85),(R (R Z2167 u74 74) u122 122),Z3823,(R u85 Z1110 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u76 Z1428 76),(R Z2589 u122 122),Z4082⟩,⟨(R u78 Z706 78),Z1737,(R u121 Z2942 121),(R u78 Z706 78)⟩,⟨Z989,(R u37 Z1960 37),Z3496,Z989⟩,⟨(R u85 Z1166 85),(R u76 Z2253 76),Z3909,(R u85 Z1166 85)⟩⟩,⟨⟨(R u78 Z287 78),(R u85 Z1487 85),(R Z2644 u123 123),Z4114⟩,⟨(R u21 (R u1 Z842 1) 21),Z1791,(R u126 (R (R Z3205 u122 122) u125 125) 126),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1030,(R u36 Z2022 36),Z3612,Z1030⟩,⟨(R u32 Z1202 32),Z2340,Z3998,(R u32 Z1202 32)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1288,Z2435,Z4028⟩,⟨(R u1 Z408 1),(R u79 Z1596 79),Z2766,Z4138⟩,⟨Z924,(R u37 Z1882 37),Z3323,Z924⟩,⟨Z1076,(R u121 Z2093 121),Z3757,Z1076⟩⟩,⟨⟨(R Z87 u74 74),Z1355,Z2511,Z4051⟩,⟨(R u76 Z611 76),(R u101 (R u65 Z1692 65) 101),(R u127 Z2852 127),(R u76 Z611 76)⟩,⟨Z967,(R Z1931 u166 166),Z3424,Z967⟩,⟨Z1129,Z2188,Z3866,Z1129⟩⟩,⟨⟨(R u36 Z157 36),(R u76 Z1436 76),Z2594,Z4086⟩,⟨(R (R u78 Z721 78) u80 80),(R Z1759 u100 100),Z3052,(R (R u78 Z721 78) u80 80)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1972 37),Z3503,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨(R u85 Z1170 85),(R u76 Z2265 76),(R Z3914 u120 120),(R u85 Z1170 85)⟩⟩,⟨⟨(R Z296 u69 69),(R u32 Z1501 32),Z2677,Z4118⟩,⟨(R u85 (R u65 Z868 65) 85),Z1811,(R u126 (R Z3210 u122 122) 126),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1034,(R u36 Z2029 36),Z3661,Z1034⟩,⟨(R (R Z1232 u96 96) u120 120),(R u78 Z2359 78),Z4004,(R (R Z1232 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2450,Z4034⟩,⟨(R u1 Z420 1),(R u32 Z1608 32),(R u126 Z2797 126),(R Z4144 u120 120)⟩,⟨Z929,(R u101 Z1892 101),Z3328,Z929⟩,⟨(R u21 Z1083 21),(R u121 Z2106 121),Z3774,(R u21 Z1083 21)⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2560,Z4056⟩,⟨(R (R u76 (R Z616 u75 75) 76) u80 80),Z1712,(R (R (R Z2881 u52 52) u64 64) u184 184),(R (R u76 (R Z616 u75 75) 76) u80 80)⟩,⟨Z971,(R u101 Z1935 101),Z3441,Z971⟩,⟨(R u21 Z1141 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3898,(R u21 Z1141 21)⟩⟩,⟨⟨Z173,(R u21 Z1449 21),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4090⟩,⟨(R (R (R u79 (R Z772 u75 75) 79) u80 80) u111 111),(R u36 Z1770 36),(R (R Z3101 u122 122) u123 123),(R (R (R u79 (R Z772 u75 75) 79) u80 80) u111 111)⟩,⟨Z1019,(R u101 Z1996 101),Z3519,Z1019⟩,⟨(R u32 Z1187 32),(R u37 Z2278 37),Z3983,(R u32 Z1187 32)⟩⟩,⟨⟨(R u79 Z335 79),(R u126 (R u78 Z1536 78) 126),(R (R Z2698 u100 100) u120 120),Z4124⟩,⟨Z894,(R u36 Z1819 36),(R u127 (R (R (R Z3260 u111 111) u123 123) u125 125) 127),Z894⟩,⟨Z1039,Z2046,Z3668,Z1039⟩,⟨(R u57 Z1239 57),(R u126 Z2367 126),(R Z4009 u120 120),(R u57 Z1239 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1256,(R u126 Z2372 126),Z4020⟩,⟨Z380,Z1553,(R u37 (R u21 Z2719 21) 37),(R Z4129 u120 120)⟩,⟨Z903,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R u126 Z3302 126),Z903⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2063 u100 100) u120 120),Z3746,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u1 Z39 1),(R Z1336 u122 122),(R (R Z2483 u80 80) u111 111),Z4041⟩,⟨Z479,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2813,Z4151⟩,⟨Z945,Z1905,Z3357,Z945⟩,⟨(R u85 Z1107 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3817,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1392 u75 75) u123 123),Z2579,(R Z4061 u120 120)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u36 Z1728 36),(R u57 Z2927 57),(R u79 (R u78 Z648 78) 79)⟩,⟨Z984,(R u101 Z1941 101),Z3489,Z984⟩,⟨(R u85 Z1156 85),(R (R (R Z2221 u75 75) u111 111) u123 123),Z3905,(R u85 Z1156 85)⟩⟩,⟨⟨(R u76 Z184 76),(R u21 Z1462 21),Z2639,(R Z4096 u120 120)⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),(R u36 Z1775 36),(R u126 Z3198 126),(R (R (R Z799 u12 12) u14 14) u15 15)⟩,⟨Z1024,(R u36 Z2016 36),Z3560,Z1024⟩,⟨(R u32 Z1199 32),(R (R Z2325 u111 111) u125 125),Z3991,(R u32 Z1199 32)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 Z1274 121),Z2387,Z4025⟩,⟨(R Z404 u80 80),(R u79 Z1591 79),(R u101 (R u85 Z2745 85) 101),Z4135⟩,⟨Z920,(R u37 Z1875 37),Z3320,Z920⟩,⟨(R u85 Z1068 85),(R u57 Z2074 57),Z3754,(R u85 Z1068 85)⟩⟩,⟨⟨(R u65 Z64 65),(R (R Z1340 u74 74) u122 122),(R Z2487 u80 80),Z4045⟩,⟨Z532,(R u37 (R u1 Z1672 1) 37),(R u127 Z2849 127),Z4157⟩,⟨Z957,(R u37 Z1910 37),Z3413,Z957⟩,⟨(R u85 Z1111 85),(R (R Z2168 u74 74) u122 122),Z3824,(R u85 Z1111 85)⟩⟩,⟨⟨(R Z139 u75 75),Z1429,(R Z2591 u122 122),Z4083⟩,⟨(R (R u78 (R Z718 u74 74) 78) u80 80),Z1755,(R u121 Z2943 121),(R (R u78 (R Z718 u74 74) 78) u80 80)⟩,⟨Z990,(R u37 Z1961 37),Z3498,Z990⟩,⟨(R u85 Z1167 85),(R u76 Z2256 76),Z3910,(R u85 Z1167 85)⟩⟩,⟨⟨(R u78 Z288 78),(R u85 Z1490 85),(R Z2645 u123 123),Z4115⟩,⟨(R u21 (R u1 Z847 1) 21),Z1808,(R u126 (R (R Z3206 u122 122) u125 125) 126),(R u21 (R u1 Z847 1) 21)⟩,⟨Z1031,(R u36 Z2023 36),Z3613,Z1031⟩,⟨Z1214,(R (R Z2353 u14 14) u62 62),Z3999,Z1214⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1293,Z2437,Z4029⟩,⟨(R u1 Z414 1),(R u127 Z1597 127),(R Z2777 u62 62),Z4141⟩,⟨Z925,(R u37 (R Z1888 u5 5) 37),Z3325,Z925⟩,⟨(R u21 Z1077 21),(R u121 Z2096 121),Z3765,(R u21 Z1077 21)⟩⟩,⟨⟨Z88,Z1358,(R u121 Z2516 121),Z4052⟩,⟨(R (R u76 (R (R Z612 u74 74) u75 75) 76) u80 80),(R u101 (R u65 Z1698 65) 101),(R Z2855 u120 120),(R (R u76 (R (R Z612 u74 74) u75 75) 76) u80 80)⟩,⟨Z968,(R u101 Z1932 101),Z3425,Z968⟩,⟨(R u21 Z1130 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3868,(R u21 Z1130 21)⟩⟩,⟨⟨(R u36 Z160 36),(R u76 Z1440 76),Z2610,Z4087⟩,⟨(R (R u78 (R Z723 u74 74) 78) u80 80),(R Z1760 u100 100),Z3095,(R (R u78 (R Z723 u74 74) 78) u80 80)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1985 101),Z3505,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R u85 Z1171 85),(R u76 Z2268 76),Z3915,(R u85 Z1171 85)⟩⟩,⟨⟨Z300,(R u32 Z1511 32),Z2682,Z4119⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1813 u100 100),(R u127 Z3246 127),(R u85 (R u65 Z873 65) 85)⟩,⟨Z1035,(R u36 Z2030 36),Z3663,Z1035⟩,⟨(R (R Z1233 u96 96) u120 120),(R u126 Z2361 126),Z4006,(R (R Z1233 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4036⟩,⟨(R u1 Z421 1),(R u32 Z1609 32),Z2798,Z4145⟩,⟨Z930,(R u101 Z1894 101),Z3351,Z930⟩,⟨(R u21 Z1085 21),Z2117,Z3810,(R u21 Z1085 21)⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z2562 u52 52) u58 58) u178 178),Z4057⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u36 Z1723 36),(R (R (R Z2884 u52 52) u64 64) u184 184),(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨Z972,(R u101 Z1936 101),Z3449,Z972⟩,⟨(R u21 Z1142 21),Z2198,Z3899,(R u21 Z1142 21)⟩⟩,⟨⟨(R u76 Z175 76),(R u21 Z1452 21),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4092⟩,⟨(R (R (R u79 (R Z773 u75 75) 79) u80 80) u111 111),(R u36 Z1771 36),(R (R Z3102 u122 122) u123 123),(R (R (R u79 (R Z773 u75 75) 79) u80 80) u111 111)⟩,⟨Z1020,(R u101 Z1997 101),Z3521,Z1020⟩,⟨Z1189,(R u37 Z2281 37),Z3984,Z1189⟩⟩,⟨⟨(R u79 Z343 79),(R u78 Z1543 78),(R (R Z2699 u100 100) u120 120),Z4125⟩,⟨Z897,(R u36 Z1822 36),(R u127 (R (R (R Z3263 u111 111) u123 123) u125 125) 127),Z897⟩,⟨Z1041,Z2052,Z3670,Z1041⟩,⟨(R u57 Z1242 57),(R u78 Z2368 78),(R Z4010 u120 120),(R u57 Z1242 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u121 Z1265 121),(R u126 (R u78 Z2374 78) 126),Z4021⟩,⟨(R Z400 u80 80),(R u32 Z1554 32),(R u37 (R u21 Z2720 21) 37),Z4130⟩,⟨Z904,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z3317,Z904⟩,⟨(R u85 Z1060 85),Z2064,Z3749,(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z43 1),(R (R Z1337 u74 74) u122 122),(R (R Z2484 u80 80) u111 111),Z4042⟩,⟨(R (R Z480 u12 12) u14 14),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R Z2827 u63 63),(R Z4154 u120 120)⟩,⟨Z946,(R u37 Z1906 37),Z3359,Z946⟩,⟨(R u85 Z1108 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3820,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1393 u75 75) u123 123),Z2586,Z4062⟩,⟨(R u78 Z650 78),Z1729,(R u57 Z2928 57),(R u78 Z650 78)⟩,⟨Z985,Z1958,Z3491,Z985⟩,⟨(R u85 Z1157 85),(R (R (R Z2222 u75 75) u111 111) u123 123),Z3907,(R u85 Z1157 85)⟩⟩,⟨⟨(R (R Z268 u5 5) u14 14),(R Z1470 u157 157),(R Z2641 u123 123),Z4097⟩,⟨Z830,Z1782,(R u126 Z3199 126),Z830⟩,⟨Z1025,(R u36 Z2017 36),Z3602,Z1025⟩,⟨(R u32 Z1200 32),Z2329,Z3992,(R u32 Z1200 32)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u121 Z1277 121),(R (R Z2406 u15 15) u63 63),Z4026⟩,⟨(R Z405 u80 80),(R u127 Z1592 127),Z2753,Z4136⟩,⟨Z922,(R u37 Z1878 37),Z3321,Z922⟩,⟨(R u85 Z1073 85),(R u57 Z2076 57),Z3755,(R u85 Z1073 85)⟩⟩,⟨⟨(R u65 Z68 65),Z1341,Z2488,(R Z4046 u120 120)⟩,⟨(R (R Z533 u12 12) u15 15),(R u37 (R u1 Z1677 1) 37),(R u127 Z2850 127),(R Z4162 u120 120)⟩,⟨Z959,(R u37 Z1911 37),Z3415,Z959⟩,⟨(R u85 Z1112 85),(R (R Z2169 u74 74) u122 122),Z3825,(R u85 Z1112 85)⟩⟩,⟨⟨Z141,(R u76 Z1430 76),(R Z2592 u122 122),Z4084⟩,⟨(R (R u78 (R Z719 u74 74) 78) u80 80),Z1757,(R u121 Z2944 121),(R (R u78 (R Z719 u74 74) 78) u80 80)⟩,⟨Z992,(R u37 Z1969 37),Z3500,Z992⟩,⟨(R u85 Z1168 85),(R u76 Z2259 76),Z3911,(R u85 Z1168 85)⟩⟩,⟨⟨(R u78 Z290 78),(R Z1496 u125 125),(R Z2646 u123 123),Z4116⟩,⟨(R u21 (R u1 Z849 1) 21),Z1809,(R u126 (R (R Z3207 u122 122) u125 125) 126),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1032,Z2025,Z3635,Z1032⟩,⟨Z1220,(R (R Z2354 u14 14) u62 62),Z4000,Z1220⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1305,Z2439,(R Z4030 u120 120)⟩,⟨(R u1 Z415 1),(R u127 (R u79 Z1598 79) 127),(R Z2778 u62 62),Z4142⟩,⟨Z926,(R u101 Z1889 101),Z3326,Z926⟩,⟨(R u21 Z1080 21),(R u121 Z2100 121),Z3769,(R u21 Z1080 21)⟩⟩,⟨⟨(R u1 Z90 1),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2541,Z4054⟩,⟨(R (R u76 (R (R Z613 u74 74) u75 75) 76) u80 80),(R u101 (R u65 Z1703 65) 101),Z2869,(R (R u76 (R (R Z613 u74 74) u75 75) 76) u80 80)⟩,⟨Z969,(R u101 Z1933 101),Z3427,Z969⟩,⟨(R u21 Z1133 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3871,(R u21 Z1133 21)⟩⟩,⟨⟨(R Z162 u12 12),(R Z1442 u96 96),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4088⟩,⟨(R u79 Z764 79),(R Z1761 u100 100),(R (R Z3099 u122 122) u123 123),(R u79 Z764 79)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1987 101),Z3506,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨Z1180,(R Z2270 u100 100),Z3981,Z1180⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z1525 u14 14) u62 62),Z2688,(R Z4120 u120 120)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1814 u100 100),(R u127 (R (R (R Z3258 u111 111) u123 123) u125 125) 127),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1036,Z2031,Z3665,Z1036⟩,⟨(R (R Z1234 u96 96) u120 120),(R u78 Z2362 78),Z4007,(R (R Z1234 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4037⟩,⟨(R Z429 u137 137),(R u32 Z1614 32),(R Z2802 u120 120),Z4148⟩,⟨Z936,(R u101 Z1896 101),Z3352,Z936⟩,⟨(R u85 Z1103 85),Z2135,Z3811,(R u85 Z1103 85)⟩⟩,⟨⟨(R u1 Z103 1),(R Z1389 u123 123),(R (R (R Z2563 u52 52) u58 58) u178 178),Z4058⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u36 Z1724 36),(R (R (R Z2885 u52 52) u64 64) u184 184),(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨Z980,(R u101 Z1937 101),Z3469,Z980⟩,⟨(R u21 Z1143 21),(R (R Z2217 u111 111) u123 123),Z3900,(R u21 Z1143 21)⟩⟩,⟨⟨(R u76 Z178 76),(R u21 Z1456 21),Z2626,Z4093⟩,⟨(R (R (R u79 Z774 79) u80 80) u111 111),(R u36 Z1772 36),(R Z3104 u122 122),(R (R (R u79 Z774 79) u80 80) u111 111)⟩,⟨Z1021,(R u101 Z2000 101),Z3522,Z1021⟩,⟨(R u32 Z1191 32),(R u37 Z2284 37),Z3985,(R u32 Z1191 32)⟩⟩,⟨⟨(R u79 Z346 79),(R u126 Z1544 126),Z2700,Z4126⟩,⟨Z898,(R u36 Z1825 36),(R u127 (R u126 Z3291 126) 127),Z898⟩,⟨(R u21 Z1044 21),(R (R Z2058 u100 100) u120 120),Z3694,(R u21 Z1044 21)⟩,⟨(R u57 Z1245 57),(R u126 Z2369 126),Z4012,(R u57 Z1245 57)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
