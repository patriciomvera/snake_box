import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2610326 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359103) (lf 57349) (lf 57349)) (lf 303139) (lf 56630687883271) (lf 1621361843598311496)) (node (node (lf 84122371432583) (lf 13087522846) (lf 84122371432583) (lf 84122371432583)) (lf 385059) (lf 13758931085) (lf 17114833147)) (node (node (lf 14161240211) (lf 16644472952) (lf 14161240211) (lf 14161240211)) (lf 12550856883) (lf 188022797295638) (lf 3293453)) (node (node (lf 1269787) (lf 139653010145376) (lf 1269787) (lf 1269787)) (lf 139100905971869) (lf 69825364418591) (lf 3227975))) (node (node (node (lf 1597587) (lf 116557896908816) (lf 1597587) (lf 1597587)) (lf 6641602578041397330052) (lf 8486430125394151096454) (lf 16980484301)) (node (node (lf 7379454317793297612932) (lf 12215148598) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 11879686309) (lf 16040714439) (lf 1153060609606910172)) (node (node (lf 17044108140551) (lf 13423370312) (lf 17044108140551) (lf 17044108140551)) (lf 170428463505446) (lf 16846151899) (lf 3490073)) (node (lf 33537050976269) (lf 69823216672815) (lf 122609976598687) (lf 3375445))) (node (node (node (lf 882795696314450053) (lf 109961363914776) (lf 882795696314450053) (lf 882795696314450053)) (lf 127004935774343) (lf 936859236700815496) (lf 131407143362735)) (node (node (lf 87420906365063) (lf 1335403) (lf 87420906365063) (lf 87420906365063)) (lf 3154436111) (lf 114912858284177) (lf 1153061709118423230)) (node (node (lf 118207768879251) (lf 16913031292) (lf 118207768879251) (lf 118207768879251)) (lf 136901614297257) (lf 68725718491165) (lf 3457321)) (node (lf 990895282651873420) (lf 21475344432) (lf 1153045214564941984) (lf 3440993))) (node (node (node (lf 7305658333200028598407) (lf 109961632350236) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 10920940888539839889416) (lf 1925327) (lf 2056403)) (node (node (lf 114909770817679) (lf 126455112319016) (lf 114909770817679) (lf 114909770817679)) (lf 3288719401) (lf 14698602707) (lf 3195139)) (node (node (lf 1253401) (lf 15772319828) (lf 1253401) (lf 1253401)) (lf 16845889723) (lf 9298167940976811344076) (lf 3473719)) (node (lf 8191210140627843072142) (lf 112713432342661) (lf 61029808136231) (lf 3342703)))) (node (node (node (node (lf 286727) (lf 3506559) (lf 286727) (lf 286727)) (lf 1466531) (lf 118211393167559) (lf 1941739)) (node (node (lf 110511187370119) (lf 123155906297886) (lf 110511187370119) (lf 110511187370119)) (lf 1925293) (lf 1695823) (lf 17114816699)) (node (node (lf 46731190509587) (lf 13087719478) (lf 46731190509587) (lf 46731190509587)) (lf 103916265447603) (lf 122060220809414) (lf 3522833)) (node (node (lf 102815008792731) (lf 138553901154406) (lf 102815008792731) (lf 102815008792731)) (lf 1564735) (lf 140202833862875) (lf 3424585))) (node (node (node (lf 1409359877) (lf 136349106503696) (lf 1409359877) (lf 1409359877)) (lf 56628540153895) (lf 57729796874311) (lf 69826438291535)) (node (node (lf 9887797121270329483268) (lf 1597603) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11611185293) (lf 16040714383) (lf 1153060608667254972)) (node (node (lf 47830433718279) (lf 14362894422) (lf 47830433718279) (lf 47830433718279)) (lf 105015777091751) (lf 9224371956933029675162) (lf 3440925)) (node (lf 10478164980977407000588) (lf 140200551866551) (lf 9371954918371161129118) (lf 3359063))) (node (node (node (lf 2617319431) (lf 126454038577176) (lf 2617319431) (lf 2617319431)) (lf 127005875298439) (lf 114362699776136) (lf 16040960209)) (node (node (lf 113810124972175) (lf 16912449571) (lf 113810124972175) (lf 113810124972175)) (lf 91277957943850287122137102) (lf 123709085556937) (lf 17249067261)) (node (node (lf 100615582834823) (lf 117661166649416) (lf 100615582834823) (lf 100615582834823)) (lf 136901614280857) (lf 139103053766869) (lf 3195179)) (node (lf 10551960982613777399830) (lf 581699) (lf 1892579) (lf 3539297))) (node (node (node (lf 40133852209159) (lf 126454307012636) (lf 40133852209159) (lf 40133852209159)) (lf 101716168335525) (lf 5436448837) (lf 1728691)) (node (node (lf 7674638247921714299016) (lf 138549740404776) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3288670225) (lf 1744981) (lf 3260675)) (node (node (lf 153933305790472) (lf 123159664394326) (lf 153933305790472) (lf 153933305790472)) (lf 1548349) (lf 53332690034775) (lf 3350935)) (node (lf 123705863954589) (lf 14295867589) (lf 13208364209916567142438) (lf 3424633)))) (node (node (node (node (lf 1106053) (lf 9663963152) (lf 1106053) (lf 1106053)) (lf 1315075282931302404) (lf 118210990497927) (lf 1941613)) (node (node (lf 110510650499205) (lf 136350046027806) (lf 110510650499205) (lf 110510650499205)) (lf 1925307) (lf 6375989319) (lf 8389369917)) (node (node (lf 46731190509573) (lf 123157516910646) (lf 46731190509573) (lf 46731190509573)) (lf 846777897163571364) (lf 999917328870719638) (lf 3293461)) (node (node (lf 120407194820755) (lf 16912449643) (lf 120407194820755) (lf 120407194820755)) (lf 4228309039) (lf 123710025162911) (lf 3162443))) (node (node (node (lf 4630683653) (lf 86871619387416) (lf 4630683653) (lf 4630683653)) (lf 88858040197222780681601030) (lf 12101532530700077023300) (lf 17114718439)) (node (node (lf 112710479126669) (lf 14228414548) (lf 112710479126669) (lf 112710479126669)) (lf 15906218125) (lf 53331750412305) (lf 210015244632126)) (node (node (lf 47830836371463) (lf 15436636262) (lf 47830836371463) (lf 47830836371463)) (lf 855785096552530070) (lf 53332555816989) (lf 3178789)) (node (lf 103914386186381) (lf 140200551833759) (lf 193520556818524) (lf 3490135))) (node (node (node (lf 10134560903) (lf 138548666662936) (lf 10134560903) (lf 10134560903)) (lf 8486322024707295297670) (lf 745539) (lf 17248919729)) (node (node (lf 113811198828687) (lf 12080971816) (lf 113811198828687) (lf 113811198828687)) (lf 12819226791) (lf 14027432081) (lf 17249067233)) (node (node (lf 118208171532435) (lf 15772221512) (lf 118208171532435) (lf 118208171532435)) (lf 1531963) (lf 139103322218709) (lf 3326251)) (node (lf 105014166282395) (lf 1859779) (lf 15839543492) (lf 3539303))) (node (node (node (lf 40133852209157) (lf 138548935098396) (lf 40133852209157) (lf 40133852209157)) (lf 101716168319113) (lf 6241755205) (lf 1024085)) (node (node (lf 1204243) (lf 1597620) (lf 1204243) (lf 1204243)) (lf 11879702673) (lf 120960574963908) (lf 3416479)) (node (node (lf 101715094462601) (lf 136353804124246) (lf 101715094462601) (lf 101715094462601)) (lf 8389107757) (lf 69825498701911) (lf 3473729)) (node (lf 88521223381137) (lf 7822338331541218279556) (lf 130857387704486) (lf 3539321)))) (node (node (node (node (lf 1204359) (lf 100065222246416) (lf 1204359) (lf 1204359)) (lf 12148088997) (lf 127007486173319) (lf 1941709)) (node (node (lf 110511187435657) (lf 11275624488) (lf 110511187435657) (lf 110511187435657)) (lf 4094042157) (lf 14966989007) (lf 141304224653533)) (node (node (lf 1237015) (lf 136351656640566) (lf 1237015) (lf 1237015)) (lf 103366442524836) (lf 14832853203) (lf 3375385)) (node (node (lf 981886983818403986) (lf 138555109113976) (lf 981886983818403986) (lf 981886983818403986)) (lf 8523341871) (lf 140202699612375) (lf 3293515))) (node (node (node (lf 13221568645) (lf 12080840728) (lf 13221568645) (lf 13221568645)) (lf 96218610196615) (lf 12101532530700077006856) (lf 17114718383)) (node (node (lf 918828892453707908) (lf 15033720928) (lf 918828892453707908) (lf 918828892453707908)) (lf 4228259887) (lf 12396576851988690042896) (lf 141304358887647)) (node (node (lf 84023517438318590189256710) (lf 1925315) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 101717107974313) (lf 68725987057741) (lf 3309863)) (node (lf 121508719730829) (lf 1144019321196232862) (lf 123710025212065) (lf 3211615))) (node (node (node (lf 13355835527) (lf 92369446043676) (lf 13355835527) (lf 13355835527)) (lf 57727112241161) (lf 1794253) (lf 1153052362329948336)) (node (node (lf 44533509398537) (lf 109962437656616) (lf 44533509398537) (lf 44533509398537)) (lf 16040583343) (lf 8265082710607389065360) (lf 17249018081)) (node (node (lf 118209782210711) (lf 117661971955796) (lf 118209782210711) (lf 118209782210711)) (lf 12685107379) (lf 139103053717709) (lf 3309873)) (node (lf 7010483411371519295630) (lf 11953868501719538221060) (lf 15839297700) (lf 3211631))) (node (node (node (lf 40134926016521) (lf 92369580261406) (lf 40134926016521) (lf 40134926016521)) (lf 828755251310133384) (lf 14832771277) (lf 17181909176)) (node (node (lf 10403111059) (lf 15033860192) (lf 10403111059) (lf 10403111059)) (lf 797232803100295312) (lf 14765695172) (lf 3547567)) (node (node (lf 101165808427158) (lf 15033262176) (lf 101165808427158) (lf 101165808427158)) (lf 139100906021045) (lf 69825498701855) (lf 3178821)) (node (lf 1008894837821505688) (lf 56630687899719) (lf 66527500755017) (lf 3391869))))) (node (node (node (node (node (lf 286725) (lf 3383707) (lf 286725) (lf 286725)) (lf 319523) (lf 98530627489893313900199942) (lf 1925227)) (node (node (lf 92918464454791) (lf 109961766567966) (lf 92918464454791) (lf 92918464454791)) (lf 10994736881380318609442) (lf 15906611405) (lf 16980599003)) (node (node (lf 945853788618670227) (lf 16912908412) (lf 945853788618670227) (lf 945853788618670227)) (lf 12282388627) (lf 188022327394326) (lf 3211535)) (node (node (lf 10404369013426366930962) (lf 15435915366) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 139100905906333) (lf 69825364353055) (lf 3293511))) (node (node (node (lf 873787397950718084) (lf 117657408552976) (lf 873787397950718084) (lf 873787397950718084)) (lf 1368103) (lf 8486466157489704943750) (lf 16980484269)) (node (node (lf 7379454317793767399558) (lf 548899) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 12685025453) (lf 13893165199) (lf 1153060609606910140)) (node (node (lf 30238650343447) (lf 14227767363) (lf 30238650343447) (lf 30238650343447)) (lf 170428463505430) (lf 14967070875) (lf 3522841)) (node (lf 51131384569877) (lf 69823216672799) (lf 140202699579551) (lf 3391829))) (node (node (node (lf 1105927) (lf 116558433779736) (lf 1105927) (lf 1105927)) (lf 100617059360903) (lf 936859236700815496) (lf 140203773255855)) (node (node (lf 96216999387271) (lf 1925283) (lf 96216999387271) (lf 96216999387271)) (lf 7449468967) (lf 15101206735) (lf 1153061708313116862)) (node (node (lf 87421443301511) (lf 17046683715) (lf 87421443301511) (lf 87421443301511)) (lf 136901614297241) (lf 105181121517887267174711324) (lf 3506473)) (node (lf 990895282853224588) (lf 21475328048) (lf 9445746397716005126304) (lf 3473761))) (node (node (node (lf 1122313) (lf 116558702215196) (lf 1122313) (lf 1122313)) (lf 10920940892388331929608) (lf 1794243) (lf 2056371)) (node (node (lf 97317584773257) (lf 11275165736) (lf 97317584773257) (lf 97317584773257)) (lf 3288719377) (lf 14430134419) (lf 3219847)) (node (node (lf 13745439023113) (lf 136353669906516) (lf 13745439023113) (lf 13745439023113)) (lf 12550824091) (lf 8265136760400524181660) (lf 3506487)) (node (lf 8191210140077751713934) (lf 14295834821) (lf 1612349146718330950) (lf 3482023)))) (node (node (node (node (lf 548871) (lf 3539327) (lf 548871) (lf 548871)) (lf 1859747) (lf 127007486189767) (lf 1958123)) (node (node (lf 110512261111943) (lf 126454441230366) (lf 110512261111943) (lf 110512261111943)) (lf 1532079) (lf 5436465223) (lf 16846119099)) (node (node (lf 15944596496389) (lf 109963377180726) (lf 15944596496389) (lf 15944596496389)) (lf 101716973740197) (lf 122060220809366) (lf 3178773)) (node (node (lf 120407194837147) (lf 139653412798566) (lf 120407194837147) (lf 120407194837147)) (lf 4228341815) (lf 123710025195679) (lf 3457353))) (node (node (node (lf 4630585349) (lf 138548129792016) (lf 4630585349) (lf 4630585349)) (lf 56627600613383) (lf 44535120453641) (lf 69826438291503)) (node (node (lf 86321394720901) (lf 13422362659) (lf 86321394720901) (lf 86321394720901)) (lf 15906218149) (lf 8781650092566125265038) (lf 2089087)) (node (node (lf 47832447000599) (lf 15033172035) (lf 47832447000599) (lf 47832447000599)) (lf 101717107859607) (lf 1810525) (lf 3522845)) (node (lf 10478164998020038606860) (lf 140200551866527) (lf 1843297) (lf 3408215))) (node (node (node (lf 2617434119) (lf 10201423896) (lf 2617434119) (lf 2617434119)) (lf 6715398561535624495238) (lf 647245) (lf 17248936145)) (node (node (lf 113811198713999) (lf 16912769148) (lf 113811198713999) (lf 113811198713999)) (lf 11879702695) (lf 14027432137) (lf 141304359002337)) (node (node (lf 118207768879239) (lf 123158724870216) (lf 118207768879239) (lf 118207768879239)) (lf 136901614182553) (lf 121510733455517) (lf 3244331)) (node (lf 10551960982613777399822) (lf 1614019) (lf 15906660549) (lf 3359079))) (node (node (node (lf 40134925950983) (lf 10469859356) (lf 40134925950983) (lf 40134925950983)) (lf 101716705222823) (lf 6241787981) (lf 137454121795762)) (node (node (lf 7674638256168252850316) (lf 139649252048936) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11215841098488869093392) (lf 51132995510293) (lf 3293443)) (node (node (lf 153933305774088) (lf 126458199326806) (lf 153933305774088) (lf 153933305774088)) (lf 4094124061) (lf 69825498701915) (lf 3375425)) (node (lf 88521357598865) (lf 117111747289221) (lf 127008828350631) (lf 3449251)))) (node (node (node (node (lf 1204357) (lf 10939924496) (lf 1204357) (lf 1204357)) (lf 99517413531813) (lf 127007083520135) (lf 1639378441399517228)) (node (node (lf 92919001325701) (lf 138549069316126) (lf 92919001325701) (lf 92919001325701)) (lf 1053944579064430754) (lf 7449731143) (lf 1711436585126035516)) (node (node (lf 10182728842672787832836) (lf 126456051843126) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 103366442524850) (lf 1794139) (lf 3211543)) (node (node (lf 120409073901723) (lf 16913358972) (lf 120409073901723) (lf 120409073901723)) (lf 4228309023) (lf 140202833862863) (lf 3195211))) (node (node (node (lf 4630814725) (lf 10200834072) (lf 4630814725) (lf 4630814725)) (lf 88859811084653856798556166) (lf 12101424440460528091144) (lf 16040911055)) (node (node (lf 95118293049477) (lf 14362001443) (lf 95118293049477) (lf 95118293049477)) (lf 8707709976289488437388) (lf 53331750395977) (lf 210015244501054)) (node (node (lf 47832447049751) (lf 876611) (lf 47832447049751) (lf 47832447049751)) (lf 828762948696850582) (lf 53332555767885) (lf 3309861)) (node (lf 121506572230797) (lf 140200551768223) (lf 1585320401457348688) (lf 3539287))) (node (node (node (lf 11208302727) (lf 139648178307096) (lf 11208302727) (lf 11208302727)) (lf 1384489) (lf 12175328519692063703106) (lf 140753462198480)) (node (node (lf 927837190414786694) (lf 100066832859176) (lf 927837190414786694) (lf 927837190414786694)) (lf 11745419407) (lf 15101206729) (lf 17249050873)) (node (node (lf 118209782145171) (lf 136352864600136) (lf 118209782145171) (lf 118209782145171)) (lf 4228358203) (lf 123709890928797) (lf 3457327)) (node (lf 122606352326811) (lf 1613893) (lf 15839543460) (lf 3178857))) (node (node (node (lf 40134925950981) (lf 139648446742556) (lf 40134925950981) (lf 40134925950981)) (lf 6789194545579406164104) (lf 7315497029) (lf 2039929)) (node (node (lf 1543675923) (lf 13423247432) (lf 1543675923) (lf 1543675923)) (lf 11879686313) (lf 14765695186) (lf 3449251)) (node (node (lf 101715631349897) (lf 138552827412566) (lf 101715631349897) (lf 101715631349897)) (lf 8389107741) (lf 53332690001951) (lf 3506497)) (node (lf 123705863938201) (lf 1630279) (lf 127008761233574) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 9664225296) (lf 1335431) (lf 1335431)) (lf 11342749829) (lf 127008023044231) (lf 1941677)) (node (node (lf 110512261243017) (lf 1474595) (lf 110512261243017) (lf 110512261243017)) (lf 3288702989) (lf 16040730831) (lf 141304224653501)) (node (node (lf 17044108140563) (lf 138550679928886) (lf 17044108140563) (lf 17044108140563)) (lf 1499191) (lf 16846135515) (lf 3408153)) (node (node (lf 981886983952621714) (lf 139654620758136) (lf 981886983952621714) (lf 981886983952621714)) (lf 8523341855) (lf 122610245099679) (lf 3342667))) (node (node (node (lf 11074117765) (lf 100065759117336) (lf 11074117765) (lf 11074117765)) (lf 127005338443943) (lf 114912455614661) (lf 16040714415)) (node (node (lf 1171471) (lf 15435874339) (lf 1171471) (lf 1171471)) (lf 3288719375) (lf 12396644407632502292496) (lf 140203773386943)) (node (node (lf 84023517546408279781031942) (lf 16643981379) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 101717107974297) (lf 53332555702301) (lf 3375401)) (node (lf 990879889489084556) (lf 175926021685296) (lf 141302345474209) (lf 3318163))) (node (node (node (lf 11208417415) (lf 12080873500) (lf 11208417415) (lf 11208417415)) (lf 57727649128457) (lf 1925325) (lf 140753461969072)) (node (node (lf 10035389073414974177288) (lf 116559507521576) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 16040452239) (lf 14430150867) (lf 1157564759124410592)) (node (node (lf 118209782145159) (lf 123159530176596) (lf 118209782145159) (lf 118209782145159)) (lf 12685107355) (lf 121510330736797) (lf 3359031)) (node (lf 8191075032088930599054) (lf 11953868503918561476612) (lf 1892455) (lf 3244399))) (node (node (node (lf 40134926082057) (lf 12080889886) (lf 40134926082057) (lf 40134926082057)) (lf 828759099802173576) (lf 15906513101) (lf 17181909176)) (node (node (lf 12013723795) (lf 15436513382) (lf 12013723795) (lf 12013723795)) (lf 12282405043) (lf 1761367) (lf 3383707)) (node (node (lf 101165338640520) (lf 15772418144) (lf 101165338640520) (lf 101165338640520)) (lf 139100906021021) (lf 69825364451415) (lf 3293509)) (node (lf 1008894837821505680) (lf 47833655336967) (lf 66527500754985) (lf 3416479))))) (node (node (node (node (node (lf 548869) (lf 3441023) (lf 548869) (lf 548869)) (lf 1351843) (lf 98531217785703672605851654) (lf 893035)) (node (node (lf 110510650499207) (lf 116558836432926) (lf 110510650499207) (lf 110510650499207)) (lf 1433773) (lf 14832738445) (lf 16980598971)) (node (node (lf 15944596496403) (lf 17047126142) (lf 15944596496403) (lf 15944596496403)) (lf 12550824083) (lf 1540282755446259734) (lf 3293455)) (node (node (lf 10404369013426501148690) (lf 15772467302) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 851282596235411612) (lf 105785658223678075989245982) (lf 3342663))) (node (node (node (lf 1089541) (lf 123154966773776) (lf 1089541) (lf 1089541)) (lf 30239724216359) (lf 1646665) (lf 15906480301)) (node (node (lf 7379454317793767399556) (lf 1597475) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 15906250925) (lf 16040845519) (lf 1153060609606779068)) (node (node (lf 47830836387863) (lf 14228676692) (lf 47830836387863) (lf 47830836387863)) (lf 170427993604118) (lf 14698569883) (lf 3244315)) (node (lf 51131384569869) (lf 69823216607263) (lf 140202699514015) (lf 3424597))) (node (node (node (lf 1006706695) (lf 117657945423896) (lf 1006706695) (lf 1006706695)) (lf 127005875364007) (lf 110514207752328) (lf 9372022478413690945710)) (node (node (lf 113809185431687) (lf 16643981347) (lf 113809185431687) (lf 113809185431687)) (lf 4228243471) (lf 123709085573265) (lf 1148555359906676926)) (node (node (lf 100615985504407) (lf 17047249022) (lf 100615985504407) (lf 100615985504407)) (lf 101716973658265) (lf 123709890978005) (lf 3522857)) (node (lf 1302559) (lf 1597507) (lf 1153045214564843680) (lf 3490145))) (node (node (node (lf 13745036271623) (lf 117658213859356) (lf 13745036271623) (lf 13745036271623)) (lf 10920940892388331913224) (lf 1053962173398220994) (lf 1859795)) (node (node (lf 6493974569610265067656) (lf 15771959336) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3288703017) (lf 14698569875) (lf 3227907)) (node (node (lf 153933305790484) (lf 138552693194836) (lf 153933305790484) (lf 153933305790484)) (lf 16845856923) (lf 9298167940976811278492) (lf 3522871)) (node (lf 88521357631641) (lf 117111478853765) (lf 1612349146718330918) (lf 3252619)))) (node (node (node (node (lf 548883) (lf 85771570872336) (lf 548883) (lf 548883)) (lf 1351717) (lf 113812943986823) (lf 1925347)) (node (node (lf 84122371432581) (lf 10604077086) (lf 84122371432581) (lf 84122371432581)) (lf 1925295) (lf 6376005711) (lf 9372081034554964132026)) (node (node (lf 46731190542357) (lf 116560447045686) (lf 46731190542357) (lf 46731190542357)) (lf 103915996995749) (lf 118211594469526) (lf 3227925)) (node (node (lf 120407060603027) (lf 16643981419) (lf 120407060603027) (lf 120407060603027)) (lf 4228341791) (lf 123710025162959) (lf 3490121))) (node (node (node (lf 1409392645) (lf 139647641436176) (lf 1409392645) (lf 1409392645)) (lf 56628540203047) (lf 57729259986953) (lf 13503516619794991923246)) (node (node (lf 112709673787525) (lf 13423108168) (lf 112709673787525) (lf 112709673787525)) (lf 12684992653) (lf 1712209) (lf 69826438225983)) (node (node (lf 47830836371475) (lf 15033983072) (lf 47830836371475) (lf 47830836371475)) (lf 100617327796375) (lf 53332555817045) (lf 3490079)) (node (lf 103914654638235) (lf 105015642808479) (lf 53332690051153) (lf 3424599))) (node (node (node (lf 4764917767) (lf 15771828248) (lf 4764917767) (lf 4764917767)) (lf 8486322024707362447522) (lf 630851) (lf 17248936113)) (node (node (lf 96217938911367) (lf 17046683683) (lf 96217938911367) (lf 96217938911367)) (lf 12819243183) (lf 114912724066449) (lf 17249067257)) (node (node (lf 118209782161559) (lf 126457259802696) (lf 118209782161559) (lf 118209782161559)) (lf 1116994424628641944) (lf 139103053766813) (lf 3260715)) (node (lf 10551960982613777367054) (lf 1630403) (lf 15235326117) (lf 3424615))) (node (node (node (lf 13745036271621) (lf 15771861020) (lf 13745036271621) (lf 13745036271621)) (lf 97318121824393) (lf 7315529805) (lf 1024121)) (node (node (lf 7674638256168252850312) (lf 12215287862) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 97318524493969) (lf 1531274456545656852) (lf 3326211)) (node (node (lf 88520954929289) (lf 14362173526) (lf 88520954929289) (lf 88520954929289)) (lf 8389107771) (lf 53332690034719) (lf 3408193)) (node (lf 123705863954585) (lf 13758931077) (lf 131407143297191) (lf 3473785)))) (node (node (node (node (lf 1335429) (lf 92368640737296) (lf 1335429) (lf 1335429)) (lf 11611218085) (lf 127008023109831) (lf 1639370194860736556)) (node (node (lf 110511187370117) (lf 139648580960286) (lf 110511187370117) (lf 110511187370117)) (lf 1417261) (lf 7449862223) (lf 141304224768221)) (node (node (lf 10182981044251920580612) (lf 12214689846) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 101167217918116) (lf 6376104027) (lf 3227927)) (node (node (lf 981871590655615122) (lf 17046683755) (lf 981871590655615122) (lf 981871590655615122)) (lf 8523341879) (lf 123710025097375) (lf 3244363))) (node (node (node (lf 9463472261) (lf 10939990040) (lf 9463472261) (lf 9463472261)) (lf 88859811120685952352403462) (lf 12101532526851584983048) (lf 16040911023)) (node (node (lf 112710479093893) (lf 14362632278) (lf 112710479093893) (lf 112710479093893)) (lf 1433647) (lf 53331750395921) (lf 1720444884026638398)) (node (node (lf 47832446984199) (lf 1925187) (lf 47832446984199) (lf 47832446984199)) (lf 855785096552431766) (lf 68725987057749) (lf 3326245)) (node (lf 121508719730843) (lf 860289795624386718) (lf 193520556818512) (lf 3195229))) (node (node (node (lf 13355786375) (lf 86871887822876) (lf 13355786375) (lf 13355786375)) (lf 26940786663433) (lf 1695949) (lf 140753462198448)) (node (node (lf 1187857) (lf 11274838056) (lf 1187857) (lf 1187857)) (lf 16040452263) (lf 14027399313) (lf 141304224751841)) (node (node (lf 100615985488007) (lf 138551887888456) (lf 100615985488007) (lf 100615985488007)) (lf 4094124059) (lf 139103322218701) (lf 3178801)) (node (lf 88521357582479) (lf 46734412161093) (lf 15168209060) (lf 3178861))) (node (node (node (lf 22541666230281) (lf 10603487262) (lf 22541666230281) (lf 22541666230281)) (lf 828759099802173604) (lf 100344827939109294114897932) (lf 25233924200)) (node (node (lf 1812111379) (lf 14228553812) (lf 1812111379) (lf 1812111379)) (lf 11879686289) (lf 14295908548) (lf 3482023)) (node (node (lf 828750302635278472) (lf 139652339056726) (lf 828750302635278472) (lf 828750302635278472)) (lf 11658900734477227884572) (lf 69825498701903) (lf 3522881)) (node (lf 123705863938193) (lf 47834058006599) (lf 130857387475110) (lf 3219847)))) (node (node (node (node (lf 1597575) (lf 13087408144) (lf 1597575) (lf 1597575)) (lf 12148121765) (lf 8486466157489772093634) (lf 16980484301)) (node (node (lf 6198790635083801870468) (lf 1474723) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7315267629) (lf 14027448463) (lf 141304224522429)) (node (node (lf 30238247673875) (lf 139650191573046) (lf 30238247673875) (lf 30238247673875)) (lf 34638307581975) (lf 14832853147) (lf 3424537)) (node (node (lf 1286173) (lf 139654889193596) (lf 1286173) (lf 1286173)) (lf 69823216705591) (lf 140202699612319) (lf 3391821))) (node (node (node (lf 13221601413) (lf 10201096216) (lf 13221601413) (lf 13221601413)) (lf 100616656707719) (lf 110514274869385) (lf 140203773452495)) (node (node (lf 9961593105863934074886) (lf 15436374118) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 7449485359) (lf 123709085573321) (lf 1153061709118554334)) (node (node (lf 87421443301523) (lf 16644595832) (lf 87421443301523) (lf 87421443301523)) (lf 136901614297269) (lf 68725987057693) (lf 3408169)) (node (lf 990895282853224602) (lf 175926021685296) (lf 1153045214564942032) (lf 3375457))) (node (node (node (lf 13355901063) (lf 100066027552796) (lf 13355901063) (lf 13355901063)) (lf 10920688686960707141640) (lf 1695939) (lf 140753327751344)) (node (node (lf 10035389090457605750792) (lf 117659019165736) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 8781505959783715618958) (lf 14698586323) (lf 3162371)) (node (node (lf 6715326495144419672198) (lf 126458065109076) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 16845873339) (lf 139103053717661) (lf 3408183)) (node (lf 8191210140627843104918) (lf 117111747322053) (lf 61029942616135) (lf 3285391))) (node (node (node (lf 79791760533807327459983364) (lf 100066161770526) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 828759099802157192) (lf 14832738501) (lf 2039992)) (node (node (lf 14161207443) (lf 1474667) (lf 14161207443) (lf 14161207443)) (lf 12550840499) (lf 52232641372183) (lf 3211529)) (node (node (lf 828750302635278472) (lf 136354475212896) (lf 828750302635278472) (lf 828750302635278472)) (lf 103915996946589) (lf 52232909938719) (lf 3342661)) (node (lf 1008894837687255184) (lf 56629748359175) (lf 57731273269289) (lf 3506557))))) (node (node (node (node (node (lf 155655) (lf 3473791) (lf 155655) (lf 155655)) (lf 1368227) (lf 98531217821735768159698950) (lf 909419)) (node (node (lf 92919001325703) (lf 117658348077086) (lf 92919001325703) (lf 92919001325703)) (lf 1532077) (lf 8707854109071898083468) (lf 17114816731)) (node (node (lf 46730922074131) (lf 12214362166) (lf 46730922074131) (lf 46730922074131)) (lf 6863008549520194945170) (lf 1540282755446259734) (lf 3457297)) (node (node (lf 87421711769747) (lf 136354877866086) (lf 87421711769747) (lf 87421711769747)) (lf 1135011022429847708) (lf 123710025195735) (lf 3375433))) (node (node (node (lf 872488965) (lf 126453501706256) (lf 872488965) (lf 872488965)) (lf 56628003282983) (lf 44535120453701) (lf 1957999)) (node (node (lf 1155085) (lf 1335363) (lf 1155085) (lf 1155085)) (lf 12684992677) (lf 14966972559) (lf 1139548160517701820)) (node (node (lf 30238247673863) (lf 14362001475) (lf 30238247673863) (lf 30238247673863)) (lf 1396149973036613654) (lf 16846119067) (lf 3326235)) (node (lf 10478020865789331144716) (lf 105015911309471) (lf 9371954918371161194702) (lf 3539285))) (node (node (node (lf 1543577607) (lf 123155503644696) (lf 1543577607) (lf 1543577607)) (lf 127005338427527) (lf 114362699792520) (lf 17248936173)) (node (node (lf 96217938927759) (lf 16644333688) (lf 96217938927759) (lf 96217938927759)) (lf 7449600047) (lf 14027448465) (lf 141304359002361)) (node (node (lf 118208171548823) (lf 116561655005256) (lf 118208171548823) (lf 118208171548823)) (lf 136901614280873) (lf 139103322218715) (lf 3162411)) (node (lf 52228882882575) (lf 565315) (lf 1153045214430625952) (lf 3514795))) (node (node (node (lf 22541666164743) (lf 123155772080156) (lf 22541666164743) (lf 22541666164743)) (lf 97318121824421) (lf 1679437) (lf 1859763)) (node (node (lf 7674566190327676371080) (lf 136350717116456) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3288702993) (lf 8043744303020015894674) (lf 3252619)) (node (node (lf 1261021641035644936) (lf 139652204838996) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 9224227824150620029082) (lf 1826911) (lf 3277117)) (node (lf 88521357631633) (lf 13490495621) (lf 1612345848116068390) (lf 3375481)))) (node (node (node (node (lf 9518817198302440767492) (lf 86871082516496) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 24741763391493) (lf 127008023060679) (lf 2056427)) (node (node (lf 92918464454789) (lf 15771877406) (lf 92918464454789) (lf 92918464454789)) (lf 1532067) (lf 7449747535) (lf 2072701)) (node (node (lf 46730922074117) (lf 117659958689846) (lf 46730922074117) (lf 46730922074117)) (lf 103916265447589) (lf 122060220711062) (lf 3277077)) (node (node (lf 102815008776339) (lf 16644923512) (lf 102815008776339) (lf 102815008776339)) (lf 8523341883) (lf 140202833862871) (lf 3539273))) (node (node (node (lf 2483200005) (lf 85772107743256) (lf 2483200005) (lf 2483200005)) (lf 56628540137479) (lf 57729796874249) (lf 13503584176538449985582)) (node (node (lf 95118293082253) (lf 14227767331) (lf 95118293082253) (lf 95118293082253)) (lf 15906349229) (lf 53331750412361) (lf 210015244632158)) (node (node (lf 47832446984211) (lf 15435874371) (lf 47832446984211) (lf 47832446984211)) (lf 855785096552530086) (lf 68725987057755) (lf 3522847)) (node (lf 121506840682651) (lf 140200551833775) (lf 1585320401457348688) (lf 3473751))) (node (node (node (lf 9597689991) (lf 136349643374616) (lf 9597689991) (lf 9597689991)) (lf 8486285992611741450374) (lf 647235) (lf 17248919761)) (node (node (lf 113810124955783) (lf 17046986878) (lf 113810124955783) (lf 113810124955783)) (lf 16040468655) (lf 15101206733) (lf 141304358969569)) (node (node (lf 100615985488019) (lf 13422649416) (lf 100615985488019) (lf 100615985488019)) (lf 1116994424494424216) (lf 123709890928845) (lf 3309867)) (node (lf 88521357615255) (lf 1728707) (lf 15906414757) (lf 3457383))) (node (node (node (lf 22541666164741) (lf 136349911810076) (lf 22541666164741) (lf 22541666164741)) (lf 101716168335497) (lf 5436448781) (lf 991317)) (node (node (lf 7674638256168252833928) (lf 1474627) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879702697) (lf 121510330785989) (lf 3350935)) (node (node (lf 101715631349911) (lf 15772336214) (lf 101715631349911) (lf 101715631349911)) (lf 4094009373) (lf 53332690001999) (lf 3440961)) (node (lf 123705863954577) (lf 14295801989) (lf 130857387704518) (lf 3506553)))) (node (node (node (node (lf 1597573) (lf 12080775184) (lf 1597573) (lf 1597573)) (lf 99517145063557) (lf 118211393151111) (lf 2072813)) (node (node (lf 92919001391241) (lf 11274616867) (lf 92919001391241) (lf 92919001391241)) (lf 3288703013) (lf 14027448519) (lf 141304224768189)) (node (node (lf 10182981046450943836164) (lf 15772074038) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 103366241173668) (lf 14967087323) (lf 3277079)) (node (node (lf 981886983952629915) (lf 17047576702) (lf 981886983952629915) (lf 981886983952629915)) (lf 4228243487) (lf 140202833862815) (lf 3260747))) (node (node (node (lf 11074084997) (lf 92369177608216) (lf 11074084997) (lf 11074084997)) (lf 100617059377319) (lf 12101532530700077023240) (lf 17114718415)) (node (node (lf 112711552966797) (lf 15033172003) (lf 112711552966797) (lf 112711552966797)) (lf 3288719399) (lf 53331750363153) (lf 141304358985919)) (node (node (lf 84022336846697872777953286) (lf 1597547) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 855784546461073558) (lf 53332555767837) (lf 3211559)) (node (lf 121508719763613) (lf 1144019321196298414) (lf 193520556802128) (lf 3277149))) (node (node (node (lf 11208351879) (lf 10469269532) (lf 11208351879) (lf 11208351879)) (lf 57727649128487) (lf 1679555) (lf 130857723101360)) (node (node (lf 44533509398543) (lf 13087604776) (lf 44533509398543) (lf 44533509398543)) (lf 12819226767) (lf 15101206673) (lf 17249050849)) (node (node (lf 118208171532423) (lf 139651399532616) (lf 118208171532423) (lf 118208171532423)) (lf 12819341499) (lf 139103322218653) (lf 3211569)) (node (lf 122606352326799) (lf 46734143692805) (lf 129757540286628) (lf 3309933))) (node (node (node (lf 40133852274697) (lf 10940039198) (lf 40133852274697) (lf 40133852274697)) (lf 792726454291169416) (lf 14027432133) (lf 2097401)) (node (node (lf 1812127763) (lf 14362771542) (lf 1812127763) (lf 1812127763)) (lf 11879653521) (lf 120960574963908) (lf 3514795)) (node (node (lf 87971199107208) (lf 126458870415456) (lf 87971199107208) (lf 87971199107208)) (lf 103916399665309) (lf 53332689936415) (lf 3547567)) (node (lf 123705863905425) (lf 56630151028807) (lf 1071983720075411622) (lf 3375485)))) (node (node (node (node (lf 1335443) (lf 109960827043856) (lf 1335443) (lf 1335443)) (lf 12148056197) (lf 7896134315035445444742) (lf 16980484269)) (node (node (lf 7379454313395251101828) (lf 12214255651) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 4094009381) (lf 14966972615) (lf 139104127525053)) (node (node (lf 47830433718291) (lf 13422362691) (lf 47830433718291) (lf 47830433718291)) (lf 1396149973036613654) (lf 14967070931) (lf 3473689)) (node (lf 33537051025429) (lf 69823216705567) (lf 140202699579599) (lf 3178833))) (node (node (node (lf 13221798021) (lf 13087473688) (lf 13221798021) (lf 13221798021)) (lf 127005875314855) (lf 114362699792580) (lf 140203773452463)) (node (node (lf 9961593105864873598982) (lf 1925155) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 4228243495) (lf 14027448521) (lf 1153061709118554302)) (node (node (lf 100615582834835) (lf 16912449603) (lf 100615582834835) (lf 100615582834835)) (lf 101717107875993) (lf 68725718556701) (lf 3424553)) (node (lf 8117414157133615939724) (lf 21475344444) (lf 1013431976714698912) (lf 3408225))) (node (node (node (lf 13356032135) (lf 10469531676) (lf 13356032135) (lf 13356032135)) (lf 10920940892388331929636) (lf 1794255) (lf 2056419)) (node (node (lf 10035389090457605734408) (lf 123156577386536) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 1450033) (lf 14295916691) (lf 3187075)) (node (node (lf 7896026202252887867526) (lf 14227955796) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12819325083) (lf 139103053652125) (lf 3424567)) (node (lf 8191210140627843104910) (lf 13758963909) (lf 61029942616103) (lf 3309935))) (node (node (node (lf 79791760605864921497911300) (lf 10603749406) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 385069) (lf 15906480325) (lf 17181909176)) (node (node (lf 12013756563) (lf 1925300) (lf 12013756563) (lf 12013756563)) (lf 12148170899) (lf 188022797295686) (lf 3326217)) (node (node (lf 101165808427144) (lf 138553498501216) (lf 101165808427144) (lf 101165808427144)) (lf 139100905971885) (lf 69825364418639) (lf 3162439)) (node (lf 1335331) (lf 56630687948871) (lf 66527500509225) (lf 3539325))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13fa4cfc393077d 0x1fac3e049a187f2 0x16c44d2c71d1347 0x26a617d8330934f) (w 0x1aca4d5c2170631 0x1ea428249ad8746 0x26be0b487190df6 0x15cc28249b18ae6)) (q (w 0x26d62cf85089367 0x1e1c4dbc8030f51 0x1bd43e785e69373 0x8a428286f58f5e) (w 0x1d6a4ddc3f90bfa 0x26fe38c89bd9006 0x270e0b289c18646 0x1fe24d6c5791359))) (q (q (w 0x11f40e047f98ff6 0xb6c06949c58902 0x271e33385f081a7 0xc5a4e4c12b02c9) (w 0x31407449cb8432 0x1af24e6c4650172 0x185c35049cf8cc2 0x1c624e9c68313a3)) (q (w 0x275e28089d5936e 0x201435949d982d2 0x13ca4edc7ad0de6 0x277e35089dd8cc2) (w 0x1a824f0c1330645 0x51c28549e38d02 0x279e401880093cb 0x27a609e81430045)))) (q (q (q (w 0x14024f5c1330a05 0x4cc2c089ed93b6 0x1634204850e93df 0x27ce1f284f493e3) (w 0x240a4d9c1251365 0x185c4b249f58c2e 0x27e61a3867c93ef 0x27ee1f182190bb1)) (q (w 0x23ac474861713c5 0x27fe3fa879293fb 0x1ef2500c6810d49 0x28164008a039006) (w 0xd244734a078b6a 0x1b1c33b4a09868a 0x1ac42ef86749417 0x283e1d88330941b))) (q (q (w 0x1efc508c7fb0f45 0x285630b85d09427 0x280c3d44a1787c6 0x17ca50cc4ff1407) (w 0x103c2f94a1b847e 0x287e3e387c4943b 0x287c2d94a218ee6 0x103c2864a239012)) (q (w 0x289e2c8850a944b 0x2402514c3dd09e1 0x28ae50488d10696 0x143a516c6810d45) (w 0xe543594a2f8822 0x28ce401876a9463 0x4da51ac6cb1401 0x26f43b541378e26))))) (q (q (q (q (w 0xf0451bc3210e27 0xb1416083209473 0xb161ee84f88583 0xc8251dc1e503b5) (w 0x134c2e34a3d8eb6 0x290630b86a8947f 0x1e62521c7bd0b69 0xa0c229874f0f76)) (q (w 0x291e31c8292948b 0xc4a524c23d0665 0x10440114a4b85fe 0x1bcc3d284ec949b) (w 0x1ca629b81a90e52 0x1d4614186ef0ea1 0x1a923d2c4db09e5 0xe241e04a4f8702))) (q (q (w 0x27962d189e494a3 0x1c52529c1e502ed 0x157427947158fca 0x152c2ad846494ab) (w 0x29660f2887894af 0x296e468833f11d9 0x296c1a2833b11a5 0x111423b844694b7)) (q (w 0x297e150829294bb 0x24f6463893d0045 0x157c530c61d0d51 0x2996208850c94c7) (w 0x299e2ae8681149d 0xc4a534c3030045 0x8dc19a4a6b8702 0x29be1d4829294db)))) (q (q (q (w 0xf04400ca331001 0xc5c33484f694e3 0x19e2539c21907c6 0xf345264a75868e) (w 0x7cc0f28888949b 0x814103827894ef 0x1fa63f587e894f3 0x161c5174a7b8ede)) (q (w 0x7b42a885c094fb 0x1f2e40187ca94ff 0xcca540c6170ca5 0x15542de4a838cd2) (w 0x1d3e3a78282950b 0x2a1e0f685970b89 0x293a544c51d0b81 0x12843224a8b8aae))) (q (q (w 0x104c5348332951b 0x11f42324a69847e 0x86413b4a8f8a2e 0x187c179865c9523) (w 0x52c0a080229527 0x21dc4408022952b 0x51c0a581411103 0x24a44f48886952f)) (q (w 0x22824f4ca97116a 0x2a5e10382090666 0xefa535c2fb14d5 0x295c2794a998e26) (w 0x112401b831694af 0x13e42ac8479070e 0x137c232802307ba 0x19aa54dc66909ba)))))) (q (q (q (q (q (w 0x8c23282ff0a36 0x13d427983e507ba 0x156c1624a9b9536 0x295c26e8465058b) (w 0x2a7e1f184f4953b 0x1592550c3ef09e9 0x13cc52b83eb0a36 0x2a3c2794aa389ea)) (q (w 0x2a840114a8f89ea 0x136c1e68aa582a2 0x2aa61468a8e954f 0x267c18fc713063d) (w 0x2a944184aab8726 0x142c1b981191556 0x136c52b8aa9105e 0x2a9614688511086))) (q (q (w 0x136c554ca8f0a15 0x210c1a488f49557 0x136c5518a94955b 0x20e419e883a952b) (w 0xd0c1a488ec9547 0x1bec51e4aa39546 0x28e61ca8a38947b 0xefa557c3950641)) (q (w 0x2a641904ab18ed6 0x1fac3b74ab3872a 0x1a542794ab58e7e 0xf8c2ea46958cd6) (w 0x2ae6345866a956f 0xa141458a9d1535 0x81c1a3833d0496 0x1b4c33b4a9b8cfa)))) (q (q (q (w 0x107c26d8a569577 0x13fa55ec05f079a 0xc843b186f70f62 0xf0a55fc3950ae2) (w 0x1b3433b4ac186e6 0x2b163f587ac9587 0x1b4c5524ac7900a 0x214c55f8845082a)) (q (w 0xcf4551824b1586 0x19f433b8839068e 0x88c10383f3079a 0xf02552c4e900be) (w 0x1fac3c44ac98736 0x10dc565c7c10f13 0x1af2567c5b5159b 0x1fac3af4ad18d02))) (q (q (w 0xc8456ac80515a7 0x1b9256cc6b315af 0xdfc1494adb8fca 0x2b7e3f5873e95bb) (w 0x1e5256ec37915b9 0x2b6e229800f15b6 0x2b8637d875b0649 0x13fa571c2fb0629)) (q (w 0x19c44284ae58ae2 0x1bec5214ae79086 0x1b4c5734a438f52 0x1dac1e04aa5954a) (w 0x62c2a6852895cf 0x2bae31085d095d3 0x174a576c3950781 0xda41894aef8c42))))) (q (q (q (q (w 0xdec1c1829295e3 0x2bce50286b286f7 0x2bd61cd85790b6a 0x7840ed835f076d) (w 0x1bb637786ec95ef 0x9f2377c2ff0205 0xd1c10c85d30ca2 0xe9c153829295f3)) (q (w 0xbec4d483150626 0x2bf6180866a95f7 0x1bcc402862d0d61 0x2b6419085750ebe) (w 0x2bfe3e387b08ebf 0x8a580c5710b61 0x1aca581c9ab1496 0xa4a582c3310712))) (q (q (w 0xe5456c4b078602 0x2c2e341866a9613 0x19da586c6711085 0xe8c56c4aa5954a) (w 0x1d8c1904b0f8af2 0xefa588c7b10dee 0x16c2589c5b11442 0xa943294a199432)) (q (w 0x280c2d84b158cb6 0x1bdc3d88502962f 0xc9258cc3270ec6 0x1bde3d886f70ec6) (w 0x1ec6165826b0495 0x26c258dc6890525 0xb7c1e149b1824a 0x21ec03d89b0963b)))) (q (q (q (w 0x1f1c3c64b1f91a2 0x98c21b87430f1b 0x2c8e1b98ab29643 0x5a2391c6f90e45) (w 0x12b42db4b258232 0x1b9c372800e964f 0x2ca624185d08dcf 0x7724d3c9a702d5)) (q (w 0x1d40b44b2b8312 0xfc23b83f0965b 0x2ae2597c5d30cae 0x1d443f04b3189c2) (w 0x2cd608c81649667 0x195a59bc3d30ba9 0x2c1c1984b39895a 0x1742583c207048a))) (q (q (w 0xbec1884b2f965e 0x1cfe4d1873e9677 0x1d923a2c6f90e89 0x2b2c21946f98df2) (w 0x8ec14947658b6e 0xe423f83f09347 0x86457c85d30baa 0x2cf619e8ae295f3)) (q (w 0x1d9259fcacb0b6d 0x83459b4765896e 0x1d2e3a58282966f 0x114a5a0c07b0869) (w 0xddc1494b438f2a 0x1b4c4ce4b4586fa 0x198c18b4b478d9a 0x14a25a4c381149e))))))) (q (q (q (q (q (q (w 0x1a1c2ce8b4b8316 0x2d3e5a38676969b 0x2aba5a8c1e701dd 0x282569c76f15a6) (w 0xa9c1894b53806e 0x2d5e3ad8aae96ab 0x1f8c3c54b598df6 0xc1a5adc71f0f17)) (q (w 0x2bc1594b5d81fe 0x16d45ac87bc96bf 0x2d8e1b48ab296c3 0x1bc637887a309d9) (w 0xf023d1c33d1675 0x1dc40a4b658ede 0x188c2e94b6780f6 0x2dae091832696d3))) (q (q (w 0x43c093852d15b5 0x5ac0b485b1020e 0x2d5c37d87190f7a 0x2b6e5b084b3095e) (w 0xc9c5b0c9bf02d1 0x2dbe508871a96db 0x2d5e48d822316ad 0x1b7636f86dd001d)) (q (w 0x464449818b03c5 0x2b6c0b485670af2 0x119403d82d305a2 0x2be430c88e90496) (w 0x13a41118207165e 0x23244c9899112aa 0x434438891b127e 0x2c0a36fc05f079a)))) (q (q (q (w 0x1ec4748adb868e 0x81c1e686df02d6 0xda4481895500be 0x1dac1e083bf05be) (w 0x17b45ab86fb0e32 0xe5420784150bd6 0x1b7e33b8b4f1236 0x1b7c33e833d1205)) (q (w 0x2be61d18b6a8dbf 0x2a943388abb0dbd 0x1bec38c81688dbf 0x140a581c5030f52) (w 0x246c09586f78dee 0xc4a597c22307e6 0x2d5e17d833d168a 0x2cbc5b8c33d0cf9))) (q (q (w 0x1b7e36f8973154a 0x1c7c3a0c7e30e81 0x2dce0b5825d165f 0x27245bac9d50a05) (w 0x1b7c4814b778256 0x2de629b85b08dbf 0x1b7a58dc60f1635 0x9145ab46df8ce2)) (q (w 0x49c0b44b57840e 0x1c763f5871c96f7 0xe4c1934b7d8ede 0x15c458b8ae496ff) (w 0x1b7e36986de962f 0x1ec25c0c6810d7d 0x1b7c33b47b1840e 0x2e0e092887c8dbf))))) (q (q (q (q (w 0xb1c316838f1665 0x5aa599c6af0d66 0x28cc3d44b8580e2 0x1ea45724a338786) (w 0x16d43de86fb8df6 0x2e261f98ae4970f 0x70a5c5c4db0a15 0x102c54d4b8d83ce)) (q (w 0x2a6e2f5805f079a 0x28c25c7cb710495 0x1bce3d686f3100a 0x1b0a5c8c5710a0a) (w 0x2aec2f6868d0d9a 0xf3420f849f08be 0xfbc2ea4b9380be 0x137c5cbc023172b))) (q (q (w 0xc241878b930cd6 0xb4414582070bd6 0x17c1468a9b079a 0x2e4e17f8b968613) (w 0x8a5cbc3cd062a 0x19ac26f8b99843e 0xc245cb830d079a 0x2e5e103805f0bd6)) (q (w 0x1a325cdc7a90a05 0xc2433c8b970d9a 0x107c22f828b1576 0x17c1468a9b079a) (w 0x136c52b83868613 0x2aec1e68309082a 0xc26146828b050a 0x19ac17f8aa702b9)))) (q (q (q (w 0x142c23e84650a36 0x136c54784f309ea 0x81c02f85eb082a 0x295e1468245079a) (w 0xc4c18c82ff1731 0x2e4e1858b92954f 0x13d45cbc5cf0cad 0xc5c10f802309be)) (q (w 0x17ac2f68aa71726 0x125c18482cb040e 0x2a6c1e68a57083e 0x5a2184c05f051a) (w 0x2a6e1e18a5796fa 0xc245c74aa780f6 0xc2602f820713f2 0x24325c7c1190a05))) (q (q (w 0x1b344b38b711566 0x25941b986770446 0x2e4e55d86df0612 0x81c11d8b4515b5) (w 0x1b8c3ec875e95b7 0xdc41b682830e92 0x1b344b383951566 0x257c45782230bb6)) (q (w 0x2aec36f89650cee 0x2b6c103824b056a 0x2e4c4318b57121a 0x1b7c1e6805f12c2) (w 0x1b7c47a83098612 0x1b8e1d886c48dbf 0x107a3afc1870379 0x1f6602f83cd153a)))))) (q (q (q (q (q (w 0x2af254ec0af01d5 0x142a3ecc7d9081e 0x290c2824abd8ace 0x2b6e5ad81689487) (w 0x13e25abc2f501d5 0x2e4e2958b5b87de 0x7825ccc3e30891 0x23aa5cec1e3035e)) (q (w 0x19aa5cfc8dd0ae2 0x2c5a5d0c4df0606 0x61c0814ba38a5e 0x2e9e26f8303174b) (w 0x1b9400780250046 0x216c22987950fca 0x2e8c58b853d0a72 0x26bc08c811f0252))) (q (q (w 0x241455f857111da 0x234458f807b0d9a 0x226c47788fd11e6 0x81c11188f71206) (w 0x2a9402f83cd07e6 0x122436f83091576 0x1b12372c40b082a 0x1b3448247958756)) (q (w 0x23b45d1cabf163f 0x88c372823f11ee 0x19dc20a830907e6 0x136c1958aa88dcb) (w 0x23fc02f83cd083e 0xdcc5598b1e9553 0x2aa447689030446 0x19f447f87d910b6)))) (q (q (q (w 0x1b9433b83091576 0x12b45cc4aa98dbe 0x1ef40b485b700c6 0x216c401853d0e32) (w 0x23fc09587d91736 0xfcc47688f71206 0x1b941848abb154a 0x2a9636f8aa9081e)) (q (w 0x11941ee8b2909e1 0x241436286610d0e 0xf7647f85670ae2 0x135432b86110d25) (w 0xf0c16f82e9102e 0x1f143e387730ffa 0x14f41b983dd0b62 0x23fc46887d910b6))) (q (q (w 0x17b42f583cd11ee 0xd0420786e50612 0x2aa433e8aa50652 0x2aec18489030dbe) (w 0xf7651085b68613 0xc241a486d31205 0x19f22f5c6770cfa 0x200c39d46df8686)) (q (w 0x3b23adc75b0dcb 0x1b4c33c47d9812e 0x200e1d189ee8ffb 0x20aa4f7c18b0379) (w 0x1aca552c3c105d2 0x10545554aa98736 0xd8c3354aab879a 0x1eb45724b2986ca))))) (q (q (q (q (w 0x2aa23d6c8050fd6 0x2e6e3e287c71012 0x1ee25d4c6711219 0x16162c2845313fe) (w 0xf0a3cac6890f29 0x16dc3e287c70ee6 0x1f1617483c28f73 0x2aac5478a950d89)) (q (w 0xd2c125828d05a2 0x81c33e84db0686 0x16ac2f6805f079a 0x105418485eb0d1e) (w 0x2a3e1a4867c93ff 0x24140a38b0f10f5 0x19f44ff8aab1546 0x2a3c47f867111ea))) (q (q (w 0x17ac18481610446 0x27fe33888f48bd7 0x2a8c1a48ba311ed 0xc240b083f30446) (w 0xe1a184c67d0bd6 0xbdc3ec45eb854e 0x2a562b88a308fb3 0xf02184c3090ced)) (q (w 0xcf433c431f863e 0x175423f85d29557 0xc2436c8980961f 0x19c44ce4ba38cee) (w 0x2eb60868b769757 0x13d25d7c67112b5 0x1b345d14bb189b6 0x16045544ba38cee)))) (q (q (q (w 0xd0c0a283309553 0x48c5b08b6a9767 0x5aa5dac39516c3 0x1ec1314bb7965e) (w 0x2eee086885c9773 0x1a8c33182a10621 0x31c07642a5854a 0x2efe3f58804977b)) (q (w 0x17ca5e0c6d90cf1 0x16342844bc38b92 0x13842c38508978b 0x54c271850c978f) (w 0x2f2e0a9893c9793 0x2212372c6e50f51 0x165c36047a9824a 0x17402f8332979b))) (q (q (w 0xaa615481c2979f 0x2f46314862b1489 0x17c24dcc9b90869 0x14740cc4bd38b92) (w 0x5fc01b831497ab 0x155426485c697af 0x2efe5df87cc97b3 0x17123e7c7e30f9d)) (q (w 0x53454b4bdb8986 0x130c2c685c497bb 0xc4c1ab85ea97bf 0x91419745eb862a) (w 0x2f8e4db87e697c3 0x14025f2c3f30bcd 0x6241b34be797c6 0x2fae563850097d3)))))))) (q (q (q (q (q (q (q (w 0x6f25f6c0370631 0x17ec4a64bef8312 0x19bc4b24bf18bfe 0x1a8a5fac66d17e7) (w 0xb3452f4bf78c2e 0x2fe602a85f294bf 0xc525fdc6670621 0x134c32d4bfd8cce)) (q (w 0x1bb6376800e97ff 0x782600c3f91631 0x3040764c03818e 0x301e1ab83b8980b) (w 0xcbc31c8631049d 0xebc5374c098d7e 0x29be1458386875f 0xcba605c21f0629))) (q (q (w 0xb441994c0d85aa 0x1ad2607c2fb1352 0x303c14948019002 0x303c6034c118d0a) (w 0x2d5418a4c079352 0x304e1ae866a96ab 0x1dd22ddc5bb02fd 0xebc4d447758eee)) (q (w 0xee01d81c2982b 0x2aa260bc3f90bcd 0x301a60cc58117d6 0xbec1898c0f15f6) (w 0x306e06484aa980f 0x2f723e6c7eb0f99 0x154427947eb8636 0x18641ef85d097bb)))) (q (q (q (w 0x307e2e485ee983b 0x1cba610c03909e9 0xdcc42e472f8eee 0x18e458d4c239236) (w 0x21a2612c6c30d82 0x2182613c98906e6 0xc52614c95506e6 0x13e44ef86690b9e)) (q (w 0x29c2615c55109e6 0x283a538caa90736 0x175a616c2fb028a 0xeac3604c2f8cbe) (w 0x1aca618cb1b0526 0x12a40694c338b02 0x936103824c81a7 0x1a32183c209060d))) (q (q (w 0x182c322468d8c1e 0x108e1e684228c8b 0x108220ec3cd0839 0xf3420f4421879a) (w 0x139e1e784e6883f 0x92a1f8c3cb07e1 0x81c128424b840e 0x93e103824e84a3)) (q (w 0x2a32110c2050441 0xd8c5ae4a8d8c16 0x30b619d8c2c96bb 0x185252fc20514bd) (w 0x181430946158c0a 0x8c610182308c27 0x8ca11ac2030469 0xf1c1ec42338406))))) (q (q (q (q (w 0xf6e1e383da87b3 0x101a201c3c90805 0xf2420244078792 0x18be303862e880b) (w 0x842316c6070c59 0xd0433e42118402 0x2dfe0998b7e986b 0x29a2152c37f0549)) (q (w 0x181c5e84a69879a 0x2bee6078afa97a3 0x3a4e6c01d1399 0x1b8400746eb8dd6) (w 0x3e374800e8dc3 0xa0a374c7470505 0x1d3414147478e92 0xb263a982c88507))) (q (q (w 0x114a3a4c79108a5 0x1e5c229474d8f26 0x1e463cc84528ea7 0x11d2229c79b08a5) (w 0x1c1a23ac7fb0f3a 0x1f8c16447078fc6 0x1c863e387208593 0x1caa396c7c70e59)) (q (w 0x1ddc384472b8eee 0x1dde3f9877e8e13 0x1d22374c7f30dd1 0x1fd43da47498fe6) (w 0x1b863fa86e08eff 0x1d323a3c7f50e8d 0x1f94386474d8fea 0x1e063f287808e1b)))) (q (q (q (w 0xa0a007c7dd001d 0x1f743a942838fba 0x1c063dd87008ea7 0x1c42382c7bb0e09) (w 0x1eec3bd47118f76 0x1e0e3dd87828ef7 0x1e42375c7bb0dd5 0x1da439a47918f76)) (q (w 0x1c9e3b487268e6b 0x8a37fc7690dfd 0x117401147699272 0xf3e1e7802288bb) (w 0x8a1e5c3cb0045 0x24dc0114793914a 0xf161e280228f2f 0x8a1e6c3cd0045))) (q (q (w 0x115c01143d187a2 0x118e231802288af 0x8a3ccc8d70045 0x2494011479b9242) (w 0x1ed64a080228f3b 0x8a3ddc9450045 0x242401147c79252 0x1f8e49880228fbb)) (q (w 0x8a3f2c83f0045 0x23c401147f3925a 0x8e40e80228feb 0x1192010c02108c9) (w 0x5c23247fb9152 0x7600e8464802f 0x1da2232c8c30ff5 0x8245ae47699186)))))) (q (q (q (q (q (w 0x1e4e0ff87928ff7 0xf123cbc8c10f2d 0x82c1e843c5914e 0x1e6644c879887a3) (w 0x1e723cdc8ad0f35 0x232c3da479d9162 0x1eee46787ba8f6b 0x1f723e3c8b50f8d)) (q (w 0x22f43f147dd9142 0x1f9641a87e48fc7 0x1fd23f9c8b90fe5 0x204c01147f5913a) (w 0x204e58383348047 0xf3a40ec0111399 0x18dc41fc01d002e 0x20fa452c4df139e))) (q (q (w 0x182430e88a50b26 0x13cc4ef84df09ba 0x134c5cc483f8aa2 0x74010893c914b) (w 0x1122454c98f002e 0xf2a456c4d307ce 0x24f246bc149027e 0x2782478c149027e)) (q (w 0x1be419149098726 0xe12492c80b1243 0x1a8432e868505e6 0xe1a494c6170d52) (w 0x174c17e892d8c36 0x8645fe8319062a 0x186426786529263 0x24e615786a4926f)))) (q (q (q (w 0x1a245aa83870625 0xbfc18a49418cc6 0xebc19849458432 0x29ee53d83be939b) (w 0x2c1e47983f911f5 0xed25aec6310ca9 0x1a0456886c105b2 0xe6c1c9891c9733)) (q (w 0x30e610b8314986f 0xdcc42d4c3b85f6 0x2a0c11e83ce987b 0x164c26185bc9507) (w 0x310626f83ca987f 0x242a621c4f909e6 0x1fd2622c8830726 0x17c2623c149027e))) (q (q (w 0x312e3188c49847e 0x13da626c52b0b61 0x2dbc2764c4f87a6 0x434628c16b16df) (w 0x2cfc21c4c538a6e 0x315634086c0967f 0x3aa62bc11d0dcd 0x8a42f24c59895a)) (q (w 0x31762b586b298b7 0x143262fc6630d4d 0x9541934c618cc2 0x318e085816a84ab) (w 0x2fa2632c56d0b61 0xc741314c6785fa 0x80412f4c6982d2 0x13845744c6b8406))))) (q (q (q (q (w 0x40a574c6830b36 0x31be2718c6d82a2 0x31a2638c18705fe 0x1c5a634c7450e46) (w 0x16c209dc13b001e 0x15ac62e8717940a 0x4741914c738a5a 0x31de2b585b098eb)) (q (w 0x168c62a4c798a5a 0x31f62968c6498f7 0x31fe083811b02c9 0x1a92640c5991151) (w 0xa0c3b34c838d0a 0x3c387428386ea 0xdd62988c76801f 0x179a387c4810171))) (q (q (w 0x120c35247678452 0x28a62ac8a2898ef 0x32162d0859b1151 0x1dd45644c878a16) (w 0x32262bc85b50f92 0xf0a645c1050dd5 0x323633a87f10eea 0x265c00b801d0f75)) (q (w 0x2ac04880ee991f 0x30160428c049923 0x5a21cfc39f0d65 0x315a649c0670242) (w 0x1ec0b44c57824e 0x95612a8168992b 0x722517c157145d 0x32664058c978e5e)))) (q (q (q (w 0x299264dc9e70d65 0x16842874a6582ae 0x3244602893c993b 0x327e1b9886e980b) (w 0x32860a881571279 0x1ac25e5c15b1795 0x1ad2651c2b9057a 0xd32652c2b9057a)) (q (w 0x329e18c831705f6 0x12e43cfc7490f3d 0x32a63648ad08973 0x2b72655c3b118a9) (w 0x32b6103860b05aa 0x32be0ad81530f69 0x32c6101820104c1 0x329a007c00f022d))) (q (q (w 0x1342f34cb3841a 0x1bc087816a996b 0x124424a85e2996f 0x32d60258cb49973) (w 0x224a65dc7230fe1 0x196a65ec99d0b46 0x1ec1304cbf8c62 0x330e2578b429983)) (q (w 0x1edc08381050a85 0x33165a187530dce 0x331e18b86630d49 0x1aca664c6070d5d) (w 0x32ec33a4ccb871e 0x333626a86569977 0x18c4667c40f0bdd 0x334e26d84f699a3))))))) (q (q (q (q (q (q (w 0x1aba66ac07b086d 0x335e2ba85b5091e 0x3a66cc38f077d 0xfc1e54cdb81e6) (w 0x337e03d816a99bb 0x33861b6838d077d 0x2dea671c4b70871 0xbc1304b7b80ce)) (q (w 0x339e1e98cd299cb 0x19d2674c4db1449 0x1fba3f6c7410fda 0x18c42fa4ceb8f1a) (w 0x33761028cdc99db 0x143a677c159066d 0x248a678c3f30ace 0x48c1924cf39716))) (q (q (w 0x13d423e856499eb 0x33e631b8ad099ef 0xdfc67dc61f1459 0x32426380ea99fb) (w 0x28063648a0099ff 0x1852680c0210799 0x18b2681c7910fae 0x1a145f44d058fc2)) (q (w 0x26964d281689a0f 0x1d3a66cc36d19b1 0x329a684c2e105ca 0x9142f84d0b8702) (w 0x1b2467e4d0d8c6a 0x16d456584389a1f 0x326e64d876a9597 0x98a602c1e71809)))) (q (q (q (w 0x1b12688c3c1156a 0x28145184d138cbe 0x33f41d786c09a2b 0xefa68bc6810d92) (w 0x136c2884d198eea 0x2b3656685b69a37 0x2b2a68ecc9b077d 0x332c5224acb99ce)) (q (w 0x347e4f38a3099cf 0x1ad2690cb7d02d5 0x20041e04d2393ce 0x157c2a688a89003) (w 0x349e34286a69a4b 0x98264dcc9b0781 0x26f41914d298452 0x3bc0ea80e89a57))) (q (q (w 0x34b6207844683ab 0x34be25f84cb1151 0x2be657c8ad51359 0x1aca698c6850d45) (w 0xb6461847178e2e 0x33f667e8c5515a2 0x1a8a699cd210781 0x34d61498add0c3e)) (q (w 0x324c63f8cb70dcd 0x32de1e984349927 0x337269bc6cd0cf5 0xe541914d39803a) (w 0x34f62bc86b29a77 0x309269fc6f90fa1 0xdf45a28d418766 0x351637c83209a87))))) (q (q (q (q (w 0x351e2ba856b0f21 0x2d0a6a4c9bf064d 0x1cea6a5c5750ad6 0x2ad41dd4a3d947a) (w 0x265c0108c8e9a9b 0x348e69187bc991f 0x353e4b385a31109 0x16c25b0c39316c1)) (q (w 0x168c43f4d519442 0x1b1c5164d539286 0x98c59781689aab 0x355e3638c54965f) (w 0x16c26acc4a10d89 0x12d42db4d5b8a6a 0x357e29e85b09abb 0x358610482050621))) (q (q (w 0x358e08c83f30a21 0x34026b2c41b0a19 0x1daa680c4090822 0x136c4f94d679a56) (w 0x10242d085089ad3 0x35b63e485b69ad7 0x17cc2f782d50495 0x2d9638e8b649adf)) (q (w 0x2146b8c4d5088d 0x111c01c843e9ae7 0xe5468f8ae69aeb 0x1cfe39f826295cf) (w 0x344218fc229063d 0x1be45574d778452 0x31de63b8d549af3 0x143a6bdc51b0d19)))) (q (q (q (w 0xf3a6bec41102b6 0x28143574d7f89c6 0xeac35f4a058b62 0xbd41788b1b0526) (w 0x360e05881c29b03 0x361630e855913c5 0x361e17880c701d5 0x362631c83b30d7d)) (q (w 0x20025f0c3ad17c1 0x196a6c5c5790736 0x48c4434d819b02 0x338e03b8ce29b1b) (w 0x12bc21884910b69 0x48c1c983229b1f 0x364e1f985089b23 0x16d26cac3f30865))) (q (q (w 0xe4c0e64cb99972 0x8b41904d978246 0x122c2f14d998722 0x32e665c8d9b891e) (w 0x3aa6cec3f30861 0xf0a6cfc0ed006a 0x15dc2da42e785ce 0x368e11b832e9b43)) (q (w 0x17c26d2c5990a11 0x1aac5d1c5ef1746 0x1adc1b0868c9b4f 0x36a650f87ee8d6f) (w 0x16d26d5c7d50c29 0xd405c4dad896e 0x171201ac0eb01da 0x19ea6d7c595097a)))))) (q (q (q (q (q (w 0x127c2114db18daa 0x36d604a817e9b67 0x36de09e81430f31 0x13e26dcc6d70d41) (w 0x1542104dbb8aa2 0x2fe60298bf89b7b 0x5ea6dfc6190bb1 0x14026e0c33300a6)) (q (w 0x2862501c5b11406 0x26dc4d04dc387f2 0x371e04483ce9b8b 0x5f26e4c49f0841) (w 0x372e04081eb0286 0x23826e6c567145d 0x280a6e7c8d90bf2 0x1440bf4dd18a56))) (q (q (w 0x2ff42ea4dd382f2 0x375e05780ee9bab 0x174a6ecc4dd09ed 0x17c26edc61b043a) (w 0x16d26eec5ef0612 0x17242e94ddf8ae6 0x378e4db85009bc3 0x17426f2c08d02e9)) (q (w 0xb646064de78b92 0x53c0aa8798981b 0x37ae26d850c9bd3 0x19626f6c3e309f1) (w 0x88c19a4def895a 0x37ce2e48ddc9be3 0x140408f81290dd9 0xf8c2784df588a6)))) (q (q (q (w 0x37e64db85029bef 0x1ac26fdc2cb049d 0x56c6f54bbf977e 0x14bc2b48a029bfb) (w 0x380610183209bff 0x1f9a701c12b0a05 0x17243354e05937a 0x38261ca89429c0f)) (q (w 0x142a705c6711245 0x3836291852501f2 0x117c1f385c90841 0x176434d892c9c1f) (w 0x383c10f83170cee 0x1b542e0492d8cd6 0x314c29f892b127e 0x4341e3807b18a2))) (q (q (w 0x383e1f385d48a7f 0x199c185853f123e 0x217c2798923125a 0x5740e7818b0326) (w 0x1494293850b0a12 0x38341e2851d0a46 0xd2441e834711aa 0x19c449f453f91de)) (q (w 0x2dbe5b78164925b 0x24b2706c10d0a6e 0x1ff44964e119b62 0x1cbc1d181c89c27) (w 0x38564d685791016 0x14942798e131245 0x26aa29fc53f0a3a 0x23541e28381068e))))) (q (q (q (q (w 0x217c03d818d11de 0x19c449f8e0d02d2 0x1ecc391812b078e 0x249c1e4891f1c06) (w 0xc4c17f8cdc831b 0x149427949ab8632 0x1ec46a4e138a3a 0x248a70bc34702d2)) (q (w 0x38420c6c18d1c26 0x1ecc391812b1c2e 0x13cc49183c91c06 0x23bc495851d0a4a) (w 0x636493891f031a 0x147426986d90b79 0x276c2834e118a46 0x14dc2764e198b02))) (q (q (w 0x15c43794e1b821a 0x380c36389430de7 0x293c4774e1d8792 0x386c49f885f1c3a) (w 0x284470989230ce2 0x38444958e030f56 0x149c1e383c9031a 0x23ba0c6c9270a3a)) (q (w 0x20f433d87ab8692 0x636483853f031a 0x2b92708c6d51259 0x1b1c4a18e1f8de6) (w 0x38444958671127e 0x248c49383c9031a 0x636483853f1c26 0x380a29fc6271be5)))) (q (q (q (w 0x15c45bc4e118792 0x248649087b29c43 0xf12711c6390d85 0xc4c18c82ff043e) (w 0x389e2b98a029c4b 0xf9427c4e298266 0x38b633789229c57 0x14742928e2f89e6)) (q (w 0x1b2470483be9c63 0x38ce35386a106d2 0x2b74497863517a5 0xc844778223141a) (w 0x26f44f387e9072a 0x1b243b5876f1286 0x229c35386a11c66 0x1b5c4e84a0d926a))) (q (q (w 0x38de28e85271c6b 0x2f8e7018be30ce9 0x24ea2e1c4d70b85 0x27aa0c6c18d1c62) (w 0x2d6c1e24e318792 0xc5a71cc1870aba 0x38f64778e3b843e 0x4c0cc836306b6)) (q (w 0x1b247118d349c7f 0x39063408935114e 0x18f4721c40b0bdd 0x63c72088ee9c8b) (w 0x250c1c48e3f078a 0x19b449f8e39072a 0x15642794e399246 0x38fe49a81010042))))))))) (q (q (q (q (q (q (q (q (w 0x5c10f866515dd 0x38fc29583c509e6 0x159c2d288ef1432 0x248c336893f1c72) (w 0xe544a189350792 0x3440f04e398cde 0x137c5ad83ce9c8f 0x6a2724c8a709e6)) (q (w 0x1c0438880a9022a 0x24cc4518d0905d2 0x2a6226800d000a 0xc4c17e82ff0331) (w 0x23bc05488d5068a 0x14ac2ae885f06d6 0xf041b482991c92 0x1fc43ba872b077e))) (q (q (w 0x2a627481610302 0x4561a282190631 0x1b240d4c6310d79 0x1c0634085fb125e) (w 0x392e1ad83810331 0x23541a28115128a 0x2a433a88ef0e02 0x2b942b889da8153)) (q (w 0x2e52726c3c90e03 0xf14279821f0cca 0x23bc50c8e3f0a56 0xf2405485670b4a) (w 0x38e472689431c5a 0x24fa71cc907031a 0x38e671c8e4d8cda 0x15cc0998c970f65)))) (q (q (q (w 0x21fc1c98c979c62 0x241c0c08e391c9f 0xbac38287589c73 0xadc06b8257017a) (w 0x72c2da86750532 0x1f9c1df83c10642 0x1dd437c872f0f7a 0x2c22787b3136e)) (q (w 0x86413a40d78726 0xc844778223068a 0x1dd41e082df0df2 0x150c2d847058726) (w 0x19d43f78a1f0cde 0xdb41b5832104ae 0x2f4381877f0e8e 0xaec38288d505d2))) (q (q (w 0xefc1e081cb0532 0x113c3ba86f90e5e 0x113400589331146 0x2f61c9818108a2) (w 0x113633787a51245 0x2f43e485b10a56 0x24fc0548922817b 0x15e44a1866d0cde)) (q (w 0x21fc1c980bd0ace 0x1c543a540a99256 0x136c4f240bd8272 0xa641b580bc8273) (w 0xefc1e083231b32 0x19d43f887750df2 0x143c20a892f0bf2 0xf1448f80210b42))))) (q (q (q (q (w 0x11f41f783e310be 0x136c5d88e2f14aa 0x19b4337893f1246 0x2c49988a3126a) (w 0x51c0e28161001a 0x2340bb400b924e 0x250c09c8e2c817b 0x249c054800b072a)) (q (w 0x634483892b1c72 0x4cc1e48e188017 0x113e67584348153 0x1b0a228ce491c59) (w 0x1c5631b87058b26 0x1d6601080170789 0x24d423c877f8986 0x24fc2a8892293cb))) (q (q (w 0x11446ccc66d0cde 0x12dc59f400b8016 0xf242ff843488a3 0x17246b74e19878e) (w 0x17ec48f892f081e 0x882717c8d50bfe 0x26c0bd4e398556 0x39461e487669c93)) (q (w 0x19d23bfc4cf0efd 0x1ec2ff8e1919d6 0x386612c867499d7 0x391a729c3ef09ed) (w 0x165c3614e478b2a 0x18dc2d286c29cab 0x39662ae86a69caf 0x396e3f389b71c05)))) (q (q (q (w 0x39761ad85590d49 0xc4c18b82190699 0x3fc33983811cbf 0x34d41d98e409cc3) (w 0x398e3408935114e 0x19cc0cb835b1cbd 0xda472f4e6581fe 0x390272fc673077e)) (q (w 0xe544a18e3f0b4a 0x176271fc18f0712 0x24ba720c91f07c6 0xf8c2e4891f0bf2) (w 0x86430b85d90ba6 0x380c33a89271c5e 0x1dac3b789b70fd2 0x19bc4918e3f1cbe))) (q (q (w 0x6341e48e611cca 0x3934483800b107a 0x23ba71fc8ef01fe 0x38f671e8e4b9c96) (w 0xc4c18b82170699 0x6641b1835b11de 0xf14339818d033a 0x38f2005c00b1c7e)) (q (w 0x217c2ae84f30cd2 0xf1433789230016 0x2e0c68e4d1c7e 0x30c463b85a5002d) (w 0x654143828b06b6 0x1b1c49a88a70332 0x136c5504c778d02 0xf141f78dba9c7b)))))) (q (q (q (q (q (w 0x393e0f28e4e9c7f 0xf1272fc55d16b5 0x2c5c4934e6187de 0x13d427c84db0a56) (w 0x397c63b89431cc2 0xf141e48e3f1256 0x38fe31086a698ef 0x111424b801708f2)) (q (w 0x1ec48f83e70892 0x20f446a8c5300c6 0x23bc1898349068e 0x217c0cc835b06ca) (w 0x19f272fc3c7126a 0xe0471d4e618696 0x399e3408d889ccb 0xf1472f8e6511dd))) (q (q (w 0x2c49d8c771246 0x11ec00b4e5f831a 0x23ba732c5c70b2a 0x39942e04e698702) (w 0x4ac4908e109ccb 0x66c0f48e649243 0x155c35486a50d0a 0x399672586d5126a)) (q (w 0x27962ca89e50b89 0x27c448f807718a1 0x206c0868b77124e 0x7b40f781cf107a) (w 0x14ac2aa801713ca 0x6640ca83650d4a 0x1b547258e6510be 0x31dc4918e5f1256)))) (q (q (q (w 0x241c1e389350792 0xf14005893b031a 0x2a2e36a8a8a93cb 0xf1c1e480770ec9) (w 0x16dc16f8c5898ef 0x1e2c3ba87c30782 0xbc469a47c38f1e 0x24d445384ad01d6)) (q (w 0x1ec53a88d498b3 0x3243e18c590866 0xf1c1e48c771036 0x1f0c6b5891e8f87) (w 0xf241ca8b17124e 0x250c2d28e628f87 0xd2471247c38f86 0x5c3e18a75907a))) (q (q (w 0x14ac2af81b3035e 0x24ac1c08935149e 0xc2c2e941af9516 0xe0433386991c4a) (w 0x198c3348363035e 0x70c0e7850a8367 0x175400b803d0b42 0x249c712830b0c42)) (q (w 0x24ac33389351c3a 0x19a41b181af1516 0x198c1c081b30d4e 0x66c0cc838114ea) (w 0x241c4f287fb06c6 0xf14005893b031a 0x6be4ea81648337 0x6ce285849f0a19))))) (q (q (q (q (w 0x820d7c1af0a05 0x3e408089350366 0x74c3d58178839f 0x120c6aa85a906c7) (w 0x4042858e3f0aaa 0x386a3e1c45501f2 0x248c42f85b11426 0x15542ac855f1256)) (q (w 0x38fc55e83c70a56 0x4040e787c3107a 0xd2418941cf81f2 0x2c5c50589428f87) (w 0x23ba3fdc52b0792 0x2eb441e89d58f86 0x154442f892313cb 0xf243fd892b0aae))) (q (q (w 0x1b4c35247fb81fe 0x73e0e789270ff6 0x248a3fdc3c913c9 0x21fa3fdc7fb17ba) (w 0x1fec42f81870152 0x1fee1ca80ff0202 0x1634010855514c1 0x1b543fd89270a16)) (q (w 0x1fee07c8101126a 0x142c286849f0b51 0x250c43f80a9124e 0x1b4c268865c93cb) (w 0x2354174881b0c42 0xb7c4778313068e 0x8440587750782 0x24d42b385a10d66)))) (q (q (q (w 0xe54493850b124e 0x1fec49589e50e02 0x3e408083c9072a 0x1e92380c94301fe) (w 0x1a0438047fb8ab2 0xf2458b41cf839e 0x1c024f2c5370e03 0x279449184f30a56)) (q (w 0x7444958d571286 0x4040bc81ed03a6 0x1eac0c3885f01f2 0x1d8c57f8e3083a3) (w 0x7460e8887f1212 0x19dc36a86c70b51 0x142c286849f030e 0x65a36ac0f90202))) (q (q (w 0x3e4080850b06c6 0xd6c0e889270daa 0x284470d41d1839e 0xd8e1ca83bf0eda) (w 0x7145138d531256 0x39a41e3885f032e 0x127c01087fb1246 0x40449a850b0a1a)) (q (w 0x1b561ad836901f2 0x23bc1c08bad10bd 0x399c4a147018792 0x279670e83bf072a) (w 0x1dd44f28add11dd 0x1ecc1b48935114e 0x65c5ee892b1c06 0x1c04491835b0792))))))) (q (q (q (q (q (q (w 0x65c0da84f2832f 0x1b5449387011246 0x73c0e8883d0202 0x24ec0c689070336) (w 0x11f427a41978016 0x136c67b87a48337 0x66e0cd84f2839f 0x1ec46a8b1d04f5)) (q (w 0x7460b480631c2e 0x10236accf709e5 0x4041e783e5043e 0x88c0e8891f0daa) (w 0x5a40318775114e 0x6ac053812b0e46 0xf2470187b30e56 0x60447781cf124e))) (q (q (w 0x217c495893f0a7a 0x249c1e4812b0dee 0x217c49f8373039e 0x73e31a8656814f) (w 0x23448f87651035 0xf1c1e48063012a 0x6641ad89d483a3 0x20f436a86690202)) (q (w 0x1eac0bf40a7814e 0xf140c081d11c9e 0x136c493800b1276 0x2a841e28b93120e) (w 0x2a841e241d1878a 0x19f470b88ee8e03 0xf2470187b30e46 0x12b422447658256)))) (q (q (q (w 0xf9427c852b0b6e 0x5a40318765123e 0x1ecc4db87230f7a 0x136c493812b1c06) (w 0x20f41e283c90e02 0x24ec0cb80a703a2 0x24ac483818d0016 0x249c2cf850a83a3)) (q (w 0xe4c70a8c971286 0x23bc3e1883d0246 0x13cc0cd81b50042 0x3e407f818710fe) (w 0x24d405381d10202 0x24ec0c68181120e 0x29e49581970016 0xefa07cc5fd1ca1))) (q (q (w 0x29c70540ff9ace 0xf02053c197127e 0x24d43bf418d85d2 0xd941af86c0832f) (w 0x7463b5899e836b 0x28c21b2ca8f11dd 0x19da380c7cf100e 0xe5435847658db2)) (q (w 0x24ec3b280a68eff 0x153c27c400b8016 0x1b3e3678676814f 0x1eae284805d0a15) (w 0x1f0e0ab84170a1d 0x155c2aa8195003a 0x27e447748078032 0x275626d87aa90bf))))) (q (q (q (q (w 0x24b64918abb1259 0x1cb43b149e593aa 0x289e1c981c91427 0x356a530c12319ea) (w 0x247a53acb590f7a 0x354c532870101f2 0xd9441e8a6110fe 0x8a4338892309b6)) (q (w 0x289c6c847018ace 0x217c46a4a278246 0x27940c0870110bf 0x1c0455d893e8e03) (w 0x72380c00b120e 0x138400e49e58932 0x2974286850f0932 0x2986029805b088e))) (q (q (w 0x16a2545c1570a21 0x148c2fa86b9094a 0x14343d5815700b6 0x1d94332841b0cee) (w 0x143426d892c8d73 0x2c7630b85d2925b 0x24b25c9c3f10ba9 0x106c35c85f300b6)) (q (w 0x1ae60058701125e 0x17d2380c05b0a19 0xf2470f492d8c4e 0x31660f485c0975b) (w 0x1ecc63bc6f91a75 0x24aa64bcae50256 0x1dc0b44cf78eca 0x355e1f185d09aab)))) (q (q (q (w 0x250a70ac229157d 0x1be44844e17975a 0x8a437b4e1b8f66 0x206c17b865a9c3b) (w 0x178c25684b70c4e 0x387e1e383c90862 0x250a712c12b02d1 0x2b9456386cd152a)) (q (w 0x19dc1e486cd1286 0x1ae44938cf71c7f 0x1b2472646b9920e 0xc4a725ce1719ef) (w 0x13d427c86690d3a 0x33de67b89429c9f 0x241c35c8e4b1275 0x39461f18bb09c97))) (q (q (w 0x33da72fc66f1246 0x241c37c8323072a 0x24ba67bc6b91276 0x8642fc82770482) (w 0x96c72f88d5123e 0x5a41e0806305be 0x1d8c4de87210ed6 0x55c6794e5f8646)) (q (w 0xe4c1ca887f1aa6 0x19d433788ef1cbe 0x249c0058cf70fe2 0x24ec41e89071c96) (w 0x136c5144cf78d72 0x397e337893a9aa7 0x105c2884e638d72 0x1a1429381989ccb)))))) (q (q (q (q (q (w 0x4647318cf28a4f 0x33ce725892719ee 0x7436d87fb1c59 0x33cc29185a10b46) (w 0x20f467b812310fe 0x1ae449d800b126a 0x392c49385ab120e 0x7420b8c9c8ff7)) (q (w 0x13cc0cd851d032a 0x19bc49184db14aa 0x249c0a58019126a 0x33de26d8a5499e7) (w 0x16ac49d8cf30db5 0x65467b8e4c99e7 0x136c09c850b0a46 0x33cc716814b0032))) (q (q (w 0x2c72589270ff6 0x2f5209cc6b91276 0x185c27986a306b6 0x19b449f8cf70a4e) (w 0x2c716801909b6 0x1fee09c86b91276 0x21fc2b980d71c61 0x66472e801c81af)) (q (w 0x1a0400c85230b4a 0x6645d68943036a 0x19b449f8019126a 0x198452741b59c26) (w 0x6d45d6ca550aba 0x248c336893f11de 0x1fec4938e5f01ae 0x1ae449d800b0302)))) (q (q (q (w 0x19d206bc139120e 0x386437b41398fce 0x38444d789b70fce 0x249a0dac3c90256) (w 0x16c429581b519a6 0x1fee726893a836b 0x6625eaccf71c59 0x149c352835b1c6e)) (q (w 0x165457b4cf38aa2 0xfa4027828b003a 0x14946dd81770332 0x154400c893509e6) (w 0x50c06b892b03da 0x21fc490883d0016 0x1b2c4a183950152 0x241c005801919e6))) (q (q (w 0x24ec71680d71256 0x11fc4f240a98d72 0x1b5c35085c70b82 0x384c2798dbb0cc2) (w 0x24d40f98e631246 0x24ac05485570016 0x382449049e581ae 0x299c4a14cf38d96)) (q (w 0x19bc1ca88ef1246 0x279441e8cf31242 0x241c35c893b0152 0x652054c0d71256) (w 0x201a490c5230b22 0x201e00c89210a3a 0x1a9c20b86210039 0x6640ab835b0a1e))))) (q (q (q (q (w 0x644908527032a 0x1eaa0cac935100e 0x65429280191242 0x149e5ea8926832b) (w 0x652403c6610f55 0x24ac05489270a4e 0x2c35c893b01ae 0x106c1208bc28017)) (q (w 0x3932054c5f9125e 0x2e35c893b0016 0x110206bc5231511 0x24c20cac4c907be) (w 0xd1410c85d30c2e 0x1e44dc44c983e6 0x249c48f8e310bfe 0x13cc27c84db07c6))) (q (q (w 0x132446a866f1246 0x7b40fb887f1036 0x132648383c70792 0x10fc26f8055079d) (w 0xf8c6fb8ab7006e 0x33ac48f84d3114a 0x3932293ce2d114e 0x235410c85d30c2e)) (q (w 0x1326264883d0a4e 0x149e2e386d71c99 0x1a84341801d032d 0x19b449f86d70c2e) (w 0x24d429384cf0986 0x36e472641978992 0x19bc49184f10b96 0x65e0cb865f0cca)))) (q (q (q (w 0x50417f84e30205 0x27c453e801c8993 0x172e26f84f28a4f 0x1d620cbcd99032d) (w 0x185c69846b9803a 0x1ae649a86b88eb3 0x22b240dc2cd0cb1 0x65429348a5812a)) (q (w 0x656044814b0822 0x1752293c4df153d 0xe541de48ad8b92 0x126424d86c29243) (w 0x65e0cb88ee93cb 0x1a824f8c40b087d 0x11dc23d84f10cc2 0x19ee1a4867a94cf))) (q (q (w 0x2aca53ec9bd1b21 0x24ea544c5f10446 0x24ec36c81970cee 0x13843d54197832e) (w 0x33ce3e585e697ab 0x29865e18a611add 0x2982698c4e31449 0x1ad2530c5c9081e)) (q (w 0x39447054a07940e 0x366633b86d3127e 0x249c0cb8e3f1255 0x3ba6ccc9071b32) (w 0x2902704c4d10162 0xe045fb4e0b8702 0x1c4408b4e138d02 0xf040b583731a12)))))))) (q (q (q (q (q (q (q (w 0x1dd43918cd9077e 0x3400289331146 0x1ac429f892e800b 0x247c3e8880b01f2) (w 0x1b344a183951b32 0x241c0cb892b0cee 0x343388004801b 0x1b3449f8943072a)) (q (w 0x247c03d86770da6 0x241c1b2883d1b32 0x3672f800590be 0x24ea07cc3ef0bb1) (w 0x399a29fc0050cda 0x185c07c47118d92 0x235410b853f127e 0x248c6b4891f19d6))) (q (q (w 0x3e6002893b001a 0x38ba29fc6c919f9 0x267c33a83691396 0x24ec483876b0fce) (w 0x31b443f8a7d000a 0x2c07c83c505fe 0x3449184db120e 0x247c512892e81f3)) (q (w 0x159c403852890bf 0x16dc2da86b90a56 0x297422384ad097e 0x24ac00584110116) (w 0x6d2045c4db032e 0x247c1f18a2f0ace 0x34491890719d6 0x65c49580051276)))) (q (q (q (w 0x387c34e8316836b 0x17240548e33125e 0x174c48f865f0cce 0x6d446a82190116) (w 0x364449f887f0c2e 0x1dd43c68a1f0cda 0x24ec48387f10fde 0x248c0cb892b000a)) (q (w 0x1f2c4de80f9001a 0x8640548e408117 0x33ac2fd885e8153 0x185c0ab80a911aa) (w 0x19b46c8893f10fe 0x241c4de808b0cea 0x248c26d80051276 0x379a045c0f9001a))) (q (q (w 0x17ec48f892f07c6 0x185c05488d519d6 0x1f9c33a866d127e 0x1449d80f90116) (w 0x2a42006c00d1246 0x96456e88d505de 0x5a433a8bf700c6 0x1f9c36486810446)) (q (w 0x250c37b893f0e46 0x1bcc33687b3136e 0x344938e110256 0x241c49a88a70792) (w 0x65c49580051276 0xf8c21f400d91de 0x2a620484bf0117 0x143207cc63b0ca9))))) (q (q (q (q (w 0x23bc264845d0296 0x3441e800b114e 0xf1426488ee836b 0x2ec41f781b5082e) (w 0x136c006883d0016 0x2e2ac85490d72 0x12b436486370ca5 0x1e3457284311286)) (q (w 0x19d43f387ef136e 0x65c49583c70792 0x3630b80051276 0x17242e9821911dd) (w 0x17fc2fc88d5125e 0x1449d8617001a 0x17443328a9e801b 0x247c0dac61707c6))) (q (q (w 0x1ae40058927001a 0x24ec72685590a92 0x15cc2d8400b800a 0x9662108508801b) (w 0x38b21e2c9e50cb1 0x2e002893b0016 0x1fea294c24b0be1 0x185c50646b9800a)) (q (w 0x1a04002893b120e 0x241c70b800b0d72 0x334a0cbc1971256 0x113449d46b987c6) (w 0x65c493800b000a 0x2e270850a800b 0x17420cbc6650ba1 0x113633285d51c72)))) (q (q (q (w 0x23ba37bc4d30891 0x9e23fdc0050676 0x2240be4807847e 0x13e434f819690bf) (w 0x23bc17d831309ea 0x19b4337893f1246 0x24ea0cbc7fb000a 0x65e3fd81970cfa)) (q (w 0x29023fdc1491b81 0x1b2435048a38dae 0x992483c6810c2e 0x1544278493385d2) (w 0x283611f83329397 0xcec5aa8c15180d 0x24d445388ef05f6 0xfbc46b4a5d800a))) (q (q (w 0x65c00288a714ba 0x229e4db8b8e832f 0xc5252ec52b0d4d 0xd9472f4a7d8432) (w 0x33e20cbc1971246 0xec419b43658b26 0x2e3e19c83129523 0x31b619c821915c5)) (q (w 0x33ae0cb8ceb1079 0x7400b80210f39 0xeac6334cf992c2 0xa4c58d8b4518cf) (w 0x35fa67ec2f505e2 0x35fe287850b0836 0x366610c82fd0621 0x112425080550845)))))) (q (q (q (q (q (w 0xfc1104dc1887e 0x385e2e882a71c23 0x2904350865f0ba6 0x286a70cc6d30c2e) (w 0x130460d4e1f8b92 0x306e29a8a048983 0x38b6149837b1a4d 0x5c00e80210fc9)) (q (w 0xd7c0cc4e2f909a 0x38c63658bcc86bf 0xc8a719c3af1701 0x38e64de8e378256) (w 0xabc71fc3570525 0x3692720c6a50d42 0xd7c0ed4da589c2 0xd7e31285d683b7))) (q (q (w 0x1402312c48b0809 0x2bfc2804e4b8ae2 0x2784726c1330ec6 0x39764f38aa893c3) (w 0x302c3c94e5f8ed6 0x398e17d8149027e 0x399e03d83f91361 0x34ce03a82e91a65)) (q (w 0x305a734c5790b61 0x80c6604c178406 0x56c5244cc18402 0x39ae33688c49493) (w 0x30ac736c66f115d 0x39be33688c89857 0x1402738c1251831 0x13542244e738ace)))) (q (q (q (w 0x2f4e1228bd29ceb 0x1f6a73bccbb02c9 0x1fb46604e798f02 0x39ee30b8e6e9983) (w 0x189c40884d50cae 0x31ac2f282df05d2 0x1fc43f387450f96 0x22ba73ec8c50406)) (q (w 0x19b433788c9142e 0x17ec45d8e7f8b92 0x225c2ff8e819156 0x3a0e5b888c518da) (w 0x3a1626b81f701d9 0x26a41c48af1077d 0x19d43f8877505f6 0xcec7418b71118a))) (q (q (w 0x1aba731c33b1cc6 0x279c45b8e878ae2 0x18c446686270fce 0x1d440884d50cae) (w 0xb7c100820304c2 0x22ec3f8874518d6 0x330445586751cfa 0x398c4628e831066)) (q (w 0x39f65b88c6d112e 0x197473e86d71cdd 0x22ac63582df09aa 0x20cc03a88111982) (w 0x1fc43a282611cc6 0x3a0c10082030cea 0x2dc44628c6d112e 0x39be5b888c51cf6))))) (q (q (q (q (w 0x39f65b88e7b1189 0x189c69685e51175 0xb7c10184d50cae 0x39bc4598e7d1d06) (w 0x330403a88ab1022 0x9840318e631066 0x1f9c3a287cb18d6 0x80410186750fe2)) (q (w 0x31b444b8b71118a 0x1d40b54cc19d06 0x1d6e3ad8aae9a5b 0x2312731c61d1459) (w 0x15444ef4e6f9b62 0x1b5c3378e7b115e 0x1e9273ec349118a 0x185c6f04e838aa2))) (q (q (w 0x22ec745c2191d13 0x163c62a4e8d8bf2 0x2abc70088cd0712 0x3a0c7364e8f8406) (w 0xc52736ce7d1cde 0x30ac4624e6f8cd2 0x2ff42e94c2b9b62 0x30aa73ec2190c2e)) (q (w 0x165c53f4c2b8dae 0x19bc4668875115e 0x1cec4de8aaf16fe 0x843c94a7f8406) (w 0x121428b8017003a 0x3bc2e285c7094e 0x20440fb84d71d0a 0x31ac03182df05d2)))) (q (q (q (w 0x1b5c45f8a7f1962 0x18d43ac829294ff 0x174c329830f043a 0x22ec26985c90c2e) (w 0x29fc2ff85fb1156 0xd1446288970dae 0x39b44598c2b0692 0x330444f88bf03fe)) (q (w 0xc9409588b283ff 0x1ae245fc2031d1e 0x39cc2de4a7f8aa2 0x22cc09584d30aa2) (w 0x22fc3b18aff14fe 0x227c0ff88330dae 0x29fe33788af1982 0x30ae74685ff112d))) (q (q (w 0x1f9c33a8a7f1156 0x20cc36b88bf137a 0x7fe660889f03fe 0x19da45fc21f07e1) (w 0x7fc4628a7f8dae 0x32c610e8b6883ff 0x227a736c2530699 0x22ba739ccc1072a)) (q (w 0x30ac33788ab1ca2 0x3a364de87e70cea 0x330444f8e731c02 0x39ce33b88c51166) (w 0x380443a838918f5 0x2334746820319ea 0x330444f88b31ce6 0x39ce33b88c51066))))))) (q (q (q (q (q (q (w 0x13dc1878665156d 0x12b42db852b0d4a 0xf8c0b480630886 0x22ac70188af07e6) (w 0x22dc33a8c2b0cde 0x287c57f872103fe 0xc944de87e70ec6 0x23144198e730256)) (q (w 0x80c660889f0cee 0x392c4664e8d8d02 0xc943b18aff1d1a 0x80c4198e730256) (w 0x330444f81ff116e 0x19d46158e8083ff 0x3a064de87e71ce7 0x1f2746c6311701))) (q (q (w 0x18bc17487e10dfe 0x179c1ff826118d6 0x1f62fd8c170bca 0x1d143e58e8d1176) (w 0x22cc73987f10fce 0xe4c466887518f6 0x3a047008aaf0712 0x7fc0b08345112e)) (q (w 0x80400480030406 0x227c33b88c50502 0x80c03e41ff9982 0xa0410080090006) (w 0x1f9c3e587f10e8a 0x2625685b48007 0x4ac0018e7d112d 0xe4c43a8c7b1166)))) (q (q (q (w 0xc941c488cd03fe 0x19dc46287f10df2 0xe1018cc1113e 0x225c45589fb115d) (w 0x39cc615866f1cf6 0x2314001807d8cea 0x381470040038cee 0x19dc462800300fa)) (q (w 0x22aa001ccc1113e 0x1f9c33a8c2b1cfe 0x3a341c48e01137a 0x231446680031176) (w 0xe660889f0cee 0x1f20ffc203155d 0xc0ff89bd0fce 0x19dc4628cc1113e))) (q (q (w 0x7fe2e48cce8007 0x1f9c369807d1189 0xc1018aaf137a 0x1b244668cc1113e) (w 0x35c445540038006 0x179c031807b07e6 0x1d043e7881104c2 0x2abc51c876105d2)) (q (w 0x80c33b86cd119a 0x225c1a488330402 0x1f6660889f068e 0x13546388c910f25) (w 0x204442b8a2f03ce 0xb7c17483730ace 0x28e4559887515b2 0x2b0c4668af9072a))))) (q (q (q (q (w 0x80c03e85fd1156 0xd1c44b8cc1113e 0x1d9445b80031192 0x1ac203ec3491066) (w 0x2abc100c39515aa 0xa06660889f0406 0x189c14086311199 0x22dc03e88bb1be6)) (q (w 0x1984288407d8eca 0x1f433e42818d8a 0x23342b88b0880fb 0x330444f82031586) (w 0x1d9445b807d1166 0xe00188c91cd6 0x144203ec4b70b6d 0x128420f42038232))) (q (q (w 0x18c46d346ff8be2 0x1bce3798e4a8f27 0xbb45de48118256 0x20ce24c85c685db) (w 0x150a42bc39b077d 0xc045f4487588d6 0xcd408c8500912f 0xf4c6f3489f8ae2)) (q (w 0x22be0a08d309157 0xfc2459c06304c1 0x133c32e48b7807e 0x135c2e248bb8c3a) (w 0x18c21c48c583ee 0xe001889a9193 0x3a320cbc1971079 0xce461d483d8d92)))) (q (q (q (w 0x23363688c3e9137 0x384a4fdc47914cd 0xd1453e4a398d92 0x274e2a489d294cf) (w 0x20fa4a0c6811281 0x44052483f8da2 0xbfc53340a38146 0x143454b8a82814b)) (q (w 0x14cc2294a679792 0x42c6454a7d8a5a 0x155c7054a838006 0x2b560108d38952f) (w 0x982584cbf11b9d 0x2b425f4c22b00ce 0x1b442e14c178d96 0x30ae1a086788b87))) (q (q (w 0x293a61dc2290649 0x1aa261fc6830a9a 0x11f445b4c6b88fe 0x322e08f850298f7) (w 0x275c0b24c9187f2 0x330615e85e493af 0x1aa2667c6810cd5 0x1402698c61f06fe)) (q (w 0x8f413c4d39823e 0x5043dd4d71810e 0xfe42814da78296 0x380627085109b9f) (w 0x44a702c12f0649 0x44e00186dd0e16 0x5e2385c2970421 0x15cc4ba4e0b8282)))))) (q (q (q (q (q (w 0x15c444a4e138af2 0x20aa709ce13110e 0x1402735c80d0a7a 0x1702739c1330b02) (w 0xbec5c748339066 0xb5c1568e3e971f 0x77451d81bb037a 0x14402a850e85af)) (q (w 0x2f1e2078bc69477 0x38fe1d18133064d 0x140273dc57b0d5d 0x10122bec1250afa) (w 0x1b2c65547858f0a 0x3a0633284f69cff 0x16c2746c12502d1 0x2cca747c5b508d6))) (q (q (w 0xc5e84b338006 0x1b7600186dc97a3 0x1bb2370c0030dc1 0xc37346ed8006) (w 0x1bae00186ea8dcf 0x1d423a7c0030e9d 0xc3a547518006 0x1ba600186e88e97)) (q (w 0x4ea3a3c0030e8d 0xc673413b8006 0x29160018a4499cf 0xa0a684c0031a11) (w 0xc64942838006 0x33160018cc49927 0x336a007c003001d 0xc62b4cdb8006)))) (q (q (q (w 0xe0018df498af 0x37d616f84ad0cb9 0x9ea748c4af1489 0x2592749c087047a) (w 0x1b4c6154e958da6 0x34f61cd8d3c9857 0x21d43a9c7530f6d 0x21d628b85a88f6f)) (q (w 0xfec31686e70fb5 0x1f6e4d08ae50926 0x3122098c1310a01 0xb7c59c4c498b92) (w 0x255425b882a9673 0x3a6668c880a9d2f 0x195a69ec39b1a7a 0x1fca74dc2ab0542))) (q (q (w 0x25ec0108017003a 0x187426586529d3b 0x3a8637684529d3f 0xefc1e1838b1a11) (w 0x138c0a9850a9d47 0x7040e981c29d4b 0x74e23e8c6a8383 0xac615882af0385)) (q (w 0x303a4d1c2071345 0x5345c54c6b8676 0x3aa6210850e9d4f 0xfd427f4eab9afe) (w 0x1b8409b4ead8afe 0x3abe09289d6826f 0x17ca758c3391675 0x44a759c2410836))))) (q (q (q (q (w 0x15a45a1411381e6 0xaf43164eb58ade 0x3ae619d8c0a9d6f 0xc8c75dc713133d) (w 0xf547504ebd8726 0x174445b85d29d7f 0x116e306860908b6 0x3b0630686091aad)) (q (w 0x13d2761c055083d 0x374c18989ab0cd2 0x17c402f85ee9d8b 0x3b26306860b1d8f) (w 0x2c62545c41b1515 0x8a41904b198266 0x2dae1148b6a9d97 0x2582766c3d309d9))) (q (q (w 0x136c12c4ecf8cde 0xe8c1934ed193aa 0x53444789170452 0x98a769c119028e) (w 0x136c3354ed58452 0x3b5e17d860d0c1e 0x1e1276cc12b15c1 0x3b044b047858dda)) (q (w 0x263a76dc66f1d83 0x377474e4edd8cde 0x182430786a09dbf 0x174c70885d09dc3) (w 0x183430482891dc7 0x3b9e2b186a69dcb 0x25ec36c84d70ca5 0x1834304860b1bba)))) (q (q (q (w 0x3bae33689929dd3 0x3bb626b86530dae 0x3ba44c786090c16 0x3bbe146828905f2) (w 0x194c778c6c91dd5 0x15c45734ef389aa 0x183430585ee95cf 0x2afc11185f09deb)) (q (w 0x3bbc4bd860d0c16 0x245c4cb8ef507e6 0x25bc20d8528957f 0x1834146860b157e) (w 0xcec77245299dea 0x2b2444781eb02fa 0x18c03d884d029a 0x1fc43ba874504c6))) (q (q (w 0x103c4a885ff0cea 0x3ba44c788e505be 0x3bd4146828905f2 0x14a42f88223132e) (w 0x28620bec60b0c1a 0x14a6304860f14ba 0x14a41b48a3309fd 0x1b6c2b883f305be)) (q (w 0x25bc20f84d50ca6 0x182c4cb8ec902fa 0x3bbc4bd860908c2 0xa3414482f91dd2) (w 0x3bcc20f417d9dea 0x263c304846109f6 0x14a63058ec91dd2 0x264a519c1f102ed)))))))))) (q (q (q (q (w 0xf0c1c4883d06e6 0x534519886d0782 0x98c031807b109a 0x19d43f887750e8a) (w 0x25bc20789510bfe 0x3b24111824b0a52 0x263c77a817d0be2 0xb7c306860b1dd2)) (q (w 0xa3414482f911ca 0x14a63f6826482fb 0x183430482190ba5 0x29766bc87f08fdb) (w 0x5f455fc7ed11fd 0x35166a287f082fb 0x29126bcc4db1395 0x168c3624ec98722))) (q (q (w 0xe4c1ca888f132e 0x3ba6305860f0712 0xf3c22d84111ae5 0x2b9c4b784e309b6) (w 0x19dc33586d912f6 0x3b9433e803f0616 0x230c30785d10ba6 0xbe416f860d0c12)) (q (w 0x23fa461c28d0512 0x230c48b8ae7867a 0x352a461cabf0cfa 0x1ec6884d738dce) (w 0x3bce1148aae9ddf 0x291277ac7f10df2 0x3be61b68ef786e2 0x18243058eed12f5)))) (q (q (q (w 0x2afc146828905f2 0x263a144c8c3131e 0x4ea776c8c31db6 0x5ac11580f3005e) (w 0x3b54131826502d2 0x3b9277dc5fb00f6 0xcec47f4efd85f6 0x21347698efd0666)) (q (w 0x1dd456484fb1df6 0x24d416f87230e8a 0x254433a87f10df2 0x2afc47285fb1dda) (w 0x5f44c288c3131e 0x3b4c77989169da7 0x17ec33a87f10df2 0x2afc0be898511ca))) (q (w 0x2682769c8c3131e 0x26dc769896f0ae2 0x3bb44a886750fce 0x230c4c785fb0512) (w 0x2afc472817d130a 0x513 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,56826646987983072070380302455355416580),(2,1491011),(4,193528073035870),(5,122060489285782),(6,1585320401323089951),(7,25389877308237277976117252),(11,1053962173398220933),(14,1053962173398220935),(16,1053962173398220947),(17,657604719426961424),(26,515044718053547161499015979150),(29,8117414159882596360325),(62,1585320401322975249),(69,117111948648646),(81,900812294652559497),(82,99517144965267),(83,123709353992388),(84,118211795869897),(94,720660063086321797),(105,131401304367238),(107,1153045214363123867),(124,1153051260871901359),(127,34088887443478),(137,19948309149408545967489028),(138,103366241099929),(152,1540282755445940231),(155,163424406791147737239764647940),(156,27649843304),(157,212945636025492529259076435972),(190,15772475569),(198,175926021529617),(202,8634089654623218638983),(203,548888),(205,14295908557),(212,1153061709118496990),(215,391851652166107156),(217,118211594543254),(218,16980287689),(224,8228238752157246136460),(231,1062976519612530863),(232,226503422304287),(233,1153060606586691772),(234,62870636590030026458628232),(237,4503234731599910820776388678795406),(255,130857387614409),(256,170982581846071),(257,999917328870719511),(264,160531650748420),(272,810742502202318980),(280,10846928735012546469894),(281,10847144907794660253702),(282,10847144912193109417990),(293,819750800968704134),(294,1035927981531660455),(295,1035923583082487942),(296,1035927981531652230),(298,767607451451952784539962777622),(300,69521425950599287018160262),(320,77077802650529023699435670),(321,37480611392548597035008028),(324,129204495892607),(338,9445872477612233072813),(340,8117414164280978440349),(344,1067474069577007261),(352,170427993677839),(354,117111747322013),(356,128452426897000134244352014),(363,38884422116383384638206448489983058070),(371,175925887344657),(374,62870599741582824055120008),(387,837769598330101906),(388,1121523314164293729),(399,3800308532600855928854),(431,1017926228882333860),(433,314466089565865014876189204505),(434,1153061709319774415),(442,1585336894333083677),(445,9335106447525364908189),(463,1720444882952609823),(471,9408893424920318804130),(482,77380661366800326631866544),(485,887298196832829572),(486,896305396087570564),(487,950348591616016516),(488,124804368744580),(492,1459212463588810756),(493,1459212463857246212),(494,176478126571600),(504,954875284611965060),(513,12027664488512367419398),(514,12027736546106405347334),(515,12027736550504854511622),(526,1035945575865450695),(527,963883583378350214),(528,1035941177416278150),(529,1035945575865442438),(550,950367285595668612),(551,13909313446075121041416),(552,31435650392701960651415560),(553,15053020595190753755202),(555,923326993851793540),(557,15772319944),(558,932334193106534532),(561,986377388634980484),(562,119860593524899),(570,126034501605920164077404172),(604,262470492148165809933201719312),(608,71939277553794800009076881),(612,968373436022988947),(627,981902380739747986),(659,14295834771),(660,4464580466589988847624),(671,77078356106898277664047263),(702,1540281106178498585),(706,2555846082063747991168796903096350),(733,9482639885311252045960),(737,9408852909568585629841),(741,14765695123),(757,9298019301845659697308),(777,200119438647340),(778,200118431744044),(786,12027736547755672788998),(790,1648378493358686254),(791,1648386740299874350),(802,1144045712428351662),(829,140754199945369),(838,1144052860663316666),(842,9482765988851544113330),(859,1157563659545428159),(860,120960709206217),(871,17114800353),(874,9298167939327208341660),(878,1751936540138848260),(879,16711606425),(880,1769950938648330244),(881,9408965508355497320607),(882,2810153),(883,1787965337157812228),(884,1751958533056086060),(885,1823994134176776196),(886,1842008532686258180),(887,945855437886111891),(888,1878051627853185044),(889,572010484828921878),(890,1544791853705510950),(891,123708548612232),(892,3547447),(893,1860056471602651206),(895,69823804974946436332699782),(896,968389381894496391),(898,9445881514501254799550),(899,3481873),(900,3547409),(901,160531986292740),(902,3252501),(903,887303695062114436),(904,140204712517791),(905,2629943),(906,1153061707440578750),(907,572010485298987070),(910,3449113),(912,3514649),(913,3547417),(915,3350811),(916,29319587378408007435190284),(917,3547421),(918,3514655),(919,3547423),(922,3350821),(927,13023869716791220813832),(928,3481897),(930,3547433),(931,1769972931565568044),(932,14352044320389790793794),(933,1783483730447679532),(934,14499618272979467206722),(935,1819512527466643500),(936,1842030525603495980),(937,12876304794493026664514),(940,140754468438203),(941,163286000001062),(943,8117414157133750182035),(946,2040033),(947,13208337187766832390185),(948,129202415255684),(954,3547457),(955,3187015),(957,3318085),(959,210015244632119),(960,3252551),(961,3318087),(962,252563344724350999821138575364),(964,3449161),(965,3481929),(966,3514697),(968,14942340130748496445506),(969,140204444541154),(970,1148548761762881695),(971,80273342496875),(972,756685010740740136),(973,900800198816596040),(974,954843394345042004),(975,12433582936723997425730),(977,1121499673590669476),(978,14765711573),(980,7822131103828367581207),(981,122060220809351),(982,1724948482781536326),(984,833265998501306502),(986,1134987379439861884),(987,20605184100368234344513846969725632540),(988,436899746759016496),(989,1143994578694602878),(993,999917328669073543),(994,175925887311889),(995,963850593599782998),(997,3383655),(998,3449191),(999,3481959),(1004,7674606730971398152334),(1005,465527381693864558343302414946887023083524),(1006,819735405523927094),(1009,1035908187637710950),(1010,684627416702812184),(1012,3449209),(1013,968375087236669593),(1014,15772065961),(1017,1008886589873487968),(1018,98965845491844),(1020,3416445),(1021,828762948696744071),(1022,16980582584),(1024,572017632124321840),(1025,69824827285535),(1027,8523224525001905701000),(1032,572010484828921881),(1033,70730683699002957085638806),(1037,9445804952206936891567),(1038,38884340957047103400135936313234882695),(1049,1153045214430617760),(1054,140204712976574),(1055,1148557008301629602),(1067,175930383761439),(1071,7416419867933875028103),(1082,9371954918371362455710),(1088,711649014467035166),(1099,75564874335441879613825181),(1101,100617462030469),(1103,846808417636857872041712033879),(1105,139103322210492),(1106,123708548259973),(1107,227059285286982),(1108,1117012568181407864),(1109,15839584325),(1110,15503753380),(1111,1040449724912705683),(1113,10921089541962360733732),(1115,954875284611965093),(1117,1153060607928934576),(1119,7822338331541218173093),(1122,1153045214564393105),(1124,12101681162682389569604),(1126,140202833838287),(1131,7268841412844082880644),(1144,9150409303414520447096),(1155,17114833116),(1156,170430141227039),(1168,1441221703773904944),(1170,210560637919254),(1172,77380587498743843526090908),(1174,127006881923183),(1176,1135008273315209372),(1177,10920940888539705516040),(1179,140753462108365),(1180,9445872513899875238061),(1182,1116972980930379896),(1184,1148555906038276252),(1186,101167217844371),(1231,175925887426591),(1232,1540287703718486089),(1233,8634116660276118233255),(1234,194065480204296),(1235,3579091739243838603272),(1236,855785096552554646),(1237,887312493034512518),(1238,1720444883153903647),(1239,3468379737509561810952),(1240,3579060201952221798408),(1241,12618009843414641926169),(1242,1148536116574019782),(1243,3383639),(1244,12654934849062871531528),(1245,31133308234815862091358230),(1246,3383607),(1247,2547993),(1248,154485544902678),(1249,279253415144636436),(1250,923346238124040346),(1251,130857387319462),(1252,1261055728110739476),(1253,1139534415078768836),(1254,631420148985217471730276384918),(1255,1153061708313116883),(1256,140754468946140),(1257,140754468692181),(1258,122060220833927),(1259,423386195406536724),(1260,423386195406536712),(1261,188574767759422),(1262,16846127317),(1263,1153060608667254997),(1264,423386197889835039),(1265,1153061709319864540),(1266,1153061706366836926),(1267,3383679),(1268,689133764974657566),(1269,1540278906014588959),(1270,572008835561537558),(1271,8117553784115428581533),(1272,1040445877025054916),(1273,117112082866309),(1274,15906275452),(1275,130306355986516),(1276,16711590057),(1277,1153060607123661005),(1278,9445723850024745402408),(1279,14228553853),(1280,140204712886460),(1281,436900847076171798),(1282,572017632325910620),(1283,4685968444013859700798),(1284,833265447134494760),(1285,17114833145),(1286,8523224525002509721750),(1287,9408668240540568117398),(1288,3416405),(1289,2547999),(1290,16980394180),(1291,139103389262025),(1292,436900847076171846),(1293,1040455772025577641),(1294,1040455773166575782),(1295,3514721),(1296,2892097),(1297,1724931989905834064),(1298,1040449725517078678),(1299,423368603623178265),(1300,1139527817807634633),(1301,101715094208552),(1302,1153061709319864508),(1303,999917328266420359),(1304,210015244501047),(1305,707149264204210312),(1306,1148557008301686972),(1307,176475777458214),(1308,140204712566941),(1309,122060220211335),(1310,163281637924902),(1311,1153045214430568608),(1312,140754468700348),(1313,3579091736498750930966),(1314,262470492037476332793191841836),(1315,9408915966558156980386),(1316,7932928714643804070023),(1317,103366442524819),(1318,7933005284632488460420),(1319,9445872513898734067869),(1320,21476401200),(1321,716158662683574408),(1322,139102516822173),(1323,176473294159880),(1324,6198831174628346757150),(1325,101715093667880),(1326,207266465112102),(1327,1053947328648847525),(1328,8634116676220983099560),(1329,1153060606586618013),(1330,968389382095757447),(1331,532374065510010513126495125558),(1332,4685734330490177342700902465847428),(1333,1139511873076895901),(1334,7010591510958125162646),(1335,1135011021691650204),(1336,69824827228191),(1337,8117526769666369167529),(1338,38388006895683750290972710),(1339,725165861937872926),(1340,101166412488840),(1341,25300549692),(1342,123314344747336099095494722),(1343,16980582625),(1344,140754468847824),(1345,14942159953224739758086),(1346,9445872500154973159629),(1347,9445881507353287975065),(1348,8781690634853006409783),(1349,8523395679382683246727),(1350,1144045712428294318),(1351,16711590041),(1352,9408663734191356371094),(1353,1153060606787821737),(1354,1720444883154165815),(1355,1153060607928737949),(1356,20871364668),(1357,270242367599198216),(1358,62870636653085369849487502),(1359,14295908553),(1360,14295908485),(1361,136901613240344),(1362,11807051193453369606185),(1363,2693494877130267500566),(1364,210015244443679),(1365,140754199961781),(1366,1121512867863625752),(1367,170432825581606),(1368,27649359932),(1369,69823015346214),(1370,2629929),(1371,124259109773476),(1372,1017933926403367090),(1373,2072825),(1374,118211594076255),(1375,1925289),(1376,175930249445405),(1377,2089209),(1378,3449175),(1379,3137879),(1380,175930383663135),(1381,4462662491399397460933783316930568),(1382,31435650392705809278091272),(1383,31435650401713008532832264),(1384,1153061709319880926),(1385,176480139534374),(1386,8634058124478226407589),(1387,210560637919270),(1388,572008833883758630),(1389,180871340670984),(1390,9335106447525834768546),(1391,3449129),(1392,227052842434582),(1393,101167352160420),(1394,1540300898059345990),(1395,136904969756855),(1396,1139531116677685405),(1397,139103389196484),(1398,175930383720496),(1399,139103389196452),(1400,101167217918013),(1401,194072325898302),(1402,69825498578975),(1403,628940642055360348704992313486),(1404,4685909874125201203225),(1405,70728949673533180319359126),(1406,1126024165750956215),(1407,3514711),(1408,1585336894333091927),(1409,391851652166107144),(1410,115459204999272809710477406),(1411,1035937877538299975),(1412,1035937876733272169),(1413,1139534965237235890),(1414,116558434115608),(1415,15168282788),(1416,188570405363750),(1417,436900847075967036),(1418,140753461969069),(1419,572010485164728390),(1420,3210048754887929675807),(1421,1148555905367113890),(1422,16980394148),(1423,141303955751038),(1424,257515709381291302889053274120),(1425,572025875844087837),(1426,153941761531912),(1427,193528073035868),(1428,124258908332187),(1429,67102393593621030745907350),(1430,1261030437330010129),(1431,31433842382079911780335624),(1432,1017933926738911410),(1433,115457101723629450313711660),(1434,153941761531924),(1435,15167168549),(1436,130857722060849),(1437,846777897297813668),(1438,136901480063140),(1439,31435650392705809278074888),(1440,99135754459968184181399577),(1441,14610298737421724516418),(1442,8633927506343123763357),(1443,141303955308668),(1444,9445872497403442266269),(1445,75566055071195379098968221),(1446,9408830389920510238877),(1447,16711139452),(1448,62870636590033324993511560),(1449,7379454324941129851014),(1450,101167217918125),(1451,7674624745369370738828),(1452,227057674412070),(1453,14765695109),(1454,1153061708178972848),(1455,71333560125763489279221905),(1456,247718872306884616),(1457,103912372101158),(1458,18858098736),(1459,756683907134595081),(1460,139103388934308),(1461,93695551328666361425813529),(1462,2287643984011888607240),(1463,3394583752915957235732),(1464,16711606453),(1465,14508622639546173006970888),(1466,154487222747158),(1467,391851654179397652),(1468,1585320401457291293),(1469,1261038134985170951),(1470,2629913),(1471,1396163716931960863),(1472,1153061709319880894),(1473,6715326459403781218327),(1474,1261048029516038149),(1475,4685909895568966680646),(1476,1540340482491293783),(1477,122060220833942),(1478,8117414156583860052108),(1479,103366375415977),(1480,4685909891719534927894),(1481,8338883196601329025156),(1482,124259109470341),(1483,1071971073745354917),(1484,77380661434346623051677854),(1485,194072325898271),(1486,67103537305263849730130062),(1487,9371909852130196578344),(1488,1126024165952250003),(1489,1121527164602957950),(1490,7748434239113395355795),(1491,7859137221553789517971),(1492,116560447381558),(1493,139654889193557),(1494,1153060607123431581),(1495,123159530414176),(1496,14430150852),(1497,9187334333253817720985),(1498,4685720713594532995080),(1499,163279154610184),(1500,89464347903039054343880729),(1501,6715317451105014849557),(1502,62870636662092569238446216),(1503,197370860912702),(1504,16711950520),(1505,15503769766),(1506,1013428127752904902),(1507,1040455223679312073),(1508,118210789040275),(1509,9150553435095270719608),(1510,9445881521098324426911),(1511,896317493198864519),(1512,314470321470415540720478142508),(1513,130857387352239),(1514,122060489285767),(1515,6789217068524942598277),(1516,9445872500153832251552),(1517,1153045214564835488),(1518,139103322153170),(1519,1153045214095073440),(1520,8523224525002509770911),(1521,4464580488032411901977),(1522,1612398074985766950),(1523,207264250781718),(1524,89464348038143194538647559),(1525,210562785665046),(1526,846777897163235461),(1527,8117414171977224282269),(1528,1035937873579024425),(1529,138552693194873),(1530,16913170553),(1531,140754468946108),(1532,127008760733831),(1533,1022420481855627428),(1534,124806919266468),(1535,1153052361591693488),(1536,31133049917342388060471318),(1537,67102393539577835217404049),(1538,5030552625516973389041000359534712),(1539,76775423450518397562142870),(1540,42540468498593689517227840538143899782),(1541,101167217918085),(1542,1076461478293684399),(1543,828762948898250902),(1544,5132071146352543551689834926194838),(1545,1017928977191755954),(1546,631420148985217473379543826582),(1547,1148557009174143198),(1548,69824827088918),(1549,4686036005155297280085),(1550,15168282825),(1551,15973802182),(1552,117112082342021),(1553,1135007172124975158),(1554,9445881505702812680354),(1555,1135033560404377661),(1556,1135017067729715261),(1557,139104932520105),(1558,1148518522441425049),(1559,138004548583588),(1560,633902377769191254640641196191),(1561,1720444882482872351),(1562,16711606441),(1563,139650191056927),(1564,828761849185247365),(1565,1396172513025007638),(1566,98966516506685),(1567,1153060607526084765),(1568,7859263343234412232836),(1569,990909026882601092),(1570,900819991636017215),(1571,824257698124193924),(1572,130857387352233),(1573,1148544913740587177),(1574,193528878342238),(1575,120960574963781),(1576,3394583752915957219336),(1577,3579051193653321211912),(1578,1153061709319749822),(1579,14647012062339038109700),(1580,9445746397716004724893),(1581,13208364209916567019561),(1582,1720444883154198590),(1583,1139540462862303411),(1584,138003139313814),(1585,1261023840260128773),(1586,1585320401323122719),(1587,77078245219249011094184093),(1588,1072087508416986776079123554312),(1589,824258249356419222),(1590,12282405033),(1591,968371787091099795),(1592,968373436358566035),(1593,572010485097603134),(1594,1396149973036507155),(1595,238052790689814),(1596,1585336894333083733),(1597,995412079304810661),(1598,1585320401255964703),(1599,1261054626988498963),(1600,77078171589914098054824056),(1601,1153060607593251003),(1602,9150589481488032718968),(1603,74961333861926786544353400),(1604,572010484359102495),(1605,1540278906014343187),(1606,66527433293872),(1607,1144034165945630846),(1608,12618036865012607426579),(1609,119996218156275477900419097),(1610,1261048030589820950),(1611,4685909891719534927897),(1612,14130629332913430413334),(1613,69825297104944),(1614,968387732626989206),(1615,1116978477884440637),(1616,9150553421901131186296),(1617,210015244132399),(1618,1720444882952527919),(1619,9150431836806961201304),(1620,140204713033950),(1621,9445881522747390484639),(1622,1139542110049312935),(1623,9298127387684947132540),(1624,139103388999853),(1625,9150431836806961102885),(1626,1612345848115683335),(1627,12101951378659562012680),(1628,13209454081026391023695),(1629,18858582120),(1630,9298163434072474353694),(1631,1153061707843240112),(1632,13208337187765423038502),(1633,980480551227314684194674253890),(1634,168797668150216573936684183442075429158916),(1635,9445872497403912167588),(1636,210015244607582),(1637,210015244501051),(1638,1071986467176579217),(1639,1148557008368713906),(1640,1148544913740849353),(1641,120960709206212),(1642,99135754491495030974652441),(1643,1720568580225638479),(1644,175930384293947),(1645,25389877308238377689071620),(1646,108312969494662),(1647,1261048030589820948),(1648,175930249535519),(1649,99135754568056224505602065),(1650,89464347758918367367462917),(1651,63473212927221098099327446318045315116),(1652,1040449725718405270),(1653,66525352976425),(1654,140203236311206),(1655,7932955736241568268447),(1656,118207567093831),(1657,1860043827621445670),(1658,1396146123605008409),(1659,139102651064477),(1660,981901280825409620),(1661,1153061709319471277),(1662,631420148874509976893289373841),(1663,7637744768021773295756),(1664,579421832775745762476176982148),(1665,32947139699609123953328172),(1666,1837529677708247086),(1667,76471568700152851159310493),(1668,1819512527466668073),(1669,76473708490929757775700120),(1670,127008761110703),(1671,140204712566957),(1672,3837202016899514548232),(1673,1148548762098712766),(1674,194072325898295),(1675,77078356106898277798420642),(1676,29058646076),(1677,999917329072046230),(1678,69825297104956),(1679,227057674731575),(1680,176473294143496),(1681,1589840494832894014),(1682,9335169515514481582200),(1683,1139540462862303419),(1684,89464348038150891455676424),(1685,227053312335894),(1686,1261030437329993745),(1687,1117012568382709880),(1688,1153060607593193645),(1689,279245718563225617),(1690,633901773896631307477961785506),(1691,17114800312),(1692,1540282755445891091),(1693,170432825581590),(1694,69825498415135),(1695,2941239),(1696,77380661294709195140251807),(1697,5192928278685214825575074892079261),(1698,207262103035942),(1699,122408425186410819356295234),(1700,1265545583842869270),(1701,119688342092277903713206338),(1702,163281637965872),(1703,8228216247351033626654),(1704,176478126587996),(1705,1139528917520589001),(1706,1261048029516054545),(1707,129757540425929),(1708,9408965499558397796542),(1709,1585335794821480533),(1710,1585320401323008017),(1711,1585335794821480477),(1712,103366442524835),(1713,999917328869679127),(1714,1040449725516660871),(1715,176475777458198),(1716,118211795820677),(1717,968389382498754719),(1718,237501021913168),(1719,8523413684433464918150),(1720,6789226070776663449735),(1721,2576128492272046993798198600974340),(1722,114362699792517),(1723,31435871618512959398289416),(1724,1139534415213011140),(1725,1144052860663341242),(1726,999917328266616967),(1727,8523395679379461947524),(1728,633902377916819269116872614033),(1729,8117490733720645378193),(1730,1153061709319676109),(1731,7674633752569565028492),(1732,1153061709118038175),(1733,572017632325533727),(1734,7895918079571503816727),(1735,106397573658627413702680644),(1736,170427993546777),(1737,122060220809287),(1738,12101960372664677203976),(1739,10551960978765486694414),(1740,846779546632364201),(1741,1612345848116158543),(1742,12101960385859286540356),(1743,7674638256168252850309),(1744,1585320400517718047),(1745,7010591510958326538409),(1746,140202431144134),(1747,9371914347487110922366),(1748,3088737),(1749,213312571277356),(1750,1585320401457192977),(1751,9445746389468392456351),(1752,139104932864184),(1753,1035950524204638342),(1754,905324690909896837),(1755,6198822165229935296552),(1756,1139548160517742812),(1757,139103322153156),(1758,1035941177416278153),(1759,13758922916),(1760,8818579612809165349060),(1761,3800466180031243804745),(1762,1860043277261791305),(1763,63778253305456582278062212),(1764,1035950523265114246),(1765,828749752879423623),(1766,968384431474663519),(1767,1540287703248609302),(1768,995348850271772694),(1769,101165808427143),(1770,107764489035940),(1771,62870636653085369849487496),(1772,120960977641668),(1773,15168086189),(1774,1121527164602957921),(1775,1585320400987488287),(1776,15839584420),(1777,227055460081686),(1778,6789122479188201316485),(1779,15839584452),(1780,6752265023136403062824),(1781,118211795796118),(1782,14765695177),(1783,1153052362329686097),(1784,855785096552300583),(1785,136905171460193),(1786,140753326710833),(1787,120960574963913),(1788,227054990180374),(1789,1035925232349929606),(1790,968391031162069127),(1791,563003285842878486),(1792,999919528229519510),(1793,1540278906014588953),(1794,1396163716931960851),(1795,137454457340082),(1796,7563957791726800871560),(1797,968375085693083795),(1798,3579051193653321211926),(1799,124258304163973),(1800,887308094182588581),(1801,1144031963700273247),(1802,38387195238940657773371433),(1803,8707881120222623891621),(1804,1139547609687818408),(1805,188572083085343),(1806,3800421130838347161622),(1807,127006882062505),(1808,12987079838376353505309),(1809,1153061707239112879),(1810,1261055728110739464),(1811,436899747228540950),(1812,436899747228737567),(1813,120960574890117),(1814,626468995135826796303411855517),(1815,981897982155882520),(1816,9408979025751650582687),(1817,633902378470239620021729198242),(1818,139104999973084),(1819,1396163717401862169),(1820,1860034479021023257),(1821,103366241173637),(1822,14430150789),(1823,11437553330685045162015),(1824,633901773896631326170330546338),(1825,1071983720075485385),(1826,1148544913740783817),(1827,68009715161149554038136982),(1828,905324691513876630),(1829,1540300898059345942),(1830,1400671166997651487),(1831,9482765981703577469109),(1832,14430150857),(1833,120960574963845),(1834,9445881514501254660255),(1835,1153061706232479903),(1836,9335178530960543547549),(1837,1697904892972556313),(1838,227057674674207),(1839,176480139796511),(1840,16711491737),(1841,1153061709319610556),(1842,8191322758109539254407),(1843,31133418915280303409061913),(1844,1585336894333091871),(1845,9297861653862831333392),(1846,1116994424628510761),(1847,116010826244260),(1848,69824827088921),(1849,1540300897387995167),(1850,110514073116808),(1851,544992731194376212),(1852,3006791),(1853,1720444884026613847),(1854,139100570427561),(1855,9408979012007553851551),(1856,124809335447748),(1857,139103322169557),(1858,8301827550826086908040),(1859,1720444884026662999),(1860,16980435108),(1861,139103724544169),(1862,1261055726500126728),(1863,193520556818509),(1864,17614238560735380151456110419145769004),(1865,6789226074625289691271),(1866,1157562007659970644),(1867,9298059812248247607377),(1868,25703202876),(1869,130855843766437),(1870,1008926177124515936),(1871,1153060608801349833),(1872,262470492037476332790507159556),(1873,14906410421716219519017),(1874,122060220588179),(1875,999917329071923353),(1876,69521425950597087591841926),(1877,549710364806472495737670254724),(1878,1540300897388191817),(1879,423386195809214484),(1880,846777347407683748),(1881,1040455773166313607),(1882,119687567288493311217205314),(1883,1648378493358686257),(1884,824258249557745797),(1885,170978085101599),(1886,32989040074774),(1887,17614096571487847391846150224063021060),(1888,15772229716),(1889,963883583378350217),(1890,7859159753297432412313),(1891,130857387704455),(1892,2150158270771006118244577152786476),(1893,1396172513494884393),(1894,1531332181376016404),(1895,15772319865),(1896,8486502191235465855176),(1898,89464348038150891925479432),(1899,1058464124227739829),(1900,1860034478551121945),(1901,15772229753),(1902,16644923477),(1903,616566079173800146065191190732),(1904,140754468823260),(1905,1062973768954380456),(1906,15772057768),(1907,5132068671078403787905528015323292),(1908,129207045185591),(1909,16913358969),(1911,31434764813864688064708633),(1912,141304358854777),(1914,1697926885419704361),(1915,2535563670948496279326199804018734),(1916,309517049676330112222436499502)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2610326,get4 s2610326 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2610326 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1afa461c2df14a1 0x1fc43ba88c31de2 0x17ec305860f0cea 0x5f44c28abf11ca) (w 0x263a461c289132e 0xa244cb88c31586 0x230e1d88bcc8513 0x992528c125135d)) (q (w 0x36f40bb4bcd80f6 0x3b5c4b04dbd8a1a 0x19d2769c66f11fe 0x3bd433a4eed8fd2) (w 0x14c136824e9de3 0x93402f8dfc84db 0x17c3804ef3849e 0xcb461c88fe8e03))) (q (q (w 0x10845e4850d0ed2 0x3bcc380826b04a2 0x5f41448461051a 0x88c679426b89b6) (w 0x26141fc85f90512 0x9ac4b7813902fa 0x5f44c289510bf2 0x17c21041399db6)) (q (w 0x4e609c8ece84d7 0x2b9c09c867d131d 0x2afc1268139131e 0x4e60be8289051a) (w 0x5f630686090ba5 0x3a1a126ca991c6d 0xa262b8812b17d6 0x19f41a583491dc9)))) (q (q (q (w 0x11864db8dce865b 0x15c45c885e115b1 0xa2609583950512 0x116c66e8dcd14e9) (w 0x136c271888f12c2 0xa24114896f15f2 0xc2c48b88e50cd6 0x2134307833d068e)) (q (w 0x2aec4c9867d065a 0x265c3058ddd130a 0x182430685d11586 0x25ea0bec8ff02fa) (w 0x5f633b817d0db2 0x3a1c4028ac51341 0x35441e1432d8ae2 0x1da65bd86ea88b7))) (q (q (w 0x4ac492c9251461 0x35da573c39514eb 0x2ad41324b91872a 0x1642104bc98786) (w 0x2fae08e816480b3 0x263a3f6c7ed11c9 0x1aba61cc17d0cda 0x336a679c5750c52)) (q (w 0xfcc66a4d518062 0x373637487d49aef 0x2e9225dc79f0975 0x1e7e26f8303029e) (w 0x5f44c78edb12a1 0x3a1e0be8edc9c6f 0x12cc21c84710b6d 0x1340188d729db7))))) (q (q (q (q (w 0x12b466a84390b6a 0x5ac0798edb0cae 0x1c8c3c68a1f02d2 0x17fc33a87f10fde) (w 0x265c4bd8e3700f6 0x180c30586c90dae 0x213409c89350c12 0x30e44c9817d131e)) (q (w 0x1824305865511ca 0x1b843ab46038272 0x2136175807100d2 0x1ac2301cabf0c05) (w 0x122c27f4935871e 0x30e603786ea957f 0x1bb26b9c07b0871 0x3b8271bc11f0252))) (q (q (w 0x17420f4edd8aa2 0x3b4e769896e9dc3 0x19d2760ce871d81 0x14cc2db4be797ce) (w 0x4ac02483249dcb 0xe641c7874e9de7 0x1b5c76e8ece9df7 0x19b44c9817d131e)) (q (w 0x25ee4bd817d131e 0x5f44c785ff0fd9 0x195c004897a8fdb 0x15c409c86090c16) (w 0x25ec33a87ef143e 0x3b3e4cb817d131e 0x16da247c48f1489 0x196435084ad0a56)))) (q (q (q (w 0x1824305860f0d92 0x1fbc50f8ecf0272 0x25ec0be898f0cea 0x4e60be898f1dd6) (w 0x1792304c5391ab9 0x19d26aec2bf058e 0x5f44c78a7b94f6 0x264e53589929d9f)) (q (w 0x5f44c781391da5 0x25bc7748ece9da7 0x3b3e76989170272 0x88c11485f11309) (w 0x264a306c60d0c16 0x2de42d8886d0a6a 0x180c76b833b12c2 0x1834472486d92f6))) (q (q (w 0x4e44b7886d122e 0x1be419087ef143e 0x21b448b8ee90fe2 0x25bc47f87ef143e) (w 0x5f44c786750272 0x3b3c1b4811482fb 0x5f630188ff02fa 0x159c305860f0d89)) (q (w 0x2e2c4b0460b82fa 0x159c09c896f1d0e 0x182c4cb460d82fa 0xa3444783b50af2) (w 0x5340be897b0522 0x4e44b7860d028e 0x1fb447f41398c06 0x4e609c8ec112a2)))))) (q (q (q (q (q (w 0x39fa0bec36f1df5 0x1004281428d8b2e 0x2d22148ce370dda 0x1aba301c6d70aae) (w 0x13fa305c4ff0926 0x1b44361460d8c4a 0x99415b82348c1f 0x1b5c54b423584c2)) (q (w 0x98438582628c4b 0xa7e14f82648fdb 0x10fa436c5e1064d 0x34241dd488f89a6) (w 0x22604487b491cb 0x29aa47fc6170cb9 0xfd475049178676 0x245c48e495187ae))) (q (q (w 0x4e4608496190e6 0x25ee12485f292df 0x9924c2c02919c9 0x246a4c7c029005e) (w 0x214a4c9c8510676 0x304030496192c2 0x29ae1a986b2932f 0x28fa54bc631183d)) (q (w 0x185c2ec4a3f83e6 0xe341cb874a9693 0x30461b583be871b 0xeea672c69f0bad) (w 0x241c481419f833e 0xfec4a84e7f920a 0xd5c523495187aa 0x8141538c2515a2)))) (q (q (q (w 0x4e43408bf71692 0x28fe2ab8a3e948f 0xcba743c1ed10a9 0x17c2760c209040e) (w 0x3b4e2e48ecf8c62 0x3b5e1fd806b0869 0x1ed276ec6d711f1 0x305409f8ee98292)) (q (w 0x2b8c6058b55040a 0x246c4ce899305f6 0x3bae09c890310a2 0xc8a77ec65f0ba1) (w 0x3b4c47d412f825e 0x68c1df4eff920a 0x23ec4fa8de68347 0xa4e09c82929e03))) (q (q (w 0x204a40ec1391039 0x4e457d48138272 0xdee09c837a95f7 0x297a5a2c1391689) (w 0x4e41d74a5f8272 0x2b7609c8adc875f 0x301a618c1391861 0x4e460a4c078272)) (q (w 0x273609c89cc982b 0x7200bc139002d 0x4e4010401d8272 0x345e09c8d168043) (w 0x34d229fc1390a7d 0x4e46a14d358272 0x360609c8d809a87 0x652680c1391a01))))) (q (q (q (q (w 0x4e472041958272 0x38ce09c8e329c83 0x33f2530c13914c1 0x4e47164cfd8272) (w 0xb5e09c82d69c5b 0x268a56ac13915a9 0x3b4c45e41398272 0x1ed245ec207119e)) (q (w 0x37c413049a3827a 0x3c0e00b87f49be3 0xc4a782c1550669 0x3c1e48882fb0676) (w 0x1ed2784c3910e9d 0xfcc2814f0b8042 0x375610c8dd49e1b 0x3c0e010801d1e05))) (q (q (w 0x3c3e10482050629 0x1762788c11902f1 0x1e62789c2150c36 0x30c278ac0170042) (w 0xecc7114f179b12 0xa4a78ccadd1c47 0x76c0f04f1b8766 0x1020edc143019e)) (q (w 0x747854f1d8156 0xdcc42c4f0b802e 0x3c8631c8adc9e3f 0x1f72523c6c9148d) (w 0x1f72791c01f002a 0x6240c382930166 0x2ce79181c3037a 0x29de53b8e8710cd)))) (q (q (q (w 0x20360f281eb1019 0x203442a81f1101d 0x296652c8858901b 0x3a1e3648f191401) (w 0x368a791c36914f5 0x31c0724da3875e 0x19603281689e4b 0x3c9e17782f30525)) (q (w 0x2ce450837b0165 0x6f405781890525 0xa4a794c37b0386 0x2b721d3c3ad074e) (w 0x3a7c351865d059e 0x196274fc61d0996 0xde456e8f270c72 0x187435086a308f2))) (q (q (w 0x245c4684f2b8d02 0x20ea796c8d310b2 0x61c16b4bbb9776 0x3ba6774891a85af) (w 0x1952797c3031419 0x3c52798c63105e6 0xbec5064f15803a 0xdec5f782929e67)) (q (w 0x28343338a1a97df 0x4bc15f82329e6b 0x122c22942bf9c0a 0x16d463c8e8f1c6e) (w 0x3cde1e48571021e 0xb5a782c23d1e09 0xf5c75f42d7827a 0x53c0aa87f29d7f))))))) (q (q (q (q (q (q (w 0x41c08786ec9e73 0x29b40a787e49e77 0x2d5456e83a71e0a 0x20d4428889b171e) (w 0xb5a782c83105f6 0x84c1d342d7803e 0x90413c4eb19d62 0x3ac656e8eb09e7b)) (q (w 0x2ce11d82410165 0x2cae1d38b2b0525 0x26e61fc89b909fd 0x3bf64e886171df9) (w 0x5e2534ca691e69 0x24f279fc14503da 0x17ca7a0c155029e 0x43442746ff8dfe))) (q (q (w 0x4344294f4390de 0x3cdc27f4f4590e6 0x3cde57f8a1f0a02 0x20c27a3c8f11829) (w 0x276a7a4c855021a 0x9ea4edc5010712 0xa545224f4b9d86 0x85610a8b689e9b)) (q (w 0x31b44808c2b1205 0x24f2615c66f0ce2 0x17c27a7c13d0286 0x2c6c6334f518c6a) (w 0x1bd47014c678526 0x3d5639189c89ea7 0x3d5e36b84d70b8d 0x19627acc5951151)))) (q (q (q (w 0x2b7434f82ef0c76 0x3d762ce88a89eb7 0xc62307c5970c1d 0x188c1494f5f8702) (w 0x3d8e16681e09ec3 0xfc27b2cb690525 0x200c4484f6788fa 0x36645fd8f649ed3)) (q (w 0x9e413e82cb15ba 0x3d9610c809b1b33 0xfcc3e48b27087d 0x26627b5c72307a6) (w 0x39f633786711cfa 0x1ed27b6c13d0fb9 0xc627b7c093010e 0x189c2f84f71968a))) (q (q (w 0x29e46cc4f738d62 0x19f473e4a798432 0xbf410982929b33 0x25fa73ec3130632) (w 0xfcc7014f758ce2 0x3de633889029eef 0x1ff44804f7b9b32 0x36666cc8f7b0cde)) (q (w 0x5a27bdc5f5130d 0x180c7a14b6596ca 0x2722301c2190cde 0x4ac19187630e42) (w 0x2664301884f1393 0x38c2301c66f12fa 0x266c4488e318d02 0x180c1c483950726))))) (q (q (q (q (w 0x180e337897d1332 0x1bcc4cd8a391e85 0x270c7bec84f0256 0x213c4cc86030256) (w 0x190c36249c38cde 0x2d3445485a50c87 0x319c18b8f7f8cd2 0xe0435386230c42)) (q (w 0x231c295853710de 0x3df27c0c6810432 0x109c6b64f7d8cde 0x5945bb8b6f0e46) (w 0x1bcc4cd8f811efa 0x109e337884f0256 0x3dfa6b6c52b120d 0x2da42e98c670d32))) (q (q (w 0xc5c3338c5515de 0x1a044638f430702 0x2ddc7b58b6e95df 0x280c2b38aef02ca) (w 0x224421389531ada 0x266c4e183890726 0x19c44cc86030de6 0x2464427812b0432)) (q (w 0x36645158c2b068e 0x2db2213c2530cde 0x26dc7bb460380c6 0x19c453f89029387) (w 0x19bc213890111f2 0x19dc3638f7895df 0x2bbc09586f3120a 0x94c6cc8a2b1072)))) (q (q (q (w 0x109c4808c2b11da 0x350461844278cde 0x1186230871895df 0x36725b4c4c31eb5) (w 0x21c1e84b6f895a 0x29453c8b1d0126 0x18f460b4b778432 0x18e41778bfe982f)) (q (w 0x18641ef85d897ff 0x16242c988a89857 0x2ffc56e8bf69a83 0x16947ae4bff8d02) (w 0x367628b85629b33 0x1a1414981391ea1 0x3c9c7a54f5d8cbe 0x3cd418089c70942))) (q (q (w 0x30624e3c23f141a 0x50c4d14a0d8232 0x86c1f385d89347 0x3cd62bf8ebe9833) (w 0x17927a5c1431ed9 0x2f3c1e64bbf977e 0x3db616582509ed7 0x1ed2192c2230649)) (q (w 0x27827bbc14f02aa 0x3df62b989e18726 0x22a26e6cdcd0c29 0x1b9c1c64f7f8986) (w 0x3e061d68336871b 0xefa7c1c4cf0b8d 0x386c4f54d219a42 0x31662cb8c5893d7)))))) (q (q (q (q (q (w 0x9d20ddc18b0375 0x3a8270dc205040e 0x24b21ffc40107fe 0x111c4a9440187e6) (w 0x18c1f984ad0856 0x1efc0b58ae50b6a 0x1e845088723136e 0x155445447a18f4e)) (q (w 0x126c45447a78a8e 0x36bc2a388a8925b 0x3e164a98bd90b82 0x2f664be8bd912a5) (w 0x36be6d7858b1151 0x2e02784c38b1e11 0x3e127c3c63f0766 0x3e164be884f03da))) (q (q (w 0x38d47c4c65f1639 0x3e145ec8dae9f17 0x25f442781ed12a6 0x36be2c08eae97b3) (w 0x199c1808f510525 0x2b527c2c3a7066e 0x3bf434184c3099e 0x3e3671a8f8b1252)) (q (w 0x5927c7c4b7086d 0x12a457b4f91824a 0x31527c9c641094a 0x3e5634086bf094a) (w 0x30c275fc3c71d7d 0x31541d98add19f6 0x3e5e31985f498ab 0x22a27ccc0cd0525)))) (q (q (q (w 0x4cc4484f9b8a2e 0xf9c10f85d49f3b 0x3e8602d85f29f3f 0x174410f81d307e1) (w 0x10942e486170ba6 0x3e9631386549f47 0x3e9e102820b1639 0x9ec04d816d138d)) (q (w 0x22420b6ce1b047e 0x134c47f427b824a 0x17f47d1898691ff 0x3e5e2058f969c37) (w 0x3c9c1ac8357065d 0x3cc630f8f3086b3 0x195a575c3df15d5 0x15343524fa385de))) (q (q (w 0x18cc14988a90d0a 0x298e53188c70c6a 0x3ea63188633191d 0x1a146868f610d51) (w 0xa4a7d5c6a50cbe 0xbc45de4fad8756 0x191c31a8e2c977b 0x38b432f8d0c9f5f)) (q (w 0x18cc7214fb18d4e 0x3ece16586549c87 0x225c1494fb59ea2 0x3ede25f8f02912f) (w 0x3eca7dcc63b0ca5 0x22cc0ba4fb385aa 0x16047268e3e9167 0x18dc7cd86c09c9b))))) (q (q (q (q (w 0x187c30e8e33075e 0x1a044638a2d0d4a 0xa842e94f9b8d92 0x2aec48042a19dc6) (w 0x1a0c2a686a69f77 0x3efe16586569f7b 0x3c6a200c2230801 0xfe470a4f1b8756)) (q (w 0x189c11185f49f83 0x2b9435a83f3155e 0x28d27e1c9b713ce 0x34341494a358aae) (w 0x3f1e32f86851f8b 0x140c27f81291e69 0x74c45b495192a2 0x2fdc32f85d10ba6))) (q (q (w 0x78279ac6170da6 0xe9c4094fc9874e 0x122415a8a449027 0x3d863428f609f97) (w 0x1a9c31183a7112d 0x1b96372825c912f 0x1aa27e6c06702d1 0x3d861bd86a51ec2)) (q (w 0x3e021c2c3570709 0x38e438c4fcf848a 0x3f4e2ab8f609fa3 0x121a31fc63f17a5) (w 0xf7c2af84cd0162 0x14942734fd58c42 0x2bf41b381018202 0x1ac13145258602)))) (q (q (q (w 0x2bf6040893c80d7 0x9b2387c03d0e1d 0x1664700426d8596 0x3ae617d8eb89c03) (w 0x3d2a799c3391e65 0xcfc6b84f4b828a 0xd9636583649ae3 0x3a4a45dc6d71175)) (q (w 0x1b5c51f4e93867e 0x23fe36b88fe947f 0x3b5229fc5a30a7d 0x65c09b4ed58bf6) (w 0x44e0cb8112826f 0x1e12780c68f1e01 0x2d1463347858792 0x3cae3648f2a98cf))) (q (q (w 0x2dda7b2c3451ec9 0x358473e4fd7868a 0x2bee7878afa9ac3 0x76a533c31b14cd) (w 0xce478241db8032 0x3c1631e8f929cfb 0x301a1ffc3c907fd 0x8b46604f939e1e)) (q (w 0x2c163318b049983 0x2da2003c007057d 0x8fc05942bf8dae 0x2cce6648b328167) (w 0x13ca5b4c3811495 0xe042ae83130cd2 0x76e22f81da9fb3 0x225a713c1251c4d)))))))) (q (q (q (q (q (q (q (w 0x3e1c56e489786f6 0xf4c1f9843e9fb7 0x2b8657087189fbb 0x34d25cccc551731) (w 0xd2469b43ab8756 0x2c661c98b1898ab 0x2b724e4c3951391 0x125c2f74fdf840e)) (q (w 0x2ece17d8bb29fc3 0x197c34282150525 0xfc42ec4897912e 0x28142ee8b169fc7) (w 0x3f9e03b816a9fcb 0x3d627f4c663066d 0x12847704f598b16 0x312470f89c71dc3))) (q (q (w 0xe9c2928292938f 0x3f3c6588add1f8e 0x2c5a624c2fb0b92 0x3efa7eec4ed1fba) (w 0xe9c1498fe905aa 0x1a9c32f86851962 0x3ef46978fdd0a56 0x3eec55d88c70702)) (q (w 0x34b44144fbf8c2e 0x3f743e484d50e46 0x3efc43785371c42 0x22442b889190f42) (w 0x261a3d0cabb1b5e 0x26dc4d08fbf9892 0x254c03d816b0e32 0x231c27484fb0f42)))) (q (q (q (w 0x22442b889191f76 0x275c08c8abb1b5e 0x266c4be8571109e 0xe244d447a19576) (w 0x1ef408c89e70d66 0x21bc29b8e211406 0x15c47dd833b122e 0x3eea7eecabb1336)) (q (w 0x3f743d088e718da 0x1e8655d891912fa 0x2fdc149865f1961 0x194c1678add0eb2) (w 0x231c26988ff0c2e 0x1e8436b8fbb1576 0x213c66f88e69fbb 0x268408c8fbe9fd3))) (q (q (w 0x231c27484fb0a02 0x32444a884349f7f 0x254603d83f90bfa 0x378410f8f411891) (w 0x3efc2bd8951130e 0x1c7c44889b70f16 0x239c7f48daf0e32 0x24ec4c684e909f6)) (q (w 0x24644cd8fbb118e 0x213c30b8fdd12a6 0xafc3d3478b9576 0x231c10c8b8f1f16) (w 0xc4410e896e857f 0x2b72188c2fb17ee 0x23c4188895198d6 0xafc3c5833b1d72))))) (q (q (q (q (w 0x24647dd88c70dae 0x2caa15fc7a11576 0x266a3c5c3a71806 0x2aec15f884f15ce) (w 0x213c4e4899a8f43 0x18b2595cabb057e 0x3f544544c039cf2 0x261c0c68f971052)) (q (w 0x202c11182290eea 0xe047de8a3115b2 0x3eec7b288e7072a 0x185c15f8b2b118e) (w 0x36be55d899b0ae2 0x36bc4378d151c41 0xafc55d899b0ae2 0x1b5c5ec8f689a2b))) (q (q (w 0x10944cd8d1512fa 0xafc55d8b2b02c2 0x298c6928fae97b3 0xe042fa8cb11e0a) (w 0xfcc4c3886f0b92 0x13fc4d08e21101a 0x2b1450f88e7031a 0x20241118fd70eea)) (q (w 0x28c456c880b100a 0x200c37988910232 0xe5418d8fbb118e 0x1e845ec8953057e) (w 0x2aec4cd897d0ae2 0x194c31a8adc8f43 0x87c1f884cf03a6 0x1b5c2e48de10ba2)))) (q (q (q (w 0x34fc2f341d38c2e 0x17f4531c2290642 0x74c473898707f2 0x231c2748b2b1fae) (w 0x266c15f83951f76 0x1e8455d8bd912a6 0x3e6c7908e32857f 0x1e8668786c9118e)) (q (w 0x343c595cd991e2d 0x1a0446386c91d3e 0x1e847be891897b3 0x345655d8fbb057e) (w 0x254c5ec89e11121 0x3eec15f87a11232 0x14ac76649e19576 0x1d744838a471422))) (q (q (w 0x6a44c3822916fe 0x2f6444889e10ace 0x1e8448c86c90d02 0x2aec4a98fbb057e) (w 0x291e2cb8e868ebb 0x261a5eccbd912a5 0x231c2fe8e1b1fb6 0x3e1c1d5883c9a7f)) (q (w 0x26826ccc6c90d02 0x261c1fc82290dea 0x231c2748d3f1b32 0xafc3d089190d92) (w 0x261a37acabb1f76 0x34544dd897d03a6 0x13a437a88910266 0xafc3d08919118e)))))) (q (q (q (q (q (w 0x1bd62128abb1f76 0x2c644488f1917ed 0x6a44c383f90452 0x231c3ae86f50ace) (w 0x1e8448c86c90d02 0x1bd655d8fbb057e 0x2aec7dd8bd9057d 0x15cc5ff897c8ebb)) (q (w 0x254c4f0875d1122 0x3eec15f86c9118e 0x1d7655d86f511ce 0x343c36486811655) (w 0x2dda4ddc8c71e56 0x2244757884f1412 0xafc37a88e71376 0x27aa4f0cabb1f76))) (q (q (w 0x159c0d4898707f2 0x1d744dd889113c2 0x1e8448c86f511ce 0x1a047dd8abb0d92) (w 0x129c3d342bf857e 0x7dc4628f5701da 0xb7c17488290132 0x2aca37ac4d30dae)) (q (w 0x1d45b2475d8452 0xb9453582829377 0x27861e083bf05c2 0x1bac1118d0904b9) (w 0x4640b18129066e 0x16d431484b884bb 0x1c8c3de86af165a 0x1ecc4db852d0a66)))) (q (q (q (w 0x9742b885011406 0x13ec2128c49130e 0x41c08788c709d2 0x22441c783890e86) (w 0xe5448c82fb0736 0x3cdc3b9880913c2 0x24043478571021a 0x9764c6893b057e)) (q (w 0x16c471b84af14f9 0x1c8c3de81690b6a 0x1ec7df87b3136e 0x87c7a0825d12a6) (w 0xe541cd89191122 0xe04653820d13c2 0x3cdc48087731012 0x213c7a1810f021a))) (q (q (w 0x24ec4c682bf0d1e 0x239212ec57111ce 0x4dc375839b073e 0x280c3ba89e7009a) (w 0xda43e487bd162e 0x4440848e210a6e 0x245c17d886f0626 0x263415f831b0676)) (q (w 0x4260b085711276 0x88c57282df0dc9 0x3c147cb84050cae 0x1f4c45487770912) (w 0x176c2e4860115d6 0x4de69784250c2e 0x38542ee8ad70d69 0x46409b89870452))))) (q (q (q (q (w 0x15c41ca89ed026a 0x2464401889103ca 0x2b6209bc6171f7a 0x2bac4548f970446) (w 0x3ef41ca85710b92 0x1d6c130452d8c2e 0x4dc29689870452 0xe04089802f0052)) (q (w 0x4d40b082bf033a 0x24642b8839513da 0x34241e0402f8212 0x2c4c3ba813786d6) (w 0x388429b86eb0f92 0x70a088c5710222 0x17441f8855f0902 0x254c7e089870b92))) (q (q (w 0xe042748617005e 0x200c448886f03ca 0x3cc0888113004a 0x4d40b0898d1276) (w 0x24641ca89ed057e 0x9747dd81090ae2 0x2aec473897d1336 0x5a40318442805f)) (q (w 0x446505802e8213 0x190a089c6c71731 0x3b4a12ec5a50766 0x1b0a1d9c83d05a2) (w 0x19542b182cd0a2e 0x28e44e886171d3e 0x1a045fb8add0c72 0x1c44448452d8d92)))) (q (q (q (w 0x14b44a983f91632 0x2b741d989870452 0x1b243d08bf71232 0x1806463868109d2) (w 0xbec75c8b551e8d 0x239a321c8c70676 0xbc7dd81110c02 0x8a41fc8f52805f)) (q (w 0x18061148c008223 0x2bda372ca7f005d 0x3d645ed47779ec6 0x3d623d0c5550f4e) (w 0x1e842e385c1099e 0x67c0e447a183da 0x1d8c4de872d0ed6 0x254c47386f51212))) (q (q (w 0x67e1d181330b02 0x3d640688f4103c1 0x39c444881e9074e 0x188418988a9069a) (w 0x1aa4331899b043e 0x293c61f8a35198e 0x3f4c48082850702 0xafc4278f430aae)) (q (w 0x34637288c7005e 0x34437287a1005d 0x196416686c28393 0x2b742c984c30c6e) (w 0x231c4838a2d0f4e 0x2b74188434d8c2e 0x194c478833b059e 0x23fc45284d31232))))))) (q (q (q (q (q (q (w 0x185c4638953033e 0xd344cd862510de 0x1e9c2618658833f 0x25bc1dd8e3505be) (w 0x2d5418988f106d2 0x231c19d82fb1d72 0x8a472643118c2e 0x178c31383111232)) (q (w 0x1ecc3d787750f9e 0x261c2fe83f91342 0xe6c0cf842503a6 0x13a41a6899b0b02) (w 0x239c463802f057e 0x1b940e4889101a2 0xbe01786d71f76 0xba068ce390ed5))) (q (q (w 0x2b746b0402f884e 0x726320841e833f 0xafe46f85fb12ed 0xc4668783af1079) (w 0xd3647585fb1315 0x2b9452e84010d69 0x1f9c4f389b70ae2 0x10ec23b83f08803)) (q (w 0x2b7431c8652884f 0x1b242968bf709a6 0xba21dc6170d02 0xe54200402f8cde) (w 0x155e33383308a5b 0x18862e48e171bc1 0x1b2441e8f31075d 0x1b941058c4a8dcb)))) (q (q (q (w 0xcdc1c486b48dcb 0x17cc2fa86670c4e 0x2b9428083f30232 0x1bd62b889b713ce) (w 0x1b24769826716b9 0x271a133c6171bc2 0x1cb619f88d714d2 0x21f23d0c1550f75)) (q (w 0xa4a3d7c8a11b32 0x233a3d9cadd1906 0x1f3e103820b1d9e 0x15c4216842f170d) (w 0x2b9421485b4885b 0x1c6439189b70f92 0x1f4e2b8842d02d6 0x275a472c9e71665))) (q (q (w 0x137c5d249d7823e 0x18363c1860c93d7 0x183630681290a01 0x27b60aa814f0fe9) (w 0x228a504c5c9142d 0x3c5250bc6170c42 0x239a51ac5490ab2 0x2aec4274a4f9576)) (q (w 0x29a626f8a5494bb 0x5aa535c5711609 0x1ec2ff8b059976 0x1a0449c89e29633) (w 0x23d41f188f29273 0x10ac57249e39e02 0x176c58c89e29657 0x187c3534b5d805e))))) (q (q (q (q (w 0xcca5b2c81306f6 0x3eea5bbc209040e 0x29ac5b24b5d96ba 0x2d765ae88d096cb) (w 0x2e1e33a85ff13c5 0x26025aecb5d1071 0x23425ccc6d70d92 0x2ddc4094ba5970e)) (q (w 0x165406481e096ef 0x151c2aa8cf897b3 0x30062e48ab697ff 0x22a261fc5711405) (w 0x2242624c5490ab2 0x8fc08c81251f0a 0x8541f981af118e 0x2d7461a85c91c3e))) (q (q (w 0x312e1668292835f 0x2462641c4af0005 0x2a4a0d7c1af1576 0x32ee11f8f8509a6) (w 0x21ca663ce5f10ad 0x14ac2ae88671602 0x34fe37a87bc9a2b 0x12b45498fc713a1)) (q (w 0x34fc58085b50a56 0x227447c89050ae2 0x278a372c6e5047e 0x34fe01786750fa6) (w 0x241469f86f50fcd 0x8fc2ed86c911f2 0x172410d8b949a7f 0x6bc69f86e49ac3)))) (q (q (q (w 0xf3450d41af96ba 0x135c40b46e587a2 0x3e144798a931fce 0x1b5c44e823f1976) (w 0x4647c24a1b966a 0x286c38c89b70a06 0x172470f821507e6 0x387a50dc89d047e)) (q (w 0x3e4438c89b71e1a 0x2d7450d887b024a 0x6c407241af835e 0xdac1b7874e9437) (w 0x20e40d788ec9527 0x27241338904835f 0x3d543f849c9835e 0x176c01789c9174a))) (q (q (w 0x4ac6f149c9835e 0x282c4824b358ae2 0x23e40b28719166a 0x6bc095890114fe) (w 0x2a5442941af9392 0x6be0d788389393 0x20145628b891785 0x202c37c8aaf0446)) (q (w 0x197c7b94a0b952a 0x128400e841e96bb 0x4e41f485f30be2 0x1984342868309ee) (w 0x199427941398b92 0x2e262ae8f611a1a 0x15443308df70271 0x7401083ca8273)))))) (q (q (q (q (q (w 0x32ee1f783e908ca 0x13fa37ac23f0de9 0xfec4d74d3f8792 0x7242f943fb80d2) (w 0xdec32386a68393 0x19843328f510be2 0x2ca6f1ca551b5f 0x36b46d7881903ce)) (q (w 0x1574450890b14aa 0x31741cc87da8167 0x1f6e25780031cf6 0x1f6a5b2c11916c9) (w 0x15447c647db8ae2 0xbc47a8551142e 0xbc44e88f51712 0x14ac4944a1791da))) (q (q (w 0x1ef42da8b01095a 0x1a82494c5710dea 0x14ac5bb8a6b0c3e 0x287c2808b010232) (w 0x1f9c3f789b713ce 0x176c494834f174a 0x39c443d88ed005e 0x285c47c85711202)) (q (w 0xbc44e88f51712 0x4a47e6492991da 0xfee09483fa942f 0xdd44f184af198a) (w 0x1ef42da8b011d1e 0x42c2b8802f0d1e 0x2a0c14a8efa94d7 0x46409481a316ee)))) (q (q (q (w 0x1dd450f85011602 0xd3c5d287f10fde 0xbc53589b70dea 0x23bc47e81af0bb6) (w 0x2404738887b11da 0x68e4948edd0ae2 0x6be2ae823f1bc5 0x227c1228b651c95)) (q (w 0x26dc4f389e10712 0x2e943f887e70eea 0x15740d7834f11a2 0x3b742b881a310b6) (w 0x1a3c738887b1252 0x227447e88f50bb6 0x68e48088ed005e 0x2d2a0d7c7bd0011))) (q (q (w 0x1bd62ae868309ba 0x1f9a44fc12b1c95 0x4e471a49299c72 0x2bfc44f88f90aa2) (w 0xc8c2e482150ec6 0xbc47a812b09f6 0x24a45d24139872a 0xbc48083950272)) (q (w 0x4e655d81a30bb6 0x2e0a0d1cc4f0869 0x3a042e849298256 0x29ae2ac8f0293c3) (w 0x3624720859d0b4a 0x2274364883d0352 0x19945754b658d02 0xbc5b288f496ef))))) (q (q (q (q (w 0x23d25b2c139120a 0x2414017889d107e 0x14ac713483f8272 0xda412688ec9707) (w 0x227449c86a51c66 0xe2431886c90d02 0x2e0c09c8905107a 0x2d9443d883f11f2)) (q (w 0x9362a48a6a8273 0x3ca2098c1310dcd 0xdd4661483f83ce 0x20e249cce8f0b6a) (w 0x26f47e14a6b8272 0x381a5b2c3950ae2 0x4fc7974b8389ba 0x3040734b89867e))) (q (q (w 0x11dc24d801c989f 0x7400b86e49987 0x20cc4e984cf08ca 0x2e2436b85510b8e) (w 0x3eac1ac816c8dcb 0x154411f833f0dca 0xf2c4e5416d8dae 0x5c0108465079e)) (q (w 0x20cc4e984cf003a 0xd6636b85510b8e 0x2342372c7511a09 0x29c447682e902da) (w 0x205c44e84fb1006 0xd640f6887b03ee 0x5b648288f914d6 0x1882419c5491bb1)))) (q (q (q (w 0x131c32c49cb8c2e 0x4ac5964b89905a 0x36be4de89089a0b 0x378e414807712a5) (w 0x126430f82a30cb1 0x3d607a8a269c2b 0xed614282870769 0x10da513c65f17ed)) (q (w 0x1a0c65d4adb95b6 0x387270bc9d11dfa 0x129432c4e1b87f2 0x38cc70a8ad09c3b) (w 0x16240d44e158c6e 0x388603d8e8c9c3f 0x388a389c7131d95 0x131c4124e4d8b4a))) (q (q (w 0xb7c17486591cbf 0x15242ac8e9c9cf3 0x3c9c07c82929d3f 0x185c32f8685042a) (w 0x3d4a757ce1701f3 0x13742794ecd8452 0x273c2794ecf8aa2 0x3b762c985bd0936)) (q (w 0x190412384190bed 0x38e438c8e8c8bef 0x3c3623283ce9dfb 0x3c5e1c98fd11f21) (w 0x3bf260bc593182d 0x270c2fa4efd872a 0x2db40b482230e32 0x34c43d949c38256))))))))) (q (q (q (q (q (q (q (q (w 0x18cc31a8bff0f67 0x16045284d319162 0x4462fe811094a3 0x3eb278cc61d19f1) (w 0x3a1a790ce571c9a 0x268446c4e878b3a 0x3cae3c88d089e53 0x3cbe14282f10069)) (q (w 0x13ec4758b9f1a3d 0x2a4c7514d1f8fce 0x3cc629d85b69d47 0xb841e04f378966) (w 0x3a8e75183911e8f 0x24ca7aac10b1c6d 0xe3c608493380f2 0x3d5e06480349823))) (q (q (w 0xeaa7aacf551a59 0xeae3408e571c9a 0xeac78a8a351d0d 0x23ac46888791b0a) (w 0x35745494e879132 0x12e4174818d191a 0x1f2c3f887750f22 0x300c2024d5d8fce)) (q (w 0x2b942f082c30926 0xe5409a86b50642 0xb9a09ac5711c96 0x101625c8a4506de) (w 0x36bc0e8449399ae 0x26dc4f3813483a3 0x95c56c4c03937a 0x326c60187e70cea)))) (q (q (q (w 0x124a7b0c571072a 0x287c2da8e8f06ea 0x332c3f887ef0eea 0x3d1a249c57113ce) (w 0xab401a4ccb8732 0xba45c44f4781d6 0x18ec2ff8c8d05be 0x13dc1f18cbb12ae)) (q (w 0x27f448288cf0f66 0x198448386170d1e 0x29041b489d10d06 0x287c004865893fb) (w 0x19d464687ef05be 0x247da8b088013 0x13dc1f18cbb0c76 0x185c44c88d10f66))) (q (q (w 0x274434186610cbe 0x27f42b88a4106d2 0x1abc31380089713 0x2633a87e713ce) (w 0x185c4e588fb0bf6 0x27f42b88a4106d2 0x15c40044b899712 0x1ecc3198fb48013)) (q (w 0x32ec0048fa71612 0x27f45c484f707c6 0x197c330868306d2 0x2630b89d11482) (w 0x344698daf0f79 0x23ac7438a351c2a 0xf124fec52b1132 0x323453d82df0712))))) (q (q (q (q (w 0x272c31b88fb0bf6 0xda430b89051e06 0x841e885d0878b 0x185c65d801d002e) (w 0x18dc4678adc9713 0x2c9c32c4e878c76 0x32343f782df143e 0x17d41a64b278cea)) (q (w 0xb34165849713ca 0x3e9c32a865315ba 0xf145c48e87164e 0x15642a4852b0c2e) (w 0xf1600489fd06d2 0x287c2db84ad0ca5 0x255a4f2c6750fde 0x17fc1a68fb31f2e))) (q (q (w 0x874149863b13ca 0x233c6478905062e 0x1d64516866311d6 0x14ac30b83c517ee) (w 0xf1600485590a92 0xb7c4f38fa50d5d 0x15c42d8845b0f7a 0x2c224f2c52b06d2)) (q (w 0x17441f983e30bde 0x189c3f48675162e 0x15c42d88a050f82 0x27945fb865f13fb) (w 0x185c004852b078a 0xeac0e888888013 0x22e470a891106d2 0x241c5168e9f11f2)))) (q (q (q (w 0xa4a0e8c0090c2e 0x39e41e143ab85e2 0x17fc33a87f10eea 0xf8c65d894b0c76) (w 0x1a0c47c8add09ee 0x22e430b89d10cc2 0xf161b4800911be 0x17fc32984bf1295)) (q (w 0x18ec73c8c8d13cb 0xf1474f88f915ba 0x237c45c861706d2 0x18cc4f243c58012) (w 0xcda4f2c8df057e 0xe241ca89111e72 0x97c44482230782 0x1d144f38e791552))) (q (q (w 0x1fc43f3863b0eea 0x87c10e86750526 0x279447c8317041a 0x1d6452086631d3e) (w 0x7444c083c517ee 0x185c00488b911be 0x841e88ce48013 0x152400e80171976)) (q (w 0x3240ef41d18ab2 0x27962ff8a7a878b 0x3a3c1ba8cd70f21 0x1f9c3f789e7143e) (w 0x29ec33a82e51df6 0x301a593c571191a 0xf02603c33b028a 0xa0becc8d02fa)))))) (q (q (q (q (q (w 0xf02001cb2b18c6 0xc2498399194a 0xdd474785b519ae 0x13ec36488eb173e) (w 0x1c8c3ba88e311aa 0x1f9c4f389b70fe2 0x69a595c7ef143e 0x1c8c085816b004e)) (q (w 0x4b409840278e56 0x1d4c2a1412d8a02 0x392c7aa84b88263 0x16d466b800308a6) (w 0x69e2b883751d1e 0x318a2a1c06f1c6d 0x279c66b475380de 0x1fbc50f87e718c7))) (q (q (w 0x3326664899499cb 0x73a725c0c71e5d 0xdd46734e7985e2 0x1dd44f38a1f1996) (w 0x1f9c3f78ce506de 0x15c433a8b270fe2 0x279c38e81a6964f 0x10143b5876f136e)) (q (w 0xba464d838f0732 0x15c41ba85b50972 0x18b471b87e0834f 0x332c3a986af0a02) (w 0x1dd439189b713ce 0x15c40d387c90f7a 0x1eb20d3cb270bf6 0x15c42da8cd70916)))) (q (q (q (w 0x26dc4f3860a880b 0x10162b884050f7a 0x26844c782e51665 0x1d142028b190fb6) (w 0x287c2da89e70fe2 0x15c4280811f0fde 0x182e33a87e7136e 0x1eb61b782e50785)) (q (w 0x1fa433a85fb1666 0x1ef43e0877513ce 0x112c2b88e8f0f92 0x1abc31386568897) (w 0xa8630b85c90542 0x41403382910f09 0x38dc281816502d2 0x1c8c3a987e7136e))) (q (q (w 0x1e1622982918fe2 0x13e23edc6dd0ef1 0x255c43983e30aba 0x18be113862e931f) (w 0xe6c5388eb70d69 0x279c4db88eb1e52 0x33961068de094e3 0x3714039898b046a)) (q (w 0x4b40008a71164e 0x1e445a187390fbe 0x12bc4838cc90c2e 0x346ef852b0a62) (w 0x1fc43a285731b5e 0x65c3f389e7136e 0x1fbc50f8f3702c2 0x301c15040018cea))))) (q (q (q (q (w 0x21e446989a111c2 0x26dc44c8d1f11d6 0x3ea2096c7e713ce 0x188474d86a70d06) (w 0x17446038e1107d2 0x22544c585c91bc2 0x3a8c6e288cf123a 0x185c3c8812d164e)) (q (w 0x12b425789071992 0x1dd42d885b50a62 0x65c3f389e70fe2 0x1fbc50f8f3702c2) (w 0x301c73f412d8cea 0x233c3c88ea3123a 0x241c5cf8e13132a 0x4b42b8856f0ad2))) (q (q (w 0x1fc43ba84fb0d1e 0x287c79b8161032e 0x29ea096c6750fde 0x5140f08389026e) (w 0x3240f58ea3123a 0x2654647882d0f22 0x15a43648b9f1c26 0x12dc25785670ae2)) (q (w 0x15242ac85b70b62 0x3cdc000812d0a56 0x1dd42d5800909f6 0x19d43f78a1f0fe2) (w 0x16c2000c161032e 0x255a096c5690a62 0x3a3c59381378d92 0x253c33a87ef143e)))) (q (q (q (w 0xa842b881368543 0x16ac004800111b2 0x37b2000c161032e 0x1fbc50f85b10a56) (w 0x16ac3648008826f 0x60da800094e3 0x347e4758a311e59 0x7c40e180af1f61)) (q (w 0x233c416898b1396 0x2aa448e896110e6 0x185c0b089e71b5e 0x262c73c883e8387) (w 0x21cc4678895105a 0xa7c64649618c2e 0x70c4b08b3305ca 0x13fc4d0842b1a3e))) (q (q (w 0x1fc43a284b7095e 0x1f9c4f38001136e 0x16d425685b10a56 0x70e33a87ef143e) (w 0x300c485891711e5 0x1f9c0e1898f10c2 0x70e53880010cea 0x367c07680810f75)) (q (w 0x20b441f82f1018e 0x79446784ad096e 0xfe42638960853f 0x323c03c8431105a) (w 0x4c42338edb08e2 0x157416b829f0b6e 0x21cc4ca81e50dea 0x15cc5cf8e1312ae))))))) (q (q (q (q (q (q (w 0x159c2b8856f0ad2 0x13ec3478a710386 0x1fbc50f878d005e 0x40b081970cea) (w 0x15c4364898e8387 0x40e18425026e 0x633a85ab0012 0xa8209bcb2b106d)) (q (w 0x2c9c42987531906 0x1c8c3648cc9026e 0x16d409689e70fe2 0x34fc3f78a1f1d1e) (w 0x70e33a87e7136e 0x17244c58cb91ab9 0x4dc66485d1164e 0x10941f186c90c2e))) (q (q (w 0x16d47478d3f0386 0x1f2c4db85ab0012 0x4b400087e713ce 0x70e33a87ef143e) (w 0x1d4c2298e3702d1 0x214c4ca8f3700f6 0x1b2409b89571286 0x287c09687f10e46)) (q (w 0xa7e2b785710fde 0x422150c56f0f09 0x179a084c3f309fa 0x1f8408485e30c5e) (w 0x14ec2db84ad0522 0x17442e4898b0542 0x4dc4a18853132a 0x1fc439186c90c2e)))) (q (q (q (w 0x287c09687e70f96 0x10942b785710fde 0xa7c1f18675053e 0x42d580090386) (w 0x9242fa41098cea 0x26843cc88e1026f 0xcda0e1c8d916b6 0x110c33385c904da)) (q (w 0x70c1f185d10cae 0x189c08c83f3174e 0x39ec28084ff0712 0x1edc43c88d318ba) (w 0x23ac2028e71113e 0x20dc42c86c90c2e 0x24017868f11c6 0x26dc69f89e70b56))) (q (q (w 0x4c20e1c4ad0a56 0x16d4017868f157e 0x34fc3f78a1f1d1e 0x1f9c4f38cc9136e) (w 0x4dc3f2426d8cea 0x2d6c42486271076 0x268473d8a3114d2 0x26dc4208853105e)) (q (w 0x17dc1e5413793ce 0x17245348b5b1976 0x21cc44a84f9107e 0x182c416898b117a) (w 0x3a3c2da84b71342 0x287c2d8852b1a7e 0x26dc4f38cc90fde 0x3962148c6750fce))))) (q (q (q (q (w 0xa7e1c08a550cc2 0x15f4148886111e6 0x144c30b852b026e 0x16c413684ff07e6) (w 0x1f9c4db87ef143e 0xf8c4f041378cea 0x1b2430b813704db 0x1fbc50f85b10a56)) (q (w 0x16ac00481c30cea 0x1f9c74781090002 0x1fbc50f85b50b62 0x1b245cf41378cea) (w 0x4dc2d5800909f6 0x13f465b84f88387 0x1c8c4ab807b02d2 0x19d43f7878d0fe2))) (q (q (w 0x1574136857110a6 0x15c4364861710e6 0x408481370386 0x1e6a000c5ab0012) (w 0x235c4a84109811a 0x296c46982fb0626 0x4de43c880311a2 0x2f8431a8a8911a5)) (q (w 0x1884187830d15ba 0x185c2e48de106d2 0x3cbc74d82928387 0x32ec06484c70c66) (w 0x70c35386850d06 0x17441f48de103d6 0x204a0e1c6170b92 0x2d944698f4b14b6)))) (q (q (q (w 0x1f043f48ba51962 0xa462e4802f0f7a 0x14ac25b81c31029 0x4dc14885b10b6a) (w 0x2c242e485d107de 0x47d384250bf2 0x2436488eb0c2e 0x6d446c41378b56)) (q (w 0xcec7c94137826e 0x23cc48583ef11ae 0x255c2e48f610ba2 0x3e9c0da85ff1612) (w 0x185c2d580090d92 0x3cb209bc001026e 0x347a0e1c19d1006 0x16d421484ff158e))) (q (q (w 0x23640e188790522 0x243648fa711d6 0xfbc2ed819d0b56 0x37b458485c90ba2) (w 0x430b81370aba 0x1f9c14a88e48387 0x242c48b8b871dc6 0x185c01784051ec2)) (q (w 0x37b458485c90bb6 0x70c2ff898f0aba 0x16ac00486c90002 0x331209bc137033a) (w 0x27f40e1c5310a76 0x42c2e489d90252 0x10943e9842d1612 0xa4620288e311aa)))))) (q (q (q (q (q (w 0x23846fb852b1fc9 0xf8c2e886650b92 0x2164475829111b2 0x4dc000868f106e) (w 0x185c2d580090d92 0x112c20281a68523 0x21844a78957034f 0x69a150c91f1082)) (q (w 0x24bc42488691306 0xf8c2e885c9069a 0xa442ff85fb0542 0x2436481370002) (w 0x29aa0d3c6170b56 0x15741368b09053e 0x4dc0008617034e 0x17246ab8956826f))) (q (q (w 0x185c5cf834d0bfe 0x409b85710d92 0x62d5800909f6 0x191209bc3a50d69) (w 0x25c3ec82ed0192 0xbdc296865703d6 0x241c43d8817120a 0x36bc33a86171fae)) (q (w 0x16c425684b70a56 0x287c3f380010b6a 0x23ea0d3c6750fde 0x94c52d88ed138e) (w 0x1f9c4db84fb1342 0x3e9c7eb84250cea 0x11220d3c1a70002 0x255a148c3e30136)))) (q (q (q (w 0x14ac1488907026a 0x42da85b1095a 0x279c4db87f10df2 0x19d43f78a1f0fce) (w 0x31b44794135834e 0x4d425682911216 0x69c3f78a1f0b6a 0x1b9a09ac0010cea)) (q (w 0x37d464641a78092 0x2fdc29583690b6e 0x185c34089070d92 0xa866d48674853f) (w 0x3f5c482829f853e 0x4d609a85710002 0x3ad42da842b0a09 0x14c466242d79e6e))) (q (q (w 0x16c474785050916 0x12d479842ed8b6a 0xb5c03f82ed1d6a 0x41437386e10dfa) (w 0xe04539407f8052 0x279c14f89c885af 0xbb609a86750fce 0x26dc6488a7312ad)) (q (w 0x1d342338fa8869b 0x262c00387370bea 0x380c11183f3069a 0x241400783811c0a) (w 0x159c2b785690dea 0x1fc2808d1510e6 0x265444a8ef30052 0x4ac0b2889f02d2))))) (q (q (q (q (w 0x26dc6d78a1f05da 0x1f9c3f786f90e46 0x1414f86750fe2 0x16ac017868f0636) (w 0x2b72003c00104a6 0xbec19c837f1b46 0x441a8b8f00ff 0xbb600381351076)) (q (w 0xf8c03189b91081 0x8645a48a7907a6 0x20ec00088390672 0x276a1a6c135000e) (w 0x3ccc11f832f0232 0x419c834d1092 0x214c003883b05f6 0xbb609a883905da))) (q (q (w 0x15cc73e81351071 0x20ec000868f05da 0x3f62176c007026a 0x35b42d8434d8672) (w 0x19d43f78a1f074b 0x1e44652817c885b 0x1fc43ba812d0926 0x1f9c4db8d3f13ce)) (q (w 0x19d43f78a1f1d1e 0x3e8c44b417d880a 0x189c44e868f13ea 0x5f442d87b71cf6) (w 0x16c429585b5095a 0xbc4f3840511da 0x3714738887b0d1e 0x34fc3f78a1f1d1e)))) (q (q (q (w 0x241433a87e7136e 0x1c000842d1992 0xbb433a87e713ce 0x4d609a8a6b11f6) (w 0x241443d86c91955 0x15c42b3800711da 0x217209ac1350ae6 0x37140be890b05ae)) (q (w 0x16c42958007123a 0x279c66487ef143e 0x4d414f86750fce 0x3f7c19a42d78002) (w 0xda453d838914da 0xb5c216cb8f0672 0x4d40008be70232 0x29ec1c48ec085af))) (q (q (w 0x1fe19c836900fe 0x53c3d0444b971e 0x247444d842d08e3 0xb5c2b8829f1c26) (w 0x4d4003800109f6 0x140409287ae85af 0xbb433a87e7136e 0xb5c0038913026a)) (q (w 0x4b4001817c885b 0x26dc3f88723080a 0x287c74785b50fce 0x1f7a001c6750fde) (w 0xb1c31684250c1a 0x2eb462e8e7b0166 0x1a3c001885d0f6e 0x245409a8001005e)))))))) (q (q (q (q (q (q (w 0x21f420282d71226 0x1f9c4f389b71ce2 0x287c74785b10b6a 0x10b448e86750fde) (w 0x2472059c2ed000e 0x244c2b981350f5e 0x1c059857105ae 0x1fe03f8a00800f)) (q (w 0x3ccc43480031315 0x1fc6648be70232 0x16c429587e713ce 0xbb433a87ef143e) (w 0x4d4003834d05ae 0x11c479940038002 0x15c42258e131316 0x13ec003889b0006))) (q (q (w 0xe16b81350002 0x19d479988a70fcd 0xc1e48005125e 0xe000813505ae) (w 0xda42db8df50785 0x185c4838bf70a56 0x1fc43ba86c90d02 0xa42003c7ef143e)) (q (w 0x39fc47985491f6e 0x17e435580010d1e 0x20e43648d850006 0x413388fa80ff) (w 0x6bc148407f80fe 0x241447985711806 0xc2fc800111da 0x2b92059c07f1072)))) (q (q (q (w 0x20142da8ac50852 0x278c5b28a310f7a 0x23b448288fb0ae2 0x2cc03f8003005e) (w 0x3c0c1c28f9480ff 0xf8c2ae85491e26 0x36144798e7f17ee 0x1a3c35586810d92)) (q (w 0x2ce00185f90002 0x2cc47682891209 0x58409c88fb00fe 0xf8c5a4407f80fe) (w 0x3f5c10c88410167 0x4d600185f90002 0x3d6c31b849915a1 0x3e9c4838bf703a2))) (q (q (w 0x4e636486810432 0xa244ab417d8002 0x410c8b4907c6 0x5f409a80030bf2) (w 0x864059413580fe 0x42fc81351216 0x1f9a09ac07f0006 0x3f5c42441af9b5e)) (q (w 0x4d403f80011d16 0x5f4379898a83a3 0x5f60008e8b0256 0x7440be8e8b1225) (w 0x1fe03f8001026a 0x108c00e8b771451 0xa444198445092e 0x29aa04dc3e30136))))) (q (q (q (q (w 0x3a2c7d385d10e5a 0x4d630b85c91ac2 0x5f64c585f912ad 0x74647d85f911e5) (w 0x99e42485f91081 0xf42001c1d10005 0x152470a8021003a 0x1b244838a2d1b0a)) (q (w 0x9a419b42918c2e 0xe9c4f686670aae 0x241441c8e7110f6 0x3c4c5a485d10522) (w 0xc1f1809b1832 0x3e9c30b807f09f6 0x8dc13a40038002 0x2e3c1bc8add1e4e))) (q (q (w 0x3e9c00183390432 0x13ec09a807f0002 0x2ada000c07f0002 0x2e62001c2050416) (w 0x29ea03fc9111de2 0xafc03f409b872a 0x44bb800911be 0x4d61fc8b4080ff)) (q (w 0x1fc2a889dd1b71 0x447c407f8c2e 0x1b2445c8c0684d3 0x3a82163c0010012) (w 0x373c2bd81290ea6 0x13e468a8ead1342 0x335421a846907a6 0xb1c423807b1922)))) (q (q (q (w 0x39743c68a1f1112 0x1f9c3f78723136e 0x252c33a83f90fe2 0x1b2446f89791256) (w 0x9a400080091732 0xcec1f18e4e858f 0x9b630b826c85af 0x2a0c375811f02c9)) (q (w 0xf0c1c78d0905db 0x1fc4391877514f6 0x834059434d8cea 0x19d43f8874517d2) (w 0xe163758a928167 0x332c1a682ed1525 0x2cc1368d150ea6 0x1fbc3ba8723143e))) (q (q (w 0xb5c42386750fe2 0x1b245cc8269058e 0x25dc00488df057e 0x1fc000892b12f2) (w 0x154430b89de80ff 0x1fe03f80b38dae 0xf6c136ce370ef9 0x2a4a15fc75302d2)) (q (w 0x13745a642c79506 0x112402a843e85af 0x90c0aa833685db 0x396c43686b0869b) (w 0x1fc437c812b072a 0x67a1e4c7e713ce 0xce444d8f3914da 0x132c00b419f9172)))))) (q (q (q (q (q (w 0xeb47584405897e 0x10d20cfc8b9033e 0x3abc71a44238062 0x36ea214cfa70aa2) (w 0x3b74216cecf1976 0x17a2225c5510d96 0xc763e58df9063a 0x23e2214c6d70851)) (q (w 0x403f88471fae 0x23e2238c07f0852 0x244209cc0010272 0x39c41e48889033e) (w 0x19d447c81391302 0x86447c41398002 0x17e44a583e31692 0x2e1209cc0010272))) (q (q (w 0x1cdc39c86e11506 0x11c42148138833f 0x10a403f413980fe 0x1fe000813912ee) (w 0x17bc2f8805f083d 0x1a6c0e78adc8273 0xf261ca8e38839f 0x11c65418b850dd5)) (q (w 0x392249c5cf062d 0x73c06384ad1192 0x277435341cf95ba 0xba441281eb039e) (w 0x73e46f88b905be 0x1ce11280730709 0x73c12f8265077a 0x8341e9870f1dae)))) (q (q (q (w 0x174c2e88889025e 0x185c73983951962 0x24ac03f85c91732 0x1dd4134800912f2) (w 0x26dc3f887450df2 0x19d43f7878d0fce 0x67400088df0bfe 0xf3a0e7c0011296)) (q (w 0x19ac5d08c0f0292 0xbec19d869715ba 0x17244888f071d72 0x91c3f942259172) (w 0x2fbc10f8b5d0ebe 0x174c72c888914ee 0x185c73983951962 0x89445c85c91732))) (q (q (w 0x4433838100fe 0x1f9c4f389b7039e 0x89446f85ff0cea 0x1fc004894b04d2) (w 0x1cc13241cf8002 0x1ce2ff892104be 0xb7c1748e5f0cad 0x4bc1e98ed700e6)) (q (w 0x37841ca85d1041a 0x24ac2e48b990c66 0x1d1437c877512f2 0x19d43f7878d0fe2) (w 0x3a7c34c88670bfe 0x1fc11281cf0aba 0x252c46f82690012 0x389442340738002))))) (q (q (q (q (w 0x2b74659412f8002 0x4a40cf8fcf046a 0x2c640b481050232 0x1d1439185db0ce6) (w 0x1ec2ff86750fe2 0x173c27c419f85f6 0x15741c08d0b1cb2 0x1a54330819f10ce)) (q (w 0x2224097891105f6 0x1cc423807b1d1a 0x24ac03f85c90ce6 0x1c8c13480091172) (w 0x237c2ff86750fe2 0x9a2004c0011296 0x2603f80091d16 0x5b2039c3ef0bad))) (q (q (w 0x603f80010896 0x172430b8fb31ea1 0x403f8add0dae 0x87c03940018012) (w 0x154400088a280e7 0x2ac2000cfa70012 0x2004c3950792 0x2912000c07f1412)) (q (w 0xe54469407f871e 0x2fe4621412f91d6 0x5b627986650072 0x26420cfc66f12bd) (w 0xbec60541cf8cda 0x54c0ad879711fa 0x2fea112c96d122a 0x305410e866b06fe)))) (q (q (q (w 0x23f434084db05f6 0x19b4337899112be 0x245411289951182 0x34dc4c6422592da) (w 0x1e5a112c995044a 0x8d600e80170042 0x2632134c33d11f9 0x24541128269039e)) (q (w 0x167c2cc8016870b 0x1b246c28d170522 0x23f426d82fb199e 0x2634460866f12be) (w 0xe1448a822504d2 0x2632112c96d132a 0x136c28442698cda 0x5344d488fc8523))) (q (q (w 0x238c724894e870b 0x181c2f285fb0bf2 0xbec47e444b829a 0x112c11184fd8666) (w 0x390c00b444b829a 0x172457584e10f2e 0x17fc4a78a25115e 0x9244718675029a)) (w 0x112c4c184fd047e 0x1ac440287e90f9a 0x53430383850712 0x23f839e))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139102516093015),(1,14295834787),(2,1491011),(3,207275056668769),(4,572004985458843673),(5,122060489285782),(6,1585320401323089951),(7,25389877308237277976117252),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,657604719426961424),(19,15975150599754777567237),(23,16979255381),(26,515044718053547161499015979150),(29,8117414159882596360325),(44,1035941177416278159),(50,1261021641035620359),(53,89464347903039054343880711),(57,1062973771169046661),(62,1585320401322975249),(63,2576128490155799620174094440710188),(68,76169742915970285777748092),(69,117111948648646),(77,572023680109346871),(81,900812294652559497),(82,99517144965267),(83,123709353992388),(84,118211795869897),(89,16980386005),(94,720660063086321797),(104,1445703313302937625),(105,131401304367238),(107,1153045214363123867),(122,3468235600881009205267),(124,9445872514447617368226),(127,34088887443478),(128,117661972979867),(132,60451936342023283242221640),(136,3800421132487614603289),(137,631425893781113015585283154082),(138,103366241099929),(150,1585320401255981085),(151,1144014372185038888),(152,2515281262251981731506388558430236),(154,812120101642940573180854870041),(155,14093884489946221633567),(156,8781690634858846077128),(157,212945636025492529259076435972),(182,8523386671083044487305),(190,9371981927318366920809),(198,175926021529617),(202,1013428127148482695),(203,548888),(205,14295908557),(207,14228070507),(209,812155164550547053439955288072),(211,14647012053542475210756),(212,1153061709118496990),(215,207263780757535),(217,118211594543254),(218,16980287689),(221,8117553768722198667404),(224,8228238752157246136460),(225,168797668231353639991157475904853425307652),(228,591805162583386717836503466118),(231,16912425067),(232,1035937877538578537),(233,76473081499813826927173794),(234,62870636590030026458628232),(237,67103020661321796974485639),(255,130857387614409),(256,170982581846071),(257,999917328870719511),(264,160531650748420),(266,139103388934313),(272,810742502202318980),(274,69276413902902),(280,10846928735012546469894),(281,10847144907794660253702),(282,119860593524843),(287,64986552030348296227594347),(293,819750800968704134),(294,1139532216055480500),(295,1035923583082487942),(296,1035927981531652230),(298,767607451451952784539962777622),(300,69521425950599287018160262),(302,1148555357825917087),(307,8486403077402872586264),(308,16644022379),(309,1035941177416278183),(310,11990775497364351410180),(317,9150296695277598482455),(320,77077802650529023699435670),(321,37480611392548597035008028),(324,4685936918815998140441),(326,1148557008301383839),(328,122060220833990),(329,102266259734690),(335,1148557001321414753),(336,23690420328),(338,9445872477612233072813),(340,8117414164280978440349),(344,1067474069577007261),(351,46524744630104471983424636947305537544),(352,170427993677839),(354,117111747322013),(355,262463237855234218180017823750),(356,128452426897000134244352014),(363,9408830389920711565469),(371,175925887344657),(374,114362699776135),(387,837769598330101906),(388,1121523314164293729),(392,9408979015303471472802),(398,1022571721747150195295640870967),(399,3800308532600855928854),(402,170435509936150),(406,4685968447312595968073),(422,7010587004609718640775),(428,139103322153120),(431,1017926228882333860),(433,314466089565865014876189204505),(434,140204712927439),(442,1585336894333083677),(445,1139514621251829917),(454,262463237929012188374643032068),(463,1720444882952609823),(466,1585407273546293342),(467,860288145685758111),(469,837766849014022289),(471,1148522920622260386),(473,140204712976559),(474,105015575683230),(482,67103020796430335752749201),(484,1860056470931300377),(485,887298196832829572),(486,896305396087570564),(487,950348591616016516),(488,124804368744580),(492,1459212463588810756),(493,1459212463857246212),(494,176478126571600),(504,954875284611965060),(509,423386198627786759),(511,262474421489161483201370275844),(512,113949781466451338357882935),(513,12027664488512367419398),(514,119860794826885),(515,12027736550504854511622),(526,1035945575865450695),(527,963883583378350214),(528,1035941177416278150),(529,99135754459968181027012613),(531,954878033323925636),(532,139103322153129),(534,139103322153166),(541,9408979004859318968482),(550,950367285595668612),(551,13909313446075121041416),(552,31435650392701960651415560),(553,15053020595190753755202),(555,923326993851793540),(557,436900847075950640),(558,932334193106534532),(560,1265568125979009046),(561,986377388634980484),(562,119860593524899),(568,1002816059322052934992117514246),(570,126034501605920164077404172),(583,2251609936497483573855380341899308),(585,1067461426200092850),(604,262470492148165809933201719312),(605,262472305868950137102397882384),(608,71939277553794800009076881),(612,968373436022988947),(627,981902380739747986),(658,619038331847659695132846284983),(659,14295834771),(660,4464580466589988847624),(671,9408979006507244077215),(673,123615875086324775648419849),(702,1540281106178498585),(706,2555846082063747991168796903096350),(733,9482639885311252045960),(737,9408852909568585629841),(741,14765695123),(757,9298019301845659697308),(763,1040455772629491847),(768,31133049917342388060495894),(769,5054687129612434219030),(772,1585335794821341201),(775,1148548761964232863),(777,200119438647340),(778,200118431744044),(786,139103321890973),(799,140203236188335),(801,9408956470916921106552),(802,1144045712428351662),(829,140754199945369),(838,1144052860663316666),(842,9482765988851544113330),(859,1157563659545428159),(860,120960709206217),(871,17114800353),(874,9298167939327208341660),(878,1751936540138848260),(879,16711606425),(881,9408965508355497320607),(882,33551602663459632861003820),(883,1787965337157812228),(884,1751958533056086060),(885,1823994134176776196),(886,1842008532686258180),(887,945855437886111891),(888,1878051627853185044),(891,123708548612232),(892,3547447),(893,1860056471602651206),(895,8523413693230765883526),(896,118211594215559),(898,9445881514501254799550),(899,3481873),(900,3547409),(901,160531986292740),(902,3252501),(903,108313439338637),(904,140204712517791),(905,1445712109395959849),(906,1153061707440578750),(907,572010485298987070),(910,3449113),(912,3514649),(913,3547417),(915,3350811),(916,29319587378408007435190284),(917,3547421),(919,3547423),(922,3350821),(927,13023869716791220813832),(928,3481897),(930,3547433),(931,1769972931565568044),(932,14352044320389790793794),(933,1783483730447679532),(934,14499618272979467206722),(935,1819512527466643500),(936,1842030525603495980),(937,1261030437598470149),(940,140754468438203),(941,163286000001062),(942,572013781551865897),(943,8117414157133750182035),(946,2040033),(947,13208337187766832390185),(948,1002816059063748984961352482820),(954,3547457),(955,628940642055373859503874424974),(957,3318085),(959,210015244632119),(960,3252551),(961,3318087),(964,3449161),(965,4503148070054836992469201363058833),(966,3514697),(968,14942340130748496445506),(969,140204444541154),(970,1148548761762881695),(971,80273342496875),(972,756685010740740136),(973,900800198816596040),(974,954843394345042004),(975,959367336615452819),(977,1121499673590669476),(978,14765711573),(979,9335169517714511872120),(980,7822131103828367581207),(981,122060220809351),(982,175924880678941),(984,833265998501306502),(985,9445872497403442348194),(986,1134987379439861884),(988,436899746759016496),(989,1143994578694602878),(993,999917328669073543),(994,175925887311889),(995,963850593599782998),(997,3383655),(999,15503483006),(1005,1463706163987136516),(1006,819735405523927094),(1009,1035908187637710950),(1010,684627416702812184),(1013,968375087236669593),(1014,89471284018418509091504132),(1017,1008886589873487968),(1018,98965845491844),(1020,3416445),(1021,828762948696744071),(1022,16980582584),(1024,572017632124321840),(1025,69824827285535),(1027,8523224525001905701000),(1030,725163654659670032),(1032,572010484828921881),(1037,9445804952206936891567),(1038,4422080338314117699579800034803847),(1049,139102919499972),(1054,140204712976574),(1062,12130544221903226470881691335905116169),(1067,175930383761439),(1071,7416419867933875028103),(1082,9371954918371362455710),(1088,711649014467035166),(1095,123708548628676),(1101,100617462030469),(1103,12618144956902162227225),(1105,139103322210492),(1106,123708548259973),(1108,1117012568181407864),(1109,15839584325),(1110,15503753380),(1111,1040449724912705683),(1113,6004048852978029629298392831410212),(1115,954875284611965093),(1117,139103322087600),(1119,7822338331541218173093),(1121,9445881521098324369567),(1122,1153045214564393105),(1126,140202833838287),(1131,7268841412844082880644),(1144,9150409303414520447096),(1151,139103322054832),(1155,17114833116),(1156,170430141227039),(1163,1139511323186667673),(1170,572008833883758614),(1172,819741999438700567),(1174,9150661540731674001528),(1176,1135008273315209372),(1177,10920940906132227260433),(1178,210015244632123),(1179,140753462108365),(1180,8032705751221024315005589015511069),(1182,1116972980930379896),(1184,1148555906038276252),(1186,101167217844371),(1207,626473526762809314453939830934),(1213,1040455772025577607),(1218,10920940888539839766533),(1225,9297992278594801811480),(1227,59847953106111429574983815),(1231,175925887426591),(1233,9297875169613139968124),(1234,194065480204296),(1235,3579091739243838603272),(1236,855785096552554646),(1237,887312493034512518),(1238,1720444883153903647),(1239,3468379737509561810952),(1240,3579060201952221798408),(1241,12618009843414641926169),(1242,1148536116574019782),(1243,3383639),(1245,2287612460463764455441),(1246,3383607),(1247,2547993),(1248,154485544902678),(1249,71939609054679745840750600),(1250,923346238124040346),(1254,77075810226508334890238102),(1255,1153061708313116883),(1256,140754468946140),(1257,140754468692181),(1258,122060220833927),(1259,423386195406520339),(1262,16846127317),(1266,544975691247484969),(1267,3383679),(1268,689133764974657566),(1269,7859114703555652665491),(1271,8117553784115428581533),(1272,1040445877025054916),(1273,117112082866309),(1274,15906275452),(1275,130306355986516),(1276,16711590057),(1277,1153060607123661005),(1279,14228553853),(1281,436900847076171798),(1282,572017632325910620),(1283,4685968444013859700798),(1285,1040401339421220919),(1286,83021651435551),(1287,9408668240540568117398),(1288,3416405),(1289,2547999),(1290,16980394180),(1291,1261055727171215367),(1292,436900847076171846),(1293,467994533489602041545992814728),(1294,1040455773166575782),(1295,3514721),(1296,2892097),(1297,1724931989905834064),(1299,140754468757692),(1301,101715094208552),(1303,999917328266420359),(1304,210015244501047),(1305,707149264204210312),(1306,9335047913926496157736),(1307,176475777458214),(1308,140204712566941),(1309,122060220211335),(1310,163281637924902),(1311,1139534414273028249),(1312,140754468700348),(1313,3579091736498750930966),(1314,262470492037476332793191841836),(1315,77078356066364781506085023),(1316,7932928714643804070023),(1317,103366442524819),(1318,7933005284632488460420),(1319,139099496185896),(1320,4685864846374794895368),(1321,716158662683574408),(1322,139102516822173),(1323,176473294159880),(1324,6198831172421740118044),(1325,101715093667880),(1326,139098422444056),(1327,105015844151461),(1328,1040449724912943272),(1329,3837386676580274069545),(1330,968389382095757447),(1331,64987068543702455215636612),(1333,1139537711398584407),(1335,1135011021691650204),(1338,4685896380920115945497),(1341,66527433310268),(1342,123314344747336099095494722),(1343,16980582625),(1344,140754468847824),(1345,14942159953224739758086),(1346,9445872500154973159629),(1347,9445881507353287975065),(1349,8523395679382683246727),(1350,1144045712428294318),(1351,16711590041),(1352,9408663734191356371094),(1353,1819512527667970077),(1354,1720444883154165815),(1355,17114652870),(1356,20871364668),(1357,270242367599198216),(1358,62870636653085369849487502),(1359,14295908553),(1360,14295908485),(1361,136901613240344),(1362,11807051193453369606185),(1363,2693494877130267500566),(1364,210015244443679),(1365,140754199961781),(1366,1121512867863625752),(1367,170432825581606),(1368,27649359932),(1369,69823015346214),(1370,2629929),(1371,124259109773476),(1372,1017933926403367090),(1373,2072825),(1374,118211594076255),(1376,175930249445405),(1377,2089209),(1378,3449175),(1380,175930383663135),(1381,4462662491399397460933783316930568),(1382,31435650392705809278091272),(1383,31435650401713008532832264),(1384,1153061709319880926),(1385,176480139534374),(1386,981897982156251301),(1387,210560637919270),(1388,572008833883758630),(1389,31435023117833409453539336),(1390,1139514621721690274),(1391,3449129),(1392,154485075001366),(1393,101167352160420),(1395,572008835561480217),(1396,1139531116677685405),(1397,139103389196489),(1398,175930383720496),(1399,9445881505701604638879),(1400,101167217918013),(1401,194072325898302),(1402,69825498578975),(1403,628940642055360348704992313486),(1404,4685909874125201203225),(1405,828762948898119830),(1406,74959046177398833338679416),(1407,3514711),(1408,1585336894333091927),(1409,391851652166107144),(1410,544992731194359816),(1411,1035937877538299975),(1412,1035937876733272169),(1413,1139534965237235890),(1414,116558434115608),(1415,15168282788),(1416,188570405363750),(1417,436900847075967036),(1418,140753461969069),(1419,572010485164728390),(1420,544975689837912084),(1421,1148555905367113890),(1422,16980394148),(1423,141303955751038),(1424,257515709381291302889053274120),(1425,572025875844087837),(1426,153941761531912),(1428,124258908332187),(1430,1261030437330010129),(1431,31433842382079911780335624),(1432,1017933926738911410),(1434,15237582615368918556697),(1435,15167168549),(1436,130857722060849),(1437,846777897297813668),(1438,136901480063140),(1439,31435650392705809278074888),(1441,14610298737421724516418),(1442,851279847053607069),(1443,141303955308668),(1444,16980148388),(1445,75566055071195379098968221),(1447,16711139452),(1448,62870636590033324993511560),(1449,7379454324941129851014),(1450,101167217918125),(1451,7674624745369370738828),(1452,227057674412070),(1453,14765695109),(1455,71333560125763489279221905),(1456,247718872306884616),(1457,103912372101158),(1459,756683907134595081),(1460,1139511872942481555),(1461,93695551328666361425813529),(1462,2287643984011888607240),(1463,12102005474083973177412),(1464,16711606453),(1465,14508622639546173006970888),(1466,154487222747158),(1468,1585320401457291293),(1469,1261038134985170951),(1470,2629913),(1471,1396163716931960863),(1472,1153061709319880894),(1473,1126026915134218418),(1476,1139530566788038860),(1477,122060220833942),(1478,8117414156583860052108),(1479,103366375415977),(1480,38387232159432809294143496),(1481,8338883196601329025156),(1482,124259109470341),(1483,1071971073745354917),(1485,194072325898271),(1486,67103537305263849730130062),(1487,9371909852130196578344),(1488,1126024165952250003),(1489,1121527164602957950),(1492,116560447381558),(1493,139654889193557),(1495,123159530414176),(1496,14430150852),(1497,9187334333254019047577),(1498,4685720713594532995080),(1499,163279154610184),(1500,89464347903039054343880729),(1501,6715317487940734992405),(1502,7674633752569565028488),(1503,4685968447862754230310),(1504,16711950520),(1505,15503769766),(1506,1013428127752904902),(1507,1040455223679312073),(1508,3837193009700259790856),(1509,9150553435095270719608),(1510,89464347903039054343864345),(1511,896317493198864519),(1512,314470321470415540720478142508),(1513,130857387352239),(1514,122060489285767),(1515,6789217068524942598277),(1516,68009715161141307633746065),(1517,1153045214564835488),(1518,139103322153170),(1519,1153045214095073440),(1521,4464580488032411901977),(1522,1612398074985766950),(1524,89464348038143194538647559),(1525,1261038133911388179),(1526,846777897163235461),(1528,1035937873579024425),(1529,138552693194873),(1530,16913170553),(1531,140754468946108),(1532,127008760733831),(1533,1022420481855627428),(1534,124806919266468),(1535,9335065932723455115348),(1536,127007888842916),(1538,5030552625516973389041000359534712),(1539,9371770247692936274073),(1540,42540468498593689517227840538143899782),(1541,101167217918085),(1542,1076461478293684399),(1543,828762948898250902),(1544,175930383753245),(1545,1017928977191755954),(1547,1148557008704381135),(1549,4686036005155297280085),(1550,15168282825),(1551,15973802182),(1552,117112082342021),(1553,1135007172124975158),(1554,9445881505702812680354),(1555,1135033560404377661),(1556,1135017067729715261),(1557,13758963876),(1558,1148518522441425049),(1559,138004548583588),(1560,77380661294708645384437919),(1561,1720444882482872351),(1562,16711606441),(1563,139650191056927),(1564,122406174390860263425384454),(1565,1396172513025007638),(1566,98966516506685),(1567,572010485164728342),(1568,7859263343234412232836),(1569,990909026882601092),(1570,900819991636017215),(1571,824257698124193924),(1572,9335169515514951745656),(1573,860289795288826018),(1574,193528878342238),(1575,62870046294216368882516103),(1576,3394583752915957219336),(1577,3579051193653321211912),(1578,140204444131481),(1579,14647012062339038109700),(1580,9445881507354093281437),(1581,13208364209916567019561),(1582,1720444883154198590),(1583,1139540462862303411),(1584,138003139313814),(1585,1860180168674123855),(1586,1585320401323122719),(1587,77075699505508196780597405),(1588,1072087508416986776079123554312),(1589,824258249356419222),(1590,12282405033),(1591,968371787091099795),(1592,968373436358566035),(1593,572010485097603134),(1594,1396149973036507155),(1595,238052790689814),(1596,1585336894333083733),(1597,995412079304810661),(1598,1585320401255964703),(1599,1261054626988498963),(1600,77078171589914098054824056),(1602,9150589481488032718968),(1603,74961333861926786544353400),(1604,572010484359102495),(1605,1540278906014343187),(1606,66527433293872),(1607,1144034165945630846),(1608,12618036865012607426579),(1609,119996218156275477900419097),(1610,1261048030589820950),(1611,4685909891719534927897),(1612,14130629332913430413334),(1613,69825297104944),(1614,968387732626989206),(1615,1116978477884440637),(1616,9150553421901131186296),(1617,210015244132399),(1618,1720444882952527919),(1619,9150431836806961201304),(1620,140204713033950),(1622,1139542110049312935),(1623,9298127387684947132540),(1624,139103388999853),(1626,1612345848115683335),(1627,12101951378659562012680),(1628,13209454081026391023695),(1629,119861063303365),(1630,9298163434072474353694),(1631,1153061707843240112),(1632,13208337187765825708079),(1633,1076480171736342663),(1634,168797668150216573936684183442075429158916),(1635,69824827326495),(1636,210023767433310),(1637,175930383654953),(1638,1071986467176579217),(1640,1148544913740849353),(1641,120960709206212),(1643,1720568580225638479),(1644,175930384293947),(1645,25389877308238377689071620),(1646,108312969494662),(1647,1261048030589820948),(1648,175930249535519),(1649,99135754568056224505602065),(1650,15839584293),(1651,63473212927221098099327446318045315116),(1652,1040449725718405270),(1653,66525352976425),(1654,140203236311206),(1655,7932955736241568268447),(1656,118207567093831),(1657,1720444883556900943),(1658,1396146123605008409),(1659,139102651064477),(1660,981901280825409620),(1661,1153061709319471277),(1662,77075699519013497903227025),(1663,7637744768021773295756),(1664,65894390187793823386845316),(1665,32947139699609123953328172),(1666,10330568524684251570193),(1667,76471568700152851159310493),(1668,1819512527466668073),(1670,127008761110703),(1671,140204712566957),(1672,3837202016899514548232),(1673,1148548762098712766),(1675,9408979010355669147810),(1676,29058646076),(1677,999917329072046230),(1678,69825297104956),(1680,279256163923689480),(1681,1589840494832894014),(1682,9335169515514481582200),(1683,1139540462862303419),(1684,89464348038150891455676424),(1685,227053312335894),(1686,1261030437329993745),(1687,1117012568382709880),(1688,633901773490789448500026712148),(1689,279245718563225617),(1690,77380587633839737786450082),(1691,17114800312),(1692,1540282755445891091),(1693,170432825581590),(1694,69825498415135),(1696,9408956494009484279928),(1697,633902377326320781931528315037),(1698,207262103035942),(1699,122408425186410819356295234),(1700,1265545583842869270),(1701,119688342092277903713206338),(1702,163281637965872),(1703,8228216247351033626654),(1704,25389988159842354699870214),(1705,1139528917520589001),(1706,1261048029516054545),(1708,9408965499558397796542),(1709,1585335794821480533),(1711,1585335794821480477),(1712,127007888580741),(1713,999917328869679127),(1714,1040449725516660871),(1715,176475777458198),(1716,118211795820677),(1717,968389382498754719),(1719,8523413684433464918150),(1720,824251651548455047),(1721,99135754491495030840434713),(1722,114362699792517),(1723,99139259480959275338375193),(1724,1139534415213011140),(1725,1144052860663341242),(1726,999917328266616967),(1727,8523395679379461947524),(1728,77380661366784930448924817),(1729,8117490733720645378193),(1730,1153061709319676109),(1731,7674633752569565028492),(1732,1153061709118038175),(1733,572017632325533727),(1734,7895918079571503816727),(1735,106397573658627413702680644),(1736,170427993546777),(1737,122060220809287),(1738,12101960372664677203976),(1739,10551960978765486694414),(1740,9408979015303337099423),(1741,1612345848116158543),(1742,8265145769249046364316),(1743,7674638256168252850309),(1744,1585320400517718047),(1746,140202431144134),(1747,9371914347487110922366),(1748,3088737),(1749,213312571277356),(1750,1585320401457192977),(1751,227054990057503),(1752,139104932864184),(1753,1035950524204638342),(1754,905324690909896837),(1755,6198822165229935296552),(1757,139103322153156),(1758,569517405582639575214889050262),(1759,13758922916),(1760,8818579612809165349060),(1761,3800466180031243804745),(1762,1860043277261791305),(1763,63778253305456582278062212),(1764,1035950523265114246),(1765,828749752879423623),(1766,4021867631414518071340),(1767,1540287703248609302),(1768,995348850271772694),(1769,101165808427143),(1770,107764489035945),(1771,62870636653085369849487496),(1772,120960977641668),(1773,15168086189),(1774,1121527164602957921),(1775,1585320400987488287),(1776,15839584420),(1777,9150485859658302169097),(1778,6789122479188201316485),(1779,15839584452),(1780,6752265023136403062824),(1781,118211795796118),(1782,14765695177),(1783,1153052362329686097),(1784,6004063715513162776193889242218504),(1785,136905171460193),(1787,120960574963913),(1788,227054990180374),(1789,1035925232349929606),(1790,968391031162069127),(1791,563003285842878486),(1792,1148538315932745878),(1793,1540278906014588953),(1795,137454457340082),(1796,7563957791726800871560),(1797,968375085693083795),(1798,3579051193653321211926),(1799,124258304163973),(1802,77380661434338376915804322),(1803,1153060607593455822),(1804,1139547609687818408),(1805,3800421132487614603286),(1806,9445795937860856701104),(1807,9445881521098727366875),(1808,10330568534579856269337),(1809,1153061707238989983),(1811,436899747228540953),(1812,436899747228737567),(1813,120960574890117),(1814,76473265944715673285705885),(1815,981897982155882520),(1816,1148557008301441183),(1817,77380661434355418943291554),(1818,139104999973084),(1819,15089828501747556081668),(1820,1860034479021023257),(1821,103366241173637),(1822,14430150789),(1823,11437553330685045162015),(1824,77380587633858430155210914),(1825,127008761307337),(1826,1148544913740783817),(1827,68009715161149554038136982),(1828,905324691513876630),(1829,62871669679760696973426833),(1830,1153061706232357023),(1832,14430150857),(1833,120960574963845),(1834,9445881514501254660255),(1835,1153061706232479903),(1836,9335178530960543547549),(1837,1697904892972556313),(1840,16711491737),(1841,1153061709319610556),(1842,8191322758109539254407),(1843,31133418915280303409061913),(1844,1585336894333091871),(1845,9297861653862831333392),(1846,1116994424628510761),(1847,116010826244260),(1848,69824827088921),(1850,110514073116808),(1851,544992731194376212),(1856,124809335447748),(1857,139103322169557),(1858,8301827550826086908040),(1860,16980435108),(1861,139103724544169),(1862,1261055726500126728),(1863,193520556818509),(1864,17614238560735380151456110419145769004),(1865,824255500174696583),(1866,1157562007659970644),(1867,9298059812248247607377),(1868,25703202876),(1870,1008926177124515936),(1873,14906410421715883859997),(1874,122060220588179),(1875,999917329071923353),(1876,69521425950597087591841926),(1877,549710364806472495737670254724),(1881,1040455773166313607),(1882,119687567288493311217205314),(1883,1648378493358686257),(1884,100617461899397),(1885,170978085101599),(1886,32989040074774),(1887,262470492295739760873408970758),(1889,963883583378350217),(1890,7859159753297432412313),(1891,130857387704455),(1892,2150158270771006118244577152786476),(1893,1396172513494884393),(1894,31435871731111196889522201),(1896,8486502191235465855176),(1897,17114652838),(1898,89464975227449398050234376),(1900,1860034478551121945),(1901,106397573658627413568462856),(1903,616566079173800146065191190732),(1904,1076477972109123735),(1905,1062973768954380456),(1906,1585320400853270605),(1907,5132068671078403787905528015323292),(1908,76167972019532010070442038),(1909,1134976383651856408),(1910,28253823080),(1911,31434764813864688064708633),(1912,4686017987458655248425),(1914,1697926885419704361),(1915,2535563670948496279326199804018734),(1916,309517049676330112222436499502),(1917,1819524075560099884),(1918,4685864838128457687048),(1919,98967187603558),(1920,139101375725670),(1921,119860593524916),(1922,72241841050081336164081814),(1924,1819512527802261548),(1925,1135026966690889852),(1926,65894242622850078675615876),(1927,12349513891),(1928,101165808427031),(1930,981897982156013608),(1931,391843406231576596),(1932,9335119974269716119636),(1933,1148522919883980959),(1934,7231862353554427674757),(1935,756690507694317608),(1936,9445881497455267430559),(1937,103911969849406),(1938,53199193144132843315757192),(1939,102266461036706),(1941,262470492037476332793191866409),(1946,1139547609151111356),(1947,1585320400316342301),(1949,15089819494548301324294),(1950,8523224517304988532871),(1951,1013411083510341785),(1952,9150409306713055330424),(1953,9150287705672744869909),(1954,9371648634557662142485),(1955,515044718533180521813973803150),(1956,5829873772402676318229),(1958,428359293447726618612752400430),(1959,9150301217023463555192),(1960,127008761045158),(1961,31435871731111196889497625),(1963,4219253766397522424581977686638737),(1964,9150598493085333971064),(1966,9335183031808640229538),(1967,1139511872942538909),(1971,995412079304810628),(1973,60150848751903525773131908),(1974,1035927981732978822),(1975,9297920205609078169724),(1976,6789217066326187851933),(1978,138553498271829),(1979,9297983259302731743356),(1980,16912908373),(1981,9150657026134043983974),(1983,9150598490336890814584),(1984,6752310067929776644246),(1985,1153045214430601376),(1988,16980598948),(1989,139103322210468),(1991,99135754568056224639754248),(1993,1144015472704266390),(1996,6862963503626974257287),(1998,9150296695277598728215),(1999,124258304303237),(2000,1040455772025315463),(2003,2072739),(2004,1076487319165960318),(2009,140753327480999),(2012,1153051260939264175),(2014,1139540462795194525),(2016,38387195238940657974698025),(2018,8523413677836462293154),(2019,9335183031809378451618),(2020,549700692145365843807275499662),(2021,512560070679870683213390626860),(2026,1139523419156750481),(2028,1139527816062607517),(2032,1071983720075501775),(2033,8707818078075520057476),(2035,1261048029516038161)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2610326 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23f21c2c2e91919 0x263448a823f0676 0x307a11fc9150dbe 0x302c3cb444b8c66) (w 0x23f44ea82fb067a 0x2634752867112be 0x24544b68991039e 0x151c2aa8234839f)) (q (w 0x25b4741819e846b 0x29fc4c6419f839e 0x38620cfc1cf033e 0x73e6d88341067a) (w 0x19bc4af8cbb1af1 0xd040e7898c8683 0x2aac47e41cf846a 0x73c4c882690db2))) (q (q (w 0x25b40cf858d0b0e 0x56c3cb419f922a 0x56419841cf82a6 0x1ac42bc8389111a) (w 0x8d635586071992 0x17e44718e8b1305 0x340428642698bfe 0x35a46a98549039e)) (q (w 0x73e26d88c10d72 0x178c1308ce51305 0x144419b83f30446 0x2234471815900f6) (w 0x15e41c483390c2e 0x332435882350ace 0x1f9c3a287cb13ce 0x253c13486750fe2)))) (q (q (q (w 0x26444af84db039e 0x2dc44c6866d0cde 0xbec355896d0c0e 0x67c47e884b12f2) (w 0x24544b68225047e 0x73e1cd86b4833f 0x37cc31386b11dfd 0xc84111822911f6)) (q (w 0xefc3b589bd13ce 0x8941ca8b1e844b 0x584551834b11a2 0x25fa112c3730692) (w 0x15142df42358db2 0xbec199423f8b16 0x14342d084208683 0x17c12544fd8a16))) (q (q (w 0x38d2280c5f10bde 0x10da289c5470d06 0x1c8c3c681691ac6 0x1daa296c7f10fde) (w 0x82c33545578792 0x267c48e42098412 0x17c19b45e5912a 0x23d401788f68c17)) (q (w 0x4017879c8c1b 0x18b620485088c43 0x18b2317c4a10cb1 0x35d41e7462d8b1a) (w 0x10243168d7d1d4a 0x37a25ec58d097a 0x34044474699834a 0x7401080170796))))) (q (q (q (q (w 0x1b8633788f48d37 0x16a2379c07b1349 0x1bd6287850d0a3e 0x43c0b5802b09d9) (w 0x1efc50887c90e46 0xb5e2a582d68057 0x13b631e84150bdd 0x1bf60ad81530795)) (q (w 0xa60b4802902c9 0x1cb617283711791 0x2dfa3c2c39501fd 0x1140248d971426) (w 0xa40b48d5b001e 0x3c5c38c87bd01ea 0x11609585731b5e 0x1ef40b480d90b69))) (q (q (w 0x1260958e390e32 0xc9c01481a702d1 0x1f2437c872318ea 0x1242b784530c12) (w 0xdb4171874b0ea2 0x37fc1df83c106e2 0x3922024c0d10256 0x35c2068c33f029a)) (q (w 0xcd4199830114be 0x201a06cc33f029a 0x127c21083cd0126 0xcd452f83030fd6) (w 0x53419f83330602 0x1592068c0d901a2 0x36627c84f50a32 0x69e40b809911e5)))) (q (q (q (w 0x254407813d0045 0x4f408440238132 0x374c0118883103e 0x3b4a011c17f02f2) (w 0x2e52084ca9700be 0xe1a304c21f17fa 0x14bc229479786b6 0xc0c0a981028f43)) (q (w 0xadc190410389c6 0xf341e785088f5f 0x1f367d387b48f6f 0x24323e9c3cb0cda) (w 0x9923ecc90f005e 0x1f8617480791a9a 0x259a3f4c4b7159d 0x11840b447eb9a6e))) (q (q (w 0x44ad44618232 0x82c2f94807805e 0x1664781480f840e 0x430648138b3e) (w 0xd24787460d91ee 0x207e41a88c7113a 0x1bfa41ac4db0411 0x1bfe10582070036)) (q (w 0x232a41fc66f1161 0x20d2436c6210cda 0x21b241ac83f0d02 0x20fe00a801f0036) (w 0x21b610582050ba5 0x143241fc83f103d 0x136c0a68ea71b92 0x366c1fb8430912f)))))) (q (q (q (q (q (w 0x136c3e984f487ef 0x5400f87c70f3a 0x1b245fb48a78036 0x12a414048bd8d02) (w 0x229a140c1e10946 0x12a640f883f0cde 0x108240fc5671b25 0x1484768483f892e)) (q (w 0x2c3a290c68d08be 0x1ac2105c20b040a 0x154c27c439d873a 0x23062c78b8a914f) (w 0x1702464cf0f1139 0x56454845c18a8a 0x24862a987a491cb 0x24f2495c1590f15))) (q (q (w 0x19c43ce492f8cda 0x1baa4b0c7b512a3 0x1ed24bcc107021e 0x14ac27b498f8ce2) (w 0x26e61e88d6e9343 0xac42eb82a70551 0x16540f681da854f 0xbc338899883b7)) (q (w 0x110a158c9630553 0x19b442845d7899a 0x4fc0a487c6938f 0x21c04987c69393) (w 0x1b442a98c589397 0x276e0428c4e93b3 0x1db63b687f90d25 0x198e33186970625)))) (q (q (q (w 0x241234bca8f1209 0x15bc3c849df8432 0x12cc29c85b693c3 0x3c3758ea293c7) (w 0x1c6407a8b7b0052 0x15cc71c8f170ed6 0x27b60918943132a 0x262c4fec4150895)) (q (w 0x2db428d82291976 0x255c2e6807b0cd6 0x1e9426d8e5109ea 0x48c61b89ed12ea) (w 0x23ac34b885312ce 0x241419e891d0616 0x16844ea87ba93db 0x146c36a8cbb18e2))) (q (q (w 0x173433b866b0d2a 0x1e9426d821f09ea 0xf1234ac5ab12ea 0x12dc2b3882d03ce) (w 0x6243e485b70b62 0x1b5435b8cbb0e46 0x1ec28d81690d1a 0x173427789570cd6)) (q (w 0x14ac2d588eb07c6 0x3b342fe8956878b 0x33c25583f3081a 0x18646ee801d1316) (w 0x1eec2b3864f0c8e 0x137c26e8a030ba2 0x14ac1e284f50cca 0x37ca067c12b11d6))))) (q (q (q (q (w 0x26dc6e7898b1f52 0x255c03d81690e32 0x13e46f684dd07d2 0x23ac10f80cf09e6) (w 0xcf448e86950256 0x255a067c6770616 0x1a3c5a743c58222 0x214c4f68895019e)) (q (w 0x19f44b389050d2e 0x2602067c99b13be 0x266c06786958eca 0x1a5e01f84f8819f) (w 0x2a4f6c6190ba1 0x32ec7618a018b36 0x5cc5fc8f051ade 0x1f120b9c3e30b92))) (q (q (w 0x1a5a1eec4b707ba 0x290a2ddc0370b76 0x5a2504c56f095e 0x8be034822f15c2) (w 0x28460a881570f75 0x284e26d803f09e9 0x17fc2e48eb311d5 0x2672512c95702fa)) (q (w 0x1eea514c66d1d06 0x17fc51288eb0436 0x19b44ce421b92ae 0x277e4ef88ea944b) (w 0x323a516c9570bfe 0x267441985590152 0x28b41f186b90cda 0x20ce06789670cea)))) (q (q (q (w 0x33a516ce5112cd 0x2912514c9671452 0xdbc2b683c11982 0x2254439839306d6) (w 0x24742f2898b02fa 0x3a9c6bf81eb03e2 0x12dc2598567105a 0x287c2db85b1091a)) (q (w 0x1f9c3f787750f96 0x233c0bb88330fe2 0x13cc2958943132a 0x136c27a803f1b4e) (w 0x33c4b38a2d12ae 0x2b52246ca291302 0x195c28784a50a2e 0x10d416f84ad07e6))) (q (q (w 0x1d143c682650872 0x23ac41987f10fde 0xf4c0cd84f3041a 0x13d401f8da70b9e) (w 0x259c516895709b6 0x20b221cc48d00c6 0xf4c21c809708a2 0x136c27a84f30a56)) (q (w 0x26044b38a2d12ae 0x25e24680631452 0x143428b849f1975 0x25c0be84399afe) (w 0x13d4279803f1b4e 0x259c26d80cf119e 0x136c21c4097945a 0x146c4fe8cba8873))))))) (q (q (q (q (q (q (w 0x86c21c80fb0cd6 0xfc26d88cf02fa 0x1294284421b8b9a 0x1ec4ef44518bde) (w 0x20cc3f8872302d2 0x214c08c8a2d12ae 0x2f74512448d812e 0x1ec17b88ea8a13)) (q (w 0xfcc25084350cae 0x16c425685670a1e 0x14ac2a48cbb0b6e 0x17961e98ce3105a) (w 0x143a329c6db0ca5 0x16ba4a1c4a1094a 0x3a24efc43119e2 0xb6c75580b91476))) (q (q (w 0x152c28b828505e2 0x194c4a18ad50c8a 0x20b42f289df095a 0x1fbc3c68a1f19c6) (w 0x255c33985ab1066 0xf4c0cd809710a6 0x28b410d852b0b9e 0xfc2468439019e)) (q (w 0x259c26d84f509e6 0x14244c0403f919e 0x33c4b384db007e 0x25e03d8d28807f) (w 0x1a403880f10dcd 0x1a402581688437 0xb6e03d852c8097 0x5a246cfa11add)))) (q (q (q (w 0x2f12284c55b0a96 0x75c07745e5882a 0x153c7c141d781d2 0x20b626f84f48ca7) (w 0x135420980850885 0x20ce5418ea2810b 0x1d5c094806505d5 0xae43a787470dd6)) (q (w 0x2f32032c3c3077e 0x2a0c68441298bfe 0x25d40008a248573 0xfe0678967007e) (w 0x2a067c46907b5 0x166c65d47578b0e 0x223e207888e9287 0x17524efc54b09e5))) (q (q (w 0x28961f18a9f0cca 0x2e8a514c3ef1e39 0x2c442834a2d8b92 0x4cc2c088e90452) (w 0xe46204a3b87f2 0x229c6e9817f09e6 0x32fa521c1f30aa6 0x351c3a74a5f8da2)) (q (w 0x19b44814a699996 0x13ec538c60d14db 0x115422f856494e7 0x3404204801694ef) (w 0x126423c8f0294f3 0x1bcc2da4a898a2e 0x29e1f480a68de7 0x2a4647b802f1ef1))))) (q (q (q (q (w 0x1fd23b6c76d1581 0x1fd255fc14b0282 0x199426f848d00ba 0x123454f8ee0958f) (w 0x2afc6f985c9158e 0x39843b288f9188e 0x112256acaa1158f 0x107c1f58e2b08f2)) (q (w 0x12346ee84a11e06 0x2b5433284db09ba 0x23e433e86df02e2 0x2b1c0088e610eca) (w 0x16ce57985b2958f 0x314a56acc4d09e5 0xb641494ae180f6 0x2c3e55d890295cb))) (q (q (w 0x191258fc4d11b0d 0x5443db4b2799fe 0x3c0a3dbcd7f02ae 0x2b92595c4c3099e) (w 0xd5c32e865b055e 0x2cce0ac8b8a95cb 0x2ca25a0c15911d9 0x15c453a41018202)) (q (w 0x17c402f87b094eb 0xfcc70047b18bde 0x229e1f188a6969b 0x146c21c80fb0cd5) (w 0x172426d84f309ea 0x10e630c8de681f7 0x27f47818b4f9976 0x3acc6b087f501f6)))) (q (q (q (w 0x7442ff85c911a2 0x29b25aec89d11e6 0x2d7435c80a9049a 0x2d967808a6c96bb) (w 0x2d925bbc01301f5 0x27f42ed80fb1976 0x17247598d610fea 0x32ec27a4b85913a)) (q (w 0x27d207dc4db01f6 0x17247718b878cda 0x2ddc65d4b99970a 0x22745cc861b0ba2) (w 0x10d25ccc9fd0b92 0x1d143c68261166e 0x1ec33a87f10fde 0x2a5c11188f307e6))) (q (q (w 0x176c4828eff19a2 0x176c5b24b378b92 0xa5c651874a96cb 0x984476839d0f02) (w 0x924313840704c6 0x2f0c2f7848b0446 0x106c03d84351ae6 0xf8c3fa88f30086)) (q (w 0x1e345b283d307de 0x1f9c3f7874513ce 0x13ec47e86750fe2 0x2cdc5cc85c90bb6) (w 0xa5e5ae8b8511a2 0x2afc07d8d6508c5 0x136c44e83ef1976 0x27f414b88391762)))))) (q (q (q (q (q (w 0x101e409850a852f 0x2d747538ef111d9 0x2414468829711f6 0xfa41f78abf080e) (w 0x287c56a448b89b6 0x1e0647c86750fde 0x136c24585670b0e 0x13ca245ccbb16ba)) (q (w 0x10d247ec4db0a2e 0x19d43f7878d1b26 0xf4c5ae84db15ab 0x23f41f188f300f6) (w 0x122c41c8cbb11a2 0x36945ea84208917 0x1bf461d88ec91fb 0x1e0259bc89d0232))) (q (q (w 0x2d7426d85670b1a 0xfcc59b850e8f03 0x1fbc37c878d086a 0xf4c5ae86750fe2) (w 0x1e0456a4b3780f6 0xf4c5ae84db00f6 0x122c46883e311e6 0x20e455f81b28f03)) (q (w 0xfbc26d848b0f02 0x1a0c79186a68917 0xe545368b5d049a 0x24141298a5b0f03) (w 0xfa41f78abf080e 0x296e65d848b09b6 0x225c38080d11d25 0x34626d8ea714ce)))) (q (q (q (w 0xfa420387811209 0x3444768cbb09b6 0xf8c2458abf14b6 0x6cc5c3829707de) (w 0x3461f784db157e 0x326c4fa82df0cad 0x241443d839b0cda 0x204c2d084a50932)) (q (w 0x56428844078ace 0x122c3bf88ec8917 0x1284357857910f6 0xbdc26386570c4e) (w 0x1e344828ce3102e 0x1f9c3f7800713ce 0x136c21488f90cea 0x23cc41c840707a6))) (q (q (w 0x2d741f480d107c6 0x1c403486e6800f 0x1c0615085b6880f 0x23e20e8cc1f03a1) (w 0x74437085510e02 0x12b424d8497097e 0x93437041d18a56 0x42420f41d183a2)) (q (w 0x273c4da4781952e 0x7460e88a6c9027 0x225e587854513fd 0x26d60e886771201) (w 0x744480889711f1 0x204a44bc8f91656 0x16ca409c49b092e 0x37422d9c5790736))))) (q (q (q (q (w 0xb40b54a5b8ae2 0x379a016c06d01b6 0x2ec0f140db8c36 0x21ec08c838901ba) (w 0x63417480750a3a 0x205c7818aa914b6 0x2b0c26a84bf120a 0x1f2438487751512)) (q (w 0x30d446887bd13ce 0x14ac2db847911da 0x7444808897095a 0x12745ce8a768177) (w 0x78c07081dc81bb 0x37478184d90a3a 0x24142b886b30712 0x3a3408c887b0d9a))) (q (q (w 0x11e4544807b192a 0x1c8c4da85ab0d1e 0x16dc3de89e70f92 0x2c3c44b84ad0a56) (w 0x37647981d11202 0x2ec06e8c3511a1 0x2ee47681d11202 0x23b40e886df1201)) (q (w 0x2a5205dc0bb1072 0x1b3448285711446 0x240444b852b095a 0x2ee05d89b503a2) (w 0x117c24b82910ac1 0x2d0443d40dd88f2 0x30f408c85b30f0a 0x2c3c295854b1716)))) (q (q (q (w 0x26d4366890513fe 0x23dc23c80dd1e06 0x1a3c2568a890176 0x16ac0e88901161e) (w 0x19c458740bb912e 0x1a9c32386a481bb 0x73e2bc81ce81c3 0x7462cd85a11e05)) (q (w 0x183435c80a90499 0x1b843478b0f1202 0x2a63478b0f1202 0x16d224ec6e11201) (w 0x2546e344d98af2 0xf8405a84868ac3 0x18dc2cf8ca8816b 0x16ce1c98a7a87c3))) (q (q (w 0x16ba306c1e71255 0x1a2d7c575095e 0x54c199400793ea 0x14d471346a58606) (w 0x2afc01c8bb08dc3 0x23cc0548a6c912f 0xfcc2b38ace8153 0x32ea495c50d0a16)) (q (w 0x6cc3d28bb10a2e 0x225e44b84db1716 0x29124dace3d157d 0x34427849f58ada) (w 0x19b448184db049a 0x3464da84db0366 0x216a4ffc4b70e01 0x2b0c482485b94a6)))))))) (q (q (q (q (q (q (q (w 0x294e06889011447 0x216e42d887509e5 0x89633e82250ced 0x23e452986ab10b6) (w 0x2c3c5c587650366 0x225c4da80d11202 0x15e438b40d189b6 0x21ec43ac39510b7)) (q (w 0xf3437e815111da 0x227414889d51716 0x16c45cd887a912f 0xfbc44b856703a2) (w 0x136c295819b09ea 0x1e9433b86d911f2 0x2d7415085b083a3 0x14ac2b381d11202))) (q (q (w 0x16342a78f028543 0xa8628b82a111f2 0x13ca44bc18f18dd 0x2342150c4db0542) (w 0x23ec4798b37000e 0xa5c1f183ef049a 0x34441c866d1206 0x13cc15081d11202)) (q (w 0x1e26d84f509b6 0x6ea068c1191715 0xa641e041bb8a96 0x19d463b87f083a3) (w 0x26d66a589388543 0x2402529c19118dd 0xfbc6694297852e 0xf0c1cb8ef694b7)))) (q (q (q (w 0x36121cbcce10782 0xb645684a678d92 0x2a2634086c11c82 0x368255fc52b0f49) (w 0x1b245444ad1895e 0x2cae2038b4295ab 0x85259bc3950319 0x12041f842158b92)) (q (w 0x10f4456403d807a 0x172413782710be6 0x9c6738895884df 0x10f61ab82a31895) (w 0x276a240c66d12c9 0x17fc33a49db899a 0x1ba43ea86129683 0x218c51f88428c27))) (q (q (w 0x1f564a3896512b6 0x25544bf88a710e1 0x1f5633787d50002 0x5841cd83931dd5) (w 0x24245548eea914f 0x28fe3b589bd13ce 0x2aa620f849f1ab1 0xfae1f580ad090d)) (q (w 0xb9408d81210719 0x1dd439183c302d2 0x17fc5a08a7b0fe2 0xe36209897a8237) (w 0x120c28d8e431e15 0x137c5d085d109ee 0xe347cf87b507c6 0x19bc4cc44838b92))))) (q (q (q (q (w 0x174c15787a3090f 0x120c4b285c9043a 0x2ae62728ab88907 0x390c6868f0b0526) (w 0xcac3774b5d9196 0x2d725b2c2fb0626 0x3e7c3da82fb0c32 0x120e24185c9071a)) (q (w 0x9145e982d9066d 0x8460e841e85b3 0x17242f984a116bb 0x2e1627284e30032) (w 0xbec1ab83290625 0xfc472180208653 0xc3c2ea85d308fe 0x4c2e485251352))) (q (q (w 0x3f427184df0cc2 0x2e142f8435789ca 0xca62e483570652 0xcdc250815316b9) (w 0x1a2c00c85f30be2 0xbec194866b06c2 0x2ca41ae8b650b92 0xbec2e483290cd6)) (q (w 0x9146ed82928653 0xd5e194801f0b92 0x8742e982af062d 0x2bac3418020855f) (w 0x1396338896288ff 0x2fcc4cc45258cda 0x35ec279852515d7 0x3f420f866b08fe)))) (q (q (q (w 0x303416c833d02a6 0x128415782930c7e 0xca41ab85f30be2 0xbec2e48019003e) (w 0xa4c2738c1281fb 0x107c30d845f062e 0x4410f8f9f0ba6 0x3847b385d08653)) (q (w 0xb6456e86171f8e 0x9242f985f100ba 0x172465882fb071a 0x1e7401787c681c3) (w 0x3a22070c0fd01c2 0x19b44b94357840a 0x128649787b488ff 0x259c31fc66f1335))) (q (q (w 0x25f42b88c1a9653 0x25c25aec66d12c6 0x2ca65948b5d0cda 0x2f4a5aec3571195) (w 0xc5c56e82450392 0x384008821f1f3e 0x2bac070c2fb0b92 0xf320e4cb2916ba)) (q (w 0x2f4c10382490652 0xbec2e485f10bde 0x2bae318832981fa 0xabe17d85c9055d) (w 0x174432386490b79 0x147c28c845907e2 0x7241b0866b09ce 0x2f3c02e833d066e)))))) (q (q (q (q (q (w 0x17241c682490be6 0xca431380fd05f6 0xa4c07080fd12c2 0x16f2070c2af15d6) (w 0x19ac00b851f0a32 0xd7431986470c92 0xcf41f683170392 0x87c60585d50ba6)) (q (w 0x17241498aeb01c2 0xabc194862705f6 0xf347cf841e81c3 0x190416c85f300ba) (w 0xbec2e480e1048a 0x231a070c32901fa 0x174c3238aab0cda 0xca4070820516ba))) (q (q (w 0xc37f40e18b92 0x32ec4f6801c8393 0xcdc1b0866b09ba 0xbec2f6841f00ba) (w 0x17246868ddb0526 0xb6631980e10392 0xca6124821f0941 0xd862ea8b950795)) (q (w 0x185c3238aab0651 0xb642f9824906c2 0x3840e485c901fa 0x9241b08cdd0ba2) (w 0x3f42e482d90be6 0xd8216cc0e10392 0x17bc12483cd043e 0x72407e85c90be2)))) (q (q (q (w 0x2aac49741c981c2 0x174430b86470906 0xb641c68f9f07c6 0x3f42e480e10392) (w 0xd8466e8bb081c3 0x7262e480e101fa 0x1ec2ff844f1681 0x3b4c6bd87a485b3)) (q (w 0x724103828f06ae 0xbec07084db0cd6 0x106c4bd41c98b92 0xfb43198016840f) (w 0x185c4c743298796 0x17542e8821f0f3a 0xabc1498b310652 0x17cc2f7880f048a))) (q (q (w 0x81c0e480fd05f6 0x3f12122c5c901c2 0x17541f680171662 0xbec15783cd043e) (w 0x10542e4820701fa 0x2e4a07ec0e1048a 0x3f400a82050416 0x81c0e48245081e)) (q (w 0x2c2a070c5c901c2 0x19b447440fd89c2 0x8741bf83168393 0x82e10e835e840f) (w 0xbec5aa89cd1f25 0xabe3368954848b 0x2b22194c66f11b5 0xbc422435794ae))))) (q (q (q (q (w 0x32ec2e8435f9086 0xe36337890086c3 0x107e4b1802f12e1 0xcdc19a82fb069d) (w 0xd3e1748ac0866b 0x36a227cc2d180d 0x132c22440db87c6 0xb7c47f81d288b3)) (q (w 0x4458855715da 0x74e0b08a6b005e 0x2ffc2c48f190d41 0x259c3408c170d7a) (w 0x5845358d3103a6 0x74e36b8001005e 0x120e3a98a170dcd 0x185c6f38c7b1d11))) (q (q (w 0x188441a87c689cf 0x147e00d8015003e 0x3a420fac1f50b85 0x3a3c2d885b50a5e) (w 0x16f63658a888aaf 0x170e2a2854f1151 0xaa20efc18903bd 0x15445ff42a98cde)) (q (w 0x17ce0a689c88bdb 0x225a310c5911665 0x7bc5ec4641860a 0x20d63648cfa901f) (w 0x3e2409c59f1025 0x1b2470a40f99f4e 0x1b1e3638aaa912f 0x1142140c5a50501)))) (q (q (q (w 0x17f409a4451882a 0x24be21e8ae4826b 0x1b92309c6050c25 0x79c3c546e58c0e) (w 0x1196232869a8f17 0x25a34dc3f51411 0x3c3c12240978bfa 0x25ee17489ba848b)) (q (w 0x1db23d7c3a10f5d 0x6cc6de476d86e6 0x8be093822e931f 0xafa08dc07b0235) (w 0x17e44c442bf878e 0x17e448943c792aa 0xf7c21c49bb9216 0x17c416585009393))) (q (q (w 0x1a1c70f49cd8cae 0xebc6124a098da2 0xb9e1b882e694af 0x197c58d82cb0be1) (w 0x21842fc886894d7 0x25542ff88e895cb 0x242c07088f295d7 0x2f1c1ef84649617)) (q (w 0x236a232c88f13fa 0x29ba447c95d0bf6 0x1b445434a6f850a 0x1f563ea8998950f) (w 0x5a458dc1271e75 0x114c2038b2982d6 0x3b92599c5751a96 0x3cec5f54b5d8966))))))) (q (q (q (q (q (q (w 0x2ca403880690dda 0x2d960958a029653 0x28721a9c3530645 0x4444a54a1d8b92) (w 0x22b4512896912ee 0x289610f83ef1762 0x27b400e84190895 0x2c44ed444b8b92)) (q (w 0x1eae2c787aa93b7 0x2e161ca8e990efd 0x87c10c84271399 0x379c6f085c90bde) (w 0x1bc0878166884f 0xbc000895c82cf 0x2e1e3378986939b 0x2e4e474800111b5))) (q (q (w 0x33e21b80cf0869 0x395c32980d71e15 0x165c0f686d103ba 0x1a1c4e48f0a81af) (w 0x15a42b781309733 0x162e2c585c09737 0x9122e0c7db019d 0x8d433b47db867a)) (q (w 0x19bc71e8964846b 0x25925cec7651332 0x37da5d0c66f1ca2 0x5fa5d1c4dd0a8a) (w 0x87c4814ba583da 0x20ac0f5817e974f 0x2e9c18c83690f8a 0x2eb63f8877511d2)))) (q (q (q (w 0x2fb441583690f89 0x1dd44748bad011a 0x19946b74bad8fe2 0x1c8c3e48c62978b) (w 0x1d942434bc78e32 0x2f2632f8dda890f 0x21425e7cac30551 0x121c4bf8811151e)) (q (w 0x2f3c4ce89030552 0x175e1ef85d6890f 0x3442044c0950111 0x46470d409585d2) (w 0x246c5b88b0e979f 0x121e154848717a7 0x2f66343859d0d81 0x3ba25f0c0a51edd))) (q (q (w 0xd144984be7827e 0xd6c537829297db 0xbfc3778a4b16aa 0x19a45eb435b89be) (w 0x2fbe4d18bd79842 0x1ed25f3cbe71235 0x2ffe2938db51ba6 0x310c449852b1c51)) (q (w 0x374c5eb89a317ce 0x1d944bf817902fe 0x300e24389651196 0x2f9c1b485b31125) (w 0x25940bc8ec51346 0x300c4cc8aeb090e 0x1a643804c0397da 0x1dd438482e90f8a))))) (q (q (q (q (w 0x2043f8882b1d2e 0x23a457587b50cea 0x232c4388bed06b6 0x3b6c5cd435b80c6) (w 0x264474b85b50e02 0x287c3c68955127e 0x1a6657586750fde 0x61c44988a714f5)) (q (w 0x137c52586ef06d2 0x2bac34c80810f6a 0xd6c0ce806309d2 0x2043da435b97c2) (w 0x149c3da4699811a 0x2bac1f180850122 0x21647485fb1312 0x1ed428d82ff1c0d))) (q (q (w 0xf8c2e48f9f1bb2 0x214224451b89ba 0x2fcc57584d507c6 0x229e26e8a9e810b) (w 0x22422484bf1e16 0x2e6e4e483e30a4e 0x121c4b28ba71801 0x26745cc86be974f)) (q (w 0x270c38c8389166a 0x884070891b1a0a 0x1924327897f174e 0x36c60084d3097e) (w 0x20ac03a83e31bce 0x25945cd8851010a 0x23a42fd8989090e 0x1b8c183464995d6)))) (q (q (q (w 0x224c009859d0f2a 0x13744d882211c0e 0x2e6478583f30a36 0x39140848a970c62) (w 0x272406d8c010b92 0x2144042882b00ea 0x262424389651736 0x4e57588e90bf6)) (q (w 0x8866828b350e31 0x3c2c180868b1705 0x232c6868e430526 0x36e4e480db0b92) (w 0x20ac00982211339 0x246c5cd8851010a 0x2624243896501b6 0x4e57588e90bf6))) (q (q (w 0x25fc5d189f11e15 0xf8c4e486490026 0x2624575848712ca 0x1232009c8e90bf6) (w 0x103c2e48ce901b6 0x2624009897317e6 0x4e57588e90bf6 0x2160a581410f69)) (q (w 0x36e00981af0ce9 0x224c33e81af9332 0x2144b98bed1346 0x6ba110cbe7033a) (w 0x25cc5f682210692 0x2f9c4d18893010a 0x18dc32b41af833a 0x173c4018f0b133a)))))) (q (q (q (q (q (w 0x20b40538545062e 0x20434c8c4305fe 0xb7c0fb84d702ee 0x6341e083691056) (w 0x232c1c98a3f133e 0x264c24388e912ca 0xedc407422182c2 0x29c785818f1c96)) (q (w 0x2a1c11f84df0dde 0x5dc19d84d70d32 0x35c4ce418f83da 0x172a06bc389072a) (w 0x5dc34c818f0aa6 0x1dbc0c6418f83da 0x63c415823f9dda 0x23a40b0899301ae))) (q (q (w 0xd244cc83450026 0x2674318860e81af 0x26240c68389072a 0x264c03c82e91daa) (w 0x1d143ba88e902c2 0x4c4aa86750fe2 0xc1e1a283491332 0x135c5438d3b1339)) (q (w 0x1fc437c83071056 0x264c06b81190cea 0x26641a2801302c2 0xf9437b40d78692) (w 0x63c4d1817101ae 0x26741ca823e831f 0x20ac06b84d3150e 0x23a40b08993031e)))) (q (q (q (w 0xd244cc83450026 0x13742a284f281af 0x20ac1c987e0831f 0x25540fb891b1126) (w 0x4c60187fb03b6 0x33741b483e311d2 0xc4c5f6820d0d2e 0x26644658a43062a)) (q (w 0x63c0538f0b0eca 0x13cc33484f90b96 0x88211fc7a512e6 0x1e944b981af835e) (w 0x8fc06b8893068a 0x267451d89888443 0x233425287b10faa 0x131406285bf1d0a))) (q (q (w 0x28fc0c6882b0d32 0x310c110887103e6 0x63c0538f0b1196 0x25cc27986650b96) (w 0xd14474833b0f4a 0x35c44983930eca 0x25fc11f81611326 0x2672062c4f907de)) (q (w 0xb3417c42219006 0x18dc4e78aa0847f 0x224c11086d10b26 0xed411f865a8443) (w 0x164c31b88c50d86 0x6ba11fc4c30da2 0x63c0538f0b0442 0x224c1a281611326))))) (q (q (q (q (w 0x3142a9887101ae 0x2e7404241af92fe 0x262453183f30a1e 0x136c2f2858d0443) (w 0x224c1c981af12e6 0xd1406b88e90026 0x1d944cc81611326 0x25fc0c780a71e16)) (q (w 0x3c2c18d823e81af 0x6be0e2818f014e 0x17ac18a85bb1811 0x91417d8be70292) (w 0x250446581af1236 0x35c4bf80c50aa6 0x2e945f781788293 0x6be06b897f03da))) (q (q (w 0x5260d781491125 0x2f5c0428c0312e5 0x154c0bc817f17fe 0x8fe06b897f018a) (w 0x136c2f282211235 0x63451f89731d4e 0x7dc2dc882b0736 0x4c0a4899d047e)) (q (w 0x1d944cc816111d2 0x25fc0c780a71e16 0x24c40d78893018a 0x25fc062855301ae) (w 0x5fc4a28f6e818b 0x4c2d940d7868a 0x268c449867d1332 0x3b145eb836917ce)))) (q (q (q (w 0x52606b817902fe 0x2914285811906a5 0x363c25985670ada 0x14ac1e985b70b62) (w 0xb843d28bb109b6 0x36c1e0897305ca 0x24fc4c883930b66 0x1dd40b089930026)) (q (w 0x287c3c687f10df2 0x35c4748b410fde 0x5241a48999018a 0x8861f789a2835f) (w 0x88427a86691c75 0x25540d788931346 0x6e405685648443 0x13d427c804109ba))) (q (q (w 0xc3c3e2882b07de 0x5c44d1822106d2 0x2d043f887750b56 0x266406280d711d2) (w 0x6bc44981490692 0x61c36a404192aa 0x2b626f86ef0322 0x124428a81a50261)) (q (w 0x10dc2db80df1db6 0x3a5c17487c50b6a 0x18c05686991056 0x6bc449804102ee) (w 0x1dd4384878d143e 0x25545a087f10fde 0x16ac274893f1322 0x266400980c511d2))))))))) (q (q (q (q (q (q (q (q (w 0x10606b81490692 0x16ac0bb80ad0111 0x1102056c041018a 0x26dc28183f3080a) (w 0x25cc33a84dd0fce 0x268c0a383e513e6 0x4c056811902e2 0x5241a4899901ae)) (q (w 0x2e844b940ad8082 0x2b444980df81b6 0x264c1a489990082 0x1060b080d70292) (w 0x2260bd85270111 0xd141a480df1331 0x2b60b080891326 0x287c2958abd0b61))) (q (q (w 0x25cc3f787a509b6 0xd244cc80db1682 0x224c0568955018a 0x1a6455240d791d2) (w 0xda43f88a4b0eea 0x23a457585b30cea 0x19f44cc40df8726 0x224c05680df0263)) (q (w 0x5ea056c0d702f6 0x35e1a289451ede 0x2b448d89930489 0x2f9a056c16101ae) (w 0x35e056891b1d72 0x2ec40a583691355 0x36c6b38973077e 0x19f206dc3930232)))) (q (q (q (w 0x36c09840df82de 0x104056816f1126 0xfbc04240db81ae 0xf8c74b40859762) (w 0x1ef429585b509f2 0x2fb40f88daf1c52 0x2b404289730ae6 0x224c06280db0082)) (q (w 0x37c020408581ae 0x4c5d68674815b 0x268c5f680ad1332 0x10404281e502de) (w 0x2d045d6835a815b 0x2140f28bed11d2 0x2244aa817b0082 0x39ba044c0c5015a))) (q (q (w 0x4c206bcc21006e 0x14ec4f040898112 0x287c38085b50a2a 0x291206dc6750fde) (w 0x36c25a84b1025a 0x287c0c68ea30722 0xdac3f887ef0eea 0x4c646867506de)) (q (w 0x264404483491332 0xba443880c5127e 0x20ac0f28bed11d2 0x4e020808503d6) (w 0x232c009844f1235 0x280436a4013810a 0x4c4b984db0113 0x10404281e5015a))))) (q (q (q (q (w 0x3712009c0c50b56 0x4c5f940418ae2 0x2160a5885e8027 0x4e0098a8f1331) (w 0x88c1148ed31311 0x2a0c08e8e76815b 0x1d4c3ba8ea30dd6 0x31633a87f10e46)) (q (w 0x1d54582806d05d5 0x2a4c37486eb1506 0x1dd437c8aed0f5e 0xdac1b78127023a) (w 0x19d404d82a10fe2 0x141508127018a 0x157466940c58636 0x37e03d89a681b7))) (q (q (w 0x5aa098c671090d 0x220a4c1650a86 0x8a45df400986e6 0x6461b680fe82df) (w 0xeaa06ec0dd11e9 0x1c06e41a585ea 0x1c5a0d7cac3120a 0xe6c42d41b98ace)) (q (w 0x8fe04c8a328443 0xa864058775166d 0x6bc47b8b171445 0x379a166c76511f2) (w 0xb345838df30c8e 0x6bc47b83d30cee 0xb36212876511f2 0xf4c166852b09f1)))) (q (q (q (w 0xb360d78a9111ea 0xf4c27882530899 0x6bc54888f51c56 0xbae29582cd11e6) (w 0x125c2668dd91e05 0x112422288170176 0x2a4447a806300ea 0x1df41ec42f9835e)) (q (w 0x5ac0b480311c6e 0x15c42d887c90e46 0xbac17c8ac3120a 0x23bc54882cd11e6) (w 0x6bc47b876511f2 0x204451142cd87a6 0x23dc3b288f911da 0x2344175cc35035e))) (q (q (w 0x287c63142cd859a 0x1cb2183c76b0ee6 0x1bec47b420f841e 0x23e40d78ac3120a) (w 0x2ec6f643538eca 0xd4c1f98b070116 0x279c35786271be6 0x23d456189050ae2)) (q (w 0x23dc3b288f91522 0x18cc6f940bb835e 0x23cc00e813511f6 0xf8c1f487f509ba) (w 0x13e401285cb09e6 0x16c46af8cdb0a56 0x1ef450b816902d6 0x23bc05d87190f0e)))))) (q (q (q (q (q (w 0x2b0c4828571059a 0xbac4688a9111ea 0x23dc3b288f9161e 0xf8c17c4025835e) (w 0x23d4012807b11e6 0x6bc17588d11522 0xdcc29e87b8804b 0x3761f180dc8177)) (q (w 0x37440b81a71ce9 0x2a544058775166e 0x1d9447c8ac3120a 0x23cc55181af11ee) (w 0x19cc01288391456 0x69e1508a9481bb 0x23ec4068ac702ed 0x3f0440181a711ea))) (q (q (w 0x23e456189050ce2 0x6bc47b8b0f0eca 0x2a8c33988391456 0x37ca150c0dd004a) (w 0x1fd426f84f502e6 0x21ec40b808d0102 0x200c0d388f511f6 0x1d9447c86711f82)) (q (w 0xd2c0d788f7161e 0x2a8c1a186731456 0x288c012883902e2 0x37633e80dd0542) (w 0x3720b8c395077d 0x23e40128839044a 0x114a012cb0f0eca 0xfd456740dd9652)))) (q (q (q (w 0x15a450c4173895e 0x8960578b56835f 0x2402150c0250939 0x16da166c02514e2) (w 0x9414b42eb8a7a 0xe3214bc2cd0542 0x48479d42a1804a 0x2d0c203816b02d2)) (q (w 0x16d2166cc7f08a6 0x2b4416642f9895e 0x2fa2166cc7d16ba 0x1c53842118422) (w 0xa8447a80251202 0xd0e2d68430800f 0x2a601280a91201 0x287c2d88abf14e1))) (q (q (w 0x24042fc86750fde 0xf84126434b804a 0x23dc336890315aa 0x159c0038905113a) (w 0x9448080a90696 0x23ec15088f511f2 0x944808a73052e 0x9362a885bc8153)) (q (w 0xa5e15b82bd0bd1 0x22742c7824d14d9 0x1c48282a111ea 0x1e01289010152) (w 0x1414054c02907fd 0x24040038a70849b 0x34e40544007804a 0x962b989b3024a))))) (q (q (q (q (w 0x2a625983d51ae5 0x1402150c3910dd1 0x1f9a15bc6e5056a 0x128c02c434b9db2) (w 0x3ae42f989a880b3 0xd6e36b8a8086a7 0x3a3c2da8299091d 0x73c6528c5d073e)) (q (w 0x1dd44f38a1f10ae 0x326c3f887e70fde 0xe540b741cf8736 0x287c76d89b482df) (w 0xa6633a87ef0f1a 0x32521c6c5c91bb5 0x1fc4085872318ae 0x1ec14c8b411632))) (q (q (w 0xeae29b89648533 0x9121dac6d71509 0x152c4f743b78676 0xf962cf8c8087b3) (w 0x1a1fac14b1ac9 0xcec18a44059282 0x1e0c201443785f6 0x25cc24389648807)) (q (w 0x8b466082c88883 0xb061d082c10c56 0x2ec2164c40d087d 0x15e449243a19356) (w 0x3c92206c1230746 0x122a226c24f1bf6 0x129c0ec448f8b42 0x19bc4b3449183ba)))) (q (q (q (w 0x129e69a8006893b 0x30e12180c305b9 0x218a16ec01310a1 0x256a258c5350a7a) (w 0x29e428844c58cde 0x14164e6896a899b 0x1a28ac80712d1 0x146e33e8347868e)) (q (w 0x243427984dd06c1 0x18cc5028c1b0a56 0x15c46ee86270c8e 0x1b3436c891d1222) (w 0x246c33b85c9121e 0x106c2468d648a87 0x228407d87dc891b 0x146c26d848d08a2))) (q (q (w 0x284c5ca40fb8b92 0x150c5d485c901f6 0x3ee33b86d31236 0x8547ae84e713a1) (w 0x11463d8865a842b 0x1a246c4dd13bd 0x2ae4010454381c2 0x167636f88428ad3)) (q (w 0x5a07dc54301f5 0x146470343ed87da 0x19c44ac45198d16 0x16e669c84828b5b) (w 0x1d42098c02f0261 0x19c446d45bb86e2 0x1bcc40f8ada8b7b 0x17ae03d892b0232))))))) (q (q (q (q (q (q (w 0x183e46d867111d1 0x15362a6855f19f1 0x174c08089c5117d 0x191c1498b450ba2) (w 0x4062e48ddb0c6a 0x28b2324c64b088d 0x10e61e984391f52 0x2eaa345c13112e9)) (q (w 0x2a3c003469994fe 0x2d1479a8baa8d87 0x28b427488cf0c6a 0x191c51646df800e) (w 0x10e459882928dc7 0x1b8c33c830b0c6a 0xf4c45588ad0556 0x27e4475807b18a6))) (q (q (w 0x1a2c46785c9145a 0x1b7c4398957000e 0x1b0c42986991302 0x298413786488557) (w 0x103c51686770cfa 0x3ec18d868b0556 0xaae17f831684df 0x28b433b86470ba5)) (q (w 0x9be137803f0b92 0x5dc05e8081079d 0x10e62c38cba817b 0x1dcc349829d0785) (w 0xdc438d87210ff2 0xb9c5be8d548c93 0x6461c581908d17 0x211a34cc9e70efd)))) (q (q (q (w 0x18f438246df8eca 0x1b7e36186de8c7b 0xade2ed8627056d 0x32721d0c3a1000d) (w 0x282c13746e3828e 0x3ec42285c90f26 0x6aa374c6c30dbe 0x2d3c58641ab8302)) (q (w 0xa4c17e8b311c5e 0x27f40038ddb0c6a 0x12a436185c91be6 0x1a9a36fc6e90dbe) (w 0x152426e8e07061a 0x2aec42846e98d06 0x32ec5d846df8dbe 0x1bde55d89648de7))) (q (q (w 0x1b7a37dcb371041 0xc6c53046df8d86 0x9ba382c9f901f6 0x1b7c07d88111586) (w 0x1d4655d84410b5a 0x110433b86d9175d 0x1c38287511576 0x1d460958d8c8e0b)) (q (w 0x11123aac3731709 0x3b7a3c1c41317f2 0x3c323c9c4cb0c96 0x1d443c247b1802e) (w 0x34c18b8af706d2 0xc6c048803703fa 0x1b7c07d826f02c2 0xdc40887c6806f))))) (q (q (q (q (w 0xc6c0af8ddd0c6a 0x9bc36f816101f6 0x25a40048866806f 0x1ec42ad8037046a) (w 0x9bc2d387930892 0x35bc2058abb0d9a 0x136c26f84ef0f06 0xc6c334866509ba)) (q (w 0x19dc4fc86df01f6 0x1f1c64b87ce8013 0xde1f983cd0fe6 0x23a2004c009153d) (w 0x1d9400440919e3e 0x17ba004c0070e0a 0x13e433284dd1986 0x172c4dc808b09e6))) (q (q (w 0x3ec18d89f91c56 0x103c209803681a7 0x242e58e2b01a6 0x1b7c07d87050eca) (w 0x191c4364009800e 0xf3418486770be2 0x172c5ad87f307a2 0xc6c5e284f281a7)) (q (w 0x34e06989f901f6 0x1a6c6ff8ec90091 0x236447488150322 0x4ac18d800511c6) (w 0x18cc65d844a8093 0xc26334849282bf 0x307c27984dd02bd 0x32ec27c415f81a6)))) (q (q (q (w 0x34c0af841909ba 0x1d5443240d389e6 0x34e3b280d282bf 0x1a205c37310c9) (w 0xc2c28c40d381a6 0x21b46f083610526 0xe342e486350c8e 0x8d41118b2286c3)) (q (w 0xd846f985f110ce 0x9bc53b80fb0b92 0x19f455d86770d9a 0x112e00380d30eca) (w 0xbfc26f8d7b1c0d 0x3b1c28087f30516 0x237c5128e9d0c66 0x172436f80fb0636))) (q (q (w 0x37cc31983608927 0x19dc366867d0926 0x30fa1b0c76513f2 0x156c1b044938256) (w 0x34c225855d0a96 0x2ebc11a40d3800e 0x2fe38180be86c3 0x112e10f83ed1159)) (q (w 0x2ccc22984af140d 0x31cc18d80051652 0xf041728a6889df 0x279c3b9839d0d6a) (w 0xc6c00287190e42 0x4742774501872a 0x22341ca8501192a 0x119c4418879110a)))))) (q (q (q (q (q (w 0x81410f83f10f6e 0x189c3238de71bc2 0x27e436f8df30af2 0x19dc366826f01f6) (w 0x25ec41244ef8ace 0xf401c811903aa 0x22b4005864f0ca2 0x1edc10f844b0ba6)) (q (w 0x22e42b389fd0b92 0x1d94277839511be 0x9bc07d89f90dbe 0x1a62005c6770d9a) (w 0x6441728719056e 0x48c2c1835702d2 0x237c03d800b1112 0x1d94277894b046a))) (q (q (w 0xc6c4fc86df1576 0x3ec33b86cd04de 0x1d941b0400b8b92 0x2fe40eb40399576) (w 0x19040e083cb1cd6 0x46412a41c18b52 0x287c2d881c11afe 0x202417486f90e46)) (q (w 0xe5435a88011016 0x7061f8847d007a 0x70446d8c1b11d1 0xc2c18782931662) (w 0x379c6f08205043e 0x193431a864b0c8e 0x2c01c8df30c4e 0x19f455d876513fa)))) (q (q (q (w 0x1b3413789f90dbe 0xe342e480fb0cee 0x189c080815e8017 0x3ec36f88111be6) (w 0x1bfc33b86cd04de 0x1c004800b0882 0x11045d78abb01a6 0x34c3b28abb0016)) (q (w 0x2db2004c0070012 0x743d8400b8406 0x2a4c09384708073 0x3ee69185b081a7) (w 0x15e41d18af309b1 0x57e18285688203 0x142a0e0c22319d9 0xa820eac4e302a2))) (q (q (w 0x113419742038716 0x37a41d38b530156 0x2cf41228b5502aa 0x79c17d80091132) (w 0x95636988e8840b 0x3e3a137c1a51b3d 0x19da150c81516ce 0x3c5212ac68f04aa)) (q (w 0xd7434642b78b32 0xc2e26d862c860b 0x2e4a1abc67b000d 0xe8e33683618cde) (w 0x1b8a225c66109e9 0x2c6c22944098812 0x13664fe8b08889b 0x18343cc828704dd))))) (q (q (q (q (w 0xa1e44c879f03ce 0xefc1e082971525 0x33c10d8198852f 0x93c0c080270516) (w 0xe6419a81e31526 0x2d0c3bc82970712 0x3cdc1ba87490f22 0x19cc0b088e311aa)) (q (w 0x1fc43ba848908be 0x287c3c687e70f96 0x216447086750fde 0x125c25182a1050e) (w 0x122c1f98415082e 0x19d43f7878d02b2 0x60626d84e90b42 0x2a740728055107d))) (q (q (w 0x73a072c059015e 0x2afc19441998af2 0x13fa0e7c00911ce 0x236c27c83d30686) (w 0x14ac0e788dd0cde 0x1fbc3c687e7136e 0xfcc00488e70cea 0x5ac0188116839f)) (q (w 0x3ad43868407086a 0x142452d41179916 0x106c6388799050f 0x236c08b88dd082a) (w 0x1fc439188e311aa 0x12cc2d887e7136e 0x67450f81cf0b6e 0x239c33a87ef0f1a)))) (q (q (q (w 0x19bc00383f30012 0x10d208bc00911ce 0x352c1e98cdd0436 0x14fc51a88eb19a6) (w 0x23541b48091194e 0x1e341f9889911c6 0x106c20a84b30b62 0x16dc08b866f11b6)) (q (w 0x19d43f78a1f039e 0x45e0b0800911ce 0x23a429f80e1025d 0x1c08b8a7b0cda) (w 0x2447388791132 0x23743368b9281c3 0x239c33780e1022f 0x32a40e440e18012))) (q (q (w 0x38473488eb0c62 0x287c0e785b10ace 0x2447386750fde 0x22642ae8ad481c3) (w 0x1fbc50f82cd11b6 0x66447587f10e46 0x73e33a88d511c6 0xf8456a8a67056d)) (q (w 0x14ac0e4821b9132 0xfcc4d988dd0b62 0xb3446d87e7136e 0x1fc439187ef143e) (w 0x238c33a819911d6 0x3cdc3a642b791aa 0x73c11888590e6e 0x178c474804b0586)))))))) (q (q (q (q (q (q (q (w 0x15b43368d910bce 0x235456882b70ace 0x38447083f311c6 0x1f2c3f887230df2) (w 0x19d43f78a1f0fce 0x16143568296839f 0x2162118cf370f22 0x237426d823114aa)) (q (w 0x178c65c88db1726 0xfcc47188d50cde 0x1f9c3e587f10eea 0x23a433a87ef143e) (w 0x1c29f88eb0ad6 0x21e407088e11132 0xd8446e88e9039e 0xcd40c0826a8463))) (q (q (w 0x23ac1c4812f0232 0x331410d82971cee 0x2de429888db0f22 0xfcc0b088e311aa) (w 0x3844708673084a 0x1f9c3e587f10eea 0x237447481cf10f2 0x16c42958e8f06c2)) (q (w 0x287c11885b5095e 0x1a403886750fde 0xe2424f81de856f 0x69405883c11e2a) (w 0x2ba407680e705be 0x18c15b885903ce 0x109407080591132 0x1e3415087f10eea)))) (q (q (q (w 0x23a40e7887907e6 0x16d4256836111ba 0x19d43f78a1f0462 0x13ac66988da81c3) (w 0x38421a816b07a6 0x237411885b10a56 0x1fc439183f306c2 0x19d43f78a1f0f1a)) (q (w 0x136c0cd40e18cda 0x13a4728811681cf 0x66e5ee81c8822f 0xed20e4c3ef0f31) (w 0x32ec6f341cf899e 0x206c35f41df8c2e 0x168c57742318c72 0x23a407385bc8543))) (q (q (w 0x18c67e8b50856f 0x1144758879135e 0x226446a812b0512 0x2164003800911c2) (w 0x215c69b88ea8587 0x814189887906d2 0xb0c469833d05f6 0xfe46d688150162)) (q (w 0x216425682c511b2 0x244708d5f0b6a 0xb0e46e8161000e 0x46409587db11a5) (w 0x26dc69c824c866b 0xb0c3e487bd0e46 0x119c19a8dff11c6 0x237400488e1000e))))) (q (q (q (q (w 0x93469b8b9e849b 0x122161c2b711d2 0x319c14a80b7171a 0x22643668e231a86) (w 0xb1415b88dd08ce 0x21e45cf85670ab6 0xcf4469824d0ae6 0x237400388e90586)) (q (w 0xa5461240b7856e 0xefc1c48f090d9a 0xcf446980b70122 0x2e7c2b787910586) (w 0xcd46ff824d0ace 0x237444c88e311aa 0x23a423382b7000e 0x9365478836816f))) (q (q (w 0x1a05bc007016e 0xffc281424d849a 0x119c4718859020a 0x23a400488e11bfe) (w 0x2caa161c2b711ba 0xb1446c869b1922 0x5940b480290586 0x1c7412683351bfe)) (q (w 0x2dc3b5876f136e 0x23a447188d5000e 0x238415b88dd08ce 0x14bc0d740b78012) (w 0x9362b782f8835f 0x183a15bca1f00f9 0x4c446e40b7816e 0xbec5aa8a568587)))) (q (q (q (w 0x23f21a1c6cd067a 0x3c521b0c45f0b32 0xffe28b83b58b42 0x2e2c4ea81510391) (w 0x2dc110887907fe 0x183c3d2852b1762 0x1a0a8cac311d6 0x127c04541c985fe)) (q (w 0x2dc28b8f150932 0x23846e188d88117 0x2374295808b0012 0x19f2045c56702a2) (w 0x21e217fc6731456 0xa2402288eb0b4a 0x14f433e833d11a6 0x13cc26e8a031e2a))) (q (q (w 0x159c00488e111aa 0x1c17f8837066a 0x237405b88e90116 0x22e47485bd02a2) (w 0x14f40228b7111a5 0x1c17f88371c4e 0x2ac2022c87911aa 0xcf410243ff9b8a)) (q (w 0x2b9c4d788d316ce 0x23641fc88eb173e 0x20dc46e800911c2 0x18dc2638d80840b) (w 0x234a20ac8990d9a 0x205434580490686 0x236404588e91132 0x3c5420a815111ba)))))) (q (q (q (q (q (w 0x20dc19a820505ae 0x11405b800705fe 0x216429c815111ba 0x23a429a88db0a7a) (w 0x14d446d852b1bda 0x123446d404991d2 0xb0a102cf150586 0x35c6db42c382a2)) (q (w 0x1c515817f02f2 0x5fe3668e5681af 0x236c0e28a5901ad 0x3c6a06bc19d0ce6) (w 0x1b340bf86bd1792 0x22645018b9f0c6e 0x1c19a841591ba 0x81416180d7106e))) (q (q (w 0x23740458045016e 0x35e02488e902a2 0x1b04469838901fd 0x226434386cd0686) (w 0x8145cf8a02840b 0x11419a84151e2a 0x2ecc097420591ba 0x23ac5cf8d1d0712)) (q (w 0x1c102883718aa 0x35c04888dd008a 0x2dc0a8808b0092 0x44af404591d2) (w 0x17e45f140499322 0x17841a5408b87f2 0x2f8c3f389e70efe 0x246017895d0cea)))) (q (q (q (w 0x1d6405bc379000d 0x1b5c47f8f2701af 0x223c27d82890a2a 0xbc458895d0122) (w 0x227c0e985148123 0xe54191876315fe 0x246048812b09f6 0x1a097c37d000d)) (q (w 0xd2400341518426 0x81618a800683a7 0x1a109c9a9000d 0xcf400342c38626) (w 0xc5618b80068627 0x1a18bc319000d 0x85c0034319868a 0xcd619c8006842f))) (q (q (w 0x1a19cc33b000d 0xc3400342fb85f6 0xbf617e8006861b 0x1a19dc377000d) (w 0x87400342198432 0x87e10f8006843b 0x1a187c30f000d 0xdfc003433d8702)) (q (w 0xd1659d80068687 0x1a1a4c7a3000d 0x2d14003434b95f6 0xde659e800686ef) (w 0x1a1becaab000d 0x2d5400342a5854a 0xe0656e800686ff 0x1a20acf93000d))))) (q (q (q (q (w 0x2fec003441b981e 0x128e5fe80068933 0x1a275cc71000d 0x345c00344ef9136) (w 0x1406687800689ff 0x1a281cca7000d 0x32b400345099a86 0x45608a80068a33)) (q (w 0x1a264c4c9000d 0x28e4003453f9816 0x15ae37780068ad3 0x1a2c1cc6d000d) (w 0x294003458595c6 0x169667e8006814b 0x1a2d4c625000d 0x3ae400345bd98d6))) (q (q (w 0x179e4b780068b97 0x1a307c917000d 0x319c00346259baa 0x192e5c780068c83) (w 0x1a33dcf71000d 0x3f64003468b9ebe 0x1ad652380068d5b 0x1a089c113000d)) (q (w 0x190c00346bf96d2 0x1b7e6cc80068c87 0x1a377cf9f000d 0x10ec00343118622) (w 0x1ce03980068877 0x1a37fc7b3000d 0x1824003470395e2 0x1b1e36380068c13)))) (q (q (q (w 0x1a134c269000d 0x292c00346638cc6 0x91612280068e0b 0x1a227c44f000d) (w 0x376c003420b8416 0x81e10380068e1b 0x1a213c427000d 0x4c00343418682)) (q (w 0x1cde73780068027 0x1a1a9c353000d 0x2dc40034437886e 0xb7616e80068e93) (w 0x1a1dbc3b7000d 0xe3400342ab8556 0x1ba63748006871b 0x2572003c309000d))) (q (q (w 0x383a184c9630012 0x1784067474d8b92 0x197423b85d88eab 0xbc44244778c32) (w 0xbc44347838002 0xbf43354793910a 0xcec18a47a38d12 0x337c4a9433b85fa)) (q (w 0x16ee1b685ba8f63 0x16e2109c3390425 0x1dac3b789b70e3a 0xefc3d68efa8b73) (w 0x15c43c88b430b72 0x275a3d9c53b0a62 0x1d2c50b86e71506 0x332c3a9838f1df6))))))) (w 0xc1c5e383bf0f5a 0x183c5710f66 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139102516093015),(1,14295834787),(2,1491011),(3,130306289475772),(4,2040039),(5,4503227309703474267309133080502280),(6,1585320401323089951),(7,25389877308237277976117252),(9,16912687228),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,6789122479182965882896),(18,56830176156968597781785874137180528665),(19,15975150599754777567237),(20,153933305790469),(21,1589821251701121029),(22,84634842762101855451463685),(23,16979255381),(26,515044718053547161499015979150),(27,4685791280266009529418188837019673),(28,981900731069595794),(29,8117414159882596360325),(30,116561655931021),(31,139649050722388),(32,15237582618668124790857),(34,1135044006570106920),(36,558512881428783188),(37,1261048030455603207),(44,126457260597391),(50,3568500365629886830936668127471297031057850372),(53,89464347903039054343880711),(57,129757540425861),(62,1585320401322975249),(63,2576128490155799620174094440710188),(66,7933005276386017091719),(68,623989487578789411658071769238),(69,4464575984432985858073),(72,626461740363005135755424489497),(74,3837202013051022352392),(75,89464311009554755215458329),(77,572023680109346871),(81,900812294652559497),(82,11342651539),(83,15101239501),(84,812120101421570639296444309529),(86,9408974452871380934695),(89,16980386005),(90,71334740861516989435453573),(91,16980091067),(93,563003285104361501),(94,63776814450411633946804369),(95,14462598659850004193286),(97,71938096854073946101915783),(98,38387859362269052805554201),(103,812186592599899355134134648836),(104,122060220833815),(105,381133864703174556804201245064295560175634),(107,17181941947),(108,9298167936577825177756),(109,1139528917520515229),(110,46525130010744942251767835077227503641),(111,29319919527911915526496276),(112,492750914984585657365360345113),(114,569512871704852527901645709457),(115,14430150861),(122,3468235600881009205267),(124,1153060609673781417),(125,4685968444013859799102),(126,1139534965237276850),(127,34088887443478),(128,572010484359159839),(129,118209782169747),(132,17114652807),(136,3800421132487614603289),(137,77078356174452272410312866),(138,12617851033),(139,959377232823787560),(141,2454434027395512070339127830323204),(148,89464975092337560468619289),(150,1585320401255981085),(151,12684992669),(152,712789),(154,99135717629532080812924953),(155,14093884489946221633567),(156,8781690634858846077128),(157,212945636025492529259076435972),(164,123622995624126564679229460),(168,11611218085),(175,1017926779175133331),(179,10330559509787341668357),(182,8523386671083044487305),(183,4685968447862754172969),(184,175930383761463),(185,31435650401716857226207240),(190,9371981927318366920809),(191,1148554808070226079),(192,19641303562781860783505732925720675075697578147865),(198,175926021529617),(199,15101288661),(200,68723436609558),(202,1013428127148482695),(203,548888),(204,13909417047010304344095),(205,8301994215349924339752),(207,7181353014),(209,812155164550547053439955288072),(210,102266460979345),(211,4685909891718528180241),(212,1153061709118496990),(213,10478448742390829391884),(215,563003285842878534),(217,118211594543254),(218,16980287689),(220,1004372542402297918),(221,8080633258977015341196),(224,140203236311079),(225,168797668231353639991157475904853425307652),(228,1466515),(231,139103322226893),(232,175926021693485),(233,16711622809),(234,122060220391571),(235,67405289081771194986889352),(237,8301967165713808564359),(239,1139537713949221070),(250,9408852909568585605265),(255,130857387614409),(256,170982581846071),(257,1751958533391704108),(258,12349489316),(259,16980000941),(260,16778936483),(261,124258572861613),(263,4612154417530397589509),(264,6004316231099708645009395449651204),(265,104465886814358),(266,77380587548285639792599202),(267,11342749829),(268,1384613),(269,77078356043844036737695784),(270,1417381),(271,1351813),(272,69825498677279),(274,7674624745370176069774),(279,463910897484767239),(280,9445881521099062771887),(281,10847144907794660253702),(282,138555176222816),(287,905309847033135249),(290,12349530262),(293,819750800968704134),(294,1585320400987480137),(295,1035923583082487942),(296,1035927981531652230),(298,139104932397096),(300,69521425950599287018160262),(302,1148555357825917087),(307,8486403077402872586264),(308,1139477233359724617),(309,1035941177416278183),(310,11990775497364351410180),(311,62871005538427247334113413),(312,7896161296493316399129),(317,9150296695277598482455),(320,77076954032733892203765910),(321,37480611392548597035008028),(323,968391031698727045),(324,4685936918815998140441),(326,1148557008301383839),(328,122060220833990),(329,102266259734690),(331,8194979941661379930896468487421981),(332,172883549119465925126365042250046454865945),(335,1148557001321414753),(336,9445881501853313941663),(338,1153060605177241773),(339,8338919220998489505949),(340,16643711061),(341,12617810067),(343,138551887863880),(344,136353669906519),(347,1932097572630503441),(348,2150098843603495085129571208699910),(351,5679290115979549802650395551670280),(352,1052357243690982083009507156015),(353,12617973938),(354,117111747322013),(355,262463237855234218180017823750),(356,936862535437025415),(358,7140101458947501073167453675315225),(363,1148538315798208669),(364,4464440867097980248089),(365,7647018130941633363885791709044761),(366,16912449560),(371,175930249420817),(373,1585335794821365789),(374,114362699776135),(380,1585320401457242185),(381,1499315),(382,1532083),(383,16711360552),(386,1144052860663316669),(387,21103644608692004916113428338297774105),(388,116556286443604),(389,1013428127954231497),(390,12685041829),(391,12685090981),(392,1148557008704037026),(393,16711622839),(394,12617924772),(395,12617973924),(396,12416524441),(398,1022571721747150195295640870967),(399,3800308532600855928854),(402,170435509936150),(404,116559507824680),(406,4685968447312595968073),(410,12416639145),(412,12416639129),(413,12550701213),(414,16980091037),(416,101167352037526),(417,16980091053),(418,103366442541220),(419,16711622825),(420,136901815623844),(421,101167351980182),(422,7010587004609718640775),(423,1441220602986995729),(425,855785096552325206),(427,17181909145),(428,139103322153120),(429,139104194666704),(431,1139528367697231896),(432,1148544363515273416),(433,314466089565865014876189204505),(434,140204712927439),(442,1585336894333083677),(443,103915527094429),(444,16711606436),(445,1139514621251829917),(446,17181909175),(447,12349489325),(448,139100905914530),(450,544992733543342097),(454,1892525),(459,6490680590218210865775342847918111),(462,1720444884026351671),(463,1720444882952609823),(464,968391030490988678),(465,92367097618472),(466,1585407273546293342),(467,860288145685758111),(469,9298113844446847803421),(471,1148522920622260386),(473,140204712976559),(474,67405658192317795200655400),(475,12282175638),(482,628933990896997336276363714585),(483,9298194951023394496617),(484,1860056470931300377),(485,887298196832829572),(486,896305396087570564),(487,950348591616016516),(488,124804368744580),(492,8080633274370245255325),(493,1459212463857246212),(494,3579082721601572380689),(496,140204712845519),(498,9408956492909435781240),(501,71334740884036637108084869),(502,119860593467525),(504,954875284611965060),(506,1040449725516685447),(507,108210962388052655999623236),(509,423386198627786759),(511,3800452665382795722812),(512,113949781466451338357882935),(513,14942250052158476574726),(514,140204578373788),(515,14647043593583743614985),(516,968387732828315801),(517,963856090553565245),(518,572010482681241625),(522,139650326257814),(525,101167352111254),(526,1035945575865450695),(527,1139547059529613432),(528,1035941177416278150),(529,99135754459968181027012613),(531,1071986469190140086),(532,139103322153129),(534,139103322153166),(539,12282265753),(540,8302039254097997709509),(541,1148557007429116066),(542,105016045478050),(544,138552828133500),(549,16846069956),(550,17614096571487847502513097820594167829),(551,100616186880153),(552,77380034145971125624447158),(553,15053020595190753755202),(555,923326993851793540),(556,112713432334472),(557,436900847075950640),(558,932334193106534532),(560,5571380628855558709256),(561,986377388634980484),(562,127008694264009),(568,1002816059322052934992117514246),(570,126034501605920164077404172),(571,140751247114404),(575,138552827387990),(576,138552693170260),(577,983009019209995691254937231378),(579,138546787311701),(581,8191322758108935544991),(582,14698586269),(583,7933045821429597528223),(584,7637807818416556556438),(585,4685909894469454848025),(588,124807187726500),(590,139652204839033),(592,1135043455338201220),(593,15235219620),(595,9445872513896452309154),(596,1335320),(600,954848891298914397),(604,262470492148165809933201719312),(605,262472305868950137102397882384),(606,8302003220902126739618),(608,71939277553794800009076881),(610,123159530381408),(612,118207836004499),(614,549711271832923659125763883158),(620,7933032306780410945641),(626,136353669947512),(627,1139537714150539464),(629,118208171581587),(630,1148544913740849359),(631,12282306693),(638,69521167673658756234920070),(639,1148557008100057250),(640,17114833069),(641,1116996072956526744),(642,1139537163924217958),(644,77380661294716891050533021),(649,16980386011),(650,1139533865389334624),(652,139104261480615),(653,2039977),(655,140204712419449),(656,628949711544910372415047532730),(658,16644735101),(659,14295834771),(660,4464580466589988847624),(662,7647018130941633363885791708913672),(671,12349489285),(673,1892535),(678,9335047913376740253780),(683,58488567378209363114513462012817031212),(688,7785431311701242953865),(692,17114833053),(693,115459056910483),(702,1540281106178498585),(705,1499305),(706,12349530276),(709,9445746396066267529375),(718,1121512867729408024),(722,9408636703797029347473),(724,16980385949),(726,117661972275286),(727,12987079838376689000521),(729,544992733543456799),(732,983021410957995747572787159065),(733,1842040974185308206),(734,100617059246230),(736,54500457405776322641773450942004379652),(737,9150598491986426708088),(741,12282175621),(747,923348437818286216),(754,1040455223410835663),(755,76473819184913245789241494),(757,532377689335602946719101558809),(758,1139534415615606868),(761,824242854582845526),(763,1040455772629491847),(768,31133049917342388060495894),(769,5054687129612434219030),(772,14295695493),(773,7342659925882862485639),(774,549710363957796167558068674705),(775,139100503122073),(777,558506281070346284),(778,200118431744044),(784,1013428127954034847),(786,13154844841),(790,1013428127752904905),(791,9445795929614452318384),(798,9445881510652964102334),(799,139654620758101),(800,9408623198495906717853),(801,1148554256703496312),(802,1144045712428351662),(804,154489773064237),(805,12617965737),(809,1153045213960839328),(817,141304224768184),(829,828757999954968733),(837,139100570288285),(838,1144052860663316666),(842,139654687866976),(843,120960574595205),(844,227057674862647),(845,436896997912944662),(850,968375087236694163),(854,139102516609181),(858,9408979012007419461791),(859,1157563659545428159),(860,120960709206217),(863,139100570230931),(865,2039961),(867,140204713124023),(871,17114800353),(874,9298167939327208341660),(878,1751936540138848260),(879,1148557008703864991),(880,4612122915425703157785),(881,968387732626989209),(882,4095636594410358423596),(883,1787965337157812228),(884,9335115477817384149157),(885,1823994134176776196),(886,1842008532686258180),(887,15168249989),(888,1878051627853185044),(889,119861197578446),(890,76775054655261157344133270),(891,136903425753172),(892,3547447),(893,96721887637245757793689641),(894,7932987261437885997188),(895,1153060607593136290),(896,544992736026787920),(897,12349489213),(898,12617973907),(899,3481873),(900,3547409),(901,160531986292740),(902,1851565),(903,108313439338637),(904,140204712517791),(905,1445712109395959849),(906,1153061707440578750),(907,572010485298987070),(910,3449113),(912,3514649),(913,3547417),(915,3350811),(916,29319587378408007435190284),(917,3547421),(918,4612154417530397818888),(919,3547423),(922,3350821),(923,14161477796),(927,13023869716791220813832),(928,3481897),(930,3547433),(931,1769972931565568044),(932,2039991),(933,1783483730447679532),(934,127007083233413),(935,1819512527466643500),(936,963857185367072791),(937,1261030437598470149),(938,54504919602747258523345471454717214724),(939,123709756727446),(940,140754468438203),(941,163286000001062),(942,572013781551865897),(943,8117414157133750182035),(946,2040033),(947,13208337187766832390185),(948,1002816059063748984961352482820),(950,563009333223620637),(954,3547457),(955,628940642055373859503874424974),(957,3318085),(959,210015244632119),(960,1148544912935469256),(961,1139497575264215070),(962,69823015346198),(964,3449161),(965,549700692145365843257385468049),(966,3514697),(968,14942340130748496445506),(969,1139528367697281054),(970,1148548761762881695),(971,1135011021490192539),(972,756685010740740136),(973,900800198816596040),(974,954843394345042004),(975,959367336615452819),(976,1010196854899879905402200621122),(977,140202900865211),(978,14765711573),(979,9335169517714511872120),(980,7822131103828367581207),(981,1148541614467727495),(982,175924880678941),(983,1396185707164606511),(984,84633957858870501090467860),(986,1134987379439861884),(989,1143994578694602878),(993,999917328669073543),(994,175925887311889),(995,963850593599782998),(997,3383655),(998,734167012603887740),(999,15503483006),(1001,887289399934484601),(1004,1139528367697477686),(1006,819735405523927094),(1008,31434764813871285134458897),(1009,1035908187637710950),(1010,684627416702812184),(1012,31435650401709160040374280),(1013,1121512867796861012),(1014,89471284018418509091504132),(1017,1008886589873487968),(1020,3416445),(1021,828762948696744071),(1022,16980582584),(1024,572017632124321840),(1025,69824827285535),(1030,725163654659670032),(1031,8301967182756440096913),(1032,572010484828921881),(1033,1153061706769506511),(1038,4422080338314117699579800034803847),(1046,14295793811),(1049,6490633536406168386434417777876998),(1050,140204712624301),(1054,140204712976574),(1055,1035942826683719814),(1062,12130544221903226470881691335905116169),(1067,175930383761439),(1082,572010485164466207),(1088,711649014467035166),(1099,9408979002109734609058),(1105,139103322210492),(1106,123708548259973),(1107,14698586313),(1108,1117012568181407864),(1111,1040449724912705683),(1113,6004048852978029629298392831410212),(1115,954875284611965093),(1117,139103322087600),(1118,17114833084),(1120,1148541614467752086),(1121,9445881521098324369567),(1122,1153045214564393105),(1124,1507491),(1131,7268841412844082880644),(1138,9408807852129016660127),(1144,9150409303414520447096),(1151,139103322054832),(1155,17114833116),(1156,170430141227039),(1168,123709488275613),(1170,572008833883758614),(1172,819741999438700567),(1174,9150661540731674001528),(1175,1153035866635477154),(1177,10920940906132227260433),(1178,210015244632123),(1179,140753462108365),(1180,8032705751221024315005589015511069),(1182,1116972980930379896),(1185,8228216247906159075487),(1192,954843394345042045),(1200,1135023664128901252),(1212,14942245541958624911366),(1213,279245718563242001),(1218,10920940888539839766533),(1223,69521167673658756302053526),(1227,59847953106111429574983815),(1231,175925887426591),(1232,117112082825309),(1234,194065480204296),(1238,1720444883153903647),(1239,3468379737509561810952),(1240,3579060201952221798408),(1242,8032705751221024314995693410861085),(1243,3383639),(1245,8486403093895547002934),(1246,3383607),(1247,2547993),(1248,154485544902678),(1249,71939609054679745840750600),(1251,138548666638360),(1252,15503827145),(1253,7895967656007152246870),(1254,1139537157682937943),(1256,140754468946140),(1257,140754468692181),(1258,122060220833927),(1259,423386195406520339),(1260,1148541614333091997),(1261,61964864567030738534408327),(1262,16846127317),(1265,1585335794821341257),(1266,544975691247484969),(1267,3383679),(1268,689133764974657566),(1269,7859114703555652665491),(1270,15168282820),(1273,117112082866309),(1274,17614238573113873849913672600012554271),(1275,130306355986516),(1277,1153060607123661005),(1278,15503909071),(1279,4464580493531446583313),(1280,120410952949910),(1283,4685968444013859700798),(1284,140203236532443),(1286,83021651435551),(1287,9408668240540568117398),(1288,9371914350785645805694),(1289,118211795525765),(1290,16980394180),(1291,1261055727171215367),(1292,436900847076171846),(1293,467994533489602041545992814728),(1294,127008023060646),(1295,3514721),(1296,2892097),(1299,140754468757692),(1300,7859051652060552429701),(1303,999917328266420359),(1304,210015244501047),(1306,9335047913926496157736),(1307,176475777458214),(1310,163281637924902),(1312,140754468700348),(1313,8301994201055870820505),(1314,262470492037476332793191841836),(1316,7932928714643804070023),(1318,7933005284632488460420),(1319,139099496185896),(1320,4685864846374794895368),(1321,986406527840805011),(1322,139102516822173),(1323,9445881505702342918306),(1325,120960709206149),(1326,139098422444056),(1327,1148544913673683120),(1329,3837386676580274069545),(1330,968389382095757447),(1331,140204712829133),(1333,77078282337941328869294242),(1335,138551150108828),(1338,4685909891718998056985),(1339,1135030266232430748),(1340,8043748802220925706402),(1341,66527433310268),(1342,123314344747336099095494722),(1343,16980582625),(1347,1148541613997547673),(1348,9445881522747390787746),(1349,8523395679382683246727),(1350,1144045712428294318),(1353,1819512527667970077),(1354,1720444883154165815),(1355,17114652870),(1356,20871364668),(1357,270242367599198216),(1359,14295908553),(1361,136901613240344),(1363,2693494877130267500566),(1364,77078245336349749439611014),(1366,1121512867863625752),(1367,170432825581606),(1369,69823015346214),(1370,2629929),(1371,124259109773476),(1373,2072825),(1376,175930249445405),(1377,2089209),(1378,3449175),(1380,175930383663135),(1381,4462662491399397460933783316930568),(1382,31435650392705809278091272),(1383,31435650401713008532832264),(1384,1585320400450560031),(1385,176480139534374),(1386,1148557008100360354),(1387,210560637919270),(1388,572008833883758630),(1389,31435023117833409453539336),(1391,3449129),(1392,29319587400947447055491097),(1394,8486403079601895841820),(1396,1139531116677685405),(1398,175930383720496),(1402,69825498578975),(1403,628940642055360348704992313486),(1404,4685909874125201203225),(1406,74959046177398833338679416),(1407,3514711),(1408,1585336894333091927),(1409,391851652166107144),(1410,544992731194359816),(1412,1035937876733272169),(1413,127007015370806),(1414,116558434115608),(1416,188570405363750),(1417,436900847075967036),(1418,140753461969069),(1420,544975689837912084),(1422,16980394148),(1423,7563953288127307718796),(1424,257515709381291302889053274120),(1426,153941761531912),(1427,5152323844186031364923433679986828),(1428,123622995615123215393153049),(1430,1261030437330010129),(1431,31433842382079911780335624),(1432,1017933926738911410),(1435,1441221703438245905),(1436,130857722060849),(1439,31435650392705809278074888),(1440,206716306792489),(1441,14610298737421724516418),(1443,141303955308668),(1444,16980148388),(1445,75566055071195379098968221),(1446,1148538315932352583),(1447,1040451374985887949),(1452,227057674412070),(1453,14765695109),(1454,1585320400853246025),(1455,71333560125763489279221905),(1456,247718872306884616),(1457,103912372101158),(1458,3579091739247999639577),(1459,756683907134595081),(1461,93695551328666361425813529),(1462,2287643984011888607240),(1463,12102005474083973177412),(1465,14508622639546173006970888),(1466,154487222747158),(1467,8523382168584002486419),(1469,1261038134985170951),(1470,2629913),(1471,1396163716931960863),(1472,1153061709319880894),(1474,69826370830391),(1475,136354877718613),(1476,1139530566788038860),(1477,122060220833942),(1480,38387232159432809294143496),(1482,124259109470341),(1483,1071971073745354917),(1492,116560447381558),(1496,14430150852),(1498,4685720713594532995080),(1499,163279154610184),(1500,89464347903039054343880729),(1501,6715317487940734992405),(1502,7674633752569565028488),(1504,16711950520),(1505,15503769766),(1507,154489907322959),(1509,9150553435095270719608),(1510,89464347903039054343864345),(1511,5571380628855558955049),(1512,314470321470415540720478142508),(1513,138555176222774),(1514,122060489285767),(1516,1153061707037786271),(1517,1153045214564835488),(1518,139103322153170),(1519,1153045214095073440),(1522,1612398074985766950),(1524,89464348038143194538647559),(1525,1261038133911388179),(1528,1035937873579024425),(1530,16913170553),(1531,140754468946108),(1538,5030552625516973389041000359534712),(1544,175930383753245),(1547,1148557008704381135),(1550,15168282825),(1553,1135007172124975158),(1554,9445881505702812680354),(1555,1135033560404377661),(1556,1135017067729715261),(1557,13758963876),(1559,138004548583588),(1560,77380661294708645384437919),(1561,1720444882482872351),(1564,122406174390860263425384454),(1569,990909026882601092),(1570,900819991636017215),(1572,9335169515514951745656),(1574,193528878342238),(1576,3394583752915957219336),(1577,3579051193653321211912),(1579,14647012062339038109700),(1581,13208364209916567019561),(1582,1720444883154198590),(1583,1139540462862303411),(1584,138003139313814),(1585,1860180168674123855),(1586,1585320401323122719),(1588,1072087508416986776079123554312),(1593,572010485097603134),(1594,1396149973036507155),(1596,1585336894333083733),(1602,9150589481488032718968),(1603,74961333861926786544353400),(1604,572010484359102495),(1608,12618036865012607426579),(1609,119996218156275477900419097),(1610,1261048030589820950),(1612,14130629332913430413334),(1613,69825297104944),(1615,1116978477884440637),(1616,9150553421901131186296),(1617,210015244132399),(1620,140204713033950),(1623,9298127387684947132540),(1626,1612345848115683335),(1627,12101951378659562012680),(1628,13209454081026391023695),(1629,119861063303365),(1630,9298163434072474353694),(1632,13208337187765825708079),(1634,168797668150216573936684183442075429158916),(1635,69824827326495),(1637,175930383654953),(1638,1071986467176579217),(1641,120960709206212),(1643,1720568580225638479),(1644,175930384293947),(1645,25389877308238377689071620),(1646,108312969494662),(1648,175930249535519),(1649,99135754568056224505602065),(1651,63473212927221098099327446318045315116),(1653,66525352976425),(1655,7932955736241568268447),(1657,1720444883556900943),(1658,1396146123605008409),(1659,139102651064477),(1663,7637744768021773295756),(1665,32947139699609123953328172),(1667,76471568700152851159310493),(1668,1819512527466668073),(1672,3837202016899514548232),(1673,1148548762098712766),(1676,29058646076),(1677,999917329072046230),(1678,69825297104956),(1680,279256163923689480),(1682,9335169515514481582200),(1683,1139540462862303419),(1685,227053312335894),(1686,1261030437329993745),(1687,1117012568382709880),(1689,279245718563225617),(1691,17114800312),(1693,170432825581590),(1694,69825498415135),(1696,9408956494009484279928),(1698,207262103035942),(1699,122408425186410819356295234),(1700,1265545583842869270),(1701,119688342092277903713206338),(1703,8228216247351033626654),(1704,25389988159842354699870214),(1706,1261048029516054545),(1711,1585335794821480477),(1717,968389382498754719),(1721,99135754491495030840434713),(1723,99139259480959275338375193),(1727,8523395679379461947524),(1729,8117490733720645378193),(1731,7674633752569565028492),(1732,1153061709118038175),(1733,572017632325533727),(1736,170427993546777),(1738,12101960372664677203976),(1742,8265145769249046364316),(1743,7674638256168252850309),(1747,9371914347487110922366),(1748,3088737),(1749,213312571277356),(1750,1585320401457192977),(1751,227054990057503),(1753,1035950524204638342),(1757,139103322153156),(1759,13758922916),(1760,8818579612809165349060),(1762,1860043277261791305),(1765,828749752879423623),(1766,4021867631414518071340),(1771,62870636653085369849487496),(1772,120960977641668),(1775,1585320400987488287),(1776,15839584420),(1777,9150485859658302169097),(1778,6789122479188201316485),(1779,15839584452),(1781,118211795796118),(1783,1153052362329686097),(1784,6004063715513162776193889242218504),(1788,227054990180374),(1790,968391031162069127),(1791,563003285842878486),(1793,1540278906014588953),(1796,7563957791726800871560),(1797,968375085693083795),(1798,3579051193653321211926),(1803,1153060607593455822),(1806,9445795937860856701104),(1808,10330568534579856269337),(1809,1153061707238989983),(1812,436899747228737567),(1814,76473265944715673285705885),(1816,1148557008301441183),(1817,77380661434355418943291554),(1818,139104999973084),(1819,15089828501747556081668),(1822,14430150789),(1823,11437553330685045162015),(1826,1148544913740783817),(1827,68009715161149554038136982),(1829,62871669679760696973426833),(1830,1153061706232357023),(1832,14430150857),(1833,120960574963845),(1834,9445881514501254660255),(1836,9335178530960543547549),(1837,1697904892972556313),(1841,1153061709319610556),(1842,8191322758109539254407),(1843,31133418915280303409061913),(1844,1585336894333091871),(1846,1116994424628510761),(1848,69824827088921),(1851,544992731194376212),(1856,124809335447748),(1857,139103322169557),(1860,16980435108),(1863,193520556818509),(1866,1157562007659970644),(1867,9298059812248247607377),(1873,14906410421715883859997),(1876,69521425950597087591841926),(1883,1648378493358686257),(1885,170978085101599),(1886,32989040074774),(1887,262470492295739760873408970758),(1891,130857387704455),(1893,1396172513494884393),(1897,17114652838),(1901,106397573658627413568462856),(1907,5132068671078403787905528015323292),(1911,31434764813864688064708633),(1912,4686017987458655248425),(1914,1697926885419704361),(1915,2535563670948496279326199804018734),(1916,309517049676330112222436499502),(1917,1819524075560099884),(1918,4685864838128457687048),(1922,72241841050081336164081814),(1924,1819512527802261548),(1925,1135026966690889852),(1928,101165808427031),(1930,981897982156013608),(1931,391843406231576596),(1933,1148522919883980959),(1934,7231862353554427674757),(1936,9445881497455267430559),(1941,262470492037476332793191866409),(1946,1139547609151111356),(1947,1585320400316342301),(1949,15089819494548301324294),(1950,8523224517304988532871),(1951,1013411083510341785),(1952,9150409306713055330424),(1953,9150287705672744869909),(1954,9371648634557662142485),(1955,515044718533180521813973803150),(1956,5829873772402676318229),(1958,428359293447726618612752400430),(1959,9150301217023463555192),(1960,127008761045158),(1961,31435871731111196889497625),(1963,4219253766397522424581977686638737),(1964,9150598493085333971064),(1973,60150848751903525773131908),(1974,1035927981732978822),(1978,138553498271829),(1979,9297983259302731743356),(1981,9150657026134043983974),(1983,9150598490336890814584),(1984,6752310067929776644246),(1988,16980598948),(1989,139103322210468),(1996,6862963503626974257287),(1998,9150296695277598728215),(2003,2072739),(2009,140753327480999),(2012,1153051260939264175),(2014,1139540462795194525),(2016,38387195238940657974698025),(2020,549700692145365843807275499662),(2021,512560070679870683213390626860),(2026,1139523419156750481),(2032,1071983720075501775),(2033,8707818078075520057476),(2035,1261048029516038161)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2610326 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdd43d9ce8f19cd 0x1c8c5e389e70f92 0x1ede66587ad0e32 0x26623dcc10513ad) (w 0x1f244cd8d5f074a 0x16e424187230f6e 0xe963dc893b131a 0xc2c2e1866d1e15)) (q (w 0x15442a2854f0eca 0xba45c8430b8d72 0x24604889468a8b 0xe4c4b38e311109) (w 0xc5a2dcc389072a 0x166435e46b98632 0x17e433a47b78d0e 0x1f6e7478b428fab))) (q (q (w 0x224c4b986211235 0x121a310c96512fe 0x8a46a24487805e 0x2f7c3d385c68feb) (w 0x12cc2b687908b8f 0x2cda2b6c5b70b62 0x1b4c1ab47a795a6 0x332c3d6807e900f)) (q (w 0x1b0c4b8407f877e 0x205e19e82c2902b 0x252240dc1c913d5 0x243c54f839313ca) (w 0x207e40a84370e6e 0x20e640a86ad08fd 0x29ec487838906a5 0xd4e2ff88150b66)))) (q (q (q (w 0x17fc17480790a51 0x2a7c6e589491046 0x83410f86690f8e 0x205418b82c30e0a) (w 0x6d44e480d88a53 0x17ec4a4896b07c6 0x1dbc56f82650bfe 0x18c41187c505d2)) (q (w 0x5ec0f681e503d6 0x14a41b4881502f2 0x221c106821f13d2 0x14ac4ff896881b3) (w 0x208c0bc84f303da 0x221c4f487c71b96 0x6d640a89490bfe 0x1cc27b869f08fd))) (q (q (w 0x2a7c0e481b507de 0x3642518737040a 0x36644388150a52 0x5ea0dac3ef0c49) (w 0x2944e581b513d2 0x29ea06cc0d911ba 0x252479e896b0bf2 0x272c1c98ab70f8e)) (q (w 0x243c2518369036a 0x160c10c8115014a 0x362052c0d9102a 0x45605288dd103e) (w 0x237406c83531029 0x3af448741b5814a 0xd4e0bd81190ff6 0x15841a9821f0f8d))))) (q (q (q (q (w 0x6d44a48527153e 0x22d41b48115061a 0x36a42b6411581b2 0x25a465d84891682) (w 0x2a4c4b98bdd0a92 0x249c4b688650816 0x205427a84f30a56 0x6d441c8a9f1292)) (q (w 0x2a7c1498949056a 0xb0c10e866905fa 0x29446e8115062e 0x2562052c8b501b2) (w 0x205405280d98cde 0x102c45e8972814b 0x17fc14c411586d2 0xa661d188dc836b))) (q (q (w 0x149c00185610891 0x125c01c430d87c6 0xf8c2e8844508f6 0xc2b084dd0cca) (w 0xc3654f830d0a4e 0x196a1a9cb890ac9 0xb22071c5c501c6 0x1172164c01d097e)) (q (w 0x199401c82c90dde 0xc1628a9f091a 0xd4a162c3e3105a 0xf3c21f84f109a6) (w 0xc1e6845708ba 0xb1616283e3105a 0xb2616484cb05d9 0xbb6377866513e5)))) (q (q (q (w 0xbb41f182c90589 0xb26336897e858b 0xbb64948751121d 0xe2162c8a70589) (w 0xb2201cc4df09ba 0x17430543538a2a 0x186c10e85d880bb 0x102e32386c487c7)) (q (w 0x111611182291ef5 0x115e34e8fb90701 0x52624181050291 0x3c52012c57d0049) (w 0x11ee58484d9169e 0x1c520cdc4db0335 0x66c14c447f8da2 0xa6610e83148337))) (q (q (w 0x120e2d280ab19fd 0xe7a1dac59b0769 0x156c6c1439f8af2 0xe8c23d88dc897f) (w 0x19b467b88e888f7 0x28d2265c3a311ba 0x237410dc21b07c2 0x136633688e90746)) (q (w 0x122c20385671271 0x1c8c50f887902d2 0x1fc43f7819911a6 0x238c33a80c501c2) (w 0x1ba474444dd91aa 0x2c2423d861709e3 0x68a23dc66d11d2 0x13740b1813b009a)))))) (q (q (q (q (q (w 0x1fbc3c6810b020a 0x3144698181146a 0x237426d84cb10b2 0x19d40cc88790746) (w 0x238c26c88eb08f6 0x23540cd88df11b2 0xa4a0d1c66d11d2 0x1a9c77d8685052a)) (q (w 0x90c4708381052e 0x1e443cc89970492 0x3c4257842b07d6 0x4ec2da84d10c3a) (w 0x2d9c0348567076a 0x56473b806300e2 0x68c0b58f370916 0x21e40c08375146a))) (q (q (w 0x1dd439187cb143e 0x1f9c3f7819911a6 0x19d406280e10fe2 0x238c26c88eb08f6) (w 0x237426d88d51132 0x236433688e90746 0x132c42c819b11be 0x1e940d98a3481c3)) (q (w 0x51c33688e909b6 0x238c33a819910f2 0x20dc46a819b11be 0x3861d188dd01c2) (w 0x2374070821b11d5 0x11ec33688e90746 0x45e52780e1822e 0x1120c0c76511bd)))) (q (q (q (w 0x6020cdc8e704aa 0x3844738117008a 0x239a070c329008b 0x52c0ba41178cde) (w 0x74453d41818102 0x1a0c60e84cc8347 0x45a0e8c65f0cc2 0x11602288db0eca)) (q (w 0x66a08bc21f0629 0x11446f40e181c2 0x17fc035404581c2 0x3862c388a880d7) (w 0xa4a0cdc49b1fc1 0xd622a80350196 0x197210dcdaf0ed5 0x27dc41086d709ae))) (q (q (w 0x434782df05d2 0x42dc4249805e 0x1dd412483c1005e 0xd7a124cb410fe2) (w 0x259c1e482190d72 0x2fdc07c85ec84ab 0x395214bc6d71146 0xc7424e86270d96)) (q (w 0x85218ec389072a 0x10942fc85050dae 0xca601780011162 0xbc00088b10429) (w 0x1b2c1b48254842b 0x42dc8215077e 0x19d43f887750fce 0x418e4215805e))))) (q (q (q (q (w 0xa5a12ac6750fce 0x1e4c12a83bf06d2 0x85428283f91212 0x19d43f887750df2) (w 0x412480450652 0xeda10ac02f084a 0x10dc34b84f911ae 0x95634186a68493)) (q (w 0xd7a14bc66f1085 0xc7627d89c70002 0x3e02194c2c51081 0x1121d1c15b0486) (w 0x2b444fa43b58c96 0x1e404a43b78aae 0x47409386dc812b 0x12c41d588708793))) (q (q (w 0x259c01789748757 0x10de337890c87d7 0x36fa23dc48112c5 0x208a1f6c01707da) (w 0x4ea24dc821005e 0x2edc04b404d809a 0xc3c3fe44b180f6 0x315c4da44cb9e6a)) (q (w 0x5ac0b28f3700e2 0x385a26cc721143e 0xd8a07cc9d101f2 0x117c2b144dd87a6) (w 0x3264359451588aa 0x14a61cd8a7a8a4f 0x221c0f783851045 0xda44a485ff0a52)))) (q (q (q (w 0x241c52082c512ea 0xd641c2c6d70aa2 0x1b5c2a880f9008a 0x14a606c897081f3) (w 0x1121acc3591576 0x2aec4b88429070a 0x2aec4b8835901b2 0x29419c890e81b3)) (q (w 0x9f613e804486b3 0x1121c2c6670585 0x19a416142198432 0x155e0e482048853) (w 0x2160428e0b1279 0x24f22b0c14d0b79 0x14320a0c1410296 0x52c0bd80550852))) (q (q (w 0x16946eb86408853 0x14f443a4563977a 0x159648c889110de 0x258a2b6c2c51295) (w 0x21c022457d8b3a 0x160e1148b20810f 0x19622c3c30d1215 0x9e402245b98c36)) (q (w 0x4ac19285f084f3 0xc9c1f981c0864b 0xc9468983891cb6 0x1fc437c86310256) (w 0xc96336884e8383 0x20822dec66f1109 0xb72305c8290cde 0xe9c6f846258cda))))))) (q (q (q (q (q (q (w 0xbec2c2837f041a 0x105619c841486ff 0x762323c66f12f9 0x150c44546978182) (w 0x1ff235cc0450bf6 0x3a0c44246cb8626 0xb142de46e99e92 0x220a38acb191106)) (q (w 0x3d2464a8885058a 0xc543f8833d0e46 0x22040b0821f0cea 0xbec08c815b02a6) (w 0x1ae40228783110e 0x1ba23a8c6cb1122 0x15742de46e98b52 0x220c2b384cc8b7b))) (q (q (w 0x114c64a85b108ce 0x3cec63c813b14fa 0x21fc446810f020e 0x38b2083c88710ee) (w 0x12b416f86570c76 0x32ec4418d730252 0x221406d82c507a6 0x1a9c3308cf3020e)) (q (w 0x22541068be90b7a 0xcf42b48fbd0a06 0x1c8c30b804510ee 0x1f9c4f387f10e8a) (w 0x19d43f78a1f0f1a 0x1e0c44386e91112 0x4ea083c89102c2 0xb144418c95196a)))) (q (q (q (w 0x3d243a98105110a 0x1c8c3e5810710aa 0x19d444587f10fce 0xc6c3a88543040e) (w 0x1e0c43f816105f6 0x1b2c44886b9008a 0x1b2c44880450e2a 0xe0432541079126)) (q (w 0x13bc44081530836 0x221c08383351492 0x21dc36588910f06 0xd6a083c2fb1126) (w 0x42c08d410f89a6 0x33ac48f411b9632 0x1336649874a86b7 0x13be48780010fb1))) (q (q (w 0x1532281c66f1231 0x1d94250454d8aba 0x112250c3cb1f4e 0x1f8c2fe851b8a36) (w 0x1e6c3e988c70012 0x25822dec3cb0006 0x16f41e88cdd163a 0x82436685208b7b)) (q (w 0x2414784db0cee 0xa2418988a08413 0x1fcc36687bb1192 0x243f184a90942) (w 0x2c7400182090f8e 0xa3e1e583d119ba 0x1f747a982290089 0x16f4464837d068e))))) (q (q (q (q (w 0x8243e383f90952 0x1f8c1e88cdd163a 0xf2c001879b0012 0x2c743da8951051e) (w 0x232a001ccdd07a2 0xc49e866d163a 0xe1e88cdd0796 0x1ed400183d11429)) (q (w 0x12624380488413 0x1f0a147c01f0f99 0x7c46f243cb8b42 0x14860f389da8943) (w 0x10ea2dec455169d 0x1b84243443b858a 0x9be00a826e8c97 0x340a35cc6051b99))) (q (q (w 0x15bc0b946058c0a 0x44e363811282e7 0x2f2363c5fb02dd 0x5424140bd83e2) (w 0x38e26b80e28907 0x115a0e8cfa703a1 0xbcc02244578d3e 0x5460a8804485e7)) (q (w 0x11217bc2f70089 0x24c02242ef85de 0x23e04780448127 0x112041c0830089) (w 0xcfc0224217842e 0xcd619a8044867f 0x11211bc2370089 0x8ec02242398472)))) (q (q (q (w 0x90612080448477 0x11211ec23d0089 0xd1c02243198632 0x9d613a8044868f) (w 0x112139c2730089 0x94c125404584ee 0x93e129824e8497 0x27a051c2530145)) (q (w 0x94c04e409f84a6 0x28612980a0813b 0x346a129c52f18c9 0x8642ea42778b46) (w 0x1b8633882088d3f 0xc3708bb10f39 0x1ba6168824a8dc3 0x1c5617d83390585))) (q (q (w 0x25423a8c6e10f8d 0x12a400183cf09ea 0x17ba3c1c20902c2 0xf4431887cf079a) (w 0x36cc07143cd8f76 0x11246e0843f013a 0xc5e084d3068e 0xe36c80090f06)) (q (w 0x1f9456188110f75 0xd1c33f409d8f06 0x1b64001879b0222 0x1e0c3f2809d0fe6) (w 0xe27d80090fc6 0x276001837d0fb9 0xa2c1a4824f0431 0x1adc3468305065e)))))) (q (q (q (q (q (w 0x23241e784630cd6 0xbec189809d0d9a 0x1a3c1e880030fba 0x1d4449e80090412) (w 0x276104866d0007 0x285c58c8d5102d1 0x321a071c07b057e 0xf9c65085d907be)) (q (w 0x244c142098bb2 0xbbc149428b931a 0x163407042bf85e6 0x25642c8888481c3) (w 0x18641f485d885e7 0xd26060824e860b 0x99411580330b81 0x2b1456f8c911772))) (q (q (w 0x1e2409a807b07f2 0x165c13d89ae8067 0x13c075427b8ace 0x44a3404f81de) (w 0x50c09e809c81d7 0x156c1f484f8827b 0xf3e3e587668287 0x90620982410be9)) (q (w 0xf462e482171729 0xa1efc3df08b1 0xde2209cf6b1bfa 0x1546f543799426) (w 0x15600484db09fa 0xc640e482190409 0xcc4168824e887f 0xb4618181530d4a)))) (q (q (q (w 0x9e2181c13112b5 0xa13cc27d1eda 0x7840c381891f32 0x26f4765445983ba) (w 0xc0e186830288c7 0x113c20a8a0d1111 0x113e56189811172 0x7ac03185451049)) (q (w 0x22245e7817902f6 0x74c22789111006 0xc0c4a582ff0bfa 0x2b0c4c0800912ee) (w 0xbfe10c858482f3 0xc0e2e484c708a1 0x5e44be84fb06a5 0xb94784832082f3))) (q (q (w 0xcbc21e827486a7 0xe6431586b0865f 0x25dc2fc856c8733 0x113e24b862e887b) (w 0x8c2228ce1d0a21 0x398c350838108f2 0xa3a118c6810c3a 0x902147c0150036)) (q (w 0x54413e42418c62 0x54611c80530526 0x11e665d855b19a5 0x125e31b88130cb5) (w 0x1142269c2c5078d 0x8ec7a84451889e 0x1f9c3e58c5a89f3 0x7401086e089fb))))) (q (q (q (q (w 0x15162aa8547002e 0x174458e88bb116d 0x27441ae865f057e 0x185c347828f1482) (w 0x115c5138b1c86bb 0xa3e347828f0432 0x115e30b8543084d 0x9622a3c2190bb1)) (q (w 0x27212cc58f0f56 0x29aa0cac8a5032a 0x15563188a5f162a 0x15b64c481111235) (w 0x2720a8c15104e9 0x5e010801d002e 0x5a00ec0c70691 0x912010c58b0b2a))) (q (q (w 0x85c102413f827e 0x8f40ad834084eb 0x5e44b4423d866a 0xd260728f1a8683) (w 0x5a19fc33f05fd 0x8c400b45859c12 0xa8478d840a8b2b 0x1a7c2a383e30cbe)) (q (w 0x24c04e440b8b46 0xcec177815104fa 0x86418c85570cf6 0x2fd42fc829e82a3) (w 0x1314337894712ba 0x165e18c80a4853f 0x15120e7c1cf002d 0xd722e0ca8906ca)))) (q (q (q (w 0xd7636883e10a8a 0x1b4423f8bd9002d 0x186606480168ba3 0x17062c786d10b81) (w 0xd7614f835d17e9 0x120219fc33f1219 0xcfe19f8959042a 0x2fd414687a91bf1)) (q (w 0x1f5472d87e7121a 0x25641fc833f1086 0x19bc4a3895d06ba 0x186c7f1428d853e) (w 0x342358024853f 0x26dc3f887231bbe 0x363f78a1f0fce 0x7c00a801b0139))) (q (q (w 0x6e177827c802b 0xa3400fc43b17e9 0x7a146c66f1162 0x211a00fc66f1162) (w 0x139c483433f8682 0x13b4267801686bb 0x163c0d4865f0aaa 0x5a21dca090da2)) (q (w 0xf8436482310f6e 0x120617e820488d7 0xe3410c84f90526 0xf32267c0150b92) (w 0x13e4722829302be 0xe3410c89c90e9a 0x57e12086ab0b92 0x90636883650b29)))))))) (q (q (q (q (q (q (q (w 0xa321e6c46b17e9 0x2fd21aecbf506ba 0x13b66d788850dbe 0x54146815f06b9) (w 0x1ae115806a82bf 0xa4a146c2d3049d 0xec18a435d8f46 0x4be09782988077)) (q (w 0x2d7a14cc2fd1661 0x165619e821d0c46 0x1fb21dbc9e3076d 0x26141e481630e62) (w 0x15e02b828c8793 0x1ba2109c14d0425 0x73a146ced30212 0x73e2c783650a26))) (q (q (w 0x11fc3608687002d 0xe021b2c58f0da2 0x11ae45e846b0c72 0x14375897917d5) (w 0x5427f45138636 0x163e337890d17ea 0x544b286c90461 0x166400b866d0cde)) (q (w 0x13f2118c58f0b3e 0x19d45fa8ca90c4e 0xe4c3fa44fd82be 0x1aac33a84fd1a9e) (w 0x2574118815f0cde 0x6946f742318cde 0x187c44288211bbe 0x1aec1d783b1031a)))) (q (q (q (w 0x1b2400a83890752 0x18e462686fe8753 0x259436483a91702 0x1fc43ba866f002a) (w 0x57c33a87ef143e 0x24342c7866d0ace 0x8c4337895912b6 0x398c0c980168753)) (q (w 0x3c6c79082fd06ce 0x388c28084a70702 0x221400a86810d92 0x19d43f383a91b5e) (w 0xd9e337823112b2 0xea6241808d0b09 0x251a1b3c36717e9 0xd9c2b38dc5003e))) (q (q (w 0x8c44ac86750fce 0xc4200fc66f12ba 0x243400f8bf5002a 0xf344ac42318cde) (w 0x7c318866f002a 0x5433a87e709da 0x7e118801f0cde 0x2fd4120858909fd)) (q (w 0x19bc486801f002a 0x1ad479085ec8463 0x17044ac8b7f110a 0x57c00a82290a02) (w 0x25943f886f90da2 0x282412043118cde 0x544b2831112ba 0x8c433a801f0cde))))) (q (q (q (q (w 0x150c4ae401f8cda 0x19bc0af801f0bf6 0xa3441e8bf48463 0x7c2fd895d0462) (w 0x5a00fc66f02be 0x18c43688a09126e 0x1a7421483a082bf 0x55c73242318f4a)) (q (w 0x10ac5928d1a8483 0x1dc426431187e6 0xe866608a9286cf 0x2b541e6c549002d) (w 0x18941f0ca6707c2 0xf82214c4a9003e 0x102a215c01f0a3e 0x13ac1c344a987de))) (q (q (w 0x195c04e861b0556 0x18dc12084c70f2a 0x20ac17b8361002e 0xfbc18283d319c6) (w 0x364444982190816 0x1fc43f786f90f1a 0x134c48d89550cea 0x10a4215801f09b6)) (q (w 0x9ac02d851086c3 0x11610c804484d7 0x105c288805b00a2 0x336c188842280a3) (w 0x13a40b48b050a5a 0x1fc4391801f09b6 0xd82205c7ef0f1a 0x10ac16443618cda)))) (q (q (q (w 0x28a21b0c3610593 0x541b04417842e 0xd721b0c01f058a 0x3b4c2e4838d0476) (w 0x136c1b0823b802a 0x85c6574361803e 0xcd417d8245040a 0x54c13a809c842f)) (q (w 0xbec19a823d048a 0xafc24b423d86c2 0x96431b86bd0d12 0x54368830b09b6) (w 0x91400a843a848b 0x122a11ec01f047a 0x20cc20540e581ca 0x1dd42ff8b1916f6))) (q (q (w 0x1ec5a087f10e46 0xb744c8891b047a 0x54002801f07c2 0x9141f08954848b) (w 0x2fa2122c015003e 0x1b7439a806b0e16 0xc41ed87790efa 0x5a418880f305b2)) (q (w 0x1fc425987230e8a 0x2d044c48b1905b6 0xb7449f807b0a86 0x136c27485ff07c2) (w 0x1ae00a823d003e 0x91403584ff12a9 0x19b400f82c5002a 0x1724105835c80d7)))))) (q (q (q (q (q (w 0x1640638cbb002e 0x136c28881e10502 0x120c143420b802a 0xd24105424583ce) (w 0x27454581570a22 0x136c2d281e7048a 0x55e00a82d709d6 0x1892035c06b0591)) (q (w 0x2ec41e982d91d06 0x8f4035829107e6 0x3a0c18582af003e 0x3822035c01f00d6) (w 0x1664379420b83e2 0x1ae00f806b0b3e 0x7340e580f70305 0x382430c80ec8307))) (q (q (w 0x1dfc0cf40ed83ce 0x131c00b41cb8c0e 0xbdc70480ed039b 0x6c458f801681db) (w 0x31c30681d90b42 0x5641bd8383075a 0x31e00a8ae903ce 0x32411285a11f91)) (q (w 0x540f38159098e 0x2f4409b8a448363 0x7660c48490826f 0x1dcc38e8a1f0599) (w 0x79c076423d8ede 0xaec397818281db 0x18ac09b88011016 0x18a4503418384fe)))) (q (q (q (w 0x32e2122c575095e 0x59213ac7c90fa2 0x12dc565427f9a92 0xa064a988291bc6) (w 0x33ca143c2bd0dc9 0x15d42da87bd13ce 0x16f445442af895e 0x5c426c87728577)) (q (w 0xb2630b8656857b 0xe9c14983010661 0x27f415d42cd802a 0xb6e2cd80168577) (w 0xa180c5a11285 0x148405a81bf030e 0x79c454861d0162 0x5a05ac4d515d2))) (q (q (w 0x61e30b89c91f7a 0x6fe6968b7d0f89 0x66004801905a1 0x13842cd80e50c19) (w 0x10e2072c01503ce 0x2242168ccd30b1a 0x315c0b441018202 0x378c3f44311880e)) (q (w 0x22a21a4c9531052 0xd760d9850b0a46 0xd861eb807118a5 0xdee2ad854b002d) (w 0x352c50f84b30b6d 0xefc5898c570ee6 0x39a21c1c39501fe 0x11e400b43d7934a))))) (q (q (q (q (w 0xf86500801687b7 0x349405a440b8362 0x31e06381b1016b 0x122c3348057066d) (w 0x54149405780b2 0xdde00a83768527 0xe021d7c015075d 0x546184381802a)) (q (w 0x10a600a8c248847 0x129a215c01508b9 0x542844439802a 0x117600a8a788877) (w 0x38ca23cc0151afd 0x542d24483802a 0x129e00a8e2c892f 0xe9a257c0150bcd))) (q (q (w 0x5432043a7802a 0x44e00a811289c3 0x225a276c0150f15 0x5425e44fd802a) (w 0x5b600a816c897b 0x24ba27fc0150df9 0x545bb4509802a 0x148600a8f1a8a3f)) (q (w 0x3daa291c01514ad 0x54535454b802a 0x69600a81a48ab7 0xa8205ec0150179) (w 0x5462142a1802a 0x162600a8a428b0b 0xd22c7c0151499 0x542b14035802a)))) (q (q (q (w 0x167e00a8f208ac7 0xdfa124c0150491 0x5422c437f802a 0x54600a815088b3) (w 0xafa209c0150825 0x542aa42bf802a 0xcbe00a832e8aab 0x12a2235c01508d5)) (q (w 0x147c0014015802a 0x12a602b81e08007 0x1476341851d0d4d 0xfd415d8e3d0005) (w 0x138c05e400389b6 0x128449e40bd931e 0x185c7de43f59b96 0x12a60ac84a88943))) (q (q (w 0x89e1138ca304c5 0x5a28fc3cb0855 0xb462c682d10a9e 0x10ae215814b0365) (w 0x13b22a7c1d50fc9 0x3962cd80e505ea 0x76195801d03c1 0x124406181890525)) (q (w 0x8946cf8f41127a 0x24b20f0c4c70192 0x274c32a865d13f6 0x18c0768de28657) (w 0x112e1f7844a81db 0x1baa1d6c3ad1c8d 0x2df4596406d80da 0x17f456744918f8a))))))) (q (q (q (q (q (q (w 0x15c41ff458d87f2 0x1e425b858c87ff 0x36b451087c48b1b 0x2360468afc8b43) (w 0x169625b82e91911 0x28622dec4c71ead 0x20d424145c18a7a 0x241c62484fd0c6e)) (q (w 0x162c7bf44838d92 0x7b43688a870ca6 0xa7e23b829e8bcf 0x11de2fe83f90b05) (w 0x1b443298d411189 0x1c4c1df458383ee 0x186640a88448c1b 0x2b3230ecabb12e5))) (q (q (w 0x262a30fc5390966 0xcc3b743c5878a 0x188e36789668067 0x16b630e84e90b59) (w 0x255a312cf8913a1 0x3d34214462f858a 0x5a214c5670ade 0x194c2c5802117b6)) (q (w 0x5c65d89ec8043 0x19060f480208b17 0x186c0578b270ca9 0x252a329c28505ea) (w 0x388232ac2c50eca 0x1902092c12516ea 0x2c541d746418db2 0x262a31bc47f0c6e)))) (q (q (q (w 0x259a334c0091586 0x315c392466b9586 0x36b42b3852c8cf7 0x141628289888a5b) (w 0x181c0cf877f1329 0x58c13680ce8cff 0x9b625b852c82c7 0x14b6487806b1239)) (q (w 0x1360b4804d0869 0x10d64ce806b12e5 0xb6411183f31785 0x379c10683d304c2) (w 0x1ec2ff86171d12 0x1a065a087f10e8a 0x1a26443806b1129 0x1fbc50f807704d9))) (q (q (w 0x94c4f1813680ef 0x33a09bccf30af2 0x1dec375840707fa 0x1e342fc874f0e96) (w 0x246a067c7d50fde 0x1644254426d89de 0x351c17c879089df 0x1a4a17ccf3706ea)) (q (w 0x12cc29c843108e6 0x77e4fe81de88e7 0xa321e6c5590799 0x1e04261863d0c6e) (w 0x11c58245918da2 0x19d43f8872302ca 0x1414728895c808f 0xe9c6774637929a))))) (q (q (q (q (w 0x61e4fe81868c7b 0x67a266cccb0999 0x1244b6468d8092 0xfae00f83ea8093) (w 0x5ac023811f00d9 0x3a0c4a3404782ca 0x3ae075894880db 0x47e4a4806b12ad)) (q (w 0x1a86439806b10c9 0x1e82352c01f12cd 0x7c24e46b58a72 0x12f416786448d6f) (w 0xd0406c8972897b 0x164c2aa81a88d77 0x57e368815f0986 0x6a60a3840907c1))) (q (q (w 0x2432204c5df0efd 0x90c1dc45558df6 0x1a9c19983310d0a 0x12940ff433398be) (w 0x440a584790dea 0xc34441414b881e 0xe9c0ec82928773 0x76606484c7044a)) (q (w 0x8961ec84bf002d 0x2ac1d386970139 0x1e7c0c581bb015e 0x13b474082a68157) (w 0x2ac1bd85a71976 0x2be6f0898a8157 0xc640c5c4a31639 0x3bc443441bb8432)))) (q (q (q (w 0x2b62153cbf110ba 0xfcc37183b90af2 0x18dc1ca822914c6 0x1e941e684e90b0e) (w 0x2a4c03f43b98026 0x72c1ba807f85f2 0x1dd44f38a1f1996 0x1fc43f387ef0966)) (q (w 0xa9c1dc86750e02 0x33dc27d8161032e 0x1e941e684890a56 0x6ca153cbf10026) (w 0xf3426d82a71b4e 0x6ec03580130f4a 0x152471e830d03be 0x10aa153c0130f4a))) (q (q (w 0xee671e84db087e 0x24444c08ef112ed 0xc340ef82a717e2 0xee403585491d06) (w 0xa9e00987a5079a 0xa9c0a6c14d0829 0x74c11842a780d6 0x5040d9423186ae)) (q (w 0x38f41e682a70462 0x8c600984db0f4a 0x16f2153c5ff1de1 0x9942ae83cd05be) (w 0x7ac0bb806302da 0x1cc10683e913d2 0x17241c68e891bce 0x221c41182a70a0a)))))) (q (q (q (q (q (w 0x5840cb8199166e 0x185c35d826d0092 0x19d43f887450eea 0x3ac2ff80a50672) (w 0x42cb830d09d2 0x221a0b6c2310026 0x16cc1c083cd1c9a 0x1b2408a88bd120e)) (q (w 0x17fc0b689750ad2 0x165c18684e901d6 0x4052833904da 0x3962052c2310026) (w 0xcf40034115867a 0x201c4a94007822a 0x18d47638cdc82db 0xcf425381e50ebe))) (q (q (w 0x1dd466543578aba 0xdbc1b587c90dca 0x2c4c07d85b10912 0x3472207c52b079a) (w 0x10561ca857106d2 0x14c41b7836b1f95 0x347445482930a76 0x1a9c34186850e2e)) (q (w 0xd5c437840f082a 0xe347448de707d2 0x65c4c388910b92 0xe5430b857102c2) (w 0x5b47e0828b1006 0xdfa1abc1bb061a 0x37140ba873b00c6 0xffc1cd889103d6)))) (q (q (q (w 0x17f42e588f10672 0x150c4c3858d1052 0x1c541b481758ae2 0x5b440383571232) (w 0x22420b6c1bb061a 0x14ac1e68e291c9a 0x22f448389190702 0x201c4cd86430d92)) (q (w 0x1cc7a7416d82da 0x5b60b6881486af 0x266c3008c17130d 0x224440181330726) (w 0x254c003891903b6 0x27745ad85850492 0x29fc2168dbb17ba 0x6ec0b683410aa2))) (q (q (w 0x8c40528815061a 0x178465b40078026 0x2abc34f8367073a 0x31d43338ca30506) (w 0x1e3418a8aed0346 0xda43ba86f913ce 0x29ec3f887e70fde 0x24fc2fc87d5018a)) (q (w 0x255400388511322 0x86421a8395058a 0x29614c82928027 0x27f427c869f1976) (w 0x26220b6c5c9071a 0x4e4b9816d0026 0x79c11285f71311 0x20ac04b809d0526))))) (q (q (q (q (w 0x83410e821f05fa 0xc5c1618385166e 0xda427587750e8a 0x2d0453d88710fe2) (w 0x4c73685ff036a 0xc6c20683951126 0x21444c8893f0ce6 0x255421a8973000e)) (q (w 0x3941ed4013858a 0x3960ac85430362 0xbe409d87330421 0x39443887530f5a) (w 0x41c415816901e6 0x1dd43918745143e 0x1fc43f7819900ee 0x85c33a807b1632))) (q (q (w 0x246c2a183c71312 0x21444c8893f0026 0x25cc26d8435000e 0x1f9a009c2c512aa) (w 0x14144aa87d50082 0x9b42a182c509f6 0x13ec00388511022 0x137c01b40418026)) (q (w 0x42454b83d10476 0x6c40e08b408363 0x14143c08a97093e 0x1c42885ab0116) (w 0x1044ce801309f6 0x3dda0ddc2c512aa 0x70617d8a0f0a7e 0x1ec16c8edb01c5)))) (q (q (q (w 0x287c44981c1066a 0x1fbc00687230f1a 0xf1c1fc87d50fe2 0x6ec13685430a0a) (w 0x24fc27482c512aa 0x13ec00388511322 0x36020899d0026 0x1ebc1918c7501a5)) (q (w 0x1dd437c872315da 0xe5433a8a7b0fe2 0x134c2ff816c8027 0x414067404192aa) (w 0x328c1b587531632 0x215c0d18989042e 0x279c2a1839b1592 0x246c31087750e46))) (q (q (w 0x19d400987f10fce 0xc2c43889550082 0x13a44b984351242 0x1c4c8893f10a2) (w 0x17ba020c00d12fe 0x2bfc3138e0307e6 0x172419187630402 0xb144aa808b0a0a)) (q (w 0x104095839509f6 0x1412069c00710a2 0xb144aa815f0116 0x10427d800d12fe) (w 0x34c4ce800710a2 0x22e19a82fe801b 0x10427d800d04da 0x5a4018816281a7))))))))) (q (q (q (q (q (q (q (q (w 0x1ec09a8b1907f2 0x1fbc3c687f10e46 0xb144aa40e38cea 0x141426980d301c6) (w 0x13ec006826d0a86 0x1c42884e90082 0xe841e0400d927e 0x1061ca82f902e2)) (q (w 0x20bc3ba87cb143e 0x4543f887e70fde 0x99c424865f0cea 0x185c0b68b1d108e) (w 0x212c0cb82191d06 0xb14420806b10a6 0x1c0068001108a 0x34c045883a81a7))) (q (q (w 0x102419040d3800e 0x5c43b589bd13ce 0x31418a8369026b 0x199c08a8861072a) (w 0x5b458e894d0cbe 0x47c06982190c2e 0xb144a7800d0002 0x1ce4025823282bf)) (q (w 0x1c7450f82f90642 0x10f42fc8269137a 0x1dac3b7877315ca 0x141ca83bf14f6) (w 0x5b474182c50636 0xe0415a8369022a 0x2c7432f8667062a 0xb22025c2190c2e)))) (q (q (q (w 0x10c42f184ad0c4e 0x1f2c3c6851107e6 0x1f9c3f783011422 0x5f42d987d50d12) (w 0xe04177804b015e 0xf4c1f7831506d2 0x5b458e85470cce 0x136c10c80010c2e)) (q (w 0x57c00682c500d6 0x13fc20d404b81a6 0x20c02240af866a 0x132041c2ef0472) (w 0x1c9c2038185004e 0x3cdc1ba84531686 0x1c8c0cc8a7b071e 0x1fbc50f878d0fe2))) (q (q (w 0xfdc041809d01e2 0x1fbc40c87cb0f1a 0x26ec3ea80770fce 0x244c296885d1222) (w 0xe0405780051216 0xfbc08a831506d2 0x151c32f866707a6 0x3a0c30b816d163a)) (q (w 0xb1426d82190002 0x34c006804b0d1a 0x13a416280ea804f 0x25d2025c00d004e) (w 0x364402088870e22 0x1dd437c87cb143e 0x1fc43f387ef0702 0x17e43ea831510ca))))) (q (q (q (q (w 0x1414333866514aa 0x3e47448b1d12d2 0x9c49380490432 0x34c025800d0002) (w 0xbec10c832e8083 0xe0411b83b5066a 0x9c020826d076a 0x1c1944027801a)) (q (w 0x185c27881de8083 0x39b435688608097 0x253c18d8673018a 0xb14317804b17e2) (w 0x34003804100d6 0x3a40fe4041804e 0x93c27582cb0e1e 0x17441f809d0142))) (q (q (w 0xc0424584a900ae 0xe9c0ac84db07de 0x123a026c2fb0c7a 0x13466983cd17ca) (w 0x136c103863d0446 0x19d43f387cb05f6 0x2be083807797e2 0x47c48f868d0332)) (q (w 0x242c4a6894b0002 0x2fc4274806d0cea 0x1c19482c51616 0x10600680270082) (w 0x214c02582a71091 0x1dc418406d80d6 0x212c0cb84250332 0x19d42d5806b10a6)))) (q (q (q (w 0x20ec2a188490bfe 0x9c020800d00da 0x3a0c423406d800e 0x1b6006800700da) (w 0x1ab41e4822910d1 0x39b458c8c95036a 0xd6c00086730396 0x1fc43a28723084a)) (q (w 0x17fc33a87e713ce 0xf2464a40778636 0x1c8c212835b1632 0x17fc33a87f10e8a) (w 0x1dc4c5822901a7 0x109400380ae80ef 0x1b400686810b56 0x29ea057c0270082))) (q (q (w 0xbe43d68a931df6 0x1fbc50f842506b6 0x19d43f887751996 0x1ab442e40f98bfe) (w 0x13406d415f9cda 0x41c057820710d2 0x66407c815f05f6 0x19d4212835b0ce6)) (q (w 0x1dc34685ab0bfe 0x1ac020806d0d02 0x41e003800d004e 0xda419e811b0d41) (w 0x262c17d80af062a 0x1a34083803f123a 0x1c274868100ee 0xd6c035800d0002)))))) (q (q (q (q (q (w 0x9c020806d084a 0x39b4356886680ef 0xd6c2ff86730026 0x4a2009c31b084a) (w 0x18ec1068d731672 0x129c18a83d31976 0x157419e80db1f7a 0x2be10386170bfe)) (q (w 0x1d4c3d68c11019d 0x5a407980af10ce 0xd6c03d84e91632 0x1d143918775084a) (w 0x19d43f7878d0fe2 0x25dc03589810bfe 0x244417d8e830d02 0x26044bb83990026))) (q (q (w 0x19fc0038e830d02 0x19d43f389e700ee 0x9c02085ff00da 0x4e006800100d6) (w 0x1062ae89dd0229 0x9c00080f910ca 0x13a407586170092 0x12600982c5001a)) (q (w 0x325427e859f05d9 0x1b2445e8501079a 0x1c8c0248975120e 0xb140758b410fe2) (w 0x4c422802709d2 0x9e003800d0002 0x4c01380d912d1 0x334a000c00d0002)))) (q (q (q (w 0xc040eb8017090a 0x28045c580550366 0x3a5c16f88930232 0x3bbc5da8b6d095a) (w 0x255403d85fd0bd6 0x262428d822909b6 0x8d400388510012 0xb141ca80011332)) (q (w 0x34561899c801b 0x104a006c0011332 0xbec18983790032 0x266428d800d1236) (w 0x146c427400d8002 0x254a009c001000e 0xc445a140199576 0x1c7450f8c5d1e6e))) (q (q (w 0x1dcc082810b13ce 0xefc15e876b0ede 0x45418a886f06d2 0x261c32f8667048a) (w 0xe5430b816d163a 0x22c0028219131a 0x11ac4cd82c50032 0x4c045851b1232)) (q (w 0x25f2009c001001a 0x146c00980199d06 0x2972009c00d0002 0x9e0068001000e) (w 0x83425882c71565 0x17f45c882e1062e 0xe541148b6d024e 0x2ad41e4404980f6))))) (q (q (q (q (w 0x1241b482bd02e2 0x39b45b686ad10de 0x1c18d8229072a 0x9c03d893b131a) (w 0x261c2fe846b1336 0xb144a9800d0096 0x195a024c0130002 0x2bd414084ad034a)) (q (w 0x129c31d88910af2 0xfa434288a9009a 0x36c08a8fbd025e 0x16ac003855d067a) (w 0x11ac4cd8617004e 0x3402589870bfa 0xbec00982c512a6 0x15600080491232))) (q (q (w 0x22a40d284ad0069 0x1a0c34283e915ea 0x266c30b86a719a6 0x484163403588d6) (w 0x2c4c1eb80df0c56 0x20a401a852b01f6 0x7e42bc839b0b4a 0x24ec4c680071122)) (q (w 0x9c2d5801300f6 0x11ac4cd82c512a6 0x154437804b130e 0x12448c82fb040e) (w 0x3a201ac00d0002 0x28412781fd05e2 0x9042548057107e 0xf3464280b9091e)))) (q (q (q (w 0x18f41d384f70ab2 0x87c5e58035009a 0x136c0038315040e 0x12c2d582c50026) (w 0x12448c82fb001a 0x1fa01ac0550002 0x9d411383751e6e 0x279c3a087730f92)) (q (w 0x1c6438f87210e46 0x9140e140578bfa 0x15e41cd81211626 0x1a74227848e80d7) (w 0x18f427b82cb079a 0xe040358891009a 0x3254103803506d2 0x21bc02b875302d6))) (q (q (w 0x12448c82fb00aa 0x11ac025899b130e 0x3426d80070c2e 0x4c03d893b131a) (w 0xb144a980270b56 0x3400080190002 0x2462006c00d1576 0x6614480138116)) (q (w 0x86400c8e89130d 0x9e10c8f8a8033 0x213c00c897d0aa2 0x26640068971000e) (w 0x2dc15f40198002 0x185c36488bd0656 0x400c899b1332 0xb1c77d8d1c8033))))))) (q (q (q (q (q (q (w 0x1eb4665816b08e2 0x24e43e487750e46 0x15c41fd83a50f72 0xd603d893b131a) (w 0xe0408883b3130d 0x266c24188bd1232 0x185c020886f006a 0x1c42782c512a6)) (q (w 0x44cc800d12e2 0x2cc4be40198032 0x600089990032 0xa245e940198a36) (w 0x244c4800d0c3a 0x40038851046a 0x25541be856c8083 0x187400482c50d9a))) (q (q (w 0x1c428800d0002 0x1044ce40078032 0x60008abb000e 0x5c04e851717a9) (w 0xee43d28e3d0aae 0x165c42240078632 0x39c10c8006801b 0x1e000800d064a)) (q (w 0x660a8870d070d 0x86418c8415062d 0x1060038001064a 0x21c139805b02f5) (w 0xe1c1f782a3013a 0x16242ab84f505fa 0xc6418b8737040a 0xc9410c80010d1e)))) (q (q (q (w 0x13ec0008041067e 0x6cc1bd4007800e 0x1d72020c4db0f4a 0x104437404986e6) (w 0x50400189870092 0x433680011c7a 0x10633680008007 0x1c001866d1029)) (q (w 0x12443740038002 0x89478283028097 0xf4c5b785f480ab 0x175431a8247177a) (w 0x254c02a830f06ee 0xfd42e481eb061a 0x28a202ac81b011a 0x1114557405b843e))) (q (q (w 0xc6c1128f050832 0x17d42568d9480d7 0x91c5de825b07a6 0xddc1de85d50c6a) (w 0x1540358369061e 0x1aac2d586db0636 0x254c1ca80010d1e 0xfd42e481eb061a)) (q (w 0x206c046805b013a 0x3f046af898710de 0x1dd437c8789143e 0x254c44888290232) (w 0x249440588051012 0xe5454a866d034e 0x418688030ae2 0x3d647ce850680ab))))) (q (q (q (q (w 0x7cc2a985bf0ace 0xfe41148b110096 0x130c4a98395130e 0x1612025c18f002e) (w 0x17242a98b5b1d8e 0x8343088de080b7 0xdcc17487e10eda 0x2bdc328835680d7)) (q (w 0x20a406485bd1c96 0x17142df852b00d6 0x331c44881ed1eb2 0xe3402d886f06e6) (w 0xc6c02585c90c66 0x254c1ca80010d56 0x5c261830d0082 0x1540bc80a7031e))) (q (q (w 0x5dc039809e8097 0x1e143b681190c22 0xdcc18680d505d2 0xd5c3bb406b8002) (w 0x20a406485bd0ca2 0x17142df852b00d6 0x22440f68f5903b6 0x16c4378373198e)) (q (w 0x261c2e48633071a 0x4261804b0bfa 0x63c00b86ab0636 0x254c02a8179014e) (w 0x1c001830d0082 0x294a001c001064a 0xbf400c40078392 0xc6410284a3062e)))) (q (q (q (w 0x66000868f0432 0x2042b1820b0399 0xea409e881b013a 0x12e16b81e5092e) (w 0x38f41f281410a15 0x15630c84db01ce 0x33841268f2b0781 0x37fc3b587bd1d1e)) (q (w 0x141a08daf0ae6 0xe4c09984fb0636 0x6342c1882880b7 0x16c4cd83930436) (w 0x4186898d12a6 0x1e4174847680b7 0x17f41e7406b896e 0x11cc522406d87f2))) (q (q (w 0x1dac3fb87870f5a 0x18341c8838b00da 0xdcc2e081af0ade 0x1ac414804b10de) (w 0xc6c00285fd07f2 0x2e52025c99b131a 0x206c36a406b843e 0x19840358f4f127a)) (q (w 0xa343c08aa908be 0x261c2e48a970212 0xc6c000868f0096 0x16c448899b12a6) (w 0x179c18684fb0682 0x266c02a805b1122 0xe00180190082 0xe0018041109d)))))) (q (q (q (q (q (w 0x2741f7808f1e39 0x79c32982930106 0x6610c84eb0676 0x3462025c6670e19) (w 0x338c59f878f0d22 0x12dc7f38cdb0062 0x224400c88291bc6 0xc6c00284e90246)) (q (w 0x21bc1ca80010d56 0x5b44c38953045e 0x1560018041058a 0x287c40581371121) (w 0x1d8c37c83710032 0x64469d80ff1bc6 0xc6c002805502d2 0x261c1628953131a))) (q (q (w 0xc00086ab02da 0x156020886f072a 0x31741df89e31df1 0x1dcc3e482c100b7) (w 0x1c8c4de87cb13ce 0x15438c871f0e42 0xe544c6831b000a 0x254c0b68987055e)) (q (w 0x15602082c50002 0xb41718747017d 0x1c245768cd905ce 0x17743bf406d8eea) (w 0x1b43c7880b0866 0x12dc7f38cdb0062 0x224400c88291bc6 0x142748123024e)))) (q (q (q (w 0xabc355898d0636 0x44a9816d130e 0x10443782c50006 0x64080403180aa) (w 0xc4a98de3085e 0x1aac0b68041058a 0xc01881688033 0x10443780550032)) (q (w 0x1f241cc805a8033 0x1c8439189e70ee6 0xe0a018c2af0e32 0xdcc15e80558216) (w 0x1b6c01880190a7a 0xc6c002868f072a 0xb140018953131a 0x4355816d130e))) (q (q (w 0x34200cc04112fa 0x16e10c830507ca 0x3c449e805104d5 0x378c0078417008a) (w 0x594014806300d2 0xc6c00284e902d2 0x136c16289530006 0x21bc19d82bf02da)) (q (w 0x3bda034c2190082 0x267c1298ad1045a 0x278c18d800519ea 0x24f402888a880db) (w 0x2244275801505ae 0x26f43b987c900da 0x1a438c87210e46 0xcec15f805b0322))))) (q (q (q (q (w 0x136c4a9898d10de 0xf940b68987058a 0x40208219060a 0xa6c0d540518006) (w 0x2b041c48f0903c6 0x14f43ba872b077e 0x1e5c0f1405b86e6 0xa543338521062a)) (q (w 0x1a4c30886150ba6 0x16c3e487ff13c6 0x224423880590fae 0x47409181270a22) (w 0xc6c002868f0232 0xb1426d8953131a 0x86418283e502da 0xdcc29e819d0006))) (q (q (w 0x16e000804100a2 0xaaa034cebb19e9 0x17c49e825114de 0x224400a8ca10a22) (w 0xc6c347822300d2 0xf940b684db0006 0x6740208219060a 0x11200ac00106e6)) (q (w 0x1160318de305ee 0x54022805b02d1 0xc02082c500a2 0xe2c1c886b8802b) (w 0x1f2434983bf13c6 0x1c8c32487f90ee6 0xdcc00a871b0e42 0x254c00080510a7a)))) (q (q (q (w 0x644cd8041058a 0x1e1200ac04112fa 0x86418280e101a2 0x2484437800106e6) (w 0x660208971002a 0x24f441f85090555 0x1b441b287ab0522 0x5b407080191336)) (q (w 0x136c1628219060a 0x1044b880151c7a 0xfec038800e802b 0x15cc4d88f1701ea) (w 0x2c0a007c31b000a 0x1234007889101da 0x254c09584e910de 0x1924522400f92fa))) (q (q (w 0x8b402281690c3e 0xc6c0028f530446 0x1a6c6ff8191131a 0x664a983f90256) (w 0x1fe4032829d0d25 0x2ec3e487bf0eea 0x594217810505d6 0xc6c00281690052)) (q (w 0xdcc29e812b0322 0x1a4c4f186048053 0x1c8c32487f90f92 0xdcc00c80290e36) (w 0x261c1fc800f0a7a 0x263418d80050362 0x37fc408899b09f6 0x5409580010d36)))))))) (q (q (q (q (q (q (w 0x25f416289530006 0xf64076400f8082 0x1c641df816906d2 0x224469581e90ed6) (w 0x660958803072a 0x20a41c989c11aa9 0x35044ec81f51122 0x254c2a980191336)) (q (w 0x174444840198256 0xe241ca83931336 0x6464f80fe8053 0xb1400a80010256) (w 0x86418280290006 0xb42007c041001e 0xf2200acb8b0eae 0xc45b6816b0eb6))) (q (q (w 0xc6c00282290bfa 0x155a00cc39500f6 0x3b1c7d9893d0b9e 0x376414986351ea2) (w 0xaec1bd86090532 0x261c2e489fd071a 0x1a3c35586db0032 0x25f44a9898d0002)) (q (w 0x39b402082c51242 0xc0b0800f0636 0x1e3c6bb85108053 0x2cbc7778c690232) (w 0x55c41484b705d2 0x17f45b088910b46 0x3c4a9807b0452 0x24844be82c509b6)))) (q (q (q (w 0x104014899b0006 0x261c24682ba8053 0x10443780410052 0x1c642388ea28053) (w 0x47418d80050ed6 0x9dc1f983cf024e 0x36aa018c5fd0232 0x1f24101869313c6)) (q (w 0x1c6c39186490ff2 0x2244018816916da 0xdcc0248b611336 0x14f44a9807b131a) (w 0xc01480010452 0xc60078041058a 0xa3434385990d89 0x272022c2bb0c62))) (q (q (w 0x1ac2cd8a8b000e 0x15942e484db0576 0xa4000819d0636 0x1044b88031130e) (w 0x1c022899a800f 0x3c18d8031130e 0x155a003c04112e2 0x1d0404b820d1cda)) (q (w 0x11fc1c483270ec2 0x57411481610636 0x1eac12c81191942 0x176c024899b1182) (w 0xc0b0831b0002 0x136c1628953001e 0x1c4be8e3d0052 0x13ca014c04112e2))))) (q (q (q (q (w 0xa44c385e50b86 0x25c426d800712fa 0x10642fa40078082 0x2e5a014c0a100a6) (w 0x2aa42ab882d0ab6 0xa34736819b006e 0x20444cd8109152e 0xc6c1c6863300d6)) (q (w 0x3c08889870b92 0x50c246801712a6 0x58400384fb0b56 0xc602082c50006) (w 0x1c6401bc6270d31 0xe5409581691386 0x17c45de824a808b 0xa609c8ec70052))) (q (q (w 0x18d431983770449 0x7a441484d70052 0x3bf41ca889112f6 0x4ac03d81610636) (w 0x16444cd85c900d6 0x261c018897d09f6 0x3c00180070222 0xa602082c512a6)) (q (w 0x4444c3807b0089 0x254c0078003000e 0x2aa2018c041058a 0x2a5c1468e6d080a) (w 0xc6c018899b0212 0x4444c384fb02c2 0x254c0078003000e 0xe0148041058a)))) (q (q (q (w 0x272003c3591089 0x5471e815302b6 0x5617d834c801f 0x107411280a300c1) (w 0xa4c1d68243019a 0x7a42a981bd0312 0x5d44a9402982aa 0x266c19c82ff058a)) (q (w 0x5344b8871506d2 0x10400189190c86 0xc479f833e8063 0xda419c8cc71122) (w 0x5344b8899b0e2a 0x213c00189190c86 0xc00940318082 0x26841ee40138082))) (q (q (w 0x2244072804d1052 0x254c18a83691a7a 0xc426d801302c2 0x150c007897d058a) (w 0x10448c82fb025e 0x60c2dd40458006 0x14bc35a836d0e4e 0xe6c1108d3d0a72)) (q (w 0xadc3a140518af2 0x20a466989330a56 0x14444880e5009a 0x21bc0978045041a) (w 0x58417d893b131a 0x261c15780130bfa 0x25f400089530a86 0xc40018919001e)))))) (q (q (q (q (w 0x1912022c041058a 0x186c17a85b908a2 0xbec2a1824f0c7a 0x18f416a865a80b7) (w 0x12b402d828505e2 0x46402183fd159a 0x224441481050276 0xf740b58753192a)) (q (w 0xdcc29e80571a7a 0x1a3c35586db008a 0x1ec17d893b131a 0x261c4a980130bfa) (w 0xb1401884db0a86 0x24644b8800f12fa 0x11600080410006 0x1c74383802d0dd9))) (q (q (w 0x1ad40798121038e 0x6fc3b787710aee 0x1f142d083dd0922 0x32c137402d896e) (w 0x296c1bd81b7098e 0xb4c0d68a1a80b7 0x24f405083370206 0x694061805b1796)) (q (w 0xda431c802d1052 0x419d83150526 0x5844a9893b131a 0xc4007897d0026) (w 0xbec09783af058a 0xb600180411232 0x2b446708f2b072d 0x287c3b88edb04a6)))) (q (w 0x9843a187410f1a 0x87c5e583370446 0x24ec4c6802d041a 0x254c00985fd00f6) (w 0xb140188543130e 0xebc000800f12fa 0x10448c82fb025e 0x2d8006))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1745020),(1,16644743223),(2,1491011),(3,117653515976728),(4,2040039),(5,4503227309703474267309133080502280),(6,117653515862040),(7,123709488275639),(9,16644743208),(10,855784546259689607),(11,14631420108),(12,2576175536713918174866182712401945),(13,828758549710569512),(14,38219808044221476516680770420911251497),(15,17114497145),(16,1153045213960470687),(17,6789122479182965882896),(18,6937277362911205783907758458003481),(19,139103322210344),(20,21011595161783664980939931848175000434912779100201),(21,1589821251701121029),(22,9408956488511254667295),(23,16979255381),(24,16644743192),(25,53337382956510474502736107064760016921),(26,5030352054746946400371220098031641),(27,227065191194679),(28,117112150016204),(29,8117414167029421940869),(30,116561655931021),(31,139649050722388),(32,1745017),(34,136353737072726),(35,8215069172474769692611897544835089),(36,4686036001304187576349),(37,1466541),(38,313097000312390851726150480730481436590121),(39,7674638256168252833927),(40,2576175536713918174868932229586972),(42,172881056634402424161482265543280037142549),(43,46691709480439255545242908632209924104),(44,126457260597391),(46,896320791733747847),(62,1585320401322975249),(66,614083246664772770601980952696),(67,84121834545192),(68,623989487578789411658071769238),(69,1499176),(72,5131974554688388895184877714333721),(73,84121834528808),(74,3837251564191997018129),(77,572023680109346871),(78,9798992004),(80,7379382251952721133609),(82,1017933926738804908),(83,15101239501),(84,812120101421570639296444309529),(85,345764107516518536427854889617925438881937),(86,9408974452871380934695),(90,42041865936656154083709590591702704248),(94,569517405213497504517869191313),(98,38387859362269052805554201),(99,5132063712970537385525107441672312),(103,1349339381350191526868113181999568251806433284),(105,4464440858849831075865),(107,17181941947),(108,139103322161238),(110,46525130010744942251767835077227503641),(111,29319919527911915526496276),(113,2454429084703073447282828437168153),(114,64987622018082259869081745),(122,3468235600881009205267),(124,38387859362265205722914845),(125,4685968444013859799102),(126,1139534965237276850),(135,139104194666697),(136,3800421132487614603289),(137,1148557009912316090),(139,12617924741),(143,900789202827526216),(146,3210062270083918716953),(150,1585320401255981085),(151,11946795165),(152,712789),(154,4685945929312110084151),(159,101167351931027),(160,9150553418602596302968),(161,14295867549),(164,1012754948353606347544638758937),(165,628943363688165653936881213575),(179,10330559509787341668357),(183,4685968447862754172969),(184,175930383761463),(185,3837359664329499680776),(191,1148554808070226079),(192,7932928701997742432391),(195,9335092951021946110109),(197,16980050084),(200,68723436609558),(202,1013428127148482706),(203,548888),(204,13909417047010304344095),(207,7181353014),(210,12483698833),(211,4685909891718528180241),(212,968386083560874137),(215,563003285842878534),(217,118211594543254),(218,21103948867120188807617410311779491865),(220,1004372542402297918),(228,1466515),(229,210015244607574),(231,140204712927447),(232,9335183026863723847830),(233,16711622809),(234,122060220391571),(236,512562491040582404105995206801),(240,2765616387828734504866291245387716078613962872),(255,130857387614409),(259,16980000941),(260,614089594041951697600054026360),(263,4612154417530397589509),(265,118210252169369),(266,76472860089295311148228663),(268,1351720),(270,1417381),(271,1351813),(272,69825498677279),(286,794789545334485120562950823961),(287,905309847033135249),(290,4685936918815461417022),(295,1035923583015108649),(297,1585335794821455903),(298,1139540462862557372),(302,1148555357825917087),(312,7896161296493316399129),(314,1945612220541706319),(315,9408807868623033196694),(316,69520023849405603923410984),(317,5172628535200966648382453318885384),(318,828759099466383400),(319,2287643984011888607252),(321,37480611392548597035008028),(323,4095636594410358448172),(325,8053940326),(327,9445872497955010371624),(329,12483674284),(331,116558434082840),(335,77379074775640214139601028),(336,1153061706769203359),(338,1153060605177241773),(339,4686017986906886168617),(340,16643711061),(343,572013784035090505),(344,136353669906519),(348,2150098843603495085129571208699910),(350,21103644608685959512225079749274443796),(351,12483698728),(354,1745097),(355,262463237855234218180017823750),(358,6789226073525979439254),(363,1148538315798208669),(365,1004420928229703839),(366,16912449560),(377,8302039252440206442526),(380,1002837821979234539649605582877),(381,1499315),(386,14295867556),(387,21103644608692004916113428338297774105),(388,116556286443604),(391,12685090981),(393,16711622839),(394,12617924772),(396,12416393256),(398,83571004596248),(399,3800308532600855928854),(402,136349643415576),(406,4685968447312595968073),(409,42208120900174999236895961837617725575),(412,12416639129),(414,16980091037),(415,123159664394264),(417,16980091053),(418,103366442541220),(419,16711622696),(420,5030532801247085610380912419717145),(421,101167351980182),(423,1441220602986995729),(425,122112945239815046927032358),(430,74961333861926786275917944),(431,1139528367697231896),(432,3579051196402100281349),(433,314466089565865014876189204505),(443,12685000861),(445,121510330744989),(448,16980091054),(454,1892525),(462,1720444884026351671),(463,1720444883153936415),(465,7932924208295196221575),(467,105015642783903),(469,1135023664799686749),(470,68009715129624356646543510),(471,140200551833772),(475,58488567378209362339718681320772435999),(482,628943060570866151695617171481),(484,6003850754158371154743531952857109),(485,118211392823431),(494,3579082721601572380689),(495,13758963848),(496,968387183273828502),(497,1605805),(501,1139528367697019001),(502,119860593197189),(504,954875284611965060),(512,113949781466451338357882935),(513,14942250052158476574726),(517,64987289900114545158045841),(518,572010482681241625),(525,101167352111254),(527,1139547059529613432),(528,1035941177416278150),(529,9445881505701738938527),(531,1071986469190140086),(532,2854842504997494194848126569914335761137090606),(538,1134976383652405334),(539,116560447348790),(540,1153060609606500526),(541,9445881505702745464989),(544,138552828133500),(549,16846069893),(550,17614096571487847502513097820594167829),(552,633896634670517785849616531606),(553,15053020595190753755202),(555,139104194715860),(556,4503165401215313196312055503683704),(557,436900847075950640),(558,981902929958609095),(560,5571380628855558709256),(561,1860043275114045481),(562,127008694264009),(565,17114833111),(570,126034501605920164077404172),(573,138555109834836),(576,12550865060),(579,8322211925),(582,14698586269),(585,4685909894469454848025),(588,124807187726500),(589,1139528367697166352),(590,139652204839033),(592,139102919295133),(595,9335115471767049961629),(599,9335183005970855198870),(604,262470492148165809933201719312),(605,262472305868950137102397882384),(606,628945781761210855775486271665),(608,71939277553794800009076881),(610,123159530381408),(612,118207836004499),(613,1139547609151111333),(614,435607955214782193932870673480922668720153),(615,15503654952),(620,71282427402458384919758670520064876564),(622,487786762452263782043571429401),(624,1148513574035120285),(626,136353669947512),(627,1139537714150539464),(629,118208171581587),(631,4665511346844704976331919615844393),(641,136351656353846),(649,122414069795498687861932036),(650,1008927826794635420),(652,139104261480615),(653,2039848),(654,1139540462795194523),(655,968387730009636996),(657,1153061707239055532),(658,16644735101),(659,4685896367174139985942),(660,136353804877910),(671,12349489285),(673,1892535),(674,1139534415615680718),(677,7342632904285098229892),(678,1139532215585316948),(679,67103315804719526932676632),(682,96721887808391892368523305),(683,12349374611),(688,118209782341785),(693,115459056910483),(702,954863734370238488),(709,124259445416142),(711,968384434159108228),(714,1139507474359099537),(718,1121512867729408024),(719,1153061706232332447),(724,16980385949),(726,136903559659605),(727,12987079838376689000521),(733,1842040974185308206),(736,4612122919274128392221),(737,9150598491986426708088),(739,633901773822803814731207671928),(741,12282175621),(744,1148541613729366175),(747,923348437818286216),(758,1139534415615606868),(761,824242854582845526),(769,5054687129612434219030),(770,4021795574921199894572),(773,136353670103056),(775,139100503122073),(777,558506281070346284),(780,117655797940248),(782,136903559970902),(783,37782769222615993248432136),(785,1121520016501489748),(786,140754468700324),(790,1013428127752904905),(798,7932924208294994952351),(799,139654620758101),(800,1121520016568869021),(802,1144045712428351662),(803,136354475016277),(804,154489773064237),(805,436896998315253785),(810,136903492632648),(817,141304224768184),(820,16711139430),(821,136903425769556),(829,10441154413533260341252),(832,9335092899336308465689),(837,139100570288285),(842,139654687866976),(850,116556689252436),(859,14228111481),(861,963854441219096662),(863,139100570230931),(865,2039961),(867,4686017990757190131753),(869,16980582583),(871,17114800353),(883,1787965337157812228),(886,1842008532686258180),(887,15168249989),(888,1878051627853185044),(891,136903425753172),(892,3547447),(897,12349489213),(898,12617973907),(902,1851565),(907,572010485298987070),(910,3449113),(912,3514649),(913,3547417),(916,29319587378408007435190284),(918,4612154417530397818888),(922,3350821),(927,13023869716791220813832),(928,3481897),(930,3547433),(932,2039991),(933,1783483730447679532),(935,1819512527466643500),(938,54504919602747258523345471454717214724),(940,140754468438203),(942,572013781551865897),(946,2040033),(948,1002816059063748984961352482820),(954,3547457),(964,3449161),(966,3514697),(968,14942340130748496445506),(975,959367336615452819),(979,571987391997591569),(982,175924880678941),(984,84633957858870501090467860),(985,520009945263137000742454331033440418644012),(994,175925887311889),(997,3383655),(1005,980554900497293909560847351874),(1013,1121512867796861012),(1014,89471284018418509091504132),(1020,3416445),(1022,16980582584),(1025,69824827285535),(1027,16980582553),(1030,725163654659670032),(1031,8301967182756440096913),(1032,572010484828921881),(1035,139100570402973),(1037,959354142341644435),(1038,4422080338314117699579800034803847),(1055,1035942826683719814),(1082,572010485164466207),(1105,139103322210492),(1108,1117012568181407864),(1111,1040449724912705683),(1113,6004048852978029629298392831410212),(1121,9445881521098324369567),(1138,9408807852129016660127),(1151,139103322054832),(1170,572008833883758614),(1178,210015244632123),(1182,1116972980930379896),(1213,279245718563242001),(1232,117112082825309),(1238,1720444883153903647),(1239,3468379737509561810952),(1240,3579060201952221798408),(1246,3383607),(1247,2547993),(1252,15503827145),(1254,1139537157682937943),(1258,122060220833927),(1267,3383679),(1275,130306355986516),(1278,15503909071),(1280,120410952949910),(1288,9371914350785645805694),(1291,1261055727171215367),(1294,127008023060646),(1295,3514721),(1303,999917328266420359),(1304,210015244501047),(1307,176475777458214),(1310,163281637924902),(1320,4685864846374794895368),(1329,3837386676580274069545),(1330,968389382095757447),(1335,138551150108828),(1338,4685909891718998056985),(1339,1135030266232430748),(1341,66527433310268),(1342,123314344747336099095494722),(1350,1144045712428294318),(1354,1720444883154165815),(1356,20871364668),(1357,270242367599198216),(1361,136901613240344),(1363,2693494877130267500566),(1366,1121512867863625752),(1369,69823015346214),(1373,2072825),(1377,2089209),(1378,3449175),(1380,175930383663135),(1382,31435650392705809278091272),(1384,1585320400450560031),(1387,210560637919270),(1388,572008833883758630),(1389,31435023117833409453539336),(1391,3449129),(1392,29319587400947447055491097),(1398,175930383720496),(1404,4685909874125201203225),(1408,1585336894333091927),(1414,116558434115608),(1417,436900847075967036),(1420,544975689837912084),(1422,16980394148),(1428,123622995615123215393153049),(1435,1441221703438245905),(1439,31435650392705809278074888),(1440,206716306792489),(1441,14610298737421724516418),(1443,141303955308668),(1444,16980148388),(1445,75566055071195379098968221),(1446,1148538315932352583),(1452,227057674412070),(1454,1585320400853246025),(1456,247718872306884616),(1457,103912372101158),(1458,3579091739247999639577),(1461,93695551328666361425813529),(1462,2287643984011888607240),(1465,14508622639546173006970888),(1469,1261038134985170951),(1474,69826370830391),(1475,136354877718613),(1492,116560447381558),(1498,4685720713594532995080),(1500,89464347903039054343880729),(1501,6715317487940734992405),(1504,16711950520),(1509,9150553435095270719608),(1510,89464347903039054343864345),(1516,1153061707037786271),(1524,89464348038143194538647559),(1530,16913170553),(1531,140754468946108),(1538,5030552625516973389041000359534712),(1550,15168282825),(1553,1135007172124975158),(1555,1135033560404377661),(1556,1135017067729715261),(1557,13758963876),(1559,138004548583588),(1561,1720444882482872351),(1564,122406174390860263425384454),(1570,900819991636017215),(1576,3394583752915957219336),(1577,3579051193653321211912),(1579,14647012062339038109700),(1583,1139540462862303411),(1584,138003139313814),(1585,1860180168674123855),(1593,572010485097603134),(1594,1396149973036507155),(1596,1585336894333083733),(1602,9150589481488032718968),(1609,119996218156275477900419097),(1610,1261048030589820950),(1613,69825297104944),(1617,210015244132399),(1630,9298163434072474353694),(1634,168797668150216573936684183442075429158916),(1635,69824827326495),(1637,175930383654953),(1638,1071986467176579217),(1641,120960709206212),(1643,1720568580225638479),(1657,1720444883556900943),(1667,76471568700152851159310493),(1668,1819512527466668073),(1672,3837202016899514548232),(1677,999917329072046230),(1678,69825297104956),(1680,279256163923689480),(1683,1139540462862303419),(1687,1117012568382709880),(1689,279245718563225617),(1691,17114800312),(1693,170432825581590),(1694,69825498415135),(1699,122408425186410819356295234),(1701,119688342092277903713206338),(1703,8228216247351033626654),(1717,968389382498754719),(1731,7674633752569565028492),(1732,1153061709118038175),(1733,572017632325533727),(1742,8265145769249046364316),(1776,15839584420),(1791,563003285842878486),(1798,3579051193653321211926),(1809,1153061707238989983),(1818,139104999973084),(1819,15089828501747556081668),(1822,14430150789),(1823,11437553330685045162015),(1827,68009715161149554038136982),(1829,62871669679760696973426833),(1833,120960574963845),(1843,31133418915280303409061913),(1846,1116994424628510761),(1848,69824827088921),(1860,16980435108),(1866,1157562007659970644),(1873,14906410421715883859997),(1876,69521425950597087591841926),(1883,1648378493358686257),(1887,262470492295739760873408970758),(1901,106397573658627413568462856),(1907,5132068671078403787905528015323292),(1911,31434764813864688064708633),(1912,4686017987458655248425),(1914,1697926885419704361),(1917,1819524075560099884),(1928,101165808427031),(1946,1139547609151111356),(1949,15089819494548301324294),(1953,9150287705672744869909),(1954,9371648634557662142485),(1955,515044718533180521813973803150),(1964,9150598493085333971064),(1978,138553498271829),(2014,1139540462795194525),(2016,38387195238940657974698025),(2026,1139523419156750481)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2610326 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xfcc4d084b71599 0x39413b804d1052 0x4bc016889102b2 0x17f403d816105f6) (w 0x150c4c389530026 0x25f4162803109b6 0x1040018919001e 0x37c15c845a805b)) (q (w 0x1741a88d1b0ace 0x10c17d83af070e 0x2d34454404382b6 0x12b426384d1159a) (w 0x10c17a82ad009e 0x1ec49d898d02b6 0x10e1ee882910de 0x192417087c9076d))) (q (q (w 0x46464a8aa70e46 0xebc1c3833706a2 0x3d1a027c2fb0d1e 0x3aa402c883f08aa) (w 0xe2458985670a22 0x2f2a02cc2fb066e 0x13c17a80591c7a 0x1a3c5378043049e)) (q (w 0x261c2fe893b131a 0xf7441484db0a86 0x443783730a7a 0xb144be801312a6) (w 0x3c01681c503f2 0x58400180411232 0x246417d83150062 0x1812021c0410006)))) (q (q (q (w 0x1a4c76d825315a2 0x1d0c3fc878d143e 0xcdc11182610e7a 0x87c39683af1796) (w 0x24ec021820d043a 0x4c2fe807b05f6 0xc42a1898712a6 0x21bc29e8373058a)) (q (w 0x3c4be8001005a 0x10e02080031232 0x29dc142804d19a5 0x9dc02e8421049e) (w 0x1a3c0ac83b111ca 0xbec2a182c50002 0x2464007803102c2 0x2242007c0030082))) (q (q (w 0x266c016800f0086 0x1044b88013008a 0x76417881e0801f 0x4bc40d80ab074e) (w 0x189c437811903ce 0xcb401a89af0692 0x17f417d86ab0ae2 0x26c444885ab09f6)) (q (w 0x24642a1898707f2 0x4c03d800f0006 0x10401882c512a6 0x974225893c805b) (w 0x1e7c27088a9002a 0xbec0978143091a 0xc02089190762 0x1fe43028692802b))))) (q (q (q (q (w 0x14f40a4871b0c92 0x266c00a886f06e6 0x2d0c4d88891005a 0xfe430f81af08a6) (w 0x40b9898d1276 0x1ec2a189870bfa 0x254c00780310026 0xc0208919058a)) (q (w 0xa401d893c802b 0x7a43cf855305f6 0x116401c8e528053 0x29c0f485531c8e) (w 0x3d64014837708c2 0xbec09780a7074e 0x1ec0b08543130e 0x3c27d89530026))) (q (q (w 0xc48c8031058a 0xa6020801512fa 0xd3a016c1931151 0xce2fe82e90066) (w 0x7bc0ee880f0059 0x11b4349402d9eb2 0x15ec25d87f90a82 0x26bc56d871b0afe)) (q (w 0xb4149403582d2 0x394c050402d874e 0x32407785c30072 0xc547a382ad0182) (w 0x392c016821d05ea 0x246417d82c5014e 0xc40b080030082 0xd408c81ef09ae)))) (q (q (q (w 0x21bc1b980331052 0x13a452888910052 0x1ec49d898d0002 0xfe401880130bfa) (w 0x261c1628953001e 0x25f400189190a86 0x492014c041002a 0xfa42e8402d87f2)) (q (w 0x224446183b1185e 0x148c10e861b005a 0xa44cd827b0da2 0xfe4018801300f6) (w 0x261c1628953001e 0x25f400189190a86 0x153a001c041002a 0x26b42b3883113aa))) (q (q (w 0xe541148ad70d66 0x19f43618aa31092 0x1d9436188470012 0x3e001851b1c7a) (w 0x4e56186c310a5 0xc3398619001e 0x13ac28f837a801f 0x1d7200ac4db09e6)) (q (w 0x2be444180151852 0x1a3c4a6894b0452 0x64303816e8053 0x88444540198bfa) (w 0x136c27980150a56 0xaf429e8054805b 0xa2c0168869184e 0x2222016c68f0032)))))) (q (q (q (q (q (w 0x1245da8867002a 0x1ec01689770452 0x14443e40298052 0x2454002819d002a) (w 0x325408c8088802b 0x217469e805710fa 0xabc03d80151846 0x2454489890b1222)) (q (w 0x19cc004868f0052 0x146c16284db000a 0x1d9400080031c7a 0x6cc1f040158006) (w 0xc145b088951422 0x262c01f807b0452 0x13a45618957123a 0x146c16284db0012))) (q (q (w 0x5600a80031c7a 0x25a2014c51b0005 0x25244ba80190eca 0x25ac00082c51586) (w 0x243c01480030012 0x4ba007c00f002a 0x197c2c540158096 0x54270859f1b12)) (q (w 0x5600186cd05ae 0xf4c32e84ad167d 0xb630d83e305ea 0x21040e9880d0045) (w 0x8e1148fc11c7e 0x74c0f88f111249 0x6740118849104e 0x15c40d383950012)))) (q (q (q (w 0x8e54a880b0df2 0xc67e0804910c1 0x8c0188c2702e1 0x1a3c54a880b0eea) (w 0x1d9419f40238012 0xa011c4fb0046 0x190444540318caa 0xc408889771006)) (q (w 0xb140118a750012 0x3c00080030052 0x2a641934031872a 0x4ac08882291852) (w 0x12541728286806b 0x2e1454d89250322 0xd44a68c2700f6 0x1a3c011812b0062))) (q (q (w 0x40148009001e 0x8e00182c5072a 0x4e01180130005 0x342407a80671871) (w 0xc7c13f8b6d0ae6 0x4ac0028c451106 0xc6088894f0452 0x5c233842916c9)) (q (w 0xe4429e817f17b2 0x5401a88610712 0x253c6ff81910062 0x434781110caa) (w 0xf14366812b000a 0xa40118013058a 0x19a40018009001e 0x20ea009c0230006))))) (q (q (q (q (w 0x8e00980030d86 0x16ec68e820f1df5 0x18ac3c884531c6e 0xabc0d7861f135e) (w 0xfe403d8571065a 0xcc40c40318bfa 0x1904010885d03de 0x21f401889110db2)) (q (w 0x245400284e914a2 0x2448983f900f6 0x388c01684228043 0x170401985671032) (w 0x21f400a885d0a7a 0x1b3c36689111cce 0xfe42fe8021123a 0x13a4162890b00f6))) (q (q (w 0xa400780050002 0xc00480131226 0x1d2400140018046 0xa5c42740018002) (w 0x3e00083190007 0xafa009c2190315 0x864043827d0902 0x2740498278802b)) (q (w 0x155c26780150043 0x4c16e83250432 0x42924013801e 0x258c33882dc802b) (w 0x6a40a5809c8047 0x17244e488af0dde 0xb60008bf48053 0x259c4a382a712b9)))) (q (q (q (w 0xb7401684e48063 0x51c44240338002 0x2b642b385790a1e 0x17ec1148a6307e6) (w 0x19bc4b3895d072a 0x16ac0148001006b 0x1f9a01cc001086e 0xc45a08457006e)) (q (w 0xde0008967128e 0xa4a01dc2f91d45 0x18d4187803f9a4e 0x139c22b8e89071a) (w 0xda020c6170002 0x401c84370cde 0x1434264858e806f 0x19941f3814106ba))) (q (q (w 0xe658e8c2b1692 0x8fc021c7a71051 0x11601c821f0282 0x1174271851d0ad5) (w 0x13541ef84470b1e 0x50402186170132 0x8a401c821f061e 0x266c2d58029130e)) (q (w 0xc543338b1c8087 0x1bc2026c33d0097 0xec3c887bf07aa 0xe5463985371d46) (w 0x8a45b1804a809f 0x5040f880bc8097 0x254414804b043e 0x1044c382290bfa))))))) (q (q (q (q (q (q (w 0x24644cd839512a6 0xf54259847480a3 0x1e4430987bf0342 0xec665804f06d6) (w 0x14dc0b88ea30f5a 0xd4a01dc39518e6 0x2b7c50f825f05f2 0x1dac3b78773137a)) (q (w 0x14443782450076 0x8a42fe804b041a 0x10c0208953130e 0x263448c899b072a) (w 0xcc347803712c6 0xce00980050002 0x1e4174873f00f9 0x7c2358022806f))) (q (q (w 0xd2019c0010066 0x16ac000801f0052 0xc201ac001086e 0x185c6f080318cde) (w 0xc2020c001003e 0xe0401f4031803e 0x139c22b803f8c6a 0x185c020821d0062)) (q (w 0x10dc01a8001005a 0x427240318002 0x8a4022899a806b 0x16ac2358029130e) (w 0x111c382858e8083 0x2acc04c84d506d2 0x10e2d581c503f6 0x7ac4148a37166d)))) (q (q (q (w 0x8a402080431122 0x87c1ca8987010a 0x11ac01c899b0052 0xa62d5803505ba) (w 0x400980310045 0x20a40f881808047 0x261c11485fd006e 0x317c04e852b09ce)) (q (w 0xcf440b86bf043e 0x185c00089530d16 0x7ac56f88b28073 0x224441481410ede) (w 0xdc106821f0076 0x17f402582450442 0x1a3c4a9898d0452 0x14dc235899b072a))) (q (q (w 0xe4437800112c6 0x115c1c6803e806f 0x185c01b898709ce 0xc448c80290046) (w 0x4c00280010066 0x400180010a52 0x21c00d83808007 0x3a2458e80210932)) (q (w 0x2fd4009c2190aae 0x3e000800f0037 0x19d477a84011399 0x95c64d4021872a) (w 0xe542b8802115b2 0x427d866d0882 0x2fd2010c001086e 0x13ec007802107d6))))) (q (q (q (q (w 0xc18e80030002 0xe00180010562 0xe541b481350135 0x199c18a801f12ce) (w 0x25947448b1d12ba 0x19bc10c80010cda 0x259a007c001086e 0x10dc337801f1022)) (q (w 0x1aa433186a68043 0x95400b4023867a 0x28740ff89c90a32 0x251c2fd895d13fa) (w 0x8c43181b5018a 0x19b44fb896512be 0xa6000801f12ce 0x251c3ba84c10aa9))) (q (q (w 0x34c31387f107e6 0x8a4363867514c6 0x22144fe895d0bf6 0x14ac38b8567081a) (w 0x3c73689590052 0x259c1ca80050042 0xc0b08001003e 0x18d405280168063)) (q (w 0x17241c681ff1392 0x3144a385fb12ba 0xc42a68863036a 0x257c33689650052) (w 0x7c002895912ce 0x4010800f1cda 0x3ada007c00302c2 0xd4c1ce822919ae)))) (q (q (q (w 0x1f7c0e58aed1a12 0x10dc337800e8043 0x45c04e400f8002 0xc663c80dc8053) (w 0x86401a804d1331 0x266430b80228067 0x44b1852b0a6a 0x400784e48047)) (q (w 0x25ec2268d32806b 0x19343ac4037896a 0x117406484ab034a 0x20a47ea80b5180a) (w 0x16dc2b38575006e 0xe54639898d0b62 0x44b1846b1336 0xcf430b8fbd1a5e))) (q (q (w 0x2dec2898352806f 0x1dd437c872315da 0x8a401b87c90056 0x26344b18187130e) (w 0x266c43a8891067a 0x8201bc00108d6 0x1c844de89e70ee6 0x2d740188d470e32)) (q (w 0x352a010c5b10b5e 0x1b9c12b8a310152 0x31d45bd851306a6 0x1c8c4f3878915da) (w 0x1f0401587750df2 0x254c01087c90f7a 0x1afc4cd8395006e 0x121c4cc897108d6)))))) (q (q (q (q (q (w 0x258c7368023006a 0x2464019898d0002 0x3c0018161000a 0x2c7433282088047) (w 0x19c44cc80318c2e 0x25c400089630432 0x1bc33d40338926 0xd8c1aa80f7030a)) (q (w 0x11a43948c531c1a 0x16dc2ba84b908de 0x31cc29b88750b62 0x1da201ac3951a66) (w 0x1be43918ea318ea 0xd43e4802b0eea 0xe544c684250066 0x258c29b88751122))) (q (q (w 0x315c69d402b8002 0xdac5768ca30e96 0x1dcc3b1880906de 0x254c1b084d9057a) (w 0x44b1898d0056 0x266423589708057 0xce0008963090e 0x258c015899b0ce2)) (q (w 0x8c4378f430002 0x258c0018161000a 0xe00789190002 0x3e0018abb05b9) (w 0x27451783cb05b5 0xa011cc1d0dde 0x3c0008b0d0d86 0xae00086f6801f)))) (q (q (q (w 0x96c37c82751989 0x9fc0b3853300ce 0x2d845b58719063e 0x224c5ac812310ea) (w 0xe5463982291322 0x166c5a54035933a 0x35ac04e821f07da 0x8c32f866514ca)) (q (w 0x429583ab09d6 0x4643018448806f 0xfb42ec8a010c9e 0x35ac04e821f07ce) (w 0xe6011866514ca 0xdc01c81b903a9 0x26241148395006a 0x19dc5618347133a))) (q (q (w 0x121c30e867d1576 0x246a015c0090056 0xc002802b1576 0xe54005402b801e) (w 0x44c00889670842 0x11f46ce895907e2 0x44403d86650a2a 0x2c7431285d90452)) (q (w 0x35c265833d068e 0x251c4b28f350ffa 0x16ac18489f71d2a 0x2e00086730012) (w 0x17644ab84dd10c1 0x132c2358369067a 0x44aa8f350c2e 0xd4a01ac4870c3a))))) (q (q (q (q (w 0x29f43c88b29137e 0x1d141e440378a66 0xdc0108c510f92 0x3bbc08e81271d7e) (w 0x8a42fe824516da 0x1ec24389891322 0x8201bc39518e6 0x4343b9886b143e)) (q (w 0xda42958d21077e 0x1b4c2658625067a 0x241ca80371e6a 0xd403d84870002) (w 0xde1e98c508043 0xcf42ec852b1e8a 0x3cd430b84cb0c4a 0xe60b08001133a))) (q (q (w 0x10ec77782df0565 0x2b8436088710712 0x1c341e9803d0cbe 0xa8410e861b07c6) (w 0x17f45b08893197a 0xe42358989015a 0xd403d8021168e 0x121c30e80010012)) (q (w 0xda005c51b0016 0x17642958bbb00f6 0x132c312833d068e 0x3cd43fe86170da6) (w 0x2c486890b1236 0x58400280010056 0xa2002c003001e 0xda4333866514ca)))) (q (q (q (w 0x2214275875d0046 0x12457c895910c6 0xc2428d82291022 0x433586730002) (w 0x3c0008ba90ce2 0x20fa005c0050006 0xa7c32e85110022 0x3bbc5b682df0232)) (q (w 0x197c33286c10712 0xa8410e861b0e1a 0x259c4428d4f0d9a 0x8a400c895916c2) (w 0x146c08885fd00f6 0x19cc0048309128e 0x2c00286710002 0x2ea2001c003001e))) (q (q (w 0xe00280030002 0x19c4002c4870c39 0x210c18c801a8017 0x17ec778400f8002) (w 0x4352800f0023 0x45568bc0801f 0xa4c31a84568033 0x416e86d701ae)) (q (w 0x3c4ae866d071a 0x44ad801912c6 0xc64009400f8006 0x66261828e8027) (w 0x6e36b80270a8a 0x340018013108e 0x36007848705ba 0xb3c0e482070525)))))))) (q (q (q (q (q (q (q (w 0x23fc087819501ae 0x4e40386470dae 0x201c0fb84d70b8d 0x28f413140218dae) (w 0x8441482e900f2 0x191c33789530bfa 0x201c11483950026 0xc00784870d76)) (q (w 0x213a006c00d05ba 0x3442387650cde 0x18fa006c00f0006 0x121c35d880708d6) (w 0x73c42940138006 0x4009884706be 0x3400782dd0006 0x191a006c00f0ce2))) (q (q (w 0x3c00189770012 0x18d41494009801a 0x4e000838d084e 0x1b5c06b8765170e) (w 0x2433882dd0c2e 0x1312004c00f001a 0x3dd2006c0010006 0x4001895b1576)) (q (w 0x36001800d12fa 0x1b5c01380190bd9 0x2662007c00112ca 0x343b2801b005a) (w 0x343b280148033 0xb3c14940158032 0x35c08788ff054a 0x118c38c40198dae)))) (q (q (q (w 0x16a47a180190f62 0x400889631332 0xe540b087651cda 0x119400c89888023) (w 0x257434089468037 0x6c337800112ca 0x5843b28e6d0022 0x1b5c06b80128037)) (q (w 0x6c4c389990c2e 0x47a008c7650022 0x16a400c8f451632 0x400f84350d4a) (w 0xcc4cd401382c2 0x39b427d80110026 0x19b4008c1610eca 0x1394004800d002a))) (q (q (w 0x5400887650002 0x242008c009001a 0x127406c82150cde 0x45fa8001003e) (w 0x4e0088009001a 0x23fc1ca82df063d 0xc2408889470c46 0x107c095802f001e)) (q (w 0x3e000844101b2 0x3c000876509c9 0x2400680110026 0x24443b285028013) (w 0x4004890d0006 0x1bb411587ec8007 0x1420f40098e6a 0x25c2002c6710882))))) (q (q (q (q (w 0x4294400d8cde 0x463528962801f 0xa002c6b70009 0x14ac11040138116) (w 0x87416688850666 0x158404e8381068a 0x172c19c85f3027e 0x256c4b3800309f6)) (q (w 0xbec18a40158002 0x100c68440198006 0x189c49a85e919e6 0x20844a384d50cae) (w 0x98416f82e900f6 0x2fa431e822304be 0x67c17d820d043a 0x4c2fd831b09f6))) (q (q (w 0xc2a1800112ba 0x3e466689468037 0x18f416582d51042 0xd0c1c087c510c6) (w 0x6c00c8369067a 0x1d143e589e7110a 0x1fc43f381990eea 0x256c00a88430cea)) (q (w 0xc6c27d819f05f6 0x17ec23589671246 0x150c000895d0026 0x318421c40158006) (w 0x17cc09f85610a96 0x13ec17d85cb0672 0x6636b80d70006 0x1df413087551269)))) (q (q (q (w 0x1eb4004820d019e 0x279c3c683151996 0x42c08287750e8a 0x2c643f887e70fde) (w 0x18b44a3807b1682 0x228c35185450cc2 0xc6c27d819f05f6 0x17ec23589671246)) (q (w 0xc2a1895d0026 0x210c2d488630dae 0x2600080150032 0x208420d81ef0039) (w 0xbcc3e281590c7a 0xe241cd8775110a 0xe0433a8a7b0fe2 0x5400483690686))) (q (q (w 0x13ec00982fb0bf6 0x27dc001854312ba 0x44b2846b12ce 0x2436589628013) (w 0x2600089650006 0x56347800108f5 0x2600187490012 0x884448401b8cde)) (q (w 0x14dc1a2821d074e 0x84c2b0886f0702 0xc00483390c1e 0x18ec253401d92fa) (w 0x165407d80170a56 0x195c41486271faa 0x185c00982df05d2 0x128469785790736)))))) (q (q (q (q (q (w 0x324c3ed4017867a 0x1dcc314871d143e 0x15e45648d8b0ede 0x88200fc39b18e6) (w 0x7c00b886f0a6e 0xc6c27d819f0026 0x150c4c3893b0012 0x81c40e40178006)) (q (w 0x191402985d708be 0x195c16a824f151a 0xba441484d5018e 0xc2a182fb05be) (w 0xa4a010c6170026 0x13ac04e83a31a0e 0x744773402385f6 0x175c2e68c8501fa))) (q (q (w 0x8c30b80010886 0x56417d8331061e 0xc410e821f074e 0x195a013c4d50006) (w 0x104412782f105aa 0x1d441484d5004e 0x185c009854300c6 0xbec018821d0c7a)) (q (w 0x8c7a18b730006 0x88c0108331061e 0x87410f863d074e 0x22440ac8031041a) (w 0xc00982fb002e 0x74427897d0d56 0x3cec3d840178012 0x149c53e87230242)))) (q (q (q (w 0xe7c1aa82211016 0x254c11e83bf0af2 0xa0a010c39b1276 0xb9401084cd00ae) (w 0x7c1228ccb077e 0x1ec49d839b047a 0x361c253401f92a6 0x1654268855f0162)) (q (w 0x56430b840b03ce 0x15c3d840218006 0x1ec49d8f4310de 0x20a2013c84f12a6) (w 0x4c16f82e90042 0x88c103863c8043 0x1ec17d8d110053 0x150c4c389530bfa))) (q (q (w 0x8a015c0130006 0xe241038315043e 0x9c19e80210056 0xbec00b801f1122) (w 0xc6c27d819f0026 0x25f40018543130e 0x244cc801d109e 0x11ac4cd40178036)) (q (w 0x5c00ec01b1332 0x7e1d384ee802f 0x150c08784bd11fd 0x130c22840218006) (w 0x228c5fb85450cc2 0x1ac2011c6170dae 0x135c32c86270736 0x1b5c16f82e91052))))) (q (q (q (q (w 0x1ec438c89e70c2e 0x6442785a91e86 0x4c35580210012 0xda41068314804f) (w 0xe6c01383bb179a 0x261c4a985fd05f6 0x1dcc38f87410a86 0x16a47a187b10e42)) (q (w 0x840048019109e 0x9e00980030d56 0x20a41a181ef003d 0x150c16f82e90046) (w 0x7e00181590026 0x224400f80291771 0x17f438f8741004e 0x3d0c42789530f62))) (q (q (w 0x26642d480190042 0xbec355801b130e 0x5c00480030a86 0x24338801d0026) (w 0x243a480028013 0xce43818cc68013 0xbec00088430022 0xc18d8009000e)) (q (w 0xc6c00480070262 0x4c400340178006 0x42ce831b0012 0x32003c0170006) (w 0x2400382710012 0x360038e710002 0x400680050021 0x2b1401240058012)))) (q (q (q (w 0x202c40285390e46 0x1b64619895b0e2e 0x25642c086791d2a 0x150c000895f12ba) (w 0x1418980070012 0x24005839b0006 0x43f5400b800a 0x25d2006c0030626)) (q (w 0x5e00183131a6e 0xc4c3258d370d29 0x2400b80070006 0x16002800b001a) (w 0xd2a003c009001d 0x1a005c0030626 0x2400089590b5a 0x318c09687b2800f))) (q (q (w 0x17b2006c9e70ae2 0xc71a8439075a 0xd12007c6d701ae 0x3c257821d0686) (w 0x1eb4006895b03da 0x1fbc3ba8a1f1996 0x218c33a87f10fce 0x17ec4af80070c1e)) (q (w 0xce42a1895d0026 0x40028885028a 0x210c0088bf50006 0x65c00180010afa) (w 0x126a006c0070552 0xb7c0d2826500ea 0x189c58e8657041a 0x1a9c357865f0d0a))))))) (q (q (q (w 0x218a007c0130002 0x3c1b4833d060e 0x2c042da852b095a 0x1d14491895f0ae2) (w 0x287c3f389e70fe2 0x17ec00486750fde 0xc2a1800112ba 0xb1c023400f8026)) (q (w 0x24d41e1860b0e9e 0x189c16f81a50f5a 0x43c47f886301ae 0x3c4ad85a90dae) (w 0x251c4af844113ee 0x1f9c4f3892301c6 0x285c00887751996 0x17ec33a87f10e46))) (q (q (w 0x244b1854312ba 0x3400180070002 0x1c15480150026 0x53c29f809c8013) (w 0x4442800b02aa 0x24189800505f6 0x381310006 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h16 h26 h28 h32 h44 h56 h58 h64 h74 h108 h114 h116 h120 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2610326 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3880,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 (R u1 Z836 1) 21),Z1785,(R (R Z2668 u50 50) u56 56)⟩,⟨⟨Z172,Z3968,Z172,Z172⟩,(R u21 Z1049 21),(R u101 Z1938 101),(R u121 Z3132 121)⟩,⟨⟨(R u65 Z450 65),(R Z4047 u26 26),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 Z1274 121),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3378⟩,⟨⟨Z618,Z4140,Z618,Z618⟩,Z1545,Z2401,Z3645⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3907,(R u65 Z32 65),(R u65 Z32 65)⟩,Z930,Z1814,(R u114 Z2796 114)⟩,⟨⟨Z191,Z3986,Z191,Z191⟩,(R u85 Z1103 85),(R u101 Z1996 101),(R Z3205 u122 122)⟩,⟨⟨Z517,Z4080,Z517,Z517⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),(R u101 Z2316 101),Z3437⟩,⟨Z688,Z1571,Z2426,Z3707⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3928,(R Z87 u74 74),(R Z87 u74 74)⟩,Z972,(R Z1866 u108 108),Z2851⟩,⟨⟨Z331,Z4007,Z331,Z331⟩,(R u21 Z1141 21),Z2044,(R Z3260 u123 123)⟩,⟨⟨Z542,Z4100,Z542,Z542⟩,Z1429,Z2349,Z3512⟩,⟨(R Z722 u74 74),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R Z2484 u108 108),Z3760⟩⟩,⟨⟨⟨Z139,Z3949,Z139,Z139⟩,(R Z1013 u28 28),(R u101 Z1896 101),(R u121 Z2940 121)⟩,⟨⟨Z388,Z4027,Z388,Z388⟩,(R u32 Z1187 32),(R u121 Z2102 121),Z3319⟩,⟨⟨Z565,Z4119,Z565,Z565⟩,(R u85 Z1488 85),Z2376,Z3577⟩,⟨Z775,Z1751,Z2613,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3885,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 (R u65 Z873 65) 85),Z1796,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z176,Z3972,Z176,Z176⟩,(R u85 Z1064 85),Z1958,(R u121 Z3144 121)⟩,⟨⟨Z466,Z4052,Z466,Z466⟩,Z1315,(R (R Z2217 u108 108) u123 123),Z3399⟩,⟨⟨Z647,Z4152,Z647,Z647⟩,Z1553,Z2411,Z3654⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3915,(R u1 Z37 1),(R u1 Z37 1)⟩,Z945,Z1824,Z2823⟩,⟨⟨(R Z270 u5 5),Z3992,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1108 85),(R u101 Z2000 101),(R Z3210 u122 122)⟩,⟨⟨Z521,Z4084,Z521,Z521⟩,Z1372,Z2325,Z3454⟩,⟨(R Z693 u16 16),Z1592,Z2432,Z3716⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3933,(R u1 Z91 1),(R u1 Z91 1)⟩,Z982,(R (R Z1870 u108 108) u116 116),(R u120 Z2888 120)⟩,⟨⟨Z335,Z4013,Z335,Z335⟩,Z1154,Z2048,(R u120 Z3292 120)⟩,⟨⟨Z546,Z4104,Z546,Z546⟩,Z1436,Z2361,Z3519⟩,⟨(R Z747 u16 16),(R u37 (R u1 Z1672 1) 37),(R u121 (R u114 Z2516 114) 121),Z3764⟩⟩,⟨⟨⟨Z150,Z3954,Z150,Z150⟩,Z1017,(R u37 Z1906 37),(R u121 Z2944 121)⟩,⟨⟨Z402,Z4032,Z402,Z402⟩,(R u32 Z1199 32),Z2117,Z3323⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4124,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,Z1500,Z2383,Z3613⟩,⟨Z807,(R u114 Z1755 114),(R Z2619 u59 59),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3898,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z908 u26 26) u50 50),Z1800,Z2753⟩,⟨⟨Z180,Z3978,Z180,Z180⟩,(R u85 Z1073 85),(R u37 Z1969 37),(R u58 Z3177 58)⟩,⟨⟨Z477,Z4056,Z477,Z477⟩,(R Z1336 u122 122),(R Z2222 u123 123),Z3418⟩,⟨⟨Z657,Z4158,Z657,Z657⟩,(R u32 Z1558 32),Z2415,Z3661⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3919,(R u1 Z44 1),(R u1 Z44 1)⟩,Z957,(R Z1839 u44 44),(R u120 Z2837 120)⟩,⟨⟨Z288,Z3996,Z288,Z288⟩,(R u85 Z1112 85),Z2020,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z530,Z4090,Z530,Z530⟩,(R Z1390 u123 123),Z2333,Z3488⟩,⟨Z705,Z1598,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3722⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3938,(R u65 Z116 65),(R u65 Z116 65)⟩,Z988,(R u37 Z1882 37),(R u120 Z2900 120)⟩,⟨⟨Z346,(R Z4017 u26 26),Z346,Z346⟩,(R u85 Z1166 85),(R u120 Z2053 120),(R u120 Z3298 120)⟩,⟨⟨Z551,Z4109,Z551,Z551⟩,Z1447,Z2367,Z3525⟩,⟨Z753,(R u101 (R u65 Z1704 65) 101),(R (R (R u114 Z2588 114) u116 116) u122 122),Z3792⟩⟩,⟨⟨⟨Z156,Z3959,Z156,Z156⟩,Z1029,(R u37 Z1910 37),(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z406,(R Z4037 u26 26),Z406,Z406⟩,(R u120 Z1218 120),(R (R Z2164 u108 108) u122 122),Z3331⟩,⟨⟨Z599,Z4130,Z599,Z599⟩,(R u32 Z1515 32),Z2388,Z3617⟩,⟨Z814,Z1760,(R (R Z2642 u116 116) u123 123),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3902,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u114 Z924 114),Z1810,(R u120 (R u114 Z2791 114) 120)⟩,⟨⟨Z185,Z3982,Z185,Z185⟩,(R u21 Z1078 21),(R u101 Z1986 101),Z3198⟩,⟨⟨Z512,Z4062,Z512,Z512⟩,(R (R Z1340 u74 74) u122 122),(R u101 Z2307 101),Z3432⟩,⟨⟨(R Z669 u69 69),Z4165,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u32 Z1562 32),Z2420,Z3668⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3923 u26 26),(R u65 Z65 65),(R u65 Z65 65)⟩,Z968,(R Z1844 u44 44),(R u120 Z2841 120)⟩,⟨⟨(R Z298 u69 69),Z4000,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1131 21),(R Z2034 u56 56),Z3245⟩,⟨⟨Z534,Z4094,Z534,Z534⟩,Z1422,Z2343,Z3505⟩,⟨Z717,(R Z1603 u96 96),Z2465,Z3752⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3943,(R u65 Z127 65),(R u65 Z127 65)⟩,Z999,(R u101 Z1891 101),(R u120 Z2909 120)⟩,⟨⟨Z372,Z4022,Z372,Z372⟩,(R u85 Z1170 85),Z2059,(R u120 Z3307 120)⟩,⟨⟨Z557,Z4114,Z557,Z557⟩,(R u85 Z1478 85),Z2372,Z3550⟩,⟨Z771,(R Z1736 u50 50),(R (R (R u114 Z2593 114) u116 116) u122 122),Z3820⟩⟩,⟨⟨⟨Z160,Z3963,Z160,Z160⟩,(R Z1039 u116 116),(R u101 Z1933 101),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨(R u65 Z443 65),(R Z4041 u26 26),(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1229 u96 96),(R (R (R Z2169 u74 74) u108 108) u122 122),Z3339⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4135,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,Z1533,Z2392,Z3632⟩,⟨(R Z826 u96 96),Z1773,Z2655,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3881,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 (R u1 Z842 1) 21),Z1787,Z2700⟩,⟨⟨Z173,Z3969,Z173,Z173⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1939 101),(R u121 Z3137 121)⟩,⟨⟨(R Z455 u74 74),(R Z4048 u26 26),(R Z455 u74 74),(R Z455 u74 74)⟩,(R u121 Z1277 121),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3384⟩,⟨⟨(R Z643 u5 5),Z4148,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1546,Z2402,Z3649⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3908,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z936,Z1817,(R u114 Z2797 114)⟩,⟨⟨Z192,Z3989,Z192,Z192⟩,(R u85 Z1104 85),(R u101 Z1997 101),(R Z3206 u122 122)⟩,⟨⟨Z518,Z4081,Z518,Z518⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),(R u101 Z2317 101),Z3439⟩,⟨Z690,Z1572,Z2427,Z3708⟩⟩,⟨⟨⟨Z88,Z3929,Z88,Z88⟩,Z979,(R Z1867 u116 116),Z2852⟩,⟨⟨Z332,Z4008,Z332,Z332⟩,(R u21 Z1142 21),(R u120 Z2045 120),(R Z3262 u123 123)⟩,⟨⟨Z543,Z4101,Z543,Z543⟩,Z1430,Z2354,Z3514⟩,⟨(R Z723 u74 74),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2485,Z3761⟩⟩,⟨⟨⟨Z141,Z3950,Z141,Z141⟩,(R Z1014 u28 28),(R u101 Z1898 101),(R u121 Z2941 121)⟩,⟨⟨Z396,Z4028,Z396,Z396⟩,(R u32 Z1190 32),(R u121 Z2106 121),Z3320⟩,⟨⟨Z567,Z4121,Z567,Z567⟩,(R u85 Z1490 85),Z2377,Z3578⟩,⟨Z776,(R u114 Z1752 114),(R (R Z2615 u49 49) u59 59),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3886,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 (R u65 Z875 65) 85),Z1797,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z177,Z3974,Z177,Z177⟩,(R u85 Z1066 85),(R u37 Z1959 37),(R u121 Z3150 121)⟩,⟨⟨Z470,Z4053,Z470,Z470⟩,Z1316,(R (R Z2219 u108 108) u123 123),Z3412⟩,⟨⟨Z648,Z4153,Z648,Z648⟩,(R u32 Z1554 32),Z2412,Z3656⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3916,(R u1 Z39 1),(R u1 Z39 1)⟩,Z946,Z1825,Z2824⟩,⟨⟨Z284,Z3993,Z284,Z284⟩,(R u85 Z1109 85),Z2009,Z3211⟩,⟨⟨Z522,Z4085,Z522,Z522⟩,Z1375,Z2329,Z3458⟩,⟨(R Z695 u16 16),Z1595,Z2435,Z3718⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3934,(R u1 Z102 1),(R u1 Z102 1)⟩,Z983,(R u37 Z1873 37),(R u120 Z2893 120)⟩,⟨⟨Z336,Z4014,Z336,Z336⟩,(R u85 Z1156 85),(R u120 Z2049 120),Z3293⟩,⟨⟨Z547,Z4105,Z547,Z547⟩,Z1440,Z2362,Z3521⟩,⟨(R Z748 u16 16),(R u101 (R u65 Z1692 65) 101),(R u114 Z2573 114),Z3784⟩⟩,⟨⟨⟨Z151,Z3955,Z151,Z151⟩,Z1020,(R u37 Z1907 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z403,Z4033,Z403,Z403⟩,(R Z1205 u56 56),Z2135,Z3325⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4126,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,(R u32 Z1503 32),Z2385,Z3614⟩,⟨Z808,Z1756,Z2636,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3899,(R u65 Z21 65),(R u65 Z21 65)⟩,Z920,Z1801,(R (R Z2775 u50 50) u56 56)⟩,⟨⟨Z181,Z3979,Z181,Z181⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1970 37),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R Z480 u26 26),Z4058,(R Z480 u26 26),(R Z480 u26 26)⟩,(R (R Z1337 u74 74) u122 122),Z2276,Z3424⟩,⟨⟨Z660,Z4159,Z660,Z660⟩,(R u32 Z1559 32),Z2416,Z3663⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3920,(R u1 Z45 1),(R u1 Z45 1)⟩,Z959,(R Z1840 u44 44),(R u120 Z2838 120)⟩,⟨⟨Z290,Z3997,Z290,Z290⟩,Z1128,Z2022,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z531,Z4091,Z531,Z531⟩,(R Z1391 u123 123),Z2340,Z3495⟩,⟨Z706,Z1599,(R (R Z2459 u16 16) u64 64),Z3724⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3939,(R u65 Z117 65),(R u65 Z117 65)⟩,Z989,(R u37 (R Z1888 u5 5) 37),(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨(R Z349 u69 69),Z4018,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1167 85),(R u120 Z2054 120),(R u120 Z3301 120)⟩,⟨⟨Z554,Z4111,Z554,Z554⟩,(R u21 Z1449 21),Z2368,Z3540⟩,⟨Z754,Z1712,(R (R (R u114 Z2589 114) u116 116) u122 122),Z3793⟩⟩,⟨⟨⟨Z157,Z3960,Z157,Z157⟩,Z1036,(R u37 Z1911 37),Z3052⟩,⟨⟨(R u1 Z408 1),(R Z4038 u26 26),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u120 Z1221 120),(R (R (R Z2166 u74 74) u108 108) u122 122),Z3333⟩,⟨⟨Z608,Z4131,Z608,Z608⟩,(R u32 Z1516 32),Z2389,Z3618⟩,⟨Z816,Z1765,(R (R Z2644 u116 116) u123 123),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3904,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u114 Z925 114),Z1811,(R u120 (R u114 Z2792 114) 120)⟩,⟨⟨Z187,(R Z3983 u26 26),Z187,Z187⟩,(R u21 Z1079 21),(R u101 Z1987 101),Z3199⟩,⟨⟨Z513,Z4063,Z513,Z513⟩,Z1341,(R u101 Z2310 101),Z3433⟩,⟨⟨(R Z670 u69 69),Z4166,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u32 Z1563 32),Z2421,Z3670⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3924,(R u65 Z67 65),(R u65 Z67 65)⟩,Z969,Z1845,(R u120 Z2842 120)⟩,⟨⟨Z300,Z4003,Z300,Z300⟩,(R u21 Z1132 21),(R Z2035 u56 56),Z3257⟩,⟨⟨Z538,Z4097,Z538,Z538⟩,Z1423,Z2344,Z3508⟩,⟨(R Z719 u74 74),(R u32 (R (R Z1627 u16 16) u28 28) 32),Z2477,Z3756⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3944 u26 26),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1008,(R u101 Z1892 101),(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨(R Z375 u16 16),Z4023,(R Z375 u16 16),(R Z375 u16 16)⟩,(R u85 Z1171 85),(R u121 Z2093 121),(R Z3313 u96 96)⟩,⟨⟨Z558,Z4115,Z558,Z558⟩,(R u85 Z1481 85),Z2373,Z3572⟩,⟨Z772,(R Z1737 u50 50),Z2594,Z3821⟩⟩,⟨⟨⟨Z161,(R Z3964 u26 26),Z161,Z161⟩,(R Z1040 u116 116),(R u101 Z1934 101),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R u65 Z446 65),(R Z4043 u26 26),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u121 Z1265 121),Z2170,Z3341⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4136,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,Z1536,Z2394,Z3639⟩,⟨(R Z827 u96 96),Z1774,Z2656,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3883,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 (R u65 Z862 65) 85),Z1788,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z174,Z3970,Z174,Z174⟩,(R u85 Z1060 85),(R u101 Z1940 101),(R u121 Z3138 121)⟩,⟨⟨Z460,(R Z4049 u26 26),Z460,Z460⟩,(R u121 Z1280 121),(R (R Z2195 u44 44) u59 59),Z3388⟩,⟨⟨(R Z644 u5 5),Z4149,(R Z644 u5 5),(R Z644 u5 5)⟩,(R Z1547 u96 96),Z2408,Z3651⟩⟩,⟨⟨⟨Z35,Z3909,Z35,Z35⟩,Z941,Z1818,(R u114 Z2798 114)⟩,⟨⟨Z193,Z3990,Z193,Z193⟩,(R u85 Z1106 85),(R u101 Z1998 101),(R Z3207 u122 122)⟩,⟨⟨Z519,Z4082,Z519,Z519⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),(R u101 Z2320 101),Z3445⟩,⟨Z691,Z1573,Z2428,Z3710⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3930,(R u1 Z89 1),(R u1 Z89 1)⟩,Z980,(R (R Z1868 u108 108) u116 116),Z2858⟩,⟨⟨Z333,Z4011,Z333,Z333⟩,(R u21 Z1143 21),Z2046,(R Z3263 u123 123)⟩,⟨⟨Z544,Z4102,Z544,Z544⟩,Z1434,Z2356,Z3515⟩,⟨Z724,Z1659,(R Z2486 u108 108),Z3762⟩⟩,⟨⟨⟨Z146,Z3951,Z146,Z146⟩,(R Z1015 u28 28),(R u101 (R Z1904 u69 69) 101),(R u121 Z2942 121)⟩,⟨⟨Z400,Z4029,Z400,Z400⟩,(R u32 Z1193 32),(R u121 Z2109 121),Z3321⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4122,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,(R u85 Z1493 85),Z2379,Z3579⟩,⟨Z804,Z1753,(R (R Z2616 u49 49) u59 59),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3896,(R u1 Z16 1),(R u1 Z16 1)⟩,Z883,Z1798,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z178,Z3975,Z178,Z178⟩,(R u85 Z1068 85),(R u37 Z1960 37),Z3155⟩,⟨⟨Z472,Z4054,Z472,Z472⟩,Z1319,(R (R Z2220 u108 108) u123 123),Z3415⟩,⟨⟨Z651,Z4156,Z651,Z651⟩,(R u32 Z1556 32),Z2413,Z3658⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3917,(R u1 Z40 1),(R u1 Z40 1)⟩,Z954,Z1828,(R Z2829 u56 56)⟩,⟨⟨Z286,Z3994,Z286,Z286⟩,(R u85 Z1110 85),Z2011,Z3231⟩,⟨⟨Z525,Z4086,Z525,Z525⟩,Z1381,Z2330,Z3465⟩,⟨Z700,Z1596,Z2437,Z3719⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3935,(R u1 Z103 1),(R u1 Z103 1)⟩,Z984,(R u37 Z1874 37),(R u120 Z2894 120)⟩,⟨⟨Z343,Z4015,Z343,Z343⟩,(R u85 Z1157 85),Z2050,(R u120 Z3295 120)⟩,⟨⟨Z548,Z4107,Z548,Z548⟩,(R Z1445 u96 96),Z2365,Z3522⟩,⟨(R Z749 u16 16),(R u101 (R u65 Z1698 65) 101),(R u114 Z2577 114),Z3787⟩⟩,⟨⟨⟨Z152,Z3956,Z152,Z152⟩,Z1021,(R u37 Z1908 37),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z404,(R Z4034 u26 26),Z404,Z404⟩,Z1214,(R (R Z2139 u41 41) u44 44),Z3327⟩,⟨⟨Z596,Z4127,Z596,Z596⟩,(R u32 Z1504 32),Z2386,Z3615⟩,⟨Z810,(R u114 Z1757 114),Z2639,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3900,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u114 Z922 114),Z1808,(R (R Z2776 u50 50) u56 56)⟩,⟨⟨Z182,Z3980,Z182,Z182⟩,Z1076,(R u37 Z1972 37),Z3187⟩,⟨⟨(R Z483 u26 26),Z4059,(R Z483 u26 26),(R Z483 u26 26)⟩,(R (R Z1338 u74 74) u122 122),(R u37 Z2278 37),Z3425⟩,⟨⟨(R Z666 u69 69),Z4160,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u32 Z1560 32),Z2417,Z3665⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3921,(R u65 Z62 65),(R u65 Z62 65)⟩,Z962,(R Z1842 u44 44),(R u120 Z2839 120)⟩,⟨⟨Z291,Z3998,Z291,Z291⟩,Z1129,Z2026,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z532,Z4092,Z532,Z532⟩,(R Z1392 u123 123),Z2341,Z3496⟩,⟨Z707,(R Z1600 u96 96),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3743⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3940,(R u65 Z118 65),(R u65 Z118 65)⟩,Z995,(R u101 Z1889 101),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨Z353,Z4020,Z353,Z353⟩,(R u85 Z1168 85),(R u120 Z2056 120),Z3302⟩,⟨⟨Z555,Z4112,Z555,Z555⟩,(R u21 Z1455 21),Z2369,Z3545⟩,⟨Z755,Z1723,(R (R (R u114 Z2591 114) u116 116) u122 122),Z3810⟩⟩,⟨⟨⟨Z158,Z3961,Z158,Z158⟩,(R Z1037 u116 116),Z1931,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨(R u1 Z411 1),(R Z4039 u26 26),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u120 Z1224 120),(R (R (R Z2167 u74 74) u108 108) u122 122),Z3335⟩,⟨⟨(R Z612 u74 74),Z4132,(R Z612 u74 74),(R Z612 u74 74)⟩,(R Z1525 u26 26),Z2390,Z3619⟩,⟨Z818,Z1770,(R (R Z2645 u116 116) u123 123),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3905,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u114 Z927 114),Z1812,(R u120 Z2793 120)⟩,⟨⟨Z188,(R Z3984 u26 26),Z188,Z188⟩,(R u21 Z1080 21),(R u101 Z1988 101),Z3200⟩,⟨⟨Z515,Z4064,Z515,Z515⟩,Z1358,(R u101 Z2311 101),Z3434⟩,⟨⟨Z671,Z4167,Z671,Z671⟩,Z1566,Z2424,Z3672⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3926,(R u65 Z68 65),(R u65 Z68 65)⟩,Z970,Z1848,Z2849⟩,⟨⟨(R Z323 u5 5),Z4004,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1133 21),Z2042,(R Z3258 u123 123)⟩,⟨⟨Z539,Z4098,Z539,Z539⟩,Z1424,Z2345,Z3509⟩,⟨(R Z720 u74 74),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R Z2482 u108 108),Z3758⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3945,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1010 u28 28),(R u101 Z1894 101),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨(R Z378 u16 16),Z4024,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1180,(R u121 Z2096 121),Z3317⟩,⟨⟨Z559,Z4117,Z559,Z559⟩,(R u85 Z1482 85),Z2374,Z3574⟩,⟨Z773,Z1749,Z2600,Z3823⟩⟩,⟨⟨⟨Z163,Z3965,Z163,Z163⟩,(R Z1041 u116 116),(R u101 Z1936 101),(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨(R u65 Z447 65),(R Z4044 u26 26),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u121 Z1268 121),Z2188,Z3352⟩,⟨⟨(R Z616 u108 108),Z4138,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1543,Z2395,Z3641⟩,⟨(R Z829 u96 96),Z1775,Z2657,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3884,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 (R u65 Z868 65) 85),Z1791,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z175,Z3971,Z175,Z175⟩,(R u85 Z1062 85),Z1957,(R u121 Z3143 121)⟩,⟨⟨Z463,Z4051,Z463,Z463⟩,Z1282,(R (R Z2196 u41 41) u59 59),Z3395⟩,⟨⟨Z645,Z4151,Z645,Z645⟩,(R Z1550 u96 96),Z2409,Z3652⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3911,(R u1 Z36 1),(R u1 Z36 1)⟩,Z943,Z1819,Z2806⟩,⟨⟨Z247,Z3991,Z247,Z247⟩,(R u85 Z1107 85),(R u101 Z1999 101),(R Z3209 u122 122)⟩,⟨⟨Z520,Z4083,Z520,Z520⟩,(R (R Z1366 u28 28) u59 59),(R u101 Z2322 101),Z3449⟩,⟨(R Z692 u16 16),Z1591,Z2429,Z3715⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3931,(R u1 Z90 1),(R u1 Z90 1)⟩,Z981,(R (R Z1869 u108 108) u116 116),(R u120 Z2887 120)⟩,⟨⟨Z334,Z4012,Z334,Z334⟩,(R u21 Z1144 21),(R u120 Z2047 120),Z3291⟩,⟨⟨Z545,Z4103,Z545,Z545⟩,Z1435,Z2358,Z3517⟩,⟨Z742,(R u37 (R u1 Z1666 1) 37),(R Z2487 u108 108),Z3763⟩⟩,⟨⟨⟨Z149,Z3952,Z149,Z149⟩,Z1016,Z1905,(R u121 Z2943 121)⟩,⟨⟨Z401,Z4031,Z401,Z401⟩,(R u32 Z1196 32),Z2112,Z3322⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4123,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1496,Z2382,Z3602⟩,⟨Z805,(R u114 Z1754 114),(R (R Z2618 u49 49) u59 59),Z3858⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3897,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z895,Z1799,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z179,Z3976,Z179,Z179⟩,(R u85 Z1069 85),(R u37 Z1961 37),Z3158⟩,⟨⟨Z474,Z4055,Z474,Z474⟩,Z1325,(R (R Z2221 u108 108) u123 123),Z3417⟩,⟨⟨Z656,Z4157,Z656,Z656⟩,(R u32 Z1557 32),Z2414,Z3660⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3918,(R u1 Z43 1),(R u1 Z43 1)⟩,Z956,Z1837,(R Z2830 u56 56)⟩,⟨⟨Z287,Z3995,Z287,Z287⟩,(R u85 Z1111 85),Z2016,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z528,Z4089,Z528,Z528⟩,(R Z1389 u123 123),Z2332,Z3467⟩,⟨Z701,Z1597,(R (R Z2456 u44 44) u64 64),Z3721⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3937,(R u65 Z115 65),(R u65 Z115 65)⟩,Z985,(R u37 Z1878 37),(R u120 Z2899 120)⟩,⟨⟨Z344,Z4016,Z344,Z344⟩,(R u85 Z1159 85),(R u120 Z2051 120),Z3296⟩,⟨⟨Z550,Z4108,Z550,Z550⟩,(R Z1446 u96 96),Z2366,Z3524⟩,⟨Z751,(R u101 (R u65 Z1703 65) 101),(R u114 Z2586 114),Z3789⟩⟩,⟨⟨⟨Z155,Z3958,Z155,Z155⟩,Z1023,(R u37 Z1909 37),(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z405,(R Z4036 u26 26),Z405,Z405⟩,(R u120 Z1215 120),Z2148,Z3328⟩,⟨⟨Z597,Z4128,Z597,Z597⟩,(R u32 Z1514 32),Z2387,Z3616⟩,⟨Z812,(R u114 Z1758 114),(R (R Z2641 u116 116) u123 123),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3901 u26 26),(R u65 Z23 65),(R u65 Z23 65)⟩,Z923,Z1809,(R u120 (R u114 Z2790 114) 120)⟩,⟨⟨Z184,Z3981,Z184,Z184⟩,(R u21 Z1077 21),(R u101 Z1985 101),Z3188⟩,⟨⟨(R Z484 u26 26),Z4060,(R Z484 u26 26),(R Z484 u26 26)⟩,(R (R Z1339 u74 74) u122 122),(R u101 Z2304 101),Z3427⟩,⟨⟨(R Z668 u69 69),Z4161,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u32 Z1561 32),Z2418,Z3666⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3922,(R u65 Z64 65),(R u65 Z64 65)⟩,Z967,(R Z1843 u44 44),(R u120 Z2840 120)⟩,⟨⟨Z293,Z3999,Z293,Z293⟩,(R u21 Z1130 21),Z2029,Z3241⟩,⟨⟨Z533,Z4093,Z533,Z533⟩,(R Z1393 u123 123),Z2342,Z3500⟩,⟨Z713,(R Z1601 u96 96),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3746⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3941,(R u65 Z126 65),(R u65 Z126 65)⟩,Z996,(R u101 Z1890 101),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z363,Z4021,Z363,Z363⟩,(R u85 Z1169 85),(R u120 Z2057 120),(R u120 Z3304 120)⟩,⟨⟨Z556,Z4113,Z556,Z556⟩,(R u85 Z1475 85),Z2371,Z3546⟩,⟨Z759,Z1727,(R (R u114 Z2592 114) u122 122),Z3816⟩⟩,⟨⟨⟨Z159,Z3962,Z159,Z159⟩,(R Z1038 u116 116),(R u101 Z1932 101),(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨(R u1 Z417 1),(R Z4040 u26 26),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u120 Z1227 120),(R (R Z2168 u74 74) u122 122),Z3337⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4134,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,Z1532,Z2391,Z3620⟩,⟨Z821,Z1771,(R Z2646 u123 123),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3906,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u114 Z929 114),Z1813,(R u120 Z2794 120)⟩,⟨⟨Z190,Z3985,Z190,Z190⟩,(R u21 Z1081 21),(R u101 Z1995 101),Z3204⟩,⟨⟨Z516,Z4079,Z516,Z516⟩,(R (R Z1362 u25 25) u28 28),(R u101 Z2313 101),Z3436⟩,⟨Z677,Z1569,Z2425,Z3689⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3927,(R u65 Z71 65),(R u65 Z71 65)⟩,Z971,(R (R Z1865 u108 108) u116 116),Z2850⟩,⟨⟨(R Z326 u5 5),Z4006,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1140 21),(R u120 Z2043 120),(R Z3259 u123 123)⟩,⟨⟨Z541,Z4099,Z541,Z541⟩,Z1428,Z2348,Z3510⟩,⟨Z721,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R Z2483 u108 108),Z3759⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3947,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1011 u28 28),(R u101 Z1895 101),(R u121 Z2939 121)⟩,⟨⟨(R Z379 u16 16),Z4025,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1182,(R u121 Z2100 121),Z3318⟩,⟨⟨Z562,Z4118,Z562,Z562⟩,(R u85 Z1487 85),Z2375,Z3575⟩,⟨Z774,(R u114 Z1750 114),Z2601,Z3824⟩⟩,⟨⟨⟨Z164,Z3967,Z164,Z164⟩,(R u21 Z1044 21),(R u101 Z1937 101),(R (R (R Z3104 u108 108) u116 116) u122 122)⟩,⟨⟨(R u65 Z449 65),(R Z4045 u26 26),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u121 Z1271 121),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3359⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4139,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,Z1544,Z2399,Z3642⟩,⟨Z830,Z1782,Z2667,Z3879⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
