import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087604776) (lf 57349) (lf 57349)) (lf 1925293) (lf 7449862223) (lf 69826438291503)) (node (node (lf 1122437) (lf 138552827412566) (lf 1122437) (lf 1122437)) (lf 12550856883) (lf 531476438915366934) (lf 17114783975)) (node (lf 14429642899) (lf 138551150198964) (lf 1826911) (lf 3350935)) (node (lf 55528894275589) (lf 14430036103) (lf 9003074083391570215076) (lf 3228003))) (node (node (node (lf 1597575) (lf 125356405981236) (lf 1597575) (lf 1597575)) (lf 15906250925) (lf 1513254010252525584) (lf 1153052362330144944)) (node (node (lf 44533509398541) (lf 139653412798566) (lf 44533509398541) (lf 44533509398541)) (lf 34638307680295) (lf 1777879) (lf 17114816731)) (node (lf 12550627475) (lf 140200551833775) (lf 15101321431) (lf 3227941)) (node (lf 30239724216359) (lf 972891882010476680) (lf 131407143297191) (lf 3187075))) (node (node (node (lf 11074117765) (lf 139650191573046) (lf 11074117765) (lf 11074117765)) (lf 16040468655) (lf 5839167571) (lf 2056437)) (node (lf 7748434236364146507923) (lf 1499305) (lf 14698569883) (lf 9445872513900345000124)) (node (lf 14966513807) (lf 581699) (lf 436900847076114464) (lf 3227955)) (node (lf 127005875298439) (lf 1794253) (lf 1908967) (lf 126453501706256))) (node (node (node (lf 11208351879) (lf 16913031292) (lf 11208351879) (lf 11208351879)) (lf 11879702697) (lf 414377900465750036) (lf 16980549845)) (node (lf 117110136283269) (lf 8389107771) (lf 68725718556749) (lf 9445881518900173848766)) (node (lf 1335331) (lf 14295801989) (lf 1876069) (lf 3162443)) (node (lf 97318121824393) (lf 14027432133) (lf 1941613) (lf 14362632278)))) (node (node (node (node (lf 155655) (lf 125355600674856) (lf 155655) (lf 155655)) (lf 1925307) (lf 14966989007) (lf 16040911055)) (node (node (lf 1384585) (lf 15033262176) (lf 1384585) (lf 1384585)) (lf 29140480991253) (lf 122609976533143) (lf 16577781943)) (node (lf 14429905047) (lf 4228341815) (lf 69825498701911) (lf 3293453)) (node (lf 125905692598437) (lf 127008023044231) (lf 61029942616103) (lf 3178861))) (node (node (node (lf 1089541) (lf 138550545711156) (lf 1089541) (lf 1089541)) (lf 12684992653) (lf 15101206735) (lf 1153051262549885104)) (node (node (lf 7674638256168252850312) (lf 17047576702) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 279253416822489110) (lf 1843417) (lf 68727732019293)) (node (lf 2214813717) (lf 4228358193) (lf 140202699612375) (lf 3211559)) (node (lf 56627600613383) (lf 1044953874766004360) (lf 9076843046387410583718) (lf 3309947))) (node (node (node (lf 13221798021) (lf 14362894422) (lf 13221798021) (lf 13221798021)) (lf 12819226767) (lf 102157552558725185994768402) (lf 2056439)) (node (lf 46732801122323) (lf 4094124083) (lf 53332555817045) (lf 2089087)) (node (lf 999903581619568790) (lf 1630403) (lf 141302345490653) (lf 3277119)) (node (lf 8486322024707295297670) (lf 1925327) (lf 15638241449) (lf 11274616867))) (node (node (node (lf 13356032135) (lf 123159530176596) (lf 13356032135) (lf 13356032135)) (lf 11879653521) (lf 9003002018649834406084) (lf 16443416757)) (node (lf 47832446984199) (lf 4094074925) (lf 123709890978005) (lf 17249067233)) (node (lf 811043) (lf 125908377182341) (lf 57731139018789) (lf 3293515)) (node (lf 15637815465) (lf 15906480325) (lf 13429788191944845393964) (lf 15302156388)))) (node (node (node (node (lf 548883) (lf 138549740404776) (lf 548883) (lf 548883)) (lf 4094042157) (lf 16040714439) (lf 16040714415)) (node (node (lf 112161729912964) (lf 126459138850916) (lf 112161729912964) (lf 112161729912964)) (lf 29140413874196) (lf 9076770979996205891734) (lf 8389615707)) (node (lf 1319063) (lf 8523341871) (lf 12913153249393756520526) (lf 3211543)) (node (lf 125906229502117) (lf 15637995717) (lf 61029808136231) (lf 3211631))) (node (node (node (lf 2483200005) (lf 116560447045686) (lf 2483200005) (lf 2483200005)) (lf 3288719399) (lf 1712333) (lf 1007715)) (node (lf 3422724115) (lf 531458844581478422) (lf 8255152219) (lf 68727664771132)) (node (lf 6241394709) (lf 34088887386144) (lf 14967038159) (lf 3326247)) (node (lf 88859811084653856798556166) (lf 647235) (lf 7047274597) (lf 98965710602256))) (node (node (node (lf 4764803079) (lf 15302418532) (lf 4764803079) (lf 4764803079)) (lf 3288719401) (lf 14698602707) (lf 2056419)) (node (lf 46732801122309) (lf 4501284810151336230938) (lf 6241869909) (lf 572024230805094462)) (node (lf 270353) (lf 55531042086981) (lf 9445746397716005191840) (lf 3293509)) (node (lf 468400752277372964) (lf 1679437) (lf 893035) (lf 12214255651))) (node (node (node (lf 1188959098322862084) (lf 15772319828) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 3959857203) (lf 9003002017000365523092) (lf 974935)) (node (lf 12282159251) (lf 8389107757) (lf 139103322218709) (lf 3187075)) (node (lf 1859747) (lf 56630151012359) (lf 468429893160960036) (lf 3342673)) (node (lf 385059) (lf 8707854109071898083468) (lf 16980484301) (lf 1925283)))) (node (node (node (node (lf 1335429) (lf 13087703092) (lf 1335429) (lf 1335429)) (lf 7315365933) (lf 8781650092566125265038) (lf 16040960209)) (node (node (lf 13892706439) (lf 139653278580836) (lf 13892706439) (lf 13892706439)) (lf 12148056213) (lf 14564384981) (lf 114248139091603012690067514)) (node (lf 1319049) (lf 12819325111) (lf 140202833862875) (lf 3326231)) (node (lf 8412490009117514285188) (lf 15638143175) (lf 4353927054535982366758) (lf 3309935))) (node (node (node (lf 10000343173) (lf 126456051843126) (lf 10000343173) (lf 10000343173)) (lf 7449468967) (lf 15101206673) (lf 811059)) (node (lf 10134659219) (lf 105015642742935) (lf 14967087323) (lf 141304224653533)) (node (lf 414348759649124364) (lf 4161142816) (lf 1843297) (lf 3260715)) (node (lf 127005875314855) (lf 876635) (lf 1621353597059760168) (lf 116557896908816))) (node (node (node (lf 9597689991) (lf 1925187) (lf 9597689991) (lf 9597689991)) (lf 26941055115281) (lf 51132995510293) (lf 1859763)) (node (lf 117110136283283) (lf 9224227824150620029082) (lf 6510321749) (lf 9445881521099734106334)) (node (lf 1319057) (lf 14295867589) (lf 1859683) (lf 3227975)) (node (lf 97318121824421) (lf 6241755205) (lf 1941739) (lf 1597603))) (node (node (node (lf 1122439) (lf 125358687682646) (lf 1122439) (lf 1122439)) (lf 92484965266054652776169490) (lf 52232641470487) (lf 8523800631)) (node (lf 1761431) (lf 8389107765) (lf 1135030266232520916) (lf 3260675)) (node (lf 29139809902597) (lf 14430101703) (lf 9003074085041039229124) (lf 3293535)) (node (lf 10994736881380318609442) (lf 7449747535) (lf 139104127590573) (lf 17046986878))))) (node (node (node (node (node (lf 155653) (lf 116559507521576) (lf 155653) (lf 155653)) (lf 1532079) (lf 7449731087) (lf 13503516619794991923246)) (node (node (lf 11342585993) (lf 139652339056726) (lf 11342585993) (lf 11342585993)) (lf 12282388627) (lf 531472590289027094) (lf 17114783959)) (node (lf 118209782145171) (lf 138551150198956) (lf 53332690034775) (lf 3178761)) (node (lf 88255274378863047984037892) (lf 15503777927) (lf 9003074085041038983332) (lf 3309923))) (node (node (node (lf 1335443) (lf 126455917625396) (lf 1335443) (lf 1335443)) (lf 12684992677) (lf 15101206735) (lf 1071986469257216176)) (node (node (lf 6493974569610265067656) (lf 16912449643) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 34638307680279) (lf 15101272277) (lf 17114816699)) (node (lf 14698111123) (lf 17114325175) (lf 140202833862863) (lf 3309861)) (node (lf 56628003282983) (lf 1044949476048404616) (lf 9076870068535266394310) (lf 3195259))) (node (node (node (lf 13221601413) (lf 14227767363) (lf 13221601413) (lf 13221601413)) (lf 12819226791) (lf 6107603027) (lf 2007267)) (node (lf 1220629) (lf 1482921) (lf 16846119067) (lf 9445872513899808129212)) (node (lf 14966841487) (lf 680003) (lf 53332622934048) (lf 3277107)) (node (lf 6715398561535624495238) (lf 1925325) (lf 15638257833) (lf 15771762704))) (node (node (node (lf 13355835527) (lf 17046683715) (lf 13355835527) (lf 13355835527)) (lf 11879702673) (lf 50583239688212) (lf 16980549813)) (node (lf 954862087049461892) (lf 4094124085) (lf 6241820749) (lf 9408965512754617893054)) (node (lf 303139) (lf 15369543813) (lf 59930162520101) (lf 3195211)) (node (lf 128104984289447) (lf 14832771277) (lf 68726792429645) (lf 15033172003)))) (node (node (node (node (lf 286727) (lf 126455112319016) (lf 286727) (lf 286727)) (lf 1053944579064430754) (lf 16040730831) (lf 16040911023)) (node (node (lf 3020038157) (lf 15772418144) (lf 3020038157) (lf 3020038157)) (lf 33538661720085) (lf 9076798002144061571270) (lf 16577650871)) (node (lf 118209782145159) (lf 8523341883) (lf 69825498701903) (lf 3178773)) (node (lf 99517145063557) (lf 8486466157489704943750) (lf 57731273252903) (lf 3244397))) (node (node (node (lf 1409359877) (lf 139650057355316) (lf 1409359877) (lf 1409359877)) (lf 15906349229) (lf 123709085573265) (lf 1007735)) (node (node (lf 7674638256168252833928) (lf 139654889193596) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 531458844581576742) (lf 1794139) (lf 68726792364093)) (node (lf 4093861909) (lf 4228358177) (lf 14967070935) (lf 3227943)) (node (lf 56628540203047) (lf 647245) (lf 9076870068535266164902) (lf 3342715))) (node (node (node (lf 1105927) (lf 15033172035) (lf 1105927) (lf 1105927)) (lf 16040583343) (lf 14430150867) (lf 2023651)) (node (lf 3556941829) (lf 8254890043) (lf 68725987057755) (lf 69827243532351)) (node (lf 999903581619536014) (lf 1728707) (lf 141302345474257) (lf 3350935)) (node (lf 1384489) (lf 1794243) (lf 15638241449) (lf 11275624488))) (node (node (node (lf 7305658333200028598407) (lf 125358553464916) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 797232803100295312) (lf 8117540287063797563540) (lf 2023543)) (node (lf 1252030384766599174) (lf 499765) (lf 139103322218715) (lf 17249050849)) (node (lf 1351843) (lf 8412670172895966150788) (lf 59930162274341) (lf 3342667)) (node (lf 8560081976655523119240) (lf 13758931085) (lf 16980484325) (lf 15435874339)))) (node (node (node (node (lf 9518817198302440767492) (lf 139649252048936) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315267629) (lf 13893165199) (lf 140203773452495)) (node (node (lf 9731956871) (lf 15301697636) (lf 9731956871) (lf 9731956871)) (lf 32988905898004) (lf 9076798002144061472918) (lf 8389615675)) (node (lf 1237129) (lf 69823216705591) (lf 12913288357932669026382) (lf 3227927)) (node (lf 125905692565637) (lf 13356277897) (lf 4353927054535982596166) (lf 3244399))) (node (node (node (lf 4630683653) (lf 117659958689846) (lf 4630683653) (lf 4630683653)) (lf 4228259887) (lf 15101206733) (lf 1007699)) (node (lf 5570207763) (lf 12282388647) (lf 6376087635) (lf 563017030879117372)) (node (lf 6241624097) (lf 4161241136) (lf 17114587351) (lf 3162411)) (node (lf 88859811120685952352403462) (lf 745551) (lf 57731273498665) (lf 100065222246416))) (node (node (node (lf 2617434119) (lf 15435874371) (lf 2617434119) (lf 2617434119)) (lf 26941189333009) (lf 14430134419) (lf 2056403)) (node (lf 10182981059645083369476) (lf 12819341499) (lf 8389369947) (lf 572024230804963390)) (node (lf 6509830161) (lf 55531042021381) (lf 9445746397716005126304) (lf 3342661)) (node (lf 468396903785332744) (lf 5436448837) (lf 909419) (lf 12215148598))) (node (node (node (lf 9731907719) (lf 138552693194836) (lf 9731907719) (lf 9731907719)) (lf 3557187603) (lf 9003002018649834291348) (lf 974903)) (node (lf 14429642899) (lf 1024061) (lf 139103322218701) (lf 3195139)) (node (lf 1351717) (lf 56630687883271) (lf 486444291670442020) (lf 3277139)) (node (lf 483375) (lf 1695823) (lf 16980484269) (lf 16912449571)))) (node (node (node (node (lf 1597573) (lf 116560312827956) (lf 1597573) (lf 1597573)) (lf 11879686309) (lf 1712209) (lf 17248886961)) (node (node (lf 13892968591) (lf 15435915366) (lf 13892968591) (lf 13892968591)) (lf 103915996881045) (lf 14564384981) (lf 17114833147)) (node (lf 972865490509791368) (lf 140200551866551) (lf 15101321435) (lf 3244315)) (node (lf 8412526037914533249156) (lf 15637995657) (lf 4353927053985891008550) (lf 3342703))) (node (node (node (lf 11074084997) (lf 12214689846) (lf 11074084997) (lf 11074084997)) (lf 7449600047) (lf 1712273) (lf 679987)) (node (lf 10403094675) (lf 9076653868811560468630) (lf 16846135515) (lf 139104127525053)) (node (lf 414364153214615564) (lf 4026925088) (lf 53332690051105) (lf 3309867)) (node (lf 127004935774343) (lf 12175328519692063703106) (lf 15638257893) (lf 117657408552976))) (node (node (node (lf 10134560903) (lf 1597547) (lf 10134560903) (lf 10134560903)) (lf 3288702993) (lf 50583239802948) (lf 1728691)) (node (lf 12147925125) (lf 1548349) (lf 68725987057741) (lf 9445881521099734106302)) (node (lf 1843361) (lf 15369609413) (lf 6913040483) (lf 3260743)) (node (lf 11342766245) (lf 7315497029) (lf 1958123) (lf 14227767331))) (node (node (node (lf 9731907717) (lf 126458199326806) (lf 9731907717) (lf 9731907717)) (lf 12282405043) (lf 52232641372183) (lf 7986798679)) (node (lf 12282159239) (lf 139100906021045) (lf 1135030266232520908) (lf 3293443)) (node (lf 55528894308389) (lf 15503843527) (lf 9003074085041039229092) (lf 3318163)) (node (lf 1433773) (lf 6375989319) (lf 9298226494919463764140) (lf 98967321215016))))) (node (node (node (node (node (lf 286725) (lf 117659019165736) (lf 286725) (lf 286725)) (lf 1925295) (lf 4058707078566841466894) (lf 13503584176538449985582)) (node (node (lf 1187977) (lf 125359358771296) (lf 1187977) (lf 1187977)) (lf 1482805) (lf 531476438915268630) (lf 17114783927)) (node (lf 12282159239) (lf 138551150149804) (lf 69825498701915) (lf 3326217)) (node (lf 88255274414894044026257412) (lf 127008023109831) (lf 1892455) (lf 3342691))) (node (node (node (lf 1597587) (lf 12080472116) (lf 1597587) (lf 1597587)) (lf 11611185293) (lf 1712335) (lf 1153052362329948336)) (node (node (lf 7674566190327676371080) (lf 16913358972) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 30239992635415) (lf 15101272277) (lf 16846119099)) (node (lf 14698373275) (lf 17114325167) (lf 15101321423) (lf 3326245)) (node (lf 30239321546759) (lf 1044953874094915720) (lf 9076870068535266394278) (lf 3219847))) (node (node (node (lf 11074183301) (lf 14228676692) (lf 11074183301) (lf 11074183301)) (lf 11745419407) (lf 5704933395) (lf 2007251)) (node (lf 3556941843) (lf 12215287976) (lf 9224371956933029675162) (lf 9335178535360133824700)) (node (lf 855771900466610318) (lf 811075) (lf 53332622835744) (lf 3309875)) (node (lf 8486322024707362447522) (lf 1695939) (lf 15638257833) (lf 138548129792016))) (node (node (node (lf 11208417415) (lf 17047249022) (lf 11208417415) (lf 11208417415)) (lf 11879686313) (lf 117112149942421) (lf 16443547861)) (node (lf 1237015) (lf 68723570860085) (lf 8389369941) (lf 17249067261)) (node (lf 319523) (lf 125908377247941) (lf 55531981545509) (lf 3244363)) (node (lf 11879653541) (lf 15906513101) (lf 68726792429613) (lf 15033720928)))) (node (node (node (node (lf 548871) (lf 11275165736) (lf 548871) (lf 548871)) (lf 1417261) (lf 14027448463) (lf 17114718415)) (node (node (lf 9887797121270329483268) (lf 138553498501216) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 32988906012708) (lf 8191327264458147414166) (lf 2056315)) (node (lf 10134659209) (lf 4228309039) (lf 69825364451415) (lf 3277077)) (node (lf 125906229469349) (lf 14027382981) (lf 61029808365639) (lf 3309933))) (node (node (node (lf 2483101701) (lf 12214362166) (lf 2483101701) (lf 2483101701)) (lf 8707709976289488437388) (lf 14027448465) (lf 974931)) (node (lf 1204243) (lf 531458844581576726) (lf 6376104027) (lf 68727664902236)) (node (lf 6241624091) (lf 4228259873) (lf 17114587355) (lf 3260711)) (node (lf 56628540137479) (lf 630851) (lf 9076870067985174806694) (lf 10939924496))) (node (node (node (lf 1543577607) (lf 15033983072) (lf 1543577607) (lf 1543577607)) (lf 16040452239) (lf 14698586323) (lf 2023635)) (node (lf 5704425477) (lf 4228341811) (lf 6510321755) (lf 69826438225983)) (node (lf 999903581216882830) (lf 1859779) (lf 9445746397716005191888) (lf 3178821)) (node (lf 26940786663461) (lf 1925339) (lf 1908905) (lf 12080021539))) (node (node (node (lf 1122313) (lf 126458065109076) (lf 1122313) (lf 1122313)) (lf 1466419) (lf 9003002018649834406036) (lf 1040503)) (node (lf 1252047976952643590) (lf 8389107765) (lf 139103053766869) (lf 141304291885280)) (node (lf 1368227) (lf 1630279) (lf 486445941139456068) (lf 3178833)) (node (lf 385069) (lf 15906611405) (lf 15906676941) (lf 15436374118)))) (node (node (node (node (lf 1106053) (lf 100067638165556) (lf 1106053) (lf 1106053)) (lf 4094009381) (lf 16040845519) (lf 140203773452463)) (node (node (lf 11745239183) (lf 15772450916) (lf 11745239183) (lf 11745239183)) (lf 12685058213) (lf 9076798001593970114710) (lf 8523833435)) (node (lf 1319061) (lf 69823216672815) (lf 12913288357382577635406) (lf 3277079)) (node (lf 125906229436549) (lf 14564335815) (lf 4353927054535982596134) (lf 3260783))) (node (node (node (lf 4630814725) (lf 123157516910646) (lf 4630814725) (lf 4630814725)) (lf 7449485359) (lf 123709085556881) (lf 1007667)) (node (lf 3422740499) (lf 12819292327) (lf 8255168603) (lf 68726725247036)) (node (lf 6241624085) (lf 4161241120) (lf 17114587343) (lf 3195179)) (node (lf 100617059377319) (lf 876623) (lf 7047274537) (lf 9664225296))) (node (node (node (lf 4764917767) (lf 15436636262) (lf 4764917767) (lf 4764917767)) (lf 3288719377) (lf 14698569875) (lf 2056371)) (node (lf 12147925139) (lf 12685107355) (lf 53332555767885) (lf 572024230268092478)) (node (lf 794657) (lf 11953868503918561476612) (lf 9445746397715736690848) (lf 3162439)) (node (lf 468400752277372936) (lf 6241787981) (lf 876643) (lf 548899))) (node (node (node (lf 9731907719) (lf 139652204838996) (lf 9731907719) (lf 9731907719)) (lf 3959873587) (lf 1761367) (lf 8523800679)) (node (lf 1237127) (lf 4094074925) (lf 139103053717709) (lf 3227907)) (node (lf 29140078370853) (lf 12027664488512300269574) (lf 486445941139210276) (lf 3211615)) (node (lf 876591) (lf 5436465223) (lf 15906480301) (lf 16912769148)))) (node (node (node (node (lf 1204359) (lf 117659824472116) (lf 1204359) (lf 1204359)) (lf 12685025453) (lf 53331750412305) (lf 15638077617)) (node (node (lf 927837190414786694) (lf 15772467302) (lf 927837190414786694) (lf 927837190414786694)) (lf 9002857884217955877012) (lf 15101272279) (lf 16980599003)) (node (lf 1269787) (lf 17114325179) (lf 123710025162959) (lf 3178789)) (node (lf 8412526040113556504708) (lf 15637979273) (lf 131407277777063) (lf 3252619))) (node (node (node (lf 13221568645) (lf 15772074038) (lf 13221568645) (lf 13221568645)) (lf 11879702695) (lf 15101206673) (lf 549504032302579762)) (node (lf 10403111059) (lf 12282405033) (lf 14832853147) (lf 9445872513900345131228)) (node (lf 12819112091) (lf 1597507) (lf 53332689952801) (lf 3326251)) (node (lf 127005875364007) (lf 1695949) (lf 15638257893) (lf 123154966773776))) (node (node (node (lf 11208302727) (lf 1925315) (lf 11208302727) (lf 11208302727)) (lf 3288670225) (lf 50583239802900) (lf 9224480056518695862450)) (node (lf 14295408773) (lf 4094124085) (lf 6510321741) (lf 9445881521099733975230)) (node (lf 15100813457) (lf 13758931077) (lf 106993846205060452603936802) (lf 3293511)) (node (lf 92919941079177) (lf 5167947789) (lf 1925347) (lf 14228414548))) (node (node (node (lf 9731907717) (lf 14362173526) (lf 9731907717) (lf 9731907717)) (lf 12550840499) (lf 531476438915366982) (lf 7986798647)) (node (lf 14429642887) (lf 139100905971885) (lf 1135028616763703500) (lf 3318163)) (node (lf 55528088969221) (lf 13893165191) (lf 8707908163813707907236) (lf 3342687)) (node (lf 1417379) (lf 7449731143) (lf 1957999) (lf 100066832859176))))) (node (node (node (node (node (lf 548869) (lf 123156577386536) (lf 548869) (lf 548869)) (lf 1532067) (lf 14027448519) (lf 17114718439)) (node (node (lf 11342585993) (lf 126458870415456) (lf 11342585993) (lf 11342585993)) (lf 33538661834773) (lf 122610110881991) (lf 16577781975)) (node (lf 14429642887) (lf 1564735) (lf 53332690001999) (lf 3178765)) (node (lf 99517413531813) (lf 118211393151111) (lf 61029942616135) (lf 3342697))) (node (node (node (lf 873787397950718084) (lf 15772057652) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906218149) (lf 14027448465) (lf 1153052362061512880)) (node (node (lf 7674638256168252850316) (lf 17046683755) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 34638307581975) (lf 1777877) (lf 2072701)) (node (lf 119859250946194) (lf 1144019321196298414) (lf 17114603743) (lf 3162407)) (node (lf 56628540153895) (lf 1044953874766020744) (lf 8781695141208057757862) (lf 3277179))) (node (node (node (lf 13221666949) (lf 14362001475) (lf 13221666949) (lf 13221666949)) (lf 16040452263) (lf 5839151123) (lf 2007219)) (node (lf 5704425491) (lf 4228358203) (lf 1810525) (lf 9445872510601273245884)) (node (lf 999887088542466190) (lf 1614019) (lf 53332488618016) (lf 3162431)) (node (lf 8486285992611741450374) (lf 1794255) (lf 1908965) (lf 139647641436176))) (node (node (node (lf 13355901063) (lf 117661971955796) (lf 13355901063) (lf 13355901063)) (lf 11879686289) (lf 121510330671253) (lf 16443547829)) (node (lf 47832446984211) (lf 8389107771) (lf 8389369933) (lf 141304359002337)) (node (lf 417827) (lf 125907840311429) (lf 59930430971973) (lf 3260747)) (node (lf 11342749833) (lf 14832738501) (lf 13429720636300764741676) (lf 15301640227)))) (node (node (node (node (lf 286739) (lf 15771959336) (lf 286739) (lf 286739)) (lf 3288703013) (lf 14966972615) (lf 17114718383)) (node (node (lf 112709673787525) (lf 139653010145376) (lf 112709673787525) (lf 112709673787525)) (lf 32988906012692) (lf 9076798002144061571222) (lf 8523849851)) (node (lf 1237141) (lf 8523341879) (lf 69825364418639) (lf 3293461)) (node (lf 125905424130181) (lf 14564253893) (lf 56631493189671) (lf 3342701))) (node (node (node (lf 4630585349) (lf 13087719478) (lf 4630585349) (lf 4630585349)) (lf 1433647) (lf 15101206733) (lf 974899)) (node (lf 1543675923) (lf 531454995955236886) (lf 6241869907) (lf 68727664902204)) (node (lf 4093911061) (lf 4094042145) (lf 140202699579599) (lf 3309863)) (node (lf 88858040197222780681601030) (lf 745549) (lf 1908841) (lf 92368640737296))) (node (node (node (lf 2617319431) (lf 15301640259) (lf 2617319431) (lf 2617319431)) (lf 1450033) (lf 14295916691) (lf 2023603)) (node (lf 5704687637) (lf 8254906427) (lf 68725718605909) (lf 572024230805094494)) (node (lf 1318945) (lf 1613893) (lf 8302034753247350751392) (lf 3227973)) (node (lf 57727649128485) (lf 1053962173398220994) (lf 1925227) (lf 12080930868))) (node (node (node (lf 22541129293829) (lf 14227955796) (lf 22541129293829) (lf 22541129293829)) (lf 3691421747) (lf 9002984002601856041108) (lf 974951)) (node (lf 1237139) (lf 499757) (lf 123709890928845) (lf 3162371)) (node (lf 1466531) (lf 56630687948871) (lf 486445941139456036) (lf 3293521)) (node (lf 483373) (lf 14832738445) (lf 15906676909) (lf 1335403)))) (node (node (node (node (lf 1204357) (lf 12080144436) (lf 1204357) (lf 1204357)) (lf 7315234853) (lf 16040714383) (lf 9372022478413690945710)) (node (node (lf 13892722831) (lf 138553766936676) (lf 13892722831) (lf 13892722831)) (lf 12685058197) (lf 123709622509781) (lf 8523833403)) (node (lf 1777813) (lf 11732696719070832541742) (lf 123710025195735) (lf 3293463)) (node (lf 6641602578041397330052) (lf 15638077639) (lf 4353900032388126785574) (lf 3285391))) (node (node (node (lf 9463472261) (lf 125356540198966) (lf 9463472261) (lf 9463472261)) (lf 4228243495) (lf 1843409) (lf 811091)) (node (lf 3025491222364862709779) (lf 12282290327) (lf 4501428942933745877018) (lf 139105067180221)) (node (lf 270233571573268492) (lf 34088887386144) (lf 9371954918371161194702) (lf 3244331)) (node (lf 127005338443943) (lf 745539) (lf 7047258153) (lf 13087408144))) (node (node (node (lf 4765048839) (lf 876611) (lf 4765048839) (lf 4765048839)) (lf 3288703017) (lf 1744981) (lf 1859795)) (node (lf 14295408787) (lf 12819325083) (lf 68725987057749) (lf 572022031244836926)) (node (lf 6509830161) (lf 11953940561512599404548) (lf 9445746396616225063072) (lf 3211591)) (node (lf 468400752277356552) (lf 7315529805) (lf 1007723) (lf 1335363))) (node (node (node (lf 11342520455) (lf 123159664394326) (lf 11342520455) (lf 11342520455)) (lf 3691405331) (lf 52232641470535) (lf 8523800663)) (node (lf 1499287) (lf 68723570810925) (lf 1008927827197329612) (lf 3252619)) (node (lf 55528357437477) (lf 12027736546106338197510) (lf 125909316706469) (lf 3277151)) (node (lf 876603) (lf 6376005711) (lf 139104127590605) (lf 17046683683)))) (node (node (node (node (lf 1335431) (lf 123157382692916) (lf 1335431) (lf 1335431)) (lf 11879686285) (lf 53331750395921) (lf 1153052362330144976)) (node (node (lf 1187857) (lf 138553901154406) (lf 1187857) (lf 1187857)) (lf 1499191) (lf 15101272279) (lf 16980598971)) (node (lf 1270064576834265106) (lf 12819292335) (lf 140202833862871) (lf 3195173)) (node (lf 1368103) (lf 1044953874766020804) (lf 131407143526567) (lf 3162491))) (node (node (node (lf 10000375941) (lf 138550679928886) (lf 10000375941) (lf 10000375941)) (lf 12819243183) (lf 1728595) (lf 2023669)) (node (lf 14161240211) (lf 1499317) (lf 14967070875) (lf 9445872513900345131196)) (node (lf 12819062927) (lf 565315) (lf 53332622934096) (lf 3211569)) (node (lf 127005338427527) (lf 1679555) (lf 128108608659625) (lf 125353990062096))) (node (node (node (lf 13355786375) (lf 16912449603) (lf 13355786375) (lf 13355786375)) (lf 11215841098488869093392) (lf 46734747664404) (lf 16980549861)) (node (lf 14295670933) (lf 499771) (lf 8389402717) (lf 9445881521099197104318)) (node (lf 15100813457) (lf 15369674949) (lf 15504023779) (lf 3342663)) (node (lf 11879653543) (lf 7315628109) (lf 2056427) (lf 14362001443))) (node (node (node (lf 11342520453) (lf 15772336214) (lf 11342520453) (lf 11342520453)) (lf 12148170899) (lf 423386199232135190) (lf 7986667575)) (node (lf 14429905047) (lf 103916332548268) (lf 1135030266232471756) (lf 3326211)) (node (lf 55528894341157) (lf 15503909063) (lf 9003056068993060733092) (lf 3195235)) (node (lf 1532077) (lf 5302181903) (lf 69826438291535) (lf 11274838056))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11f234cc5d70d31 0x1b4a456c36f0a0e 0x110424048af8d1e 0x1ab4319845a9163) (w 0x18b431986d29167 0x22de2e283a2916b 0x11fe242862d08fd 0x121636386410d85)) (q (w 0x1b0e2cb8639055d 0x15f62be86430b05 0x16922c1c24d0139 0x1b62363c64f0cb2) (w 0xab245cc64d0ca6 0x146c1e748bb8c6a 0x18ec24048bd8a4a 0x191423548bf8c5e))) (q (q (w 0x9bc156446b88e6 0x198434d86bc88e7 0x230e220845c9183 0x3e4462c683091d) (w 0x232634786b0918f 0x232e07780f5004d 0x1236246864d0925 0x11ba249c51d06f2)) (q (w 0x233e07088cd86c2 0x2082396c7970e59 0x21aa468c8290bd6 0x1af2469c8730bd6) (w 0x156c2c948d58c92 0x2366253881a91af 0x230246dc0df08d9 0x204c40888090bd6)))) (q (q (q (w 0x1e943b148dd9006 0x200c252880691bf 0x238e34d86c091c3 0x82a472c15b0235) (w 0x129c43448e7864a 0xe0403548e98952 0x23b62f5857891d7 0x16a2477c5cb0af1)) (q (w 0x23c61bf86870372 0x1b3a479c37f0921 0x9bc14848f58d1e 0x23e6290848e91ef) (w 0x23ee23e86330d9d 0x11a247ec4d908c5 0x12a444748ff86b2 0x240e34786d09203))) (q (q (w 0x236a482c69b0d7d 0x225410548db8cd2 0x61e0b58187031a 0x1b4a483c3810919) (w 0x147c4834909861e 0x24362d888849217 0x3aa487c66d0da1 0x1c4407649118e22)) (q (w 0x24561ac846a9227 0x123248bc4370aad 0x17ac24249198a66 0x1bf637e87169237) (w 0x21d238bc6611035 0x1c5a48ec82b01be 0x19b436947178cc6 0x1cec3bd8768923f))))) (q (q (q (q (w 0x23ea490c1f90776 0x9a1ffc3ff0806 0x1c0439e44038702 0x112c236473d83f2) (w 0x248e45a847c91f7 0x15c2492c44108bd 0x14cc46349278c72 0x2014161881c918f)) (q (w 0x1c4e3ce87129253 0x24ae3fd82c11029 0x24ac16182bf0ff9 0xe941f083a69257) (w 0x1c663808718925b 0x24be40682c11075 0x82a498c5f10909 0xd24201431b8636))) (q (q (w 0x24ce2ad85708807 0x241a49ac5e10909 0x148424649378a2e 0x24ee34a86d29273) (w 0x131249ec5eb0c3d 0x13cc2a6493f8d3a 0x250e31d845e9283 0x155239dc73b03f1)) (q (w 0x185a4a2c15b0a4e 0xf9c1e749478822 0x15542ab840f0972 0x17cc13286289293) (w 0x253645a84809297 0x3e43f088491195 0x3ec07880269197 0x1ac24a7c8651082)))) (q (q (q (w 0x254e26f895185f2 0x46a25dc4bb0cb9 0xda42374955810a 0x19e418782aa92af) (w 0x256e3d0873292b3 0x1c1a4aec35f0afd 0x1c1e04681f912b6 0x1e424adc63b051d)) (q (w 0x180c4afc3bb11be 0x258e0b981d092c3 0x1bd24b2c69b0db1 0x4c39b89678f3a) (w 0xbec17e820a92d3 0x4c4b3876492d7 0xbcc35849678776 0x25be137828c92db))) (q (q (w 0x15ba4b8c79d0ec9 0x142423e49738c62 0x17dc2bc49758cee 0x25e613782aa92ef) (w 0xb5c193497b8cf2 0x1bfa4bec14b028e 0x9fc06046ff8e02 0x116c31b856c8e03)) (q (w 0x2606140865c92ff 0x260e22d834f0af1 0x7424c2c07d0751 0x19dc23e498782f6) (w 0x1a3c35649898882 0x25ee187897a9317 0x11724c6c69d0cb9 0x264626c898f819e)))))) (q (q (q (q (q (w 0x264e220867f08f9 0x188420385f5079d 0x187a2fac3490c4e 0x17ec110c6270442) (w 0x77c0e145fb8c3e 0x1a8c1054995847a 0x2666176833a932f 0x4a4cdc41b0a8d)) (q (w 0x1e6a37ac6f70dea 0xf6c35646f78e7a 0x267e0618462933b 0x82a4d0c27b104d) (w 0x25a40fc41b7836e 0x268e31a828e92d3 0x7e24a8c95105da 0x18e415547378e6e))) (q (q (w 0x269e318856c934b 0x1ac23b2c7650775 0x15ea4d4c45b0c66 0x18d436949ab8bf2) (w 0x1bc43778012935b 0x1bc626c845c8ddf 0x26224d7c4d90a85 0x39423f49898a12)) (q (w 0x265e2ef89969363 0x26ce350852d0dc5 0x1b6a4dac34f08b5 0x5b44ca49b78d36) (w 0xac431782a8932b 0x180c18586f68553 0xac636786d30476 0xaba4dcc26f055d)))) (q (q (q (w 0x15fa4ddc4830c76 0xc8c37149bd86d2 0x270631a86b0937f 0x140446249c3851e) (w 0x113c141865c938b 0x272618e86e2938f 0x33c4e5c4d91185 0x242633c8908939b)) (q (w 0x120a4e7c0830151 0x33c14749d18cfe 0x123a4eac2f913a7 0x237c3ba49d78896) (w 0x276628a88df8776 0x2724e4c6a31391 0x39424149db848a 0x277e12e833a93bb))) (q (q (w 0x273a4f0c63308f9 0x7fc18249cf84d2 0x53c2a941ff8602 0x14842a74301898e) (w 0x278e1a7846a860b 0x11ba4f2c4070a9d 0x53c19a49e78896 0x27ae31c856e93d3)) (q (w 0x139446149ed8522 0x18824f8c0cf13df 0x164a4f9c62707ca 0x2a24fac4830c6e) (w 0x139422e49f7812a 0x127421b83a093f3 0x27f630a820a93f7 0x122a4ffc51d0915))))) (q (q (q (q (w 0x1242500c4510a2e 0x280e345810308a6 0x1676312859d0c51 0x1652502c5270db9) (w 0x13943584a078ab6 0x2482505c68f1413 0x165a506c5ff0c02 0x157c2d24a0f8c6e)) (q (w 0x284e21785569423 0x209c45e4a1589e6 0x10a42aa48bd9032 0x28662908554942f) (w 0x286e214851d0aa9 0x11aa50ec36d0b59 0x17f42c94a1f898e 0x283e50784829443))) (q (q (w 0x165a511c4c71191 0x19b44574a2586da 0x28a62fe85a2944f 0x90c15c80650385) (w 0x28ae2f586be8573 0x16a2516c6bf1149 0x19c44584a2f80be 0x28ce06f846e9463)) (q (w 0x28ca51ac6870b59 0x4a51bc6690896 0x1a042d246ff8dfe 0x28ee28b848c9473) (w 0x16a251ec51f0919 0x28fe2af85bb0d0e 0xe9a18dc3210635 0x147c46243218706)))) (q (q (q (w 0x290e1798a0a9483 0x165a522c2f31191 0x1a343624a478ab6 0x292e04b84189493) (w 0x293621b85c1074d 0x28a2527c4f108d9 0x33c4fc4a2986da 0x294e2af85a294a3)) (q (w 0x20fa52ac3831499 0x183c4cb4a5785e6 0x227a52cc6e10dba 0xc1c36e4a5b85e6) (w 0x297631a868d055a 0x25c61dd89710e9d 0x239c52c4a5f86ae 0x239e34086071392))) (q (q (w 0x298635e86510b01 0x265c105831d0db9 0x1b7c32486e094c7 0x10411281988dbf) (w 0x160e20b85828dc3 0xae24edc06113b5 0x5ac37042b982da 0x7160b681c48dc3)) (q (w 0xe2a30bc5db0c2d 0xd1c1b5438b8692 0x124e24e849286d7 0x7220e1c16d0385) (w 0x5b40e341c982da 0x6660b58198838f 0x66a0cbc16b032d 0x5ac0ce419b82d6))))))) (q (q (q (q (q (q (w 0x251e2ed8946833b 0x17a251bc49b146d 0x17442f345e98ba2 0x6be0b281ae8bcf) (w 0x6c20d9c1650365 0x59c13c41b182ca 0x11261a1844884f3 0xdd21abc33f06ad)) (q (w 0xd041bb43758682 0x18162e9860486ef 0x180a1aac33f06a9 0x17542ae46038ba6) (w 0x60e0b181828abb 0x242a0c2c1630309 0x1fe44a7490b893a 0x2576332895c929f))) (q (q (w 0x26f24d5c65f1355 0x19a451949bd8cca 0x22b633d88ac9467 0x2522530c65f14c1) (w 0x8042fa4949868e 0xffe28783fe8beb 0x2972506c5d31419 0x1bec0094a5d8c56)) (q (w 0x1bce37980128df7 0x7e2009c6f90025 0x1cd40fc46f98e66 0x7e639c81f88e67) (w 0x9e239ac74104f1 0x1d1413c47398e86 0x1d063b083ba84f3 0xeea3a1c7630775)))) (q (q (q (w 0x1da41dd47458ece 0xeee3b583ba8ec3 0x1572224c7730891 0x1e142ae47638f02) (w 0x1da63bf855c8ecf 0x1a622aec7830ab9 0x1eac34c476b8f4e 0x1dfe3d186988ee7)) (q (w 0x1a623c0c7a90d31 0x1e843a346998f3e 0x1c9e3d087268e8f 0x1be23aac7a10ea9) (w 0x1e843a046f98f42 0x1a663d086988e83 0x1bca38fc7a50e3d 0x1e9439946f38f4a))) (q (q (w 0x1d0e3d287428e67 0x1dfa3b4c7a50ed1 0x1e74390477f8f4a 0x1cae3ce872a8e43) (w 0x1d623a7c79d0e9d 0x1e7439a47598f3a 0x1d8e3ce87628e6b 0x1d6a3c1c7970f29)) (q (w 0x1e5c009475b8f2e 0x7e63cb81f88027 0x1c223a2c7970e89 0x1dec38747098ef6) (w 0x1d463bd87508e1f 0x1dba3aec77b0eb9 0x1dec3bc476f8ef6 0x1bee3bd86fa8ef3))))) (q (q (q (q (w 0x1c923b0c77b0ec1 0x1d2c39847258e96 0x1c163a587048e63 0x9a3a5c85d004d) (w 0xd2c01343c5878a 0xd1e1a380268697 0x9a3bdc85b004d 0xd24013433d867a)) (q (w 0xd361a680268693 0x9a1dfc3bf004d 0x200401343cb8796 0x1e5642880268f0b) (w 0x9a3cbc845004d 0x2194013479d90c2 0x1e8642480268f3f 0x9a3d1c82f004d))) (q (q (w 0x213401347a590aa 0x1ea640c80268f4f 0xf3a013c7b7004d 0x1f641e74025804a) (w 0x6e00d83ce8f57 0x1eaa010c021079d 0x1fc43a543cf8fe2 0x1dee3f7877a8e97)) (q (w 0xd3219ec7d70679 0x5a43b3434d82e2 0x15760b4855c8ecf 0x1d8a3b4c1690ed1) (w 0x1f2c3c2476382d2 0x1e563f487948f0b 0x1e723cbc7dd0f2d 0x1fe43cf479d8fea)))) (q (q (q (w 0x1e863f087a08f3f 0x1e923d1c7d30f45 0x1f943d347a58fda 0x1ea63e787a88f4f) (w 0xffa013c7ad004d 0x5ec4f643ff8cee 0x1ad42f085808f57 0x11ac23784c70cae)) (q (w 0x5ec2ba47ad8cca 0x5ec493828c8f6f 0x200603c8a548fb3 0x2066139827112d1) (w 0x20be149828f02f2 0x21162e3835f0751 0xd8c1d44849886e 0xcea426c5c7086e))) (q (q (w 0x1a242d4485185d6 0xbfa42dc1b910ab 0x1af4314869f04ca 0x172432f85eb090a) (w 0x17b4219861e90bb 0x1464291802090c3 0x249e11586c090cb 0x117a4f6c26f051d)) (q (w 0x3743c24a55819e 0x17341d34a6581ae 0xf6c4904a67886e 0x15bc2b885d10426) (w 0x170c303862094d3 0x148c214854c94d7 0x236c227834694db 0xd3c2b64a6f88d6)))))) (q (q (q (q (q (w 0x3ec07887a894e3 0x29d60dc85a494e7 0x11c253bc17b0519 0x110c4b34a79869e) (w 0x5cc2b84967888a 0x250e4a1828e94f7 0x29f60d181a912d1 0x74253fc69b0db9)) (q (w 0x1652540c173033e 0x141449d4a83834e 0x2a1632984909277 0x742543c1a7140d) (w 0x151a544c16502c6 0x9dc1564a8b89b2 0x2a3e264845a951b 0x1324548c5050a85))) (q (q (w 0x2a560d981d09527 0x1a0c54bc53314fd 0x2a6e3418a7e9533 0x1b0254ec5330dc5) (w 0x13345484a9f8d3e 0xfae1f580909523 0x165a550c2ef0675 0x2a962ad8aa3834e)) (q (w 0x38606c80e10679 0x23fa553c3ed0d81 0x18d41554aa989ea 0x2ab60d282ae9557) (w 0x22a400d80210f3d 0x2ac6263845c955f 0x2ace2258499091d 0x228a083c107120d)))) (q (q (q (w 0x2ad62e885d70d5e 0x1ab255bc0c308d9 0x12642364ab98bae 0x2af613a863c9577) (w 0x1ac255fc5310919 0x1b8a173c2e70d26 0x19a44674ac18d06 0x8cc11a86d0919f)) (q (w 0xd0c19f845a9587 0x175c2e986d0958b 0x1d043c485e8958f 0x2b2e1098ac98ba2) (w 0x8cc1188aab1585 0x10843a0876c9557 0x1a1c1bf848a8edb 0x2b3e10985e8959b))) (q (q (w 0xcc1aa86ff0ea5 0x1b944b24ad1867e 0x29fa56ac60715a7 0x17542b74ad78646) (w 0x2b6e3728a9a95b3 0xaa256ec6390b2d 0x2ae256fc2330462 0x156c31e4ab98ba2)) (q (w 0x2b8e10886b495c3 0x188a572c76f0841 0x1542cb4ae78b82 0x8d41188a0695d3) (w 0x2bb62ad856e95d7 0x1174231835112cd 0x10042c94aef958a 0x14c5744af187f6))))) (q (q (q (q (w 0x2bce1e9835495d3 0xaaa57ac5331155 0x181c3134af7860e 0x2bee2ad856c95f3) (w 0x15d61ec83df0ae9 0x1a2c57ec1090575 0x2c062258aba95ff 0x2c0e14e86550d81)) (q (w 0x1744567873d0f1d 0x175c2e986ce959f 0xc2c34b891e960b 0x2c2622c8ad0960f) (w 0x2c0a585c3df0ad9 0x181c36f4b038cc6 0x170421d8622961b 0x2c461bf85a2961f))) (q (q (w 0x2ba2589c6070b82 0x2c5e3378b158ab6 0x291a58cc43b0745 0x1b9454b4a478cde) (w 0xb7c19a4a978d06 0x15141fc86ce9637 0x174456c4b1d8a16 0x179410886ae95b3)) (q (w 0x2c861858334963f 0x158e35485630c79 0x21024d3c9a70d5d 0x1241a34b238a66) (w 0x17944b98b1e964b 0x2c7e01881d292e7 0x6c01280210f29 0x2b8e1098ae2964f)))) (q (q (q (w 0x1b8a594c3d308b5 0x12644794b2b8c0e 0x19bc5034b2d8896 0xaec0cf81d4965f) (w 0x1a0c30385aa9663 0x2cd60e082ba9667 0x1232592c16b1649 0x69c5234b378a02)) (q (w 0xf4c1eb897e9673 0x2cde1b68b3692ff 0x2cee2e885d50ad9 0x210a59ec6970da1) (w 0xf9c27d4b3f9566 0x17cc4824b4188de 0x11ba5a1c66305fa 0x1b944714b45868e))) (q (q (w 0xaea5a3c66311c7 0x941a44b49833e 0xf4c1eb88b29697 0x1d843c685e6969b) (w 0x2d463cd8602969f 0x1ac25a9c2f112d1 0x29c42384b558d22 0x170430385a494e3)) (q (w 0x2c861708b2096af 0x2d6612882570e75 0x16925adc3110671 0x2a1a5aec60b037a) (w 0x1b945a14b5f8ce6 0x6c01087a096c3 0x180a5b1c87f004a 0x2d9636986d50cea)))))))) (q (q (q (q (q (q (q (w 0x168a3a4c749062d 0xdfc30384950cae 0x19443714b678b82 0x2d9c2d182b916d3) (w 0xdfc34386071666 0xe0408584909667 0xc6c36e4b6b8d16 0x2db634d86e51686)) (q (w 0x2d925b7c19f03a5 0x24843c8830b0d2e 0x110c22d4b658e86 0x1b5c31586d496e3) (w 0x1b560b98b6e8c57 0x165a36bc5c11665 0x156c2d98a8707fa 0x2b32543c1a70cfa))) (q (q (w 0xe9a566c4990896 0x13ea599c5c106fe 0x1a7c35f4b6f878e 0x116c2b386ac96e7) (w 0x25941258a6296eb 0x1afa531cb431536 0x2d0e105896b0be6 0x150a5bbc0211649)) (q (w 0x19442d14b7989be 0x137c4b64b7b8db2 0x142c282876092db 0x2a3e2218a8e96fb) (w 0x2abe4548025155d 0x21d25bfc6790da1 0x14cc4314b818a66 0x2e1633e8aa29707)))) (q (q (q (w 0x125259cc5b31671 0x20fa5c3c0e506da 0xe045a54b8989ae 0xd741d44b4b86f2) (w 0x2e361bf848c9717 0x2e3e496836b0749 0xd240b7898d079d 0x1f41d3498d869a)) (q (w 0x91c0e14b918876 0xe9a5c9c5a90b46 0xe7a5cac0750876 0xe7a5cbc3a7007a) (w 0x3642374b9986d6 0x2e760d381d09737 0xaa25cfc05b0741 0x2e8e2468ba181ca))) (q (q (w 0x42e1c0810b0919 0xe825d2c4530695 0x86c0514ba786d6 0x2ea630685fa8147) (w 0x2eae2f884f51181 0x2eb61318095014d 0x2ebe30783250db5 0xa725d8c65b0539)) (q (w 0xdb41d34bb388ce 0x2ede1fb89d8976b 0x2ee60d586f70c09 0x15125ddcac51085) (w 0x15c1ba4af195e2 0xd5c3a8878c977b 0x864019878d8bce 0xd444594bbf88ba))))) (q (q (q (q (w 0x6ac15548b38bc6 0xaba5e0c67d061a 0xfd42c94bc3835a 0x2bc65788bc587f2) (w 0x2f1e1b881ad0b2d 0x168a5e4c5290915 0x2c4a5e5c6070b82 0x19f45e34b138d06)) (q (w 0x2f3617686ae978f 0xf0627f83c109f1 0x13e6009871501d5 0x29c05480370121) (w 0x13fe0aa89ae806f 0x2aa5e7c30f0669 0x149450b4bd18122 0x51c124809c97a7))) (q (q (w 0xf1c28d82498292 0xfc1f7809097ab 0xfe05280a9043e 0x1e1210fc40f0715) (w 0x1a144db4bd780f2 0x2f6e280891e97b3 0x11f25eec6eb0d79 0x13c42354bdf8a02)) (q (w 0x2f8e2f586bc97c3 0x23e624f80f911f1 0x18a2517c05d145d 0x3fc2474be58bda) (w 0x91c2d081c697cf 0x1e41a545a180d2 0x2fae280810697d3 0x204a5f6c1ab140d)))) (q (q (q (w 0x1a3c5ba4bef9192 0x1bbc3a6835696eb 0x2fce1fe837697e3 0x15ea5fac6970da5) (w 0x23225fbc5ef0322 0x157c2bd4bf989ae 0x2ff633b88ae97f7 0x22c25ffc44b0921)) (q (w 0xffc2024c018cf6 0x1016225846887ff 0x11a2601c1270299 0x1212602c4a306be) (w 0x10dc3144c0789e2 0xbc4571833a9813 0x243e347890e9817 0x1274606c4370aa9))) (q (q (w 0x12b4259845c981f 0x5940b382aa8967 0x304e272845a9823 0xab260ac33f0686) (w 0x197260bc26f0ce6 0x1a3c31e4c198abe 0x11a4023846c9837 0x307e26b8ac4983b)) (q (w 0x18f2610c0bb0679 0xd141a18c2384de 0x309e0aa8542984b 0x1b7a614c50909fd) (w 0x3746104c2b8c1e 0x30b64ba88629843 0x11b424d8975108d 0x30be1a183411842)))))) (q (q (q (q (q (w 0x117a618c9911085 0x30ce067833f0686 0x198c4218c35902e 0x16c42c94c378cc2) (w 0x1b642fe860710a6 0xd0431e868f10c6 0x30e642783450686 0x249261dc4a711b5)) (q (w 0x12a42a84c3d819e 0x310625288da987f 0x1532621cc151085 0x27b2622c437093a) (w 0x18fc2364c4785f2 0x264440b4c49891e 0xd0c33086631086 0x13645dd4c4b90be))) (q (q (w 0x11b2627c843189b 0xbac1474c51894e 0x205c62ac26f18a7 0x38606180e118af) (w 0x83c62cc1f90ed5 0xcec186830f0612 0xbac0aa8335051a 0x9bc1db88570faa)) (q (w 0x3860708c5098b7 0x12f42608c4b189e 0x218c47388529897 0xcd42b6830f0b62) (w 0xd1419f88590fae 0x8ac2f085eb109e 0x1bac36086bd05b6 0x212c25e84bf0986)))) (q (q (q (w 0x117a62ec85f1896 0x12944218ac50262 0x5443da84390a9e 0x12f425f833f0686) (w 0x10e42a74c5f829e 0x1304610846c98c3 0x10f42a94c63897a 0x317c62e4c658dd6)) (q (w 0x217c61b8c4b1096 0x27544214c37905a 0x12fc2618c390cca 0x20b4339826f0c7e) (w 0x18f434788630dd2 0x19cc1a2834304de 0x310a4eacc37105a 0x30dc4ea88170cd2))) (q (q (w 0x310c2528c6293ab 0x1c1a4eac9d5186e 0xcec18680a18142 0x4ec1738c0b066a) (w 0x55426f82f30a8e 0x1f5461b89d51096 0x20b41d6800710ae 0x28419d4707823a)) (q (w 0xbcc2a3813b1816 0x215c3ea84df02aa 0x2caa050c3ad000e 0x166c42989d58d02) (w 0xd141d883410c0a 0x4740504c3790c6 0x314261cc309061a 0x198434d86e30c9a))))) (q (q (q (q (w 0xd0c1a089dc9887 0x22c177813693bb 0x1dac38581f901a6 0xa8c31e8c5b0d32) (w 0x1f541a183410906 0xd14008800710ae 0xc3c1868673076e 0x1bdc61b408b8612)) (q (w 0x215c3ea825b026f 0xcec17781368def 0xd0424182a70dee 0x19cc42b87d50686) (w 0xc24187830d060e 0x38633080e0826f 0x184c61bc37b0b45 0x1a6c09b4c4b8d02))) (q (q (w 0x30e442f830f10c6 0x9427a80e0826f 0x46a070c859017e 0x38419e807b094e) (w 0x1ed40ac814b012e 0x217c4ee8307026e 0x19cc4218c211872 0xd0c1a08bdf02aa)) (q (w 0x115c62640e18ce6 0x1b02070c0e1026f 0x308634d86610dca 0x4e261cc5b70ae1) (w 0x1c24387808d01a6 0x215c3ea8b5904ba 0x1e1d68011000e 0x1e00382c30ffd)))) (q (q (q (w 0x131c17582df102e 0xce416d82111842 0x23622b811d066a 0x4e634086070db1) (w 0xeb61a1834112e9 0xeb4431808d189d 0x20b4383815501c2 0x30860aa83348e13)) (q (w 0xbcc19a4c4d85da 0x217c62ec15518a3 0x20b438380e10e12 0x18f41188c5881c3) (w 0x205c137897905ba 0x2345dd84c7168e 0x215c3ea83430d92 0x84416d83b7068a))) (q (q (w 0x217c3398339066a 0x3b43898736811b 0x215c3ea8c1705ba 0x30ba006c011001a) (w 0x131c26c88430896 0x4422d80068023 0x211c08e833f0686 0x2aac00688170cc6)) (q (w 0x19cc19a83390422 0xb2c55e400790be 0x461a28343001b 0xcd400882f3000d) (w 0x126c46340078ce6 0x307c42180118896 0x211c0038863011a 0x3e409b8b3e800f))))))) (q (q (q (q (q (q (w 0xc3c4318b830d06 0x211c4258155000e 0x1e416884b01c2 0x6a046c51d13c9) (w 0x1484249854f085e 0x153a070c49f01f2 0xcf2384c51d0846 0x2c42070c85901c2)) (q (w 0x10bc18249e58d0e 0x216438480e1004a 0x120a070c15b093e 0x210a384c3430682) (w 0x46c06180dd124a 0x2af619f84a90102 0x2cfe235803d0235 0x56c38480e51579))) (q (q (w 0x19cc00380e1108e 0x1e0255ec707105a 0xa8c289863d0ef2 0x4c419a830f0612) (w 0x24945dd8c15026a 0xd1419f83430762 0x11f44218673076e 0x19cc1a18341076f)) (q (w 0x22416247798a72 0x1de42528a6f0236 0x39455e833d0176 0x211c33987d70e12) (w 0x1c1c003815b01c2 0x12945dd40e1905a 0x148c36f4779898e 0x6c19e4abd8c1a)))) (q (q (q (w 0x30be2148c15804a 0x251262cc85907c6 0x291442f4c5f8dd2 0x317c43184c709e2) (w 0x1c070877918b2 0x33c62940078e0e 0x2b123bcc26f0e0f 0x3840038843098e)) (q (w 0x3861af846e800f 0x31662aa840d0295 0x30e24eec67313b9 0x30e61a2833f02f6) (w 0x2e4a070c66501c1 0x318e343837f0abe 0x1eb2633c227032d 0x136442547ad86be))) (q (q (w 0x129c4218bbb0952 0x23ce34388f298d3 0x2a8e1a283411545 0x1b7a617c433185d) (w 0x14d436f4c6b8a4e 0x2e5c5cc4c6d8c1a 0x31be346863c9733 0x218a527c661149d)) (q (w 0x1a3434d863d0cf2 0x2eba638c3450686 0x103c2484c738d36 0xd044e84c75891e) (w 0x5644aa4c778686 0x11b41f3846e98f3 0x2d065a0846c98f7 0x97a63ec2690155))))) (q (q (q (q (w 0x97419c4c7f8e7e 0x30be42c8c2e9903 0x218c641c68f1211 0x321e2808527190b) (w 0x123a644c4ef08d5 0x1232645c48b00ce 0x320c5c14387870e 0x17ac2bd4c8d8a02)) (q (w 0x32460328490991f 0x320a649c35f0af1 0x30c1474c958a12 0xce4179808a992f) (w 0xb9c050408b8676 0x954372885f09be 0x31e40a787b50116 0x3941d688630236))) (q (q (w 0x286253845718ee 0x315e06180df18ad 0x20b408e8c4f0142 0x150a050c00700f2) (w 0x112c23684c717d6 0x323442f4beb8932 0x32662988020991b 0x1264554c6611551)) (q (w 0x19cc45d4c9b8896 0x1a7c26181269177 0x205c06f8bea8987 0x210c187833505d6) (w 0x211c09b88430cc2 0x218c29c86ed02aa 0x123425f8c9897d7 0x309264cc3811936)))) (q (q (q (w 0x3f464c4c258ce6 0x12845c1848c9933 0x2fac36480fd0702 0x20b400380a1108e) (w 0x14043418c848143 0x3264246849110be 0x112c07e88590702 0x20b40038c4f0936)) (q (w 0x3d462b811a9707 0x634175881697d7 0xa9c42781eb066a 0x166c2d785b1033e) (w 0x1ffc30388530b26 0x17f4045824f04ba 0x4f40ac86df0f6a 0x4741a28beb029e))) (q (q (w 0x218c03c8c771086 0x19cc23e850112ea 0x11b2045c3430682 0x22a08ec4c1097a) (w 0x211c09b8843094e 0x28441680071706 0x28629881068117 0x310209ec68f12d9)) (q (w 0x8ac09382ff0982 0x130c36086bd05aa 0xce2261c66109e2 0xe0c1d24b8382a2) (w 0x7437584c297d7 0x130e045884b000e 0x31da5f1c65f17c5 0x19cc1a18341076e)))))) (q (q (q (q (q (w 0xede045882d0986 0x241a261c0c318a9 0x211c24f80fd0a42 0x22c4258007076e) (w 0x31560a88334876f 0x123262bc0c301c1 0x12a407e8381190e 0x37c6238816990f)) (q (w 0xcfc06189251086 0x46a643cc87108e 0x1e42548c8701ea 0x212c1db885f02b6) (w 0x1e41680070116 0x22e217835b0741 0x1bac3748c8510bd 0xede2a785570a02))) (q (q (w 0xeda617c021185d 0xd7c23543b7886e 0x56c1db4c8581be 0x1ffa1dbcc69105a) (w 0x17042e688531546 0x114c0604aa38ce6 0x321e07980d504fe 0x24de24989370041)) (q (w 0x32662e680890751 0xcea60ac0211829 0x17ac5b94c9d82a2 0x10a442c8c2e96e7) (w 0x131c2748bba985f 0x30be1f18c2e993f 0x1ba442f8a4510c5 0x211a650c4c70dd6)))) (q (q (q (w 0x2eec23e84f1191a 0x131c33983430682 0x30bc65085550a02 0x31a4416815b193e) (w 0x216460a43b7876e 0x305611f86249777 0x21321c3c0fd070d 0x22c49b4c2f8102)) (q (w 0x22e03c80fd0702 0x153a49bc44f01c1 0x197c5154c8d8a4a 0x145c28e8bba9457) (w 0x32861878332993f 0x1b7a651cc331085 0x306a652c4090816 0x311a60dc3450686))) (q (q (w 0x2041d04ca78186 0x1a1c1bf85aa9953 0x9bc18782ac9957 0x32be06b833c995b) (w 0x23ca658c2ed0519 0x10943134cb388a6 0x31ce3728c72996b 0xe7a531c6e514c5)) (q (w 0xde421285c706be 0x32e60b9857c996f 0x214265dc6110c41 0x126c65b4cbd82aa) (w 0x13d42768bbb196f 0x2e5c643833c997f 0x2243ff8c39102e 0xde421283a700f2))))) (q (q (q (q (w 0x16bc5514cc1800e 0x32fc4278cc11547 0x13b45dd882d0936 0x2a8c4164cbf89ea) (w 0x1b94306861e9547 0xec65780e09983 0xe7c1d4865706fa 0x129c1af85790afa)) (q (w 0x330e1bd83a6995f 0x16c43ff88530112 0x17ac6574cc58b6e 0x218a657c4250cc2) (w 0x15b44ba85e11982 0x1094657884f198a 0xd0c1a08aa3094e 0xedc4258345067e))) (q (q (w 0x32be1838c209547 0x2eec65f8aa3108d 0xf12551c4f509da 0x3cc19e4cbf80f2) (w 0xe0419e4cc181fa 0x1c66084910182 0x164c0bf8bb8998b 0x18f42b88693148e)) (q (w 0xec41a085b11836 0xcfc42b87d50686 0x20b41378673068a 0x1f561838c4c8763) (w 0xedc42585010dc6 0x214c30386810d1a 0x309434788630762 0x444234857905a)))) (q (q (q (w 0xd0442b8bb988fa 0x1a3c43186730686 0x2a8c42f882d184a 0xd0c1a08bb8998f) (w 0x255a5dcc82d0ce6 0x1a0c2478cc101ba 0x255e332849b0896 0x1f561db87d51095)) (q (w 0x214c62682a70b35 0xd0437185fd0c0e 0x19cc1db884b068a 0x315a626c501105a) (w 0xbe4326828f094e 0x211c63b87d5189a 0x9bc5dc850112ae 0x309434788630d1a))) (q (q (w 0x213c551885f105a 0x3e408d47d5998e 0xf403c833c92af 0x126c6438a3712ae) (w 0x11f42a18847029e 0x212c00383430682 0x37c4168673076e 0x255e03c811a807b)) (q (w 0x233c66089070679 0x1404003844b190e 0xa9c37b4907807a 0xcd419d868d061a) (w 0xb9c17986b1195e 0x31dc0a781590f6a 0xd041db884b12ea 0x1bde41686730686))))))))) (q (q (q (q (q (q (q (q (w 0x20419e844f0e01 0x1bdc0a3811b00b2 0x241c4238c7701ca 0xf428080df000e) (w 0x205c01ec4a7105a 0x2a8c42f84c70faa 0x1f5665286248def 0x131c37b845b1085)) (q (w 0x321237bc33f0686 0x70c2d24907894e 0x2ee626b845a9547 0x31361db8c1f1095) (w 0x137c626803d1085 0xf642f83b71096 0x11b41b086471989 0x313622586f708d6))) (q (q (w 0x20b401e8ca7102d 0x215c23e4c5790be 0x214c3408c4d108e 0xd041af884f0762) (w 0x9bc60d88630686 0x210c62b86f708d6 0x19cc01e8817183e 0xedc425885f105a)) (q (w 0x217c60f8843094e 0x309201ec3b71096 0xf4353882d18b6 0x2d1a1d8c3b71096) (w 0x310c126885792d6 0xf442c87d701be 0xedc4258c4f0dee 0x215a60dc007029a)))) (q (q (q (w 0x11f42808c1b064a 0xd0c42c87d70682 0x205c37b882d0ce6 0x20b44ee803d0762) (w 0x212c1a18341185a 0x16c42b643b1876e 0x218a42bc345067e 0x67c262852912b2)) (q (w 0x18645dd85ab08a2 0x12841bf8b33084a 0x16bc34385f10112 0x15b434687ff10a6) (w 0xd0c31e8c3910ae 0x19cc0038345067e 0xec4423803d0dee 0x1e2f0882d04de))) (q (q (w 0x23ea42bc26f13a5 0x30c4c888430cc2 0x212c1a182db13da 0xec4423803d076e) (w 0x23ee41686f718d2 0x23ec36286611945 0xf41378c710dee 0x212a003c007105a)) (q (w 0x2c0209bc3b7026e 0x198c627882d81be 0x212c4278007102e 0x211c01e86f7076e) (w 0x4dc42140078762 0xede1af8404826f 0xf432f84a1026e 0x1bdc1d88847000e))))) (q (q (q (q (w 0x280c65f83a4800f 0x21643eb8b4b1776 0x23f4421403d800e 0xa0c06080c301ae) (w 0x12fc64f833d1096 0xf4228848f16d6 0x1c07f868b067e 0x4de21883a8807b)) (q (w 0xc1c598403d807a 0xec612e81570672 0x16d41d888f91095 0xa0c22988f310a6) (w 0x1e43ff87b5067a 0xf40368089010a 0xf6003868b01fe 0x123a1d8c451091d))) (q (q (w 0x1a2c202c4510a56 0x10c45dd44bf800e 0xea41d28407097e 0xf400380ff0102) (w 0x12fe32b8578807b 0x195c2bf8c670af1 0x10dc2a746f78c8a 0x23ee21b83a88f6b)) (q (w 0x13c40e68cbd1095 0x214c42f85b50b2e 0x15fc2f0855f0d66 0xa4c31a81730afa) (w 0x19941a28341051e 0x11a406182eb098e 0x210c332867108de 0x205c16087ff1866)))) (q (q (q (w 0xf44238007057e 0x214e17586b48d67 0x23f626384f110be 0xc6c36e86b909f5) (w 0x23f4425897510c6 0x11ac1f6847d0a02 0x15e406e81930bc2 0x195c22686f70afe)) (q (w 0x1994359864d0ca6 0x205c3388c331086 0x1f5c1a082bf0582 0x211c003834310b2) (w 0xafc003403d807a 0x1ace17583348327 0xcca47ec0d7126d 0x171c01e493785d6))) (q (q (w 0x274e15f8c34807b 0x1c224eec3230575 0x129c61847098ce2 0xf41a18193102e) (w 0x2cc4254884a9663 0x1bac48d403d807a 0x2eee34582ba9663 0x1a6c2f586e50d79)) (q (w 0x1a144df4c1b8cbe 0x309661c87fe983f 0x1c15f82c1102e 0x309201ec03d109e) (w 0x19842344c258582 0x9744284c2d89e2 0x275e34589d69863 0x1c1af8c25109d)))))) (q (q (q (q (q (w 0xf60c98817007a 0x1b620c9c4c70d89 0xb3c1994c258a3e 0x210c4e98006986b) (w 0x8940cb403d807a 0x274e1678334844b 0x24f24eec68513b9 0x24f621b86eb0b8e)) (q (w 0xe82621c2ed0669 0xfa41b54c4d80fa 0x2ea21f4c39f172e 0x2ea637483bd0852) (w 0x1e5a627c8bf055d 0x21c4010801b004a 0x35406d879698af 0x123c1c48ba498b7))) (q (q (w 0x25a25d2c687091a 0x2f041578309015e 0x11042414c678556 0x104402f838a98d3) (w 0xdaa638c39f0752 0x168a1b5c04708ce 0x12b41dd4c778d02 0x1a1c5964c8587be)) (q (w 0x26063448980965b 0x321e30386810b55 0x6ba64fc049032d 0x328e2c985970472) (w 0x1bfa525c4271495 0x26a2652c0c901a2 0x3643804cbd89ae 0xb5c09340d9889e)))) (q (q (q (w 0x108c217802085af 0x2f6618d8bd8997f 0x1af411582d30415 0x20641474cc18d82) (w 0xede33283b69033 0x2f2634184511791 0x1ac24a9c68f12a5 0xd427c4cc585ee)) (q (w 0xa3c149826f04e6 0x127c24644f988b2 0x13bc47f4cc781fe 0x3a455681829993) (w 0x1cec39b86fb0e42 0xa3410b86b49997 0x15c2414ccd85ee 0xdda667c0e9055e))) (q (q (w 0x14244a64cd187ea 0x1d843c0494d861e 0x335607f849099a7 0x2bca66bc15516f1) (w 0x129c467497192e2 0x2bce21b8622919f 0x28fa508c1bd1421 0x1d643c94a3f86fe)) (q (w 0x336e0c9845a99b3 0x337621e815f0151 0x256266fc55f1625 0x2e4a670c16702ca) (w 0x318c3f34ce38d0e 0x1f9e2da85b70fd6 0x1f22631c9590fed 0x26aa3f3c5af0fce))))) (q (q (q (q (w 0x12640704ce58322 0x1a044db4ce78896 0x1c140384ce98c0e 0x2a24302825d0f36) (w 0x16542cb836f03a6 0x33a43f58a898b6a 0xc1c3fb8a990fbe 0xb0c3e48c1112b2)) (q (w 0x2c002816702ca 0x19cc0f8816902c6 0x2a22675c2bf0fa2 0x58c005800502ca) (w 0x1b12002c1f102d2 0x157c58841f185b6 0x5943728c629513 0x33ac15f87d102ce))) (q (q (w 0x318e28086de9623 0x1b8c675c6530929 0x11e463786e299db 0x19cc0b481670a02) (w 0x1fca23cc2bf0fa2 0x1faa637cb1116f2 0x11e42fe86070b36 0xabc0b48c6f08f6)) (q (w 0x33843fb816702ca 0x1f443398c11060e 0x1faa23cc155057e 0x1fdc23c8681000a) (w 0xafc3e8867319c2 0x166e16187c888f3 0x2c343f5447988f2 0xc1c00285270dd2)))) (q (q (q (w 0x1f246708c110fee 0xafc3e886730586 0x1652002c4790fc6 0x1a0c5b344798b6a) (w 0x147c64187f6961b 0x1f4458887f30a02 0x2d9e00287df057e 0x166e3f585b50b35)) (q (w 0xdb4341853319d9 0x1fdc07283070bfa 0xabc60885950b2e 0x5943f5859b19c2) (w 0x1f44339816902ce 0x166e00287df057e 0x150c2a383f70a29 0x18f435884430656))) (q (q (w 0x1df426b8b2b0d1a 0x4429987190fb6 0x30443fb830701da 0x5943f18ce1055e) (w 0x5a4007800b02ce 0x1f4458887f30ce6 0x1f7c2cd8687057e 0x1b40e9400b800a)) (q (w 0xb0c08d87c90fce 0x12345d2838901b6 0x5840b2815b01f2 0x127c2cd82bf02c6) (w 0x2c5b380050fbe 0x2e3068cb4800b 0x245a007c4c71369 0xbac14641618952))))))) (q (q (q (q (q (q (w 0x5a616d893482cb 0x1f32221c0c313c5 0x58c146800505d6 0x160b380050f9a) (w 0x150a0b1c0890235 0x18cc4ba41678a12 0x284228acb1d07ea 0x106c2a2459b8d12)) (q (w 0x1f262d88a468efb 0x32ca3e6c55f11e1 0x19cc15747d181e6 0x18a420586168fb7) (w 0x10cc31447df8c42 0x128447947e38be2 0x1fae1838a7e8fcf 0x1fce0af843d0aa9))) (q (q (w 0x23da3fbc5e10c3d 0xd142ae48f1819e 0x1d8e1a287628abb 0x1da23b3c3450ecd) (w 0xf9c1b54345868a 0x1da63728ce886d7 0xeda48bc0df18b5 0x129c47e43b78932)) (q (w 0x20b6334882c91fb 0x21223e8c4a10fa1 0x12a440048498946 0x24d63748a6c9003) (w 0x2c5a4dac5b1165d 0x199460249e38b62 0x29b632f8b729423 0x3212588c4a9185d)))) (q (q (q (w 0x16fc3e64b178ba2 0x2cae2d88aec8f9b 0x22a459c4e11165 0xf245d4408b8942) (w 0x29be06f8a6e965f 0x2aaa5b3c68516d9 0x19ec4fa4aab8cf2 0x2db63388c6893eb)) (q (w 0x2d0a5b9c67f199d 0x83c4b94b438cc6 0x2dbe1de8b6e92e7 0x25325d4c67f189d) (w 0x192c2d5494d8cf2 0x16cc5af45a78b4e 0x25fe1ea897e8b57 0x298a5a6c4e11699))) (q (q (w 0x16dc4484a638d06 0x5ec47b4b5f8b6a 0x132426a83ba980b 0x156c0bd85709823) (w 0x2dde0128b76985f 0x25a2617c5b1185d 0x8cc16380af15d2 0xabc0e88291051a)) (q (w 0x69c33e826f12f2 0x8441464969800a 0x69c137896903a2 0x25a4015829092d3) (w 0x74c14f800704de 0x156c0d385b312d3 0x6041484c4f82f6 0x2fc60028bf098b7))))) (q (q (q (q (w 0x18a2634c6e712c9 0xaba637c5f304ce 0x1a1456b4c85834e 0x32ce4d2859495af) (w 0x2c9a65ac2350466 0xbf42424b27912a 0x128c2a64ccf8be6 0xafc41f4ce1886e)) (q (w 0x1e7a676c82919d3 0x204a677c0fd01e6 0x540714cf18b6e 0x1dd42894cf3803a) (w 0x218c4538cf58e86 0x39c13b82ae99ef 0x13844ce845a99f3 0x1ac40198b52933b))) (q (q (w 0x2d4e002845d08b6 0x61267dc20f0309 0x54c2a34cfd8e3a 0x19b4339884099ff) (w 0x19c433988329a03 0x341630a86e29a07 0x341e07a80ef0f4d 0x1a042d685db13f9)) (q (w 0x15b410b85e893fb 0x30b2684c6370ae2 0xbc43584c2d892e 0xaac02980ec9a17) (w 0x17c2464d0d855a 0xdfc500405f80b6 0xd846264a018d0e 0x5403a8ba6989b)))) (q (q (q (w 0x1a5428686ce974f 0x22ee45d86d09a1f 0x153a688c75f06ed 0x143c4904ab19562) (w 0x6a689c0050a1a 0x2b5a68ac4350856 0x195c2384d178dce 0xf542a14d198c86)) (q (w 0x1415843d58a8a 0x28360028a0c8563 0x29f2417c005105d 0x145344a7d800a) (w 0x1bbe00286ee94d3 0x1bca009c0050025 0x144b346f3800a 0x1bfe00286fe92cf))) (q (q (w 0x1bea37ac0050de9 0x1439d46fb800a 0x1cf6002873c8e77 0x1be239bc0050e6d) (w 0x1439946f9800a 0x7e600281f88e67 0x2d92577c00515dd 0x144904b65800a)) (q (w 0x2d660028b589243 0x2b42584c0051611 0x145674ad1800a 0x319e0028c66959f) (w 0x206227cc00509f1 0x146524819800a 0x160028cca994b 0x6c2317c62f1359)))))) (q (q (q (q (q (w 0x20e24d6c6fb0e5e 0x20fa665c8370b62 0x16f45444d1b8582 0x347637d873a9513) (w 0x180c3c9c6f50f25 0x1db412d89209a3f 0x89c10d86229a43 0x1c0e37787029a47)) (q (w 0x34960c186fb0e45 0x349e39b872b035d 0x334a694c50f0c55 0x2bbe31e8aef0962) (w 0x1e9a669c5090c55 0x222c012801b0042 0x17c4218861e9a57 0x34be37f83ba9a5b))) (q (q (w 0xcd419d830916b1 0xabc31c85949a63 0x34d62e686209a67 0x114c3458103091d) (w 0x34de2f586288207 0x248269cc17b0521 0x1ad434986910bc6 0x19bc4504d3b8d62)) (q (w 0x5b40db4d3d8cda 0x2fc2608126836f 0x49e07f89d6817f 0xa3414780311a49) (w 0x244637989108983 0xa323a4c1f90e91 0x12844aa49d782fe 0x141c281876492ab)))) (q (q (q (w 0x34fe33b893a9a4b 0x270a6a0c2350c05 0x11aa6a1c4e5019e 0xd8406e8d45894e) (w 0x35260dc85ac9a8f 0x176433285bd1925 0x15f444a4c938bba 0xe3c0e8817302f6)) (q (w 0x176c2d285a3033e 0x29d21c7c5dd0bb2 0x16ec2d24a758d12 0x169403485a29a97) (w 0x353e2ee85db1a9b 0xdda6a8c0c313dd 0x1afa6a9c7650eb2 0x35562ec85df0cc6))) (q (q (w 0x354606f8d5110e1 0x21c26abc1a70555 0x69c0ea4d59894e 0x19bc1378d569ab7) (w 0x3576220898e9aaf 0x15e26afc0e91a5d 0x17742ec835f0cca 0x358e2e385789ac3)) (q (w 0x35826b2c0d70e95 0x1a0436d4d678b96 0x35ae04880a49ad3 0x26c2688c6ff1a21) (w 0x15e24d8c2bb06da 0x80464fc57b193e 0x11fa6b6c5dd0bb2 0x3244384d6f8a12))))) (q (q (q (q (w 0x35ce365863c9ae3 0x12026bac0c313d9 0x36c3a54d7781ce 0x18c6014d7981aa) (w 0x300a6bdc01d00ce 0x35f600e806500c2 0x1b126bfc0650385 0x325a6c0c66309ee)) (q (w 0x21fc23e8c790c76 0x131c2a785010a42 0x209c176815f0d62 0x814100826b087a) (w 0x360e1b6866d0d1e 0x110432e866910e1 0x21fc23e8d85887e 0x131c2a785010a42))) (q (q (w 0x177c19d86b1029e 0x19b4347824f0bba 0x17742ef8d849b0f 0xdb41798d869b0b) (w 0x1bac45286e91152 0x176c2ec843d0c3e 0x360c102820104d6 0x1bac45282b3056e)) (q (w 0x10f430f86e91152 0x70c100826b0bb2 0x17742d282051a9e 0xbcc19942b38bb6) (w 0xacc344883d061e 0x22a437588a5049e 0x176421e861f0dd2 0x814100826b0bb6)))) (q (q (q (w 0x14040a7897c8567 0x320c03280610672 0x1a2441e81c3061e 0x93c2ee85a30b4e) (w 0x1ba445486eb114a 0x176c2ec843d0c3e 0xade102820104d6 0x360e033806312f9)) (q (w 0xace15b84a90565 0xdb443f89891ab1 0x222c454837f056f 0x14044df4d598566) (w 0x36124dfc5db0bbe 0x16dc1c7882704f6 0x11044388c93112a 0x279443f867108fa))) (q (q (w 0x35644df85db0bba 0x176c2d28d4f0386 0x814407824f0bba 0xadc454438f86da) (w 0x222c1c786810d0e 0x14dc6be42b78566 0x1a2434383270386 0x176c2d185a718ee)) (q (w 0x17741e683c90412 0x35ea1c7c2050566 0x8141048327079a 0x11c05d83489ab3) (w 0x3940a48c790177 0x56404283a91ade 0x11d429b8d590876 0x222c1e683c90fe2)))))))) (q (q (q (q (q (q (q (w 0xdb4100826b0566 0xc9c454838f056e 0x2a8a6acc2050412 0x356443f86870712) (w 0xe3c2ee82050bb6 0x2a8e1bf838e8713 0x31e405d82b50291 0x21407b81590752)) (q (w 0x804135843b0fe2 0x353c5518537040a 0x176c1c486890b4a 0xacc2ee83cd0792) (w 0x229215bc38f056e 0xcec183876905e6 0x222c15b81550672 0xace2e0824f0566))) (q (q (w 0x1bd426884e30ec9 0x177c33086bc856f 0x61c2bd43898bb2 0x17641048205112a) (w 0x176c53a41878bba 0x55419c438f8bba 0x2a8e31782aa94eb 0xaca6acc30714e9)) (q (w 0xb0c1594d6f83be 0x361612789369afb 0xc3c45486810dc5 0x361e2ed85df060e) (w 0x361c6be8d85104d 0x30b62258c2c9afb 0xe3a6c4c2eb1285 0xacc6be883d0b82)))) (q (q (q (w 0x22a418789229afb 0x170c15949238d02 0x22a41878aa29b17 0x176c3448d489b1b) (w 0x362c2d34d498bba 0x19ac6c64d8b8bb6 0x67c0f185a318ee 0x176c6a4883d1b16)) (q (w 0x35f428082b30bba 0x352606e8d648cd7 0x19fc6b789230b49 0xdfc1c7887f107a) (w 0x1404335836d0b82 0x17742ed82b31afa 0xe3e17489d68567 0xce413481510f85))) (q (q (w 0x20f2335c24f061e 0x19ae33589238582 0x1dac289853b1a75 0x120431e836f096a) (w 0x6b437a84470906 0x156c3378859055e 0x1ccc3ba81f90e6e 0xa9c63341f98b9e)) (q (w 0x5fc0c081f901d2 0xcec146828f0612 0x93c42c85cf0666 0x22741378bc10cde) (w 0x12d617581f98566 0x5923b5c4c708b5 0x12d444a857b02e6 0x20f4161882704de))))) (q (q (q (q (w 0x22a4341868510fe 0x17742ec863f0cd6 0x21c46a188a482cb 0x7942bd86650cbe) (w 0x7962ee85d905d6 0x12d61878a9d1151 0x176c2ef82c1107a 0x93c1758333060e)) (q (w 0xc3c491416582ca 0x275e29386e28cd7 0x19ac17581f91245 0x22540b2887f1b0a) (w 0x55419d416583ca 0x2254333818683cb 0x7e623d82a8830f 0xb0c413466b8f92))) (q (q (w 0xc1c25a416582ca 0x15ba25ac5db0bbe 0x22a2491c2150432 0x12d625a830f0d06) (w 0x35962d88d611129 0x176c2ef86831849 0x35be1768ca0984b 0x29f26bec085074d)) (q (w 0x29126c2c27104e6 0x2b744ac4a45898e 0x23e256ec675034e 0x1d7a6c5c44b0d16) (w 0xff46c6c3750dfe 0x134016827708f6 0x2b740e882a90da2 0xc3c6418d5b12b2)))) (q (q (q (w 0x19d42da868f034e 0x280c5ca83469b1f 0x40a5c8c39f1722 0x42463c4b958a42) (w 0x814100826b008e 0x203c6c7883d093a 0x216412782b3113a 0x1d2c4c283810e96)) (q (w 0x12745c88381172a 0x22946c7883d0fe2 0x9ac21e861f0dd6 0x81410085db0bb2) (w 0x22740b2880f1116 0x261642c824f0566 0x1f41c584a9074d 0x1f615983c9002a))) (q (q (w 0xe8a5c8c4a91af9 0xe2c5c84b95810a 0x35aa5c8c2b30792 0x1f45c880750126) (w 0x222c21e898502ba 0x814100826b0786 0x111c53e407d82ca 0x21642e789750f92)) (q (w 0x4144a6883c82bb 0x1d4049806b01ca 0x281c300873680eb 0x1d2c0568a7d0dea) (w 0x5741b6807506e6 0x156c2b8817702fa 0x173c6b08361112a 0x814100826b10b2)))))) (q (q (q (q (q (w 0x16d42848b070cea 0x594159889d101e 0x21c203ac34f00fa 0x1d603e80751852) (w 0x804135843b1729 0x21fc03a8165040a 0x22d41838c0280eb 0x19c4ba801d0126)) (q (w 0x142403a836d0716 0xf24104887f0a6e 0x814100826b079a 0x14e415981650d92) (w 0x26845dd407580fa 0x57619c830710a2 0x14de084824f029e 0x424127815502b9))) (q (q (w 0x203c2da8add107a 0x59403e82b3113a 0x12846be407d80ea 0x1f44c2c36d02bb) (w 0x804135843b00ea 0x225203ac165040a 0x1bcc489407d82f6 0x75a4d0c2771227)) (q (w 0x35b403e4b9182f2 0xaec15f8647104e 0x1ba430f407d901e 0x17642ed843d172b) (w 0x93c25a8a749807 0x1c0e38180709ac3 0x283e1b980e9141d 0x358443f8cf90e06)))) (q (q (q (w 0x2274337809f10b2 0x1f26b0c02d0566 0x140466b407d81ee 0x20f434283230dc6) (w 0x177c0e881d51ac2 0x187c37288a5049e 0x16d42ed85d90876 0x222c159889d101e)) (q (w 0x9ac03a88a91806 0x300e102820102ca 0xafc1368cb1104d 0xc8c07b807d0576) (w 0x300c0d3883d0d0a 0x10ec30f86e5114a 0xacc44e85d90bb6 0x9ac03a88a9101e))) (q (q (w 0x1d6102820102ca 0x69c6ad8d6103a1 0x93c342807d907a 0x2274102820104d6) (w 0x1f20b2c1cb0566 0x9ac0b286db0646 0x176c2ef82010396 0xacc44e824f040a)) (q (w 0x203a03ec0750b5e 0x186c03a807d03d2 0x1c8439b407d80ea 0x1a4426786ac82cb) (w 0x358618389d69807 0x28126b5c61b00e9 0x31aa502c6850646 0x25126bec5db060e))))) (q (q (q (q (w 0x35ac03a861d0952 0x123203ec07d1116 0x12842464d6b81f2 0x2a8c1b685011b1f) (w 0x203c07c81a715ba 0x1d42d7830f03d2 0x22a4159889d0cea 0x5544454d9180fa)) (q (w 0x186c2508a191b27 0xce40a780750c3a 0xbb45164a19849e 0x28b62ec85df05b6) (w 0x28b414780c312a9 0x9b4323827b104e 0xc1c08485370576 0x804135861b1432))) (q (q (w 0x20f43458075040a 0x14de03a81e91b22 0x209c1278307126d 0x24de07b82bb057e) (w 0x131c27888c91149 0x53c6c984a50aae 0x1f4454824f0676 0x364606489109433)) (q (w 0x116c22e80550066 0x14042638a3108fa 0x12a422087f30aae 0xacc44e867510b2) (w 0x1f4454861d0c36 0x80403a81e904d6 0x364c29b887f040a 0xcec0a78a1910e2)))) (q (q (q (w 0x187449b863f145a 0x209c14f824f0c36 0x1d20f4c075057e 0x7e4551461d8b9a) (w 0x69c187867515ba 0x24de2e3889483f3 0x20f430e81f9101d 0x227403a85af03d2)) (q (w 0x21fc03e88a90566 0x5ec49b41e98a6e 0x9ec4138a2d051a 0x203c30d81f9107a) (w 0xacc44e80750b5e 0x14dc43f807d1152 0x17340f4864704da 0x7840e3407580ea))) (q (q (w 0x1a4648407d80ba 0x78c0ec857a83c3 0x7a603a85dd0bb2 0xafc41345378cca) (w 0xd3c1af8895185e 0x10ec0e2807d0742 0x71c034820104d6 0x22744078075040a)) (q (w 0x299a0e2c4a70566 0x67c25187c906da 0x227403a820500fa 0x71429b88950566) (w 0x191e39e879a8c3b 0xb1c491823b0c0a 0x1f0c0ab833b0672 0xff42ad824f0b9e))))))) (q (q (q (q (q (q (w 0x222c3e4866f140e 0x22540f18d650c3a 0xacc44e81c50a6e 0x7141348075033e) (w 0x2b2417083368c3b 0x12b41ef86cd141a 0x15b42a38545042e 0xe9c1a7841b0ae2)) (q (w 0x21642538157074a 0x156c102807d049e 0x1f0c3e4836d0bfe 0x35943378a0704d2) (w 0x225403a819f03c6 0xacc44e861d0a6e 0x128c5334337838a 0x1f241b683371116))) (q (q (w 0x67c0e28537112a 0x2274102807500fa 0x2e9c0e341c58566 0x1f241b68a6704d6) (w 0x22741e182010ac2 0xacc03a807d033e 0xcde21b81c5040a 0x61c22f80cf104d)) (q (w 0x1a42cb81c70c6e 0x23ec1d3834f06da 0x10dc19b88950b8e 0x81403a807d033e) (w 0x21c4159889d0cde 0x7642be407d838a 0x77c40741d983c6 0x227403a807d0b6a)))) (q (q (q (w 0x1f644584a90566 0x2fc42cb837114bd 0x3241ed86310d22 0x32f435886b50066) (w 0x21642e782ed1386 0x22743378075033e 0x21c426b85610566 0x15ea0f1c07d038a)) (q (w 0x61c333880f12c6 0x67c12785dd0bb2 0x35b219bc56100ea 0x78c452865f03d2) (w 0x78e2e38337104e 0xd3c45282ed1979 0x7a40ec88270cbe 0x78c2da880f030e))) (q (q (w 0x1d42ec85610b8e 0x71443882b3113a 0x2164564418780fa 0x78e0ef807483b3) (w 0x304430286cd0a85 0x8ec163873d0f36 0x5dc0aa833b0672 0x173c0f1880f03a2)) (q (w 0x714438824f10b2 0x1f243378a0707fa 0x61c44a807d0b62 0x1d40cf82b3113a) (w 0x1f634786ae80eb 0x21c20c3c1730525 0x142429f41c5905a 0x7a61a78a1e83c7))))) (q (q (q (q (w 0xa32159c1730b01 0x9d4155433784e2 0x142c2ff86ce86e3 0x18764f186fa8a6f) (w 0x75a49bc6f90f11 0x15c24b1c17704ae 0x1f2250cc17d06a6 0x2c6a50fc1a906e6)) (q (w 0x10dc3124a2d8616 0x2c063308b00974f 0xc1239fc6f30e7d 0x1a1c5444305893a) (w 0x1cdc0d286f49513 0x275e19189d69923 0x1b7a6c9c1a71139 0x13c41c44d95860e))) (q (q (w 0x365e16d84848713 0x366622e828f098e 0x1a142ed85df13ad 0x366e1a7892493af) (w 0x176c2ef83230db5 0x26fa6cec8a90d0a 0x26fe28488a90d0a 0xf341e185df1b01)) (q (w 0x151a1e1c5390bb2 0x173c67a4d8189ba 0x1ccc3944d9f90b2 0x368e18383349b43) (w 0x22741fd840113e9 0x27d62808d871b3e 0x1cea6cfcda10361 0x1f0a6d0c3110616)))) (q (q (q (w 0x10f416d8c5598aa 0x176c37586251aaa 0x20f418780750bb2 0x2db26aac8a5057e) (w 0xb437a49e393c6 0x33e40e881d501d2 0x180c6a082390552 0x173c3b287430f22)) (q (w 0x11044ce4da590b2 0x164042809c9b4f 0x81425280df0236 0x56c102897d0792) (w 0x6940148d1e80b3 0xaa43a582770342 0x39407780f5055a 0x36946d3887100b2))) (q (q (w 0x1404364885903f2 0x143434786d10802 0x20f4187866d1906 0x203a02ccd55057e) (w 0x2e9202cc0590586 0x27444e811b00f6 0xdb46c18add1af2 0x25f4161848d101e)) (q (w 0x8143f880f902b6 0x320c28086c90792 0x127c6aa82bf107a 0x29f202cc05910fe) (w 0x75c0ea817902ea 0x2e9a03dc8590b9e 0x1d42ec85db0dd6 0x21c21e4c88b114a)))))) (q (q (q (q (q (w 0x16441384a513e2 0x27c66a1887092fb 0x1a2415d4ba781ae 0x1ec0cf889d1a3f) (w 0xccc183830b03aa 0x97463c87c280f7 0x2e9c08d806d00f6 0xbb43a580ad0506)) (q (w 0x164413815b01ee 0x5d4417407b901e 0x21642e780ad8526 0xcec19983110262) (w 0x1cc08d474b8096 0x97441787c30186 0x12c3a582571586 0x1a3c42c85cf00f6))) (q (q (w 0x56c07b82ed1192 0x25f43368059104e 0x2cfa03dc2c1101e 0x1ec6a1887101ba) (w 0xbb446484c712fa 0x164413815b01ee 0x27c203dc88b0792 0xbb403d887f1b16)) (q (w 0xf244458059104e 0x1d2e098833480f7 0x1ec41e830f13da 0x209c1e482ed1192) (w 0xeea02cc88b00b2 0x11046cc407b87fa 0x6ba1e4c26f0bb2 0x67c2cc41af8e62)))) (q (q (q (w 0x1ba421e859c8e63 0x7540e3825d0f86 0x1764102806d00ba 0x1676407819f00ea) (w 0x25f637384371289 0x22744fe839b0b49 0x2143e1825d1ab6 0x8243f885db0402)) (q (w 0x22723f8c06d0bba 0x1f0c340825d1ab6 0x1b42ce80850fe2 0x3544472880f107a) (w 0x167615f897d114a 0xae415485ad1b25 0x176c2ef86e3060e 0xae6072880f0bba))) (q (q (w 0x2d4c6d384cf13e9 0xabc184830d0c6a 0x69c1b98cf90552 0xdb415c8681113a) (w 0x11045188b6d0a02 0x16445488590b9e 0xae6072880f0ce2 0x16923f8c2f30d69)) (q (w 0x17742ed89f18b82 0x69c6b082a893eb 0x176c2ef89f5113a 0xbcc4e049f581ca) (w 0x227426381a7055e 0x27d4326868108da 0xae443886691afe 0x814407859d01ca))))) (q (q (q (q (w 0x19c44be88a51aa2 0x22a425482bf107a 0xae6161888b00b2 0xe2443880cf0791) (w 0xbb46a143898dce 0x10f46be8c548793 0x229417686e90c4a 0x176c4eb883d0712)) (q (w 0x22a444580750bb2 0xae615c882700b2 0xae443f86e91849 0x16644580591152) (w 0x1d42ec85db15e5 0x16602c85af1116 0xae6260820f0519 0x10ec2a281570f85))) (q (q (w 0x15121c4c0590836 0xf522cec41b02aa 0xff46d2888b82aa 0x22d43158d3f12ea) (w 0xafc41e81f9061e 0x16445485090ce2 0xe24311497d901e 0x25f6161897c93af)) (q (w 0x75c13980330e05 0xcac196828d0526 0x27d602c885902ae 0xbac19d8257159d) (w 0x287c583831113ea 0x30bc0bd8b2b07b6 0x170444e85c7112a 0x1d428483890c46)))) (q (q (q (w 0x27d602c85d90bb6 0x22b414682e903b1 0x27d445a862f1a7e 0x5ec6178b2b07b6) (w 0x17042e3889d112a 0x17642ed83890c46 0x76602c850900ea 0x762456c15500b1)) (q (w 0x25f441388a90d4e 0x335c45241d9901e 0x164454850903b2 0x25f6318859483b3) (w 0x17642ed85cd13ad 0x16428489d780ea 0x35c20ecc8a903b2 0x5d444a80051926))) (q (q (w 0x27b4146803102f6 0x9bc33888590b9e 0x140d38cf893eb 0x5ec0ba89fd913a) (w 0x27b414689f50062 0x9bc33888590b9e 0x2bce09889ec93eb 0x244259fc65f1ad9)) (q (w 0xa4c13988bf0066 0x287c0bd8c2f051a 0x17042e3889d112a 0x17642ed83890c46) (w 0x26fc14f807510b2 0x1b9445282ed00b2 0x209c3648d9d101e 0x26fc4eb81d9057e)))))))))) (q (q (q (q (w 0x5542a349bf80b2 0x1af420d84c716a7 0x177c33186e50c4a 0x76403a85d90bb6) (w 0x2b9a5d3c059104e 0x1d42ec85db0712 0x2b9e66b80588713 0x1ad401682171a39)) (q (w 0xcb429d8d5b03a2 0xc2402c88590b9e 0x361c44e81a7061a 0xf5c35a4c258a02) (w 0x34c43b084db0a8e 0x69c5078cf9184a 0x141c2818d87113a 0x21642e78ae70a02))) (q (q (w 0x1644df883d0ce2 0x30962538c7895cf 0x2b9c62acc2100b1 0x2b9e4078ba7114a) (w 0x1d42ec85db161d 0x22941798ae6961f 0x2b9e41382c3174e 0xccc184830d13e9)) (q (w 0x27d657389bf107a 0x1bd25d3c30718c5 0x33e45d48c6381d2 0x25e418487369753) (w 0x5d412881cd1752 0x173c14689f502f2 0x20f4137867110b2 0x203c1758ae7137e)))) (q (q (w 0x361c4fe49f595ce 0x21642e78309061a 0x7344bc49fd8ce2 0x5d44fe8ba98666) (w 0x19c4146817902f6 0x18fc35f49fd84de 0x229437286d91927 0x14044fe82db05da)) (w 0x176c2ef880f13ea 0x26fc41e81d90bb2 0x275e4eb89f595ce 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,10779756650938334606390874889960962898313741484036),(3,1491011),(5,1153061707910340784),(6,4353872999243007352887),(7,121509256011858),(8,17114521813),(9,1805979735667294212),(13,1053962173398220933),(16,1053962173398220935),(18,1053962173398220947),(19,657604719426961424),(27,62871669684270893737582734),(30,67),(31,66800826099900788803485832),(44,1925216),(47,999917878961578119),(58,1925297),(61,123314529255307582965866562),(62,69827377856572),(69,1053968221987332231),(70,68010194893611054185111712),(80,118761685901447),(81,52292129844532700460974216),(86,262463237818372264576912883718),(93,7342691439533838475398),(95,14161494171),(108,959366236768223379),(112,1031443076219551892),(129,999917878961954963),(131,122060287959175),(133,999917878961954951),(142,9002997515050206584980),(147,999917878962200759),(155,1044953874564677768),(156,1153061709118496990),(158,8523849825),(174,1044953325010206865),(176,140752589652128),(177,972870438983221396),(178,1319612968828518444),(179,572010485164728352),(180,1153060607592603709),(193,10773348923201055662084),(194,10773348927599370608644),(195,90713736257556),(201,9335178535360133562461),(203,810742502202318980),(204,1026915284316102788),(205,1026919682362613892),(206,1026919682631049348),(215,15089679871965743341574),(216,10847144907794660253702),(217,10847144912193109417990),(219,8634116660276118233255),(225,819750800968704134),(226,1058466873141010516),(227,1035923583082487942),(228,1035927981531652230),(236,139653748162647),(240,9076770979996205637767),(241,572010485164728400),(242,6510051376),(244,972894627433259077),(248,9335178535360133824573),(252,4685941425714160394281),(255,16912982196),(271,1035950524204638342),(272,1153052362061512877),(274,810740302977540228),(292,67102983767830900373586054),(316,14905230450026009223186),(340,34088551759894),(344,314473646569893875051563434028),(345,9003074083391570214949),(347,262471398990104467993576652804),(348,2028404386586195586889184733970438),(363,119859586490514),(371,8389361723),(384,9445746397715198877729),(386,1013430876867526816),(397,9408893424920318804130),(400,8560329700476370092167),(411,32989308690468),(414,80273342496835),(418,216060880781411),(419,887298196832829572),(420,896305396087570564),(421,950348591616016516),(422,124804368744580),(426,1459212463857246212),(427,1459221259950268420),(437,125359158239381),(440,531458844850053158),(442,1468220762757849094),(443,1468229558850871302),(451,999917878962151559),(452,15772475486),(453,1035945575865442438),(455,55528894382125),(470,69825498636355),(472,9076798003793396162710),(475,125908847091925),(477,15053020595190753755202),(479,923326993851793540),(480,138553499295956),(481,9335110963770315677793),(482,932334193106534532),(484,8389304373),(485,986377388634980484),(487,119860593524899),(490,53332622811168),(500,71637415128356456358346950),(501,108313439215748),(511,38387453479846891496267846),(513,968383332164452484),(514,1108005919353659542),(545,990910679572062229),(548,14757800630218742456338),(565,990910679573102740),(569,531458844581601302),(572,4353927053985890770982),(575,51682885550102),(578,1153060608667254972),(582,999917878962077846),(585,123709488226454),(601,52232909922324),(602,129207045185591),(605,74357940935342691024781490),(607,9003074085041039106244),(608,2028404386586195586886435954900998),(609,9999671349),(636,230282539526695494737429979142),(639,6510329941),(650,38387748641262869798314016),(667,4686022498754864357455),(686,222108194734179),(689,309520677154868823049275588645),(698,468429892825489444),(702,1062977070777794724),(705,131401304367238),(717,8781695141208258961583),(718,14026547294),(720,131404995559591),(723,1071984270166769830),(725,495452590638030889),(755,1639370194458083372),(756,1639378441399271468),(762,77380034150470326601253037),(765,633901471222454571343560704204),(769,1648378493358686254),(770,1648386740299874350),(779,1144045712428351662),(782,122407539720160235898421252),(789,69826371108926),(791,69825297104947),(803,1652879341253935148),(821,31133566525269388095316006),(844,14352134411077055889466),(857,4161183776),(865,35667149065308140458000406),(867,1071984270166614182),(874,752191854459822088),(875,1148544913472413864),(879,1153061708313116862),(880,125355601207437),(887,1751936540138848260),(888,53332018872340),(889,1769950938648330244),(890,1787965337157812228),(891,70126147096801536703266948),(892,1751958533056086060),(893,1823994134176776196),(894,3318039),(895,1842008532686258180),(896,7748447747163028619411),(897,2435051291319650533380),(898,3350793),(899,5704687666),(900,5839020054),(903,3318037),(905,3252503),(907,139104663273524),(908,3350807),(911,3219749),(912,3252517),(914,3350821),(915,3186983),(917,3252519),(918,3285287),(920,6161744005855139651654),(921,1769972931565568044),(922,14646976032994075500562),(923,1783483730447679532),(924,14757656497436332810258),(925,1819512527466643500),(926,1842030525603495980),(927,1373634171439726596),(928,14352044320389790793794),(929,14499618272979467206722),(930,14794766178158820032578),(931,3187007),(932,38085074311363111413989420),(933,51131451932693),(935,3252549),(936,3318085),(938,3187015),(940,3252551),(941,3285319),(942,3318087),(944,14942340130748496445506),(945,218259904036963),(946,14610298737421724516418),(947,224307217989731),(948,140204712976574),(949,121501739794500),(950,32039854998555396720312336),(951,3318097),(953,15053110685878018850874),(956,5704704053),(957,80273342496875),(958,114905475432480),(959,14499708363666732302394),(960,14905536733288342437946),(961,3285359),(962,756685010740740136),(966,4021840609817492029444),(969,1652857348336697348),(970,1026900988382969956),(971,954843394345042004),(974,1134987379439861884),(975,1143994578694602878),(976,963850593599782998),(977,819735405523927094),(978,1035908187637710950),(979,1008886589873487968),(980,810728206269186100),(981,3984965149811403989012),(982,69218973125734253294755900),(986,1013431976714764448),(987,3984965149812410720297),(996,56631627399206),(998,1040457422433869993),(1000,15503909011),(1002,77380661366800326631866544),(1004,3837377668281373466665),(1005,30239925518358),(1007,77380624464302782478155950),(1009,9445872504003465158832),(1011,127008023134358),(1013,9445881522749001416767),(1016,8389492828),(1017,1153045214564909201),(1019,1153052362061512813),(1024,15503990919),(1036,2150098844208105591415719610859524),(1046,120960709206197),(1047,2150098844208105591415721020260358),(1058,1031443076219535496),(1060,125909182619784),(1062,1031448024222597253),(1064,3557163040),(1065,68726725247029),(1066,8560329705973257527462),(1067,46733271162933),(1069,8560329705973257527465),(1070,77380587539282839121330345),(1072,9445804950009323200717),(1074,9408893443614701092999),(1093,6510329933),(1110,1925153),(1111,572025880072405054),(1112,531476438915391510),(1113,68726255427661),(1114,69825297276990),(1115,8523332619641111781512),(1116,1153061708313116883),(1117,4686004479955556556822),(1118,1013432525396541492),(1119,51682885394454),(1120,9445881522748330311893),(1121,50583374045204),(1122,9408839395470833500310),(1123,140202229817554),(1124,69827377725500),(1125,10134519894),(1126,9002984002601855647877),(1127,117112082702469),(1128,1067452076055625780),(1129,1067469668241670228),(1130,9445872512251077689564),(1131,4353927054535982620742),(1132,119309091897396),(1133,990910679573217461),(1134,633891797232867035848850964520),(1135,12950091770787864870978),(1136,977373484559269928),(1137,1148557009576755388),(1138,1013428673481703560),(1139,77380661348783180349800610),(1140,14563410004),(1141,7932847631706153353351),(1142,9335151507164830122180),(1143,9003074083391570215081),(1144,46732935602212),(1145,1040450275608510614),(1146,572025880072536158),(1147,30240126828564),(1148,135255031472338),(1149,1044958823105200264),(1150,15369674899),(1151,9003002018649834406093),(1152,139652540383328),(1153,572025880072536126),(1154,9445881522748867313852),(1155,125908847075509),(1156,69827176415287),(1157,1148541614467235975),(1158,1026943867390058592),(1159,69827377872958),(1160,2435213424755130548228),(1161,3173137230899041058820),(1162,990910679573176468),(1163,99515802632276),(1164,1148536666665304214),(1165,1153060608197492924),(1166,1143996227424780340),(1167,69827176415294),(1168,262470492037476332793191841836),(1169,468429893160902701),(1170,47834460618772),(1171,77380587633871627382128813),(1172,117653515960360),(1173,3624304680),(1174,1044953874564694152),(1175,7181090856),(1176,1153060607593390268),(1177,468430992873914404),(1178,1148541614803321039),(1179,1643872141999194156),(1180,1013428677844189334),(1181,572022030372397118),(1182,139104194699489),(1183,9335052421375286984858),(1184,77380587521269540660576461),(1185,382843355748802580),(1186,1153061707440652496),(1187,1144045712428294318),(1188,633896030576569881606447734944),(1189,9445872504002324045993),(1190,572010484828921878),(1191,1143997327339405366),(1192,68725651185684),(1193,69827377766453),(1194,968361890882420881),(1195,972865490509791367),(1196,69822679760934),(1197,45633759518740),(1198,1044961022799683748),(1199,13540387581146570522690),(1200,274854729019115366590001463342),(1201,468429889603969032),(1202,9445881522749001547998),(1203,262468981064678267941168398340),(1204,2150192940648704088677855290245156),(1205,9335106447525834768546),(1206,8389607521),(1207,32989040255012),(1208,2150158272584579369157601102675972),(1209,563007134804353069),(1210,572010484829143110),(1211,76473561146694288360972484),(1212,531458844581601318),(1213,69822679785510),(1214,4538430527368699109414),(1215,468429892288651341),(1216,75566866777478066511241399),(1217,604186074354943536038968729682),(1218,1044953325009772615),(1219,3837377660034230853670),(1220,572010484829167686),(1221,69827377856604),(1222,42041825443638678169279933591151755396),(1223,50583239802933),(1224,53332018872373),(1225,423386199433461815),(1226,100067437764742),(1227,1148555905367113890),(1228,68723033899040),(1229,114905475416096),(1230,563017029335531597),(1231,81919790981188),(1232,25994340339658275512434692),(1233,67623992074260),(1234,531479186016493606),(1235,4612172464368527114300),(1236,563000536661000252),(1237,9335097462319832473764),(1238,252559716987521837668862312452),(1239,53332622876704),(1240,609126650398519927660924878935),(1241,1148553160883396798),(1242,60480052568102),(1243,9445881522749001547966),(1244,531454996156563478),(1245,4353823453049633685526),(1246,8560320698775009263749),(1247,129204898037847),(1248,68725651243059),(1249,563000534983155732),(1250,9408812373322977427551),(1251,75566940623001156706558099),(1252,1148553160883421371),(1253,53332153114644),(1254,53332153114677),(1255,936841641964216462),(1256,391858252256043030),(1257,67623992123424),(1258,1148555359436914878),(1259,129199596355671),(1260,311992929939422362203222278210),(1261,113260906021007),(1262,1148518522240155798),(1263,32988100558865),(1264,554007631661555782),(1265,3800484190580992688135),(1266,1071984270166999255),(1267,9002984003701568995476),(1268,10805035068),(1269,486445941139071012),(1270,32989040254996),(1271,68725315903508),(1272,1108016365720846502),(1273,1153052362061488304),(1274,129203891404887),(1275,7674638264415596716168),(1276,68725181661204),(1277,1013428126947508360),(1279,74357239914028594649227462),(1280,1040455223679320279),(1281,972895730301067411),(1282,1153061709118447799),(1283,4353927054535982620710),(1284,68727664713788),(1285,69827377668156),(1286,314470321470415540720478142508),(1287,35667149065317486306836487),(1288,1031448024491663570),(1289,9445746396616225038496),(1290,9445872500154570481824),(1291,9445746397715736682656),(1292,3837377684775725506565),(1293,9445746394417134690464),(1294,9076870067985174544455),(1295,463926292795170823),(1296,8818075149170713051206),(1297,121504558719036),(1298,7342335623273948921894),(1299,69827377741886),(1300,9076843046387409870919),(1301,1153060609606852796),(1302,8523309088),(1303,9076843046387410083975),(1304,51682885672982),(1305,972894631594852533),(1306,8781690634858913120422),(1307,118211795779765),(1308,9408911461862038323366),(1309,8302021240249378193558),(1310,9408852906269715513494),(1311,127008962699430),(1312,9408852906269715611798),(1313,8523849813),(1314,14832099453),(1315,468430992873930790),(1316,9335151509363249086587),(1317,1071978770998018193),(1318,1040455223477846152),(1319,9335065929974743187604),(1320,68725181661237),(1321,9076870068535266418886),(1322,46734747664437),(1323,138550679412790),(1324,77380661402821425928437922),(1325,138553900974141),(1326,77380661402821421431185430),(1327,262473514794756239832709087236),(1328,77380587570812985120686244),(1329,77078356106898279945904290),(1330,959359089606967336),(1331,1013428676703101064),(1332,17282012711237326575327518455906025508),(1333,9445881513402145570985),(1334,1153060608197230779),(1335,66498890031610684440100996),(1336,4949452701291341344346171952111714),(1337,824257697989820468),(1338,6510067760),(1339,454896551270432809),(1340,9003002017000365129797),(1341,743151119899574340),(1342,2150190453584585897409895756611588),(1343,9445881522749001416894),(1344,752191854459879465),(1345,35667370430758769427669033),(1346,9261373529272213880982),(1347,463926292258414633),(1348,130857387729111),(1349,53332018855968),(1350,531458844581347347),(1351,53332421550148),(1352,69825498669088),(1353,572010485097603104),(1354,5963285945831363328468749115490310),(1355,140204712845502),(1356,1153061709319692478),(1357,9445881522747390746814),(1358,9408965512754617835710),(1359,9445872510600199241915),(1360,3221594144),(1361,4686004471159463534630),(1362,35667149065325183895003177),(1363,77380587633871627382005948),(1364,1139529467276443853),(1365,69822679752751),(1366,4353679326865501896711),(1367,1144034165945630846),(1368,557140121031340012155456602132),(1369,1108007568553975958),(1370,16912310332),(1371,9003002018649834405909),(1372,8389484636),(1373,9003002018100078592148),(1374,1153061707440578750),(1375,972895730905170070),(1376,9408965508355497582782),(1377,572024230804594735),(1378,6174711875),(1379,69826908086334),(1380,37480722203628425615786028),(1381,37480722203628425615786033),(1382,127008492937429),(1383,37480722140567033904218156),(1384,3099395315889445421062),(1385,1148557009711120606),(1386,1148557009711063262),(1387,1153061709319749815),(1388,58830852235300),(1389,1148557008100319422),(1390,4685941425713019543593),(1391,30239858483222),(1392,4501537035372787810354),(1393,68725651152941),(1394,1824002384541089808),(1395,129199596298292),(1396,4353900032388126400519),(1397,4353900032388327940143),(1398,486445941273698340),(1399,6328078755365810186472406755085999035270105989186425964249092),(1400,35667149065323536439697440),(1401,418867754385711137),(1402,1135029716073300092),(1403,860252403705200678),(1404,9445881511203122577584),(1405,486445941273698372),(1406,9076766462650871070886),(1407,968378385771675814),(1408,1139531666433941652),(1409,77380587498732848476881044),(1410,69826908086366),(1411,8523595835),(1412,3431436709216217350150),(1413,3837377684776262672452),(1414,1148544913472413846),(1415,15772475537),(1416,15369773189),(1417,140203236540631),(1418,4353900032388327727111),(1419,15053034108739421585474),(1420,1044943978355630216),(1421,4161232928),(1422,4686022498754461556768),(1423,3837107435808439205893),(1424,69827377455136),(1425,1004420926618452022),(1426,108312969494662),(1427,1026940575633997924),(1428,414377900465856589),(1429,59380540940324),(1430,127008023158934),(1431,9408974512256620175567),(1432,1139536614907412668),(1433,1040450275608494216),(1434,74357461157846294518218887),(1435,972895727079120967),(1436,463926291654434857),(1437,58830852235332),(1438,572022031244574779),(1439,9335110974768183410856),(1440,623995532539951399431013286036),(1441,633901773896631307477961785506),(1442,4949442797771027124376360593703044),(1443,1148557007965880501),(1444,9076653868811560337447),(1445,70730204196258027511496836),(1446,68725181653069),(1447,269902968788186869195566759980),(1448,1837529677708247086),(1449,6510313552),(1450,68725651497020),(1451,1148553160413692070),(1452,1819512527466668073),(1453,69822209974304),(1454,9076843046387410460847),(1455,126459138875433),(1456,140204712566957),(1457,981902380337037398),(1458,2576128491365168170659189658861612),(1459,77078356106898277798420642),(1460,9408947493957323702462),(1461,972895731106373767),(1462,47834460635158),(1463,138553499295951),(1464,50583642480708),(1465,391858251249369095),(1466,38388006931716396070641746),(1467,8634058124478226407589),(1468,68725987065888),(1469,633902378211985201893505482950),(1470,122408425186410819356295234),(1471,572024230267830327),(1472,1004420928631717972),(1473,4161142801),(1474,3837386691973973729321),(1475,9076798001593969074199),(1476,9297978721614351212598),(1477,8560262142083711697029),(1478,1040453574210543766),(1479,70126110225840184721735812),(1480,3837161484502867968005),(1481,609136625549358428175966994566),(1482,9408911464061128679632),(1483,1044953874766020741),(1484,70126110225840185393381574),(1485,73752444949314404689027219),(1486,3837386668332997222436),(1487,7969930297429825085575),(1488,83017289097254),(1489,67103352950434537419497510),(1490,69823657410009289765077124),(1491,1153061708312076351),(1492,35665599345142918407331877),(1493,1153061709319676109),(1494,936844940499099788),(1495,1153061709118619823),(1496,9002961470857877422228),(1497,604181540181999570305777287332),(1498,1044953874765512775),(1499,311992929939422362203423604802),(1500,563003285440184388),(1501,7932955736241568268438),(1502,1468220762757849127),(1503,269901155104287026273338302525),(1504,56628540227631),(1505,4353895502396998729735),(1506,4353900032388126875727),(1507,3837386691974577709063),(1508,1148538315999994054),(1509,1148553160413692102),(1510,68727664902197),(1511,69823015346208),(1512,515044718053547161498277707908),(1513,1153045214162182304),(1514,68010157747887788702957702),(1515,756685010942066728),(1516,633902378470239620021729198242),(1517,122604070322238),(1518,9335178535360133865692),(1519,1004367593928802374),(1520,9335065929974743072916),(1521,1153060609606852828),(1522,9445777926760882086064),(1523,9076798002144061571255),(1524,950348591616041092),(1525,8560329700475564785799),(1526,35667370430758769628995631),(1527,9371702662907501707304),(1528,30225949706249592599789572),(1529,1468234508263809030),(1530,572022030170832955),(1531,9003056068993060610221),(1532,572025878663045180),(1533,9003074085041173471396),(1534,572025878461734974),(1535,9076770979996407218326),(1536,463922444504834070),(1537,68726725238869),(1538,454893802491289620),(1539,9445872506202488479932),(1540,1153051262550024368),(1541,68725651120160),(1542,1153045214564909216),(1543,1153045214564901024),(1544,123314344747336099095494722),(1545,68725181661252),(1546,9445804952206936891567),(1547,34088551882774),(1548,75566940623003906559590578),(1549,140204712960220),(1550,9003002018649834406021),(1551,1148555359906676919),(1552,6510067772),(1553,4501537032622733451317),(1554,117108055900305),(1555,6510329948),(1556,69825498636373),(1557,1153061707239112879),(1558,1139534415213011140),(1559,463926291520200745),(1560,29139809861649),(1561,5704802357),(1562,67623992123440),(1563,9076870068535266394319),(1564,55529833930793),(1565,120960574963893),(1566,47834460618805),(1567,1153045214564941984),(1568,1013430876733325493),(1569,68723637919776),(1570,1153045214564942039),(1571,68723168157716),(1572,549711876332749477534313398420),(1573,1148545463832297679),(1574,7969952820925654245509),(1575,3911173669917072728105),(1576,8389115936),(1577,3557179412),(1578,15771091004),(1579,981901280825409620),(1580,633893310382795283698187239574),(1581,454892702778163205),(1582,8389402686),(1583,140202833805520),(1584,8302034753247350358161),(1585,119989097627488584571437060),(1586,9335065933273747423377),(1587,160630891546878718775911406301994719166468),(1588,9408979023553500029150),(1589,1153061708313141438),(1590,140754602811582),(1591,9445872504002324045969),(1592,72241878047170970334658756),(1593,140204713099439),(1594,9076770979996205965462),(1595,9408911461862038323398),(1596,118757323341969),(1597,9002984002601856114836),(1598,7674606730970861240456),(1599,14462468055461750177808),(1600,34087612186641),(1601,69827377741879),(1602,4353895502396998885398),(1603,1148545463832068262),(1604,8302007727800557535380),(1605,9076798002144061571207),(1606,8302025743848535875744),(1607,9335151507164830122148),(1608,17613609726801645310645872814238875652),(1609,9445872513900546457788),(1610,572025878663061559),(1611,81917643235378),(1612,118761216049321),(1613,139102651064525),(1614,4026925073),(1615,604186074354943536044875022504),(1616,69823015346224),(1617,5963320608758734235036160794886150),(1618,15089819494550180372486),(1619,81922005327925),(1620,972891882010476677),(1621,1071984270166909094),(1622,572022027553513494),(1623,12818587708),(1624,68723033915428),(1625,35667370430758767011749926),(1626,35667149065299893718212646),(1627,125908511531215),(1628,1062977070777794597),(1629,9445795942808591663279),(1630,563003285440069692),(1631,1053966022494265479),(1632,5192923331761572821935160869372066),(1633,8560329700476370673800),(1634,563017029805056045),(1635,1013431976379072695),(1636,9003024536647971258573),(1637,1035953270835454006),(1638,563000534513369133),(1639,1153060607593193645),(1640,1468229559052197894),(1641,572017632325853246),(1642,9076770979996205891767),(1643,8389402718),(1644,3006791),(1645,626473226745202394264494555204),(1646,1013406682913554568),(1647,140203236565207),(1648,1153045214564942037),(1649,574474002033395896488501248134),(1650,9335097462319832539309),(1651,125908511531156),(1652,138550612820022),(1653,9261373532570748764310),(1654,138546787041332),(1655,1144032512986611838),(1656,1144006672785416293),(1657,116560313360519),(1658,311992929976338370547801489474),(1659,76771438557433324471173196),(1660,531472588476825619),(1661,10773348927599706152964),(1662,14315123789751604518916),(1663,53332488618001),(1664,17047142519),(1665,14362787959),(1666,77078245480481981489201327),(1667,123155436830816),(1668,110016824845891427021455428),(1669,68727664771117),(1670,84024698282161779601981458),(1671,572022031244812375),(1672,30830486412040401280090116),(1673,2576128491667288936085707345477676),(1674,8634089656273022886021),(1675,1148557008301703351),(1676,1022438075987951764),(1677,138549807513654),(1678,262463237744553761983627837444),(1679,8523251546600273920150),(1680,2150158271677774314969489413120046),(1681,1071984268623061157),(1682,119687567288493311217205314),(1683,262460819745340580137078677510),(1684,572017631654699070),(1685,1008926177124515936),(1686,1153060608801571021),(1687,262470492037476332790507159556),(1688,14905446626106859135008),(1689,35667370430758766541848598),(1690,1153052362329686185),(1691,9445872504003733618864),(1692,454892702778335252),(1693,2535563674273558801107693089439788),(1694,17047535735),(1696,1648378493358686257),(1697,68725181481013),(1698,120960574849172),(1699,14765695109),(1700,129206911672454),(1701,9076870067985376362662),(1702,9076870068535266394247),(1703,1108014716520554631),(1705,262474119257666047147430658054),(1707,463904850171043881),(1708,12818587696),(1709,3837386668332997222408),(1710,50583374045237),(1711,17614096576439607659654618920056406020),(1713,1099008066820260036),(1714,1058473470075936871),(1715,129207985938601),(1716,9445881521099197178046),(1717,122060287959238),(1719,572025875844210736),(1721,38387748645770867539173426),(1722,81917643251765),(1723,4353854987594686193683),(1725,8191336262859966857351),(1728,53331683287072),(1730,2150190453584401461496005454520324),(1732,46733808017428),(1733,123709488275639),(1734,25994783133581884581265412),(1735,122060220711062),(1736,210469755947025351500909035524),(1738,1153061708313116735),(1739,1153060608667254845),(1741,108307734503444),(1743,262474118076930293647676858374),(1744,1819524075560099884),(1745,12818284576),(1747,563017029469773901)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x60a4fec1ad141d 0x1cdc26d87211a76 0x16442c85cf1242 0x333429d833a9a77) (w 0x1b944528d3b041e 0xc1c184830d0dbe 0x164280826f0bb6 0x39c39f825e9a77)) (q (w 0x8c4107815701d2 0xccc19a8979055a 0xa3c14680311a76 0x9bc0ec867110b2) (w 0x72c57389bf107a 0x275c281850713ea 0x76657382eb00b2 0x97e11b823b0b29))) (q (q (w 0x74439fc26d1691 0x2cfc3764859851a 0x1d42ec85db0c42 0x22542e380590a72) (w 0x203c15f882702f6 0x15141ea8ae4912b 0xcb412e8b59163a 0x225414688590c6a)) (q (w 0x173c454866d160e 0x76443f868b01fe 0xafc4138059060e 0x176c2ef8a9d101e) (w 0xc1c0ec887f0d16 0x31522e7cc550582 0x20f40ec887f096a 0x73414645cf8b9e)))) (q (q (q (w 0x177e137833312f2 0x216668680130e29 0x26ba44ac153135d 0x16406f8871115a) (w 0x26fe4d78058915b 0x53c0ab89550f85 0x131c0e249d780b2 0x1644eb8543137e)) (q (w 0x309a0e2c827115a 0x71443f48ad898e 0x76443f80f903b2 0x71417585ce838b) (w 0x5ec2ad8968838b 0x16422b83c28b9f 0x317445243c3904e 0x20f425a80590786))) (q (q (w 0x76443f8827057e 0x229616d8c208787 0x76443f84b500b2 0x209c15f883d0786) (w 0x12d60ab8c808787 0x25a6383863b1321 0x20f21e1c0590786 0x126c280812715ba)) (q (w 0x22741b681d910fe 0x51a41ec1c51152 0x1a1c41e49bf80c6 0x126c246848f118a) (w 0x203c1e188710896 0x71428081d910fe 0x203e32f857a8787 0x209a41ec2c30785))))) (q (q (q (q (w 0x209e02c883d12d2 0x20f6183819f12f1 0xe44161819d03d5 0x11bc0448d6706c2) (w 0x8141008d490392 0x72624d844b00ea 0x1a1c0e483271af5 0x123424788c50c7e)) (q (w 0x21c4225849b024e 0x82410283c3104e 0x14040ec887f079a 0x76443f80f9038a) (w 0x16bc3408d4e838b 0x106c31141c9838a 0x176c0aa84d90a8e 0x7142d780750bb2))) (q (q (w 0x352423541d980b2 0x31dc0e484c7071a 0x14240ab88a90a8e 0x2c3c1c4841b0f86) (w 0x17642ed84a70c46 0x359444e80750bba 0x7142d781d910e2 0x22744f2887f00b2)) (q (w 0x16bc0ec88711aca 0x1662ed85dd038a 0xddc028805703a9 0xcec1778da080eb) (w 0x7262938d16838b 0x4be19c812f0665 0x2dc20ecc6e714fd 0x1d4c1dd8357095a)))) (q (q (q (w 0xd44585845a8403 0x7dc39c863c840b 0x18142ca42098bae 0xf0e258863c8713) (w 0x143c23e83fd11e9 0x17661b989e2879b 0x1da22edccd108f9 0x350459e45dd8646)) (q (w 0x1ce63388da10a1e 0x133c5aa47c38e6e 0x21c64bf8546904f 0x116a43fc5e50d5d) (w 0x174c697489d86a2 0x22a60d385ab19f2 0x6ca166c2cd04f1 0x23160e981d70462))) (q (q (w 0x74a4ebc9ef1145 0x19c468749e380ae 0x6140f7827893cb 0x16f40cf85a893eb) (w 0x1b1434686ce953b 0x2b9e34986ae95cb 0x6140ea81ed0365 0xcc2585c8c519f6)) (q (w 0x7bc0f68215062e 0x2fc20f6ccfb030a 0xf4c2a341ef867e 0x1a5c2c886d0862f) (w 0x2c7618786d0961f 0x7e415481a51a21 0x120c1fd8709061e 0x74a384c4410ce2)))))) (q (q (q (q (q (w 0x1c8c0d38d5b19f6 0x75259fc6fb1a22 0x2fc25a4c1d319f6 0x16441544b55805e) (w 0x1dd4289830f1176 0x31561fd86f31a22 0x2d640e2c1c50671 0x20aa640cb0718bb)) (q (w 0x2054414881f0392 0x345e175829299f7 0xdbc4904d3b82f6 0x1a3c6d383ba9a7f) (w 0x2fc26a4c50d0a1e 0x5fc1494d4f87a6 0x12c403d4d5185d2 0x1bec6d0891f0c56))) (q (q (w 0xccc4b18da080f7 0x32040a8813300e2 0xeec3b0870516b2 0x21fa6aacb07007a) (w 0x5dc0e8487f85e2 0x359637581609ac3 0x359e15f815b107e 0x359c6b6c2bf1069)) (q (w 0x35541fe8d29061e 0x11f402a83d9098e 0xd4c51884410ce2 0x2d457083769aab) (w 0xeec3b286ff0eb2 0x15447a868f07fa 0x359e0ad8d6495c3 0x2b846aa881f1052)))) (q (q (q (w 0xf64263803d09a2 0x28c4338847d08ba 0x2b86220845f06a6 0x1a0430a8325136d) (w 0x2cac0e68a069aab 0xccc6b8cacb0c0a 0x2bbc0f982df059e 0x2d41bb855b0c7a)) (q (w 0x1d0c37f87590f22 0xf433883bb0eca 0xd4c02a845d07b2 0x2102577c44108be) (w 0x10dc1cf4d79857e 0x5826bec5c11af7 0x25926bfc6e702b6 0x360e34086070a4e))) (q (q (w 0x12a40ad85270f69 0x359c6c9c8ab1b0f 0x1104570845d098e 0x2d1c5d7896a9b33) (w 0x221c34d86810dca 0x36643f2888f111a 0x11f45188aef06de 0x2b8426884c70ce2)) (q (w 0x2bbe02c844108ba 0x208a6ccc5c1073d 0x36761b6836f1afa 0xeec37f80e719f5) (w 0x2bbc40f84a91b3a 0x1541ec834f007a 0xd4c518867108fa 0x117422f8ae109a2))))) (q (q (q (q (w 0x1e72570c9ef0882 0x22a46884aef80f2 0x18f405a80130412 0x175c1da83b90baa) (w 0xf6401e835315c2 0x11f402a845d08be 0x82651884410ce2 0x343c1bb858d0c79)) (q (w 0x1c2570c3b30962 0xdbc6408b0b02a2 0x1c943828ae114be 0x1d4c3a887270eaa) (w 0x2fc41ab80b50e9a 0x11f402a83d9007a 0x39c5f84c818ce2 0x171c3144c819902))) (q (q (w 0x32026cec5eb1a1f 0x11f402a83d9007a 0x32062208a310ce2 0x1cd40d98ae11a7d) (w 0x6ce39987290e6e 0xc3c0fc8bf30c55 0x95c5ac875d0366 0x75c0e98231160e)) (q (w 0x3204001802f006a 0x11f402a83d9007a 0x6ce51884410ce2 0xf641b784d114bd) (w 0x7b40f98a9495c3 0x18f412e81510d32 0x2c2c2ae83b300e2 0x2d42208ae106ee)))) (q (q (q (w 0x1545f880e70ea2 0x1d543938747007a 0x1d4c38287250e9a 0x2f8a0f6c3d906ae) (w 0x1d1e37387278d36 0x2a56414882b1042 0xf43b2871301d5 0x2a5654a881e95c3)) (q (w 0x1cbc37ec6fd01d5 0x1344570836f118a 0x24046be4ae180aa 0x321a480cd871142) (w 0x221444788870b7a 0x67c57081a71202 0xc017803503a6 0xd3c2638a3103da))) (q (q (w 0x19c423e836d07b2 0x2b9a0d9c1b30882 0xd40e941ed85c2 0x24065aa81a717e2) (w 0x6ca570c4a918f1 0x110422e845f13de 0x1d441ab41b38412 0x275a585c72315cf)) (q (w 0x2c1445386e90e4e 0x1104338845d098e 0x8240d988891126 0x1ee37f807a8367) (w 0x8261b781a31241 0x35c24ebcd610e6d 0x9443b08d530f32 0x1e041658c3497e7))))))) (q (q (q (q (q (q (w 0x18c40e6856e986b 0xcbc13a82d10556 0x18f2168cb59065a 0x159439d83330596) (w 0x75c0d082a7054a 0x258c2f482d103aa 0x117426c81b285a3 0x7042d441b38882)) (q (w 0xade06682b69903 0x34fe0ad84c71ac9 0x244258fc02b163d 0x3586057803d019a) (w 0x11046b2c47d00aa 0x35c633881b31462 0x28c422086711ac9 0xac01881d69acb))) (q (q (w 0x18ac1fe82b69b4b 0x154057803d061e 0x2c14518844108fa 0x6cc6b88da98ce2) (w 0x369437e8b589ae3 0x1bf64888055015e 0x36ae2eb85d50c79 0x321a6d6c6e902c1)) (q (w 0x229c6984c878b82 0x33437d81350262 0x56c2638dac9b5f 0x5dc1b787669b5b) (w 0x74431e82b70e6e 0xa8c15387811b56 0x11041988309061a 0x139426881350262)))) (q (q (q (w 0x33437d86f50dfe 0x34c215bc055015e 0x4c46d78dad1112 0x2bc06686fb026a) (w 0x28c4220847d00aa 0x35c46b28671007a 0x36b61428d718366 0x11f46d7c0551221)) (q (w 0x4ba6d8c03d0ce2 0x2c14583830f16b2 0xcc05786fb1b62 0x15401e8dad08b6) (w 0x6cc518844108fa 0x1cda6d6c671050a 0xba4149425384a6 0xca43174db182ea))) (q (q (w 0xd4148829303ae 0x9cc3834db3805e 0xf646d88db300f6 0x3446c8407b88be) (w 0xf437e4d91807a 0x1bf658380af00aa 0x116c1fe80331a21 0xc3c0fc8da90c56)) (q (w 0x6cc41280af0dfa 0x11f402a8dad007a 0x1bf651884410ce2 0x8460ba82110525) (w 0x1b4c1fe86950775 0xf448846958c56 0x36b60bd8bf09b53 0x11f402a803d00f5))))) (q (q (q (q (w 0x11743388b051462 0x33c37e407b8882 0xe7a03dc6fd00f6 0x1bf625484370b8e) (w 0x36ce02a80d11221 0x822189c31317e9 0x1cdc39588c509a2 0x1082104c2310422)) (q (w 0x14fc0a983f507a6 0x13644d7877108b6 0x11f402a803d0dfe 0x28c405784410ce2) (w 0x1d843cc8d408423 0x69c26a862b07fa 0x74c22d8a8f054e 0xac01980311b4a))) (q (q (w 0xf40d98d650422 0x2c14220847d1462 0x1b4a015c07b0ce2 0xaa108c697058e) (w 0xae03d84411322 0x16ec303855f18ed 0x22140e4889880f7 0x5e46d64697906e)) (q (w 0x17a2395c3d9007a 0x2fc43d589230d56 0x117c1ec86ff0f1e 0x19c423e805508ba) (w 0x18e41498a310882 0x8240eb45e98522 0x9c42f4802f03a6 0xf6401e872b0522)))) (q (q (q (w 0x11f402a845d08be 0x82651884410ce2 0x18f22f4c7610ab9 0x1d441b786990aba) (w 0xb8c1ab8a5f0e9a 0xa3c0bd8a5109a2 0x82400182730522 0x117422f83d9007a)) (q (w 0x826220867108fa 0x134655a82ed1145 0x1eac44986e90e4e 0x8242e88889114e) (w 0x11040d9845d098e 0x96412942098056 0x17ac2e3857c84a7 0x8c438181d284b3))) (q (q (w 0xf437a873704a6 0xcde172833684a7 0x2a8234cccdd0f61 0x2bc6d4472b84ae) (w 0x8266b282088ee3 0x117422f83d917e1 0x2fd60d38c669543 0xb2e25882cb0ee5)) (q (w 0x12c6068817911ed 0x12c42208c051541 0x3a4073803d019e 0x224429388e69b5b) (w 0x36d602c88990fd2 0x47c38181510275 0x2fc41d583af167e 0x110433882b708b6)))))) (q (q (q (q (q (w 0x3a407386f50e36 0x4ac198411f807a 0x54431a82a3096e 0x2b843e2412b97ea) (w 0x18142d5413b81ca 0xcc637f879b1a22 0xb3e15582cf0c79 0x12de6888aeb0661)) (q (w 0x1cdc1ee8215023d 0xc245f881d11b56 0x116c15382a3061a 0x110433882b7025e) (w 0xf407480e70dea 0x28c4220867108fa 0x116c1d58bf0823f 0x9743818d71167e))) (q (q (w 0x47c07480e7007a 0x19c423e8dad0366 0xac1048a310882 0x1c0c0bb812a823f) (w 0x356c45481d10ba6 0x3a468881a70b56 0x6cc22c803d01ce 0x1104338847d1b5a)) (q (w 0x47c1a882091462 0xc3418489d68257 0xed4151c12f054e 0x6cc08f86f50256) (w 0x28c407380e91b5a 0x116a095c03d0412 0x36b40d9812b056e 0x1104338847d0056)))) (q (q (q (w 0x4ae01e82091462 0xb7c19a812905a1 0x9745ac87030612 0xf437f878f0df6) (w 0x47c1a884b7076a 0x11f40158dad0366 0x39c07484410ce2 0x4ac01e82091462)) (q (w 0x4d40988d308253 0x1bec094845b1676 0x11046d681b3023e 0x82451880e701d2) (w 0x1bd41514129807a 0xf407484e51572 0x1ab2095ca3101ce 0x2d6409542b78c6a))) (q (q (w 0x4a42728ab905ce 0x39c01e86fb023e 0x28c46d681b301d2 0x36b40d980cd0412) (w 0x2e4208fc2091462 0xf3a094cbf116aa 0x273408f412b8a5a 0x208460d88288413)) (q (w 0x136408f42d19056 0x1540198770876b 0x15040a9870287bb 0x2fc41d583d3167e) (w 0xcc02a83dd007a 0x28c4057845b08fa 0x6cc08f84410ce2 0x356a1eec3b50412))))) (q (q (q (q (w 0xfd46688703096e 0x35942a1853f02a6 0x116c1a986ff0ebe 0x47c015803d076a) (w 0x8240d980af07ba 0x1104338847d00aa 0x306c34b402b9462 0x361c446411f898e)) (q (w 0x2d6208fc4c7023e 0x47c22e41b384e2 0x1b9456b411f8882 0x4a40d982908413) (w 0x297c001800102f2 0x11044c8811e8253 0xb6c0c38a60823f 0x17ac59886eb030f))) (q (q (w 0x17ac0c3891a876b 0x141c3b08128830f 0x22ac44c83b5111e 0xf641a7811f114e) (w 0x117422f84b3098e 0x303208fc03d0882 0x33c08f41298952 0x2b5c41a411f8056)) (q (w 0x12de02889e287bb 0x120c029804d03a5 0x33c69d44b7896e 0x6cc199411f823e) (w 0x1d846d082eb0e0e 0x224c1da88a28367 0xd3c1ec81b31112 0x117422f8db1098e)))) (q (q (q (w 0x142401e8441019e 0x47c015850f0a1a 0xeec2ba889c8367 0x12dc06880c90dfe) (w 0x6cc0bd8d3b15b2 0x19c408f850d0a1e 0x47e015803d0882 0x8920d9c3dd111d)) (q (w 0x39c05b42258082 0x12c40968aa1016f 0x1174137828f16e6 0x181c6b443b58882) (w 0xf406783b487bb 0x5ec47843b5823e 0x1be208fc11f076a 0x179c0ea878904a2))) (q (q (w 0xfec241804d00a6 0x181c6a543b594be 0xed22a0c6810abe 0xb9c41386b507b6) (w 0x1e2a1dac4410ce2 0x15d631e85e70ec6 0x47e2208a51023d 0x120a38dc1a70b31)) (q (w 0x19c40758513161e 0x23143a187750e22 0x74c01e87610e5e 0x1d8c29d83348ec7) (w 0xbc13c82cd0592 0x1d341ab8003006a 0x12cc01e87610e82 0x110422e845f07b2)))))))) (q (q (q (q (q (q (q (w 0xbc39688c484f3 0x3ac4888715006a 0x10042418593016a 0xf4338827907f6) (w 0x9e6220845f0c72 0x12dc573872313e9 0xf6413c80090002 0x1104338845d08be)) (q (w 0xb2607d87a684f3 0x9e608f82790055 0x229a38ac2bf1075 0x1c54412472396ce) (w 0x9e613c811f0e2b 0x223a393c7271af1 0x1c9c396c6e50dd6 0x131c67d8ced0d2e))) (q (q (w 0x1d8e375881e8e4f 0x71612e81510389 0x2d642c88da11679 0x75c0e9848304ae) (w 0xd401780eb118a 0x1c4452f872f0006 0x1c9c28787610e86 0x9e46d5811f007a)) (q (w 0xf6401584b30ce2 0x3ae220845d08be 0x1340298b0b1691 0x1c9e00083fb0906) (w 0x3ac3c5c00114be 0x117422f84b307b2 0xf422086711b56 0x272c13c811f0056)))) (q (q (q (w 0x1fbc391883a81d7 0x1bac094427980b2 0x1d8c094472382b6 0x227640f815b0a02) (w 0x2316019803d14bd 0x4a2478c6510af1 0x140415f883502b6 0x244637588348253)) (q (w 0x33b444e8129057e 0x2052094c11f0056 0x1424280882b0412 0x275e1e98b52913b) (w 0x116415f883b118a 0x116a4f1c5030a0e 0x11044f189f589b2 0x3ac0948ced113a))) (q (q (w 0x1ec2075c11f0056 0x4a63b081c518ca 0x14040ad8a950a1e 0x12cc412881f098e) (w 0x110422e845f07b2 0x2f8c6da489d807a 0x1a6c36086bd0456 0x2f8c44249e38cc6)) (q (w 0x278e34d86e513c6 0x17ac54ac5bb0af1 0x278c44c88a10abe 0xfec200871b0cc6) (w 0x224c3a3888895cf 0x1d1e5738cf719ea 0x2d62546c0e71519 0xbc0eb82570e72))))) (q (q (q (q (w 0xeec3cc86ff006a 0x143c338878b0ec2 0x7e45468ac70e73 0xd3c3388747061e) (w 0x9dc6b98a8c8e8f 0xd401781d28f33 0x2272017ccf90dfe 0xf6426384b30e8e)) (q (w 0xf4220845d08be 0x1d1e6c9888c83a7 0x69c2ae87990e71 0x143c3b083bb005e) (w 0x74c451878b0e8e 0x117c25984c707b2 0xf4220867108ba 0x1ce60288b4883a7))) (q (q (w 0x1ce42414799834a 0x1c7c37980e9034a 0x17e62fc81968e3f 0x1ce6075829f0589) (w 0x1d5444ec1a706ed 0x1c943a68799005e 0xebc1dc820106ae 0xcc01e86710403)) (q (w 0x18e457b86de8eab 0x69c38d85970bfa 0x2bc0748bf08f33 0x19c41d787550906) (w 0x47c015803d0882 0x227424147558066 0x1d6c00480e719f2 0x144c3ba87770e3e)))) (q (q (q (w 0xf422086710eaa 0x1d56019811f0056 0x1c9c24180af17e1 0xcc3aa83ab07f6) (w 0x74c01e84410ce2 0x1d56015811f01d6 0xaa431c830d0711 0x33da1c4c1a7055e)) (q (w 0x1e0c1c489e309c6 0xfec23d85130eee 0xe2625684c70ce2 0x144c3ba80cd0e3d) (w 0xe2424180af095a 0x1104338803d08b6 0x359c447475b83a6 0x1d6c200871b13c6))) (q (q (w 0x1d5422d84c70712 0x47c07584410ce2 0x1c221c4c7390056 0x1c26338830f151a) (w 0x35043e185d70da1 0x1bec097825104ae 0x1e4438480e90dea 0xf422080330e3e)) (q (w 0x19c41878a8d0a1e 0x4d43a5473983f2 0xc3c39c845b026b 0x144a3a5c1d30882) (w 0x19c438f87750402 0x2a7467c47558882 0x19c4340855f0eaa 0x1d561b688ab112e)))))) (q (q (q (q (q (w 0xdcc67c820118a9 0x11ec3aa889f034e 0x16ec2bf42018ce2 0xa945ac81d102e6) (w 0x1d9c2af863d04ea 0x225c33388a3113e 0xebc1ab42a59052 0x1bfc3ba87530a26)) (q (w 0x120c05780e90e3e 0xf422086710402 0x74c019874b0712 0x806015811f01d6) (w 0x181c152868d0db1 0x1bfc37d86810dd2 0x120c38d80af113e 0xeac1fd84010e4e))) (q (q (w 0x19c41a780330402 0x74c280803d0882 0x1d2c1c488ab111a 0x74e015811f01d6) (w 0x116c100c4c70e8d 0x11043a5838903a6 0x74e015811f01d6 0x197c152c55f1529)) (q (w 0xe26410882311a2 0x2522105c0590415 0x1642fd472780b2 0x1d1e02c88e68bf7) (w 0x25aa18dc0590635 0x16400d474b80b2 0x8602c80208037 0x2192012c0590049)))) (q (q (q (w 0x1645b3475380b2 0x1d6e02c8a628eab 0x2d2a3b3c0591685 0x164045477780b2) (w 0x1e0e02c8cc08117 0x32fa3e1c05917b1 0x16468a486580b2 0x234602c8b76913b)) (q (w 0xdda02cc059036d 0x1a9c0e941b78eba 0x9d416748e78396 0x55418b83ba859f) (w 0xc5e019803d0dfe 0xf4c2a3832d00e9 0x6943c584830552 0x1c7c3ab831701d2))) (q (q (w 0xf408f86710882 0x140c28386a701d6 0xcc22c88e70056 0xd143bf863c9293) (w 0xd143ab8376868b 0x2c454684830612 0x11044a4800901ce 0x141c35380eb0ce2)) (q (w 0xac47385030a12 0x226c3408ad4868b 0xa8431e477f914e 0x345ac87810672) (w 0x11041a289f4801b 0x140447385090efe 0x3401743458056 0x1d843c5855d1a62))))) (q (q (q (q (w 0x117c29d84d51822 0x11043bf834508ba 0x140401e811f0ce2 0x142428386a701d6) (w 0x36473802b0a06 0x55422d8d4f0a8d 0xd1601e8b1f09b2 0x117422f84d51201)) (q (w 0x69c67c8a0f068a 0x1a9c07588e7001a 0x3601e86710882 0x612075cab91145) (w 0x3c41644345842e 0x15761bb84828593 0x1fa43fc85410fd9 0x3bc3ce48e782da))) (q (q (w 0x25266b6881e9203 0xed24b5c01b0f51 0x55417983171816 0x140c283803d018e) (w 0x3426b80eb0056 0xed62208bb90066 0x1ad41ed878b17e1 0xbcc38a845b104e)) (q (w 0x110406380cd09ca 0xf408f802b0ce2 0x4bc15381d08e2b 0x120c38e8b59068a) (w 0x2dcc1fd86ef0df6 0x1ad43ba86350a26 0xbcc38f88270d62 0x31c06684e505ce)))) (q (q (q (w 0x47c01586710882 0xa9e38a83b5007a 0xa9c1a2c4e51571 0x1c5439c8c12854f) (w 0x47c0158441054e 0xed6186873a854f 0xc5a153c2a713dd 0x116c1e980c70f16)) (q (w 0x55426c854708ba 0xf408f86710882 0xac28185071146 0x340e582a703a6) (w 0x74e01e8cf4801b 0x1cda153c0b10c79 0x1bd409781d1046e 0x15ac2f284b704a6))) (q (q (w 0x116c35a80c7019a 0x139417982e713de 0x3401e86710882 0x139435a4253868a) (w 0x39c454855c868b 0x8cc39d45138012 0x9d4154817700ea 0x69425b8a1f0906)) (q (w 0x144c37a80e916e6 0x140c69287610eb2 0x22a203ac6710a0e 0x2a1c50f82051432) (w 0xf433884410ab6 0x7c419d4513801a 0x156c61a863c83e3 0x120c0588bf31aa6))))))) (q (q (q (q (q (q (w 0x1d843388771062e 0xb7c4e940b1807a 0xb3458d455d8f02 0x5542ae863d0e6a) (w 0x2c400484b70aca 0xd4c1a88d250ec2 0x19c4220845d08b6 0x94c006803d023e)) (q (w 0xac28185090a0e 0xd4403a400989b2 0xac220845b06a6 0x1364004800d007a) (w 0x94c08f8cec8013 0x2c621b854c80eb 0x943d142cd8dce 0x2f4c432855d8036))) (q (q (w 0xafc254815b128a 0x1b9c16684eb09e6 0x47c4a484a91af2 0x1d4004802b0a02) (w 0x24129811f19f6 0x10e448885548e2b 0x56c25481c50f66 0xd4428787610a02)) (q (w 0x33b401e850d08b6 0x2400684410e2a 0xafc015811f04a6 0x1ec221cc0091ada) (w 0x3dc2548c79038a 0x1d8421c881f102a 0xd4438a850d0a1e 0x110422e845b0186)))) (q (q (q (w 0x3401e811f0056 0x12a405841c58012 0x246b38d6c8873 0x1c7e03a81c5098e) (w 0x207c0ad84e30251 0x1c5428780750e3e 0x47c0e284c7095a 0x240158501007a)) (q (w 0xd4400481d280eb 0xfec006844108b6 0x943ce41298056 0x108c432801b038b) (w 0x4a42558c5f085e 0x94c44684a91156 0x97415141298012 0x39c074813b0dea))) (q (q (w 0x30c1a981290906 0x19c4220845d08b6 0x223403a800d007a 0x94c100800904a6) (w 0x2d843a341298012 0x144c443813b8dca 0x4a403a802b0a02 0x223c08f881f0fca)) (q (w 0xcc43cc41d38012 0x1d2c443822f143e 0x2d845a382018e8e 0x1f9401e86710dca) (w 0x80448242a3911e 0x13dc1f686e516c2 0xecc25580c70546 0x207c447866303a6))))) (q (q (q (q (w 0x47c33884570fca 0x240158501007a 0xd4c22e812900ea 0x74e006844108b6) (w 0x6c01280210f49 0xac28087228403 0x19aa0e9c1d30252 0x16ac0d385fd1b2a)) (q (w 0xcc63738c3e8547 0x223c3f285010275 0x24391881f110e 0x4a40e984ad0a26) (w 0x47c015850100ea 0xd446af87088013 0x1434006803d06a6 0xc3c546802b0a1e))) (q (q (w 0x4a633880750012 0x4a422d813508bd 0x110403a8009061e 0x1dfc2d582788013) (w 0x174c006802b0a02 0x24451811f104a 0x2c7441d400d84a6 0x342e985d7057e)) (q (w 0x19c408f8009104a 0x361378b728013 0x173447d402b994a 0x844b540758112) (w 0x33c415411f804a 0x6c01287848253 0x30aa0e9c8650277 0x9e63a58253864a)))) (q (q (q (w 0xaa1a9c3250415 0x3a456f402b8882 0xc3454683390dea 0x302c39d43b38ce2) (w 0x144e12d876c89c7 0xecc271c2e709c5 0x60a335c8110ffa 0xa3466687210ad6)) (q (w 0x1ac41ed86351a4a 0x20443fd82ed0d6a 0xcec11983348e13 0x20fc176871589c6) (w 0x138c414471f902a 0x2b1438f802b0766 0x230c220845b0066 0x2054429883e89c7))) (q (q (w 0x1d840aa866a8e3f 0xcc28185071a4a 0x2b1416182bf13ae 0x138a335c44108b6) (w 0x34941dd876102aa 0x1c2416085030a0e 0x2b1446180330cd6 0x275c004844108b6)) (q (w 0xa32271c44108b6 0x181c2fd466b8c6a 0x33d417988268e13 0x116c1ed87f08e43) (w 0x2b843d747358882 0xbcc37d871502a2 0x120c07280af01d2 0xcc061800907f6)))))) (q (q (q (q (q (w 0x230c220867108b6 0x24ac16188070e42 0xa1400384e30012 0xb0c40847398e6a) (w 0x71239cc0090e72 0x20e20e2c01b0042 0x10042be85930b7e 0x15ac67a883707f6)) (q (w 0x18d4318828d02e6 0xbb42f086b1104e 0x243fe88150e3e 0x116c1a7800709c6) (w 0x16fe22086710e72 0x3334146856b0981 0x34137885305da 0x110422d845d0192))) (q (q (w 0x20c254811a8e3f 0x1bec38a81510f62 0x2bc074815b05e6 0x11041fd848301ca) (w 0x243fd80c30ce2 0x16fc38f881f0e42 0xcc00384e30012 0x1ce4220845d08b6)) (q (w 0x12a40b145bf8e6a 0x1304107833282c7 0x163c0d84715851a 0x1c8606788288e3f) (w 0x110439c845d0b7e 0x1ac239ac2bf0b7f 0x1d662b587398cd6 0xb043fd885305da)))) (q (q (q (w 0x15f42de880a8ee3 0xfec20081730b26 0x18d43188cf5051a 0x17841ed86b1104e) (w 0x1fec404885305da 0x1cd43b8834f158a 0x16fc338844108b6 0x16fc160800909c6)) (q (w 0x12a40448a6689c7 0x1cd44c788288b7f 0x15f2271c44109c6 0x29a239ac5c90bd6) (w 0x2484491833b041e 0xc5c5b9863904ea 0x1ff40aa80c70766 0x141c46180330012))) (q (q (w 0x116c1a88d250a06 0xece161803d0882 0x5542a383d314bd 0x140c283803d0ee3) (w 0x230c220845b0066 0x2f4c0e943b38766 0x13cc254815b128a 0x12a416681d389d6)) (q (w 0x2440988070dce 0xb0c1d984e30a02 0x1d62548074859b 0xece0af843d18f9) (w 0x3412166c2bf0599 0x20523bfc681064a 0xdb445b478192d2 0x176420d84831046))))) (q (q (q (q (w 0xc5c2a3808901d2 0xac0aa80c70ff6 0x2433883510776 0x117422d834f000e) (w 0x140c2838441059a 0xc5c4b48820862f 0x1dc218bc2cd0f02 0x140c18b85610066)) (q (w 0x117422d80070a0e 0x3d44b543178882 0x58c50a84eb01de 0x12a40ad8bd30aa2) (w 0x14043fd881f0dce 0x30c2718009019e 0xc5c22082cd08ba 0x138e2fe86de862f))) (q (q (w 0x110422e83170251 0xa7c49542cd859a 0xb340048d5d062f 0x17664c7882a859b) (w 0x9e63728279168d 0x20423b8c4d90599 0xb0c3c0c7cb04f2 0x131c280800909ca)) (q (w 0x1394166478b859a 0xb3426c881e8f33 0x1b9c21c47f18f16 0x131c28087991052) (w 0x10e63c587f1059a 0x1e2e13082650415 0x6ca3f8c5cd03d6 0x1dc444685010dca)))) (q (q (q (w 0x6ce21c87790f32 0x31823b8c71d0305 0x56c0d947998952 0x20440e487fc9153) (w 0xcc441f48b78012 0x139445488b70582 0x6cc16684c70a02 0xcc638f863c8367)) (q (w 0x1c7431e85650305 0x2dc37f86ef0ee6 0xd4171812d05ea 0x139447b828f08be) (w 0x341378007019e 0x110421c81b3053e 0xb3425680090ce2 0xc7c18c820a8367))) (q (q (w 0x10e61608840859b 0x6cc004871d9026 0x2416188128e3f 0x20aa454c1b30ee7) (w 0x6cc38f88a90ef2 0x11f40198dae8367 0x230c057845b158a 0x136433884411462)) (q (w 0x17341d2471f8366 0x1594165863c9153 0x17f446b42cb8dfe 0x22de120874a8acb) (w 0x10c469686bf0c52 0xb2a461c6630be2 0x117c148828f18b6 0x248e02a8d908597))))))))) (q (q (q (q (q (q (q (q (w 0x20f43b4494588fa 0x6cc27f483d990e 0x11046b0845c93a7 0x4bc11882aa93af) (w 0x179439b89d7061a 0x1ac41ed863517e2 0x33417986f50d6a 0x117422d82e7015e)) (q (w 0x19c423e8055007a 0x2be2728a310882 0x275e29685351a55 0x278e00482c3100d) (w 0x1b9c29381d30f01 0x244f182c31022 0x74e0d989d3015e 0x11740ad80c302c5))) (q (q (w 0x1fec40f8a3101ca 0x274c004844103a6 0x35fc41447818366 0x1e0426381d3103e) (w 0x2be4e981b3015e 0xa4416580351541 0xb2e160883483a7 0x74e22f81d308b9)) (q (w 0x13e23c0c0cf015d 0x274e02a803d05d6 0x278e220845f08ba 0x285409dc0210275) (w 0x1576010855c93eb 0x28c433889e308f9 0x2bc22087810366 0x4a43b9c773015f)))) (q (q (q (w 0x16fc4474781815e 0xdb400488130e3e 0x6cc220867108fa 0xbb40e9471f815e) (w 0x1c7c13780e7051e 0x19c423e805510c6 0x1dcc4158a310882 0x2be3c081b3015e)) (q (w 0x6ce0b985e10add 0xcc20dac1b50415 0xab415786cb062a 0x6c40db872e83a7) (w 0x164411c8057036f 0x110424188bb0552 0x24057830f0a1e 0x3344f743318ce2))) (q (q (w 0x1dce25489568e3f 0x1ffc6a4871f0dfd 0x204238fc009015e 0x201c280871f0e46) (w 0x3a400480af0a12 0x24ac1878a8d0662 0x1c7e0048671015e 0xff42c88239036d)) (q (w 0x24187862b1546 0x19c4220847d00aa 0x24ac0dbc0af1462 0xcea38fc0090e3e) (w 0xb0c38f4723841e 0x8162ad82048e3f 0x2ac23c0c0091255 0x56c0b180c3086e))))) (q (q (q (q (w 0xcc440f80e50952 0x1e040db85010a12 0x24220871f0ff6 0xcc661e81b7815e) (w 0x1c7e3688d410665 0x1e0637584290aa5 0x344c4abcac30665 0xd41ab8d511b42)) (q (w 0x1c1c149863504e2 0x11640db867105d6 0xf643a0874d0ec2 0xcfc057850d0a1e) (w 0x6dc2208331131e 0x11f40648db28663 0x11046198a3108be 0xcfe19881b70ce2))) (q (q (w 0x110433889d308f9 0x17ac32f88f08e83 0x28c24e9cbe30b92 0xcc40db833f0e82) (w 0xcc44a28a30867f 0xcfc220845d0ce2 0x163c1bb4331836e 0x1cbc365875d0c7a)) (q (w 0x11ec0e982af055a 0xd469741d38a1e 0x33c22f829107b2 0x143c0e9848301ce) (w 0x9bc00486710a1a 0xa7c0038441001a 0x74e19881b7015e 0x1bd439b83150d29)))) (q (q (q (w 0x84401a82150dfe 0x11641ec84f90522 0x264c51880e714aa 0x34137867103a6) (w 0x2bc14f80070882 0x11044c78331036e 0xb0c41240af836e 0x6de0578009101a)) (q (w 0x18f41378009125d 0x175422085d70ce2 0x26aa004c0af036e 0x182c2d240af8312) (w 0x6de29287808313 0x1b7a0e9c12317a9 0x1bac5f143158a5a 0x17ac2e4857a8663))) (q (q (w 0x13e607787a2867f 0x344a2c7c1510f79 0x19c4df46958bca 0x1cbe02786fa8d97) (w 0x1d062f6835b0af9 0x13da3c0c31d0f15 0x47a497c3ed0972 0x255a4a2c4eb09e6)) (q (w 0x3d448049578622 0xea4203838a9203 0x17f42d34993874a 0x63c1b1857c9357) (w 0xd44a149bf8b96 0x18fc325857e9287 0x13e607a84f893c7 0x283e07a80ef0f3d)))))) (q (q (q (q (q (w 0x248252ac19f055d 0x179a531c4e1099e 0x1c9c03a4937926e 0x14fa533c4370b7e) (w 0xc7c15d45db8bb6 0x5fe0bf8920863f 0x2a561b9836f1a5d 0x26aa0d6c1ad1a39)) (q (w 0xd422f49ab86da 0x297a54ec2911542 0x11740018a5f89aa 0x2a2550ca9d08be) (w 0x452f4ab1812e 0x5960b281828003 0x34720c1c37313a1 0xed24e8c309061a))) (q (q (w 0x194419f43b58612 0xaea52fc65f0662 0x6241054ac393b6 0xb3415d86590502) (w 0x10cc4684ac58d12 0x21744e9869d0852 0x157242ec33114be 0xcfa468c52d0a6a)) (q (w 0x3a40c149d382d6 0x156c0bd856e8307 0x1b6c20a8a7e94bf 0x5a43d54ac78d36) (w 0x18242d341698526 0x1da42f9831a8f57 0x2b7e111819695ab 0x15fa573c6090c4d)))) (q (q (q (w 0x17e632f85790bf2 0x2bae1b181950afd 0x1d7a585c0650b51 0x110422e85db194a) (w 0x16dc44245db8ce2 0x197c6474b0f900e 0x1f2c2db87e91637 0x2c762d7816b02e2)) (q (w 0x169259eccf11131 0x16dc3fd4b3f8c2a 0x24bc4824b439042 0xa3c09680b6925f) (w 0x1104067845d153a 0x2de1378b7304de 0x28ac26386511305 0x4b632f85eb1236))) (q (q (w 0x249254ec4371b39 0x2d2600488f70ad2 0xa4a5a5cc231049 0x61a5a9c9250ad2) (w 0x149462c4b55898e 0x1eae1bd87aa96cf 0x1a041058059167d 0x25de1ad897680b3)) (q (w 0x1bca573c42515cd 0x109430f4b3f8052 0x181c3048aae96ef 0x12142f9820a9723) (w 0x1b04328869f16ba 0x2f6618e820a97ab 0x2fc62f9821d0c41 0x30da4fbc26313ed))))) (q (q (q (q (w 0x109408f4bf38c12 0x2bb62d98aec97eb 0x56c0b08bd31289 0x1c60ab80709823) (w 0x308e64f821b0af5 0xd4a61ac19f1355 0x3dc08d4353863a 0x2fee2dd8bfa986f)) (q (w 0x221261fc0f718f1 0x275c56b49919322 0x1174000845e93af 0x14b409d40019542) (w 0x31563b08da09543 0xbfa62cc52d0401 0x6f418f4c6585a6 0x166e30a859a863f))) (q (q (w 0x150a30ac1750519 0x1a2418f4c7d8656 0x10e02183ea863f 0x49a1f5c49d1401) (w 0x3dc27c41278936 0x1d062e3874089f3 0x2c223d5c5c10f55 0x1bac3f14a0187b2)) (q (w 0x2c2633f8cf88fc7 0x2a32647c66d11e9 0x57c3cc4a8d8cfe 0xece04183b28f33) (w 0x32b219fc65f067d 0x5c44e94cad8cf2 0x2bae3338aea93a7 0x2d7254ec6eb1539)))) (q (q (q (w 0x17045f94b5d8d12 0xd0e1a1896697e7 0x2b3a3adc5330eb5 0x16d46ad49678426) (w 0x1c0e01e8702959f 0x34421c4c6a70711 0x19f438d4cbf8682 0x14de33a85368e37)) (q (w 0x299a0e9c01d03a5 0x7244eb4a678952 0x330633c8aa293af 0x354a4fec67f13f9) (w 0xd0454a4cd18682 0x6ae0d58cb48683 0x304252fc5b314bd 0x19b445d4a958952))) (q (q (w 0xac658282b09177 0x12608c67d18cd 0x197c4e940058cfe 0x6ae33e81aa93a7) (w 0xc94633c31d0ecd 0x153265ac69b0fd2 0x2f4a678c51b09d6 0x101c2d14cf582b6)) (q (w 0x33e61838d5699ef 0x56c6788bd313e9 0x192432a82ba93eb 0x2c3c086de97a7) (w 0x23c4362400b8c1a 0x23b23c0c4c7069e 0x292c13548ed8b8e 0x9ae1bd8ae70442))))))) (q (q (q (q (q (q (w 0x180a478c079074d 0x108c00d4cd999b2 0x319c3b44cfb885e 0x3416372869b1aaa) (w 0x187a553caa71209 0x8f40e148b7916e 0x34462e087ab15ce 0x344400d4d139002)) (q (w 0x17f42d54d15802a 0x8fc25c86de9a3b 0x171c461862109ee 0x1d2c3078be30bd6) (w 0x230e372869b1456 0x2082692c0cf1045 0x944b54d2f819e 0x25ae29185190ea6))) (q (q (w 0x2d7c40485b11015 0x24943c0845c9a93 0x1e0600485af0882 0x352e40385b5110d) (w 0x353e40985b51141 0x2fc42d286430d7d 0x181c18d82b50be6 0x1a2434d86e50ed2)) (q (w 0x364419589a2856b 0xff42a286cf0c56 0x12044ba805507ea 0xcae33884410a12) (w 0x176c26a84c919a1 0x19c4220848100aa 0x110428489750656 0x34bc69f845c8993)))) (q (q (q (w 0x110444984c9161e 0x2d0c6a48585007a 0xbac5a945db8012 0xad459e85db019e) (w 0x16bc14f82bf1686 0x176e0048d49163a 0x246a48b1d1a09 0x18aa35fc5db058a)) (q (w 0x14244ba8cc1186a 0x28546788b269347 0x10dc2548d1302b6 0xc3c4d18b0f0dd6) (w 0x35242d78441106e 0x12a44fa4a158012 0x201c37589f5886e 0x16dc495830f1346))) (q (q (w 0xa1435f8b3d142a 0x11046a485db058a 0x24922edc0090b5e 0x16bc2bc834f0252) (w 0x197c2f5855f0012 0x2b941fe82b08d7f 0x19c4220850912ea 0x207a158c6c50d1a)) (q (w 0x131c37582b1019e 0x1afc492845b025a 0xad464f820d0446 0x161458e8441057e) (w 0x157c2bc834f17f6 0x16bc2ed85eb0cbe 0x197c66d42b18012 0xe3431142b58bd6))))) (q (q (q (q (w 0x6242d181bf132a 0x192434f820b0c16 0xb146728295056a 0x2fec2bc834f0562) (w 0x2c742d784410abe 0x176c2f5865f0012 0x1104692845c8313 0x24aa0dfcc1b098e)) (q (w 0x131c0df85b5131e 0x6242ed84411836 0x6fe15f829f0012 0x187c6928d9b18e1) (w 0x352c37584370952 0x11d4411889b0992 0xa56004803d0b5e 0x1b3c31a8d910001))) (q (q (w 0x300402a858713ca 0x110428489750656 0x366a000c6710012 0x12a430f8c71019e) (w 0x440386eb086e 0xa542da880d1256 0xa7c15f81bf1a9e 0x158401e85af08ea)) (q (w 0x240c485db0bd6 0x1d2c307861e837f 0x1b944618a2b086e 0x4b214ac5eb0d36) (w 0x1bac21b8a9d116e 0xa546a78c291a96 0x17ac0c481bf058a 0x16bc22084570bb6)))) (q (q (q (w 0x1322096c009163a 0x6263388509160a 0x197c26386b91305 0xac62118c8c837f) (w 0x327a15ac30f1345 0xcae2af8bfb0446 0x16bc22082b50311 0xd220c4cc330012)) (q (w 0x2734415438d8706 0x161e2ee888f0bba 0x20ac42081291691 0x17d402c45db9132) (w 0xc7463b852d0f16 0x1b943b486070272 0x5b42d240598d36 0x176c303868100b2))) (q (q (w 0x161c09680090b5e 0x82c2f98a6a80b3 0x1da4639831d0f16 0x161c09685db0dca) (w 0x16602c81710c96 0x216c072836d16d9 0x242d781b9158a 0xb6c3218bd48b0f)) (q (w 0x210414986890b0e 0x11745a48569098e 0x10dc4a58129124a 0x110444c87f91056) (w 0x1bac09680090b5e 0x1643758d8300b2 0x22642d888a080b3 0xa4c2f88d968253)))))) (q (q (q (q (q (w 0x26442d885690402 0x3644492845d098e 0xc8c563829f0012 0x11f402a852d0d0a) (w 0x1b9456b85010902 0x208a2b4c6710882 0x2d222c3c8210b62 0x176e2d888391a4a)) (q (w 0x264435fc0090b0e 0x161c09484410ad2 0x221a2b4c00900b2 0x176c004485b921a) (w 0x176c05b86968bb7 0x14e409484410392 0x1642c38c330ad2 0x56c53340598012))) (q (q (w 0xaec183862a816f 0x16a42d386590bfa 0x25d4240836d01ca 0x15ca2b4c5090d12) (w 0x18c41a8845b162e 0x34a4368828b0776 0x8e465089e50c56 0x34465289ad1556)) (q (w 0x25ec5a4800d151a 0x6244448835061e 0x19c400385850882 0x205415a881e801b) (w 0x221415a88368313 0x16bc2208189001a 0x4b40e582c10012 0x2dc096400d80b2)))) (q (q (q (w 0x3600680b78dd6 0x226c443829f0991 0x161c61985b10d7e 0x62602c8009001a) (w 0x44ba858b12f5 0x11044488893110a 0x161c0c48c330012 0x2dc02c8009001a)) (q (w 0x36160812c8003 0x344e687791069 0x93c4cd8628801b 0xb6c0aa80598676) (w 0x207c3728905098e 0x1a9c006882b05a2 0x197c2b080090b5e 0x1cd2006c0010bd6))) (q (q (w 0xb6c1a7829302e6 0x4b4220878108be 0x406785eb0cbe 0x34614881e816f) (w 0x10442df400d816e 0x10dc30f885d128a 0x17ac00686eb016e 0x4b400485af0002)) (q (w 0x82a000c12d0586 0x36331874b153e 0x2de3f485b10fd9 0x5c43fc86071471) (w 0x6c1a6412d82da 0x1b020c4c021004a 0x5a2145c6510c86 0x60440c416982f6))))) (q (q (q (q (w 0x2f8215acd510526 0x257425185f9008a 0x13262af85bd06be 0x4ea2b9c42b0a9d) (w 0x189a2c5c4ed09ea 0x11423545db8c16 0x2fcc2f883ce8d2f 0xa2c34485c117aa)) (q (w 0xa2e360869d090a 0x198434d89271181 0x1cd61288b5a8d7f 0x32fa3c0c6e5111d) (w 0x9cc45f848307f6 0x25c0a543fb8c76 0x16f44ae48198a4a 0xd942c0485d8abe))) (q (q (w 0x82a45bc6610bee 0x14b408f48bf847e 0x157c0c789bc9187 0x169c36389b0921b) (w 0x22d436783070bfa 0x1a2428485690c66 0xb7c177873a8ad3 0xb8c17a873a924f)) (q (w 0xbd6138828e85c7 0x1c8e17487230525 0x252e28488b51345 0x3a4157805708fd) (w 0x941a349838cfe 0xda41b283cf0042 0x2646187894a931f 0x9bc0bd81750009)))) (q (q (q (w 0x47a002c29f000e 0x14b429a899589ea 0x1da409c8baf0f06 0x1a0434d87cf0dca) (w 0x265627689949347 0xa3455581cd0361 0x1bcc39482eb025e 0x25ec187826f007a)) (q (w 0x26c62238d76825f 0x18ac0cf89ab12e9 0xc3c2848959116a 0x26f626e89209357) (w 0x1bea4e6c2eb195d 0x56c0b14a15818a 0xf84205802082c7 0x299e0748aac9473))) (q (q (w 0x582535c00111d1 0x56c0b0c6eb09e2 0x5ec4f58a76953f 0x2f8c35e88850bc2) (w 0x1f640618a7893d7 0xa4a53cc66102d2 0x110e0bd87d90886 0x2ab64038885161e)) (q (w 0x1b141498653156d 0x16ec5fd832b02e6 0x19841758aad0bd6 0x12dc6d483fa955b) (w 0xa4c31d82730066 0xfee0bd8a770fb2 0x2ade4038885161e 0x16ec6118cf70c45)))))))) (q (q (q (q (q (q (w 0x182455b855f0bd6 0x13b427a8d2b05d6 0x16141608a6b155a 0x29ae344829f0cc2) (w 0x4ba556c73d16a1 0x9bc4f6828d0062 0x32b454680e905d6 0x20d42c2812f861e)) (q (w 0x19c454f888f14d6 0x29ac54f881e94d7 0x19dc2db83fa94d7 0x16ec6118a9c87f7) (w 0x234c435865f0abe 0xb0440182eb07f6 0x21a42c286a7053e 0x453588751036))) (q (q (w 0xfec097883087f7 0x29ac43a881b0b0a 0x197c5fd412f8002 0x29ae1378a7687f7) (w 0x29da55bc0d708d9 0x12fc0704ac585d6 0x19842f5835f0b8e 0x233c0cc829c897f)) (q (w 0x316a563c64d0c9e 0x9cc5684ae58196 0x11342344ad18526 0x321258bc66109da) (w 0x17040964b1d84de 0x17ac2dd832a9693 0x1f1c21686248657 0x1814017879a96a3)))) (q (q (q (w 0x1e6e5d98580805f 0x19725a9c31d18d9 0x5bc0b883cf089a 0x17cc10e862496b7) (w 0xc943c14baf8812 0x1a745f143258d36 0x29e432989ea9767 0xd3c3db49eb8cc2)) (q (w 0x121432985e108e2 0x30c4f582db0d82 0x221a3dbc66102d2 0x30c0c349eb99f2) (w 0x275a0c3c66108e2 0x2ebc4b24a799756 0x2ebe30686850f86 0x221a5eac5190271))) (q (q (w 0xd3c2b6855b1a0a 0x1f9433080df08e2 0x31ca5f0c8c10bc2 0x1f943a58be10c9a) (w 0x189411f8c6c97c3 0x13b435d8d2b084a 0x1f943a5860f17c2 0x2ec4519423f9756)) (q (w 0x15b42b7834f02e6 0xe9a35dc0df0ab6 0x321c2e08d1100ba 0x259420786bb110e) (w 0x406f88e9158e 0x109433089050bc2 0x1f945b0860d0f86 0x13b46958885161e))))) (q (q (q (q (w 0x2c3c11f8bab168e 0x14d4129423f910a 0x189421687bc881f 0x228235dc24f04ba) (w 0x29c2563c0e5063e 0x221c695855b089a 0x130c192876918da 0x17845d587e50cc2)) (q (w 0x90c3f84a719182 0x351c3c182d3033a 0x1f9442d87690112 0x198434d86c10d7e) (w 0x207c53c883514e2 0x34d2538c2c3110a 0xc743c5820b0be6 0x18343f2840f18da))) (q (q (w 0x29c42768d2b111e 0x34aa18ec88f1756 0x82a2f9c4ed09ea 0x1a7c057878b1976) (w 0x29c62e485eb0ca2 0x28425d8c4a71551 0xb6c64b4be18ca6 0x2fc633086c108da)) (q (w 0x32600c3cf0695 0x69c2e7400d999e 0xdec04c84188b9f 0x88418d40999a22) (w 0xb6c5688a769867 0x8fe11f881e986b 0x2f66636840f17b1 0xf6c2f08c351209)))) (q (q (q (w 0x5ec50f8c2f1656 0x14b45934c358002 0x2b144054c5b8a6a 0x14b4562813a98e3) (w 0x1a6c63881390a6a 0x316c09c4c719756 0x1a6c1378c711122 0x12dc37d4c5b9756)) (q (w 0x9cc0198b5918e3 0x1f64149863b04e2 0x16dc0bd8ad914ee 0x94c6334c738ce2) (w 0x14d462c4c778dbe 0x1d9c5a9820098b3 0x316413c825309da 0x2eac34d87ed1046))) (q (q (w 0x3236296827896a7 0x32d46368b2709da 0x234463b4c979042 0x1f0e5b0869b0f86) (w 0x173e0bd8ad90b9d 0x23461378ac51025 0x2b161758c7310a1 0x98c01b4ad982aa)) (q (w 0x34c263bc1fb18e7 0x94419c4ca5924e 0x317265acca5061a 0x2fa262eca910ec2) (w 0x351c236811b089e 0x3bc1a34cbb894e 0x129c65d846b01ea 0x113409d4cbb9a8e)))))) (q (q (q (q (q (w 0x19841928bf118da 0x32fe3e58bab0d36 0x27362c589cd18d9 0x173c4e684a7197d) (w 0x9bc4688c5b0b62 0x2b5c6368aa08b9f 0x204c3fe8bab0646 0x234461c8ad891a3)) (q (w 0x103c63345cf8b9e 0x3232207c69b18da 0x2eac207813b0b16 0x27363e588130ff6) (w 0x1e442d58a870c09 0x47c2fe83149543 0xc944118c6d0b56 0x20ac3e78bab1346))) (q (q (w 0xbc2b643158cc2 0x287c0d385ab150e 0xc343b48b530ab6 0x16dc01e8671060e) (w 0xc9606f8cba805f 0x178416d802f1841 0xbe18a88c1168e 0x2c0c3e382db13bd)) (q (w 0x351c65d819902b2 0x5543fc866101be 0x273418a8ccf005e 0x4e41518b52805f) (w 0x131c613869b0a02 0x107c3b08ca48333 0x292c15487c7061a 0x1f242fe836d08f6)))) (q (q (q (w 0x229c01e81a70b56 0x140c28083f302aa 0xc5625388f08547 0xa8c4508b910131) (w 0x10942a185470a02 0x13d40cc8aaf02aa 0x273401784c709da 0x230c56b402f853e)) (q (w 0x2663e78815175e 0x17f43e1812b0dbd 0x2d4c57681cd140e 0xcec183876918da) (w 0x23042f085b7066a 0x1984360809905b6 0x2660aa8bab0d36 0x1f4c40a840f0ab9))) (q (q (w 0x5542a1850115ae 0x2eac04c84c709da 0x2b1c23f40998ce2 0x4ae1fc83f511ae) (w 0x1d843b6892713bd 0x150c1ea84cd0256 0x229c2db86710a8a 0x4ae117815510c6)) (q (w 0x66657681cd1369 0x66445085c10bb5 0x97456587c70876 0x249c302833b049e) (w 0x229c3a187610f22 0x2d72151c22f10c6 0x15642ad88a10b82 0x151c1e983d70ada))))) (q (q (q (q (w 0x141c28182a309ba 0x4ae0aa85b70256 0x12d419d825f124d 0x5543b0876d04ba) (w 0xf4c1eb856c8547 0xa8e2db855b0546 0x22842e08b9104d5 0x141c281841b0546)) (q (w 0x150c2a38aaf0a02 0x3426384ed09ea 0x20ac13d81550256 0x229c43187f91082) (w 0x173c01788d10132 0xdda017c6710d4e 0x164411c83fd19b2 0x18ac31782ab12ea))) (q (q (w 0x253418780e9116a 0x5fa04cc5090ce2 0x4ae2ad8b2b15e2 0x1adc2cf89c70f09) (w 0x18a43138d470382 0x1704344828b0ad2 0x4ac405417f8cc2 0x93c4b3817f1a92)) (q (w 0x2a4419a833b0622 0x2c141d686a705d6 0xf5404c87fd160e 0x19c428485450836) (w 0x2b6428488ad02aa 0xafc3fd417f875a 0x19c428a426b8ffa 0x15141ea8c5d04f7)))) (w 0x14245838b05075a 0x19c404c817f04d6 0x17c02f02aa 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(2,17614035657403322253988199937570127876),(3,1491011),(4,6980034645),(5,77380661339771032286077090),(6,9445872497403442348194),(7,121509256011858),(8,17114521813),(9,1805979735667294212),(13,119860593524869),(16,119860593524871),(18,119860593524883),(19,657604719426961424),(21,123615875171906914477318165),(23,633901773084879982741592744023),(27,62871669684270893737582734),(30,67),(31,66800826099900788803485832),(33,13221855373),(44,77379960363427504127967264),(47,999917878961578119),(56,9740317738225044078596),(58,15101100201),(61,140203236565190),(62,69827377856572),(69,125909182636167),(70,68010194893611054185111712),(76,69825498636343),(80,118761685901447),(81,52292129844532700460974216),(86,262463237818372264576912883718),(87,9335097462319832473769),(88,1153045214564942040),(91,126459139350633),(93,7342691439533838475398),(95,14161494171),(108,959366236768223379),(112,1031443076219551892),(117,16912310364),(129,999917878961954963),(131,122060287959175),(133,999917878961954951),(142,9002997515050206584980),(143,981897982156111924),(147,122060220833975),(148,1144040764491153513),(149,88307949239116884403513043916533560969776002456993824),(150,127558852305022),(151,9372085527155850346583),(154,6241632277),(155,1044953874564677768),(156,1153061709118496990),(157,981897982156013608),(158,8523849825),(174,1044953325010206865),(176,139103322153120),(177,123706400751764),(178,262473513614020486333089488900),(179,572010485164728352),(180,633901772789241148365995319316),(193,463918595878346759),(194,10773348927599370608644),(195,633901773121805020832730742837),(196,124809201172684),(201,9335178535360133562461),(203,810742502202318980),(204,4058770141607484596265),(205,1026919682362613892),(206,1026919682631049348),(213,468430989786751023),(214,17614360195764928077432756408097587204),(215,15089679871965743341574),(216,10847144907794660253702),(217,1067443828376248418),(218,6863013048721104756898),(219,1139534415548506272),(223,636377653311096785368995504210),(225,819750800968704134),(226,1135026966690889852),(227,1035923583082487942),(228,140204712927415),(233,8302021209458690121872),(236,9408979023552627589310),(240,9076770979996205637767),(241,572010485164728400),(242,6510051376),(244,972894627433259077),(246,8389492795),(247,3689691126247949647876),(248,76473782561670216290795552),(252,4685941425714160394281),(255,16912982196),(256,1035947774888738918),(258,3837386693624248025165),(260,140204712902839),(261,102266259734690),(264,572022030170824763),(271,1035950524204638342),(272,1153052362061512877),(274,98967322140813),(287,42540468506032816024101089547893006388),(292,67102983767830900373586054),(297,140754602934447),(300,139103590449316),(303,4353900032388126728239),(316,9408979010358152175778),(317,4685909891720273322016),(330,77078356097894928780533922),(337,19608263128291673251203417365224636457),(338,1099008066954502340),(339,4501537032622733172755),(340,34088551759894),(344,1013430876934627488),(345,9003074083391570214949),(346,262473816140686350512724017158),(347,68726725247027),(348,2028404386586195586889184733970438),(356,1008906931979452512),(357,123156644495414),(358,105015642783906),(359,4353872999242873102374),(360,8117378109642684268596),(363,119859586490514),(369,1819512527668027438),(371,8389361723),(378,32989308690452),(384,9445746397715198877729),(386,1013430876867526816),(393,572022030170808375),(394,1044952225498579079),(395,12281348136),(397,1148522920622260386),(398,633901773084929547081069084768),(399,1040432131183337622),(400,8560329700476370092167),(402,9003002016998419087520),(405,76473561142190686250369192),(408,1139548160047980764),(411,68723436593188),(414,80273342496835),(415,1139536614974103716),(416,262474421489161483201370275844),(417,32039670540121858879045636),(418,68726725189692),(419,887298196832829572),(420,896305396087570564),(421,950348591616016516),(422,124804368744580),(425,140200551743650),(426,1459212463857246212),(427,1459221259950268420),(437,125359158239381),(440,531458844850053158),(442,1468220762757849094),(451,999917878962151559),(452,9334935305786890158132),(453,1035945575865442438),(454,1040440926202380420),(455,55528894382125),(472,9076798003793396162710),(473,123706400710796),(474,1819512527802261548),(475,125908847091925),(477,15053020595190753755202),(479,923326993851793540),(480,138553499295956),(481,4353873005292334759986),(482,932334193106534532),(484,8389304373),(485,986377388634980484),(486,4686036009552672604239),(487,119860593524899),(490,53332622811168),(494,1153061709118496958),(500,71637415128356456358346950),(501,127008694296791),(509,1139540463600836772),(511,38387453479846891496267846),(513,968383332164452484),(514,1108005919353659542),(519,9445881522746383835298),(540,139649319157814),(545,544758907138607916221928480809),(548,14757800630218742456338),(565,990910679573102740),(569,531458844581601302),(572,4353927053985890770982),(575,51682885550102),(578,1153060608667254972),(582,999917878962077846),(585,123709488226454),(600,382836208453361669),(601,52232909922324),(602,53330475032593),(603,35667148993257142550298631),(605,74357940935342691024781490),(607,1139536614303375508),(608,2028404386586195586886435954900998),(609,9999671349),(612,76473081517835373134643368),(616,16912310325),(625,1153061707239112815),(636,10134519862),(639,6510329941),(649,262470492148165809932798926893),(667,572024229798355023),(672,140203236565158),(686,981897982156128310),(689,309520677154868823049275588645),(690,8818075149170713075782),(692,574474000446755190730780319831),(697,68010268698602297288294545),(698,2474746158441767312161170423955500),(702,1062977070777794724),(705,131401304367238),(707,1035953270701236276),(709,9335047913926496157736),(711,123154966773793),(717,9408884439714383716527),(718,14026547294),(720,131404995559591),(723,1071984270166769830),(725,495452590638030889),(735,15101116585),(748,9371756706652786171986),(750,140204712976567),(751,4353710857561391407145),(755,1639370194458083372),(756,262474119626695511910847709250),(761,9335061429123894853728),(762,77380034150470326601253037),(764,626467786025566774630070681732),(765,77380550686333686760734924),(769,1648378493358686254),(770,1648386740299874350),(778,270245118056177705),(779,1144045712428351662),(782,122407539720160235898421252),(789,69826371108926),(791,69825297104947),(803,1652879341253935148),(821,67623992074276),(842,172884213794315999365151217887529065201710),(843,8117540287062857785477),(844,68008718973901035385815056),(857,4161183776),(861,633897239908253894097582301225),(863,9445881522747256512685),(865,35667149065308140458000406),(867,1071984270166614182),(869,999908529421893767),(874,752191854459822088),(875,1148544913472413864),(879,1153061708313116862),(880,125355601207437),(887,1751936540138848260),(888,53332018872340),(889,1769950938648330244),(890,1787965337157812228),(891,70126147096801536703266948),(892,1751958533056086060),(893,1823994134176776196),(894,125909182496964),(895,1842008532686258180),(896,7748447747163028619411),(897,81073589989720068),(898,3350793),(899,5704687666),(900,633902378433319108630298624204),(903,3318037),(905,3252503),(906,2028404387190916764624879892971526),(907,139104663273524),(908,3350807),(909,4058752127206894788649),(910,139646432886824),(911,906210496653208160523944181820),(912,1135006070466060309),(913,29140078297108),(914,3350821),(915,77379554463061318557016224),(917,3020234784),(918,141304223744096),(919,14942159958721828036612),(920,6161744005855139651654),(921,1769972931565568044),(922,69822142816288),(923,1783483730447679532),(924,563000534983155748),(925,1819512527466643500),(926,1842030525603495980),(927,9076653868809680478247),(928,15369609380),(930,14794766178158820032578),(931,9445881510652762488994),(932,38085074311363111413989420),(933,1139514621721690274),(935,3252549),(936,3318085),(937,1148541615004549255),(938,9408979010355669147810),(940,37782953708079374922121269),(941,1148557007630278818),(942,3318087),(944,14942340130748496445506),(945,1157564204535513140),(946,14610298737421724516418),(947,77380587633839737786450082),(948,140204712976574),(949,121501739794500),(950,32039854998555396720312336),(951,3318097),(952,14315123785353289572356),(953,1013397887156125831),(955,8043748802220791185540),(956,5704704053),(957,80273342496875),(958,114905475432480),(959,1148555359436914863),(960,1157564207488548960),(961,633901773896676362166604251298),(962,756685010740740136),(965,102266461036706),(966,4021840609817492029444),(969,1652857348336697348),(970,1026900988382969956),(971,954843394345042004),(972,123709958094993),(973,40546241087151246373718810008516706468),(974,1134987379439861884),(975,1143994578694602878),(976,963850593599782998),(977,819735405523927094),(978,1035908187637710950),(979,1008886589873487968),(980,810728206269186100),(981,15503843494),(982,69218973125734253294755900),(986,1013431976714764448),(987,42540427869410668184249657636258488361),(996,56631627399206),(998,1040457422433869993),(1000,15503909011),(1002,77380661366800326631866544),(1004,3837377668281373466665),(1005,30239925518358),(1007,77380624464302782478155950),(1009,1139538264174731440),(1011,127008023134358),(1013,9445881522749001416767),(1016,6862949995027451101320),(1017,1153045214564909201),(1019,1153052362061512813),(1024,15503990919),(1031,9335115478367811158180),(1036,8301967182756507205777),(1043,68725584339004),(1046,120960709206197),(1047,2150098844208105591415721020260358),(1054,77078356093374280413667381),(1058,1031443076219535496),(1060,125909182619784),(1062,1031448024222597253),(1064,3557163040),(1065,68726725247029),(1066,8560329705973257527462),(1067,46733271162933),(1068,2393537278867217863065048172249092),(1069,1035953273654026336),(1070,127008962683044),(1072,9445804950009323200717),(1074,123709689569415),(1080,31435797989182994966487072),(1087,68727664844845),(1093,6510329933),(1098,53332622876689),(1102,1013429776952729733),(1106,12684369982),(1108,972886384317898888),(1111,572025880072405054),(1112,531476438915391510),(1113,68726255427661),(1114,69825297276990),(1115,9335083949870810767524),(1116,1153061708313116883),(1117,572017629976780822),(1118,1013432525396541492),(1119,860289795288826018),(1120,9445881522748330311893),(1122,32040223973969267557703701),(1123,140202229817554),(1124,69827377725500),(1125,10134519894),(1126,9002984002601855647877),(1127,117112082702469),(1129,1067469668241670228),(1130,9445872512251077689564),(1131,4353927054535982620742),(1132,119309091897396),(1133,990910679573217461),(1134,633891797232867035848850964520),(1135,12950091770787864870978),(1136,977373484559269928),(1137,1148557009576755388),(1138,1013428673481703560),(1139,89618654216292),(1140,14563410004),(1141,7932847631706153353351),(1142,1139544861513105604),(1143,9003074083391570215081),(1145,1040450275608510614),(1146,572025880072536158),(1147,30240126828564),(1148,135255031472338),(1149,1044958823105200264),(1150,15369674899),(1151,9003002018649834406093),(1152,138548599619708),(1153,572025880072536126),(1154,9445881522748867313852),(1155,125908847075509),(1156,69827176415287),(1157,1148541614467235975),(1158,8560329707623531487365),(1159,69827377872958),(1160,1157564204669730870),(1161,3173137230899041058820),(1162,990910679573176468),(1163,99515802632276),(1164,1148536666665304214),(1165,1153060608197492924),(1166,1143996227424780340),(1167,69827176415294),(1168,262470492037476332793191841836),(1169,3136266277794537988117),(1170,47834460618772),(1171,222108462850094),(1172,117653515960360),(1173,3624304680),(1174,1044953874564694152),(1175,5192928284428424283132887354212540),(1176,1153060607593390268),(1177,468430992873914404),(1178,1148541614803321039),(1179,32947139744644019507281964),(1180,1013428677844189334),(1181,572022030372397118),(1182,139104194699489),(1183,9335052421375286984858),(1184,77380587521269540660576461),(1185,3136216737647807332357),(1186,9335065932723052249140),(1187,1144045712428294318),(1188,123151745204276),(1189,70126220505421030774784055),(1191,1143997327339405366),(1192,68725651185684),(1193,69827377766453),(1194,968361890882420881),(1195,572024230804684847),(1196,69822679760934),(1197,45633759518740),(1198,1044961022799683748),(1199,13540387581146570522690),(1200,274854729019115366590001463342),(1201,468429889603969032),(1202,9445881522749001547998),(1204,6510256181),(1205,9408852910117267865652),(1206,8389607521),(1207,32989040255012),(1208,2150158272584579369157601102675972),(1209,563007134804353069),(1210,572010484829143110),(1211,9335151507164830122189),(1212,531458844581601318),(1213,69822679785510),(1214,4538430527368699109414),(1215,468429892288651341),(1216,75566866777478066511241399),(1217,423386197420032007),(1218,1044953325009772615),(1219,3837377660034230853670),(1220,572010484829167686),(1221,69827377856604),(1222,42041825443638678169279933591151755396),(1223,1031444175731146949),(1224,8560329651540653170743),(1225,70126184012817578937352326),(1226,9335047913926496256052),(1227,1148555905367113890),(1228,68723033899040),(1229,114905475416096),(1230,563017029335531597),(1231,81919790981188),(1232,25994340339658275512434692),(1234,531479186016493606),(1235,4612172464368527114300),(1236,563000536661000252),(1237,70126220505421030774726706),(1238,252559716987521837668862312452),(1239,53332622876704),(1240,531476438915145747),(1241,1148553160883396798),(1242,60480052568102),(1243,9445881522749001547966),(1244,531454996156563478),(1245,4353823453049633685526),(1246,2150175606465544500002193808932908),(1247,129757741392005),(1248,68725651243059),(1249,563000534983155732),(1250,9408812373322977427551),(1252,1148553160883421371),(1253,53332153114644),(1255,936841641964216462),(1256,262463237929061735117369688068),(1257,139103590228131),(1258,1148555359436914878),(1259,9445881522746182525024),(1260,311992929939422362203222278210),(1261,113260906021007),(1262,1148518522240155798),(1263,32988100558865),(1264,554007631661555782),(1265,1112516666678870180),(1266,69826371084375),(1267,9002984003701568995476),(1268,10805035068),(1269,69521499629426508502048809),(1270,32989040254996),(1271,68725315903508),(1272,1108016365720846502),(1273,1153052362061488304),(1274,1153060607928631336),(1275,936844940499099784),(1276,68725181661204),(1277,1013428126947508360),(1278,468430991934283783),(1279,74357239914028594649227462),(1280,418872699906048006),(1281,972895730301067411),(1282,1153061709118447799),(1283,4353927054535982620710),(1284,68727664713788),(1285,69827377668156),(1286,314470321470415540720478142508),(1287,139648111247486),(1288,1031448024491663570),(1289,9445746396616225038496),(1290,14942159966418610733060),(1291,9445746397715736682656),(1292,3837377684775725506565),(1293,9445746394417134690464),(1294,9076870067985174544455),(1295,463926292795170823),(1296,8818075149170713051206),(1297,121504558719036),(1298,7342335623273948921894),(1299,69827377741886),(1300,9076843046387409870919),(1301,1153060609606852796),(1302,8523309088),(1303,9076843046387410083975),(1304,51682885672982),(1305,972894631594852533),(1306,8781690634858913120422),(1307,118211795779765),(1308,1076480171736342663),(1309,8302021240249378193558),(1310,9408852906269715513494),(1311,127008962699430),(1312,9408852906269715611798),(1313,8523849813),(1314,14832099453),(1315,468430992873930790),(1316,9335151509363249086587),(1318,1040455223477846152),(1319,9335065929974743187604),(1320,68725181661237),(1321,9076870068535266418886),(1322,752166012648308758),(1323,138550679412790),(1324,77380661402821425928437922),(1325,138553900974141),(1326,77380661402821421431185430),(1327,486445391383273513),(1328,77380587570812985120686244),(1329,2535563671855448907461402672087084),(1330,959359089606967336),(1331,4353823444802960957447),(1332,17282012711237326575327518455906025508),(1333,454896551404675113),(1334,1153060608197230779),(1335,66498890031610684440100996),(1336,77380587638366978658607266),(1337,824257697989820468),(1338,6510067760),(1339,454896551270432809),(1340,9445881522746786504800),(1341,743151119899574340),(1342,2150190453584585897409895756611588),(1343,9445881522749001416894),(1344,752191854459879465),(1345,35667370430758769427669033),(1346,9261373529272213880982),(1347,463926292258414633),(1348,130857387729111),(1349,53332018855968),(1350,47832917008403),(1351,53332421550148),(1352,69825498669088),(1353,572010485097603104),(1354,1153060607928729652),(1355,140204712845502),(1356,1153061709319692478),(1357,9445881522747390746814),(1358,139103590686896),(1359,16980386005),(1360,118479379365666524575940649),(1361,4686004471159463534630),(1362,35667149065325183895003177),(1363,77380661434362020106969276),(1364,1139529467276443853),(1365,69822679752751),(1366,33551602663459632861003820),(1367,1144034165945630846),(1368,7674777876553801015432),(1369,1108007568553975958),(1370,16912310332),(1371,9003002018649834406035),(1372,8389484636),(1373,9003002018100078592148),(1374,1153061707440578750),(1375,972895730905170070),(1376,9408965508355497582782),(1377,609128766018704253260907282575),(1378,3726634152344351481888),(1380,37480722203628425615786028),(1381,37480722203628425615786033),(1382,127008492937429),(1383,463901001410486280),(1384,207996898736437491427413622790),(1385,1148557009711120606),(1386,9408979018605227597986),(1387,1153061709319749815),(1388,3726679199886369792041),(1389,1148557008100319422),(1390,4685941425713019543593),(1391,851279296895164548),(1392,123705125666961),(1393,68725651152941),(1394,55528894382085),(1395,1153049063459512496),(1396,4353900032388126400519),(1397,1044961022799421573),(1398,486445391383175204),(1399,1134987379641188476),(1400,35667149065323536439697440),(1401,418867754385711137),(1402,1135029716073300092),(1403,860252403705200678),(1404,9445881511203122577584),(1405,486445941273698372),(1406,9076766462650871070886),(1407,968378385771675814),(1408,1139531666433941652),(1410,69826908086366),(1411,8523595835),(1412,47832447107091),(1413,74357498236005667501695111),(1414,1148544913472413846),(1415,1026943871617933408),(1416,15369773189),(1417,140203236540631),(1418,4353900032388327727111),(1419,1139531116745236676),(1420,1044943978355630216),(1421,1139538264443338916),(1422,4353895502397200211990),(1423,468396903785209861),(1424,69827377455136),(1425,1004420926618452022),(1426,108312969494662),(1427,1026940575633997924),(1428,414377900465856589),(1429,59380540940324),(1430,127008023158934),(1431,9408974512256620175567),(1432,1139536614907412668),(1433,1040450275608494216),(1434,74357461157846294518218887),(1435,972895727079120967),(1436,463926291654434857),(1437,58830852235332),(1438,1144039660952993897),(1439,1769987775509184518),(1440,623995532539951399431013286036),(1441,1026919682362122292),(1442,4949442797771027124376360593703044),(1443,1148557007965880501),(1444,15503483006),(1445,54406163419695884471517239),(1446,68725181653069),(1447,269902968788186869195566759980),(1448,633902075685373372110017118224),(1449,77380661434351022909472820),(1450,77380587539269637263237140),(1451,1148553160413692070),(1452,1819512527466668073),(1453,75566940622994009411387555),(1454,1044962122311065775),(1455,126459138875433),(1456,140204712566957),(1457,981902380337037398),(1458,2576128491365168170659189658861612),(1459,77379554463060768196919446),(1460,9408947493957323702462),(1461,972895731106373767),(1462,47834460635158),(1463,138553499295951),(1464,50583642480708),(1465,391858251249369095),(1466,38388006931716396070641746),(1467,1153052362330144975),(1468,68725987065888),(1469,633902378211985201893505482950),(1470,122408425186410819356295234),(1471,572024230267830327),(1472,1004420928631717972),(1473,4161142801),(1474,3837386691973973729321),(1475,9076798001593969074199),(1476,9297978721614351212598),(1477,8560262142083711697029),(1478,1040453574210543766),(1479,70126110225840184721735812),(1481,609136625549358428175966994566),(1482,9408911464061128679632),(1483,1044953874766020741),(1484,70126110225840185393381574),(1485,73752444949314404689027219),(1486,3837386668332997222436),(1487,7969930297429825085575),(1488,83017289097254),(1489,67103352950434537419497510),(1490,69823657410009289765077124),(1491,1153061708312076351),(1492,35665599345142918407331877),(1493,1153061709319676109),(1494,936844940499099788),(1495,77380661434338376915804322),(1496,139102516822221),(1497,1153060608197492955),(1498,1044953874765512775),(1499,311992929939422362203423604802),(1500,563003285440184388),(1501,7932955736241568268438),(1502,1468220762757849127),(1503,269901155104287026273338302525),(1504,56628540227631),(1505,4353895502396998729735),(1506,4353900032388126875727),(1507,3837386691974577709063),(1508,1148538315999994054),(1509,1148553160413692102),(1510,68727664902197),(1511,69823015346208),(1512,515044718053547161498277707908),(1513,1130507972356915350),(1514,9445881521098727366875),(1515,756685010942066728),(1516,1153061706232332450),(1517,122604070322238),(1518,9335178535360133865692),(1519,1004367593928802374),(1520,1130529415652671701),(1521,1153060609606852828),(1522,9445777926760882086064),(1523,9076798002144061571255),(1524,950348591616041092),(1525,8560329700475564785799),(1526,35667370430758769628995631),(1527,9371702662907501707304),(1528,5192923331760687297150982501605426),(1529,135255434215631),(1530,981899631423553588),(1531,9003056068993060610221),(1532,572025878663045180),(1533,1099008066954502308),(1534,572025878461734974),(1535,9076770979996407218326),(1536,65894242622850078675615876),(1537,68726725238869),(1538,454893802491289620),(1539,9445872506202488479932),(1540,1153051262550024368),(1541,68725651120160),(1542,1153045214564909216),(1543,1153045214564901024),(1544,17614360195764021198591594200123359236),(1545,68725181661252),(1546,9445804952206936891567),(1547,34088551882774),(1548,75566940623003906559590578),(1549,140204712960220),(1550,9003002018649834406021),(1551,1148555359906676919),(1552,6510067772),(1553,604186074354943536044875063464),(1554,117108055900305),(1555,6510329948),(1556,69825498636373),(1557,1153061707239112879),(1558,1139534415213011140),(1559,463926291520200745),(1560,29139809861649),(1561,633902377916810261919564226722),(1562,5192928284428423738130253239197737),(1563,972878135564599432),(1565,120960574963893),(1566,47834460618805),(1567,118759537934481),(1568,1013430876733325493),(1569,68723637919776),(1570,1153045214564942039),(1571,68723168157716),(1572,549711876332749477534313398420),(1573,1148545463832297679),(1574,7969952820925654245509),(1575,3911173669917072728105),(1576,8389115936),(1577,3557179412),(1578,314468809833471633322033012780),(1579,981901280825409620),(1580,1148544363783618662),(1581,5192928284427833937752688190480437),(1582,2576128492271419804499695160860704),(1583,140202833805520),(1584,8302034753247350358161),(1585,119989097627488584571437060),(1586,105016045502636),(1588,9408979023553500029150),(1589,1153061708313141438),(1590,140754602811582),(1591,9445872504002324045969),(1592,67294560868462422296364261772089245700),(1593,62871669679767294110212238),(1594,9076770979996205965462),(1595,7674764365205163090062),(1596,118757323341969),(1597,9002984002601856114836),(1598,436900847075975229),(1599,14462468055461750177808),(1600,74357498236005667501957255),(1601,69827377741879),(1602,4353895502396998885398),(1603,140203236311206),(1604,8302007727800557535380),(1605,9076798002144061571207),(1607,69827377872990),(1608,17613609726801645310645872814238875652),(1609,9445872513900546457788),(1610,572025878663061559),(1611,5192928284427833937772483426680884),(1612,118761216049321),(1613,139102651064525),(1614,4026925073),(1615,604186074354943536044875022504),(1616,69823015346224),(1617,5963320608758734235036160794886150),(1619,81922005327925),(1620,972891882010476677),(1621,1071984270166909094),(1622,69822679785494),(1623,12818587708),(1624,68723033915428),(1625,35667370430758767011749926),(1626,1819512527265275936),(1627,125908511531215),(1628,1062977070777794597),(1629,9003002016997144002708),(1630,563003285440069692),(1632,572008833883758630),(1633,8560329700476370673800),(1634,563017029805056045),(1635,1013431976379072695),(1636,9003024536647971258573),(1637,1035953270835454006),(1638,563000534513369133),(1639,1153060607593193645),(1640,32040297760945562395926534),(1641,572017632325853246),(1642,9076770979996205891767),(1643,8389402718),(1646,1013406682913554568),(1647,140203236565207),(1648,1153045214564942037),(1649,574474002033395896488501248134),(1651,125908511531156),(1652,138550612820022),(1653,9261373532570748764310),(1654,138546787041332),(1655,1144032512986611838),(1657,116560313360519),(1658,140752589619407),(1661,123709689569413),(1662,14315123789751604518916),(1663,53332488618001),(1664,17047142519),(1665,14362787959),(1666,1148557008704020642),(1667,123155436830816),(1668,110016824845891427021455428),(1669,68727664771117),(1670,84024698282161779601981458),(1671,1153051262348558512),(1674,77379775832995202162032773),(1675,3557064724),(1676,1022438075987951764),(1677,138549807513654),(1678,1076416942568824873),(1679,8523251546600273920150),(1680,2150158271677774314969489413120046),(1681,1071984268623061157),(1683,262460819745340580137078677510),(1685,1008926177124515936),(1686,1153060608801571021),(1689,35667370430758766541848598),(1691,9445872504003733618864),(1692,454892702778335252),(1693,55528894308372),(1694,17047535735),(1696,1648378493358686257),(1697,68725181481013),(1698,120960574849172),(1699,14765695109),(1700,126459139391593),(1701,1035951070872674400),(1702,9076870068535266394247),(1703,1144040760464621673),(1707,463904850171043881),(1708,12818587696),(1710,50583374045237),(1713,1099008066820260036),(1715,16980386012),(1717,122060287959238),(1718,123157449801782),(1719,572025875844210736),(1722,81917643251765),(1724,139650124464182),(1725,1044958823105216708),(1726,1040455223477846212),(1728,53331683287072),(1730,2150190453584401461496005454520324),(1732,46733808017428),(1733,123709488275639),(1734,25994783133581884581265412),(1735,122060220711062),(1736,3136189716049103593478),(1740,1040450275138650308),(1741,108307734503444),(1743,262474118076930293647676858374),(1744,1819524075560099884),(1745,12818284576),(1746,468400752277233669),(1747,563017029469773901),(1749,64878367359026),(1752,29140078370836)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13b458b86bf0085 0x31b40ac8b270156 0x1efc21d84a7010a 0xcec183824f04ba) (w 0xbc40482eb066a 0x1fa45d58c971756 0x1db20bfc02f02aa 0xbac548833b04ba)) (q (w 0x224c2a283d504f6 0x14240aa8809109e 0x26415f883684d7 0x5fc44c826b1042) (w 0x29e441a402f805e 0x198411f8c3518b6 0x5fe0178885100e 0x2b9c4f9869d1a55))) (q (q (w 0x93c2e0860b0d82 0xcd419c888705b6 0x346b6830f03f2 0x1f9433087b7103e) (w 0x223c4428b0f100e 0x2b9a11fc02f02fe 0xce4443824f0b82 0x207c6b6830f03f2)) (q (w 0x212c11f85f3158a 0x223c4428b0f100e 0x207a11fc02f02fe 0x1f9433087b7064a) (w 0x7e4443426b829e 0x24407b8d15106a 0x2a401f82670236 0x129c04b8085014a)))) (q (q (q (w 0x17cc21281510f7a 0x53c13584ed09ea 0x2c3c0bf888f047e 0xbe0178807110a) (w 0x2f8c329835f030d 0x106c2e3861e82ff 0x29c1148036830f 0x319416a8144806f)) (q (w 0x3dc01b826705fe 0x106c1278624814f 0x52a0a2c5450676 0x8a6206840909f2) (w 0x1984530829b08e1 0x93c12e8b50847f 0x8fc4c786110676 0x20ac3fc800d02aa))) (q (q (w 0x17ac2b086a711ba 0x2f8c34e86531836 0x512006c91b05b6 0x19c436785fd02aa) (w 0xb6c5f1868d0bd6 0x5fc00685091236 0x106c687400d8002 0xbac19d8547049e)) (q (w 0x3426385eb02aa 0xa2e2848c2684d7 0xcd412783070fa9 0x20ac08f860d0676) (w 0x51214dc2db0bd6 0x1d2c3078335174e 0xb6c2f58aaf079e 0x18343fc874a828b))))) (q (q (q (q (w 0x266c31242ff8c22 0x51417f833b049e 0x13b426385eb0536 0x3413582db09ea) (w 0x18440c38546828b 0x20ac3cd81910416 0x194432a87f9155e 0x5145158a6d120a)) (q (w 0x131c2f5866102aa 0x9ac00684f509da 0xbc00684c70516 0x5163f2840e801b) (w 0x207c19589eb18d9 0x17cc5d78835028a 0x17ac3308c1b120a 0x3440387e5005e))) (q (q (w 0x61e131820a828b 0x1ef20bfc17f005d 0x5441838229175a 0xcec6508333029e) (w 0xda44c786110d76 0x333c3a5823f0086 0x194c34e817f103e 0x1f9401785eb17c6)) (q (w 0x340a2888f100e 0x56401b404385b6 0x1aec3de840b082e 0xde428824f04ba) (w 0x1ef42168097014d 0x20d401b814f02a2 0xcac4438d4b03f2 0xde40385eb103e)))) (q (q (q (w 0x31da053c5af16ed 0x53c0a887bd085a 0x184435d809b0676 0x13d42f980370e96) (w 0x17ac33082db0086 0x223c40387e5005e 0x343a01bc00d028a 0xcec12786bb0816)) (q (w 0x352c30480a68087 0x82c2e38c6e814f 0x1ef4216809718ee 0xbac021814f02a2) (w 0xaea021c7e50bd6 0xc1c18788350592 0x1ef42168c7282ff 0x5fc19c814f02a2))) (q (q (w 0x1aec0e8819f0136 0x6540c8820b0c22 0x10c40f879b02e6 0x195427a85f3014e) (w 0x29b448d86490ca2 0x51444780371456 0x17ac00687e5100e 0x11a2006c661005e)) (q (w 0x2141d0402f894e 0xbe1af802e806f 0x204a021c0df08e1 0x26e29c800d0dca) (w 0xcec19a85131b41 0x1d8404c892b05d6 0x2a441ea854504f6 0x20343ff809b0a12)))))) (q (q (q (q (q (w 0x4c4149409b82aa 0x2b443ec40a78266 0x15120a2c17b14ee 0x19c4151417f84f6) (w 0x29bc1c183148453 0x22842538d470b82 0x150c26684c70452 0x20ac0aa85450836)) (q (w 0x1fe4453803d15b2 0x11f421f8c3a8453 0x2b64415822907ea 0x150c2638545007a) (w 0x3172114c67102aa 0x2c1411fcb0702fe 0x9ae338815507aa 0x14e400686e50451))) (q (q (w 0x8a604d803d04d6 0x35e2135cb05114d 0x137413dc761196a 0xa2e4538155007a) (w 0x20ac453815504f5 0x120a13dc03d15b2 0x228407285c1176a 0x18dc253808518f2)) (q (w 0xf4c3e3856d0546 0x106c13d841f07ae 0x2474415828b0a8e 0x3400086e5114e) (w 0x141c28486710a72 0x2b640aa82290a06 0x8a604d803d0b6e 0x8fa04ac09518ed)))) (q (q (q (w 0x26c11fc1550a12 0x1b9444c884f1126 0x26e1148539001a 0x222a13dc50902fd) (w 0x226404d828b8a12 0x8a429c800d0dca 0x241c6a385f88137 0x1bdc234422986be)) (q (w 0x8ec301429b9a8e 0x15466842a38d9e 0x150a164c47d0902 0x1bda17fc503099a) (w 0x351c01789070b8e 0xc961af8543098e 0x21443918251105d 0x30c68b891c8657))) (q (q (w 0xd7c12c84bf02e6 0xc9428486e5094e 0x14e400686610002 0x704035409b8136) (w 0xc961af8d4480d7 0x8fa04dc1550135 0x4cc579423f8516 0x130459d873a8267)) (q (w 0x8cc10783090df6 0xcec19a8a010062 0xbac13789ed051a 0x26c0e5826f1306) (w 0x150c33889b1007a 0x236c2b688208517 0xdb423e843f0c6e 0x17341d483a7069e))))) (q (q (q (q (w 0x23042f084a70112 0xdde161882a86d3 0x26c338828b06d2 0x150c26385450836) (w 0x20ac0c086ee8517 0x342446d85710f12 0x11f4074843f0c6e 0xe9c1a7836d08fe)) (q (w 0x129c04485cd0752 0x131c14586e51132 0x15142a183d50836 0x26c401e809b0d4e) (w 0xa2e04c81550ce2 0xb0441b883b0255 0x1da441c412b807a 0x6044b843699082))) (q (q (w 0x4ac595856d03ee 0xf42ad8af11596 0x7de16088368257 0x7dc09582c106d1) (w 0x214419a8233060e 0x435382ff05d6 0x1514145809b0ce2 0x24aa095c15507aa)) (q (w 0x26c09581f78396 0x8cc690412b8516 0x2a441758851066a 0x19c4582803d160e) (w 0x7dc1ea854502fe 0x554095809b0516 0x129c2e583a88257 0x106c0bfc08906be)))) (q (q (q (w 0x4ac0fbc09b0a8a 0x39c631412b82aa 0x131c16d80588517 0x306c37280599456) (w 0x20ac1b4c5eb0d36 0x102e32b8976875b 0x2fc419a864d0fd5 0x1b9447184a705b6)) (q (w 0x103e137869b0cc2 0xc34184820f0e79 0x137419a828d0776 0x10b6137885105d6) (w 0x6c32684a71689 0x29fc1e780250042 0xcd4061830718da 0x1b945d5866113da))) (q (q (w 0x11ee2e6800a88e3 0x103c27682eb08e1 0x31fa207c12b0a02 0x11c66908733083e) (w 0xb42207c155081d 0xe9c46d836d11ae 0x29fc2fe86190c9a 0xb6c19a83070dbe)) (q (w 0x198435388e31182 0x47a23fc4a70dca 0x173437282c30016 0x144c16187ce8a27) (w 0x2242e6847f09da 0x1b9409c8bab16a6 0x140404d86710d36 0x554207812b0a12))))))) (q (q (q (q (q (q (w 0xc241078470881f 0xcd41468547061a 0x9bc42882eb085a 0x103c453837702aa) (w 0x142401e809b0396 0x103e09585030a0e 0x131409286bf0415 0x2c2ae84ed089a)) (q (w 0x173456b82530fa6 0x103c34d86e51756 0x10e404d812b0a02 0x26c0958509081e) (w 0x103e20f8d808257 0x2ac2216c6e508f5 0x11dc2c94427884e 0x82441d44778c6e))) (q (q (w 0xd7c1c683a488f7 0x2434253808911fa 0x260c15c833a871b 0x332c16d826f1362) (w 0x150c2638c1b11c6 0x19c42d88585000e 0x13b42268bf08573 0x129c2168b2708ff)) (q (w 0x16c42c2869b016e 0x306a216c6e51756 0x16634d85eb00b2 0xda4665826f0859) (w 0x72c33082b90a02 0x161409585af0136 0x13b45fa817e8573 0x1a9c15c858705a2)))) (q (q (q (w 0x16c42c286c90136 0xae63728bab0256 0x3164005847f0401 0x208c3f6826f094e) (w 0x4ac2d7809b1072 0x2e3728bab0d36 0xce4127877d0c4d 0x1da409c83070a02)) (q (w 0x16bc372800b0c0e 0x15e2005c69b0256 0xe32168c3e507c2 0x2a1c6c85d02d6) (w 0x264665400b8572 0x12fa15cc5850252 0x210425382eb1aea 0x4ac15c81f70a12))) (q (q (w 0x205404c882a83ef 0x22820fbc00b03ee 0x295204cc8390132 0x5cc39b81eb0516) (w 0xa34127830d0612 0x2b94175833b066a 0x229c44c838f0112 0x16bc04d826f1356)) (q (w 0x2ada15cc6710256 0xdec2ae87a3089a 0xe9c6a383590706 0x150c20d84c70752) (w 0x142425380890a8a 0x198404c82b91082 0x1c09585af0136 0x26215cc1f70016))))) (q (q (q (q (w 0x16bc04d82b9071a 0x2660fb800b0256 0x205441589911045 0x2c09585af0132) (w 0xb0c04d400b83ee 0x2ec2005c1550016 0x101c1c580210816 0x2240bf8b17074a)) (q (w 0x2661af8661094e 0x2e00582c10135 0xaea04dc01b0695 0x4ae32c864b03b6) (w 0x7de41a81f90e59 0x2c443800d100e 0x7da15cca9f1a92 0x221c00688071a96))) (q (q (w 0x2f845ee41f78016 0xae42f581f709e2 0x180436841f78cc2 0xbac0a242b98622) (w 0x30bc50f8aed07b6 0x12fa1f0c00102f6 0xbac14980c311d2 0x22141af825902e6)) (q (w 0x201c000881f07c2 0x221c6a582bf0016 0x7de54f81f70016 0x17dc45b8adf0d89) (w 0x21941d0837d0042 0x351c48387a900f2 0x128c1af8b170cc2 0x284422786570ca6)))) (q (q (q (w 0x41415d425989e2 0x46c0a786b2820b 0x130c07288e90112 0x2c000830f195a) (w 0xf8600582cb06fb 0xf84205c2c3103d 0xf86005831d0016 0x2c396837d0815)) (q (w 0x7dc00583e10596 0x1bec1458bc28597 0xa2e18483b50e6e 0x6a165ca9f0595) (w 0x2621bec4250862 0xb2c0fb84750b96 0x7de1278ca08133 0xb2e00587810019))) (q (q (w 0x1b24005812f0131 0x21421d8cc287c3 0x54465d87bd0be6 0x17043f28661029e) (w 0x32ec04b85f28817 0x2140ac843b0152 0xce4127825d0f7a 0x198400088e90816)) (q (w 0x37c18787e50132 0x2c40382cb07c2 0x102e364812e87c3 0xafc04c800b0596) (w 0xb2e00583e1106a 0x1b94165800b0639 0x264205800b111e 0xb0c165400b8016)))))) (q (q (q (q (q (w 0xc44199400b8016 0x2e54f800a8597 0x27a2082c1c10209 0x1ae4006431d85b6) (w 0x15e4264800d8452 0xe342af866106be 0x8a600580990b7a 0xd7c2bc82590019)) (q (w 0x16f41c6855f0cc2 0x8a4142800b0132 0x3616d8a488017 0x266409830f0ff9) (w 0x60439982dd0519 0xe3c0d889ad0e52 0x25e454682ad01d2 0x3fc3f341b184de))) (q (q (w 0x147c24e848a8453 0xdfc2e285a884b3 0xf862da8592871b 0x11ea205c4d70d61) (w 0x20945e688a30a66 0x20ec2eb85d1057e 0x2092216c87d114e 0x175c2e882bf179a)) (q (w 0x2b0c0a5447b9146 0x1fcc0ad865b16ce 0x1a2c24f88f90dd6 0x55c4ef447f81fe) (w 0x11fc4b48888897f 0x1404183812710de 0xafc4128b050da2 0x174c2eb866d08f6)))) (q (q (q (w 0x174c23c447b9076 0x182452944798baa 0x1326322848a88ff 0x10b643e847b0859) (w 0x117223dcb97068d 0x17b427d451392b6 0x11ac32b844d0af2 0x348a28ac35f01c2)) (q (w 0x7ec1de84310c2e 0x167e0d08c908adb 0x153a2e2c5e11799 0x15ca2e7c51b09d2) (w 0xc40b245738a4a 0x21cc424889682cb 0xf6c2f345db911a 0xfdc31b847c8c07))) (q (q (w 0x19e45f64619978a 0x168c03481c28cab 0x13ac05846b38b4a 0x1ade0678d888163) (w 0x30c235cc4a90161 0x5c432e46bb82a2 0x145c35c465d82de 0x206c000881c8d7f)) (q (w 0x2c00087968d83 0x1ae628d86b88d9f 0x1b423a1c3790915 0x19b4441478192fa) (w 0x147424e87428f37 0xd1c3bb8d7c8e87 0x84012801b0402 0x1a2c66a47b7893a))))) (q (q (q (q (w 0x2d8c0008c568f87 0x16b632b85ac8fa7 0x32123eac68318d1 0x1f6a3f5c26f0cfa) (w 0x18fc46a47db84de 0x2c628b80b0905f 0x35aa264c63f0991 0x1a0c12c488b880e)) (q (w 0x22b63248a8484b3 0x22de1af85cb0af9 0xb3408481df1775 0x1a0c28f81d883bf) (w 0xb3604287b083b3 0x1a603d80690a81 0x11fe343837b08fd 0x263c460c4ef08d1))) (q (q (w 0x185617b86149187 0x194c3468bdb091d 0xb5418148d18c92 0x237626583ba91ab) (w 0x122a471c2550ed9 0x9a478c3490696 0x55419d895504ba 0x9a486c0f905b6)) (q (w 0x53c0ac891b93be 0x1e143d082db121a 0x20cc0008830921b 0x18d42e2857c929b) (w 0xbb4149828f02e6 0x400588688b8b 0x195c159829292b7 0x1784192802f0186)))) (q (q (q (w 0x199435886af098e 0x5c42d442b386be 0x1f84343837f02da 0xe7c0f0847a92cf) (w 0xdfc34387d10942 0x207400586c083c3 0xb3e167873288f7 0x1b061ba83430eae)) (q (w 0x5dc576821303a1 0xabc13a87328eaf 0x1b043028ae90f22 0x3632360c0090ce6) (w 0xaa41558051016a 0x19cc0d5825f159e 0x5b451a40b5834e 0x17ac1fd497182e2))) (q (q (w 0x112c330865c87f7 0x260e522854e92fb 0xc3c3d184f91a3d 0x443cf44f9860e) (w 0x237e46f85109323 0x1e8a3eac51f0fa9 0x266e183830f15fa 0x266a45dc30f1175)) (q (w 0x7c00c816f0046 0xf8c1e7499b82da 0x57c05885550aa2 0x1a524d1c6e7093e) (w 0xc2c18886af07be 0x243c34788c9191e 0xbcc42e8795025a 0x17044b380090f2e)))))))) (q (q (q (q (q (q (q (w 0x5ac00f80190046 0x1e8a34ac7ef0fae 0x7ac160824f1942 0xc3c3d149ab8112) (w 0x1f2c09682c1121e 0x7c00c80230b6e 0x8c27c49ad8b5e 0x5b400f801902de)) (q (w 0x26b448788e689f3 0x4b2473c7ed0d2a 0x1a542d788e709f2 0x232c48c46958fda) (w 0x1e844cd879f1233 0x266e00f80230032 0x8c00c89190f41 0x17044b34919803e))) (q (q (w 0x1a543fa86cf12cf 0x7c00c80230bfa 0xdfc4b846958fda 0x35042f1895e92e3) (w 0x21743ca83330d5e 0x1e5c179850f0a1a 0x1f5c0b58009144e 0x1fb427c88e70fde)) (q (w 0x7c36787f50d1e 0x1ea2473c0190046 0x7ac161824f1ade 0x1fd40b6816b0112) (w 0x64011801f0d9e 0x239606188e4935b 0x2db449287e501ca 0x1f741a783931312)))) (q (q (q (w 0x16dc3f4885d13c6 0x169447389ad0f0a 0x5c40b6816b0b82 0x8c00f89710fc2) (w 0xe4e1b687ed0032 0x1f92473c5af11cd 0x169a4d6c4a91296 0x1a243d189ad0726)) (q (w 0x8c27c88e70b4a 0x5c40b6801f0032 0xe4e3f689710fc2 0x13e623584c70d69) (w 0xe4c3cf868113e1 0x5c40b687ed0d2a 0xe4e00f80190046 0x5ec34ac5cd0f95))) (q (q (w 0xa4c31a82b30f2a 0x30c06f87a9051e 0xace00f80190046 0x24d41a084cb0fc9) (w 0x69c5ad85971612 0x236c3d1864d0ca6 0x5ec3e78669057e 0x15c42e6878502fa)) (q (w 0x1e541a783590ab6 0xf7c263832508d6 0x6401186af0d62 0x129c2d787ef003e) (w 0x19a4181829c864b 0x81c0b5816f03fa 0x64011801f0d9e 0x1e5453b86948683))))) (q (q (q (q (w 0x18d41a087a90f5a 0xbcc25382b3064a 0x5ac2d780090f2e 0x1b3c3fa83930cde) (w 0xc9600f80190046 0x18d41a08a770f51 0x22426387850d62 0x129c23a899308d6)) (q (w 0x5ac4ae879505e6 0x1fd41c9858502e2 0x64011801f0d9e 0x1a560a880268997) (w 0x7ac12782690676 0x1ea453b87cb0112 0x1fd4179816d0682 0x5ac4ae87950d9e))) (q (q (w 0x7c00c802302e2 0x1f2c16087a28683 0x64011817b04de 0x23743f247ed803e) (w 0x2a1c13b89350dfe 0x1e8c5ad8a1f02fa 0xafc32686530f0a 0x1f3c33488db0586)) (q (w 0x18d435884c70fda 0x2bec2b885e30682 0x156c265834f06b2 0x25741798795016e) (w 0x1f5c0b8816b094e 0x1fd41c985850fde 0x7c00c80230d9e 0x29443d44341864a)))) (q (q (q (w 0x242da87cb0586 0xe4c1a087dd0882 0x6401186cf0fea 0x45c4c94341803e) (w 0x16d41a787cb0112 0x161400f8009124a 0xa4a265c0c308ea 0x1e5437fc28f0fda)) (q (w 0xbcc48b895d0f52 0xd0406184cb0f2e 0xe4c0b8816b064a 0x6401186cf0fea) (w 0xafc3e74325803e 0x7e461787a30683 0x1e541a785cd0f0a 0xacc26387ad08d6))) (q (q (w 0x1e5c17984a71192 0x1fd40b585af0012 0x64011801f0d9e 0x1e8c0a283408567) (w 0x1e543c281f9143e 0x2dc35788c907be 0x115c179868f0b0a 0x8c00f86cf0fea)) (q (w 0x257417989ab0032 0x1fd40b8816d02d6 0x64011801f0d9e 0x35bc3d140b78566) (w 0xb0c160824f0f52 0x16d43e5808903d6 0xacc05b87dd0012 0x5b40b583250ff2)))))) (q (q (q (q (q (w 0x7c36787f50726 0x13e205bc0190046 0x1d12159c34f0ad6 0x2cc2248013178e) (w 0x1fbc3eb8563095e 0x23244c840b38ab6 0xacc4d385e30166 0x126c137896f0302)) (q (w 0x19bc2d882f30f2e 0x7c01180190f42 0x6060198d848167 0x30bc53b89730f92) (w 0x12443c2833306da 0x2bf407f82c1060e 0x5bc05987a30d16 0x112c3f787d702da))) (q (q (w 0x16c417987970936 0x7c01180190f42 0x2ce17986ff0186 0xf3c1bc88cb157d) (w 0x326c24d8b0109da 0x64011801f0f42 0x1a2c4f687a28567 0xc9600f80190046)) (q (w 0x6401183791319 0x14c41e74341803e 0x1a741a0848b0893 0xacc061832512fa) (w 0x1fd464d866105d6 0x126c22583930166 0x8c00c87a10f2e 0x5545e740b3803e)))) (q (q (q (w 0xc962e3895c8567 0x5c40b580b30fd2 0x7c00c80230f2e 0x1f9427883028167) (w 0x20b4161829d121a 0x2cc3e789170cd2 0x5ac0b781fd0f2e 0x6401187a1040e)) (q (w 0x16d456e40b3803e 0x2fc4d182488997 0x1e7c3ea88c70822 0x56c246836d0996) (w 0x81c24f80f90a42 0x8c00f83930f46 0x2a5c3cf44118032 0x55419a8307061e))) (q (q (w 0x7f418184110fca 0x7c00c87a3040e 0xb0c3c282db0046 0x1e840b5816f053a) (w 0x7c00c87cf016e 0x289448c41fd8046 0x2324358879f0c62 0x6433784e505e6)) (q (w 0x2692181c01f0046 0xdb40a48597060e 0x643d089190a66 0x1e8c337801f0046) (w 0x7c00c80230726 0x1a0c34d865d017e 0xc0c3fa87a1040e 0x6401183930166))))) (q (q (q (q (w 0x2cdc66040bf803e 0x5260d3830f0996 0x4540a480bf0f3d 0xe4c0d38117021e) (w 0x7c00c87a30f42 0xb0c3e540bf8046 0x2fe3e780bf021f 0x1e7a087c5b5021d)) (q (w 0xbcc25088c9118e 0x191433187f509ca 0x43c05987a1017e 0x7c00c83930f9e) (w 0x266c5d040bf8046 0x1f241b684a10922 0x1e541618785034e 0x7f431f86450cce))) (q (q (w 0x8c3d087a3017e 0x1f3c05b801f0032 0x2fe3e782bf0726 0x7342e389850b2d) (w 0x1bfc14986390fd2 0x255421d80c3051e 0xccc0a7825d004e 0x3fc33782ed066a)) (q (w 0x5b43458afd060e 0xb043c285b502de 0x43e011801f0032 0x1f5c17580cf0159) (w 0x17dc2c041158fde 0x197c0b8816b06b6 0xd0422883ce8293 0x7360a4865f06f2)))) (q (q (q (w 0x124424684510891 0x2afa0a4c149039a 0xe3c50641cd86f2 0x18bc583862b1276) (w 0x1f5c3fc85210fca 0x246428083070cde 0x1fd40a48795091a 0x3fc2508393021e)) (q (w 0x1a2c0b7816d15fa 0x8c00f80190f42 0x1f240d4811483fb 0xc8c3fc83e10c02) (w 0x19bc1e881fd06da 0x1e542ad82c10f0a 0x2cc08787f50292 0x2bf407f84a10726))) (q (q (w 0x1e840b7816d0d16 0x43e00f80230032 0x7340878405079d 0x1e8407f868b0942) (w 0x43e00f80230032 0x45634d86e51455 0x237a0a4c2ed17f1 0x1de4059416f8bfe)) (q (w 0x7c00c810f0f46 0x34442c40198046 0x2fa00fc26f0192 0x117200cc0b70032) (w 0x104c0a34023888a 0xc92059c48d0492 0x284a05bc17102d6 0x147c60740bf89de))))))) (q (q (q (q (q (q (w 0x16545de8592821f 0x5ae26f86b4828f 0x262a0b8c4e90aa1 0x13a41e741cd8bc2) (w 0x112c47c41fd89de 0x127c07c8938840f 0x1252181c3490493 0x128424843258a66)) (q (w 0x125c332846e8683 0x10462808c8e8727 0x10a224c4a309f5 0x147464540438cd2) (w 0x158e28b8c8a89f3 0x11ba2fbc3b50671 0x3ec3d0465d81ba 0x270453b46ff81e2))) (q (q (w 0x10ac21a8aae8e8b 0x7541b987028fab 0x204c6a78a7d0b2e 0x22843388863114e) (w 0x1c0e283876086e7 0x7ec10d82270fbd 0x1a5e02486968faf 0x32c23eec1230989)) (q (w 0x230455747df84de 0x112c28e8517131e 0x2dac42047e98cca 0x247447e88f70f3e) (w 0x30c24c844b02e6 0x1fb643a8ce7008a 0x27fa3f7cb0b1725 0x1ce2460c687070a)))) (q (q (q (w 0x11ba46ec4c705f2 0x237445586610936 0x12422581731056 0x126434b48dd808a) (w 0x23760248a3711ba 0x24cc45048e799de 0x126c51b834f11e6 0x226422581730336)) (q (w 0x21d43f688e7167a 0x312246ec87511ba 0x239e225851709d2 0x23cc45081291265) (w 0xd3c44c844b02e6 0x1fb424c804919de 0x2e468c490d90ea 0x2abc3cf838d0972))) (q (q (w 0x10c401d805b03ba 0x2b341cf83a5084a 0x12643438b2d06fe 0x2e6a05cc5af0252) (w 0x1bb43eb41dd8cd2 0x6763cf81dd033a 0x131c3a882e30e71 0x62c34b83551056)) (q (w 0xf6c11c819d0052 0x15c42b7859711ae 0x2abc2ad8b171156 0xe0421888a11a7a) (w 0x23ec1b6837906fe 0x173404483a50752 0x22642258173114e 0x1fb446e890d0172))))) (q (q (q (q (w 0x2e643a849910ea 0x62e10c82130675 0x18120cec55f10a9 0xfdc21042e38f26) (w 0x20aa1aac5470a86 0x62c35742bd857a 0x32c413886350e92 0x8cc0b988a7057a)) (q (w 0x22ac19a88410676 0x21d405c88830016 0x21d400588ab05e6 0xdda15ec0b91106) (w 0x22ac0b983778fbe 0x21d405c88830016 0x1e43cf42bd857a 0xe3647e8b111092))) (q (q (w 0x1f1c0af80850155 0x1b8419d824f04ba 0xe364098437071a 0x151c28383d70ed9) (w 0x97434886b519ae 0x223c26f833b0d62 0x204c43188a7071a 0xaf400588ab05e6)) (q (w 0xaf643a80b91106 0x29410d80410121 0x2abc3ea80970152 0x28a020c4ef09d2) (w 0x1e7c11281970126 0x283c08d80d701be 0x129404280410d2e 0x5440aa87c7111e)))) (q (q (q (w 0x10615e814f10ea 0x22ac0b983770871 0x220c43a80410016 0xbcc64e40418172) (w 0x1f1c051c25d0123 0x2c455881300e6 0x1ce43a84a50236 0x160c206839d0c45)) (q (w 0xc9c292814b1032 0xb540fd821d0456 0x13a414e8aaf11aa 0x77406c827f09de) (w 0x1cc3cf8a6f089e 0x1fe4507811b057e 0x19a400584a50082 0x244455407390ea))) (q (q (w 0x296409825d0016 0xbb425280410f59 0x1cc415800b1156 0x1f62054c87502b6) (w 0x226459e874503d2 0x20ac17680a90173 0x22ac40984a500e6 0x1ce43a800b02b6)) (q (w 0xdcc18386891669 0x21044a782510666 0x9b431c827104e6 0x12c05280ad02f2) (w 0x1e7c149828f13da 0x247406b8db105da 0x2c45580730186 0x204c43a8863114e)))))) (q (q (q (q (q (w 0x49c4f6884080e7 0x2262052c4a50fd2 0x247417580a51a76 0x220c43a88130186) (w 0x2e440940a580e6 0xe4c1c3898e8153 0x22ac47380a90fd2 0x2b622584a5149e)) (q (w 0x12943f481030589 0x33bc056879f050a 0x129452788ab0152 0x56c0a540a98896) (w 0x235416a81fb064e 0x104c3cf829d0182 0x49c24683870c9e 0x31ec557851d18ea))) (q (q (w 0x104054882b0cd2 0x294473844b149e 0x1cc4418cef094a 0x293c45582f310ea) (w 0x220c22584a5014a 0x2d52020c87500e6 0x1ce22f845d069e 0x35f2052c5170761)) (q (w 0xd8432e40a986fe 0x2e61798bce815b 0x225c08d80c31a75 0x40c4788b110102) (w 0x24440868b0216 0x3dc0ad84a90fea 0x2e946ae888081b3 0x16d444b889f1622)))) (q (q (q (w 0x153c26380d90b6e 0x1fd4280815b01ee 0x77621b84a91022 0x15437e8d911b35) (w 0x110423e88b106da 0x2c443ce87d11102 0x22020f4c8010cda 0x36600480d90a42)) (q (w 0x16d444b81e9113d 0x77414f80d90b6e 0x1ba457c40d99022 0x135c5a6854683bb) (w 0x1cd45be873a83d3 0xaf6079849083f7 0xb563bb83790035 0x12e420483e3023d))) (q (q (w 0xd961b28c88864f 0x1ea21b9c4e9023d 0xe3607e837781e6 0x12421c9c24b0415) (w 0x326c559852b05aa 0xce21cec1090896 0x47a206c62b0a76 0x2c450d89451426)) (q (w 0x10a4219811e8843 0x189c11583928873 0x1082115c2d30c52 0x28a423e4393893a) (w 0x2f92210c671191e 0xd6408f45838862 0x112c46080a907d6 0x32dc66483728cbb))))) (q (q (q (q (w 0x19742c38665076e 0x47a1b9c4970896 0xa9232ec6651186 0xc9c1cf46978bda) (w 0x1ec2370cacd06fe 0x131c20d843b19fe 0x1fec0bf83b70ea3 0xedc37088230b6a)) (q (w 0x2cca0bfc5af06be 0x14ac08f46e18112 0x2b3437084310812 0x12640bf85871686) (w 0x5fc1b9881e82ff 0xdce127862282ff 0x1026084868b0929 0x1b8640e80091035))) (q (q (w 0x35aa3bbc49f094a 0xc9c44547938942 0x126c27b432788f6 0x14e41e383e3064e) (w 0x92440f432788f6 0xc9e23d8407064e 0x25143a8c751103d 0x63c2c34327864e)) (q (w 0x123c245838d06fe 0x1a2c5f3418f8942 0xf023ebc4a10f5b 0x47a193c437064e) (w 0xc9c1f184e90846 0x1fa61f184fa864f 0x2dfa193c3270ea1 0x17bc1524751861e)))) (q (q (q (w 0x208c11488148fdb 0x35aa3fcc66f0ce6 0x30b440f48198a02 0xf4c1a8853f1036) (w 0xd3c414847b07b2 0xf665748bc287a7 0xe24024838d0fcd 0x158432f85eb17f6)) (q (w 0x12623d858508a2 0x106c26c88190a7d 0x16fc04483a7103e 0x5fc40d85af0942) (w 0x161c23d837f1686 0x10945d9811e90ab 0x16bc2c18629064e 0x2a2a2c1c8550bd6))) (q (q (w 0x106c21d87b102ae 0x206c42a8a9d103e 0x1f72445c47b02fe 0x18ac3198501037e) (w 0xd1c495830f0ea2 0xe343f888eb0aee 0x1f3c25080891932 0x80c34e84510bfa)) (q (w 0x16d43fd89bf049a 0x12430b82471046 0x17ac4458623078e 0x160c372882b0b5e) (w 0x215423d817f1036 0x76c0f388ea8093 0x195c229833f0f52 0x17ac4df81090812))))))))) (q (q (q (q (q (q (q (q (w 0x363a0bfc85508f6 0xb542fe88bb01ca 0x12408f84150f9e 0x16bc2f5888b0c46) (w 0x160c372882b102a 0x1fec0bf885508f6 0x11fc20b88230b6a 0x12416a811f082a)) (q (w 0x17ac44586230f9e 0x1262d7847b10aa 0xc3c3158501031d 0x92c3fd8afd102a) (w 0xe2430b85b5048e 0x192c32c86570abe 0xef44bb874106b6 0x222c31185fd0092))) (q (q (w 0x16bc2c186e51056 0x21542f5865f0ac2 0x14c408f404988f6 0x16d41c4417f8a56) (w 0x15844df83630ff6 0x208a0c7c8550bd6 0x1fec61185b50abe 0x55c19c41db8b5e)) (q (w 0x207c3b186be83cf 0xc3c1d6420388f6 0x79e0ab881503ce 0x1054249805f06ed) (w 0x1f3c16a811f074e 0x187c279849d086e 0x1d8c10184370662 0x1a7c0c785af103e)))) (q (q (q (w 0x197c2f581db0f16 0x12423d87cf10aa 0x77e14081de831f 0x1e2c3d8818f03ce) (w 0x93c0ed826504d2 0x215432f85eb0092 0x12623d87cf0b5e 0x1f3c3c5826503bd)) (q (w 0xcc42498944831f 0x79c40f41db88f6 0x1ec434f818f03b6 0x26fc134878b071a) (w 0x171c2f5847b0f9e 0x35645dd418f849e 0x165c0cf81a7102a 0x12440ed836d103e))) (q (q (w 0x11ec3fc84a10092 0x76e23d87fb01f2 0x11ec1db8cb71329 0x157c0ed882283bf) (w 0x194432c86570ab2 0x197c0c78c230c96 0x63e12785c70bd6 0x76e2f5865f03e1)) (q (w 0x79e31b8559037d 0x51c02b81af0ebd 0x1b340f385930b2a 0x151c2a1862907ee) (w 0x12423a84c7064e 0x2a7440f85c70bd6 0x19b40ef881b031e 0x11ec3e688230396))))) (q (q (q (q (w 0x2bc0da4147902a 0x1b14328869f17a6 0x17ac32f87cf028e 0x2be40a83070b8e) (w 0x19445e98a810af5 0x1cec6d2872e828f 0x111423181d703a2 0x6fc1a78173041a)) (q (w 0x205c2bc857b193e 0x131c3fd865f104a 0x6bc32b87d6835f 0x28ac26385430a02) (w 0x2bc3fd814703b6 0xc3c18888150212 0xb6c4158307058e 0x11ec19d83690672))) (q (q (w 0x1242e385eb0cbe 0x206c0c78a9d103e 0x55440f40af83be 0x34820a3c18f153a) (w 0x164c11786371652 0x188c41185fd128e 0x206420d836d06fe 0x28b44d785470a16)) (q (w 0x2a4c412881709b2 0x1284415866d0092 0x51c057836908f6 0x206c0c78a9d103e) (w 0x2be2f585c703be 0x51e23d817f0f25 0x63e22d88c508b9 0x363a0d7c0f918f1)))) (q (q (q (w 0x2045f441b586fe 0x76e06186f0837f 0x3e447941df8236 0x7c606b87a883cf) (w 0x2df2101c68315a5 0x5444128817081e 0x12744a2854c849b 0x11ec40f8763086e)) (q (w 0xcd41268926858f 0x14041638153104a 0x208c30086cd06f2 0x24fa126c47b06fe) (w 0x326c23482d50176 0x1f3c40d87170896 0x20aa05dc47b0702 0x11ec2fe824d0406))) (q (q (w 0x208402488d70a02 0x208c337836d015e 0x2c02126c47b06fe 0x206c26384990176) (w 0xb1c0a989af0a86 0x206a05dc47b06f2 0x148464d881f112a 0x11ec12680bb02fe)) (q (w 0x4241d840bb8f62 0xb52126c68b02a7 0x1a2c3e785f102a6 0xa0457e415388f6) (w 0x98c133820b0632 0x54a18cc68b0f9e 0x1fec56e88150942 0x235c2fe82031056)))))) (q (q (q (q (q (w 0x19bc1b680af1042 0x11ec1bf88230092 0x936126847a82a7 0x53c2a38a930ed9) (w 0x206c1f880ab098e 0xb541e88c9b011e 0xe4408187a9049a 0x54c31183990736)) (q (w 0x1fec56e88150632 0xe043e78825102e 0x67c05d843b013e 0x20ac2ff855b0b2e) (w 0xb1c46b85fd0406 0xdb4057882106f2 0xdfc41180490cde 0x6cc0f5409f88f6))) (q (q (w 0x173413480870c46 0x165c2fe819f013e 0x19bc1b6804911ae 0x11ec1bf88230ab6) (w 0x2ec21d80af1042 0x173453d81ea813f 0x291a055c08704d2 0xd3c2ad80ab033e)) (q (w 0x1242e680870752 0x208c1b680af1042 0x121c05d843b06fe 0x207a043c47b013e) (w 0xc6440a40ab8a42 0x98c0e38597034e 0x19bc1c0836d0092 0x11ec1bf88230ab6)))) (q (q (q (w 0x1fec05d80af1042 0x15943134153810e 0xdb405788210092 0x11ec1bf88230cde) (w 0x6ce0a980bb0876 0x5dc1e984ab1419 0x17c45958afb05aa 0x2c1c2fe86230bc2)) (q (w 0x6cc372882b07c2 0x1243e7881702a6 0x208c2ad866f06da 0x2084353847b06fe) (w 0x140405d843b015e 0x5de04387fb013e 0x6ce23d817f013d 0x28641a1815903bd))) (q (q (w 0x6cc1e88c9b1036 0xf842cb85ff0352 0x12441286e51056 0x208c2ad866f06da) (w 0x2ec057882106fe 0x11ec04f84870912 0x5dc1cd80870ff6 0x18942f8817e810f)) (q (w 0xdb402488d70bfa 0x11ec1bf88230cde 0x2ec21d80af1042 0x2ac0438153013e) (w 0x2a52024c47b013e 0x2062043c81f0ec6 0x206c02484ff0942 0x21e043847b1936))))) (q (q (q (q (w 0x1260438049028d 0x21e306852f0405 0x1b4a04fc5bb08fd 0xc9c2a840ab8546) (w 0x140c0c740af8aaa 0x28c3fd40bb8882 0xb3402480891052 0x1246418828828f)) (q (w 0x4441588150a02 0x544127869882a7 0xbcc40f83350666 0x13ea031c06312da) (w 0x31ec236811d02b6 0x18fc06b80c10236 0x291460e41778c9e 0x1a3c03181770f52))) (q (q (w 0x18e187863f0d4e 0x18c0bbc0491051 0x444158815028e 0x112c0a9848f091a) (w 0x20a2031c0f90936 0x444158049027a 0x51c47c881e828f 0x18e22580630d16)) (q (w 0x47a0a3c687091d 0x2914414415389de 0x4ae095857882ff 0x2eaa0c7c4df02ed) (w 0x92c4b241a98dca 0x6ce34d86dd0f06 0x12d20a9c4e902a5 0xe0c03541c7861e)))) (q (q (q (w 0xfd430c406b80f2 0x3ec078879683bf 0xb4c10e88be81e3 0x190c31f8b5681f7) (w 0x67436a857c843b 0x936338879a8497 0x2ac108823b0c8d 0x1a3c28689e517fa)) (q (w 0x1cc457e40ab8cee 0x123c246865b06da 0x146c0e242118212 0xe0c64042638562) (w 0x115425d42a38d12 0x199c2af8bf6858f 0xd9c2c042d38b7a 0xa7218cc667032a))) (q (q (w 0xbf6333819105fa 0x2012082c6890209 0x15e219fc8030002 0xfc21a1c665131e) (w 0x4ac45b4225844a 0x4ae1af86650b92 0x8d420084ad12c1 0x19b4199891f0da2)) (q (w 0x2f341ef86a7156a 0xda617688c90d1e 0x113c06b81230181 0xd841ac83470276) (w 0x35c06e83c486ef 0x13a4277813a8713 0x1ac434987488737 0x96c1cd880702ce))))))) (q (q (q (q (q (q (w 0x544048833504aa 0x11ac63c84c70f5e 0xbcc253880d053e 0xdda12ac00b1022) (w 0x9541b083470506 0x15a4409425594ca 0x17044008c87100e 0x2cb440286710706)) (q (w 0x2cb440287ab04aa 0xa8a1bbc0191006 0xc1c2e082bb0cb2 0xeb60e08689066a) (w 0x41409f81430989 0x196432b8a3906d6 0x169c0ce83a50ca2 0xe0c25382a3062a))) (q (q (w 0x1ac2e080790382 0x129c03c814f0236 0x1fb2035c2f3075a 0x173a09fc66506be) (w 0x4d469d414382b6 0x5ec0eb832d0e8a 0x5443df82cd0b6e 0x204042869511fa)) (q (w 0x34aa09ac2bf00da 0xefc1e58155149a 0x35c06e83890692 0x129c0a781350236) (w 0xd1c2e083a4826b 0x368c0a6419d8692 0x11bc3218b5d013a 0xdf422684b9097a)))) (q (q (q (w 0x31e41b085c10752 0x351c25380f701ba 0x46c0ad8b6f013b 0x129c35380dd1a8e) (w 0x4da0a6c0f705e6 0x2fcc01281d786b2 0x56c5a086430b82 0xa0c060811b0246)) (q (w 0x5340ce844f01ae 0x1a2407b84a70d4e 0x4d419d414d8032 0x93c07b801905e6) (w 0x11ac1f783ed045a 0x23f40cd807906b2 0x129c08d80810396 0x82c35382bf03fe))) (q (q (w 0xc7c22780c10242 0x66e00c80f70506 0x1ba426388c90081 0x190c1108cbb1682) (w 0x945f98609084a 0x53408c85c10336 0x48c090820b026a 0xa0c06082f3063e)) (q (w 0x5c00e844f01ae 0x115c0e584a70d4e 0x5e00c868901ee 0x20404e837b0749) (w 0x129c2e0891b06c2 0x1ac1798135002e 0x53200bc01901ee 0xbcc09a8017010a))))) (q (q (q (q (w 0x5e00c80f700d6 0x374040884d0a29 0xd7c2bc8227032e 0x19942af85bd10ba) (w 0x131c5f74041894e 0x17ec2368b410dd2 0x10942e086430cae 0xef41e38bf30c12)) (q (w 0x704176825514ca 0xddc02087fb100a 0x2cb415f80170582 0x129c35384570d12) (w 0x248200bc01901ee 0x1ad4020c23307ae 0x302c173833b066a 0x14402789ba80d7))) (q (q (w 0x18d44ac404f8cfe 0x1c7c1ef895e813b 0x1a3c33688c90d5e 0x100434786b1095a) (w 0x203a08cc90f144e 0x3062090c5eb0b8e 0xe1412441358cca 0x66e052889c829b)) (q (w 0x1aba0e0c2f30231 0x7fe17883330426 0x1a2403082450385 0x1862d185a70832) (w 0x1bfa109c4f10be5 0x12a467a422781fe 0x8ce32f8976845b 0xba12ac67f1361)))) (q (q (q (w 0x128c664402f8cca 0xc4e33c8312859b 0xaf218ac4510ac5 0x127405442bd88a6) (w 0xc7e4e98a708153 0x11da196c67f14cd 0x3ec115436b8c5a 0xdde2e98aac8457)) (q (w 0x11e214ac5c70529 0xf3c3db43898cde 0x5b60b681e0875b 0x77a0f0c5b30ead) (w 0x19f469941df8cf6 0xa6e332829a876f 0xf620fac1f511c5 0x7d469043cf8cfa))) (q (q (w 0x7e01e801e83eb 0xa2a0d8c67f0361 0x2ae4035428b8cf6 0x227c2d8889680d7) (w 0xf6621b81dc87a7 0x175c2ea8b4b1075 0xfbe6cd85c487c3 0x7ba1f8c34f1825)) (q (w 0x139422d86b507b6 0xfba066c2f3019a 0x32e21f7c0090b5e 0x116442987390bc2) (w 0x58a207c2ed069e 0x24945b680c301ca 0x16fc03a836d069e 0x17b4112874082c7)))))) (q (q (q (q (q (w 0x10560b98d16844b 0xafc414816301b1 0x2ae446240d98002 0x139420bc45b08ba) (w 0x1084286850f08ab 0x1a2406c868f1b4e 0x158400485af0882 0x110460940d98abe)) (q (w 0x300c2f082a488ef 0x16bc21082c90c7e 0xf342af85850012 0x1152210c6710882) (w 0x11dc1a784210a1a 0xf843478da70ac2 0x19c422083cd01b2 0x98e131854e87c3))) (q (q (w 0xd3c0008c3d1051 0x12a40ad82628843 0x1c8422e84c7044a 0x110400083e10842) (w 0x2e0a131c163086e 0x108618783e184ba 0x12a40778c790f8a 0x4400879d01aa)) (q (w 0x14941bd806088ef 0x1a5a030c4370c12 0x11dc41f447986b6 0x3640b180011022) (w 0x242d7855f15d6 0x9ac16440d984c6 0x369c255845484c7 0x19c422083cd0d1e)))) (q (q (q (w 0x1a3c6d3845484d7 0x19c422082c9879a 0x300c10c80aa88ab 0xf3422a83b9104e) (w 0x1584220867101b2 0x2efc5b840ab8b0a 0xebc26788271806 0xd2403d40d98882)) (q (w 0x2abc01280210036 0x242d780610773 0x2ac5a481630abe 0x169411e86b280c3) (w 0x294441544558c46 0x199c22a86071156 0x1842f684790c7e 0x242d784410002))) (q (q (w 0x2ac0b1855f086e 0x17643038b9480c3 0xd6c2f68225098e 0xafc3448bf30772) (w 0x242d7844100c2 0x2d240b1855f086e 0x1a845ea40618156 0x2b840e942258dd2)) (q (w 0x20ac06a8a0f02b6 0x2c44400879f14a2 0x89400088ab0882 0x1d2030c0ab00c2) (w 0x353c45580ab87e2 0x74e22080010012 0xd3c03388e51249 0x2242df80750716))))) (q (q (q (q (w 0x227a033c4750952 0x19c13588110b6a 0x1842b080010012 0x74e03081d3078e) (w 0x27e406381830199 0x60e40580cd8882 0x12a43f980a30f81 0xac1f7426b8b6a)) (q (w 0x242dc88230f0e 0x60c16180cd0ac2 0x1842b0800904d6 0x74c28c86e9000e) (w 0x1d4007854c8057 0x204421b84410952 0x4015889f0b6a 0x146437480610012))) (q (q (w 0x295c4d4400f83a6 0x1d42a6834f098e 0x20e42da87fd0952 0x1ba428c800f107e) (w 0x10dc000800903a6 0x1dac2a9400f80c2 0x15f41a78339029e 0x17bc604824f0436)) (q (w 0x1b7400c83070636 0x1ba434286a10a32 0x2042015c4370b5e 0xa7c44f85b51a36) (w 0x60e160800e819b 0x15840c182c91a9d 0x19c4220802b0956 0x4030800f019a)))) (q (q (q (w 0xc6c52c400f8012 0xac41de84fc8057 0x115c254806702b6 0x227c2da8811001e) (w 0x3e000800900c2 0x3a015c6850055 0x317c6a7406789ca 0xfcc20b899d0d1e)) (q (w 0x1bf447d80790716 0x19c22d834f00ea 0x16bc220847501b2 0x3c0308561086e) (w 0x105a007c0090952 0x159c5b840619b4e 0x242678c0301b2 0x352405583d280cf))) (q (q (w 0x3c22080010012 0x131c5ba84168157 0x98c280815b0a9e 0x19c34783cd1b4e) (w 0x161421b84410012 0x1b2425486710156 0x225c2db8810819b 0xdb45ef854c81b3)) (q (w 0x17ec30f83e907da 0x33459e86070dd2 0x19c40b184a901b2 0x16bc220800108ae) (w 0x2ac00784370012 0x265c11e85a4801f 0xaa055c6810ca2 0x10a420c40cd8a4e)))))))) (q (q (q (q (q (w 0x36ac2f4863c82c7 0xfac1ad83ac8307 0x2a62c280a9013e 0xd241a587c30f45) (w 0x2214617888683a7 0x1a4425686b08437 0x10cc2148b2684c7 0xb26000886a84d7)) (q (w 0x1bac603431b90f2 0xa840ff859e875b 0xa8613b82750c6a 0x21b2152c3670549) (w 0x20e21b3c0010016 0xd9c43d43b98d16 0xab415082a8877b 0xa8614f8007061e))) (q (q (w 0xf1e1fc83f7191d 0xf4e408800b1005 0x123460f85a113b9 0x1f5c25086530cb6) (w 0x7121f4c53301ee 0xfbe32086a108f2 0x127c439800f1101 0x146c0b843f1894a)) (q (w 0xfe639388fa82e3 0x19bc2da81a70d85 0x6be25081ae882f 0x22ac0078c291119) (w 0x11560cf8b088833 0x36e06d80d50f39 0x346c16187791051 0x1dfc60f86b288ef)))) (q (q (q (w 0xdb423e850107de 0x181c2af807b1896 0x3642da889f0d02 0x16bc20c84771022) (w 0xfbe22086710012 0x2bba145cbc10515 0x14b436e44198102 0x13402744778d42)) (q (w 0x125420487ee809f 0x11fe22886870a56 0x3820aec37f02b9 0x7143ce844d008a) (w 0xea41d284250706 0x217425388fd0832 0x21cc332847906be 0x16d444f804587de))) (q (q (w 0x121e2d780d91022 0xa04352844d0269 0x2d745f9820b038a 0x4fc2af87f50d12) (w 0xe8a09ac66508f2 0x11fc0e2835b0862 0xdfc02ecb9300ba 0x157c343809f147e)) (q (w 0x36424388810b5e 0xa0640885b5113e 0xd6c21884a1073d 0x714228822888f3) (w 0xdfc04f828108f2 0x16d444f84871102 0x36640885af01b2 0x92a140c55f08fd))))) (q (q (q (q (w 0x10c42f683a300da 0x220414081c506b6 0x4d45f9887307de 0x157c06c88110d12) (w 0x27c343805c826b 0x17609a855f147e 0x174022c0451101 0x1741bf804480bb)) (q (w 0x37c1f88c78808b 0x8b430d8cdc80bb 0x31340e288fb0826 0x44c6a384ef06c2) (w 0x10f402e85cf1202 0x22aa02ec15b07e2 0xfc421b8c5f0842 0x2044674805d0f8a))) (q (q (w 0x13a4620405d8586 0xdb45d14135889a 0x174446424b95ba 0x1c040918b4080bb) (w 0x46c20c8669089e 0xfc602e853901be 0x120c1b6837d0741 0x233c440843f089a)) (q (w 0x44c48080f906c2 0x33a433983f101ca 0x1c0a1f8c1110227 0x151c2a284ad09ba) (w 0x107417f89208843 0x32d41868421083e 0xcec17782df096a 0x53c02e885f1146)))) (q (q (q (w 0x1f14161881104ba 0x44e674811302b2 0xb0c40880d915b9 0x1a1c41f836d113e) (w 0x12e42028127091a 0x112c0088b411156 0xfc40898881105a 0x17429c866901be)) (q (w 0x3e4440405d894e 0x44e02e887307de 0x16b21f8cadd113d 0x227c479868706fe) (w 0x18ac0cf81a70bfa 0xdfc1f844219982 0x1084280848d06da 0xfbc44084a10226))) (q (q (w 0x21cc161881101b2 0x33a4455830f00ba 0x10fc4e284fe87e3 0xfbc440811703b6) (w 0x227a08bc05d10e6 0x106412e87d1159e 0x255408d87c500da 0x33a42508113022e)) (q (w 0x20441f78881111a 0xfc4161805d10e6 0x3cc2298a4080db 0x36c08d4117893e) (w 0x45c20c849f1216 0xfbc44083f100da 0x1b6089805d10e6 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(2,17614035657403322253988199937570127876),(3,1491011),(4,6980034645),(5,16980287575),(6,9335151509363248554045),(7,15100207189),(8,17114521813),(9,1805979735667294212),(11,127007888695421),(12,163),(13,119860593524869),(15,292179844312697205351096950790),(16,119860593524871),(17,50583239294995),(18,119860593524883),(19,657604719426961424),(21,9445881505702342918306),(23,125908847075538),(27,972891882010476689),(30,67),(31,66800826099900788803485832),(32,18112881600841156542584303040191668268),(33,990909030104334517),(34,9298203975272126283900),(36,16980017204),(39,47832446869511),(44,77380661434352123494801440),(46,138552760770684),(47,999917878961578119),(48,2535603288052584532427574646292558),(49,118211795648564),(51,68725584355413),(52,140203236565127),(53,309512818435974972918718758944),(54,138550613115004),(56,9740317738225044078596),(57,77380587539208613629698068),(58,15101100201),(61,140203236565190),(62,69827377856572),(67,140204712845519),(69,125909182636167),(70,68010194893611054185111712),(72,8389001233),(74,936860884424458385),(76,1144014372185038888),(77,65894242622850079749456006),(78,69827243204646),(79,127008962699471),(80,118761685901447),(81,8388943889),(82,9076811514592278274198),(83,51130847756321),(84,127008962781399),(85,631425288912419899384035377314),(86,1098997070630109317),(87,77379554490087313092378676),(88,9445872500154771898583),(89,549710667369788644338594611334),(90,141574580437445222013921477573180754567172),(91,15369674915),(92,69827377422368),(93,2150183035314890562401150941380684),(95,9445746394417000456352),(102,9445881507351610359970),(108,138549740404841),(112,1031443076219551892),(117,16912310364),(120,954863736451006548),(125,105016045478050),(129,999917878961954963),(130,1040435979809603719),(131,122060287959175),(133,999917878961954951),(135,1153061707440644256),(138,140204712960188),(139,140202833797267),(140,38388006936220543708807228),(142,9002997515050206584980),(143,981897982156111924),(144,139103590695076),(147,122060220833975),(148,1144040764491153513),(149,71335072925420066799165590),(150,127558852305022),(151,9372085527155850346583),(153,51130982113313),(154,123709756711093),(155,1044953874564677768),(156,1153061709118496990),(157,981897982156013608),(158,8523849825),(159,127008962683053),(161,1013430327178862800),(162,257522056647699677509469937670),(163,8523395679932775022742),(164,572025878663045173),(166,127008694264015),(169,8302030245798761365556),(174,1044962121573073041),(176,139103322153120),(177,8781663611061588770958),(178,262473513614020486333089488917),(179,572010485164728352),(180,633901772789241148365995319316),(181,68726725287996),(182,8560329699926749085863),(183,21103746043025966528323443807335579714),(184,9445746396066469290144),(187,12080611380),(191,1135028614212870196),(192,17614360203194986091019809019274780693),(193,20273120512623192439384296576933969970),(194,10773348927599370608644),(195,837766849014022289),(196,124809201172684),(197,7315234848),(199,98962556821556),(201,9335178535360133562461),(203,810742502202318980),(204,4058770141607484596265),(205,609134509375722246812889915525),(206,69823435805848090476331140),(212,140204712829133),(213,468430989786751023),(214,17614360195764928077432756408097587204),(215,14429618321),(216,17614340000019892293831591029203386408),(217,633902378470275654318923940002),(218,127008492937366),(219,1139534415548506272),(223,116009349562505),(224,4686036002956609339454),(225,819750800968704134),(226,1135026966690889852),(227,572010482681323537),(228,140204712927415),(230,130300651741276),(233,65289927088805083517845558),(235,1044953875101622408),(236,1148557008301646014),(238,9408884439714115485872),(239,468430991934496847),(240,463926289976598566),(241,572010485164728400),(242,6510051376),(243,127008090284242),(244,563003285440143392),(246,8389492795),(247,3689691126247949647876),(248,7859123705255805616180),(250,262470492148165809932799000625),(251,97315302375479),(252,4685941425714160394281),(253,21103644608692608973194864931964788768),(254,1013431426489106595),(255,68727664525357),(256,1035947774888738918),(257,1148557009174118615),(258,3837386693624248025165),(259,135255031472341),(260,140204712902839),(261,102266259734690),(264,40878264100173257507301720087975493735),(265,1139532216055480416),(269,69521647351997886754103337),(270,140204176105638),(271,1035950524204638342),(272,1153052362061512877),(274,140203236532443),(275,100615448461398),(276,127008023134391),(277,9445777915214869012642),(278,17181712591),(281,1139538264443338957),(287,4685950429614880342057),(292,15101255878),(293,36890458415858408358765173393735360550),(294,17047404663),(297,140754602934447),(298,51682885427219),(300,1148541614467727558),(303,4353900032388126728239),(305,68725852823612),(309,1026944424730042468),(316,9408979010358152175778),(317,572010484829118496),(320,70126220964855271566917800),(325,17614360247760827874246398087079804932),(330,9408979014205906002082),(333,574473397349129672136303476904),(336,314474553264258560181363982340),(337,1044962122311065735),(338,9003074084491283243141),(339,4501537032622733172755),(340,34088551759894),(344,1013430876934627488),(345,69825498415159),(346,262473816140686350512724017158),(347,68726725247027),(348,572024230805037103),(350,1108004270018969747),(355,74357940935342691024519315),(356,1139536064278200407),(357,69823015288879),(358,1099002018432434381),(359,7971279160124527977307675252064294),(360,9003056068993060839629),(361,127008962420909),(362,981902929958592674),(363,119859586490514),(369,311994440469399473598249353220),(371,8389361723),(378,32989308690452),(382,9335083925129450070164),(383,53332421566496),(384,9445746397715198877729),(385,8302003196159423725700),(386,1013430876867526816),(393,69825297080375),(394,9076811514592278274183),(395,12281348136),(396,8707894651364148945029),(397,1139536064413335652),(398,12684894270),(399,9445872514449094074537),(400,8560329700476370092167),(402,9408947481311798935702),(403,121510062096436),(405,262463237818372261827529834502),(406,391843407506776071),(408,1139548160047980764),(411,68723436593188),(414,80273342496835),(415,1139528367697362984),(416,1108003719927611542),(417,71335183677961896652873934),(418,68726725189692),(419,887298196832829572),(420,896305396087570564),(421,950348591616016516),(422,124804368744580),(425,140200551743650),(426,12396648917279309037584),(427,1459221259950268420),(434,8449622214436684669076),(435,139103656788055),(436,4686036000755170132021),(437,4058752127208572772435),(440,531458844850053158),(441,1071986469257216049),(442,1468220762757849094),(443,4095636594410358423596),(446,14631444613),(451,999917878962151559),(452,58830784634918),(453,1035945575865442438),(454,968372886065676340),(455,55528894382125),(457,77380587521265689953566772),(461,8302030245798761267240),(462,76473634861605291707261090),(470,1139540463198052540),(472,9076798003793396162710),(473,123706400710796),(474,1819512527802261548),(475,4058752127205888016406),(476,1112515566226948150),(477,15053020595190753755202),(478,139103657705574),(479,923326993851793540),(480,138553499295956),(481,4353873005292334759986),(482,932334193106534532),(483,69827377635407),(484,8389304373),(485,986377388634980484),(486,4686036009552672604239),(487,3837386691972967055367),(489,756672912958324776),(490,53332622811168),(492,1148545463832289456),(494,1153061709118496958),(496,4161085457),(500,140202162446504),(501,127008694296791),(503,138546787311701),(508,633895426113660074291860078728),(509,139103724937380),(511,38387453479846891496267846),(513,968383332164452484),(514,1108005919353659542),(516,999917328870719671),(517,563017030140862524),(518,4685968444013792444464),(519,70126146709430938404036629),(520,122604070346862),(522,11073396756),(523,463909248217456662),(531,932341890627543176),(534,7181353014),(540,1013429776953016372),(545,544758907138607916221928480809),(548,9298154428528594690252),(554,91815059841043),(565,990910679573102740),(568,144295842289544234804933075910179972022312),(569,531458844581601302),(571,1153061708849963198),(573,139102583685172),(578,1153060608667254972),(582,999917878962077846),(585,123709488226454),(600,382836208453361669),(601,52232909922324),(603,35667148993257142550298631),(607,53330340814865),(608,2028404386586195586886435954900998),(609,9999671349),(612,1103503968993730758),(613,572013782222954537),(616,16912310325),(625,1153061707239112815),(636,74357239914028594649227399),(639,6510329941),(649,414377898989232148),(667,572024229798355023),(672,140203236565158),(686,981897982156128310),(694,9371990951015598104741),(697,8302025743848468381841),(698,2474746158441767312161170423955500),(702,1062977070777794724),(707,1035953270701236276),(709,9335047913926496157736),(711,123154966773793),(717,9408884439714383716527),(718,14026547294),(719,2150098843603716459575852614696964),(723,1071984270166769830),(725,495452590638030889),(735,15101116585),(743,8302021240249244057760),(748,9371756706652786171986),(749,9297771570875368996948),(750,140204712976567),(751,4353710857561391407145),(755,1639370194458083372),(762,77380034150470326601253037),(763,14905446623357610328096),(764,626467786025566774630070681732),(765,77380550686333686760734924),(769,1639370194458026028),(770,1648386740299874350),(778,562979093835259945),(782,122407539720160235898421252),(791,69825297104947),(810,38387453524891685272084527),(814,4645228938148338070026940874915892),(821,67623992074276),(859,5704810549),(860,140754468741339),(861,3557105681),(864,772460822341068900767429617575910729520143640027543683076),(865,35667149065308140458000406),(867,1071984270166614182),(869,999908529421893767),(871,1139490979067232343),(875,1148544913472413864),(879,1153061708313116862),(880,963886880570277940),(887,1751936540138848260),(889,1769950938648330244),(890,1787965337157812228),(891,70126147096801536703266948),(892,1751958533056086060),(893,1823994134176776196),(896,7748447747163028619411),(898,3350793),(899,5704687666),(900,633902378433319108630298624204),(903,3318037),(905,3252503),(906,2028404387190916764624879892971526),(908,3350807),(909,4058752127206894788649),(910,139646432886824),(913,29140078297108),(914,3350821),(917,3020234784),(918,141304223744096),(921,1769972931565568044),(922,69822142816288),(923,1783483730447679532),(924,563000534983155748),(925,1819512527466643500),(926,1842030525603495980),(927,9076653868809680478247),(928,15369609380),(929,1108009217821393103),(930,4612140932571314167849),(931,9445881510652762488994),(932,38085074311363111413989420),(933,1139514621721690274),(935,3252549),(936,69827176546359),(937,1148541615004549255),(938,9408979010355669147810),(940,37782953708079374922121269),(941,1148557007630278818),(942,3318087),(944,14942340130748496445506),(946,14610298737421724516418),(947,77380587633839737786450082),(948,140204712976574),(951,3318097),(952,14315123785353289572356),(953,1013397887156125831),(955,1013429225250422836),(956,5704704053),(957,80273342496875),(958,114905475432480),(960,38387748699819012279222310),(962,756685010740740136),(966,4021840609817492029444),(970,1026900988382969956),(971,954843394345042004),(972,123709958094993),(974,1134987379439861884),(975,1143994578694602878),(976,963850593599782998),(977,819735405523927094),(978,1035908187637710950),(979,1008886589873487968),(980,810728206269186100),(981,15503843494),(982,999917878962176183),(986,1013431976714764448),(996,56631627399206),(1000,15503909011),(1001,9335034403677772824780),(1002,9371959419221404950654),(1004,3837377668281373466665),(1005,30240126844950),(1007,68723168157732),(1009,1139538264174731440),(1011,127008023134358),(1012,1135030266232520913),(1013,463901001746030614),(1019,1153052362061512813),(1024,15503990919),(1036,118761685827679),(1047,1153060609405583580),(1054,77078356093374280413667381),(1058,1031443076219535496),(1060,125909182619784),(1064,3557163040),(1065,68726725247029),(1067,46733271162933),(1068,2393537278867217863065048172249092),(1069,1035953273654026336),(1072,9445804950009323200717),(1074,123709689569415),(1080,31435797989182994966487072),(1087,68727664844845),(1106,12684369982),(1108,972886384317898888),(1110,1130522268155822230),(1111,572025880072405054),(1113,68726255427661),(1114,69825297276990),(1116,1153061708313116883),(1118,1013432525396541492),(1119,860289795288826018),(1123,140202229817554),(1124,69827377725500),(1125,10134519894),(1126,9002984002601855647877),(1128,9261238420729274294334),(1129,1067469668241670228),(1131,4353927054535982620742),(1132,119309091897396),(1133,990910679573217461),(1135,262472306053458114634320543810),(1136,977373484559269928),(1140,14563410004),(1142,1139544861513105604),(1143,9003074083391570215081),(1146,572025880072536158),(1147,30240126828564),(1148,135255031472338),(1149,1044958823105200264),(1150,15369674899),(1151,9003002018649834406093),(1153,572025880072536126),(1154,9445881522748867313852),(1155,125908847075509),(1156,69827176415287),(1159,69827377872958),(1160,1157564204669730870),(1161,3173137230899041058820),(1162,990910679573176468),(1166,1143996227424780340),(1167,69827176415294),(1168,262470492037476332793191841836),(1169,3136266277794537988117),(1171,222108462850094),(1172,117653515960360),(1173,3624304680),(1174,1044953874564694152),(1175,5192928284428424283132887354212540),(1176,1153060607593390268),(1177,468430992873914404),(1179,32947139744644019507281964),(1181,572022030372397118),(1182,139104194699489),(1184,77380587521269540660576461),(1185,3136216737647807332357),(1188,123151745204276),(1189,70126220505421030774784055),(1190,1139528367697477686),(1192,68725651185684),(1193,69827377766453),(1194,968361890882420881),(1195,572024230804684847),(1196,69822679760934),(1197,139103254085719),(1200,274854729019115366590001463342),(1201,468429889603969032),(1202,9445881522749001547998),(1203,15503482966),(1204,6510256181),(1205,9408852910117267865652),(1207,32989040255012),(1210,572010484829143110),(1212,531458844581601318),(1213,69822679785510),(1215,468429892288651341),(1216,75566866777478066511241399),(1217,68010268680583497577914493),(1219,3837377660034230853670),(1220,572010484829167686),(1221,69827377856604),(1225,70126184012817578937352326),(1227,1148555905367113890),(1228,68723033899040),(1230,563017029335531597),(1231,81919790981188),(1232,25994340339658275512434692),(1236,563000536661000252),(1239,53332622876704),(1241,1148553160883396798),(1242,60480052568102),(1243,9445881522749001547966),(1244,531454996156563478),(1246,2150175606465544500002193808932908),(1249,563000534983155732),(1252,1148553160883421371),(1253,53332153114644),(1255,936841641964216462),(1256,262463237929061735117369688068),(1258,1148555359436914878),(1259,9445881522746182525024),(1260,311992929939422362203222278210),(1261,113260906021007),(1264,554007631661555782),(1267,9002984003701568995476),(1270,32989040254996),(1271,68725315903508),(1272,1108016365720846502),(1273,1153052362061488304),(1274,1153060607928631336),(1275,936844940499099784),(1277,1013428126947508360),(1278,468430991934283783),(1281,972895730301067411),(1282,1153061709118447799),(1283,4353927054535982620710),(1284,68727664713788),(1285,69827377668156),(1287,139648111247486),(1288,1031448024491663570),(1290,14942159966418610733060),(1291,9445746397715736682656),(1292,3837377684775725506565),(1294,9076870067985174544455),(1295,463926292795170823),(1296,8818075149170713051206),(1297,121504558719036),(1299,69827377741886),(1301,1153060609606852796),(1303,9076843046387410083975),(1304,51682885672982),(1305,972894631594852533),(1307,118211795779765),(1308,1076480171736342663),(1309,8302021240249378193558),(1310,9408852906269715513494),(1311,127008962699430),(1312,9408852906269715611798),(1313,8523849813),(1314,14832099453),(1318,1040455223477846152),(1323,138550679412790),(1324,77380661402821425928437922),(1325,138553900974141),(1326,77380661402821421431185430),(1327,486445391383273513),(1329,2535563671855448907461402672087084),(1330,959359089606967336),(1332,17282012711237326575327518455906025508),(1333,454896551404675113),(1334,1153060608197230779),(1337,824257697989820468),(1338,6510067760),(1339,454896551270432809),(1342,2150190453584585897409895756611588),(1345,35667370430758769427669033),(1347,463926292258414633),(1348,130857387729111),(1349,53332018855968),(1350,47832917008403),(1351,53332421550148),(1352,69825498669088),(1355,140204712845502),(1356,1153061709319692478),(1357,9445881522747390746814),(1358,139103590686896),(1359,16980386005),(1360,118479379365666524575940649),(1361,4686004471159463534630),(1362,35667149065325183895003177),(1363,77380661434362020106969276),(1364,1139529467276443853),(1365,69822679752751),(1367,1144034165945630846),(1373,9003002018100078592148),(1374,1153061707440578750),(1375,972895730905170070),(1376,9408965508355497582782),(1380,37480722203628425615786028),(1383,463901001410486280),(1386,9408979018605227597986),(1387,1153061709319749815),(1389,1148557008100319422),(1390,4685941425713019543593),(1392,123705125666961),(1393,68725651152941),(1394,55528894382085),(1396,4353900032388126400519),(1402,1135029716073300092),(1403,860252403705200678),(1407,968378385771675814),(1408,1139531666433941652),(1411,8523595835),(1412,47832447107091),(1414,1148544913472413846),(1416,15369773189),(1417,140203236540631),(1418,4353900032388327727111),(1420,1044943978355630216),(1421,1139538264443338916),(1422,4353895502397200211990),(1423,468396903785209861),(1424,69827377455136),(1425,1004420926618452022),(1426,108312969494662),(1427,1026940575633997924),(1429,59380540940324),(1430,127008023158934),(1431,9408974512256620175567),(1432,1139536614907412668),(1436,463926291654434857),(1439,1769987775509184518),(1440,623995532539951399431013286036),(1441,1026919682362122292),(1443,1148557007965880501),(1447,269902968788186869195566759980),(1452,1819512527466668073),(1455,126459138875433),(1456,140204712566957),(1457,981902380337037398),(1458,2576128491365168170659189658861612),(1460,9408947493957323702462),(1461,972895731106373767),(1465,391858251249369095),(1468,68725987065888),(1469,633902378211985201893505482950),(1470,122408425186410819356295234),(1471,572024230267830327),(1472,1004420928631717972),(1474,3837386691973973729321),(1475,9076798001593969074199),(1476,9297978721614351212598),(1477,8560262142083711697029),(1478,1040453574210543766),(1479,70126110225840184721735812),(1481,609136625549358428175966994566),(1483,1044953874766020741),(1484,70126110225840185393381574),(1486,3837386668332997222436),(1487,7969930297429825085575),(1490,69823657410009289765077124),(1492,35665599345142918407331877),(1496,139102516822221),(1499,311992929939422362203423604802),(1500,563003285440184388),(1504,56628540227631),(1508,1148538315999994054),(1509,1148553160413692102),(1510,68727664902197),(1511,69823015346208),(1512,515044718053547161498277707908),(1515,756685010942066728),(1516,1153061706232332450),(1518,9335178535360133865692),(1519,1004367593928802374),(1521,1153060609606852828),(1525,8560329700475564785799),(1529,135255434215631),(1534,572025878461734974),(1535,9076770979996407218326),(1536,65894242622850078675615876),(1538,454893802491289620),(1541,68725651120160),(1542,1153045214564909216),(1543,1153045214564901024),(1544,17614360195764021198591594200123359236),(1546,9445804952206936891567),(1547,34088551882774),(1549,140204712960220),(1551,1148555359906676919),(1552,6510067772),(1554,117108055900305),(1555,6510329948),(1557,1153061707239112879),(1560,29139809861649),(1561,633902377916810261919564226722),(1563,972878135564599432),(1567,118759537934481),(1569,68723637919776),(1570,1153045214564942039),(1571,68723168157716),(1573,1148545463832297679),(1575,3911173669917072728105),(1576,8389115936),(1577,3557179412),(1578,314468809833471633322033012780),(1579,981901280825409620),(1583,140202833805520),(1584,8302034753247350358161),(1589,1153061708313141438),(1592,67294560868462422296364261772089245700),(1594,9076770979996205965462),(1596,118757323341969),(1597,9002984002601856114836),(1598,436900847075975229),(1601,69827377741879),(1603,140203236311206),(1607,69827377872990),(1609,9445872513900546457788),(1610,572025878663061559),(1613,139102651064525),(1616,69823015346224),(1617,5963320608758734235036160794886150),(1619,81922005327925),(1620,972891882010476677),(1621,1071984270166909094),(1622,69822679785494),(1623,12818587708),(1624,68723033915428),(1625,35667370430758767011749926),(1626,1819512527265275936),(1629,9003002016997144002708),(1630,563003285440069692),(1632,572008833883758630),(1634,563017029805056045),(1635,1013431976379072695),(1637,1035953270835454006),(1638,563000534513369133),(1641,572017632325853246),(1643,8389402718),(1647,140203236565207),(1648,1153045214564942037),(1649,574474002033395896488501248134),(1653,9261373532570748764310),(1654,138546787041332),(1657,116560313360519),(1661,123709689569413),(1662,14315123789751604518916),(1664,17047142519),(1665,14362787959),(1666,1148557008704020642),(1667,123155436830816),(1669,68727664771117),(1670,84024698282161779601981458),(1675,3557064724),(1678,1076416942568824873),(1683,262460819745340580137078677510),(1685,1008926177124515936),(1686,1153060608801571021),(1691,9445872504003733618864),(1692,454892702778335252),(1693,55528894308372),(1694,17047535735),(1697,68725181481013),(1699,14765695109),(1700,126459139391593),(1702,9076870068535266394247),(1707,463904850171043881),(1713,1099008066820260036),(1715,16980386012),(1725,1044958823105216708),(1733,123709488275639),(1740,1040450275138650308),(1743,262474118076930293647676858374),(1744,1819524075560099884),(1747,563017029469773901),(1752,29140078370836)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bc02680c703dd 0xdb42598a8f0d86 0x276433781a7159e 0x7ec44f848d19da) (w 0x26bc2e380450a02 0xbbc250841f083a 0x97419d854705be 0x56444687c509b2)) (q (w 0x228c2b0815b01f2 0xfbc440828510be 0x21cc036814f1022 0x11616180d900ba) (w 0xdfc6768b39113d 0x1404250848d06da 0xfbc44080f9135e 0x1b44088285029e))) (q (q (w 0x225c161805d10e6 0x56c4464045808a 0x102022c06d008a 0xcd4605854707ee) (w 0x335c19d86b504c6 0x209417382f302aa 0x63c0248829102e 0x17621b8c5e8083)) (q (w 0x174020c041103d 0x1f24410406d91b2 0xea41d085c706da 0x2fc4b580ae80df) (w 0x1ba467040c78dd2 0x36e29986d881b3 0x61a089c6770799 0x10c45c5418784ce)))) (q (q (q (w 0x6fc1c082d50f52 0x123c24683b108a6 0x342c5a7418f8f9e 0xe1428e8cc683b7) (w 0x2e9432282a483df 0x14842f680ff0f5a 0x2940f7811f0f9e 0x207c34480ff093e)) (q (w 0x1ec42638c6083df 0x56c17980a31192 0x129441580491052 0x4143d441fb9036) (w 0xc1c06e80d70cb6 0x146c51383650cba 0x7ec28088bd0a4a 0x129402488291056))) (q (q (w 0x7bc40e800f1036 0x28c3d84105903e 0x12400b882883df 0x3fc2908b8c83f7) (w 0x2d0c3bb81fb0dc2 0x4160e5881f020a 0x206c34782f30815 0x5de0bb81051056)) (q (w 0x14240fdccd71051 0x99e031881d08f6 0x416415810502ee 0x41608282c10ff5) (w 0x1b820bbc1cb062d 0x20a43fd85b7002e 0x1b8a0bbc17708f6 0xa96329843f17be))))) (q (q (q (q (w 0x8943748861023d 0x265c4c043658c0e 0x157c332813f0416 0x369a09fc5bd0b36) (w 0x141c37180bb0d1a 0x110426b847d0a02 0x207c152813f1036 0x181c03d836506da)) (q (w 0x20943e785bd1896 0x207433881050d12 0x20842af847b1052 0x195c11440bb82ee) (w 0xc8c05d81051626 0x1d40cb40bb820a 0x1d041ad8b110ada 0x17340c740758b8e))) (q (q (w 0x20ac29984a107d2 0x29f2082c68b01ee 0xb9c22e855b054e 0x20843fd806f1a16) (w 0xe4434784d70052 0x1ea41cb85c70b9a 0x42c0c781bf1052 0x205c41287cf0092)) (q (w 0x1a2c05d88230cde 0x40c07b848d020a 0x115c37087ad087e 0x115c370881f0942) (w 0x1bac0bf854e80df 0x2940ad80af0872 0x1a2c07b806f093e 0x1be22b86e1020a)))) (q (q (q (w 0x140429084ff103d 0x1be22b86e100de 0xa7c03785b51255 0x732037c0bb1046) (w 0x1fec508812b098e 0x2ec41185b50b0e 0x416031847b1052 0x156c503873f0c79)) (q (w 0x20845228a108257 0x2074082836b0256 0x19bc368830711ea 0x20a434780bb1046) (w 0x1bc40d806308f6 0x56c2518982820b 0x11ec4148bfd0a02 0x2082095c063103a))) (q (q (w 0x139c5088b6510fe 0xbcc46484c709a6 0x20a43478817104a 0x4ac366806308f6) (w 0x41430085ff086e 0x2ec037881b1046 0x4fe2848cd6820b 0x5de03782671035)) (q (w 0x41431f84a511fd 0x207c17988c9098e 0x18c23d882902ee 0x1ed2082c06f1036) (w 0x12940ad8105117a 0x207c17988c9098e 0x18c23d882902ee 0x18e07b806f1036)))))) (q (q (q (q (q (w 0x18c415806f00d9 0xbcc035854680c7 0x8d42cc406b89be 0xc9c1d041058462) (w 0x7ba0bbcd4706c2 0x1ea4232877302be 0x1fec0bb83a114e6 0x1f3c1b685bf037e)) (q (w 0x112c23d8829089e 0x18c2268439094a 0x20aa0bbc06f1036 0x57c18380c70256) (w 0x28c0cf87b10576 0x6fc42488210f92 0x113c32d864d0f9e 0xc5c0bb844d0872))) (q (q (w 0x20a405d8823094a 0x206c031844b08f6 0x1b441540bb80de 0x131c17988c900db) (w 0x20a405d8a731a8e 0x206c031844b08f6 0x11ec0fd40bb80de 0x1bc40d80630896)) (q (w 0x1b20bbc0bb103e 0x112c40e81770a12 0x207c037881b00c6 0xf5c35640638176) (w 0x307a036c4db0a7e 0x2e1c2cb406f932e 0x18ec21f8637055e 0x5de18686f88177)))) (q (q (q (w 0x1aa0bfc5ed0c45 0x1d3c1ab418f82aa 0x10425280c6839b 0x147c24f80ae818f) (w 0x31c40d800f103a 0x1040ad80410dd2 0x31e0ad8040815f 0x20ac0318bcf1029)) (q (w 0x46a0f7c2f3015e 0x47c0a0808f03e2 0x12940a985cf0a9e 0x23e04b80930082) (w 0x273c0478a0b1035 0x1ec421e83b30106 0x10417981ef02a2 0xe4a047c0af1056))) (q (q (w 0x24e020847b0dd6 0x31c049808f1051 0x206c007881c811f 0x24e02084a5093e) (w 0x3941c680290541 0x18c40a8673104a 0xdfc26588228053 0x1484014848d06da)) (q (w 0x24c0208063102a 0x3c40e80491052 0x2bc41580411036 0x10dc09540298ff6) (w 0x18c40a830f0082 0x2bc415808f0052 0x69c2da824a8053 0x1fdc4c54041861e))))) (q (q (q (q (w 0x21da024c90f0bfa 0x148c50b406389fe 0x1b7c07d8624811f 0x2d8c291860d0852) (w 0x17ac51584eb09e6 0x24e34d87e10662 0x2d8a057c76910f5 0x2d8a063c4eb09e6)) (q (w 0x2dfa08fc5190a46 0x27618781a7013a 0x4ae18a84f90041 0x25020a0c1a7076d) (w 0x20c16241538dd6 0x2c16441ef8236 0x22041f7887283e3 0x92e263874483f7))) (q (q (w 0x15ac133c3db0f19 0x116c66687390d6a 0x102c4e1863301a2 0x6b2150c26f09ae) (w 0x19cc23982af046e 0x14a41d841ad84de 0x13bc48a42a58d06 0xaee25480df054f)) (q (w 0xd52164c1010925 0x12641ce431583d2 0x17041bf8b96862f 0xcc617c807c864f) (w 0xd96338866f10f5 0x21d21b5c3c910cd 0x315a1c2c883001e 0xa9a1c6cb63001e)))) (q (q (q (w 0x3c43642a78946 0xafc014439190f6 0xe4e3b38028857f 0x12521cbc2170525) (w 0xe41e2439d85aa 0xede4ad88768767 0x189218bc68b062d 0x7c443c43cd8efa)) (q (w 0xac6158855c83e3 0xad21ebc6351799 0xf5c14742b58096 0x4240cd854e87d3) (w 0x92c221419b8a42 0xfc621b83f88497 0xe9a035c26300d5 0x98e1d285a71472))) (q (q (w 0x1bea0d8c2310361 0xe3c1da80e90062 0xabc584828d051e 0x9bc14f800712f2) (w 0x14c00f42318cfe 0x32b44bd8291003f 0xfe6137830f0cf2 0x9bc156801f0555)) (q (w 0xbb433c85de803f 0x107607c8abe8833 0xc8220cc30f0831 0xcb44e84321945e) (w 0x19fc14f80070bbe 0xb7c490432d84de 0x108667d8b96883f 0x10bc21188650135))))))) (q (q (q (q (q (q (w 0xe0c51783a48137 0x10f600d8c008873 0x98a221c2f31021 0x10f202dc05b00ca) (w 0x4c414740658042 0xbcc13780b91192 0x114c080848e8173 0xa3e2208bb884c7)) (q (w 0x264a0bbc30902ed 0x1b2c1c5443d86c2 0x13042f187648717 0x3140658b730dea) (w 0x27b435a86330d22 0x9bc17c8ccd0d62 0x1ac41fa89e0889f 0xfd633982f9089e))) (q (q (w 0x107222ec00f1005 0x1072232c3790942 0x1704655441d86f2 0x406080848c88f3) (w 0x249a20ec4990839 0x1b346108339020a 0x115c47087b4820b 0xe6e403815b0736)) (q (w 0x30c53282b51011 0x5c221802900ea 0x26418882bb054e 0x146c409813b144e) (w 0x1ffc1cd85010a4e 0x56c0b08811101a 0xd7c14d4075900e 0x17041ec429b894e)))) (q (q (q (w 0xe6e2218a0a856b 0x54a1ecc00f1009 0x147c043813b0866 0x183c60a86da82a7) (w 0x4ec16a8abe88f7 0x4ea23fc7cb080a 0x9fc01444878a62 0x228c005886e84ff)) (q (w 0x22d42c889748913 0x83c33544ab99a6 0xba40c5833b179a 0x12d617981c48967) (w 0xa225dc0fd1659 0xa7401440df81be 0x38e14280e2853b 0xa206ac0d50051))) (q (q (w 0xa640144297852e 0x132e33180288533 0xa2267c6690051 0xb0c01444db8cce) (w 0x9f613e80288587 0xa217dc2fb0051 0x644014418d831a 0x6560ca80288323)) (q (w 0x65a162c2850589 0x236c0144197850a 0x13e6519802889bb 0xa2281ca370051) (w 0x1d5401445158e96 0x148e5b080288a33 0xa2297c75b0051 0x241c0144551968e))))) (q (q (q (q (w 0x158e38080288aa7 0x33ca2b2c2850ded 0x9e40144567850a 0x15a614285f884f3) (w 0xa22b5cd050051 0xa140974295852a 0x10e0218028825f 0xa22bbc2850bb1)) (q (w 0xbf401443198632 0x4d609a802885fb 0x7ba022c0450051 0xaec01441ef850a) (w 0xa616980288577 0x237a142c2850535 0x1a3c36888af0802 0x3444a182928537))) (q (q (w 0x16944f9818885a7 0x113e26f844e8313 0x113c28383f50a7d 0x1c26f86b10bae) (w 0x36821fac2f9053e 0x5543b08c210e56 0x14fe00c81d2889f 0x160e1c08b9f17fd)) (q (w 0x351c06b80190691 0x35c00c83be8b0f 0xb3431f85831a8e 0x127421783590896) (w 0x28ec01042cd854e 0xd661c0849d0926 0xd1c5ff810d13f5 0x112c24e812b0b0e)))) (q (q (q (w 0x6406b8d47059a 0xd1c07e8358821b 0x64086863f08d2 0x112c24e8d4701ae) (w 0x641a340fd859a 0x4ac2358361021b 0x112c07e846d0c7e 0x1312095c49d059a)) (q (w 0x9428b83b1017a 0x18fc32087430256 0x127416680fd08da 0xb2401240bd8896) (w 0x3f605e84ef09d2 0x119c1d0805f0765 0x17c46683c480bf 0x641bc84c90896))) (q (q (w 0x2f424e851d070e 0x1ac202fc43701fa 0x964557868f096a 0x7f400d81c50692) (w 0x13bc07e805f0042 0x2f426384f109d2 0x13cc16a405f8896 0x134c0b740bd89d6)) (q (w 0x3f6464890f144e 0xbcc07e84e71191 0xaac31c8b8481fb 0x5be499886a8257) (w 0x29041b68a211171 0x1ba424e851f147a 0x27cc11088be838b 0x123c1ce8399072a)))))) (q (q (q (q (q (w 0x1b6445c86a10d46 0x1b620fec6830dbe 0xb2634186a10a52 0x22344408d8b107d) (w 0x17c41942cd90e6 0x41f743599062 0xabc1e78912870f 0x4aa1cac63b088a)) (q (w 0x1c6a095c1a70cfa 0xe66095830709c6 0xece1ad85ed1ac5 0x1ac45e683df0bcd) (w 0x5dc3b843ef85da 0x26dc07d8620885f 0xbb42078cbc81f7 0x3b2233c4d712a2))) (q (q (w 0x2564154805504ee 0x1c4c0d385b50256 0x156187873706ee 0x1aa234c2db12dd) (w 0x201c22185430a0e 0x129c422406b900a 0x11ae47e80b7037e 0x1fa2236c4070035)) (q (w 0x113405b846b0136 0x13344de44b591fa 0x12d42e38284898b 0xf942038064850b) (w 0x19942e588ef074a 0x113432b84a706be 0x11ac47e80b7037e 0x1594119846c87cb)))) (q (q (q (w 0xa142e38657074a 0x11ac0df84a706be 0xf9447e844d016e 0xf8c2128064850b) (w 0x113423582850aa6 0x16f45f5406591fa 0xe7c03c8348850b 0x53c1c5439f8752)) (q (w 0x25442ed438b8a8e 0x12f427683810716 0x8414283a50972 0x30c22b856100f2) (w 0xf8c20d84c701c2 0x171c1cf8425005e 0x2dc47e8665015a 0xd7c253806509f2))) (q (q (w 0x13ec044856880f3 0xd241e5834d074a 0xe7c1f1843700f2 0x13e401780ad0b8e) (w 0x2dc47e84a700ca 0xeda017c35f0cca 0x192c5b4406589e2 0xdca05bc53500f3)) (q (w 0x1ac40840e18bfa 0x1ae40381550ffe 0xa1629c881109be 0x204a1afc38707a5) (w 0x131c22188c918be 0x20141af800b0ae6 0xdce0af842b00be 0x31521c0c6e91579))))) (q (q (q (q (w 0x204c46484e709a6 0xcd412d83070702 0x203422181510122 0xd7c00583f30ffe) (w 0xdcc3d7805f100a 0xd7c29c807486bf 0x11d414240758946 0xa1603a88070016)) (q (w 0x204a1afc52b090d 0x1a9c22188c90022 0x201403a880709be 0xfdc66b4075850a) (w 0x1ac43488547031e 0x204420e858a831f 0xdce142880500ea 0x2c041af810714c9))) (q (q (w 0x204424c8aa906e6 0xa14402844b00ea 0x15e02b8d2680eb 0x23e42a781030135) (w 0x3fc052815b0a42 0x127c51380990d16 0x200c3e5800f100a 0x247a04dc6c900ea)) (q (w 0x201c20584d718fa 0x1d4401868f0136 0x1d427f88028137 0x20bc32988f8850b) (w 0xa1440386eb17ba 0x2044402865f0bd6 0x1d4401809b070e 0x128407c847e8137)))) (q (q (q (w 0x1ba428f8c4486bf 0xa14403809b1026 0x200c142880707b2 0x83c4b7409b80ea) (w 0x745018b92850b 0xdf45cb401d8d0e 0x10e451c832086e7 0x157c00e83730f0a)) (q (w 0xdfc54486870b7a 0xdfc2de8280803b 0xa04250801c8503 0xa0624f87ac803b) (w 0x1ca190c0cf0a25 0x1ce06787070c76 0xdce03a84e51005 0x55c06181af0f5d))) (q (q (w 0x1dd428881e908c6 0x1ccc1d583af07b6 0xb9c23a880d126e 0x86415c80751006) (w 0x1a3c1b986b11316 0x202c33a809b0ac2 0xecc1af42b9803a 0x17ac36286490ca2)) (q (w 0xb6c15c88110cbe 0xe2e3758c4486e7 0x26434584a10421 0x14f419a83070d9a) (w 0x84633a86c90a02 0x201c10881551515 0x26c28083730716 0x1d4401801d1016)))))))) (q (q (q (q (q (q (q (w 0x2042108c2b91022 0x200c1c582b98736 0x76c4c5437380ea 0x76e34784d703d2) (w 0x38619c80e10da1 0x194c34e83b30739 0xd7a0f4c65f0ca2 0xb6c19d81f507a2)) (q (w 0x1a2c08481e90d8a 0x1b243e580990616 0x76c40885eb0cbe 0x201c282850b02aa) (w 0x158404d850106e6 0x20343ff80751006 0xcd400680e08213 0x197c2d7841b0212))) (q (q (w 0x5540ed88110bd6 0xdcc40385050a16 0x202c04d85010cea 0x1ffc03a88030ac2) (w 0x2a2c00e8211101a 0x200c1b9880702aa 0x3604d850100ea 0xe941d482d105a9)) (q (w 0x195c322857f0076 0x1f2c2e3836308a2 0x74083834a803b 0x26c28087cb08a6) (w 0x12840068813118e 0x201c26b806a801b 0x20141c3833f001e 0x3603a8803001a)))) (q (q (q (w 0x11ca00ec07508b9 0x333201dc97900a6 0xbac28940538c6a 0x2aac238409b819e) (w 0xce417782df01c3 0x20343fe80990566 0x142c54886c90ffe 0x55403a8803135e)) (q (w 0x25a404cc547057e 0x131c03a880302aa 0x33c20a4107801a 0xfb41f383190b02) (w 0x40c32b84f70f0a 0x3fc3d682a50216 0x197c19f88030942 0x140403a800d0782))) (q (q (w 0x200c0838813135e 0x4260aa80750a72 0x4243fe87790529 0x14e400687cb0782) (w 0x1d440181071026 0x4264cf829c820f 0x1861c3844100c1 0x76083801d100d)) (q (w 0x204a085ca230019 0x110c408810b0dd2 0x43a0edc107100e 0x201c085881302b6) (w 0x204400e8805020e 0x32a2085c1db0886 0x124c079878506c6 0x13ac05e813b0846))))) (q (q (q (q (w 0x127400687cb09e6 0x201408388070116 0x2e3a006c10b003a 0x3403a82bd17ae) (w 0x1d6465e401d8942 0x41e26b82ed10a6 0x423a800f00d5 0x1d4401838709ca)) (q (w 0x118431d870680d7 0xdfc193801c8217 0x342d78d490d0e 0xae200ec06b100a) (w 0x4ee03a880313ea 0x1ac407f8a5d0ff9 0x201434188110886 0x54a0edc0e500d6))) (q (q (w 0x19bc0e281db0162 0x202c6a484c70ab6 0x204c28f86d7188a 0x34404849d0276) (w 0x204a09dc06b100a 0x10fc25088c70132 0x1364035880508b6 0x54e0aa80751006)) (q (w 0x7f44098b7d0209 0x202c33788d70bfa 0x3e4246836d06fe 0x140420d84a1003a) (w 0x1f2c40684ff0a8e 0x201400688090ffe 0x1d440184d900d6 0xd4409d880702aa)))) (q (q (q (w 0x200c006880902a6 0x25a409d880700ea 0x1d4401813b100e 0x110c5058812803b) (w 0x200c37586e91022 0x262082c01d00ea 0x201c4b4815509b2 0x26603a8803020a)) (q (w 0x13fc2a38691176d 0x1b9440884430d62 0x54c1a880991026 0x201c26c815512d2) (w 0x1ffc406801d020a 0x1d4401800d1012 0xdfc124400d80d6 0x1ae2798930803b))) (q (q (w 0xffa03ac0c318a5 0x2661e385ff0a1e 0xb9c4e181650e71 0xc3c1b4410585da) (w 0x54e5c488308277 0x33344bc830d0209 0x4441410584de 0x3c419416590ea)) (q (w 0x9620e2c8351062 0x43dd41db86fe 0x33c08540018f72 0x1cc30885148217) (w 0x10a419d824f0c4a 0x1bac2f587e1018e 0xecc5b141e985b6 0x2f8c328869d036e)))))) (q (q (q (q (q (w 0x1bac32f886703d2 0x197c1d941e9805e 0x7f63758be30ca2 0x1a740fe81b716c5) (w 0x14520dbc6eb17c6 0x5443dd80950642 0x131c27980c70852 0x7a40b08867036e)) (q (w 0x2560ad82db0fc2 0xc3c0a8c2bf1065 0x58600687bb07c2 0x1cc0b081871539) (w 0x29b404988830fc2 0x28ac59880c7063e 0x2541d688670dd6 0x12a402e40938bd6))) (q (q (w 0x8b40638d6680bb 0x63400640958dd6 0x5864b3819c818f 0x220c6c28f070d) (w 0x6763ca87970b6e 0x22120dbc02f10d1 0x1dc00641e9805e 0x7f6017883680ef)) (q (w 0x5820b5c2f902d5 0x58625084750fa2 0x8461a383491151 0x34aa0d8c1b112f1) (w 0x36a147c5310a56 0xdda06dc69b0d06 0x18bc3a882b98802 0x3c3dc42bd8c6a)))) (q (q (q (w 0x1bac03543198f76 0xc7e34d8aa680d7 0xc9e419800b1299 0x84604484a10421) (w 0x1e8219fc5c119c5 0x324a1a8c6cf0942 0x25bc24888ad05b6 0x297c4dc85e101ca)) (q (w 0x19cc19f8201034e 0xd341a881d3053e 0xd2c1a486cf0f42 0x5ec1df83cb078a) (w 0xda1a8c00d0f2a 0x71c36040378876 0x2a1c1ca80b5040a 0x78450c85ab170a))) (q (q (w 0x140c3cb83030f4e 0x11d419e877b06a2 0x342da867d034e 0xd1c2508037004e) (w 0xcfc10087950ab6 0xf141a68349053e 0x1e9a05ac3bf0796 0x1b94375879f038e)) (q (w 0xdc013800d016a 0x2d61a483470942 0x1e9a100c65f11d9 0x130c4f3420589be) (w 0x64086849b03a6 0x1e8219fc79d0cc2 0x1e7419f83478016 0xcfc2818346867f))))) (q (q (q (q (w 0x74a19fc79d021a 0x1f4c2508211016a 0xf141df83cb067e 0x4343ce82010032) (w 0x173400640b5869a 0x1a0c07c83248423 0xcfe1c38488864b 0xa3a08fc51f023d)) (q (w 0x27bc1c3428f8a42 0x2b625380ac868f 0xa521a8cda7070d 0x19cc01d4295805e) (w 0xd7e2e889368077 0xe1a1b4c6010ca9 0x174c4b0406780ce 0xe2e2e88b4e86e7))) (q (q (w 0x255a1cdc2ed07d1 0x1a2c0cd439d8d1e 0x3ee37280fa8337 0x1204cc36f0131) (w 0xf4489400582f2 0x2ee31680ba86df 0x32132c2650019 0x170c006439f8b92)) (q (w 0x9a6134800c875b 0x32130c2610019 0x22400640838106 0x1fe03f800c8113) (w 0x32160c2c10019 0x6e400641bb8376 0xb0e161800c8373 0x70a006c1eb0019)))) (q (q (q (w 0x72c0cb41c38396 0x72e0e582c4832f 0x1e7a02ac27500a9 0x104420441eb9316) (w 0x1e7c2fe82470386 0x1ec34385a90b46 0xd2405a834d048f 0xd02162c5c70696)) (q (w 0xd2c1a4868b044e 0x8641af422788ea 0x135c205823b0d5a 0x323c513806d0626) (w 0x1b63478501051e 0x2ea11dcc830169 0xe2c2bc899d0c7e 0x141435682190bc2))) (q (q (w 0x158426b840b0a6e 0x12746bd40bb8d1e 0x1b405d823a8433 0xcf411387a3034e) (w 0x1e942b080b5069a 0x171c10c8d2b058a 0xf141e5810d0692 0x1b60178797077e)) (q (w 0xabc2bc85e1056d 0x1e8c3f581a709b6 0x14cc24a840901ca 0x135c036879f0d06) (w 0xbc3cb82191a56 0xd3416287a50cde 0xefc1a58349021a 0x2d42e383c50796))))))) (q (q (q (q (q (q (w 0x136c063857e80db 0xd3408683c90177 0x5ac05d40c7816a 0x1e5c1a185e1021a) (w 0xf2c1e2834d018e 0x1e9a063c0b50b8e 0xd2403680c70492 0x2ec1e480b480db)) (q (w 0x31e1a6810d0b8e 0x31e063802f0f2d 0x31c2da82470f49 0xd2405a834d00da) (w 0xe92036c5c70696 0x2c62063c4a10112 0x31a041c2110106 0x5ae1a4810d0422))) (q (q (w 0x86604482110749 0x2f2a113c3d71961 0xc943d0423b8d02 0x91e1a4834b0012) (w 0x16c42da80bb0f29 0x1e9408682470b5e 0x2ee1a683490476 0x16bc2d884670f29)) (q (w 0xd2411d87a5016a 0x74a123c0bb069a 0x12840b58795189e 0x91c00487a100da) (w 0x8ec3d2877b0176 0x92a05dc34d0692 0x8642d881d385da 0xbc253879509f2)))) (q (q (q (w 0x8ec3d280bb0f2e 0xd2c05a834d021a 0x129c10c40bb8692 0x86608680190692) (w 0x91e2db802f0f29 0x92c3a284a50409 0x106c0f14205816a 0x90c0e141e38f3e)) (q (w 0x2d417c8204858b 0x8640178795048e 0x11bc2248042840b 0x641a583bf0796) (w 0x43410284cf01be 0x59a021c0b50d4e 0x9c3cf87a102ae 0x43404180bb02d6))) (q (q (w 0x20e3d380190692 0x10c041816b0719 0x641e283cb077e 0x1e9c124838c8107) (w 0x1e5c04184d702af 0xefc1a480b50086 0x20e00c83c50796 0x6743d080190605)) (q (w 0x20c02181678ac2 0xdc0e38026840b 0x2ec250879f0a7e 0x6743d082050f4e) (w 0xd24021810d0ac2 0x7aa013c0830032 0x15e43d285e100f6 0x2426b85af0b6a))))) (q (q (q (q (w 0x1b41c687a10f4e 0x20c013879509b6 0xd241df83cb078a 0xd3408680b50032) (w 0x2d2013c0430f2e 0x9c021879708ce 0x1b201bc7950b5e 0x24036c7a10032)) (q (w 0x1e540218797006e 0x1e9c007806c806f 0x10c3cb8795006e 0x1b60218167006f) (w 0xdc03681070f4d 0x9c0218797016a 0x2ec0f183a2804f 0x135c1a4810d0112))) (q (q (w 0x1e8400485af016a 0x1e5c013801902d6 0xf2c1e281570086 0x10c00c8349077e) (w 0x4b41a485a2804f 0xde3cf834d0c0e 0xa4c31c86ab0add 0xeb401b40438522)) (q (w 0x1b626389c2806f 0xa340a2863b096d 0x9d411c82bc8107 0x1d4443f82ad0552) (w 0xa7205ac68f061e 0x98410540bb899e 0x135c429410d84ca 0x46c0e58088825b)))) (q (q (q (w 0x54253843c82af 0x22410883a6802b 0x34ec0e6873682cf 0x1484433416b9b62) (w 0x3d40778026833b 0x7362db81d281eb 0x17f431c8af71581 0x69c33e871b170a)) (q (w 0xe0c0dd85a683a7 0xdc07780c083c7 0x195c5a080ad023a 0x1b2410e85a50d8e) (w 0xde30381e30d02 0x18a43128d1d0421 0x3062b68196815b 0x3be1ad85c7026d))) (q (q (w 0x69c02085011981 0x22140e682be823b 0x7e441a88e9005e 0xedc446800910d2) (w 0x7ae160813788ea 0x17ec21d858f18a1 0x6dc044821103ae 0xc3c3a885fd11d2)) (q (w 0x1bb409b81eb106a 0x24434868f0d92 0x4de23a83b7111a 0x19c04c84e500c1) (w 0xedc44685b10d1e 0x216c017886908ea 0x1ef204cc585026e 0xf2443441378146)))))) (q (q (q (q (q (w 0xedc44682bf005e 0x2404141eb88ea 0x2f341ef85b702f6 0x19c434782ed0d62) (w 0x8140f58884840b 0xedc44682c1057e 0xc3c08c41eb88ea 0xbcc1ce420585e6)) (q (w 0x60c1dd82750e7a 0xc3c48481ff0a1a 0x2642b088891096 0x1104089868f06a2) (w 0x19c40f58835036e 0x60e23a83b7111a 0x7cc0f685e306e5 0xdda0f9c68f0ea2))) (q (q (w 0x1a3c0ff8751073a 0x143c0f982f3061e 0x60c44289090a1a 0x1a3c04c81eb106a) (w 0xedc44686711096 0x944161409988ea 0x20d418682f30666 0x11d41db888d057e)) (q (w 0x37c1a388688307 0x6c438a41eb8186 0xec1998a8d1782 0x19c4186826f0bbe) (w 0x312c4d98d2a8363 0x221c2af86070e82 0x240db41f38b6a 0x26444781f3036f)))) (q (q (q (w 0x5cc053873883e7 0xc1c4cc888503e6 0xedc44682ed0666 0x16dc4c340a788ea) (w 0x29c2d781b683e7 0xccc11b81f3110a 0x20d434282c104a2 0x212c0c182ed0362)) (q (w 0x11d41db888d1112 0x23da053c099111e 0xbd201ac0350066 0x224006418385ca) (w 0x20d416187df02e6 0x11d41db888d0582 0x4c425941b18422 0x8c407484c1020a))) (q (q (w 0xbb41378c470fb6 0x6c40cf8b090586 0x222442582c1106a 0x11d41db888d0ce2) (w 0xedc048888c820b 0x9a412787bd08ea 0x23a40e64091820a 0x21a423a83b7111a)) (q (w 0x416434809103d2 0x6c60ba82890ae9 0xd7c0de820d00dd 0x6c43ef8337106a) (w 0x1be44387e50d52 0x73c00287490665 0x1bc11381ed02ea 0xdb4270847d0a02))))) (q (q (q (q (w 0x181c2a0807b1352 0x16d44428887081e 0x110406485af0b6e 0x222417681050012) (w 0x2440538099111e 0x11d41db888d0ce2 0x34ac12189b2800b 0x1a41d981c317e6)) (q (w 0x181c2a082bf0abe 0x221444384db0d02 0x26444785b70b6a 0x4c386406f8122) (w 0x1bc0db401381a6 0x2c7c1714105800a 0x69c2d58a871612 0x2644258a1f1292))) (q (q (w 0x140378091014e 0xed20d8c105110a 0x3a402782a912c6 0x34c385870f0dde) (w 0x1e450e404f9612 0x2a342808483060e 0x4c12a844701ce 0x1a04027819f034a)) (q (w 0x15c42ac89f08027 0x5f458f8033033e 0x13c0098948809f 0x6c444386810c0e) (w 0x1bc0048105110a 0x223c444884b000a 0x1633880910132 0x15c4474834f09f1)))) (q (q (q (w 0x21fc184859f02fa 0x18dc22382af055a 0x212c31d8633087e 0xedc44686711112) (w 0x4e004886908ea 0x26444786510475 0xaa40cf8c86809f 0x140402789d5060e)) (q (w 0x4c241848106da 0x19c40488099111e 0x4da009c94900de 0xdc2027c8e918f2) (w 0x1e612b8b59076a 0x221c00980e5009d 0x11d41db888d0122 0x4e037800903d6))) (q (q (w 0x18146838b3f0f21 0x16ac5438b09009e 0x212c0098a1f034e 0x223404880a70132) (w 0x240f58475076e 0x21a40f4894900de 0xd7a009c06f0012 0x270c0c1817b07be)) (q (w 0xbb41498db10736 0x29c04880050026 0x1623a83b7111a 0x802009c02f10b5) (w 0x14a4695404f8abe 0x19841098aba80df 0x1f9429740918896 0x11ea04cc88d076e))))))))) (q (q (q (q (q (q (q (q (w 0xc7c35e851507c6 0x29e265869b0be2 0x29dc4da81811a75 0x222442588850436) (w 0x21a2069c2eb110e 0x34c60d807309da 0x355c41a802b041a 0x4e42fe8307110e)) (q (w 0x1f9429482c91536 0x2212015c69b076e 0x33c68b817b00e6 0xac69581a910d2) (w 0x223404c83b7010e 0x21a406180908057 0xbac1db877913da 0x84c03781b280e7))) (q (q (w 0x21c3f286610352 0x8ac54c406f8d06 0x8442f88431090a 0x33c28984c713ae) (w 0x1f941758073106a 0xac0378869010e 0x78a037c88d076e 0x32ca039c2110c0e)) (q (w 0x940134091834e 0x13ac00dc01b0042 0x22c013402189e6 0x4441d840259622) (w 0x100c47d835d09fa 0x147c10881670112 0x45c21b849d0d06 0x2662dd88608117)))) (q (q (q (w 0x774055c2210155 0x149400d40cf8c0e 0x3032069c0bf02e2 0x25a441840e78946) (w 0x1dc03f802681d3 0x1fe002887680ef 0x41641880091065 0x162088c307003d)) (q (w 0xf0a02cc6e5073e 0xbcc0c74137895e 0x554421813989be 0x2234372806e82fb) (w 0x10bc30e81ac8303 0x7ea0c7c309076a 0x11dc00d41a58392 0x2b020d8c6e90702))) (q (q (w 0x119c41b41b38bfa 0x25a441a41b7820e 0x6a0dec7790582 0x128423280f9054a) (w 0x77607281ac8393 0x820f1c4370609 0x155404581e9810e 0x6421b86e9188a)) (q (w 0x6f60de849d0a3e 0x127421b808b0aa9 0x147c3748c4503d2 0x314107818e8117) (w 0xc40aa88511842 0x20c417589ed12de 0x63e421886f0582 0x60e0c1835f0735))))) (q (q (q (q (w 0x6f4436818f10d1 0x1fa045c0190116 0x6f6045818f92d2 0x3c04a83c903f5) (w 0x1620dec08b037a 0x166439886b02aa 0x314c5728a150769 0xe3c0f4c2eb1842)) (q (w 0xb04418826f13fa 0x21b4421886f00b2 0x22c433817d10d2 0x16602e81bd10d2) (w 0x1b9456b8501184d 0x308418384768117 0x1d0458d864b09ee 0x22c418896f02e6))) (q (q (w 0x45460d82db098e 0x21ca045c8690dca 0x21a4045817d82fa 0x16bc2d8805d10d6) (w 0x1660de886d00b2 0x15ec1a786590211 0xd12084c4db0afa 0x55417f41bd85e6)) (q (w 0x62c1ed8ac883d7 0x5be4218b2b02de 0x6a02cc0590585 0x19cc41c418b8a52) (w 0x14b400d41ed8cde 0x31c1b1816083e7 0x6ec1bf83ad0112 0x16c1a541bb947e)))) (q (q (q (w 0x76c51e842108a6 0x16e24e83eb06fe 0x36a0edc779107d 0x3ec48240db8dca) (w 0x181c34086e515aa 0x5845e4837c81f7 0xeb404484a102da 0xdfc303847900e6)) (q (w 0x5b602c8b130cae 0xeb40dc821d01f5 0x20f41bd81f28373 0x34b40dc8d031066) (w 0xe1c0fd86e512ca 0xeb430386810032 0xb040db41b980b2 0xbb403f82a1075a))) (q (q (w 0x5b60b680590372 0x1b6a0dbc4330035 0x10dc067822106a6 0x5b437486070d02) (w 0x33e00c8059075a 0x1b9405382c90035 0x1a045bd416d810e 0x33e06782c28373)) (q (w 0x21a430380db02f9 0x62206dc059019e 0x14b44bc8265033e 0x259418383530a6a) (w 0x181c34086e50ed2 0xfd44394189875a 0x21a402c80190312 0x20c406d88670ce2)))))) (q (q (q (q (q (w 0x17d206dc0cf0582 0x27243a381b9021a 0xeb430386810a4e 0x36c086c6e9044a) (w 0x1642b5801900b2 0x33c434817d0032 0x36e2b5817c819f 0x6402c810d019d)) (q (w 0xdb467586dc819f 0x2c741cc830701ca 0x74a086c6831aae 0x123c246865306da) (w 0x32401141898d06 0x157c2de82328047 0x50418381b28373 0x9620a0c1a70552))) (q (q (w 0x105c0a0836d0ca6 0x147c0c480e50a3e 0xd5a0a0c5b5093a 0x9cc22f8d3909aa) (w 0xc06484450046 0x2be05781fa8007 0x16dc5af8769112d 0x2b6c19340c9819e)) (q (w 0x6020c4c0190a32 0x15420c0c2eb03ca 0x62419d82db125e 0x1140aa86e50996) (w 0x60618381811292 0x16dc4438cdf1109 0x337c41b41898b6a 0x74e168817e8367)))) (q (q (q (w 0x4b666682670259 0x20e20f9c3c90301 0x195c1d941b38366 0x136c25081c9118e) (w 0xbc42f286b48393 0x20dc2ad825f0e92 0x10b441c81ed0392 0x3e458686c908ea)) (q (w 0x1b2459184d705ce 0x6060c081f3057e 0x16d42db82bf0365 0x6060f980cf0302) (w 0xdec0e4c3b30035 0x1ec2af84db1366 0x20e441b86810c0e 0x33c08285b50b6e))) (q (q (w 0x7cc0c08307057e 0xa0c0c1f31292 0x5d40bb836f0e9a 0x69c026838903a2) (w 0x12c43398acf163a 0x5d654b889e8007 0xc0ba876903b5 0x60414f8307019e)) (q (w 0x337c0ba41db88ea 0x32606785b50192 0x2b6c04380a70315 0x114053c6830dca) (w 0x6406481db0317 0x5dc67e40c9860e 0x32f430186b483b7 0x286436041ed89ae))))) (q (q (q (q (w 0x2a1c2ad87c903c2 0x7920f9c1a70b56 0x326064820185e6 0x76a001c5b50005) (w 0xc3418487331542 0x84c10a81e48427 0x69c0e8802d0006 0x2bc43e85b5159e)) (q (w 0x33c18386c9070e 0xe10080c90302 0x21dc372806f014d 0x1be00c8387111a) (w 0x27542fe8a83110d 0x29e34686310dc6 0x1ac435784e106bd 0x14cc0538a088193))) (q (q (w 0xc1c001806f0d06 0xbcc0c08673019e 0xc1c001806f10ee 0xc06788770312) (w 0x1fa001c003000a 0x221c037c88519be 0x60606785b50b6e 0x1b7441f86530501)) (q (w 0x1ba434181d90a3e 0x20ca0c4c003060e 0xc0078189034a 0xcec18086b08313) (w 0x1ab42638c44834b 0x614392878f0bce 0x8dc0e881d5005a 0x69417682e10e92)))) (q (q (q (w 0x3c21680cf0d92 0x10cc1e8868d0312 0x1a0c36e86a10036 0xc1c1c086e90a3e) (w 0x26d452d41858006 0x6941708749046e 0x10cc353800f085a 0x17f4303801b030a)) (q (w 0x1b7436f868d0d42 0x1ba436486830a3e 0x62418380030702 0x69617981a4830b) (w 0x6c450284330d1a 0xc37483070a4e 0x6240c288330d0a 0x2aa0c2c003001e))) (q (q (w 0x181c1ee82b50b82 0x227a055c4370dd2 0x10cc0d241418282 0x1a34350801b0282) (w 0x147c36f86dd0c0e 0xe04374868303b2 0x311c0fd4141819e 0xb4608809303b6)) (q (w 0x744028863910f2 0x69c1cc85950b56 0x17f43038391159e 0x50443e852718d6) (w 0xa7c00386e9060e 0x3c0c280cf0ce6 0x1a840e441418006 0x1b745af86410ca2))))))) (q (q (q (q (q (q (w 0x64341851f00b6 0x16bc1c086e9019e 0x6140558390830b 0x2ae06780190b6a) (w 0x1ba4341851f14b1 0x83437480cc830b 0xc1c00180ab0282 0x6f40fd40cd8032)) (q (w 0x21e40e88093042e 0x17f41c885ab034e 0x7142938c6b0e8e 0x5041068185019a) (w 0x14e400786e90156 0x33c00c83070006 0xb12066ca750007 0x22320a0c54100d2))) (q (q (w 0xbcc015c02b0dca 0x33400180cf0666 0x6160b68044819b 0x43a0c4c26f0c29) (w 0x1ba4087c339029e 0x7ea0d2c0cd0006 0x24199809505e6 0x69600180cd034a)) (q (w 0x225c589864301f5 0x16dc2d7801919be 0x50441b41b1819e 0xadc4ce835e837b) (w 0x16d4191883883b3 0x3340d280ab019e 0x6f421b8c3283b7 0x16bc00c81db0c0e)))) (q (q (q (w 0x2ac37480cf0b6e 0x920dec0cd034a 0x43c1c84117822e 0x33c37485b50006) (w 0x21e2001c0cd034a 0xc02d810f8282 0x3c05581bd053e 0x6942d785b7019a)) (q (w 0xaa001c0cf0032 0x16e1e480cf12d2 0x2ae02d80190315 0xc8c41f88a50229) (w 0x33c01580ab060e 0x7b419783148157 0x1cec37c876f0f12 0x2524066c4d705ce))) (q (q (w 0x94412b805b0156 0x10b400180cf04ba 0x11202dc5610012 0xac4b480ab8a5e) (w 0xd520c5c0cf0032 0x22cc5ac876f02aa 0x135c0d2c0cd05ce 0x94412e8009085a)) (q (w 0x116414941bd84ae 0xbb410d817b0e8a 0x6f441a82bf110a 0x16c00180cf0316) (w 0x13fc280851880b7 0x62e0fd801912d2 0x62c0668107057d 0x21dc12e825104ae))))) (q (q (q (q (w 0x24216805b020a 0x34da02dc003019e 0x33444f41bd8dca 0x95c3e0843b037a) (w 0x221c44d825d04a2 0x16bc2da85b716be 0xc12780cf00b6 0x5b4307851480b7)) (q (w 0x1140dec683022a 0x4320edc0190ef2 0x444602410d8a66 0x19cc086889102ea) (w 0x226a086c0cf0012 0x17442e988930332 0x227c62788968223 0xc088810d0dca))) (q (q (w 0x640ed80ab019e 0x14041838c2a8157 0x1de428a80631842 0x2400c811505b6) (w 0xe54167410d8dca 0x156c3028a190f22 0x43443c8a870b56 0x21ec43e81fb034e)) (q (w 0x94412b802b0156 0xa7c00380030d92 0x24067805b0ce6 0x97412881a48157) (w 0x135c57186a701d6 0x762086c0cf0006 0x44631a863b04ea 0x29a0bac8b303e5)))) (q (q (q (w 0xc2419480c90a66 0x29e12b8683060e 0xff413a8a630221 0x29c048812b0556) (w 0x69c444829f000e 0x6ac0ba82570356 0x434444888710ee 0xc36480090156)) (q (w 0x29e067805b0ce6 0x21ec08a84690379 0x332055c387113e 0x135c571825d04a2) (w 0x60444d80ab0193 0x16d42db81cf16be 0x33c00c805b014e 0x197c07d405b8006))) (q (q (w 0x644b48184814f 0x2ae02d86070d02 0xac055818b0209 0x19040e940ab819e) (w 0x2bd44d989d50036 0x157c0a0809f0ed2 0x93c06786c90b76 0x16c30386810006)) (q (w 0xf3204fc0ab053e 0x6c2ef85f1065e 0x80c16483070a02 0x1b94043876902da) (w 0x21e3038681049e 0x29ac6028329003d 0x225c02280cd8ce6 0xc00c809f010e)))))) (q (q (q (q (q (w 0x2ac339800900b6 0x3342b5409f819e 0x2bc0fd81410636 0x16140018019013e) (w 0x2ac14f800900b6 0x434067802b019e 0x170421d815c8057 0x21dc12e87bd013f)) (q (w 0xc06780090056 0x6c40d9402b80b6 0x2ae06785b70b0a 0x20cc0fd80a710f1) (w 0x16dc2d780190156 0x21c44b40a7819e 0x2ba043c01919be 0x19cc0438585021e))) (q (q (w 0x16c1c380a7053e 0x33c001802b0b6e 0x135c07580c8810f 0xac2db80870d4e) (w 0x16dc03780cf0006 0x174067805b0056 0xae25f87b88007 0x20c4434820902f9)) (q (w 0x1b245c0805b8006 0xc1c048406f8006 0x5f41018adb0bfa 0x2e0400180cf0cde) (w 0x21a403780030d92 0x4da037c00310da 0x5a40a2816f050e 0x21ac50f855b02f6)))) (q (q (q (w 0xf5426381df1836 0x33c33785430a8a 0x55400188730dca 0xc43682bf0a02) (w 0x20c402d850119ae 0x1bc001886710d2 0x21ac2e3808a80b7 0xc43780cf189e)) (q (w 0xc7c092801a80df 0xd4c5ec827d05b2 0x148c26583930a2a 0x1a6c372825300de) (w 0xc02d886d0032 0x1e603c85f6810f 0xc434808702f9 0xbec0c3802a810f))) (q (q (w 0x21ac18f80ad05b6 0x17c403782950996 0x21a406780190dca 0x6c0be84310006) (w 0x16c043852d0a6a 0xae001886910da 0x5f202dc17b0105 0xac434806f8bba)) (q (w 0x2592041c0031062 0x1a0436486e51702 0x1a341f740878c0e 0xc1c0bb89d50f12) (w 0xbb40c4817b1752 0x21c43985330fbe 0x19cc015800310de 0x177a043c0cf0106))))) (q (q (q (q (w 0x22e3b4830705d6 0x21ac19684550a81 0xbb40c4817b02f2 0x219c04588730fbe) (w 0xac001886f010e 0x36c06780830ce6 0xac00188690032 0x1bc436402b80ba)) (q (w 0xc067802b0b6a 0x6c218817e80df 0x5040e1823d1366 0x181c34085af00de) (w 0x1ec1bd80690a82 0x16d443685b710d6 0x1a600180cf0056 0x1ba411280990035))) (q (q (w 0x1a4434406f8c0e 0x21ac03d837b00de 0xac2da85b710da 0x44001c003019e) (w 0xae276801a8023 0x9a034c1550271 0x37c63d406f81ba 0x1ee267844b0936)) (q (w 0x20e108808903ad 0x21d2043c37f1b31 0x1d44216408b89b2 0x1bca048c5d70ba6) (w 0x7c3888463006a 0x9bc01e803b1a1a 0x8d41bb40238046 0x10ac21a801a806b)))) (q (q (q (w 0x29e202801a8133 0x82a055c54b0751 0x6428a40ad8032 0x32600c82d4815f) (w 0x32ea066c01904f1 0x640df40cf8032 0x37600c831681b7 0x100a05ec0190179)) (q (w 0x645ec40eb8032 0x6600c81bc81f7 0x9bc06280cb10b1 0x1d0404080c08197) (w 0x59a040c5c701de 0x306250842506f2 0xaca082c4ef0035 0x362c442410d85d6))) (q (q (w 0x1be06b806e821f 0xbb44d481070259 0x35e26b895101a2 0x225a083c4e50215) (w 0xa2c610410b805e 0xfc41d34111818a 0x49601d8d9e822b 0xee2095c3bd113d)) (q (w 0x15c2ca412d8d0e 0x2c45540578b26 0x21ea09bc475070a 0x210209cc8a10022) (w 0x22020a0c8330022 0x1f20a2c8ab0022 0x223a0aec2f70bca 0xbd20b3c8770022)))))))) (q (q (q (q (q (q (w 0x44453416985ba 0xc9c41f416d90fa 0xbdc1cb83e882df 0xba41428ca082eb) (w 0xae27a802a82ef 0x122c1d3845300ed 0x1a1c24e84370a42 0x25ea03bc37f075a)) (q (w 0x21e2092c30f024a 0x303a0bcc8990022 0x184c05b417d8dd6 0xcfc43e40b79896) (w 0x606001816482ff 0x18040d183110f01 0xdd20c2c5b50cde 0x1d7402b8ca30bfe))) (q (q (w 0x15e39987290e76 0x21d2009c01310d1 0x61e008888f00be 0x10dc2a681a9023d) (w 0x19425188830dce 0x61c0c083b70016 0x128c06980e680cb 0x39e001887481a7)) (q (w 0x412029c0531989 0xbc06c8b2f09d2 0x5d40c140d98422 0x2840808026820b) (w 0xac1b080c90a62 0x1264580846f09da 0x326c013c6610896 0x3261a781068143)))) (q (q (q (w 0x25603f80951101 0x4ea080c687040d 0x108c1d34107807a 0x20c00d411f86f6) (w 0x4ec4418003044a 0x12a408f82c11066 0x21ec1d6803d0112 0x314a08fc07f012a)) (q (w 0xec137803d0196 0xb6c0fb403b861e 0x47a065c06b0fc6 0xec41c407780ee) (w 0x4469e81390582 0xea03bc11f00ee 0xb0441a81670cda 0x1de443a407780ee))) (q (q (w 0x5d61608832823f 0x50a0c1c7790281 0xdec00d8143894a 0x22421b8a4d0106) (w 0x62603b8005094a 0x7ea0c5c2c10389 0x2aa083c107025e 0x2ae2528d4706c2)) (q (w 0x4be62380c302ad 0x62c001810710e9 0x11d4002800f0312 0x3d4097410780ee) (w 0xe44252812b02b6 0x84400a883908ea 0x1423a81070722 0x41e160808900ee))))) (q (q (q (q (w 0x12ec063836102c1 0x31e1d6808906fe 0x5640f7412f82ea 0x1a40b741618f66) (w 0x41c097803d08ea 0x41a097c2c10b0a 0xf4034418987ea 0x126c22581468317)) (q (w 0x16140868106828f 0x1da44414199825e 0x161408382eb195e 0x26cc00d41a3818e) (w 0x67c4bc8307016e 0x4bc3398539006e 0x129c0418681075a 0x41c039806f0c0e))) (q (q (w 0x31c0d188830b0a 0x30c0cf803680e7 0x14e41758c530462 0x42c1d684a704de) (w 0x41c26881891156 0x1cc005812f0b0a 0x35c43a40378332 0x4ec039c26f0006)) (q (w 0x8e420640b7807a 0x5a40068125049e 0xfe400f802302e6 0x25644a5819f10ce) (w 0x5fc0b2830f02ee 0x2241d680b703f6 0xdc0018585020e 0x79a00fc67304de)))) (q (q (q (w 0x24b45cc837d08a2 0x6ec2508089171e 0xdc00f83ad06fe 0xb040a48830803f) (w 0x16140838037003e 0x7c001871c8047 0x8c0fd40b7806e 0x2532011c0b7006e)) (q (w 0xdc00f80230582 0x272c4918a308047 0x29a01bc9890a12 0x29e25080f908ca) (w 0xeb41bf80b7925a 0x8c09684a10112 0x227a00fc585003e 0x772011c01f0312))) (q (q (w 0x4cc0ab805305ce 0x31414f803d029e 0xa2a063c2ed13da 0x31c19d8c43041e) (w 0x25bc2688031018a 0x9bc01e84c313da 0x2c01182ed094e 0x314c5728110818f)) (q (w 0x9bc1c7803d05d6 0x3141458c1681af 0x55c4f680e515ca 0x35c03f815b05d6) (w 0x5fc08584c3071e 0xa7c01e8023018e 0x8e00584a704de 0xcec0a788cb02ad)))))) (q (q (q (q (q (w 0x540cf800d049e 0x5cc01882111822 0x329c1768c4712de 0x224253829f007a) (w 0xe3c2ad83cf10fa 0xbc0bc85b104de 0x3600f80230272 0x9bc1c7803d03d1)) (q (w 0x115c006888100ca 0x16c42ad83cf10fa 0x4e4137802f02f2 0x6a006c01f0046) (w 0x56c0b880bf011e 0xe9a011c6e9094a 0x36421b8753043e 0x844041818b00fe))) (q (q (w 0x2c006801f1082 0x1961608089094e 0x194047c2c102dd 0x360068175001a) (w 0x34c07a82110155 0x129c0ad8ca702ae 0x344a9807f0112 0x56c0a182b080cb)) (q (w 0x23240418437098e 0x254c03f806505da 0x55a032c4a7001a 0x35c072807f02b6) (w 0x5fc25384c3195a 0x4ac005816f0216 0xb04006801f00ca 0x12b429d829a80cb)))) (q (q (q (w 0x1f44648a2707be 0xbb443e803d066a 0xd940068175061e 0xea03ec065003e) (w 0x7c032800d06ca 0x1fa006c07d011e 0xe14420838700e6 0x7c006805910ea)) (q (w 0xf409d883880b3 0x1ce4a9805880cb 0x3403980b90389 0x12ac660407380b2) (w 0x55a03ec30f0a12 0x9bc65680e500ea 0x1f41db815b11d2 0x7ec095838702de))) (q (q (w 0x164006801f00e6 0x341b540598582 0x1de4433407380b2 0x1cc047800d00b2) (w 0x10bc58a86fa801b 0xc24107873b035a 0x55461080c50676 0x9bc5e088a7007a)) (q (w 0x25bc4f680311142 0x7c0088d3d05d6 0x61c00684750282 0x254c018c00d08ae) (w 0x4469e803a80b3 0x11d4018803b803e 0x30c0b04073801a 0x15a03ac72304b6))))) (q (w 0x9c2ad806f0096 0xc2c03a81fd1762 0x554610833b0622 0x20e441f80f905d6) (w 0x11d4048805900e6 0x126c00f80111a7a 0x9e018800d0896 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1139528367697166352),(1,2089172),(2,15033172055),(3,1491011),(4,6980034645),(5,16980287575),(6,14361731112),(7,15100207189),(8,2089175),(9,1035951066644742228),(10,8560325195777566638213),(11,127007888695421),(12,1148557008570081332),(13,14631420108),(14,15503990999),(15,15502581800),(16,139103322218702),(17,17114603733),(18,125909182636178),(19,7859132687713565057064),(20,127008962355252),(21,139103053717710),(23,1876181),(24,7859132699808662724648),(26,4095636594410358448172),(27,4685909891720541552693),(29,7932671956130474663976),(30,67),(31,66800826099900788803485832),(32,67103352950395507508174889),(33,37782769240639186508480532),(34,16912449588),(36,77379812681405018283933758),(39,139103724937412),(41,68725651185709),(42,21103746043020827929327129551543042089),(45,2393581855287655526205320960843817),(46,2089185),(47,15101255893),(48,36875927261441581319364686),(49,1008923970584100949),(50,8486321998865952981045),(51,6107619413),(52,8389402690),(53,139103322087612),(54,995364241152581652),(55,14295408774),(56,9740317738225044078596),(59,459419944321720360),(60,1000291218965223359477084110880),(61,118211795853364),(63,15034138720),(64,76775276079245934668980265),(67,1040450275608494276),(68,1122344),(69,1144030862041161821),(70,68010194893611054185111712),(72,8523702358),(73,1139536614907363414),(74,117656066457686),(76,123709689569425),(77,6174711861),(78,572017632728244265),(79,15503909009),(80,139102651064468),(81,8388943889),(82,9076811514592278274198),(83,16510542028),(84,127008962781399),(86,12483674284),(87,139100905914420),(88,9445872500154771898583),(89,549710667369788644338594611334),(90,38388006990263741586006038),(91,9076843038140335177864),(92,69827377422389),(93,7859159749997756579892),(94,1139534415615680711),(96,14430101544),(100,108310284640309),(101,9335097460119399555127),(102,1148557008100360244),(103,1098999269652955284),(106,10000425012),(109,14161166473),(110,139102651064503),(111,14295408692),(112,1416241615948984113722323043389084434337988648),(113,954845044417790005),(115,14228111444),(116,954863183070674997),(117,118210855846020),(119,125908578574472),(120,954863736451006548),(122,1237124),(125,140754602811564),(126,314474552821523214156461260862),(128,127008694264021),(129,999917878961954963),(130,4612136420175123955732),(132,584377824689692690899568074804),(133,138552760303716),(134,69825498374197),(135,8412683688641710293088),(137,572025877991931983),(138,77379812758015145787261064),(139,140203102314711),(140,38388006936220543708807228),(142,65289926931155452227412009),(143,1144030862040817717),(144,139103590695076),(147,122060220833975),(148,1144040764491153513),(149,126458199507046),(154,123709756710964),(155,1144038008866963543),(156,126452293746774),(158,8523849825),(159,69827377766487),(160,100064014549046),(162,138546921832534),(163,1040453574143418518),(166,127008694264015),(168,117653515976756),(169,9298113876332685008950),(174,572025878931218477),(177,8781663611061588770958),(179,123153758814294),(180,3959857172),(181,2150123605729158892121168644571140),(182,8456593494),(183,117659959001142),(188,125352782102614),(190,1139534415682789536),(192,139102583947390),(193,819724407186038837),(194,69825900961833),(197,1024097),(198,53332153114692),(199,123159664304181),(200,125905692565556),(201,9335178535360133562461),(202,125905155432500),(203,774709854475821097),(205,557139516568461742687678242949),(206,1013432525932642388),(212,140204712829133),(215,14429618321),(218,127008492937366),(219,123709689569486),(220,139103724937421),(224,4686036002956609339454),(225,819750800901324841),(226,963886880704430134),(227,572010482681323537),(228,1099004218328170702),(229,12214247465),(230,7969952775289411379241),(240,463926289976598566),(241,123709823836320),(245,6510305367),(248,139103523487844),(250,262470492148165809932799000625),(252,4685941425714160394281),(253,138552828133500),(254,117110202990646),(255,68727664525357),(258,4686036002956609339447),(264,1908776),(276,127008023134391),(278,17181712591),(287,4685950429614880342057),(292,15101255878),(293,534854476883333206077973372969),(294,17047404663),(305,1108007568621101203),(307,490947339595644932),(309,1026944424730042468),(317,572010484829118496),(319,12013690932),(320,1013431976379170999),(327,122609976574048),(331,12684795956),(332,11074183220),(337,1044962122311065735),(339,123709353992340),(340,34088551759894),(345,69825498415159),(348,4095636603756207259692),(349,123709353992244),(351,1499188),(352,1499176),(353,426024),(355,74357940935342691024519315),(357,69823015288879),(358,9297717512285738139702),(361,46733271146501),(363,119859586490514),(381,139100906020916),(382,9335083923479846879284),(386,1013430876867526816),(396,1013427578130792464),(398,12684894270),(400,50583239622709),(403,139102583701558),(405,262463237818372261827529834502),(408,69827377856565),(411,68723436593188),(426,12396648917279309037584),(428,1013409977488539702),(431,4021840609816753848364),(435,139103656788055),(436,4685941425715099918383),(437,963886876879142965),(442,1468220762757849094),(443,4095636594410358423596),(450,1144038014773264510),(451,8322211925),(452,58830784634918),(456,1035951623716372582),(462,572025880072126511),(473,134155788370125),(484,8389304373),(496,4161085457),(509,139103724937380),(514,1108005919353659542),(524,572025875844210729),(527,262470492037476332793393168428),(531,932341890627543176),(534,7181353014),(551,2576128492271862535370161540005929),(562,1761487),(563,8560320643241886785589),(582,999917878962077846),(607,53330340814865),(610,262472608211071987804788867116),(615,16443416628),(621,16443547700),(622,990910679573217332),(639,6510329941),(649,414377898989232148),(657,140204712501300),(686,981897982156128310),(689,7748326147773932134452),(691,116558232870965),(699,9371513493580740706357),(718,14026547294),(749,9297771570875368996948),(859,5704810549),(860,140754468741339),(861,3557105681),(898,3350793),(900,633902378433319108630298624204),(908,3350807),(917,3020234784),(918,141304223744096),(922,69822142816288),(925,1819512527466643500),(928,15369609380),(942,3318087),(944,14942340130748496445506),(951,3318097),(956,5704704053),(972,123709958094993),(981,15503843494),(1000,15503909011),(1001,9335034403677772824780),(1002,9371959419221404950654),(1004,3837377668281373466665),(1011,127008023134358),(1024,15503990919),(1036,118761685827679),(1064,3557163040),(1067,46733271162933),(1080,31435797989182994966487072),(1087,68727664844845),(1124,69827377725500),(1128,9261238420729274294334),(1129,1067469668241670228),(1140,14563410004),(1149,1044958823105200264),(1153,572025880072536126),(1159,69827377872958),(1160,1157564204669730870),(1166,1143996227424780340),(1172,117653515960360),(1181,572022030372397118),(1182,139104194699489),(1189,70126220505421030774784055),(1193,69827377766453),(1194,968361890882420881),(1196,69822679760934),(1204,6510256181),(1213,69822679785510),(1215,468429892288651341),(1221,69827377856604),(1232,25994340339658275512434692),(1249,563000534983155732),(1253,53332153114644),(1261,113260906021007),(1275,936844940499099784),(1285,69827377668156),(1287,139648111247486),(1297,121504558719036),(1299,69827377741886),(1313,8523849813),(1323,138550679412790),(1325,138553900974141),(1332,17282012711237326575327518455906025508),(1334,1153060608197230779),(1339,454896551270432809),(1347,463926292258414633),(1351,53332421550148),(1352,69825498669088),(1358,139103590686896),(1359,16980386005),(1361,4686004471159463534630),(1362,35667149065325183895003177),(1383,463901001410486280),(1390,4685941425713019543593),(1392,123705125666961),(1396,4353900032388126400519),(1407,968378385771675814),(1411,8523595835),(1416,15369773189),(1424,69827377455136),(1426,108312969494662),(1427,1026940575633997924),(1455,126459138875433),(1461,972895731106373767),(1468,68725987065888),(1470,122408425186410819356295234),(1486,3837386668332997222436),(1512,515044718053547161498277707908),(1529,135255434215631),(1543,1153045214564901024),(1554,117108055900305),(1560,29139809861649),(1563,972878135564599432),(1567,118759537934481),(1592,67294560868462422296364261772089245700),(1594,9076770979996205965462),(1596,118757323341969),(1597,9002984002601856114836),(1601,69827377741879),(1610,572025878663061559),(1626,1819512527265275936),(1637,1035953270835454006),(1664,17047142519),(1693,55528894308372),(1694,17047535735),(1697,68725181481013),(1702,9076870068535266394247),(1733,123709488275639)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xea02bc3591069 0x15c01dc00d08ea 0x115c0068475004e 0xec07440278062) (w 0x60c43a4031804e 0x4423a803100af 0x303a018c027001a 0x20d40ad85211222)) (q (w 0xc401d883f001a 0x56c05e81e28063 0xc402b403b8492 0x3423a80270022) (w 0x2e41e488308063 0x9c02b8031004e 0x9e006801108ea 0x1dc2d888570bb5))) (q (q (w 0x224175800d08ea 0x7c3bc80128063 0x6740ad817c8027 0x4c3bc805f08ea) (w 0x9c086800d0062 0x332c01780e88027 0x2c2018c01f004e 0x157401888351222)) (q (w 0x128404480ef0182 0x7c009883f1996 0x240a009c027001a 0x25ec032830f0b12) (w 0x7c00680111a7a 0x23ea018c013004e 0x20c423388350192 0x332c2508089005e)))) (q (q (q (w 0x16bc00f800d0062 0x47a009c013004e 0x4c0a08129005e 0x4423a801f004e) (w 0x1ee2006c2c1001a 0x32009c831038e 0x7343e2401f8396 0x6bc17584bf0f7e)) (q (w 0xbc5b5806f01ba 0x9e00f844b001a 0x25a40068c310f71 0xc607f8c7902aa) (w 0x3469d808110d5 0xc4061801112d2 0x9c00f868b014e 0x11c2ce83a080af))) (q (q (w 0x36c280803101c6 0x1f441bf8229036a 0x9c00f80ff00ae 0x43c0e682cc804f) (w 0x3422b802f01ba 0x1ef2018c29f08ea 0x3fc0068c790d76 0x6e40c28886808f)) (q (w 0x2234169888502d6 0xf2417586b71a76 0x21a402380c302d2 0x1a2c05383d10062) (w 0x11d400f829f085a 0xb2a013c027001a 0x512018c00d04a2 0xc82023c66116f2))))) (q (q (q (q (w 0x144a02bc8750116 0x31ea02cc8750116 0x31d4280801b008e 0x1a2c23a844b024e) (w 0x554175805701fe 0x9c2028011111e 0x11e00f868b01fe 0xf4037804b0655)) (q (w 0x11d414f842d001a 0xbac02c82eb0186 0x223c02380c302aa 0x128400f8011004e) (w 0x2340db854e804f 0x11e2908249093e 0x21ca025c6bb0019 0x11c26388c90136))) (q (q (w 0x7c3458d8b014a 0x56c07c849f05d6 0x36c08d4047804e 0x127c07c810302b6) (w 0x276a02bc5210502 0xb5c0a58aff0826 0x8202cc1030166 0x66c04c803f012e)) (q (w 0x159c071803900b2 0xa04052865b00ae 0x7c3458d8b0206 0x3e4124849f008e) (w 0x11e013852102b6 0x25c01089c30289 0x66c3ea803f098e 0x159c07180590072)))) (q (q (q (w 0x15c052865b0186 0x1a2c6c581030502 0x148402382eb003e 0x11d412480f902b6) (w 0x46013849f0022 0x29c3f386450765 0x9e2af868701f2 0x226201cc02f03e1)) (q (w 0x254c43a403f805e 0x15e0088094808f 0x166008802f10cd 0x30c3dd80f71849) (w 0x4400f8d3b0096 0x220402c81f1001a 0x15a02cc01110ce 0x63c02c40578a72))) (q (q (w 0x62c02bc0570022 0xbc0e6887880b3 0x1fc2528057001a 0x219a02cc01100b2) (w 0x15c17c80591a86 0x9c453440598022 0x16c53b83ab0c72 0x2144085825102f6)) (q (w 0x7ac175815500d2 0x343388009007a 0x4403f80590016 0x57c0428c3680b7) (w 0x12c69d87c50186 0x164005800d0216 0x19602d801f094a 0x4c43958b2106bd)))))) (q (q (q (q (q (w 0x23241ce84e7020a 0x3402c86710662 0x8c01f407385f2 0x16c252824b00e6) (w 0x8e006806505f2 0x1cac13d84c50a85 0xf417581550062 0x1fc2848b0710de)) (q (w 0xc43a800d0022 0xc602c80090046 0x40ad80850229 0x23a42e384370096) (w 0x8c37585390022 0x8c43980590012 0x16e01880590012 0x34ec00080c3187d))) (q (q (w 0x7c00888e90096 0x1640048023001a 0xc429c805b10d6 0x164004802310e6) (w 0x42b080728003 0x24011800310ea 0x9cc638403180b2 0xcdc39d80330c76)) (q (w 0x5743ec8a770086 0xe74437803d02f6 0x21d434782ed0d62 0x19c400480230006) (w 0x6000800d00b2 0x8c000803110d5 0xe2000c0590012 0x3400085b70022)))) (q (q (q (w 0x8c0c5810a8047 0xc600680010b6e 0xfa019c6e90e11 0x1bc15380330832) (w 0xbc5af8801086e 0x16dc011810b0b5e 0xc403f800d0002 0x5c5af40318022)) (q (w 0x42c01881fd005e 0x3400085b70046 0x1a7416386c4802f 0x2c943e982230506) (w 0xfec5f98363032e 0x16dc1c388d3009e 0x5c0fd81b90cbe 0x7c2af82a30d12))) (q (q (w 0x342da80110256 0x8e02b80010b5e 0xc6008801706d6 0x5c00180470045) (w 0x99c4c585768067 0x272c0c6805301a2 0xc4019844109ae 0xc00680010b6e)) (q (w 0xc62019c023002e 0x5c011800d0146 0xe6008803300fe 0x6c28d806d0f31) (w 0x21457080ef0186 0x2c445f980f10072 0x1a241768031001e 0x1fc1c884a90abe))))) (q (q (q (q (w 0x42da80230066 0x7c0088017001a 0x3c01b807e8047 0x8c43588791132) (w 0x5c001801f053e 0x3400880010b6e 0x3628080408003 0x221c008c30f0239)) (q (w 0x417d8a6c802f 0x8e00082c2803f 0x74413681730175 0xd41bb81a112b2) (w 0x4640ff82db05c2 0x1c48785d303f2 0x4187868f053e 0xce00380688063))) (q (q (w 0x137401aca571445 0xde00086a70282 0xafa01cc00102a1 0x64c084403f8002) (w 0x289a020c00109b6 0x2e72006c30f001a 0x1a402240438b6a 0x40198044808f)) (q (w 0xdb440c8aa28067 0xc3c2da81a715ba 0x13e43a886d0097 0x234414c82970081) (w 0x12c3e080f9035e 0x4250830f038e 0x1d0432580a68083 0x6bc3e340538242)))) (q (q (q (w 0x5cc14c804304ba 0x13c020813900a6 0x171c25085eb005e 0x722020c001004e) (w 0x158c13181230c96 0x65414c80eb08a6 0x13fc280848d00a6 0x10441880f908ca)) (q (w 0x340401784db0942 0x1c643af40418002 0x9dc574837501da 0x256415485ff0b1a) (w 0xc3c0d3809d15ba 0x8c0208032809f 0x11a019c02f0006 0x135c02440418002))) (q (q (w 0x429c80450dda 0x93c1e88bd08093 0xce45be8191032a 0x13640aa8cb50212) (w 0x1242f580af00c6 0x171c042843b13ee 0x71c3dd8159061e 0x21f400188831066)) (q (w 0xbc43385390046 0xce0008033000e 0x7e4024c94b06cd 0x16d40244053861e) (w 0x7ec18785c700a6 0x1260178475192a 0x1a3c033811300c1 0x5bc19381530882))))))) (q (q (q (q (q (q (w 0xbc2b080491062 0x604023404988ea 0x11d400380230092 0xce0008033005e) (w 0x16d418781f901f9 0x11c49e8044808f 0x39c011809d0bfa 0xcc434886f000e)) (q (w 0x24f2023c001005e 0x1bac00f80ad0c16 0xa60008029008a 0x8f40b185490c4d) (w 0xdec3d581c3048a 0x12630484291002 0xc3c43681c10051 0x21bc43480e7008e))) (q (q (w 0xa60198007005e 0x9fa023c00101a9 0x426740538002 0x166000892880af) (w 0x33202dc0010a45 0x448e40618002 0x19600082fc80c7 0xaea022c0010089)) (q (w 0x409a40678002 0x1b600080de80d3 0x1ea00cc0010031 0x19405640018002) (w 0x14e1208053008e 0x2a7449e8025003e 0x254250801080cb 0x8c0198029070e)))) (q (q (q (w 0x24f4029802480df 0x25400c888f153a 0xcc396801f070e 0x660378029008a) (w 0x14250801102cd 0x7e011803300fe 0x28c3e3815b12a9 0x3cc023849f0022)) (q (w 0x152008c117004a 0x18042ff895903fe 0xe14347830f013a 0x69c0018389001e) (w 0x7c008802f004b 0x4601480190046 0xcc443802700fd 0x1bac03240198022))) (q (q (w 0x1141c38093008a 0xb8417882b8803f 0x9e08c8a27121e 0x1a9c44d8a5b0231) (w 0x8bc0e14047861e 0x174c2d28d4d004e 0x1a1c003890f0bfa 0xc3c023855f0b76)) (q (w 0x6400f8023000e 0x4e2023c0290022 0x3c00880470152 0x7a008c0190052) (w 0xbc00183851486 0x4600c80290022 0x4441a891100c9 0x295c50540198066))))) (q (q (q (q (w 0xbc4188019008a 0x4401781c50022 0xc42040198066 0x4601780110032) (w 0x59a00cc0031105 0xfc008401f800a 0xa609e80448023 0xa4017c06d0141)) (q (w 0x21b404f80128053 0x20c443585b7009e 0x19b401480230022 0xea41b080f48027) (w 0x2142e0843b18f2 0x1eec014c06d094e 0x16dc027887b038e 0x219c008887900b2))) (q (q (w 0x4e33680131066 0xdb42db8add110d 0xa3c2468023028e 0x2214000849b01f2) (w 0x20d443488770022 0x7d2000c03f0026 0x151c19c850b12fe 0x55415982df09fe)) (q (w 0x4e187893b09b2 0x4c28081b51121 0x1c07c801109fe 0x19b4048804f0cda) (w 0x113a019c0230002 0x151c285897f083e 0x2a4439584ff0e6a 0xcc41b84d902aa)))) (q (q (q (w 0x404880070046 0x142c07040338022 0x151c19c82ef05be 0x13640aa82b309fe) (w 0x1c048830f1276 0x1efa003c0010cda 0x16dc5af81c7013e 0x1e0088033000e)) (q (w 0xdfc2508089016d 0x20dc66585b70d0e 0x4401985af000e 0x128404f8016800f) (w 0x5c1f087bc802f 0x1c41a8023061e 0x5e26a8870800f 0x4a003c03f000d))) (q (q (w 0x21e442380230b6e 0x4364824d10fa 0xe4008800710ee 0x2c0224001800e) (w 0x210c11f40078002 0x8c1c3800710de 0x4fc00040078002 0x7c444b4007800e)) (q (w 0x1c00240138022 0x32c59340018002 0x127c05880c10422 0x12c00880010dd6) (w 0x21e40008679093e 0xc7403540058022 0x84593826b0aae 0x1bac24f814d0162)))))) (q (q (q (q (q (w 0xc3c00288910022 0x1600888790002 0x14003c03f106d 0x4a002c011112e) (w 0x3f2002c00508ea 0xc3c449884f0a72 0x4e0088001000a 0x40808a4310d5)) (q (w 0x1400988910022 0x44003801110f2 0x4e2da81f8800b 0x19c0678049164d) (w 0x1a403680570b82 0x4c448801102b6 0x3c4358023053e 0x1c00880050002))) (q (q (w 0x1544ac40058022 0x10042e981a706d2 0x21fc1878a27121e 0x704002868f0b6e) (w 0x114011890f0ba6 0xf4000830f153e 0x14e402f8094800f 0x112c24b80368043)) (q (w 0x1c010803f1066 0x32c00d40078002 0x11401d80008043 0xce0008539012a) (w 0x2564016804d1341 0x9440d081d503a2 0x34013c027016a 0x244019803d061e)))) (q (q (q (w 0x3633680050b6e 0x1a9c21b80350609 0x3401f800102b6 0x8c0198001093e) (w 0xc3c0128026801b 0x244019803d0002 0x19b400280230b6e 0x96003800d10ce)) (q (w 0x94013c03f0389 0x1c0008539001a 0x8b435c8020800f 0x11d4009812b0b82) (w 0x3600080450dd6 0x11d4006803f02dd 0x143c018400d800e 0x1c00285b71906))) (q (q (w 0x1a9c01a80ce800b 0x40ad806d00ae 0x3401f806d000a 0x4c10240058046) (w 0x144378027000e 0x3c23a8539007a 0x1c011800d0002 0x6c29680608003)) (q (w 0x1b9402d80fb0056 0xbc44140058352 0x21d402080010016 0x1e000803d111e) (w 0x1600380050089 0x7a003c00101cd 0x1c00280010316 0x109c30d8014800b))))) (q (q (q (q (w 0x8b40428029141e 0x28c0ad87c715c2 0x17c00d8883026e 0x14031806700d2) (w 0x12005c0230002 0x16003800b00ba 0x1d74382807100f1 0xb402883750ebe)) (q (w 0x7845678aa5150e 0x5e40b681a70086 0x1e00880010046 0x4e2005c4570009) (w 0x2a3c003834f010e 0xfdc1aa876104ba 0x151c00b876f0836 0x136427f8155196a))) (q (q (w 0x1400085b70012 0x128443188a70046 0x22642db80090282 0x1401180011a02) (w 0x640b3803f0022 0x1444c85b70012 0x4401180010016 0xdb455288a0800f)) (q (w 0x8c44c8249003a 0x50400c80110002 0x22642db8d010012 0x1400880230002) (w 0xc003803f0016 0x16 0x0 0x0)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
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
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h32 h44 h58 h60 h64 h76 h79 h92 h100 h120 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4021,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1064 85),(R u37 Z1972 37),Z2824⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z4131,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,(R u121 Z1274 121),(R (R Z2193 u44 44) u171 171),(R u121 Z3036 121)⟩,⟨(R u79 Z551 79),(R (R Z1549 u78 78) u96 96),Z2382,Z3328⟩,⟨Z903,(R u100 Z1800 100),Z2592,Z3769⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4042,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1106 85),(R (R Z2034 u36 36) u56 56),(R u120 Z2907 120)⟩,⟨⟨Z369,Z4153,Z369,Z369⟩,Z1352,(R u100 (R u76 Z2258 76) 100),(R u121 Z3143 121)⟩,⟨(R u79 Z656 79),Z1597,(R u79 Z2415 79),Z3491⟩,⟨Z941,(R u100 Z1866 100),Z2639,Z3866⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4064,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1159 85),(R u57 Z2067 57),(R u121 Z2931 121)⟩,⟨Z455,(R u92 (R u76 Z1428 76) 92),(R u101 Z2320 101),Z3207⟩,⟨(R u79 Z768 79),(R u37 (R u1 Z1672 1) 37),(R (R Z2457 u44 44) u176 176),Z3557⟩,⟨Z982,(R u101 Z1891 101),(R u120 (R u100 Z2679 100) 120),Z3911⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4100,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u120 Z1215 120),(R (R Z2142 u58 58) u170 170),(R u121 Z2978 121)⟩,⟨Z505,(R u32 Z1504 32),Z2346,Z3262⟩,⟨Z830,(R u100 Z1753 100),Z2541,Z3661⟩,⟨Z1021,(R u101 Z1932 101),Z2753,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4026,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1073 85),(R u101 Z1986 101),(R u120 Z2838 120)⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z4135,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,Z1296,Z2214,(R u121 Z3040 121)⟩,⟨(R u79 Z557 79),(R u32 Z1554 32),Z2388,Z3378⟩,⟨Z922,Z1811,Z2601,Z3810⟩⟩,⟨⟨⟨Z35,Z4048,Z35,Z35⟩,(R u85 Z1110 85),(R u120 Z2045 120),(R u120 Z2911 120)⟩,⟨⟨Z404,Z4161,Z404,Z404⟩,(R (R Z1362 u28 28) u155 155),(R u100 (R u76 Z2267 76) 100),Z3166⟩,⟨(R u14 Z672 14),(R u32 Z1608 32),Z2420,Z3500⟩,⟨Z946,(R u100 Z1870 100),Z2644,Z3871⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4084,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1169 85),Z2086,(R u121 Z2935 121)⟩,⟨Z469,(R u21 Z1452 21),Z2330,Z3211⟩,⟨(R u79 Z773 79),(R u101 (R u65 Z1698 65) 101),Z2464,Z3610⟩,⟨Z988,(R u101 Z1896 101),(R u120 Z2686 120),Z3981⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4115,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u120 Z1227 120),Z2164,(R u121 Z2982 121)⟩,⟨Z532,(R u32 Z1511 32),Z2356,(R u120 Z3298 120)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1758,Z2557,Z3668⟩,⟨(R u92 Z1033 92),(R u101 Z1937 101),(R Z2777 u56 56),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4032,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1078 21),(R u101 Z1996 101),(R u120 Z2842 120)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4141,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2220,(R u57 Z3111 57)⟩,⟨(R u92 (R u76 Z597 76) 92),(R u32 Z1562 32),(R Z2404 u15 15),Z3424⟩,⟨Z927,(R u100 Z1847 100),Z2613,Z3820⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4054,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1130 21),(R u120 (R u100 Z2049 100) 120),(R u57 Z2923 57)⟩,⟨(R u1 Z414 1),(R (R Z1366 u28 28) u155 155),(R u37 Z2284 37),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u14 Z684 14),(R (R u32 (R Z1627 u28 28) 32) u160 160),(R u79 Z2426 79),Z3506⟩,⟨Z959,(R u37 Z1878 37),(R u60 Z2649 60),Z3901⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4088,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u32 Z1187 32),(R u121 Z2102 121),(R u121 Z2939 121)⟩,⟨Z479,(R Z1470 u157 157),(R u14 Z2336 14),(R (R Z3233 u64 64) u191 191)⟩,⟨(R u32 (R u14 Z791 14) 32),Z1729,Z2484,Z3639⟩,⟨(R (R Z1011 u28 28) u148 148),Z1905,(R u37 (R u21 Z2710 21) 37),Z3985⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4119,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u57 Z1242 57),Z2168,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u76 Z541 76),(R u32 Z1515 32),Z2367,Z3318⟩,⟨(R u85 (R u65 Z875 65) 85),Z1784,(R (R Z2565 u58 58) u178 178),Z3696⟩,⟨(R u21 Z1049 21),Z1957,(R u120 Z2793 120),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4037,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1085 21),Z2009,(R u120 Z2888 120)⟩,⟨⟨(R u79 Z344 79),Z4147,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u92 Z1328 92),(R u100 Z2251 100),Z3129⟩,⟨(R u92 (R u76 Z608 76) 92),(R u79 Z1591 79),Z2411,Z3430⟩,⟨Z932,(R u100 Z1852 100),(R Z2619 u179 179),Z3824⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4058,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1142 21),(R u100 Z2055 100),(R u57 Z2927 57)⟩,⟨(R u65 Z434 65),Z1384,(R u101 Z2304 101),Z3198⟩,⟨(R (R u14 Z693 14) u142 142),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2435,Z3522⟩,⟨Z971,(R u37 Z1885 37),(R (R Z2670 u36 36) u56 56),Z3907⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4092,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1194,Z2135,(R u121 Z2943 121)⟩,⟨Z495,Z1496,(R u14 Z2342 14),Z3258⟩,⟨(R u79 (R u76 Z808 76) 79),(R u100 Z1749 100),Z2488,Z3645⟩,⟨Z1016,(R u37 Z1910 37),(R u101 (R u85 Z2736 85) 101),Z3992⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4125,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,Z1256,Z2183,(R u57 Z3012 57)⟩,⟨(R u79 (R u76 Z545 76) 79),(R u14 Z1519 14),(R Z2378 u78 78),Z3323⟩,⟨Z897,(R u100 Z1796 100),Z2588,Z3755⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1961 37),Z2797,Z4016⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4023,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1066 85),(R u37 Z1974 37),(R Z2829 u56 56)⟩,⟨⟨(R u76 Z184 76),Z4132,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u121 Z1277 121),(R (R Z2194 u44 44) u171 171),(R u121 Z3037 121)⟩,⟨Z554,(R (R Z1550 u78 78) u96 96),Z2383,Z3351⟩,⟨Z906,(R u100 Z1801 100),Z2593,Z3773⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4043,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1107 85),(R u100 Z2042 100),(R u120 Z2908 120)⟩,⟨⟨Z400,Z4158,Z400,Z400⟩,Z1353,(R u100 Z2260 100),(R u121 Z3144 121)⟩,⟨(R u79 Z657 79),(R u79 Z1598 79),Z2416,Z3495⟩,⟨Z943,(R u100 Z1867 100),Z2641,Z3867⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4081,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1166 85),(R u57 Z2070 57),(R u121 Z2932 121)⟩,⟨Z459,(R u92 (R u76 Z1434 76) 92),(R u101 Z2322 101),Z3208⟩,⟨(R u79 Z770 79),(R u37 (R u1 Z1677 1) 37),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3559⟩,⟨Z983,(R u101 Z1892 101),(R u120 Z2680 120),Z3913⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4101,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u120 Z1218 120),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2979 121)⟩,⟨(R Z510 u78 78),(R u14 Z1506 14),(R u14 Z2347 14),Z3263⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1754 100),Z2548,Z3663⟩,⟨Z1022,(R u101 Z1933 101),Z2770,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4027,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1987 101),(R u120 Z2839 120)⟩,⟨⟨(R u14 Z261 14),Z4136,(R u14 Z261 14),(R u14 Z261 14)⟩,Z1305,Z2217,(R u121 Z3041 121)⟩,⟨Z558,(R u32 Z1557 32),Z2390,Z3412⟩,⟨Z923,Z1817,Z2604,Z3813⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4049,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1111 85),Z2046,(R u57 Z2919 57)⟩,⟨⟨Z405,Z4167,Z405,Z405⟩,(R (R Z1363 u28 28) u155 155),Z2276,Z3178⟩,⟨(R u14 Z677 14),(R u32 Z1609 32),(R u79 Z2421 79),Z3501⟩,⟨Z954,(R u37 Z1873 37),Z2645,Z3872⟩⟩,⟨⟨⟨Z88,Z4085,Z88,Z88⟩,(R u85 Z1170 85),(R u121 Z2093 121),(R u121 Z2936 121)⟩,⟨(R u14 Z476 14),(R u21 Z1456 21),Z2332,Z3227⟩,⟨(R u79 Z775 79),(R u101 (R u65 Z1703 65) 101),Z2475,Z3613⟩,⟨Z989,(R u101 Z1898 101),(R u100 Z2689 100),Z3982⟩⟩,⟨⟨⟨Z139,Z4116,Z139,Z139⟩,(R Z1229 u96 96),Z2165,Z2999⟩,⟨(R (R Z533 u12 12) u15 15),(R u32 (R u14 Z1512 14) 32),Z2358,(R u120 Z3304 120)⟩,⟨(R u85 (R u65 Z862 65) 85),Z1763,Z2560,Z3670⟩,⟨Z1038,(R u101 Z1938 101),(R u120 Z2790 120),Z4003⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4033,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1080 21),(R u101 Z1997 101),Z2849⟩,⟨⟨(R u79 Z331 79),Z4142,(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2221,(R u57 Z3112 57)⟩,⟨(R u92 (R u76 Z599 76) 92),Z1566,(R Z2406 u15 15),Z3425⟩,⟨Z928,(R u100 Z1848 100),(R Z2615 u179 179),Z3821⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4055,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1131 21),(R u120 Z2051 120),(R u57 Z2924 57)⟩,⟨(R u1 Z415 1),(R u92 Z1369 92),(R u37 Z2287 37),(R (R Z3183 u58 58) u190 190)⟩,⟨(R u14 Z687 14),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R u79 Z2427 79),Z3517⟩,⟨Z962,(R u37 Z1879 37),Z2651,Z3902⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4089,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1188,(R u121 Z2106 121),(R u121 Z2940 121)⟩,⟨(R Z483 u12 12),(R u85 Z1475 85),(R u14 Z2339 14),(R (R Z3234 u64 64) u191 191)⟩,⟨(R u14 Z792 14),Z1732,Z2485,Z3641⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1906 37),(R u37 (R u21 Z2716 21) 37),Z3986⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4122,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u57 Z1245 57),Z2169,(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u76 Z542 76),(R u32 (R u14 Z1516 14) 32),Z2369,Z3319⟩,⟨Z883,Z1785,(R (R Z2566 u58 58) u178 178),Z3703⟩,⟨(R u21 Z1050 21),Z1958,(R u120 Z2794 120),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4039,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1103 85),Z2011,(R u120 Z2903 120)⟩,⟨⟨(R u79 Z346 79),Z4148,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1331,(R u76 Z2253 76),(R u121 Z3132 121)⟩,⟨(R u76 Z613 76),Z1592,(R u79 Z2412 79),Z3445⟩,⟨Z933,(R u100 Z1854 100),(R Z2620 u179 179),Z3825⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4059,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1144 21),(R u120 (R u100 Z2056 100) 120),(R u57 Z2928 57)⟩,⟨(R u65 Z437 65),Z1393,(R u101 Z2310 101),Z3204⟩,⟨(R (R u14 Z695 14) u142 142),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2439,Z3524⟩,⟨Z972,(R u37 (R Z1888 u5 5) 37),(R u120 Z2674 120),Z3908⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4093,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u32 Z1196 32),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2944 121)⟩,⟨(R u76 Z499 76),Z1500,Z2343,Z3259⟩,⟨(R u79 (R u76 Z810 76) 79),(R u100 Z1750 100),(R u57 Z2490 57),Z3647⟩,⟨(R u92 Z1017 92),(R u37 Z1911 37),(R u101 (R u85 Z2742 85) 101),Z3995⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4126,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u121 Z1265 121),Z2188,(R u57 Z3013 57)⟩,⟨(R u76 Z546 76),Z1533,(R Z2379 u78 78),Z3325⟩,⟨Z898,(R u100 Z1797 100),Z2589,Z3756⟩,⟨(R u85 Z1060 85),(R u37 Z1969 37),Z2804,Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4024,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1068 85),(R Z1983 u167 167),(R Z2830 u56 56)⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z4133,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,Z1288,(R (R Z2195 u44 44) u171 171),(R u121 Z3038 121)⟩,⟨(R u79 Z555 79),(R (R Z1552 u78 78) u96 96),Z2385,Z3359⟩,⟨Z908,Z1808,Z2594,Z3774⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4044,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1108 85),(R u120 (R u100 Z2043 100) 120),(R u120 Z2909 120)⟩,⟨⟨Z401,Z4159,Z401,Z401⟩,Z1355,(R u76 Z2262 76),(R u121 Z3150 121)⟩,⟨(R u79 Z660 79),(R u79 Z1599 79),(R u79 Z2417 79),Z3496⟩,⟨Z944,(R u100 Z1868 100),Z2642,Z3868⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4082,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1167 85),(R u57 Z2074 57),(R u121 Z2933 121)⟩,⟨(R u14 Z465 14),(R (R (R u92 Z1442 92) u96 96) u124 124),Z2325,Z3209⟩,⟨(R u79 Z771 79),(R u37 (R u1 Z1678 1) 37),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3560⟩,⟨Z984,(R u101 Z1894 101),(R u100 Z2683 100),Z3916⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4102,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u120 Z1221 120),Z2152,(R u121 Z2980 121)⟩,⟨Z512,Z1507,(R u14 Z2348 14),(R u120 Z3292 120)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1755,Z2551,Z3665⟩,⟨(R u92 Z1026 92),(R u101 Z1934 101),Z2771,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4028,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1076,(R u101 Z1988 101),(R u120 Z2840 120)⟩,⟨⟨(R Z270 u5 5),Z4139,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2218,Z3105⟩,⟨(R u76 Z593 76),(R u32 Z1558 32),Z2394,Z3417⟩,⟨Z924,(R u100 Z1845 100),Z2606,Z3816⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4051,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1128,(R u120 Z2047 120),(R u57 Z2921 57)⟩,⟨Z406,(R (R Z1364 u28 28) u155 155),(R u37 Z2278 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u14 Z681 14),(R u32 Z1614 32),(R u79 Z2424 79),Z3503⟩,⟨Z956,(R u37 Z1874 37),Z2646,Z3899⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4086,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1171 85),(R u121 Z2096 121),(R u121 Z2937 121)⟩,⟨(R u14 Z477 14),(R u21 Z1458 21),(R u14 Z2333 14),Z3231⟩,⟨(R u79 Z776 79),(R u101 (R u65 Z1704 65) 101),Z2482,Z3632⟩,⟨Z990,(R u101 Z1901 101),(R u120 (R u100 Z2692 100) 120),Z3983⟩⟩,⟨⟨⟨Z141,Z4117,Z141,Z141⟩,Z1235,Z2166,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R (R Z534 u12 12) u15 15),(R u32 Z1513 32),Z2361,(R (R Z3313 u96 96) u124 124)⟩,⟨(R u85 (R u65 Z868 65) 85),Z1765,(R (R Z2562 u58 58) u178 178),Z3689⟩,⟨(R u21 Z1044 21),(R u101 Z1939 101),(R u120 Z2791 120),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4034,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1081 21),(R u101 Z1998 101),Z2850⟩,⟨⟨(R u79 Z334 79),Z4143,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u92 Z1325 92),Z2222,(R u57 Z3117 57)⟩,⟨(R u92 (R u76 Z603 76) 92),Z1571,(R Z2408 u15 15),Z3427⟩,⟨Z929,(R u100 Z1849 100),(R Z2616 u179 179),Z3822⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4056,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1133 21),Z2052,(R u57 Z2925 57)⟩,⟨(R u1 Z420 1),(R u92 Z1372 92),(R u37 Z2290 37),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u14 Z690 14),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R u79 Z2428 79),Z3519⟩,⟨Z967,(R u37 Z1880 37),(R u60 Z2656 60),Z3904⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4090,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u32 Z1190 32),(R u121 Z2109 121),(R u121 Z2941 121)⟩,⟨(R u76 Z488 76),(R u85 Z1481 85),Z2340,(R (R Z3235 u64 64) u191 191)⟩,⟨(R u32 (R u14 Z793 14) 32),(R Z1734 u36 36),Z2486,Z3642⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1907 37),(R u37 (R u21 Z2719 21) 37),Z3989⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4123,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u57 Z1248 57),Z2170,(R u57 Z3010 57)⟩,⟨(R u79 (R u76 Z543 76) 79),(R u14 Z1517 14),Z2372,Z3321⟩,⟨Z894,(R Z1787 u36 36),(R (R Z2567 u58 58) u178 178),Z3752⟩,⟨(R u21 Z1052 21),(R u37 Z1959 37),(R u120 Z2795 120),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4040,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1104 85),Z2020,(R u120 Z2904 120)⟩,⟨⟨(R Z349 u69 69),Z4149,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1339,(R u100 Z2254 100),(R u121 Z3137 121)⟩,⟨Z618,(R u79 Z1595 79),Z2413,Z3488⟩,⟨Z934,(R u100 Z1860 100),Z2627,Z3854⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4060,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1156 85),(R u120 Z2057 120),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u65 Z443 65),(R u92 Z1422 92),(R u101 Z2311 101),Z3205⟩,⟨(R u79 Z753 79),Z1659,Z2444,Z3525⟩,⟨Z980,(R u101 Z1889 101),(R u100 Z2676 100),Z3909⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4094,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u32 Z1199 32),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2945 121)⟩,⟨(R u76 Z500 76),(R u32 Z1501 32),(R u14 Z2344 14),Z3260⟩,⟨(R u79 Z812 79),(R u100 Z1751 100),Z2511,Z3649⟩,⟨Z1018,(R u37 Z1912 37),(R u101 (R u85 Z2745 85) 101),Z3996⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4127,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u121 Z1268 121),(R (R Z2191 u44 44) u171 171),(R u57 Z3014 57)⟩,⟨(R u76 Z547 76),Z1544,(R Z2380 u78 78),Z3326⟩,⟨Z899,(R u100 Z1798 100),Z2590,Z3757⟩,⟨(R u85 Z1061 85),(R u37 Z1970 37),Z2806,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4025,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1069 85),(R u101 Z1985 101),(R u120 Z2837 120)⟩,⟨⟨(R u100 Z186 100),Z4134,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1294,Z2201,(R u121 Z3039 121)⟩,⟨(R u79 Z556 79),Z1553,Z2387,Z3372⟩,⟨Z920,Z1809,Z2600,Z3800⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4045,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1109 85),(R u100 Z2044 100),(R u120 Z2910 120)⟩,⟨⟨Z403,Z4160,Z403,Z403⟩,Z1358,(R u100 (R u76 Z2264 76) 100),Z3158⟩,⟨(R (R Z669 u69 69) u78 78),(R Z1601 u96 96),(R u79 Z2418 79),Z3498⟩,⟨Z945,(R u100 Z1869 100),Z2643,Z3870⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4083,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1168 85),(R u57 Z2080 57),(R u121 Z2934 121)⟩,⟨(R u14 Z466 14),(R u21 Z1449 21),Z2329,Z3210⟩,⟨(R u79 Z772 79),(R u101 (R u65 Z1692 65) 101),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3606⟩,⟨Z985,(R u101 Z1895 101),(R u120 (R u100 Z2685 100) 120),Z3917⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4114,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u120 Z1224 120),Z2161,(R u121 Z2981 121)⟩,⟨Z528,(R u14 Z1510 14),(R u14 Z2349 14),Z3293⟩,⟨(R u21 (R u1 Z847 1) 21),Z1757,Z2553,Z3666⟩,⟨(R u92 Z1029 92),(R u101 Z1936 101),(R Z2776 u56 56),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4029,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u21 Z1077 21),(R u101 Z1995 101),(R u120 Z2841 120)⟩,⟨⟨Z286,Z4140,Z286,Z286⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2219,(R u57 Z3106 57)⟩,⟨(R u92 (R u76 Z594 76) 92),(R u32 Z1560 32),Z2399,Z3418⟩,⟨Z925,(R u100 Z1846 100),Z2610,Z3817⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4052,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1129,(R u100 Z2048 100),(R u57 Z2922 57)⟩,⟨(R u1 Z408 1),(R (R Z1365 u28 28) u155 155),(R u37 Z2281 37),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u14 Z683 14),(R u32 Z1620 32),Z2425,Z3505⟩,⟨Z957,(R u37 Z1875 37),Z2647,Z3900⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4087,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1182,(R u121 Z2100 121),(R u121 Z2938 121)⟩,⟨(R u14 Z478 14),(R u21 Z1462 21),Z2335,(R (R Z3232 u64 64) u191 191)⟩,⟨Z777,Z1712,Z2483,Z3635⟩,⟨Z1002,(R u101 (R Z1904 u69 69) 101),Z2700,Z3984⟩⟩,⟨⟨⟨Z153,Z4118,Z153,Z153⟩,(R u57 Z1239 57),Z2167,(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u79 (R u76 Z539 76) 79),(R u32 (R u14 Z1514 14) 32),Z2366,Z3317⟩,⟨(R u85 (R u65 Z873 65) 85),Z1782,(R (R Z2563 u58 58) u178 178),Z3694⟩,⟨(R u21 Z1046 21),(R u101 Z1940 101),(R u120 Z2792 120),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4036,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1083 21),(R u101 Z2000 101),Z2858⟩,⟨⟨(R u79 Z335 79),Z4146,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u92 Z1326 92),Z2250,(R u57 Z3118 57)⟩,⟨(R u92 (R u76 Z607 76) 92),(R Z1579 u15 15),Z2409,Z3428⟩,⟨Z930,(R u100 Z1850 100),(R Z2618 u179 179),Z3823⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4057,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1140 21),(R u120 (R u100 Z2054 100) 120),(R u57 Z2926 57)⟩,⟨(R Z429 u137 137),(R u92 Z1375 92),(R Z2299 u173 173),Z3193⟩,⟨(R (R u14 Z692 14) u142 142),(R (R (R u32 Z1630 32) u64 64) u160 160),Z2429,Z3521⟩,⟨Z969,(R u37 Z1882 37),(R u60 Z2662 60),Z3905⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4091,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u32 Z1193 32),Z2117,(R u121 Z2942 121)⟩,⟨(R u76 Z489 76),(R u85 Z1487 85),Z2341,(R (R Z3236 u64 64) u191 191)⟩,⟨(R u32 Z797 32),(R Z1735 u36 36),Z2487,Z3644⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1908 37),(R u37 (R u21 Z2720 21) 37),Z3991⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4124,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u57 Z1251 57),Z2181,(R u57 Z3011 57)⟩,⟨(R u79 (R u76 Z544 76) 79),Z1518,(R Z2377 u78 78),Z3322⟩,⟨Z896,(R Z1788 u36 36),Z2577,Z3754⟩,⟨(R u21 Z1057 21),(R u37 Z1960 37),Z2796,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4041,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1105 85),Z2026,(R u120 Z2906 120)⟩,⟨⟨Z353,Z4152,Z353,Z353⟩,Z1341,(R u76 Z2256 76),(R u121 Z3138 121)⟩,⟨(R (R Z644 u5 5) u15 15),(R u79 Z1596 79),Z2414,Z3489⟩,⟨Z936,(R u100 Z1865 100),Z2633,Z3865⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4063,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1157 85),Z2064,(R u121 Z2930 121)⟩,⟨(R u65 Z450 65),(R u92 (R u76 Z1423 76) 92),(R u101 Z2317 101),Z3206⟩,⟨(R u79 Z764 79),(R u37 (R u1 Z1666 1) 37),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3546⟩,⟨Z981,(R u101 Z1890 101),Z2677,Z3910⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4099,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1205 u56 56),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2977 121)⟩,⟨(R u76 Z501 76),(R u32 (R u14 Z1503 14) 32),(R u14 Z2345 14),Z3261⟩,⟨(R u76 Z821 76),(R u100 Z1752 100),(R u121 Z2516 121),Z3651⟩,⟨(R u92 Z1020 92),(R u37 Z1913 37),(R u101 (R u85 Z2746 85) 101),Z3997⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4128,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u121 Z1271 121),(R (R Z2192 u44 44) u171 171),(R u57 Z3015 57)⟩,⟨(R u76 Z548 76),(R (R Z1547 u78 78) u96 96),(R Z2381 u78 78),Z3327⟩,⟨Z901,(R u100 Z1799 100),Z2591,Z3767⟩,⟨(R u85 Z1062 85),(R u37 Z1971 37),Z2823,Z4020⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
