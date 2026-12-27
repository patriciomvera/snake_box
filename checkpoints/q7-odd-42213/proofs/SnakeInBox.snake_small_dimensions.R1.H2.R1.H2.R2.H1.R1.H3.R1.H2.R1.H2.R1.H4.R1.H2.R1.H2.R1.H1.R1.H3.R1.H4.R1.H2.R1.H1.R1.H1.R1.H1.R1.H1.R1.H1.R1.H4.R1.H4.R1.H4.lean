import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2689798 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14228676692) (lf 57349) (lf 57349)) (lf 92919941079177) (lf 1695823) (lf 7584210991)) (node (lf 84122371432583) (lf 62125695688721) (lf 50583239802900) (lf 2023639)) (node (lf 10268876933) (lf 4094124059) (lf 12839492374438441861196) (lf 3309867)) (node (lf 53328528744465) (lf 14430101703) (lf 130307497435301) (lf 10939990040))) (node (node (node (lf 1335443) (lf 16913031292) (lf 1335443) (lf 1335443)) (lf 368675) (lf 13893165199) (lf 62129789829168)) (node (lf 112709673787525) (lf 132503030800529) (lf 1761367) (lf 68727664771132)) (node (lf 47830433718279) (lf 8389107765) (lf 16980353237) (lf 3293511)) (node (lf 1859747) (lf 15638077639) (lf 9076843046387410583718) (lf 12080021539))) (node (node (node (lf 11074117765) (lf 125359358771296) (lf 11074117765) (lf 11074117765)) (lf 4094042157) (lf 132506252353743) (lf 1007715)) (node (lf 114910844690577) (lf 33538661834773) (lf 15101272279) (lf 901214)) (node (lf 88520954929289) (lf 4026925088) (lf 778327) (lf 3342685)) (node (lf 125905424130181) (lf 647245) (lf 909419) (lf 876579))) (node (node (node (lf 10134560903) (lf 16108052592) (lf 10134560903) (lf 10134560903)) (lf 7449468967) (lf 5704933395) (lf 2056419)) (node (lf 29138736029715) (lf 12819308695) (lf 16846135515) (lf 3293453)) (node (lf 990879889287708812) (lf 11953940561512599404548) (lf 9445746397716005191840) (lf 9663963152)) (node (lf 11745419399) (lf 5436448837) (lf 110016824881924623630434348) (lf 11275165736)))) (node (node (node (node (lf 286727) (lf 15033983072) (lf 286727) (lf 286727)) (lf 101716705222821) (lf 5436465167) (lf 110620845065368920025317422)) (node (lf 11342520455) (lf 3288702993) (lf 117112149942421) (lf 8389615675)) (node (lf 117108257235077) (lf 12685107355) (lf 15101305051) (lf 3227955)) (node (lf 15100813465) (lf 14430036103) (lf 9003056068993060733092) (lf 13087473688))) (node (node (node (lf 1409359877) (lf 126458065109076) (lf 1409359877) (lf 1409359877)) (lf 1433773) (lf 1712209) (lf 132507192107217)) (node (lf 918828891648401540) (lf 1466419) (lf 47834259308566) (lf 141304224653501)) (node (lf 118207768879251) (lf 12685107381) (lf 6510338139) (lf 3244363)) (node (lf 29139809902597) (lf 15637995657) (lf 15638257893) (lf 1335363))) (node (node (node (lf 13221798021) (lf 131956428636256) (lf 13221798021) (lf 13221798021)) (lf 7315365933) (lf 16174948557) (lf 811059)) (node (lf 7674638256168252833928) (lf 29140413874196) (lf 123709622493337) (lf 17248944352)) (node (lf 7969822190145161576596) (lf 565315) (lf 123160269373646) (lf 3244397)) (node (lf 6641602578041397330052) (lf 12175328519692063703106) (lf 1958123) (lf 16107044899))) (node (node (lf 11208417415) (lf 16040468655) (lf 14430150867) (lf 1859763)) (node (lf 46730922074117) (lf 1107989974287270054) (lf 14967070875) (lf 3293467)) (node (lf 6375612443) (lf 15369674949) (lf 6913040483) (lf 9664225296)) (node (lf 8486285992611741450374) (lf 7315497029) (lf 132507057823917) (lf 12080144436)))) (node (node (node (node (lf 9518817198302440767492) (lf 15436636262) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128105521225897) (lf 7449862223) (lf 131407143362735)) (node (lf 10268778629) (lf 7583703081) (lf 121510330671253) (lf 16980598971)) (node (lf 14295670933) (lf 12550824091) (lf 123709890928845) (lf 3350935)) (node (lf 1335331) (lf 127007486173319) (lf 61029808365639) (lf 125354526933016))) (node (node (node (lf 2483200005) (lf 138552693194836) (lf 2483200005) (lf 2483200005)) (lf 1433763) (lf 53331750395921) (lf 141303419314353)) (node (lf 1187857) (lf 1482931) (lf 8191327264458147414166) (lf 9445872513900345131196)) (node (lf 14429642899) (lf 139100905971885) (lf 6510338135) (lf 3178833)) (node (lf 55528894275589) (lf 14564335753) (lf 15638257833) (lf 14362001443))) (node (node (node (lf 1543577607) (lf 15772450916) (lf 1543577607) (lf 1543577607)) (lf 15906250925) (lf 16175079633) (lf 2056437)) (node (lf 5570224147) (lf 103915996881045) (lf 1794139) (lf 3227907)) (node (lf 1270064576834265106) (lf 1614019) (lf 53332622934048) (lf 3211631)) (node (lf 56628003282983) (lf 1925325) (lf 68727060930661) (lf 98967321215016))) (node (node (lf 1122313) (lf 12819226767) (lf 14430134419) (lf 16980549845)) (node (lf 10182981044251920580612) (lf 1107989973884518550) (lf 53332555817045) (lf 3309861)) (node (lf 1318945) (lf 125907840311429) (lf 55531981545509) (lf 123154966773776)) (node (lf 26940786663433) (lf 14832771277) (lf 139104127590573) (lf 123157382692916)))) (node (node (node (node (lf 1597573) (lf 1925315) (lf 1597573) (lf 1597573)) (lf 8560118005452542083208) (lf 14966989007) (lf 1974385)) (node (lf 11342585993) (lf 132503030849705) (lf 9003002018649834406036) (lf 68727732019293)) (node (lf 1677910035) (lf 4094124085) (lf 15101305037) (lf 3342661)) (node (lf 811043) (lf 14564253893) (lf 56631426072614) (lf 131951596797976))) (node (node (node (lf 10000343173) (lf 14362173526) (lf 10000343173) (lf 10000343173)) (lf 1925307) (lf 12396716465226540220432) (lf 8892402629997261095088)) (node (lf 1771031555610981269512) (lf 1466515) (lf 9076798001593970114710) (lf 9445872510601273245884)) (node (lf 17593863946260) (lf 12819316910) (lf 6376087639) (lf 3178845)) (node (lf 99517413531813) (lf 1044949476048404616) (lf 16175145129) (lf 15301640227))) (node (node (node (lf 2617368583) (lf 15772467302) (lf 2617368583) (lf 2617368583)) (lf 15906349229) (lf 8855446076609906966672) (lf 2056439)) (node (lf 14161207443) (lf 9002839869819446395028) (lf 8255168603) (lf 3326211)) (node (lf 10805797013) (lf 1613893) (lf 141302345490593) (lf 3252619)) (node (lf 10847144907794593103878) (lf 1794243) (lf 68726792429645) (lf 117659019165736))) (node (node (lf 22541666164741) (lf 3288719401) (lf 51132995625029) (lf 16443416757)) (node (lf 117108257235091) (lf 101716973658265) (lf 68725987057749) (lf 3162411)) (node (lf 270353) (lf 56630687948871) (lf 55531914428452) (lf 15771762704)) (node (lf 22542538801160) (lf 13758931085) (lf 7584211047) (lf 15772057652))))) (node (node (node (node (node (lf 155653) (lf 14362001475) (lf 155653) (lf 155653)) (lf 101716705222823) (lf 5436465223) (lf 7449927759)) (node (lf 9731907719) (lf 3288703017) (lf 46734747664404) (lf 2056315)) (node (lf 12147957909) (lf 8254890043) (lf 12839492372788973043788) (lf 3326251)) (node (lf 6509830169) (lf 15503843527) (lf 9003074085041039229124) (lf 92369177608216))) (node (node (node (lf 1597587) (lf 117661971955796) (lf 1597587) (lf 1597587)) (lf 483363) (lf 16040845519) (lf 62129789599792)) (node (lf 11611021453) (lf 797232803100295312) (lf 52232641372183) (lf 563017030879117372)) (node (lf 5838659603) (lf 8389107757) (lf 16980353229) (lf 3342663)) (node (lf 1351717) (lf 14027382921) (lf 9076870068535266164902) (lf 12080930868))) (node (node (node (lf 13221601413) (lf 126458870415456) (lf 13221601413) (lf 13221601413)) (lf 7315267629) (lf 123709085573265) (lf 1007699)) (node (lf 7674566190327676371080) (lf 33538661720085) (lf 123709622509721) (lf 141304224686305)) (node (lf 119307280507017) (lf 393248) (lf 778319) (lf 3318163)) (node (lf 125906229502117) (lf 630851) (lf 876643) (lf 1925155))) (node (node (node (lf 11208302727) (lf 16912449643) (lf 11208302727) (lf 11208302727)) (lf 11879702695) (lf 6107619411) (lf 2056403)) (node (lf 46730922074131) (lf 12416508055) (lf 14832853147) (lf 3178773)) (node (lf 990895282853200020) (lf 14295867589) (lf 9445746397716005126304) (lf 10939924496)) (node (lf 15503581351) (lf 6241787981) (lf 110016824868412175078228012) (lf 15771959336)))) (node (node (node (node (lf 548871) (lf 15301640259) (lf 548871) (lf 548871)) (lf 97318121808009) (lf 6375989319) (lf 132507192058063)) (node (lf 84122371432581) (lf 7583703085) (lf 134705007239381) (lf 1007707)) (node (lf 117110136316053) (lf 16845873339) (lf 139103053766869) (lf 3277107)) (node (lf 15100813457) (lf 15503777927) (lf 9003074083391570215076) (lf 116558433779736))) (node (node (node (lf 2483101701) (lf 14227955796) (lf 2483101701) (lf 2483101701)) (lf 1417379) (lf 62128917192783) (lf 141303419347177)) (node (lf 1171471) (lf 3959857203) (lf 51682885550102) (lf 141304224522429)) (node (lf 10268893319) (lf 139100906021045) (lf 6510338139) (lf 3260747)) (node (lf 55528894308389) (lf 14564335813) (lf 128108608659625) (lf 1597603))) (node (node (node (lf 7231862348606289805445) (lf 138553498501216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3984766962290204639244) (lf 14027432081) (lf 679987)) (node (lf 1543675923) (lf 32988905898004) (lf 14564368537) (lf 3162371)) (node (lf 7969822186296669536392) (lf 581699) (lf 1843297) (lf 3260781)) (node (lf 8412490009117514285188) (lf 1695949) (lf 1925347) (lf 16107462768))) (node (node (lf 13355901063) (lf 12819226791) (lf 14698586323) (lf 1728691)) (node (lf 46732801155093) (lf 1107989974287270038) (lf 14698569883) (lf 3326235)) (node (lf 17593931055118) (lf 14295801989) (lf 15504023779) (lf 13087408144)) (node (lf 1384489) (lf 7315628109) (lf 139104396091597) (lf 13087703092)))) (node (node (node (node (lf 1106053) (lf 876611) (lf 1106053) (lf 1106053)) (lf 6789194545579406164104) (lf 7449731087) (lf 1080995317913796814)) (node (lf 11342520453) (lf 62125695639569) (lf 134704470204565) (lf 16846119099)) (node (lf 117110136283269) (lf 16845856923) (lf 139103322218709) (lf 3178821)) (node (lf 303139) (lf 127008023044231) (lf 61029808136231) (lf 126454038577176))) (node (node (node (lf 4630683653) (lf 123159664394326) (lf 4630683653) (lf 4630683653)) (lf 1532079) (lf 62127843418129) (lf 141303419117745)) (node (lf 44533509398543) (lf 12550840499) (lf 9076798002144061571222) (lf 9445872513900345000124)) (node (lf 14429642887) (lf 16980091061) (lf 6510338127) (lf 3211601)) (node (lf 88253503491431971867082756) (lf 15638143113) (lf 16175145189) (lf 14362632278))) (node (node (node (lf 2617319431) (lf 131956697071716) (lf 2617319431) (lf 2617319431)) (lf 12684992677) (lf 15101206673) (lf 2007267)) (node (lf 10134659219) (lf 6936804533563976614036) (lf 6376104027) (lf 3252619)) (node (lf 12550627475) (lf 1630403) (lf 53332622835744) (lf 3244399)) (node (lf 56627600613383) (lf 1695939) (lf 62129722662989) (lf 11274838056))) (node (node (lf 13745036271623) (lf 16040583343) (lf 14698569875) (lf 16980549813)) (node (lf 10182981059645083369476) (lf 12416622761) (lf 68725987057755) (lf 3162407)) (node (lf 2214797329) (lf 125908377182341) (lf 59930162274341) (lf 125353990062096)) (node (lf 26940786647049) (lf 15906513101) (lf 8855504637150434525356) (lf 125356405981236)))) (node (node (node (node (lf 1204359) (lf 16107044931) (lf 1204359) (lf 1204359)) (lf 8560118009301034123400) (lf 16040730831) (lf 62129856946225)) (node (lf 11342651529) (lf 132503030849681) (lf 9002984002601856041108) (lf 68726792364093)) (node (lf 47830433718291) (lf 8389107771) (lf 16980386013) (lf 3162439)) (node (lf 1351843) (lf 15637995717) (lf 60480052314150) (lf 138548666662936))) (node (node (node (lf 11074084997) (lf 15772336214) (lf 11074084997) (lf 11074084997)) (lf 1053944579064430754) (lf 15101206735) (lf 9445818464107209818288)) (node (lf 2951695242168969052168) (lf 12550824083) (lf 123709622509781) (lf 8188182622)) (node (lf 13745371906056) (lf 4094042145) (lf 6376087639) (lf 3244381)) (node (lf 125905692598437) (lf 1044953874094915720) (lf 1080992019110461608) (lf 15302156388))) (node (node (node (lf 2617434119) (lf 131956831289446) (lf 2617434119) (lf 2617434119)) (lf 15906218125) (lf 1728595) (lf 2023651)) (node (lf 14161240211) (lf 9002857884217955877012) (lf 6376087579) (lf 3350935)) (node (lf 12684894363) (lf 55531042086981) (lf 141302345441441) (lf 3187075)) (node (lf 11745435815) (lf 1925339) (lf 68726792429613) (lf 123156577386536))) (node (node (lf 22541666230281) (lf 62125695688745) (lf 46734814781461) (lf 1135041811574325428)) (node (lf 12147925139) (lf 101716906541208) (lf 68725987057741) (lf 3195179)) (node (lf 6509830161) (lf 56630687883271) (lf 59380406452260) (lf 131951059927056)) (node (lf 26391030841352) (lf 15906611405) (lf 62129856897103) (lf 131953475846196))))) (node (node (node (node (node (lf 286725) (lf 14362894422) (lf 286725) (lf 286725)) (lf 97318121824393) (lf 6376005711) (lf 7449927727)) (node (lf 92919001325703) (lf 26941055115281) (lf 50583239688212) (lf 1024123)) (node (lf 14295441557) (lf 549472143847866394) (lf 123709890978005) (lf 3211569)) (node (lf 6509830161) (lf 13893165191) (lf 9003074085041039229092) (lf 98966247473176))) (node (node (node (lf 873787397950718084) (lf 123159530176596) (lf 873787397950718084) (lf 873787397950718084)) (lf 876603) (lf 14966972559) (lf 62129655382064)) (node (lf 13758505101) (lf 1080961229026328744) (lf 51682885648454) (lf 68726725247036)) (node (lf 5838659591) (lf 68723570810925) (lf 1826911) (lf 3162443)) (node (lf 29140078370853) (lf 15638143175) (lf 9076870067985174806694) (lf 548899))) (node (node (node (lf 11074183301) (lf 15033262176) (lf 11074183301) (lf 11074183301)) (lf 4094009381) (lf 132505178595473) (lf 1007667)) (node (lf 7674638247921714299016) (lf 32988906012708) (lf 14564384921) (lf 17249042672)) (node (lf 6789122479188201341064) (lf 4026925088) (lf 123710025195735) (lf 3178861)) (node (lf 125905692565637) (lf 745551) (lf 1007723) (lf 1335403))) (node (node (node (lf 13355786375) (lf 16913358972) (lf 13355786375) (lf 13355786375)) (lf 12819243183) (lf 5839151123) (lf 2056371)) (node (lf 46732801122323) (lf 12819161239) (lf 14967070931) (lf 3326229)) (node (lf 990895282450497676) (lf 15369609413) (lf 9445746397715736690848) (lf 92368640737296)) (node (lf 127005338427527) (lf 7315529805) (lf 139104396091621) (lf 131952670539816)))) (node (node (node (node (lf 286739) (lf 15302418532) (lf 286739) (lf 286739)) (lf 128105521160357) (lf 7449731143) (lf 132507192058031)) (node (lf 9731907717) (lf 62125695672337) (lf 121510599237781) (lf 1007675)) (node (lf 12147925125) (lf 12819325083) (lf 14832853205) (lf 3309875)) (node (lf 123705863905425) (lf 127008023109831) (lf 9003074085041038983332) (lf 117657945423896))) (node (node (node (lf 4630585349) (lf 15772319828) (lf 4630585349) (lf 4630585349)) (lf 1532077) (lf 53331750412305) (lf 141303419347153)) (node (lf 1140973575) (lf 3557187603) (lf 122610110881991) (lf 139104127525053)) (node (lf 118207768879239) (lf 16980091067) (lf 53332690001999) (lf 3293515)) (node (lf 55528088969221) (lf 14564237449) (lf 16175145191) (lf 14227767331))) (node (node (node (lf 1105927) (lf 126459138850916) (lf 1105927) (lf 1105927)) (lf 11879686309) (lf 132506252353741) (lf 67076786634802)) (node (lf 3422724115) (lf 103916265447589) (lf 15101272217) (lf 3187075)) (node (lf 7969822190145161576584) (lf 680003) (lf 53332690051105) (lf 3309933)) (node (lf 8412526040113556504708) (lf 1679555) (lf 2056427) (lf 16912449571))) (node (node (lf 13356032135) (lf 11745419407) (lf 14295916691) (lf 9224480056518695862450)) (node (lf 46732801122309) (lf 1107986675349635222) (lf 9224371956933029675162) (lf 3178789)) (node (lf 423355958903881742) (lf 15369543813) (lf 8634112179769926238370) (lf 116557896908816)) (node (lf 26940786663461) (lf 6241755149) (lf 139104396091565) (lf 116560312827956)))) (node (node (node (node (lf 1204357) (lf 1925187) (lf 1204357) (lf 1204357)) (lf 8560118009301034123428) (lf 4058707078566841466894) (lf 1080995317913600174)) (node (lf 92919001391241) (lf 7583703057) (lf 9003002018649834406084) (lf 1135045110511911098)) (node (lf 7822230218758660702340) (lf 9224227824150620029082) (lf 15101305045) (lf 3227973)) (node (lf 319523) (lf 8486466157489704943750) (lf 60480052543558) (lf 10201423896))) (node (node (node (lf 4630814725) (lf 125358687682646) (lf 4630814725) (lf 4630814725)) (lf 1925295) (lf 62128917192721) (lf 9445818464107210014928)) (node (lf 44532435656713) (lf 12148170899) (lf 9076770979996205891734) (lf 9445872513899808129212)) (node (lf 1253401) (lf 16980091053) (lf 6510338127) (lf 3293521)) (node (lf 88255274378863047984037892) (lf 1044953874766020804) (lf 132506789388457) (lf 15033172003))) (node (node (node (lf 4764803079) (lf 138553766936676) (lf 4764803079) (lf 4764803079)) (lf 11611185293) (lf 16174948497) (lf 2007251)) (node (lf 14161191059) (lf 9002857885867424759972) (lf 8255152219) (lf 3260675)) (node (lf 14698373275) (lf 1728707) (lf 53332488618016) (lf 3285391)) (node (lf 56628003266567) (lf 1794255) (lf 62129722662957) (lf 13087604776))) (node (node (lf 22541666164743) (lf 16040452239) (lf 8043744303020015894674) (lf 16443547861)) (node (lf 10268876947) (lf 12416622745) (lf 68725718605909) (lf 3211559)) (node (lf 270361) (lf 8412670172895966150788) (lf 59380406698052) (lf 126453501706256)) (node (lf 216195324652584968) (lf 14832738501) (lf 9298240007368015970476) (lf 126455917625396)))) (node (node (node (node (lf 1335431) (lf 16107724912) (lf 1335431) (lf 1335431)) (lf 8560118009301034107016) (lf 14966972615) (lf 62129856716849)) (node (lf 1207006484530044932) (lf 132503030833321) (lf 9003002017000365523092) (lf 68727664902236)) (node (lf 1677910023) (lf 68723570860085) (lf 139103053717709) (lf 3211591)) (node (lf 1368227) (lf 13356277897) (lf 9076870068535266394310) (lf 11274616867))) (node (node (node (lf 13221568645) (lf 131955757547606) (lf 13221568645) (lf 13221568645)) (lf 1417261) (lf 16174948559) (lf 9445818464106941382832)) (node (lf 2951695242168969035784) (lf 1482805) (lf 14564384981) (lf 999534)) (node (lf 17593863946248) (lf 491568) (lf 778331) (lf 3277149)) (node (lf 99517145063557) (lf 1044953874766020744) (lf 1925227) (lf 15435874339))) (node (node (node (lf 4764917767) (lf 138553901154406) (lf 4764917767) (lf 4764917767)) (lf 3288719399) (lf 5839167571) (lf 2023635)) (node (lf 7748434236364146507923) (lf 9002857885867424645268) (lf 14967087323) (lf 3178761)) (node (lf 10805747853) (lf 55531042021381) (lf 9445746397716005191888) (lf 3219847)) (node (lf 11342766215) (lf 1053962173398220994) (lf 110016824881924623630630988) (lf 125355600674856))) (node (node (lf 9739988966106397196292) (lf 3288719377) (lf 51132995510293) (lf 16577781975)) (node (lf 14295408787) (lf 1531963) (lf 68725718556749) (lf 3244331)) (node (lf 794657) (lf 12027664488512300269574) (lf 130307497681061) (lf 138548129792016)) (node (lf 26391030824968) (lf 15906480269) (lf 62129856897071) (lf 138550545711156))))) (node (node (node (node (node (lf 155655) (lf 15033172035) (lf 155655) (lf 155655)) (lf 128104984289447) (lf 7449747535) (lf 7449731119)) (node (lf 10268778631) (lf 62125695672361) (lf 119311307530389) (lf 8389615707)) (node (lf 99516071190661) (lf 12819341499) (lf 139103322218715) (lf 3162419)) (node (lf 10805780625) (lf 15503909063) (lf 8707908163813707907236) (lf 10201096216))) (node (node (node (lf 1089541) (lf 125358553464916) (lf 1089541) (lf 1089541)) (lf 10994736881380318609442) (lf 16040714383) (lf 141303419363565)) (node (lf 13758734477) (lf 1080961229026328720) (lf 51682885648406) (lf 141304224719069)) (node (lf 10268893331) (lf 11658900734477227950124) (lf 53332690034775) (lf 3195211)) (node (lf 55528357437477) (lf 14564253833) (lf 132506789404901) (lf 1597475))) (node (node (node (lf 13221666949) (lf 15772418144) (lf 13221666949) (lf 13221666949)) (lf 7315234853) (lf 15101206733) (lf 811091)) (node (lf 7674638256168252850312) (lf 32988906012692) (lf 15101272277) (lf 17249042656)) (node (lf 7969714099905612644488) (lf 1597507) (lf 123710025162959) (lf 3195245)) (node (lf 125906229436549) (lf 745539) (lf 1941739) (lf 1925283))) (node (node (node (lf 10134610055) (lf 138554572243056) (lf 10134610055) (lf 10134610055)) (lf 11879702671) (lf 102157552558725185994768402) (lf 1859795)) (node (lf 29138736029701) (lf 855785096216887446) (lf 16846151899) (lf 3277083)) (node (lf 990895282853150860) (lf 13758931077) (lf 9445746396616225063072) (lf 98965710602256)) (node (lf 15503515783) (lf 6241755205) (lf 132507057823949) (lf 138549740404776)))) (node (node (node (node (lf 548883) (lf 15435874371) (lf 548883) (lf 548883)) (lf 101716705222793) (lf 5302181903) (lf 132507191861423)) (node (lf 92919001325701) (lf 3288670225) (lf 134704738771093) (lf 16980599003)) (node (lf 14295408773) (lf 16845889723) (lf 16980353243) (lf 3178813)) (node (lf 123156108083344) (lf 118211393151111) (lf 1892455) (lf 123155503644696))) (node (node (node (lf 1409392645) (lf 131955623329876) (lf 1409392645) (lf 1409392645)) (lf 1925293) (lf 62128917192781) (lf 132507057660081)) (node (lf 113261375774854) (lf 11289668610479358230546) (lf 9076798002144061571270) (lf 9445872513900345131228)) (node (lf 14429659287) (lf 12685058221) (lf 6510338135) (lf 3342667)) (node (lf 55528894341157) (lf 15638143185) (lf 132506789404841) (lf 14228414548))) (node (node (node (lf 1006706695) (lf 15301697636) (lf 1006706695) (lf 1006706695)) (lf 12685025453) (lf 123709085556881) (lf 2023669)) (node (lf 3422740499) (lf 101716973625493) (lf 1008925627905638552) (lf 3195139)) (node (lf 7969822190145161560200) (lf 811075) (lf 53332622934096) (lf 3342701)) (node (lf 1368103) (lf 1794253) (lf 1941613) (lf 16912769148))) (node (node (lf 7305658333200028598407) (lf 16040452263) (lf 14698602707) (lf 16980549861)) (node (lf 10182836929063844724740) (lf 1107989974287171734) (lf 1810525) (lf 3227941)) (node (lf 51679194202126) (lf 125908377247941) (lf 1876069) (lf 117657408552976)) (node (lf 22542605918217) (lf 14027432133) (lf 139104127590605) (lf 117659824472116)))) (node (node (node (node (lf 1335429) (lf 1597547) (lf 1335429) (lf 1335429)) (lf 8560081976655523119240) (lf 14027448519) (lf 1076488969238724782)) (node (lf 10268844169) (lf 91882494582086001678942224) (lf 8117540287063797563540) (lf 2072701)) (node (lf 1237015) (lf 1548349) (lf 139103322218701) (lf 3293509)) (node (lf 417827) (lf 14027382981) (lf 60480052543526) (lf 15771828248))) (node (node (node (lf 9463472261) (lf 126458199326806) (lf 9463472261) (lf 9463472261)) (lf 1532067) (lf 12396644407632502292496) (lf 9445818464107210014896)) (node (lf 44533509529617) (lf 1532083) (lf 9076798002144061472918) (lf 9335178535360133824700)) (node (lf 18143619768341) (lf 1135011022429913260) (lf 794719) (lf 3162451)) (node (lf 88255274414894044026257412) (lf 972891882010476680) (lf 15638241449) (lf 15033720928))) (node (node (node (lf 1543626759) (lf 15435915366) (lf 1543626759) (lf 1543626759)) (lf 15906218149) (lf 132506252353681) (lf 2007219)) (node (lf 10403111059) (lf 9002857885867424759956) (lf 6376087635) (lf 3293443)) (node (lf 119859250946194) (lf 1859779) (lf 141302345490653) (lf 3342703)) (node (lf 10846892702916925472774) (lf 1925327) (lf 68727060930605) (lf 116559507521576))) (node (node (lf 13745036271621) (lf 1450033) (lf 1744981) (lf 16443547829)) (node (lf 99516071190675) (lf 12416524441) (lf 53332555767885) (lf 3227943)) (node (lf 6509830169) (lf 1630279) (lf 59380406698020) (lf 9664552976)) (node (lf 26391030841380) (lf 15906480325) (lf 1957999) (lf 12080472116)))) (node (node (node (node (lf 1597575) (lf 16912449603) (lf 1597575) (lf 1597575)) (lf 385069) (lf 16040714439) (lf 62129789829200)) (node (lf 9731940485) (lf 132503030833297) (lf 9003002018649834291348) (lf 68727664902204)) (node (lf 5838675991) (lf 4094074925) (lf 14832804045) (lf 3227975)) (node (lf 1466531) (lf 14564335815) (lf 9076870068535266394278) (lf 11275624488))) (node (node (node (lf 10000375941) (lf 138552827412566) (lf 10000375941) (lf 10000375941)) (lf 3288703013) (lf 14027448465) (lf 9445818463007429755056)) (node (lf 114910844559501) (lf 33538661834789) (lf 119311441764505) (lf 999518)) (node (lf 17593863929864) (lf 491552) (lf 6376054863) (lf 3293533)) (node (lf 125906229469349) (lf 1044953874766004360) (lf 893035) (lf 15436374118))) (node (node (node (lf 4765048839) (lf 16107044971) (lf 4765048839) (lf 4765048839)) (lf 7449485359) (lf 6107603027) (lf 2023603)) (node (lf 1220629) (lf 12819308711) (lf 14832853203) (lf 3211529)) (node (lf 846764701211852940) (lf 11953868503918561476612) (lf 8302034753247350751392) (lf 83572547584016)) (node (lf 15503532199) (lf 1679437) (lf 110016382146554406048989228) (lf 126455112319016))) (node (node (lf 9740061023700435124228) (lf 7583703087) (lf 50583239802948) (lf 2023655)) (node (lf 117110136283283) (lf 4094124083) (lf 12839366271999406669900) (lf 3260715)) (node (lf 2214797329) (lf 12027736546106338197510) (lf 128108474179749) (lf 10200834072)) (node (lf 97318121824421) (lf 8707854109071898083468) (lf 7584211023) (lf 14227767363))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21a61bc852d0949 0xbba435c5210d6d 0xb72173c2e70cbe 0xbaa169c2d30cae) (w 0x6f416942dd8562 0x1a1435f42ef821a 0x21be22e84a690db 0x21c634e864308fd)) (q (w 0xee2439c6430d7d 0x19e41ba48758b62 0x194435a48778cee 0x14c425546b58d72) (w 0x21e607582c68d73 0x161e2c386530b19 0x55a2c6c5f90d79 0x5860b081670612))) (q (q (w 0xc2624f8655092d 0x19c435786630931 0x127e22e8480892f 0x12da43dc6850d41) (w 0xe04258c4b10cba 0xdac24d44b78a8e 0x1ae243fc11310fb 0x179441346b9823e)) (q (w 0x1aba440c82f1062 0x15a42ca48838cb2 0x221e0858498910b 0x1d2a444c75d0e4d) (w 0x132c412474b8eaa 0x1314419488b899a 0x17942c1488d899a 0x22462db8582911f)))) (q (q (q (w 0x1aea449c3870969 0x190c35d48958d0a 0x125244cc4a5112f 0x1174241489b86c6) (w 0x221e33c8886913b 0x6e40df88510475 0xe24258489f8336 0x228e08181449143)) (q (w 0x159a452c3630611 0x179435a48a788a2 0x19cc33887ec9153 0x1c043a1872c9157) (w 0xbb2456c2270792 0x104c44c48af83ba 0xe24012440f881e 0x226629785528827))) (q (q (w 0x1b6c38148b18f1a 0x195425a4703844e 0x22d623484989167 0x15e245bc2b905d5) (w 0x19cc35948b98c92 0x4143f648bb8666 0x17e436048bd8206 0x14843388498917f)) (q (w 0x19e415882d69183 0xbd417b87d09187 0xeec1f783bc918b 0x231e2f586b487df) (w 0xae401248c98a46 0x233633f85a29197 0xccc16b48cf83be 0x19c408882b111a3))))) (q (q (q (q (w 0x104e1a9841291a7 0x23560cd819d0431 0x228246bc5cf0d69 0x6240a348a18a8a) (w 0x236e0c4814c91b3 0x18d246ec68b0d7d 0x19ac17648df8bca 0x191435f48e18cba)) (q (w 0x239634784ec91c7 0x120a473c5170ab9 0x1c0411348e98c96 0x23ae28d88ba8e03) (w 0x19fc1c588cb05d9 0x191416448cb83be 0x23be43984a691db 0x67c478c68105d9))) (q (q (w 0x19cc46848f3833a 0x147c45248d18562 0x23de04b814691eb 0x23e62148071077d) (w 0x173c47dc6850d3d 0x23fe14a834491fb 0x1622480c101029d 0x1a4c336490386d2)) (q (w 0x241e29784a4920b 0x14bc484c17d0aa1 0xf2444487509217 0x7da486c6091113) (w 0x5f41a1490f8346 0x244e3ac86d09223 0x17d248ac0110dfa 0x245e2c1858904ae)))) (q (q (q (w 0x246619583310475 0x244c394491b85ae 0x1ca2489c3c90022 0x19042bb491d8eb2) (w 0x24860c28554923f 0x154a491c5ef0b05 0xcd411d49258a6e 0x6ac2bc432d865a)) (q (w 0x1b6636d86d8924f 0x15d236dc2b501b9 0x19b2494c47f0c8e 0x2341df492b856e) (w 0x24be07d88d0925b 0x8ea498c1ab03ed 0x4344684933856e 0x24de292886c926b))) (q (q (w 0x19b249cc6850d39 0x14dc35f493b8d1e 0x24fe0d182c8927b 0x1a7a4a0c1ab0af5) (w 0x2bc06349438bae 0x1b4c3688010928b 0xb2432584808da3 0x251e29b85508da7)) (q (w 0x24124a4c07b0279 0xc84350494b88de 0x253e08b8138929b 0xbaa4a8c3e90d39) (w 0x24ce0ce81e31266 0x19b24a9c2b105a9 0x8ec49982b7061e 0x1fe24aac1e3033a)))))) (q (q (q (q (q (w 0x245411349578562 0x25662e7869c922b 0x3ac4adc645058d 0x89a4aec94d0642) (w 0x19042ba46fd8dfa 0x1ca639483c892bf 0xca619783290475 0x258623f86430d41)) (q (w 0x22ec4b1c66505b5 0x259e148893092cb 0xb224b4c25305ad 0x27c0b3496b81d6) (w 0x25be0bb892492db 0x120a4b8c5f10b09 0x1b2c008497386b2 0x47c09c46cb8d9a))) (q (q (w 0x25d622e89068d9b 0x25de0c9819712d5 0x4e24bcc35908fd 0x14bc2a8497b81be) (w 0x674158891a92fb 0x25fe1b985889237 0x1a824c0c0e7027d 0xdcc18449838c8a)) (q (w 0x261e29b886c930b 0x19b24c4c52f0fb1 0x1a8a4c5c46d0572 0x22c06146a38d0a) (w 0x263e0a98338931b 0x12ca4c8c5210931 0xc44336499388d2 0xc9434f43118626)))) (q (q (q (w 0x27c4c645d78bae 0x265604d814e931b 0xd124cbc1170951 0x36423a4999851e) (w 0x26761ac83089337 0x1afa4cfc03b077d 0x19242bb49a18a82 0x19b24d2c2c91347)) (q (w 0xf6c2e588191336 0x93416a43db8b9a 0x266e12886b10cca 0x16ea4d3c5f90d75) (w 0x13041db83bb08a2 0x8a411683389353 0x11bc2a284ae9357 0x4c423884b4935b))) (q (q (w 0x190434e49af8d02 0xbb24d9c5751363 0x18524dac06b00da 0x181445649b7883e) (w 0x13bc2ae49b98c06 0x26f62b5859e9377 0xbac4da826b03d1 0x26fe09784b505da)) (q (w 0x41c0a7803b05b1 0x270e2fc85949383 0x16524e2c5f90c41 0x111c2b349c78c82) (w 0x4bc47949c98a2e 0x151c2b249bf937e 0x24448049cb8882 0x273e2e8869e939b))))) (q (q (q (q (w 0x27460a680390291 0xb4a4e9c4ef0611 0x146c35949d58206 0x27662f286b093af) (w 0x20a24edc6b110c9 0x21b24eec82f0bf2 0x17e42cb49df8a82 0x278e03285a093c3)) (q (w 0x21ba4f2c10b0935 0xfcc2b349e78a82 0x1b6636c801093d3 0x16824f5c5450961) (w 0x27b62b585a70cfa 0x45c09789e71075 0x27c60f382ec93df 0xb624f9c3070671))) (q (q (w 0xba24fac677038e 0x9ac17649f784de 0x8ec4fcc2b105ba 0x165a4fdc6590d22) (w 0x19fc16e49fd8ad2 0xb744fc89f293ff 0x28061c583bc93e7 0x1dea4b4c96905b1)) (q (w 0x1662501c291051e 0x1a0c35b4a058ad2 0xb5a504c5cf140f 0x19b24f9c2b113e6) (w 0x144c24c4a0b81aa 0x179c1b28582941b 0x28462b5859c941f 0x1c52509c03d0935)))) (q (q (q (w 0x24761b083c9123a 0x66c02082550395 0x1a562e68694942b 0x184a30bc5c90c2d) (w 0xd4c1ca46138b92 0x15b61ab856c872b 0xdd223ac35508e9 0xd4443b437586a2)) (q (w 0x12de26084b690ef 0x18520f4c19d03d1 0x171c2f946158b92 0x17d62e385f48be7) (w 0x7220e5c19b0395 0x66c0e641c98336 0x26de2e489b6839b 0x178a2eec5bf0bb9))) (q (q (w 0x16fc2f045e38b7e 0x177e2df85de8bc3 0x7620ebc19503ad 0x65c15741d9832a) (w 0x119e1a68466855f 0xdf21b0c34906c1 0xd2c1bf437d8696 0x6ce0c981b286ff)) (q (w 0x18221afc34906bd 0x64c0da46098b82 0x6de0c981b6836b 0x25c2481c6751205) (w 0x61c4c649718cde 0x25fe33a897e931b 0x266a4f2c67913c9 0x19fc499499b8662))))))) (q (q (q (q (q (q (w 0x232e1a988ca9267 0x246a207c53f081d 0x17044dc491b8ce6 0x255633f89549373) (w 0x4236bc6d70021 0x1b5400846cf8d9e 0x1b5637c82268023 0x89a37cc6fb044d)) (q (w 0x1c2415742278dfe 0x1bfe38582ae8df7 0xaba384c70d055d 0x1c941e442af8e0e) (w 0x1c2e39383c88e0f 0xf22386c72b0791 0x1cbc1e447258e5a 0x119e39b84668793))) (q (q (w 0x1c6a379c75b0de5 0x1d6c36a471b8eb6 0xabe3ad82ae8dab 0x119a383c75b0e0d) (w 0x1d743a344678eb6 0x1b3e3ae86ce8e4f 0x1c2a37cc75d0df1 0x1d64377470b8eba)) (q (w 0x1bde3ac86f68ddf 0x1c7a38ac7590e29 0x1d6437d471f8eb2 0x463aa80108df7) (w 0x1c32113c755044d 0x1d0c370470d8eaa 0x1ba63a186e88dc3 0x1c8238bc7430e2d)))) (q (q (q (w 0x1d0c39a47218e86 0x1cb63a1873e8e57 0x1c9236bc7430dad 0x1c4437547258e86) (w 0x1b9638886e48dd7 0x92388c8190049 0xd5401243d387a6 0xd461a8802486ab)) (q (w 0x92397c7a70049 0xd1c0124735902e 0xd4e1a98024868f 0x921abc3570049) (w 0xf6401243cd879a 0x1cde3ea802487b3 0x9239fc80d0049 0x208401247439002))) (q (q (w 0x1d5640e80248e8f 0x923acc8050049 0x1e24012475b9022 0x1e2640480248ebb) (w 0x923d3c7eb0049 0x8c1ee40258ed6 0x1dae3d583dc8047 0xf7200cc01907b9)) (q (w 0x1f1c3b5401f803e 0x1c463e3871087bb 0x1cba2b6c1a10ad9 0x1f1439a472f8322) (w 0xd1e3d483468e6b 0x1cda1abc1a106ad 0x1eec39f47378f3e 0x1d0e3d787428e7f))))) (q (q (q (q (w 0x1d523a3c7cf0e8d 0x1ecc3ac47558f96 0x1d6e3df875a8eb3 0x1e223aec7810eb9) (w 0x1e8c3d3476b8f6e 0x963b180248f13 0xb9a3b1c6731335 0x1a044df47a79266)) (q (w 0x1f560d589a48f57 0x1fae35285cf0b15 0xc2424d84ef0cce 0x22e416248018cea) (w 0xdac1aa48058356 0x144c24c830908da 0xaac48a48098ce2 0xb1c0d4880d855a))) (q (q (w 0xda41df48118596 0x72a40bc4510b66 0xb644b488198076 0x11441b683be903b) (w 0x49c1a848218b66 0x268c16248b98256 0x266e33f85a09267 0x96435949a583be)) (q (w 0xfdc33189bf8be6 0x125c33884990612 0x11442dc83bc892f 0x1fec2fc87f4942f) (w 0x286e14a83429433 0xd5250ec1bd05b1 0x1aba50fc8e103ba 0x11042ae49bf937e)))) (q (q (q (w 0x288e23683509443 0x289609581270e6d 0x289e09581270f11 0xb12514c1df0b3d) (w 0xd6424e4a2b8356 0x28be25e849a945b 0xd7a518c04505a9 0x28540b34a338e26)) (q (w 0x26c64d88576946b 0x244e230845f1225 0xb1a51bc2570be5 0x256c35048e991d2) (w 0x7440e9891492b7 0x28e62fb8620922b 0x60c51dc2910685 0x28fe03880c8947b))) (q (q (w 0x1d0a520c52911b9 0x198c25a4a4381f6 0x291e2958550948b 0x292636a870f064d) (w 0xd12525c1830685 0x17043104a4d8522 0x64c0fb4a4f8b7e 0x1d342f14a51832a)) (q (w 0x46409c4a538e4a 0x37c2414a5581c6 0x29660b8894e94af 0x291a52dc4f108fd) (w 0x68c16d4a4789e2 0x6b41af4a5d81be 0x140a52fc5750aee 0x1262530c7070e72)))))) (q (q (q (q (q (w 0x29960888a63897a 0x299e23486730a42 0x270a44dc51d1135 0x2340644a698ad2) (w 0x13bc2404a6b813e 0x173c30f4a6d8d6e 0x24f6346893c94df 0x29c603a811d0279)) (q (w 0x1ee223cc4790c99 0x29ce0c981990aee 0x15d253ac5f90c3d 0xd3c405881f0ba2) (w 0x13e42aa4a778692 0x171434f886294f3 0xac416d4a7b8b7e 0x11a433c8a6494fb))) (q (q (w 0x29fe34486a094cb 0x24e243fc67910fd 0x7442cb4a818ba2 0x97c35e4a838bfa) (w 0xd341a4847e950b 0x2a2612f86c0950f 0x7e2545c0df027d 0x2a3603a813d00b6)) (q (w 0x1c2a547c177128d 0x2a4621c8733148e 0x16fc38387450bc1 0x1aea54ac2431527) (w 0x2a5e32085690c12 0x10e4398c7070e61 0x19f41c384ae9533 0x2a7612185e09537)))) (q (q (q (w 0xcc1af86d90e31 0x12f42594a9f8692 0x170c2bb4aa188d2 0x2a9637d86fc9547) (w 0x1d1a553c6090d79 0x7e2554c1330262 0x1a92555c1950326 0xd6c4944aad8482)) (q (w 0xc6c53f4aaf8bb2 0x17641f089b294ff 0x2ac60bb85509367 0x27f2559c05d0b31) (w 0x4fa55ac25f04ba 0x15da55bc07901d2 0xd6c4894ab98ad2 0x2aee5438481090a))) (q (q (w 0x2af620584110b29 0x15e2559c05b1565 0x15d255fc1ad0066 0xfac2bd4ac18ad2) (w 0x38c2814ac387ce 0x1ca438686d10e7a 0x2b1e2348a62958b 0x15d2564c33314f9)) (q (w 0x2a5252fca5f08fa 0x1d445534acb87d6 0x2ae432085c30e16 0x1d3a553cac30aee) (w 0x2a762df8a9d0e06 0x2b362e285c10d75 0xcfa567c6410d75 0x37c53e8ad1862e))))) (q (q (q (q (w 0x60c0d181f3027e 0x2b565208aca95a7 0x15dc56bc6410d7d 0x101c3604ad595aa) (w 0x154c5698ad595aa 0x28f4339853715b3 0x297a56dc183151e 0x1a3435e86090ad2)) (q (w 0x1ca445687510e2a 0x19e45634a5f8e16 0x37c52f84f71062 0x2b2c55381f3027e) (w 0x60c27784d30a66 0x1f34431828304f2 0x2b7634686be958f 0x22b42ba8407159d))) (q (q (w 0x291c23e8add153a 0x2b4c09f86791062 0x154c1f18ad503e6 0x2b6c43187cd158e) (w 0x9e40c18a8f147a 0x24f454e4ac78506 0xd241a783c30aea 0x9e41418ac70f4a)) (q (w 0x11f454f4ac7947a 0x2b4e1f58574959f 0x20c24b2c67312c9 0x115431c4ad58cf2) (w 0x2b7e1c3859c95b7 0x5ba570c5691565 0x1b4437e833f0602 0x173c357430194e2)))) (q (q (q (w 0x154c20386ba95c7 0x16fc5514ae58a66 0x176c120869e9547 0x170c157864c95cf) (w 0x1b8c2338707044a 0x4f409f80cb01e6 0xcfa079c1f3035a 0x2b940798aa70d36)) (q (w 0x13ec27c82bd0306 0x3ce3428a8509e6 0x1a7a157ca650ffd 0x10242a9446792be) (w 0x1b641e485350602 0x1241a844098306 0x2ba62b4864c92bf 0x2b9a575c31b067d))) (q (q (w 0x3ca48fc5db123e 0x13bc56384f9055e 0x209a079ca3d151e 0x13bc07984f914ca) (w 0x2a3452e813e855f 0x4642044a5d80ea 0x2adc40587b9109e 0x2ac29a83008813)) (q (w 0xb6c22a8a15018a 0x1c406f8ac501c6 0x2974204813d0272 0x9e41418773156e) (w 0x213c13b81eb051e 0x13dc339880b0f72 0xac442a833309e2 0x5dc42a8a67104e)))))))) (q (q (q (q (q (q (q (w 0x28f40798853055e 0x8c00f873e8157 0x2ac54740f38032 0xabe1218aac8157) (w 0xc060d6807903f9 0x102623484bd1125 0x2b52055c0ab0685 0x44424e4a5d8ce6)) (q (w 0x2aa546c46914cf 0x28d453e40ab82ee 0x257e0cd895e946b 0x24a2556c31710f5) (w 0x1afa494c3e107ca 0x1a3435e4ac78a66 0x2b9e011835295ab 0x21c61f083e510e1))) (q (q (w 0x2bb6392874d0bbd 0x1ca23abc7570c11 0xa0c3804aef8e3e 0x2bac1a18af184f2) (w 0x13ec2798ae50e4a 0x297c09f4af38d0a 0x9e454a8aa703e6 0x44456441f38506)) (q (w 0x297e33c8ac30346 0x2b64269853303e5 0x297c0f9c34315e6 0x200c3d88af3107e) (w 0x167a52fc6791072 0x251a54ac60d03c6 0x2ac41a8a3d14be 0x20fc33981f294bf)))) (q (q (q (w 0x200c3d884f909ee 0x101454c41f39072 0x15442aa8929051e 0x208c52381f30686) (w 0x20e44018a3d14be 0x20fa055c0ab106a 0x7c3ac41f38a42 0x297e41d80230032)) (q (w 0x12d2055c1770155 0x2a9e34083890266 0x11fa561cadd1159 0x1a4435b4ac988be) (w 0x12f42348a9a95b3 0x2bce1e585489537 0x16b457ac3870779 0x2be634886b095ef))) (q (q (w 0x154257dc4071531 0xce41744afd880a 0x295455b86d095ff 0x7c4af4a7194e2) (w 0x2c0e088849a9603 0x2c1629985290e49 0x2c1e29985290e51 0x2c2630583830b45)) (q (w 0x154252dc45f14b5 0x10c42aa4b0b89f2 0x67c0cd82d48863 0xe041c48ae685ab) (w 0x8c00f875495cf 0x3fc1a94b0d90c2 0x2c46234887e961f 0x1a72589c367077d))))) (q (q (q (q (w 0xe1c2584b158d0e 0xfbc1ba83ba962f 0x115404683bc87df 0x2c6e19982da9633) (w 0x2c7604184550779 0xed22b6c5cb0ad9 0xed258fc3bd007a 0x3fc24d4b2186ea)) (q (w 0x28c651882d69647 0x2341b3844b076d 0x2c96270869486cf 0x15dc4fe81ed0c41) (w 0xe2409984b0964f 0x2cae23883549653 0x2c9a596c375076d 0x1852593c5690bf2))) (q (q (w 0xbcc3ee4b2f8836 0x2cce13e83429663 0xd0a59ac11105b5 0x2a1c3ff4b37956a) (w 0x2af655e85529673 0x155259dc05f06f9 0x100c2ca4afd95fa 0x2af655e8b3d880e)) (q (w 0x6ca59fc2890689 0x152c3634b41848e 0xd7407484849687 0x2d1e2fb8596968b) (w 0x177a5a4c3210d3d 0x72a2efc6d50e8a 0x40c16b4b4b86d2 0x2d3e21d8564969b)))) (q (q (q (w 0x19e2128067015d 0x10960488107029d 0xc225a8c6c30d5d 0x17943574b538a26) (w 0x27c633f89f096ab 0x52a4f1c06313c5 0x12ca5abc2ed00c6 0x238425a4b59825e)) (q (w 0x21c1aa4b5b825e 0x2d7e29b88be96bb 0x2d860a48061029d 0xee25a5c36b1695) (w 0x1c4c1b04b638852 0x25a40e54b658d96 0x2da6235849c96cf 0x1cda5b5c67905ad))) (q (q (w 0x22625b6c0f50202 0x22c0a24b6f82fa 0x9cc4fb4b718202 0x2dce23484b493ef) (w 0x7a25bacb4b0611 0x17fc35d4b7780d2 0x15e41238a9296f3 0x103e207841496f7)) (q (w 0x125220ac4690929 0x2dd25bec4c706d2 0x12ec45a4b75898e 0x2dfe08f89e6916b) (w 0x18fa5c0c5130d69 0x4cc5b94b8388a2 0x13cc2938550970b 0xc8c1578344970f)))))) (q (q (q (q (q (w 0x2e2634286bc855f 0x12025c5c4510ac9 0x120a5c6c4d309ae 0x2e3e1a4834d01d6) (w 0x12625c8c6850c99 0x24025c9c495008e 0x13e45434901811e 0x2e5624187fe950f)) (q (w 0x2e5e1a7834d1721 0x1572443c4c9110d 0xc225ccc4510982 0xd1a5cdc10f06d6) (w 0x62c2af4b9d821e 0x1b0c22b8562973f 0x2e8e04b87689743 0xb4a5d2c3830b39))) (q (q (w 0x241a5d3c2f9037e 0x157a5d4c34d0696 0x2b7a5d5c5470876 0x5e41a14bad8cfa) (w 0xd1a5d8c28f175f 0x11045d9c0230032 0xd3c1a48926976b 0x2ee612b81c8976f)) (q (w 0x52a400c3691001 0x12a44014bbb8136 0x224e33e8892977b 0x12725dac44d1769) (w 0xda424d45818b02 0x2f06502880e977f 0x2c82435c67110d5 0x13042f58b21963e)))) (q (q (q (w 0x28325e1cb8308a2 0x17bc35b4bc58ce2 0x59c01b8146978f 0x107425a40378202) (w 0xa3c1a14bc98966 0x2ed640a8bb49797 0x12ca5e6cbb70fa5 0x12c25e7c4af00d6)) (q (w 0x1a425a438f871e 0xd3c1a589c297a3 0x19ac35582d697a7 0x132c08589e50612) (w 0x28be2348a2e8d57 0x226a5dfc675177d 0x11a425e889b8ce2 0x19c4082899097ab))) (q (q (w 0x2f5e23484bf1323 0x153a5ecc43d077d 0x2e3c3f44bdb8852 0x2f7633886730ffe) (w 0x1ad25aac66f16a9 0x111c2af49e993d2 0x111c1b283b697bf 0x2f8e2fc8b8897c3)) (q (w 0x1134220801f1769 0x179435785670d1e 0xc225dac8150d86 0x2f9e0858be586d2) (w 0x3dc15a847101b9 0x228400f4be98252 0x11b424c48a1896e 0x2ece00f8bb297d7))))) (q (q (q (q (w 0x2eca57cc5e515f1 0x4b41c74bb3902a 0x244410438f8a8e 0xe245f088a097db) (w 0x2efa450c087025a 0x15144724be188da 0x276633789d891cb 0x2fbe2a285471765)) (q (w 0x168a5f8c09b0779 0x250a5f9c67d070e 0x3e41a349438646 0x2fde148862297eb) (w 0x2e725fcc3210589 0x11c44494b9d81fa 0x2fd60848bf497f7 0x22a25fec09b1039))) (q (q (w 0x23e42aa4bff8666 0x148424a48f9827e 0x16cc1b483b49803 0x18da601c381087a) (w 0xe0c1de4c058c1e 0x21c20c83b68707 0xf4a603c12d0962 0x14945ed4c09810e)) (q (w 0x51a54dca9b15ee 0x23c1a34bdb810e 0x132c5f34c0b810a 0x10561b4841497cf) (w 0x2ecc4d78c090775 0x302640a87a915ce 0xd1c15c80f501b9 0x11bc2598aa709d2)))) (q (q (q (w 0x302609786811812 0x12cc579c3cf15e5 0xd1c238812f0d02 0xefc1dd84470712) (w 0x2ec43b44c099812 0x302404d80970fa6 0x303623784b29813 0x1a042238bb317de)) (q (w 0xa3c22a876897df 0x17e40be83431036 0x1f4c1a7834b0b2a 0x201c1c3880f05ee) (w 0xefc1dd841717de 0x52a5f7c12f0122 0x30240488bef0202 0x42c5ca4bef825e))) (q (q (w 0x30260c38768972b 0x199c2c48bb90b05 0x11441df4bb98caa 0xd341a58996981f) (w 0x30462a084a4932f 0x304e401834d0696 0x37c5ca4bef97de 0x2f825cac349069a)) (q (w 0x21c0a64be181f2 0x4ac5ab4c158256 0x305e0c4814896af 0x16cc40d8bd3101d) (w 0x2ef25f7cbef0b52 0xd2c5dec117025e 0x6244034c19869a 0x307626288029837))))))) (q (q (q (q (q (q (w 0x30865f78c1f9752 0x130c608cc111005 0xd2c61088071847 0xd0a5f7cbef069a) (w 0x22a2610c14502e2 0x1a041784c258d86 0x2f060ef8bc0984f 0x2f343f44c29839e)) (q (w 0x2eca615c2f505ee 0x107418484dd0a3e 0x4bc23484b3096a 0x2ea440184bf0d02) (w 0x125426e85489767 0x2ecc5fa89b50cae 0x11a425984b5083a 0x4bc340854b097e))) (q (q (w 0x202c5d488031856 0x26c5e6441d97de 0x207c46887e89767 0x120c5438bb701be) (w 0x2f363ff8349069a 0xd2c5e68bc10fa5 0x9dc6104bc1839e 0x15e406f81a30426)) (q (w 0xbb415c8c0b0906 0xd345e68bc10fa6 0x10743ff834f0692 0x200c615812f0d02) (w 0x10765f7880b1752 0x202a5e0c10313e5 0x306a5d9cbef1766 0xc844024bcd883a)))) (q (q (q (w 0x2ecc0a64bf58fa6 0x2edc3e982f7179a 0x4bc5d9cbef1016 0x144c3388494979b) (w 0x200c4cb8bb29817 0x107440384cd179a 0x265e0ef82ec883b 0x2ece085867905b1)) (q (w 0x193c1948c1913f1 0x15e40d182d305b2 0xd2440a87a9172a 0xac45f7880b069e) (w 0x107620e87e905ea 0x2834277887b103d 0x22e44f9865d110e 0x2ecc16b8049062e))) (q (q (w 0x10743d4810b0cf2 0x1945ad48878562 0x10725cac68100c6 0x1a5c53b4bcd86d2) (w 0x2fd43f44a77979a 0x2fbe1a482f505ee 0xcf25fac34b1851 0x2fd410a8c1b84ee)) (q (w 0xd3c1a485790346 0x206c5db87d30b72 0x221a53bcbef14ee 0x200c5d488070992) (w 0x42c33c89f30d02 0x221e5f78a770fd2 0x230a4c9c6811325 0x11dc19087e9117a))))) (q (q (q (q (w 0x221e5f78887062e 0x221e4438bcd1015 0xd341a58bd71821 0x22e2443c887103e) (w 0x10743d4888706d6 0xac433b82d8910f 0x5241d681449187 0xa3c60443ad883a)) (q (w 0x37c1d681710686 0xd241a68c190906 0x52a1d6c8870ffe 0xeb43e9809b183e) (w 0xd2c24180df177a 0x221c3ff8349069a 0x6fc07b82d8875b 0x2ff40a5441d8cee))) (q (q (w 0x201c2668c1694ef 0xd3452b8c19075a 0xeb644387ff0692 0x10c023801502c1) (w 0x2ea60c4814494af 0x2ed25dbcc2b0759 0x11fc277834b1846 0x1ffc1a683490312)) (q (w 0x2edc405866f110e 0x7dc161833c976b 0xbdc3e9800b03b2 0xbd43f483490906) (w 0xd3444387ff075a 0x178c310400b8de6 0x2f4c005821f0c02 0x1f4c1488bb70786)))) (q (q (q (w 0x2ed440d83ad05ee 0x140439c873d0e96 0x11fc1e383c3103e 0x1ffc1a68349100e) (w 0xa4419e400b910e 0xc8417b87d3078f 0xeb417a87e90016 0x9e414185de8de7)) (q (w 0x1a14155869f067a 0xf0c40987a5172e 0xc845db82f70fa6 0xeb417a87e90016) (w 0x2e8c0a3400b8de6 0x120c06f8171030a 0x241c401812f0692 0x1ffc005834d0696))) (q (q (w 0x200c2628343110e 0x2c1a6834b120e 0xd2c4838c1c8787 0x61c47b834d0016) (w 0x4bc1e1828f0ed2 0x120c06f89071006 0xd241a6834b0016 0x1ffc1d682f70fa6)) (q (w 0xbfc552400b910e 0x3c40987a5067e 0xf0e17982d6875b 0x230a2efc4bd1825) (w 0x1da2379c2f3037e 0xa0c14d81fd00f6 0x8ec1d583ad0c72 0x1a0c34885830c9a)))))) (q (q (q (q (q (w 0x16cc2f286b70cc2 0x13bc1a788150f52 0x70c0d181831672 0x2a1c40f833305b6) (w 0x1bcc3e984c1100e 0xd2424180df1826 0x1fa433b82b1069a 0x1e1c2ef87ff171e)) (q (w 0x2f4c40d43ad8016 0x16540e885f7075a 0xd2c37987d30b32 0x37c5c787e9069e) (w 0xd2400587870906 0xeb61a685df0ffe 0x2c3c38bdd1635 0x1304403474b8562))) (q (q (w 0x68c3a5881f150e 0xeb440587698af2 0x2e3c3f48c13069e 0xd341a4848301be) (w 0x177c3ff800b0f0e 0x304c1a78768875b 0x120c06f8b8f0fd2 0x2c3c3834d0692)) (q (w 0xc523b4c5df0ffe 0x8ec1a3869102a6 0x1d2c16f81c3038e 0x79c40f83291236) (w 0x201c2d08a8703c6 0x15ac26085a9070e 0xeb440787691016 0x1fa4158848301be)))) (q (q (q (w 0x1a042ef87ff171e 0xd3440a87a91826 0xeb600587870692 0xeda2efc321067d) (w 0xfdc1ba474b811a 0x1d0a3b4c3b5163e 0x20b400f80190046 0x12cc1c98b2a9027)) (q (w 0x1d0a443c67d0962 0x25d248dc0f50202 0x1174254497586f2 0xfac26983c8954b) (w 0x102633e84089657 0x722495c67f1255 0x9840eb4b398092 0x26925d1c5950b32))) (q (q (w 0x44416c4bb58ad6 0x8ec1968ad8976f 0x39407686d895b3 0x2f3627c8960977b) (w 0x6400f80230eb9 0x11bc4724bdd8f2e 0x111c00f48e58a0e 0xc1c11d4bef8876)) (q (w 0x218400c8b0c97eb 0x203640682c6961b 0x129a20ac6750829 0x25c0a24bfd823e) (w 0x4bc26184b09813 0x2ed62d58bb49823 0xc9416282470d49 0x3066297886e9827))))) (q (q (q (q (w 0x1e840c9819717f1 0x544059816e97f3 0x61c37387610686 0x291c20183e30e1a) (w 0x11742528b6f0aa2 0x1f043d28223001a 0x150447742238a62 0xb5c069872e91df)) (q (w 0x1cbc08389f4983b 0x307e158812b024e 0x312610c10d0e5d 0x29ca062c0c702ba) (w 0x2f020aec7b90ba2 0x57617a815d183e 0x1ef25e0c12f0969 0x16a43e489e193c2))) (q (q (w 0x308e0cc81950b66 0x1eb43d5845d0f61 0x1f244f285b90b5a 0x29cc2bc85d106b2) (w 0xac40c98c230f72 0x1a14326845b05ea 0x7a23d5c1970332 0x12e42d385b5136a)) (q (w 0x21b40ae85250f92 0x1ec434089f905da 0x193422d82b108ba 0x19dc0cb81990d0a) (w 0x21ea0aec2f5183e 0x279618b849d09de 0x42c5d982d70afe 0xac433b815d0f5a)))) (q (q (q (w 0x1a14326845b05ea 0xb5a0aec1970332 0x15fe33c810b13ca 0x1eb422e84c50f61) (w 0x1ee42bc83590afe 0x1eac326845b02ba 0x6640c9819705ea 0x26a20aec6850562)) (q (w 0xddc3da807106b2 0x1ef42cc80ab03f2 0x1f242dc85ad0f3a 0x1ee453985790ba2) (w 0x193422e87b11846 0x6640c98197032a 0x118c1be457f8d0a 0x165c2cc86030e0e))) (q (q (w 0x1c4c2d6871b0f7a 0x17642e8835f0f92 0x19343dc8a730af2 0x140cb81951846) (w 0x1e940cc81930012 0x1dfc2bf86850f82 0x44c50e415d82ba 0x4cc457457f8cf2)) (q (w 0x22be25e8b108f57 0x27824d4ca311839 0x27860cc81950b62 0x1f22469c2f311a5) (w 0x1b7a4f0c5b913c2 0xfa403e85e10e4e 0x1f63dc8a730af2 0x7e4148828f1846))))))))) (q (q (q (q (q (q (q (q (w 0x24002819514a2 0x57411081990326 0x10e236fc9e10f3a 0x1d343de872b157a) (w 0x154c3e485e10b5a 0x8840cc81830522 0x6540fc807b14a2 0x13bc50347278326)) (q (w 0x14bc1f4872693cb 0x1ee405585790aee 0x27843ce86df1846 0x1b7e0ae81990326) (w 0x173c3de8b470c75 0x308c3dc85770b5a 0x1c9e0cc8193032a 0x64c004800500f9))) (q (q (w 0x1c9a03ec2210332 0x9dc147876108ae 0x5743e686c314a2 0x29420aec6df0f6a) (w 0x5743e482218522 0x5744f0879c82bb 0x4ac093872e82bb 0x10a444c87b48dbf)) (q (w 0x5141dc84cd02e2 0xd641bb809b14ee 0x64c0ca85790b32 0xbcc0ae82b10332) (w 0x1ef434087b10c9e 0x40c37987b90cfe 0x1b7c0838a1c8e4f 0xbcc158864f0e4e)))) (q (q (q (w 0x15fc4f387ac8e4f 0x45c09786df0f62 0x2fd244cc2f30562 0x23c169821d049e) (w 0x93e3e18191037a 0x6444f0c32905a5 0x1c9c44c89f90f86 0x195406e4a0785e6)) (q (w 0x6e411d830d13e6 0x644127872f140e 0xb744fc815d0f86 0xac444c82ed03ba) (w 0x1cba127c2f30e4e 0x93c503c0f7020e 0x1c9c44c82ed03ba 0x4fa127c2f30562))) (q (q (w 0x3ec610472780e2 0xbcc15882ed03ba 0x6f401c82189133 0x2c4647787b0943b) (w 0xb9450e872f0266 0x34c08b82f302ba 0xba40348c2085cb 0xac444c80d305ca)) (q (w 0x47c477406985e6 0x226634087b105cb 0x1a6127877f00d2 0x1eb43e6845d1721) (w 0x93c172877e943b 0x1cbc0de8214849f 0x27e4174813104ca 0xbcc3d5815d03b6))))) (q (q (q (q (w 0x278210ac2b10d02 0x4c43978b47837a 0xbcc3d587c30322 0x1ec410a82b10d02) (w 0x2d1a5fac069049e 0x85403487c30322 0x2d1e12787b105e6 0xc3411d81b913c1)) (q (w 0x2d1c397847101ba 0x1eac10a8bf505ba 0x64412787b10d02 0x1a417982b10f86) (w 0x21b446887cc80d3 0x85634087b10a82 0x279c3d684cb10fd 0x1dfc09787b10dbe))) (q (q (w 0x93e10a89f9022e 0x21fe22d8541094d 0x4bc3d88117049e 0x93e10a89f90efe) (w 0x1d843e48455077d 0x1c403d829106b2 0x64c09e8a510af2 0x18e24f0c1750332)) (q (w 0x13044f049e788a2 0x1ed43dc811702ba 0x4c439789f50156 0x8544fc87b10266) (w 0x93c034879d0562 0x26f60f189bc849f 0x27e44f0c11711dd 0xcfa10ac24f042a)))) (q (q (q (w 0xc5c3bf824f82ea 0x194c39789a9020e 0x168c2cf80d300d6 0x19fc0f189f713f2) (w 0x168e10a815d0562 0x1f244d4cadb0ec1 0x29cc148828f0b9e 0x9962b7826514a2)) (q (w 0x99417481e11841 0x27dc034879d02ba 0x8544fc80d30562 0x27de0ba813884cb) (w 0x9943dc8c1f0efe 0x85406f89f9022e 0x1ba44cc89904cb 0x7e42cc807106ee))) (q (q (w 0x1b7c39782e704e2 0x22643bf80f7020e 0x8540cc8193032a 0x1a43ce85a30f7a) (w 0xee422a87c880df 0xd641bb85f90ec2 0x16642cb807100f6 0x65422e81f90906)) (q (w 0x1cba44cc1990326 0x22643d6811301fe 0x1bc0f08a070efe 0x1ef413286810f62) (w 0x57410a80df0b46 0x15da037c0690f3a 0x18e43dc81e18b9e 0x1d843068455137a)))))) (q (q (q (q (q (w 0x9dc148828f0f92 0x19fc0cc819314a2 0x852132c7bd042b 0x856034879d02ba) (w 0x168e03482210f39 0x18f41de84c10d8d 0xddc2fb876108aa 0x165c13b828f00e2)) (q (w 0x65452881f90b32 0x26a244cc1990326 0x17945288277051e 0x1a43ce815d0156) (w 0x1ee24d4c2f50efe 0x18d42e785e51572 0x26a43da86c30326 0x1ef42d187c91132))) (q (q (w 0x1e7403787b1042a 0x1d8422a815d00d2 0x29442cb828f0bee 0x168c3e48199032a) (w 0x1a43ce82150f7a 0x17941b48a1c80df 0xee42e78ab90f72 0x1f243b084550c72)) (q (w 0xa3c03883770bee 0x16642cb82770522 0x65c0ca8a5103f2 0x57410ac1990326) (w 0x99403780690f3a 0x1be034879d02ba 0xd94238893b0045 0x17942c2858312be)))) (q (q (q (w 0x160c277895884cb 0x1eb43da836916fa 0x1aec22d845d0a5e 0x65c2fb86850c9a) (w 0x1d822d1c56b0332 0x40c0a28187051e 0x6540fc807114a2 0xbd4034879d0326)) (q (w 0x45c0978b109133 0x129a44cc89912b3 0x15e43dc4897912e 0x131c1df835906d2) (w 0x6640c9845d0f5a 0x1aec4f285509353 0x14bc0c186731232 0x1f0c0c887b50d8e))) (q (q (w 0x18e42fb863f00de 0x7e403d876108aa 0x1f2413b8193032a 0x22643bf8a510522) (w 0x1be0ae80690f3a 0x26a43618b910f99 0x1f2422a863f00de 0x5740cc81970522)) (q (w 0x1d840388a5104ee 0x7e444c877f00f6 0x1a43ce8193032a 0x29cc2f287cc80df) (w 0x1b1a48cc5cf0d0a 0x168c31e8b911352 0x29cc33b85e50f9a 0x8543e487bd08aa))))) (q (q (q (q (w 0x65c03785cf0522 0x294413b815d0332 0x1dfc03d876100e2 0x64c0ca81f91132) (w 0x1f22037c0690f3a 0x1e7452889190522 0x1514573421580d2 0x62c41083bd0abe)) (q (w 0x1eb427c87b50982 0x1f3434e84ef14ca 0x115453985e50bce 0x173c10a82910f92) (w 0x29440ae87c30322 0x1dfc03d876100e2 0x64c0ca81f91132 0x1bc3d880690f3a))) (q (q (w 0x79c13286c68323 0x2bdc30589ed0982 0x85634083870ad6 0x17dc10a85970f79) (w 0x1f2422a863f0c72 0x6643e181950522 0x574158867704ee 0xefa10ac0690f3a)) (q (w 0x1ed41ac84530982 0x8543dc80ab0af2 0x1d8403787b10322 0x1c444c877f00f6) (w 0x64c0ca8a5103f2 0x1a43ce815d0332 0x1be03d813e80d3 0x2efa0aec0711555)))) (q (q (q (w 0x1d820c8c469097a 0x10a422a8553030a 0x99618b86b6842b 0x269a2d1c56b15bd) (w 0x1aea3e1c6850a5e 0xd7a44cc6850a5e 0x142bc85770bb2 0x51248cc1990326)) (q (w 0x1e724d4c12b010a 0x1a45fc49e583f2 0x19d41b4849c93db 0x25f60bb897c940f) (w 0x287603489770f41 0x229a4bcc4ef12f1 0x29960c488a7899a 0xc5c46b4adb8d86))) (q (q (w 0x2b7e29f86c091af 0x140439c87070bfe 0x120424184d507ce 0x1f242a587c10f4a) (w 0x28743bf851b15b6 0x11740cc81970c9a 0x17ca3d2c9ed0f9a 0x26523e0c3fd04b6)) (q (w 0x8843ce82f7099a 0x2b6c3e487a501be 0x27b43e681890a36 0x30623d2ca1d0efe) (w 0x26c4cac145022e 0x2c4604d814495b7 0x7e256dcadb0f69 0x5744ca4b4780e2))))))) (q (q (q (q (q (q (w 0x5763da8adb0f3a 0xdd433785e50d6d 0x13bc0b3804307f2 0x265623b835908fe) (w 0x2aac528828f00f9 0x8541bb83b90b66 0x11744f6852f094a 0x2d1c11087c90f6a)) (q (w 0x65411087c9132a 0x193434189ed0f9a 0x64c16283170332 0x1e9422e80690f42) (w 0xbdc3ce8197143a 0x1e9450e877f02ba 0x5760b8822280fb 0x1e840c981970591))) (q (q (w 0x1f406f821580d2 0x1dfc3d287b502ba 0x14bc2a7407d943a 0xc5c29086b282bb) (w 0x1e9606f899c8447 0x51a4cac6710445 0x132c4c8499d8136 0x27b43e689950cc6)) (q (w 0xb143bf807d0f5a 0x1a43d08193032e 0x52404786de94a3 0x132410a80df029e) (w 0x62417b807d0f5a 0x1b0c3e482210f3a 0x29443bf89ed0f9a 0x118c345864c8443)))) (q (q (q (w 0x140a36fc199032e 0x2dbc484850387c6 0x1b943a0852f0dbe 0x8843da821501e2) (w 0x1f44f6800d000a 0x131c2b3400585ca 0x190c483400d88a2 0x26f203ecae50806)) (q (w 0x60c1a242218cfe 0x1b960948bfa8dbf 0x52403882f713c9 0x85406f8195028e) (w 0xbdc5dd47418326 0x1d84147879d137b 0x1d040b881870686 0x13144ac821501be))) (q (q (w 0x1eb23a0c0050f62 0x113431f497792ee 0x131444949e58bd6 0x11a43388a6294a3) (w 0x27a628b89e894c7 0x11a433884bb1419 0x12f44bb877e941b 0x1e8400287b1098a)) (q (w 0x1c6c389497780d2 0x281448c840d06fa 0x14004819513fa 0x24660978bc88013) (w 0x2b6e4bb89591379 0x11a44f688c10f99 0x2b6c3bf8a1d0f5a 0x25dc00287b101be))))) (q (q (q (q (w 0x114c5354215842a 0x1d8439789ed8316 0x1dfc03d81330262 0x2aac00287b112b2) (w 0x1e740ca81f704ee 0x1ef2397c193042a 0x12d41bb8599070e 0x143d88199032a)) (q (w 0x1ec4340872f12ee 0x37c46c4195800a 0x1cbc55582c900e2 0x11a43d68a1d0efe) (w 0x1ec40c98197032a 0x8543ce8977000a 0x1f220cac0690f42 0x174434d87bd1536))) (q (q (w 0x1ee453987cd0012 0x1eb42348bbf1182 0x37c3a0877f143a 0x2aac16282c900e2) (w 0x143d88193032e 0x1e8410a879d12ee 0x160ca87b500d2 0x2e3c004c00b0f0d)) (q (w 0x1a625e84148017 0x1b920c9c4cb17c1 0x131c40b4195898a 0x66633c8a8c832f) (w 0x2eaa10ac67516f9 0x19bc57c44158982 0x1cbe3408b848dcb 0x1eaa3a0c4cd17d9)))) (q (q (q (w 0x12f460147618d02 0x1e1e2df8b2a8eff 0x26a220ec2f90839 0x131c404479d85ee) (w 0x1eae27e8aae8f43 0x2cca3d6c68116b5 0x131445047b182f2 0x1ee62df8a528f6b)) (q (w 0x247a355c6790d55 0x1b0c5e147bd847e 0x107615a841c8f93 0x26ca3e6c3e31251) (w 0x13f4438480987c6 0x13c427b83c8902f 0x22862b4892690e3 0x160248fc51b17fd))) (q (q (w 0x1acc35a89650cc6 0x160608883330a42 0x18f430780231601 0x17cc10682090756) (w 0x8ec02483f70396 0x95c24c849d05ae 0x1994348868f0336 0x259435a85cd0cc6)) (q (w 0x148408883331176 0x1f040b3420d8ce2 0x1f060d882c88757 0x249e0e9807503f1) (w 0x22ea494c00516c9 0x19b24acc68f0a1e 0x214407949778ada 0x26a617c8b4c81e7)))))) (q (q (q (q (q (w 0x4fc09e80cb153d 0x46c25349b3800a 0x2140ee8218943b 0x29ce0898b0e94a7) (w 0x29cc24e83990931 0x13f44a8847e94e7 0x1b2c37180ee951b 0x2d9c5d940ef800a)) (q (w 0x178254dc10b0cf2 0x191c2bc8575048e 0x2abe28d86b69557 0x2b6e12e82610c45) (w 0x302a57cc64316f1 0x11f44a04b018976 0x6ac2e889b10faa 0xf0e15883c2961f))) (q (q (w 0x12c2595c17f167d 0x22b2030c06100ca 0x15e42bb83e90baa 0xe1c4d64065800a) (w 0xdac3a549ad8cfa 0x4c0418b2c8e97 0x1a2c29c86ba965b 0x47c2a088969667)) (q (w 0x47c29d84a6967f 0x2d1e391837e8a77 0x1429c853f1159 0x21e6155887896b7) (w 0x2d9622784430031 0x2d9e32986670939 0x15425bcc1750279 0x26e25bec55307c6)))) (q (q (q (w 0x1440849b9800a 0x245600289149023 0x42365c0050d95 0x143674011800a) (w 0x244e00289128d9f 0x1b4236cc0050db1 0x1436b46d1800a 0x1c0600287008daf)) (q (w 0x1bf2381c0050e05 0x1436a46fd800a 0x1be600286f88dab 0x2aea113c005044d) (w 0x145614abb800a 0x22b600288ac9587 0x2922578c00515e1 0x145384a49800a))) (q (q (w 0x2b3e0028ace94e3 0x2a7a562c0051589 0x1454e4a9f800a 0x2036002880c953b) (w 0x86a002c0051779 0x216a5c2c08503ba 0x129a5c7c5ff0c06 0x1c3439e4b91822e)) (q (w 0x16a42d145038a06 0x2eae0be833e8b47 0x22b25dec6d70e01 0x2df4144ca990512) (w 0xfa42f04bc38aa6 0x6ac2b488a10aee 0x19940ed82ec97c3 0x2b6635b8ad90cb2))))) (q (q (q (q (w 0x1a4417681db0475 0x1b220edc6590cca 0x19bc56c86b30bca 0x55c0b241db83b6) (w 0x10600a80450082 0x59612b824d0c71 0x1fe03f86cb0db9 0x1b760da86d70de1)) (q (w 0x2b6637e86f703ad 0x8c00c801f0ed5 0x112431a4bed908e 0x1b641e44bf58bd6) (w 0x1a0409884b297f3 0x1adc3cd4bfb88e2 0xb225ffc4ef09f2 0x16c42cf4c038356))) (q (q (w 0x27e2605c6690cbe 0x4bc4c94c1985ea 0x1c1c39c84fe9327 0xb1c01886dc89ff) (w 0x101430f46dd858a 0x1b3260ec5ff0d76 0xbcc4a94c1f82ea 0x308e26288f69843)) (q (w 0x1ca2077c0cb01dd 0x1822293c52d0a4e 0xbd44fa4c2984be 0x19fc4cb4c2b820e) (w 0x30b627c8908932f 0x424617c4cb0611 0xe41db4c3186d6 0x15fa619c36b0612)))) (q (q (q (w 0x15045fe457f85e6 0x30d628d86b497fb 0x57a61bc1df0b49 0x1c4404b80d70152) (w 0x27345b0814f0292 0x8bc06f80eb0f2e 0x114431a4c3987a2 0x28a261dc5c70b92)) (q (w 0x28a62e585c90cfe 0xb5c33680d50e21 0x30f62e585cd1462 0x30fe394871f06fd) (w 0x31060a680d3029d 0x310e093812b0e21 0x160a622c53717d9 0x172c2e383690cea))) (q (q (w 0x21b429e89b8988f 0x5cc09e4c498d7a 0x31362d985829897 0x153a627c0eb0275) (w 0x1cc421b4c518a6e 0x2ccc297853f07ca 0x17e44e288970c46 0x1aea398c8150b7a)) (q (w 0x29a244bc6850a6e 0x2ddc1754c5386ee 0x1a043364b7785d2 0xac42e585cd08d2) (w 0xddc4664c558cf2 0x172c33f859c98af 0x2d1e36c8b4698b3 0x160a62dc86b10c9)))))))) (q (q (q (q (q (q (q (w 0x216259cc5851672 0x310c45b4c5d83be 0x1adc43248b78e22 0x16c41524c5f89de) (w 0x318611a822f0b5a 0x21941c389df1075 0x171c22b86350d86 0x8bc15182a50b92)) (q (w 0x172462c4c63846a 0x9dc4884c5998c6 0x316662c884718c7 0x51c08080f506a5) (w 0x263c06e4c65830e 0x319e0ba8342931f 0xbd454d4c6984ee 0x318462c4a9b8562))) (q (q (w 0x31ae488884698b3 0x8d4428889f0b09 0x227e2e585c70472 0x1fe41908aaf10c9) (w 0x2c062348b0098db 0x144c33884691725 0x238647084b298df 0x316662c8c611451)) (q (w 0x219435b85570d61 0x173419e886d062e 0x155e29282770b8e 0x21843648be313b5) (w 0x211c0c287790542 0x316442c85c70b9a 0x219419087f898c3 0x1e5c55789a918e3)))) (q (q (q (w 0x193c2e385cd02fe 0x1cc232fc3170cbe 0x1b0432085950946 0xa8443085f90b1a) (w 0x316442c82770ef2 0x9dc32f83428947 0x15444368c5e8cbf 0x197c4238c610a5e)) (q (w 0x193c2e385cd062e 0x128c19e86811076 0x197e340883b04ee 0x173418b832118b5) (w 0x25e435b47318b8e 0x20b4337845d0b06 0xc5c190873110ca 0xcf42e585c70b9a))) (q (q (w 0x4a4388497984ee 0x1e5c262814b025a 0x13bc24280df01d6 0x82410581c106b2) (w 0x19bc2c285830d6e 0xc843988865105a 0x25e441d8c1b062e 0x8262e585c70b9a)) (q (w 0x17ec2fe84d900c9 0x18cc2ca854f10c2 0xeec1df83770852 0x19343cb84c50136) (w 0xb04161847b01d6 0x21642b488150b7a 0x1cc4416831918b2 0x211c35b84ef0d62))))) (q (q (q (q (w 0x171c1908865155e 0xb061ac85cd062e 0x10a4319862510c1 0x60c47c447b84ee) (w 0x13661df809b0f2e 0x4e455e8ae11225 0x136426287970306 0x1204369857308f6)) (q (w 0xd641ae835b0582 0x21642b488150b7a 0x1ac4398882d18b2 0x2abc42386b709de) (w 0xc5c2e3832110ca 0xb0c24242c18b9a 0x1adc27782c10af2 0x21442b485c70b9a))) (q (q (w 0x219418b8c5910b2 0xb06398882d0642 0x2a4c2fe81d513f9 0x20542de88ad1226) (w 0x163443041d588be 0x75456388470d86 0x190c27783eb0d6a 0xb0c0d88483090a)) (q (w 0x15a42e385790aea 0xc7c18b8c5910b2 0x20b419088650632 0x2641df41d58e62) (w 0x1ad436182a708a6 0x8d4117851b0982 0x13c4369445f8b8e 0x17ec2fe80df00ca)))) (q (q (q (w 0x2fc311857302ce 0xefc214847b0182 0x8bc43082a70132 0x9dc40a85bd046a) (w 0xd6462c88590ad2 0xddc4dc8594817f 0x1de41da8185148e 0x1ad405f82a10c66)) (q (w 0x21642b488150b8e 0x2fe1ad835918b2 0x18d43bc84291241 0x3062e385c90542) (w 0xa9c04c8c530775 0x13bc35380c110c2 0x216411a822f017e 0x1e5a05fc35918b2))) (q (q (w 0x211c05f84c51496 0xb040ea835908be 0xc643988865105a 0x9dc18b831f0642) (w 0x9dc19e820910a2 0x30605884a2817f 0x146c35a86c3054e 0xcf418b832110ca)) (q (w 0x9dc2e38235045e 0xd0c0c284a283ab 0x20ec0ea884704ee 0x6f438840bf817e) (w 0x214433b889e83ab 0x19cc4ef88648413 0x12241dd42c18ff2 0x82c1ed89b5090e)))))) (q (q (q (q (q (w 0x254c1768c3d0cda 0x173417982b10786 0xc40d9420b8b96 0xc5c160820a87b7) (w 0x1fe432f883b1836 0x9242bb420b817e 0x75410c4245848a 0x4c417982b10ec2)) (q (w 0x197c17982b105da 0x75610580bf0ff2 0x45c0978b790f2d 0x1c410782b105da) (w 0x2fc3fc820b03aa 0x11c0b040bf8cbe 0xc7c38141d58086 0x268441d420b8632))) (q (q (w 0x26bc58e8350841f 0xbc210cc3b51632 0x8d409882b90672 0x30a160c6810472) (w 0x8d4057834302e2 0xe74021827707ae 0x8bc15282a308ae 0x24b41c48711046a)) (q (w 0x8641c482c10e22 0xa8c22b87c70982 0x211c11a822f054a 0x21dc3fc4043817e) (w 0xdd444e858501d6 0x172c2e383d1105a 0xc8c456421986b2 0x10c107445f8636)))) (q (q (q (w 0x18d436188650d0a 0x171c2e4884708ae 0x8d411782a50546 0x1c42021cc63017e) (w 0x1bbc37e40bf81ea 0x13d434e420f8366 0x1ac4638447b8d0e 0x12cc470865505ea)) (q (w 0xc5c34085c70b9a 0xbc432b85568913 0x1e5c09784c30912 0xce44888175108e) (w 0x9dc11c8343067a 0x8bc15286310d02 0x276a244c043046a 0x171c2e683170642))) (q (q (w 0xac46368c6089b3 0xc5c2e385cd0cae 0x8441a1833d15fe 0x9dc11c82350912) (w 0x2d32108c6810086 0x122613b833d062e 0x20ec2abc2e50f2d 0x122432fc2110c67)) (q (w 0x8e411a8aff0c9e 0x122417a85568913 0x20ea244c2111076 0x8d419c46a785ca) (w 0x1cc419e47c78472 0x9dc4f7889f905a 0x23843e382f091c3 0x197e24487f90cbe))))) (q (q (q (q (w 0x197c32784d90679 0x12243fc82770c62 0x30415244898086 0x8d41178489054e) (w 0x20ea060c2111076 0x2c415282110946 0x8461178235054e 0xb140d585b310a1)) (q (w 0x18c415887f909b2 0x8d411787e3054a 0x30432b82a90086 0x9dc0bc8344854f) (w 0xa9e15382a10ef2 0x18c415384d912ad 0x84402180c10cae 0x18c10281e88087))) (q (q (w 0x7a4036872e8183 0x8460368bd0840b 0x171c10381ff0b09 0x2682153c0430b96) (w 0x19d415344898c82 0x81625e82048947 0x22843fc8a9b0aad 0xedc1ac836910a2)) (q (w 0xa9415184550182 0x7a40368013045e 0x10c11a82051076 0x81662c88590fc6) (w 0x9dc10284c718d5 0x1fe433c8c20840b 0x60c1a283170e62 0x7fc13b84cb0f2e)))) (q (q (q (w 0xd0226cc043040a 0xfac4dc8a930636 0x15542a9824709a6 0xd6421485790aea) (w 0x13640c283bb077a 0x8d40608277102a 0x28141bb86030ad2 0x17e443082a10ef2)) (q (w 0x10c0e7820713fa 0x316442c84a310a2 0x131c50b44d9840a 0xddc43084d9108e) (w 0x21444fe8a050bf2 0x3040e782050946 0x316442c82350086 0xa8c59681e8840b))) (q (q (w 0x15bc5028377142e 0x73c42c83d1045e 0x8d462c80430182 0x30e2251c451040a) (w 0x120c3fc83370ab2 0x191c101820917f6 0x16640f483950e22 0x1b0c1ac837700da)) (q (w 0x208461d8c0f077a 0x114425188510b66 0x73c1eb8239045e 0x216411a80430182) (w 0x80e102882d18b2 0x7fe10381ff0b0d 0x149436289bb08fd 0x7fc4d3866f06b2))))))) (q (q (q (q (q (q (w 0x19043238429054e 0x27f42cb862310a2 0x80c43082a50bf2 0x9dc2e38235045e) (w 0x316442c8043039e 0xcf20ffc205105a 0x19bc43282038642 0x214410482a70ff2)) (q (w 0x81e021820704ee 0x5fc153c2770685 0x7fc2668797066f 0x17e443082a10ef2) (w 0x10c0e7820713fa 0x21ba103cc5910b2 0x1c045ad86d70236 0xcf21ebc8150b7a))) (q (q (w 0x21943d583d70636 0x1fe41dc863111d6 0x6ac0d383750c0a 0x21642e6856f13fa) (w 0x1b40268205105a 0x130441d81f70056 0x9dc0e787e303f6 0x304152845703fe)) (q (w 0x4c11783d10546 0x10c11a820703d2 0x8642c3406d98b2 0x20ec03688510b66) (w 0x7fc10285c70982 0x7a4009822f054a 0x7dc0d18c59046a 0x9dc02181cf0fc6)))) (q (q (q (w 0x13343cb4043840e 0x10e42381ff0086 0x16f454985fd1159 0x5f4021406d902a) (w 0x2eaa021c2770686 0x13cc4dc40c18642 0x10602081ca83ff 0x8162ea85d31159)) (q (w 0x2fe0a489d1017d 0x149429784b11075 0x60409e8553022e 0x11543f1877900f6) (w 0x18dc2dc83a1075e 0x171c2e4863b0852 0x2184103c8470086 0x8be0d1858a8433))) (q (q (w 0x862151c0450391 0x171c2e4863b08a2 0x15d210cc8610086 0xb121d0c5791682) (w 0x180c35d43d18556 0x1a5c5a143d78a66 0x1366190824e8947 0x2b220d9c6f10365)) (q (w 0x1b543a2455989ea 0x18c62c981f88bfb 0x197e0d3828303f9 0x16e431c84510d8d) (w 0x1a5c02185c70b92 0x245457881fa8e5f 0x2afc40a85bd0dae 0x4fc32f8ae10196))))) (q (q (q (q (w 0x1c4232fc569027a 0x2fec594818b14d6 0x10c260886d0a4a 0x2bac32f807b0ef2) (w 0x1a9c3cb88590fc6 0xd742bc465f8f2e 0xdec50241ad835a 0x5d432f41d383a6)) (q (w 0x16b44288797108e 0x211c22886390b66 0x171c2e4872f0946 0x1e5c10c88610086) (w 0x4e406786d08433 0x291c075896b0e52 0x128e40a85bd156e 0x128c4168731067d))) (q (q (w 0x228455c892707d2 0xb9405587f90356 0x214442c8569157a 0x172431c85b30b5a) (w 0x60c3f180430b8e 0x86443286c3108e 0x2b12251c79710c2 0x4fc02c802f07da)) (q (w 0x1ec05d80bd03f6 0x1de42698533051e 0x10a422a85550aa6 0x1f8c40a85bd0946) (w 0x219436188470306 0x1663cb88610432 0x18ea05ec317049d 0x172402c83ed88a2)))) (q (q (q (w 0x81c43080430b8e 0x1663cb886100b2 0x1fe45628ae10411 0x20542de80eb01d2) (w 0x37c531882d09ee 0x13bc432813d027e 0x17242e58bad10b2 0x2a84241882c840f)) (q (w 0x2e8c2b4868106c2 0x4e41be80d1022e 0x1bdc38a871f0da2 0x20542de8b07158a) (w 0x20ec299852509a6 0x2b0442840d18a5e 0xf9c1f5882d188e 0x1dc03980d109ee))) (q (q (w 0x20ec5d68859040e 0x1de426985330a5e 0x10a422a85550aa6 0x171c2e485b90c72) (w 0x3460f580430b96 0x342103c0310af1 0x219436188470306 0x16e431b40d190c2)) (q (w 0x218410c805901a2 0x1e5c02185c70b92 0x34607588e880b3 0x8262018af90949) (w 0x1e5a10cc333155d 0x19cc10c44a382ea 0xd0a10cc5c70b9a 0x1643f182910946)))))) (q (q (q (q (q (w 0x168e33e85a28947 0x188a31bca710df9 0x157a32fc4050bfe 0x8643fc46a788a6) (w 0x1f1e1f585548e5f 0x238634384d30d39 0x23a608d81210db1 0x2456344831d0d3d)) (q (w 0xc7c3974921915a 0x21642d88a28925b 0x16431189578bf2 0x255c36049798946) (w 0xa2c19e49578946 0x1624ddc3231353 0x60c2ef495792ae 0x1cbe075872e93b7))) (q (q (w 0x1cf6386873d0a01 0xcec0684a2987ce 0xf8c1f583e70c4a 0xa2c13f870087c7) (w 0x1c1c2ff865f15aa 0xf8c28087390e5a 0x2e3402c88150b7a 0x8643fc872f12ae)) (q (w 0xf8e42388650f2e 0x17fc4bc83e11159 0x24b419d83190c02 0x192c32182c70d7a) (w 0x1fe41f18481090a 0x16440a85bd0432 0x21943978957171a 0x12ca19dc8470f2e)))) (q (q (q (w 0xc5c55786550982 0x14942e385cd067e 0x4e408b868112ae 0xcec3cb88650e5e) (w 0xcee42385571076 0x1a045fd8bcf0e21 0x20b425d846918de 0x14942ab883b0676)) (q (w 0xcee423886512ae 0xcec1f1c53712ad 0xba45f18c5c8677 0xbcc15886810672) (w 0xcec2518239046a 0x1582251c63300b2 0x1b1443d84ef0982 0x255c29286190642))) (q (q (w 0x1fe431988470d2e 0x5c402c833b0946 0x1fe42ef833a80b3 0x1661f180590946) (w 0x219219dc9c70b19 0xb7210cc9df0432 0x20ec340812f0672 0x8e411a82f50432)) (q (w 0x184388421980b2 0x18602c814d13a2 0x282a1f1c4cd00b1 0x1c442881470cde) (w 0xbc40e781fb12ce 0xa4402c85cb0b9a 0x40402c41fb8572 0xfb636183ec8947))))) (q (q (q (w 0x155e02185c70b92 0x1b6435e84110f0d 0xd7432282ad11c6 0x1f5424f889d0592) (w 0x14c1f1814701be 0x24c40d581fd00e2 0x20b4557866f10a2 0xa4419e83170e62)) (q (w 0xbdc3f1855710c2 0x16440a85c70b9a 0x219442382190ff2 0x1641f180be8b97) (w 0x155e2ab8864817f 0x1f8c4f78291113d 0x1fe402c82f70b96 0x211c2ab88610432))) (w 0xb97 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089819494550180372486),(4,548888),(5,5704802357),(6,9445818456959310536864),(8,1805979735667294212),(12,1053962173398220933),(15,1053962173398220935),(17,1053962173398220947),(18,657604719426961424),(27,66498889919009148279898245),(32,564567156877839405092045127845),(33,1925297),(44,1925272),(48,581898921817079156050003935378),(50,18777495625973433720823837405930176548),(51,122607224676495),(52,125908847091925),(54,39048587669828392324055467564196118572),(55,184665178586120209),(62,436896998047211552),(63,19948751844240868136501252),(85,8412530502476195242009),(94,1548313),(95,8670983125725456023686),(96,8389402677),(98,7674638250120938897544),(104,382843355748802585),(119,19949194593124084025966596),(121,1026940575633997924),(174,53332488675408),(176,8117549265121833009292),(178,8892402627796626940069),(200,125908511531156),(201,125908376821907),(202,127008022667411),(203,1085493419378909320),(204,990910129817288885),(214,454917444138770437),(217,14905203422929881440260),(218,10773348923201055662084),(219,10773348927599370608644),(228,810742502202318980),(229,1026915284316102788),(230,1026919682631049348),(233,463926292795170823),(234,8117549285463603429509),(235,1324083581899038726),(236,1324114368627269638),(237,344404639888092896685906799857758161354902),(240,130298906689572),(244,1035923583082487942),(249,995413179688255574),(253,344406633851761215573020794113652173479977),(255,2535576054278599099717986134999084),(257,8389042224),(258,2292182188181463838263381710028846),(259,454917442997755909),(260,508958440778506319),(261,1842030525804879918),(262,1153060608130326709),(263,262460819671553603842240454660),(264,9076770979996205637767),(266,1031448024491663570),(268,15772426421),(272,1071984270167023791),(273,9445872513900344942653),(275,1806001728584532012),(279,9003074083391570214949),(290,55531914371117),(295,491545),(306,9335178535360133824573),(324,18611342099260499994968268333337944110),(337,810742502202318997),(339,1450016),(343,68725651120160),(352,129207046029459),(361,846777897163456660),(362,1098981675520925859),(366,1107989974287294614),(370,712729),(371,104465954029718),(375,846777897163497605),(384,454889953395154949),(388,990910679573102740),(392,9076897086833086128283),(404,1053946228801650850),(406,1139539361270186146),(411,11878473745),(413,62129789788230),(419,80273342496835),(424,887298196832829572),(425,896305396087570564),(426,950348591616016516),(427,124804368744580),(431,1459212463857246212),(432,1459221259950268420),(435,972890232742617221),(442,1026937276964839556),(446,1468220762757849094),(447,1468229558850871302),(449,8560329700476370673800),(455,8302007728900203028615),(458,1035945575865442438),(464,88255311515560969450618884),(469,72544293960510362747142292),(470,1777731),(481,1098981675319500948),(483,7583793193),(484,15053020595190753755202),(486,923326993851793540),(488,32989308690468),(489,932334193106534532),(491,67077122302031),(492,986377388634980484),(493,10773132750418941878293),(494,119860593524899),(497,15772426457),(502,9335137999664952647856),(503,70126110225840184721735812),(516,127008023158934),(519,4058707082415199346758),(521,968383332164452484),(522,1013430876867518624),(526,1031423831812808851),(530,7969822201690503454853),(536,436899746557460497),(559,309517049676330112222436499502),(563,563009333827764284),(570,981902380739747986),(572,4501446957881608413234),(573,68726725238869),(580,811095),(587,633901773527669423100053332116),(591,50583374045204),(593,15771803781),(600,999917878962077846),(603,123709488226454),(620,8389042201),(639,262472305979671137239970709570),(641,2515281262251981731508037960171586),(659,119687567288493311217205314),(669,50033618206745),(683,132506923573372),(684,68725584339012),(694,15436906723),(703,959366238378991749),(704,9445872510600803426485),(707,1062977070777794724),(710,8188207207),(721,130857387729111),(741,8670802968543805309015),(747,563017031214342189),(750,13429788193594314358860),(752,13429788193594314162220),(753,13429788191944442740780),(761,1080994217999302828),(762,1135039063399170220),(766,1643872141999194156),(772,13503521126143398363182),(777,131957436235982),(778,131957436039342),(779,131407076245678),(792,4095641094160554164232),(795,2150145887743171632728848044654617),(842,138555311210682),(849,68726725247036),(851,8302034753247350358161),(853,77682818922115706626941081),(858,1153060608667254972),(860,53332152991769),(869,1751936540138848260),(870,47830903496724),(871,1769950938648330244),(872,1787965337157812228),(873,414377898519330836),(874,1751958533056086060),(875,1823994134176776196),(876,1842008532686258180),(877,7748447747163028619411),(878,2028404386586195586886435954900998),(879,53330340872217),(880,3318029),(882,9445872508951535780027),(884,3318043),(885,3350811),(887,3252517),(889,125906229469332),(891,3252519),(892,1769972931565568044),(893,1787960941393371154),(894,1783483730447679532),(895,1801471740275482642),(896,1819512527466643500),(897,1842030525603495980),(899,14352044320389790793794),(900,1819486138784964626),(901,14499618272979467206722),(902,14794766178158820032578),(904,129202415255684),(906,3252549),(907,3318085),(909,3187015),(911,3252551),(912,3318087),(914,14942340130748496445506),(915,75318694191124),(916,14610298737421724516418),(917,3318097),(920,129206910951477),(922,80273342496875),(923,756685010740740136),(926,307041169819187842248950251586),(927,1026900988382969956),(928,1085493419378417797),(929,954843394345042004),(931,1134987379439861884),(933,7969952820925654245509),(938,1080944183911415920),(939,15053047628335000698926),(940,963850593599782998),(941,1035908187637710950),(942,684627416702812184),(944,968375086901174407),(945,9445872477612233072813),(948,71637415128356456358346950),(949,1008886589873487968),(959,1085493418707820751),(964,810728206269186100),(974,761196308224704647),(976,9335065928322052685958),(978,990910679572062229),(979,8634116662475946819734),(981,68726255427661),(982,7969961822626411495577),(984,385041),(986,8634107674520225783943),(988,307042076661112988414421516332),(990,68726255132717),(992,454892702778163205),(993,563012082741289047),(995,490945691066671136),(996,5132046386948918436925387528782000),(998,55531042119757),(1002,486444288650321940),(1013,604183958513249628683049336892),(1024,69218973125734253294755900),(1026,454900949786730537),(1028,68726255394893),(1030,2150098844208105591415719610859524),(1032,2150098844208105591415721020260358),(1033,981901280825409620),(1035,68725181653069),(1036,1026915284316102793),(1038,604183654732200676539210301577),(1040,8892362091552226476165),(1076,463924093772251215),(1077,1139548160517644476),(1078,1024094),(1079,51682885672982),(1080,123314344747336099095494722),(1081,770131),(1082,8523332619641111781512),(1083,1103494072113733764),(1084,382838957635182617),(1085,8389361724),(1086,9002984002601855647877),(1087,14160683030),(1088,8744711522236567945300),(1089,9445872512251077689564),(1090,60480052568134),(1091,69823657410009289765077124),(1092,13540387581146570522690),(1093,119307280056404),(1094,119307280056406),(1095,76473561187228334476247236),(1096,9003074083391570215081),(1097,1040450275608510614),(1098,8389509214),(1099,8389509217),(1100,68726859505751),(1101,1139529467276443853),(1102,47834460618772),(1104,463926291520200745),(1105,6789217058628868161672),(1106,990910679573176468),(1107,9445818456959310102681),(1108,9445872508951536042172),(1109,139104663273524),(1110,262470492037476332793191841836),(1111,118211795656837),(1112,7895891064022731325464),(1113,9076901584935490994326),(1114,9003024538847128756372),(1115,74357608731799432272593028),(1116,887298197302730884),(1117,1153060609606779061),(1118,84122639433780),(1119,7584145502),(1120,1139529467276443796),(1121,1031425481885646996),(1122,101715093651496),(1123,9445872508950931939516),(1124,1153060609002676412),(1125,69822808715641422282408068),(1126,1071984270166769830),(1127,1071984270166769833),(1128,139100570427540),(1129,139102516584617),(1130,1044936279962443912),(1131,1153060607592603709),(1132,8302007694811517321352),(1133,8302007711854148894856),(1134,770139),(1135,77380587593335931865440464),(1136,68726725271643),(1137,770099),(1138,1139534415481462938),(1139,77380587521269540660576461),(1140,15089828501747556081668),(1141,1153060609606820021),(1142,67623522172948),(1143,712726),(1144,968375086901149846),(1145,118209849352342),(1146,118761551667348),(1147,7969714099905612644497),(1148,574469467454236214166309511188),(1149,8389492796),(1150,15905824828),(1151,62126433763345),(1152,7969822195093433688197),(1153,1044961022799683748),(1154,74357940935341590908985522),(1155,53332153090118),(1156,6510329948),(1157,6510313559),(1158,2271904730338006202848682145497134),(1159,90712930852902),(1160,794672),(1161,262468981064678267941168398340),(1162,68726724976693),(1163,5111771407403575510474127448834244),(1164,9076770979996205965465),(1165,954847243642388564),(1166,262473514794756239832709087236),(1167,9445872508951536083125),(1168,20771378196846996932004104412875571244),(1169,76473561146694288360972484),(1170,6510215200),(1171,463893304023654407),(1172,30225949706249592599789572),(1173,9224471042172615540923),(1175,139100570427539),(1177,486444289120182308),(1178,139100570427525),(1179,1826941),(1180,8389492828),(1181,76473634987712128990462130),(1182,794683),(1183,90713266470932),(1184,486444289657053225),(1185,68727664943149),(1186,515045322516465976012119801990),(1187,6510313504),(1188,184665178586136593),(1189,74357940935341591244529842),(1190,68727664771125),(1191,83015275585556),(1192,563017029805252677),(1193,1098981675520925860),(1194,4949487369053198098335022022189206),(1196,140754468692149),(1197,563000534983155732),(1198,563000536660877337),(1199,108312969494662),(1200,563000536661000252),(1201,9261364506677514371220),(1202,77380587498732848476881044),(1204,9002839869819446468756),(1205,382835108740366361),(1206,8117414157133011886213),(1207,6510215193),(1208,9335097462319832473764),(1209,108307600261140),(1210,463924093772275791),(1211,75566940623003356736667826),(1213,81915763957782),(1214,53332488675353),(1215,8560320698775009263749),(1216,238708374114467845),(1217,68725651243059),(1218,8449599696438547349637),(1219,1024097),(1220,963862685744357416),(1221,9224480056518695886995),(1222,936832844864536709),(1223,63475652987740589971898515),(1224,1139529467276443801),(1225,999917878962200729),(1226,1153060609606721597),(1227,1040432680939102358),(1228,32988100558865),(1229,1044962122311188646),(1230,7969754636150751019156),(1231,8560262142083107954821),(1232,999511),(1233,59380406312996),(1234,1044962122311188649),(1235,67077793439838),(1236,7583793197),(1237,1564845),(1238,1040455223679320279),(1239,118761685827731),(1240,563009333827960868),(1241,25390246427772384673071110),(1242,1107994922089595015),(1243,131957435981998),(1244,33551491928950896100589612),(1245,8389533741),(1246,972870438513459348),(1247,633901773896676373164203933900),(1248,604180027954741832651149353093),(1249,62129319985222),(1250,62129655570480),(1251,67627347927110),(1252,9445872500154570481824),(1253,77380144799408473029337248),(1254,972878685320454277),(1255,563017031214735420),(1256,7969822190145161576581),(1257,972894630654935133),(1258,846777897163456665),(1259,9445872513900345041084),(1260,9445872513900143747260),(1261,68725986730009),(1262,1080990368634101844),(1263,1024087),(1264,1237079),(1265,9076843046387410083975),(1266,77380587593332632860598448),(1267,8892402629997261234352),(1268,77380587521266241387331744),(1269,8302021240249378193558),(1270,123706870472837),(1271,129202885156949),(1272,1040432680938946695),(1273,9076897063741395484820),(1274,8449437547608159715461),(1275,1677901844),(1276,1107986675551035542),(1277,626473528607488225424522363030),(1278,60480052568102),(1279,1040435979876737174),(1280,8560329700476370092167),(1281,131951059410985),(1282,56631627399206),(1283,1031445275242807444),(1284,9335151500565008048237),(1286,1139534415213011092),(1287,9003096603039176081613),(1288,9076870068535266418886),(1289,73752444949314401467441285),(1290,125355601207437),(1291,8892344072204706979976),(1292,1080990366486618164),(1293,7583563793),(1294,423386199231766547),(1295,63777626147688221615734916),(1296,77380144799411771899838671),(1297,7859263343234412232836),(1298,756688860172288040),(1299,810732055700734004),(1300,307041169819187842248950194242),(1301,454896551270432809),(1302,9003002017000365129797),(1303,1098996520874180756),(1304,9002857885867424759941),(1305,1747442840008957956),(1306,604183656060397776692957151380),(1307,1080994217999302821),(1308,131399223705648),(1309,7583637536),(1310,62128916865049),(1311,7674638256168252833801),(1312,794715),(1313,7822234720708013883476),(1314,9261373529272213880982),(1315,53332421550112),(1316,37480611392548597437677612),(1317,6509953049),(1318,62126433837088),(1319,7584178224),(1320,1040449725516685462),(1321,8560118005452407775367),(1322,46731391868947),(1323,990911778010693765),(1324,88520819679252),(1325,53332421550148),(1326,134702322122836),(1327,981902380337037398),(1328,307041169708493863709275947074),(1330,1153054010859290777),(1331,9003002017000365523125),(1332,62129320009798),(1333,936845490254913669),(1334,626473226745202394264494555156),(1335,130299712094288),(1336,14647097636780345917465),(1337,604181237950603219490953248902),(1338,62129655570512),(1339,4949472509237705193106983221379220),(1340,563003285440167968),(1341,16912310332),(1342,1098981675319459988),(1343,8389361723),(1344,68727060865116),(1345,508963389318750249),(1346,8187682863),(1347,68725986992195),(1348,6308634671),(1349,81915763957768),(1350,563017029335531597),(1351,6510313497),(1352,18611342116592869581472683950707310608),(1353,307042983687519092713074475052),(1354,9076883579334148505775),(1355,110620845020329074924044334),(1356,277330608654923736974124138512),(1357,8412674663849263308932),(1358,307042983687456031321362907180),(1359,3099395315889445421062),(1360,1108007568553975958),(1361,7181475876),(1362,47834460635158),(1363,118761685926023),(1364,1135025313731870844),(1365,110016824881920224040419396),(1366,12684599388),(1367,9335178535360133865660),(1368,53332622934041),(1369,56631425687559),(1370,56631627227183),(1371,382828510462550021),(1372,59380540940324),(1373,262473817100029646078455365636),(1374,463924644199129120),(1376,59380540940356),(1377,262471701406026817888745537580),(1381,307042983687532610109160570929),(1382,876638),(1383,3431436709216217350150),(1384,1548320),(1385,454917444675936324),(1386,901179),(1387,811102),(1388,32038674249289998237229062),(1389,62127776063527),(1390,770107),(1391,7382687823),(1392,56631627014151),(1393,9445872513900345000045),(1394,67076719501344),(1395,70730204196258027511496836),(1396,549495786166698034),(1397,8389091360),(1398,2271899778577775274351287710793772),(1399,12064648055249806393410),(1400,1819512527466668073),(1401,15034212557),(1402,8560329700476840444040),(1403,8892371093803612373128),(1405,277332120402534599665211949072),(1406,53332488609824),(1408,1139534415213011140),(1409,9002984002601856041141),(1410,14942340134597927993410),(1412,9076883579334148350118),(1413,563003286044188704),(1414,1080983771162443888),(1415,4612194980716322660393),(1416,6789163015433339715732),(1417,8560262142083711697029),(1418,68726725247067),(1419,1040453574210543766),(1421,9335151479123860553876),(1423,1044953874766020741),(1424,70126110225840185393381574),(1425,73752444949314404689027219),(1426,138555311235258),(1427,508966138433806377),(1428,122060287959175),(1429,32988368936977),(1431,131957436063918),(1432,1026922432013565992),(1433,7382720599),(1434,9002970478057132277924),(1435,56631627210784),(1436,604186074354943536044875022504),(1437,1468220762757849127),(1438,56631426162767),(1439,7382687769),(1442,454914145603756037),(1443,30830486412040401280090116),(1444,68727664902197),(1445,959375034069352613),(1447,9445746397715736682656),(1448,76473782561672966145056988),(1449,9335065929974743072916),(1450,9445872513900143747292),(1451,74356907728499735010640007),(1452,9076798002144061571225),(1453,262472003526792244406432153644),(1454,7785255666367503343748),(1455,7584145505),(1456,7969822190145161560199),(1457,1044943978355556433),(1458,8634089656273022886021),(1459,1022438075987951764),(1460,9003002020299101733012),(1461,7859159753297432559764),(1462,756688860038086696),(1463,6510272592),(1464,6789122479188201316485),(1465,9076770979996407218326),(1466,68010194880076613185478804),(1467,74357424264358696855126184),(1469,20605305834443262574221866140749561922),(1470,53332622811168),(1471,5839167513),(1472,9445872506202488479932),(1473,9445818463007429894320),(1474,8560118009301034016903),(1475,563003285842878496),(1476,1024110),(1477,9445818456959444779168),(1479,131956831281231),(1480,83019436843090),(1481,9003002018649834406021),(1482,7969961814927749488775),(1483,8389156914),(1484,9445818456959444811991),(1485,120960776315013),(1486,117107988676675),(1487,8302034753247350751377),(1488,76473450434700800018350225),(1489,10847149439983603220486),(1490,9076870068535266394319),(1491,8449455562006065258644),(1492,8301863579623441465480),(1493,794684),(1494,1071984270166999255),(1495,393233),(1496,335889),(1497,7859141737249454194841),(1498,127008962560169),(1499,9002970475858109022372),(1500,70126147096801536703266948),(1501,7969822195092963901588),(1502,262463237744553761983627837444),(1503,1031443076219551892),(1504,9076770979996205891737),(1505,152464114619151073252214412861664936706080),(1506,9335065929974743187604),(1507,76473782561666368001384636),(1508,9076770979996205965462),(1509,2751725585),(1510,563003285440069692),(1511,9076798002144061571207),(1513,7584145475),(1514,139102651064525),(1515,139102651064473),(1516,8892375597402702774408),(1517,7969714099905612644487),(1518,981897982155882520),(1519,8302034753247350726816),(1520,901257829432699492432431382569),(1521,8389533799),(1522,1031445275444158612),(1523,1031445275242569881),(1524,968373436022988947),(1525,9003002018649833898131),(1526,1008926177124515936),(1527,1053966022494265479),(1528,8560262142083242205337),(1529,1071984270166909094),(1530,9445872508952140120269),(1531,62129789599785),(1532,262470492037476332790507159556),(1533,122060287959187),(1534,5839142937),(1535,5071206586985648889196275609280536),(1536,9335151498367663227076),(1537,454892702778335252),(1538,77380144848956864486310063),(1539,65289927291495658212761735),(1540,6789122479188201341073),(1541,1071983716921057446),(1542,9076798003793396162710),(1543,8892375602351109079176),(1544,1013431976379072665),(1545,563000534513369133),(1546,972878685320454279),(1547,8302007711854148894868),(1548,1107985025880760470),(1550,67077793480783),(1551,5838675988),(1552,1098981675319500964),(1553,7932820611758193541265),(1554,9335137994716412084412),(1555,968378385436033174),(1556,13503521126143398363185),(1557,1031423832416788613),(1558,68725987065941),(1559,990909029164458132),(1560,120960574496901),(1561,8117540287063663362181),(1562,1153060608667295932),(1563,9076870067985174806697),(1567,262474119257666047147430658054),(1568,7969822190145161552008),(1569,129202885156996),(1570,1008926177124515935),(1572,37783433332423694330839084),(1573,13745371881480),(1574,9003096605238199337156),(1575,382835107062530056),(1576,6510313552),(1578,129207046414517),(1579,1071984270166507591),(1585,1450081),(1586,534850247008244319655849689222),(1587,393241),(1588,1450009)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2689798,get4 s2689798 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2689798 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16405f83e31829 0xc2401e814e817f 0x20b428984c90212 0x172c05f89ef1886) (w 0x2fe423886500b2 0x5c40c68a1b0ef1 0x218405f83e380b2 0x7ea05fc8470aae)) (q (w 0x1a0426182c105be 0x16417b87e3025e 0x128c048814683f7 0xb0602c84c30e22) (w 0x8442abc339184d 0x8e411a86550cae 0x16409786810986 0xb0419e8317155e))) (q (q (w 0xbdc3f1829103f6 0x8643fc85c70b9a 0x7ee1f18059025e 0x27445ca8339116d) (w 0x8d41f181fb029a 0x4bc34084c30472 0xfb443041fb80b2 0x10c2e385c903f6)) (q (w 0x211c43280bf1076 0x7ee0548166817f 0xcf2108c9df017d 0x1de43f18235851e) (w 0x184362845705ee 0x24dc5fd85610abe 0x20ec261812f0312 0x13bc34b80590422)))) (q (q (q (w 0x8643fc832110f6 0xf22030c0bf108e 0x43c4c240bf881a 0x310c2bf882c8423) (w 0x866158805913de 0x8e603082911221 0x11542a981850ef1 0x2f0a160c0610852)) (q (w 0x5f455e8a4104f2 0x2b7440a85bd1222 0x21642d988510ad2 0x14bc16086390b5a) (w 0x171c2e4804300c2 0x1f8c11c87e310c2 0xb065af80608473 0x19045448abd1785))) (q (q (w 0x2684488817d1482 0x14bc56e88150b7a 0x265c42c82c100c2 0x8e417c82b10432) (w 0x19042cb421980b2 0xb0620388ac8473 0x290418f8a8916fa 0x24440be8b6f0d82)) (q (w 0x20542de8add1756 0x8643fc80610a5e 0xf8e27d84308433 0x21921f6c17d00c1) (w 0x2eac030443191a2 0x172e2628bba8b93 0x10c22efc4c50291 0xfb42a884f90206))))) (q (q (q (q (w 0x16462a82f5105a 0x308c3bc43ed80c2 0x18402c8171030a 0x8641f6883a8863) (w 0x116c53643ed8ff2 0x18ce2e385cd0caa 0x18cc02c84c5154d 0x37c25180f50e22)) (q (w 0x1b2251c82d00b2 0x15a455c8595157a 0x21441bb88590356 0x195433784b514a2) (w 0x13bc27886b70c9e 0x1314218855116fa 0x20ec02c85c70b9a 0xc6418f83170432))) (q (q (w 0x1cc4416832110ca 0x128c1f680610b92 0x219418b82191076 0xfb42e487310642) (w 0x20ec02c812f0fc6 0xaa449f406d8432 0xbdc0ee87610426 0x1c4402c80850086)) (q (w 0x16406f810101ea 0x22b2021c2191076 0x13c43bc87b1085a 0x15442a98b7d030e) (w 0x131404d8431028e 0x18402c88150b7a 0x10c615c898e8427 0x86441d80430425)))) (q (q (q (w 0x1cc44168319063e 0x4bc03683ed0b92 0x10e10c883b00b2 0x10e021853700c1) (w 0x161202cc1851795 0xdec25440618cde 0x275a036c8e90db2 0xd0a109c6c30666)) (q (w 0x2b4c23f4137826e 0x1bfc326421986b6 0x8962e2822507db 0x1402251c40d1129) (w 0x102c25145bd878a 0x128e2ed869e8817 0x7e40fe825d03b1 0x172602f81f88b8f))) (q (q (w 0x1a7a2e6c6c3123d 0xbfc32646338d12 0x195e34d82ca85ff 0x22b22c9c5930d81) (w 0x1b5c384465f86f2 0xc7c0d782ca8d13 0x1b0426a80be8dff 0x13544d040bf8d7e)) (q (w 0x128e19184a28e13 0x2b7a388c0090e79 0x1c46388872d881a 0x1c7c0678ae906fd) (w 0x10341e487290db2 0x1c4402e88950d0a 0xf9c5bf80090e12 0xd7443784a50902)))))) (q (q (q (q (q (w 0xed2388c45d0906 0xed238fc5ad08a2 0x44112472f8b5a 0x17142e1864d019e) (w 0x2dfc004835d0e22 0x1174252805d0906 0x1644326401190de 0xf1426a8b3306fe)) (q (w 0x1c6c39d8501044b 0xd8406787130e2a 0x1741f380091252 0x33e437845d094a) (w 0xf162f285b30c7d 0x30fa26ac29103f9 0x247401680350c62 0x140627a8895081a))) (q (q (w 0x164608182f511a1 0x1bec0ec82250cbd 0x1c8437c86f50dfa 0x97456e828315e2) (w 0xb401a81fd03f2 0xf9c00480cf0006 0x21bc22e84a500ba 0x1741f380090a02)) (q (w 0x33e437845d094a 0x120a280c31b0c65 0x4422e8481019e 0xa44527401196fe) (w 0x465668010819f 0xed205fc6d9017d 0x22ec364862d0c56 0x19cc2a584ef17fe)))) (q (q (q (w 0x170e27c879b0666 0x2b7413c872d1159 0xde40e888ac8c5b 0x2444141862c8c63) (w 0x129427883e70012 0x1b62316cb7f08ba 0x164443146338246 0x13e431687950fee)) (q (w 0x117424084830022 0x10c4fd401196fe 0x197e0f385a08c5b 0x7f2388c6830d7d) (w 0x1e6a38dc0290062 0x164c2e3472d85ea 0x9e414186fd0dee 0xa4018871b03f2))) (q (q (w 0x2b3456e80ef00ba 0x1740088b7f0012 0x46437845d094a 0x6960d2831f0595) (w 0x7e601a88e30591 0xc7c0fb82610df9 0x2bc419e86c10586 0x3b407286d10dae)) (q (w 0x7e405f45938012 0xf2205fc48307ce 0x1b0435f840d0d16 0x120424183e703f3) (w 0x1174252805d0db2 0x1c6e566800910de 0x1b04345840d0e79 0x48c38d47318d7e))))) (q (q (q (q (w 0xc05f471b90de 0x17400484810e36 0x2b34437845d094a 0xc56e85928007) (w 0x1745bf8011159a 0xe437845d094a 0x7e2008c6010d81 0x7e205fcacd09ee)) (q (w 0x9ec37e459387c2 0x146c420427b850e 0x17942d98586850f 0xf4618e83d08e37) (w 0x24a21e0c3c10b79 0x16f6240848307ce 0x2e2a39dc6450d39 0x146c5324779899a))) (q (q (w 0x12a402a85c88f0f 0x150400144a9824a 0x172636887488007 0x1d260cf819d05d1) (w 0x166a132c265058d 0x1b0c3fd459b83a2 0x4ac3a347978fe2 0x1fe633085828fc7)) (q (w 0x8ea40ac5f10391 0x10c3d3423b8086 0x20b602189548f4f 0xca2196c0430659) (w 0x10c48b43298086 0x6602180189077 0x8a00fc043003d 0x10c57340238086)))) (q (q (q (w 0x1ed602187b4908f 0x2d92428c04317dd 0x10c0ed48598086 0x76e00c87888087) (w 0x1d1a430c2910c49 0x214400c88658046 0x1d6a44fc4470876 0x22de00c8023003e)) (q (w 0x245e0018b7f0f05 0xed248ec099076d 0x3ac240491f8b62 0x76e00f81da9253) (w 0xd643f5492d8046 0x6401187368fd7 0x24fe5598ba29263 0x1a924aac09f0095))) (q (q (w 0x191416246a58642 0xbd4179891692af 0x6400f886492cf 0x25e6266899c90cb) (w 0xb1436e823f0679 0xc6418f8700930b 0x1e3c07587f0931f 0x255e4ab86a0933b)) (q (w 0x275e0e78a0510b9 0x27be266809b142d 0x1e424fdc5690af1 0x2e0a505c7f301d6) (w 0x17442bd4a178b72 0x10945128148949f 0x26c5d44425899a 0x3d4080876a944b))))))) (q (q (q (q (q (q (w 0xa6414e823a94c7 0x29b626686a694cb 0x2afe33b81bf1841 0x2c42562c5691745) (w 0x127c06f855102e2 0x1f42563c86f022e 0x4343ae4ac98b22 0x15cc2de4ad381f6)) (q (w 0x191415680350d3e 0x117416382cb0906 0x1b7418c8700806b 0x1b7615c89968b7b) (w 0x23da56fc179067d 0x23de3b28189099a 0x2b7c47b818912f1 0xc8401a80df022e))) (q (q (w 0x17409a80090006 0x1ec44c78ade806b 0x24c600f893092f3 0x265a573c4f9158d) (w 0x2d8c5b74ae98562 0x19a44d24af98b6e 0x78257fc5b1132e 0xccc1e141e18346)) (q (w 0x299410d43c38ce6 0x2c1e2668bda8437 0x242427c8ac90fcd 0xcfa564c9170006) (w 0xc5c2128b1982e2 0x277c3f3867305ae 0x1f6c08188c50562 0xc48b85411592)))) (q (q (q (w 0x38c07486d8884b 0xf0e1e1879a9593 0x215258ec8d110b9 0x29d43c94b2d91a2) (w 0x162438d856b0f32 0xfa43c881bf0b6e 0x1b641e4835b07c2 0x29d633983590066)) (q (w 0x21025a0c6010d79 0x2d0e17c86f3144a 0xf2436c8033040d 0x1b042068b430432) (w 0x10944d086410d16 0x129402e834b022e 0x150443780cb08ba 0xc5c5d38b2c8067))) (q (q (w 0x15e405982078682 0x54421c864102de 0x1bac3998b5f1342 0x100c438870b187e) (w 0x11f40b880310aa6 0x13dc2788b1101de 0x32c019890915ce 0x1741a5811715ba)) (q (w 0x1504437845d094a 0xce21282f9026a 0xd7409186d903f1 0x1741a581171686) (w 0x10e61f3845d094a 0x2f0c1a0c2450681 0x15a436086051372 0x18145e182069687))))) (q (q (q (q (w 0x30fc5af86c11686 0x2c440b885530806 0xf9c21c8ae709e2 0x2b74019849f0906) (w 0x129402e834b022e 0xbe42a0886f08ba 0x2ba2019c103084a 0x15d2103c79312ce)) (q (w 0x22fc2b482251596 0x2cb43918379026e 0x3a45648b1d0d12 0x2b7437983c315d2) (w 0x129402e834b022e 0x120c06580df08fe 0x86209bc86f08ba 0x259c09b42258ad2))) (q (q (w 0x15044ef8033084a 0x1a2c1bc8a74826f 0xb944d0879b040e 0x45c21280cb0696) (w 0x21bc22e84a500ba 0x150409b886d0066 0xf9c1a58730840f 0x81c24f845d094a)) (q (w 0xf0e09b854110da 0x12941bb87110b85 0x12842a584cf08ba 0x127c1e182e508ee) (w 0xcc09b8359040e 0x9540e640338a82 0x4de10b8a6b0192 0x8f412583170085)))) (q (q (q (w 0x17744dc80b30fe6 0x2d7c360816f1686 0xbc3a681510ece 0x1c9437581870062) (w 0x13c4438855301de 0x1fc40b8897509ee 0x2bfc51281450fea 0x1fa409a88c50136)) (q (w 0x2b743d180030fa2 0x129402e8377022e 0x21bc24180cb01be 0x1ff422e847f09de) (w 0xbe019854113be 0xbc021c2e50f09 0x2b1c3f8402f8066 0x1f4406f847d144a))) (q (q (w 0x2ce43781170006 0x1fd44f788bf0ff5 0xd7431940ef95fe 0x3bc3f8887100ba) (w 0xddc57f87f506f2 0x127c3f4886f022e 0x117425288c50166 0x150401780030fa2)) (q (w 0x2be43f940b38066 0x26c07787f10166 0x21bc1bb8117118a 0x1f4422e84a506b2) (w 0x150401780330006 0x86a017c0330086 0x2bfc4cb83a7056e 0xcf2019c5b903be)))))) (q (q (q (q (q (w 0x4da021c6bd1852 0x120a059c09908a6 0x158a077c2bd133a 0xcf209bc6c30882) (w 0x1804310416f950a 0x120c06f8a24840f 0x150422e886f022e 0x25e43b8421b85ee)) (q (w 0x1b5c36c80bf030e 0x394076805d1622 0x45c24184a501be 0x1504017845d10de) (w 0x86c17b81350012 0xc7c30285bc8437 0x7e410c898506fe 0x268432286410d82))) (q (q (w 0x1b6438e87390782 0x17436786cb0dae 0x120c25280e501da 0xc22e800b10de) (w 0x152c4ef8541005e 0x17436c80be8433 0x120c25280e501da 0xbc22e800b10de)) (q (w 0x86407740bf8a82 0xbc22e821b017e 0x179433787f881df 0x2bfa10ccb550b6a) (w 0x26e4360421b9196 0x8f418f8baa847b 0x8f61f383490e7a 0x8f2125c68b1341)))) (q (q (q (w 0x1034360423d86f2 0x2b74125823d187e 0x129402e83e70692 0x1504017845d10de) (w 0x2dba077c0ef13be 0x2b7411e8c3f0806 0x17427883e70692 0x21bc08b8a24847b)) (q (w 0x120406f82f70a82 0x25e212ac0ef08ba 0x1743b8837f8dae 0x3b458884a5030e) (w 0x2b1c08b80df01ca 0x24a4004886f093e 0xbdc12a845d005e 0xee212ac0ef0a82))) (q (q (w 0x114c04c8a0b0b6e 0x25e40fc875f06b6 0xddc1ac8009057a 0x7e4484878e83f3) (w 0x129402e80050dae 0x127c07280ed08fe 0x24a4004854110de 0x95422e802f01de)) (q (w 0x3b41bf88f681df 0x120c072c0df01ca 0x1cc2076c1170fa6 0xbc01a80ed07ce) (w 0x129402e89170fa6 0x152c2a0886f08ba 0x120201ac0ef0006 0x1f4c017803501ca))))) (q (q (q (q (w 0x129402e8117122e 0xc077886f08ba 0x8f405f40358a82 0x150443784a509f2) (w 0xbc22e80350fb6 0x164a05fc00301de 0x11fc240854f000a 0xbc01a87db017e)) (q (w 0x1174252805d0fa6 0x150400180ef10de 0x17142a086ba8007 0x26da001c0030b82) (w 0x265c60582e704e6 0x25c2002c1df15fe 0x18342cf402f8376 0x1b0c22b8566806b))) (q (q (w 0x3963618b54817f 0x1612076c5f9138d 0x2752077c5e50b6a 0x17c411d41bb8666) (w 0x40c19482d283f3 0x1af42fb859e847b 0xb9e542820684ab 0xdfe28485190045)) (q (w 0x1882032c64100c9 0x161a1d3c625080e 0x76a1e0c5e706ca 0x24b20edc50906fe) (w 0x81a1bfc5070a2e 0xdb42c343c384fe 0xd4a212c5b70382 0x10841db4439936a)))) (q (q (q (w 0x13f427a88ac8843 0x11fe2b8848288bb 0x127e0c084350aa9 0x2fe2267c44d0acd) (w 0x6d21bdc37b06f2 0x6d616382c9063e 0x15c62418a290901 0x3be0cd80ef0f95)) (q (w 0x1ba2c9c1811291 0x1bdc13d45bd8302 0xb2a13dc5c703fa 0x235c3ea45c3862e) (w 0x95c02045c78596 0x1064b286b50d22 0x7222eeca1512c5 0x182c31e463384a6))) (q (q (w 0x18042ff80648d13 0x19656e86c10d7e 0x19bc2c188150b11 0xdb40e385888de7) (w 0x1ce604d88d48e63 0xeda39ec0d30f4d 0x11441e2474d80e2 0x1fe61b28922878b)) (q (w 0x8ea344c43d0d11 0x2a5435a88158bda 0x21be35986610d22 0x1954328815509d9) (w 0x232e3058ba482ab 0x1612278c4f11525 0x1ada46acb39049a 0x268246bc68f0a1e)))))))) (q (q (q (q (q (q (q (w 0x1a440fc48f78d06 0x24261f287b883f3 0x26fa48bc0750279 0x7e435a492387e6) (w 0x1aba0fcc32d0d66 0x24245fb49239246 0x252613f898e9253 0x148c22580a507fd)) (q (w 0x25b2225c5ef06ca 0x13a40ab49638202 0x36c275847492cb 0xadc495831501b7) (w 0x11d6082891a862b 0x15fa275c4c11359 0x12fc4c9457f8562 0x24ae1588c2a9237))) (q (q (w 0xf024b3c2f315d1 0xf9c56743c18b66 0x25c617b8a5292db 0x27922c0c6770b01) (w 0xbdc5c249758d86 0x84e339821292f3 0x29b23c3c6c30f0d 0x6840774985831a)) (q (w 0x1cc633b873081df 0x2a521e2c6c30789 0x16b446549938cfe 0x244e1a689129197) (w 0x14ea4cec2431539 0xd2c5a3453b88c6 0x7e633781f8935b 0x8124dac67914e5)))) (q (q (q (w 0xd2c1bd42058b7e 0x1f261e287c886f7 0x822318c34b0c61 0x62c0594209880a) (w 0x8362c0820c8167 0x2052077c66f01dd 0xcb435986b50d22 0x10f4307863c8b03)) (q (w 0x20562a088be8c1f 0xef2447c5b3111d 0x92431049c7810e 0x111c21d801893ab) (w 0x27be0d482c893cb 0x102505c08b028d 0x640e5404192b2 0x146c02088ba8397))) (q (q (w 0x177455740418666 0x146c33983ab02ce 0x10602086c30666 0x29221d5c2390b19) (w 0xe2c1a945dd8506 0x28562fb86c09177 0x14bc4838377119a 0x8c00c8356944b)) (q (w 0x194c3594a29803e 0x26c3cc4a538cc2 0x29ce54c855294db 0x171a4cec3191339) (w 0xab416445c78356 0xb2c0d8880c94eb 0x14c0ec480d8dfe 0x1bcc0228b5283b3))))) (q (q (q (q (w 0x16a41b48903098e 0x11b446046f38ad6 0x5dc36648c181fa 0x1fec3ea8852952b) (w 0x2b1e03e8552953b 0x1b0413c84071585 0x154c5be83431482 0x6943ca80090a5e)) (q (w 0x2a543c2817d0f06 0x17c41488a9c952b 0xbb441683430bda 0x1ad433186650b9e) (w 0x2b0e33f8a530d66 0x252619f89490685 0x17c421488611539 0x149441685630bda))) (q (q (w 0x198c332871105da 0x2e0452986b30b9e 0x199628986710cfe 0x6a64c781a90dad) (w 0x20b62b585a91205 0x19c42f7836f0b15 0xbec3328782953b 0x1e440f181f88ccb)) (q (w 0xb2c15481ab05da 0x1e0c3328317058e 0x144c33f87850f02 0x307c3c58a950f1e) (w 0x7e608b82fb0006 0x1b0416486010351 0x26842a0833d0c8a 0x6a614881250246)))) (q (q (q (w 0x7e4332c6c30f32 0x1e143ca87830012 0x7e660f8a950f1e 0x199417d8ac30f05) (w 0x7e40b8833f062e 0x1e543c18009022e 0x1e2c28986710f0a 0x307c54a878f0006)) (q (w 0x199647b86b283f3 0x16920fcc1f911dd 0x25fa54acb2f082e 0x2892561c56b0382) (w 0x2d6a512c52f10e6 0x2d042bc857707d2 0x191432482bf11c6 0xd5c1a989a49597))) (q (q (w 0xb241558aca934b 0x315c2554acb8596 0x47c59f85410bee 0x7e42d881f903be) (w 0x2b9e0168578959f 0x2692574c6d71291 0x16c4561821508da 0xdac1c58350934b)) (q (w 0x26446083bf077a 0x1e040bc875f08a6 0x269257cc4c70b62 0x1e2a4d2cbb50716) (w 0x2ca57cc00315f2 0x286c3af834304ee 0x1e6457c85b1134a 0x144c0fc81df0f02)))))) (q (q (q (q (q (w 0x2ce0018acf0f16 0xb1c4d2c6451341 0x1b0c2d7886f062e 0x7e433f87810166) (w 0x1e2c28987850ce2 0x2892059c003159e 0xb1a437c1df0b62 0x21bc3c74af98556)) (q (w 0x2ce56781f90166 0xd120fcc0fd0f11 0x21be18f82cb047e 0x1964330868304a9) (w 0x2b3e2638be484ab 0x24ca24bc521092d 0x62c5d049338356 0x7c011835095ff))) (q (q (w 0xdbe1b9836f07ba 0x28962d781df1449 0x1292588c183067d 0x25f21a5c34b069a) (w 0x48448b434d89de 0x142c28e892c922f 0x1b2c37180f0963b 0x2ed43c140f18012)) (q (w 0xa4032827b0f22 0x12941bb80f10062 0x190c34580cb024a 0x242c789a111de) (w 0x2cc2a08add0f2a 0x9ee17287990006 0xc607880310589 0x1a0c0658125132a)))) (q (q (q (w 0x1e2c4d088ef11c6 0x1b0c2a087850006 0xb94059878f04f6 0x1b045208afa8167) (w 0x5f45b78b7d00b2 0x1e540048a250f06 0x9ec30c852f05ca 0x21446d40b38166)) (q (w 0x12065c12b05ee 0x1bcc39f400585ee 0x2ca078c7370356 0x2784176427b820a) (w 0x1b2e33f81df05ee 0x1d92371c4230abd 0x1b72379c291052a 0x1b2a36ec2f7024e))) (q (q (w 0xc4458bc50cd6 0x3c426a87368d97 0x3c40c48b0681e3 0x11b40c4814700e2) (w 0xf446c40f1978a 0x1e82078cb5301e2 0x3c43e58189160e 0xc44586cb13c2)) (q (w 0x125a078c27b0166 0x3c4364852117ca 0x2cc001827b1116 0x3e4084876a81e3) (w 0x2cc00188bc84f7 0x13563d187a0892f 0xa441a18171160d 0x19ac26a8b57118a))))) (q (q (q (q (w 0x1fec33f8497178a 0x3c43f880b30992 0x289c43f8b92892f 0x144c2648497022e) (w 0x19c405980f10fe2 0x238c341826481e3 0xc5c33242658d7e 0x1b0c28988a6892f)) (q (w 0x3c4332c18909ab 0x274410d46cb8166 0x24ca019c2f70066 0x2d5435788410b9e) (w 0x201406f8a2c8437 0x15da43fc6710b8e 0x173c2f288410356 0x99418b8030914f))) (q (q (w 0x1a0c32088a70d6e 0x26844718123024a 0x19c409a854111de 0x278401987db0006) (w 0xc629080b30f6e 0xb2a091c0df0611 0x1d5a092c8050f4a 0x2a2420682658e06)) (q (w 0xd0c3608873094a 0x5c418c831f0a82 0x163c0188171067e 0x3c436588450c32) (w 0x1fc433280b28063 0x12018c0f10062 0xc44540f193c2 0x51c06f8aca881b)))) (q (q (q (w 0x240d581fd00e2 0x1996148831f026a 0x2406f81a911dd 0x20bc07887d7026a) (w 0x19b20d4c0031056 0x2c1c3a182b911ee 0x19fc250816301b6 0x15ac0d489e1006e)) (q (w 0x20ac2068665104e 0x3c43eb831713c2 0xc41788250a36 0x209c2668664806f) (w 0x3c43eb80370cde 0x20bc4f088251056 0x23c3a140378006 0xb1c06f879d028a))) (q (q (w 0xbdc36e89970552 0x36c1e387d681b7 0x1fb44f0882f006e 0xde00180b30062) (w 0x173c0d584890aed 0x146c45486b5104e 0x36e3618003062e 0xf12078c9a51455)) (q (w 0x19bc2b585a711aa 0x36c0788881104e 0xdc30c80330fae 0x1ebc059869713c2) (w 0xc01887ed104a 0xc441280b30312 0xab454f40338006 0x11ac24a40378596))))))) (q (q (q (q (q (q (w 0x2b0206dc6710a16 0x1292078c5cf06b2 0x192c48341a98c8e 0x864347836e8553) (w 0x198c10d421996aa 0x250210dc67110fe 0x173c24e836f86b2 0xc5c35986b50cc6)) (q (w 0x19c42e380df0436 0x4dc211863a8437 0xa8c24e41378882 0x1245d9440d8b16) (w 0xac417a8a9b16a6 0x2fb2024c10b0992 0x8ea244c50b0a3a 0x1a440178a65180a))) (q (q (w 0x8642da85e50cc2 0x866265889a805f 0x18440f283910b49 0x184621d855c83cb) (w 0xd7a325c3dd06a9 0x1a0c111466587d2 0x8343f842239342 0x1b7613c83428d97)) (q (w 0x12640a3846d16b9 0x271a3abc4cb1862 0x88c5d5479d8996 0x92c28142238ce2) (w 0x15442a98b7d00fa 0x1b2a3d2c0030d2e 0x88c42087db0436 0x278417a8a768437)))) (q (q (q (w 0x16b434446cb8562 0x132c08586ca8d13 0x86e290821a8d97 0x86c29088f716a9) (w 0xa6e14d823a8437 0x1c920ecc1d903ed 0xc5c5d548819666 0x22a622d8b909137)) (q (w 0x23161b484cb0929 0x2efa16ac2d50f45 0x42c24e48d98996 0x198c1b4840c91b7) (w 0x27142e786af0cc2 0x198c57148ef8ce2 0x21fe338887f1266 0x210401888ef1085))) (q (q (w 0x83419a87f110fe 0x86c4248291062e 0xcd629082230fb6 0xc44218541134d) (w 0x212433886b30d06 0x83419a821b0446 0x1f4c3d240318a42 0x5f425089890fc2)) (q (w 0x1f429d8a608437 0x1f65be85510aa6 0x132c24c88a90ead 0x28ac01b88048447) (w 0x1e44c040378356 0xcd61bc888480f3 0x298448545fb8bf6 0x243d2c0030d2e))))) (q (q (q (q (w 0x15d2125c24b026a 0xfac1f3887f95ae 0xf941f0887e9153 0x2b3412588a90a9e) (w 0x88e0c382228497 0x92e125817d158d 0x92a067c0cf10bd 0xd2c3d2424b8a5e)) (q (w 0x2b1c3d2ca41159a 0x4441998a3491df 0xcd247bc5210ce2 0x23dc05987930c06) (w 0x1e9447781710306 0xf844a043358496 0x23dc2a7878507ca 0x2df40b881831152))) (q (q (w 0x14bc125821b066a 0x15443848a608437 0x213c0018697158e 0x5f410d852f1016) (w 0x86c0be8b7c8437 0x414184421b8a5e 0xcd61b4824b8996 0x21c01284350ea9)) (q (w 0x16cc1bb83b7012e 0x2f9c22d8bb9094a 0x13bc2148c31118a 0x132c1b485510aa6) (w 0x86c338852f0326 0x1a5c5638a6087c3 0x2b341a58b7d0006 0x4fc16587848a9f)))) (q (q (q (w 0x1adc06f831705a2 0x68c3308b6700e2 0x16cc38d85830772 0x118c252837706d2) (w 0x13bc33885e50a9e 0x1b242a984290aa2 0xf8410d854b0062 0x30ba10dc17d0a5e)) (q (w 0xbd44f942d186d2 0x153e2fc8b3287c3 0x24445208a890511 0x154c5be8acd15ba) (w 0x4d4384c009158e 0x52a3d2c17d0c32 0x414454c3091172 0x29b417b84cb1862))) (q (q (w 0x1dda477c1350f96 0x26f2111c7c50446 0x118c25381170996 0x4d4004822314c2) (w 0x10ac21a810509de 0x13bc5be855311de 0x19c400186970aa2 0x88e0be87a50436)) (q (w 0x132c04d85b7077d 0x10fc1c1442b86d2 0x1dde33387f88707 0xee2111c52f0445) (w 0x22023d2c5b706d2 0x2b1c38489490bf2 0xaf4059879316fa 0x1c2611187950012)))))) (q (q (q (q (q (w 0x1c243c288d30435 0x1c260be852f0446 0x14ec35c83790a05 0x2b342a9855116fa) (w 0x1c2400186970696 0x215c407807c8697 0x1c2400186970696 0x2b9a03ec2230166)) (q (w 0x1f2111c9810362 0x5dc10d88d30a5e 0x22ec1dd407d8e12 0x132c04d819306d2) (w 0x86e416819b1586 0xe5400f87770431 0x10ac06d83bb082e 0xda433884cb0136))) (q (q (w 0x25c414e81cc8433 0x641aa41cd92f2 0x1adc06f85c2853b 0xd2e330867116ce) (w 0x20b410d81bf0165 0xe56361820c8437 0x1a0c36a86050d79 0xc7c5f0886b0e8a)) (q (w 0xfa401b83170632 0x22840e988a71572 0xc34b85690356 0x140e03e88450c32) (w 0x160c0d185210695 0x17941b485b30e36 0x19c43f885031082 0x2d2a281c07d0fb6)))) (q (q (q (w 0x42c5d986ab12d2 0x14ee158867105ea 0x1f42e1c2e50f1d 0x210c01885030a76) (w 0x125c19f450380fa 0x343388171092f 0x3628185130d86 0x7f2281cad50c61)) (q (w 0x91c21b8345016a 0x1c2c3dc87330492 0x27145fb83e50412 0x2d62fc82911666) (w 0x1f92104c2e50f25 0x1b2229dc00d102a 0x92a018c031001a 0x1243fd88a106b2))) (q (q (w 0x12628988530f32 0x2ccc2ea85d30a05 0x17e44e28a6913fa 0x14ec148800d019e) (w 0x92c45c8756819f 0x30c43dd81050312 0x19c402480cf0f22 0x3401885130a76)) (q (w 0x92c3cc404985ca 0x94c15140cf86d2 0x27142e7858b0d6e 0xa441b48671057a) (w 0x2a7431986b684a7 0xedc1c2801f0bde 0x2f9c3c4808710a2 0xda406d86711862))))) (q (q (q (q (w 0x11b43338663098e 0x2d2151c513042a 0x33c12982a30f2a 0x15bc03e86970012) (w 0x8543338663159e 0x2b3c06f8c1f0a26 0x14ec01885130092 0xe1445b4031801a)) (q (w 0x11ac1b188510f3a 0x1efc5e28b530f42 0x16ec1048105098e 0x1f40188843001a) (w 0x1262898334801b 0x37c0248c1f0f25 0x210c289800d159e 0x9ea006c07d0062))) (q (q (w 0x1edc61888a9039a 0xc617b809b0b72 0x52c244849117b1 0x222c2dc809b0062) (w 0x278417b8003057a 0x1b2c3f8403180fa 0xc603e86710062 0x1e3c01888151091)) (q (w 0x125a018c07d001a 0x5c436185130ce2 0x3c41da404989aa 0x16e42288b5106ee) (w 0x21cc34184a5098e 0x144c33885411342 0xc400680490f22 0x144c40a88ee8093)))) (q (q (q (w 0x33e40a8798816b 0xc40068049016a 0x10f422480188063 0xc617280308093) (w 0x1a9a078c4651439 0xbc07241cd8316 0xbe30c80ef0a26 0x12843c785b70431)) (q (w 0x3be018800d00fa 0x2d4017c6c3005d 0x33c006803101de 0xc400680ef005e) (w 0x24043ad402f85ca 0x132406581891182 0x210c3c9800d05ee 0x36172802f00fa))) (q (q (w 0x32017c2451491 0x1644018c07d0066 0xb6a019c07d0b86 0xca03ec6b7146e) (w 0x23da05ac031072a 0xcc018820d0ab6 0x1f41fb86b68197 0x2d4c331866b0666)) (q (w 0xc42898671178a 0x44401980b50196 0x27844b3407d8062 0x1f603e8031001a) (w 0x2d60e383730b15 0xd54428838b0769 0x2dd410a80db01fe 0x71c0198513098e))))))))) (q (q (q (q (q (q (q (q (w 0x160c10d85f10062 0x20b41b485a90336 0x19c4006807d0ad6 0xc646e8064801b) (w 0x27d2019c12f14a1 0x171435e40658226 0x182c508407d8b82 0x33e32a84ae8197)) (q (w 0xf2c224861702c9 0x173c5a440db8452 0x59609782f081df 0x212c418819710a9) (w 0x2cf420281a8832f 0x95c0ac804a8353 0xe5c1d1835304b6 0x19bc2578bcf0be6))) (q (q (w 0x56c35986b50c9e 0x854491415981ae 0x11ac283868f08a2 0x23fc41e42098ce2) (w 0x20f414a86248433 0x86c0ac8c0c8437 0x1ad42e785f30456 0x193c32a84ed02b6)) (q (w 0xc21483cf137e 0x239410c41598d1e 0x19bc359831702b6 0xc0b8868f02b2) (w 0x141c2b0855d08a2 0x56c53786b482b3 0x1dd42fc84290ac2 0x157422884530ef6)))) (q (q (q (w 0x5643b788e509d6 0xc283855d08a6 0x56e172882282b3 0x8243b68a1b105d) (w 0x5c40ac845108a6 0x56628385610aba 0x8263f680030fdd 0x3410cc0030e85)) (q (w 0x5c00e87b30437 0xc3d742538042 0xa8e1c084ae84f7 0x4fa19ac5470c21) (w 0x8e435e437382e2 0x151c26082a2872b 0x2fec58f83548547 0x10ec1c082a31652))) (q (q (w 0x11962a386810982 0x12262608547169d 0x1c7a248c07b1895 0x2c3445b8351108e) (w 0x130400f80230032 0x129628d8334892f 0x204a26ac6811781 0x1692281ca5f0006)) (q (w 0x14ee33e84af0cce 0x188a2adc667095d 0x2c022e2c5f90526 0x7c01183dd06a2) (w 0x174e22788591026 0x5622f7c64f1105 0x193c06741598a8a 0x17c632c8a44819f))))) (q (q (q (q (w 0x17c42f788b30d5d 0x122452c84b68bdf 0x12d427285488be7 0x17fc36044e58962) (w 0x4c41a845338a66 0xa409c46118266 0x14455d4029827a 0x1465a28139027e)) (q (w 0xf22318c0970ecd 0x25f45be865989e6 0x1c0c3428ae50a5e 0x1542cc46ab8306) (w 0x1abe570813d00a6 0x1b2633c81111169 0x11c415c813101b9 0xd4c1aa84ae8d97))) (q (q (w 0x13e40cc87428e13 0x1d3c2f1419989de 0x22f416b45e38e06 0x26623abc2bd062e) (w 0x3bc2c3477782fe 0xb2c16381a30c8a 0x3441240ef8642 0x8bc165479d8006)) (q (w 0xb4446280df0cce 0x1a8434f84ef0b9e 0x1682117c3690cea 0xe1c3d0c19d0342) (w 0x8223dcc7b30cfa 0xf72409c7ef001a 0xce43a448458a12 0x211628c88448e93)))) (q (q (q (w 0x1e8c45e867905b5 0x66c0cf83170642 0x7401080170e86 0x86c4ef87ce90b3) (w 0x21ae00e80170042 0xce40b248818f66 0x8dc118819d033e 0x22043df867d02cb)) (q (w 0x220e09784b09103 0x229e18484ef0d45 0x273c3cf85b90ea9 0x1914117873f0356) (w 0x42c3c482c70596 0x7400b802101be 0x22ce54d87a2845f 0x1d542dc87371142))) (q (q (w 0xc2439f8359139e 0x21ec11784ef1002 0xc3a188590996 0x86c3e786850336) (w 0x8be00b8021003a 0x1cdc0e980371165 0x1a7c43d83eb0e7e 0x1f3c23b88590d0a)) (q (w 0x5c010801d0436 0x74c17b873883a7 0x8bc0d0819b1206 0x74e3c0888104f6) (w 0x8be1ac8573114d 0x59213dc2911339 0x7400b87590d02 0x17942c541658042)))))) (q (q (q (q (q (w 0x1ce60d0819b0cde 0x592400c51917bd 0x12020b2c78103a6 0x16cc48141d388c2) (w 0x2eda42cc1a10336 0x1e8a440c19b033e 0x2c6c3d148a7966a 0x66c0cf80df01d6)) (q (w 0x165c59d85949167 0x22cc33987a2916b 0x28f439b48b381d6 0x86c3dc85b11177) (w 0x5c0108b5f0f7e 0xd7a3dfc165003a 0x2c440b248c58e32 0x2376179879e91a7))) (q (q (w 0x19e43d780030156 0x234c18b82d305b6 0x37c0cd819f0f46 0x129a469c56f02ca) (w 0x1ecc47484a78a4e 0xd7c25e87190e2a 0x13ec1ac86470612 0x26c42bd857709de)) (q (w 0x5c3a187c50f52 0x129a293c01d0042 0xd7c3d987150242 0x190c27d896d097a) (w 0x119c4e786a3045e 0x3843a185270586 0x174446980eb01ce 0x1efc3e787c50f52)))) (q (q (q (w 0x37c00e8021002e 0x13cc58a412182ca 0x116c434806d0792 0x17d41ef83fb140e) (w 0x1ecc3ad858b0b9e 0x644416867506d2 0x3ac07380e10e86 0x7400b80210456)) (q (w 0x1f143d481a10336 0x162a036c0df0f9e 0x1f3c0d0836911fa 0x67c33b82db062e) (w 0x1fac4b0422b8336 0xc5c11587af09f2 0x1b43d1867705b6 0x37c0b281210f76))) (q (q (w 0x6840cd819f0c32 0x592036c7bf0f9e 0x7401080171176 0x259c5f1875a8243) (w 0x8ae00e80170042 0x45c11589db0f11 0x1b40b281830272 0x8400b87bf0f9e)) (q (w 0x1f02036c121003a 0xc22090c1b11346 0xc8445341b18a2a 0x8ae0cd819f062e) (w 0x319a037c17f00dd 0x119e46e822f8522 0x37c479811713ed 0xc5c0cd846705a6))))) (q (q (q (q (w 0x14543644467849e 0x119e2338164894f 0x1cdc14881750689 0xb6c18b888105e6) (w 0xc3a186790222 0x119c3d9819b033e 0x7400b802102ca 0x144428283dc88cf)) (q (w 0x15ee029813a8a4f 0x1e22282c5050429 0x5c0b2846709b2 0x2512233c01d0042) (w 0x114c04c818b082a 0xa44012879f0a36 0x5d46338a1b04ee 0x1d6403687b70462))) (q (q (w 0x8400b816510d6 0x1b623387cf003a 0x119e03683531821 0x12d433e88bf0eb5) (w 0x130c2338525025e 0xd4c1ec817517ba 0x1b41aa83cd07a6 0x1a8e0ba875c88cf)) (q (w 0xf64233817d17d9 0x119e03683cd07a6 0x30da364c4531239 0x22fc360875b0bee) (w 0x1cdc036835306ae 0x2fb238cc3430522 0x149438485370982 0x1b41e683d307b2)))) (q (q (q (w 0x1a0423387190d02 0x38c07486d688cf 0x167413786148e33 0x19e424a47a98b42) (w 0x1efe622886c8f77 0x11d63a18475177d 0x1f544d880df13a5 0x11d439f85d10356)) (q (w 0xd541a880030e86 0xf341e9846714be 0x85223ac06d07b2 0xd5400187430a2a) (w 0xf341e9846714be 0x6c23e2c06d07b2 0x1f543a180df098e 0x1cfc2e88351161e))) (q (q (w 0x1d1a3e2c06d0f8a 0x119c52f87c50436 0x1b41ec83cd07a6 0x1d1c26584748f8b) (w 0x297c00187430436 0xf641e683d308ce 0x17443ea447580da 0x19d406f873f0fd7)) (q (w 0xd541a884950612 0xc3a1821b0e8e 0xf341e9846714be 0x1d741a6806d07b2) (w 0x2fb42338a5f08ea 0xf641e683d30f8a 0x2a0c3ad486980da 0x20ec36885a90dfa))))))) (q (q (q (q (q (q (w 0x3cc07380e10952 0x304c16486410c86 0x122c39d869d1362 0x1cd41ab861909de) (w 0xc3a18351068e 0x245443484750eba 0x119c52f821b0e8e 0x1b41ec83cd07a6)) (q (w 0x191c2548a9e8917 0x26c42bb83e701c2 0x281c39f8a4f0fd6 0x86c3a383550916) (w 0x119c52f80030e86 0xf4c1ec84750eba 0x281a245c06d079a 0x6ac1a6c0f3069a))) (q (q (w 0x1d0c3e28bed06aa 0xf4c2338a5f0006 0x1d7403683d9079a 0x17441a644a988ea) (w 0x2fb41aa84a90916 0x1d0c10d87470f8a 0x1d742338a5f0006 0xf341e983d908ea)) (q (w 0x2bc062434d80da 0x162c114824d018b 0x8a4062424d881a 0xecc12685f504a2) (w 0x94079883b075e 0x123c24685bd0fd6 0x1d74434834d01be 0xc3a3874308ea)))) (q (q (q (w 0x7ac3e28bed0436 0xd541a883570c32 0xf4c1ec846714be 0x31615e806d079a) (w 0x8a62db821b1075 0xee2126c3570cea 0x9422c81810e4e 0x1ef412f86aa84a3)) (q (w 0xee4214861f0c4a 0x1cd430c82510132 0x1cdc1a98351068e 0x1d1c2e8891517da) (w 0xf4c2338a5f0436 0x94603683d9079a 0x4e4357811b00fd 0x5dc08dc569027e))) (q (q (w 0x4845f683470162 0x1cdc12885b10eb6 0x86c3a385d1018a 0xf341e9846714be) (w 0x22b2128c06d07b2 0xa04146834d8a5a 0xf8c312855309e6 0xa060c08435093e)) (q (w 0x97c27d84f30699 0x187c31285550aa6 0x1fc070811a851b 0x2b0435782231366) (w 0x10bc43a875b0ad2 0x2641a983510852 0x174448a8281004a 0x119c52f821b0e8e))))) (q (q (q (q (w 0xf4c1ec8735068e 0x31439b806d079a 0x18943de828c80ff 0x24541a3873500fe) (w 0x297c10d87470ba2 0xf641e683d308ce 0x2fb43ae818300da 0xf4c1ec84c70996)) (q (w 0x1fe23b806d079a 0x2fb414082510049 0x174448a83470e6a 0xf341e9846714be) (w 0x1d6a08dc06d07b2 0x10a405b891f138a 0x2de036835306a2 0x17e43ad85b10f51))) (q (q (w 0xd5c30c80b70c3e 0xd4c364802507a6 0x46c366806d06a2 0x297c2e880c50e6e) (w 0xf641e683d308ce 0x2f7205bc0df00da 0x19c43a380b70496 0x1fc24a83090c9e)) (q (w 0xd4430c824d0e7e 0xf642338a5f06aa 0x1cdc03683cd07a6 0x174435240b7818a) (w 0x19d4338873f0e8e 0x1162111c0b709de 0x9361da83bb0132 0x1d742db811b0e7d)))) (q (q (q (w 0x93410d8747020a 0x297c1a983510c32 0xf341e983d908ce 0x37c062873700da) (w 0xd541a8849b0a2a 0x2de0368223016e 0x2dc03f822901e5 0xd441ab86190446)) (q (w 0xf4c1ec846714be 0x31439b806d079a 0x1fc10c8a5e80ff 0xf4c1e683d908ce) (w 0x13bc533407f80da 0xd4458140b78cf2 0x316001874306aa 0x132c5f6897d0eb9))) (q (q (w 0xf642338a5f098e 0x31403683cd07a6 0xc3a1807f0f12 0xf341e9846714be) (w 0x1d0a062c06d07b2 0xd440628003016e 0xf642338a5f06aa 0x1e2403683cd07a6)) (q (w 0x19e410c40c580fe 0xf4c2338a5f018a 0x1e2403683d9079a 0x13240d8407f80fe) (w 0x46e33c88da818b 0x2da20d8c545179d 0xec1dc421b8cf2 0x160c12b83f30392)))))) (q (q (q (q (q (w 0x41c3ac42239076 0x4ac3ac422981ee 0x42c5b5424d824e 0x214047875884a3) (w 0xa3607086ce8503 0x2af21a6c9831455 0xe3406543af8ad2 0x103614882028197)) (q (w 0x10d628f850d0031 0x2c8a17cc2f90b95 0x35c0af44598cf2 0x138c0ab447581a6) (w 0x1166236845882af 0x3032245c515159d 0xe1c38f448d8a8a 0x126e2868498891f))) (q (q (w 0xb2a062c1050189 0x288a24fc241047e 0x2d840a78499007a 0xf60c48515018a) (w 0x1552254c2c30ae1 0x1e12271c4f9102e 0x14b60c281830c62 0x15c642383810031)) (q (w 0x137420c83f11259 0x187e45e84988833 0x2742321c9df0fdd 0x4040a3469d8312) (w 0x9d613a80ae8d4b 0x1f42355c5ff08b9 0x4a43c446c98522 0x10844c64129825a)))) (q (q (q (w 0x24b2210c091087e 0x9fc52446cf8a1e 0x1d9a39dcad50516 0x133c496436786ce) (w 0x1ea60ac89cb06fe 0x1ef6220844d1259 0x1e223e2c18b0acd 0x8fc55c47eb963e)) (q (w 0x1fd211fc5d5138a 0x17561bb838714d2 0x32a06ec2bb01b9 0x60409f40cb8cfa) (w 0x187e23b861e8577 0x82213ac42704e9 0x2d62213c4c30992 0x211e26288178d02))) (q (q (w 0x21a621d84eb1259 0x211a435c1770aa9 0xfc43d1857109be 0x106426288830832) (w 0x13bc214886a8833 0x76a20cc4190f0a 0xfc420c87f10876 0x57428a87f083b7)) (q (w 0x76c3f780030fda 0x1f420edc4ef0852 0xa545d7441994e2 0xcee2fc833a89bf) (w 0x2a4c2f086070bf9 0x14cc30082048bfb 0x15d42bc82470bfa 0x1adc31386b28a67))))) (q (q (q (q (w 0x181e29b86c08bfb 0x1fc43cb84c102b1 0x3d43c446279026 0xadc17b87610b96) (w 0xade09487a314ca 0x204c07284b706fd 0x204c21282b68b97 0x18c463242b78bca)) (q (w 0xe243f880590ece 0x13143d184b50b96 0x24443f844259026 0x109409487410b97) (w 0x2c72094c8130fa2 0x1a640980690efe 0x196c33086670251 0x179433782b711aa))) (q (q (w 0xdfa094c2770b66 0x204c52587f10546 0x2354333865b04ee 0x1e142f285b30cde) (w 0xc5c36f42b78252 0xadc07286b70fe2 0x179433788d50cc2 0x4a43c282770b66)) (q (w 0xa8419b876681cb 0x396094878501ca 0x3941e2817d0fe1 0xade29b87f08253) (w 0xa2419bc4070c0d 0x2b745be85531512 0xd0c30c87f70fd2 0xf143f88129148e)))) (q (q (q (w 0x14dc03487ed01ca 0x1a607283c50fe2 0x204c2fb85a31431 0x9bc2d040e580d2) (w 0x19f41c3856b0b52 0x181a094c6130c2a 0xcec3fa426f81ca 0x1fc2212c377070e)) (q (w 0x1cec633426f84de 0x3044309c785049e 0x9bc3608525084a 0x1fdc03487fb01ca) (w 0x184a034c6971026 0x204c25887f7025e 0x130415b40e58d2e 0x1754292881301ca))) (q (q (w 0x1b0403487f31026 0x1f440ef853a81cb 0x319c3f882910982 0x17dc09787850a6e) (w 0x18640728a19070e 0x1b22137c5251026 0x2eb452582b78b62 0x131433387f10f0a)) (q (w 0x9bc25884b90982 0xe1c33e85f70a4a 0x204c30c80e51432 0x154c30e834284df) (w 0x1e1413787f10306 0xadc633442581ca 0x130425a8667175a 0x19f42fb8785084a)))))))) (q (q (q (q (q (q (w 0x18640728a19070e 0x2ebc1b342b79026 0x204c26284b7125a 0xa440f3807f0b96) (w 0x199c23787d10b4a 0xadc0ca8033000a 0x28641c3867d0bee 0x1630c881301ca)) (q (w 0x9c1458291041d 0x1e1403f8c670062 0x1409781310266 0x394300826f15ba) (w 0x1fcc40987f70fd2 0x2445ae400580d2 0x5dc3f48418804f 0xdfc2ae40e58f0a))) (q (q (w 0x1fc43cb84510982 0x83e00287fb1026 0x2b6056815102d9 0x16640eb893f000e) (w 0x1c1428344800f 0x1ca412286e70dee 0x2df430289b90e1a 0x13444428abd15ba)) (q (w 0x1fa42a5817b0a92 0x15a41c083770fee 0x1a43f983870fea 0x1e40985250ece) (w 0x17ac0b6cad10d69 0xdfc2b3857102e2 0x1e5c313845103af 0x1fec3d180070fe2)))) (q (q (q (w 0x204c2568381000a 0x26e41448340800f 0x2b745be85531482 0x2af42cc82610a6e) (w 0x143fb87e9110a 0xe1c3fa856906ee 0x83c0bd80690fe6 0x1d9c4098381000e)) (q (w 0x9be0728728800f 0x173c2bb81ed1221 0xe0410785690b32 0x1fd41bb80690fe6) (w 0xa163e88813070e 0x5f463381f10279 0x303442381170f0a 0x7c6409868108de))) (q (q (w 0x13bc0b88a910aa9 0x2843f683ff0192 0x7c42b883df17aa 0xea41cd8bfb0f12) (w 0x318c1428639074a 0x1e8c3fb87e90fa2 0x1c22a80b10712 0x17dc30185690b32)) (q (w 0x83c44280050ff6 0xddc03487f30702 0x28640983870fea 0x26431c81e1042d) (w 0x73c05085b90542 0xddc44285990bee 0x204c1c387f50ad2 0x1c22a80690fe6))))) (q (q (q (q (w 0x2442050c0050ff6 0x15c4268817d1786 0x2b743d187f70fd2 0x180c30280a10a4a) (w 0x1fcc2b483770b2a 0x204c1c387f500d2 0x152c0508af3000a 0x1e5c31381d683c3)) (q (w 0x28425681e10fe2 0x1e8c1c0800708aa 0x1e00287fb1026 0x5c42f5851702d9) (w 0x143fd87970f52 0x28640987f10982 0x189c05084a51259 0x1fc426080050f2e))) (q (q (w 0xebc53940a19026 0x14b4064416d948e 0x318c05041d782e2 0x112450a863883c3) (w 0x7c600287fb0bd6 0x1d9c0b680a503ad 0x1641ef87f70fd2 0x7840f885ad0fea)) (q (w 0x143fd84490fe6 0x2844098bd50fda 0x28429b87d100d2 0xd64555848280b3) (w 0x1340448ac90772 0x75e29b80a082db 0xc9c10f8a970489 0xd1413e828883c3)))) (q (q (q (w 0x2a64387875103c2 0x154c56e87070e16 0x154c0f8c33703c3 0x1fa43c28183148e) (w 0x2fc2107c3df0fee 0x16e40eb820f098a 0x11245ea87ed00b2 0x1a5c03487f31026)) (q (w 0x28400380050ff6 0x784216876680b3 0xee429680990aa6 0x1fdc3f485b903ae) (w 0x1c00287fb0fe6 0x1a4050847706ea 0x97c2ee41e18d2e 0x181c0be833f1222))) (q (q (w 0x1a5c05087f715ba 0x2840f087d10a6e 0x226c35b41e189a2 0x83e34780a11156) (w 0x87e27b87cd18a1 0x1a43f9820f03c2 0x87c3f941e18142 0x7c2107c0690142)) (q (w 0x1e140c1892503ae 0x143f987f70fd2 0x1a5c03480a109a2 0x15a429941f1841e) (w 0xedc30387f506b2 0x14dc0488add15ee 0x1fa410781f1098a 0x1fec3f988130fee)))))) (q (q (q (q (q (w 0x2842688007000a 0x2e4a107c69700d2 0x83c3f688ab097a 0x786409846f03c2) (w 0x11543b3817b1249 0x143fd81e10852 0x16436741e18142 0x7c426284d4841f)) (q (w 0x7c6409846f000e 0x12541ac853710fd 0x7c43f688ab097a 0x11bc10781e10b9e) (w 0x1fcc4098059125a 0x2b2202cc0a100d2 0x2aac24180e3015a 0x16e404983b906b2))) (q (q (w 0x1ca4375874501ca 0x291c4388a990e0e 0x2b742a8855316fa 0x4cc0bb87ed0f12) (w 0x1e1425e81170262 0x1a0442384af0972 0x204c3fb87e903ae 0x1c34b80690fe6)) (q (w 0x16421e84010142 0xee2056c0050ff6 0x38e3c4809303aa 0x18f42f686a903f5) (w 0x1b2c0a98a650c72 0xee40388a8b002a 0x63c071801506ea 0x1d1407285b902da)))) (q (q (q (w 0x2a6438387290162 0x12f43f68a4710e2 0x1fcc3d187f70fd2 0xf541e5854b000e) (w 0x143fd843d0802 0x2df42a981350846 0x5dc034855109de 0x1a5c29280591026)) (q (w 0x291c39440e38142 0x30cc2dc87ed01ca 0x26bc5538789163e 0x15445be84ef01c6) (w 0x1fdc3f4813502ee 0x1fec21e8401000e 0x204c0568525000a 0x2462056c0a100b2))) (q (q (w 0x1a040568785098a 0x2b02056c0591026 0xee41ac80e396f6 0x1d140b687890126) (w 0x1fdc3f487070792 0x290439480e50ad2 0x1c3fb87e9044a 0x11c422d843d0802)) (q (w 0x28440984690fda 0x199c46587f50d2e 0x197402c80050ff6 0x1e1403487f3015a) (w 0x1fdc3f4826e81cb 0x1fcc22d82250802 0x11a43f680e50b72 0x1fd403480a11026))))) (q (q (q (w 0x143fd86671196 0x2904056865d00b2 0x296c07140e58142 0x131401383b706b2) (w 0x1fd42b4822501ca 0x11c423488cb0fda 0x2b432e845b0cce 0x28402c8401087a)) (q (w 0x1fcc00287fb000e 0x204c3d187e900d2 0x169c06540058d2e 0x15940ed8560800f) (w 0xae409882ec80b3 0xe143d240698d02 0x11a455340a18112 0x42450940ad897a))) (q (q (w 0x38e26d81508197 0x11a43388b1d0c3d 0x24dc3fe40e5897e 0x11a43408bc901ca) (w 0x39648d84bf025e 0x546056810f03f1 0x14940728ab10f09 0x1444496416d89de)) (q (w 0x13740b687f10a8e 0x19c443687fc82db 0x11a4292816d0932 0x12cc1b5861082db) (w 0x1e8c24c83090c9e 0xeac16d08d2 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,712789),(2,16980017204),(3,1085494519158989007),(4,548888),(5,5704802357),(6,16980287575),(8,7584071727),(12,119860593524869),(15,119860593524871),(17,119860593524883),(18,657604719426961424),(19,950348592085876873),(20,17593863946245),(23,307041170003677785039921643566),(24,4169441597750505914404),(25,127008023134361),(26,74357830281905344559308966),(27,30528476340580330452099078),(30,604182749218571704770948702356),(32,76472970819332340091977876),(33,13503566162689427882044),(36,132505782591621),(40,262473817100029646079260827668),(44,77379554490087313092378676),(48,9335115478367811158180),(50,8449568153646822473861),(51,122607224676495),(52,118209849376915),(54,1335409),(55,22541666254865),(60,238713322386694149),(62,107),(63,80273342496881),(80,8449568166842706763911),(85,8412530502476195242009),(86,14430150791),(89,1139537711398584407),(90,73753182891143744342892677),(91,959382182505652317),(94,1548313),(95,76473450434699700238286993),(96,8389402677),(98,123709353918617),(101,73752444949314401802985605),(103,1103503968993730758),(104,382843355748802585),(109,8892375605099149762725),(110,7748474768760792842387),(113,1270067325613334546),(114,968391029953863732),(118,67627549253702),(119,8560320682276428357652),(120,51682885181459),(121,1026940575633997924),(141,8117526774614708363417),(144,486444288650149893),(145,990910679573102613),(146,544758907138594382882588139556),(148,1080995317578129614),(155,5192923329041194539364670300881056),(168,968391029953830964),(170,1103503969262198971),(171,121508518387858),(172,9445872500154771898583),(173,117661971939353),(174,53332488675408),(176,8117549265121833009292),(178,1335320),(182,67405584405346448969990196),(183,8187772975),(200,125908511531156),(201,125908376821907),(202,127008022667411),(203,76171218578922891765350484),(204,4361203391989789400602839052197981),(210,29140078370836),(212,463918595811434566),(214,454917444138770437),(216,74357239927539943622721671),(217,14905203422929881440260),(218,88255274419400942389723140),(219,10773348927599370608644),(221,1139511872942538905),(228,810742502202318980),(229,68916815426303685291212965),(230,1013431976714764433),(233,50583239294995),(234,66498890040635477088960564),(236,88859811093664354722414601),(242,9076838540037728886919),(244,1035923583082487942),(249,995413179688255574),(255,2535576054278599099717986134999084),(257,8389042224),(258,279807395833728110513388732462),(259,62129655119919),(260,117661972725812),(261,1842030525804879918),(262,140754468642997),(264,1031445275444158597),(265,1139548160853287093),(266,1031448024491663570),(268,954843394345042007),(269,8117553797861740028052),(272,1071984270167023791),(273,343045172178530189379176481680781819052197),(275,1806001728584532012),(276,7896021699202881994838),(277,1098995418006528061),(279,7583637529),(282,4026867729),(284,67627347927078),(285,102266259734690),(286,6789217066326187851929),(287,62129320009773),(290,55531914371117),(293,120960574849177),(294,963854443031330902),(295,491545),(296,7859159753297432559769),(297,16980295843),(298,138004280434854),(306,277332120402588641210264829996),(314,16040190086),(317,307042075775538654741461844009),(320,7895967656007152246870),(323,1139536064882180192),(326,118779396986059571631013892),(333,8892168410377017901201),(334,65894242622850079749456006),(337,1108009217821393103),(339,1450016),(340,53332152991795),(343,68725651120160),(349,436862909092601864),(352,2251609936497483573855380341899308),(360,1031445275242340500),(361,846777897163456660),(362,1098981675520778292),(366,1107989974287294614),(370,712729),(371,67077793480751),(375,846777897163497605),(380,7932915196146662686868),(383,549493036112388155),(384,454889953395154949),(388,990910679573102740),(392,9076897086833086128283),(394,5071206585475893846513996392792251),(404,103915996954786),(406,139100905914530),(410,9445746396616225120463),(413,7584145478),(419,80273342496835),(421,626468994877572400713564594212),(422,4612140932571314167849),(424,887298196832829572),(425,896305396087570564),(426,950348591616016516),(427,124804368744580),(431,1459212463857246212),(432,1459221259950268420),(439,887268506998317097),(441,88512363921416),(442,1026937276964839556),(445,262474421489161483201370275844),(446,1468220762757849094),(449,8560329700476303057032),(455,8302007728900203028615),(458,7382818854),(464,88255311515560969450618884),(467,62129655373872),(469,62129789788198),(470,1777731),(471,463926293466570784),(480,132506520756388),(481,7584186415),(482,1139543212245655728),(483,7583793193),(484,15053020595190753755202),(486,923326993851793540),(488,68723436593188),(489,932334193106534532),(491,67077122302031),(492,986377388634980484),(493,10773132750418941878293),(494,119860593524899),(496,9076897062090248994964),(497,563003284902903825),(502,120897083408414749952999442),(503,70126110225840184721735812),(516,127008023158934),(517,8389255239),(518,68727060471849),(519,4058707082415199346758),(521,968383332164452484),(522,1013430876867518624),(526,1031423831812808851),(528,7969925792727800356997),(531,1013429225250824244),(533,1031441426616230041),(536,7748492794154418602131),(538,121510330744965),(540,74356280539201229489848452),(549,139103590523025),(556,972894630655205523),(558,2535563671855448907461402672087084),(559,309517049676330112222436499502),(562,1044958823038181538),(563,968354193227153521),(570,846764701010518156),(572,4501446957881608413234),(573,68726725238869),(575,3726688205987186515988),(580,1153045214095073440),(581,125909182619796),(582,9076811514592278274198),(583,8892371098751481864388),(584,22541666271249),(587,557138912068617926374031491174),(589,9002997515050207035540),(591,29140346839060),(593,68727664844845),(595,123709488275637),(596,168797668211063804863480794034140954927141),(600,999917878962077846),(603,123709488226454),(615,77380144799410672119685280),(618,972895731106496665),(620,8389042201),(623,925713),(625,563003285440143392),(626,74357203020540446961614998),(629,127008694296791),(632,20605305834442053463912292776342470700),(639,262472305979671137239970709570),(640,8389492795),(641,981902380739707084),(642,1031448024424554706),(659,1013431426489106595),(679,62129319927895),(683,7932937719094011281558),(684,68725584339012),(685,9076820523440800456902),(694,15436906723),(696,981902929958592674),(701,175654130839355399),(703,117110136447109),(704,77380587606848379209236642),(707,1062977070777794724),(710,8188207207),(712,16980025497),(713,436871705521209361),(717,495452588557590569),(721,130857387729111),(734,436871705521192977),(737,123155503644759),(738,508963388110741521),(739,77380587498685011130130452),(740,1643850149081956356),(742,1139543212245655733),(745,626465669999504546960073957460),(747,563017031214342189),(751,7932928701997742473364),(752,13429788193594314162220),(753,307042076882518952194490089516),(759,633901773380059439514267467926),(760,1130522268155822230),(761,9445746393866840514580),(762,1135039063399170220),(765,508963389520404559),(766,76473782561672966346342588),(771,901217),(772,13503521126143398363182),(775,9445818460806728515759),(776,968382232652865668),(778,131957436039342),(779,131407076245678),(790,76473819184912146277613718),(793,851279296895164548),(795,2150145887743171632728848044654617),(801,117659824791604),(805,65894242622850078675615876),(811,4612176961917619044372),(812,1010196854899879905402200621122),(815,9076843046387410583687),(818,1459226208289464324),(836,1153054011261837488),(842,138555311210682),(846,8302007711854148894853),(849,684627416702812193),(850,7969714099905612546181),(851,8302034753247350358161),(853,20771479621279251839931340023090495532),(855,3800484196624749502471),(858,1153060608667254972),(860,53332152991769),(869,118207835963539),(870,47830903496724),(872,1787965337157812228),(873,414377898519330836),(874,1751958533056086060),(875,1823994134176776196),(876,1842008532686258180),(877,7748447747163028619411),(878,3154452512),(879,53330340872217),(880,3318029),(881,72241619747717941724569760),(882,9445872508951535780027),(884,3318043),(887,3252517),(889,92368641335345),(891,3252519),(892,1769972931565568044),(893,1787960941393371154),(894,1783483730447679532),(895,55528894341140),(896,1819512527466643500),(897,1842030525603495980),(899,14352044320389790793794),(900,609133602681357510002217107588),(901,14499618272979467206722),(904,2056286),(906,3252549),(907,3318085),(908,14942245541958624911366),(909,1139543212245418148),(911,8892371098751481725124),(912,3318087),(914,14942340130748496445506),(915,75318694191124),(916,14610298737421724516418),(917,3318097),(918,1135008823070654488),(919,8892371093803142529220),(920,1044961022799421573),(922,80273342496875),(923,756685010740740136),(924,1139543212245418147),(925,37480869867668399995650097),(926,8523251547149626941587),(927,1026900988382969956),(929,954843394345042004),(931,1134987379439861884),(932,1107987775263981731),(933,7969952820925654245509),(934,972891882010476553),(938,1080944183911415920),(939,73751264213560904129347645),(940,963850593599782998),(941,1035908187637710950),(942,684627416702812184),(944,968375086901174407),(945,9445872477612233072813),(948,71637415128356456358346950),(949,1008886589873487968),(955,32988100501521),(956,9445818456959444320409),(963,139104395993241),(964,810728206269186100),(971,9482765963555997745204),(974,139103254085719),(976,1108013067185733795),(978,8449568166842102784136),(979,1040435979876663446),(981,68726255427661),(982,7969961822626411495577),(984,385041),(986,1031448024155627655),(988,127558852304982),(989,8117540287063797563573),(990,8892344073304956895284),(991,1008926177124515965),(992,454892702778163205),(993,563012082741289047),(994,9445746396616225063057),(995,490945691066671136),(996,626470506219336878835851903152),(1002,486444288650321940),(1009,9297848146915528573052),(1013,574469467897412983883866095668),(1020,9335151507164830122189),(1024,1013431976446238880),(1026,454900949786730537),(1028,68726255394893),(1030,262473816140686350512724017158),(1032,2150098844208105591415721020260358),(1034,7584145495),(1035,999917878962176153),(1036,1026915284316102793),(1038,604183654732200676539210301577),(1040,8892362091552226476165),(1046,127008962683044),(1053,623995533130310267332200071364),(1058,123709890871459),(1064,123709689569415),(1068,132506520821923),(1072,62129655382057),(1074,1135026966690889852),(1076,69823768085966836678950964),(1078,1024094),(1079,29140078297108),(1081,770131),(1083,1103494072113733764),(1084,382838957635182617),(1085,8389361724),(1086,9002984002601855647877),(1088,1098995419416273059),(1091,69823657410009289765077124),(1092,13540387581146570522690),(1093,119307280056404),(1094,119307280056406),(1095,9335151512112632447172),(1096,9003074083391570215081),(1097,1040450275608510614),(1098,8389509214),(1099,8389509217),(1100,68726859505751),(1101,1548385),(1102,47834460618772),(1103,1135030815786934396),(1104,463926291520200745),(1105,6789217058628868161672),(1106,990910679573176468),(1108,4462664967282427803512542579458180),(1110,262470492037476332793191841836),(1111,118211795656837),(1112,7895891064022731325464),(1113,1139500321626857493),(1114,12027772588649064611918),(1115,1035947774888738918),(1116,887298197302730884),(1119,7584145502),(1120,139102718173331),(1121,1031425481885646996),(1122,1837514832556367876),(1123,9445872508950931939516),(1124,1153060609002676412),(1125,1108018014988288207),(1126,1071984270166769830),(1127,1071984270166769833),(1128,139100570427540),(1131,1139544861982810300),(1132,1031441426750316692),(1135,77380587593335931865440464),(1136,68726725271643),(1137,770099),(1139,77380587521269540660576461),(1141,1153060609606820021),(1142,67623522172948),(1144,968375086901149846),(1146,118761551667348),(1148,574469467454236214166309511188),(1149,8389492796),(1150,15905824828),(1153,1044961022799683748),(1154,74357940935341590908985522),(1155,53332153090118),(1156,307042076661112990063823175724),(1158,2271904730338006202848682145497134),(1159,90712930852902),(1160,794672),(1161,32039670540121858879045636),(1162,68726724976693),(1163,391835709717291015),(1168,20771378196846996932004104412875571244),(1171,463893304023654407),(1172,20605326119331164229889256190315429929),(1173,125906229338245),(1175,139100570427539),(1176,981897982156013608),(1178,139100570427525),(1179,1826941),(1180,8389492828),(1181,76473634987712128990462130),(1182,794683),(1185,68727664943149),(1187,6510313504),(1188,1819516378978623520),(1189,74357940935341591244529842),(1190,68727664771125),(1191,83015275585556),(1192,563017029805252677),(1193,1098981675520925860),(1194,7231862348606625349765),(1195,563000534983155748),(1196,140754468692149),(1197,563000534983155732),(1198,563000536660877337),(1199,108312969494662),(1201,8117414157133347430533),(1202,122608030015634),(1203,127005741097110),(1205,382835108740366361),(1207,6510215193),(1209,108307600261140),(1210,9335137996365679403184),(1211,75566940623003356736667826),(1213,81915763957782),(1214,53332488675353),(1215,8560320698775009263749),(1218,1013431976714248337),(1219,1024097),(1220,963862685744357416),(1221,9224480056518695886995),(1223,1819512527668027438),(1224,1139529467276443801),(1225,1085495069049110703),(1229,1044962122311188646),(1231,8560262142083107954821),(1235,67077793439838),(1236,7583793197),(1237,1564845),(1238,3763487110841554223108),(1239,118761685827731),(1240,563009333827960868),(1241,25390246427772384673071110),(1242,66498779337645340180627590),(1243,131957435981998),(1244,33551491928950896100589612),(1245,8389533741),(1248,604180027954741832651149353093),(1249,62129319985222),(1250,62129655570480),(1252,9445872500154570481824),(1253,77380144799408473029337248),(1254,972878685320454277),(1258,508967235126427693),(1259,9298194932881452474438),(1260,9445872513900143747260),(1262,1080990368634101844),(1263,1024087),(1265,9076843046387410083975),(1266,123709689569413),(1267,8892402629997261234352),(1268,77380587521266241387331744),(1269,8302021240249378193558),(1270,123706870472837),(1271,238718270792957957),(1272,1040432680938946695),(1273,9076897063741395484820),(1276,1107986675551035542),(1277,56631627382820),(1279,1040435979876737174),(1280,8560329700476370092167),(1281,131951059410985),(1282,56631627399206),(1283,1031445275242807444),(1284,9335151500565008048237),(1285,65287897906426778783719557),(1286,1139534415213011092),(1287,9003096603039176081613),(1291,9445818463006959730857),(1292,1080990366486618164),(1295,63777626147688221615734916),(1296,77380144799411771899838671),(1300,124809201172684),(1303,1098996520874180756),(1304,9002857885867424759941),(1305,1747442840008957956),(1308,131399223705648),(1309,7583637536),(1311,7674638256168252833801),(1312,794715),(1313,7822234720708013883476),(1315,53332421550112),(1316,37480611392548597437677612),(1317,6509953049),(1318,62126433837088),(1320,1040449725516685462),(1321,1153060608063275196),(1322,46731391868947),(1323,990911778010693765),(1325,53332421550148),(1326,134702322122836),(1327,981902380337037398),(1329,1008890439170834528),(1332,62129320009798),(1333,936845490254913669),(1336,14647097636780345917465),(1338,29139474219027),(1340,563003285440167968),(1341,16912310332),(1342,1098981675319459988),(1343,8389361723),(1344,68727060865116),(1346,8187682863),(1347,68725986992195),(1348,6308634671),(1350,563017029335531597),(1351,6510313497),(1353,307042983687519092713074475052),(1354,609139043400997663483308130470),(1356,277330608654923736974124138512),(1360,1108007568553975958),(1361,7181475876),(1362,47834460635158),(1363,118761685926023),(1364,1135025313731870844),(1365,110016824881920224040419396),(1366,12684599388),(1367,9335178535360133865660),(1368,53332622934041),(1369,56631425687559),(1370,56631627227183),(1371,382828510462550021),(1372,59380540940324),(1373,262473817100029646078455365636),(1374,463924644199129120),(1375,125906699329705),(1376,59380540940356),(1378,10847149441632870662150),(1380,15089819494548301324294),(1383,1031448024491663508),(1384,1548320),(1385,815235105438089240),(1386,901179),(1388,32038674249289998237229062),(1389,62127776063527),(1390,770107),(1391,491537),(1392,56631627014151),(1394,67076719501344),(1396,279806487847924655903637291012),(1397,8389091360),(1398,2271899778577775274351287710793772),(1399,12064648055249806393410),(1400,1819512527466668073),(1402,8560329700476840444040),(1404,32989308690452),(1406,53332488609824),(1407,9335137992517187502225),(1408,1139534415213011140),(1410,14942340134597927993410),(1412,9076883579334148350118),(1413,563003286044188704),(1417,8560262142083711697029),(1419,1040453574210543766),(1420,1318972),(1423,1044953874766020741),(1424,70126110225840185393381574),(1426,138555311235258),(1427,508966138433806377),(1428,122060287959175),(1429,32988368936977),(1432,1026922432013565992),(1435,56631627210784),(1442,454914145603756037),(1444,68727664902197),(1450,9445872513900143747292),(1453,262472003526792244406432153644),(1455,7584145505),(1456,7969822190145161560199),(1459,1022438075987951764),(1462,756688860038086696),(1464,6789122479188201316485),(1465,9076770979996407218326),(1467,74357424264358696855126184),(1470,53332622811168),(1475,563003285842878496),(1476,1024110),(1479,131956831281231),(1483,8389156914),(1484,9445818456959444811991),(1485,120960776315013),(1486,117107988676675),(1487,8302034753247350751377),(1489,10847149439983603220486),(1494,1071984270166999255),(1495,393233),(1496,335889),(1498,127008962560169),(1500,70126147096801536703266948),(1502,262463237744553761983627837444),(1503,1031443076219551892),(1506,9335065929974743187604),(1507,76473782561666368001384636),(1509,2751725585),(1510,563003285440069692),(1511,9076798002144061571207),(1513,7584145475),(1514,139102651064525),(1515,139102651064473),(1516,8892375597402702774408),(1518,981897982155882520),(1521,8389533799),(1523,1031445275242569881),(1524,968373436022988947),(1525,9003002018649833898131),(1526,1008926177124515936),(1529,1071984270166909094),(1530,9445872508952140120269),(1531,62129789599785),(1533,122060287959187),(1534,5839142937),(1536,9335151498367663227076),(1537,454892702778335252),(1539,65289927291495658212761735),(1540,6789122479188201341073),(1542,9076798003793396162710),(1543,8892375602351109079176),(1544,1013431976379072665),(1547,8302007711854148894868),(1548,1107985025880760470),(1550,67077793480783),(1553,7932820611758193541265),(1554,9335137994716412084412),(1558,68725987065941),(1560,120960574496901),(1562,1153060608667295932),(1568,7969822190145161552008),(1572,37783433332423694330839084),(1574,9003096605238199337156),(1575,382835107062530056),(1576,6510313552),(1586,534850247008244319655849689222),(1587,393241),(1588,1450009)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2689798 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e220ebc5f7112d 0x5b4056836b17f6 0xc242778a8e815b 0x3943c287f1015a) (w 0x35c1ec40ad8a2a 0x11a42b8836b09da 0x194406784b3179e 0x2b424c83090c9e)) (q (w 0x2b60b684690f46 0x544056851f03a9 0x33e1208342815b 0x1852056c4bd0159) (w 0x184420440d784e6 0x10cc04e415186d6 0x2ef204ec0bb0172 0x2e62b48ab50d5e))) (q (q (w 0x6a205dc0e70519 0x49c3a1416d8806 0xb41af41a98256 0x65e0cb8866805b) (w 0x47608c811d0da1 0x75640f800d0ffd 0x76e33f838b0cbd 0x17d427088cb10c9)) (q (w 0x160c0e1849d07f6 0x20b423680ff1316 0x1d1c33b867f06d2 0x7862b581db0e62) (w 0x227441f8a391759 0x219c06f87e70522 0x9642f482db157e 0x16242c283590b9e)))) (q (q (q (w 0x19dc158856b0386 0x7c62d481e11062 0x219411d84731209 0x1f3c2fa88cb1326) (w 0x35c2cf41f98cfe 0x19fc18a82d705be 0xc1c3d341fb8562 0x35406c81fb059a)) (q (w 0xac433f866d08e2 0xb5c17186da841f 0xb3c39e421f8562 0xc4c30a859f043e) (w 0x83c331830b061e 0xbc2107c67f0476 0x1a54139866d01b2 0x83c11981e30442))) (q (q (w 0xf3c1b285e70b12 0x19fc3e781f90796 0x1d1c0f086770562 0x16a42b581db0e62) (w 0x9cc17841e183e2 0x7c633f81e30442 0xc1c0118a0f03f5 0x19fc4cd82f1083e)) (q (w 0x198c33b82b10ad6 0x36406a847108da 0xb7c16b41f988e6 0x8a0fdc2b1060e) (w 0x16141fb85f51196 0xcac166820f8b12 0x15ac33f831513fe 0x11b4331822d0cee))))) (q (q (q (q (w 0x88623980d908e2 0x8840fd81f90b3d 0x19dc2b5867f01aa 0x26dc507802283f3) (w 0x1a4c4cd859f083e 0x15ac15881f90cda 0x7ee11986770cfe 0x34c4ff82cf041d)) (q (w 0x1a4c18781fb043e 0x19b418886910616 0x15ac33f822d03f2 0xb6a0fcc6770562) (w 0x70c2c2825901f6 0xac42b581e30476 0x7ee0fc80210cee 0xb3c2c285e901ad))) (q (q (w 0x7c417882ed0476 0x8433b82b101a6 0x167c4cd841f03f2 0x83e33f856b03f6) (w 0x70c2c2825905b5 0x1a3c011421f8cee 0x277c41942218ff2 0x2a9441f4225912e)) (q (w 0xe642ae82251062 0x139c4da883b072e 0x1b1434a8b25079e 0x4c406c866d0442) (w 0x8ec01a81f1022e 0x107c2fb820f043e 0x7ec4cd859f06ee 0x19fc00d802103f2)))) (q (q (q (w 0x6e33b82b10ad6 0x1daa01ac56b03b5 0x76c1a840d99132 0x70c10f8589008e) (w 0x6c33b82b10ad6 0x7ee001875883f3 0x1cc400d80350e86 0x21643e540358ad6)) (q (w 0x25fc1a8420f80da 0xd4c0e3821f8b12 0x15ac2cf859d03ce 0xd4107801b0cee) (w 0x1fc3aa42218cfe 0x19dc10f81c7044b 0x1ac0f889b6843f 0x15ac10f81e71336))) (q (q (w 0xd4107801b0562 0x131c06c406b8442 0x179431481e1076a 0xda41a987590b06) (w 0x17dc03581db0e62 0x15ac01a820f0442 0x197a01ac01b0cee 0x17d2035c67f0726)) (q (w 0x161400c832b0c16 0x11c4af837105b6 0x11e33b856b06a2 0x125c3b581991271) (w 0xf4c3aa85e50e8e 0x71c2e78467079a 0x252c02385890b06 0x1e840f181f90476)))))) (q (q (q (q (q (w 0x19fc2c785a10b3a 0x1ac00d86770562 0xd41c3856b006a 0xd603687ca8037) (w 0x6a023c46f1275 0x5d409f401b8b52 0x36628e86b680d7 0x27c20f0c5410d81)) (q (w 0x43411241e38256 0xc3c640fb81f6 0xc3ec41f18f16 0x87e0bc877083f3) (w 0x186c20884d31219 0xcf435f86bd04be 0x2d241f5869714f6 0x886190887b0d0a))) (q (q (w 0x3e607c810907a5 0x2222119c449077d 0x21ec34f804307d6 0x1a1435084d30d0a) (w 0x10e5c4886d0822 0x8ac19086790f45 0x17942d980608457 0x1b43e581a10336)) (q (w 0xcf4121869e80c3 0x1ce401a406d8646 0x68633c8880806b 0x258a126c12f0499) (w 0x19bc3fc4259830e 0x9ce28d8afe84df 0xcd205ac6770169 0x11bc0d8427d8982)))) (q (q (q (w 0xa16260848e8363 0x174a06cc67101b1 0x16fc2f142898886 0xa862238868851b) (w 0x4da132c5c104c9 0xf7424b41378d86 0xb360708a74856f 0x2292018caa30061)) (q (w 0x99c05742cf81fa 0x1ff2057c0c90186 0x2caa064c79b01d6 0x6411242678646) (w 0x13ac1b282b685bf 0x18642c78285000e 0xd4c1aa84d4800f 0x1a1c26986a0850b))) (q (q (w 0xb8e07e8bea856f 0x20a2183c44f116d 0x4fa185c003001a 0x319c0ba8277147e) (w 0x62c45b8289014a 0x146c234849901be 0x20a45eb87930ce2 0x1a9a052c30b106e)) (q (w 0x20dc05282898a8a 0x29628d818b0616 0xc41b851b0511 0x110c18342898316) (w 0xa2c21b8624860f 0x1c2c45682050e66 0x1b043458601171e 0x215c4078add0d7e))))) (q (q (q (q (w 0x213442d80b10a96 0x151c45b83df0896 0xa24183855f0a4a 0x20dc0c5851b017e) (w 0x2f446440b18006 0x2c2183c6c30513 0x2c600188370982 0x29422185470abd)) (q (w 0x20a40c5851b0976 0x3441b40a58162 0x2960588829014a 0x22da058c30b106d) (w 0xa54633430b84fa 0x23240c4885b0f26 0xc3e052877513d2 0x1dd4187831715bd))) (q (q (w 0x146c0ac830b014a 0x137c42d430b8162 0x2943ba830b0d86 0x2252052c0b10982) (w 0x2b7a185c407080a 0x343eb430f8642 0x24435243118fce 0xed41fa8b208627)) (q (w 0xc9e28a8b9a862b 0x141219ac8010ae1 0x6043be433788d6 0x41c07b87468683) (w 0x32c33589c086bf 0xd9e2868a068197 0x15ac41683690445 0x13ac44f8b1e8447)))) (q (q (q (w 0x88a1b8c84b0982 0x4d439642238cea 0x19e43e7803c86ff 0x212c1bf84c90216) (w 0xe4e0c3877c8717 0xdfc158889b04a1 0x4bc17c437f8716 0xdfc4188003107e)) (q (w 0xac447842f98206 0x4b445180630717 0xdfc4188003107e 0x177a031c1350e5a) (w 0x18c1af872d025e 0x20c4001883f026a 0xa3c1c9406386fe 0x18c3f381710686))) (q (q (w 0xc8c1a2406385f2 0x4140a742f98506 0x176c12288fa86bf 0xdfe297886c848b) (w 0x28ca1c9c0050ff9 0x238443643978e0e 0x21841038809115a 0x1a144dd8501183a)) (q (w 0xe4c2e887e90fee 0x60c53c42078522 0xe9627789388737 0xefa14dc29f0535) (w 0x22b214fc36d0126 0x5f44a343cf8a6a 0xfee36e863687ab 0x10161c4809718c9))))))) (q (q (q (q (q (q (w 0x15c43c484491625 0x303423880270712 0x101e3d184b30962 0x199c5dc803b1205) (w 0x107e27c83d48833 0x1a14212c5f70d79 0xe1c2d887fd119e 0x10b617287ef000a)) (q (w 0x168c2fb8b890725 0x10ce17287ef0fe6 0x2b43f684f9151d 0x26bc59487ea8887) (w 0x110c3f884c10542 0xa844d787ea8887 0x13e455842a18982 0x23340f382a10fe2))) (q (q (w 0x110c29288950bee 0xe1c10387fb0b5a 0xe4c3f780ad0fda 0xb9421687d10866) (w 0x1660c48058840f 0x1fbc00289df0ff9 0x1e1407286428543 0x10b600287fd040e)) (q (w 0x8240978937162d 0x143fe8427085a 0x109e10387850fe2 0x1ff4213841f0fd9) (w 0x394150441f800a 0x3961038785083e 0x2bac27183cf1859 0x2b02103c17d148e)))) (q (q (q (w 0x2e45a2835d0d36 0x29fc54689b8879f 0x1d9c0c6855f09de 0x21b429e806d1762) (w 0x130c3f487d11712 0x1a7450f441f8d0a 0x1fd43d1841f05ee 0x12343de8bfb01ca)) (q (w 0x4bc26184b308b6 0x1e5c02c441f8d02 0x1864261841f0ffa 0x16d44f340598a96) (w 0x29c449c87d10b9e 0xf3c37e845d0fe6 0x2bac54285f70c06 0x143fe86851712))) (q (q (w 0x9dc1278a550482 0x1643c281750686 0x3943fa87e90fee 0x16449b839280b3) (w 0x1461687fc80b3 0x81a1c9c0590fe2 0xf7c54c82f90f62 0x16e42b885550fa2)) (q (w 0x14ac20384b1181a 0x13141c985250a6a 0x1fa43fb87a3025e 0x13e40be86810c32) (w 0x1643f880050ffa 0x14d43d88a988727 0x291c61682070736 0xe4c3c282af09c6))))) (q (q (q (q (w 0x1fdc00287fd09f2 0x1fc40be86190fd2 0x1623b820900b2 0x319c19f8b890e75) (w 0x1fec3fb878502ea 0x16607280051432 0xddc2928c110fe1 0x1fd419d88bf16be)) (q (w 0x1fec104805901ca 0x282a002c477000a 0x2b415040598202 0xc9a002c0050fda) (w 0xa41bd40ad898e 0x5dc35c811f01e2 0x2643d240e58a62 0x16a4111420788aa))) (q (q (w 0x88e2ad8bac8413 0x237a150c4c10669 0x90416042af8d86 0x290456e8b7d0aa6) (w 0xd0c19f86071512 0x145c52f42c182fa 0xf9c4a843358a0e 0x34001882686f7)) (q (w 0xe1c26082228727 0x1b0c47342238cfa 0x195432e83e08737 0x22b413f8aec879f) (w 0xf9e0a883ba87c3 0x32a076c0ed134d 0x32e33c81430282 0x50641f80031061)))) (q (q (q (w 0x50e27c8b451575 0x101e08780fd0449 0x7d2087c10f10f9 0xdbc18441f58586) (w 0x22921b7c4ef0d36 0xe141da441f8a22 0x14657e8050884f 0x100c02a80e51359)) (q (w 0x12ac078855316fa 0xa65c3813d0052 0x2ba072c4c1064d 0x3ac36940af813e) (w 0x18441a983b4864f 0xed2201c1330262 0x15c400f802306a2 0x13042328403091a))) (q (q (w 0x12341ee442d8d02 0x26bc24685708867 0x110e34084c10262 0x4cc0d884b7003d) (w 0x2e620d8c6810982 0xa8c1ee85270a8a 0x16b43dc42a388d2 0x107e263841e8897)) (q (w 0x55e0af815702cd 0xc9447d82470595 0x47c0bb802882bf 0x47e031879a8053) (w 0x18ea233c4ef140d 0x1e744194425884a 0xe4e1c9883488df 0x2ae44fd83e90059)))))) (q (q (q (q (q (w 0x7fe27d81fe805b 0xcfa239c31910f1 0x2d22247c6dd131e 0x37c1b744978c8a) (w 0xdbe0d589b10faa 0xb1a24ec3230e05 0x6ac0924497892e 0x494277834c824b)) (q (w 0x2ae0558004824b 0x62252c1750f1d 0x2332255c5190a12 0x290a1c6c60b071a) (w 0x100c44944ad821a 0x12be28d87c48807 0x51c02c808106a9 0x12ee2eb892080b3))) (q (q (w 0x126a25fc0c10f1d 0x278c500449b88d6 0x40e081800489a3 0xa7226ac9e5163d) (w 0xa76223843b10a2 0xb7a26dc0190c95 0x2e7a16fc023003e 0xca4002444f889e)) (q (w 0x136e00f84da8653 0x1376285851d05bd 0xb8a16fc44705bd 0xafc23c44df8a2a) (w 0xefc236829c857f 0x8561b48337042a 0x2e6a23cc45d1501 0x151449844e18a42)))) (q (q (q (w 0x13042b38561088e 0x12f416744898912 0x2dc00242cf8a3e 0x13b65188004816f) (w 0x110a27bc5ad17e5 0xe0460342cf859e 0x142e27584d48a0b 0x1924323847f12d5)) (q (w 0x14dc160447f81d6 0x14463f087d30583 0xa2188c0030621 0x10041be40298a62) (w 0x44608880048a3b 0x133a253c4a70009 0x133e4e589310a2e 0x121cdc44d0735))) (q (q (w 0x13cc2a842b5856a 0x180454286228a57 0x218c006882a8a5b 0xcbe19780048a67) (w 0x120dcc1b90009 0xb7400242d985b2 0xb5e16b800485bb 0x12085c10b0009)) (q (w 0xb4c00242db85b6 0xbbe177800485a7 0x1208ac2bd0229 0x434002453590ee) (w 0x3de07b8004821b 0x1207fc0ff0009 0x44c0024107820e 0x14ee33980048227))))) (q (q (q (q (w 0x122a4c2bd0cf5 0x19dc002455b8cf2 0x6f60de80048ac3 0x12179c2f30009) (w 0xac400242f585ea 0xace15980048563 0x12195c32b0009 0x70c00241bf837e)) (q (w 0x71e0e380048387 0x72217dc2bd05f5 0xccc00241c9857a 0xcc619880048667) (w 0x122b2c8d10009 0x24d4002459d92a6 0x172e3b180048b83 0x122e9c9f30009))) (q (q (w 0x207400245d593f2 0x177652e80048baf 0x122efca7d0009 0x2cc400245e391d6) (w 0x184e5f380048c17 0x2ee230acbe90009 0x22bc002461b857a 0x187e46180048c3b)) (q (w 0x1220ec41d0009 0x256400245cd8b9a 0x83610680048c4f 0x122bfc57f0009) (w 0x24ac00246299832 0x18b631680048c63 0x122c8c5910009 0x2b4c00242138426)))) (q (q (q (w 0x190e4b380048c6f 0x12323cabf0009 0x6ec002423d847a 0x10602080048377) (w 0x12325c92f0009 0x2d400246518e62 0x196e3ab8004816b 0x120ccc1990009)) (q (w 0xaf405941a18342 0x94612880048167 0x1232fc7bb0009 0xaf4319411b8236) (w 0x116622c80048c67 0x32210dc21b0009 0x3ec00240c9857a 0x196032800481f7))) (q (q (w 0x1200dc01b0009 0x18c002438b8716 0x82615e820880c7 0x1215ec2bd0831) (w 0x8a4002411f823e 0xf3e1e780048453 0x12065c0cb0009 0xb9c25d4005895a)) (q (w 0x1a142e88c1d08f6 0x27ba20cc7ab05cf 0x1b8c2d2447b81ce 0x7940f38391152a) (w 0xb7a0f2c6670cba 0x130457a41e78876 0x98c13680c685bf 0xf2136c3290316)))))))) (q (q (q (q (q (q (q (w 0xc6c24e403d8992 0x10ee17a82dc8723 0x199c08486330b15 0xf32084c4950612) (w 0xb3a24ecb9b01fa 0x1f3c24e42cf8042 0x130420f8bd5154e 0x18ac362449d88d2)) (q (w 0x24dc1df83ff0aba 0xd8c5ea8039007e 0x1304223841f093a 0xf341278164807f) (w 0xd8c32f8321007e 0x11a455382cf093a 0x8ac384403f8982 0x5d4436833f0a4a))) (q (q (w 0x594142875c87ff 0x2c041518350888f 0x111c1ff87470d86 0x2a9c34080e5044a) (w 0xfc16784c108d2 0x12dc4f5801e807f 0x3122072c3890982 0x145401f42a38d0a)) (q (w 0x205c09783ce807f 0xd942f38c4c859f 0x1314096814687ff 0x150c132449d810e) (w 0x12ee12b81c8895b 0x22b20f9c32103e5 0x1d40fe455d95ca 0x16dc0df85868b4b)))) (q (q (q (w 0x16cc02483be8bcf 0xc8461a883e8c57 0x18c41264633862e 0xccc08182d68cbf) (w 0x19ce16088328cc3 0x200c3d98839007a 0x17d201ec10b0ac2 0xac416b46778d5a)) (q (w 0x19e618b81030ac2 0xcfc0b881030289 0xa0620e82810cf2 0xa0409582290c3d) (w 0x61c6044229837e 0x197c11a876f0206 0x8a633c82290fb2 0x12a11ac10511b1))) (q (q (w 0x12e0e2858b04b6 0x1f64188832110f5 0x217432489c2838b 0x68c4ab82c5032e) (w 0x3448385f50b16 0x65e33a84770ade 0x65e0cb83c71079 0x241c19085151095)) (q (w 0x13bc0cb81f3001a 0x16cc22d84ef038a 0x12c16883cb06ee 0x3e41a986750cce) (w 0xedc1df85a9070a 0x64c013842b06d2 0x65e10784cb08d2 0x71c05a867705b5))))) (q (q (q (q (w 0xd4c168804b032e 0x19d41e5838501f2 0x16cc1db86670cd6 0x83c01384cb077e) (w 0x136a025c3690326 0x64c235804b0a3e 0x62025c3690496 0x17143b840b5882e)) (q (w 0x3e63ed88431092 0x10fc20b820918a2 0x13bc1f884db087a 0x83c025829d0852) (w 0xda4125819308d6 0xfcc20b84da832f 0x19d42db88910776 0x11ac33384cb06d2))) (q (q (w 0x12c0c9820f004e 0x186c13780b4838b 0x36205ac6670776 0x136c26e83f30212) (w 0x36623586630cea 0x148433a81090d6d 0xa4c31241098cc6 0x343ec883d0ede)) (q (w 0x36421f81090b9e 0xda40cb80b50b66 0x10a401384690996 0x64c235820f0096) (w 0x57407c40b5838a 0xf206cc4ef0852 0xeec2d480d905ea 0x136c21e843f082e)))) (q (q (q (w 0x71405a861307e2 0x11a4013804b053a 0x64c1b4820f08d6 0x11ba013c2350996) (w 0xaf45df403d8a26 0xe61b480930072 0xffc0448bd9003d 0x199c235861b06aa)) (q (w 0x83c24a821105c6 0x12e2d983690cea 0x186c1aa843d0141 0xda4107846d09b6) (w 0x10f421340a18b66 0x60447c40b5803e 0x1dac1da8455004a 0x37c07e83530eba))) (q (q (w 0x9c10780a1177e 0x143405a851509de 0xda42d9804b0a3e 0x36401c862a81b3) (w 0x16cc1b4804b0a1a 0x2d432883d28073 0x2efc24d866709b6 0x19d4107811111ea)) (q (w 0xda401c84590b66 0x6040ae876e8073 0x12c0ae878c8097 0x12e25e80270aaa) (w 0x1d7a05ac1110435 0x1154013817702f6 0x16f4297876e81b3 0x281c06f85531312)))))) (q (q (q (q (q (w 0x36445884ef08d6 0x12f421484550096 0x160a06cc0270072 0x12451489030976) (w 0x16cc1b4867501b2 0x2da06cc43d0892 0x12400f802306aa 0x36405a843d0892)) (q (w 0xda4107804b09de 0x12e22a84290072 0x12c01c839f1769 0x12c5a481be816b) (w 0x57a05bc5cf0d0a 0x14340ff8b6701be 0x1e343c9815d1132 0x160c51483d112de))) (q (q (w 0x16cc0138675016e 0x10f42248429097a 0xe41d680b506d2 0x2d602581bf0346) (w 0x3bc4ab80df08cd 0x281a05bc3690642 0x3ba06cc3a50222 0x3e62868a0701be)) (q (w 0x161c51485cf01b2 0x11242d980b51206 0x1e6a05ac369087a 0x6043b740d98682) (w 0x36606c800d0f1a 0x179c2c181a30695 0xda433a85e50e36 0x14bc41f41098b66)))) (q (q (q (w 0x15542a984ef0212 0x2d406c804b0852 0x9c01c84bd08aa 0x11b423584da8097) (w 0x36606f8366816b 0x2fb42d9836901f1 0x2d4025846f1096 0x131c25e8449087a)) (q (w 0xbcc10e40f98072 0x3e40df85e70c5e 0xe41d885b306d2 0x3640b9813e81f3) (w 0x9c3c787db00f6 0x12c22a877117da 0x131c224843d016a 0x161a025c0f90072))) (q (q (w 0x170a06cc5e90386 0x131c25e8833004e 0x11ac05040f98072 0x173c0eb86348143) (w 0x20fa084c4ef1272 0x13bc084879b12fa 0x20e416041098d8e 0xeb4084800d02bb)) (q (w 0x12c26384bd004e 0x4262d9803901f2 0x57e3ae82bb0049 0x57a0b9c2a90591) (w 0xd4c1dc820700e2 0x12c013820f01fa 0x17a40e480f901be 0x11433a83690b06))))) (q (q (q (q (w 0x20fa07ec5b31206 0xee41bb8173016e 0x17a40e480fd0112 0x160c0d180450bca) (w 0x16cc1b486751206 0x121c06f80f90096 0x20fa022c039097a 0x12f407c834b130e)) (q (w 0x4241b481a30072 0x1afa022c0450afa 0x191402280b78a5e 0x3e40d180df0592) (w 0x1c6c436879a808b 0x1e342978369008a 0x9c07c8039097a 0x14bc4398bfc81fb))) (q (q (w 0x1c6c07e8987107e 0xe425e8369008a 0x166c381404581f2 0x13ec19283c903fe) (w 0x245449c88fb09e6 0x20e441f88370fb2 0xee41bb83ad120e 0x179420088cb0076)) (q (w 0x2d405081c10b9e 0x160c1ff865d08b6 0x1145b38a071206 0x12f42d983690cea) (w 0x42407c804b0072 0x2a40c78160808b 0xd541c283b90106 0xffc328846d016a)))) (q (q (q (w 0x83c5b38a070436 0x12c26380270cea 0xda42d980d90212 0x1140888039008a) (w 0x187407f82248073 0x2b3a022c0390322 0x131c0e6404b8222 0x2a64ef83108143)) (q (w 0x3e601f80d98fb2 0x3e407ec5110fb5 0x90c575855c81f3 0x5bc1a284fb09e6) (w 0xc8443d8b490306 0x14a429541098d0a 0x17e02f8ad882bf 0xcf20b0c31915f1))) (q (q (w 0x5ce14586210492 0x56418b8b19099d 0x1f6c3618c250986 0xc3f387d90a22) (w 0x3e43eb878310da 0x1f9a0bdc8bf0fca 0x2f4612418190da 0x5ec0c085110fb6)) (q (w 0x158a0bdc8bf0fca 0xd94221418f8d86 0x135426883b50e6e 0x13ac260800703ce) (w 0x19f42d4856b0f3e 0xb043ed4007870e 0x5ec3ef80d9000e 0x1f6a06cc7d30fc2))))))) (q (q (q (q (q (q (w 0x5ee06c80070a6e 0x64e0758657064d 0x206040812d0289 0x17e42968adb0471) (w 0x33e067833e828b 0x150c3d8826708b9 0x5c40c48aeb0f06 0x1f4c3f084510abe)) (q (w 0x1f6c29281cd0eca 0x65e07c87d709f2 0x65c0dfcbe30fc9 0x36427c87db0982) (w 0x5ec3ef80f90fae 0x14f42a183c8832f 0x1d9413b8bae8383 0x11442fb81cd0c72))) (q (q (w 0x14dc3ed8b890982 0x2f8c3f285b30a4a 0x3640cb89390b9e 0x22d20cbc17b0fbe) (w 0x1af437c86410e3a 0x97411c41c395aa 0x1b0c5cc41c5950a 0x51448483c283af)) (q (w 0x1f942fc81730386 0x14f42a187db03ae 0x1f840cb87e70a6e 0x364292856f0fa6) (w 0x5160bd87df0942 0x3640a285410fb1 0x11c409884b881b3 0x146421641458d02)))) (q (q (q (w 0x16cc22884650956 0x14443ed80d90f3e 0x1f7a0b9c0a90fb2 0x2a43ec8007037e) (w 0x1e0b985110fb6 0x364003851b0fcd 0x12da003c5110fb6 0x14642848931025e)) (q (w 0x1f9c12282a28153 0x29a456e87e50d86 0x14942a2893107be 0x1f4c1bb83a30abe) (w 0x15a42448415098a 0x26bc3ef80070fba 0xc4c0a38737032a 0x6242628b6d025e))) (q (q (w 0x1b0c0c040d98152 0xc5c008880c82e7 0x29443f386550d6e 0x5cc3f285bb05ce) (w 0x14941ef83b707ee 0x39406f810310a2 0x27ac1f784b10be2 0xe240968087093a)) (q (w 0x122406c8013009a 0x1f4c3f081890152 0x1c3ee80f90fae 0x24c2009c0fd098a) (w 0x1b0c2a285470512 0x4c3c1851b03ae 0x702054c5110fb6 0x1eac19f86bf0722))))) (q (q (q (q (w 0x1a141a18b8904be 0x1f4c3f080d982ea 0x3e43eb80070fba 0x3f63f380130f06) (w 0x37c16d40a98152 0x1bcc0bf834282e7 0x5ee29281cd0eca 0x29242ff868b0951)) (q (w 0x1b0435f803110e6 0x440ba833f019e 0x1a5c28d817b15ba 0x14443ed84c101fa) (w 0x4c3c180a90fca 0x1c3ee87d30fc2 0x11e2003c0f90fae 0x250c28083c3183a))) (q (q (w 0x6ca009c5d10d0a 0x1212054c0e90e32 0x1c0fc40e98d36 0x231a003c0f90fae) (w 0x1b6446240f98a2e 0x1e436b848e81fb 0x1d84098875c80f3 0x6064ef879a82f7)) (q (w 0xc2c301853f081d 0x60400681f0832f 0x15fc0bd41818942 0x5ee15882f30c86) (w 0x1904017801b0f21 0x2b7445f86bf0f26 0x221a008c7950022 0x18dc08681330982)))) (q (q (q (w 0xbe3c0801b0082 0x1e4c4e28a090b19 0x5c40088525005e 0x7ac1488343078e) (w 0x146c199853b0d2e 0x73c14881f68023 0x14ec2ce81a30716 0x1062fc83aa805f)) (q (w 0x4363ca80090831 0x88a0d1c9870f1d 0x14942fb81b38b5a 0x1e340dfc86d1712) (w 0x24160878f0006 0x12020e7c7990f2a 0x135c32686fb019a 0xc8418d86fd1372))) (q (q (w 0x21ec30285d90bb6 0x15a44368b891272 0x1e5400481cf0f26 0xecc06340cd8d0a) (w 0x1d7c22b86390abe 0x5e42e7827704e2 0x140419e833902e2 0x11741c882fd15d6)) (q (w 0x180c30282450792 0x21b45c485250bee 0x1e5400487930ad2 0x13d427e84ef0f32) (w 0x1e340df84f90f1e 0x33427c878f0006 0x2ec43af40c78f32 0xa7c0468007037f)))))) (q (q (q (q (q (w 0x2fec594875d1042 0x14942d984c108a2 0x1a14001878d0d7e 0x68c0e7c7990f22) (w 0xb8455040c7818e 0x21b416b86810a4a 0x6042ad81110f1a 0x1a8418b83210562)) (q (w 0x68e063878b0d0a 0x7fc3c684a70f1d 0x24190831b0302 0xfac2a684fe83af) (w 0x134c0eb833f11f6 0x2e2403686030346 0x1a143ca800910da 0x1a0d1c0c70f16))) (q (q (w 0x9840bd85df121e 0x9943c68111150a 0xc6c19181810ab6 0x10c2088221062e) (w 0x1e54004886d1712 0x1e2c0d187930d0a 0x13ec3c740c7818e 0x23843c584a7115a)) (q (w 0x17440098a810a02 0x6c4dd878d0f22 0x180411087930302 0x21b45c484110bf2) (w 0x31e3ca8009018e 0x1a0bdc4c10399 0xc3b741a38c8e 0x1c445aa41d78eda)))) (q (q (q (w 0xa9c09b41f38d86 0x14940f941f78bca 0x297c0c7c44d031e 0x146c5aa868f03ee) (w 0x5e43b741f38d86 0x63c52f81370536 0x1ecc5aa868f0d22 0x146c0f985e50d86)) (q (w 0x4dc0b88ad0826f 0x63e17a8228826f 0x4de09b851b1849 0x319c0f9c7870f19) (w 0x1b0c34481f784ee 0x244c18182fe83f3 0x93c63386af0172 0x200c41c817514aa))) (q (q (w 0x1c0d381f30ad2 0x2b041ae835b0b72 0x15a420085cf0aee 0x4dc41a81f90162) (w 0x1dbc0c687788173 0x1e320c6c6c31762 0x1c840c68af118ce 0x1a3450b88b5000e)) (q (w 0x18ec21285f70846 0x7dc20088390172 0x2c42b486c30882 0x2e609b883503f2) (w 0x1a2c45a835b15dd 0x17dc2e786bd1582 0x15a405c863d0c7e 0x20e40fb81f90162))))) (q (q (q (q (w 0x4dc41a86c31006 0xd0a05cc4410802 0xf2419f8391150a 0x1a140c283e302be) (w 0x12602483b682bf 0xeda0c2c21d000d 0x18a20c6c3f707e6 0xec11241a7825e)) (q (w 0x1a01dcb61029e 0xac40f14085810a 0x7ce29e820483c7 0x7f20fbc3e50519) (w 0xa6430b41d983b2 0x55a0fcc6350c7e 0x8b419780a308ea 0x22e406281a88147))) (q (q (w 0x7fe0be84a482af 0x8f44d582011031 0x18a416e82ed0ac2 0x59417a82b10ba6) (w 0x8a2100c103026a 0xbd415885d713be 0x5e40eb42078986 0x130c26480950413)) (q (w 0xbd40b881030292 0x524100864f040e 0x18c08182f502e2 0xc0ab40958b22) (w 0x32c1044157849a 0x25409781570116 0x22e09a816505ea 0x18c2a589df1119)))) (q (q (q (w 0x5c4045814f0b22 0x87a045c2f50206 0x21b4031409582fa 0x5f4419846f0a82) (w 0x3022031c08b025e 0x22c03180950206 0xa92031c17105ea 0x19c1778b770366)) (q (w 0x30c136826304ea 0x27c046845314d6 0x28c09881330eba 0x47c06382dd05d2) (w 0x5940b882b10aca 0x1e3434081790ebe 0x5d403181ff0302 0x84c017879880cf))) (q (q (w 0x26ac194811f0c5a 0xb742ea8007018e 0x19c31b81330ec2 0x6040b2878d0d02) (w 0x18c158817503fe 0x19e0c0878c805f 0x2b02045c1750f01 0x47a04ac5d906f6)) (q (w 0x1e2c30c85cd039e 0x18c0ff8067094e 0x4408f409f8ade 0x27c3cc8be30023) (w 0xbcc003801b0f26 0x18c01781ff00ce 0x1c0098010813f 0x1e2c3ca800905e6))))))))) (q (q (q (q (q (q (q (q (w 0xbc0ff8067094e 0x46031809f0f22 0x23242a2854717b9 0x4e19982730d86) (w 0x149406684ef02f5 0x1e64009811f10da 0x1d7c04f87910022 0x19c25381790f16)) (q (w 0x460ba806303fe 0x15b433680d5143d 0x13b416a86430c5a 0x6e432382b105ae) (w 0x253c179853b0b3a 0x14ec00882d701be 0xbe15882f30d02 0x18e18b8011067d))) (q (q (w 0xba033c2310e91 0x18b42f1402f80c6 0x4e423781170d86 0x37c12980110582) (w 0x1f4158853b05ae 0x14ec2ce81b91006 0x1b34017806305e6 0xbcc03182d701be)) (q (w 0xbe29d80110562 0xf419a80b91045 0x1494139409f88de 0x27c35986830d7e) (w 0x11bc633828f0ede 0x1c29d85e50156 0x13bc1ea809e8147 0x11ba04fc0a30d6a)))) (q (q (q (w 0x200c04f86c30582 0x18e03182e500fa 0x27e22885b3055d 0x28e023850714a5) (w 0xd0c13b84510849 0x72a05cc6c30022 0x30e2f685eb0bca 0x1ac405cc6830171)) (q (w 0x1b0c05180c30197 0xac429d80630d02 0x1b0c28d827c8187 0x2762066c02f00c6) (w 0x2e636185e50172 0x32e361853b0195 0xd4c22884c10e99 0x641ee813f06ea))) (q (q (w 0x32c2f5801f0046 0x30c16d80df0172 0x28c01f8011019a 0x18c34080bd0d86) (w 0xbe158853b005e 0x223a031c6c301f1 0xdcc4e440a38cde 0x2f541e687431166)) (q (w 0xf7205cc2250d86 0x281205ec5450a8e 0x2b240f783c90816 0xd1c39a8139027a) (w 0x1d6c2b486af0f56 0x112c0b2803f0e86 0x155a061c4a1044a 0x228400880c3022e))))) (q (q (q (q (w 0x8c40ce819f13f6 0x1d6c0038559046e 0xd4425082250896 0x30e1ac803f0e86) (w 0x32e26084b70865 0x5ec1de83811089 0x124409e802500e2 0x2f406581170116)) (q (w 0x30c39f83650b66 0x1a0409a84510982 0xd441128165000e 0x6b403a85c88117) (w 0xf7c05c84611556 0x1cfc1ba84830ad2 0x22c3e780611166 0xd641a3807f000e))) (q (q (w 0xfc3a1875b0982 0x1284112844b02ca 0x1b0c0fc407586a2 0x1cd406c408b8796) (w 0x3643a340c3868e 0xd1c39a85b90116 0xdd41fb873f08a2 0x112c0b2803f0e86)) (q (w 0x1d41a884a1044a 0x173c29a858480eb 0xa8a045c93912ba 0x734575802504ce) (w 0x13bc27e855f02e2 0x16cc3a380bd0116 0x1d0c03a806106ca 0x130422881650eb6)))) (q (q (q (w 0xd5c112844b007e 0x12841a8895f068e 0x944ef8758804b 0x1d400687ce80eb) (w 0x8641a880250eb2 0x2aa012c0250eb2 0x2a40a140759142 0x60c55e86af1526)) (q (w 0x2a4a045c2470ad2 0x59c27c8171157a 0x4540758317090a 0x91c03a808b01a2) (w 0x15a452d89fb1582 0x112c0b2875b026a 0xd1c39a807f044a 0xf7c39f835106b2))) (q (q (w 0x1dac1ba83f907ea 0x22e10c8743004a 0x1d142948add0da9 0x1f1a054c5e11526) (w 0x2cdc55e80a907ca 0xd1c39a807f0306 0x2b044fd82470ad2 0x1dac39f83590eb6)) (q (w 0xd44112844b004a 0xd4422582248153 0x1c2c15b852a817b 0x8ac1a282970e0a) (w 0x2af40af8183166e 0x2b0412385d90306 0x1d6c2b489fb00ea 0x1cd403f80a9017a)))))) (q (q (q (q (q (w 0x1dac1a88359068e 0x594045873f004a 0x5941a840a986a2 0x60c115833e817b) (w 0x22c1a8800d0e8e 0x2a4012876b017a 0x121418b81728117 0x592054c4f9179a)) (q (w 0x2a405ec48501d6 0x1f3a054c19f09f2 0x1861a8808b00c2 0x13e405480bd0ac1) (w 0x257c1ac874300c2 0xd4404580250ed6 0x1860c18726804b 0x22c1a8820f0049))) (q (q (w 0xbec3408066804b 0x1284580876b0156 0x1c0b28135046e 0x22e1298025006a) (w 0x17cc0ac830707b9 0x8940b286c30982 0x21bc1f484f08153 0x1d402883af0faa)) (q (w 0x2a43b581830156 0x22cc3ac844b0eb6 0x1c04587430006 0xd1c39a807f044a) (w 0x1d1c01280350e7e 0x9dc525403582ca 0x60c09f8071042e 0x1ebc3388a2e80eb)))) (q (q (q (w 0xf7203fc0df1166 0xed403883810172 0x13042288c0f02b2 0x1fc03a876b0d86) (w 0x6740cd82250b72 0x5943a38035004a 0x1d1a01ac74704a6 0x12f46004075801a)) (q (w 0x9433880750eb2 0x1d601a83550e8e 0x1cfc39a817700a1 0x3ac1ab80250146) (w 0x1d1c03a82250e86 0x1d74277851b0ed6 0x131414240518e8e 0xf341ec80750a06))) (q (q (w 0xb0203fc03507a6 0x1a045c3470e6a 0x10b42e380a98b72 0x22c3b586c308a2) (w 0xd5c01280a30e7e 0x8943ae874301d6 0x1443a380750a06 0xf641e683d300fe)) (q (w 0xbc1124035806a 0x752017c747006a 0xc29940358006 0x1d622881e680a3) (w 0x78a002c1110009 0x61c5b8408b85ea 0x2e601084428147 0x113a05ec4c50a09))))) (q (q (q (q (w 0x145405040cb8a32 0x33629d86608143 0x1f22033c23700cd 0xc8432d40d5807e) (w 0x3e6012819881b3 0xe5a08ac5bf15d9 0x131420241438692 0x55e1078214829f)) (q (w 0x125a0afc25f0389 0x1a140b741738642 0x1660c3805882df 0xf820bbc379032d) (w 0x15a4357417d8486 0x65e1b781248307 0x1a0ccc1b9000d 0x16ac003419f8b6a))) (q (q (w 0x6e62db80068367 0x1a0e2c5af000d 0xa6400341cb8b62 0x26604c8006839f) (w 0x1a04dc09b000d 0x224003408f811e 0x6f60de80068113 0x1a0eac2f7000d)) (q (w 0x77c00341e385e6 0x24e049800683bf 0x7a2003c1dd000d 0x7ac0e441dd83d6) (w 0x79e0f582fa8393 0x1cd4160802f0ed5 0xbe03f875d068e 0xed203fc5b30449)))) (q (q (q (w 0x7220f4c4c100ea 0x7ae2c4858304ae 0x1efa0f7c1df0b41 0xd4c017802503d2) (w 0x1fc1e983d9079a 0x7e6012824a80ff 0x1a140fc84ef1299 0xbd412841f9805e)) (q (w 0x2ab40fc81ff8562 0xd54017811b09de 0x940fc813502ca 0x1d6426284468237) (w 0x46e09a811b0432 0x2ae20b2c67f03dd 0x1d7401781ab0326 0x79c03341ef8236))) (q (q (w 0x7bc39f807f0d02 0x23f42c340678236 0xbc03f85a70336 0x1fe3ad8025044a) (w 0xbc0d581930fa9 0x66e08d875d01d6 0x66c39f832100fd 0x3ba033c02f00ce)) (q (w 0xbc08d875d01d6 0x894033819f004a 0x15cc07480d080cf 0x23ea03fc0eb0326) (w 0x15d43428939057e 0xbc23f807f0aee 0x19c39f811b0eba 0x1cd41a3810880cf))))))) (q (q (q (q (q (q (w 0x1fe08d875d005e 0x1d0c03f803f0ed5 0xc844ad406780ce 0x5bc5ad86be80ff) (w 0x91c34c83eb0556 0x1fc0b982c70596 0xc8428a830901be 0xbc0128735068e)) (q (w 0x1fe26380670eb2 0x1dac01787350051 0x1d6408d875d00fe 0x245c03c402980ce) (w 0x1d0c03381fa80ff 0x8dc2ab40298052 0xac41a9819d0462 0x30c39f40678052))) (q (q (w 0x19c0f480c38b66 0x1d0c09e8117091a 0x94112803f0982 0x1a04017811b0eba) (w 0x1d0c06183be80cf 0x89401f84510982 0xbc08d875d004a 0x1a8a033c06700e2)) (q (w 0x1d72033c0670236 0x1dac07c811b151e 0x30e017802900ce 0x6841a940d183f6) (w 0xa41ab81e302ca 0x8940e280d10e86 0x3be0a183a081d3 0xf6c0158011027d)))) (q (q (q (w 0x3e608d875d0052 0x27ec01680111365 0x1c4c077800101f2 0xd1c39287070de2) (w 0x91406880290e6a 0x5dc34280950ad2 0x1d6401780e90eb6 0xb608d875d0186)) (q (w 0xbc016853910d9 0xfb2016c0c30eb2 0x1c945ad846301e2 0x1a142b48177012a) (w 0x4fa074c2270e02 0xd4c03885270246 0x94263871f181e 0x3443a1811b0eba))) (q (q (w 0x1daa012c2250b5a 0x19fc4658025016e 0x2bac25180e90eb6 0x1cd41a380110dba) (w 0x1d740148357044a 0xb406187590236 0x9639f802f0d0a 0x9406880390e85)) (q (w 0x114416f4025844a 0xb4160884a805b 0x1840a08863103e 0x108c06b80c91096) (w 0x51417881e30982 0x30c5548069135e 0x1e6c33488cd1062 0xe1c2d086670066))))) (q (q (q (q (w 0xb02017c1410d02 0x1864318033903e 0x5041c3802f06e2 0x2b840298c4e805f) (w 0x1c640e986d6816f 0x12e41cc84b28187 0x34600387ac8193 0x9206bc8fb107d)) (q (w 0x3a6620814d0256 0x3be3cd800d0f15 0x26a2078c5d1032d 0x2c7c01240f9863e) (w 0x15ac094841b09a2 0xe1c33e85a30b52 0x3f618080fc8213 0x15602a805d0275))) (q (q (w 0x17630e84590ed5 0x13a433684930d95 0x15b415c857109ce 0x544064876b16e6) (w 0x1edc1b583630c22 0x3262348aa70d02 0x49208dc4351735 0x54c06e41238642)) (q (w 0x3ac0c8882481bb 0xe1c1f3412581be 0x32402e41298396 0x32606d81c880bb) (w 0x36e1b285b30465 0x41e08381bd05a5 0x11a4553804500b9 0x156c17a85d2808b)))) (q (q (q (w 0xbac13581dc80bb 0x50e15c813100d2 0x128423789df1095 0x176c0d78576828b) (w 0x7c011806682a7 0x5ce28b85070032 0x920bbc5471441 0x66011801f0032)) (q (w 0x7e042808f0051 0x174a011c1990b39 0xe2a042c12701ee 0x1e0f180070266) (w 0x14ec0f183310045 0x23e0a288328047 0x19a0c9c0a510b9 0x19e0108017003a))) (q (q (w 0x26c0ea89cd01d1 0x2552074c4cd0312 0x1424150419786da 0x2640e6818b077a) (w 0x19e260806708a6 0x25920cdc3a7086d 0x65a0cec2b3056a 0xa20cbc1c7011a)) (q (w 0x133418985a903b6 0x441a140298ad6 0xd84241419f881a 0x6be097843a8343) (w 0xd34402847d0595 0x2ba20e3c3210356 0x9208cc1390232 0x5e0108017003a)))))) (q (q (q (q (q (w 0xb0200ec3870e5d 0x1f416040219056 0x74e2918018839b 0x620edc1871845) (w 0x1b0c1cd815902ee 0x7a630086aa83bb 0x130425b848d0031 0x7e600b823a83df)) (q (w 0xca20fdc0170659 0x5c2b84201802e 0x82600b862c840f 0x22a2107c0170b01) (w 0x5c3084211802e 0x54600b81508427 0x53a10ac0170871 0x5c02c414f802e))) (q (q (w 0x85e00b840280b3 0x104a10cc0170859 0x5c094421b802e 0x6144af8c0e802f) (w 0x4a605480250126 0x5644ba820701a9 0x142a06ac4c10d86 0x2440644185870e)) (q (w 0x2462d980db0782 0x5340a480f5003d 0x526261838e8193 0x12d20a6c4070321) (w 0x6cc2cf421d829e 0x8420d9c56b03be 0x87e290810509c2 0x3241af8127003d)))) (q (q (q (w 0x153c49489c4803f 0x92064c2910bf2 0x2042049c0930112 0xe43c8422182de) (w 0x89612089d48447 0x21720d9c67f0365 0x2c3ff42278162 0x2b740b483048453)) (q (w 0x5a6342831d0556 0x8ae2ca805f0b2d 0x37c0758a0d105d 0x3be00180ee845b) (w 0x62118c8c10049 0x64c42142338a8a 0x8d618f824e8327 0x1e5411bc0090581))) (q (q (w 0x8f6160878e8477 0x1dca121c7950012 0x9163b787750b46 0x66e146819b0c49) (w 0x1f0409081f311c5 0x5ac027813c8243 0x1d416f404f823a 0x20d442081cb09d6)) (q (w 0x48408e416b8366 0x4e409f807102d6 0x17fc2fb81610326 0x5ac04c82448243) (w 0x4860ba812082d7 0x47435e802b11d9 0x4840ba8139027e 0xae16081610dfa))))) (q (q (q (q (w 0x1cc09e80570139 0x38c0274057852a 0xb0c37e8031009f 0x15c0b5824f0632) (w 0x252437086e90dae 0x39c07082c10326 0x1b0202bc1750056 0x5d42fb8ad5009e)) (q (w 0x1c0437e86e90dae 0x38402b85f715aa 0x319a015c02b01ce 0x1aa015c02b04fe) (w 0x13ac03a82df00e2 0x20f442481cb045a 0x143c0e9404f90ce 0x13dc12a86530bfa))) (q (q (w 0xc5c0ef8165071a 0x15e1c381c5049e 0xb40ef8089005d 0x71402b884b007e) (w 0x18340fd402d809e 0x15e361806317ea 0x7e4360852502a9 0x17f42f685f70c1a)) (q (w 0x9dc18b86330c7a 0x643478c67049e 0x11443618b0900ae 0x20cc28d81df0cfe) (w 0x13c0e2802d107e 0xae01582c10326 0xaa016c03f105d 0x5c3ff402b80fa)))) (q (q (q (w 0xe1c4d7800b0126 0x5e40783ad1006 0xaa027c9af0211 0x5e11a82e5002e) (w 0x64a015c2e5107d 0x15e03e880f0582 0x300202dc05b03e9 0x11a425e867102a2)) (q (w 0x1ac11481cc80d7 0xa44417407380ae 0x146c0c58c67017e 0x226412876d0982) (w 0x22404ec17507f5 0x8a403e806f02c2 0x16c03c40bf80d6 0x5fc1478777027a))) (q (q (w 0x3ac070808900f6 0x1ac1148073017e 0x16e03e801700ae 0x222039cbb10111) (w 0x1ac59586df01d6 0x15c18f8283034a 0x1d2a02bc05b002e 0x164c4b7877d0852)) (q (w 0x12f408b8aa91096 0x16e1c38409007e 0x1ae23981a50139 0x16c418807b81d6) (w 0x15c40f886310ba 0x200c0ae4057802e 0x5d423d811880b7 0x149436188e3107a)))))))) (q (q (q (q (q (q (w 0x1dbc0508453095e 0xb8c012804d00de 0x2b428d84c70ce2 0x792044c8031072) (w 0x199c05a81711196 0x3845e2841f00f2 0x94026808901be 0x19c426380ad05c6)) (q (w 0x200c41c851b0cfe 0x1e403d882280f3 0x200c00b805b1066 0x15c11380b31072) (w 0x8c200bc0570056 0xb041d68aa709c2 0xb0202bc07d08d2 0x1f402b805b8452))) (q (q (w 0x1e640182c080af 0x1f402b805b001a 0x16e028883880af 0x3ac02a80b71409) (w 0x18140e883948113 0x319c02082968143 0xdf203bc13f00ee 0x2ce1158ba30c06)) (q (w 0x456c817500ed 0x1f40b086f90e0a 0x2acc2bd85988003 0x192415686d700aa) (w 0x1b543768001036a 0x60b0807d0e02 0x6000849f18cd 0x1bd438087210165)))) (q (q (q (w 0x49442040778df2 0x150c18f81c28167 0x309441789dd117e 0x2834413824f062e) (w 0x406f80b30a36 0x2ce250807d0b1e 0x15409d80531409 0x58437f807715c2)) (q (w 0x14e2b484a100fa 0x1c5c4fd86650aed 0x93c2b4898f0586 0x1f4059805301ce) (w 0x319a029c01700ae 0x1bfc03b405582be 0x42b4808900ef 0x14c075800188e6))) (q (q (w 0x5c250807d00aa 0x131c0dc815680a7 0x15a40b080768167 0x2d428e8ac480ef) (w 0x2f1447a86f50e3a 0x20d403b80df0176 0x24c012804d0166 0x146c26388c1015a)) (q (w 0xb94237805b1046 0x154000407780aa 0x1dc001800181d6 0x5c02b805300b6) (w 0x15609b883c80a7 0x201c401803f0ffd 0x92005c0350016 0x1a04553810f0286))))) (q (q (q (q (w 0x209425e867108d2 0xfc03940778b1e 0xf940cd407380ee 0xa442fc89c50c46) (w 0x1f403d807280ef 0xb3436b40738016 0x6ac2b481ad0112 0x1dc172805480f7)) (q (w 0x2f2a044c39308de 0x1c04395808902fe 0x28403e81a502c2 0x5d403f408980e6) (w 0x37c0708acf1046 0x1f428d83930112 0x1fe039846f0016 0xfa401b827b01f9))) (q (q (w 0x228449382cd1572 0x284005807f0356 0xe4c03b8054806f 0x1c04395807b08de) (w 0x3ac23981a500de 0x1f403980370006 0x2c02981e70142 0x532005c01700ae)) (q (w 0x12f42348aa70072 0x14e0058060806f 0x18140e882390d75 0x212c01f802a80af) (w 0xae00580531062 0xc431881f0001 0x5c01580eb00d6 0x60058863103e)))) (q (q (q (w 0x2005c4fb0cb1 0xe1c027400189b2 0xae1908220802f 0x15ac2d4899f03d5) (w 0x24021404f905a 0x26e2029c0010f2a 0x2e2427e84f502d2 0x15a40a9887b067e)) (q (w 0xfc3c5800900a6 0x151c11940538002 0x2a404c806701b6 0xc3c3af40678982) (w 0x1e64029879100ce 0x425f83210002 0x62029c0010f1a 0x146c0fd817700c6))) (q (q (w 0x3540e786c302b2 0x43cd80a90982 0x1e6402980010486 0x24a029c0010f1a) (w 0xe1c03a82df135e 0x1e3426081cb09d6 0x1ec43af40678002 0x104292805f02f6)) (q (w 0x2b5407c88bf0676 0x17e45f1879b0a36 0x1e343ca80670f26 0x181a020c00100a6) (w 0x1e3c0ef88cd0bee 0x1e341c381cb0082 0x22fc3c9405f8002 0x1043c7853700be)))))) (q (q (q (q (q (w 0x602020c00100a6 0x1e62020c0410002 0x150c0be405397c6 0x80c0b483eb09ea) (w 0xcfc47d887b10da 0x1e540048321038e 0x401f878b0082 0x10425781be80bf)) (q (w 0x1e6c36180010982 0x43cc845100be 0x19e000810c80bf 0x1e4400b8be30f25) (w 0x19e000861900ce 0xc43af852502f5 0x240d5851b1762 0x17c033879b0082))) (q (q (w 0x4260803f0f16 0xf9407c828c80d7 0x2844e28bf715aa 0x1e4400b87930bf2) (w 0x1864033829100d6 0x1e2c260804100be 0x5e000878f007e 0x3bc02081230445)) (q (w 0x5c0f884c70f1a 0x13a02fc0010f1e 0xcdc03a867506d2 0x17c3cc80f10f22) (w 0x1e340778041098e 0x43c7801703e2 0x3bc02f80528083 0x1043c980170f1a)))) (q (q (q (w 0x6000823b0002 0x5e0478787107d 0x8da020c0e9011d 0x14e000804f826a) (w 0x7c000405f80fa 0x4146188210803f 0x5c4298855109de 0x19e00084cb06be)) (q (w 0x19a035c4cb043d 0x10400081d50136 0x2c6400f40678002 0xc8402f88330992) (w 0x7e000806703aa 0x20fc0ea809b00d5 0x7e0008067003e 0x10600080c10081))) (q (q (w 0x14e020805b00a5 0x50402980e908dd 0x7e000801f0082 0x7040b4806d0e05) (w 0x409a8009067e 0x13a020c3210d0a 0x104436404f9072 0xc845a4887b07d6)) (q (w 0x1e1c41740418d0a 0x86c0684053904a 0x4d407a8101088e 0x754262809b0296) (w 0x7e00f8001025e 0x16e2b685490cd9 0x116c41289730179 0x37c0828a6309ca))))) (q (q (q (q (w 0x1dc40ed814f043a 0x409786811762 0xcf202fc05f003e 0x2033c01f04f2) (w 0x204202fc05f098a 0x409a800900ce 0x1dca033c01f034a 0x1d3c2f087d51762)) (q (w 0x3b40e485870416 0x64c05383fd00ae 0x152c18b832102ce 0x7c0d280010312) (w 0x15e292851907be 0xea402b88e3058d 0x26bc0ca8377073a 0xc4c40084470a4a))) (q (q (w 0x4d40f781db010e 0x4bc0a3807d0d02 0x402f81890986 0x280c3c3877c80af) (w 0xc8416181fd051e 0x16a035c01f0002 0x436286950122 0x5e43bd405b803e)) (q (w 0x29450180ed068a 0xddc035805b0f0e 0x65415c847101ba 0x111c2b38525135e) (w 0xc4c03a88010a32 0x4d40f781db010e 0x130c0a38071091a 0x4bc01f801f0312)))) (q (q (q (w 0x15c02f86810002 0x21544718c0280af 0x2a9c2928655155e 0x39460885f1031a) (w 0x7c043821b0f6a 0x4012812d0986 0x1f40158067062e 0x7c09a8009034a)) (q (w 0x9402f804d01be 0x402b80f50202 0x400b883c8057 0x13c047404d8056) (w 0x1dba027c02b0002 0x295c1268059175e 0x31426f89910936 0x13243388189020a))) (q (q (w 0x208c41f85130002 0x13400f802b0522 0x2c202bc04f0a96 0x149407a88bf0052) (w 0x13344c28097028e 0x146c00081890056 0xc5c12c824d0053 0x45d783c703ae)) (w 0x152c026801f0522 0x13c02b84770a36 0x2cc02b107e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1245237),(1,712789),(2,81922609545268),(3,118206560108584),(4,548888),(5,123315045764145496264917058),(6,16980287575),(8,426017),(9,626470505961037391168530710552),(11,8892294497969222975574),(12,14631420108),(13,15504023604),(14,8892371093803612373188),(15,434216),(16,116554742792258),(17,139099831173160),(18,9798992004),(19,15369674905),(20,76473007712803443536961589),(21,1761333),(22,1080987620056367188),(23,623991906020719923484565667880),(24,508962289538842660),(25,138546787467361),(26,8322211907),(27,15369691349),(28,16175112405),(29,594276507640386722961843978386),(30,1139532216122646624),(31,15101255893),(32,68726590709806),(33,4612190479866615316540),(34,8265114240753186111540),(35,76473634987712128990503090),(36,72845824385083929458180229),(37,1031448024491663412),(38,558507932888252469),(39,15033090101),(40,8322375767),(41,9335007348538192166996),(42,9335083949321121300566),(43,68175492972597),(44,125902403584053),(46,9076757435108436377652),(48,16912449633),(49,1139543211977056444),(50,8449568153646620778548),(52,118209849376915),(54,8389607469),(60,117654858506326),(62,107),(64,64986551926765506207555719),(66,9076897063739516411956),(69,127003861770292),(71,15034138720),(74,563017030543646797),(78,32039670463549667950272537),(79,1139543212849668321),(81,828746454143213701),(84,16175145000),(85,8412152194057900466201),(87,62871743399174749520183429),(88,139103657705574),(92,123709488201875),(97,122407133819733020384477188),(99,105013562023960),(100,2515298596435215224259082484809769),(101,1013431976446238865),(102,1139511872741122100),(103,368672),(106,9335137996365679485104),(107,1135024761089998908),(108,73751264200036359472840765),(119,83571205922840),(121,1026940575633997924),(123,84122639949876),(125,131951395651636),(127,117107988783156),(129,10268876852),(131,6936804518167793008680),(133,117108257234996),(136,14295408692),(137,117107988668468),(138,277331515718263861816842534956),(141,118761551675525),(143,138546787024920),(148,596755108982728814333239803944),(160,138552828133500),(162,15033172055),(164,1013428127551135879),(172,9445872500154771898583),(173,117661971939353),(182,56630687965263),(183,8389099567),(185,1139534415615680718),(187,77380144799410672119767247),(189,1013431976714756241),(193,463926289104052231),(194,8560329705424709935237),(199,1031441972680376372),(200,125908511531156),(203,1031405688260173876),(204,95118829191208),(206,122607560253492),(207,68727060430889),(208,97926681120450758465191940),(209,125906698272808),(211,1108003717578432564),(212,954847243776589908),(215,1108003718585065524),(216,123709488201863),(219,10773348927599370608644),(221,1139511871801598004),(222,90718635196456),(229,15638257704),(230,794690),(231,132503030849576),(234,12416393256),(235,117661972430864),(236,10847144908894574551076),(238,76473450434700800018809047),(239,15503515688),(240,901207),(241,12415565864),(244,2535581008456939921866618655162412),(248,117661972496408),(251,37480722248666069948809260),(252,12483674284),(255,117110606078004),(256,12685000756),(258,279807395833728110513388732462),(259,119861197504711),(260,9335183005970116821044),(262,140754468642868),(263,9445872510601608790190),(265,118210721669252),(266,9076694401757962453124),(267,70126220906306277052383364),(268,8560302678328850612356),(273,1085484618386014232),(274,62129789444141),(275,126458199507046),(277,272378848977474111987511558184),(279,7583637529),(283,7114334232),(286,1008889886528782360),(287,62129320009773),(295,491545),(323,1139536064882180192),(326,37480722248663321169739820),(337,4612149930974878580780),(344,1466420),(352,7114334274),(359,8191327264454321799220),(361,846777896022474804),(363,9002857885867223187508),(364,9002839868169239298100),(366,1107989974287040564),(370,712729),(378,12416393268),(380,68722496970784),(394,70126110248360382821957830),(405,139100906020916),(409,16980090932),(446,1468220762757849094),(447,8389402711),(449,8560329700476303057032),(457,139103523487844),(470,1777731),(482,1139543212245655728),(487,950343644082241588),(491,67077122302031),(528,7969925792727800356997),(530,9445818463005818880122),(536,7748492794154418602131),(559,309517049676330112222436499502),(572,20771479608898339994623588610886451244),(581,125909182619796),(593,68727664844845),(595,123709488275508),(598,33854018585813373099032620),(625,563003285440143392),(630,9002857885867223064628),(669,16980549684),(679,62129319927895),(685,16443416628),(688,16443547700),(694,15436906723),(712,16979796020),(722,216195324518277127),(736,139100570034228),(741,9445872477611964604468),(742,1139543212245655604),(745,9076897063739315093556),(750,134698496589876),(759,633901773380059439514267467926),(765,508963389520404559),(772,13503521126143398363182),(773,1026922426577354792),(775,9445818460806728515759),(778,968358592548855860),(787,140754468692020),(792,125904350126132),(805,139100570148916),(825,1008923971389407298),(875,1823994134176776196),(876,1842008532686258180),(878,3154452512),(882,9445872508951535780027),(887,3252517),(891,3252519),(893,1787960941393371154),(894,1783483730447679532),(896,1819512527466643500),(897,1842030525603495980),(906,3252549),(908,14942245541958624911366),(916,14610298737421724516418),(942,684627416702812184),(948,71637415128356456358346950),(981,68726255427661),(993,563012082741289047),(1009,9297848146915528573052),(1034,7584145495),(1078,1024094),(1093,119307280056404),(1094,119307280056406),(1110,262470492037476332793191841836),(1124,1153060609002676412),(1131,1139544861982810300),(1149,8389492796),(1160,794672),(1171,463893304023654407),(1179,1826941),(1180,8389492828),(1182,794683),(1187,6510313504),(1211,75566940623003356736667826),(1213,81915763957782),(1218,1013431976714248337),(1239,118761685827731),(1250,62129655570480),(1259,9298194932881452474438),(1262,1080990368634101844),(1263,1024087),(1270,123706870472837),(1281,131951059410985),(1282,56631627399206),(1309,7583637536),(1316,37480611392548597437677612),(1318,62126433837088),(1322,46731391868947),(1336,14647097636780345917465),(1346,8187682863),(1347,68725986992195),(1348,6308634671),(1371,382828510462550021),(1376,59380540940356),(1384,1548320),(1386,901179),(1390,770107),(1394,67076719501344),(1397,8389091360),(1410,14942340134597927993410),(1413,563003286044188704),(1427,508966138433806377),(1428,122060287959175),(1435,56631627210784),(1476,1024110),(1483,8389156914),(1486,117107988676675),(1495,393233),(1496,335889),(1507,76473782561666368001384636),(1513,7584145475),(1521,8389533799),(1526,1008926177124515936),(1531,62129789599785),(1533,122060287959187),(1544,1013431976379072665),(1547,8302007711854148894868),(1550,67077793480783),(1587,393241),(1588,1450009)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2689798 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xc40eb85251309 0x409a8009175e 0x11dc14881ab0a36 0x1641c9801f0056) (w 0x13402b802b107e 0x46a026c04f0a96 0x102027c36b0842 0xac41c832102de)) (q (w 0x13c3f14041809a 0x132c04b8147024e 0x7a026c187020a 0x104006877d1762) (w 0x4020800d009a 0x1344ef8040809b 0x24160808e809b 0x20ac0158001026a))) (q (q (w 0x13e0208003009a 0x1342a580530001 0x13441880410006 0x14e02780410006) (w 0x7c0298291175d 0x16a41c180ae80af 0xa4058812b0352 0x75c2298097102a)) (q (w 0xac029818900ae 0xc445804d1062 0x4027854b0082 0x242a080308053) (w 0x6ac0298001026a 0x1040018029104e 0x1044ef801f009a 0x7e097805c8003)))) (q (q (q (w 0x20fa014c0010b21 0x4030884b094e 0x4456881a28057 0x5b406440318002) (w 0x27142fc82490c46 0xe44338a4d0522 0x6c00882270062 0x207c2b7802b0942)) (q (w 0xccc0d1402b8002 0xa32020c0010056 0x29344e2842f044a 0xa4456a8bf70dba) (w 0x89c00085f90022 0xe441e856f0036 0xac00680370082 0x402540418002))) (q (q (w 0xdc0208833007a 0x832006c02b001a 0xcac372402b8002 0xb441e40378002) (w 0xf61f28114805b 0x106000818f0f19 0x1f400482f50479 0x42c00f404b8002)) (q (w 0x1d7200fc0010d02 0x31c16e81310266 0x1a040258065003e 0x4020800d0562) (w 0x7e0008041094e 0x12e00081110915 0x88c3c987c30f31 0x3400d856f004e))))) (q (q (q (q (w 0x7c250808f0002 0x64441e401f8096 0x6445f18836804f 0x4088801b001a) (w 0x40888039004e 0x12f401f8044801b 0xb9400f40278002 0x14a401e400d801a)) (q (w 0x7e57285510aaa 0x40dd81030075 0xee00081968073 0xf6041808d0049) (w 0xb5a022c00105b1 0x4169404b8002 0x13e0008110809b 0x3fa029c00101ed))) (q (q (w 0x408940578002 0x16e000853a80b3 0x158202ec0010ab5 0x4158405f8002) (w 0x19600081b680c3 0x1702033c0010665 0x4100406b8002 0x1c600085ca80df)) (q (w 0x1772039c0010df5 0x452440758002 0x1ee00080aa80ef 0x13b203fc0010c15) (w 0x430a40838002 0x22600085cc810f 0x18c2046c0010c4d 0x410440918002)))) (q (q (q (w 0x266000864a8127 0x6a04dc0010ba5 0x408f401b8002 0x29600083ce8143) (w 0xbd2002c0010009 0x408140a78002 0x2b600080fa8157 0xb3a057c0010199)) (q (w 0x400940b18002 0x22e000808a8027 0x42059c0010379 0x40f140118002) (w 0x2de0008198816b 0x7fa05dc001034d 0x408340bd8002 0x2160008084817f))) (q (q (w 0x1a011c0010045 0x40d740078002 0x6000819c8183 0x2e2418d83230959) (w 0x2f1a021c04310da 0x151435f80190d06 0x3160b9805f0a4a 0xf14038826903f1)) (q (w 0xde3618037013e 0x272038c9ed0049 0x1a140ba806d15d6 0x1f4160882480db) (w 0x20bc044800d0ffe 0x7da04fc00d1062 0x2b5431189c5044a 0x442b78a4d0dba)))))) (q (q (q (q (q (w 0x27c2fc80310522 0x27e00d800d1052 0x17c05380d9067d 0x31e04f801100c2) (w 0x1c0c005801f1271 0x15bc41283d705f2 0x2bac36e86850ffe 0x4400d800d1052)) (q (w 0xec3b6400b8062 0x2fec5d88005004a 0x2c49b84c11652 0x34018809f00fa) (w 0xc4063878b045e 0x8541de4005801a 0x22342d9809708aa 0x1dc404880a7010a))) (q (q (w 0xb045d8878f1092 0x1f4340806100be 0x2e00480310942 0x1f416080290f1d) (w 0x212a00fc0a10012 0x24f403b40338066 0x11142d986388077 0x1ca204bc3df17da)) (q (w 0x235c04b88430c06 0x2b5456e85f70a7a 0x1dc4538809d0bca 0xcc01d88071092) (w 0x2ec418b82770506 0x1f402f833f18ce 0x44002801b0dba 0x862019c01f0062)))) (q (q (q (w 0x2b7429280cb13da 0x2ec413b809d0efa 0x1f40088343019e 0x1401880a1103e) (w 0xee22885b30982 0xea04bc6830849 0x524062403b8112 0x85401280671822)) (q (w 0x17c04880a7010a 0x5ea044c68100c2 0x27456e85250a36 0x441a180cf1406) (w 0x2243cc881b00fa 0xec43380050062 0x441a140338066 0xcc018803b8522))) (q (q (w 0x2c148819e8067 0x13f40d0400b8062 0x1c6436b80c308c2 0x201c42189270113) (w 0x27e018801b0ade 0x2a1c2718b051615 0x2c55b8065013e 0x1bf438086ef0e2a)) (q (w 0x15bc17c8aeb0dba 0xc4002807d0022 0x29c10a8c108017 0x24dc34080610122) (w 0x1a0402f80a7010a 0x2e40d8807080bf 0x2ec413b83df0ebe 0x1e4c00483430546))))) (q (q (q (q (w 0x4400d8aeb05f2 0x2e018800b00be 0x10a02fc56f0111 0x1c54380805f124e) (w 0x1f437e86ef00ca 0x2bac17c856f156e 0x44002800b0dba 0x1cc5cb40718062)) (q (w 0x1bf4038800f801e 0x4457582f90dba 0x17a038c07d0062 0xa442d281d917a6) (w 0x1bdc38a806500e2 0x2adc37e87010dde 0x2c17c8aeb0dba 0x1403e80110ade))) (q (q (w 0x82002c0330062 0x104004800d0006 0x102005c005011e 0xda010c00513be) (w 0xc0f8882f014e 0x14020800d0282 0x2772005c0210016 0x6c00681e10006)) (q (w 0x2c30c80050082 0x200c02a86728017 0x340a0807d05ca 0x1b200dc00b000a) (w 0x200c018800b00fa 0x34002800b02b6 0x2a002c01b13be 0xc4002829118ce)))) (q (q (q (w 0x13bc5ce8498800b 0xeb403d8947000e 0x17423481cd0012 0xb02005c0050022) (w 0x2e03e800b0ffe 0x17402c80b30089 0x1f40058078801b 0x15c098809a8017)) (q (w 0x2d4003800d004a 0x36340805d00c2 0x2c41280271065 0x1e3456880bc8017) (w 0x90403b401b8022 0x82013c93d0043 0x8656e886d1512 0x13418680b703f1))) (q (q (w 0x2fc0128053010e 0x93c54480268063 0x14dc0088b0b1222 0x9e005807d046e) (w 0x29c003806f0061 0x1a043c780bb0182 0x20421880248063 0x2ac0c380a3014a)) (q (w 0x2ec060812f014e 0xd0c14787710d02 0xc6008878f0062 0xce04c806b0049) (w 0xc6c3d58a851159 0x14f4019884b0d0a 0x93c12080210a86 0x2d4403884118ce))))))) (q (q (q (q (q (q (w 0x8603e8005000e 0x2b74019c0cf0139 0xc40088807006f 0x1c8c1be8a048083) (w 0x60c2bc86d903da 0x2b54304835b0ad2 0x150c29e87530e52 0x319c52a8a710066)) (q (w 0xce36e8ab7045e 0x201c420807d0082 0x9c01880110042 0x19ca005c0050016) (w 0x2e00588031072 0x2b401280b30099 0x28401480ee8043 0x2c1bf801e804f))) (q (q (w 0x215200fc00b05ca 0x512018c0050726 0x3ca005c00b003e 0xa1c0bb80671192) (w 0x130400286c30a96 0x11c00288350016 0x18402d858f0ada 0x214c42a88350d02)) (q (w 0x84c2f7401f800a 0x16b40c28769062a 0x13042288387003a 0x213400ec0050d86) (w 0x2c361802b003e 0x144298855106a 0x7c2508030803f 0x10601f800a803f)))) (q (q (q (w 0x21b429280ab0161 0x7c3c8800b0986 0x4a2022c005106a 0x21b413b852517f6) (w 0x2c26080110686 0x1441a807f000e 0x2c01f882700da 0x1441a884f1016)) (q (w 0x14022801f10a6 0x1144ef801e808b 0x5e00b878c803f 0xe40ee800102c5) (w 0x2bc05580990312 0x130c0ea851b00ce 0x5c41e40018016 0x2ec4009875e802f))) (q (q (w 0x20c05c80248027 0x19c030805b00c6 0x1e6405a80070016 0x25c35840018002) (w 0xe600586c300b6 0xa43cc80130015 0x152c05080170002 0x25445640018016)) (q (w 0x2a14208853d0086 0x2bac1a18b8910da 0x4e00f86850946 0x4004807d0022) (w 0x29c0558c168003 0x5e00584c3025e 0x24e427e803f0f15 0xe2021c00b0bb2))))) (q (q (q (q (w 0x31a406a40458b9e 0x2c01f88310152 0xf41ac8048808f 0x2e41038ac1004a) (w 0xe403185cf0362 0x93c13b876d062e 0x20a42288c671762 0x1b0c0ac803f003a)) (q (w 0x20c4023800b0982 0x275a00ec00b007e 0x26bc034821706ee 0x1c094801508e2) (w 0x114426080d5016a 0x560058c690152 0xce0ba8033006d 0xd3c40f80450ae9))) (q (q (w 0x9dc18b80330692 0x7400a8c67049e 0x5603e800b08a2 0x1a404981df12ed) (w 0x20c01284710262 0x1a0405a80070046 0x19c002805b00c2 0x7c00a8000803b)) (q (w 0x2a1400786fc802b 0x5d46338aeb0026 0x3e00f86850946 0x5403e80138002) (w 0x640e7860e802b 0x19c04688c9041e 0x2a4361805b0a36 0xcc41140198016)))) (q (q (q (w 0x1b0c41c88030056 0x441f80190016 0x4a00cc01f002a 0x4e00a80191072) (w 0x4c433801d1079 0x217c40d801f0066 0x40058013005a 0x4c42f8001001e)) (q (w 0x3e027804a8003 0x417280270001 0x72000c00113be 0x4014878d1476) (w 0xc8c0f440138022 0x35c49c8b890636 0x20d400d85d11046 0x28403e80090002))) (q (q (w 0x117a00ac0050026 0x1e2c27a86010bfe 0x10449c8b8911f6 0x5c3c885d10086) (w 0x1f400980a1002a 0x2600280090002 0xba009c29118ce 0x8aa00ac1df0396)) (q (w 0x15a459b823f15aa 0x217200bc0010bf2 0x7442a8017002a 0x1f40088007001a) (w 0x24000822f000a 0xc5c5fd8020801b 0x1864436833f0a4a 0x1c05a80110002)))))) (q (q (q (w 0x8bc006800b0982 0x12a003c0090002 0x45c19f831712f6 0x20dc33f81df05da) (w 0x2441f805b002e 0x1840038839106a 0x2600280b50022 0x11e4411805d001d)) (q (w 0x180418b831b0646 0x200c5c488fb183a 0x1a1405a80611072 0x20d400080090ba2) (w 0x40098005000e 0x2b541028b26800b 0x2cdc00b85fb0a9e 0xc402880350022))) (q (q (w 0x1425080010bf2 0x22c17280ee800f 0x12c04180d3004a 0xbb4008833f062e) (w 0xc03a80b503be 0x1c113867f00c2 0x2001c0050942 0x144ef80030076)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H4 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h14 h15 h28 h32 h44 h52 h58 h59 h60 h63 h64 h78 h91 h100
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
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
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2689798 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4082,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1018,Z1958,(R u63 Z2815 63)⟩,⟨Z172,Z1192,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 (R u91 Z3041 91) 121)⟩,⟨(R u78 Z496 78),(R u21 Z1455 21),(R Z2353 u14 14),Z3524⟩,⟨Z795,(R u100 Z1796 100),Z2586,Z3921⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4100,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1045 21),(R u101 Z1997 101),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z286,Z1227,Z2170,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z521,(R u32 Z1513 32),(R u78 Z2374 78),Z3649⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z1850 100),Z2644,Z3983⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4133,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1078 21),Z2045,(R u57 Z2923 57)⟩,⟨Z399,Z1294,(R u100 Z2254 100),(R (R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64) u191 191)⟩,⟨Z596,(R (R (R u32 (R Z1630 u31 31) 32) u64 64) u160 160),(R u63 (R u15 Z2401 15) 63),Z3749⟩,⟨Z925,(R u37 Z1873 37),(R u37 (R u21 Z2716 21) 37),Z4005⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4155,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1142 21),(R u57 Z2074 57),(R u121 Z2939 121)⟩,⟨Z462,(R u91 Z1373 91),(R u101 Z2310 101),Z3378⟩,⟨(R u78 Z719 78),(R Z1735 u36 36),Z2484,Z3898⟩,⟨(R u91 Z979 91),(R u37 Z1906 37),Z2777,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4086,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1026,(R u37 Z1962 37),Z2829⟩,⟨(R u100 Z177 100),(R u32 Z1196 32),Z2152,(R u57 Z3112 57)⟩,⟨Z500,(R u85 Z1481 85),(R u78 Z2359 78),Z3557⟩,⟨(R u78 Z816 78),(R u100 Z1800 100),Z2591,Z3927⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4117,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1060 85),Z2011,Z2888⟩,⟨(R Z296 u69 69),Z1235,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3199⟩,⟨Z542,(R u78 Z1532 78),(R u63 Z2385 63),Z3665⟩,⟨Z897,(R u100 Z1854 100),(R u100 Z2676 100),Z3991⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4137,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1085 21),(R u100 Z2049 100),(R u57 Z2927 57)⟩,⟨Z405,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2262,(R (R (R Z3315 u96 96) u124 124) u127 127)⟩,⟨Z614,(R u37 (R u1 Z1666 1) 37),(R (R Z2432 u79 79) u127 127),Z3813⟩,⟨Z930,(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2742 85) 101),Z4009⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1159 85),(R u121 Z2093 121),(R u121 Z2943 121)⟩,⟨Z474,(R u91 Z1389 91),(R u101 Z2317 101),Z3447⟩,⟨(R u15 Z728 15),(R u100 Z1752 100),(R u57 Z2490 57),Z3904⟩,⟨Z985,(R u37 Z1911 37),Z2792,Z4036⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4090,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1033,(R u37 Z1972 37),Z2851⟩,⟨(R u100 Z182 100),(R u32 Z1200 32),Z2161,(R u121 Z3138 121)⟩,⟨(R u78 Z504 78),(R u85 Z1490 85),Z2366,Z3613⟩,⟨Z830,Z1810,Z2606,Z3932⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4122,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1065 85),Z2026,Z2903⟩,⟨Z353,(R u121 (R u91 Z1265 91) 121),Z2218,Z3206⟩,⟨(R u91 Z554 91),Z1544,(R u15 Z2389 15),Z3689⟩,⟨Z903,(R u100 Z1862 100),(R u100 Z2683 100),Z3997⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4143,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1106 85),(R u100 Z2054 100),(R u121 Z2931 121)⟩,⟨(R u1 Z421 1),Z1331,Z2276,Z3321⟩,⟨(R (R Z643 u5 5) u14 14),(R u101 (R u65 Z1692 65) 101),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3820⟩,⟨Z943,(R u101 Z1892 101),Z2764,Z4017⟩⟩,⟨⟨Z141,(R u85 Z1169 85),(R u121 Z2106 121),(R u121 Z2978 121)⟩,⟨(R Z481 u14 14),(R u91 Z1393 91),Z2330,Z3495⟩,⟨Z777,Z1757,Z2551,Z3909⟩,⟨Z995,(R u101 Z1933 101),Z2797,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4094,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1039,(R u101 Z1986 101),Z2859⟩,⟨(R u100 Z186 100),Z1215,Z2166,Z3166⟩,⟨(R u15 Z513 15),(R u32 Z1501 32),(R u78 Z2370 78),Z3641⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1846 100),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3936⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4127,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1073 85),(R Z2034 u36 36),Z2908⟩,⟨(R Z374 u136 136),(R u121 (R u91 Z1277 91) 121),Z2222,Z3210⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z1603 u79 79) u96 96) u127 127),(R u63 Z2394 63),Z3742⟩,⟨Z920,(R u100 Z1867 100),(R u100 Z2692 100),Z4001⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4149,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1111 85),Z2061,(R u121 Z2935 121)⟩,⟨(R u65 Z447 65),Z1338,(R u37 Z2290 37),Z3327⟩,⟨(R u78 Z698 78),Z1712,Z2471,Z3854⟩,⟨(R Z962 u27 27),(R u101 Z1898 101),Z2770,Z4024⟩⟩,⟨⟨Z155,(R u32 Z1187 32),Z2122,(R u121 Z2982 121)⟩,⟨Z489,Z1434,Z2341,Z3517⟩,⟨(R u32 (R u15 Z785 15) 32),Z1782,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3913⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1938 101),(R u63 Z2811 63),Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4083,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1020,(R u37 Z1959 37),(R u63 Z2823 63)⟩,⟨(R u100 Z174 100),(R u32 Z1193 32),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3105⟩,⟨(R u78 Z497 78),(R u21 Z1456 21),(R Z2354 u14 14),Z3525⟩,⟨(R u32 Z796 32),(R u100 Z1797 100),Z2588,Z3922⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4114,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1053 21),(R u101 Z1998 101),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R u78 Z287 78),(R Z1229 u96 96),Z2188,(R (R Z3182 u64 64) u190 190)⟩,⟨(R u15 Z525 15),(R u32 Z1515 32),(R u78 Z2375 78),Z3651⟩,⟨Z883,(R u100 Z1851 100),Z2645,Z3984⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4134,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1080 21),Z2046,(R u57 Z2924 57)⟩,⟨Z401,Z1305,Z2256,Z3304⟩,⟨Z600,(R (R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64) u160 160),(R u63 (R u15 Z2402 15) 63),Z3756⟩,⟨Z927,(R u37 Z1874 37),(R u37 (R u21 Z2719 21) 37),Z4006⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4158,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1156 85),(R u57 Z2076 57),(R u121 Z2940 121)⟩,⟨Z463,(R u91 Z1375 91),(R u101 Z2311 101),Z3412⟩,⟨(R u78 Z720 78),(R u100 Z1749 100),Z2485,Z3899⟩,⟨(R u91 Z980 91),(R u37 Z1907 37),Z2778,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4087,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1027,(R u37 Z1969 37),Z2838⟩,⟨Z178,(R u32 Z1197 32),Z2155,(R u63 (R u57 Z3117 57) 63)⟩,⟨Z501,(R u85 Z1482 85),Z2361,Z3559⟩,⟨(R u78 Z818 78),(R u100 Z1801 100),Z2592,Z3929⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4118,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1061 85),Z2019,Z2896⟩,⟨Z300,(R u57 Z1242 57),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3200⟩,⟨(R u91 Z546 91),Z1533,(R u15 Z2386 15),Z3666⟩,⟨Z898,(R u100 Z1855 100),Z2677,Z3992⟩⟩,⟨⟨⟨Z87,Z4139,Z87,Z87⟩,(R Z1102 u150 150),(R u100 Z2050 100),(R u57 Z2928 57)⟩,⟨(R u1 Z408 1),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u100 Z2264 100),Z3317⟩,⟨Z615,(R u37 (R u1 Z1672 1) 37),Z2435,Z3814⟩,⟨Z932,(R u101 Z1889 101),(R u101 (R u85 Z2745 85) 101),Z4010⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1166 85),(R u121 Z2096 121),(R u121 Z2944 121)⟩,⟨Z475,(R u91 Z1390 91),(R u101 Z2320 101),Z3449⟩,⟨(R (R (R u15 Z745 15) u31 31) u143 143),(R u100 Z1753 100),(R u121 Z2516 121),Z3905⟩,⟨Z989,(R u37 Z1913 37),Z2793,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4091,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1036,(R u37 Z1974 37),(R Z2853 u127 127)⟩,⟨(R u100 Z183 100),Z1201,Z2163,(R u121 Z3150 121)⟩,⟨Z505,(R u85 Z1493 85),Z2367,Z3632⟩,⟨(R u21 (R u1 Z836 1) 21),Z1811,Z2613,Z3933⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4124,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1066 85),Z2027,Z2905⟩,⟨Z363,(R u121 Z1268 121),Z2219,Z3207⟩,⟨(R u91 Z558 91),(R u78 Z1545 78),(R u63 Z2390 63),Z3690⟩,⟨Z904,(R u100 Z1864 100),(R u100 Z2685 100),Z3998⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4144,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1107 85),(R u100 Z2055 100),(R u121 Z2932 121)⟩,⟨(R u65 Z434 65),Z1335,(R u37 Z2278 37),Z3322⟩,⟨(R u78 Z650 78),(R u101 (R u65 Z1698 65) 101),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3821⟩,⟨Z946,(R u101 Z1894 101),Z2765,Z4020⟩⟩,⟨⟨Z146,(R u85 Z1170 85),(R u121 Z2109 121),(R u121 Z2979 121)⟩,⟨(R Z484 u14 14),(R u91 Z1422 91),Z2332,Z3498⟩,⟨(R u15 Z782 15),Z1758,Z2560,Z3910⟩,⟨Z1001,(R u101 Z1934 101),Z2802,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4095,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1040,(R u101 Z1987 101),Z2863⟩,⟨(R u100 Z187 100),Z1218,Z2167,Z3178⟩,⟨Z516,(R u32 Z1504 32),(R u78 Z2371 78),Z3642⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1847 100),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3938⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4128,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u100 Z2042 100),Z2909⟩,⟨(R Z378 u136 136),(R u121 Z1280 121),Z2250,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u32 Z1620 32),(R u15 Z2395 15),Z3745⟩,⟨Z922,(R u100 Z1868 100),(R Z2695 u124 124),Z4002⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4150,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1112 85),Z2064,(R u121 Z2936 121)⟩,⟨(R u65 Z450 65),Z1339,(R u37 Z2291 37),Z3328⟩,⟨(R u78 Z700 78),Z1729,Z2480,Z3866⟩,⟨(R u91 Z967 91),(R u101 Z1901 101),Z2771,Z4025⟩⟩,⟨⟨Z158,Z1189,Z2126,(R Z2998 u124 124)⟩,⟨(R u78 Z491 78),(R (R Z1446 u96 96) u124 124),Z2343,Z3519⟩,⟨(R u15 Z786 15),Z1785,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3914⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1939 101),Z2812,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4084,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1021,(R u37 Z1960 37),(R u63 Z2824 63)⟩,⟨Z175,Z1194,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u63 (R u57 Z3106 57) 63)⟩,⟨(R u78 Z498 78),(R (R Z1470 u31 31) u157 157),Z2356,Z3546⟩,⟨(R u32 Z797 32),(R u100 Z1798 100),Z2589,Z3923⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4115,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1057 21),(R u101 Z1999 101),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u78 Z288 78),(R Z1230 u96 96),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u15 Z530 15),Z1518,Z2382,Z3661⟩,⟨Z894,(R u100 Z1852 100),Z2646,Z3989⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4135,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1081 21),Z2047,(R u57 Z2925 57)⟩,⟨Z402,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u100 Z2258 100),(R (R (R Z3312 u96 96) u124 124) u127 127)⟩,⟨Z612,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2409,Z3810⟩,⟨Z928,(R u37 Z1879 37),(R u37 (R u21 Z2720 21) 37),Z4007⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4159,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1157 85),(R u57 Z2080 57),(R u121 Z2941 121)⟩,⟨Z469,(R u91 Z1384 91),(R u101 Z2313 101),Z3420⟩,⟨(R u78 Z722 78),(R u100 Z1750 100),Z2486,Z3900⟩,⟨Z981,(R u37 Z1908 37),Z2790,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4088,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1030,(R u37 Z1970 37),Z2839⟩,⟨(R u100 Z180 100),Z1198,Z2156,(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u78 Z502 78),(R u85 Z1487 85),(R u78 Z2362 78),Z3560⟩,⟨Z821,Z1808,Z2593,Z3930⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4119,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1062 85),Z2020,Z2899⟩,⟨(R u15 Z305 15),(R u57 Z1245 57),Z2201,Z3204⟩,⟨Z547,(R u78 Z1536 78),Z2387,Z3668⟩,⟨Z899,(R u100 Z1859 100),(R u100 Z2679 100),Z3995⟩⟩,⟨⟨⟨Z88,Z4141,Z88,Z88⟩,(R u85 Z1103 85),Z2051,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u1 Z414 1),Z1325,(R u100 Z2267 100),Z3318⟩,⟨Z616,(R u37 (R u1 Z1677 1) 37),Z2439,Z3816⟩,⟨Z934,(R u101 Z1890 101),(R u101 (R u85 Z2746 85) 101),Z4013⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1167 85),(R u121 Z2100 121),(R u121 Z2945 121)⟩,⟨Z479,(R u91 Z1391 91),Z2325,Z3488⟩,⟨(R (R u15 Z746 15) u143 143),(R u100 Z1754 100),Z2537,Z3907⟩,⟨Z990,(R u37 Z1914 37),Z2794,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4092,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1037,(R Z1983 u167 167),(R Z2856 u127 127)⟩,⟨Z184,(R u32 Z1202 32),Z2164,(R Z3155 u127 127)⟩,⟨Z509,Z1496,(R u78 Z2368 78),Z3635⟩,⟨(R u21 (R u1 Z842 1) 21),Z1817,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3934⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4125,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1068 85),Z2031,Z2906⟩,⟨Z371,(R u121 Z1271 121),Z2220,Z3208⟩,⟨Z565,(R u78 Z1546 78),(R u15 Z2391 15),Z3694⟩,⟨Z906,(R u100 Z1865 100),Z2686,Z3999⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4146,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1108 85),(R u100 Z2056 100),(R u121 Z2933 121)⟩,⟨(R u65 Z441 65),Z1336,(R u37 Z2284 37),Z3323⟩,⟨(R u78 Z654 78),(R u101 (R u65 Z1703 65) 101),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3823⟩,⟨Z955,(R u101 Z1895 101),Z2766,Z4021⟩⟩,⟨⟨Z149,(R u85 Z1171 85),Z2112,(R u121 Z2980 121)⟩,⟨(R u78 Z486 78),(R u91 Z1423 91),Z2335,Z3500⟩,⟨(R u32 (R u15 Z783 15) 32),Z1763,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3911⟩,⟨(R (R Z1010 u28 28) u148 148),(R u101 Z1936 101),Z2803,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4096,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1041,(R u101 Z1995 101),Z2869⟩,⟨(R (R Z272 u5 5) u14 14),Z1221,Z2168,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u15 Z517 15),Z1507,Z2372,Z3644⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1848 100),Z2641,Z3981⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4129,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1076,(R u100 Z2043 100),Z2910⟩,⟨(R Z379 u136 136),Z1288,(R u100 Z2251 100),(R (R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64) u191 191)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64) u160 160),(R u63 (R u15 Z2398 15) 63),Z3746⟩,⟨Z923,(R u100 Z1869 100),Z2700,Z4003⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4152,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1130 21),(R u57 Z2067 57),(R u121 Z2937 121)⟩,⟨Z455,Z1340,(R u101 Z2304 101),Z3351⟩,⟨(R u78 Z708 78),Z1732,Z2482,Z3868⟩,⟨(R u91 Z970 91),(R u101 (R Z1904 u69 69) 101),Z2774,Z4026⟩⟩,⟨⟨(R Z163 u36 36),(R u32 Z1190 32),Z2135,(R u121 Z3039 121)⟩,⟨(R u78 Z492 78),Z1447,Z2346,Z3521⟩,⟨(R u32 (R u15 Z787 15) 32),(R Z1787 u36 36),Z2574,Z3916⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1941 101),Z2813,Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4085,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1022,(R u37 Z1961 37),(R u63 Z2826 63)⟩,⟨(R u100 Z176 100),Z1195,Z2147,(R u57 Z3111 57)⟩,⟨Z499,(R u85 Z1475 85),Z2358,Z3553⟩,⟨(R u78 Z814 78),(R u100 Z1799 100),Z2590,Z3926⟩⟩,⟨⟨⟨Z35,Z4116,Z35,Z35⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z2000 101),Z2887⟩,⟨(R u78 Z293 78),(R Z1232 u96 96),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3196⟩,⟨(R u91 Z541 91),(R Z1525 u14 14),Z2383,Z3663⟩,⟨Z896,(R u100 Z1853 100),Z2674,Z3990⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4136,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1083 21),(R u100 Z2048 100),(R u57 Z2926 57)⟩,⟨Z404,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u100 Z2260 100),(R (R (R Z3313 u96 96) u124 124) u127 127)⟩,⟨Z613,Z1659,Z2413,Z3811⟩,⟨Z929,(R u37 Z1882 37),(R u101 (R u85 Z2736 85) 101),Z4008⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4163,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1158 85),Z2086,(R u121 Z2942 121)⟩,⟨Z473,(R u91 Z1388 91),(R u101 Z2316 101),Z3446⟩,⟨(R u78 Z723 78),(R u100 Z1751 100),Z2487,Z3901⟩,⟨(R u91 Z982 91),(R u37 Z1910 37),Z2791,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4089,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1032,(R u37 Z1971 37),Z2842⟩,⟨Z181,(R u32 Z1199 32),Z2159,(R u121 Z3137 121)⟩,⟨(R u78 Z503 78),(R u85 Z1488 85),(R u78 Z2365 78),Z3598⟩,⟨(R (R Z828 u79 79) u96 96),Z1809,Z2594,Z3931⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4120,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1064 85),Z2025,Z2901⟩,⟨(R (R Z352 u69 69) u79 79),(R Z1256 u27 27),Z2217,Z3205⟩,⟨(R u91 Z548 91),(R u78 Z1543 78),(R u63 Z2388 63),Z3670⟩,⟨Z901,(R u100 Z1861 100),Z2680,Z3996⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4142,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 Z1104 85),Z2052,(R u121 Z2930 121)⟩,⟨(R u1 Z420 1),Z1328,(R Z2272 u124 124),Z3319⟩,⟨Z617,(R u37 (R u1 Z1678 1) 37),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3817⟩,⟨Z936,(R u101 Z1891 101),Z2753,Z4014⟩⟩,⟨⟨Z139,(R u85 Z1168 85),(R u121 Z2102 121),(R u121 Z2977 121)⟩,⟨(R Z480 u14 14),(R u91 Z1392 91),Z2329,Z3491⟩,⟨(R (R (R u15 Z748 15) u31 31) u143 143),Z1755,Z2541,Z3908⟩,⟨Z992,(R u101 Z1932 101),Z2796,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4093,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1038,(R u101 Z1985 101),(R Z2858 u127 127)⟩,⟨(R u100 Z185 100),Z1205,Z2165,Z3158⟩,⟨Z512,Z1500,Z2369,Z3639⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1845 100),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3935⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4126,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1069 85),(R Z2033 u36 36),Z2907⟩,⟨Z373,(R u121 (R u91 Z1274 91) 121),Z2221,Z3209⟩,⟨Z566,(R Z1548 u96 96),(R u63 (R u15 Z2392 15) 63),Z3697⟩,⟨Z908,(R u100 Z1866 100),(R u100 Z2689 100),Z4000⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4148,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1109 85),Z2057,(R u121 Z2934 121)⟩,⟨(R u65 Z443 65),Z1337,(R u37 Z2287 37),Z3325⟩,⟨(R (R Z670 u69 69) u79 79),(R u101 (R u65 Z1704 65) 101),Z2464,Z3825⟩,⟨(R Z957 u27 27),(R u101 Z1896 101),Z2768,Z4023⟩⟩,⟨⟨Z152,Z1182,Z2117,(R u121 Z2981 121)⟩,⟨Z488,(R u91 Z1428 91),Z2340,Z3501⟩,⟨(R u15 Z784 15),Z1765,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3912⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1937 101),Z2806,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4099,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1044 21),(R u101 Z1996 101),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R u78 Z284 78),Z1224,Z2169,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u15 Z519 15),(R u32 Z1511 32),(R u78 Z2373 78),Z3645⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z1849 100),Z2642,Z3982⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4131,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1077 21),(R u100 Z2044 100),Z2911⟩,⟨Z395,Z1293,Z2253,(R (R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64) u191 191)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64) u160 160),(R u63 Z2399 63),Z3747⟩,⟨Z924,(R u100 Z1870 100),(R u37 (R u21 Z2710 21) 37),Z4004⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4154,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1133 21),(R u57 Z2070 57),(R u121 Z2938 121)⟩,⟨Z459,(R u91 Z1372 91),(R u101 Z2307 101),Z3352⟩,⟨(R u78 Z718 78),(R Z1734 u36 36),Z2483,Z3895⟩,⟨(R u91 Z971 91),Z1905,Z2776,Z4027⟩⟩,⟨⟨(R Z164 u36 36),(R u32 Z1191 32),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 (R u91 Z3040 91) 121)⟩,⟨Z495,(R u21 Z1452 21),(R Z2351 u14 14),Z3522⟩,⟨(R u32 Z794 32),(R Z1788 u36 36),Z2583,Z3920⟩,⟨Z1016,Z1957,(R u63 Z2814 63),Z4081⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
