import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s2426874 : Store4 := (node (node (node (node (node (lf 57349) (lf 17114325167) (lf 123710025162959) (lf 3326251)) (node (lf 26940249612301) (lf 8560262142083443769480) (lf 7584161895) (lf 138548129792016)) (node (lf 3394345040695296950284) (lf 62128917192721) (lf 1144045712428351662) (lf 3394345040695296950284)) (node (lf 4228243471) (lf 123709622493385) (lf 9445872513900345000124) (lf 4228243471))) (node (node (lf 13221568645) (lf 125907840344261) (lf 9445746397716005191888) (lf 3227975)) (node (lf 12013723795) (lf 7315628109) (lf 15638241481) (lf 1867876)) (node (lf 15100813457) (lf 8855378520966094717072) (lf 9445818464106941382832) (lf 15100813457)) (node (lf 16174686381) (lf 68725987057755) (lf 9445881518900173848766) (lf 16174686381))) (node (node (lf 10134560903) (lf 12027736550504854519879) (lf 486445941139456068) (lf 3244381)) (node (lf 117108525670547) (lf 6375989319) (lf 139104396091565) (lf 126458065109076)) (node (lf 1368229) (lf 51132995624981) (lf 9224480056518695862450) (lf 1368229)) (node (lf 1531963) (lf 105181121517887267174711324) (lf 3227907) (lf 1531963))) (node (node (lf 9740205138888510980100) (lf 44535120437257) (lf 56631493189671) (lf 3309933)) (node (lf 17593662603272) (lf 16040714383) (lf 69826438094895) (lf 138553766936676)) (node (lf 4094009381) (lf 52232641372183) (lf 16980599003) (lf 4094009381)) (node (lf 8389107757) (lf 139103053652125) (lf 3178789) (lf 8389107757)))) (node (node (node (lf 1204357) (lf 1153025970829394080) (lf 140202699579599) (lf 3260721)) (node (lf 6493974569610265067656) (lf 745551) (lf 62129454227529) (lf 116558702215196)) (node (lf 8117414157133615939732) (lf 132506252353743) (lf 62129722499121) (lf 8117414157133615939732)) (node (lf 16040452263) (lf 6376104027) (lf 2089087) (lf 16040452263))) (node (node (lf 13221798021) (lf 125908377182341) (lf 9445746397715736690848) (lf 3195211)) (node (lf 172051) (lf 15906513101) (lf 62129722662989) (lf 2080894)) (node (lf 6778298373) (lf 5704933395) (lf 811091) (lf 6778298373)) (node (lf 16174686353) (lf 53332555767885) (lf 17249067261) (lf 16174686353))) (node (node (lf 11208351879) (lf 127007486189767) (lf 130307766132933) (lf 3211615)) (node (lf 188435) (lf 6375989263) (lf 139104127393965) (lf 125358687682646)) (node (lf 1908873) (lf 46734747664404) (lf 17114783975) (lf 1908873)) (node (lf 8254906427) (lf 139103053766869) (lf 3350935) (lf 8254906427))) (node (node (lf 13490069641) (lf 468418346611163144) (lf 468430992672604198) (lf 3244399)) (node (lf 2147647496) (lf 62127843434569) (lf 140203907735783) (lf 139653412798566)) (node (lf 15906218149) (lf 51682885550102) (lf 1144052860663316666) (lf 15906218149)) (node (lf 12685107357) (lf 1826911) (lf 3326245) (lf 12685107357)))) (node (node (node (lf 1409359877) (lf 55531042054213) (lf 53332690051105) (lf 3211583)) (node (lf 7674638256168252833928) (lf 1794255) (lf 132506789404901) (lf 126454307012636)) (node (lf 1318945) (lf 114912724066449) (lf 508966138500743216) (lf 1318945)) (node (lf 1450033) (lf 6376087635) (lf 69827176546398) (lf 1450033))) (node (node (lf 2617319431) (lf 1630279) (lf 194620404039779) (lf 3342667)) (node (lf 237589) (lf 13758931085) (lf 68726792429645) (lf 125357748158536)) (node (lf 15369281669) (lf 12470404365078758055954) (lf 2007267) (lf 15369281669)) (node (lf 491540) (lf 53332555702301) (lf 141304224686305) (lf 491540))) (node (node (lf 7305658333200028598407) (lf 127008023109831) (lf 8707908163813707907236) (lf 3162467)) (node (lf 712727) (lf 14966989007) (lf 1957999) (lf 139652339056726)) (node (lf 1433773) (lf 9003002018649834406084) (lf 2056315) (lf 1433773)) (node (lf 12819325083) (lf 139103322218709) (lf 3293453) (lf 12819325083))) (node (node (lf 112710479126669) (lf 128107132035271) (lf 8781695141208057757862) (lf 3187075)) (node (lf 1270064576834265106) (lf 53331750395977) (lf 140203907735727) (lf 1270064576834265106)) (node (lf 1433647) (lf 8191327264458147414166) (lf 68726792364093) (lf 1433647)) (node (lf 16980091053) (lf 69825498701911) (lf 3260711) (lf 16980091053)))) (node (node (node (lf 2483200005) (lf 11953868503918762827780) (lf 53332622934048) (lf 3178821)) (node (lf 10134659219) (lf 6241787981) (lf 16175145191) (lf 1638472)) (node (lf 1297089471455658000) (lf 132505178546321) (lf 132507057660081) (lf 1297089471455658000)) (node (lf 1450159) (lf 16846119067) (lf 9445881521099734106334) (lf 1450159))) (node (node (lf 4764917767) (lf 47833655336967) (lf 59930162520101) (lf 3277139)) (node (lf 696341) (lf 1695823) (lf 139104396091621) (lf 139651399532616)) (node (lf 6912532487) (lf 14698602707) (lf 2023635) (lf 6912532487)) (node (lf 507942) (lf 68725718491165) (lf 1157564759124345056) (lf 507942))) (node (node (lf 4899020807) (lf 1035945575865442438) (lf 1892455) (lf 3228009)) (node (lf 2214780949) (lf 16040714439) (lf 69826572574799) (lf 138553498501216)) (node (lf 1417261) (lf 9003002017000365523092) (lf 8523833435) (lf 1417261)) (node (lf 4094124061) (lf 139103322218653) (lf 3326235) (lf 4094124061))) (node (node (lf 1216014783430647814) (lf 8560262142083443769540) (lf 1908841) (lf 1179664)) (node (lf 1286173) (lf 62127843418129) (lf 140203773255855) (lf 1286173)) (node (lf 7449485359) (lf 9076798001593970114710) (lf 68726725247036) (lf 7449485359)) (node (lf 8523341883) (lf 12913153249393756520526) (lf 3195179) (lf 8523341883))))) (node (node (node (node (lf 155653) (lf 1564833) (lf 140202833862871) (lf 3178801)) (node (lf 26940249612297) (lf 8560262142083443753096) (lf 62129454243913) (lf 139647641436176)) (node (lf 88521223397525) (lf 101553310987325458780586000) (lf 1974385) (lf 88521223397525)) (node (lf 7449600047) (lf 119311374647496) (lf 9445872513899808129212) (lf 7449600047))) (node (node (lf 13221601413) (lf 125908377215173) (lf 8302034753247350751392) (lf 3293511)) (node (lf 12013756563) (lf 3984911095072614285324) (lf 16175145161) (lf 1884262)) (node (lf 123156108116112) (lf 1728595) (lf 9445818463007429755056) (lf 123156108116112)) (node (lf 1450129) (lf 53332555816989) (lf 9408965512754617893054) (lf 1450129))) (node (node (lf 11208302727) (lf 12027664488512367419398) (lf 486445941139456036) (lf 3277149)) (node (lf 117108525670533) (lf 7449731143) (lf 132507057627309) (lf 138552693194836)) (node (lf 1908903) (lf 51132995510293) (lf 16980549861) (lf 1908903)) (node (lf 4228358203) (lf 105181121531399715324264476) (lf 3252619) (lf 4228358203))) (node (node (lf 9731907719) (lf 468418346611163204) (lf 61029808136231) (lf 3342701)) (node (lf 2147663892) (lf 8781650092566125265038) (lf 13503521126143398363182) (lf 139653278580836)) (node (lf 7315234853) (lf 51682885648454) (lf 16980598971) (lf 7315234853)) (node (lf 8389107741) (lf 8265136760400524181660) (lf 3195173) (lf 8389107741)))) (node (node (node (lf 1204359) (lf 1613893) (lf 1144036915530088654) (lf 3178813)) (node (lf 7674638247921714299016) (lf 181425459019852) (lf 7047258185) (lf 117658213859356)) (node (lf 8117414157133615939724) (lf 123709085573265) (lf 508967238281003088) (lf 8117414157133615939724)) (node (lf 16040583343) (lf 6241869907) (lf 69827243663423) (lf 16040583343))) (node (node (lf 7231862348606289805445) (lf 954875284611965060) (lf 9445746396616225063072) (lf 3244363)) (node (lf 5704425491) (lf 14027432077) (lf 62129722662957) (lf 116561655005256)) (node (lf 1315106069726666756) (lf 6107619411) (lf 8188084306) (lf 1315106069726666756)) (node (lf 12483715218) (lf 68725987057749) (lf 141304358904033) (lf 12483715218))) (node (node (lf 13355835527) (lf 113812943986823) (lf 130307497435301) (lf 3293535)) (node (lf 5838659603) (lf 7449731087) (lf 1080994217999302828) (lf 126458199326806)) (node (lf 1044931881714614408) (lf 50583239688212) (lf 17114783959) (lf 1044931881714614408)) (node (lf 549473243426676762) (lf 121510733455517) (lf 3178761) (lf 549473243426676762))) (node (node (lf 42333143965709) (lf 468418346611146760) (lf 495453140528185382) (lf 3285391)) (node (lf 1270046982634954770) (lf 62128917192783) (lf 132507192058063) (lf 138554572243056)) (node (lf 15906349229) (lf 122610110881991) (lf 2072701) (lf 15906349229)) (node (lf 16980091067) (lf 53332690034775) (lf 3162407) (lf 16980091067)))) (node (node (node (lf 2483101701) (lf 46734143692805) (lf 53332689952801) (lf 3277119)) (node (lf 1204243) (lf 14631420108) (lf 128108608659657) (lf 131951865233436)) (node (lf 2214830097) (lf 132506252353741) (lf 132507192107217) (lf 2214830097)) (node (lf 62125695688721) (lf 8255168603) (lf 69827176546366) (lf 62125695688721))) (node (node (lf 1543626759) (lf 47834058006599) (lf 15504023779) (lf 3342673)) (node (lf 5704491029) (lf 15906611405) (lf 13429734148748914294828) (lf 126457259802696)) (node (lf 1368103) (lf 14430150867) (lf 2007251) (lf 1368103)) (node (lf 294932) (lf 68725987057693) (lf 17249050865) (lf 294932))) (node (node (lf 1122313) (lf 127008023044231) (lf 9003056068993060733092) (lf 3195235)) (node (lf 5838659603) (lf 16040730831) (lf 69826572574823) (lf 125359358771296)) (node (lf 1532077) (lf 8117540287063797563540) (lf 8523849851) (lf 1532077)) (node (lf 12550824091) (lf 123709890928797) (lf 3293455) (lf 12550824091))) (node (node (lf 112711552966797) (lf 114912455614601) (lf 9076843046387410583718) (lf 3219847)) (node (lf 120407060603027) (lf 62127843418185) (lf 132507191861423) (lf 120407060603027)) (node (lf 3288719399) (lf 9076798002144061571222) (lf 68727664902236) (lf 3288719399)) (node (lf 16980091037) (lf 69825498701903) (lf 3309863) (lf 16980091037)))) (node (node (node (lf 4630683653) (lf 11953940561512800755716) (lf 53332622835744) (lf 3227973)) (node (lf 10403094675) (lf 7315529805) (lf 15638257865) (lf 1736788)) (node (lf 10805813393) (lf 132506252353681) (lf 9445818464107210014928) (lf 10805813393)) (node (lf 16174686383) (lf 9224371956933029675162) (lf 9445881521099734106302) (lf 16174686383))) (node (node (lf 4765048839) (lf 56629748359175) (lf 55531981545509) (lf 3293523)) (node (lf 1946329093) (lf 5436465223) (lf 132507057823949) (lf 117661971955796)) (node (lf 1324114368627269638) (lf 14430134419) (lf 2056419) (lf 1324114368627269638)) (node (lf 507926) (lf 105180088500219139439820828) (lf 3162371) (lf 507926))) (node (node (lf 40133315338245) (lf 1646665) (lf 57731273252903) (lf 3178861)) (node (lf 1543675913) (lf 13893165199) (lf 69826572574767) (lf 139653010145376)) (node (lf 3288703013) (lf 9003002018649834291348) (lf 8523833403) (lf 3288703013)) (node (lf 8389107771) (lf 139103053717709) (lf 3277089) (lf 8389107771))) (node (node (lf 96216999387271) (lf 7969930299079227113608) (lf 62129454243941) (lf 117657408552976)) (node (lf 51131384569883) (lf 62128917192777) (lf 1144046262788341966) (lf 51131384569883)) (node (lf 4228243495) (lf 123709622509781) (lf 141304224768237) (lf 4228243495)) (node (lf 8523341871) (lf 12913288357932669026382) (lf 3244331) (lf 8523341871))))) (node (node (node (node (lf 141838207991812) (lf 1548449) (lf 140202833862863) (lf 3211569)) (node (lf 44533509529617) (lf 647245) (lf 7047274569) (lf 1277980)) (node (lf 103914654638235) (lf 123709085573321) (lf 62129856946257) (lf 103914654638235)) (node (lf 4058562945784431820814) (lf 123159866687688) (lf 9335178535360133824700) (lf 4058562945784431820814))) (node (node (lf 11074183301) (lf 117111478853765) (lf 9445746397716005191840) (lf 3342663)) (node (lf 1220629) (lf 14027432133) (lf 1941613) (lf 1966192)) (node (lf 1351717) (lf 5839167571) (lf 1007715) (lf 1351717)) (node (lf 1974449) (lf 68725718605909) (lf 141304359002353) (lf 1974449))) (node (node (lf 13355786375) (lf 12027736546106405347334) (lf 468429893160960036) (lf 3293533)) (node (lf 85771907383428) (lf 5302181903) (lf 139104127590605) (lf 139652204838996)) (node (lf 11879620745) (lf 50583239802948) (lf 16980549845) (lf 11879620745)) (node (lf 8254890043) (lf 123709890978005) (lf 3293443) (lf 8254890043))) (node (node (lf 13490004103) (lf 360328107062231048) (lf 495453140528414790) (lf 3162479)) (node (lf 1476558856) (lf 1712209) (lf 13503584177088541343790) (lf 131956831289446)) (node (lf 7315365933) (lf 51682885648406) (lf 17114816731) (lf 7315365933)) (node (lf 68723570745373) (lf 9298167940976811278492) (lf 3227941) (lf 68723570745373)))) (node (node (node (lf 9798992004) (lf 46734412161093) (lf 1843297) (lf 3277117)) (node (lf 7674638256168252850316) (lf 1695949) (lf 7584161865) (lf 123155772080156)) (node (lf 8117414155484147122316) (lf 123709085556937) (lf 508967238281003056) (lf 8117414155484147122316)) (node (lf 16040452239) (lf 8255152219) (lf 69827243532351) (lf 16040452239))) (node (node (lf 1006706695) (lf 1026932878649892996) (lf 1859683) (lf 3260747)) (node (lf 1946329107) (lf 14832738501) (lf 68727060930637) (lf 117661166649416)) (node (lf 11611185285) (lf 5839151123) (lf 2023669) (lf 11611185285)) (node (lf 4093943829) (lf 53332555767837) (lf 17249067249) (lf 4093943829))) (node (node (lf 11208417415) (lf 127008023060679) (lf 9003074085041039229124) (lf 3318163)) (node (lf 188423) (lf 4058707078566841466894) (lf 1135039063399170220) (lf 131955757547606)) (node (lf 483375) (lf 121510599237829) (lf 16577781975) (lf 483375)) (node (lf 12819341499) (lf 139103053766813) (lf 3326217) (lf 12819341499))) (node (node (lf 9887797121271134789636) (lf 114912455614661) (lf 9076870068535266394310) (lf 3342703)) (node (lf 1270064574820999186) (lf 53331750412305) (lf 132507192058031) (lf 139654083887216)) (node (lf 15906218125) (lf 135804653068439) (lf 68727732019293) (lf 15906218125)) (node (lf 139100906021021) (lf 69825498701915) (lf 3211559) (lf 139100906021021)))) (node (node (node (lf 4630585349) (lf 55531042086981) (lf 53332555735073) (lf 3309887)) (node (lf 5570207763) (lf 1679437) (lf 15638257893) (lf 138548935098396)) (node (lf 6509830173) (lf 132505178579089) (lf 141303419363561) (lf 6509830173)) (node (lf 1369121227842879504) (lf 4501428942933745877018) (lf 69827176415294) (lf 1369121227842879504))) (node (node (lf 2617368583) (lf 56630151028807) (lf 15436906723) (lf 3162451)) (node (lf 172037) (lf 14832738445) (lf 13429788193594314162220) (lf 131954818023496)) (node (lf 3154436103) (lf 14698586323) (lf 2056439) (lf 3154436103)) (node (lf 4026826772) (lf 68725718556749) (lf 17249050849) (lf 4026826772))) (node (node (lf 1140924423) (lf 963883583378350214) (lf 9003074083391570215076) (lf 3228003)) (node (lf 5838659591) (lf 14027448463) (lf 62129856897103) (lf 126458870415456)) (node (lf 1532079) (lf 9003002018649834406036) (lf 8389615707) (lf 1532079)) (node (lf 16845856923) (lf 139103322218701) (lf 3244315) (lf 16845856923))) (node (node (lf 918820095555379332) (lf 114912455598217) (lf 9076870068535266164902) (lf 3342715)) (node (lf 102265051635858) (lf 44535388905489) (lf 140203773452495) (lf 102265051635858)) (node (lf 4228259887) (lf 9076770979996205891734) (lf 68727664902204) (lf 4228259887)) (node (lf 139100905906333) (lf 69825364451415) (lf 3326247) (lf 139100905906333)))) (node (node (node (lf 4630814725) (lf 11953940565911115702276) (lf 53332488618016) (lf 3293509)) (node (lf 12013707411) (lf 6241755205) (lf 132506789388489) (lf 1753174)) (node (lf 123705863938193) (lf 8855446076609906966728) (lf 9445818464107210014896) (lf 123705863938193)) (node (lf 1450157) (lf 1810525) (lf 9445881521099733975230) (lf 1450157))) (node (node (lf 2582715319200744800263) (lf 56630687948871) (lf 57731139018789) (lf 3342675)) (node (lf 5704491029) (lf 6376005711) (lf 132507057823917) (lf 123159530176596)) (node (lf 15503581351) (lf 14698569875) (lf 2056403) (lf 15503581351)) (node (lf 311318) (lf 105181121531399715726983196) (lf 3187075) (lf 311318))) (node (node (lf 4899020805) (lf 40136939708425) (lf 61029808365639) (lf 3195245)) (node (lf 2214780937) (lf 16040845519) (lf 69826438291535) (lf 126459138850916)) (node (lf 4094042157) (lf 1761367) (lf 13946306041455445753914) (lf 4094042157)) (node (lf 68723570860061) (lf 121510330736797) (lf 3293473) (lf 68723570860061))) (node (node (lf 113811198713999) (lf 8560226109437932765320) (lf 7047274597) (lf 123154966773776)) (node (lf 51129505521685) (lf 53331750363153) (lf 1080995317645164718) (lf 51129505521685)) (node (lf 3154436111) (lf 119311441764553) (lf 9445872513900345131228) (lf 3154436111)) (node (lf 1432213954964701230) (lf 123710025195735) (lf 3260715) (lf 1432213954964701230))))) (node (node (node (node (lf 1106053) (lf 2105505) (lf 140202699612375) (lf 3244337)) (node (lf 2951695233922430500872) (lf 745549) (lf 7584161893) (lf 109961632350236)) (node (lf 8117288054694580748428) (lf 132505178595529) (lf 62129856946225) (lf 8117288054694580748428)) (node (lf 12819226791) (lf 123159866671304) (lf 9445872510601273245884) (lf 12819226791))) (node (node (lf 13221666949) (lf 125908377247941) (lf 9445746397716005126304) (lf 3162443)) (node (lf 1946329107) (lf 14832771277) (lf 68727060930661) (lf 2064508)) (node (lf 6778363941) (lf 6107603027) (lf 1007699) (lf 6778363941)) (node (lf 16174686353) (lf 68725718605853) (lf 141304359002337) (lf 16174686353))) (node (node (lf 10134610055) (lf 118211393167559) (lf 486445941139210276) (lf 3342685)) (node (lf 1237015) (lf 7449862223) (lf 139104127590573) (lf 123159664394326)) (node (lf 1908901) (lf 50583239802900) (lf 16443547861) (lf 1908901)) (node (lf 4228341787) (lf 139103322218715) (lf 3326211) (lf 4228341787))) (node (node (lf 13490004101) (lf 468414498119122952) (lf 495453140528414758) (lf 3211631)) (node (lf 2147663880) (lf 53331750412361) (lf 13503584176538181550126) (lf 138553901154406)) (node (lf 15906250925) (lf 47834259308566) (lf 17114816699) (lf 15906250925)) (node (lf 11658900734477227884572) (lf 9298154428528259072156) (lf 3309861) (lf 11658900734477227884572)))) (node (node (node (lf 1089541) (lf 55530505183301) (lf 53332690051153) (lf 3309885)) (node (lf 7674638256168252850312) (lf 1794253) (lf 13282160193960349040712) (lf 125354795368476)) (node (lf 8117414157133615890572) (lf 132505178579145) (lf 508967238012370992) (lf 8117414157133615890572)) (node (lf 8781505959783715618958) (lf 6241869851) (lf 69826438225983) (lf 8781505959783715618958))) (node (node (lf 1543577607) (lf 1026937276964839556) (lf 6913040483) (lf 3293515)) (node (lf 5704425491) (lf 15906480325) (lf 68727060930605) (lf 123158724870216)) (node (lf 15369347237) (lf 6107586579) (lf 2056437) (lf 15369347237)) (node (lf 491556) (lf 68725987057741) (lf 17249067233) (lf 491556))) (node (node (lf 13355901063) (lf 118210990497927) (lf 9003074085041039229092) (lf 3342687)) (node (lf 5838659591) (lf 14027448519) (lf 1135037413527748780) (lf 138552827412566)) (node (lf 163831125229612) (lf 121510330671253) (lf 139654554501334) (lf 163831125229612)) (node (lf 12685107355) (lf 123709890928845) (lf 3260685) (lf 12685107355))) (node (node (lf 95118293082253) (lf 119311039013063) (lf 9076870068535266394278) (lf 3252619)) (node (lf 1270064576834273307) (lf 62127843434513) (lf 140203907735759) (lf 139654889193596)) (node (lf 8707709976289488437388) (lf 9076798002144061571270) (lf 68727731888189) (lf 8707709976289488437388)) (node (lf 12684992669) (lf 53332690001999) (lf 3227943) (lf 12684992669)))) (node (node (node (lf 2483134469) (lf 55531042021381) (lf 53332622934096) (lf 3350935)) (node (lf 369309464572100627) (lf 5436448837) (lf 132506789404873) (lf 139648446742556)) (node (lf 6509830161) (lf 132506252353737) (lf 141303419347153) (lf 6509830161)) (node (lf 1369155862660497452) (lf 14967087323) (lf 69826371108926) (lf 1369155862660497452))) (node (node (lf 2617434119) (lf 56630687899719) (lf 1876069) (lf 3227987)) (node (lf 5704425477) (lf 15906480269) (lf 13429788191944442740780) (lf 138551887888456)) (node (lf 6912598055) (lf 14295916691) (lf 2023651) (lf 6912598055)) (node (lf 4228177943) (lf 68725718556701) (lf 17248952545) (lf 4228177943))) (node (node (lf 40133315338247) (lf 1035941177416278150) (lf 9003074085041038983332) (lf 3342691)) (node (lf 10134634630) (lf 14966972615) (lf 62129856897071) (lf 131956428636256)) (node (lf 12483674284) (lf 9002984002601856041108) (lf 8389615675) (lf 12483674284)) (node (lf 1548349) (lf 123709890863261) (lf 3293467) (lf 1548349))) (node (node (lf 918828891648401540) (lf 119311039013001) (lf 9076870067985174806694) (lf 85771570872336)) (node (lf 119859250946194) (lf 62128917192781) (lf 140203773452463) (lf 119859250946194)) (node (lf 3288719375) (lf 9076798002144061472918) (lf 68727664771132) (lf 3288719375)) (node (lf 1564735) (lf 69825364418639) (lf 3162411) (lf 1564735)))) (node (node (node (lf 10000343173) (lf 117111747322053) (lf 123710025212065) (lf 3342661)) (node (lf 10403111059) (lf 7315497029) (lf 16175145189) (lf 1835104)) (node (lf 15100813469) (lf 8265082710607389065360) (lf 9445818464107209818288) (lf 15100813469)) (node (lf 16174686381) (lf 53332555817045) (lf 9445881521099197104318) (lf 16174686381))) (node (node (lf 9597689991) (lf 56630687883271) (lf 59930162274341) (lf 3178845)) (node (lf 5704425477) (lf 7449747535) (lf 139104396091597) (lf 125358553464916)) (node (lf 126455515504774) (lf 1744981) (lf 1859795) (lf 126455515504774)) (node (lf 4161060886) (lf 105181121531399715726917660) (lf 3195139) (lf 4161060886))) (node (node (lf 4899086345) (lf 44535120453641) (lf 61029808365607) (lf 3260781)) (node (lf 2214764553) (lf 14966972559) (lf 69826438291503) (lf 131956697071716)) (node (lf 7315267629) (lf 52232641470535) (lf 17114833147) (lf 7315267629)) (node (lf 4094009373) (lf 139103053717661) (lf 3326241) (lf 4094009373))) (node (node (lf 113261375774854) (lf 8560262138234951729288) (lf 57731273498697) (lf 126453501706256)) (node (lf 51131384602653) (lf 62127843385361) (lf 1144046262788145326) (lf 51131384602653)) (node (lf 7449468967) (lf 123709622509769) (lf 9445872513900345131196) (lf 7449468967)) (node (lf 17114325179) (lf 140202833862875) (lf 3309867) (lf 17114325179))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1652378c0b901c5 0xc941b246f38aa6 0x7fc10081568deb 0x1be629385948def) (w 0x160e2c3852f0b05 0xdba2c3c0b90361 0x115a37dc54b0812 0x4aa228c4510a62)) (q (w 0x142dd85bd0bc2 0x1bf606880e288af 0x166237fc4d30b25 0x8b2380c5390a7a) (w 0xd441aa84b9004e 0xcd42a285610afa 0x40c04d80f48e07 0x43c0e780f68e0b))) (q (q (w 0x17c0734107820e 0xd6c29983528e0f 0x15f429e835486a7 0x157c2be435b8a8a) (w 0xc941a347098a8a 0x1c362a583728e17 0xdda387c5530aed 0x91c1b8c3710a72)) (q (w 0x2c40d843778802 0x4fe0c3813e8e23 0x11920c3c66b0be1 0x16a42c045f1885e) (w 0x19cc31447138abe 0x197e335865e8e2b 0x111238bc55f0b01 0x93423947198a52)))) (q (q (q (w 0x1c7612683748e37 0x164238fc5530b21 0x1c8e1b187218a4e 0x164a392c21f06a1) (w 0x157c2bf47278aa6 0x1c5e2d387168e53 0x55a395c47d0da5 0x5f40dc472d833a)) (q (w 0x87c1a9417d8302 0x1cc625285848e5f 0x18ba399c4b90b05 0x53c14585ff0c9a) (w 0xb1416587228e6b 0x1c8e127800c858b 0x18060a785c90c01 0xd5239bc56302ad))) (q (q (w 0x160a39cc3df0a8a 0x1cf61f0873b897e 0x87c1ee80c106a5 0x1d062ac85948e7f) (w 0x10823a1c5610735 0x17fc0a7474587aa 0x1d1e2db85208bff 0x3ce19e80f30735)) (q (w 0x1cba19ec1e30361 0x14c141474987ba 0x88c229474b85ca 0x1d3e17d841a8e9b) (w 0x138c14587150ccd 0x1d4e2af85988ea3 0x14315866f0b81 0x19bc31547558516))))) (q (q (q (q (w 0x1d6629284428eaf 0x55a3adc4c5089d 0x3ca0f6c1ed03ea 0x17242e341f58ac2) (w 0x172629484408b8f 0x15023aec5530ae5 0x8441a5475f8ac2 0x1d8e09981b88ec3)) (q (w 0x10723b2c1f70371 0x130c149476785f6 0x1da6290851d059e 0x133c29081670a35) (w 0x159c0ab44cf8a36 0xfc406883688a37 0x1db6180841a8ed7 0x17062e185c10009))) (q (q (w 0x1ad22e1c4a70ae5 0xd9a3b7c6b1094e 0x1dce192877181a2 0x15ca3bac0c701c5) (w 0x4f40ab4777853e 0x1dee05c81b28ef3 0x15ca2fdc5fb029d 0x11023bec3470a4e)) (q (w 0x18ac145477f8a4a 0xd1429385768c57 0x84424482628f03 0x28e05181aa8f07) (w 0x113a3c2c06f02dd 0x16ec0024787898e 0xeb41a345bb8b7a 0x1e261d684188b7b)))) (q (q (q (w 0x1c2a3c5c1150831 0x1e361d5870b8172 0x39a3c7c5530b85 0x157c2cd4791819a) (w 0x1e561f886ec8f27 0x1e5e052839d06a9 0x114a3ccc0d10379 0x2d4074479b8452)) (q (w 0x1e7e037808c8f3b 0x38a3d0c0b10679 0x8a41a947a38152 0x224155831c8f4b) (w 0x2f40d8408f811e 0xccc1b942ab83c6 0x7540e98540863b 0x12bc0f085748f4f))) (q (q (w 0xa2c38a86488f53 0x1eae19983568e2b 0x1eb629082a90a39 0xd9c3d7c52908c9) (w 0x1ece26985908f63 0xdba3dac40106dd 0x55a3dbc33907fa 0x10820f4c1e903de)) (q (w 0x137c39a43e787ce 0x149423244df89ba 0x1eee186842a8f73 0x100421447bd87aa) (w 0x129c2ba47bf8612 0x1f0e11b83688f83 0x15fa18ec37b0639 0x82c13547c58972)))))) (q (q (q (q (q (w 0x1f2617f826a8f8f 0xdc22e3c5c70009 0x100c1b847cb87fa 0x1f3e2a684728f9b) (w 0x14323e8c4030e19 0x146c2cd47d389a6 0x10c02480888fab 0x1261e883548087)) (q (w 0x1f5e0f881eb02ad 0x146a3ecc43308d9 0x1f6e2d0859d09e2 0x86c14587570c35) (w 0x167c29a85a08eaf 0x1adc10886e08b3f 0xdde1bf83768b43 0x1d6a051c1d30145))) (q (q (w 0x151c3a641d38a86 0x1d6e2a187868e9b 0xb123c3c5470f35 0x171400242c587ee) (w 0x162df80048b8b 0x53a2dfc5f7029d 0x17f40a745f78bf2 0x17e6313828a829f)) (q (w 0xa2a2fec6290515 0x18bc14546278c5a 0xa2e318828a8c53 0xcc2316c63b0661) (w 0x18e4198462f8c6e 0x18de31e83308c63 0x10c2198c6350661 0x195c21846358caa)))) (q (q (q (w 0x18ee32984308c73 0x1572218c6510861 0x19c42f5455d8cea 0x18f633886648bd7) (w 0x17e22dfc6710b7d 0x19c419845f98ce2 0x10c633884308663 0x19722f1c6730bc5)) (q (w 0x19cc00246518ce6 0x17de33985f6800b 0x18ea2fec6730bf9 0x19bc2f2463b8ce6) (w 0x17be33785ee8bcb 0x188230dc66f0c35 0x19bc32c46218cde 0x18be337862e8ca7))) (q (q (w 0x173a31ac66f0c69 0x19ac30445cf8cd6 0x53e335814e8c13 0x1742313c66b0c4d) (w 0x19342e945d18c9a 0x175e32685d68ba7 0x18722eec64d0bb9 0x1934311461d8c9a)) (q (w 0x191632686448c47 0x1712325c64d0c95 0x193431445c58c9a 0x18b6326862c8c53) (w 0x17622f4c6170bd1 0x185c2fa45d98c2e 0x173630b85cc8beb 0x1c0a2efc6170bbd))))) (q (q (q (q (w 0x129422a4617851e 0xd5c1ce853f0af2 0x3222ac54706a6 0xd4c19b864d844a) (w 0x19562a283d106aa 0xc5c24e82230505 0x132c0b585808caf 0xd4c157853d0cb3)) (q (w 0xf441ad854506aa 0xc5c251828086b7 0x1264274851c8cbb 0xcb411c85c08ccb) (w 0x1b8a335c36506d2 0x1a62337c6b90916 0x19ce35086718916 0x19d6243848d0d61))) (q (q (w 0x1c0e23e84870dc9 0x108232cc6590af9 0x8623cdc4050612 0x14942b947dd8c32) (w 0xc9c3aa47df8886 0x2cc1a547e18652 0x1f9617d826a8fc7 0x1cda3f1c3ad0fc5)) (q (w 0x59e2c1858102ce 0x170239bc55f0b39 0xfb43a047e78192 0xbac17b828a8e83) (w 0x1fae2ac85908fd3 0x12a428547ed8fd2 0x1fae1f687ea8fdf 0x1fc63148661096d)))) (q (q (q (w 0x6ea3f9c29f0695 0xe7c1a247f58192 0x1fe61f684188fef 0x152c39b47fb873e) (w 0x1fe61d187f88ffb 0x1bea3ffc2b30b01 0xf6c3924801848e 0x10bc26984649007)) (q (w 0x201e2d48736900b 0x1a423f3c0cd0fcd 0x142a404c687049a 0x46c33c480b89a6) (w 0x203e07b810a901b 0x1f02408c4a70881 0xeac3ef48138aa6 0x53c30947df894e))) (q (q (w 0x20560e1861383fa 0xd5240bc1f70411 0x155c2bb481986fa 0x5d40bc85929037) (w 0x5d40b981b882f3 0x1534126836e903b 0x12d60af84b4903f 0x6c10c85c70c3d)) (q (w 0xccc1be83729043 0x20962d287529047 0x6fe0ba8173037d 0x1f8201cc03908d1) (w 0x8561a3834b042a 0xb04234c2c708c9 0xe601b8038904f 0x1f3a25ac29b0969))))))) (q (q (q (q (q (q (w 0x14823e7c497049a 0x10bc220482989d2 0x20b6173862a9057 0x190c05580a70781) (w 0x29e31586270b82 0x1102055c3331031 0x93423648198542 0x20c61998358905f)) (q (w 0x1642419c31904f9 0x20d61f9841b057e 0x15b441bc4390a55 0x20e63bf85748adb) (w 0x1c7241dc2fd04d5 0x138a41ec33306fa 0xfcc2ca483f8cd2 0x210e2ad85929083))) (q (q (w 0x1f6a422c33306f1 0x1f523edc5ad0dee 0x16b40d0819b0dee 0x125c27487ac8fab) (w 0x211e2d684e90faa 0x207e1be8333103d 0x8b2424c24d0501 0x212e1aa8357055a)) (q (w 0x18a2426c5630afd 0x18aa427c3f307da 0x1fda428c3f307da 0x139c28647f7864e) (w 0x2156253851090a7 0x215e0d0819b02ad 0x21661bc853f08e5 0x110242dc2470525)))) (q (q (q (w 0x15542b9485d852e 0xa04010827890bf 0x218611782788043 0x1d4c431c18b09f9) (w 0x10413d48658ffa 0x1bfe2a986fe90cf 0x166a434c071021d 0xf6c384486b89e2)) (q (w 0x17c41d486d897e 0x11a611a84689077 0x12c610784b10881 0x98a437c2af0459) (w 0x209c20d4871846a 0x86c30e8660904f 0x14c0a5461d8966 0x21d609c81bc90e7))) (q (q (w 0x17fc2fd85c50fce 0xafc15d846490ef 0xdba413c82710f3 0xb6412b487b880e) (w 0xf3c1e2829290fb 0x27c07b487f86a2 0x220e17d84169103 0x221608b82fd0835)) (q (w 0x1c7a443c3050851 0x16c42be488989a6 0x223625c857c9117 0x1f562a484e90fa9) (w 0x1e4a447c4bb0a45 0xc0420e48918b52 0x135411a84649127 0x16ec30c821a912b))))) (q (q (q (q (w 0x225e219844e8437 0x1c4a44cc33306e9 0x164244dc1f307be 0x33c2e3489d89b2) (w 0xa2c335889f8196 0xb1416648a18c56 0x18aa162c4d90466 0xccc1a848a38bca)) (q (w 0xe041118350914b 0x22a602f87c8914f 0x148a455c3d10b05 0x11ec22148ad862e) (w 0x81c21148af885e 0x81e20083050842 0x22c61bf83170851 0x22ce1c48391068d))) (q (q (w 0xd5245ac4330a81 0x35a45bc351004e 0x2c407148b9813e 0xd4a45ec1151177) (w 0x11b245fc0c3044a 0x13a42cc42498492 0x71429548c18a92 0x230e2a6882e838b)) (q (w 0x13bc462c4050b3d 0x23260f98582918f 0x160238ec54d0e39 0x88c1ab48cb83e6) (w 0x15141ef8584919b 0x12fc0108860919f 0x2186456831706fe 0x150c2af81f10afd)))) (q (q (q (w 0x179409548ad898e 0x234e219874c91a3 0xdca46ac5450091 0x132a027c36f009e) (w 0x12e422748d7855e 0x12e425f822c91b3 0x1664431859c91b7 0x69e0d3852090c7)) (q (w 0x200a466c5471199 0x200e199837d0a8a 0xa0a3b6c1170ed9 0x150c44648dd860e) (w 0x14d429e804e911b 0x23860d2852291bf 0xd52471c22306a5 0x12e442648e5866e))) (q (q (w 0x239e0b684cc909b 0x1f123a1c3fd0e85 0x151444d47c58a86 0x23a60eb87109137) (w 0x1332475c53d0af9 0xce402744cd82d6 0x23be038809091db 0x1472478c3070a41)) (q (w 0x1d2c20e48f385a6 0x88c13c474b81d2 0x23d61238307093a 0x147247bc12508a1) (w 0x95c1b748f989e6 0x229611188a491f7 0x113247ec33906e5 0x16c439948ff8a7e)))))) (q (q (q (q (q (w 0xf442a283509203 0xf442d387089207 0x84157822e920b 0x664396490784f2) (w 0xb6402282588e5b 0x11b2484c2790506 0xe24145490b8a92 0x153441e490d8542)) (q (w 0x7e40fd8734907b 0x15cc14e8262921f 0x106a488c4ad05e6 0x2252489c26901ba) (w 0x2fc2e348958906 0xeac3c04915815e 0xf1c19c87428f03 0xc1418682928e87))) (q (q (w 0x121424686e4922f 0x246e06881ba9233 0x15f40b581cd02ad 0x2740d5416b8b02) (w 0xf741e58292839b 0x22962a388a4923b 0x21ee2a5833910f5 0x17ea392c3cf0e49)) (q (w 0xe4c2ae48d191a2 0x6bc0b18578923f 0xec1b3492183c2 0x1c3a491c0d5037a) (w 0x45c20d4925873a 0x24a61f48364924f 0x2332390c72106c9 0x1e4a495c33306fa)))) (q (q (q (w 0x20ba3c9c4e90a92 0xa7c131482f8866 0x24be3138630925b 0x1642498c4a5112d) (w 0xde2499c55307e2 0x44c0744935818e 0x151c1118358926f 0x23c627788f09273)) (q (w 0x24ee15b816d0995 0x24f60eb80a50369 0x1f5a49fc53d06b1 0xb44215494189e2) (w 0xc5c1c0842a85a3 0xa6014822a9287 0x251625f83130a45 0xccc2a2837b0091))) (q (q (w 0x1cf60f9873c8093 0x239a158c2b10459 0x142425a42b7856e 0x14262d488ac896b) (w 0x22923c9c5a50f25 0x16cc39e48a586fa 0x195e1c086568e7b 0x229a3cdc5ab0f35)) (q (w 0x150c42648a78a8e 0x22b61be88f4909b 0x195230bc3c90c2d 0x11ec40246558702) (w 0x81e1bf8206900b 0x2192423c549108d 0x121c40848658a96 0xb161fb82c49023))))) (q (q (q (q (w 0x11d2430c5b110c1 0xb12238c4710a6e 0xea414542c585d2 0x24ec087439f873e) (w 0x6ca473c58308eb 0x169c3a948f58252 0x252606886f4928f 0xa24a5c2af0b05)) (q (w 0x32c1b34029855a 0x253e11b894d865a 0x109421383170705 0x254e0e181b892a3) (w 0x11924aac1750371 0x3924abc42f046e 0xe04210495981a2 0x16a4464495b862e))) (q (q (w 0x257e294834692bb 0xfea4b0c0cb06c9 0xd9a4b1c5fd0c92 0x12a42204965846e) (w 0xde24b3c529041e 0x1aa24b4c54b0672 0x1ad24b5c69d07e2 0x19d633a86df0916)) (q (w 0x10923acc7590f81 0x84c3f042d185a2 0x15c425683470696 0xc4c1eb842692db) (w 0xe2c1c8841687af 0x5cc0bf850e92df 0x2276293889c92e3 0x18c24b9c37b1205)))) (q (q (q (w 0x1141b846318722 0x9343db49758082 0xfd42c849778a9a 0x189412249798ab2) (w 0xfd41fb87348c4b 0x14c429f835892f7 0x106c14c841892fb 0x17142f9813a92ff)) (q (w 0x260e31386429303 0x1ab436488d30d95 0x20be249882e91a7 0x4324c2c5c50bfd) (w 0x16ec2e540f781ee 0x17142f3498780c2 0x262e17d850e9313 0x263609b81fb0371))) (q (q (w 0x2242156c2ad1295 0x2c434449419282 0x263e0d8894b8172 0x26462fc863f0775) (w 0x6422b438f871e 0x6e24c9c1af0362 0x243c39a872702fe 0x7840ed83b5074a)) (q (w 0x164415e850a932b 0x6b4223499789b2 0x2666108848b0692 0x18aa4cdc127035d) (w 0x1d524cec3ef07d6 0x7c13d499f841a 0x6ca112c22506a6 0x124423749a1814a)))))))) (q (q (q (q (q (q (q (w 0x269605c80e49347 0x6c24d3c4af0e69 0x45c20e49a983b6 0x26b611b82629357) (w 0x14aa312c5c70c49 0x18d429549af865a 0x26ce2c6852a9363 0x32448c5491121)) (q (w 0x1d52013c0270136 0xccc4b9409b857a 0x151419988b692e7 0x6b41a549b587a2) (w 0x5840b28442936f 0x26ee02788fa9373 0x26f62aa83a50ae5 0x1cd24dfc6010cd9))) (q (q (w 0x154c2ba49c189ae 0x120c48983689387 0x137a489c2fb046e 0xfc420b49c58742) (w 0x1cd24e4c2fb138f 0x14424e5c4ab0952 0x12c12b49cd85e6 0x273e10883488097)) (q (w 0x2a443b49d18172 0x1f9c2fd49d3816a 0x275e0eb81b093ab 0x1d524ecc5c70c6d) (w 0x13742c849db8152 0xfd43aa49dd87e6 0x196e2df865a93bf 0x1072055c5450155)))) (q (q (q (w 0x83e178820f1032 0x15562aa83890ae5 0x155e2ab81db0ae9 0x20424f0c15d0e69) (w 0x142a408c42f0422 0x10724f1c50f02be 0xc40de49e58752 0x3ba4f4c0d113cf)) (q (w 0x27ae04b81c7838e 0x142a4f6c5f70bd9 0x27be25685730532 0x23224f6c9ed0275) (w 0x1e924f8c5b507b2 0xe744e447a58186 0x27ce0c1850e9393 0x27d60bd818308cd))) (q (q (w 0x1c624fbc1650a21 0x4940d947198422 0xb1c15e850e93f3 0x27f62d3873693f7) (w 0x1c7a1c6c38d0a55 0x190c1df49ff8586 0xa241df46278c4e 0x38c44f839e877f)) (q (w 0xc941a3841107de 0x280e30881fc9403 0x1843fa811313d5 0xa2c2ec85cd0b8e) (w 0xa74108821713d2 0xd2437e89591166 0xc943b882c1068e 0x239a10bc0d10dea))))) (q (q (q (q (w 0x47c2da83d912a2 0x239e08f869e8b9b 0x1d5a4a8c1910411 0x394160801504ba) (w 0x54074425d86ce 0xd241a38a010822 0x22cc12e4757864a 0xd1c1a4829d0dea)) (q (w 0x53c306425d864a 0x7cc2e646f583ce 0xe0c18282928b9b 0x109c21284c50ac2) (w 0x27c40f985430b02 0xe0e08f85b507b2 0x27ae24b831704f1 0x280625c849d0a45))) (q (q (w 0x281615d82c30a15 0x1142503c1f30d19 0x6ba504c4b9093a 0xa141df4a0b83b6) (w 0x1a9c1ec8684877f 0x1e60c08078941b 0x1b6a507c5610525 0x25a508c5a90b6a)) (q (w 0x150c2294a1381a6 0x10cc27489a2942b 0x14ec22649a38a92 0x286629b844c942f) (w 0x6ea50dc4910899 0x13d41494a1d81a6 0x286e2198a1a943f 0xa4a510c90f12c5)))) (q (q (q (w 0x9e2511c3c707aa 0x2e41a34a258936 0x28a64918914944f 0x9a2473c8e70d09) (w 0x12f4228405780ae 0x28a2515c49f025e 0x118409d4a29864a 0x11162178444945b)) (q (w 0x258a517c4d10b3d 0x1c2c1c483ab076a 0x39a518c7730582 0x71c509405580aa) (w 0xd2400e85c1143a 0xc944918a290366 0x2e43ab41c78bb2 0x85c068825c8bb3))) (q (q (w 0x9762ec869e842f 0xa7432789150691 0xfee1c4896307f6 0xefc32381c70c81) (w 0xc94491838907f6 0xefe516852a838f 0x10343858a31038d 0x10ec09541c784ba)) (q (w 0x16ec2ae85e10a56 0x3ec0ef8a130b8e 0x6c41a4801d03b2 0x71c05e83b70366) (w 0x1c2c1c483251246 0x71e16c859881f7 0x97618b84a30a41 0x4ea07dc0fb1291)))))) (q (q (q (q (q (w 0x84c13343b782f6 0x128c484825c87f7 0x7ec1df455d834a 0xefe0dd81bd0b1a) (w 0x84c1a4801104cd 0x1906109899e8bb3 0x6ba327c4db0b25 0x136c286470b82c6)) (q (w 0x12e42a18a168eaf 0x4aa484c88d093e 0x26644cd491582c2 0x17dc486852b0c72) (w 0x17d40bd858d03f2 0xefc0de81bb0bda 0xfdc1928361046e 0x266614c8262921b))) (q (q (w 0x34c2e386410516 0x248c48683670bb2 0x3ec1fb83f5064a 0x14ac230824481a7) (w 0x6ec2f9858d0c46 0xfdc1b083bf037a 0xe0e1c185cc848b 0x3ec06982450ee5)) (q (w 0x289c4a483251246 0x4bc3ad40d3864a 0x916276846e81f7 0x1ee2192c5b11119) (w 0x131c0ab43bf89a6 0x170e3bf85c28b9b 0x1d5a2ecc40b0841 0x4dc233475b82f2)))) (q (q (q (w 0x12b44d3446789ae 0x1dce0bf859289af 0x14323bfc9711301 0x8aa3dcc511057e) (w 0x884228490d8262 0x16407249498976 0x269e2688470933f 0x284e296853708a5)) (q (w 0x285e1da83a50e69 0x205250ec43b0691 0x28a60de8a2782f6 0x196c2594a2d9236) (w 0x196e08b88928967 0x148a449c3130855 0x58440a4a31861e 0x8fc11e87549467))) (q (q (w 0x1d5609c8984847f 0x59a4d3c231134d 0x58437a41678332 0x9a251bc1c3146b) (w 0xbcc31342fd85fa 0x28e62b1872c8c4f 0x1bda51dc2f104d5 0x28f62ce85098a12)) (q (w 0x1f5c37b84f70b35 0x157c0f881f30d22 0x166c16e8736947f 0x130437b4a418abe) (w 0x1f5427487930a3a 0xa4c18385228f27 0x11342b088570442 0x23662a188d89487))))) (q (q (q (q (w 0x1f14426853b1485 0x2242521c4b90a86 0x13dc2374a4589ee 0x7c437b8a4488df) (w 0x127452144f78fae 0x280618b8a009487 0x38a0b3c1670411 0x44440b4a458222)) (q (w 0x1dec48a8586902f 0x292605c8216948f 0x292e36f84810db9 0x293628e84ed0fad) (w 0x11ba426c84d10ad 0x11be2a481570ef2 0x9223bcc4c102ad 0x4cc4d3424989d6))) (q (q (w 0x225e2488896934f 0x15f22e6c5630b99 0x1962527c4c507c2 0x17342c14a518552) (w 0x15f22e6c1ed0b02 0x13242c1457d94a2 0x2702264c1ed02ae 0xdfc4bb49c189aa)) (q (w 0x25a6203896892ef 0x26d2417c54d105d 0x12744a449b586f6 0x259e24489669293) (w 0x28024a2c5b11289 0x125c1244a018b62 0x125e2a18a4e8493 0x21623e9c4810fa5)))) (q (q (q (w 0x16a451f48598a9a 0x1e4e2d68792947f 0x21822e6c5430b99 0x4dc4aa48619402) (w 0x28060fc884292ab 0x1de24abc47f12ad 0x1de62c085830ac6 0x8ac22841ed83da)) (q (w 0x293e02f80e88457 0x1ca20b2c1650a19 0x26fc27347298ffe 0x26fe05e86908fff) (w 0x11be42b876908dd 0x1da6371847d0dd1 0x1a3a395c72b0da9 0x11f43594a5188fa))) (q (q (w 0x121436e4a538916 0x292a529ca530d62 0x14c42c047038e06 0xffc14945318a76) (w 0x1ad424086b29497 0x295e2b0865894ab 0x1c4a464c3df1191 0x941a94a5989ee)) (q (w 0x1c4a52dc2290f0e 0x1a6c35484f70a8a 0x10cc249874c94bb 0x58c0ad851094bf) (w 0xf241ed829294c3 0xf441ec868894c7 0x2996196898087b3 0x27a40b081c313d9))))))) (q (q (q (q (q (q (w 0x6f44ac81b102f6 0x299e06881b31236 0x1dac0de89a70e41 0xcdc46580c4934f) (w 0xf4445383530a7a 0x29a611185b50702 0x2992535c45914cd 0x246c0de836503f6)) (q (w 0x3444d34a6581a2 0xf4452c49a787e2 0x29be01d836894db 0x238a538c0d5037a) (w 0x89c14948e38702 0x19ac161883e94e7 0x143241fc3690e42 0xa5c1334a758536))) (q (q (w 0xd940c186f894ef 0x59a41fc83f0e42 0x82c132868703e6 0x16d42a283590702) (w 0x29e41c1868894f3 0xf64213842505ca 0x4441f4869f0b6a 0xc8c073876b06d2)) (q (w 0x260449180310076 0x3440de8a4906ba 0xe0e48d81fb03ee 0x2a405a80b1014a) (w 0x29e6535845907b3 0x3440de8a6f14c9 0x1a5c536868c94cb 0x238c1ad4a6d8a8a)))) (q (q (q (w 0x1a1c2d383d10702 0x2972537c6970d1a 0x29e434b83df1492 0x1a1252eca6b0162) (w 0x29ac44d8a798162 0x2976524869b14ba 0x11b2053c2bb014d 0x14d429d84770286)) (q (w 0x15e17f80568287 0xfd415dc32b06c9 0xcb6196896094d7 0x25fc20d87f91059) (w 0xa9416982928ff3 0x225e2a18896905b 0x88c24e88ff1199 0x23d247fc5450972))) (q (q (w 0xcd41a840bb8176 0x20524b0c5450792 0x2c437e4a7b83be 0x1a1406888bc8dfb) (w 0x1bdc4a04a7d9136 0x24437494183e2 0x7340d5835910df 0x2a06262829294ff)) (q (w 0x7362a081cd06b1 0x232a541c53b0f89 0x29ca465c54507be 0x242644689090ac2) (w 0x1de2542c3ff1181 0x205c07147798fae 0x242240bc0d11236 0x23e40ab4a8794c6))))) (q (q (q (q (w 0x14ec2b180fb10ae 0x1a5a07dc49f0972 0x1514465858111d2 0x23a610088c48ac7) (w 0x153c24c813d08e1 0x10b40d582550a82 0x8b42208009000e 0x6c405283590416)) (q (w 0x222c2c084a503ae 0x15141478561066a 0x147a12ac15507a2 0x95414984bf0626) (w 0x29fa12ac1a504ba 0x6ac005809d0caa 0x158419a888b0a82 0xe0a04ec3d10a8a))) (q (q (w 0x2a405881f910ee 0x29409481271236 0x22ac0eb81b1035e 0x153c04e8293097e) (w 0xd7412a84ed086a 0xf443bc817102aa 0x1c1a12ac5890a8a 0x95435043138226)) (q (w 0x2762a7809c84ab 0x24221c1c86d1495 0x283c32c40fb81f6 0x13e627c88e889db) (w 0x29b4348832312c9 0x294058835914de 0x162406885450362 0xabc38b81d71136)))) (q (q (q (w 0x15142af83d10cb2 0x21cc133454f920a 0x112c11b872d0266 0x1a440de820b0892) (w 0x2c41ac8a6f14da 0x3442a281b1014a 0x2952224c89b0b12 0x112452c844b9232)) (q (w 0x153c5408335114e 0x241438b81d703d6 0x1a5a224c3d10a8a 0x75c0f981b10162) (w 0x1c5c27c87d68cab 0x1a5a27cc3d10a8a 0x205c0b380b1023e 0xc8c49487368e2f))) (q (q (w 0x7dc05283590a72 0x3442a2891b0362 0x1ec40fb8a2e8a73 0x108239bc0d11236) (w 0x31240bc381060a 0xf7c34648738132 0x2a0447589029117 0x23a61e8854514e6)) (q (w 0xda2475c4970525 0x1cde068873707d2 0x1a4247cc1f90bfd 0xec420e4909822a) (w 0x1a124b2c2f11253 0x82c29c4a0f822a 0x28fc2a486908a73 0x3443904a2f83e6)))))) (q (q (q (q (q (w 0xbdc4944a3f89a6 0xf064c183c09253 0x11d61ef8475119d 0x233e2c8818309c5) (w 0x6c24c1c5270df2 0x1fa207ec0ff01fa 0xe8e20d84190746 0x872470c5b311c1)) (q (w 0x29561348263002a 0x1cda23bc53b08ed 0x2a42e34a6d846e 0x6c51d4a6f816a) (w 0x1742f689590bfa 0x8dc11989810276 0xcac0534a3b8076 0xd9420d841912fe))) (q (q (w 0x27a4008896b06d2 0x15ac06880e301ce 0x299a008ca7d06ba 0xb0c2318625016a) (w 0x1c8435440a78076 0x3441b4832d014e 0x5ec1958a3b014f 0x6f4196836906ca)) (q (w 0x25ac0688a7d1236 0x9f2312ca7d06ba 0x119213ec4a10446 0x1d32232c52906be) (w 0x123435c4a3b8942 0x29e05381bc94ff 0x1132544c47d0d41 0x1a62545c2a9054a)))) (q (q (q (w 0x116c1b44a8d891a 0x344053445b837a 0x96c53e876907e2 0x2322053c62514a6) (w 0x2a3e34387698b66 0x19da3b4c7691211 0x16cc47088c90632 0x45c3b48485151e)) (q (w 0x11e405384b9022a 0x29e52e80110c4a 0x1a4a3b4c48b0d1d 0x1e52484c6910902) (w 0x1894240845b14fa 0x226c1ec86e888b7 0x344484845b14ce 0x29c0088625022a))) (q (q (w 0x29e53f86ec8023 0x1a4a22dca8d0d49 0x42312c687091a 0x121435c401194ba) (w 0x24f42c246938dd2 0x49429d854512fa 0x24f617c850a8f2b 0x20aa53ec0110d3d)) (q (w 0x1c4c25281d70a72 0x14e61e88545120a 0x7dc29c86550e2d 0x14e61e885451236) (w 0xc4c4734717834a 0x1f421386990cf2 0x13cc184818f05be 0x7dc3bc82550266))))) (q (q (q (q (w 0x1514068891b037a 0x1f60d283d10022 0x1c5c3588a6d0dc5 0x16cc53e8a5300fa) (w 0x55404e840a80fb 0x15141ae87790706 0x97416e83d1086a 0x16cc0d2807d12b6)) (q (w 0x1b6a03eca7d07a2 0x8dc4028a110e6e 0x4436986d70d5e 0x14e451c8562813b) (w 0x1f0a0aac5b507a2 0x26ca0c7c9570b1e 0x1ad42698a3f08ca 0x246c0aa842f031e))) (q (q (w 0x2742da854f01a2 0x6c204ec6a10022 0x226c34680b114f6 0x55648d80110b12) (w 0x20140c7c35f1365 0x246c0aa86db147e 0x1b5c21784670022 0x1f438180110da6)) (q (w 0x1ef416884ec84ab 0x16d42a786a885bf 0xd8440243138022 0xc4c35280e3147e) (w 0xf442a282df0222 0x16d41c0835b014a 0x1c0c12a86a1013a 0x56c3e9407d80fa)))) (q (q (q (w 0xc1c1878292813b 0xf4407d832484ab 0xb7e27c844881f7 0xc4e3d881b708d5) (w 0x28ea07dc5b101f5 0x2a1a1c1c8a70a7e 0x16cc0d288e111e6 0x63a224c49f0972)) (q (w 0x134c189872108c2 0x4dc0aa86db031f 0x44068891b037a 0x55600884490dae) (w 0x55424084490dad 0x1bf434b41558022 0x19540b38111023e 0x284448d873703ee))) (q (q (w 0x5541e880110a8a 0x1f0c2c787b082cf 0x59c11b80d11236 0x4416f4167846e) (w 0x4c41c142df81f6 0xb7c35c831394d2 0xf4400885451422 0x63c07d86a485bf)) (q (w 0xb7c068891b037a 0xda20b3c15502ce 0x34448d87b10b1e 0x59e0b3807c831f) (w 0x15140b383130895 0x1f40aa80fb07a2 0x5562028a4a80fb 0x1c4c0eb8711145d))))))))) (q (q (q (q (q (q (q (q (w 0x1f436a83d10a8a 0xf6453340118022 0x297403e80110dd2 0x156c0fc85948023) (w 0x100c1bf836e80fb 0xb7e27587d882cf 0xde2189c53306dd 0x2d42e043838646)) (q (w 0x10162d3886487b3 0x27c0e7810501e9 0x5a4382802a820b 0x9cc006815302da) (w 0xdbc02784cb04da 0x16042c1852d0a86 0xc82015c09f020a 0x5a614782910c2e))) (q (q (w 0x5a418b88a70af9 0x5a619a83c70ac2 0x5b6108847f1055 0x1a720b4c54502d1) (w 0x27e422942739492 0x14dc13682710afa 0xdcc1b880b90a5a 0x108418b84250056)) (q (w 0xa3c13983390e86 0x95a015c3c70ac2 0x41407a83710016 0x13c12b426d839e) (w 0x160429689ba84e3 0x13c45c426d84da 0x1d0c136854d11fa 0x47c2b082910672)))) (q (q (q (w 0x9aa224c3c7084a 0x1ab402f848b0422 0xc6c224867b0d92 0x10841728561064a) (w 0xc6e0158a49078e 0x54c224c5430995 0x41407a85810b06 0x9b42a688fd013e)) (q (w 0x47413983390e86 0xa44015831b0642 0x10942108561051e 0x8142c0402b878e) (w 0x4840b4869a820b 0xac1e384250842 0x13040f885828057 0xdfc123836e82d3))) (q (q (w 0x100444341f18802 0x152c4a3426d86fe 0xc861fe802a8637 0x59a189c52d0625) (w 0x1c06b41678a96 0xfcc26c859688cb 0x11fe24189ac88cf 0x132e27a82511215)) (q (w 0x13b625784a71325 0x13e62a5840313f9 0xa4c53983cf06a1 0x543f045398a8e) (w 0x3a41a58347005e 0x198c25b454f81c6 0xbdc3f745638c02 0x185e4e0850a8afb))))) (q (q (q (q (w 0x195652480110d79 0x2662356c4b9112d 0xa844c846fd853a 0x1c4638a83f88e0b) (w 0x15e218dc4030635 0x82c21f8353073a 0x1c5e43c88708e2b 0x1f162af85a50f89)) (q (w 0x6ea3ecc2c10e69 0x8ec23547ef818e 0xca41a348058272 0x95a43cc0af10e3) (w 0xf3c3dd4887859e 0x37c3e388308f77 0x18140ca47c7814a 0x20c0ca48978bee))) (q (q (w 0xe8442f408384d2 0x15be2b781b090bf 0x109245cc4030639 0x15e2479c3fd078a) (w 0x19141dd43438686 0x241601880e48c8b 0x20e24a3c1e11335 0x8444e78447035a)) (q (w 0x7943ad8734888f 0x7761dc83a703ba 0xe9e11b85af0e6d 0x13a1dcc401009d) (w 0x11bc485473787fa 0x126429d85650ace 0x11be2d588c109d2 0xaa1b3c52706cd)))) (q (q (q (w 0x7942ba402b8b4e 0x1f020f2c60109ae 0x154c3ae899703ba 0x2a400241dd894e) (w 0x1f061d586ee8eb7 0x10721a2c7190689 0xb7a38cc2f1075e 0xb5404442df84a2)) (q (w 0xfbc1b442d58122 0x255e05881b29217 0xdba4ccc1251341 0x11b62a6846d05ba) (w 0x266e02c803701cd 0x1ed21ecc0a907b1 0x224a3dac54d04a2 0x1643c84893879e))) (q (q (w 0x26b60fb81ba8f23 0x26ce05881e30369 0x286a4ddca290375 0x24362a186ad121a) (w 0x23f2313c2e90c4d 0x9344f549fd87fa 0x28461e5835493d7 0x28a60ae815b0369)) (q (w 0xf92517c4c31461 0x1fa518c28d0522 0x1424520418d831a 0x28e600380c48a13) (w 0x1f82425c8731095 0x56c4574a3f8752 0x20aa0adc4ab0fa6 0x1bca23dc4a708f6)))))) (q (q (q (q (q (w 0xe642b444ab87e2 0x223a2b4c7a70a82 0x1f5c42647a7861e 0x153416f419b8336) (w 0x1f5e25d8a1a85bf 0x213643d88ed04ad 0x17020c6c2e10319 0x8b2170c05d00b2)) (q (w 0xd5415282750a8e 0x4c451d422d86a6 0x6ec2f683b684eb 0x16b4460488f837a) (w 0xb3c38086fa915f 0xe443a46fb85a6 0x66e2d9819a8e03 0x28f2284c54b0a11))) (q (q (w 0x142243ac5a90a96 0x62423948c18b52 0x153412684330926 0x10120c4c4fb09fe) (w 0x152c41244058806 0xc6425181a689f7 0x13bc20484fa834f 0xb7e24882de89f7)) (q (w 0x98a27fc8cf0b29 0xfcc17385910586 0xe4404a892e84c7 0xe462a587da8587) (w 0x92e032824b04f9 0x28e213ec5b71125 0x9c1cd45958016 0x45c383402786a2)))) (q (q (q (w 0x1fe642887f88e0f 0x20c2412c56510c5 0x39a114c5470452 0x1694436489385c2) (w 0x5ac0c5875290db 0x108a0b5c55f0b3a 0x16940b5411d823a 0xb84315416b8a8a)) (q (w 0x129c2e489ce8317 0x2d43ad45a58422 0x149438084ec8b93 0x6c405685770af2) (w 0x35a056c1e30902 0x100c1b787cd0676 0x4c0d944ed8a96 0x1e743adc0b50af3))) (q (q (w 0x233e058868a8f3b 0xef61e182870779 0x11321e1c3390ebd 0x16523afc54714e6) (w 0xcd41ab83510796 0x24be058893691db 0x12e450d80290d59 0x22d62a388b48053)) (q (w 0x6f245cc54b1171 0x24b249bc1bb076e 0x24b637e875d0536 0x28e637981830e3d) (w 0x1c92015c3ff0055 0xce439b47258702 0x1cde24e87a68673 0x1bea3d3c37f13d5))))) (q (q (q (q (w 0xf8426446fb8812 0x27ae2d98a428993 0x11b23bcc5b30ef1 0x12e4486446d84a2) (w 0x8ce119890a921b 0x6ca1a2c2110689 0x121c0ee490b8152 0x1adc24286e683bb)) (q (w 0x28f654486a29477 0x2906373847d0dc1 0x290e37584810dcd 0x2a123ebc2210fad) (w 0xb8a525c5ab0aca 0x121434842e38612 0x12343754a698d0e 0x1c2c4e14a6d8d6e))) (q (q (w 0xeec3ae4a7b83c2 0xa2c2a984d703ca 0x19d20f2c5f90c7e 0x292435f463f834a) (w 0x279617889e48d7f 0x1c6a53ec1c30375 0x124e2a684330926 0x1c6e2a58403009d)) (q (w 0x239253fc5b11155 0x4436048e58182 0x27fa542c6cb1492 0xaf438f49ff8582) (w 0x60c23542bf857e 0x9c41894a8782f6 0xcd41e288a684e3 0x2a3608b86809513)))) (q (q (q (w 0x247a547c4630e41 0x16b4414491f8392 0x2a464ce83a29053 0xd1c19383290c81) (w 0x11f441546418696 0x273c15087e09057 0x9a2549c2110696 0x19a42fe82e114ee)) (q (w 0x1f72272c4e50cce 0x217c3f445f98bf2 0x14cc13845fd894e 0x14ce00480d684e3) (w 0x13f627e851b0b45 0xebc20b829b0ae5 0x273c11883828a37 0x126441443838f06))) (q (q (w 0x3344cf4783834a 0x47242fc6410fbb 0xa44412411d87a6 0x143c0af8896904b) (w 0x1f841a4415f8a16 0x12e16d804a912f 0xb6e1e385610649 0x1572192c8cf0361)) (q (w 0xa743bb455d862e 0xce41dc8292853b 0xee600d85f88673 0x16722fcc37b11e5) (w 0x72a3bbc5490aca 0x1b0a479c55b03f2 0x180448f499f875a 0x1d1248fc1c90b1a))))))) (q (q (q (q (q (q (w 0x4435f47458b62 0x1be444e890e8d7f 0xefe1df87b28df3 0x1ece3678a490d85) (w 0x3244ec4071049 0x30e0618a778182 0x61254ac79d0fcd 0x3cc3914a97903a)) (q (w 0x7f2079c565080e 0x8fc30a80b51352 0xcac11e851b0c52 0xd9419683690a4e) (w 0x3440de81371236 0x18560ed881a86cb 0x184431581fd075e 0x2a405a85c90b82))) (q (q (w 0x6cc51981b09037 0xd941f583ef1036 0x246c0de81370272 0x15dc49088149037) (w 0x5ec51a4a338822 0x2a660de81bb14fa 0x187223bc4770b45 0x1df41a5801d087e)) (q (w 0x5ec3aa461d8366 0x1cd23aac1bb037a 0x23f24eec98d13ba 0x1cba54dc54b080e) (w 0x33404d472f879e 0xca41938015052e 0x1e24071841d01d2 0xeb405985bd0fc6)))) (q (q (q (w 0x78c4e14015822a 0x16f60d08a2e8137 0x10ae21483970855 0x1e263688a490d89) (w 0x12943f1c20b11ed 0x1cbe1c0872e91ef 0x1cd254ec4a50135 0x21bc07b4a9f8aae)) (q (w 0x14f41cc81d506b2 0x20c207bc10d0a5e 0x138438f41d58a8e 0x58c0da439987e6) (w 0x1a22270c1e11386 0x321d9c3ab0766 0x25fc1e0401f803e 0x195632a86c69063))) (q (q (w 0x208235fc6bf0d91 0xebc4e2429f853e 0x21be05a89da9043 0x264e0d880a91325) (w 0x3da1ffc3ff0eed 0xf7c46588c91276 0x129c3ac40f783e6 0x13ac12884708eb3)) (q (w 0x1dde063893689d7 0x170a15dc3eb0575 0x8e41b445c3894e 0x20b414040d581aa) (w 0x2a7a11cc27f08e2 0x4cc42c482d8f52 0x2600484649193 0x170c2d28341088d))))) (q (q (q (q (w 0x23121a0c489094e 0xcd4508444789ea 0x20e438a875888cb 0xe241e04489894e) (w 0x245c01043898836 0xf06068869c8043 0x136020804d0471 0x8e627a84090ea5)) (q (w 0xa4a2e1c7f50b81 0x29621f0c3cd07c2 0x214403e471594c6 0x23163f381ba8eb3) (w 0x2034342493b921e 0x271608880e900be 0x15d2447c5c9111d 0x9c2385c1e10e16))) (q (q (w 0x71e2978313038e 0x166414682d307cd 0x6c2138c82510c6 0xd0e25388390686) (w 0x143428882991381 0x2a2448b82828533 0x152c41243e78446 0x15140138354904b)) (q (w 0x160241cc5610792 0x1702224c5830892 0xd42431c52b065e 0xa3c52b49db94e6) (w 0x129c2568a54851f 0xa3e1e4828e9423 0x6a608d81a911dd 0x161a477c921144d)))) (q (q (q (w 0x6fc4f94a2783ae 0x17405a80e4837f 0x24fe297893e93e7 0x1e3a52ac90f0de5) (w 0x108a0eec1dd1322 0x26465448381122e 0x27bc1fb81fb03c9 0x25e438f87271402)) (q (w 0x28743bd41e58aa6 0x221a4bcc0b90a52 0x1bc3cf8089008a 0x253c0c540898096) (w 0xa44203884c8317 0xda44a689de8523 0x5e4287479f925a 0x204c4c9484d89b6))) (q (q (w 0x221e2a987a903b6 0x2a404b87a101dd 0x17042eb83f506be 0x221c2fd85ff0cd6) (w 0x1ea43cf825f109a 0x123416280590aa6 0x3be0888950812f 0x63a0b4c5b302d1)) (q (w 0x1a6a0c7c237090a 0x58c3e9425f9492 0xa74179826a86bf 0x1e7e1e080e28cd7) (w 0x822059c0b310bd 0xb1c38847d38dee 0x1bce2a985930de6 0x24ba426c7e701c9)))))) (q (q (q (q (q (w 0xa94228485f80be 0x27824a6c4bb0a46 0x14342aa81c302f2 0x1c7c39389c3132e) (w 0x97a0bcc55313de 0x9cc34d425f8022 0x9ec284822e92a3 0x100c276800712ea)) (q (w 0x101416c8305051a 0x101618d85a706fe 0x2092276c37f1091 0x10a4458891712ee) (w 0x151c4ed45098806 0x2112412c37b0666 0x4c46848458a96 0x21260de81b3026e))) (q (q (w 0x2006199837d1001 0x238c19b8595003d 0x29da1f3c8a707ce 0x1edc48b48a7917e) (w 0x256a112c37f044a 0x25dc35147b78b6e 0xdfc3da86a29163 0x22c414948e38666)) (q (w 0x10400648b191c6 0x934112809904f6 0x1c9429686a3107a 0x22c4186821f0e5e) (w 0x2262112c33306fe 0x2266127886790ce 0x1a12458c09901ad 0x238e35381b103c6)))) (q (q (q (w 0x14b444c88a70e5d 0xc3410f83330e4a 0x200c471472586fe 0x1c96392872f014a) (w 0xa4a18ec8b10639 0x22dc4398377004e 0xccc1bf852d0a6a 0x11ec37740278e4a)) (q (w 0x1654013831c8e5f 0x216c1ba431d87d2 0xdfc19c80d713fa 0xddc3e582929133) (w 0x1a9a3e5c24f06fe 0x1a94350872f1112 0x73c46b85850416 0xa4a07ac0f502a6))) (q (q (w 0x1edc07a839b040e 0xd4400687cb06da 0x14b429a854b116e 0x2294199837f1132) (w 0x3d618e8725044a 0xa4c1fe802711f9 0xdfc005809906ee 0x1bd2013c0f50e4a)) (q (w 0x58435086a508f6 0x6c44c681b314fa 0x1cbc398882a81eb 0x3d40eb86e30dda) (w 0x14d405280f90362 0x82c39287cb018e 0x152c199852d06a2 0xdfc4528225004e))))) (q (q (q (q (w 0xe6c171829281eb 0x108c14081030a2a 0x11c07a831712b6 0x93c3e5836d0082) (w 0x9c392833306fe 0xdfc45f800d0a6a 0x30444c80270182 0x9e3928333004e)) (q (w 0x14b419c864d06a5 0x1c94199802706aa 0x27c1cd40c186fe 0x30414983fd11fa) (w 0xd54296852f03e2 0xccc1bf8725004e 0x6c40ed8754804f 0x29e40d981270252))) (q (q (w 0x24c06386a10d4e 0xddc04c892b07a6 0xf441e783c50526 0xdfc3da86a3004e) (w 0x9c1e783c50526 0x1e3c372409f8666 0x30637386e90dba 0x7e13d8975003d)) (q (w 0x3d61998223119a 0x1a9200fc34f003d 0x1a84353882b094e 0xc4c1ab820b01ea) (w 0x3d400f80c10666 0x216c40084010f6a 0xccc1bf8293122e 0xf3c1e283d1073a)))) (q (q (q (w 0x197200fc09f004e 0x7c04f80d70082 0xa4c1bf824706ee 0x7e01383c5079e) (w 0x1b02013c93303c9 0x1c9a04fc6bb14ba 0x101c2cc40c1921e 0x25ca07ac54b0aca)) (q (w 0x7c53f89b511b6 0x6260c4882e8207 0xeac1a5829d0c39 0x1fcc30e41cf8aa6) (w 0x127422641e58efa 0xa0a0f8c2210976 0x6e2103c49d04aa 0xa4a0bfc17f0306))) (q (q (w 0x1f844e841838aca 0x7640ef89d48443 0x1114054829e83bf 0x11f43bd84430366) (w 0xb944934225885e 0x128c0d385210cf6 0x95615383e4834f 0x1a0214fc9ab0ced)) (q (w 0x24bc33e42e3925e 0x1e84171431d8d1a 0xf2418e829f00a6 0xc5c18c83070526) (w 0x9e402982e5054e 0xe7424e822304fe 0xcd44d088cc853f 0x297c3eb812507ca)))))))) (q (q (q (q (q (q (q (w 0xd740088a3104b2 0xb8e206829f0a8e 0x88c40189610525 0x4543a5431d915a) (w 0x24ac05286850673 0xd3e1ce849d0446 0xd3c46783390d15 0xe7424e822305c6)) (q (w 0xce61e8865485c7 0x297c1a7c1251365 0x1b643468a3104b2 0x9661718339053e) (w 0xa4c0a282d90e8d 0xc5c24e82231426 0x51632b83cf1512 0xce611185b70ab9))) (q (q (w 0xce421982490525 0x96454483cf028a 0x2a742264145853e 0x208c38685370db6) (w 0x7c19982230a8e 0xf941a789488493 0x19c4398249072e 0xc7436c892b093a)) (q (w 0xb8c0a2801f0d1a 0x24ac04c824884b3 0x3d404d86da8133 0x114425285130a2e) (w 0xe5c04c800d004a 0x1a3412c828304aa 0x24ac00f831d0db2 0x127411182e3028a)))) (q (q (q (w 0x7c432b83e4804b 0x233447f853f00ca 0x151c012859511da 0x296c06240258446) (w 0xd441a9853f066e 0x12741118547004a 0x19446e8292804b 0xcd400681f100cb)) (q (w 0xd443d288e50a7e 0x9424e82230a8e 0x34183824a8133 0x2332062c3370526) (w 0xf2c03280c514ee 0x1274012809907ba 0x19c10340658446 0x9404c83cb00ca))) (q (q (w 0x50423840258446 0x151c52f8a1b0a26 0x94137849d0446 0x2664d0893880cb) (w 0x1294092875d073a 0x19fc27088208283 0x106c4be8117014a 0x271c1f88933073a)) (q (w 0x5042268a0b0d3a 0xb941be849d0a8e 0x9403282230632 0x144c50c4141824a) (w 0x5162d6859f0fb6 0x106c08b83650cfd 0xb9437b814507d2 0x12742a3869d1456))))) (q (q (q (q (w 0xdf403282230632 0x1960a086a9004a 0x1a0a0a0c6f70b35 0x5163ae841d022e) (w 0x106c2088799034d 0x4cc0a0814512d6 0x146428985170296 0x1d34228853b094a)) (q (w 0xb9424e80651426 0x88c51582770632 0x19ea032c02506fa 0x5065468011022e) (w 0x12e450487950899 0x1a9c24e82230a8e 0x504172841d073a 0x941be831900ca))) (q (q (w 0x50619a829280cb 0x2c449c83cb0d19 0x76c4244145814a 0x6c40d9895902c2) (w 0x10dc0a280d114ce 0x1b1c32a86d90526 0xc3c183814100ca 0x196012838106fa)) (q (w 0x51601283810d3d 0x1d420d3c3e90fb5 0x1dac39089ff08c6 0x7ec1d783a10f32) (w 0x3441f884ab0eba 0xae40a08098840f 0x10dc4698751024a 0xdf424e850304b6)))) (q (q (q (w 0x155c4ee4099804a 0xe841d7855314f6 0x1e7449d41418eba 0x9261f988510822) (w 0x295438f83990131 0xe8453d81410492 0x1b3c3ae839d075e 0x12940a2802506fa)) (q (w 0x81a04cc4b90976 0x51404c84a50a06 0x1c8423186e68283 0x3444d387990ed6) (w 0x12e404c83f10282 0x299204cc145093a 0x3443cc876b151e 0x2384367414187e2))) (q (q (w 0x92605a8140840f 0x263443b4207840e 0x25405a81410d96 0x154c53d8a0b0a56) (w 0x941be81b3040e 0x10b450d814500ca 0x11440928547089a 0x19624e82230132)) (q (w 0x96012837d0d39 0x1a9c35181a706c9 0x6ba04ac4330a6e 0x51204cc12511de) (w 0x88c5158065012a 0x1aa204ac0250022 0x31204ac09500ca 0x172450140c5866a)))))) (q (q (q (q (q (w 0xe7404c86e70272 0x70c09989a31272 0x246c0de81af02f6 0x49400881b3014a) (w 0x1d3406280650d52 0x2540f88275093a 0x9601280d10a8e 0xd8a032c5ad10d5)) (q (w 0xfbc26a823d0f5e 0x2662d588c6812b 0x1082062c3dd10d1 0xba42854145922e) (w 0x2e44fc844e834f 0xc9c10688a283e3 0xd1c1a5801d0256 0x6e2103c0b90ef6))) (q (q (w 0x6ea09ac1fb026a 0x153a111c1b9006e 0x189a11ec34b052e 0x98c315424b85f6) (w 0x96605f88f484ab 0xd12131c9790881 0x15c41a54275936e 0x169c015814484ef)) (q (w 0x1cea015c37f0806 0xf5450f414587aa 0x7c015831b080a 0x13ec3a282928057) (w 0xc8418b86a90806 0x1aa214bc5b506fe 0xdfc19082970056 0x75c192402b8b6a)))) (q (q (q (w 0xa7e0eb898e852f 0xac34e801112a1 0x14f420f836e8057 0xb8e2bf85830a6a) (w 0xabc186824d1449 0x52413d430786fe 0xabc00f890704f7 0xc76262837f061a)) (q (w 0xac38183bf0d45 0xfa425f86a5098a 0xc341bf83d50842 0xc7411883070b6a) (w 0xdfc1908292860f 0x8bc13d430d8b6a 0xc341828247120e 0x382117c01f06fe))) (q (q (w 0x12844a5828100a6 0x44408f8009045e 0xc141bb826d018e 0x16d4183830d048e) (w 0xb8a070c37f003e 0x10041368313040a 0x3841bf85b5048e 0x1ef41028582845f)) (q (w 0x384117830d07aa 0x2544070c5b506fe 0x91e0d2825c845f 0x50c35f882b1509) (w 0x38416b88ab094a 0x196429e89030416 0xa3440b82dd048e 0xe041e885b50a8a))))) (q (q (q (q (w 0xd6c05289d7045e 0x205c16e82470702 0x50e2da822f07a2 0x47c0a184a107cd) (w 0xe041e885b505a2 0x2a244744143845e 0x245c2ec42478702 0x15141e885b5051e)) (q (w 0x1584082425d8702 0x9744ad89430816 0x16242da8143048e 0x15141e880e10056) (w 0xf04522402b845e 0x444200879e81c3 0x50e2da83d105a2 0x3844da887306e1))) (q (q (w 0x47c0a18421059e 0x2942da83d105a2 0xd5429e810481c3 0xf442a282d101c2) (w 0x4434e40e18b6a 0x15a070c0e106f6 0x38434d41058076 0x14d429e893481c3)) (q (w 0x75c02f8581134a 0xc2c16781b10cf2 0x50e20080b9084e 0x50c1ce80b31419) (w 0x16d42a182b90ad6 0x19e2059c0e104e6 0x2cc0888121149e 0x2a4a059c0e10172)))) (q (q (q (w 0x25e409484410fba 0x1a8433982110366 0x206411041218172 0x8444bc812904ea) (w 0xae405981208287 0xac34c80e10056 0x38601586988167 0xa4c33a863f1289)) (q (w 0xccc1bd83210a72 0x1d0c05183c28243 0x4944ab8624845f 0xa4c26281d313e2) (w 0x150c219854d045e 0x2cc01586750896 0x243433941d388f2 0x11e40d289450056))) (q (q (w 0xb6c149422f83a6 0x6944a2822f14a6 0x11e4059802b03a6 0x74c139809e83a7) (w 0x1b3204fc0e1090a 0x48400886bf01f6 0x16d4245848d013e 0x38423c80b30056)) (q (w 0x1cf414f8582813f 0x3862da83d5097e 0x1a64350821104c5 0x160c48084a501f7) (w 0x161c0eb802b0b6a 0xf1c1494121813e 0x38434d80b30242 0x17e413e829281c3))))))) (q (q (q (q (q (q (w 0x8142da837b0243 0x384008869d0206 0x275c15640e18166 0x235419080a50526) (w 0x16d44b9833306f6 0x74e008869d0166 0x158422484c701f5 0xe742c184a50526)) (q (w 0x2e42c381d70696 0x8be26286a0840b 0x384059802b040a 0xe742c184a50882) (w 0x161c0eb85b50696 0x27c05c83490a52 0x112426386a0840b 0xa4c1e385610b06))) (q (q (w 0x75c07080b30b6a 0x8bc2c140b38b0e 0x75c2da80b307aa 0x10dc07d40b38b0e) (w 0x3ec21f820481f7 0x27c015877b0166 0x50a015c1d30d36 0x8442c3877b0e2e)) (q (w 0x1ce204fc42f0e02 0x88c4c040b38a7a 0x7ec3b981b881f7 0x74e3cb85768287) (w 0x1df2102c40308dd 0x3342dd422f8756 0xc449b42478192 0x17ac12381bd134a)))) (q (q (q (w 0x23e212eca470bc2 0x1a52131c1fb14f6 0x59a136c3b3133e 0x1f9c3fc4167849a) (w 0x3a4071896500ba 0x9ee3b4868684eb 0x34a140c3e900f9 0x74c0d8428d8902)) (q (w 0xa3e153851e83a7 0x1024265853b115d 0x1264154829f8526 0x3d43ea86650f06) (w 0x210a154c4e90b5a 0x20e442d41c38386 0x93e12783331006 0x3a406480cd130d))) (q (q (w 0x6840b742ad81c6 0xb3e2d687d282df 0x202a168c1fb0c9d 0x7c34d42d7895a) (w 0x5162d8814485b7 0xa4a171c55f0e51 0x25a182c4070812 0x39204bc36100ba)) (q (w 0x18ac32082e10072 0x22cc44a8329041a 0x12344af83470696 0x8362ee81188073) (w 0x1eea183c54b1139 0x152411c430b8702 0xa462a582908473 0x14220d4c3150351))))) (q (q (q (q (w 0x804032430d86fe 0xa62a1802880cb 0x2182189c55f10e9 0x14b40e3431d803e) (w 0x2de05b8578838f 0x1e8a192c00b101d 0x34c01343358192 0xdfc48b8278804f)) (q (w 0x128c0348832866f 0x1e040d687608673 0xd1610883ab068a 0x5b413bc2770b0d) (w 0x9da0b6c0b90422 0x9de05c877b087e 0xda448d8237076d 0x18ac2f780d5037a))) (q (q (w 0x2a121a7c0d114d6 0x26021a8c35d14ba 0xd5e01d823713e6 0x39605a857901c9) (w 0x21c21adc0b707f5 0x16ec0718a9901fe 0xe7a1b0c7dd048e 0xd8e20e841b07e6)) (q (w 0xd9625d822708a1 0x2320d3c4d5034d 0x6f201fc091007e 0x14a4068877108c2) (w 0x65425689cc8123 0x16fc32386030776 0x4443436d8c02 0x24b404b866a86ef)))) (q (q (q (w 0xddc09540978aa6 0x154c3d4897b1416 0x29241ae896b03ba 0x25c14585e90b12) (w 0x140c22d825f0d4e 0x50c1fa8699058a 0x25e12f86a70aa6 0x1ea445083770e69)) (q (w 0x17c1b641dd8aa6 0x19ac2b9809b0aae 0xb140ee84ad0a36 0x26e51c85530f52) (w 0x25c04d8287069d 0x116c3538699058a 0x25e2818a4904be 0x26e0d880190255))) (q (q (w 0x178c2fb81db1416 0xb1648e88be83bb 0xb1443d83cb01e5 0x24ac35e40f39002) (w 0x12221a7c0a50172 0x1e1a1b6c1b1014a 0x4c624a84330262 0xdde1ce88a50da5)) (q (w 0x6e00e801b0365 0x129c4a385570c25 0xe664888a20872f 0x1f621d9c94f05c1) (w 0x164c2f8871f13ea 0xede2a9842f09be 0x121436b80250d5d 0xefe36a872b0902)))))) (q (q (q (q (q (w 0x1f141e1c54b1281 0xf2e1c38290878f 0x5bc0458123059d 0x69429181470292) (w 0x1cf42c182a7056a 0x19403f83c3097e 0x19627d854b0abe 0x1fe54d826f12d1)) (q (w 0x4943bd89570d11 0x148c18c807502de 0xf341e483cb0946 0xe440b481a10982) (w 0x1941498407115e 0x1d627d855f0786 0x13ec20380650525 0x694096814a80cb))) (q (q (w 0x22e03384a30722 0x95c422838706e1 0x1943fe813f0116 0xa3c2c1406589f6) (w 0xa4c25f83c30faa 0x22e27d84e901ea 0x17c435989bf0ec1 0x31c4b482310e46)) (q (w 0x1c0058a3d0376 0x7dc07a84d10116 0x5a41e6839d0ffa 0x1a6c35084070722) (w 0x101c1c881690792 0x22e1098456800f 0x13a442380f50525 0x13bc37d85208247)))) (q (q (q (w 0x29040128a3a825b 0x1ccc4f58028827f 0x66c24884b9149a 0x126409e82448053) (w 0x101c5408708828f 0x5a6460831314c6 0x160415781eb0399 0x15142af86590e12)) (q (w 0x151411c87148337 0x73654188d88343 0x127c25e819f0a45 0x100c38d88fa833f) (w 0xffc14941eb8a96 0x47c1eb4245888e 0x2640c1859c84df 0x1a4204cc54b0806))) (q (q (w 0xa4a0c1c6e70f42 0x69441487ad0612 0xa3e2748a4b0932 0x4861bd87bf0241) (w 0x245a157c94d0525 0xe042148425078a 0x2620aac30b02aa 0x100c1c885bd0406)) (q (w 0xb7420540998946 0x9f4214842b099e 0x9f60ae89f68407 0x4c193824b04d5) (w 0x6c0d9834b0692 0xd842f040bf817e 0xb042f8424b948e 0x237c43e836e856b))))) (q (q (q (q (w 0x152c2ce859f0a7a 0xb3e1c5838c8583 0x1dec11788f70695 0x257a16ec3ab0172) (w 0x69e44a81a70ae2 0x25b432089bd0531 0x160a14cc7dd034e 0x16ac27d84c11446)) (q (w 0x55c0e887428613 0x51418484f10526 0x51627c831b09f6 0x230414984970d09) (w 0x1a9c2d4855f0d42 0x112c04f8291002a 0xe1c351869f0d32 0xb9c234841682af))) (q (q (w 0x248405c820712be 0x285a0e8c3ab068a 0x784320829912aa 0x161c4d487dd034e) (w 0x7460e886d70172 0x6c29487010435 0xd2c1a38277095a 0xeac05c877d10e2)) (q (w 0x7460e886af0d4a 0x1a8a10dc01b0695 0x55e225815703a2 0x27c35383c70d41) (w 0x74634c86a3090a 0x49415c849f055d 0xd143bd82070d42 0x69449086a3090a)))) (q (q (q (w 0x7441d585ad0522 0x1a7c34c8157070e 0x1dec125858682af 0x92e07e834a83a3) (w 0x7443ce801b017e 0x1bac37380b9013e 0x159c396409f8056 0x1f2213bc59d0412)) (q (w 0x285c103405b80b6 0x1a8c09b8811034e 0x9dc0fb81b90d4a 0x75c0f081db138a) (w 0x16bc15585870172 0x112c201854b013e 0x51204fc69902ae 0x12f411541458786))) (q (q (w 0x21dc350800f093e 0x1a1409b816d04de 0x7dc3fa81b90d46 0xaac4d489c504ee) (w 0x1dec0eb81250d4e 0x16bc2a580b90b0e 0x514201839102b2 0x3e34c8157013e)) (q (w 0x27e00d875b0fc9 0x185a0a2c3e9100d 0x55e1d083af0ae2 0x1a72007c00f0d35) (w 0x3c13940d381a6 0xa740c5400f8d36 0xbec04a847f04d2 0x24840f2416d846e)))))))))) (q (q (q (q (q (w 0xb1c15a812a8317 0x196c3b685e1073e 0x32415682470b8e 0x3a4071879d005e) (w 0x161c3bd81610172 0x7961d5818a834f 0x1a12103ca9501c5 0x54348422b802a)) (q (w 0x2a1424086cc84df 0xc1c47542919492 0xa662d4855f1182 0x128414c82dd0d4d) (w 0x97214cc69f001e 0xa4a157c0b90436 0x23042a1830705c6 0x1c044c442b58b52))) (q (q (w 0x21c400d85290256 0xad4136834b068e 0x6c40d981d702c2 0x2e421b86a50902) (w 0x9be14c826f0532 0xaac0eb82b50db1 0x2e4137868d0362 0x1a416a426f8532)) (q (w 0x80403784c90526 0x46c10486f703fe 0x1a60f985a90346 0x1a433c8117034d) (w 0x96c35285a9060e 0x129c11740698e06 0x1a9405c86a10d4e 0x1f7c0d6822e80df)))) (q (q (q (w 0x1a8c034806e834f 0x8ac34f40698d3e 0x3c137806900df 0x1b2a069c0d300d3) (w 0x12041488a430f1a 0x34e03486a501a6 0x34c36a828d0d8d 0x1f42034c6a500d2)) (q (w 0x2e4138853d0eea 0xdfc1868111023e 0x1a742a584050806 0x3c03485af1492) (w 0x78446840698d36 0x34e0d881b31352 0x1fa100c1151251 0x16740cf81f70fde))) (q (q (w 0xa4c20385650722 0x128c0d288f10e6e 0x19203fc54b0b5a 0xa4c00380750a66) (w 0x1a9a003c5ad0e7a 0x140c12d800703ca 0x16b425181a511e2 0x1bc34f807f0172)) (q (w 0x1a72003c069001e 0x1e05c8007042e 0x1c13980990619 0x1a6c03485ad001e) (w 0x3e4e786a0800f 0x8419d804d0019 0x25dc12681670f9a 0xca4007402186fe))))) (q (q (q (q (w 0xbec3bf400f815e 0x88c0078065813e 0xf8a007c1f70372 0x2964171840707c2) (w 0x8e427b85430626 0x3bc3a740698b52 0x201c26883e91316 0x16a424685491122)) (q (w 0x116427b8069001e 0x1a94353848d000e 0xd14157400f8d32 0xaba037c3ab08b2) (w 0x1c22c806f0916 0xd0a037c00f0756 0x1ad4358876f034e 0x1d421b82ae80eb))) (q (q (w 0xaba03ac3ab08b2 0x1bc35a8075090e 0x1c22c800f0756 0x1be1088340801f) (w 0x1a9a007c00f0d3d 0x822034c00700d2 0xc040c881f7101a 0x4cc285850d0372)) (q (w 0x1294461847309a2 0x15241f0895d0a62 0x16a411c86a5049a 0x1a8203ac4f70456) (w 0x1a43538075090e 0x1c007849b0d4a 0x129c00d825c801f 0xeac05c822f0696)))) (q (q (q (w 0x1a9422c800f00d3 0x3e139869f000e 0xa7a034c0690d99 0x1d627485ad01ea) (w 0x105c2a883e9115d 0x1d43d983ab0ae6 0x1eb43c982e5094a 0x126434f88290a3a)) (q (w 0x3c0d285ad09d2 0x1ddc1c1400f800e 0x1f8400282e90bda 0xd2447a832912ce) (w 0x1d635b85a10dc2 0x7405f824b0f39 0x1f7403a843703a2 0x6cc37586b714da))) (w 0xeb 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,216055242866692),(3,17114644692),(4,1237125),(7,140202766663765),(8,16980287575),(10,6510256157),(13,565253),(15,123709488275657),(16,9408884439714115543241),(18,132506520821961),(19,4686036006805437218903),(20,9445872508951670333652),(21,2072801),(28,34155954861285006193008660),(31,7674638256168252833927),(33,6494006103054195196039),(36,1139534415213011092),(37,126457260597391),(38,574474001738252496559116836999),(39,9076798002144061571207),(42,17593662578695),(43,4169432575156477370375),(45,4169432575156343152645),(50,279805884713378602821139709958),(52,72543444946347333195055189),(55,563012082606973001),(58,41875671934265670480366097090571051028),(60,1216014784571498502),(62,8523595835),(65,6166110035219489100183403535630369),(68,569512871704852527901645709457),(69,247613700224278273177409437702),(71,4868332964281059952614886513688712),(72,6913024087),(74,4169432591650964299855),(75,109959686529111),(77,1315106070800465957),(78,4685981960860659458085),(79,508963939007668229),(81,1466523),(83,1144046260170244201),(85,9335043411426850447508),(86,563012082741248029),(89,9335183023565054386324),(91,5704327173),(93,6778232837),(96,38388006954228345953943596),(97,117108525670534),(98,64382863906313925882445969),(105,563004932089872388),(106,51682885574663),(112,16980517089),(114,180229),(121,77077101647232625978974365),(123,633901773527669419250688434324),(125,3763415039505030332420),(126,6241394717),(129,9335137992516717682876),(130,4169432575154396995591),(131,66498963579883003948712076),(142,68010268680586249578455185),(144,9445818456958974992544),(145,77380661380308377271910601),(150,633902378027490730761478856880),(152,127008962683013),(154,8523210759),(159,9298244507117942702185),(160,69825498636292),(161,8523825199),(162,1148557009710727263),(163,1108018014988288175),(167,220455974060076),(170,9445881507353623863456),(171,20771479603947184743181294286099922988),(173,572019281996062765),(175,34156213156227835891138576),(178,4169459613796068098093),(180,9445881522747860508885),(181,77078356160951921304895701),(182,2535603291982036226585181542867017),(183,8892393596405767504012),(188,4686036006805437251688),(190,385039),(191,909359),(193,138553901416550),(195,3285287),(196,76775645023141755612676297),(197,4612190472168893120532),(198,16040190086),(199,69825901289545),(205,42540468506038256780652751626455130322),(207,1153054011127627949),(208,9445881522747994726613),(212,1085480220675416200),(223,4169432579004298551318),(225,69826370838587),(226,53881573187643),(227,633902378175055679450502586568),(230,77380587593332633128894628),(231,314474553042857115394958000148),(232,4575242936976849141764),(233,73752444949314399923814460),(234,8449599695888791928980),(238,1769983379744604204),(239,274744867983384580),(244,12685000861),(245,631418941572179510276503748808),(246,77380587606848379209236637),(248,9003074085041039229013),(250,9335052421375286550675),(256,62128917159965),(257,2854841154172281938007876078684444402661327008),(258,1148550411634614487),(259,26642481172),(262,1824010627858006032),(263,31435797993689342836023328),(266,30528771529027799841030148),(269,50583239294981),(272,30528513243084474560856068),(273,507911),(274,463926291788496902),(276,8449599695888791535749),(278,544758907139085357161963921540),(281,436896997912944662),(286,3394583760066339667988),(287,31133160660864922755940356),(290,9445881510652964077758),(291,26105536516),(292,69825498636309),(293,382843353936666644),(295,76472749417889753648931015),(298,8032148676692114832385104281149508),(300,6778691589),(302,56081804599300),(303,2072663),(305,222109872660543),(310,1135023664799686749),(313,1753173),(314,4685909884020403183636),(315,77380661402821425928568992),(317,1026930676673093660),(318,508963937866719277),(320,14966317115),(325,224306412503116),(327,1153061708514517217),(331,117660429025366),(334,68727664648261),(340,140203907670231),(341,8389304349),(342,324276766699028484),(344,1026930679424852100),(347,138554573168781),(349,53332421566486),(351,69827377635407),(352,633902377621617325143594959038),(353,28715161434176124608938005),(354,7969952819826344042629),(359,6577430619),(360,69827176570927),(363,38388006967746843095203917),(365,123709488177236),(367,1085494519158989007),(368,218257957208073),(382,3837359656632313847816),(386,140202699579596),(398,626470506219336878835113705648),(400,9445872500154771898583),(402,544759510679549847462585925767),(406,6308945939),(408,14351972260597132320786),(410,262163),(411,70125999554384591188443332),(412,1085478024404041873),(414,8388845588),(423,8449617710286495285269),(424,16979378263),(425,990910679573102740),(427,26296830121033811072565266),(429,468421095390232581),(431,4685981958108189401125),(433,15053115174631689027616),(434,8892375604549931081892),(435,67625804152854),(438,65289853135177458511552572),(443,67707778957748157150920797),(452,2515258979331053215718157349814300),(455,29017651143494064922656795),(459,4649142518657413799982),(460,1393962651480676413090071849113428936662442028),(465,15053052124237509427229),(467,9408852844689547255881),(473,1787985682753986569),(475,2576175536109455283082613892792364),(476,27203930345656096844718101),(478,12839492374438441811996),(479,1035951073892573280),(480,1753111),(492,26642391046),(536,213861857525859),(549,131956832010345),(554,567041827846159126976353247292),(555,3689546993467687747588),(557,16107765865),(562,9002997515050206601364),(563,572019281593229374),(564,3837386691975651647561),(566,70126220951342823417462991),(570,5132068672287477158941551637012628),(571,631423777755140872551546732710),(585,1040457422434017446),(600,4612154448320548937801),(601,33853944789819433645621292),(602,1639378441399312433),(613,9408884439714182652111),(614,1135039063399170237),(619,37783101318059662709833774),(624,69827377340436),(626,20937612838342158098752098853233999890),(629,8892375605649576943782),(630,70126220946838673564442760),(637,1148557009375387855),(638,5172623587974540044265836049186988),(639,110621398517234025747955790),(653,563017030140936269),(664,1153060608063275196),(682,68726725271643),(683,8389492795),(689,37480722248663321169739820),(692,628949711360505988119847649435),(694,4612176966318350286885),(695,68727731888148),(702,4169459613798752854093),(707,696380),(719,1153061708313116862),(722,37783101295547712356818964),(734,9445818460806594502829),(735,213858904293420),(736,218254266122244),(737,218257218912260),(738,222652312633348),(739,224851335888900),(740,26373955590),(742,9445872502353861918877),(743,3285261),(744,3318029),(745,3318031),(747,3318043),(750,3318049),(751,3350817),(753,3219749),(754,3252517),(756,3350821),(759,3252519),(760,495453140528439366),(762,3350823),(763,216057927548972),(765,217707194990636),(766,15053106176229601189969),(767,222105241501740),(768,224854020571180),(772,3285297),(777,567488191557648428),(778,8389361723),(781,3252549),(784,3252551),(785,3318087),(786,1080973872201539612),(788,222657145061452),(789,217709342736460),(790,14942268070955837972498),(791,14647120165776485146642),(792,14757823148216879308818),(794,218259904036963),(795,15052948535398095282194),(796,224307217989731),(797,216060880781411),(798,3187055),(802,122407281429727605179383836),(805,3318111),(807,572024230469156911),(808,3219821),(809,3252585),(810,139103255052384),(815,3285357),(823,1144039663100477545),(824,13422633061),(825,15302459497),(826,131956697792617),(841,1144040762612105321),(854,1139543212379906212),(888,5704515606),(889,38388006891177951707627582),(890,4575067281746162974748),(891,17114325164),(892,38387564160312983222321196),(894,468425493705203782),(895,572025879736934462),(896,57181517660167),(897,131956832239721),(898,32946770778245046251143196),(899,53331213074449),(901,8389607469),(903,69827377725500),(904,3542202753600629358668),(905,1148557009576755388),(908,563003284903239712),(910,8523368657784919367830),(911,69827377872990),(913,968384434159108228),(922,3320765255823988736044),(924,9335025395928627650708),(927,7969952819276588228755),(928,69825498669118),(932,7969952819276588228756),(935,508960090515644448),(937,9445881522749001547998),(938,3800290512153287475204),(939,4685981960860726591535),(940,1783495277937262651),(942,69827377856604),(943,71335183677961896652873934),(944,454914145604149268),(945,1368126),(946,1564710),(947,508960090381426720),(949,69825498636358),(950,62128917299217),(952,5839142982),(956,1139544862318362798),(957,696356),(962,71333560125763489279221905),(964,139652339761278),(965,53332622934045),(967,572025879736918108),(968,4899209223),(973,9408924968811891458255),(974,262149),(976,1024029),(979,8892371098751414640836),(980,68727664943149),(981,9002984003701568995476),(984,4058752127208035762198),(986,8523409190731657134287),(988,508966138500735024),(992,9372080965826292457557),(993,463922444504735766),(995,4949452701895914736444149948751893),(999,8892371099301170454694),(1005,1148553161084747948),(1006,4899110919),(1009,1062977070776754213),(1010,4169432588350818648072),(1011,26642407428),(1012,1837530776884428881),(1013,69826371133531),(1014,123315119582654135588864081),(1016,37480722248671019093557292),(1018,507923),(1019,53332421550148),(1021,572010485097603104),(1023,38085258954455229361668140),(1024,1148536116775346377),(1025,1139528917520589001),(1026,495453140528209927),(1027,1148557009710989502),(1028,7932996253789706584092),(1029,4685981960860727042128),(1030,10805813264),(1033,572025879736918076),(1034,567488191758975020),(1037,4649142513159587422230),(1038,401455),(1039,1040453574143418569),(1041,9076798001594171465878),(1042,69219305198682468769243342),(1043,3837386691975785865248),(1046,309521886228293913815982637102),(1048,2515258979633616757054436358225948),(1050,572024229395554336),(1051,549499084701581349),(1053,468427692459982865),(1054,1040449725718405270),(1055,314470623664994976676645617668),(1056,572024229395554366),(1061,4949472509238775234879742398357636),(1062,218254400356356),(1063,1824027674583752780),(1064,1783495277937418316),(1065,7423673909982550660257605573017646),(1066,4612194982366664065072),(1067,16174760113),(1068,70126220933327874010955926),(1069,981902929958609095),(1070,3984965149814424215629),(1071,4899184657),(1073,14647264287562099900420),(1074,633902378470248625024578281678),(1075,4990007617582904262690735348285575),(1078,1148557009375371469),(1079,405366852517273606),(1081,85772041625732),(1083,3800290513254275497988),(1084,6174711827),(1087,73752777004220180550238404),(1088,119859250946199),(1089,508960090515800137),(1090,53332622778385),(1091,572025879736573958),(1092,572025879736934494),(1093,9335061429123893952540),(1094,9445872513900143747292),(1095,56076569583622),(1097,1787969186388164626),(1098,508963389319012425),(1099,25692551701197325070286852),(1101,140204712829085),(1103,224855966539780),(1106,1031445275377049801),(1107,66498890031621679220957318),(1108,508963937397014545),(1113,52232909922324),(1114,75566940564456010818404530),(1116,1148541614467752086),(1117,2147721238),(1118,6509797398),(1120,1148557008570081487),(1121,8781695141208057897161),(1122,26642726916),(1124,70126220933327874010824743),(1125,1153060609606721693),(1127,117658213859349),(1128,3689610048812018343940),(1129,574468863618817452035002777672),(1139,10805313564),(1145,69823015378970),(1146,6778159109),(1154,21441953300487),(1156,1080990364875956252),(1157,294931),(1161,4169428084752600719433),(1162,1315106070867517444),(1163,123709689569481),(1164,131956831232073),(1165,712766),(1166,121510330744989),(1167,4575346525265165926444),(1168,8389361709),(1169,5839142919),(1170,121504558719036),(1172,508960089374457885),(1173,1031442526463664276),(1174,4686036001855420047430),(1176,9003056070092773425261),(1182,4169459615997977272337),(1183,1130524467044843668),(1186,9335137996365679403184),(1187,8389435437),(1189,14228357141),(1191,56630687899667),(1193,4094124070),(1201,4649011904371877331020),(1207,53332421533776),(1208,508963937866604583),(1211,1040455223679312073),(1215,53332622811168),(1216,3763342978061292322820),(1217,110621398472192531379150926),(1218,2140029502323630850052),(1219,2656412220204165152772),(1221,4169459613798484222000),(1222,8523669551),(1223,14228357180),(1224,69219305207690767401296032),(1225,54979608281094),(1226,4686035995808643006525),(1227,4686022496006420889679),(1228,1351829),(1229,40134791921671),(1230,1783478785128718412),(1234,5704433672),(1236,8389091348),(1238,1564694),(1239,67076786675731),(1240,1787996129121304658),(1244,468429893160902701),(1245,69273326551062),(1248,34156250045217882449068076),(1249,69827377856572),(1250,88515585212436),(1252,8154032899861215109193),(1253,34156176249234388490338350),(1257,463902650543734805),(1260,27204004159657834113449988),(1265,508967238012370989),(1266,436895898267099168),(1267,1476468743),(1268,5838544903),(1269,1139543212245459132),(1270,3763397025106856566790),(1271,4612235519711716900941),(1273,4899127301),(1277,508963938873499696),(1279,69827377619015),(1280,8523726907),(1282,508966138500735047),(1283,1139533863711408156),(1287,10469777441),(1288,6571810230749138825169523169632326),(1290,9335097462319832662180),(1296,29017724957491957525372972),(1299,1548373),(1300,3288702996),(1302,567501385898491926),(1303,77380144830927622167199917),(1305,311998673333221241816304959521),(1306,4575067281746162917404),(1307,4575076290594685100060),(1309,1135033563357347945),(1311,29319882602904070756810756),(1313,1135039062928752745),(1315,160535409238020),(1316,712789),(1320,1026906483994714140),(1321,126459139653737),(1326,16980435031),(1328,508963937866588197),(1329,139103053717710),(1330,572013234078015492),(1331,6845816852),(1332,1035937875927834652),(1333,69825095983126),(1334,1135039060915486825),(1335,27447697414),(1336,6308945927),(1337,1031444175731146949),(1338,4169459613797410512944),(1341,8523849773),(1346,139103657705574),(1347,468430990793498671),(1349,9003056068993060839629),(1352,1010278759882413210262051225629),(1355,495430047025643534),(1356,558479891381846038)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2426874,get4 s2426874 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2426874 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d2010c49b0041 0x169435040758172 0x125405c86990d4a 0x100c015807508f2) (w 0x11642a485af051e 0x1c00782730042 0x8c41ad825c80ff 0x31c352885900de)) (q (w 0x7dc0dc81bb0266 0x1a640eb89c504ee 0x1d415580b90b0e 0x16bc14784030056) (w 0x9cc01084590a92 0x116c03f8007001e 0x16bc139828f0042 0x1d3a003c007001e))) (q (q (w 0x1a6a007c719133a 0x1f8c1a54007800e 0x9f440a40218366 0x1d63dc830280df) (w 0x143403fc2f7096d 0x2be42685fa8133 0xb041b980c71359 0x2fe00383330a96)) (q (w 0x200c182824f06dd 0x3be1be83330a96 0x1e84452891d1211 0xa4a07aca430e06) (w 0x21b427d816b0792 0x16a443241678a96 0x6c44d4815682d7 0x66437b84fc8323)))) (q (q (q (w 0x5ac3534199833a 0x2034047867882d7 0x1a7c17d826900be 0x95c02282310896) (w 0x1e8434240458096 0x17e02f82fc8097 0x264a022c0450095 0x1bc09c81af14c2)) (q (w 0x5ec17d86a3072e 0x23a0cec44b037a 0x1a7a020c0470082 0x31c0dd8589033a) (w 0x6640b5804506f2 0x1a642a580070666 0x2840d540458d4a 0x7fc16c854106f2))) (q (q (w 0x16a44038753086a 0x152c2af88c10a8a 0x1c02286a70666 0x28a40c88766808b) (w 0x9a428880dd01b6 0xde430c82311422 0xcfc2a580c7048e 0x27c17d80070666)) (q (w 0x11c0ce81ba808f 0x1a7c22585890d46 0x11634c86a5008a 0x1141bd85af017d) (w 0x1cfc1494045800e 0x20041be80f301ae 0x22f43424047800e 0xdf40278047018e))))) (q (q (q (q (w 0x1c2a588230666 0xdb41bb408f808a 0x1b6434681e3015a 0x11c04783bf0daa) (w 0xdf4027882301de 0x7c35283330a96 0x192022c045000e 0x11e3fa81b90446)) (q (w 0x27b2027c5a90341 0x1bdc0dc822302b2 0x13440bf85a303ee 0x114a047c5570a16) (w 0x125453981d51332 0x1814041874e8143 0x1ffc2fb82c7140a 0x21542ab850b02fe))) (q (q (w 0x282041c2fb094e 0x2b624a875f0566 0x6f40fb813308ed 0x9441bc80c70376) (w 0x1c199854b09ea 0x1c02786a6817f 0x1c1c0ca40d7808a 0x7744c98605019a)) (q (w 0x1344287817500de 0x23c2d184af094e 0x11c0fb82fb0b12 0x247405086a0811f) (w 0x14ec2978045000e 0x2b434740db8aca 0x1ea4149808301b6 0x14bc29d85510aca)))) (q (q (q (w 0x1c2a58589011e 0x1e840228459017e 0x1c40f869901ae 0x23e34f86a5008a) (w 0x15941cd80a31169 0x151c199854b0142 0x1892050c433000e 0x29b405087a1123a)) (q (w 0x11e421984cb009e 0x11440f808f0cea 0xa94210408f800e 0x91429783cf10fe) (w 0x6ec0fb85af0b3a 0xccc1bd87b50a96 0x23c45c80c7008a 0xe2420e4045800e))) (q (q (w 0x1c8c39f885a811f 0x20041be82c501e6 0x19e440680888143 0x17e11881a500be) (w 0x1cc0b789990219 0xa4c44083dd0986 0x16742cf856509de 0xde406381bb03ee)) (q (w 0xccc0f7869900be 0x1f6c0a985ad000e 0x1a9a02fc0450a96 0x1c0b3805f0096) (w 0x26b42ce404b808a 0xdbc063885b0aca 0xdf44118a2f00bf 0x1f6c34f804b0946)))))) (q (q (q (q (q (w 0xccc2a581a50b5a 0x112025c007008a 0x12e02580738552 0x1e12044c7e70379) (w 0xc7c3d08a6903d2 0x67c28e836509de 0x11e452984bd025e 0x6940038167027e)) (q (w 0x152c3ed81510b5a 0x16f402f40ad808a 0x1f6c056837d1046 0x11e4199854b0b5a) (w 0x1cc0258045000e 0x127c004884a8097 0xf4c2b38857025a 0x71c277879b0b32))) (q (q (w 0x22e400f833303d6 0x8142d5854b06f6 0x2600380450096 0x66a022c1bf0c25) (w 0x16a40278169086a 0xccc2a5886d07b6 0x101c14980070d4e 0x752025c0090812)) (q (w 0x1d3c352404f94e6 0x20c45a86a080bf 0x55c05185670d46 0x26a4085832503c2) (w 0x1ec05281e90362 0x18c0218051020e 0xbec00385890016 0x155c43b400b8346)))) (q (q (q (w 0x129c4a3808302e2 0x41c35081e90126 0x24742c4804f018a 0x116c352809f0222) (w 0x17c33c807104b6 0xfa400388850096 0x2420484070526 0x2c12986a28087)) (q (w 0x26a402081e102ae 0x10c05280c30362 0xbec0d18071082e 0x44422d86a50cf2) (w 0xccc2a5891d00be 0x96c20484070526 0x1c20188850096 0x1e84342800907d2))) (q (q (w 0x24201869f0096 0x6340a485208017 0x1a7a01fc03f011a 0x6a2020c0090806) (w 0x6944068071007e 0x1a1433c83150b5a 0x2c02087a1110a 0x1024203829307d2)) (q (w 0x4fa005c04b0012 0x102400386b70246 0xfe2d6800b0012 0xa9c11688a710e5) (w 0x9fc13c804d00ce 0xdf4199824d107a 0x2c34c4041843e 0x1ea44e085f08087))))) (q (q (q (q (w 0x15bc4d488090d1e 0x1a9435387a10742 0xa0c11880a10946 0x3a4063805306ea) (w 0x22941a980a501c6 0x106420d839d05ca 0xa541f483330a96 0x87c401837d0016)) (q (w 0x102420382930086 0x2022025c0070012 0x1e8413c80a114a2 0x3d401f830f004a) (w 0x87c02584790082 0x1c021837d1006 0x2420484070526 0xc44433403f8016))) (q (q (w 0xf740508749114e 0x1a1433c837d043e 0x152c08a81170d32 0xfc20484070526) (w 0x1a7c004800b000e 0x242a004c0090806 0x8842f282e1122a 0x16405b83f310a2)) (q (w 0xb9c13088968017 0x28d40d8403f8836 0x2435440418366 0x279400581b08087) (w 0x10c01f80b901d2 0x2794074805d00b2 0x171a005c69b0172 0xfe35c83630192)))) (q (q (q (w 0xfcc01f840f0479 0xfe37880b90d72 0x81c15682ed0c55 0xbc01f897f0836) (w 0x2e437880e9016e 0x2c35586b90ff6 0x5fc2cb400b8012 0x8440e8403f83f6)) (q (w 0x2a6406e826b0426 0x161c05c84150756 0x1d84045404b8ef6 0x12c026c8790696) (w 0x161c3bd87dd02c2 0x1a6405c80f90016 0x14626980468097 0x14202fca0103f2))) (q (q (w 0x20740af40518b1e 0x14602f80510a1e 0x2a025c04b0d35 0x132005c04b141e) (w 0x19bc3ee86ad0f82 0x2e435c8693014e 0x161c3bd8161024a 0x1f40a186f48097)) (q (w 0xd2420883ab0a4e 0x2e400d879d0696 0x18e2c3877b02c2 0x19d422c843704b9) (w 0x91c54c40678896 0x291c24285e1039e 0x1dec0b080b904ba 0x19c403385030b0e))))))) (q (q (q (q (q (q (w 0x2407c804b00c6 0x49450a404b8016 0xd2c0d98a6d0416 0x10cc1d680bd0556) (w 0x11e422586750c4a 0x8425c8a3a80c7 0x29a41d680bd0556 0x9ea010c47914a6)) (q (w 0x9b410d4067802a 0x19c21b86ad04ba 0x11644a5877b024a 0x2c02580630042) (w 0x70c37a400b8d36 0x6c451b81b28043 0x13cc54582928097 0x18e291851d0a76))) (q (q (w 0x10cc24884b903e1 0x223425c806280cf 0x1c60c9850e80c7 0x1ce11a823b10dd) (w 0x3606182290019 0x872031c56100c5 0x2d40d9401d803a 0x209200ec21d003a)) (q (w 0x2a5a03dc3fd0802 0x20e0fd817d12e2 0x22e0ed81e10bf5 0xc72046c03b04d1) (w 0x16c4190894510b6 0x76c26b409386fe 0x213c3f482d68143 0x28c2b440a787da)))) (q (q (q (w 0x1044449899c815b 0x29bc119828a816f 0x2f606881b101aa 0x78405fc0d11459) (w 0x3164d788768187 0x941c081550405 0x15206bc5b7062e 0x131c03b4055822e)) (q (w 0x24fc23a4077898a 0x8e08781310046 0x32c44f85c11521 0x1062065c929019e) (w 0x2840d840cf9062 0xb5c1f683f3105a 0x154c4c682fb0906 0x186c50840a19112))) (q (q (w 0xfb442880731016 0x222417d848305ae 0xaec11f40738142 0xcb4068876b01ca) (w 0x18c44640a187e2 0x13c0fa800c80c7 0x11cc128825306d6 0x153424a8433027a)) (q (w 0x1a141ef85cd0d46 0x3dc347400d8d4e 0x2c4006804f8dc2 0x96c1c280a504b6) (w 0x1ce4342400d8362 0x1d9a077c33301b7 0x1bac53687e501be 0xd54105839d01de))))) (q (q (q (q (w 0x29412d83330f56 0x2cc46540ef8a8e 0x2ce05288cf0d9e 0x3bc1aa888b0db1) (w 0x96c058804f0a8e 0x340598333014a 0x1f1c3a7400d8362 0x1ba441d82fb00a2)) (q (w 0xd6410589190dca 0x1da027c333014a 0x28c08681090236 0x10cc227857b0a82) (w 0x8a4027854d092a 0x29434281f307be 0x2c419985b90a8a 0x22a402840778d3e))) (q (q (w 0x1f1c1ac874f0416 0x1b4c34782fb07be 0x1dc36f86e30cea 0x1514052825b0162) (w 0x4940d883330b72 0x24c2028c69d035e 0x1a5c0c189c3092a 0x1de2b581af024a)) (q (w 0x6c43748925009d 0xadc266810c809f 0x114c227834d044e 0x153424a8433015a) (w 0x1b52051c5470666 0x151c03b80a3009e 0x6c405281af024a 0x1e8412d83850ad6)))) (q (q (q (w 0x2b60fd88d08147 0x1b4c02f804714f6 0x2ce36f86e30cea 0x6bc00c825b0146) (w 0x10cc23640a38362 0xccc02780ef892a 0x1644c9404f8a8e 0x1b4424687e514f6)) (q (w 0x1154105804f0d9a 0x6c405281af024a 0x1b5419980ee809f 0x1194539804f0d8e) (w 0x2942a3845500ee 0x49405187a10362 0x2cc028800d035e 0x6c400c8051001a))) (q (q (w 0x1b62006c25b035e 0xd5437586ef1392 0x248c1b3832303a6 0x6f40bd89810076) (w 0xd44068891b070a 0x10dc2a3800d06ba 0x2940d7801904b6 0x1b4a027c1b10152)) (q (w 0x6400686e30282 0x3602781b1035e 0xb842e0808d0379 0x11c0fd85fb0fce) (w 0x1aa4028c05f05f6 0x2a40d780190d4a 0x1de12d86750362 0x8c1ac82b1021d)))))) (q (q (q (q (q (w 0x10fc31782548047 0x154c1d783a10ada 0x2360d7870f1386 0x13c0d7812700ed) (w 0xccc0114077801a 0x19540f9802387be 0x204c47386d90a8a 0x1b5c36d86d50d1a)) (q (w 0x2c4027800d00ee 0x360d880a504b6 0x11c04f805f0159 0x45413a404f8d4a) (w 0x58422d804e80ef 0x142027c25b0366 0x2a405a82fb04fa 0x13c352848d00a3))) (q (q (w 0x27e1248a66809f 0x13e34f804f0d51 0x17b40a6813b12a5 0x324305800503ce) (w 0x28e0b08a99048e 0x22c044c9ed0111 0x2b62a981db0286 0x23d40b080770146)) (q (w 0x1a92059c7dd0366 0x13c24580b300a2 0x5fc0ba898a81df 0x1bb417d804700de) (w 0x1be027848b01de 0x1c42044c0890bf5 0xe4c4fd87570952 0x224168803f103a)))) (q (q (q (w 0x3be0b080a303b2 0x6cc47a8161015a 0x2b62458a670fba 0x8e2a280230ca9) (w 0x1e440de81050231 0x53c04487e70bb6 0x154c0ed81430116 0x239c01186d914f6)) (q (w 0x29405a80b10d1a 0x1b5c36d86d5015a 0x13c21b848b00de 0x20a011c1d704b6) (w 0x265c314404f82fe 0x129c2ff83af0742 0x1be2a981db0f1e 0x502006c0230019))) (q (q (w 0x6c435d86c50032 0x12a011c587035e 0x1440348015009e 0x1aec24682fb008e) (w 0x96c005809f0d9a 0x96c00580230f12 0x21da006c69f001a 0xbec02f84d313c6)) (q (w 0x6bc00c8485131a 0x1752011c1b10152 0xfb40dd80ed0fce 0x156c03e81f90396) (w 0x2a405881af0032 0x8c35240518362 0x57c42f86f48047 0xbec02f84d304fa))))) (q (q (q (q (w 0x17e242898d00e6 0x1a92034c0b100ed 0x8e011833f00be 0x63c011800b0d39) (w 0x272011c6a904b6 0x64054887702c6 0x218a00cc1af0362 0x1cd447a842f0ab2)) (q (w 0xba4179850d0ac6 0x10442f815f032a 0x16fc30185fb100a 0x134c5008485131a) (w 0x22a401c801c80bf 0x4644f784a70ae2 0x1e842a9888902f2 0x186c00c820700be))) (q (q (w 0x28042ff85dd0bf6 0xf64242898d09a6 0x1214402898d0bf6 0x59200ec4d31402) (w 0x6400e803982ba 0x1b6c269898d1402 0x3424280230dae 0x8e0538888801b)) (q (w 0x10c4295896f0661 0x9a202fc12b0bc2 0x2c4125407380b2 0x15240a2874e80ef) (w 0x11c0fb8009150a 0x226c3454083891a 0x240088083022a 0x1941ab80728107)))) (q (q (q (w 0x34405481bd037e 0x20c367804714ce 0x19617d848d0012 0x22f4074805d0195) (w 0x194003405d8162 0x2dc34e4065801a 0x1d9c1e080e30152 0x2403287190e9e)) (q (w 0x24840224073801a 0xbec246804701a2 0x30c05e40458c2a 0x104444183a1075e) (w 0x1624039869d008a 0x116032800d0012 0x3544cd83671465 0x2a40bd898106ae))) (q (q (w 0x34448d81bd016a 0x114352404794ce 0x19654286e6808b 0x1ce34a80110d15) (w 0x2444d82970e25 0xe7400486cf0a8a 0x1bf404740838ece 0x121411b809500ba)) (q (w 0xcfc041876705f6 0x176022800d000e 0x1a9a041c89b0d9d 0x45403980830022) (w 0x34004800700ba 0x1b3400886ea80bb 0x34004800700ba 0x17ec30988c480bb)))))))) (q (q (q (q (q (q (q (w 0xd9a04ac6151242 0xecc0b6800f01ba 0xbec489826907d6 0x1a743528237090a) (w 0x114006800900ba 0x3443c8888e801f 0x24363804594ce 0xbcc195896280bb)) (q (w 0x9a43b8836905d2 0x37c0de817b06ae 0x299c068891b0152 0x162402e809d891a) (w 0x3400486c70dae 0x1ea41cc405d801e 0x1f0c1b388950656 0x34448d80910ee2))) (q (q (w 0x1b64053c237091a 0x1b5c00486c70caa 0x36007800d00ba 0x3e006802b0d4d) (w 0x22202ec02b0d9d 0x1e443ce8143110e 0x2b635485530f52 0x177400d805b0231)) (q (w 0x26a43ee85ff0112 0x50c53d87a1091a 0x15c106405b8aa6 0x6ec4c082630076) (w 0x2d405480d9037a 0x12342a9814300b6 0x2b420686a90f42 0x1f740f0808880af)))) (q (q (q (w 0x15c007405b8362 0x26a4057400f801a 0x2b601586c280af 0x2be514835f0369) (w 0x1a041e9807b0239 0x2c402486950dc2 0xb9417f80af014a 0x12344f1815b0072)) (q (w 0x7203dc37b09a6 0x2e434d40b7881a 0xe403d80af017b 0x1a74269848d016e) (w 0x1bba03dc00f001a 0x1ee006807b0056 0x1aa42a987a90039 0x3c006807b081a))) (q (q (w 0x17402480ac801f 0x3c004869c803b 0xd4404b86ee801f 0x1bba024c25b001e) (w 0x34024802b031e 0x96c04b4049801e 0x1ec04e804480f7 0x116006840d001e)) (q (w 0x124022840d014d 0x112024c00f001a 0x124246800d074e 0x992006c6a5001e) (w 0x3e14e811905ea 0x1ab434f80b30d41 0x6c40d981250d4e 0x7b42988146808b))))) (q (q (q (q (w 0x1a142a683df03e6 0x1262a285b30d3a 0x1a8c02280b10d4e 0x2c3654045801a) (w 0x2c35d407b8daa 0x1ab4364409d8d7a 0x96c00580b30d9e 0x2e403d800d0d3e)) (q (w 0x1dec092825b013a 0x96c022809d0b0e 0x3407086a6808b 0x1a72022c04500f7) (w 0x11602280438086 0x19a024c0b10091 0x1b6436980678a86 0x1bbc00486ce814f))) (q (q (w 0x2de1a886a6815f 0x27cc41f4045808a 0x138c1f680c08187 0x154c38c883509fe) (w 0x2a420a805e8183 0x6c40d7870f016a 0x260a065ca7b0aa6 0x35631786310512)) (q (w 0x35400180a900b5 0x22c0a786350a56 0x199c06080cb03b6 0x154c0a18a7b03ba) (w 0x19a42e4820680b7 0x29ec06087910cce 0x232060c5530286 0x122c06480d90166)))) (q (q (q (w 0x213c15f84fe811b 0x16a059c92d04d2 0x19b4059405b867e 0x27b430080590076) (w 0x6ec0de81f904c6 0x16c24580c1011a 0x154c0a18a7b067e 0xeac3ee804c80b7)) (q (w 0x16c04e80b90ef6 0x11434f8a7b04b6 0x1d92026c00d0a06 0x1f7402dc20913da) (w 0x23605c8a271352 0x10342db88e70241 0x1f740eb805a813b 0x16dc0d288e71352))) (q (q (w 0x34344894b0b0e 0x50c53d87a1081a 0x1a6a02dc0450aa6 0x29ec2db81a5011a) (w 0x16c08f85530286 0x11402687a1013a 0x3a026c69d001a 0xfdc51085dd00b2)) (q (w 0x98c2e2899b06ae 0x2a453581bd0186 0x34448d8143016a 0x27c3d08a6714f6) (w 0x11400685030aa6 0x1c1430a400f809a 0x3c021404d8aae 0xa3c023869e80b3)))))) (q (q (q (q (q (w 0x3435186a90b5a 0x3e02c800f008a 0xb4c53180630a01 0x127c25c851d0a46) (w 0x81c3ac40458a8a 0xb3c20c40478082 0x29bc2e0828b10a2 0x209c10780470152)) (q (w 0x1c04034898d0f3a 0x712023c485085e 0x1663fa874113b2 0x10402581b111ea) (w 0x26e40d7405b80d2 0x6ec0fc8877024e 0x16c05a80a901b2 0x263421780470e02))) (q (q (w 0xcfc02286a1090a 0x1a7c2d981a50016 0x3412d86a70d3a 0x2e2c4800f08b2) (w 0x2a022c49f0399 0x142005c04300f6 0xcbc1db404783b6 0x34c21784b10a56)) (q (w 0x154c4e989f30eaa 0x16e242898d14f6 0xbc420a84b30eb9 0x37400d88f504d6) (w 0x274c103805b0fce 0x29ec242898d0bf6 0x11741674063808e 0x12cc2aa875d0e3e)))) (q (q (q (w 0x9ac11a82f50c52 0x46400d88f504ce 0x177410387e701ba 0x26a42ff85fb00b6) (w 0x1e8453d8485131a 0xa8426e838e80b7 0x155c30a8a0111e6 0x16c05c89d303b6)) (q (w 0x263453d87a100c6 0x34005800f0a06 0x16dc08f81208017 0x2e005804280b7) (w 0x1392031c1e10361 0x1ec4543832b08d2 0x246c04887710f86 0x253c11b848501a2))) (q (q (w 0x340058503031e 0x5840d9400b801e 0xf243bc400d8362 0x10cc25c81470ebe) (w 0x15142a6849905be 0x6ba007c5b30052 0x1e2c37a40298136 0x14443f48029059e)) (q (w 0x158c427876d032a 0x181430086390bfe 0x1a62fd85e50bee 0x1a410086f50051) (w 0x712034c5fb0bca 0x104431d834b0c5a 0x6c05a85ed0be6 0x88c4c0813b0f3a))))) (q (q (q (q (w 0x1441f687f50372 0xf203dc07d03f2 0x1a2046c0df01b2 0x1d4288406980f6) (w 0x29d40af40758ac6 0xa1c31b852b0b16 0xd2c4f681b900ea 0xc000801b032a)) (q (w 0x81c095811301fa 0xa437a80b10366 0x181430086390c66 0x1a42fd85e50bee) (w 0xfe4193863080eb 0x61c31d864b0a56 0x88c09d85ed0be6 0x280416387f50372))) (q (q (w 0x1d42ad807d03f2 0xbdc3f8406980d2 0x13c2ac83f30a1a 0x136c0a1803f103a) (w 0xa6c388407580d2 0x2074027850d13f6 0x7ec2ac859709b6 0x1a426d807505a2)) (q (w 0x2ec0ef81b0809f 0x28a034c0b1117a 0x6c447a804b0446 0x3ec0dc40758366) (w 0x272c3f485108137 0x25bc41b85108167 0x110429483948183 0x8640608505082a)))) (q (q (q (w 0x1db40ca80b3050e 0x187c26c858f0b16 0x2ce2fb86050c02 0x15f40af884f0fd9) (w 0xc407380b300aa 0x1f9c0d780eb037a 0x17ec04486f50bae 0x26c0fc86010bfe)) (q (w 0x1d405c80b50152 0x7640d840b380d2 0x17fc42783a28183 0x45410080c10c02) (w 0x2cc02740c38162 0x24140de40b38016 0x6cc0d880ef019a 0xa8a05dc0b10176))) (q (q (w 0x144429580810876 0x1cd44e5862d05f2 0x141c04340818bfe 0x14a422080dd8a0a) (w 0xa1c1ca806d0432 0x13642c7858b0102 0x17fc2e886010c3e 0x1cd44e5893c8103)) (q (w 0x142c042850c81db 0x1644161852a810b 0x14aa076c0ed0ab2 0xbbc31682cd123e) (w 0x12a421c80ed0512 0x464040803b010a 0x6f401a803101ce 0x1f9c0d783bd01d6))))))) (q (q (q (q (q (q (w 0x1bd432385d70bba 0x18042ff85fb0112 0x2d4054809b03f2 0x20605d80750172) (w 0x2c445d802f01d1 0x21641b81ae805f 0x7635b801d0d5d 0x1af202ec05d0d8d)) (q (w 0x2cc04040bb815a 0x2142040c00b009e 0x7ec09a88f50b86 0xc0403840b3807e) (w 0x136c2be80b280e3 0xdc01981848167 0xc401681848067 0x23c25a803301ce))) (q (q (w 0x143c0bb803c805b 0x37c06c841312e2 0x29bc3108241005a 0xa2c31584410cc2) (w 0x165c1dc85250c52 0x15f4233864f0e82 0xb605880b909b6 0x2142c6808d019d)) (q (w 0x188431781e70482 0xa2c315860f14de 0x2a405880b90c52 0x143428782eb0fd6) (w 0xb40bd818102ea 0x136c0a6857d0166 0x1a8c40f8698805b 0x142c21f83490176)))) (q (q (q (w 0xce1f4805d057a 0xde254885d0a15 0x13c0d980330e21 0x2ec40f86a28067) (w 0xcc05280b9003a 0x15642cb83e9006e 0x7ec02e85250a4e 0x20426d802d05a2)) (q (w 0xe8a00ec00b009e 0x30430087ff058e 0x4ec0dc402d822a 0x17d40d9812b0002) (w 0x139c333866d0bc6 0x12dc0ca87b88067 0x17b42f786510c0e 0x1db40dc82230276))) (q (q (w 0x12c0198285058e 0xc040ca402d805a 0x17dc285850d0c0a 0xce10080c10ac6) (w 0xde286807f0a1d 0x45c3288607032a 0x4ec3ce85ed0bde 0x12c4a980cd0136)) (q (w 0x6cc0d88a990192 0xb601680330082 0x181c0ca84b710a5 0xbac17b863d0cc6) (w 0x17842f485e50602 0x72401481af00be 0x2a404d8613102a 0xa601680b9016a))))) (q (q (q (q (w 0x1ae436283df0155 0x1ca016c6d10d2e 0xb400380090106 0x1d405280b9000f) (w 0xa6057802900d2 0x174004802b0db5 0x1e744c34009815e 0x5cc04c402d81d2)) (q (w 0x5d401b403392e2 0x183432f80330372 0x324016811503ce 0x6c403889bb019a) (w 0x24014814d02fe 0x28c08a802c8067 0x1c44dd80cd0192 0x5fc0d981b111ea))) (q (q (w 0xa600480290066 0x29405c80b1000d 0x2c00e80af0052 0x762688020800f) (w 0xbc3ce833508ad 0xa60d9811500d2 0xa403a807b0081 0xec403581008053)) (q (w 0xb42ea885101e2 0x1a82016c115040e 0x1fd401680a30252 0xfc0fd81350ab2) (w 0x1ab4014814d0286 0xb60d981b1024a 0x1c35286a30092 0xbe353869b0016)))) (q (q (q (w 0xce1f488c90371 0xfc0fd824d018e 0xa435b86cf1532 0xb400a85870ef6) (w 0x1a8c01780b90932 0x56003800b0d4a 0x1aba014c1030d3d 0xce433e402d81c2)) (q (w 0x44c03b820b0f4e 0xcc01f402f849a 0x38c2fd80c703f6 0xa405d802f040e) (w 0x2c406081b103ae 0xb6016824d0932 0xa604e8a070051 0x28c12c80e10da5))) (q (q (w 0x1dec0338a99019a 0xb401480bb0b0e 0x5402e86a70d46 0x10c003800b0d4a) (w 0x5600f869e800f 0xd2c1d484110df1 0x6c3ce87f70692 0x1d8a014c0b904ba)) (q (w 0x1a82016c14b03f6 0x31c0de81330926 0x1a6a017c487107a 0xbc24380338052) (w 0x3c339402f8d32 0x298c05540378d6e 0x12c09980a509d6 0x22f40dd81bd03f6)))))) (q (q (q (q (q (w 0xb201ec83d018e 0x4940298089034a 0x6cc3ce80e9019a 0x2c408a80c1117a) (w 0x28c12c86a0805b 0x161c3bd8a99019a 0xf4007802d0d36 0x1a9401b86a70d4a)) (q (w 0x2c0038479005e 0xac357400f8d46 0x1bd2017c6b7005b 0x3fc16883790502) (w 0xd2c06385270646 0x6c3ce80e50692 0x2ec05c858704ba 0x121c126854d002a))) (q (q (w 0xac0534037805e 0x38c06680888057 0x230c00e80c101fe 0x149c1ce81430a62) (w 0x96421e83490696 0x161c3bd81d70056 0x11e400a80bb0172 0xbc01b86a50b66)) (q (w 0x2694063871c803b 0x13b41a480530646 0xcdc48b80b90416 0xdfc00f89770176) (w 0x93423c801d0db2 0x1c351800f005e 0x2dc34e80430016 0x3e0058698800f)))) (q (q (q (w 0x1a6c199837d01b5 0x3405280b90162 0x1e353800f000e 0x1c0328a5d0d39) (w 0x30c01040078d4e 0x134c50080190072 0x1204021800f931a 0x3243ce89848033)) (q (w 0x454060800d019a 0x16200ec0b1117a 0x740d880410096 0x274c0d680508057) (w 0x89409381290056 0x263423e842f0e02 0x10c19f86a10057 0x1a6400c86a5004a))) (q (q (w 0x3a00cc00b000e 0x28fc10a400f8902 0x117c295868f04b2 0x254c111884113d6) (w 0x12c0eb80210ab6 0x252c4c7800d0082 0x1c4c6801d0d12 0x7cc4f586a0805f)) (q (w 0x21441d48214806f 0x1f9c2ad807d1082 0x964020804b1532 0x1c0405c85870ef6) (w 0xbc01b842f0056 0x1a6400c800f0d4a 0x1c4c6801d0016 0x161c0eb89ea8057))))) (q (q (q (q (w 0x11f401b86890d1e 0x263434c801d0056 0x1c00c800f0d4a 0x3e12f80430016) (w 0x21da00ac0150059 0x1dc07f801b10f2 0x3042fd8587040e 0x96436940198172)) (q (w 0x24c3248045000a 0x22cc1fc85b30946 0x70403e86a510ae 0x33406484d309ba) (w 0x6454c8021146a 0x344c681d7024a 0xd7401685870ef6 0x1600a80bb0172))) (q (q (w 0x17452480110159 0x24002800d8caa 0x1b4a002c00d06ba 0x12004c6af069e) (w 0x1a9c0058007001e 0x1c7c282875c800b 0x18bc31883a112de 0x4ac31a80030a56)) (q (w 0x22c0a7806f0bca 0x6c40d984e11352 0x279a003c5530286 0x26a404480570fce) (w 0x26c2006c1b10116 0x3400188f501aa 0x17dc0a780070cce 0x6c427089a90116)))) (q (q (q (w 0x1a8a003c5530286 0x11e406388d3107a 0x3400380e511ea 0x50c270800b067e) (w 0x6cc09280050aa6 0x1c0378028801f 0x154c0a181b109c2 0x1e2708007039e)) (q (w 0x1c47a8033091d 0x3c045800d0ca6 0x2c2a981b10286 0x2c34c800509c2) (w 0x75c40980ca800f 0x15ac28185b90412 0x19ec0d18589081a 0x44411181f700aa))) (q (q (w 0x3340de803101ce 0x121c2fe8854801f 0x1804007892b0d42 0x18140668055032a) (w 0x50c0238a7b0bee 0x1f3c34e400f8aa6 0x354295842d0d46 0x6f4099800f0d4a)) (q (w 0x53c2fd80cd0cce 0x29ec05480890bee 0x1a642a98143008e 0x1c05280b9016a) (w 0x2e434d800b000a 0x222003c09f000e 0x10a007c6130446 0x104404a4011800e))))))))) (q (q (q (q (q (w 0x26044f48a7101ce 0x2d405481bd02f6 0x14533891b01a2 0x15a003c0070022) (w 0x10bc47a870100c2 0x5624080228023 0x29ec4c6847d0021 0x1a84012869a8023)) (q (w 0x45c35281cf0022 0x17fc2e58207002a 0x274c2df85fb0c02 0x1a640238a7b131a) (w 0x1c002800b0086 0xfc428d80a08023 0x34440d40158aa6 0x140038011002a))) (q (q (w 0x360a1800c800f 0x32008c0630aa6 0x1403185530f3a 0x3743ae400d8086) (w 0xa241c5871f00f2 0x4640dc862f0c62 0x17742f7813b0a56 0x4c00b86390ba6)) (q (w 0x17ec0a780030002 0x4447a86010bfe 0x18c2a981b30286 0x62434e40159352) (w 0xae434c86a30d42 0x5447a834b132a 0x16240d880110036 0x143d085030086)))) (q (q (q (w 0x56006800b000e 0x21c16482cb0e3d 0x3540c58995057e 0x180c2958119032e) (w 0x5c33686390bba 0x16fc0a780030026 0x23d430085ff0bf6 0x6c40d981430022)) (q (w 0x10c4d480630aa6 0x1400680150f42 0x1a72001c00b000e 0x2c34c869f05b6) (w 0xe00180b9000e 0x6dc23589ff0485 0x98c00080e50c46 0x129c37f898d01a6))) (q (q (w 0x10c24084d302f2 0x1aac02d86868003 0x822006c69f05b6 0x7dc34f81a50b6e) (w 0xed410386f30222 0x62c2fd81d7074a 0x26a4031898d0b0e 0x1a9434e833d001a)) (q (w 0x22000c0430002 0x2f434c869d003e 0x42698179094e 0x12040058005000e) (w 0x3434e40098006 0x2c402180090d4a 0x2c00180010172 0x1a82000c007000a))))) (q (q (q (q (w 0x4441ce80971322 0x135c24380e70eba 0xfa41fb80270062 0x163c53581bd0112) (w 0x50c0fc869b14ca 0x154c3d4891b01a2 0x299c05a80b90d3e 0xe00280070002)) (q (w 0x4ac25686450bcd 0x1ea405f81af0aea 0x254491838b0a4e 0x6f40bd8981072e) (w 0x2e4001891b01a2 0x299c05480b1016a 0xe00280070002 0x1a7c34c84a301ad))) (q (q (w 0x27b401880e70222 0x7e40fd869b037a 0x15ac48d80d114f6 0x2653380b906ba) (w 0x1b40cb80870231 0x191c2e786090bbe 0xa8415e83bb0c86 0x2fc0078575009a)) (q (w 0xe2c29383690e16 0x254491803b01ce 0x5ec4c08031006a 0x246c0688009037a) (w 0x2c405480030d4a 0x2c53380b9016a 0xe0008007000a 0x29ec0fc80e50189)))) (q (q (w 0x246c0688091131a 0x2fc0d840098aa6 0xa14026400b80c6 0x184432381fd0776) (w 0x2c05c85c914de 0x4e409b8095059e 0x2443d080e5037a 0xc004891b01a2)) (w 0x380050002 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h20 h27 h28 h44 h58 h59 h64 h79 h92 h96 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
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
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u84 := (R (R (R Z3963 u15 15) u20 20) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u90 := (R u96 (R u92 (R u84 Z1431 84) 92) 96)
  have u124 := (R u96 (R u92 (R u84 Z1438 84) 92) 96)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u26 := (R (R (R Z3964 u15 15) u79 79) u90 90)
  have u60 := (R (R (R Z3978 u15 15) u79 79) u124 124)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have good : Claims4 f s2426874 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u96 Z1588 96),Z2413,Z3525⟩,⟨Z367,Z1869,(R u60 Z2652 60),Z3916⟩,⟨(R Z693 u142 142),Z2031,(R Z2858 u117 117),(R Z693 u142 142)⟩,⟨(R u21 Z1143 21),Z2260,Z3207,(R u21 Z1143 21)⟩⟩,⟨⟨(R u65 Z65 65),Z1750,Z2482,Z3645⟩,⟨(R u65 Z446 65),(R u37 Z1913 37),(R u84 Z2689 84),(R (R Z3973 u15 15) u79 79)⟩,⟨(R u96 Z823 96),Z2060,Z2910,(R u96 Z823 96)⟩,⟨(R u96 Z1223 96),Z2332,Z3262,(R u96 Z1223 96)⟩⟩,⟨⟨(R u65 Z116 65),(R Z1786 u33 33),(R (R Z2562 u58 58) u178 178),Z3745⟩,⟨Z492,(R u37 Z1969 37),Z2794,Z4117⟩,⟨(R u92 (R u84 Z1017 84) 92),Z2124,(R u121 Z2945 121),(R u92 (R u84 Z1017 84) 92)⟩,⟨Z1447,Z2354,Z3321,Z1447⟩⟩,⟨⟨(R Z164 u20 20),Z1831,Z2610,Z3816⟩,⟨(R (R (R u12 Z586 12) u28 28) u140 140),(R u101 Z2000 101),Z2826,Z4146⟩,⟨(R u21 Z1081 21),Z2188,(R u121 Z3137 121),(R u21 Z1081 21)⟩,⟨(R u26 Z1518 26),Z2375,Z3488,(R u26 Z1518 26)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u96 Z1656 96),Z2425,Z3548⟩,⟨Z400,(R u37 Z1879 37),Z2659,Z3950⟩,⟨Z720,Z2045,Z2875,Z720⟩,⟨(R u85 Z1168 85),(R u37 Z2278 37),Z3211,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1758,Z2486,Z3663⟩,⟨(R u26 (R u12 Z462 12) 26),(R u101 Z1934 101),Z2765,(R (R Z3980 u15 15) u79 79)⟩,⟨(R u26 Z903 26),(R u57 Z2074 57),(R u57 Z2926 57),(R u26 Z903 26)⟩,⟨(R u96 Z1228 96),Z2340,(R u96 Z3294 96),(R u96 Z1228 96)⟩⟩,⟨⟨(R u65 Z126 65),Z1797,Z2579,Z3752⟩,⟨(R u27 (R u12 Z515 12) 27),(R u37 Z1973 37),Z2799,Z4125⟩,⟨(R u92 (R u84 Z1035 84) 92),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3036 121),(R u92 (R u84 Z1035 84) 92)⟩,⟨(R u21 Z1462 21),Z2361,Z3328,(R u21 Z1462 21)⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z1843 u44 44) u164 164),(R (R Z2618 u59 59) u179 179),Z3821⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z2017,Z2837,Z4153⟩,⟨(R u85 Z1109 85),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3155 u117 117),(R u85 Z1109 85)⟩,⟨(R u96 Z1529 96),Z2382,Z3496,(R u96 Z1529 96)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1726,Z2439,Z3608⟩,⟨Z405,(R u101 Z1895 101),Z2674,Z3954⟩,⟨Z777,Z2050,(R (R Z2885 u64 64) u184 184),Z777⟩,⟨Z1182,(R u37 Z2287 37),(R (R (R Z3232 u59 59) u64 64) u191 191),Z1182⟩⟩,⟨⟨(R u1 Z91 1),Z1765,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3670⟩,⟨(R u26 (R u12 Z471 12) 26),(R u101 Z1938 101),Z2770,Z4106⟩,⟨(R u84 Z925 84),(R Z2086 u33 33),(R u121 Z2932 121),(R u84 Z925 84)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u58 58) u154 154),Z2344,Z3304,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z139,Z1808,Z2590,Z3765⟩,⟨(R u27 (R u12 Z522 12) 27),(R u101 Z1986 101),Z2806,Z4132⟩,⟨(R u85 Z1060 85),Z2164,Z3105,(R u85 Z1060 85)⟩,⟨(R u85 Z1487 85),Z2367,Z3378,(R u85 Z1487 85)⟩⟩,⟨⟨Z288,Z1850,Z2643,Z3866⟩,⟨(R (R Z644 u5 5) u15 15),Z2022,Z2841,(R (R Z644 u5 5) u15 15)⟩,⟨Z1129,Z2218,Z3178,Z1129⟩,⟨(R u96 Z1541 96),Z2388,Z3503,(R u96 Z1541 96)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1734 u33 33),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3632⟩,⟨(R u65 Z434 65),(R u37 Z1907 37),(R u84 Z2680 84),(R (R Z3969 u15 15) u79 79)⟩,⟨(R (R Z801 u15 15) u32 32),Z2056,Z2901,(R (R Z801 u15 15) u32 32)⟩,⟨(R u96 (R u84 Z1213 84) 96),(R u101 Z2322 101),Z3258,(R u96 (R u84 Z1213 84) 96)⟩⟩,⟨⟨(R u1 Z103 1),Z1774,Z2548,Z3703⟩,⟨(R u26 (R u12 Z475 12) 26),Z1958,Z2790,Z4113⟩,⟨(R u27 Z956 27),(R u121 Z2102 121),(R u121 Z2937 121),(R u27 Z956 27)⟩,⟨(R (R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59) u155 155),Z2349,(R Z3311 u124 124),(R (R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u12 Z150 12),(R Z1817 u97 97),Z2594,Z3795⟩,⟨(R u12 Z566 12),(R u101 Z1996 101),Z2814,Z4139⟩,⟨Z1076,Z2168,(R u57 Z3117 57),Z1076⟩,⟨(R u26 Z1506 26),Z2371,Z3449,(R u26 Z1506 26)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z1865,Z2647,(R (R Z3897 u15 15) u79 79)⟩,⟨Z671,Z2027,Z2852,Z671⟩,⟨(R u21 Z1133 21),Z2222,(R (R (R Z3184 u58 58) u64 64) u190 190),(R u21 Z1133 21)⟩,⟨(R u27 Z1566 27),(R Z2404 u15 15),Z3519,(R u27 Z1566 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u96 (R u92 Z1638 92) 96),Z2414,Z3545⟩,⟨Z370,Z1870,Z2653,Z3917⟩,⟨Z698,Z2033,Z2859,Z698⟩,⟨(R u21 Z1144 21),(R (R Z2273 u76 76) u124 124),Z3208,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z68 65),Z1752,Z2483,Z3649⟩,⟨(R u65 Z449 65),(R Z1931 u166 166),(R u84 Z2692 84),(R (R Z3974 u15 15) u79 79)⟩,⟨(R (R Z825 u76 76) u79 79),Z2064,Z2911,(R (R Z825 u76 76) u79 79)⟩,⟨(R u96 (R u84 Z1225 84) 96),Z2333,Z3263,(R u96 (R u84 Z1225 84) 96)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1787 u33 33),(R (R Z2563 u58 58) u178 178),Z3746⟩,⟨Z503,(R u37 Z1970 37),Z2795,Z4122⟩,⟨(R u92 (R u84 Z1024 84) 92),Z2135,(R u121 Z2977 121),(R u92 (R u84 Z1024 84) 92)⟩,⟨(R u21 Z1449 21),Z2355,Z3322,(R u21 Z1449 21)⟩⟩,⟨⟨(R u84 Z173 84),(R (R Z1839 u44 44) u164 164),Z2613,Z3817⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z2009,(R Z2829 u53 53),Z4147⟩,⟨(R u21 Z1083 21),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3138 121),(R u21 Z1083 21)⟩,⟨(R u26 Z1519 26),Z2377,Z3489,(R u26 Z1519 26)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1712,(R Z2434 u79 79),Z3598⟩,⟨Z402,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u60 Z2661 60),Z3951⟩,⟨Z721,Z2046,(R (R Z2880 u64 64) u184 184),Z721⟩,⟨(R u85 Z1170 85),(R u37 Z2281 37),Z3226,(R u85 Z1170 85)⟩⟩,⟨⟨Z87,(R Z1760 u97 97),Z2487,Z3665⟩,⟨(R u12 Z463 12),(R u101 Z1935 101),Z2766,Z4103⟩,⟨(R (R Z906 u17 17) u20 20),(R u57 Z2076 57),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u185 185),(R (R Z906 u17 17) u20 20)⟩,⟨(R (R (R Z1282 u81 81) u90 90) u91 91),Z2341,Z3298,(R (R (R Z1282 u81 81) u90 90) u91 91)⟩⟩,⟨⟨(R u65 Z127 65),Z1798,Z2586,Z3755⟩,⟨(R u12 Z516 12),(R u37 Z1974 37),(R Z2802 u117 117),Z4126⟩,⟨(R u84 Z1038 84),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3037 121),(R u84 Z1038 84)⟩,⟨(R (R Z1470 u25 25) u157 157),Z2362,Z3351,(R (R Z1470 u25 25) u157 157)⟩⟩,⟨⟨Z262,(R (R Z1844 u44 44) u164 164),(R (R Z2619 u59 59) u179 179),Z3823⟩,⟨(R (R Z639 u5 5) u15 15),Z2019,Z2838,Z4163⟩,⟨(R u85 Z1111 85),Z2201,Z3158,(R u85 Z1111 85)⟩,⟨(R u96 Z1530 96),Z2383,Z3498,(R u96 Z1530 96)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1727,Z2444,Z3610⟩,⟨Z406,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2676,Z3957⟩,⟨(R u12 Z788 12),Z2051,Z2888,(R u12 Z788 12)⟩,⟨Z1192,(R u37 Z2290 37),(R (R (R Z3233 u59 59) u64 64) u191 191),Z1192⟩⟩,⟨⟨(R u1 Z99 1),Z1770,(R u121 Z2516 121),Z3696⟩,⟨(R u12 Z472 12),(R u101 Z1939 101),(R Z2776 u53 53),Z4107⟩,⟨Z936,(R u121 Z2093 121),(R u121 Z2933 121),Z936⟩,⟨(R (R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58) u154 154),Z2345,(R u96 Z3305 96),(R (R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z141,Z1811,Z2591,Z3767⟩,⟨(R u27 Z528 27),(R u101 Z1987 101),Z2811,Z4133⟩,⟨(R u85 Z1062 85),Z2165,(R u57 Z3106 57),(R u85 Z1062 85)⟩,⟨(R u85 Z1490 85),Z2368,Z3388,(R u85 Z1490 85)⟩⟩,⟨⟨Z293,Z1851,Z2644,Z3868⟩,⟨Z651,Z2023,Z2842,Z651⟩,⟨(R u21 Z1130 21),Z2219,(R (R (R Z3179 u58 58) u64 64) u190 190),(R u21 Z1130 21)⟩,⟨(R u96 Z1542 96),Z2390,Z3505,(R u96 Z1542 96)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1735 u33 33),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3635⟩,⟨(R u65 Z437 65),(R u37 Z1908 37),(R u84 Z2683 84),(R (R Z3970 u15 15) u79 79)⟩,⟨(R u96 Z817 96),Z2057,Z2906,(R u96 Z817 96)⟩,⟨(R u96 Z1217 96),Z2325,Z3259,(R u96 Z1217 96)⟩⟩,⟨⟨(R u1 Z104 1),Z1775,Z2551,Z3704⟩,⟨(R u26 Z476 26),(R u37 Z1959 37),Z2791,Z4114⟩,⟨(R (R Z959 u17 17) u20 20),(R u121 Z2106 121),(R u121 Z2939 121),(R (R Z959 u17 17) u20 20)⟩,⟨(R (R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59) u155 155),Z2351,Z3317,(R (R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z154,Z1818,Z2604,Z3810⟩,⟨(R u12 Z567 12),(R u101 Z1997 101),Z2815,Z4140⟩,⟨(R u21 Z1077 21),Z2169,(R u57 Z3118 57),(R u21 Z1077 21)⟩,⟨(R u26 Z1507 26),Z2372,Z3472,(R u26 Z1507 26)⟩⟩,⟨⟨Z332,Z1866,Z2648,Z3908⟩,⟨Z681,Z2028,(R Z2853 u117 117),Z681⟩,⟨(R u21 Z1140 21),Z2250,Z3186,(R u21 Z1140 21)⟩,⟨(R u27 Z1571 27),(R Z2406 u15 15),Z3521,(R u27 Z1571 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u96 (R u92 Z1644 92) 96),Z2416,Z3546⟩,⟨Z373,(R u37 Z1873 37),(R u60 Z2655 60),(R (R Z3940 u15 15) u79 79)⟩,⟨Z700,Z2042,Z2862,Z700⟩,⟨(R Z1154 u151 151),(R (R Z2274 u76 76) u124 124),Z3209,(R Z1154 u151 151)⟩⟩,⟨⟨(R u65 Z69 65),Z1753,Z2484,Z3651⟩,⟨Z459,(R u101 Z1932 101),Z2753,(R (R Z3977 u15 15) u79 79)⟩,⟨Z883,(R u57 Z2067 57),(R u57 Z2923 57),Z883⟩,⟨(R u96 (R u84 Z1226 84) 96),Z2335,Z3292,(R u96 (R u84 Z1226 84) 96)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1788 u33 33),(R (R Z2565 u58 58) u178 178),Z3747⟩,⟨(R (R Z506 u76 76) u90 90),(R u37 Z1971 37),Z2796,Z4123⟩,⟨(R u84 Z1027 84),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2978 121),(R u84 Z1027 84)⟩,⟨(R u21 Z1456 21),Z2356,Z3325,(R u21 Z1456 21)⟩⟩,⟨⟨(R u84 Z177 84),(R (R Z1840 u44 44) u164 164),(R (R Z2615 u59 59) u179 179),Z3818⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z2011,(R Z2830 u53 53),Z4150⟩,⟨(R u21 Z1085 21),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3143 121),(R u21 Z1085 21)⟩,⟨Z1520,Z2379,Z3491,Z1520⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1723,Z2435,Z3602⟩,⟨Z403,(R u101 Z1889 101),(R u60 Z2664 60),Z3952⟩,⟨Z722,Z2048,(R (R Z2881 u64 64) u184 184),Z722⟩,⟨(R u85 Z1171 85),(R u37 Z2284 37),Z3227,(R u85 Z1171 85)⟩⟩,⟨⟨(R u1 Z89 1),(R Z1761 u97 97),Z2488,Z3666⟩,⟨(R u26 Z465 26),(R u101 Z1936 101),Z2767,Z4104⟩,⟨(R u84 Z921 84),(R u57 Z2080 57),(R u121 Z2930 121),(R u84 Z921 84)⟩,⟨(R u26 Z1305 26),Z2342,(R u96 Z3299 96),(R u26 Z1305 26)⟩⟩,⟨⟨(R u65 Z128 65),Z1799,Z2588,Z3756⟩,⟨(R u27 (R u12 Z520 12) 27),(R Z1983 u167 167),(R Z2803 u117 117),Z4129⟩,⟨(R u21 Z1050 21),Z2154,(R u121 Z3039 121),(R u21 Z1050 21)⟩,⟨(R u85 Z1475 85),Z2365,Z3359,(R u85 Z1475 85)⟩⟩,⟨⟨(R Z272 u5 5),Z1845,Z2641,Z3825⟩,⟨(R (R Z640 u5 5) u15 15),Z2020,Z2839,Z4164⟩,⟨(R u85 Z1112 85),Z2215,Z3166,(R u85 Z1112 85)⟩,⟨Z1536,Z2385,Z3500,Z1536⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1729,Z2450,Z3611⟩,⟨(R u1 Z415 1),Z1905,(R u84 Z2677 84),Z3959⟩,⟨(R u12 Z790 12),Z2053,Z2890,(R u12 Z790 12)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z2299 u173 173),(R (R (R Z3234 u59 59) u64 64) u191 191),(R (R Z1203 u20 20) u32 32)⟩⟩,⟨⟨(R u1 Z100 1),Z1771,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3697⟩,⟨(R u26 (R u12 Z473 12) 26),(R u101 Z1940 101),(R Z2777 u53 53),Z4110⟩,⟨(R u27 Z953 27),(R u121 Z2096 121),(R u121 Z2935 121),(R u27 Z953 27)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154),Z2346,(R u96 Z3306 96),(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u12 Z146 12),(R Z1813 u97 97),Z2592,Z3769⟩,⟨(R u27 Z532 27),(R u101 Z1988 101),Z2812,Z4134⟩,⟨(R u85 Z1066 85),Z2166,(R u57 Z3111 57),(R u85 Z1066 85)⟩,⟨(R u85 Z1493 85),Z2369,Z3445,(R u85 Z1493 85)⟩⟩,⟨⟨(R Z295 u69 69),Z1857,Z2645,Z3872⟩,⟨(R (R Z665 u69 69) u79 79),Z2024,Z2849,(R (R Z665 u69 69) u79 79)⟩,⟨(R u21 Z1131 21),Z2220,(R (R (R Z3180 u58 58) u64 64) u190 190),(R u21 Z1131 21)⟩,⟨Z1546,Z2394,Z3506,Z1546⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1737 u33 33),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3639⟩,⟨(R u65 Z440 65),(R u37 Z1910 37),Z2685,(R (R Z3971 u15 15) u79 79)⟩,⟨Z818,Z2058,Z2907,Z818⟩,⟨(R u96 (R u84 Z1219 84) 96),Z2329,Z3260,(R u96 (R u84 Z1219 84) 96)⟩⟩,⟨⟨(R Z113 u131 131),Z1782,Z2557,Z3706⟩,⟨(R u26 Z478 26),(R u37 Z1960 37),Z2792,Z4115⟩,⟨(R u84 Z969 84),(R u121 Z2109 121),(R u121 Z2940 121),(R u84 Z969 84)⟩,⟨(R (R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59) u155 155),Z2352,Z3318,(R (R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u12 Z156 12),Z1822,Z2606,Z3811⟩,⟨(R u12 Z570 12),(R u101 Z1998 101),Z2823,Z4141⟩,⟨(R u21 Z1078 21),Z2170,(R Z3129 u53 53),(R u21 Z1078 21)⟩,⟨Z1510,Z2373,Z3473,Z1510⟩⟩,⟨⟨Z336,Z1867,(R u60 Z2649 60),Z3909⟩,⟨Z684,Z2029,(R Z2855 u117 117),Z684⟩,⟨(R u21 Z1141 21),Z2251,Z3205,(R u21 Z1141 21)⟩,⟨(R (R Z1577 u15 15) u32 32),Z2409,Z3522,(R (R Z1577 u15 15) u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u96 (R u92 Z1651 92) 96),Z2420,Z3547⟩,⟨(R Z376 u136 136),(R u37 Z1875 37),(R u60 Z2658 60),Z3949⟩,⟨Z719,Z2043,Z2863,Z719⟩,⟨(R u85 Z1166 85),(R (R Z2275 u76 76) u124 124),Z3210,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z70 65),Z1755,Z2485,Z3661⟩,⟨(R u12 Z460 12),(R u101 Z1933 101),Z2764,(R (R Z3979 u15 15) u79 79)⟩,⟨(R u26 Z901 26),(R u57 Z2070 57),(R u57 Z2924 57),(R u26 Z901 26)⟩,⟨(R u84 Z1227 84),Z2339,Z3293,(R u84 Z1227 84)⟩⟩,⟨⟨(R u65 Z125 65),Z1796,(R (R Z2567 u58 58) u178 178),Z3749⟩,⟨Z512,(R u37 Z1972 37),Z2797,Z4124⟩,⟨(R u92 (R u84 Z1030 84) 92),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2980 121),(R u92 (R u84 Z1030 84) 92)⟩,⟨(R u21 Z1461 21),Z2358,Z3327,(R u21 Z1461 21)⟩⟩,⟨⟨(R u84 Z183 84),(R (R Z1842 u44 44) u164 164),(R (R Z2616 u59 59) u179 179),Z3820⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z2016,(R Z2832 u53 53),Z4152⟩,⟨(R u85 Z1106 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3144 121),(R u85 Z1106 85)⟩,⟨(R Z1524 u32 32),Z2380,Z3495,(R Z1524 u32 32)⟩⟩⟩,⟨⟨⟨Z35,Z1724,Z2437,Z3603⟩,⟨Z404,(R u101 Z1891 101),(R Z2670 u20 20),Z3953⟩,⟨Z723,Z2049,(R (R Z2884 u64 64) u184 184),Z723⟩,⟨Z1180,(R u37 Z2285 37),Z3231,Z1180⟩⟩,⟨⟨(R u1 Z90 1),(R Z1763 u97 97),(R u57 Z2490 57),Z3668⟩,⟨(R u26 Z469 26),(R u101 Z1937 101),Z2768,Z4105⟩,⟨(R u84 Z922 84),(R u57 Z2083 57),(R u121 Z2931 121),(R u84 Z922 84)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u58 58) u154 154),Z2343,(R u96 Z3300 96),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z129 65),Z1800,Z2589,Z3757⟩,⟨(R u12 Z521 12),(R u101 Z1985 101),(R Z2804 u117 117),Z4131⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2161,(R (R Z3050 u91 91) u124 124),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u85 Z1481 85),Z2366,Z3376,(R u85 Z1481 85)⟩⟩,⟨⟨Z287,Z1849,Z2642,Z3854⟩,⟨(R (R Z642 u5 5) u15 15),Z2021,Z2840,Z4167⟩,⟨Z1128,Z2217,Z3168,Z1128⟩,⟨(R u96 Z1540 96),Z2387,Z3501,(R u96 Z1540 96)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1732,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3613⟩,⟨(R (R Z429 u25 25) u137 137),(R u37 Z1906 37),Z2679,Z3960⟩,⟨(R u12 Z795 12),Z2054,Z2899,(R u12 Z795 12)⟩,⟨(R (R Z1204 u20 20) u32 32),(R u101 Z2304 101),(R (R (R Z3236 u59 59) u64 64) u191 191),(R (R Z1204 u20 20) u32 32)⟩⟩,⟨⟨(R u1 Z102 1),Z1773,Z2541,Z3701⟩,⟨(R u12 Z474 12),(R u101 Z1941 101),(R Z2778 u53 53),Z4112⟩,⟨(R u27 Z954 27),(R u121 Z2100 121),(R u121 Z2936 121),(R u27 Z954 27)⟩,⟨(R u27 Z1358 27),Z2348,(R u96 Z3310 96),(R u27 Z1358 27)⟩⟩,⟨⟨Z148,(R Z1814 u97 97),Z2593,Z3774⟩,⟨(R (R (R Z559 u76 76) u79 79) u91 91),(R u101 Z1995 101),Z2813,Z4137⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2167,(R u57 Z3112 57),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1500,Z2370,Z3447,Z1500⟩⟩,⟨⟨(R Z296 u69 69),Z1862,Z2646,Z3896⟩,⟨(R (R Z670 u69 69) u79 79),Z2025,Z2850,(R (R Z670 u69 69) u79 79)⟩,⟨(R u21 Z1132 21),Z2221,(R (R (R Z3181 u58 58) u64 64) u190 190),(R u21 Z1132 21)⟩,⟨Z1553,Z2399,Z3517,Z1553⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1749,Z2465,Z3641⟩,⟨(R u65 Z443 65),(R u37 Z1911 37),(R u84 Z2686 84),(R (R Z3972 u15 15) u79 79)⟩,⟨(R u96 Z819 96),Z2059,Z2909,(R u96 Z819 96)⟩,⟨(R u84 Z1221 84),Z2330,Z3261,(R u84 Z1221 84)⟩⟩,⟨⟨(R u65 Z115 65),Z1785,Z2560,Z3742⟩,⟨(R u26 Z479 26),(R u37 Z1961 37),Z2793,Z4116⟩,⟨(R (R Z988 u81 81) u91 91),Z2117,(R u121 Z2942 121),(R (R Z988 u81 81) u91 91)⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2353,Z3319,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u12 Z159 12),Z1825,Z2607,Z3814⟩,⟨(R u12 Z576 12),(R u101 Z1999 101),Z2824,Z4144⟩,⟨(R u21 Z1080 21),Z2181,(R u121 Z3132 121),(R u21 Z1080 21)⟩,⟨(R u26 Z1517 26),Z2374,Z3475,(R u26 Z1517 26)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1868,Z2650,Z3911⟩,⟨Z687,Z2030,(R Z2856 u117 117),Z687⟩,⟨(R u21 Z1142 21),Z2254,Z3206,(R u21 Z1142 21)⟩,⟨(R u96 Z1583 96),Z2411,Z3524,(R u96 Z1583 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
