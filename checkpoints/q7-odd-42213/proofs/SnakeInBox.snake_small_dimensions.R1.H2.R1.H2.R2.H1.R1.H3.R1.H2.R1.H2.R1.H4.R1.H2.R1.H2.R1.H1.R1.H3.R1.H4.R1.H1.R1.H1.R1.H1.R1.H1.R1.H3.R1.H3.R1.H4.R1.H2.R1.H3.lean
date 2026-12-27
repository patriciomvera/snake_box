import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s2755667 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3408215) (lf 286725) (lf 286725)) (lf 1035927981531652230) (lf 125907840311429) (lf 66527500755017)) (node (node (lf 112710479126669) (lf 9663963152) (lf 112710479126669) (lf 112710479126669)) (lf 12819226791) (lf 1925325) (lf 2056419)) (node (node (lf 84023517546408279781031942) (lf 100066832859176) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12953510057) (lf 5704933395) (lf 3195139)) (node (node (lf 6509830175) (lf 1925187) (lf 6509830175) (lf 6509830175)) (lf 35738356211743) (lf 16980385949) (lf 3309873))) (node (node (node (lf 9463472261) (lf 3539297) (lf 9463472261) (lf 9463472261)) (lf 11879653513) (lf 118211393167559) (lf 68726792429645)) (node (node (lf 44533509529617) (lf 10469269532) (lf 44533509529617) (lf 44533509529617)) (lf 11215908654132681342992) (lf 15906480325) (lf 16443416757)) (node (node (lf 1269787) (lf 13087703092) (lf 1269787) (lf 1269787)) (lf 4228341811) (lf 1761367) (lf 3211535)) (node (node (lf 106113677893777) (lf 123159530176596) (lf 106113677893777) (lf 106113677893777)) (lf 12819325111) (lf 52232909938719) (lf 3522875))) (node (node (node (lf 13355786375) (lf 3342701) (lf 13355786375) (lf 13355786375)) (lf 128655344124076) (lf 57729796874249) (lf 16040911055)) (node (node (lf 417811) (lf 10603487262) (lf 417811) (lf 417811)) (lf 3557187603) (lf 16040730831) (lf 8389615707)) (node (node (lf 4093878299) (lf 123157516910646) (lf 4093878299) (lf 4093878299)) (lf 68723570860085) (lf 136903762043093) (lf 3522841)) (node (node (lf 88253503491431971867082756) (lf 15033262176) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 12953575585) (lf 106993846205060452603936802) (lf 3547567))) (node (node (node (lf 4899282953) (lf 3449251) (lf 4899282953) (lf 4899282953)) (lf 15906218149) (lf 972888033719779464) (lf 15839396016)) (node (node (lf 3557007365) (lf 138549069316126) (lf 3557007365) (lf 3557007365)) (lf 34638307680295) (lf 15101206735) (lf 16980484285)) (node (node (lf 105014166282391) (lf 15772155968) (lf 105014166282391) (lf 105014166282391)) (lf 139100906021021) (lf 6376087579) (lf 3375401)) (node (node (lf 30239321546759) (lf 16913358972) (lf 30239321546759) (lf 30239321546759)) (lf 55530505183301) (lf 1892455) (lf 3162443)))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 1204357) (lf 1204357)) (lf 26940786663433) (lf 8412670172895966150788) (lf 66527500738601)) (node (node (lf 9961593105864873598982) (lf 105562780467216) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 16040583343) (lf 1794243) (lf 1859763)) (node (node (lf 100615985488007) (lf 109962437656616) (lf 100615985488007) (lf 100615985488007)) (lf 16711688373) (lf 14430150867) (lf 3285391)) (node (node (lf 6509830173) (lf 16912449603) (lf 6509830173) (lf 6509830173)) (lf 11732417495893935505438) (lf 16980222109) (lf 3309875))) (node (node (node (lf 13221601413) (lf 3457381) (lf 13221601413) (lf 13221601413)) (lf 483373) (lf 118210990497927) (lf 16980484325)) (node (node (lf 82209907429036952849072136) (lf 105563585773596) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11879702673) (lf 15906480269) (lf 16712130743)) (node (node (lf 10404369013426366930962) (lf 123157382692916) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 12819341499) (lf 1540282755446358038) (lf 3326223)) (node (node (lf 864779649745649808) (lf 15772319828) (lf 864779649745649808) (lf 864779649745649808)) (lf 12819292319) (lf 1843297) (lf 3162431))) (node (node (node (lf 11208417415) (lf 3260783) (lf 11208417415) (lf 11208417415)) (lf 3288702989) (lf 12101532530700077023240) (lf 16040714415)) (node (node (lf 12013756563) (lf 105563719991326) (lf 12013756563) (lf 12013756563)) (lf 12282405043) (lf 16040714383) (lf 2072827)) (node (node (lf 10537361549) (lf 15772074038) (lf 10537361549) (lf 10537361549)) (lf 35738221912093) (lf 123709622493385) (lf 3490079)) (node (node (lf 125905692598437) (lf 126459138850916) (lf 125905692598437) (lf 125905692598437)) (lf 869299194305052832) (lf 55531981545509) (lf 3293509))) (node (node (node (lf 110512261111943) (lf 3187075) (lf 110512261111943) (lf 110512261111943)) (lf 1433647) (lf 630851) (lf 811059)) (node (node (lf 2080563219) (lf 12885426211) (lf 2080563219) (lf 2080563219)) (lf 1396146124410372118) (lf 14027432137) (lf 16779231422)) (node (node (lf 7010483411371519295630) (lf 13423370312) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 106115557073053) (lf 14698569883) (lf 3506473)) (node (lf 56628540137479) (lf 55531042086981) (lf 108202919607636519910162470) (lf 3293515)))) (node (node (node (node (lf 1597587) (lf 3277151) (lf 1597587) (lf 1597587)) (lf 10920940892388331929608) (lf 56630687899719) (lf 909419)) (node (node (lf 96217938927759) (lf 116557896908816) (lf 96217938927759) (lf 96217938927759)) (lf 35737416622121) (lf 7315529805) (lf 16712114405)) (node (node (lf 819742003734659206) (lf 125355600674856) (lf 819742003734659206) (lf 819742003734659206)) (lf 136352328237236) (lf 14430134419) (lf 3416479)) (node (node (lf 6510092321) (lf 123158724870216) (lf 6510092321) (lf 6510092321)) (lf 12953575611) (lf 1135030266031079580) (lf 3506485))) (node (node (node (lf 4764803079) (lf 3408231) (lf 4764803079) (lf 4764803079)) (lf 876591) (lf 127008023044231) (lf 16980484269)) (node (node (lf 6493974569610265067656) (lf 116558702215196) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879686289) (lf 7449747535) (lf 16577781975)) (node (node (lf 120407194837147) (lf 136351522422836) (lf 120407194837147) (lf 120407194837147)) (lf 12819325083) (lf 1108004270019068102) (lf 3211543)) (node (node (lf 811043) (lf 125358687682646) (lf 811043) (lf 811043)) (lf 35738356162593) (lf 6510223393) (lf 3309887))) (node (node (node (lf 2751537159) (lf 3482023) (lf 2751537159) (lf 2751537159)) (lf 7315234853) (lf 114912455614601) (lf 16040960209)) (node (node (lf 434195) (lf 116558836432926) (lf 434195) (lf 434195)) (lf 837769598330101906) (lf 44535523123217) (lf 2056379)) (node (node (lf 52231030448159) (lf 13087801408) (lf 52231030448159) (lf 52231030448159)) (lf 68723570810909) (lf 1008925627905638600) (lf 3227941)) (node (node (lf 125906229502117) (lf 138553766936676) (lf 125906229502117) (lf 125906229502117)) (lf 680003) (lf 13134550210374361710628) (lf 3227975))) (node (node (node (lf 756683911430455428) (lf 3391869) (lf 756683911430455428) (lf 756683911430455428)) (lf 7449485359) (lf 745551) (lf 2056437)) (node (node (lf 3691241495) (lf 14362001443) (lf 3691241495) (lf 3691241495)) (lf 12819292311) (lf 14027432081) (lf 8389599329)) (node (node (lf 855771900802154638) (lf 14362894422) (lf 855771900802154638) (lf 855771900802154638)) (lf 139100905971885) (lf 16980336853) (lf 3244331)) (node (lf 127005338443943) (lf 97926681079912863791333380) (lf 1108016365720846534) (lf 3244369)))) (node (node (node (node (lf 106501) (lf 3375457) (lf 106501) (lf 106501)) (lf 11879653543) (lf 56630687883271) (lf 1958123)) (node (node (lf 783713206245908614) (lf 9664552976) (lf 783713206245908614) (lf 783713206245908614)) (lf 35737416605713) (lf 14027432133) (lf 16980549845)) (node (node (lf 188425) (lf 138549740404776) (lf 188425) (lf 188425)) (lf 1531963) (lf 186922681647172) (lf 3383707)) (node (node (lf 123705863954589) (lf 15772221512) (lf 123705863954589) (lf 123705863954589)) (lf 106115691307167) (lf 53332690034719) (lf 3473719))) (node (node (node (lf 4765048839) (lf 3178861) (lf 4765048839) (lf 4765048839)) (lf 1532077) (lf 8486466157489704943750) (lf 9298226494919463764140)) (node (node (lf 7674638256168252850312) (lf 126454307012636) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7084346957107568115856) (lf 5302181903) (lf 25233924200)) (node (node (lf 981886983952629915) (lf 13087719478) (lf 981886983952629915) (lf 981886983952629915)) (lf 9224227824150620029082) (lf 1108004270018969750) (lf 3408153)) (node (node (lf 29139809902597) (lf 136353804124246) (lf 29139809902597) (lf 29139809902597)) (lf 11806208975238779502624) (lf 15101206689) (lf 3440961))) (node (node (node (lf 4899020805) (lf 3252619) (lf 4899020805) (lf 4899020805)) (lf 12685025453) (lf 119311039013001) (lf 15973843120)) (node (node (lf 696349) (lf 126454441230366) (lf 696349) (lf 696349)) (lf 12685058213) (lf 12396644407632502292496) (lf 8389500989)) (node (node (lf 86441664369572614550798358) (lf 123158187999296) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115557187741) (lf 1117015867454554312) (lf 3162407)) (node (node (lf 1026919682362613892) (lf 138553901154406) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 1728707) (lf 1062975421309026468) (lf 3424585))) (node (node (node (lf 86321394720901) (lf 3211649) (lf 86321394720901) (lf 86321394720901)) (lf 7449468943) (lf 12175328519692063703106) (lf 2056439)) (node (node (lf 5838921751) (lf 1925155) (lf 5838921751) (lf 5838921751)) (lf 9076653868811560468630) (lf 15101206673) (lf 211114555015232)) (node (node (lf 35736342749213) (lf 15302418532) (lf 35736342749213) (lf 35736342749213)) (lf 9298023808193998979228) (lf 16980386005) (lf 3178801)) (node (lf 127005875298439) (lf 125908377215173) (lf 9076870067985174806694) (lf 3473749))))) (node (node (node (node (node (lf 286727) (lf 3473751) (lf 286727) (lf 286727)) (lf 1384489) (lf 125908377182341) (lf 66527500754985)) (node (node (lf 918828892453707908) (lf 92368640737296) (lf 918828892453707908) (lf 918828892453707908)) (lf 11745419407) (lf 1695939) (lf 2056403)) (node (node (lf 100615985488019) (lf 105564391079976) (lf 100615985488019) (lf 100615985488019)) (lf 16711688375) (lf 6107619411) (lf 3227907)) (node (node (lf 53330676293663) (lf 1597547) (lf 53330676293663) (lf 53330676293663)) (lf 34638576148511) (lf 16980287693) (lf 3326257))) (node (node (node (lf 11074084997) (lf 3342691) (lf 11074084997) (lf 11074084997)) (lf 792726454291169416) (lf 127007486189767) (lf 68726792429613)) (node (node (lf 82208726765350394861289480) (lf 92369446043676) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 11879702697) (lf 13758931085) (lf 2040055)) (node (node (lf 32437673631771) (lf 109963242962996) (lf 32437673631771) (lf 32437673631771)) (lf 8254906427) (lf 52232641470535) (lf 3244303)) (node (node (lf 123705863938193) (lf 125358553464916) (lf 123705863938193) (lf 123705863938193)) (lf 12819325087) (lf 52232641437727) (lf 3178813))) (node (node (node (lf 10134610055) (lf 3162479) (lf 10134610055) (lf 10134610055)) (lf 1417261) (lf 12101532530700077023300) (lf 16040911023)) (node (node (lf 679955) (lf 92369580261406) (lf 679955) (lf 679955)) (lf 3959873587) (lf 14027448463) (lf 8389615675)) (node (node (lf 4093878285) (lf 125356540198966) (lf 4093878285) (lf 4093878285)) (lf 35738221977645) (lf 123709622509769) (lf 3244315)) (node (node (lf 88255274378863047984037892) (lf 15772418144) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12953559217) (lf 15504023779) (lf 3178821))) (node (node (node (lf 79791760605864921497911300) (lf 3473785) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 15906349229) (lf 972891882211819656) (lf 1007715)) (node (node (lf 5704687645) (lf 11274616867) (lf 5704687645) (lf 5704687645)) (lf 34638307581975) (lf 123709085573265) (lf 1139548161054703804)) (node (node (lf 87421577519247) (lf 136352327729216) (lf 87421577519247) (lf 87421577519247)) (lf 106115557138605) (lf 12765696389844703002650) (lf 3408169)) (node (node (lf 56628540153895) (lf 138555109113976) (lf 56628540153895) (lf 56628540153895)) (lf 55531042054213) (lf 61029808136231) (lf 3195211)))) (node (node (node (node (lf 1597573) (lf 3162463) (lf 1597573) (lf 1597573)) (lf 26940786647049) (lf 1630279) (lf 57731139051561)) (node (node (lf 87420906365063) (lf 9664225296) (lf 87420906365063) (lf 87420906365063)) (lf 16040452239) (lf 1053962173398220994) (lf 1728691)) (node (node (lf 118208171532423) (lf 116559507521576) (lf 118208171532423) (lf 118208171532423)) (lf 16711590057) (lf 14698586323) (lf 3293443)) (node (node (lf 53330676293661) (lf 16913031292) (lf 53330676293661) (lf 53330676293661)) (lf 11732412989545260630046) (lf 1135030266031145164) (lf 3375413))) (node (node (node (lf 13221798021) (lf 3506533) (lf 13221798021) (lf 13221798021)) (lf 876589) (lf 127007083520135) (lf 15906676941)) (node (node (lf 82209907429036952849055752) (lf 10469531676) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11879686313) (lf 1695823) (lf 2023655)) (node (node (lf 10404369013426501148690) (lf 125356405981236) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12685107355) (lf 1540278906820018198) (lf 3457297)) (node (node (lf 303139) (lf 136353669906516) (lf 303139) (lf 303139)) (lf 12819226783) (lf 6510338129) (lf 3211583))) (node (node (node (lf 13355901063) (lf 3285391) (lf 13355901063) (lf 13355901063)) (lf 7315267629) (lf 12101532530700077006856) (lf 16040911055)) (node (node (lf 14161240211) (lf 10603749406) (lf 14161240211) (lf 14161240211)) (lf 12550840499) (lf 1071971074416623758) (lf 16980599003)) (node (node (lf 12684861595) (lf 136351656640566) (lf 12684861595) (lf 12684861595)) (lf 68723839311917) (lf 136904298930389) (lf 3522847)) (node (node (lf 125906229469349) (lf 15301697636) (lf 125906229469349) (lf 125906229469349)) (lf 1597507) (lf 59930162274341) (lf 3342661))) (node (node (node (lf 110510650499205) (lf 3219847) (lf 110510650499205) (lf 110510650499205)) (lf 3288719399) (lf 745549) (lf 679987)) (node (node (lf 3691175955) (lf 1597475) (lf 3691175955) (lf 3691175955)) (lf 1396149973036613654) (lf 114912724066449) (lf 16779165886)) (node (node (lf 720663361889681550) (lf 14227767363) (lf 720663361889681550) (lf 720663361889681550)) (lf 139101174472877) (lf 15101288661) (lf 3522857)) (node (lf 88858040197222780681601030) (lf 55530505150469) (lf 13208337187768711561254) (lf 3342667)))) (node (node (node (node (lf 106662426886276) (lf 3293535) (lf 106662426886276) (lf 106662426886276)) (lf 10920940892388331913224) (lf 47833655336967) (lf 876643)) (node (node (lf 113810124972175) (lf 117657408552976) (lf 113810124972175) (lf 113810124972175)) (lf 26941189333009) (lf 7315497029) (lf 16712114389)) (node (node (lf 963857191810515078) (lf 126455112319016) (lf 963857191810515078) (lf 963857191810515078)) (lf 136351657132200) (lf 14698569875) (lf 3482023)) (node (node (lf 87046201075363972919820304) (lf 125357748158536) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 106115691372719) (lf 1135026967093543068) (lf 3522869))) (node (node (node (lf 4764852231) (lf 3457383) (lf 4764852231) (lf 4764852231)) (lf 876603) (lf 7896134315035445444742) (lf 15906480301)) (node (node (lf 7674566190327676371080) (lf 117658213859356) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12953460905) (lf 5436465167) (lf 16577781943)) (node (node (lf 120409073901723) (lf 138550545711156) (lf 120409073901723) (lf 120409073901723)) (lf 16845889723) (lf 972895731106496662) (lf 3227927)) (node (node (lf 1351717) (lf 126458199326806) (lf 1351717) (lf 1351717)) (lf 4362592305) (lf 1585320401457250336) (lf 3350935))) (node (node (node (lf 4899020807) (lf 3359091) (lf 4899020807) (lf 4899020807)) (lf 7315365933) (lf 119310502125705) (lf 16040960177)) (node (node (lf 696339) (lf 117658348077086) (lf 696339) (lf 696339)) (lf 1482805) (lf 53331750395977) (lf 16846119099)) (node (node (lf 52228882882575) (lf 109964048269376) (lf 52228882882575) (lf 52228882882575)) (lf 95507501207548606221221916) (lf 1117015867454570708) (lf 3260709)) (node (node (lf 125906229436549) (lf 15435915366) (lf 125906229436549) (lf 125906229436549)) (lf 811075) (lf 13134568226422339960868) (lf 3342663))) (node (node (node (lf 900812293645844612) (lf 3416479) (lf 900812293645844612) (lf 900812293645844612)) (lf 4228243495) (lf 876623) (lf 2007267)) (node (node (lf 5838725143) (lf 15033172003) (lf 5838725143) (lf 5838725143)) (lf 12282290327) (lf 15101206729) (lf 8389599297)) (node (node (lf 855771350710796430) (lf 15033172035) (lf 855771350710796430) (lf 855771350710796430)) (lf 139100905971869) (lf 14698586269) (lf 3260715)) (node (lf 127005875314855) (lf 97926681115943859833552900) (lf 1108016365720846502) (lf 3342673)))) (node (node (node (node (lf 303109) (lf 3440993) (lf 303109) (lf 303109)) (lf 11879653541) (lf 98530627489893313900199942) (lf 1925347)) (node (node (lf 927837190414786694) (lf 136349106503696) (lf 927837190414786694) (lf 927837190414786694)) (lf 35737416572945) (lf 1712333) (lf 16980549813)) (node (node (lf 2214780937) (lf 100067638165556) (lf 2214780937) (lf 2214780937)) (lf 4228358203) (lf 14564368595) (lf 3178761)) (node (node (lf 106113677910161) (lf 136352864600136) (lf 106113677910161) (lf 106113677910161)) (lf 12953575599) (lf 53332690001999) (lf 3506487))) (node (node (node (lf 9597689991) (lf 3195245) (lf 9597689991) (lf 9597689991)) (lf 1925293) (lf 1646665) (lf 1957999)) (node (node (lf 7674638256168252833928) (lf 10469859356) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1466419) (lf 7449862223) (lf 16712130777)) (node (node (lf 981886983818403986) (lf 109963377180726) (lf 981886983818403986) (lf 981886983818403986)) (lf 1548349) (lf 1108003719927611542) (lf 3424537)) (node (node (lf 55528894308389) (lf 138552827412566) (lf 55528894308389) (lf 55528894308389)) (lf 12953575613) (lf 123709555343520) (lf 3473729))) (node (node (node (lf 2751602697) (lf 3375481) (lf 2751602697) (lf 2751602697)) (lf 15906250925) (lf 972891882211819716) (lf 130857723101360)) (node (node (lf 434181) (lf 10604077086) (lf 434181) (lf 434181)) (lf 16443154597) (lf 123709085573321) (lf 1711436586065690684)) (node (node (lf 86441664369572614550798350) (lf 125357211287616) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 139101174472891) (lf 1794139) (lf 3211559)) (node (node (lf 1368103) (lf 16643981419) (lf 1368103) (lf 1368103)) (lf 1859779) (lf 1099004218327990436) (lf 3457353))) (node (node (node (lf 95117487743109) (lf 3309953) (lf 95117487743109) (lf 95117487743109)) (lf 11879702695) (lf 1695949) (lf 2023651)) (node (node (lf 47832446984211) (lf 16643981347) (lf 47832446984211) (lf 47832446984211)) (lf 12953510069) (lf 1728595) (lf 211114554818624)) (node (node (lf 53328528793629) (lf 15435874371) (lf 53328528793629) (lf 53328528793629)) (lf 1564735) (lf 15101239453) (lf 3211569)) (node (lf 819750800968704134) (lf 117111478853765) (lf 66527500755045) (lf 3490133))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3490135) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26940786663461) (lf 7822338331541218279556) (lf 57731273269289)) (node (node (lf 1171471) (lf 98965710602256) (lf 1171471) (lf 1171471)) (lf 16040452263) (lf 1794255) (lf 2056371)) (node (node (lf 118208171532435) (lf 11274838056) (lf 118208171532435) (lf 118208171532435)) (lf 16711606441) (lf 5839151123) (lf 3252619)) (node (node (lf 2214830097) (lf 16643981379) (lf 2214830097) (lf 2214830097)) (lf 34638307647519) (lf 14295867549) (lf 3162419))) (node (node (node (lf 13221568645) (lf 3375461) (lf 13221568645) (lf 13221568645)) (lf 385069) (lf 113812943986823) (lf 13429720636300764741676)) (node (node (lf 82209907356971112272592904) (lf 98966515908636) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 106114751783057) (lf 1941709) (lf 16712130791)) (node (node (lf 50031738740763) (lf 116560312827956) (lf 50031738740763) (lf 50031738740763)) (lf 3959840795) (lf 52232641372183) (lf 3260687)) (node (node (lf 123708011454621) (lf 126458065109076) (lf 123708011454621) (lf 123708011454621)) (lf 105015642808479) (lf 12913153249393756454942) (lf 3244349))) (node (node (node (lf 11208351879) (lf 3211631) (lf 11208351879) (lf 11208351879)) (lf 3288703013) (lf 12101424440460528091144) (lf 1958095)) (node (node (lf 1812127763) (lf 98966650126366) (lf 1812127763) (lf 1812127763)) (lf 3691405331) (lf 16040714439) (lf 8255135803)) (node (node (lf 10478020867438799962124) (lf 126456051843126) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 35738221977629) (lf 136904298930391) (lf 3522845)) (node (node (lf 88255274414894044026257412) (lf 136354475212896) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 12953559201) (lf 1053968771944571074) (lf 3195205))) (node (node (node (lf 92918464454791) (lf 3506553) (lf 92918464454791) (lf 92918464454791)) (lf 15906218125) (lf 972891882211803272) (lf 1007667)) (node (node (lf 10182981059645553131524) (lf 12080021539) (lf 10182981059645553131524) (lf 10182981059645553131524)) (lf 1396149973036711974) (lf 14027448465) (lf 16779231470)) (node (node (lf 105014032031887) (lf 138551351017536) (lf 105014032031887) (lf 105014032031887)) (lf 106115557138589) (lf 2056411) (lf 3424553)) (node (lf 56627600613383) (lf 46734143692805) (lf 13208364209916567371846) (lf 3244363)))) (node (node (node (node (lf 1204359) (lf 3211615) (lf 1204359) (lf 1204359)) (lf 10920940892388331929636) (lf 47834058006599) (lf 66527500509225)) (node (node (lf 96216999387271) (lf 13087408144) (lf 96216999387271) (lf 96216999387271)) (lf 8781505959783715618958) (lf 1679437) (lf 9224480056518695862450)) (node (node (lf 118209782210711) (lf 117659019165736) (lf 118209782210711) (lf 118209782210711)) (lf 16711688361) (lf 14295916691) (lf 3326211)) (node (node (lf 4362346513) (lf 116561655005256) (lf 4362346513) (lf 4362346513)) (lf 106115691405495) (lf 1008926177527169180) (lf 3391797))) (node (node (node (lf 1105927) (lf 3539301) (lf 1105927) (lf 1105927)) (lf 385059) (lf 127008023109831) (lf 15906676909)) (node (node (lf 97316511015049) (lf 13087506460) (lf 97316511015049) (lf 97316511015049)) (lf 106114751766673) (lf 5436465223) (lf 2023639)) (node (node (lf 87421711769747) (lf 126455917625396) (lf 87421711769747) (lf 87421711769747)) (lf 16845873339) (lf 1540282755446259734) (lf 3522833)) (node (node (lf 319523) (lf 138552693194836) (lf 319523) (lf 319523)) (lf 7084410014100092207262) (lf 53332689952801) (lf 3244351))) (node (node (node (lf 13356032135) (lf 3309935) (lf 13356032135) (lf 13356032135)) (lf 4094009381) (lf 114912455614661) (lf 16040911023)) (node (node (lf 945853788618670227) (lf 13087522846) (lf 945853788618670227) (lf 945853788618670227)) (lf 12148170899) (lf 1712209) (lf 16980598971)) (node (node (lf 846764701413228684) (lf 138550679928886) (lf 846764701413228684) (lf 846764701413228684)) (lf 68723839311901) (lf 136903762026697) (lf 3211553)) (node (node (lf 125905424130181) (lf 15772450916) (lf 125905424130181) (lf 125905424130181)) (lf 565315) (lf 13134568226422340206660) (lf 3162439))) (node (node (node (lf 110512261111941) (lf 3244411) (lf 110512261111941) (lf 110512261111941)) (lf 4228259887) (lf 876621) (lf 1666398938913718322)) (node (node (lf 5838659603) (lf 13422362659) (lf 5838659603) (lf 5838659603)) (lf 11437260579116744491030) (lf 15101206733) (lf 16510730430)) (node (node (lf 855771900802187414) (lf 14228676692) (lf 855771900802187414) (lf 855771900802187414)) (lf 139101174472861) (lf 16980386011) (lf 3162411)) (node (lf 88859811084653856798556166) (lf 55531042021381) (lf 13208364209916567142438) (lf 3178833)))) (node (node (node (node (lf 73733) (lf 3318163) (lf 73733) (lf 73733)) (lf 97318121824421) (lf 56629748359175) (lf 1007723)) (node (node (lf 113811198713999) (lf 123154966773776) (lf 113811198713999) (lf 113811198713999)) (lf 35737416605737) (lf 5167947789) (lf 16712114357)) (node (node (lf 963870385950048390) (lf 11275165736) (lf 963870385950048390) (lf 963870385950048390)) (lf 136352328237224) (lf 8043744303020015894674) (lf 3514795)) (node (node (lf 88521357631633) (lf 126457259802696) (lf 88521357631633) (lf 88521357631633)) (lf 106115691372703) (lf 1135030265628426396) (lf 3359031))) (node (node (node (lf 2617434119) (lf 3506535) (lf 2617434119) (lf 2617434119)) (lf 10994736881380318609442) (lf 8486430125394151096454) (lf 139104127590573)) (node (node (lf 7674638247921714299016) (lf 123155772080156) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879653521) (lf 6375989319) (lf 16577650871)) (node (node (lf 837756402579759250) (lf 105565330604086) (lf 837756402579759250) (lf 837756402579759250)) (lf 12550824091) (lf 1108004270019068054) (lf 3277079)) (node (node (lf 29140078370853) (lf 14362173526) (lf 29140078370853) (lf 29140078370853)) (lf 4362575905) (lf 15101272273) (lf 3375425))) (node (node (node (lf 40134925950983) (lf 3391859) (lf 40134925950983) (lf 40134925950983)) (lf 7315234829) (lf 119311039013061) (lf 16040730801)) (node (node (lf 237573) (lf 123155906297886) (lf 237573) (lf 237573)) (lf 4094074917) (lf 53331750363153) (lf 2072701)) (node (node (lf 52231030431759) (lf 116561118134336) (lf 52231030431759) (lf 52231030431759)) (lf 95509714816837451367415836) (lf 1117012018962530504) (lf 3309861)) (node (node (lf 810742502202318980) (lf 15772467302) (lf 810742502202318980) (lf 810742502202318980)) (lf 1614019) (lf 1099008066820260036) (lf 3375433))) (node (node (node (lf 42333143965709) (lf 3383707) (lf 42333143965709) (lf 42333143965709)) (lf 7449468967) (lf 745539) (lf 2007251)) (node (node (lf 3691175943) (lf 15301640227) (lf 3691175943) (lf 3691175943)) (lf 16577388711) (lf 123709085524113) (lf 8389402689)) (node (node (lf 1318945) (lf 15033983072) (lf 1318945) (lf 1318945)) (lf 139100905906333) (lf 16980336797) (lf 3309867)) (node (lf 127004935774343) (lf 117111747322053) (lf 1108012517094375590) (lf 3375445)))) (node (node (node (node (lf 565253) (lf 3490145) (lf 565253) (lf 565253)) (lf 97318121808009) (lf 98531217785703672605851654) (lf 2056427)) (node (node (lf 927837191354310790) (lf 138548129792016) (lf 927837191354310790) (lf 927837191354310790)) (lf 11215908654132681343016) (lf 15906513101) (lf 16443547861)) (node (node (lf 270345) (lf 105565196386356) (lf 270345) (lf 270345)) (lf 4094124083) (lf 14564368581) (lf 3178765)) (node (node (lf 123705863954577) (lf 138551887888456) (lf 123705863954577) (lf 123705863954577)) (lf 12953575583) (lf 53332690001951) (lf 3522871))) (node (node (node (lf 10134560903) (lf 3244397) (lf 10134560903) (lf 10134560903)) (lf 1532079) (lf 44535120453701) (lf 1648378493627121710)) (node (node (lf 188435) (lf 136349911810076) (lf 188435) (lf 188435)) (lf 3691421747) (lf 6375989263) (lf 136905708437720)) (node (node (lf 981886983952621714) (lf 116560447045686) (lf 981886983952621714) (lf 981886983952621714)) (lf 35738222026781) (lf 123709622509781) (lf 3473689)) (node (node (lf 55528088969221) (lf 125359358771296) (lf 55528088969221) (lf 55528088969221)) (lf 106115691421857) (lf 1859683) (lf 3506497))) (node (node (node (lf 4899086345) (lf 3408249) (lf 4899086345) (lf 4899086345)) (lf 12684992677) (lf 7969930299079227113608) (lf 130857723101360)) (node (node (lf 696325) (lf 15771877406) (lf 696325) (lf 696325)) (lf 1098981675319574692) (lf 14027448521) (lf 16980599021)) (node (node (lf 86441664369572614550765582) (lf 126456722931776) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 103916399665309) (lf 6376087635) (lf 3260711)) (node (node (lf 30239724216359) (lf 16644923512) (lf 30239724216359) (lf 30239724216359)) (lf 1613893) (lf 9003074083391570215076) (lf 3490121))) (node (node (node (lf 112709673787525) (lf 85771570872336) (lf 112709673787525) (lf 112709673787525)) (lf 12819243183) (lf 1679555) (lf 2023635)) (node (node (lf 47832447049751) (lf 16912449571) (lf 47832447049751) (lf 47832447049751)) (lf 12282405033) (lf 5839167571) (lf 3162371)) (node (node (lf 2214846481) (lf 15436636262) (lf 2214846481) (lf 2214846481)) (lf 35738356244535) (lf 16980385997) (lf 3244337)) (node (lf 1035923583082487942) (lf 125907571875973) (lf 57731273498697) (lf 3539285))))) (node (node (node (node (node (lf 1106053) (lf 3539287) (lf 1106053) (lf 1106053)) (lf 22542605918217) (lf 8412634141899923931268) (lf 66527500738633)) (node (node (lf 9961593105863934074886) (lf 100065222246416) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12819226767) (lf 1925327) (lf 1859795)) (node (node (lf 118209782145171) (lf 13087604776) (lf 118209782145171) (lf 118209782145171)) (lf 12953493673) (lf 6107586579) (lf 3260675)) (node (node (lf 4362346525) (lf 16644595832) (lf 4362346525) (lf 4362346525)) (lf 11732417495893935570990) (lf 16980287645) (lf 3277107))) (node (node (node (lf 11074117765) (lf 3391845) (lf 11074117765) (lf 11074117765)) (lf 368675) (lf 127008023060679) (lf 13429788191944845393964)) (node (node (lf 82209907429028706310520840) (lf 100066027552796) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 12953460911) (lf 1679501) (lf 16712130775)) (node (node (lf 10404368998033204142098) (lf 117659824472116) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 94905178124558541550665754) (lf 1540282755446358086) (lf 3293455)) (node (node (lf 123708011454609) (lf 14227955796) (lf 123708011454609) (lf 123708011454609)) (lf 12819292335) (lf 12913148743045081579550) (lf 3309885))) (node (node (node (lf 13355835527) (lf 3244399) (lf 13355835527) (lf 13355835527)) (lf 4094042157) (lf 12101532526851584983048) (lf 1958063)) (node (node (lf 10403111059) (lf 100066161770526) (lf 10403111059) (lf 10403111059)) (lf 92484965266054652776169490) (lf 13893165199) (lf 13946297033705294348346)) (node (node (lf 10805813403) (lf 12214689846) (lf 10805813403) (lf 10805813403)) (lf 68723839311925) (lf 136903762043081) (lf 3359007)) (node (node (lf 95119098552453) (lf 138553498501216) (lf 95119098552453) (lf 95119098552453)) (lf 12953460897) (lf 1876069) (lf 3227973))) (node (node (node (lf 110510650499207) (lf 3539321) (lf 110510650499207) (lf 110510650499207)) (lf 8707709976289488437388) (lf 647245) (lf 811091)) (node (node (lf 1237015) (lf 12214255651) (lf 1237015) (lf 1237015)) (lf 1396149973036711958) (lf 123709085556937) (lf 137455464202430)) (node (node (lf 105014031999119) (lf 13422362691) (lf 105014031999119) (lf 105014031999119)) (lf 139101174472885) (lf 1794203) (lf 3457321)) (node (lf 56628540203047) (lf 55530236715013) (lf 13208364209916567371814) (lf 3260747)))) (node (node (node (node (lf 1597575) (lf 3244383) (lf 1597575) (lf 1597575)) (lf 10920940888539839889416) (lf 56630151028807) (lf 893035)) (node (node (lf 113809185431687) (lf 109960827043856) (lf 113809185431687) (lf 113809185431687)) (lf 1450033) (lf 5436448837) (lf 16980582645)) (node (node (lf 118209782145159) (lf 123156577386536) (lf 118209782145159) (lf 118209782145159)) (lf 105565331554472) (lf 14698602707) (lf 3350935)) (node (node (lf 6509830161) (lf 117661166649416) (lf 6509830161) (lf 6509830161)) (lf 106115691405471) (lf 1135030266031145116) (lf 3473717))) (node (node (node (lf 2617319431) (lf 3359079) (lf 2617319431) (lf 2617319431)) (lf 483375) (lf 118211393151111) (lf 16980484301)) (node (node (lf 97317584773257) (lf 109961632350236) (lf 97317584773257) (lf 97317584773257)) (lf 12953460909) (lf 6376005711) (lf 2023607)) (node (node (lf 102815008792731) (lf 12080472116) (lf 102815008792731) (lf 102815008792731)) (lf 12819325107) (lf 119311441649815) (lf 3277077)) (node (node (lf 417827) (lf 123159664394326) (lf 417827) (lf 417827)) (lf 1581121) (lf 6510338081) (lf 3277119))) (node (node (node (lf 1122313) (lf 3342703) (lf 1122313) (lf 1122313)) (lf 3020201997) (lf 119311039013063) (lf 16040714415)) (node (node (lf 237587) (lf 109961766567966) (lf 237587) (lf 237587)) (lf 12550856883) (lf 53331750412361) (lf 2056411)) (node (node (lf 1302559) (lf 12885450816) (lf 1302559) (lf 1302559)) (lf 68723570810925) (lf 136904298930377) (lf 3178789)) (node (node (lf 99517413499013) (lf 136354743648356) (lf 99517413499013) (lf 99517413499013)) (lf 581699) (lf 13134568226422340206628) (lf 3211591))) (node (node (node (lf 110512261177481) (lf 3375485) (lf 110512261177481) (lf 110512261177481)) (lf 3288719375) (lf 647235) (lf 2023669)) (node (node (lf 2080563207) (lf 14227767331) (lf 2080563207) (lf 2080563207)) (lf 12819292327) (lf 123709085556881) (lf 137455464202430)) (node (node (lf 855771900802187406) (lf 14362001475) (lf 855771900802187406) (lf 855771900802187406)) (lf 103915996946589) (lf 15101288605) (lf 3195179)) (node (lf 88859811120685952352403462) (lf 97926090784102505085681668) (lf 131407143297191) (lf 3211601)))) (node (node (node (node (lf 4630585349) (lf 3342687) (lf 4630585349) (lf 4630585349)) (lf 11342766245) (lf 56630687948871) (lf 1941739)) (node (node (lf 113810124955783) (lf 126453501706256) (lf 113810124955783) (lf 113810124955783)) (lf 26941055115281) (lf 7315496973) (lf 16980549861)) (node (node (lf 270359) (lf 136350717116456) (lf 270359) (lf 270359)) (lf 136352328220840) (lf 1744981) (lf 3547567)) (node (node (lf 106113677910173) (lf 13422649416) (lf 106113677910173) (lf 106113677910173)) (lf 12953575607) (lf 53332690034775) (lf 3408183))) (node (node (node (lf 4764917767) (lf 3539303) (lf 4764917767) (lf 4764917767)) (lf 1433773) (lf 8486466154191170060422) (lf 130307497500845)) (node (node (lf 7674638256168252850316) (lf 125354795368476) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12953460881) (lf 7449731143) (lf 2039929)) (node (node (lf 981871590655615122) (lf 12214362166) (lf 981871590655615122) (lf 981871590655615122)) (lf 16845856923) (lf 9076770979996205891734) (lf 3375385)) (node (node (lf 55528357437477) (lf 15772336214) (lf 55528357437477) (lf 55528357437477)) (lf 4362477601) (lf 15101272225) (lf 3408193))) (node (node (node (lf 2751537157) (lf 3539315) (lf 2751537157) (lf 2751537157)) (lf 11879686309) (lf 114912455598217) (lf 15973843152)) (node (node (lf 434205) (lf 125354929586206) (lf 434205) (lf 434205)) (lf 1387141674136125476) (lf 12396576851988690042896) (lf 8389615677)) (node (node (lf 86441664234464075638292494) (lf 117660629778496) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 106115557187765) (lf 1117015867454570696) (lf 3326245)) (node (node (lf 1026915284316102788) (lf 136354877866086) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 1630403) (lf 1099008066820260004) (lf 3408201))) (node (node (node (lf 9887797121271134789636) (lf 3178881) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 7449600047) (lf 876635) (lf 2007219)) (node (node (lf 5838659591) (lf 15435874339) (lf 5838659591) (lf 5838659591)) (lf 105015642742935) (lf 14027399313) (lf 8120967233)) (node (node (lf 2214846493) (lf 15301640259) (lf 2214846493) (lf 2214846493)) (lf 9298023808194401697948) (lf 15101239501) (lf 3326251)) (node (lf 127005875364007) (lf 125907840344261) (lf 1108016365720617126) (lf 3391829)))) (node (node (node (node (lf 4630814725) (lf 3514795) (lf 4630814725) (lf 4630814725)) (lf 11342749833) (lf 98531217821735768159698950) (lf 1941613)) (node (node (lf 44531361898505) (lf 86871887822876) (lf 44531361898505) (lf 44531361898505)) (lf 11215841098488869093392) (lf 1679557) (lf 16443547829)) (node (node (lf 153933775552520) (lf 12080144436) (lf 153933775552520) (lf 153933775552520)) (lf 8254890043) (lf 1098997070630109380) (lf 3244301)) (node (node (lf 123708011454623) (lf 117661971955796) (lf 123708011454623) (lf 123708011454623)) (lf 105015911309471) (lf 53332689936415) (lf 3440955))) (node (node (node (lf 11208302727) (lf 3309933) (lf 11208302727) (lf 11208302727)) (lf 1925295) (lf 40136939708425) (lf 1958119)) (node (node (lf 221203) (lf 138548935098396) (lf 221203) (lf 221203)) (lf 3959857203) (lf 14027448519) (lf 2056315)) (node (node (lf 1286173) (lf 117659958689846) (lf 1286173) (lf 1286173)) (lf 68723839311931) (lf 119311441764553) (lf 3490073)) (node (node (lf 55528894341157) (lf 126458870415456) (lf 55528894341157) (lf 55528894341157)) (lf 12953575601) (lf 6913040483) (lf 3522881))) (node (node (node (lf 40134926016521) (lf 3424633) (lf 40134926016521) (lf 40134926016521)) (lf 11611185293) (lf 936859236700815496) (lf 15973613744)) (node (node (lf 696373) (lf 136350046027806) (lf 696373) (lf 696373)) (lf 1499191) (lf 114912858284177) (lf 16980549869)) (node (node (lf 105014166282395) (lf 12885778496) (lf 105014166282395) (lf 105014166282395)) (lf 139100906021045) (lf 8255168603) (lf 3309863)) (node (node (lf 56628003282983) (lf 16912449643) (lf 56628003282983) (lf 56628003282983)) (lf 46734412161093) (lf 1099008066820014244) (lf 3539273))) (node (node (node (lf 95118293082253) (lf 86871082516496) (lf 95118293082253) (lf 95118293082253)) (lf 16040468655) (lf 1794253) (lf 2023603)) (node (node (lf 47832446984199) (lf 98967321215016) (lf 47832446984199) (lf 47832446984199)) (lf 16711606453) (lf 6107603027) (lf 3187075)) (node (node (lf 4362346527) (lf 876611) (lf 4362346527) (lf 4362346527)) (lf 35738356211759) (lf 15101173917) (lf 3260721)) (node (lf 1035927981128999046) (lf 125908377247941) (lf 57731273498665) (lf 3359063))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14a2363c6150d8d 0x97c0a649e589fa 0xe6c12049e784ba 0x21cc41349e98722) (w 0x1c643ff852c93d7 0x16744f6c11f0e6e 0x27c62ce852c93df 0x1ffa4f9c6ad0a61)) (q (w 0x27de3ea89f590ea 0x27e62f5866905d1 0x1c4c38a88330f36 0x78c2968803100a) (w 0x1e52389c4110c0a 0x27ee39b871590ea 0x177a438c87310e1 0x1b922ecc5d90ce6))) (q (q (w 0x1cda2efc67d0d06 0x19ac29449fd93ea 0x280615e82e693ff 0x1ab429a4a0381fa) (w 0x87e10f82dc940b 0x14aa503c12d0299 0x282e27e8a0981fa 0x14ce299867d0a71)) (q (w 0xfec28f4a0d8842 0x27c607989f0941f 0x284614082ef0401 0x24aa3aec84b0eb9) (w 0x268a509c9330c52 0x278a50ac9ad0c52 0x238250bc6950d36 0x28664e38965033e)))) (q (q (q (w 0xe3e1c783990481 0x24921ccc5bf0bc9 0x286e49889230a9a 0x258c4a9854d12a9) (w 0x1ffc43a87f4943b 0x287e323828c8fff 0x19b2510c86b0fc5 0x1af2429c71910a6)) (q (w 0x1a4c35e4a238d1e 0x289e1d58240944b 0x1ba2514c6a50d79 0x21444014a2b873a) (w 0x199c2e84a2d9066 0x28c643987f6945f 0x2072519c6290ba9 0x109c29b481d903e))) (q (q (w 0x28de36486e2946b 0x14e635684290a71 0x26f2384c7090e49 0x13cc23147258bf6) (w 0x28ee38a87b49473 0xb9251ec5610b65 0x1a3c4994a3f8f2a 0x1a143714a418d2a)) (q (w 0x1a644d54a438cee 0x1a644924a458d1e 0x20543f44a478d36 0x292611a84790eea) (w 0x1864525c6470481 0x19641ad836b149b 0x10a40094a4f8dc6 0x294e323865894a3))))) (q (q (q (q (w 0x1c3c3bb4a558c52 0xe740b84777846a 0xe9c318824094af 0x21643994a598742) (w 0x118424c84628e67 0x297612b824094b7 0x4a3c6c8730f19 0x207c3c84987930e)) (q (w 0x21443fc47918ff6 0xe841204a5f9052 0x288e3518a228743 0x29423fdc81f0ff5) (w 0x218442f4a5187ae 0x298643a882e90bf 0x1dd411a4a63904a 0x2996098816a8eeb))) (q (q (w 0x295a533c4a10cad 0x23340094a57833e 0x29a62b2868c919b 0x1d963b288610f71) (w 0x1a32535c3f90bb5 0x153435e4a6d8da6 0x1f6643087d894df 0x1b92538c2190cbd)) (q (w 0x21643814a738d92 0x29de002877114eb 0x29e61af83710481 0x11e40028a750fc9) (w 0x29ee15e82d694eb 0x29f63fb88730fad 0x2ca53fc2bd05c9 0xdd41204a818102)))) (q (q (q (w 0x6ec2e84a8386c2 0x1c36387870c950b 0x1732387c2cd0199 0x1fdc41385190cce) (w 0xb3c34647118e22 0x209e40f88048fef 0x1b2c3464a878f36 0x256c1f189529513)) (q (w 0x2a3637a89349517 0x1752547c6910d79 0x18cc2454a918c56 0xf5c32f8659097e) (w 0x7ec12082191527 0x187436786d10502 0x13435286e50dda 0xbbc3764a958bde))) (q (q (w 0x197c12d8656952f 0x1a9454b8a949533 0x150435e4a958bde 0x2a1c2964a978d26) (w 0x195c54c86389537 0x2a7e37a8954953b 0xba2550c6d10481 0xaf42968aa3950e)) (q (w 0x12fc32f4aa581f2 0x27be07989ee954f 0x2aa644581951155 0x1f72555c28f0cbd) (w 0x1da63b487dd903e 0x14623a0c7170e81 0x3644524aad87c6 0x1c143818004955f)))))) (q (q (q (q (q (w 0x1c1638c8a3e8e07 0x111a51fc6910ba9 0x127431c4ab194fa 0x111a559c6590cbe) (w 0x4bc0b64ab58c16 0x2ae602d811e956f 0x2ad255dc50f14d9 0xf8c4954ab580c2)) (q (w 0x1c5c3b54abd9246 0x1e7638b879c8ed7 0x1e4a55fc1f10481 0x29dc11a47178e2e) (w 0x1dc63b882348f27 0x111a53bc66905c9 0x1f9423c4ac180c2 0xd5e1ab82408fcb))) (q (q (w 0x2b0e1b7835d0481 0x1b92562c9611152 0x18a42eb4ac78d9e 0x18bc24d86569593) (w 0x2b3606c88ae9597 0x1ca567c9eb0ec5 0x21443ed4ad18046 0x2aba569c73d0fb7)) (q (w 0x3241684ad581be 0x2b6603f826695af 0x175a56dc2bb05b9 0x3c41754add8c6a) (w 0x6440c488a895bf 0x2b8e4fd811e95c3 0x1bf637f86fd0009 0x1a4452081bb13a1)))) (q (q (q (w 0x1d9e42887668dff 0x37c4994ae58e7a 0x2ba64fe852a95cf 0xaf4575caa30a55) (w 0xe5c3734aed81f2 0x290606f8a4095df 0x224a550c61d1541 0x3d408f4af180b6)) (q (w 0x27be0c089ee95e7 0xce239dc8610e75 0xe041754861859e 0x2bde36486e695eb) (w 0x2be64ab8303127d 0xba257dc0f3118d 0x19ac1744afd857a 0x100c2ed4aff8a56))) (q (q (w 0x2c0e030811e9603 0x83a582c3a90ddd 0xba2583c1bb0c16 0x3c438cc7190f2a) (w 0x2c2603f80b68f2b 0x2da585cad3023d 0x1844614b0d8562 0x1844c74b0f919e)) (q (w 0x2c4e0308b069623 0x240a58ac3a30ddd 0x1d820f9c93503e6 0x142429a4b1790ea) (w 0xcdc19a868c9633 0x11e4510880c9637 0x1b4458a4a218b4e 0x26e141809a963b))))) (q (q (q (q (w 0x14aa1a8c3511151 0xbb61768b1f950e 0xde21abc36306ad 0x26821bbc3770472) (w 0x1da4223437981be 0x1da603083e30422 0x147a590c76b0419 0x19a42e74b238a12)) (q (w 0x197c24e8658964b 0x3c45718ade964f 0x10b421185509653 0x2cb603082109657) (w 0x2cbe29586670bc9 0x2e2598c0d9114d 0x29f42254b338122 0x2cd6287853094fb))) (q (q (w 0x1ad408385110a6d 0x2ce60838986966f 0x2cee030805b111d 0x1a4c59ecad51249) (w 0xd641b48240967f 0x1f1643587c486b3 0x17aa5a0ca2d0a55 0x13cc2324b438cce)) (q (w 0x2d1e01581d6968b 0x17ca4fbc9f7088d 0x159c09d4b498b86 0x207c41a85ea9697) (w 0x14ac17688050cd2 0x201652f85cc85db 0x20ca52fc61f0dc5 0x13842dd483390a2)))) (q (q (q (w 0x20be58b882e969b 0x17e258bc7ff0a31 0x21444144b4f8816 0xa36048828c9053) (w 0x17aa5a1cb430a55 0x4bc19c4b518816 0x2c6629e8b1896a7 0x26525aac3390481)) (q (w 0x7ea5abc60d0c06 0xa0417b8b598092 0x2d7631486e296b7 0x2d7e4d284fd1365) (w 0x1b9a52ec27d14b9 0x1aac2fc8b618d02 0x2d9631f86e496c7 0x20a5b3c4f30cbd))) (q (q (w 0x1c340024b698952 0x2dae0f189d68e1b 0x2db62e186b10be9 0x2bba5b7c05f0895) (w 0xbb2577c6710cde 0x2440b84b718822 0x2dd604580b896e7 0x1b9a1d0c3a70741)) (q (w 0x16fc2f34b778c76 0x2dee1bd8b7696f3 0x1efa196c32d0d19 0x16fc2f547bf8f82) (w 0x132a5bfc41116fb 0x2a843734b818126 0x18ac1fb85d49707 0xdac1ad8240970b))))))) (q (q (q (q (q (q (w 0x2e262e185f0970f 0x229a3a5c7c10e95 0x2a825c5c94d069a 0x2e3637686e90c8e) (w 0x2e3e4ec834d1171 0xb9c5c8c37b0dd1 0x2e5633286bf1727 0x18fc58e8a271719)) (q (w 0x3f44a64a278d56 0x1a042ee4b9791c2 0x9041d186e89733 0x19e43764b9b9542) (w 0xf8c4e846eb8dd6 0x97c0eb46ed933a 0x11404d4b9d804e 0x10e61eb84388137))) (q (q (w 0x171221ac3d70869 0xf5c21945c587b6 0x14561ec85148867 0x1012204c3d50811) (w 0xf54203440587aa 0x28362a18a0c880f 0x18e221bc3d7086d 0x1a9c54b46398c2e)) (q (w 0x1bfe34786fe952f 0x189a56bc33515ad 0x183c31246278c1e 0x7ae0d681ea8c4b) (w 0x7b20f7c1ad03dd 0x6bc16341ed835a 0xfce1e683f2858f 0x106a1f8c3cd07e1)))) (q (q (q (w 0xf3c20f441b879e 0x10761e7841c883f 0x18f20e0c1ab0381 0xf341f7463d8c22) (w 0x170630985c087df 0x7120e1c1ab0385 0x42c29c41c58356 0x29ae34e8a6a8a73)) (q (w 0x2c0256ec69715b9 0x17f45bf4b018d3a 0x2e7e07e8af496ff 0x1da2549c23b1525) (w 0x1a5459f47698c16 0x1c2e3858004967f 0x12380c7010009 0x1db411a40058e0e))) (q (q (w 0x1db63b782348e0f 0xb1a11ac7730469 0x1e24163476f8f0e 0xb1e3c282c68ee7) (w 0xc9a3c2c79f064d 0x1f8423c43278f42 0x1e263f184788f0f 0x11e23cfc7e708f1)) (q (w 0x1fac23c47a18fd2 0x158e404856288f3 0x19b22e0c8230b81 0x215c33647e190aa) (w 0x1b1e43686c68cdb 0x158a3a3c8750e8d 0x21cc3f0456390ea 0x1cae428872a8fc3))))) (q (q (q (q (w 0x1d2239fc81f0e7d 0x1f043a24749903e 0x1cb63e0872c8e8b 0x1ea2193c7c1064d) (w 0x21a43ac47a990d2 0x1f0643487cc8eb3 0x210a3e6c8691015 0x21a438347e390d2)) (q (w 0xb1e43482c68e0f 0x20ea3c3c8690f0d 0x21ac38047e790d6 0x1db6435876c8e03) (w 0x1d423c4c86b0f11 0x21643e3475190b2 0x1f4642c87d08f8f 0x21223a9c84b0ea5))) (q (q (w 0x212c3bf47e99096 0x1642580048eff 0x1e7a11ac84b0469 0x2054393479f9096) (w 0x1f2640a87c88e4f 0x1c2a3f5c8151025 0x20543d0470b902a 0x1ca63d987288f43)) (q (w 0x1e0a3abc7b30ead 0x120c00947838f66 0xf661ec80128907 0x4a1eac3d50025) (w 0x260c00947b391d6 0xf2e1e580129013 0x4a1ebc3d70025 0x11f400943db87b6)))) (q (q (q (w 0x1226244801288fb 0x4a405c9070025 0x25a4009481392f2 0x207e4b68012902b) (w 0x4a411c9510025 0x25c4009483b9316 0x212649c80129087 0x4a425c97d0025)) (q (w 0x2484009485192ea 0x215e446801290ab 0x122a009c8ad0025 0x2c24540118022) (w 0x3e007848a8017 0xee2245c1b10b81 0x17061c08a031476 0x21661a28347117d))) (q (q (w 0x21a630686091325 0x21ae27983f908c9 0x261a436c02303ad 0x2774005800f0022) (w 0x21d64f585ce90e7 0x22361c080fd05cd 0xb9a456c6b30be9 0x13b432b48eb8f3a)) (q (w 0x124c52449078c56 0x173c2e8860f0496 0x248c208892c9243 0x254631f86589273) (w 0x29cc37482890759 0xe0449d49698d92 0x181c495496d919e 0x181c4ce49719246)))))) (q (q (q (q (q (w 0xd142e0497593a2 0x18b40f88aa0868b 0x18fc4a886e70be6 0x2ea2e0c5c30d56) (w 0x1f0c1f7497984ca 0x140427f8a7492fb 0x262e59282e69307 0x28ee0ef81e50f25)) (q (w 0x902524c6c90dd1 0x2ea152c2ad054a 0x6cc5ce8213009e 0x3ac3814b258406) (w 0x31606281269743 0x2d4a093c1e316f1 0xb8c1084ba38596 0x18ec3724ba5823e))) (q (q (w 0x2ea61618792974f 0x2eae0d681ab0419 0xb3428881050199 0x252415240cd825a) (w 0x1d045d24bad910e 0x1439a4ba58ed6 0x3d43864baf8202 0x2ec608f80dd01a6)) (q (w 0x2ec402b80510e19 0xb141734bb381a6 0x252a5dbc0eb176b 0x1ab45244bb985f6) (w 0x2ef630f8a369777 0xf341e989770b9a 0xe5c1ce88c6977f 0x2f0e33582e69783)))) (q (q (q (w 0x2eea5e2c1b305b9 0x143974bc7873a 0x2f2625180828e5f 0xfba5e5c0f1023d) (w 0x2f362e685cf037a 0x2f3e44481951151 0x27ca5e8c1e30bd5 0x15c44394bd38842)) (q (w 0x1c2a5eaca37094a 0x444114bd7819e 0x83a5ecc00b001e 0x6bc0d582e90236) (w 0x46e3b5879d035a 0x2f6e03083e30895 0x2f7603c806b0175 0xf225bac06716e9))) (q (q (w 0xbec4534bdf873a 0x2f8e0c48ae117c3 0x2c275807d0175 0x144428783d900d6) (w 0x17bc299853b0ab2 0x22c049828303fa 0xea417c81710dde 0x47a03ec6ad021a)) (q (w 0x23d22f7c05101de 0x2f960d581b10b9e 0x21fa5d0c0f51741 0xb9a5f3c1a1032e) (w 0x1d2c0ac4be981e2 0x2fb63d1835297d7 0x2fbe06e80d30e05 0xc6c1c482350f5d))))) (q (q (q (q (w 0x1ebe2df81ee846b 0x102c213839913b1 0x2fce1bd83c897e3 0x2fd60e2870b0ea9) (w 0x2fde5ee8b75130d 0x283a5fcc57310e5 0x42c4c34bfb8d42 0x43c59c4bfd820a)) (q (w 0xf441e685189673 0x30063188a3697ff 0x300e11582310541 0x2eea602c0ef14e9) (w 0x28dc3188c0793d2 0xb7416483149813 0x47c01a820e9817 0x30363b5874100a2))) (q (q (w 0x22a2607c63113d1 0xea45dd4c1181b2 0x30560cb8bde9827 0xa8431387e70ef5) (w 0x189a60bc24b0922 0x83a60cc7871072 0xa841f7826b00ae 0x210441f87830f92)) (q (w 0x92c2e584930c4e 0x30663078c189837 0x83a60ec58711a1 0x99c1358c1f8366) (w 0xa3c121807f0542 0xa8438387789843 0x309600e85d29847 0x2f32613c7870fd9)))) (q (q (q (w 0x1fbc3e2878907a6 0x8141724c2989ae 0x1e742e685d30cd2 0x30ae42e89eb10ce) (w 0x30b635884270a61 0x1f2a617c24b0c4d 0xf3400e83ef0e1a 0xd9c34d8bbc9863)) (q (w 0x142429f8534977b 0xa361d2828c9867 0x2514358863f14e5 0x30de1d48a48986b) (w 0x1e7408f820905d1 0x6f46124c398e82 0x3ac07a8701184b 0x30f64a48c089877))) (q (q (w 0x30fe1e783cd1569 0x2884408877f1805 0x6cc56d4c038b4e 0x27ac2e787e115b7) (w 0x310e30985ce9883 0xb24346863f0b89 0x142436486ad14e6 0x1a6c4aa8961126a)) (q (w 0x18641428a78988b 0x18fc093895c988f 0x31263568a730c76 0x276410486690bd5) (w 0x102c213811f1872 0x14fc619853101ce 0x216c53088670e82 0xd8c5ef4c4b8a12)))))))) (q (q (q (q (q (q (q (w 0x23841ce819b171a 0x135408f889d01e2 0x2534625899d00c2 0x219c3a0828f05f6) (w 0x30145104c4b8d5a 0xbec5ef88c69443 0x9ac1754c0586ca 0x6ac1074c4d84da)) (q (w 0x2ab426b4c4f835a 0xfa43884c5189fe 0x66c5ef4c538c42 0x3bc0de870298ab) (w 0x18408f820f01d2 0x1e1c3f287ed09ae 0x39639780e481df 0x1cbe10787af0ba1))) (q (q (w 0x1f23c3cc351299 0x22245e786c90592 0xbec4b289611192 0xdc2f5407d8f0e) (w 0x47c0698baf0f5f 0x3742e7820b040a 0x217442d89eb14c2 0x80c03e86b90b7e)) (q (w 0x2ffc06c8517051e 0x1f9c617873f0ff6 0x304c464407d8ef6 0x1fb63c382fb12ca) (w 0x1f4233846b0b4d 0x1ae443287790f9a 0x9c41358b7880fb 0x298403e82a10ff7)))) (q (q (q (w 0x1f63f686b910b6 0xb0c38080f51871 0x30d61508c230ef6 0x315e375863f13b1) (w 0x316e1ce8c599776 0x238434d836705b9 0x31244b24c5d98b6 0x46460f8c5c9893)) (q (w 0x49c17282eb0576 0x30d4136827104d6 0x34c5ff8c4901ba 0x1e743b58a3114c2) (w 0x1ae4433885d10b6 0x20a4431407d80fa 0x16fc35c85cf183f 0x238446e8c06986b))) (q (q (w 0x216c5308c4918b6 0x91461a87ed0d72 0x230246ec2430496 0x301e47e88e9178e) (w 0x11b423b897f1805 0x2374603807d08e6 0x1dec069870080fb 0x30841d0446d8542)) (q (w 0x22a4562820b1776 0x25944b0888901b2 0x199c30f82fb0ba2 0x1dec1f485190e22) (w 0x34c386870108f2 0x9c41358b790f0e 0x27ac3b5846d04d2 0x2ffc06e885b14c2))))) (q (q (q (q (w 0x1d042f7885d1462 0xbec4a3446d90ce 0x1ae24a3c95f11bb 0x29d2236c94708da) (w 0x2ffc28c83e901a6 0x1d0451880dd0bde 0x253a562c86710ba 0x8c44904c0785f6)) (q (w 0xb0c5ff820b158a 0x27ac08f86690cd6 0x21743a08c391462 0x8c607886b910ce) (w 0x27ac1e886671241 0x91435c885d158a 0x251c2368229044a 0xd9c60442318462))) (q (q (w 0x23f4474846d8d36 0x81461a4ac591f2 0x18f42358b79185e 0x216c53087fb0b4e) (w 0x12ec2f24c218d72 0x317661084b518b7 0x1de43f387cd0fc6 0x29843fd82a10ef6)) (q (w 0x1f362df86b910b6 0x1c0c0de83eb0ba1 0x300e2d3880f1806 0x11a462fcc2f1855) (w 0x3d43348c03079a 0x9ac5db82eb05ca 0x1f9c3bf82a104da 0x1e742d3880d1022)))) (q (q (q (w 0x1dfe42e89eb10ce 0x1f9c61c8c2f1875 0xa84611877b0586 0x2f32601c46b08ea) (w 0x210420f8c2f0892 0x6f438687cb0fa6 0x18460d4c3b8416 0x31862e785d1041e)) (q (w 0xb9407a86691876 0x9b41358bb705d6 0x27ac433876b0f3a 0x1ae443287dd10ba) (w 0x30ec23b8c029877 0x1f343bf847508d6 0x1ae442e89eb10ce 0x174c2248c308eff))) (q (q (w 0x3ac38081bd00ae 0x1f9c61c8c2f01ea 0xa84611877b0586 0x30c44208c5e9807) (w 0x82c0de84490e1a 0x1e745db88650fba 0x3d43348c6110ce 0x9b413582eb05ca)) (q (w 0x11bc23984b51806 0x27ac3ee877f08ce 0x2174432879d0ed6 0x1f343f686b910ce) (w 0x1841f7477f958a 0x300e0a280e48f9b 0x300a61dc01d0ac2 0x1c0c3a18c3b0256)))))) (q (q (q (q (q (w 0xf4c61c80eb003a 0x27ac2e785d30cd2 0x219c42e8745181a 0x91c61a87ed0d72) (w 0x8a41258249048a 0x2b14169807d0efe 0x47c05e870c80fb 0x1f32124c20b037a)) (q (w 0x9242e9820f003a 0x1f1c3c182a104d6 0x92660c87e508f2 0x1e1a3bfcc4512c9) (w 0x300e3fd87cd85f6 0x2f4381877d0542 0x303610581bd023e 0x30ee1b38365117d))) (q (q (w 0x106c31e85ed0f99 0xa843bc87c10fc6 0x47c03082091806 0xfac39747c18bde) (w 0x1de4380875900ae 0x3a460182a10ef6 0x17bc1248c0d0f82 0x1d043b589eb14c2)) (q (w 0x1ae4433885d10b6 0x24da124c947158a 0x30d43e643eb85f6 0xfac124824b048a) (w 0x306c2e742498efe 0x19a4030820b0ba2 0x1dac61c89eb023e 0x1ae4433885d0e82)))) (q (q (q (w 0x167c118824901e2 0x16bc2d4807d0b32 0x1bdc3788ac50b56 0xd601a87ae80fb) (w 0x1f9c3f4880f18b9 0x40439887350e66 0x298408f80bd006a 0x1ae4433885b0e82)) (q (w 0x292080c7ed0b7e 0x224235823180ee 0x12f411842498b4e 0x1c7c391824908ce) (w 0x3645d98703102e 0x3ac07a80dd17fe 0x292118c05b023e 0x1c0438480190112))) (q (q (w 0x3162124c80d1022 0x50c3c2870986f6 0x22461082c3014a 0x1c8c41e88470ee2) (w 0x217c14b870301ca 0x169c2af856108ee 0x1ae4433872d0492 0x1ca442041438526)) (q (w 0x174c05286270112 0x50c0de801d0032 0xa5c12485a708d6 0x27ac433872d0526) (w 0x17320a1c6b910ba 0xf341e98989177a 0x30bc3848c2a8493 0x30c400c8703107a))))) (q (q (q (q (w 0x12f42248127014a 0x50c23384b50976 0x3d407582310492 0x29843ee811f1892) (w 0x1d043968a3113d6 0x219c42e885b10ca 0x2b1416981010d72 0x406149829700b6)) (q (w 0x1c440a1c85d0d71 0x1cb405284970463 0x219c35c424987d2 0x54c0748a210492) (w 0x92602d811f01ba 0x125e39f88650d71 0xfac4a742498492 0x39403a8a2087d7))) (q (q (w 0x54c07480a50032 0x1d0439685ef023e 0xfac12486b910ce 0x16c56282d3128e) (w 0x1d0443340198202 0x39635c8075823e 0x167c00c815381e2 0x1f402d81010b32)) (q (w 0x1bc437b85af0b56 0x232460989348033 0x30145f1407d92ca 0x1ebc08f410182ea) (w 0x9141058205181a 0x1fec2d98c170b9e 0x1d044f58a61103a 0x219c42e885b10ca)))) (q (q (q (w 0x1fb41f585bf0d72 0xa3c03e8101158a 0x6f400e85d08493 0x47c01a80bd175e) (w 0x216c3a089eb14c2 0x16fc35c886710ba 0x16c56287ed07d6 0xa3c03e81010492)) (q (w 0x238460e889e8203 0x92661d83c9073a 0x92c12283891315 0x1eb43be82a10452) (w 0x161c4aa43eb989a 0x5d4124896515c2 0x1ea43bc42498312 0x91416182a10712))) (q (q (w 0x784175820f05d2 0x31341f58bef023a 0x46c124811717fe 0x1dac3ce828f031e) (w 0x19a460b85ce8237 0x47c61c8c4d0416 0xfba124c7410f3a 0x124461743eb891e)) (q (w 0x1f2c1f585d30e3f 0x1ca6381870d107a 0x199434d83671881 0x26b2397c66b0cd2) (w 0x2f92398c6f11896 0x22fa399c22d182e 0x303a39ac8e1182a 0x1de651b87598c2e))))))) (q (q (q (q (q (q (w 0x1cd43bfc69b1776 0x1cd61478c491876 0x1cd23c2c63f0cbd 0x16fc2e6473581b2) (w 0x1dfe1b3877e8f53 0x1bc437b8c490e62 0x1cd435c885b14c2 0x298440e811b0b66)) (q (w 0x216c4328a3113d6 0x40435c886710ba 0x56a080c6f10dee 0x11c425983870252) (w 0xf8c15084d70452 0x46e60b8711091e 0x4a4238846b18a1 0x8bc136826f02b6))) (q (q (w 0x1d0c3be87f10236 0x34c06c87030f5a 0x28c45ff80dd0bde 0x56e030820e8237) (w 0x91461a872903de 0x1c043be875b0542 0x3ba1c3cc170e06 0x198c309848f0ac6)) (q (w 0x82425985cf0ba6 0x3a408f81570416 0x17bc1c380c3017e 0x30a205fcc17184a) (w 0x25fc2348475187e 0x2fe60b80bf08de 0xb72074c7851289 0x25944b0869b14f2)))) (q (q (q (w 0x3a4077c2c905f6 0x57408c820f0366 0x9b4135826f0ff6 0x1ccc08d80bf04d2) (w 0x1f7440e85b3099a 0x1dac3a589eb14c2 0x217442d88650e82 0x60414786b910ce)) (q (w 0x1a6c1b38bbe817f 0x28da074c989129e 0xa8208dc69b06ce 0xe9c57b41578ef6) (w 0x3bc17d89650c8e 0x826008884881df 0x24d434d83671879 0x296451b4387929a))) (q (q (w 0xb6416d896512c2 0xb6e16482f905f6 0x11a63b388630d71 0xb6c0ed846f841e) (w 0x47c07380ef0366 0x60424b83870d6a 0x23a205fc0bf00b6 0x16c12440ef85f6)) (q (w 0x27ac40e811f0b66 0x219c42e88650e82 0x60405f80f10d72 0x1bdc37880190202) (w 0x3d407587008033 0xa84161877b05d2 0xbec03e40bf9846 0x9bc0ae407d870e))))) (q (q (q (q (w 0x18fc375410184da 0x1bac31d81268493 0x9be470839d18ae 0x17c216dc6a11359) (w 0xd2259c63f084e 0xea447047298b7e 0x1cce27b845e8e63 0x310a39ac0610891)) (q (w 0x133c224477d8c1e 0x1ebe01583d48f5b 0x2bca3e0c4d50895 0x6c10747cd80a2) (w 0x1fa606c88b68fcf 0x2c008800f1025 0x1bc423689d08fdb 0x1bdc4ad880f939a))) (q (q (w 0x18fc37740198032 0x6f402b821290bf 0xb6e34d82da928f 0x17da4bfc7dd10c9) (w 0xe1a4c5c6ad0c7e 0x23441d4a2185f6 0x278416582cd0482 0x2e405d807f05ba)) (q (w 0x13dc15b8bdd164a 0x30ec45f889d0342 0x902046c05b009e 0x25845ec4a59854e) (w 0x2c961d78a2095e7 0x2ebe24784910e21 0x2ece37b86f112c9 0x315a051c0890145)))) (q (q (q (w 0x27a25dec8e1073a 0x68405d83c900fe 0x2efe4f08c3b117e 0x2efa5ecca2b11c1) (w 0x36444e84f7056e 0x2efe08f804f00b6 0x29d25f1c2b7110d 0x14045d784cf0072)) (q (w 0x14645ed844709fe 0x1dac51887dd0422 0x184433885d10ca 0x1c445ff860f07c6) (w 0x2f961f1885d1462 0x300e30786130b99 0x2bca606c0f105d1 0x15c43568a730c8a))) (q (q (w 0x1bdc5d989550b06 0x1dfc046899c981f 0x1c24172408d85b6 0x6dc3138bcd0cd2) (w 0x1c2641c87c3041a 0x94c12a812b0289 0x81c2e986270452 0x1c0c41c87430e12)) (q (w 0x14402b80cf0dfa 0x219c3a2876b0f3a 0x49c35c885d13d6 0x11c425d83ef0257) (w 0x1f0c42d8a6108ce 0x14435c80cf0dfa 0x2df43844bcd80ae 0x94c12a81448e13)))))) (q (q (q (q (q (w 0x1c2410385d30c4e 0x169c235856107de 0x1f0c41c8bcd0836 0x1c0437e87cf101a) (w 0x298404680e9019e 0x1e743b5874513d6 0x1ae4433885d10b6 0x14402b8ac51442)) (q (w 0x19a408c82e8828b 0x11c4258812a84ab 0xfac42d8a6108ce 0x14406786fd0f86) (w 0x1ae4433876b1756 0x81c12a412b80ae 0x135c24885d30b9a 0x1fbc3e183eb0256))) (q (q (w 0x23406787010dfa 0x20745d580e90b66 0x21943ce876b13d6 0x288435c886710ba) (w 0x15c028805b028a 0x26b4619899c811b 0x47c07386ad0efe 0x23435c88670e82)) (q (w 0x23637886f7181e 0x15c429f8bd315e5 0x25544a985090b06 0x2a72074c6f71766) (w 0x147c5f8849f0c76 0x14fc35684f70a62 0x26744f0889d0a12 0x1cbc173412b935a)))) (q (q (q (w 0x28dc524861f06f6 0x4ac0a2c3670d5a 0x4ae02d80f105b6 0x95628f849f0b21) (w 0x1d04530812b023d 0x219c42e885b0f3a 0x3a451080f10d72 0x23637886f7011a)) (q (w 0x2ef2074c64514e5 0x1dac10881e30efe 0x18403e86b910ce 0xbec0a983868257) (w 0x2340308c0f0256 0x23600c86f70de2 0x1ae4095c83310c5 0x1a6c1b88c0085b7))) (q (q (w 0xe1e2528a3686e3 0x12461b886ad1719 0xdc424883a10629 0x80c37b8bb312c2) (w 0x29843bf826e8923 0x2672137c6b910b6 0x1a6c0a24561977e 0x2f9413780f10ac2)) (q (w 0x1d043b580dd1756 0x1ae4433885d0f3a 0x23424886f1164a 0x9bc03e40198032) (w 0x640c081910de2 0x52405b40198922 0x22c00784e502d6 0x139405b407d8216))))) (q (q (q (q (w 0x10b4265408d8126 0x51604984e50c82 0x256a0a4c01107ad 0x124600c826f8dee) (w 0x65c5c682af0791 0x20fc3124561873a 0x18c413345a78f42 0x1f443f245d380fe)) (q (w 0x203c2484625883e 0x182413740198032 0x64304880f0032 0xa4414a87748033) (w 0x190c0fb85f284df 0x189e09389b28923 0xe8431d863f127e 0x18244db8a4914e6))) (q (q (w 0x6437b89568e13 0x1aac31d86268e5f 0x189e30487090dd6 0x44005800f1085) (w 0x29843134709936e 0xbec49f86b910b6 0x26dc1b889e90c12 0x1cbc4d886f11376)) (q (w 0xadc60a40198032 0x6545fb462786ca 0x14ec34385f08e5f 0x2d823a2c4270c7e) (w 0x262c3a285f116b6 0x1d1621386b10c7e 0x1dfe00c86f512c5 0x203e214850913e5)))) (q (q (q (w 0x1b241b883a10dd1 0x2886284853a907f 0x13ec2058ab10a31 0x15641f185350a66) (w 0x2eea558c99b1356 0x278c4ee83710742 0x2c960ed820e958b 0xc525b0c4ff0a31)) (q (w 0x15d44394ac5958a 0x1dfc5624bbd8b12 0x1dfe00c82031372 0x2d6c17585f916d5) (w 0x1b94375868106f6 0x49c4eb4ac58406 0x211431e8ac50c7e 0xf8420587890a76))) (q (q (w 0x1f6c626844b0892 0x1cdc39e871514c2 0x3c42cc859f023e 0x184305898513b6) (w 0x126c3304ac58d5a 0x191436788730c66 0xe7437586e9171a 0x14242d58ac511be)) (q (w 0x252c356899b139e 0x2f6a562c28f05f6 0x39c2d5811f15a6 0x16a456289ab1562) (w 0x266c03089cf0c16 0x27a45c64ac58d5a 0x7841f0862495a7 0x844225844903c6))))))))) (q (q (q (q (q (q (q (q (w 0x47c39e87670fb6 0x182c07885990b3e 0x20bc108459980c2 0x275c0f181270b3f) (w 0x1662312c63b0c7e 0x1bac1ce88df0b56 0x26144ed8ac50c4a 0x266c03089cf0c16)) (q (w 0x1dfc4dc82fb1296 0x1f6c22545998032 0x198c36d45ab8e7a 0x92c12282470b9e) (w 0x1e22562c87113d6 0xe0c3bd8159024a 0x134c5628c230542 0x4042d984d5099e))) (q (q (w 0x1cdc39d87471036 0x406078811f0e72 0x20d4092c81d0b65 0x66c44d812709aa) (w 0x18ec31f83c913ae 0xe7456986eb06c6 0x23ec147810111be 0xebc4c289dd13b6)) (q (w 0x266c03089cf0c16 0x40617d894b0d5a 0xabc15389e91705 0x21cc21685f88e8f) (w 0x1b9431986810d9e 0x197435689dd15a6 0x76c0f184cd13ae 0x1d9c40d82110b66)))) (q (q (q (w 0x18943a3873d0e76 0x1cee4ee86ad0c16 0x237c40dc39d0dd5 0x189439d811f01e2) (w 0x1844e7860b0202 0x40617d894b1336 0x1664080846d13c5 0x1dfc00c89b913ba)) (q (w 0x11b61f384468203 0x78c2e88acf041d 0x18c433045998b7e 0x1cee0f1820e8c4b) (w 0x26ac562c0d91179 0x9941e080ba96b7 0x49c31d86eb0cba 0x83a5c1c7991066))) (q (q (w 0x49c41b876b178a 0x2b8e57182ea977f 0x2f1615b819b0791 0x17fc09384b70bd5) (w 0x1e4a5e6c1e30b7e 0xbac16182c5070a 0x2e0c5f2c0f1181a 0x14402d889b09ee)) (q (w 0x276c47d804f00ae 0x17fc1578243130a 0x2e0e4ee8ad303c6 0x6cc374867105b9) (w 0xbac10782bb06f6 0x3c43ce876b181a 0x303e1bd8ae297e3 0x20dc093863b0dd6))))) (q (q (q (q (w 0xd8c0788b8317e2 0x17fc4ee86ad15a6 0x80c3a289d703c6 0x1a1402d8bbe9707) (w 0x1ba444d863b0ce2 0x237c1ce8c550dd6 0xabc2ff81e31706 0x1d1456989d706c6)) (q (w 0x1d1635689dd0406 0x173a5c1c63f164d 0x2f940db820d0496 0x20c43ce876b13d6) (w 0x1d1c5c14831906e 0x1d144a54bbf8c7e 0x644dc89cf05f6 0x16ca080c1010efe))) (q (q (w 0x14246164745895a 0x102c299477f8a7e 0x13342d94be581ce 0x1374274887297e3) (w 0x2fe62c28bf89827 0x13942418079016d 0x16142b9807d0126 0xadc06689dd17f2)) (q (w 0x305e24d80b680fb 0x5342b381630b16 0x1b545588bfd00f2 0x2ac61b289cf0b52) (w 0x5145588bbd13c5 0x51603e82b70d62 0xb725a8ca6116a1 0xd94558866f0cfe)))) (q (q (q (w 0xf242e9838e9563 0x16640d98ab113c6 0xd944ee814513ae 0x26ac1f1860b056e) (w 0x1844e7899b00fa 0x13dc5fb407d9336 0x226c06682b700fa 0x22f44b188df1772)) (q (w 0x6240c88181031e 0x644dc810102ea 0x147c24f84068033 0x1b34371407d8012) (w 0x78c41881268203 0x18fc4ca85ff0b7e 0x265c4768a730c76 0x2c3c37a899d12ce))) (q (q (w 0x24ec02880570406 0xa245cd414580c2 0x174e1b88bbb14e6 0x2672418c9fb176d) (w 0x514558c6f50ba6 0x26644c980190d4e 0x254c00c82ff00c2 0x1bd44ce414580c2)) (q (w 0x2fde37a89ac961f 0x1cf43b383b30421 0x307630f87109837 0x90453c86310dc5) (w 0x14c402581109843 0x150403e8c258a6a 0x30a635386950a12 0xf62615c6f51299)))))) (q (q (q (q (q (w 0x1a34005800f0022 0xb2c32285750b12 0x25a43648a730b8a 0x1bd43c3894d0bc2) (w 0x36445389490d2a 0x1e1e00c86a705fe 0x24f22f7c5ef17dd 0x6417f8c290f0e)) (q (w 0x147c1ee84468f0f 0x102c08f873d0fb6 0x150429a853101ce 0x2fbe35386950a12) (w 0x1a9c4a485d31855 0x1e1e00c82ff0f0e 0x1e1c4a4c2ff1269 0x3c3d747878032))) (q (q (w 0x30a600584068f5f 0x17ca615c51f093e 0x30b631f86e50d02 0xbac0ed81e3134a) (w 0x3c408f87370e2a 0x1a042f84c398702 0x2a54620c6e5187b 0x20da616cc2d0c7e)) (q (w 0x2de41728c438f3a 0x1b94346863b0576 0x31261d58b8c988b 0x2fda625c36f1586) (w 0x30e446889a90ba6 0x20c408f4c398d4e 0x30e2418cba10e06 0x2fba61cc019152e)))) (q (q (q (w 0x256c4a989550c16 0x1e1c0a280191872 0xdec5dd8b0e97df 0x3c455888ce9873) (w 0x26540f18c3915c6 0x2ac64cc86a7185a 0x133c2698b610f41 0x1f6c1088bdb04de)) (q (w 0x1ce439e8a310ece 0x2f6a269c3e30c16 0x16643ef841f099e 0xecc0db8769174a) (w 0x2ec45d087d30ee2 0x134c08f87cd01ba 0xdfc1be83e30c16 0x20b41d98ba4899f))) (q (q (w 0x30b447b43b39806 0x17a2269c1ab0b32 0x1bac530897b0c76 0xf4c61f87d5185a) (w 0xecc26984cf079e 0xf8c30586a706f6 0x27542e988d88767 0x1c7c5ed44cf93b2)) (q (w 0x1e644f587db0b9a 0x1dc416182e50f2e 0x16640de8831107a 0x3d41f1860b0b7e) (w 0x30b426744d395c6 0x1c143b044cf8d4e 0x1dc410882c30bd3 0x6f441881b709a6))))) (q (q (q (q (w 0x3d41f1860b0b32 0x1d941dc44d395c6 0xa441aa82110e0b 0x20c43d284d3045e) (w 0x182c2cc81bd036e 0x133c57180f507c6 0x3c406c82d30dea 0x2ffa269c3b315c6)) (q (w 0x30fc38fc7d71462 0x1f4c5bc841e8ecb 0x29843ee8bb1088e 0x20b4412882b0e82) (w 0x134c23986111806 0x2b8c07a83e30c16 0x17421d9c7650766 0x6ac0d88c4f159e))) (q (q (w 0x28dc60e873888e7 0x22e40788373023e 0x1a5461684cf13b2 0x78c37a80d90d4e) (w 0x182c1f184730766 0x2ca446b43b39562 0x27445dd85d306f6 0x133e35389cd0dea)) (q (w 0x133c0f18c2d1391 0xece00c86a70766 0x2e34342836f05b9 0x133e06c88a90dd2) (w 0xb74342868b1889 0x2b8c07888c91896 0x16640d984cf06f6 0x1a54616895d0b8a)))) (q (q (q (w 0x22a44ad89610d4e 0x133e4ad860b01b2 0x2572269c57515e5 0x2a2c26781e3185a) (w 0x1a9c5f783b312a6 0x5163c381450032 0x17aa1d9c3811651 0x17fc2df81e30b3e)) (q (w 0x167e572811e899f 0xabc52c47658422 0x1e1e3ca87368ed3 0x18f23cac37113d1) (w 0xc240a2482b909e 0x193437541458032 0x20f6205853a9063 0x12fc0594a5981ce))) (q (q (w 0x14c403c80250126 0x127c2b9840715e6 0x1a5428485410a3e 0x2b8446488890d4e) (w 0x6040c881750612 0x9c405f4407831e 0x1dac5308211024e 0x2f6c3ef87d50f3a)) (q (w 0x78c0de81b70b62 0x182c0c781910b32 0x25744a4806107c6 0x253c47486a7185a) (w 0x254c4aa819112be 0xc24203819112b6 0x52205fc019028a 0x5320a2c4210852))))))) (q (q (q (q (q (q (w 0x2fea0a4c2dd173a 0xb2c16e44078a12 0x296c20484608fab 0x17c414281fa9293) (w 0xa3c5ee4a5b8bea 0x2b3e30d85c49563 0x2b96231802508b5 0xbaa594c40908b5)) (q (w 0xcec52f4ba581ce 0x1a9c34a86bc94bf 0x6405f8bb18a8e 0x10a40878532817f) (w 0x2a8458a824097df 0x30b258ac2b10552 0x191454e4c1d8d46 0x314632386e69873))) (q (q (w 0x26ea622cb911889 0x316605f8c578dea 0x3164364851b1889 0x30744d98acf03c6) (w 0x255c34a82ff127e 0x1a8c4d8898f0c16 0x2fc2d485510032 0x6435186950d7a)) (q (w 0x191c1d586e68a37 0x2fc62b8956988b 0x2c5658a865e98af 0x1c2262cc6a30d79) (w 0x31762c4857501d2 0x317462fc0d91165 0x1a8c35e854d133e 0x146c05f80190d2a)))) (q (q (q (w 0x3c4469451b98ae 0x64184851a98af 0x107e3e9841e98bb 0x316a3e0c05d0f81) (w 0x18842e64c61881e 0x25aa1f0c3e118c7 0xe041734c6597fe 0xe040ae4c6781e2)) (q (w 0x13c1114c6981e2 0x31b6100822298d7 0x31be1bf81e705c9 0x2e84638c1e905d1) (w 0x31ce3ba87710e16 0x12c625884ad0bc9 0x2da63ac8450c79 0x702010c0b90042))) (q (q (w 0x1ab42594c7784a2 0x2bd60788af48967 0x2a562f88a950be5 0x131421a4c798d46) (w 0x165423f858e98f7 0x165626d85ba8b1f 0x2bda63ec6930a3d 0x18b44f44c7f8d5e)) (q (w 0x1aac31f87469903 0x32161f184469907 0x18ac3304c878822 0x322e3148a369913) (w 0x323648486011225 0x1f0e37e87c307e1 0x175a647c07f0175 0x28fa648c62d03a2))))) (q (q (q (q (w 0x133432e4c938b86 0x325e208852c992b 0x2a5635285c31529 0x179264cc2511831) (w 0x32762968c9b945a 0x292264fca2d0bd5 0x29845974ca18d46 0x13cc3304b2f93ea)) (q (w 0x2edc0f38ba89947 0x16ea5d4c2eb05ce 0x329e2a18ca589e6 0x32a60d681af05c9) (w 0x222a655c0f90a55 0x13e42228cad80ba 0x32be1e683cf099a 0x2f2a658ccad023d))) (q (q (w 0x222c465805b02fa 0x26043b482b7025e 0x32d638a885a9967 0x25aa65bc5c30d19) (w 0x1bd44c44cb981be 0x32f606f891e9977 0xc2c4824cbf8612 0x22ac09888ca9983)) (q (w 0x330e15e80d7111a 0x2414661830b123d 0x330e0c8811f00c2 0xc2c08f80611209) (w 0x331e37a894e998b 0x33261e883cf1955 0x1baa665c309123d 0xc1c4824ccd8c8e)))) (q (q (q (w 0x334642d86b8999f 0x32ac4b74cd393ea 0x335e06b88aa99ab 0x18a44bb86070b99) (w 0x33661e983cd0c3e 0x259a66dc1cb05b9 0xf3c5044cdd89e6 0x1aac42f4a0987a2)) (q (w 0x26046668c2090bf 0x108c2f84cdf8d92 0x338e3558ce18c96 0x253a5b2c6ab16c9) (w 0x2fac4034ce58dee 0x2fae504859d01fa 0x2622673c6f712e5 0x8542f94ce98de6))) (q (q (w 0x1aac31f89510bae 0x24144bd86970b86 0x181c306860112ee 0x20a442e8cd90d72) (w 0x33665ff87f91462 0x2ffa675c6450dd5 0xf2a504ca090ffe 0x1384676c0110016)) (q (w 0x2d72677c9810936 0xd9409d4cf18d2e 0x307c2e84cf38656 0x307e48286090d72) (w 0xf341e7860d088d 0x109c2e18a5a99eb 0x259c4bd89770d62 0x241430686030c12)))))) (q (q (q (q (q (w 0x50e4f5814299ef 0x22aa67cc26103a9 0x1ac451a4cfb825a 0xf4c1e78bd0946b) (w 0x18246698caa99fb 0x25cc645897718ba 0xb34482813b0b02 0xf3c16e83070596)) (q (w 0x1a6c49b856707a2 0xc1c60f4cff86ce 0x307e1e983cd12ee 0xfe428f4d018366) (w 0x33fc6458d009a07 0x20c267fc69b06ce 0x1ac458d824113d2 0x298467e897b0b86))) (q (q (w 0x260467b86b910b6 0x1e1267bc905126e 0x25ec680c4f31906 0x1ae4306860312ce) (w 0x25bc65589f510b6 0x32c378897319ee 0x7440e583cb120a 0x26041e7869f03a6)) (q (w 0x33fc4c4893707a2 0x2b9260fc1b3183e 0x333a67bc42709e6 0x1ae442d8a6119fa) (w 0x333a682c9770bf6 0x1ae443287dd187e 0x25ca683c9770c0e 0x34144bd86f11a02)))) (q (q (q (w 0x26244c08d0712ce 0xeec66683569a13 0x3052685c98105ba 0x4ec09e876919e6) (w 0x1a7c68582cb059a 0x260467f8c1f1a12 0x25ca60fc9370ace 0x262267fc6f10af6)) (q (w 0x247c66b8cff0b0e 0x2b945944cd7983e 0x247c66b8cb89653 0xdac3714c1f983e) (w 0x18d434b86c919af 0x35c2c388aa99ff 0x3372684c0df12d6 0x33a44a74caf995e))) (q (q (w 0xeac66f4cdd983e 0x1b2434d89811842 0x23ae475880699bf 0x232a685c60112f5) (w 0x19140054cfb99f6 0x343e06c88aa9a1b 0x344e4b58d118b02 0x339c66e8d158af2)) (q (w 0x2e6a60fcc1f129e 0x4ec09b8239047a 0x161c66ec6a31302 0x12fc24d800a9a2f) (w 0x2a1268cc46508c2 0x20b268dc3d3079a 0x2c5c6644b219642 0xc2c0e989050a36))))) (q (q (q (q (w 0x37c48f837305ba 0x337434783cd07a2 0x2c5e3648c448a37 0x146c1e54cdd8d46) (w 0x307c4c28d1712d6 0x25ca28dc9370ace 0x345c4b5851b1a22 0x146e60f89850ace)) (q (w 0xcd409e833519bd 0xcd62b3851b15ae 0xc2448f85871971 0x146e60f8985066a) (w 0xc2456bc0d7123d 0x261419a851b1156 0x150429a4335983e 0x342448f451b8d4e))) (q (q (w 0x2d742e24cdf8612 0x14ec28d85451656 0x1a9c34789810a6a 0x32c34786a70d1a) (w 0x260400880c9018e 0x171625286e28193 0x17140644b5d8d1e 0x1a8c37440c98d1e)) (q (w 0x33ea684c37b0b8b 0x259a0c1c1830316 0x247c662858d0a9a 0x1d043ce82e7057a) (w 0x4b4655880701f2 0x25cc0c18beb1196 0x342409083d1079e 0x344a0c1cb5d1446)))) (q (q (q (w 0x25bc51181830a96 0x32666f894f0192 0x3220c1c2bd17d1 0x337453c40c98d92) (w 0x4e44c080d7123e 0x4e60a5832b1156 0xdb41b38ad71155 0xcd409c80c88317)) (q (w 0x307c4c28567126e 0x4e624f851e8193 0x247c37a8309129d 0x2624455897301ae) (w 0x25cc0648cba866b 0x201c3ce8b928b1b 0x3e448f8cab057a 0x1a0c284896f0612))) (q (q (w 0xf441e7851f0cfa 0xc344824b5d8d26 0x32ac40187db187e 0x346a5c9c3d1079e) (w 0x2ad448f87d713d6 0xc344828c5d0c16 0x25dc1e683cf1726 0x2d7420183fb12ce)) (q (w 0x26141e5858d129e 0xfee4b98937183e 0x1f841bd86bf0b89 0x3e41e982bd05ce) (w 0x32ac403879d1002 0x332c4b783cf07a2 0x26241fd8541198e 0x307c4c280c912e6)))))))) (q (q (q (q (q (q (q (w 0x2e543f043fb926e 0x32ac40388010f3a 0x3c4351851b12de 0xaf41e983d1079e) (w 0x2fac28d896e8b1b 0x31c2c64b5d8702 0x6045ae458d8196 0x163448f8309129e)) (q (w 0x32c063812d1196 0x48449b833507f6 0x25cc0648c1f130a 0xfee3028cfc866b) (w 0xcde19b83310dd1 0x163637a8cbf129d 0x24145aec30b1979 0x26242c689729727))) (q (q (w 0xcd460f898512d6 0x27d466440c98192 0x25ac19acbff0fea 0x2fae31d85e48b1b) (w 0x32ee41a87dd1569 0xf441e7854519a9 0x33162a58c64997f 0x332e35e86931971)) (q (w 0x307c66ac9850d46 0x33742a58cb899bb 0x307c4c280c9123e 0x20045188cc49973) (w 0x1a8c35e8cbf997e 0x151435e4cc58d2a 0x3246628cb899bb 0x32649b8c1f130a)))) (q (q (q (w 0x4f260fc19d0b75 0x1a0c28786e9073a 0x12c29a4cb9866e 0x2fc4b94cc58a62) (w 0x2fe65e85210a8a 0x1a9c28485411989 0x29841fd8b9299bf 0x151c4b38bff0fea)) (q (w 0x33ee33a86bc9727 0x25ac5c986a7198a 0x1d243cd4b9399be 0x342635386bc99fb) (w 0x24da688c5470d79 0x262a5c9c0c91726 0x14ca689c90503ea 0x17c268bc0490a8e))) (q (q (w 0x25dc2e18d1b8c7e 0x241468b89670c16 0x347621886a703ea 0x262a66ec6a719b9) (w 0x34224c5c4311a3a 0x2fc6894d098ce6 0x10c4684854112d6 0x33ec29b40bf8b86)) (q (w 0x1c7c2234cfb8d4e 0x33ec2a0896b00c2 0x176a38fc3cd079e 0x1c7c4b34cfb880a) (w 0x1240fa8d17120a 0x10c44c580bf0bea 0x1a9c0648b9312f6 0x1c7e0248536817f))))) (q (q (q (q (w 0x31924c5c5670279 0x2e4e65588011462 0x2a52684c63f18f1 0x1a0463c4d138c7e) (w 0x347e31f8d1d8dce 0x200c41983fb1981 0x25ac66480df123e 0x25cc2a789670a96)) (q (w 0x34862bc89729983 0x32c2691c05d023d 0x1d045a68175033a 0xf441e78cab100e) (w 0x15ec007813701f2 0x159c19a896b0aee 0x25cc660800d1302 0x3a658c96f12f6))) (q (q (w 0x4dc2bf81470b2a 0x25cc00689810ace 0x32c44b3897b1982 0x209c664414792de) (w 0x1ba40af8ca49a4b 0x51c35186bd0ce2 0x25cc6608cb112ce 0x24dc05f896f0192)) (q (w 0x16320a3cc1d12f6 0x2bb20afcc590d26 0xc3448f890503c6 0x32c61e883cf0612) (w 0x24dc05f815f12dd 0x33042a68b929983 0x2fc4b783d1079e 0x349441a4b93926e)))) (q (q (q (w 0xad432f4cc187f6 0x133426a863b1116 0xf341e784430bca 0x3e408f4d2587a6) (w 0x1104658894f0322 0x20cc69288070e82 0x110666488030fb6 0x18a44c48cb1198d)) (q (w 0xad46564cb18cc2 0xc34661894e995b 0x222c27884e5001e 0x32b465880f900ba) (w 0x17f44bb8441088a 0x1d043ed88331a4a 0x332440388030f3a 0x2e4c4b38cc1120a))) (q (q (w 0x3241e68981079e 0x25ec49b80bf12de 0x340a05fc147183a 0x10bc29d41478d3a) (w 0x110632983c8885f 0x1ae2222c6eb146e 0x159c09b4b938c1a 0x1bc44c48587195b)) (q (w 0xe74675800e9963 0x32c44c485670b06 0x32c600689810de2 0x26241b689811811) (w 0x343c19a896f0de2 0x1a6c65e4c0992d6 0x25ac37889891812 0x26140648ce51962)))))) (q (q (q (q (q (w 0x3484604c937017e 0x330606c896a9963 0x25cc2c088ab1962 0x1ab42e94cb19812) (w 0x19e43418cc48ba7 0x56467e82e69987 0x26146588ce8998f 0x25fc67a4cb1817e)) (q (w 0x2412672c60d0d72 0x201c15987411966 0xf441e78cab0792 0x3052659c3310656) (w 0x4bc4c087690296 0x16ec32a83c899eb 0x4ec1ce86eb0656 0x340cf8cf50ace))) (q (q (w 0xcde35683368657 0x25ba32ac57b18c9 0x159c09e8cb3066e 0x341958cad034a) (w 0x30244b98cb1129e 0x262a09ec9370192 0x15ec2aa432b866e 0x28244b5432b8656)) (q (w 0xcac2a1854912de 0x1524660432b9196 0x32b668586b8866f 0x27d4569885b0d56) (w 0x330429e896f1956 0x4d411c833712ce 0x26041e7832b1156 0x32b209ac98507a2)))) (q (q (q (w 0xe74375885b0c7e 0x14f44b78cab13ea 0x3304195c3d1079e 0x2614455833712ce) (w 0x32e4023853a866f 0x155408586ad14ae 0x261409a89670656 0x28c432a432b801a)) (q (w 0x25bc65588010cab 0x4d419b832b0a86 0x25cc658894f027a 0x32400680bf1812) (w 0x2fe49b83d1079e 0x36440086551155 0x15244b7896b1956 0x24dc1e883cf0a86))) (q (q (w 0x1bcc2bc89888193 0x1bcc66c8988826b 0x3244b3813512d6 0xcae1598660827b) (w 0x25ec19bc2b30f09 0x1ae43068601120a 0x1f6c42d8655995e 0x25bc655880313ea)) (q (w 0x259c1e883cf0a7a 0x1f6c42e86549813 0x302463287f91462 0x253c0648967126e) (w 0x17c67240c9827a 0x19560078cee827b 0x3192604c6090d71 0x1ae442e8a31026a))))) (q (q (q (q (w 0x34143bf897a826b 0x4d44a78d0712ce 0x27d46328cc912de 0x1ae442e885b1462) (w 0x345467441358b8e 0x18244828307129e 0x28da09ac937026a 0x198432b827f14f2)) (q (w 0x25dc34f89810c52 0x1dfe67485b9026a 0x19e433f835716a9 0x18b44f48ad30c8e) (w 0xf1c4c086610cbe 0x4d44bb877f129e 0x33b209ac0bf0b72 0x4f466743c7801e))) (q (q (w 0x13cc27c89671116 0x4f609a80c90b76 0x1952080c6290201 0x33a232ac4e11302) (w 0x126c32a477f8ada 0x4d406485ba8cab 0x4f44a7877f0caa 0x4d631f86568193)) (q (w 0x197209ec981078d 0x14340a343c784fa 0x25ac0648cbc8cab 0x32456b477f8af6) (w 0x1baa064c77f1156 0x108c22d477f8982 0x2d5634a8c5895af 0x3352632c69318b1)))) (q (q (q (w 0x26145aa891f0192 0x143c6624cad8192 0x261465f8cac995f 0xb5a064c9370192) (w 0x345c2fa4cad868e 0x32c621386a714b6 0x247c2a386a71995 0x15342c64bb19762)) (q (w 0x57c5d8896f126e 0x57e49b8bb112de 0x2ea2c6c6c919e1 0x2e325d8c4f10102) (w 0x2aa415a822313ce 0x13c02e88ab1116 0x1a8c08f80d71196 0xc344a7819118ce))) (q (q (w 0x2bb417381db06f6 0xf3c185891f057a 0x1e7407c80bf07a2 0x259c66488070e82) (w 0x24dc064897302be 0x25ec6898976817f 0x2fc48283fb187e 0x332440187db1066)) (q (w 0x2fe0af8967126e 0x222e364837319e1 0x29841fd8d1312f5 0x2fc62e8bff0fea) (w 0x259c0648973126e 0x2a5c4b58cbd02be 0x25ba0afc0bf12de 0x25aa05fc0bf152e))))))) (q (q (q (q (q (q (w 0x57c48280bf16ba 0x322c62e8cce817f 0x247c34d833506ce 0x24dc378898901be) (w 0x2fc4c280c912e6 0x26140648ce682bf 0x57c4a74335817e 0x27a4675415f866a)) (q (w 0x160c2b88631027a 0x4f634c8981146e 0x25aa19ac4dd0cbd 0x196209ec15f027a) (w 0x4f20afc6610982 0x1bc44a789890316 0x2fc4c280c912e6 0x261406489730dee))) (q (q (w 0x192432c40bf817e 0x4f632286568193 0x14c20c5c6450cbd 0x143c29a43fb886a) (w 0x24de34385d49157 0x1a1c2ed8cf90ba9 0x334c29549678cea 0x17624bbc3d1079e)) (q (w 0x9d431e497b8c5a 0x279e3578c369303 0x2aa631682ab1945 0x175a576c63b15ed) (w 0x1abc5824b5d8c5a 0x1abc1d482f8960b 0x2b942508408986f 0x138461c4ae588b6)))) (q (q (q (w 0x27fc1744c3988f6 0x2c008881e987f 0x2e8a645c9a9001e 0x2a845618ba38746) (w 0x32ce15882a90482 0x119426280410871 0x1aac2f84cb988b6 0x10441038446997b)) (q (w 0x1acc3fb4cbf96fe 0x17de35585f68fef 0x152c5124cc18c7e 0x332e24f8404944b) (w 0x1754667c5d70056 0xac0ea4cd58c52 0x33961b988a899b3 0x17942f5827503d5))) (q (q (w 0x2f7e0cf8bde99cf 0x3a198c3310275 0x31fa674c4db09ce 0x27fc1734c7f8742) (w 0x27d438a80f919db 0x33d63568b3499df 0x14aa31bc6370bb9 0x1e744fa82e90072)) (q (w 0x33e607f886710b6 0x162a67ec4ad0839 0x2cc12d84eb146e 0x53409881650162) (w 0xeac5618b9b00fe 0x220446081950dd2 0x13c02d859d1142 0x1afc08f89e501b2))))) (q (q (q (q (w 0x1e6c3f0873f104e 0x13f407c82e90f2e 0x23cc47788f10322 0x153c2a685470d76) (w 0x23a447388e316aa 0x6b418482ff0616 0x1a540d888f9035e 0x6ac0d78cac89d7)) (q (w 0x1e6c41389e48b17 0x2d5631f88f69103 0x10445bf8a2d0a59 0x340e37a88f2995b) (w 0x27ba5a0cb410bd5 0x56a682c0610822 0x101a0adc1ab035a 0x1bc447944078a7e))) (q (q (w 0x1742685c5491a0f 0x1bcc47d4d0f87c6 0x11a6234815a9a2b 0x2d9a5a4c1f71691) (w 0x34044794d178c7e 0x34862e888f49a03 0x20fa692c5c30965 0x1bcc47e883f8d5e)) (q (w 0x3bc17f88fb11f2 0x334638a8cd081df 0x349e3cc88330bcd 0x34a635c8cb505d1) (w 0x1eca695c1af035a 0x1ece005800f0022 0x34b62c080d91141 0x34b6696857911dd)))) (q (q (q (w 0x56c697c30711c5 0x34c635c88670ed6 0x23a2699c0f905d1 0x2a8c2944d358612) (w 0x34463538d109547 0x179c351837b15d9 0x1d8438a8a611952 0x23b43028061041e)) (q (w 0x6ac0d688f709d6 0x239c18588e30362 0x74456e4aed81de 0x23043268b9b1953) (w 0x2a5447680610766 0x23c462e85470b86 0x23a40c888f9035a 0x23cc18588e30612))) (q (q (w 0x1af407788e71a5a 0x230634d8aed0d4a 0x47c03084eb11d9 0x3e4174879b0e7e) (w 0xc2447481911182 0x3bc47381af035a 0xc2c4718d2d11e6 0x230607c8d2a89d7)) (q (w 0x2bb6284853f028d 0xc1c6788c5d11c5 0x23cc37b88e906ce 0x1b2427588fb1a5a) (w 0x238c60488f49a57 0x23a41b3830719e2 0x34b447986c90dee 0x3e4174871510b6)))))) (q (q (q (q (w 0x239c27588fb1a56 0x13ae0d781ad01de 0x34ae31f86ab15ed 0x1baa696c69519b9) (w 0x34b46814d378c76 0x13ac47e830911d2 0x6bc27e87e09a07 0x2d543724d2d8362)) (q (w 0x34b465586bf0822 0x153c47788ed09fa 0x1a5435186bd144a 0xba43cd88270f2e) (w 0x239c68188f101f2 0x2d560d781ad01de 0x23f243ac8750ec5 0x2d5447984eb0dea))) (q (q (w 0x23f468a8b559a6a 0x18346974d0389d6 0x340c4748b5511f6 0x340c18388e89a5b) (w 0x23a46968d309a5f 0x34c65aa88fb1a06 0x34d669884b311d9 0x28e41ee804f08e5)) (q (w 0x23cc2a184f308b6 0x170c47a80190c12 0x109c69788e31a6a 0x23ec2908d3111da) (w 0x2304473401996aa 0x3be5aa88fb01de 0x6600c88f11a5a 0x23ec47c86f11a01)))) (q (w 0x23a427588fd16aa 0x6600c88ed1a06 0x1ae2239c63f1565 0x34bc47184eb8c06) (w 0x2d5447d801911ee 0x1a5b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372529668),(5,1053962173398220933),(7,1053962173398220935),(8,1053962173398220947),(9,702641815212294172),(12,15503630371),(16,7674638256168252850309),(26,13208337187768711176199),(58,207260089499656),(62,73752887684684622807498899),(70,7637744768021773295756),(77,113260906021007),(81,370272078236985594391291418254612587675654),(95,1491011),(98,10404368998033204142103),(100,129756265054383),(102,968373436358566035),(114,544992731664138248),(116,16980558031),(119,99512782348323),(128,1139544861512794299),(141,139104060186805),(146,1932097572764778528),(147,108202919607636520111366185),(149,3088743),(154,15839584464),(156,1098997070630109389),(158,15839396047),(161,23958855784),(162,70730204196258027646017668),(163,1031443076219551945),(164,4949472500775113761823840770695322),(169,4464580470437675524104),(171,14462535611105562427408),(173,1333122669205594147),(175,15839387824),(193,1396149973036736543),(197,13960339632),(224,10773132750418941878276),(225,10773348923201055662084),(226,10773348927599370608644),(245,10846928735012546469894),(246,10847144907794660253702),(247,10847144912193109417990),(249,8523260544995784310824),(260,579421832443704358699682267190),(271,9002857884217955917961),(280,4464598511778850840644),(282,262462633466178950501803245598),(292,1892542),(298,623995532539951399431013286044),(311,122105418783587037975224354),(326,71937838568131166416920721),(338,1053948428160475281),(355,14351828127814722674706),(365,24093073512),(374,2109625640725028670359478737354774),(403,130870721258093759498174490),(405,129756332302505),(406,74357940935336641697374386),(408,981889732597473426),(410,130855776886960),(411,127007553233065),(418,215421213909605470835264708637),(424,7084252354570109820981),(427,1053948428361834670),(428,1053948428361777309),(440,16980025517),(443,1135012671898681500),(444,123159530176565),(451,139104597156028),(455,1053948428495978655),(460,13208364209916567396422),(464,128655679742124),(473,2398324448454615752712),(483,1071986467646464175),(485,80273342496835),(490,108311694327940),(491,109411205955716),(492,116008275722372),(493,124804368744580),(496,107599010100150317097787465),(501,11953868506667541897220),(503,11953868503918762827780),(504,11953940561512800755716),(505,11953940565911115702276),(509,609136020532996765652872659078),(514,954875284611965060),(515,968391031363379333),(516,1026937276964839556),(525,12027664488512367419398),(526,12027736546106405347334),(527,15053002578593220976646),(535,9076766473647597731975),(537,963883583378350214),(538,1035941177416278150),(539,1035945575462789254),(540,1035945575865442438),(544,8818611126460476784800),(546,9335151485721735823520),(564,544992734415757347),(566,99135754586070623149162501),(567,4464580462741496823816),(569,9298212982471313981612),(572,15053020595190753755202),(574,112709740839044),(577,113809252466820),(580,120406322233476),(581,1837524729771876418),(584,1108012517094252719),(587,18858582120),(600,13208337187768711651407),(601,127008761372873),(615,31133566412661804285370376),(617,9334980354983343661120),(629,206716307038249),(650,981902380739747986),(653,1121514519011147926),(665,118761685827734),(668,972895730502197383),(688,1107991623822991517),(689,15237560095721782919194),(709,1387177409069359139),(710,16980418748),(711,138553499222172),(714,1013428677307343008),(716,257522661737762751783578664968),(719,163279624388616),(723,269902968788186869195566759980),(725,10367538587771379154952),(736,1040457420756091049),(738,16779255998),(745,1139539363015073951),(748,129757741613220),(751,1949907),(756,1337603177880895526),(759,983009019136208714960434626591),(763,130857387475110),(786,139102180999341),(787,869294244556415121),(795,73752924623204367514050724),(796,1135037413527748780),(798,201218077605934),(810,1031443076219478163),(822,1945622115810689074),(867,1783493630414766138),(885,1949886),(886,9298185943824139460677),(894,14351864145614343290884),(895,1121531005711491109),(896,14499438098204019703812),(897,14647012050793696116740),(898,10957658747848140128288),(899,14352044302795457003554),(900,981902380337037398),(901,14942159955973048942596),(902,15089733908562725355524),(903,945855437886111891),(904,15385071003414905397316),(905,31133308234815862091358230),(906,3383607),(907,3547445),(908,1860016886029533206),(911,74356907868128918665224327),(914,8412724170455587283040),(915,3318031),(916,13208337187768912502791),(917,3481873),(918,3547409),(919,5030552625516973389041000359534712),(920,1135012121739755550),(921,905332389907144840),(922,12101532530700077023273),(925,89464348038150891455676424),(927,3514649),(928,3547417),(930,12986944728737727963168),(931,1108016365921902769),(932,3514655),(933,3547423),(936,3252517),(937,3285285),(939,3350821),(940,139104127295679),(942,3285287),(946,31433842382079912250097672),(947,3481897),(948,128655813984433),(949,3547433),(950,14499618255385133416482),(951,14757656497436332810258),(952,14610298719827390726178),(953,14905230450026009223186),(954,14905446625006743552034),(955,15089914065743839068194),(956,1139544859096899772),(958,1603340298196131876),(959,14027448510),(961,3350833),(962,15503851696),(963,1265541735216627743),(964,14499618272979467206722),(966,3416373),(968,2793781),(969,2150098843603384418178676142686212),(970,1139539361538760885),(974,3547447),(975,14794766178158820032578),(976,14942340130748496445506),(980,13134568226422474448964),(982,99135754568059523376398344),(983,70730204155725630730969234),(985,1053962173398220835),(991,3547457),(992,12101532540045925842961),(993,2028429149014349121198275170451460),(994,3219781),(995,3252549),(996,3318085),(998,1261038134985228295),(1000,3252551),(1002,1098981675722252452),(1004,3449161),(1005,3481929),(1006,3514697),(1008,1878068121400131634),(1009,3187055),(1010,14610298737421724516418),(1011,10920940888539839660037),(1012,125354795368533),(1013,3318111),(1014,8634103167071704154212),(1019,75566866777478066511241399),(1021,13208337187768912715823),(1023,2810197),(1026,12581165904211053658180),(1028,80273342496875),(1029,756685010740740136),(1031,972895731307847815),(1033,1026900988382969956),(1034,900800198816596040),(1037,15973490847),(1038,3514721),(1039,954843394345042004),(1041,864771401797632064),(1043,3514711),(1044,3481957),(1045,224307821789230),(1047,2941225),(1048,15503704239),(1049,3481959),(1053,1134987379439861884),(1054,1108003719927218247),(1055,139103925887157),(1057,963850593599782998),(1060,819735405523927094),(1061,1035908187637710950),(1064,1008886589873487968),(1065,1860053722890649650),(1066,810728206269186100),(1067,657604719426961424),(1068,1134992872366907445),(1071,16779108542),(1072,9224227824150620070042),(1076,1026930674324283433),(1077,8449622214436684636296),(1078,1026915284316102793),(1080,3416445),(1081,1117012568181407864),(1082,10957852425724613115940),(1088,1400671166997897238),(1093,139103590326429),(1094,11437373174605322534943),(1109,1108005919353659542),(1110,1040455772025577638),(1120,544992735355396131),(1126,711649014467035166),(1134,106115019661366),(1141,1544768760739938326),(1155,130857253478605),(1168,3969674219586581375372662935562599130225475618),(1179,1099008066820137156),(1180,8486403092793753395252),(1187,10920940921525859852293),(1188,68916741666347340694356100),(1192,15839584432),(1203,8449559153044570308740),(1204,9335160492370966266014),(1206,7379517371482253041727),(1208,8412616116501197168692),(1210,9298185943824139755625),(1211,544992735355494422),(1212,71636529450430094686429320),(1213,125907236135076),(1214,14315051745353585434628),(1215,3088713),(1216,201218077605927),(1217,2150145892881844370974053398265860),(1219,1116972980930379896),(1221,102265185853586),(1266,1540282755446382614),(1267,16980041887),(1268,128655814025388),(1269,3416421),(1270,3468379737510031573000),(1271,436896997308620808),(1272,1540284404713701407),(1273,118761685926086),(1274,3383639),(1275,12654934849062871531528),(1276,886458763716739087168616841238),(1277,2547993),(1278,2810137),(1279,1540282755446104086),(1280,1396149973036736534),(1281,11437373172956055117855),(1282,118761685926038),(1283,6936696435076882391180),(1284,391859901322158111),(1285,12617964806318856790047),(1286,1013428127551529110),(1287,9002984002601856082053),(1288,126456656355462),(1289,1067452076055625780),(1290,1067469668241670228),(1291,134702322122872),(1292,9297884160865784561694),(1293,8006697641899207491636),(1294,8006751685094735937600),(1295,855780697969049742),(1296,1108003720128938134),(1297,16980582616),(1298,136905708282069),(1299,128658364006559),(1300,136905574113496),(1301,137455463833759),(1302,2941271),(1303,13134550210373355077668),(1304,3416405),(1305,1139544861513105604),(1306,8523368657784919367830),(1307,139104597409980),(1308,1013428676904665224),(1309,17614360195764927671581866039235985412),(1310,12986944727088527310875),(1311,1121526064957112516),(1312,136905640345685),(1313,139104060145843),(1314,139104663568468),(1315,139104663273524),(1316,16980558014),(1317,131407344517292),(1318,16040542380),(1319,9335178535360133603504),(1320,968384434159108228),(1321,15839133871),(1322,139103590285487),(1323,1013416029701980302),(1324,1108003719926571031),(1325,74357461319984127709347974),(1326,1053947328648847525),(1327,1139548161053663293),(1328,3383655),(1329,2941285),(1330,8080394567646874615950),(1331,130855844028613),(1332,9076897086833690296498),(1333,1031448573777617060),(1334,74357940935341590908985522),(1335,1121531563521777865),(1336,130855843733671),(1337,16980558062),(1338,2150158270771006118228631549427716),(1339,1396170314471628838),(1340,1139539361270243502),(1341,1387141674270367780),(1342,12581147876616525348872),(1343,1396149973036736550),(1344,62871706505693199774892168),(1345,1139539361270186141),(1346,107598235323386771133603881),(1347,2810167),(1348,76473634987712128990462130),(1349,8412616123095850721344),(1350,864791192402665526),(1351,136905708314840),(1352,1099004218328064196),(1353,1071976571437711533),(1354,136905171460325),(1355,16711868629),(1356,15973613741),(1357,1400671166997774358),(1358,9298230998519091167436),(1359,954868682508214356),(1360,16845750444),(1361,28412966863738020437475350),(1362,3468379737511575330854),(1363,130855776870576),(1364,1031448023216267433),(1365,15973613617),(1366,1531279404348096585),(1367,98966516178996),(1368,62871558931740610098405425),(1369,9298230998519090905260),(1370,12101519016052702871593),(1371,7010605009111549714582),(1372,1261030437799772177),(1373,74357940935341591244529842),(1374,8412616116498780954676),(1375,8634116660276118233255),(1376,12101532526851584983081),(1377,1053946228801650845),(1378,136349911810133),(1379,16510730459),(1380,1139544861513105572),(1381,16980492493),(1382,109961632456776),(1383,15436906723),(1384,900812295524917382),(1385,135255635271852),(1386,12080873557),(1387,8523368653936427344068),(1388,71333560125763489279221905),(1389,1098981675318534181),(1390,1139536614974136484),(1391,1396149973036613663),(1392,105563586043937),(1393,2287643984012358369288),(1394,71637267500358471861739718),(1395,138550545711189),(1396,1265559329550417942),(1397,26297162157928486757777430),(1398,125908511531209),(1399,134706147893431),(1400,963849490866184201),(1401,981897982156210240),(1402,1396151622304055327),(1403,139104731644094),(1404,1121513960731312182),(1405,819741999438938135),(1406,1396146124611698710),(1407,103374594950228148538884118),(1408,1031448573777313925),(1409,1261048030589878294),(1410,137454926880927),(1411,89464237222577360865640456),(1412,62870636653085369849487502),(1413,180871810433032),(1414,7674624745369370738828),(1415,1135017063770292289),(1416,963880277191761929),(1417,10920927395334150496294),(1418,9076870069633233969297),(1419,139104731127967),(1420,1108009217821417622),(1421,9076897086833086128283),(1422,135255903658143),(1423,1400667318371532822),(1424,13171443669380897226788),(1425,1098997070764351684),(1426,10921224649951181832200),(1427,15973589168),(1428,68916741666351189388239046),(1429,8523404687681584226503),(1430,10920940906132697063462),(1431,124825649627337670324174870),(1432,100066027806774),(1433,62870636662092569238446216),(1434,1108005919353659590),(1435,972895730301067411),(1436,9150553435095270719608),(1437,109960826789897),(1438,116560313417780),(1439,136905640607796),(1440,257522661627167870579594543126),(1441,886468435123296013548869959702),(1442,1013428676904648840),(1443,1026929028479910053),(1444,9076870067985376010415),(1445,102265051635858),(1446,123709555335328),(1447,9076870067985174544455),(1448,15237906878391454023718),(1449,75564874335441879278280861),(1450,16711589923),(1451,1035937873579024425),(1452,819750800968704151),(1453,136353670201464),(1454,1099004218327802020),(1455,1035945576267300947),(1456,186923084324932),(1457,1071983718196297894),(1458,2048231),(1459,130856984846512),(1460,1067447680156934276),(1461,9150620954448621805607),(1462,1040457422433992870),(1463,99135754491495030840434705),(1464,2109625640725028683870277619466262),(1465,7010550965916021211281),(1466,62871559003799854343397511),(1467,137455463809135),(1468,13208364209916567396390),(1469,137455463161919),(1470,13208337187768912887846),(1471,13208332683068834390054),(1472,8781587041620981964945),(1473,15503827120),(1474,1099004218328064201),(1475,1139539361538744494),(1476,1108016365720871110),(1477,9297978754048064987190),(1478,16510337196),(1479,9298194926832661831741),(1480,16779231295),(1481,206716306792489),(1482,1396251132669911062),(1483,9297978755151536250903),(1484,9261364533069014925476),(1485,1108014162871943327),(1486,125355601207437),(1487,11437373174605322436639),(1488,14647012062339642089476),(1489,9224218816401206665373),(1490,1396198901773951014),(1491,16779231343),(1492,421967749342159460831587756573731900669956),(1493,1333122667527872547),(1494,7121280982050014674960),(1495,15385052987366054699085),(1496,7563957791726800871560),(1497,138551350992993),(1498,1396149973036482579),(1499,170428463505427),(1500,1116998822607650870),(1501,16980304062),(1502,1139547058992291960),(1503,1108014166697418945),(1504,106115690315806),(1505,1396161518378606614),(1506,869299194304913553),(1507,139102650900639),(1508,887303695062114436),(1509,1261038134381240328),(1510,13208332683068297371689),(1511,7084274891259944075280),(1512,108202698242201285109932073),(1513,972895731106570441),(1514,76473708774681276130492536),(1515,14942159955973787140100),(1516,9298285048309339881502),(1517,99135754586077220890550313),(1518,62871559003799854209179781),(1519,1013416031648350367),(1520,869294244354244636),(1521,869294795519344656),(1522,118761684787223),(1523,869283249304879120),(1524,1396149973036711967),(1525,13208945174268498165830),(1526,117268165960611931365933084),(1527,972895730502393991),(1528,1585381974309847072),(1529,869298093987987519),(1530,2028404384168011847711556643110916),(1531,1135023660840157249),(1532,1117009819401953400),(1533,7969952822025367494789),(1534,9150553421901131186296),(1535,22817710147),(1536,139104597016749),(1537,1603340298196131908),(1538,58337349310482046421221406),(1539,100617461194816),(1540,206716307021865),(1541,74962403692009473789198500),(1542,1396146124410372127),(1543,7046903955029422686216),(1544,105563585945664),(1545,1117012568382709880),(1546,869298093987979421),(1547,7563957791725995540620),(1548,37480722203628425615786028),(1549,84930876043463644256976904),(1550,2040039),(1551,1013428677374107793),(1552,76473782561669114498556078),(1553,262462633281657466569179283472),(1554,74356907868128917591408786),(1555,12433582936723997425730),(1556,70730573144651400432124101),(1557,4949487368146208612756414021615816),(1558,16712122599),(1559,1639378441399271473),(1560,25390246441303525124358150),(1561,1108003720128962710),(1562,4464598511778985189412),(1563,824256599485046934),(1564,1135035764260479183),(1565,869298644079050780),(1566,1130538762374013126),(1567,103374594981762691779313686),(1568,135255904018630),(1569,2941239),(1570,137455463686303),(1571,1139542110049312935),(1572,135251675676831),(1573,9076852030493900923037),(1574,1396146124343336982),(1575,1333122667058061320),(1576,137455463809199),(1577,15385147564608570695757),(1578,869298093987979409),(1579,963857187447693335),(1580,16712106200),(1581,108202698242201286787850310),(1582,1026920227353051177),(1583,117658213859413),(1584,108202698242201286787850313),(1585,107599010100150317097787460),(1586,16711876821),(1587,1396151622304153631),(1588,86441664383096057883779086),(1589,792726454291169289),(1590,569507430690105025281710424198),(1591,11437445232199360462895),(1592,11437445226701466550279),(1593,3456759802610970293228846808983953707645419524),(1594,215511728767022),(1595,10773389459995748507652),(1596,136905171460322),(1597,1076486768202145926),(1598,1121515068766961860),(1599,1139541563313414316),(1600,1067481769916768447),(1601,128658364178609),(1602,99135754586077220420763656),(1603,812120101643003631273360564232),(1604,125908041703600),(1605,981901280825409620),(1606,8486403086198965608488),(1607,62870636653085369849487496),(1608,1099004218327867565),(1609,1121526065091354820),(1610,130857722839121),(1611,12618036868861838041110),(1612,37480722203628425615786021),(1613,12654961887705280823366),(1614,272378244514564324466885181462),(1615,12654934865557425012774),(1616,16980582590),(1617,129757473218736),(1618,123709555286176),(1619,123709488177312),(1620,1139536614974202029),(1621,1540278906820018231),(1622,31133566520765789206003734),(1623,1108005919353659527),(1624,75264155684704446714396840),(1625,8633891475346074869905),(1626,3088695),(1627,75566940623003906559590578),(1628,72241804197143180798927044),(1629,13245217148622695071785),(1630,130857387704518),(1631,59489605699247644798192750719882567717),(1632,15503769766),(1633,138003206561927),(1634,1108004270019068039),(1635,232751467765222564116929134614),(1636,188022327369783),(1637,116561655931012),(1638,1556655),(1639,73753182891143744275939525),(1640,20871848040),(1641,23019331688),(1642,9335151505515361239240),(1643,9335178535360133603501),(1644,887308094182588581),(1645,9003042535651170205865),(1646,136905574064343),(1647,136903627808903),(1648,1108012517094449353),(1649,127008761307337),(1650,9334917296341484306460),(1651,7261830578286269596025549368918022),(1652,8634089656273023344775),(1653,1695934),(1654,103374594981762692249214998),(1655,1860038328989499447),(1656,139105000005820),(1657,8043649714781443809426),(1658,120411020517574),(1659,8523409190731657060485),(1660,13909236889828251287559),(1661,604183958513321708272353575044),(1662,12027736547755672788998),(1663,139103590424749),(1664,8634116668523864129571),(1665,12147236899),(1666,3800466176181677662239),(1667,123153691910179),(1668,16711999714),(1669,8006846305219883507747),(1670,1076488968433401989),(1671,107598235323386772274618404),(1672,136905573982409),(1673,16711999717),(1674,136347830984739),(1675,127008694149296),(1676,70730204200759977669886085),(1677,135255434215622),(1678,1121531563119272126),(1679,136905708331198),(1680,107602810129427849984376867),(1681,1261048029985816593),(1682,127008962699465),(1683,11474370266987869519910),(1684,4464580470438883541014),(1685,16980435134),(1686,25234415651),(1687,12148088867),(1689,1396163716932059174),(1691,1556591)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755667,get4 s2755667 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755667 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x106c3e987830541 0x179c2f5805b096e 0x1dac5308bab189e 0x6b4696886710b6) (w 0x8b411381b10006 0x238c3018d0301de 0x23ec00c88f71a5e 0x238c301846916aa)) (q (w 0x23dc5aa88fb1a5e 0x18841f740038032 0x6ac00085d10b9e 0x162c47240018362) (w 0x342c0a340198006 0x1f1400080ef91ea 0x1f8427d89eb11de 0x647681af0362))) (q (q (w 0x23e42c285730f65 0x182407788ec8837 0x40ab40ef8c1a 0x2eac0ad822d044e) (w 0x219c3b5820f00b6 0xc0c47d80ef0d72 0x6bc0d887e109f6 0x238c0d581ad11de)) (q (w 0x1e3400c88e90602 0x51c1ee8d208003 0x6c40d5854d18fa 0x56c18688e282af) (w 0x230447d815711da 0x3e417487990ece 0x25420abc1af035a 0x23d415985c11902)))) (q (q (q (w 0x23ec300860711ee 0x106a0adc8f9061a 0x23ec47b8a950c82 0x182c306860511ea) (w 0x23da0adc15b11c6 0x51c47a85ff1452 0x3bc47d86930a9a 0x1bc42bd88f281df)) (q (w 0x3bc471830d11f6 0x22840ab815b11da 0x23a400088e701ae 0x6bc3f084fb0032) (w 0x23bc00188e50362 0xcd2000c9eb0f1a 0x153462c40198c8a 0xb5a0abc69301df))) (q (q (w 0x23940d581af0dae 0x63c680010006 0x1bc44768d0111ed 0x23ec35c860d0c06) (w 0x23e4180830311c6 0x1bd451288f282b7 0x23a437988fb0d52 0x442e88ef02b6)) (q (w 0x56c69988e682b7 0x43cb81af035a 0x56e2a786bc8003 0xc47280df0001) (w 0xc06f88e48003 0x35c2c388a08357 0x6ac477800311ca 0x600081ad91fa))))) (q (q (q (q (w 0x2e1a0d7c51d1925 0x1acc5a441b18c8e 0x8b63398d08844f 0x23c40d58a9711dd) (w 0x102c23041ab8002 0x1eca19ac3dd009e 0xac202441b91f2 0x175c2ea858908d3)) (q (w 0x13b4330458b8d2e 0x1ece1b68cf08daf 0x1f160d681ab1a29 0x32bc372863f0869) (w 0x13b420d86cf19ea 0x329c35685bb169a 0x23ba20dc00111e2 0x23c420d853d01be))) (q (q (w 0x341c00188e50002 0x60d588fb035a 0x35c45081a51a0d 0xc47281ab11f6) (w 0x6ae31986608007 0x23a40d680030001 0xf4c24540018f8a 0x6b63478a368007)) (q (w 0x14e21e9c5090a35 0x1524435441b8a86 0x146e2fd8b7c8917 0x1ca23e2c5fb16f1) (w 0xadc62a47298bf6 0x40634b810090d7 0x30d21a2c1790689 0x1a8403e48a18bf6)))) (q (q (q (w 0x23060bf8c6880fb 0x2f6a243c4871871 0x1a645ea48e38c16 0x239e3558bbe91cb) (w 0x3082407c53f101d 0x17fc2cc48e98d36 0x49e2ff81268b33 0x239a03ec50d00f9)) (q (w 0x18244e448e78902 0x16fc54248ed8c06 0x406a8bd691df 0x1ebe00887ae91e3) (w 0x23ba479cb571919 0x2ab20a1c5fb0286 0x192c37248f59462 0x1e4a47bc6710cde))) (q (q (w 0x9b418d80bd006a 0x29fc174820d05ae 0xaf43ce876b0e2e 0xb5a18dc00103c6) (w 0x1c5c18d820d048e 0x91e0f182bd0ed6 0x1fec13b85e90419 0xc6e09381e30bfe)) (q (w 0x7401a80bd0e15 0x27ac38a85d105d2 0x2fc15e87630ec2 0x17fc0dd85bf05be) (w 0x91a2f4c00103c6 0x91e16f80bf002a 0xfbc36085010cd9 0x10fc2498c2f0e16)))))) (q (q (q (q (q (w 0x17442e78921002e 0x8340188247105a 0x1f2441c85e9041e 0xb7c05f87750e0e) (w 0x78c2ff85eb179a 0x6ec15e831b0b7e 0xc6e00081270c22 0x140636285070cd9)) (q (w 0x1b0c1f789830cd9 0x124c3f28c190f8e 0x13fc4be45078002 0x1b14280866d0dfa) (w 0x124c125831b0a0e 0x20b42e885cf087e 0x2f3416f80bf048e 0xc410681270c22))) (q (q (w 0x78c2ff85eb041e 0x18f2280c0010b7e 0x29f428c4507908e 0x794028820e8bd3) (w 0x1e4e00087c28cdb 0x18c43e1c2b10cc1 0xdc458b8b9a8f8f 0x25842ce88c90d46)) (q (w 0x23e63208c788f93 0x78c2ba895d15e6 0x162415d868905d2 0x117c54c886c91f7) (w 0x21b626e8b2b0c82 0x18a467886810bad 0x1a042a3858a91fb 0x1a9c3148cf10d7a)))) (q (q (q (w 0xdcc347895718ba 0x25642c3830b1206 0x115432b497d8b02 0x28fc2c5864914fb) (w 0x19e434082410d7a 0x18a40808cf103a2 0x25722c5c3730d1e 0x195c436863b024e)) (q (w 0x1a3c33c86dd0d7a 0x1b7626e895b1206 0x21b4542cacf0d19 0x8c68c85150d76) (w 0x1b8c31881d70012 0x14644a983dd0dba 0xb742c5895b155a 0x1e74518883311f6))) (q (q (w 0x279440388011006 0x14843e484fd01f2 0xdcc347896112fa 0xbfc49a830b1206) (w 0x16044ac858712aa 0x162e2ba858915e6 0x1f6c4148cbf0ba1 0x2ab43fa87f914c2)) (q (w 0x2bca35dc5bf09fa 0x17dc32085830ae2 0x1c544fa8c3f03b6 0x47c4ae840b0e6e) (w 0x2b84030871313da 0x15e44ac87c90b16 0x24d454b895701f2 0x27d461f46dd85fe))))) (q (q (q (q (w 0x1b8416e486d8e2a 0x1f1c32b814703ae 0x16c2318889098a 0x21b439b811f009e) (w 0x2fec4ae84dd03c6 0x19f433f86a515e6 0x287435e85830ae2 0x1adc48186dd12a6)) (q (w 0x162c57085170d1e 0x3e42bc89590f92 0xbfc49a8a9712ae 0x3644aa46a58616) (w 0x162c45486a50dbb 0x1414076852a8b17 0x27923e4c4110d4b 0x29dc2f348fb93fa))) (q (q (w 0x9c6138826d12fb 0x243a4fec4110bc9 0x29de4a089bf024e 0x1fb254ac5bf13f9) (w 0x1abc34647ed939a 0x3b42944b2b8d92 0x1ae465a82e69693 0x105c53a4b5581e2)) (q (w 0x44f2852701da 0x2df640685a494eb 0x10442954bab8f12 0x1ab4287853a977f) (w 0x2f5e3c9851897ab 0x2f6e07d82c505d1 0x2fd260cc2450389 0x91406e80df01a6)))) (q (q (q (w 0x40308211041e 0x3024436885a97eb 0x334c4f24c2181f2 0x30e6356853a986b) (w 0x14a261fc19d02d5 0x1072627c0f30b42 0x3743868c558fa6 0x34c08f803118d3)) (q (w 0xe46344c818002 0x32040a882eb176e 0x1e743a089f51956 0x1ae461a886710b6) (w 0x31a600080f309fa 0x3cc640c17f023d 0x28ee0008a3a991b 0x1bf2490c0011241))) (q (q (w 0x400246fd8002 0x1c060008700800b 0x1c324c1c0011305 0x4381470d8002) (w 0x1c2e000870a8e07 0x1dda3bac0010ee9 0x43b847778002 0x1c1e00087068ee3)) (q (w 0x9ba3b6c0010ed9 0x4611426f8002 0x17be00085ee9847 0x8d2618c0011861) (w 0x45d042358002 0x31ce0008c729743 0x2432000c0011751 0x196a5d4c9b10376))))))) (q (q (q (q (q (q (w 0x1c6a65fc26104ae 0x1d52669c0630dfa 0x29ca0e1c1c30e16 0x3c4284d018d46) (w 0x340e4e180110016 0x341e31784e90cad 0xf22685c70d08f1 0x19a42f34d158342)) (q (w 0x1e7468cca6105d2 0x49a690c86710b6 0x41c29a4d2d8256 0x1982697c5110d6a) (w 0x2bda698c4f30c52 0x35c45841b18362 0x70a69ac0df1a67 0xf220e1c2d70036))) (q (q (w 0x1f9212dc26304b6 0x1bba69cc59b0b2e 0x76c5a74d3b8742 0xaf407c82e6969f) (w 0x186427986569a7b 0x11a42eb4d3f8c2e 0x186c30b84810baa 0x35060ed85f88903)) (q (w 0x17c26a1c6f11a05 0x10726a2c5f3009a 0x29fa6a3c7e50fa2 0x78c56f4d4983c6) (w 0x352e0be811e95bf 0x1a9c66f850907f5 0x27f633489fc99bf 0x30826a6c6a30dcd)))) (q (q (q (w 0xefc3754d4f83c6 0x8426a9c6191aa3 0x2c842e74d5583c6 0x355e35586e69643) (w 0x31526acc0f910d9 0x33642ea4c558e1a 0x3ec2944cd98bae 0x357627c86569ab7)) (q (w 0x357e30d861918f1 0xae430b86191ab9 0x8ee6a9823f0476 0x277411d86f71385) (w 0x8ee6a989611abe 0x32aa11fc4fd1559 0x1e7407c82b99786 0x2f0e42d89f510ce))) (q (q (w 0x17ca041c0830165 0x86411d4d5d8d56 0x8ee30d86191aba 0xbaa30dc21b05b9) (w 0x173a6aec51b0a4a 0x1b92129c24d04a6 0x357e30c861d0d5a 0x29cc4e6866f0901)) (q (w 0x21943ee844307c6 0x1ae44d489990c32 0x357c4db84110af2 0x195c4cc84cd0c02) (w 0x1bdc4f089c31a7e 0x258430b86190de6 0x8ee11d89d51aa6 0x1a8c30c861d0dc9))))) (q (q (q (q (w 0x28ea11dc23b13ba 0x2d0a160c2bf0582 0x1ba2240c41901fe 0x353a30ec6af0752) (w 0x219c3ce81e31aba 0x84a4b0c85b14c2 0x13438f499980c2 0x1dde3bb884e8e3f)) (q (w 0x1aea4d4c1b305ad 0xbbc37346bb8c0a 0x185c30c8658936f 0x27d45df423b8476) (w 0x339c385875e8c2f 0x270e27e85188c33 0x10d24e6c1bb05ad 0x31dc2e649d5808e))) (q (q (w 0xafc16b49dd8ba2 0x278616182e4857f 0x2d825a1c7cb07e5 0xa541094c7787c6) (w 0x309c26c4d3f836e 0x149407c8ce6984f 0x1742394c5bf0e52 0x146a1f6c1bd07da)) (q (w 0x354e0f28ce78832 0x1c0a6aec0610895 0x1c326afc77103c2 0x2bfa6b0c0ed01ee) (w 0x2bfe07c8031005e 0x14d26b1c0390e19 0x27fc4464d658cea 0x1baa6b3c59d01fa)))) (q (q (q (w 0x3fc3814d6986f6 0x12060f484809ad7 0x35b613982770bcd 0x6ec2df8247041d) (w 0x28be1f18a2e848f 0x35be01880390421 0x35842958d71883a 0x35ce3c484790f9e)) (q (w 0x1c3429587d31ae1 0x1c026bac0510232 0x35d43e7821103c2 0x34c4f284b51ae2) (w 0x13f407c8cab01ba 0x106429547cf9992 0x2d826bacd610e1a 0x35de3e5847907e2))) (q (q (w 0x5c4022828303f9 0x35e60cc8c370752 0x35ee45c858113b1 0xc942b14d7d937e) (w 0x29d43628853064b 0x13f44fa80dd0b7e 0x1b161f485188ac7 0x34fc10885631475)) (q (w 0x3744fa89e50232 0x35e4470456381a6 0x35fe37988bf129a 0x36064538c37113d) (w 0x8440ed8d7f0b02 0xc741dc817f023a 0x1efc15d87730642 0x45c5974d7f8ed6)))))) (q (q (q (q (q (w 0x1f941dc84170976 0x157c3638323063e 0x1b1e41f89c6863f 0x14ac2f18d7f14ee) (w 0xee408e81170422 0x214c3b98321063a 0x1dac3df8563063e 0x1b1416989f510ce)) (q (w 0x13f442e8a310b7e 0x354c06e87030e16 0x35f435c885b14c2 0x8ec06980d90de6) (w 0x8cc3b78852823b 0x1408e831f8c2a 0x34c06e82d309fa 0x216c5308d530b7e))) (q (q (w 0x3643798d7d0d72 0x146c25b863c823b 0x30bc450820516f2 0x35d43fd8841109e) (w 0x216c53089f517fe 0x28c436280d301ba 0x81627e86b910ba 0xc86334863d0bcd)) (q (w 0x1f9453a841718b5 0x13f40028703063e 0x154a2b1ca6113ea 0x178e230845f09e6) (w 0x2462363c6c71281 0x343441d476f8de6 0x40c08483a90dd6 0x1bcc2bf8581129a)))) (q (q (q (w 0x279c45f47fb8476 0x1fee37987fb114e 0x1fec44f858111c1 0x178408e86c70de6) (w 0x2ffc2b18c4f0ab6 0x354c06980d90de6 0x28c436280dd14c2 0x27d416985bf10ba)) (q (w 0x8ec27e86b910b6 0x1fee0308c86823b 0x47608e86f30409 0x35843868d6f0a55) (w 0x9cc1aa83b8840b 0x34fc10881ef045e 0x10721aac1170232 0x279453ac52b096a))) (q (q (w 0x1c043d2875b06aa 0x8143e980d90e06 0xd5627e80dd01a6 0x279429584b51ae1) (w 0x1bcc1aa47a589fa 0x8143e987a501ee 0x219c3b587bf09fa 0x37435c885b13ea)) (q (w 0x76c61b435581a6 0x46407982111196 0x2fc4bb82c901ce 0x1e9635c88670ed6) (w 0x13f43d28aad06a9 0x1ae442e8a3105a6 0x1e961d486ea86ab 0x253447088cb8c7e))))) (q (q (q (q (w 0x316e1d48d2a94ef 0x29dc2c088a7113e 0x316c4df4a779af6 0x29dc4a088d5138e) (w 0x316e06c8c3501e6 0x1b1e11d8a770d8d 0x1b1a18fc613063d 0x1f4c62d8a7501e6)) (q (w 0x216c4fa84fd0e1a 0x34c06e80d90d72 0x1441db811e8d8f 0x219c3a086c701ee) (w 0xede37983550d72 0x103438687f309b1 0xf8c5d78ab50826 0x1f7442e83b711c6))) (q (q (w 0x34c06e86b910ca 0x28c45ff83550536 0x8fa1aac6b910ba 0xd5211fc85d1462) (w 0x107208ec6f7023a 0xd563e9847918ee 0x8ec279863f1629 0xd563868354876f)) (q (w 0x1b1e48785810edd 0x1bdc08e80d91146 0x1c0c1bf8506823b 0x29846a98961024e) (w 0x8fc62a450790b6 0x8fe06980dd096a 0x14417583b10421 0x141c11f87cd03c2)))) (q (q (q (w 0x1d043ce80dd01a6 0x12d466488670ed6 0x3e44f284fd1956 0x141e35c885b13ea) (w 0x1b143818d390d8d 0x13f46558cc90832 0x34c06e80f913ca 0x27d448a80d91146)) (q (w 0x1ae442e8a3110b6 0x3152363c11d0a0e 0x32ac25a8cc9155a 0x37407c89e509fa) (w 0x28c442d89f501a6 0x1b1c08e86b910ba 0x220c35583b694eb 0x230c0c8818d121e))) (q (q (w 0x2bfc4848c69023e 0x1b1c4898a750826 0x32ac4f284b50a0e 0x27d408e8cc901f2) (w 0x219c42d879d0e82 0x259208ec4fd0d72 0x22a21dbc94d05f6 0x3392283c8a705f6)) (q (w 0xc943b946c786ce 0x2c9461b43258cca 0x232460582c90366 0x13345724a75926a) (w 0x250449d85b3146e 0x16042a98a7505f6 0x1adc34d86c70a0e 0x1dac2e385210a2e)))))))) (q (q (q (q (q (q (q (w 0x39c432881d10ce 0x13f4293840b186a 0x29d635c885b13ea 0xedc360832510a5) (w 0x36408b811914ea 0xfb4362870b0ac6 0xb4c27e85bf0ff6 0x27ac518885b023a)) (q (w 0x1ae443287dd10ba 0x30d407980f701da 0x24d44f388c88ff7 0x84c13581ee94eb) (w 0x33f42d94a77841e 0x229c2c08941155a 0x1a6c3638c0b05f6 0x2174518811d0d6e))) (q (q (w 0x27d42938865103a 0x35843e9811701b2 0x29dc0d984fd10b6 0x3b406e87010eb6) (w 0x30d407b87fb0232 0x2c9635c88670ed6 0x15bc62dc57f15e5 0x141c2d98959190f)) (q (w 0x231c43588869993 0x33241b28ce585f6 0x12b425c80a50a0e 0x314c1aa80770956) (w 0x29dc0db8b25076e 0x143ad871d063e 0x45c08c87010dfa 0x3cc3fd80d901ba)))) (q (q (q (w 0x30d429380ed01ee 0x1dac08e82d309fa 0x217451888670e5a 0x219440e885b13ea) (w 0x16044a047fb8d72 0x29d417d8b25914e 0x19142bf800a9993 0x40c08486eb1046)) (q (w 0x22a44648d790752 0x8ec2ad893512b2 0x35be02d82129a1b 0xf242e5828f175a) (w 0x25041b281a50db6 0x2f0417d88a7129a 0xc7418c8cc91a1a 0x146442982bb0ee6))) (q (q (w 0x1c2c2cb8c4f0abe 0x1b1406c80d30ac6 0x17842df8d5307da 0x1dac08e82d309fa) (w 0x21c44f58a3110ce 0x216c53089f510ba 0x33222b1c7fb0d72 0x83a664c597189e)) (q (w 0x3dc028852b0072 0x1d6c08c8a769a1b 0x343411f87010a56 0x27d4433876b09fa) (w 0x35c606980dd10b6 0x302e34d86c71815 0x214c18e82c717d9 0x14642e585c90db6))))) (q (q (q (q (w 0x21c4518885b0abe 0x26dc2fc42c790ba 0xb2416e86710ce6 0x132c04a8ac30d66) (w 0x15fc2b78af30c96 0x16940be888909ea 0x256406c88a90366 0x216c4fa852b0816)) (q (w 0x1d04105811f09fa 0x254c11d86b910ce 0x1c34408852b0826 0x11e43cf8d61040a) (w 0x216c4fa88670ed6 0x257449a895f01ba 0x6dc163885d18a6 0x1ae406c80d31ae2))) (q (q (w 0x208a04ac4fd05a6 0x4b410884f51562 0x5b40ed81f90136 0x6641d482f902e2) (w 0x2324073811912a6 0x12bc2d1852b0e6a 0x256404a84ab096a 0x27d4433876b09fa)) (q (w 0x1ae443287dd10b6 0x1acc16480d91152 0x25945d9893512ba 0x6cc06c86b71816) (w 0x1fec2b1811d1ae2 0x2f0437440958d72 0x1a142c089410b3a 0x1b1c45382dd0cfe)))) (q (q (q (w 0x253218ec69b05f6 0x23dc16e45c985f6 0x2f7442482cd0022 0x13d41b2857f0ade) (w 0x251445389411276 0x5f40ba82fb110e 0x82c01685a5023e 0x35843868811051e)) (q (w 0x6cc23c879f1ae6 0x2945d6420b8476 0x5b403b812f0792 0x231c1b2871d034a) (w 0xbec28386fd1282 0x39c07b81170232 0x12f42d1852b1782 0x237410584b5095e))) (q (q (w 0x1cb43b58741155a 0x216c4fa8a3110ce 0xb1c42e8c5301ba 0x6dc0d9831d0b92) (w 0x1ae406c80d31ae2 0x172437884fd05a6 0x35c40d98095063a 0x4743fd856301b2)) (q (w 0x301c05f40778d72 0x1eac6278388812b 0x1c0413b84790586 0x49c6ba86c505d2) (w 0x1e740f18d5312c2 0x298442e8a3110ce 0x279427e8cab096a 0x1ae442d89f501f2)))))) (q (q (q (q (q (w 0xe22105c0d301ba 0x9b4163c76d0f56 0xb0c10881b718d2 0x144686841305d6) (w 0x82c11f81e119f2 0x12d4433876b0f3a 0x3e44f284fd1956 0x82e35c885b13ea)) (q (w 0xa3c0ba8bf305d5 0x8fc3e787cd03c2 0x22ec09383e306ca 0x82c3088c0312be) (w 0x3e465589e501b2 0x27d4530809500ee 0x1e743a0876b13d6 0x1ae4433885d10b6))) (q (q (w 0x240203bc11d09fa 0x474481823f85f6 0x2d4c120426d80ee 0x79c3ba82431542) (w 0x1bac13f863b16f2 0xaec161839d0792 0x243c4618853034a 0x1c2c2cb8c4f0abe)) (q (w 0x35d420c86c508f2 0x298448a89050b7e 0x279427e8cab096a 0xc7611d89f501f2) (w 0x230c25ec39d1a55 0x158e2c0890f0b3a 0x172e46186ab0ac1 0x12d41aa841318d2)))) (q (q (q (w 0xc7448984fd1956 0x36445180dd01a6 0x241448a885d1462 0x216c4fa80f913ca) (w 0x158c48c8c530d72 0x228c1b2831d1226 0x279406c80dd01a6 0x28c44fa826d01f2)) (q (w 0x240c35c885d10b6 0x229a03bc11d00ee 0x30da08ec9431116 0x2534470826d8592) (w 0x16cc6bc8958863b 0x10445eb8519091e 0x207442e8a310bc2 0x13f429383cf10ca))) (q (q (w 0x7ba1aac85b13ea 0x30640e28211044a 0xb241aa41ef94ee 0x39c49a88c91152) (w 0x1c2c3aa81ef186a 0x149c1e787010eb6 0x1dac42d89f509fa 0xd5616986b910ce)) (q (w 0x894126838b0771 0x89660c81c50452 0x360461b858111a9 0xc72114c11d0592) (w 0x83c0ed82290de6 0x1d541aa86f7044a 0x464380870b0f56 0xb4c06c80dd022e))))) (q (q (q (q (w 0x219c3b587bf00ee 0x3dc07680f901ce 0x149c1e78c3501e6 0x1ae442d89f509fa) (w 0xc7660285068453 0xb4c60c80ab19c9 0x2945f383c88157 0x84c135828f0112)) (q (w 0x2f041b280ab041e 0x146424784950a0e 0x7bc208841717ae 0x1c2c390875b0eaa) (w 0x37408b81190e02 0xf3c11483af01b2 0x3e407680f701e6 0xb4c27e8c350a4e))) (q (q (w 0x219c396876b00ee 0x216c4fa885d1462 0x12bc23c40a58d72 0x143c9831f0e6a) (w 0x3b407c83cd1ac2 0x9b446440ab8a4a 0xebc18e4229926a 0x9b627a845e84d7)) (q (w 0x256445482c91af1 0x136218ec9351192 0xc7411282130536 0x34e43c984710e6a) (w 0x149407980e70156 0xc7c3f787ab0e06 0x1d540f785e1000a 0x3dc380875b0e16)))) (q (q (q (w 0x1692112c2d301f2 0x3dc380880d01e6 0x1bdc53a8bb2863b 0x894233846b063a) (w 0x216c03b84fd0a32 0x28c4433876b0f7e 0x1ae443287dd10ba 0x34c06e80d9014a)) (q (w 0x46408b80f301f2 0x65c0d288d4844b 0x94412686da863b 0x9ac1478213038a) (w 0x332428383b7063a 0x34e428c80ab0abe 0x3e44fa82d309fa 0x9361d780f301ee))) (q (q (w 0x11ac135c4670b49 0xedc17d811c86ab 0xebc12683550de2 0x20343aa831f044a) (w 0x1c0438580050e06 0x216c03b82d309fa 0x21c451888670ed6 0x1ae443287dd10ba)) (q (w 0x34c06e80d9014a 0x46407980f701f2 0x1ae442e8a3117fe 0x1c3460c8d0c844b) (w 0x3432126c757040a 0xc7c3a98005038a 0xc52002c9f50456 0x1d540f7431f85be))))))) (q (q (q (q (q (q (w 0x104c380870b0eb6 0x11ac6bb80610822 0x217451880050b4a 0x93440b852b096a) (w 0x27d406e80d312ee 0x1ae4433876b10b6 0x29435b831f09fa 0x161698077044a)) (q (w 0x11821c5c5af023d 0x306410743b7809e 0x31543aa81e31aaa 0xedc1c544958e16) (w 0x257c23c83df12a6 0x14ac25a840b0e82 0x34c1128977049a 0x1dac42d89f501ba))) (q (q (w 0xf74169807710ce 0x1ae442e8a310a32 0x154c052859709fa 0x1adc29080050b52) (w 0x1600286f70a2e 0x132c5b380ad08bd 0x13d42b78af30c8a 0x1d0408f817d1112)) (q (w 0x27d4295840b10ce 0x123445483dd10b6 0x28c428c83df12a6 0x2b627e86b910ba) (w 0x13c02d826d1111 0x11e41ef8953015a 0x14ac205895f12b2 0x219c3b58977049a)))) (q (q (q (w 0x28c428c83dd05a6 0x216c4fa8c4f10ba 0x20fa056c4fd0d72 0x24ec4ce826d8476) (w 0x145c35b86f30bc6 0x13c1ee840b0a42 0x14ac42e8a310a32 0x18427e885b13ea)) (q (w 0x1ae44338741191a 0xedc0f18b9e876f 0x3234030805118aa 0x1dc002859d015a) (w 0x36443387410f3a 0x12d44bb80d301ba 0x216c4fa82250a56 0x1605284fd0d72))) (q (q (w 0x1dac67c8adb1a19 0x2b642d89f510ce 0x12d41f8846b0b49 0x93440b87cb0a56) (w 0x1dac42d89f512ee 0x28c428c82d310ce 0xede27e86b910ba 0x29a283c58113bd)) (q (w 0x1dd414b8213049e 0x11dc2af88530586 0x7bc0ee80890b4a 0x1d343ad87550326) (w 0x1c043858bf50e42 0x10f4209811f0006 0x14641db80610822 0x2174518872d0e82))))) (q (q (q (q (w 0x205c29584b501b2 0x3740698977049a 0x219c3b5885b13ea 0xebc27e82d30d72) (w 0xba41c283208113 0x29e63481e315be 0x64e1078c190421 0x1ac03380190411)) (q (w 0x47c0be888717c6 0x24ec2f1856f009e 0x1adc5f082fb1282 0x219c3a085210a2e) (w 0x216c4fa852b0816 0x2174518851907ba 0x29c11d84fd0d72 0x29843ce83f1091a))) (q (q (w 0x25dc126884f0f96 0x219c3b5885b13ea 0x2174518851905a6 0x141a053c4fd0d72) (w 0x22ec3d383530db6 0x1854119822b1382 0x104c23c870b0c1e 0x313c28c80a707be)) (q (w 0x21744388a310112 0x93429584b501b2 0x27d406e80d312ee 0x1ae4433876b10b6) (w 0x2261d784fd05a6 0x29e17d811d1299 0x65c1ce869b0889 0x30ec45b88d713a2)))) (q (q (q (w 0x179c13b8388823b 0xbac17486690586 0x1c0462a87ab03c6 0x29c08e869f015a) (w 0x2984433879d1876 0xebc42d89f50a56 0x2262053c9770de2 0x63c45d88db0c4e)) (q (w 0x1841ef811f08f2 0x165c2ce8519014e 0x12d412680050112 0x34c11289770a56) (w 0x27d405280d901ba 0x216c3a0876b1462 0x13f435c886710ba 0x8fa002c07705a6))) (q (q (w 0x17846bc408981f2 0x24141f8846718aa 0x279c48c40a58592 0x11e419288530d82) (w 0x10441ef840d0006 0x240448a82d3014a 0x149c3e589050e16 0x1ae442d89f509fa)) (q (w 0x2964f3876e8007 0x28c427e80030a31 0x228c48786b910ba 0x155426685ba8007) (w 0xd543c9843b0892 0x1f7429085170d6e 0x241440b86b910ca 0x228c461890f0332)))))) (q (q (q (q (q (w 0x13f400185250a32 0x39c35c885d1462 0x358448186f71186 0x3dc07981190112) (w 0x37403b890501f2 0xe00280d901a6 0x296a044c0a51201 0x106448985c30d56)) (q (w 0x24143c980a5805a 0x222053c40b1222 0x22648186b7063e 0x230a056c70116f9) (w 0x178c48440898112 0x224646804f087e 0x148428b86b707ba 0x14ac20588670e82))) (q (q (w 0x1ae442d89f50006 0x1464002890309fa 0x13f435c885d1462 0x11e462785ca8113) (w 0x104420989130e1a 0x37448a8905014e 0x13f429584b501a6 0x216c4fa800313ca)) (q (w 0x1dc1b282fb0d72 0x1406c88a30112 0x13f442e8a310a32 0x241405640a78d72) (w 0x102c05240ad896a 0x47615b83c8814b 0x220c000824313d2 0x2454482817d02a2)))) (q (q (q (w 0x13c2f141518476 0x2b40a8811f0413 0xf7c48480a518aa 0x148428b86b707ba) (w 0x219c3a0879d120a 0x12d420580d301ba 0xc4f284fd0a56 0x240435c885b13ea)) (q (w 0x1dc488836505f6 0x228c044890f034a 0x29c235800501b2 0x217451884fd0a32) (w 0x1bc448c40038d72 0x228c001888b0113 0x1dc002891101b2 0x23144f389328007))) (q (q (w 0xc18b40059236 0x4442a40778d6e 0x29e2c08932814b 0x4b4007800b10a9) (w 0x1bac264857f0ade 0x246c1ca8a5702da 0x24a418e823b118a 0x3e407380df15aa)) (q (w 0xc03b8c3501e6 0x24a40538ad480ef 0x1c2c3b940a781be 0x29e37980a6815b) (w 0xf2417c82a50135 0x1bac0a586850992 0x4bc0b886af0dd2 0x8ec0d2839502da))))) (q (q (q (q (w 0x52e07380f3118a 0x5462b083691719 0x313c4628bc10d5e 0xd62112c91b09fa) (w 0xe5c37583c90c9a 0x35d4102892d051e 0x14ac25a822508f2 0x16044998c530296)) (q (w 0x82c48e891b034a 0x219c3b584fd014e 0x1ae442d89f510ba 0x24bc48f80d315aa) (w 0x52e11d80df1252 0xc06f80a71239 0x2c00780a4814f 0x15542dd849b0efe))) (q (q (w 0x11ac2ad8d770876 0x247c290851708e2 0x8ec49481a5125e 0x3dc0558518814b) (w 0x13f423c84b50a56 0x9ac497891f13ea 0x752052c817014a 0x176c00583c904ae)) (q (w 0x124c36d86450676 0x11e4246851907ba 0x1b3c05285a3189e 0x1bac33886810d7e) (w 0x28c41cb86af0dd2 0x69443287dd10e2 0x2b5449585811266 0x216c4fa814b049a)))) (q (q (q (w 0x13f406988670ed6 0x217403b891f125e 0x24a405386b70d72 0x2ae11d800301be) (w 0x296462839d0149 0x31a420c82090929 0x14641ee83df1246 0x12d40528c4f08f2)) (q (w 0x2ac48d8cab0816 0x24bc0a5824d014e 0x37c56a80d3123e 0x1dac27e85210a2e) (w 0x27d442e8a3110ce 0x1ae443287dd10b6 0x37403b86b70006 0x2af4266845a80ef))) (q (q (w 0x2965b085b307ba 0x45c6b0874508f1 0x149c1e780dd125e 0x27d4432881d09fa) (w 0x1b1461a86b910b6 0x217451885c7014a 0x1adc29085a90aa6 0x30d408b840b0a2e)) (q (w 0x219440e84fd0a4e 0x29635c885b13ea 0x14642d9848f0f25 0x1d5405281ef0822) (w 0x464380870b0eb6 0x219c3b580dd022e 0x219440e885d1462 0x30d407b80ed01f2))))))))) (q (q (q (q (q (q (q (q (w 0x27d427e8527079e 0x29606f86b910b6 0x24ca053c9e70625 0x231405380ab8de2) (w 0xc35b80a50b3a 0x23fa03bc0df00ee 0xe001807701be 0x2de2052c4f308b5)) (q (w 0xb0c3ba40a784ee 0xf942068d0a8233 0x7be0fc85f48297 0x1dc2102c0150fcd) (w 0x170c65e42098526 0x1abc17c420b8c7e 0x8ae11d8c7e844b 0x822119c23b0741))) (q (q (w 0x160445b4209852e 0x18a42ec423f937a 0x9ae1a082be849b 0x49a0a0c1410771) (w 0x1ecc45242938c7a 0x12f446242979256 0x33044ae42a5925a 0xc8602281fc857f)) (q (w 0x52e1ef84130295 0x2e3453983291495 0x9342ea825d0cf6 0x1b2467886290d2e) (w 0x1674470425d8476 0x1abc1cb8a48864b 0x170c31f85f2872b 0xe5c37443a18d56)))) (q (q (q (w 0x78c2f643b78d5e 0x10f6262865687e3 0x10fe48d83951239 0x2ed2222c67b0ba9) (w 0xe84496447781f6 0xe844ec44959256 0x107225ec1db03c6 0xa9448e441d83c6)) (q (w 0x141e2e185d4854b 0x902292c23b13d1 0x8ec1c742418476 0x158611d8ab2871f) (w 0x2b0a2b1c23b1505 0x8ec1ab45af8476 0xd6611d835886af 0x289a2e5c23b1539))) (q (q (w 0x8ec52e45f58476 0x1b0611d8b868c1f 0x2e6a363c23b14f1 0x8ec005471d8476) (w 0x3e11d800e8017 0x174a008c23b0021 0x8ec3a345d38476 0x1d1611d88e88e43)) (q (w 0x2b4a3a3c23b1855 0x8ec625474d8476 0x1d5e11d8c288ea7 0x2c523b4c23b0ed1) (w 0x8ec3ca476f8476 0x1e5611d8c828ee7 0x32ca0a2c23b0289 0x8ec674479f8476))))) (q (q (q (q (w 0x1eae11d87ae8f4f 0x34ea239c23b08e5 0x8ec55f47af8476 0x6c611d81b08f67) (w 0x92211dc2c310a5 0x1b0c11d47cf873a 0x6cc147820c8477 0x1fee00588548fcf)) (q (w 0xd4a406c37f0ee9 0x10fc499425384a6 0x2c008884886a7 0x20fe31f892c887f) (w 0x2c429c0111075 0x136e27384db0f4e 0x2c008800f1095 0x1de101807689cf))) (q (q (w 0x34c1f48d7508f1 0x13f406e851917fe 0x251417d895c8f4f 0x236e34086e49133) (w 0x2f3c0cd819710f9 0x229c313888691bb 0x7cc15f46278602 0x47c0c788990c4e)) (q (w 0x3584295840b0062 0xfa43f284790e06 0x14643d380d901a6 0x28c404a89f501ba) (w 0x219c42e885b0e82 0x166c03b84fd0d72 0x1bc447042bf8b2e 0xe2a15fc003057e)))) (q (q (q (w 0x32ac1f48d470062 0x27d455685190f4e 0x217442d87411462 0x2fc07c86b910ce) (w 0x166c2cb82bf05be 0xb6c1cc42bf89fa 0xfa45d584b50976 0xe2e27e851917fe)) (q (w 0xfa42e686210df5 0x1ca429583cf1756 0x20443f5875d10f6 0x16fc03b84fd0b4a) (w 0x12d425d83988b4b 0x27d453088290b4a 0xe2e1c587f50ff2 0x226418381f30451))) (q (q (w 0x9220f9c07701ce 0x7cc29542299782 0x14641f48bab096a 0x216c518809513ea) (w 0x13f41c586b910ba 0x1d7c11781ea812b 0x179c20c870b015a 0x2b20f5c5bf0732)) (q (w 0x18f4117827519ce 0x3046ba884f03d6 0x216c3f08a6101ba 0x16fc03b84fd10ba) (w 0xb4c35c885b13ea 0x30617e8934815b 0x157c05688990452 0xc04a847108ea)))))) (q (q (q (q (q (w 0xb840534095857e 0x1b6c31180010eea 0x1c2c16187a304a6 0x16fc20c87e10dfa) (w 0x27ac07c82df017e 0x121c62d40a790e2 0x171c18389591152 0x12d45d5855b01b2)) (q (w 0x27d428c8cab07d2 0x1ae442e885b1462 0xafc04a82df017e 0x197a04ac00309fa) (w 0x27d43d340ad8c76 0x7ae42e885b1462 0x31a20f9c3070005 0x28c44fa8aad0f4e))) (q (q (w 0x282435c885d10b6 0x7cc060422989fa 0x168c00182290183 0x2aa04ac0950b42) (w 0x246a129c09501be 0xc15fc0df0602 0x1bac053883e8717 0x23145d5839d0abe)) (q (w 0x34c1f484b51266 0x146465580df01b2 0x28c44fa8a6101ba 0x219c42e885b0f3a) (w 0xe2c16f80bf0d72 0x29e129809509fa 0xafa129c0df1239 0x29c2d185a10452)))) (q (q (q (w 0x256001809504a6 0x227a053c7ff177d 0xe2e18e88b5033e 0xd6223ac64716cd) (w 0xacc3758c150c8e 0x37c462855f873a 0x1696001859d15aa 0x1fea2e6c62d0a49)) (q (w 0x1ca60088627801e 0x16840a589230032 0x157c2bf856f118a 0x1464655891f0566) (w 0x217442d8a3113ea 0x34c06f89290d72 0xc2d28ad5057e 0x2d720f9c4fd03e6))) (q (q (w 0x7244bd42bf8392 0x169619d86da8abf 0x1a2430f8b9505ba 0x72c2ed85d90cf6) (w 0x21c428c83dd0d3e 0x219c42e879d1462 0xbf449a80f90d72 0x94c03b890312ca)) (q (w 0x2540f9895b09fa 0x1abc1198b8c812b 0x1ae40f582a483e7 0x165c06f8003060e) (w 0x7ae04a859d0b36 0x2b52114c5a10451 0x1d7e494875d8b02 0x7ac06f8003060e))))) (q (q (q (q (w 0xc1c14b41eb812a 0x1b2400180d901be 0x1d7a0f5c09503d6 0x44405429781be) (w 0xcd44a947a38016 0x13f428c8cab0296 0x118219ac94f01a6 0x47c0c7888900de)) (q (w 0x102c0a58953066a 0x27d428c8cab07ba 0x216c07c87411462 0x1ae449a886710ba) (w 0x165c2a980d305fa 0x1adc29085170b52 0x94c03b8903129e 0x1604608433589fa))) (q (q (w 0x2540f5833512b2 0x7ae622871c812b 0x173a19ac3ab1999 0xb2c4b447a78b7e) (w 0x293437747eb8cfe 0x246a3fcc6850596 0x37c46247fb81be 0x202e17e80028fff)) (q (w 0x172a408c6f70129 0x358c29548298c7e 0xe0407e8b9f08ee 0x214a23bcbab08f2) (w 0x178a41fc00b001e 0x1554387883b00da 0x16ec04b816702ca 0x138426586eb0bbe)))) (q (q (q (w 0x6642bf883f0c8a 0x11dc2ad85a111c2 0x32ac45f840b096a 0x13f4290851701b2) (w 0x238204bc9c70d6e 0x19ec3408c8d03d6 0x157c2f185db009e 0x27444ce81cb0d3e)) (q (w 0x32ac1f483df0816 0x14641ee801d012e 0x1e743a08a3113ea 0x1ae4433885d10b6) (w 0x145c3798919129a 0x1dc35b84fd0a42 0x7605f8811012a 0x25e1d583a30481))) (q (q (w 0x25400e86f315cd 0x59606f8928803b 0x721efc6f30129 0x761ef8ae71016) (w 0xf7e1cc89810a35 0xdcc33f821f0bc5 0x264446a88b503d6 0x87e1b886c90d36)) (q (w 0x47c1f4c18d10f9 0x13cc22f804f00de 0x8a410f8581115e 0x32ac07c840b096a) (w 0x1adc2908517164a 0x27d443387410006 0xf7406c8aad10b6 0x1ae442e8a310a32))))))) (q (q (q (q (q (q (w 0x7404a86f709fa 0x7412e823e843f 0x14641ee80d90dee 0x25435c885d1462) (w 0x87e405821f09fa 0x1baa114c5bf0ba1 0x37c495423f8756 0x87c37b829688ef)) (q (w 0x340a00ec01d012a 0x22d432285890aea 0x87e3798958812b 0x90214bc6f31191) (w 0x88c2adc2a30556 0x20460cf88c68bc7 0x214e1d2839f0481 0x30448d83011239))) (q (q (w 0x37c37b80038006 0x21f607c8c348183 0x24ca060c01d0182 0x131437248998b92) (w 0x197a47bc43911d3 0x9fc36349618c8e 0x13a468386e30cc2 0x197213fc69b0c5e)) (q (w 0xd7c363855b0c8e 0x1b2431786e30936 0x3c00949778d36 0x10224c0c00b0022) (w 0x21f400149b78102 0x193457b4003803a 0x1bcc00249e98d56 0x364592400581e6)))) (q (q (q (w 0x1440586f3129a 0xc060801d186a 0xe06f801d10fa 0x161a181bf05ad) (w 0x7631f82ab0cb1 0x10fa060c00f0f45 0xe341204343801e 0x7b613981ec887f)) (q (w 0x10fa3d1c8111281 0x284c32c43938726 0x40c0848850887f 0x34c06e870c9017) (w 0x21f651886c49023 0x28264298ab70481 0x272a513c7690791 0x272e0d981cb0efa))) (q (q (w 0x36416e83731175 0x272c37989df0d36 0x21744f587e10576 0x13f418386b912be) (w 0x1dc48a86130c2a 0xe06f8003125e 0x1de5df8a2d16fd 0x227a309c0d91169)) (q (w 0x72456e461581b2 0x28b632185f29397 0x1384525c56f10e5 0x292a52bc5bb0afe) (w 0x2e8a52dc57f090e 0x295a52ec2411542 0x2a645504a758346 0x3f42ce89e494ef))))) (q (q (q (q (w 0x2a0e64f8caa94f3 0xa8c54ec6490cb9 0x2b12558c6c70dc2 0x29c5564ab38b02) (w 0x204423c40a789fa 0x10640f482ec956f 0x15bc2bf801085db 0x20164028518957f)) (q (w 0x23142e2c39d0b89 0x27de4fb8caa9587 0x47a569c4f91109 0x326c5df45ab8b56) (w 0x1b9449689390c76 0x10ec34085bd0b86 0x2b76624871c95b7 0x252a58ac6310359))) (q (q (w 0x2c96185800305fa 0x2ac230bc6170e6d 0x2d944eb4b5d89c2 0x278c55989c496f3) (w 0x102c66089d696fb 0x32ac5df8b8783b6 0x1cdc1c089f515c6 0x1740cc811f11be)) (q (w 0x29d444d8a57031a 0x148428b899b0aaa 0x2b1407c89c509fa 0x15fc5254a758006) (w 0x2b1436a8a5a9497 0x2d9a5cdc003138a 0x17625d1c6470546 0x156a5d5c62b07ee)))) (q (q (q (w 0x16bc52580190faa 0x2e6c34f81cb1746 0x258c4e28ac514ea 0x2c945be8003060e) (w 0xc1c4b14a758006 0x2de25bec0030dea 0xe8c2ad4b9b814e 0x222e4458ac4975b)) (q (w 0x64539867f0c35 0xdcc2ba88730c8a 0x273c5cd8ac51336 0x25dc36480f91116) (w 0x29d45be89e3142e 0x222e1858003164a 0x158253ac30d1239 0xd641b485618c8e))) (q (q (w 0x2b0e2ce8ac2964b 0x189e2b78abf0c4d 0x2b5437a89290afe 0x24cc37a8929090e) (w 0xbb41a5800096fb 0x2e3430f837b0db6 0xf741f2855f147e 0x21c4518891f0a32)) (q (w 0x1e745ca8adb1002 0x153c4918bbf100e 0x24a45be869118b2 0x13f4186891d0dea) (w 0x246c07c89330d46 0x222c0018931060a 0x2df4689888b125a 0x222c498830d123a)))))) (q (q (q (q (q (w 0x27f417340018006 0x201c401879d1066 0x1d7400042ed977e 0x1b8432c43e59116) (w 0xd842b1855b0c8e 0x16740f588c493fb 0x23dc212800e95b7 0x16cc02784cd08be)) (q (w 0x27d43a08819023e 0xf7456d89e5100e 0x15d430f8631100a 0x13f44fe86e3070e) (w 0x24a4182891b01f2 0x31642a886c90d46 0x148400189310d1e 0x24ac49685bf0a2e))) (q (q (w 0xc4988ad5183a 0x156c323843e900b 0x2abc36a83610ac6 0x1b2440285c719e2) (w 0x41f289290322 0x222c4988a751116 0x18ec17640018006 0x1a8c6508a7306f6)) (q (w 0x15b42be872885db 0x119425f843887cb 0x19ec2ed443f88c2 0x9cc11a48058cde) (w 0x1bd44f1423585d2 0xe961d282f89117 0x198253ac17d1135 0x37c0004aaf89d2)))) (q (q (q (w 0x2df62a78ca495b7 0x2e56027840b08bd 0x282e5058a871119 0x26f2543c6f5137d) (w 0x1a4462c4bb58dea 0x2f863168660979f 0x22325f1c19916f9 0x2f9e07e859d1102)) (q (w 0x27925f6c0930171 0xdf440648eb91d6 0x19341d58af6901b 0x18d451b4bf58d56) (w 0x300e1198a4897ff 0xd842b1855b0191 0x4042ad815e980b 0x21cc602c629180a))) (q (q (w 0x902603c5890aea 0x154435e4c0b945a 0x30a62a88c589833 0x134a615c6a302b5) (w 0x298428044d38b12 0x9e013814c986b 0x20b4412876b1869 0xaf42df81bb0b9e)) (q (w 0x31262928a48986b 0x6c2625ccff0a49 0x19343734c5b8776 0xdb445c86c10a4a) (w 0x2472634c6c906d6 0x63c55c4c7f8b16 0x320e15786609573 0x1d0464dcab91109))))) (q (q (q (q (w 0x279445288070342 0x327e48d80f901b2 0x1af42a884f70cc1 0xadc27b80ac9967) (w 0x248c55c88850bce 0x2a8c38987370cd2 0x23fc07c81e310da 0x3e44f288031066)) (q (w 0x13f4184892d1236 0x175c2be8468815b 0x23fa234c6291926 0xc0c4804c938612) (w 0x13c26689789993 0x47c2d983bf0a4a 0x221415281811492 0x27d43a088191572))) (q (q (w 0x2b0c64f8529100e 0x3e416f84fd0612 0x1784364868f0dc6 0xc2456180ac854b) (w 0xa9436482df15b6 0xd9c56a40ad81be 0x2b6056897986da 0x327e18483031235)) (q (w 0x37c64980df015a 0x1d7a056c6a315b6 0x37c056875f8612 0x2b6e06c88a2815b) (w 0x158c1ba86470455 0x1b1c5ff871c86eb 0x31fa5ffca490756 0x2b60568c9381be)))) (q (q (q (w 0x257c18480df125d 0x19042fb40ad815a 0x36463482a499cb 0x24b464f830d11fe) (w 0xadc65942a58612 0x221415285ff1426 0x279440387411572 0x327c36480f91586)) (q (w 0xc2418680df11fe 0x1a3c36a85210a2e 0x94a152c5a9015a 0xa946494c698616) (w 0x25042a7893a854b 0xa9406f875e9927 0x31a663489028ebf 0x11a2659c9530c16))) (q (q (w 0x256c28b85c30d1e 0x1af44ac854f1966 0x1d7c34780ad054a 0x25743028c6888d3) (w 0x25642a7895308d2 0x1a3c15286bd0ebe 0x230a056c6a3015a 0x1de469542a5833e)) (q (w 0x1d7e320865e88d3 0x31a61e48b530ed1 0x3352624ccff1891 0x3122659c5c30d2e) (w 0x9ec2fb4cd58d56 0x34ac3ac865899cf 0x176a3acc7950c7e 0x1982674c3fd03a6)))))))) (q (q (q (q (q (q (w 0x1da41fb87ab09ba 0x1eae2eb85d50d96 0x33e648786091379 0x1eaa683c6971591) (w 0x1a5c67881010d02 0x1da452947ab8c52 0x18a4678835b0d82 0x342e36488ed14a7)) (q (w 0x3436495860911fd 0x2442685cd0b1225 0x1752659c8f31966 0x2b2431481cd1996) (w 0x2fc2564c6970b86 0x1eac4e74bf19032 0x1eac4884ccb8bfe 0x29544884d3b9212))) (q (q (w 0x2b43ac89d69a8f 0x35c618389169ac7 0x1b041b5852513d1 0x35ce435889a93d3) (w 0x2b46bbc0df1261 0x83c027845c9af7 0xf740d9840b09be 0x146416e85eb1136)) (q (w 0xaec33488331572 0x200c39b87610fea 0x78c4f2886d1546 0x21cc4e2855301f2) (w 0xbec2ba85811296 0x13f42908517158a 0x1a6c51b84a51996 0x96c1538a5c88bb)))) (q (q (q (w 0x237c1ce81970792 0x2b1455989c50b3a 0x117426fc69b146e 0x24c222ec0ad1af6) (w 0x117448b80df060e 0x358c056899b015a 0x1d64685445d92f2 0x332e00186030406)) (q (w 0x44005800f1029 0x3e407987a29ac7 0x1d642fd8d0a8f47 0x1d644964d0b9a76) (w 0x34ee00185fb01be 0x34ec3648cf108ed 0x332c0018d0b060e 0x24b222ec97908ba))) (q (q (w 0x27124b8c9711592 0x5d426685ad0b76 0x200408f88e313ca 0x13f447a87390fae) (w 0x148428b843b0aaa 0x1da22d6c0f900c2 0x137c38947d78202 0x16b44e78cd513ae)) (q (w 0x35c46bb836701f2 0x2b46bb82fb1296 0x37c4b844df88ba 0x181c3068cb30c02) (w 0x117421d84df0006 0x181c65983070a2e 0x10ec26f80030c1a 0x339222ec51708ba))))) (q (q (q (q (w 0x18c400e44df8846 0x16b622e8252803b 0x1aac12087b31459 0x190453884de8e27) (w 0x15d42c48af309ba 0x1d7a3d9c0d91152 0x1ecc481475f89ba 0x181c2fd895312ba)) (q (w 0x11744b180030c12 0x137432b47b3815a 0x1b2c1208af30c86 0x1b2e3148cf10202) (w 0x195c32c844d19cd 0xfdc36586c70c86 0x25742e18ca90baa 0x1a6c306860312a6))) (q (q (w 0x115c2f146438c52 0x254c32c8661188e 0x1b1c1af86010546 0x1a042e18cf112ba) (w 0x240c0e5824d0bae 0x1ecc4ad86290c86 0x2b422e89630006 0x197a056c5ad0d36)) (q (w 0xaa459944578552 0x16b63548c0288bb 0xc3a2f1c1ad0c62 0xebc0d686310b5a) (w 0x135c2d945ad815a 0x1b2e2ff87a68c87 0x2b52324c6490cad 0xebc2d6830f06ea)))) (q (q (q (w 0xebc18b45ad815a 0x19822d6c5ad015a 0x61c45a47a784ae 0x28dc62285628f67) (w 0x25c631486970d92 0x25e666c82570bad 0x902538c6a91831 0x333c51f4ac98922)) (q (w 0x18a43478cf10d02 0x3066028811e9667 0xb5a1d2c1f70749 0x1acc1d241b5836a) (w 0x32c2b48514874b 0x32e16787f70672 0xe1a2b4c0291791 0x17fc47747f78d1e))) (q (q (w 0x56e348815a91df 0x12425e4c69f19d1 0xf444c144918d66 0x260e2818c4e87a3) (w 0x35523c9c3cd0f25 0x1abc3d74c478c06 0x32ce2a08cde989f 0x297262ac3cf18a9)) (q (w 0xf3c0a54a5d8b5e 0xf3e16487ea8297 0x9c23f5c67f0ff1 0xe740a8427183ce) (w 0x1fe62ff8c3482a3 0x2f5a280c1bb0a01 0x17f454a4bd787a2 0x1aee1f186ba952b)))))) (q (q (q (q (q (w 0x2d92592c36d1649 0xdc40f54c358d92 0x3402665c6c90d46 0x2ffc4b44ccf8c76) (w 0x337e3478c2a99ab 0x1402672c3a30e89 0xbe2673ca610ece 0x1baa674c6790d0a)) (q (w 0x2eb63228019175a 0x214e4298b731411 0x34aa504cc430bd5 0x2dce3648bf519ca) (w 0x2fd613680f91295 0x5b238cc7190e6d 0x19a45754ce58262 0x1da541c0f91506))) (q (q (w 0x1484614407783c6 0x117a614c69b0a2e 0x19146804d0b809e 0x9fc2ba83431a77) (w 0x1b2461482ff1662 0x3c38e88cc9853 0x1914323800b0022 0x35c62ce86a314e6)) (q (w 0x1a340eb80090a29 0x35c447582bb05ba 0x15d42c48a4906f6 0x1b2428b852106e6) (w 0x23ae1b886a30d36 0x2f343f986c50c85 0x2ae445b88b91022 0x2fc0c880d90f9a)))) (q (q (q (w 0x28c4419881905be 0x200440189f50e82 0x2f9c2ce89ff100e 0x3e44758ccb0c2a) (w 0x13f421d8c35159e 0x23aa321c0ad1852 0x15445148acf01f2 0x27fe34d85210a2e)) (q (w 0x22bc45b80771171 0x28a44ff80d901f2 0x148461486430aa2 0x1de34d84fd0a2e) (w 0x29f2321c63b024d 0x1d142ec85510c8e 0x33c41af82d90d7a 0x1a6c36485170c52))) (q (q (w 0x148403b89ff8d46 0x7ac46740778b5a 0x29f61b886a30d92 0x2f36351869b19a9) (w 0x24044758c35159d 0x36407c88a313fe 0x16b429082ff1202 0x9b418a407780ee)) (q (w 0x23ae2d680ad075e 0x8fc52e407780ee 0x27fe14083a0847f 0x18a432c827d0dd5) (w 0x1b2467886c70c8e 0x162469d8d029853 0x1dc4e286130aea 0x23e62e188f880ef))))) (q (w 0x2dc60f1860516e1 0x1e644198ccf024d 0x332c5c882ea9997 0x3e445b88b903c6) (w 0x30d435186c901b2 0x160456d82ff1662 0x1997 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6235476935654773530676),(1,66527433515093),(2,11363649248705133297709),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(12,13893181616),(14,139103724478633),(16,7674638256168252850309),(19,6936718953624775114885),(26,13208337187768711176199),(58,207260089499656),(59,9335061399980594618453),(62,8412688192242479177875),(65,4219246329085289787507094672441476),(68,1134999473195065384),(70,7637744768021773295756),(74,1139542112397426716),(75,12819202207),(77,113260906021007),(81,370272078236985594391291418254612587675654),(82,1013428676904665284),(83,3800484190580992712726),(85,1135006070264832052),(86,139094060081216),(95,1491011),(96,981897982156013608),(98,10404368998033204142103),(100,129756265054383),(101,41543324348218522390642658449754120375),(102,968373436358566035),(114,544992731664138248),(116,16980558031),(119,136905573966025),(128,139103590383803),(140,14905446623357811671084),(141,139104060186805),(142,869299194304921745),(146,1932097572764778528),(147,13208364209366676987945),(149,3088743),(154,15839584464),(156,1098997070630109389),(158,15839396047),(160,96716463925149483541962779),(161,4464575992129231691817),(162,8043748802220925706372),(163,1031443076219551945),(164,4949472500775113761823840770695322),(165,262470492369558262365773406226),(168,135252883529885),(169,4464580470437675524104),(171,16711852233),(173,1121531562515243209),(175,15839387824),(178,123157382692949),(193,1396149973036736543),(197,13960339632),(201,6004316231099598000573751083728900),(213,114362968047789),(214,139104932954300),(215,9187541525228378857685),(216,1139545958608519357),(218,11363464594523139973161),(224,10773132750418941878276),(225,51177306242105847302383458256748167174),(226,10773348927599370608644),(245,137455463661727),(246,10847144917140509089798),(247,9076838540037124972679),(249,1499308),(258,1333122667058085893),(260,14610298719827592028177),(261,15504023750),(271,1008911878036856928),(274,855784546461073558),(275,1071983720276615343),(276,13134550211474074664996),(277,139104194322604),(278,16712114407),(280,4464598511778850840644),(281,12819292332),(282,51509734930558845013025570053903597590),(285,15237573608719084118071),(287,1071956228660519069),(288,12483674284),(291,589428548463732511108972005697780283940902),(292,1892542),(294,139103590449316),(297,105565196558400),(298,623995532539951399431013286044),(301,1067459227310989472),(302,16980418756),(309,1387177408666705956),(310,16980041909),(311,14905446628855839596585),(312,108210298305266000844955695),(319,1139548158437171381),(326,71937838568131166416920721),(329,906280311418238056168472035369),(331,864777998263328798),(338,8301904120267162320926),(348,103374594950228149008785430),(351,1099004218327802025),(352,2150190453584401461496005454520324),(355,32038895686787773401235486),(365,24093073512),(374,5132066155299308467753349506588694),(397,886396201694690895436865437737),(398,869283249305419806),(399,136352328122423),(400,1035923583082487951),(402,9297870650066969813079),(403,130870721258093759498174490),(405,129756332302505),(406,74357940935336641697374386),(408,981889732597473426),(410,1433759),(411,127007553233065),(417,981897982156128310),(418,26296534901074886576562205),(424,7084252354570109820981),(425,810716106943021108),(426,1576312652513779742),(427,106115557138606),(428,106115557081245),(440,16980025517),(442,139100905988253),(443,1135012671898681500),(444,123159530176565),(451,139104597156028),(453,869283245211238428),(455,106115691282591),(457,106115691372716),(458,16980123831),(460,13208364209916567396422),(464,15504023718),(466,8523220018653901873302),(473,2398324448454615752712),(475,16778797239),(483,1071986467646464175),(485,80273342496835),(487,1139516270989172894),(488,32039670540121858879045636),(489,136903627808918),(490,108311694327940),(491,109411205955716),(492,116008275722372),(493,124804368744580),(495,906280312082334367367880622150),(496,107599010100150317097787465),(498,1139534414608760884),(500,702640711069343772),(501,11953868506667541897220),(502,107598235323386772274356229),(503,11953868503918762827780),(504,108202919607636518030991401),(505,11953940565911115702276),(509,609136020532996765652872659078),(514,954875284611965060),(515,968391031363379333),(516,1026937276964839556),(525,1013428127148531847),(526,807160482324201356930176049158),(527,15053002578593220976646),(535,9076766473647597731975),(537,963883583378350214),(538,1035941177416278150),(539,1035945575462789254),(540,1035945575865442438),(542,129756332417223),(543,69521204585161854402232454),(544,8818611126460476784800),(546,1112523264218669252),(555,130855843782801),(558,7674633752569565028488),(564,1139544861647052988),(566,99135754586070623149162501),(567,4464580462741496823816),(569,1135034114992636076),(570,123708548448431),(571,125356405981269),(572,15053020595190753755202),(574,112709740839044),(576,108211478896886720403791879),(577,113809252466820),(579,138553767764175),(580,120406322233476),(581,1031448024021803144),(584,127008761110703),(586,810739199237718068),(587,18858582120),(600,13208337187768711651407),(601,127008761372873),(606,9298190405637694103591),(615,31133566412661804285370376),(617,1139523968308584512),(621,9298172442926567202940),(623,127007486189734),(627,1035947774888738918),(629,206716307038249),(640,7261835529744121302002566739337220),(643,1099008066954502340),(650,981902380739747986),(653,13208413748962578186278),(658,12953575596),(665,118761685827734),(668,972895730502197383),(685,12483698857),(687,125907236135081),(688,1135032462235525292),(689,139100905914525),(692,108313439338637),(709,1139547607808778304),(710,16980418748),(711,138553499222172),(714,1013428677307343008),(716,31133566403654604560826376),(719,163279624388616),(722,1711471770639220844),(723,269902968788186869195566759980),(725,31435023117832310411673608),(726,1139509673046237269),(727,103915996954781),(736,1040457420756091049),(738,137455665160351),(740,1135013221117165622),(741,1135037963283595468),(742,130307497402559),(745,139102650802335),(748,129757741613220),(751,1949907),(753,139104932561079),(756,31435207625812043975131144),(759,119996218156275477900427295),(762,15503556767),(763,130857387475110),(775,105015844151461),(777,123155772080213),(778,86871888273438),(779,10367534088020646502422),(780,487301631484059930168359232224634370834436),(781,9002857884217955983529),(782,16778715295),(786,139102180999341),(787,8301962686854803464244),(795,73752924623204367514050724),(796,1135037413527748780),(798,201218077605934),(801,13208945173718607781929),(804,129756332417199),(810,1031443076219478163),(822,10920940922624901677063),(850,188022327394323),(861,3800484190580992712745),(864,139101174472878),(866,1531279404348096589),(867,139100905971886),(869,13134568225872583925796),(875,129757473251504),(878,116561117970461),(885,1949886),(886,9298185943824139460677),(894,1751936540138848260),(895,1121531005711491109),(896,1769950938648330244),(897,1787965337157812228),(898,10957658747848140128288),(899,1751958533056086060),(900,981902380337037398),(901,1823994134176776196),(902,1842008532686258180),(903,945855437886111891),(904,15385071003414905397316),(905,1040455771220181161),(906,3383607),(907,3547445),(908,1265541735216627734),(910,135251608567967),(911,9076770979996205637767),(912,135255903707313),(914,8412724170455587283040),(915,3318031),(916,981897982156111924),(917,3481873),(918,3547409),(919,5030552625516973389041000359534712),(920,1135012121739755550),(921,905332389907144840),(922,12101532530700077023273),(925,89464348038150891455676424),(927,3514649),(928,3547417),(930,1139548157161939118),(931,604183655986736918782690312392),(932,3514655),(933,3547423),(934,16510361772),(936,3252517),(937,1107989424329973917),(939,8412697195593711812805),(940,16980435137),(942,139103321882709),(943,127007486189744),(946,31433842382079912250097672),(947,3481897),(948,12953534641),(949,3547433),(950,1769972931565568044),(951,1108016364176793745),(952,1783483730447679532),(953,139101174489269),(954,1819512527466643500),(955,1652879341253935148),(956,1139544859096899772),(958,1603340298196131876),(959,14027448510),(961,3350833),(962,15503851696),(963,1265541735216627743),(964,14499618272979467206722),(966,3416373),(968,2793781),(969,30225949719762040749342724),(970,15503728817),(974,3547447),(975,815248850004713617),(976,14942340130748496445506),(977,7121262956101197553687),(978,15973408927),(979,129756332138661),(980,13134568226422474448964),(981,1139536613296578748),(982,99135754568059523376398344),(983,1126035162746249388),(985,1008892084880941089),(991,3547457),(992,12101532540045925842961),(993,129756332138641),(994,13208413752811003355174),(995,139102180974737),(996,1540287703248609299),(998,1261038134985228295),(999,15503728799),(1000,3252551),(1002,1098981675722252452),(1003,1139536612759666865),(1004,3449161),(1005,3481929),(1006,3514697),(1008,1878068121400131634),(1009,3187055),(1010,14610298737421724516418),(1011,10921269719486788083750),(1012,125354795368533),(1013,104465752809644),(1014,1026940575633997924),(1019,139104932700348),(1020,32644797613767974375989252),(1021,100067638419510),(1023,98966650396702),(1026,135805055565988),(1028,80273342496875),(1029,8264965591174996852832),(1030,14905446628856175190060),(1031,118211795820679),(1032,224855832674310),(1033,1026900988382969956),(1034,900800198816596040),(1037,15973490847),(1038,3514721),(1039,954843394345042004),(1041,864771401797632064),(1043,3514711),(1044,1135034114992898252),(1045,224307821789230),(1047,2941225),(1048,15503704239),(1049,3481959),(1053,1134987379439861884),(1054,1108003719927218247),(1055,1135026966690889852),(1057,963850593599782998),(1060,819735405523927094),(1061,1035908187637710950),(1064,1008886589873487968),(1065,55314702647994002919571601),(1066,810728206269186100),(1067,657604719426961424),(1068,1134992872366907445),(1071,16779108542),(1072,9224227824150620070042),(1076,1026930674324283433),(1077,106115489849489),(1078,15237433991081509568534),(1080,3416445),(1081,1117012568181407864),(1082,10957852425724613115940),(1086,1878056575655624781),(1088,1400671166997897238),(1093,1135043453593067585),(1094,11437373174605322534943),(1100,1135013217291386932),(1104,544994935452770340),(1109,1108005919353659542),(1110,1040455772025577638),(1120,10551960984264655495182),(1125,15503646879),(1126,711649014467035166),(1133,16510730467),(1134,725166955476254736),(1137,12101519022650443767849),(1138,9335169511116435325048),(1139,15503827137),(1140,137455463948487),(1141,1139547056441581653),(1142,1035953266741813289),(1143,13134545706772720951337),(1144,222655534047238),(1145,1035937876733272169),(1146,1878056575655624777),(1147,9224480048821309071494),(1148,136904701681871),(1149,1265563178176782358),(1150,1139544861512794276),(1155,130857253478605),(1168,484579372508127609298420768501293839138852),(1179,1099008066820137156),(1180,8486403092793753395252),(1187,10920940921525859852293),(1188,68916741666347340694356100),(1192,15839584432),(1200,13960085679),(1203,8449559153044570308740),(1204,9335160492370966266014),(1206,7379517371482253041727),(1208,1139545961024184477),(1210,9298185943824139755625),(1211,139101979713705),(1212,73753182891143742128267432),(1213,125907236135076),(1214,886458763938104537795170590758),(1215,3088713),(1216,981897982155915292),(1217,188022595969055),(1219,1116972980930379896),(1221,102265185853586),(1228,10920940906132697063460),(1236,1387199398966370354),(1243,68916594024816563794845828),(1249,186922815889476),(1253,1139536614974136489),(1254,11363649245956354228265),(1258,1035941177416278159),(1262,7221260807318735326679160785797124),(1264,1396149973305188390),(1266,1540282755446382614),(1267,16980041887),(1268,139103724642493),(1269,3416421),(1270,3468379737510031573000),(1271,436896997308620808),(1272,1540284404713701407),(1273,118761685926086),(1274,3383639),(1275,257517825333530544712203034632),(1276,886458763716739087168616841238),(1277,2547993),(1278,139100905873565),(1279,127008962502831),(1280,1396149973036736534),(1281,11437373172956055117855),(1282,118761685926038),(1283,6936696435076882391180),(1284,11474343244840013709350),(1285,26297272838398426908868639),(1286,1013428127551529110),(1287,9002984002601856082053),(1288,126456656355462),(1289,1067452076055625780),(1290,1067469668241670228),(1291,134702322122872),(1292,9297884160865784561694),(1293,8006697641899207491636),(1294,8006751685094735937600),(1295,855780697969049742),(1296,1108003720128938134),(1297,16980582616),(1298,136905708282069),(1299,869299194305134752),(1300,136905574113496),(1301,137455463833759),(1302,1108012517094187174),(1303,107598235323379625314820132),(1304,3416405),(1305,1139544861513105604),(1306,8523368657784919367830),(1307,139104597409980),(1308,1013428676904665224),(1309,2150190453584585897409895756611588),(1310,12986944727088527310875),(1311,1121526064957112516),(1312,136905640345685),(1313,139104060145843),(1314,139104663568468),(1315,139104663273524),(1316,16980558014),(1317,1117016416471720056),(1318,16040542380),(1319,9335178535360133603504),(1320,968384434159108228),(1321,139105000005825),(1322,139103590285487),(1323,9150598489234090467448),(1324,1108003719926571031),(1325,9298276031216628244600),(1326,815247201609703581),(1327,1139548161053663293),(1328,3383655),(1329,2941285),(1330,8080394567646874615950),(1331,130855844028613),(1332,9076897086833690296498),(1333,1031448573777617060),(1334,74357940935341590908985522),(1335,1121531563521777865),(1336,75264635291042614890528951),(1337,16980558062),(1338,1116971880478416927),(1339,138004682899630),(1340,12618009843415648755743),(1341,1387141674270367780),(1342,9335174007567558443038),(1343,1396149973036736550),(1344,62871706505693199774892168),(1345,31435871731117794966036518),(1346,75566940623003356736667826),(1347,1035951067986968641),(1348,76473634987712128990462130),(1349,8412616123095850721344),(1350,864791192402665526),(1351,136905708314840),(1352,1099004218328064196),(1353,1071976571437711533),(1354,13208364209366677250121),(1355,16711868629),(1356,15973613741),(1357,1400671166997774358),(1358,1062963875161702575),(1359,954868682508214356),(1360,16845750444),(1361,28412966863738020437475350),(1362,3468379737511575330854),(1363,130855776870576),(1364,1031448023216267433),(1365,15973613617),(1366,1531279404348096585),(1367,129756131041456),(1368,9334989363831664713897),(1369,1139547060267057237),(1370,12101519016052702871593),(1371,32039855016569795229794310),(1372,1261061224729329681),(1373,74357940935341591244529842),(1374,8412616116498780954676),(1375,123708883837075),(1376,12101532526851584983081),(1377,619045282396215061833191186484),(1378,136349911810133),(1379,16510730459),(1380,9076838540036319666348),(1381,16980492493),(1382,109961632456776),(1383,15436906723),(1384,900812295524917382),(1385,1013424827203485712),(1386,12080873557),(1387,8523368653936427344068),(1388,71333560125763489279221905),(1389,92369446412328),(1390,16510189727),(1391,11437445230550092947487),(1392,105563586043937),(1393,2287643984012358369288),(1394,71637267500358471861739718),(1395,138550545711189),(1396,1265559329550417942),(1397,26297162157928486757777430),(1398,125908511531209),(1399,134706147893431),(1400,963849490866184201),(1401,981897982156210240),(1402,1396151622304055327),(1403,139104731644094),(1404,1121513960731312182),(1405,819741999438938135),(1406,1396146124611698710),(1407,12618969110134265028615),(1408,1031448573777313925),(1409,1261048030589878294),(1410,137454926880927),(1411,89464237222577360865640456),(1412,62870636653085369849487502),(1413,180871810433032),(1414,7674624745369370738828),(1415,1135017063770292289),(1416,963880277191761929),(1417,10920927395334150496294),(1418,139104932561069),(1419,139104731127967),(1420,1108009217821417622),(1421,9076897086833086128283),(1422,135255903658143),(1423,1400667318371532822),(1424,267426484283635801780595769380),(1425,1098997070764351684),(1426,1026926830597570717),(1427,15973589168),(1428,68916741666351189388239046),(1429,9335151503865019818162),(1430,10920940906132697063462),(1431,124825649627337670324174870),(1432,100066027806774),(1433,9335174023512558469308),(1434,1108005919353659590),(1435,972895730301067411),(1436,9150553435095270719608),(1437,109960826789897),(1438,116560313417780),(1439,136905640607796),(1440,257522661627167870579594543126),(1441,15052993570294320373764),(1442,1013428676904648840),(1443,1026929028479910053),(1444,1540282755446358035),(1445,102265051635858),(1446,123709555335328),(1447,9076870067985173766183),(1448,15237906878391454023718),(1449,75564874335441879278280861),(1450,4464580474287509880863),(1451,1035937873579024425),(1452,819750800968704151),(1453,136353670201464),(1454,9335065925025330012329),(1455,1035945576267300947),(1456,186923084324932),(1457,1071983718196297894),(1458,2048231),(1459,130856984846512),(1460,1067447680156934276),(1461,9150620954448621805607),(1462,1040457422433992870),(1463,99135754491495030840434705),(1464,255041945254959779763485745174),(1465,139103724544159),(1466,62871559003799854343397511),(1467,137455463809135),(1468,137455597453414),(1469,137455463161919),(1470,136904298799264),(1471,13208332683068834390054),(1472,8781587041620981964945),(1473,15503827120),(1474,1099004218328064201),(1475,1116958685131235367),(1476,1108016365720871110),(1477,9297978754048064987190),(1478,16510337196),(1479,9298194926832661831741),(1480,16779231295),(1481,206716306792489),(1482,936859236565573641),(1483,9297978755151536250903),(1484,9261364533069014925476),(1485,619044977471179733545511362582),(1486,125355601207437),(1487,11437373174605322436639),(1488,1787965339640979460),(1489,123708548440233),(1490,1396198901773951014),(1491,16779231343),(1492,8412679160296561352741),(1493,125907840344228),(1494,113812943741087),(1495,15385052987366054699085),(1496,7563957791726800871560),(1497,138551350992993),(1498,1026943868732211265),(1499,170428463505427),(1500,1116998822607650870),(1501,16980304062),(1502,1139547058992291960),(1503,12618036865013211799574),(1504,106115690315806),(1505,1697904892972613687),(1506,869299194304913553),(1507,139102650900639),(1508,1031448572972146821),(1509,1261038134381240328),(1510,76473745600603882924720309),(1511,16711983320),(1512,108202698242201285109932073),(1513,972895731106570441),(1514,120410953269398),(1515,462801633311871894194208710472142482882564),(1516,9298285048309339881502),(1517,1396163716931960851),(1518,62871559003799854209179781),(1519,1013416031648350367),(1520,125908041466029),(1521,1121520015763562653),(1522,118761684787223),(1523,29319661241965289094397983),(1524,1396149973036711967),(1525,13208945174268498165830),(1526,62871780364728738858016904),(1527,972895730502393991),(1528,1855597951952076832),(1529,869298093987987519),(1530,9335169493518477090839),(1531,1135023660840157249),(1532,1117009819401953400),(1533,7969952822025367494789),(1534,9150553421901131186296),(1535,9335160520961154261151),(1536,139104597016749),(1537,139104731193516),(1538,1139536613699035293),(1539,9335169519910045065336),(1540,206716307021865),(1541,9076838540036319576230),(1542,1396146124410372127),(1543,7046903955029422686216),(1544,105563585945664),(1545,1117012568382709880),(1546,869298093987979421),(1547,7563957791725995540620),(1548,1261030437799772167),(1549,84930876043463644256976904),(1550,2040039),(1551,1013428677374107793),(1552,36573732709031619284246566),(1553,32038895664264827462058000),(1554,74356907868128917591408786),(1555,262472305868950137102397882384),(1556,16980418741),(1557,136905574064329),(1558,16712122599),(1559,1639378441399271473),(1560,3099395317541934088198),(1561,1108003720128962710),(1562,2072807),(1563,824256599485046934),(1564,118211594469526),(1565,869298644079050780),(1566,1130538762374013126),(1567,8301750990182512992398),(1568,135255904018630),(1569,2941239),(1570,137455463686303),(1571,89464975227449398050234376),(1572,139104731570369),(1573,139103590424767),(1574,1396146124343336982),(1575,137454926880940),(1576,137455463809199),(1577,15385147564608570695757),(1578,30830486416546749686530052),(1579,963857187447693335),(1580,16712106200),(1581,139104731275453),(1582,1026920227353051177),(1583,117658213859413),(1584,108202698242201286787850313),(1585,107599010100150317097787460),(1586,16711876821),(1587,1396151622304153631),(1588,619028357324096065914090545309),(1589,792726454291169289),(1590,569507430690105025281710424198),(1591,11437445232199360462895),(1592,11437445226701466550279),(1593,421967749342159459622661963987299036446724),(1594,215511728767022),(1595,1531279404750774345),(1596,136905171460322),(1597,1076486768202145926),(1598,1121515068766961860),(1599,1139547607807819828),(1600,1261043631872196616),(1601,129756332302509),(1602,99135754586077220420763656),(1603,1013423178742210624),(1604,125908041703600),(1605,981901280825409620),(1606,1261055728781877256),(1607,62870636653085369849487496),(1608,1099004218327867565),(1609,9187455929888497270838),(1610,130857722839121),(1611,12618036868861838041110),(1612,37480722203628425615786021),(1613,84631448849462253813309462),(1614,272378244514564324466885181462),(1615,136902150111284),(1616,16980582590),(1617,129757473218736),(1618,123709555286176),(1619,123709488177312),(1620,1139536614974202029),(1621,1540278906820018231),(1622,31133566520765789206003734),(1623,1108005919353659527),(1624,75264155684704446714396840),(1625,9187514494833447780552),(1626,3088695),(1627,75566940623003906559590578),(1628,72241804197143180798927044),(1629,13245217148622695071785),(1630,130857387704518),(1631,130855843766437),(1632,15503769766),(1633,138003206561927),(1634,1108004270019068039),(1635,232751467765222564116929134614),(1636,1121502421362065448),(1637,626472923923402136809873530965),(1638,1556655),(1640,20871848040),(1641,178283314408939000453610389508),(1643,9335178535360133603501),(1644,73753182891143742128226472),(1645,9003042535651170205865),(1646,136905574064343),(1647,139104932864201),(1648,1108012517094449353),(1649,127008761307337),(1650,8080529676185585819798),(1651,8621046651157975999391358970568708),(1652,1130507972356915350),(1653,1695934),(1654,103374594981762692249214998),(1655,1860038328989499447),(1656,139105000005820),(1657,8043649714781443809426),(1658,120411020517574),(1659,8523409190731657060485),(1660,8412724196295184293984),(1661,604183958513321708272353575044),(1662,12027736547755672788998),(1663,139103590424749),(1664,16980582638),(1665,1008926177124515936),(1666,3800466176181677662239),(1667,139103590695076),(1668,16711999714),(1669,936859236700815369),(1670,8412526037911579992116),(1671,107598235323386772274618404),(1672,136905573982409),(1673,16711999717),(1674,7121298999746992775313),(1675,127008694149296),(1676,1022632168259496368033604354070),(1677,135255434215622),(1678,1121531563119272126),(1679,136905708331198),(1680,113945317250806005604073494),(1681,1261048029985816593),(1682,127008962699465),(1683,11474370266987869519910),(1684,4464580470438883541014),(1685,16980435134),(1686,13909340484167639949353),(1687,118761685704851),(1688,1139536614907257008),(1689,116558702215221),(1690,14228357173),(1691,1556591),(1692,119687567288493311217205314),(1693,16980582607),(1694,1396163717401862197),(1695,89464348029149190027550728),(1696,9076870067985174806567),(1697,8265123243004034785401),(1698,1108016365720846471),(1699,9334845231049992863784),(1700,11437445230550093045801),(1701,1261024939570503688),(1702,137455665529022),(1703,36573806527536961952342057),(1704,15973490865),(1705,108203325431501441642864647),(1706,89464348038150891925479432),(1707,137454927274174),(1708,1860038328989442086),(1709,12617996332616565317651),(1710,12101532530700077006889),(1711,17613609726801645310645872814238875652),(1712,1842020080779714564),(1713,981897982156275784),(1714,1108020213004820630),(1715,103374594995273491332653087),(1716,1949759),(1717,119989097627488584571437060),(1718,13208337187768711503919),(1719,10920940892388331913233),(1720,626472923554372674790940729431),(1721,9150454358652784410640),(1722,1012738319093439253098075930628),(1723,136351522422869),(1724,569520426900938313425690534038),(1726,1035896090862026780),(1728,53803323994527478711566364)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755667 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15b434680110a29 0x1b1c12087f70596 0x23e463c8ca90c9a 0x1a8c364868f0b86) (w 0x31e406c8d7c98f3 0x18541c080fd16e2 0x2b6c5988acd17fe 0x13f428b86d50a42)) (q (w 0x1604056868f0b52 0xbfc3518ccb02b6 0x229a03bc0770b5a 0x38c45c45ad81c6) (w 0x2dc607188b68c2b 0x1d243da814102b1 0x5060bc879b0e2a 0x7aa03bc07711d5))) (q (q (w 0x1dc4fe81ad0c62 0x5e635186c915aa 0x4a4031809f1479 0x1c0c37e87430e36) (w 0x2e7c4608159005e 0x20643ce874b191a 0x33bc16188070e6e 0x1fec1c08be70a52)) (q (w 0x4fc10184fd060a 0x1674056819115aa 0x3cc06980dd02ca 0x1dc48f81790ffe) (w 0x288a031c43b01be 0x1484031809f8aa2 0x18e56a85810a2e 0x18a094c0d91171)))) (q (q (q (w 0x35dc031c0770616 0x86c1e782dc82f3 0x2ef43228019047e 0xebc562837306e2) (w 0x18c4cd8077015a 0x2b120bcc1790d36 0x2fd45cd89cf180e 0x1dc06f89310d92)) (q (w 0x2422031c17900c6 0x17ec489407790d2 0x26fa0bcc8ed1222 0x5e210dc90f0c06) (w 0xdc41198d2b1852 0xebc18b83150006 0x8fe03186b7015a 0x21a403b86071221))) (q (q (w 0x18c37b80ac80ef 0x1c6e2478792862f 0x76695801d0465 0x1c4e2ad8a930e25) (w 0x1d2e49585fb1259 0x1bdc392c725137d 0x30d406f874a8f27 0x184a3fdc0630006)) (q (w 0x1a5c18b8a3706ea 0x1462434c7fb0c52 0x6cc1ee82d70f22 0x18a434b8d070baa) (w 0x230607188b48f23 0xcec3c8867b12e2 0xc5c4a08a37057a 0x18a434b84fd10d2))))) (q (q (q (q (w 0xdd446048698ff6 0x18a434b8317146e 0xca452448c18ff6 0xcec3c8867b12d2) (w 0xc5c4a08a37057a 0xebc27e88691182 0x1fec3148697015a 0xc5c37b8928862f)) (q (w 0xc5e3ae8063015a 0x1e4a3aecb73118d 0x18c0568003186a 0x1e462fd88b6815b) (w 0xd7c2ad8a550d8d 0x72c683868119e2 0x2b611f80ad062e 0x1e4e30385fb1329))) (q (q (w 0x1e4c4c986011391 0x1fee00888cc8f27 0x1b542c087911af9 0xc61a80d90b52) (w 0xf6a031c0ad00c6 0x1e4600780110016 0x15f43408cf116ba 0x18c0e58d070ada)) (q (w 0x18e11f8317015a 0x22c2056ca251321 0x161c45a423f8b02 0x15c42c180c0862f) (w 0x2306181893c90d3 0x322a475c09302e1 0x29aa4b8c56d0afa 0x160c43949fd8b86)))) (q (q (q (w 0x9f41204a3d8ae2 0x15c42c1898094ab 0x8fa5b9c58716bb 0xd243ba423f8af2) (w 0x13d4232433d867a 0x2f9e2718c8a9737 0xf52234c9e908d1 0x100c1ff800f0022)) (q (w 0x14c20989ec93d3 0xc60188c5497eb 0x30625ffc48f088d 0x3dc5fa4c0781ee) (w 0x31e60c68d229833 0x14a4295859b0061 0x166e07c8afa8063 0x2bee2b885830e51))) (q (q (w 0x32a601480250165 0x2732665c5051ab5 0x298418d4ccf857a 0xfe449b814699ab) (w 0xb7249bc6990c52 0x78c4364d0783ae 0x35de06b88bc9ab7 0xb544504d7b8b0e)) (q (w 0x33c451b88b70c3e 0x2d7216ac6c90676 0x31ca0afc62902be 0xb5c6b68383037e) (w 0x1e7438b8a6119de 0x16fc35c886710b6 0x3440af88b70bf6 0x227c2ce82d501b6)))))) (q (q (q (q (q (w 0xaf434c80d71176 0xacc16f8587017e 0x6fe06b88b882bf 0x6fc06b815f1145) (w 0x32d4606415f8b0e 0x180c0f1889f0d72 0x57c0df82bd01ae 0x24450f415f8b0e)) (q (w 0x180c0f18d28837f 0x33ac43442d5857a 0x15c43f648bb873a 0x287e2c186c919e2) (w 0x34a606b85871151 0x35f635780d7114d 0x35fe1b585250362 0x18c42928d7d1491))) (q (q (w 0x161c34c8d7f146e 0x1b8464a85b29afb 0x35fe1698312992b 0x149a6adc0fd1ab5) (w 0x149466645278cce 0x35f26c1c36b0d82 0x57e34c846902be 0x2d762c380d716b9)) (q (w 0x35ec0af839d19d6 0x35f607c82d482bf 0x57e0af86f71a51 0xaf407e8a9b1119) (w 0x57e0af8d7a9537 0x23fc08f82b318d5 0x6cc43382dd0e82 0x17ec6a788a10d72)))) (q (q (q (w 0x18c41838d0698d7 0x6046354d29946e 0x80469488c51426 0xce409b8009001a) (w 0x19fc2cd8ccd0482 0x11a436a85251492 0x18c430f86c919e2 0xce2509c2df146e)) (q (w 0x33340048241026e 0x11a4509892d1a52 0x33c42928a490cfe 0x284e51b86310d92) (w 0x31ae16e81b31141 0x19fc48d89451286 0x19140058d289af7 0x284c2ce86eb118a))) (q (q (w 0x292433f86af1af6 0x15c430f86310a4a 0x1b246c18a3719e2 0x1a6423485830b0e) (w 0x302431d8d2c9427 0x57c5094d298dd6 0x34b666686c69427 0x216c3ce89f519d9)) (q (w 0x1c02676c6b910ce 0xdec6764d7b87ce 0x16742fd8d2d19db 0x34b648e88c901fa) (w 0x18a4323877f0cad 0x360e2c1857115e6 0x18a46c1827d0cb1 0x1b1c3238d2d12b6))))) (q (q (q (q (w 0x1b844a84d2d923a 0x2574695827d1b07 0x34b648e86c71a5a 0x2bda635c67f18d5) (w 0x3f42fd8c6b19da 0x256c34c8a370c3e 0x2bcc32286c919e2 0x31ae2c1891d0ae2)) (q (w 0x34b46358b6512b9 0x31ae464859d0d92 0x31ac49a86af1805 0x57c509891d06e2) (w 0xcd41204a138dee 0x21221b5c36b06b6 0xc1c45d8d2905f6 0x139c39480110016))) (q (q (w 0xdac50f8571001e 0x1a642c1846919d6 0x348435c436b873a 0x287e07c8ab89177) (w 0xdae509815f06d5 0x2bcc601c3a319d5 0x160c19a85710e8a 0x284c1b5891d0d92)) (q (w 0x23c21b5c15f0dee 0x21ec6ad87370f9a 0x11a437c891713ae 0x1a6436a83af060e) (w 0x252c2c388bd130a 0x1c9c1374a1384da 0x48c25c8033010e 0xa6c0ac815d0a5a)))) (q (q (q (w 0x1e6c1dc8749104e 0x78c6ad8b9f0f6a 0x359a019c38101fa 0x3252043c71513ea) (w 0xcc4eb8d2b04fa 0xcec36382690c8e 0x22f40bd859d13b6 0x245c04388190b0e)) (q (w 0x237c136894b12c6 0x18f41a487768973 0x57409182790066 0x20cc3a4812702b2) (w 0x78c5cf87990f36 0x273c5bc838101fa 0x12e44728cf10956 0x5ec2ce89db122e))) (q (q (w 0x1b242c388bd11be 0x258c498826d1296 0x27d464b899a8067 0x3254558881909ba) (w 0x22f40bd859d147a 0x5761af855b0b0e 0x9e644d805d1335 0x9b44a580fd02b9)) (q (w 0x1b1c46f80330c8e 0x360c4eb415d9262 0x24c41af855b02ba 0xb2c30d415d8066) (w 0x16cc266865f0ab6 0x167434c8cef1032 0xe042c388bd02f6 0x2394322826d1296))))))) (q (q (q (q (q (q (w 0x258c019815d1262 0x237c0bd859d1426 0x57c4988587117a 0x300c120403386d6) (w 0x24c41b88335147a 0xce019815f06d6 0x1d320aec50b0d19 0x1a8c62d81ad0c62)) (q (w 0x316c58a852482bf 0x34ec5ae417b8d46 0x34ec39443498066 0xd242c1857106d7) (w 0x8e41d643498066 0x1dac10244b9846e 0x6ec3fc86cb105a 0x24ea102c1e30bfe))) (q (q (w 0x273230dc8c71a0a 0x297c4e647278e2e 0x2c1a3bbc2bd040a 0x11223fccb7f105e) (w 0x18a40d7482f9616 0x199c50441af9452 0xbb2472caeb05d2 0x78c30288e50cd6)) (q (w 0x1c68342ed8822 0x1a6414086c703f6 0xaec0ae80c09413 0xdec31e82e70956) (w 0x23c43ce8af7109a 0x32b4403863b04ea 0x1a645fa852d193a 0xb7c05f80f90d92)))) (q (q (q (w 0x17f42f08acf0822 0x230a0aec9110b7e 0x351a509c59d03d6 0x33c43638a4904fa) (w 0x228c509815d0b8e 0x160c35186c905da 0x3e42c38ae106e2 0x48c137415d8612)) (q (w 0x1d24478814102b2 0x2bd4571879b00a2 0x78c53e859d0702 0x5744848997115e) (w 0x161c57086a314de 0xc2405f80f90b16 0x244a091c2df0d32 0x142c5424141983a))) (q (q (w 0xb9c6b882bb183a 0x1c54650837b19de 0x504030811f0e6e 0xdc42c186a30d92) (w 0xc2407c858715c2 0x14742ec41418d32 0x18a46788c5905b2 0x26520acc6c90d32)) (q (w 0x29bc0a0815d983a 0x56409186990d46 0x24040f5861a8247 0xdc435186c905fe) (w 0x102c5048cc08283 0x34ac3ae89ef0d12 0x251449d80611a12 0x48c0a082ff1202))))) (q (q (q (q (w 0x1a8c1b88a6f02b2 0x306c57141238d32 0x19ac4724141823e 0x48c1a441599506) (w 0x310c09341238066 0x9f6184858a83d7 0xcc091830b0691 0x48e06b88b48067)) (q (w 0xbb601989290b0e 0x1da454e43498af2 0x29fa1adc35b0d82 0x184646451d99a2) (w 0x15c46758d028b17 0x2dfa30dc5830ee6 0x8ac18a474983c6 0x186c2b88d030c8a))) (q (q (w 0x47a30dc58306e2 0x186c1a4475d830a 0x32412043498066 0x15a62b480b48193) (w 0xf9e0de83e70ba1 0x15e41a4461b8c16 0x1c943af89908693 0x33aa472c9bd0c0e)) (q (w 0x35c4944a09873a 0xd2418382ec9427 0x2484122877485db 0x260c1dc86690586) (w 0xcf446a838118ce 0x27044b98269066a 0x26fa19ec4ab030e 0xb740d988a116ca)))) (q (q (q (w 0x1d1451b82cb0c3e 0x2bfc478833d0d8e 0x1d044f589f5023e 0x217442d87bf0f3a) (w 0x1b244b986b910ce 0x8ac4a080f9030e 0x137a115c64506e2 0x1c9447289910432)) (q (w 0x340c509822b0c0e 0x160c2c38571116a 0x1a644de82ed12b2 0x8ae01989c50692) (w 0xbb62b885831a05 0x1b344e5855b0191 0x156a064c6290d02 0x195c32c877f0652))) (q (q (w 0xbb40648cf10c8a 0xd24019822b0c52 0x8ae0c28d228193 0x34406d8aff0e15) (w 0x47c1bf837d0eea 0xaf407c8d3d000a 0x219c38b87410f3a 0x1635c885b13ea)) (q (w 0x562064c5790191 0xcf60f1815981f2 0xd260f1841102b1 0x2cbc1bfc37b1a6d) (w 0x137e07c885b1786 0x1b3667787371919 0x284a472c1e3137d 0x9f601980c904fa)))))) (q (q (q (q (q (w 0x78c4df86411a01 0x3e406480610282 0xcc50949cb8066 0x272c487830b1427) (w 0x22d417680c9030e 0x24a24e5c0330b0e 0x272c4a080d705fe 0x161c45a80c904fa)) (q (w 0x9f601989910066 0x22d406b830b1251 0x153434c8c589397 0x9f6064827d147b) (w 0x243c1858a13062d 0x9f406480330c16 0x18140d789be862f 0xbb20d7c699121e))) (q (q (w 0x6bc4e581af180a 0x3240198317137a 0x28f44c841af84fa 0xce0648033035e) (w 0xca064c86d0e6d 0x1abc49e40338af2 0x1c5c371877718b6 0x2e4c45088670c3e)) (q (w 0x6be48586c90376 0x24f43a4812b1811 0x26940d7892505f6 0xcc031890b08d2) (w 0x24f431d8aee835f 0x234213ec749152a 0xdec1ce893d1406 0x269431f8d2b15de)))) (q (q (q (w 0x216c3ce8a6104fa 0x6bc5238b9310ce 0x6be01980631216 0x181c13ec4df0d71) (w 0x255423489a50822 0xc5e01980630dee 0x6bc18b83011279 0xcc03186f712aa)) (q (w 0x2a5431d8a72835f 0xc5e35c885b14c2 0x1d644d244698c0e 0x6bc33784690eef) (w 0x18c01986f712aa 0x57e0af89aa835f 0x27a234c5511451 0x26840d789ab0a42))) (q (q (w 0x18c019898d1346 0x15465b289a4835f 0xcc031890b0e92 0x181c35c885b14c2) (w 0x3a44b847498d92 0x24f4509c6af1397 0x268c4c68749147b 0xcc03189ab035e)) (q (w 0x332c6bd84428e93 0x9d431e8c610962 0x16fc54a8b7f0902 0x29843ee87770822) (w 0x1f8c42d886513ea 0x1bec43c88770d72 0xcc4b586d5075e 0x1972240c60700c6))))) (q (q (q (q (w 0x90427087778c62 0x1bac1d189710ab6 0x19ac5df43a3866a 0xe8c46880fd111a) (w 0xcc0318a950c76 0x1e744fa8a610aa2 0x255435c886710b6 0xcc03186c90902)) (q (w 0x26921d1c6070b52 0x181c357801d062e 0xcc03183a3127a 0x268c4c689ab0e92) (w 0x760d780630066 0x1a8c01980631395 0xc3a00ec1af003a 0xc5e16f81af85a6))) (q (q (w 0x1c544fa840b0571 0x47c0ed87370bee 0x24921d1c0f915c6 0x1a8c4e5448185fe) (w 0x33c466686c08aa3 0x25543648a528e93 0x18c019801d0dee 0xd2630283488fc7)) (q (w 0x26342908469134a 0x1484538893d00c6 0x1f8c4d5801d0d2e 0x18c01989a11216) (w 0xacc3648a4e88d3 0x1b5437b8955142a 0x26aa3f1c6970b8e 0x26aa43bc7e3061a)))) (q (q (q (w 0x268423487e3013e 0x7401980630a42 0x25c4270813c88d3 0xcc03186d5142a) (w 0x76234801d0b8e 0x4f63b581e3048d 0x4f449287730dd5 0x216c53081270c76)) (q (w 0x18244d38c0910ce 0x1d644d2890b1346 0x24f2123c03300c6 0x18c0198247072a) (w 0x57e031803302be 0x1eac66c867b0361 0x285467f8c4b1852 0x57c34b85c70daa))) (q (q (w 0x57e0198063003a 0x1d120d8c64708ad 0xac0d886c70faa 0x224427b845f0812) (w 0x13c02d840b04fe 0x3e40a0833d061e 0x255400e82df03c6 0x268c48585ff0d92)) (q (w 0x34ca0a0c0630066 0x18c01981b186ea 0x24f417f89250bc6 0x50603180330282) (w 0x504123cc1d1349 0x1bdc4d58191148a 0x18c0af89551342 0x6c418741418066)))))))) (q (q (q (q (q (q (q (w 0x5046148cf1124a 0xcc031815f0d92 0x6c61b68d328283 0x88c230802b1291) (w 0xf240ba811f009e 0x102c1bd81db0362 0x3e426f8d3d05d2 0x219c3ce87410aa6)) (q (w 0x269415e85fb0d72 0xacc3ac8925127a 0x14844d583070602 0xcc4d18141003a) (w 0x21dc0a0830d00c6 0x50401980631342 0x88c3c589a88057 0x23441408459010e))) (q (q (w 0x191c58b8af70cbe 0xcec1b085630ab6 0x35c45882bd0d46 0x2494182893d1446) (w 0x1bdc4d5801d0616 0x26840a0802b12aa 0x322a043c03300c6 0x21c3fb85751a76)) (q (w 0xc2c49280d71162 0x255437b81411356 0xcc03189a10056 0xed439388668057) (w 0x25ac15e80051812 0x18240af8955134e 0x1601980631216 0x18240f18cd1173d)))) (q (q (q (w 0x25c46018744810f 0x269404388d1066a 0x1b240028925186a 0x57c4aa802b1216) (w 0x1603180331346 0xcc03185510055 0x18c01980051356 0x18c019802b147a)) (q (w 0x21e54c8232800b 0x13cc32b864512e1 0x5062e386d5142a 0x740198063000a) (w 0x644b840058056 0xd14468415f8566 0x8fc00c8bad051e 0x140af895512e2))) (q (q (w 0xcc031801d0056 0xac0198063147a 0x117c1ee89dc8363 0x1bf408f874f009e) (w 0x1d044f5840b0832 0x217426f80d5019e 0x3e40c386b910ce 0x160450988b1127a)) (q (w 0x26942df85fb0362 0x13cc0af8955186a 0x80c015801d12d6 0xcc03189a3000a) (w 0x1466f89aa800b 0xac00e803300c6 0xcc00e802b0282 0x25c675400580c6))))) (q (q (q (q (w 0x6ec3be813c803b 0xce15482408057 0x2fca09ec09302dd 0x18ec54a4141851e) (w 0x213c0ef863c82bf 0x148c38685e50bd6 0x3ec6b541b18a0a 0x184454a89d281f7)) (q (w 0x1e2413a8c7484ff 0x9fe13f8a9516fe 0x1c32154c41109bd 0x117a1a2c0db01a2) (w 0x12642ea436187f2 0x17ec4ad4375893a 0x180449143b592ba 0x10445604409925a))) (q (q (w 0xa96152890288af 0x47c1f98d610f95 0x116a22cc18701aa 0xbe2230c4650082) (w 0x3ec63844698212 0xdf440687710e16 0x1374274800a86fb 0x11b602c846c8aa7)) (q (w 0x158e07b84190a59 0x18622f1c5051691 0x47a2f2c4110f92 0x218230cc0f302ee) (w 0x7e4234438d871a 0x27d453085e488d3 0x14420c89ec8bcb 0x150c298469781ee)))) (q (q (q (w 0x17c454982408e4f 0x1a0436786d10922 0xe5c31f87951aae 0x1d6617886e88923) (w 0x441eb47ab8d6a 0x21de1168c588fc7 0x288a446c69314dd 0x14f429849498a8e)) (q (w 0x19045c449a98a12 0x284e33a85309397 0x6ec1cc8a630ef9 0x357a3bec6110bfe) (w 0x12bc2934a1583ba 0x2e8417445278962 0xaf406880db142a 0x17c402681fa947b))) (q (q (w 0x19fc5a94a458be6 0x331421a4a478cf2 0x294e002899e949f 0x1f7408f8a590891) (w 0x296643388650e82 0x21fa52fc6ad1455 0xbe243fc18d02fe 0x18c4934a63809a)) (q (w 0x10842984a6f924a 0x2a1606b823e94fb 0x2a7617d8579124a 0x29f2558c3e30f51) (w 0xbec56a4a7d8a86 0x352a54ec581153a 0x15f40604ac180b6 0x1c240318c8a95d7)))))) (q (q (q (q (q (w 0x2bfe343853095df 0x10d2585c6ad14e5 0xbaa58ac4bf001e 0x13b43944b1799a2) (w 0x284e3378a129693 0x329a393c6ad0e4d 0x150c0524b5d833e 0x14be297843696f3)) (q (w 0x2e26325842d1979 0x2eb6087810707a9 0x5625fac015023d 0x2ea601c1e90832) (w 0x88a602c4f70562 0x7360e685db004a 0x306e105804d0741 0xcc20dac34f0369))) (q (q (w 0x14c2635c5670af6 0x208a64ac3d707b2 0x1c141094c978dee 0xb0202fc29b00be) (w 0x209469f89cd07ce 0x17f42df87610f16 0x1c165d38b2e87cf 0x6c25d3c3051215)) (q (w 0x14b45df84bb01b6 0xf9c4fa8a61165e 0x242c03087f903ca 0x269c4b58347060a) (w 0x26b420885fd0b7e 0x25520d8c9a30aa2 0x6c60d884bb8606 0xf845df855d04fd)))) (q (q (q (w 0x12bc4f589f514c2 0x47c41787390e6e 0x17f42df85e113da 0x6c424044af8822) (w 0x242c03087f88363 0xbfc0ed8925060a 0x23441d486e919d2 0x1aa40d880e701e6)) (q (w 0x1aa468f41b19346 0x13e4158865e8aa3 0x5fc02f88910c7e 0xe5c1198955068e) (w 0x23440dd860b06f6 0x144d685511196 0x2694182890b0902 0x29c20d8c9a30362))) (q (q (w 0x2694290843b045a 0x29840af86e6845b 0xd1c07383e719d2 0x64400289ad095e) (w 0x76c1d4830312aa 0x1844f787f911a2 0x104417f8925174e 0x25ac0d889a1045a)) (q (w 0x57e4d186a9134e 0x1c9a0d8c005124d 0x1bcc411422d8bbe 0x12c4207844287cf) (w 0x120621a853a8887 0x1ba437586830c8a 0x12fc21a45518d5a 0x29c63e583ee8abb))))) (q (q (q (q (w 0xaf43c58ce70f1d 0x32760cf85ba974f 0x14d429881110aba 0x33460868c36995b) (w 0x32b426283970dd5 0x214a656c6ad086a 0x15142984cd9821a 0x1a6c5954cdf8d4e)) (q (w 0x3743854b2b8592 0x1a7428f4ce781a6 0xe540884ced8a7a 0x1fc0a64cff978e) (w 0x1b443898cbc9a0f 0x2d9431f86810d9e 0x32f600289e28e27 0x1c0268fc0f11571))) (q (q (w 0x16546454d2181a2 0x153c2bf857b0ade 0x27ac51785188b2b 0x14c2f24a2f9462) (w 0x167c10945e580b2 0x272e21689ca9a53 0x2c82514c6931451 0x259a590c1e30b7e)) (q (w 0x130c0584d2d87f2 0x34b40a344c38176 0x154e2a984649a5b 0x14c0f48719023d) (w 0x15ac2bb8b149a8f 0x18439d4d4b8b76 0x357e03080e48e77 0x167e030859f160d)))) (q (q (q (w 0x2c1e2c285730015 0x3586358842d0a61 0x5326b3c6a10a3d 0x14346b34d6b818e) (w 0x10ac033845e9acf 0x15240524d7189ee 0x35ee3068998814b 0xfca11ac23505cd)) (q (w 0x1eac50243f3891e 0x151466e86710cea 0x2abe3198aae9b07 0x361623d84850b21) (w 0x5160a284210015 0x1ca26c3c49b0e51 0xa2c04e4d898ad6 0x363600289329b17))) (q (q (w 0x1d8429987151749 0x121c21a4ba58816 0x19d45098b65198a 0x249a6c7c6a70ce2) (w 0x9026c6ca971b1a 0x15d41b54d918512 0x36344928ad50b12 0x15d4394436b9266)) (q (w 0x14de0a285369b1b 0x327a6c6c5891b19 0x35561e4828f1aaa 0x16fc3028cbb0bd5) (w 0x364e5a683e49977 0x363a5a4c4e11691 0xdac36a8cdd0d22 0x365e0bb8bca9b2b))))))) (q (q (q (q (q (q (w 0xf042dd84bf1b0d 0x1b942ef86cf19be 0x102c1cc4d878dd6 0x284c6628c7a9b33) (w 0x361c66e867510ee 0x2b7a6cdc5450d4e 0xdec462892d03d6 0x19cc3748a2b1962)) (q (w 0x18ec6c1891b0ce2 0x24ac2a286a71b0e 0x28ae6cd830d11fe 0xdec1ce8adf1189) (w 0x15145158c589b0f 0x2a3a515c545179e 0x32726cdc5450d4e 0x127c5944d9d89f2))) (q (q (w 0x98c6c84b2988b6 0x364619486610cbe 0x111a6c4c5771b11 0xe6c6284d9f882a) (w 0x34763518d1c9b43 0x28526d1c3590791 0x21d44a34da58586 0x30b44964875837a)) (q (w 0x6945be89230692 0x23fc64f89270d46 0x322616c931061a 0x22143678ab91586) (w 0x137427b84e90e52 0x368a064c0f91262 0x221437382b70c8e 0x1cdc3ce8ab91b0e)))) (q (q (q (w 0x2b0c4f2886d100e 0x78c49486a301f2 0xd244918157124a 0x249c6168c1d125a) (w 0x24c418688ff193e 0x191c5578aa09b47 0x1da400c865f0e52 0x326a6d3c6d10d9e)) (q (w 0x368c43681a10e6e 0x248c0648da71586 0x3074496834903c6 0x23fc07c8c2d1252) (w 0x24c4493830d193e 0x18142a389228193 0x19a434885e70d7a 0x24b40938c0d1256))) (q (q (w 0x2984373863b0c7e 0x2b8c39b837b0e2a 0x2214078805b1572 0x5d40cb81a1118a) (w 0x32451589290d46 0x18146aa4ac39262 0x191c1ac863f125a 0x1cf41bd87670dce)) (q (w 0x6040308b0315c6 0x23140788a2b1252 0x24c435180c902a2 0x2ddc0934c2d9586) (w 0x2dde38a8a611b0e 0x2f7405d89b708c9 0x221402782b709ee 0x2ddc39b8ab9023e))))) (q (q (q (q (w 0x316449686911256 0x248c2a38a9710ee 0x24a40c08ac3185a 0x54446280f11456) (w 0x21de49886a30192 0x1f0420a801f0e15 0x91461185eb0eea 0x1cec1088669058a)) (q (w 0x29843b387db05d2 0x1cf41c183850e2a 0x2c0c3028ae30e6e 0x19c4688892300c2) (w 0x247c07881e310ee 0x307449683af125e 0x24a40a888c50302 0x24c435180c91456))) (q (q (w 0x23fa00fc931193e 0x7e498801f061a 0x1f3407a81e10e31 0x2a5c49840c98cd6) (w 0x1f0600f8b3d0e33 0x21de492801f15a9 0x18fc1d1837b1a39 0x23fc0308349125a)) (q (w 0x1f04493830d193e 0x24a40c485171436 0x21dc00f88a50a96 0x2cfc62c47c19262) (w 0x7e49887c1003e 0xb9c17582431b49 0x24a23e0c37b071e 0x1acc24848778de2)))) (q (q (q (w 0xc301892d0923 0x1b3c37349b7803e 0x7ec394839b1457 0x306c6718b830c7e) (w 0x26dc24a86ab0f2a 0x180c491892d0b86 0xc3048d0d0c1a 0x24ca24ac203003e)) (q (w 0x1bc400f487790ee 0x26dc36b8928936f 0x1b3c32287290c66 0x7cc1db83530dd6) (w 0xc4c1d782df072e 0xd4e00f86b70406 0x1ab41a982af0e99 0xc4a1a9c495124e))) (q (q (w 0x322224ac6eb072e 0x1b043eb46d789d2 0x1ac44e546c1854e 0x26de31585068faf) (w 0x32bc21a49cb93d2 0x14ca59fccf51587 0x1ad429d4b15962a 0x13246c54b77821a)) (q (w 0x16402987029707 0x1bc4585893280b3 0x16d42dc8d9297bb 0x6c42608bdc985b) (w 0x130461689288983 0x2bec2ba8b3c8983 0x130624d84c10e52 0x2f761058c1b0865)))))) (q (q (q (q (q (w 0x2b52260c4c110ed 0x24942608b490ade 0x21dc2b58b4890ef 0x1abc3a644c18982) (w 0x27ce2ef89f290ef 0x24a42b5856f1679 0x23141d4891a985b 0x2d2264dc0f301f2)) (q (w 0xdac37a8929185a 0x130400f891d1262 0x141e31685068983 0x312201ac03518e1) (w 0xf944944c2d8d5a 0x31c60d886ad01d2 0x2bee6c68afb1679 0x2c2a64fc2b71a29))) (q (q (w 0x65466c4cf58c8a 0x2ae0d880aa99b3 0x2aa0d8c4c10b75 0xf4428c40ab8a42) (w 0x1ab43a64d0d81ba 0x1a421283609a2b 0x112c02e8ad286c3 0x355603f808c95a7)) (q (w 0x542691c18f1a45 0x29346274d878d5a 0x313e143809c949b 0x144cf8cf512e1) (w 0x1bcc37b89ad1342 0xa425184049b17 0x348606d8d208947 0x197c37286d10ab5)))) (q (q (q (w 0x149e25685269b1b 0x2956194825914a9 0x4bc17c809b02d1 0x35c459409b859e) (w 0x8426c9c92702d3 0x10cc0ed84bf1556 0x82c60d83a10c7e 0x9fe2f0827e9557)) (q (w 0x29a200bc01707dd 0x170c6484a698a26 0x144c5364da38d3e 0x1c3e179870e94db) (w 0x369e0088b850865 0x1a7c2e188ad098a 0x36a62898511001a 0x12842028ce10021))) (q (q (w 0x32c16c85db0bae 0x2434f85c30d66 0x144c288850d0d06 0xbbc6d485f28197) (w 0x32e2e186b30196 0xbe426281071b4d 0x1b4c00688ad0be6 0xb24065868d0666)) (q (w 0x1c3c34f86b30b86 0x170c35980cb1636 0x324412040cb8d3e 0x32c34f85c303ee) (w 0x175c13182dc83ef 0x302c16cc69f03a2 0x170c35980cb03ee 0x145419640cb8592))))) (q (q (q (q (w 0x18b424282dd0482 0x74c5e485d70866 0x26ba0fbc69f000e 0x7dc1eb42ef8dea) (w 0x17cc2f8822703f2 0x32c16485c30d66 0x170c16c41f78c7e 0x1a7c64842278592)) (q (w 0x176c58083d485b3 0x17c40fc83d703a6 0x32c34f85c30be6 0x7de31f86b303ee) (w 0x7ba0fcc3d71a35 0x346a0f7c6b30862 0x2b22196c5c30d66 0x176c200800b1576))) (q (q (w 0x1acc11383d703a6 0x7bc065869f0592 0x7dc196842d0b86 0x7de2878a888197) (w 0x18da113c6b308d1 0x227a196c69f03a2 0x18c486433382fe 0x138c05a44019216)) (q (w 0xd444b244318126 0x17521a8c2d710b2 0x26e2234c69d13d2 0x147a250c9ab00c6) (w 0x15dc06045138a16 0x1bd44e245158ad6 0x1a741fc85068bab 0x35460387028a0f)))) (q (q (q (w 0x18de38989028be3 0x2c62369c69d196d 0x7b4174470f8d5a 0x339c3aa41ed85ce) (w 0x15dc439485980a6 0x2c7c17548ad8ad6 0x25c2544c4fd01f2 0x15e417649718af2)) (q (w 0x14be025852e85db 0xeda564c19d11d5 0x1a445484b018d9e 0x2c6e2848cec9523) (w 0x115a58fc6071909 0x29546c844578c0a 0x140615e85009817 0x1cea429c19510a5))) (q (q (w 0xf8c517473b8c0a 0x321634f82dc945f 0xaa590c5ff1641 0x3d46a3402b8bfe) (w 0x179603085e49923 0x1162656ccad086d 0x18044ec43cd879a 0x17ec4e84459933a)) (q (w 0x18044a24cb793b2 0x2e8c2d74ced9276 0x6643ff4d1b917e 0xfdc4db419995aa) (w 0x26de1eb820a8fff 0x351e008800f0016 0x29126c8c5c319c6 0x18fc32d85f304f6))))))))) (q (q (q (q (q (q (q (q (w 0x364431587ff0cde 0x364638985c309e6 0x33846a3862b0269 0x170c2798d910d66) (w 0x1ace3678b64826b 0xc1c56a4135826a 0xc30180d91146 0x4d42b781291b23)) (q (w 0xb2c16c82409b4f 0x30426d4c2dd0d12 0x369e3798da70ade 0x346c34f81cb1b51) (w 0x24645d180d915ce 0x369c68dc9d90c06 0x369e09a800300c6 0x36a64ae86031205))) (q (q (w 0x4d400180631a35 0xacc37982529a37 0x1ca2129cbab0396 0x64579830701be) (w 0x346c37986d71b4e 0x37c66d891c9b57 0x3634605832f0cde 0x2bcc322855b0dd6)) (q (w 0x94c1598da70de6 0x94e6d584f31a36 0x156e00c86451aa1 0x369c6c8857f0182) (w 0x4d448986f31206 0x139a129c2531a36 0x36a4094857f0ab6 0x94c10186030de6)))) (q (q (q (w 0x346c6d381350006 0x4d40318486826b 0x336e59283c884a7 0xc1c4964d1b834a) (w 0x149468d88b901c6 0x5e415986610c66 0x346e2798003026a 0x346c273856f0251)) (q (w 0xc1c23b425384a6 0xc0bc82530bf6 0xf746854179826a 0x5e437983b484a7) (w 0x4d40318003196e 0x2744304891882f3 0x299e53385ca88ef 0x195a685c7950f09))) (q (q (w 0x18c31f85cb094a 0x4d60bc813509e6 0x1a04550827b0be5 0x181c3f641798d56) (w 0x13842768d631a8e 0x9ee31f86b31532 0x80450882f50dd1 0x2c01286cf0446)) (q (w 0x13842768405000e 0x18b42af81c90cc2 0x9ec47987930556 0x4d40f9827b846e) (w 0x2a8217ac5170006 0x2d94375807713fe 0x132a2f9c63f0e26 0x85467d47ed89c2))))) (q (q (q (q (w 0x85632b865f0c56 0x13b420282170bb5 0x1b94337867b042a 0xa041008aa1000e) (w 0x227a10ac6eb0a2e 0x1e2c38a8a0301c6 0xaf4031856f06a2 0x85e0d981cb0812)) (q (w 0x101436786e5100a 0x23cc27084ed001e 0xbd42f98ced0f26 0x1bac04b852506f6) (w 0x145c001813504f6 0xa5c5cb4351800e 0x102214bc2e71406 0x10142ed81cb01be))) (q (q (w 0x3634315866f0cf6 0x23cc00383510cae 0x4d413d85f30f26 0x358a1a8c5170006) (w 0x2624ffc4e70c02 0x132c32f8287056a 0x85c479409989c2 0x4d44ff8ced0f26)) (q (w 0x1e7414b42178006 0x102415e85190ffa 0x10140e68a5505ba 0x85c33f85db07ba) (w 0x1b3c372866f0cf6 0x10dc483809913fe 0x149404b821506a2 0x18c29086eb06f6)))) (q (q (q (w 0x33b43c988f309fa 0xbd428b827b0be6 0x22e204cc003026a 0x38c0e6c8af0c02) (w 0x1022143c003042b 0x1e4c2b78287190a 0xca42f9864513fe 0x2643238241065e)) (q (w 0xc09a851704f6 0xdec2928097042e 0x17cc04c864505ea 0xc09a851704f6) (w 0x10242b78214842f 0x27fc3c988f30396 0x9ec2f980990c8a 0x85600181350a2e))) (q (q (w 0x94329800718d9 0x85440285d7080a 0x85c5c6866f0cf6 0x17cc3c988f305ea) (w 0x4d4001851704f6 0x102204cc0990c8e 0x7342ec81cb01c6 0x264315857f093e)) (q (w 0x9ec2f988f30f26 0x26609a80030a2e 0x4d64ce860d1231 0x73608f80f51021) (w 0x14e0e680531021 0x12020e6c2450b9d 0x85635a800d020e 0x15ac09d8cf30fa9)))))) (q (q (q (q (q (w 0x2644ab42178d42 0x33c2143c96312aa 0xd244c842979732 0xd463568cc485eb) (w 0x209c2f789830fc9 0x1e5c3cd8c530e7e 0x132e24d85ba8903 0x22fa2ebc0051365)) (q (w 0x1448c45ef800a 0x11241f984468be7 0x1b3c3ff883e87e7 0xa0c52247d58ce2) (w 0x1aac31f85c30742 0x80c301847713b2 0x260e06f89ac8507 0x22fa37fc6ff19b9))) (q (q (w 0x22ac2c949ff81ae 0x28462a286a707a6 0x26b435b8a1715cd 0x293c5094a178d26) (w 0x31b61858ae6949f 0x22fa676c05d1139 0x152c62c4cf38af6 0x346e50b89ad19f7)) (q (w 0x346a50bca171855 0x1b32636c91918da 0x343a366c38100c2 0x34fc0db876313d6) (w 0xbac33482c3142a 0x1e5a687c60b05ce 0x2a8247ac4fd11ea 0x1ba437582430c9a)))) (q (q (q (w 0x104c385837b101a 0x37406989d91a1e 0x3e41a4806113ee 0x277c30583e311ea) (w 0x13f43518c6d1312 0x276447c8bdc8c9b 0x10ec2908c6d0692 0x20fa326c64d13a2)) (q (w 0x23e62b588f58aee 0x319268dc6811a81 0x33744dd4d418a96 0x16c0c687649a8f) (w 0x26743268d469aa3 0x29046a089ad142e 0x2c52326cd41135a 0x238450c8c9d0996))) (q (q (w 0x16a407380f11156 0x1bfc39d4a1792ca 0x285c17487990ece 0x15141848933057a) (w 0x10ec1a489bb0d4e 0x78c2f0864d12ca 0x36c28046ff98da 0x14063cc88330ece)) (q (w 0xba250bc30906d5 0x285c15e8a418a02 0x19344b2815b13a2 0x1bfc4ce8c6d03c6) (w 0xba415e8a16962b 0x31b40f1864d12ca 0x2b9c0a389ac9a8f 0xc24499850113a2))))) (q (q (q (q (w 0x31b458a867d1a8e 0x26742a7864d12ca 0x136c64e4b158dfe 0x26ec47086a71156) (w 0x2c5407380f901e2 0x259437f899d0a9e 0x260c50b46ff8c9a 0x37c51489ac9307)) (q (w 0x27643268965142e 0x152c4c146ff8dfe 0x193632689650dfe 0x1bfe4a682ff06d5) (w 0x33ca4c1c0df0c9a 0x26b417f893301ae 0x1936326894d1306 0x27e24c1c4031635))) (q (q (w 0x219c42d879d14c2 0x27e630181e309d6 0x30c5db83230fc1 0x1d3c38386fd0586) (w 0x1ea400d825113ba 0x6e4f585bf0452 0x30e0068655086d 0x35c41d8bc91265)) (q (w 0x1a1c41f88bf084a 0x30c0a3856b0af6 0x2644d685490aee 0x17844dd864d13c6) (w 0x30c65b827c8187 0x19344f185e10816 0x13c51c40c39376 0x16ec0ba80e50647)))) (q (q (q (w 0x2644d6854901f2 0x19344f185e1196e 0x136c22d470789e6 0x30c38383f90ad6) (w 0x278c04c89ad0a92 0x2272061c9bb0c9a 0x3e458b44db831e 0x1d3e03f8c048e0f)) (q (w 0x1ea6326809913c5 0xcd460a82af14b9 0x22623f0c59d11c2 0x13dc09a49dd81f2) (w 0x68415b82830172 0x246455c889d05f6 0x1d0408f804f060e 0x1f844ee89e5100e))) (q (q (w 0x36457388bf1876 0xc3d489c701be 0x278c3d489c71766 0x2f1419a83588507) (w 0x25940c7889d073a 0x23840c488bf0322 0x1ea44e382830302 0x25442e685c08507)) (q (w 0x307414145c18566 0x16743b788e08b9b 0x209c44e89e509ee 0xbac571879b00b6) (w 0xc244b281910d46 0x78c07c87a9138e 0x35a414182ff129a 0x1ba434082d88edf))))))) (q (q (q (q (q (q (w 0x1f8614186a30e3a 0x3e42ce888115e9 0x11543e1889c9103 0x74457185d900b6) (w 0x1f8438e837b0c5a 0x1dbc323888111c2 0x25340c880f903c6 0x271c18482ff12ca)) (q (w 0x1a4462c86a30f52 0x1dbe4ce8ae70506 0x27642ff860513a2 0xdf22e6c9190b9a) (w 0x30744ec437d98de 0x287c44e47c38506 0x24641a4876e8fc3 0x6dc590476f8f86))) (q (q (w 0x1c346b6882a9103 0x29845ed82eb0bce 0x20ae2df81e30e2a 0x20ac3fa86c5156d) (w 0x300c07c859701ba 0x78c27e8a83082e 0x173c617820c8b2f 0x35b44208775036e)) (q (w 0x374175870d0e16 0x20943ce887d1066 0x200c16282c30ec2 0x2a8c43688071002) (w 0x27442df859713ca 0x277c07c8c030ede 0x1ea44e384fd1312 0x24643e181e30b9a)))) (q (q (q (w 0x106407f8b408b2f 0xa0c2cb86fe81ff 0x173631f8d1c8b2f 0x2b9a362c6cf0dd1) (w 0x165e2cb86ff85a6 0x79407b80510ec9 0x37c185836a81ef 0x82a0f2c2830b2e)) (q (w 0x1ac41d865508a6 0x4d423b83f91ae2 0x114e48c860313b2 0x159416686ab0da5) (w 0x142c2e18bc91076 0x1dbe2b989fe8b2f 0x1ea641f85971266 0x35c4229845f0846))) (q (q (w 0x11dc34e83f90ffe 0x4d427b860313b2 0x12cc4dd44539232 0x114c4d682830f87) (w 0x27642e181350d6e 0xa0e23b89190c06 0xfe428f844f0415 0x1ffc26e883f0a16)) (q (w 0x27640f289ad0d3a 0x11dc09a89190c06 0x2c7458282d088a7 0x75436988e10012) (w 0x102c2cb850b13de 0x82c31f87d5107e 0x170c67186ab1836 0x1a743ff850713fa))))) (q (q (q (q (w 0x26b4141889d00b6 0x246430189d903ca 0x20fa141c477026a 0x271c2b5854915ae) (w 0xfe43ff84530506 0x11dc0f289ad0d3a 0x246430189d9026a 0x180c4ec85c30f86)) (q (w 0x4d648c8477026a 0x26b434e87ff0f51 0x108c21589bb03ca 0xcb2141c20b084e) (w 0x14d441f855907fe 0x1b1434086831a2a 0x1ab44708bd91412 0xfb61f683d085a3))) (q (q (w 0xa82229c5811165 0x83c1228c4d0142 0x1e0c02981e10422 0x1f9423c87031742) (w 0x31dc4718ab5095a 0x1dac5188c530fba 0x2174432879d0e82 0xbec49f8c0910ce)) (q (w 0x16044dd83091372 0x26d44b78c5d135e 0x1841f1860b0b8e 0x37c49380d301ba) (w 0x14e4ab80d91166 0x11de1378a151659 0x343a23cc4d90bd1 0x3740698061022e)))) (q (q (q (w 0x11ac27f8478822f 0x47c07880c508e2 0x1e741f1829b022e 0x20443f980d90e82) (w 0x37406987030e86 0x1843b58d3f101a 0x1e12062cce70c16 0x224c469879f09f2)) (q (w 0x78c0c6817f1366 0xc9c0628b2d0772 0x203423b86c30586 0x249c62e89af136a) (w 0x34fc3df85c701be 0x34c30580610ed6 0x339c06c88b301ba 0x1bcc4dc40c592de))) (q (q (w 0x31408bc93f05fe 0x45a062c0df124e 0x339c062833f08ee 0x37c49389b512de) (w 0x182c030876b1a7e 0x2cb2062c0dd01a6 0x1f340f082eb0762 0x26e417f893f01ea)) (q (w 0x249c30580c50de6 0x1dac3a0879d01be 0x3d606c8452818b 0x31744d780c51376) (w 0x3162e380df124e 0x22cc62e8581135d 0x171c06f80d9124e 0xf841f641179376)))))) (q (q (q (q (q (w 0xdc556860b0cce 0x20b44718ab5095a 0x14c06287df0ffa 0xde08b83e3136a) (w 0x16fc20a83e1156d 0xec6408841e864f 0xfb61f086671559 0x13640c6829b0ec9)) (q (w 0xe41f687890fde 0x31dc25683270762 0x1ff441688e3156a 0xdc0628c5d0fbe) (w 0x37c493811700a6 0x171c4da896f00c2 0x79201bc3e30c16 0x249c4928a6f0dea))) (q (q (w 0x994254863880a7 0x21341ef85a6818b 0x2ffc22441178f42 0x2114423878900b2) (w 0x1aa451243b18c7a 0x14a20fc93107db 0x301c61840538a2e 0x11ae0ba81b088a7)) (q (w 0x153c50d80531251 0x7c48e89230a8e 0x21c6ab40538d6e 0x18fc35986811692) (w 0x10343d644719a12 0x11e664d86ea88ef 0x1a4434082bf1719 0x2a24495837b1722)))) (q (q (q (w 0x1c4c49689390bfa 0x2494000891b0876 0x1a8c37a8929144a 0x1adc00f891d06d6) (w 0x102c19142bf925e 0x19c45c88a8915c6 0x248c2a78c5908d6 0x3e45128925057e)) (q (w 0x1a8c37a89291236 0xdac35b801f123a 0xafe35b801f061e 0xae638a89f50571) (w 0x328a191c3dd08ad 0x28e457282218442 0x24e42a7815b09e6 0x12a62058d410bc2))) (q (q (w 0x1a8c25487131259 0x322432286268953 0x221415a84f90cbe 0x36449588a518f2) (w 0x247449780010bfa 0x1d0407c86b7003e 0x32ac4038713125a 0x350449284fd0952)) (q (w 0xa641dc40019236 0xb9c16187750696 0x2e4467380d319a6 0x11ac338811f17ea) (w 0x4491854f18b2 0x1c4c49681e903ce 0xafc3df879d0e82 0x1a8c2548cab100e))))) (q (q (q (q (w 0x247c497891b01f2 0x1adc00f891d06d6 0x350449284fd0406 0xac40194001860a) (w 0x23140428a648067 0x2a40738ad50332 0x1d04396882f191a 0x22143ef818d0536)) (q (w 0x133427c8b490e6a 0x181421d893900c2 0x93c0514085925a 0x84c10881c503be) (w 0x2efa051c76b0e5a 0x28c403864508f2 0x339c38187550e46 0x18448f80dd01a6))) (q (q (w 0x12ac30280f709fa 0x15fc2b787290d76 0x63456a829b125a 0x23fc35b801f123a) (w 0x2ba464640a38002 0xac46aa40f781e6 0x15bc429857f0e52 0x2b442ec4199833a)) (q (w 0x32a43f680b30ca6 0x24c49580790042 0x40c39486bb10aa 0x6642bf852f0212) (w 0x67456a856f0362 0x3dc46280a3110a 0x289449284fd010a 0x18435b801f123a)))) (q (q (q (w 0x24e4354800111fe 0xc3c238892d0876 0x21600086b7003e 0x10e424f856f001d) (w 0x1b945948cb9167a 0x148436a8471090e 0x1af4338815b09e6 0x107c1b580530d52)) (q (w 0x1adc00f8001061e 0x172a000c0851246 0x33745098691098a 0x19c437240538a8a) (w 0x15bc0298728810b 0x4493836b0daa 0x121438c859280a7 0x249c1b586d50d6e))) (q (q (w 0xc3a051c0530002 0x249c35b801f0f56 0xad465140f78002 0x58425c81a90c72) (w 0x1a4418286e91b1e 0x1ca42b280f719ba 0x6c40298a110146 0x1adc00f836b0daa)) (q (w 0x449385450d4e 0x12941108b4480a7 0x249c0298545093e 0x249c2a28d950002) (w 0x19d452740538002 0x14c6c1830e8147 0x449386b7003e 0x339c3ba40018982)))))))) (q (q (q (q (q (q (w 0x24a437a836a80a7 0x1adc00f891d0002 0x259c0118a6a8003 0x183439a401f8d0e) (w 0x66603f8b0c81ef 0x1bcc37b8c711265 0x716316865a8363 0x84e15b84f716e9)) (q (w 0x14b2110cd891249 0x3cc072424f81e6 0x405589308533 0x33d457d40ab9252) (w 0x449886f11266 0x2ae05589271252 0x247215fc26516d1 0x6c600089310362))) (q (q (w 0x2b4a187c40b1871 0x2ac430f865d099a 0x248c055892b157a 0x110c193811686d7) (w 0x24bc55e8ab118ee 0x16fc49183e1123e 0x24c4204892d1256 0x90c24382210002)) (q (w 0x1b540d880ab1a2a 0x6c468a82af17c2 0x1bac54c8524822f 0x6c42608d890c8a) (w 0x366459442218156 0x2d9c554863b1256 0x249404c89270a86 0xacc05580011262)))) (q (q (q (w 0x24ca193c4c10362 0x130432283e5022e 0x1f7442e89eb1462 0x216c530832710ca) (w 0x3454389892d0d72 0x44988099124e 0x6c4492835311fe 0xdaa08bc2210156)) (q (w 0x1f741938117038a 0x216c43289eb14c2 0xacc68a86b910ba 0x2644938713125a) (w 0xd4c47f80011262 0x2ac0d88221124a 0x2aa43a541178982 0x1c4c0d88d1504f6))) (q (q (w 0x24c44928099124e 0x23fc08b80ab0002 0x6c4110892506a6 0x2ae2768c888003) (w 0x45e02e817d01c9 0x1c220d8c4c713a9 0x1b8a110c5771412 0x3d44cf432786b6)) (q (w 0x37c00040f58af2 0x1c221adc30706a7 0x15f432b836b8c8a 0x263c31484f30ada) (w 0xf962fd86011362 0x13843758a550cb9 0x15b42be87090c8a 0x1026364862919e2))))) (q (q (q (q (w 0x2dba20fc57d0e11 0x11ae48684eb12fe 0xc1c238c0e30001 0x26cc45983e308d6) (w 0x15ac359856f133e 0x263c38488930c0e 0x13cc270849b09f2 0x15ec0b4446b899a)) (q (w 0x16ec5b3855488f3 0x15bc15987090c8a 0x267c07188b30afe 0x1adc183800108f2) (w 0x191424a44a988d6 0x1adc2bf856f0e12 0x125407188b2892b 0x11e44cf449585a6))) (q (q (w 0x255c4d884a9092a 0x11e607a89bb0de6 0x16ec08f85491621 0x22cc469817701e2) (w 0x11ac2b5857b0442 0x24fc60488670e82 0x243423c800105f6 0x26ec37989570952)) (q (w 0x267a110c9b101ea 0x121c384446b98be 0x884235857f0ade 0x1f9c36b422181ea) (w 0x15bc62f446b9756 0x156c0f1846b0e12 0x13ac30188670ed6 0x11ae2798d0b1366)))) (q (q (q (w 0xf2407183591165 0x2e8c55480010a4a 0x11ac48683070566 0xe7456f88d288d7) (w 0xd9462f447986f6 0xa3c23c83c90626 0x1dac55589b3188e 0x18435c88670f3a)) (q (w 0x263c1ad890d0c1a 0x11ae16f86b708d6 0x1aac31f85c31489 0x12a617d8352892b) (w 0x364a235c46b127e 0x35fa260c2fb0af6 0x2bc462344d98d6e 0x227fc28f056e))) (q (q (w 0x13641e4835786ae 0x24fc433876b09fe 0x267c48684c109d6 0x130612489b308d6) (w 0xacc055856b0e11 0x267c32386450982 0x13aa055c6eb08d6 0x12544d98adf196a)) (q (w 0x224a235c93f121a 0x263c27c8601022e 0x170455489b30cc2 0x1da431680f108d6) (w 0xe44292893f11a6 0xdec1cd8397073a 0x1bcc4ab82210156 0x2d52055c0f51376)))))) (q (q (q (q (q (w 0x25444d980f58bf6 0x1da41ce88d306f6 0x18c462589b10722 0x1dcc00082bd0a4a) (w 0x3172110c397127e 0x26c21c8c36719e2 0x27ac530802b0e92 0x1ae4433885d10b6)) (q (w 0x180c36483910002 0x35ba015cd2b1366 0xadc43388930ed6 0xf2435c8ba9051e) (w 0xbec62d800119e2 0x180c015893f0d5e 0x34ac4d986c9121a 0xdb46c9446b8442))) (q (q (w 0x11ac18382b30792 0x1bc44ab89bb0442 0x2ae05589af0dee 0x267a110c56d0e11) (w 0x69462f436d8af2 0xd4a235c36d0156 0x243208dc99f0236 0x18c4292802b06b6)) (q (w 0x11ac4cf89af0236 0x46e06b80008057 0xac2c388b3060e 0x8141c8800086b7) (w 0x18a44d8835b121a 0x1b243bf83270c3e 0x11ac4d78c351366 0x160c2b887090d32)))) (q (q (q (w 0xef43bc42058056 0x2ac0158699040a 0xac1ca893e8057 0x8162798d0a8057) (w 0xdaa193c3c10155 0x267c2bb86eb0ad6 0xc9c0d288b301b2 0xac4dd86f1135e)) (q (w 0xc1c00043278156 0x1bcc2be89ba860f 0xc9c4ab86f7135e 0x886675822086b7) (w 0x300404b82b50351 0x1c24074866f0b02 0xd6c1108a550ada 0x1bdc4d786f31376))) (q (q (w 0xc54055832712ae 0x15b438480e90d5e 0x26ec37b89af06b6 0x1adc19389570de6) (w 0xd6e2b6841e8443 0xc7e19386b7063d 0x26ec37b8579135d 0xdae19389570de6)) (q (w 0x263c30f83e30461 0x1c243228b670cba 0xdac4cf856d0b72 0x10244d8831f12ee) (w 0x2ac61a89b307ca 0x26ec37b89af0442 0x419389570de6 0x2ac0f9893e8157))))) (q (w 0x1bcc4dd800106e2 0xdb406f832712ae 0x1bcc4dd86f7135e 0x2055c32712ae) (w 0xdc4cf422186ce 0x66c19289c68463 0x31f834e 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1474612),(1,66527433515093),(2,2072663),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(11,11953868503918762827785),(12,13893181616),(13,38093843182739435180031860022050821613761566408710),(14,13892944031),(15,567040921078029975302104744073),(16,7674638256168252850309),(19,6936718953624775114885),(21,1139528366421909590),(24,56826565865771390820551685318968942596),(25,12483698833),(26,886458763716739102561779728391),(27,7895661374394757357609),(41,32039670463549668084514822),(44,1787969188669833225),(47,2109551357672841624852033526038545),(49,16979255381),(58,207260089499656),(59,1026930677478531177),(62,8412688192242479177875),(65,4219246329085289787507094672441476),(66,16510787822),(67,130855843913911),(68,1134999473195065384),(70,7637744768021773295756),(74,1139542112397426716),(75,12819202207),(76,123703179010133),(77,40877939517238254298639882952757133456),(79,9335174020763913715912),(81,74357977846842487905829064),(82,1013427027637223620),(83,3800484190580992712726),(85,14362288214),(86,9187586551327100764232),(95,1491011),(96,981897982156013608),(97,76170628634435636802936887),(98,138554371768461),(100,373829008393240583),(101,127008962437301),(102,968373436358566035),(114,544992731664138248),(116,16980558031),(119,136905573966025),(122,36573806527519367618773023),(123,12101609091893742321705),(125,14647106643980540108804),(127,257522661627167870578587910151),(128,139103590383803),(139,4464580480333212991505),(140,14905446623357811671084),(141,1474589),(142,869299194304921745),(145,123155772080181),(146,1932097572764778528),(147,13208364209366676987945),(148,126454307012693),(149,3088743),(154,1134999473396588649),(156,1098997070630109389),(158,7637807818416556556433),(160,869298092913451057),(161,4464575992129231691817),(162,981902929958609095),(163,1031443076219551945),(164,4949472500775113761823840770695322),(165,262470492369558262365773406226),(168,135252883529885),(169,4464580470437675524104),(171,16711852233),(172,3837386685926659776550),(173,1121531562515243209),(174,136902620266568),(175,75264044941172009836642377),(178,123157382692949),(180,117658213859381),(188,1130534363857297580),(189,139104932602047),(193,1396149973036736543),(197,13960339632),(201,6004316231099598000573751083728900),(204,7674624745370176069774),(213,114362968047789),(214,139104932954300),(215,105565331456053),(216,126457260597391),(218,11363757328498919055401),(223,7010555477762455625873),(224,10773132750418941878276),(225,51177306242105847302383458256748167174),(226,1071982619355644077),(230,107598382910851810972803117),(242,138546787311701),(245,11474370266437979136041),(246,767611684168060962188527058950),(247,1040455773166428295),(249,1499308),(251,76473634987712128990503090),(252,9076838540033634910340),(258,127008694149313),(260,14610298719827592028177),(261,15504023750),(265,7416460400330923974791),(266,69521167673662057521537171),(267,557137400099574056863023718546),(269,8486511172590022500448),(271,1008911878036856928),(272,139101174472756),(274,855784546461073558),(275,8523251546600273862791),(276,13134550211474074664996),(277,1261048029784490001),(278,1071980420802355398),(280,7896161282199799799849),(281,12819292332),(282,6287809439765410196378456122703894),(285,15237573608719084118071),(287,139103321096220),(288,12483674284),(291,136903425572948),(292,1892542),(294,139103590449316),(295,1540282755446259743),(297,936859236699774985),(298,623995532539951399431013286044),(301,1067459227310989472),(302,16980418756),(309,1387177408666705956),(310,16980041909),(311,14905446628855839596585),(312,108210298305266000844955695),(316,1117002668415320073),(317,8301989706253074374761),(318,4464580496829645897783),(319,7261357684284088551168453196193858),(321,1135034115059949692),(323,9150598488138068787264),(326,71937838568131166416920721),(329,906280311418238056168472035369),(331,76473561164708684857049252),(332,4464580488029861568520),(338,8301791526421677801502),(340,13909313462568936349751),(348,15237402456538739040278),(351,130302598029444),(352,2150190453584401461496005454520324),(355,32038895686787773401235486),(360,2810231493176539258258361311003952710947930142),(362,4464575966839457521686),(364,125909249466541),(365,24093073512),(374,139102516789344),(375,1008923972664475713),(378,67707225059972261620408361),(387,12953395252),(391,118211594076231),(395,105564391006261),(397,886396201694690895436865437737),(398,869283249305419806),(399,76169447804093352815353943),(400,1035923583082487951),(401,12101951378110745747497),(403,117660697174102),(405,129756332302505),(406,8449626711987857039533),(408,981889732597473426),(409,711654507393851420),(410,1433759),(411,127007553233065),(414,3837386685926659776553),(417,981897982156128310),(418,224854557499398),(420,463918595274367017),(424,118761685926023),(425,1474645),(426,1576312652513779742),(427,106115557081140),(428,106115557081245),(429,1139534415145844822),(432,69218862422775455957721223),(440,16980025517),(442,1099004218328096973),(443,1135012671898681500),(444,123159530176565),(446,3456759802611396243640586916833859183545827332),(447,909375),(451,139104597156028),(453,869283245211238428),(454,9224241334949502181530),(455,106115691282591),(457,106115691372716),(458,16980123831),(460,13208364209916567396422),(464,15504023718),(465,71939609054679745840807944),(466,8523220018653901873302),(472,446468910588905716490641411514944192888850),(473,2398324448454615752712),(474,8486529200182671515712),(475,16778797239),(483,1071986467646464175),(485,80273342496835),(486,5679322303327560766694287133089800),(487,1139516270989172894),(488,32039670540121858879045636),(489,136903627808918),(490,108311694327940),(491,109411205955716),(492,116008275722372),(493,124804368744580),(495,906280312082334367367880622150),(496,107599010100150317097787465),(499,7084207323526202368121),(500,702640711069343772),(501,11953868506667541897220),(502,136904298897591),(503,11953868503918762827780),(504,108202919607636518030991401),(505,6653432566578965862610439078215684),(509,609136020532996765652872659078),(512,1139528367697362984),(514,954875284611965060),(515,968391031363379333),(516,1139536614907363414),(525,1013428127148531847),(526,807160482324201356930176049158),(535,9076766473647597731975),(536,68009715098090362155139208),(537,963883583378350214),(538,1035941177416278150),(539,1035945575462789254),(540,1035945575865442438),(542,129756332417223),(543,69521204585161854402232454),(544,8818611126460476784800),(545,886464203882927368394676707396),(546,1112523264218669252),(553,5679290115979549816176588401934354),(555,12101528030948740333609),(556,9298194951023394496617),(558,7674633752569565028488),(560,972891882211803271),(564,8707894651365021622478),(566,12101532542244949114885),(567,4464580462741496823816),(568,12080291869),(569,1135034114992636076),(570,123708548448431),(571,99135754568063921825587208),(572,767587509009588609709639131177),(574,112709740839044),(576,3467936037169352932579636176921313463501062175),(577,113809252466820),(579,138553767764175),(580,120406322233476),(581,1031448024021803144),(584,15503728823),(586,1040457420219203752),(587,18858582120),(592,1139547059529613432),(593,116561655931021),(596,12953509973),(599,2535556246633138598867306583080968),(600,13208337187768711651407),(601,127008761372873),(604,864796144030818462),(605,1121512867729408064),(606,9298190405637694103591),(609,7637744768020833730696),(613,123709555318944),(615,31133566412661804285370376),(617,1139523968308584512),(621,1134986279256858657),(623,13909313462568936325175),(627,1035947774888738918),(629,206716307038249),(640,11474338740137988890665),(649,1098998720098902212),(650,1013427027972522024),(653,13208413748962578186278),(654,4464580474287509905446),(658,12953575596),(659,108211478896886720404004943),(663,1035947224730230935),(665,118761685827734),(667,609132393755537921765214331030),(668,972895730502197383),(680,8486470657790193090694),(681,8043753304170949574789),(686,1035942826683719814),(687,125907236135081),(688,1135032462235525292),(689,1540287703718486023),(692,515042602433362833698198765704),(709,10330568534581466963999),(710,16980418748),(711,138553499222172),(714,9187491969135172362324),(716,31133566403654604560826376),(717,100066162040855),(719,30528070408617471045271574),(722,1711471770639220844),(725,31435023117832310411673608),(726,819740899793092661),(727,103915996954781),(736,127008962519209),(738,137455665160351),(740,1135013221117165622),(741,1135037963283595468),(742,16711999678),(745,139102650802335),(746,1117015861279785025),(747,139103657705574),(748,129757741613220),(751,1949907),(753,188022797295635),(754,8376892688969767052955846305038345),(756,31435207625812043975131144),(759,85770229178396),(760,983009019209995691255138590738),(761,92367298945064),(762,15503556767),(763,130857387475110),(775,105015844151461),(777,123155772080213),(778,1035913683047981109),(779,10367534088020646502422),(780,1261055726500159496),(781,13134536697924534214661),(782,16778715295),(786,139102180999341),(795,127006478434344),(796,1135037413527748780),(798,201218077605934),(801,13208945173718607781929),(804,129756332417199),(806,138555177050236),(810,1031443076219478163),(822,10920940922624901677063),(843,3800452665380647993351),(850,188022327394323),(857,1892571),(861,3800484190580992712745),(864,139103590424753),(866,16510574782),(867,139100905971886),(869,13134568225872583925796),(870,28412966823211121684848671),(875,125907840344240),(878,116561117970461),(885,1949886),(886,9298185943824139460677),(894,1751936540138848260),(895,138546787295285),(896,1769950938648330244),(897,1787965337157812228),(898,1022614039389716536647129546774),(899,4464580488031875031078),(900,981902380337037398),(901,1823994134176776196),(902,1842008532686258180),(903,123709488275606),(904,15385071003414905397316),(906,3383607),(907,3547445),(909,30226134187202777844858884),(910,135251608567967),(911,9076770979996205637767),(912,135255903707313),(914,8486529217774857560160),(915,1013428127752855750),(917,3481873),(919,5030552625516973389041000359534712),(920,1135012121739755550),(921,905332389907144840),(922,12101532530700077023273),(925,10920936402533539455012),(927,3514649),(928,3547417),(930,1139548157161939118),(931,604183655986736918782690312392),(934,16510361772),(935,7416370328338242347144),(936,3252517),(937,1107989424329973917),(939,8412697195593711812805),(940,137455463751831),(942,1261023840058875912),(943,127007486189744),(946,31433842382079912250097672),(947,3481897),(948,12953534641),(949,3547433),(950,1769972931565568044),(951,1135027516915810357),(952,1783483730447679532),(953,139101174489269),(955,1139541561568526509),(958,3948067158065498464297),(959,14027448510),(962,15503851696),(963,1265541735216627743),(966,3416373),(968,124809201172684),(969,1035953272043544681),(970,15503728817),(974,3547447),(975,815248850004713617),(977,7121262956101197553687),(978,15973408927),(979,129756332138661),(983,1126035162746249388),(985,1008892084880941089),(991,3547457),(992,421982206481695937058949557187988523466756),(994,13208413752811003355174),(995,139102180974737),(996,1540287703248609299),(998,1261038134985228295),(999,15503728799),(1000,3252551),(1003,127008962699471),(1004,3449161),(1005,3481929),(1006,3514697),(1008,693322589639669468495813730345),(1009,8043708269824144621700),(1012,125354795368533),(1013,104465752809644),(1014,1071980420265459854),(1019,139104932700348),(1020,255046176679795866753950859272),(1021,65894058146376852752597022),(1023,1099005318041018569),(1026,135805055565988),(1028,80273342496875),(1029,8264965591174996852832),(1030,14905446628856175190060),(1031,118211795820679),(1032,224855832674310),(1033,1026900988382969956),(1034,900800198816596040),(1037,15973490847),(1038,3514721),(1039,954843394345042004),(1041,864771401797632064),(1043,3514711),(1044,1135034114992898252),(1047,31435023117833409923301384),(1048,15503704239),(1049,3481959),(1053,1134987379439861884),(1054,1108003719927218247),(1055,1135026966690889852),(1057,963850593599782998),(1060,819735405523927094),(1061,1035908187637710950),(1064,1008886589873487968),(1067,657604719426961424),(1068,1319601424963223561),(1071,16779108542),(1072,9224227824150620070042),(1076,1139527817538895912),(1077,106115489849489),(1078,15237433991081509568534),(1080,3416445),(1081,1117012568181407864),(1082,32644834507279760959545349),(1083,12953510060),(1087,86871082803233),(1088,32644797613767974040477737),(1093,1135043453593067585),(1094,136905708183753),(1100,1135013217291386932),(1104,544994935452770340),(1109,1108005919353659542),(1110,1117016416941883512),(1117,36574064795469738422878230),(1120,1121512868400496694),(1125,15503646879),(1126,711649014467035166),(1133,16510730467),(1134,725166955476254736),(1137,12101519022650443767849),(1138,8486511133003174191143),(1139,15503827137),(1140,137455463948487),(1141,7637807818416556523665),(1142,1035953266741813289),(1143,13134545706772720951337),(1144,222655534047238),(1145,1035937876733272169),(1146,9298172442926835679356),(1147,9224480048821309071494),(1148,1135030815451365500),(1149,1265563178176782358),(1150,1139544861512794276),(1155,130857253478605),(1168,484579372508127609298420768501293839138852),(1179,1139536614303375561),(1187,10920940921525859852293),(1188,139104932782281),(1192,15839584432),(1200,13960085679),(1203,8449559153044570308740),(1204,9335160492370966266014),(1206,7379517371482253041727),(1208,139103322095700),(1210,9298185943824139755625),(1212,73753182891143742128267432),(1213,125907236135076),(1214,886458763938104537795170590758),(1216,981897982155915292),(1217,1031448024156119173),(1219,1116972980930379896),(1221,102265185853586),(1228,10920940906132697063460),(1236,1108009217821417670),(1243,1040457417802956932),(1249,186922815889476),(1253,73752998423698609201070285),(1254,11363649245956354228265),(1264,1396149973305188390),(1266,1540282755446382614),(1267,16980041887),(1268,1031444175731146949),(1269,3416421),(1270,3468379737510031573000),(1271,436896997308620808),(1272,1540284404713701407),(1273,130856380981446),(1274,3383639),(1275,257517825333530544712203034632),(1276,4464575975085928947734),(1277,2547993),(1278,1040457422299799716),(1280,1396149973036736534),(1281,11437373172956055117855),(1282,118761685926038),(1283,6936696435076882391180),(1284,13893116063),(1285,26297272838398426908868639),(1286,1013428127551529110),(1287,9002984002601856082053),(1289,134704671678662),(1290,2150098843603716459575852614696964),(1292,9297884160865784561694),(1294,8006751685094735937600),(1295,10330613578273650974737),(1296,1108003720128938134),(1297,16980582616),(1298,136905708282069),(1299,869299194305134752),(1301,135255903920318),(1302,1108012517094187174),(1303,15385052987366054633508),(1304,3416405),(1305,1139544861513105604),(1306,8523368657784919367830),(1307,139104597409980),(1308,1013428676904665224),(1309,2150190453584585897409895756611588),(1310,8052884167513039545321917522477097),(1311,1121526064957112516),(1312,255046175499114172394724704278),(1313,139104060145843),(1315,9113547359708362563741),(1316,16980558014),(1317,1117016416471720056),(1318,137451437220012),(1320,968384434159108228),(1321,139102583947348),(1322,12819341489),(1323,9150598489234090467448),(1324,7647077552063519062138986866933768),(1325,9298276031216628244600),(1326,815247201609703581),(1327,137453383458975),(1328,3383655),(1329,74356280566225577106915463),(1331,1135037963283595461),(1332,9076897086833690034323),(1333,1031448573777617060),(1334,74357940935341589365407891),(1336,15052921508301967499268),(1337,16980558062),(1338,1116971880478416927),(1339,138004682899630),(1340,12618009843415648755743),(1341,1387141674270367780),(1342,9076811512392852299977),(1343,1396149973036736550),(1344,62871706505693199774892168),(1346,139103321096245),(1347,1035951067986968641),(1348,3210116313280856645670),(1349,8412616123095850721344),(1350,864791192402665526),(1351,136905708314840),(1352,1121522216464916676),(1353,1071976571437711533),(1354,13208364209366677250121),(1355,16711868629),(1356,15973613741),(1357,28412966809700322802835487),(1358,139103321989303),(1359,954868682508214356),(1360,16845750444),(1362,3468379737511575330854),(1363,130855776870576),(1366,1531279404348096585),(1367,112713432170669),(1368,107598382910852910686052425),(1369,1139547060267057237),(1372,1261061224729329681),(1373,74357940935341591244529842),(1375,123708883837075),(1376,1261030437732663313),(1377,609136020643681736443536408775),(1378,136349911810133),(1379,16510730459),(1380,8301967182756440096913),(1381,16980492493),(1382,109961632456776),(1383,15436906723),(1386,12080873557),(1388,71333560125763489279221905),(1389,92369446412328),(1390,16510189727),(1391,11437445230550092947487),(1392,105563586043937),(1393,2287643984012358369288),(1397,9335065931073784709160),(1398,125908511531209),(1399,9335034403677772824780),(1401,981897982156210240),(1402,1396151622304055327),(1403,139104731644094),(1404,1121513960731312182),(1406,1396146124611698710),(1407,1108010317400170694),(1408,14698422455),(1409,1261048030589878294),(1411,117111814070405),(1412,62870636653085369849487502),(1413,16980492503),(1414,7674624745369370738828),(1415,1135017063770292289),(1417,10920927395334150496294),(1419,4464580474287509782550),(1420,1108009217821417622),(1421,1031448024156119236),(1422,135255903658143),(1423,99136381775375726545518600),(1425,1098997070764351684),(1426,1026926830597570717),(1427,15973589168),(1428,8412688191693260398790),(1429,1139534964633034933),(1430,10920940906132697063462),(1431,124825649627337670324174870),(1432,100066027806774),(1433,9335174023512558469308),(1434,1108005919353659590),(1435,972895730301067411),(1436,9150553435095270719608),(1437,109960826789897),(1439,74357424394980680718205128),(1441,15052993570294320373764),(1442,1013428676904648840),(1443,1026929028479910053),(1445,102265051635858),(1446,123709555335328),(1447,9076870067985173766183),(1448,15237906878391454023718),(1449,75564874335441879278280861),(1450,4464580474287509880863),(1451,1035937873579024425),(1452,819750800968704151),(1453,136353670201464),(1454,1013428127148810399),(1455,1035945576267300947),(1456,186923084324932),(1457,1071983718196297894),(1458,2048231),(1459,130856984846512),(1461,9150620954448621805607),(1462,1040457422433992870),(1464,1026906483659022389),(1465,139102516789276),(1467,968389381894627487),(1468,1013428127148851396),(1469,137455463161919),(1470,136904298799264),(1471,13208332683068834390054),(1472,8781587041620981964945),(1473,131402243891334),(1474,1099004218328064201),(1475,1116958685131235367),(1476,127008761372879),(1477,9297978754048064987190),(1478,16510337196),(1479,9298194926832661831741),(1481,206716306792489),(1482,936859236565573641),(1483,9297978755151536250903),(1484,9261364533069014925476),(1485,8302007721202883371144),(1486,125355601207437),(1487,11437373174605322436639),(1490,89770712068139015456874534),(1491,93393320049403090404974596),(1492,8412679160296561352741),(1493,125907840344228),(1494,968382234062151812),(1495,15385052987366054699085),(1496,7563957791726800871560),(1497,138551350992993),(1498,1026943868732211265),(1499,170428463505427),(1500,1116998822607650870),(1501,16980304062),(1502,1139547058992291960),(1503,12618036865013211799574),(1504,106115690315806),(1505,1697904892972613687),(1507,139102650900639),(1508,1031448572972146821),(1509,1261038134381240328),(1510,76473745600603882924720309),(1511,16711983320),(1512,108202698242201285109932073),(1513,972895731106570441),(1514,120410953269398),(1515,462801633311871894194208710472142482882564),(1516,9298285048309339881502),(1517,1396163716931960851),(1518,1040457422366949576),(1519,1013416031648350367),(1521,1121520015763562653),(1522,118761684787223),(1523,68010121088617062100770900),(1524,1396149973036711967),(1525,13208945174268498165830),(1526,62871780364728738858016904),(1527,972895730502393991),(1528,1855597951952076832),(1529,869298093987987519),(1530,153933775552517),(1531,1135023660840157249),(1532,1117009819401953400),(1533,7969952822025367494789),(1534,9150553421901131186296),(1536,139104597016749),(1537,468430991934283783),(1539,1261055727171272711),(1540,206716307021865),(1541,13960208573),(1542,1396146124410372127),(1543,7046903955029422686216),(1544,105563585945664),(1545,1117012568382709880),(1546,869298093987979421),(1547,7563957791725995540620),(1548,423386198627844103),(1549,15504023687),(1550,2040039),(1551,1013428677374107793),(1552,36573732709031619284246566),(1553,32038895664264827462058000),(1554,74356907868128917591408786),(1555,262472305868950137102397882384),(1556,16980418741),(1557,136905574064329),(1558,139103590604993),(1559,1639378441399271473),(1560,3099395317541934088198),(1561,1108003720128962710),(1562,2072807),(1563,824256599485046934),(1564,118211594469526),(1565,869298644079050780),(1566,1130538762374013126),(1567,8301750990182512992398),(1568,135255904018630),(1569,2941239),(1570,137455463686303),(1571,89464975227449398050234376),(1572,139104731570369),(1575,927846537203146886),(1576,137455463809199),(1577,15385147564608570695757),(1578,30830486416546749686530052),(1579,963857187447693335),(1580,16712106200),(1581,139104731275453),(1582,1026920227353051177),(1583,117658213859413),(1584,108202698242201286787850313),(1585,107599010100150317097787460),(1586,16711876821),(1587,1396151622304153631),(1588,619028357324096065914090545309),(1589,1013427026965782674),(1593,421967749342159459622661963987299036446724),(1594,215511728767022),(1595,1531279404750774345),(1596,1261048032200409105),(1597,1076486768202145926),(1598,1121515068766961860),(1599,1139547607807819828),(1600,1261043631872196616),(1601,129756332302509),(1602,1031427680909017252),(1603,1013423178742210624),(1605,981901280825409620),(1606,1261055728781877256),(1607,62870636653085369849487496),(1608,3800358072196891148295),(1609,9187455929888497270838),(1610,9076770979991910400132),(1611,7084207323526202335329),(1612,37480722203628425615786021),(1615,869299194304897169),(1616,16980582590),(1617,129757473218736),(1618,123709555286176),(1619,123709488177312),(1621,1540278906820018231),(1622,4665511347147305411161845681766534),(1623,1108005919353659527),(1624,75264155684704446714396840),(1625,9187514494833447780552),(1627,9298194966416557285481),(1628,72241804197143180798927044),(1629,31133566426180850846867494),(1630,136347764326487),(1631,130855843766437),(1632,15503769766),(1633,138003206561927),(1634,1108004270019068039),(1635,232751467765222564116929134614),(1636,1121502421362065448),(1637,1540282755446136851),(1638,1556655),(1639,11363649245956488470569),(1640,968374537145335967),(1642,1022569606016082725675769102377),(1643,9335178535360133603501),(1644,7932924204995587580049),(1645,8412584596805055152285),(1646,136905574064343),(1647,1121520016703504582),(1648,1108012517094449353),(1650,8080529676185585819798),(1651,222656809418758),(1652,1130507972356915350),(1653,1695934),(1654,1134986279256662025),(1655,1860038328989499447),(1656,139105000005820),(1658,16980304079),(1659,8523409190731657060485),(1660,8412724196295184293984),(1661,136905574064341),(1662,12027736547755672788998),(1663,9335020881329924489350),(1664,16980582638),(1665,1008926177124515936),(1666,3800466176181677662239),(1667,6936754982421794078865),(1668,16711999714),(1669,15503851713),(1670,102762605759835960655773702),(1672,136905573982409),(1673,16711999717),(1674,14429986988),(1675,127008694149296),(1676,1022632168259496368033604354070),(1677,9261373541367915528231),(1679,10330613560680525324305),(1680,216058464477190),(1681,1261061226876813329),(1682,127008962699465),(1683,11474370266987869519910),(1684,31433842382078812738469896),(1686,69218973125754596407705732),(1687,118761685704851),(1688,1139536614907257008),(1689,116558702215221),(1690,14228357173),(1691,1556591),(1692,119687567288493311217205314),(1693,16980582607),(1694,1396163717401862197),(1695,89464348029149190027550728),(1696,16711950549),(1697,8265123243004034785401),(1698,1108016365720846471),(1700,11437445230550093045801),(1701,69521536635568977767620768),(1702,137455665529022),(1703,36573806527536961952342057),(1704,31434469602905265436540945),(1705,108203325431501441642864647),(1708,1860038328989442086),(1709,124825391327875843876003871),(1710,12101532530700077006889),(1711,4464580480333884162070),(1712,1040450275608510671),(1713,981897982156275784),(1714,1108020213004820630),(1715,972894630655205523),(1717,6936696433976968110220),(1718,13208337187768711503919),(1721,9150454358652784410640),(1722,1012738319093439253098075930628),(1723,136349911810101),(1724,569520426900938313425690534038),(1725,10921017467326362361892),(1726,4464575984431777882153),(1727,136351657033781),(1728,53803323994527478711566364),(1729,136904298913975),(1730,138553499181212),(1731,118210453299357),(1733,116556353404993),(1734,135255903830185),(1739,1261038134314115080),(1741,136904567431383),(1742,1013428676367474833),(1743,99135754595077822269685767),(1744,137455463833775),(1745,127008962420909),(1746,2150098842696874520912291057254404)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755667 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17442e7849308a5 0xe2416182e8864b 0xc42ce81e30e0e 0x148c02b80f90a52) (w 0x1e744fa8d590f62 0x30cc168436791e2 0x357a1b5c6b70d5a 0x33c1b3436d81f2)) (q (w 0x39413b886710b6 0xcf438388bb0d72 0xdb407c898903c6 0xc921b3c9c70312) (w 0xc9633382e9040e 0x3c41c4c05b01c9 0x6844708391913a 0x26ea1dec175032e))) (q (q (w 0x39c07c80f106d6 0x271c0c7805b01ca 0x317407c80e486d7 0x22741b5818f00b6) (w 0x119c1f7436b938e 0x1c3462a85d10f96 0x332c29682070cce 0x3e46108d4f0a52)) (q (w 0x81e02b805100c2 0xef461d811d06d5 0x24642e48135117e 0x26743a7889c823b) (w 0x47c5818d1f009e 0x23840788181092e 0x22fc1de8525073a 0x24642e489c7023a)))) (q (q (q (w 0x368c1c7411d826a 0x22fc2bd811c86d7 0xef60f188ba823b 0x15ac2bb8b4d107d) (w 0x2bb462e43e58a7a 0x27d410343ef8a42 0x302442e885b13d6 0x3944ce828313a2)) (q (w 0x24644c4859d06da 0xd9a20fc0f1026a 0xd24601899d0186 0xfbc4ce40c39376) (w 0x271a1b3c4971606 0x2384078836707ca 0x114e2a485ba87cb 0x18444e899d09ea))) (q (q (w 0x107c30c8ac1138e 0x26ec06189d9092e 0x2384078817707ca 0x4d448c83af0a2e) (w 0x16ea1f2c11d0b92 0x39402d889d09ea 0x3e409a89190a92 0x107c6af899c883f)) (q (w 0x172409a89bb01f2 0xf4059441f9232 0x31c10b8115173a 0x3543e08ac902de) (w 0x3024433879d019e 0xb7c4c489df13a2 0x172407c813f1232 0xf9404984e31376))))) (q (q (q (q (w 0x47420f8185113a 0x74c01e80828167 0x31c10b811503a2 0x138c23d8ac902de) (w 0xb7c059836b0126 0x30c4ec83e5027e 0xebc48c85c9026a 0x47420f8185113a)) (q (w 0xd8c15683c88107 0x20e04188f88167 0x27d4018866b0649 0x33c3ce874113d6) (w 0x219c42e885b00ae 0xa0c4e88c0901ca 0x271c0c4836d133a 0x30c07c89d90106))) (q (q (w 0x24641d785171376 0xc608e85c9026a 0x6c2041c3ef138d 0x39c0b8853b0492) (w 0x26741ce86ad1abe 0x14244e381890106 0x45657681b081ab 0x5ac63586551a95)) (q (w 0x14cc358811502e2 0x20ea08ac53d1632 0x454082810b1306 0x22741478430822b) (w 0x1dac4ec8185188e 0x1844338d6101ca 0x15ac01280290eae 0x2c8c09c899d1812)))) (q (q (q (w 0x414085883b080e 0x14f428486a101ce 0xb6c28d402593a2 0x1ac420589d903c6) (w 0x27440128b190a66 0xc406a853d022a 0x172409a891907ca 0x69c1c84025823a)) (q (w 0x148462e89c71432 0x81a014c175075e 0x27ac4fa889d063e 0x39442e885b00b6) (w 0x5d44c480f91812 0xa44dd403193a2 0x1ae2014c5170062 0x5d402d8075026a))) (q (q (w 0x271a018c919004a 0xc444e81a706ce 0x246409a802502ea 0x67c04182d08063) (w 0xc407380f111c2 0x9401483c10d6e 0xc648c85c9026a 0x2764141836d1339)) (q (w 0xa401889bb0186 0x4d408e802502ea 0x9648c85c9075e 0x96012830913c5) (w 0x99a014c63b1531 0x16dc50240318366 0x144c7407582da 0x30e1628da48107)))))) (q (q (q (q (q (w 0x3564dd81e51359 0x6b208ac3090001 0x5ec62d8af70882 0x78c520411d8d46) (w 0xba44fd8a1e8273 0x269415b81e31122 0x5ae07c85cd0792 0x2ae40a6807f1121)) (q (w 0x331c39f88b10242 0x1e6c0c0859d01ae 0x14941ce8d3d11a2 0xc34485816b06f6) (w 0x2582090c0f9057a 0x22c4448835909ee 0x1e6c39f80d71572 0x17344d281e305d2))) (q (q (w 0x3e409083c30776 0x267c485893d057a 0x55c181830d01be 0x19c46344121822a) (w 0x37c49e416b8cee 0x5ee3c38d1e82db 0x1a9c35e86710dd1 0x14046a441ad8a8e)) (q (w 0x268a10bc16d040f 0xdec10b82ad81be 0x2a3c54b8303035a 0x269210bc5470d4e) (w 0x2a5c10b82d181be 0x151c35e86731962 0x85e18683030d4e 0x85c16dc0df1215)))) (q (q (q (w 0x4541868121152e 0x85e06f898c8243 0x2a5c4c7431f8d26 0x194c4bc4325931a) (w 0x1dfc3678d6286cf 0x2c9c31685251a9a 0x1a8c39086590cbe 0xdb606b88ae86d7)) (q (w 0x5ec467439186b2 0x1a2406b88af16a6 0x1da41b3888f1542 0xb4c1e482b7055e) (w 0x5ee3238909057a 0x22bc27885731ac5 0x2b8c06b898d1676 0x604078866101be))) (q (q (w 0xe7429288cf0c5a 0xe440bd837b077e 0x78c1b586470c8a 0x24ec4c98d13132a) (w 0x5ee484831f0606 0x26541ac8bf3040d 0x57218fc63f0c8e 0x2652103c37b040e)) (q (w 0xcec68489cd174e 0x81c6a683c90d02 0xadc18f82bd00ae 0xc7e2e38cda840f) (w 0xe7446781811795 0x81e15b8207063e 0xc7e68f8151119d 0x1a8c18f8207111d))))) (q (q (q (q (w 0x9ac18d815c840f 0x1cdc3c68a61036a 0x6ec15e82070e72 0x24ec484817b06da) (w 0xc3408a81210606 0x263c54b821682bb 0x57408e899c82f7 0x2a5c486411d8242)) (q (w 0x2df41bc41219216 0x33ec4c8415d842e 0x45408e815d0d26 0x45408e815d02ae) (w 0x5761408200823b 0x140417480f902f5 0x5ee4c982bd03c6 0x24240bd85cd1329))) (q (q (w 0x6941b6417b861a 0x37c50f8324840f 0x26540f18c0c8637 0xc6c39b87151a26) (w 0x35c45781a1111e 0x65c1b6431b857a 0x81c4c8831b119e 0xc0c1e0893b02f6)) (q (w 0x5ee08e830d1212 0x2692103c0df133d 0x287c448431b8b9a 0x22c40d281a11342) (w 0xc6a18fc73701ae 0x34f4174837b03c6 0x3e406f831f0e2a 0x5b408e8207057a)))) (q (q (q (w 0x6b61e081ac8637 0xc6a18fc0d7116d 0xb6c08e817b035a 0xc340bd81570606) (w 0xaf409c411d822a 0x5ee212845a8273 0x9042928aa10671 0xc6e17d8000835b)) (q (w 0x1972192c9a90b25 0x15fc0054367894a 0x1214210832486d7 0x2b54699432588f6) (w 0xabc55743918002 0xf0e2bf8d348777 0x2a1f2c5770636 0xf941cb8b0119d6))) (q (q (w 0x22cc04c88b087df 0x1c2404c8c8a883f 0xe5c5808ceb084b 0x260417d811a8863) (w 0x15ec1cb8b0119d6 0xf5c22d42fb8862 0x10c60878107175a 0x512220c5431929)) (q (w 0x150c0838b371156 0x283400744678d6a 0x1ad42a1810f195e 0x1ad4233844088d7) (w 0xbee1f782fb08d6 0x26921f7c5431409 0xbea233c9b30132 0x33ac6b142fb87ca))))))) (q (q (q (q (q (q (w 0x15dc1cb83e59602 0x15fc1f2446b85f6 0x263456682fb072e 0x217dc2fb08d6) (w 0x51429d43e58e8a 0xae002802a88d7 0x5a260c005135d 0x5e45082290926)) (q (w 0x4226cc4931861 0x19344e344f594da 0x57e0af898c89ff 0x141e325842d13e5) (w 0x2291c0df12a9 0x604581455b98ba 0x5322b2c99d11c2 0xb4c0b245979316))) (q (q (w 0x169e17f800082cb 0x267a1b5c56f06d5 0x14103415f82be 0xbfe17f83528b6f) (w 0x322a2dcc6f51439 0x26722e4c5750b12 0x10c451a40838106 0xc2e18580008863)) (q (w 0xb722e6c43b0239 0xcbc65045d1859a 0xbaa313c68f03ee 0xb7c05f82e70186) (w 0x194e32586ea8187 0x29ea32ac4e50cbd 0xeac0b746578366 0x16bc683416f8122)))) (q (q (q (w 0x4b6096816f14ba 0x5bc0a6807f14b9 0x196e6438c108757 0x315a339c0dd0185) (w 0x2c1ec467781f2 0x255c1a688b28d87 0x8c611889b08da7 0x25c2371c0f11901)) (q (w 0x1a045b246418c82 0x1c4e0bf8ae28e0f 0x246238cc0f10ac9 0x3c36147238dea) (w 0x20a27ac4f50d87 0xe42041c54d0a82 0x254a1c8c2d30b92 0x37c46845c9823a))) (q (q (w 0x1cb6186890a8e53 0x1dc23a1c57f1915 0x77416f80bf147a 0xaf407c871505d2) (w 0x25523a2c2bd036a 0x23a4051472d8e5a 0x14d2051c6711426 0xfa2082c511020a)) (q (w 0x1a9c59a43e9830e 0x1d2601980208a23 0xd4a1b2c3650001 0x1d2e29081210612) (w 0x30742a280a319b9 0x54446140a38d46 0xda43a6474f93e2 0x1a8c69e837b193e))))) (q (q (q (q (w 0x1d046918883022a 0x1a8c3a788070f3a 0x47460e89130822 0x1d3e487890d01f2) (w 0x1d3c45183090235 0x1a8c51282da8237 0x1d2c66481150236 0x1a9c6b286bc8237)) (q (w 0x15dc5a680c08613 0xa961d782a50ad6 0x2b6a3a5c0e31215 0x33d4434474f827e) (w 0x46c48b86f11232 0x243437885f28eab 0x242c08d89170eaa 0x33d406045f38e9e))) (q (q (w 0x161c20085890aea 0x46c48b88a30112 0x124447940898be6 0x17ce3b48c148803) (w 0x147e33886830a3d 0x14523a7c0f3022d 0x24343a788c31412 0x46c48b890f0a7a)) (q (w 0x9223aac0891106 0x10041d084950502 0x1452200c8f300ee 0x13e4685475799d6) (w 0x243c20089090eaa 0x1d5608d89170112 0x137c48083970ead 0x1ae43aa89130822)))) (q (q (q (w 0x245c29e890d0802 0x2424044890f0236 0x13e40d385ba8eab 0x45a3abc089121e) (w 0x2404479877581e2 0x220c1528b010d66 0x22448787550eae 0x1de608d89171212)) (q (w 0xa9448684010e9d 0x243c3aa87571106 0x46c48b89090112 0x23cc31f8a928803) (w 0x345407382af022e 0x1ab438785090a62 0x1d5c44187790802 0x46c48b8755054a))) (q (q (w 0x45e4848089121e 0x24243ba84a91201 0x2644868d1504f6 0x45c08d89171216) (w 0x1982152c089121e 0x3454157839704b6 0x242c04c890d09f2 0x69c08d8917022e)) (q (w 0xc4a12dc089121e 0x7a402940b38166 0xe84489405383ce 0x2ab402981db1222) (w 0x2fa4175866b0586 0x1e7451880b306f6 0x3c435c886710ba 0x220c0d3825b1202)))))) (q (q (q (q (q (w 0x242448a8905054a 0x243468a827b0486 0x46c48b890b0132 0x2ce044890f022e) (w 0x43410a813b00e9 0x1b1434183630626 0x28245ef81510492 0x2cc461839d14be)) (q (w 0x345415782390d5a 0x45c4858099121a 0x224487811b122e 0x2ce04c890a80eb) (w 0x242c04c8ca71219 0x2b6a08bc4f308a6 0x245c03a8117034a 0x856044890f0236))) (q (q (w 0x145412dc3c119d5 0x1d408b82151216 0x46c48b8089121e 0x2e4010807280eb) (w 0x2c4020855c8043 0x2260d8807f1612 0x153c2a480b3122d 0x316434a83528163)) (q (w 0x148409040b39216 0x45c28b80b2822f 0x289405941178a8a 0x92c36d40b38d46) (w 0xb0c029834b0772 0x282c1c08b9f0cca 0x201c3ce87bf02fe 0x1044655880110e2)))) (q (q (q (w 0x234060405389fa 0x1e7c2b7857f00fe 0x14c461833514ba 0x36444188a30346) (w 0x4403874118f2 0x241416d80f91956 0x104408d8903122a 0x242c27e8c1d1226)) (q (w 0xbfc4804053921a 0x152c484890b00a6 0x1448c80b30162 0x2baa029c117121a) (w 0x240a058c56d19ea 0x2ce379807580ea 0x246400280b11219 0x14e02989170166))) (q (q (w 0x14c48786f700e9 0x191c1e386e680eb 0x2c436384708163 0x242c2c4849b1146) (w 0x1a9c2c1862f0fee 0x243403a89170d92 0x32cc3a540b3800a 0x228c60e894919ea)) (q (w 0x245c002890d0aea 0xa24363800100ea 0x3043538a731942 0x245c002890d19ea) (w 0x189c120411780ea 0x45c5998c01159e 0x32845398cb30512 0x1a9c3478c1d0182))))) (q (q (q (q (w 0x1d448b894919ea 0x1c8c0598005121a 0x1d448b811b1206 0x2cfa029c053121e) (w 0xb340004075890a 0x3063388b988167 0x1b1208bc69d1395 0x13bc5f3411b8752)) (q (w 0x8561b780008243 0x20e7c1cf0001 0xb74000428986c6 0xb3634a8000854b) (w 0x216dc69b0001 0x1a7c00042dd8d42 0xbf617e800085ff 0x2164c2c90001))) (q (q (w 0xd7400042cb8596 0xd2e1af80008627 0x20e5c1cb0001 0x74c00041d183a2) (w 0xc46169831083a7 0x7620eac2d303a9 0xb4c1bb41d985a6 0xd761b9800086a7)) (q (w 0x21afc5af0001 0x2ee400043638d8e 0x336066800086df 0x2136c26d0001) (w 0x174c000437186e2 0x1f603e800086e7 0x21bbcbfb0001 0x52400043c78ea6)))) (q (q (q (w 0x10063b980008293 0x2229c2d312cd 0x1e7c0004407880e 0xf3e1e7800088e3) (w 0x2277c7eb0001 0x2f34000451594ba 0x174e5e480008b5f 0x2313cc290001)) (q (w 0x359c0004665990a 0x1a6e59580008d2b 0x2065c0cb0001 0xb64000432d865a) (w 0x7e169801e85b3 0x34b22e8c5d10001 0x9400042d385a6 0x1a7e6d18000804b))) (q (q (w 0x2096c12d0001 0x2ac4dc40018756 0x91e12389aa8757 0x1742350c167189d) (w 0xe3c19880b704be 0x2b240498c3f077e 0xcc639d811c84bf 0x37c0b48587133d)) (q (w 0x1e3c3b383308d8f 0x2be423c8a488663 0x26cc186890d075e 0x26c223cc6a3183a) (w 0x1a8c23c85011892 0x24341d78af9022a 0x11e660e89b3061a 0x26cc18683311219)))))))) (q (q (q (q (q (q (q (w 0xcc61d78af9183a 0x126633084990bb1 0x1c24108862b051e 0x474675860500c2) (w 0x6cc5d486a30d8a 0x1d9c53f837b0662 0x4543c5878f0e2a 0x24341d78af903c6)) (q (w 0xcc660e89b3061a 0xf2224cc62b0931 0x179c1c786630b4a 0x198431d861f0c5a) (w 0x18140f184cd0cbe 0x26cc186890d023a 0x35c4598197183a 0x2be408a84791376))) (q (q (w 0x20cc3cb8871075e 0x54445945018f32 0x2be433b811501ae 0x1d822d2c6a3075e) (w 0x2ea4589826b19aa 0xaf40da81e31362 0xd6460a4663921a 0x60461188d304d2)) (q (w 0x28944d7811f1a46 0x35c45981b5136a 0x1e643b38211051e 0x37c4cf860500c2) (w 0xaf4174879b0e7e 0x26ec19885a503c6 0x26cc1d78af908f2 0x243408e8115183a)))) (q (q (q (w 0x105439a4269861a 0x234c3bd85010e02 0x348c06881810542 0x9a44d7822f023e) (w 0xa3c4cf86a3144a 0x1cec10880df0372 0x1e6c3b387db0e7e 0x198c2d282e90f32)) (q (w 0x25bc08e860500c2 0x6d460e89b303c6 0xebc57c82bd0662 0xc3448684791376) (w 0x2c3fd41b9822a 0x18c4d9422f801e 0xb2c3464269848e 0xc4c15242a18da2))) (q (q (w 0x1ab451043138596 0x40b7835e8663 0x142429f8bd28003 0x1406002888a88f3) (w 0x331408888ab0a6d 0x11e400845378a86 0x28e22d2c5770ad6 0x28342d28111007a)) (q (w 0x29f435a85430842 0x283c24146638a12 0x106c2108a130a12 0x106e2d285430cc6) (w 0x3c00583d70e4d 0x15ac2bb85a50836 0x19a45e8441b8a12 0x216c3ce8a6105ca))))) (q (q (q (q (w 0xb3466e45a590ce 0x1c262b787428cc7 0x2b1a0e6c24b0399 0x4e408a424b8d5a) (w 0x1c8e60e89a501e2 0x60417489fb1605 0x4544d080f1057a 0x78c39189a31b36)) (q (w 0x269408e830d1216 0x1a141524723983a 0x1d0e17f822119e2 0x19fc34580b30a6d) (w 0x79603181e48a6f 0x1a2e2bb856b15e5 0xfc22d2c1e30b49 0x1694530837b1a6e))) (q (q (w 0x2dec17543f190b6 0x39c34188bb0b4b 0x150c35685330e4e 0x1ae4433879d03c6) (w 0x108432d47278c06 0x108620d89550e4e 0x165a20fc41f1179 0x31f2393c23906d2)) (q (w 0x9ac490474b8cfa 0x1d4e0dc89568e9f 0x14720dcc1b91371 0x13623aac27504ee) (w 0x37c2e7822901a2 0x6e226cc5bf0bf6 0x11a20dcc9570156 0x173e2c887910c52)))) (q (q (q (w 0x173c3abc50b028d 0x126c27984dd0ee7 0x16423bcc3f908b6 0x361421c87ff0eae) (w 0x1a7429080050f07 0x2aa3c3c5a90ef2 0x1e1e3c3878995da 0x1e0a3c7c5790981)) (q (w 0x1e1c3c787790d3a 0x19f633e81468f07 0x27f467080230fc5 0x13cc6c647878b86) (w 0x16ec057865e8f1f 0x32e43c78071015f 0x19f43c383f909e6 0x1e0c245856b0aee))) (q (q (w 0x7c0a3467d8ef2 0x19f400fc3f900da 0x19f657687830916 0x1e0e23d87ff0871) (w 0x32fc0ea821d16cd 0x114400f8d85098a 0x1de41fc843f0872 0x22b43b9421d95da)) (q (w 0x1de43c1821d0846 0x14576867d0d3a 0x876576867d1372 0x13140578d8d00e1) (w 0x10e4228801f1b0a 0x20144fe824d087e 0x2bb43bc83f9043a 0xfe43a5888c843b)))))) (q (q (q (q (q (w 0x122c2c8421d843a 0xb4c3438069170a 0x1c2898147126e 0x1e1fc869d043a) (w 0x114c1ec84dd06c1 0x8761fc850d0d86 0x5ee00784dd02f5 0x16142b9821d028d)) (q (w 0x7c2a9421d800e 0xfe40038573043a 0x5ec2e98482800f 0x51c2b986870d86) (w 0xfe400386950b0a 0x116c27985ce803f 0x1a541eb847d0906 0x7e00f83f9000e))) (q (q (w 0x51e0bd84e908c1 0x5ee2e9868706ed 0x5ec1fc8147003d 0x1bc44a64007800e) (w 0x166c33b893e803f 0x1e3ab8006828f 0x9637880251765 0x2f044a686af0d89)) (q (w 0x276402d82991afa 0x9441f889d026a 0x2ac02986f11766 0x63c378889c826b) (w 0x13a426e853f026a 0x2aa09ac00709ee 0x14fc09a817b800a 0x1c227820b000e)))) (q (q (q (w 0x1d343288444826b 0x144b285250dd6 0x157c34e80ab0dee 0x14fc37883f9026a) (w 0x142c3614135800e 0x15cc45a421d8a1a 0x2564183829981ae 0x271c68182d38de6)) (q (w 0x137409a853f0982 0xd86003854909d2 0x250445a80f90eb9 0x1d0414c831b0ae6) (w 0x25644df84eb10ce 0x340c22786f30416 0x14fc26089c7135e 0x13dc44a890f00b6))) (q (q (w 0x152427484dd026a 0x271a09ac361000e 0x152429f84c105a6 0xacc00c42d3800e) (w 0x13044e386f312b2 0xd8600385490a7e 0x1bcc00c872112b1 0x13044e383778c8a)) (q (w 0x10fe00385490a7e 0x18ac379832b12b1 0x4d416983611a06 0x152429f84c1138e) (w 0x7cc4a042d3800e 0x117c21189bf1afa 0xfe431681d50046 0x26bc169890f026a))))) (q (q (q (q (w 0xcae00385490a7e 0xfe4011843d08bd 0x8c64181d48047 0x1bcc4ac81350656) (w 0x14fc26089c705a6 0x48a011c0070a92 0xcae00385490b0a 0x152419582991a05)) (q (w 0xa62011c023000e 0x1eba14cc0070a92 0x250414c8d030c8a 0x26fc340862d1afa) (w 0x27f45d58a6b0bb2 0x26bc1fc8023100a 0x1524169890f0a7e 0x2e146814023800e))) (q (q (w 0x298a14cc6810d9e 0xc6c10f432b8096 0x152429f84c1138e 0x169210fc023000e) (w 0x78c43388bb0f3a 0x243c4df821b09d6 0x2cc346436181f2 0x82c2e9821d07ae)) (q (w 0xd842e187ff1836 0x87c4a0843f0532 0x152429f89af0d3a 0x8e01182d3000e) (w 0x87631681d10bb1 0x78c4fc8b9508dd 0x25044df821b01f2 0x201435786ab0366)))) (q (q (q (w 0x14fc4d781350046 0x1c2a482d3121e 0x35f44ec402387f2 0x14c37880250506) (w 0x972012c023000a 0x94055421f87f2 0x2eca012c0070a7e 0x157c37480050a4a)) (q (w 0x19ec3408023004a 0x20fa141c78907f2 0x2ecc15980190ede 0x1e2400280230de2) (w 0x2e140128a6b0396 0x2182012c69d0506 0x159c43b8a4d06a6 0xa0e11986cf0ae6))) (q (q (w 0xa0c37386450f21 0x18b400f86810466 0x2eac1268a6b0bb2 0x9401183f9100a) (w 0x7cc31687a6849b 0x7a09ac24d026a 0x14fc09a893f000a 0x4d600380250046)) (q (w 0x4d4011831b1765 0x4cc2c84135843e 0xd5c28a8b850672 0xcd433c867b0482) (w 0x152434e874d09de 0x4ce1fc821d000e 0x9409a821f003d 0x8743a6401f8046))))))) (q (q (q (q (q (q (w 0x10ec2dc83f9100a 0x7c2a489c50a2e 0x1752011c0070a9a 0x1c2a4854d003e) (w 0x4d618d8962804b 0x1c2a6801f004a 0xa0e29285b8849b 0x1b542ce813311bd)) (q (w 0x26e41fc821d0506 0x7c2a489c50a7e 0x10ec28b80070a9a 0x11c15f80b48267) (w 0x1e1433080190872 0x226c02782b708be 0x26e407c8a1f023e 0x78c1d089d68533))) (q (q (w 0x1cdc6ac82bf83b6 0x26e409f81890532 0x35641058b6a8533 0x2ae44f687370816) (w 0x327c44d818f00b6 0xa6445e836501f2 0x74c01289630266 0x8c0e589170506)) (q (w 0xfe410e824d1296 0x15244e2853f1372 0x145c003854d003e 0x4cc2dc40258876) (w 0x20840c784cd0b66 0x13dc44d8ab90e82 0x8c0e58917004a 0x26e4126894b01f2)))) (q (q (q (w 0x15242a689c50a7e 0x1c28b843b003e 0x9632483628047 0x7c4dc80231979) (w 0x8e003853f0a9a 0x258a099c0051371 0x176431686f50e9a 0x15244e283f9100a)) (q (w 0x153400f821f13c6 0x15cc6bb424d800e 0x95c3308c130507 0x7c011824d0c5a) (w 0x21ca126c0070a9a 0xa0c6bb858519d6 0x7c011824d0a4a 0x278c2dc80070a9a))) (q (q (w 0x271428b843b043e 0x1c2a6801f0a92 0x7e6038344800f 0x854011c1cf0549) (w 0x9360e882a4843f 0x95e23880790119 0x1442141c24514f5 0x121435385451586)) (q (w 0x7440f94299983a 0x51432289f285a7 0x112c2568b1e8673 0x2aec2be84f4868b) (w 0x18fc4b48acf0542 0x9b41b982db079e 0x3a635680e91616 0xb6c31a81d1052d))))) (q (q (q (q (w 0x1b041e48221071e 0x2c64a42978442 0x33d42be8011001e 0xd4e2a1856d0d5a) (w 0xd862e685790941 0xd82193c063064d 0x14ea015c3530056 0x17b21a9c6b1085a)) (q (w 0xd244c6436197ca 0x108e06f89aa87f3 0x34d2186c30d00a5 0x139a21cc5790b02) (w 0x14a21ec873183a 0x1116306843f860e 0x5dc11f444f931a 0x14c030811f11a2))) (q (q (w 0xadc0104451931a 0x484049825f0216 0x160411f822b1122 0x11442b6857d1916) (w 0x14c030811f02ea 0xc1c110898d05b6 0x4544d5844f092e 0x86015843914a6)) (q (w 0x1d0c14b81d30809 0x74e22786b88243 0xf243208777071d 0x266439d828f134a) (w 0x1dac1838053089e 0xac4c681d310ce 0x67c2be8c8b09c2 0x3c4468856d0442)))) (q (q (q (w 0x10e408a89ab0042 0xe3c1df86248457 0xc6450a8210847f 0x8fc1e48a27051e) (w 0x268c11581bd036e 0xb7c05f84e10242 0x322c075844f134e 0xc1c02980610ada)) (q (w 0x15f40e988670ed6 0x3c4468819f0442 0x4544d5898d0042 0x862bc802b0872) (w 0xc1a075c0d91301 0x45455941218872 0x1fa20e9c4390042 0xd4c094422b955a))) (q (q (w 0xb9c17280e703c6 0x2b34115866b09f6 0x1e742c0805306f6 0x1ae442e8a3110ce) (w 0x840e9812100ee 0x3ac6168bbb0056 0x842c0857d0ada 0xc9c08a84a08057)) (q (w 0x10e401085170056 0xc2c00283aa8043 0xac2bc85b68057 0xbc01c8b1e8057) (w 0xb8c2828bbe805f 0xe616f80bf06fa 0x8c460e834904d1 0xac02985790942)))))) (q (q (q (q (q (w 0x29c2075c17b00ef 0xe0c50141218e1a 0x74e17e805282f7 0x24fa115c5fd1561) (w 0x8c64a0893d0132 0x8fe10183af062d 0x23f41ad84e10049 0xd6a12fc68f0c52)) (q (w 0x19fc15286e1004a 0x263c2a784f30d7a 0x1a3c11f825f00ee 0x2d1c5a240258d6e) (w 0x153c69884f30f8e 0xa6c027898f1126 0x834107873b051e 0x6cc1018c1d1366))) (q (q (w 0x2ca45a88760841b 0x844ab8025041a 0x26c42ff85bf03c6 0x13cc2a78c1d1366) (w 0x15e435b8077131e 0xac02940258812 0x28941034025804a 0x9449f86a90b4e)) (q (w 0x26bc313855a804b 0x14a012c6c7004a 0x161c0b4402b8616 0x81c01280530616) (w 0x9601280530616 0x8841c340778756 0xacc029416985b6 0x72e0e58052840f)))) (q (q (q (w 0x1452106cc4317a1 0x8fe22e8471191e 0x214212fc4451029 0x15c400742698de2) (w 0x1e5455342978b06 0xace105863f17ba 0x340c171c7071711 0x1e544a88337093a)) (q (w 0x17e2172c63f0496 0xe5c340853b16b2 0x9245b285df0736 0xc1e355863f085a) (w 0xb9418388e71a05 0xbaa172c63f0496 0x1e742058b651a36 0x181c35c88671786))) (q (q (w 0x30744e286ab0c7e 0xe7446a80fd06f6 0xe5c4a082e5135e 0x1d7c3598d02860f) (w 0xc1c4c888e70f2a 0x26f42e08494860f 0xc1e1cd8397060e 0x2c9c3c2877f1a05)) (q (w 0xc1c37386cf0f2a 0x21b2183c63f0d56 0x109c57f40fd81fa 0x99a18bc6ab0966) (w 0x14941e44319855e 0xcde3188cd6864f 0x7f21a9cc1d1365 0x33640b882370116))))) (q (q (q (q (w 0x193c583408b8752 0x2a04007428d851a 0x165a1adcceb09f2 0x8e410a807f1ad6) (w 0xbf4048832086fb 0x227c6c083a902e2 0x5d416482df07d2 0x1baa0b8c18702fe)) (q (w 0xa160fe83a7050a 0x131c190c5df1871 0x26446981990992 0x15ec11788d109c6) (w 0x8cc46f856f0afe 0x5d414282250b4e 0xb240b88d7910fe 0x23c586422582fe))) (q (q (w 0x15bc2bf800f09c6 0xd6a047c23300fe 0x234400188d317aa 0x11446f857b0c06) (w 0xbe42d3832b007e 0x21fc46c8225011e 0x5d416480531af2 0xbf40b8817f0d5e)) (q (w 0xc2c289a0807f 0x271468189af0436 0x169c47582fd0116 0x23541d48c3719ca) (w 0xb2401f88b5112a 0x5fc0c8818d02ea 0x11c4146403f830e 0x14541af8022808b)))) (q (q (q (w 0xc4d082dd008a 0xbcc2d389c50436 0x4344d7880b0592 0x22d444a88d505fa) (w 0x2642d3872e8047 0x8fc384847100e6 0x210c67584f90af6 0x11617e83a910ae)) (q (w 0x33ac2bf86c50015 0xde01b898e80e7 0x42408180730089 0x8c35783a9021a) (w 0x6440bf8187007e 0x237a022c175031a 0x15ec46880990b4e 0x33ac1b5407391a6))) (q (q (w 0x43c466837d0466 0x11443f8073020e 0x5fc0c3803f0046 0x1160ba818d0322) (w 0x4f2039c6af0e39 0x15dc2b589810276 0x22e11c85a7083e 0x23e11e8b4b02dd)) (q (w 0xea4047808b00e5 0xfa444f810d0206 0x61c01f8023008a 0x5d40c6819102fe) (w 0x17e201fc8cb0047 0x44c024804b11b6 0xfc01186af0c7e 0x2afc32586ee808b))))))))) (q (q (q (q (q (q (q (q (w 0xd7a025c1490ce2 0xbc402580739062 0xb2402280c705fa 0x8c06586af02ea) (w 0x12e0c38332808b 0x1bba022c03f008a 0xdac4c5864b0da2 0x8cc0398079029a)) (q (w 0x5fc466887f06fa 0x114083810f0096 0x8c3578175007e 0x6440bf88d4807f) (w 0x340a039c10d008b 0x58c12b874909e2 0x15cc42f80010da2 0x202c67c80031342))) (q (q (w 0x64444a89c5135e 0x32c60e8175031a 0x1141d482fd00e6 0x1eca039c023007e) (w 0xfe01f80730322 0x12e01188cb0095 0x177c1588a931871 0x1ce359863f03e6)) (q (w 0x234c04c857b11a1 0x5fc43f88df00e6 0x8c01f88cb183a 0x19c442f40738096) (w 0x281c42881cf054a 0x6340c8889500fe 0x89c1d2851506be 0x12c03980450752)))) (q (q (q (w 0x8c01f81750592 0x226c04c88908047 0x64444a403f9126 0x1ce0bf88de8097) (w 0x229a03cc1871179 0xa82045c0d70af6 0x1ab4628824101ae 0x4c29280051086)) (q (w 0xf6c3648587066e 0x23e41d869907b2 0x20ea063c6f7130d 0x2a5c0634103800a) (w 0x23c411857910a2 0x23e08188431076 0x23c063c0df103d 0x156c66f88508207))) (q (q (w 0xf641eb830b00a6 0x11f441d848915de 0x23c40f81e50906 0x10c35041098206) (w 0x44e00280248087 0x46a09ec2dd0ba1 0x634025411b8d5e 0x52660e8cb28097)) (q (w 0x45a0a6c19b0425 0x1ab403a411788f6 0x58e3568adc80eb 0x16ba07fc1e901fd) (w 0xe7c04d416f8b4e 0x5c62fd83de8137 0x20b5c19702d5 0x13e40574001832a))))) (q (q (q (q (w 0x65e3038344815f 0x14a0e7c2ab00a5 0xc1402941c7838e 0x86e18080528427) (w 0x14a112c2b500a5 0x86402942278546 0x1be03780528433 0x14a032c06500a5)) (q (w 0x7c4029406980d2 0x7d60fa805283e3 0x14a0e4c1c900a5 0x88c029406d80da) (w 0x7fe10181fe80a7 0x7f20fdc20303f5 0x80c0eb41fd8406 0x75610181d483af))) (q (q (w 0xc520ecc20303b1 0x80c03842238406 0x8be1018d7e80e3 0xec20d7c203035d) (w 0x368464b42038c22 0x1ab436482a107ca 0xf6408182db07b6 0x23c241848915de)) (q (w 0x4244c3883b08fa 0x214401080e88213 0x122457781030212 0x23c41d847d0906) (w 0x23c34d8848811f 0x20ec08183d907b6 0x3a618d8822811f 0xf541ed8a33011d)))) (q (q (q (w 0x23e41d810305b6 0x42668181038de2 0x261c119c6f3011d 0x30341618c22847b) (w 0x219c3ce877515ea 0x31c17f42578d72 0x1cec0d985db0d3a 0x219c3b583d507b6)) (q (w 0x2ddc42442858d72 0x23341ec83d7050a 0x20545bc8d42850b 0x26dc4258285051b) (w 0x122423e83d707aa 0x176a142c08f0906 0x31a150c2ff0396 0xa8408188511636))) (q (q (w 0xa161ea83db050a 0x2054300820b1095 0xf5c1ea885116f2 0xaae37a88228547) (w 0x23c14286f10545 0x1a9c2a38a8e850b 0xad618682aa8547 0x12246cd8d03011e)) (q (w 0xa144c3847d0906 0x75408a82aa85e7 0x176c681826105e6 0x261c3488d9b147e) (w 0x23c1ea83db050a 0x756241848908fa 0x30e2142c6f5011d 0x261a179c1f30222)))))) (q (q (q (q (q (w 0xa144288cdd0de6 0x2122142c2ff011e 0x2db4425873b0636 0x6cc1eb820f03b6) (w 0xf541ed82ff0bb6 0x83e142882300c2 0x45442584eb130d 0x83c3b388630416)) (q (w 0x83e1eb82851046 0x53c1ec83d705e5 0x18b423480c6850b 0xa141ed84830912) (w 0x261a107c20f03aa 0x83c04786f1056a 0xbcc0e4897a850b 0x53c1ec83d707aa))) (q (q (w 0x183410741d583aa 0x23c1ea828d03aa 0x120c244847d07ae 0xa1430282b483ab) (w 0x366c681843d011e 0x205423e84830912 0x7560ea89870546 0x120c2448b790211)) (q (w 0xf541eb881508fa 0x83e08188508213 0x210a0fdc28103f5 0x754409428583aa) (w 0x7e61ed81f883ab 0xa3606f8a97103d 0x40e1468103130d 0x2d9211ec28d0479)))) (q (q (q (w 0x207c29e83d50a3e 0xad6081885101be 0x14243568cad1351 0x208c15a853d0836) (w 0x207c0818851047a 0x35c009410381be 0x83e107823d8af6 0xc341a483031091)) (q (w 0x261c60e811d1096 0x40c4218823041e 0x7e635581f88207 0x214404786f50205) (w 0x2641344103847a 0x31e08180c6841f 0x119465c80af00e1 0xf54279854f0056))) (q (q (w 0x2122038cc1d018e 0x31c057c3490b4e 0x212c2908071102a 0x3e40534103983a) (w 0xa842d388131092 0xf5403888150206 0x307442580c707b6 0x31c01540718a42)) (q (w 0x212c06380af0207 0x47415540af983a 0x23c0388851015e 0xd24077881480e3) (w 0x212c06382cd0206 0x1c6038881f183a 0x1c442480c70b4d 0x40c4c34071930e))))) (q (q (q (q (w 0x40e0388284815f 0x2bc2ad866310a1 0x261c03888430206 0x1ab42204071818e) (w 0x394379882304be 0x2be038808f018e 0x18fc34183ef0aa1 0x39c35686eb0dd2)) (q (w 0x1c2057c37b015e 0x9242a841038466 0x208c5ae8233873a 0x39c07888cd0206) (w 0x207a057c0af15c6 0x1e74387801b07c6 0x204c433885d01ce 0x180415086b901ca))) (q (q (w 0xf2c0f181e703d2 0x31c1ed83d51012 0x17e200dc0af00e2 0x6c425863f07ae) (w 0x2bc0ed83db0d5a 0x3a200dc0710212 0x31c04780af8de6 0x6c42480e980e2)) (q (w 0x1ab422088148037 0x40c030843e8207 0x23c00d86f31046 0x343200dc071018e) (w 0x309c050821103c2 0x314c63b88e3032e 0x1dac03085a907c6 0x1f7442e8a3110ce)))) (q (q (q (w 0xf2c0ea86b910ca 0x10fc00d808f1012 0x31c222831b1092 0x329c40a40a180e2) (w 0xf9c00d81750142 0x215a050c08f00e2 0x61441188cd1b3a 0x15ec009818702ee)) (q (w 0x6c050881f0a7a 0x23c03882690027 0x23c10780708037 0x212a050c01b1086) (w 0x40e03885fb03f2 0x14b42818c6104fd 0x10444fa80f91956 0x213a084c5bf14c2))) (q (q (w 0x9fc0b885031aea 0x27d43e4841114c2 0x179422484b102e3 0x10441f0846d0212) (w 0x298442e89eb0796 0x212c2df88650fba 0x40c35c885b03f2 0x1c400d8843011e)) (q (w 0x102c05282688213 0x2054050881f07aa 0x137c038808f0212 0x40c35c81f91096) (w 0x296038801b1086 0x23c05280af1091 0x23e4098071018e 0x49c052c37f05d5))))))) (q (q (q (q (q (q (w 0x212a057c0f903c6 0x3a44248349136e 0x23c00382a1102a 0x6c42180a1103e) (w 0x6e1ea83db018e 0x274435c812b0f89 0x25340ed80fc811f 0x286103821b00a6)) (q (w 0x28405781bb1131 0x1f2c5d980170366 0x542b185e30e1a 0x6042ce80e5009e) (w 0x274407981e51312 0x21744f588670f3a 0x1ae442d8a6113ea 0x267400385e1196e))) (q (q (w 0x14a00ac52101aa 0xa9200bc1cf0392 0x18fc61e40a185ba 0x85415240e996ca) (w 0x1a14338821e8207 0x276c60e89d28213 0x73c11382408257 0x26e4208824e82ef)) (q (w 0x2c03841979336 0x329c14c8011001e 0x151435b84cb169a 0x18ac1ff85d880e3) (w 0x786103866083ab 0x2da0fcc4ed0c56 0x48201dc0bb0076 0x2de3048d7b128e)))) (q (q (q (w 0x486379830712b1 0x17da107cc651389 0x80210fc42b03ea 0x100c59142278e3e) (w 0x97e0d98052847b 0x14a2134c0071321 0xe213fc52b096a 0x20344f0403985c2)) (q (w 0x26fa137c29504de 0x9a2142c95905ca 0x9a64df87250c02 0xa560908c35138d) (w 0xa6622684550a61 0x143c5dd825d1816 0x16343568cf51a06 0xaac1fb825c8557))) (q (q (w 0x176414c866084bb 0x143c68a81c90c5a 0x256410386d71a06 0x9744e386f306ee) (w 0x264430187250d5a 0x72614a89bf0c02 0x9a44d08165087d 0x48600289c70242)) (q (w 0x256409081c90155 0x271c0e484c08243 0x26fa090c1210de6 0x4860908603052a) (w 0x10fa0e4c0df087d 0x250431d80f1077a 0x2354356839514e6 0x348212ec4c1178e))))) (q (q (q (q (w 0x1e742df82bd006a 0x1ae442d8a6110ce 0x21e467889bd04ba 0x1ab414286fb18b6) (w 0xebc09089730d92 0xbb201ac4c10daa 0xde4260825d99ea 0xd601a89410636)) (q (w 0xd62134c6ad18b5 0xa2468a4285999a 0xd641cd8ccc852b 0xa5406b88b50533) (w 0xd3c32b8052852b 0x3440278c730557 0x5d418e80e50706 0x81c0ed82730792))) (q (q (w 0xb5457e80db06f6 0x1e744e089731402 0x219c38b80d7116a 0x2352139c2bd0d72) (w 0x22d413980f102a2 0x1ab418389bf01ae 0x2fd43e68700856b 0x18f41e4884502ea)) (q (w 0x9dc162837b0e42 0xba4175863b096e 0x1d043ce89f9077a 0x9de0f186b910ce) (w 0x1ba41f886831079 0x39c07888d5073a 0xad435c843f04ee 0x1ab418389bf12e6)))) (q (q (q (w 0xb1664f8894856b 0xb861838ccd03f9 0xb961cb8ce9076d 0xb9446a80e71581) (w 0x22d46c38c9f112a 0x1ae4433874101ae 0xe5c18d821b05c2 0xb9608782e485c3)) (q (w 0xb94176c04d0661 0xc6c08781651342 0xa5415a894105c2 0x26c2f94165938e) (w 0x3cc46a838b1412 0x327c44a805b01ca 0xc6c1cb80d7116a 0x22d204dc6af0436))) (q (q (w 0x5f40c288d516a6 0xabc44a8aa1059e 0xf2415b82a70ed2 0xb120c2c39702ea) (w 0x35c07288b500b6 0x86c0c2809b01ce 0x29204dc3970636 0x78c1de80a58f3a)) (q (w 0x9cc35c843f10ce 0x26fc04d894101f2 0x15841ab409b860e 0x2c9445a80d70512) (w 0x1c4de80af040e 0x1e7453084111322 0x1ae4433885b09be 0xc4d08307137e)))))) (q (q (q (q (q (w 0x48a001c9c70136 0x26bc43b809b06d2 0x26bc00189410636 0x48401a89c702ca) (w 0xd8c24d80b08007 0xb6c364862f070e 0x340c04a824a806b 0x130445a8cf50b12)) (q (w 0x9744d080e3138e 0x2b3a04ac9c70982 0x25a434683290b1a 0x143c5dd826d079e) (w 0xdcc16d80351a06 0x33d43568c35012a 0x1bcc4e384c10d92 0x92a001c00312b2))) (q (q (w 0xd8c57980958c8e 0x9a467a86ad006a 0x2c62b885228137 0x4862c6809b04d2) (w 0x2bcc2c180e312a9 0x33d426988a90242 0x4862c6809b04d2 0x134c45485710db9)) (q (w 0x59607188a88247 0x160c01a818592aa 0x134c356812315e6 0xc6468a412399ea) (w 0x126c25381e103b2 0x9a4090862f02d2 0xef449e41698246 0x15c469a41d9934a)))) (q (q (q (w 0x445dd84010aea 0x33d400d812302d2 0x1ae467f83b48247 0xdec500871510b6) (w 0x1bdc07380091776 0x14a0b4c0050156 0x1b468a81c7838e 0x1e4c1da81e1840e)) (q (w 0x784188425d91da 0x156429941e18d6e 0xb42139c4350662 0x30cc0f0851d03c6) (w 0xdec0ae825d04e6 0x33d435686b71776 0x110c64c415d8242 0x7862df822b0452))) (q (q (w 0x48c090816902b9 0xc37b80050156 0x5a62d6893c82bb 0x5a2114c5830b12) (w 0x8a400585750ae2 0x2ac0918cf502ba 0x57600186f7000a 0x2c636483b70161)) (q (w 0x2c2c485830309 0x19820b4ccf50162 0x4dc1c6849b0ed2 0x16240b48bc704d2) (w 0x574058800b0c5e 0x48c0048cf50d92 0xc37b80050156 0x7dc68a83ce8013))))) (q (q (q (q (w 0xb6c1b880350016 0x1ab4567800906e6 0x2ac091812119ea 0x2600186f7000a) (w 0x2c058c63f1595 0x48c004863f0496 0x1bdc00280ab19ea 0x2c400740098006)) (q (w 0x2c667a863f0496 0x4dc24d8c830359 0x11fc31785891486 0x1ab43648da1178e) (w 0xaf407a412384d2 0x24f44d289a311a2 0x102c1cc861481eb 0x298417380e717aa))) (q (q (w 0x1ae4433885b0f3a 0x17ec30a4137857a 0xedc05885ad026e 0xdec125863b0d92) (w 0x2dc42ba8bbb0802 0xedc5e380b101ea 0x2eec200837b0d92 0x48c00785710aea)) (q (w 0x484004800d19ea 0xc37b80050156 0x7cc197896881eb 0x58c00781f71776) (w 0x1ab4318862f0dbe 0x134c0b2412399ea 0x33d414b413799ea 0x26c0918a3682bb)))) (q (q (q (w 0x5744aa813705b6 0x240588acf01ea 0x1bdc00280ab0242 0x180c13b40098006) (w 0x156c60d809b93b2 0xd944a680f1087e 0x1ab40f289890636 0x145c06a8d8711c2)) (q (w 0x92c593800e8163 0x163c37f80b081eb 0x1bc40048bb30a2e 0x6cc26c40b18006) (w 0x3ec423412180a6 0x12dc07a863d0372 0x2bf428d863b0eaa 0x38409081db011e))) (q (q (w 0x216c3ce89eb14c2 0x262435c886710ba 0x64034843b005a 0x23e4e885fb040e) (w 0x48447081db1819 0x2c943ce89eb182a 0x1ae445f886710ba 0x81c01685fb011e)) (q (w 0xaf44e880690876 0x87a034c21b129a 0x1a421f408f8c7e 0x1a6003808f13b2) (w 0x3f2024c04905d9 0xdec64f408f8b3a 0x23843ba8183113a 0x35c19d88bf182a)))))))) (q (q (q (q (q (q (w 0x219c38b879d14f6 0xcc2070c6010d72 0x6cc0298041007a 0xaa4055804901c2) (w 0x10fc10d86b9129a 0x1a44ce8601040e 0x1bc437b8bb3135a 0x4ec0238172807b)) (q (w 0x1b1408586d10662 0x23845ec839d1b0e 0x14a023c6ad001a 0x196466082610082) (w 0x18fc60d81f508e6 0x1bc4103803d13b2 0x1c1c6a2403d9766 0x2ba020c6ab0c7e))) (q (q (w 0x219c42d879d14c2 0x36c37e40499812 0x34405b8c2f1072 0x1234433876b00d3) (w 0x50c00784eb1142 0x253418d811b0376 0x2be01689890092 0x16c400f80db1685)) (q (w 0x7e208873508ae 0x219424687410fba 0x46c5c9800f10ce 0x2de50486030636) (w 0x2dc4a683f10d71 0x2744003899d0822 0x11c50481b9015e 0x26245d986f711c2)))) (q (q (q (w 0xf430186f1135a 0x2be68281b8808f 0x1f2c1f9840b0661 0x36c07387dd0e1a) (w 0x2e4c0728865017a 0x1844d6802d1312 0xc6c0a9894c816f 0x180c0c08061016e)) (q (w 0x1c4ce80af133a 0x1044ec89ad13a2 0x1dac2498068816f 0x13ac0dd88671142) (w 0x2624290855b0286 0x52016c5c7005a 0x2dc01681b9015e 0xf402089d9008e))) (q (q (w 0x2ecc37886f70162 0x1592016c0030012 0x9241cb839d172e 0x183435c88670e82) (w 0x11dc0b8403d8876 0x21944f587dd0c36 0x1ae42df885d10b6 0x184306898913a2)) (q (w 0x1f7400f831a8083 0x2e4c43388650e82 0x20fc24680410b8e 0x2f043578a090d8a) (w 0xd24682894d11c2 0x2624306803d13b2 0x245d986f70372 0x30c200fc0030de2))))) (q (q (q (q (w 0x50c246803d81a2 0x282408d831b107e 0x1246a988e1129a 0x1ae442d8a61002a) (w 0x267400389d10c12 0x1f844a64015935a 0x239c2e5849109ee 0x1d0400a89d90c7e)) (q (w 0x274430486b910ce 0x6e400f899d000e 0x244d68bb30dee 0x20fa00ac0030de2) (w 0x7e31f88e70496 0x124c3b5866d0079 0x13ac0a188a110ce 0x1824290855b0376))) (q (q (w 0x11e400f89d913a2 0x7e4d6899d000e 0x39c01ec23311c1 0x10ec4ef82d504ae) (w 0x9c439d824503c6 0x2984030876b188e 0x219c3ce860d10b6 0x11e0a787188083)) (q (w 0x58c34282890141 0x10402388e117b2 0x1d043b5873b0366 0x1ab44ec843b10ce) (w 0x1542020c9d909d6 0x11e1cb856501ce 0x11c0a7810d0079 0x253427588670e82)))) (q (q (q (w 0x10621d89d90082 0x392023c1db0b3d 0x1f3c47040498302 0x1834030804880d3) (w 0x2534034804981e2 0x26b400f80410922 0x245d986f1002a 0x11aa00ac02d0006)) (q (w 0x58c36286830776 0x3c44708bd9007a 0x180c0f188bb01ce 0x1ab431d863f13b2) (w 0x7e28b80d50dd6 0x156c1ab8d250135 0x124078899d01be 0x7c1ce839b11c2))) (q (q (w 0x35435681e51312 0x12a44a6401f8a2e 0x2ecc3788015003e 0x5601680030012) (w 0x7e65b800708b1 0x2ac3568c330079 0x1bc407380f901e2 0x1d7c008403d9766)) (q (w 0x25d465b87270ae6 0x1964593862d04ca 0x80400b8cb68083 0x47c02780410c7e) (w 0x35c5aa873f117e 0xf0450088e10f36 0xdec292839d0736 0x86c4a682bd040e)))))) (q (q (q (q (w 0x1c26c89d0802f 0x22740d9805d133a 0x27ac1ac8c9f00a6 0x217445f804f03d2) (w 0x1ae406b80e51176 0x18fc4ec8201003e 0x2534103863b0c8e 0xaa435c401f8436)) (q (w 0x5c00f86ea8083 0xd643238b26802f 0x28242b9886b107e 0x136c0c088bf11c2) (w 0x253401e80170312 0x7244d682070436 0x245d9802d002a 0x5421f80030de2))) (q (q (w 0xe00180091766 0x25f2004c1f11459 0x2984433879d03c6 0x44009401590b6) (w 0x15f42b6800b001e 0x2ac001801399ea 0x73c3304017800a 0x63452c401f8c5a)) (q (w 0x20fc44e850f00ba 0x138426684ed09f2 0xf61698102805b 0x12637980170dfd) (w 0x13c44e822500a5 0x2bd4371877503b6 0x7cc0b1894d11c2 0x1bcc00b81cb003e)))) (q (q (q (w 0x1054673826e80d3 0x1e740f183f1188e 0x18435c88670ed6 0xa941af88be8137) (w 0xb24169823701b2 0x1a404d894d03e6 0x1bcc4ef898905fe 0x219c3a0879d002e)) (q (w 0x21640e040698d72 0x7845d78d5d0896 0x1c4406e8b6104a2 0x26244e886ed145e) (w 0x26e4f58a31133a 0x12404d802d00d1 0x216c4328a610fba 0x267422c86b910ba))) (w 0xc3798d8b13b2 0x16c0170d5a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,716158662750642228),(1,1835129),(2,2072663),(3,15369674953),(4,1108012517094187048),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,16980386007),(10,113945317250806006073974825),(11,2072697),(12,13893181616),(13,9798992004),(14,13892944031),(15,125908041441320),(16,139103321989175),(17,100609676443681),(18,139104932773974),(19,6936718953624775114885),(20,13960061039),(21,16710533160),(22,8486470664387933708353),(23,99136381775375726545264647),(24,8707709976289488240677),(25,12483698833),(26,139104731373620),(27,7896107239004271452201),(28,3813849396698078768660245977389816738876809220),(29,7674638256168252833927),(30,73752924429534738586509364),(31,9150598488138068394000),(32,4464580496829645922359),(33,113262516691087),(34,123155906043937),(35,50476379540005569981317142),(37,123154966519841),(41,792724804889280552),(44,1787969188669833225),(47,2109551357672841624852033526038545),(49,16979255381),(50,79723788034088),(54,110510113595432),(55,110510650499112),(56,136904298913952),(57,1116979577060073505),(58,1035948325315731656),(59,16980295766),(60,1116978477548445729),(62,8412688192242478899252),(65,1121515618522071112),(66,16510787822),(67,130855843913911),(68,569512871704852527901645709457),(69,1013427026360975413),(70,7637744768021773295756),(71,15237447501880391680031),(74,14698602671),(75,12819202207),(76,123703179010133),(79,9335174020763913715912),(80,959370086669647924),(81,136904298913992),(82,1950119665238065174),(83,3800484190580992712726),(85,14362288214),(86,9187586551327100764232),(89,12013690932),(95,1491011),(96,1130533264211607716),(97,767554863178799545422083964932),(98,138554371768461),(99,80273342496821),(100,373829008393240583),(101,127008962437172),(102,968361341596360756),(106,138552828133500),(114,544992731664138248),(116,16510673094),(117,9335079445721493610551),(119,136905573966025),(123,12101609091893742321705),(127,31435871780660140451487751),(128,139103590383803),(130,1108004270018650259),(132,1130498624762978356),(137,16980582614),(138,16711688244),(139,1040457422635442381),(140,14905446623357811671084),(141,14698340511),(142,16711688264),(146,1932097572764778528),(147,13208364209366676987945),(148,126454307012693),(149,8053940326),(150,5903674262249337397300),(153,139104865665144),(154,1116993320955412532),(156,3800484172986658922518),(158,959370085729984564),(160,869298092913451057),(162,981902929958609095),(163,117659959279639),(164,1121514519011115208),(165,262470492369558262365773406226),(166,905329638645047431),(168,135252883529885),(171,16711852233),(172,3837386685926659776550),(173,1121531562515243209),(175,75264044950195159594098772),(177,14429814943),(181,9039773895311985205405),(182,116560446799925),(183,9335174023511216177204),(184,68623849709004500470598734502997540868),(187,12483698728),(188,1130534363857297580),(189,11437373171306787676191),(193,1396149973036736543),(197,13960339632),(201,6004316231099598000573751083728900),(203,846825948168123464490605592607),(204,7674624745370176069774),(213,114362968047789),(215,105565330513961),(216,126457260597391),(218,11363757328498919055401),(220,14362001472),(223,7010555477762455625873),(225,51177306242105847302383458256748167174),(226,1071982619355644077),(227,6494033127949890265128),(229,125905154768936),(230,13134550210374361554989),(231,11879686184),(232,125905692565556),(233,12281348136),(234,125908377247908),(235,1026915284114505769),(236,4665479150427130598729029437956118),(242,8322211925),(245,11474370266437979136041),(246,767611684168060962188527058950),(247,1040455773166428295),(249,1499308),(251,76473634987712128990503090),(252,1031448023484866600),(253,860287595594170409),(254,1035923583015108649),(255,1035927981061619753),(257,54500599432166288004794450710660235282),(258,127008694149313),(259,12953460776),(260,14610298719827592028177),(261,15504023750),(262,93997819861729392307134505),(263,1008925078081962080),(265,16711606312),(266,103915459944500),(267,116561654906933),(268,11879637032),(269,12953509928),(270,125907236134964),(272,139101174472756),(273,136352328237097),(274,11879456808),(275,609136020532996765651261833383),(278,1071980420802355398),(279,136351656091689),(280,7896161326732369723446),(282,6287809439765410196378456122703894),(285,15237573608719084118071),(286,9003042551046614982789),(287,62870046294222966287826996),(288,12483674284),(291,116556286443604),(292,1892542),(293,15973703895),(294,9003042535650968838196),(295,1540282755446259743),(297,936859236699774985),(298,623995532539951399431013286044),(301,13893116065),(303,792724803009445925),(309,1387177408666705956),(310,16980041780),(316,1117002668415320073),(317,8301989706253074374761),(318,4464580496829645897783),(319,1540278906820091926),(321,11363464595622852960301),(322,106115624312989),(323,9150598488138068787264),(324,106115557072948),(326,9187446902900583858229),(329,906280311418238056168472035369),(332,12953559197),(336,1031448572635545640),(337,136904567349449),(338,1098981675118133300),(340,13909313462568936349751),(341,6247417962993982535807871184379944),(342,125358553464885),(345,1040457422366900417),(348,15237402456538739040278),(351,9150616450848994435111),(352,2150190453584401461496005454520324),(355,32038895686787773401235486),(356,12282388532),(357,12550823988),(358,16712114228),(360,126458065109045),(364,125909249400884),(365,16980549684),(366,16443416628),(369,15503909071),(375,1008923972664475713),(378,67707225059972261620408361),(381,1013416031312355400),(383,16443547700),(388,136903694934166),(390,16711688232),(391,118211594076231),(393,1098981124422737972),(395,127008090284233),(396,8707732500884695056524),(397,12953509940),(399,125354795368501),(400,130856313733270),(401,12101951378110745747497),(402,76171403447234030657413276),(403,869298093988085920),(406,8449626711987856973876),(408,118211795796118),(410,1433759),(412,8043753311868269723849),(414,3837386685926659776553),(417,981897982156128310),(420,463918595274367017),(421,139100906020916),(424,118761685926023),(425,136903559790678),(426,1576312652513779742),(427,106115557081140),(428,106115557081245),(430,139100905775156),(432,886430358055186871638842195991),(433,139100905914420),(434,106115556941876),(435,130855844028592),(438,109961632350261),(439,1116998818513469492),(440,16979959860),(441,139102650622004),(442,1099004218328096973),(444,123159530176565),(447,909375),(452,4464580462741094055953),(456,1139527267782393909),(457,106115691372716),(464,15504023718),(465,71939609054679745840807944),(473,2398324448454615752712),(474,8486529200182671515712),(475,16778797239),(477,112713432309933),(478,36574064795469738422902806),(481,123709286883381),(483,1107989422853562420),(486,5679322303327560766694287133089800),(487,1139516270854783028),(488,32039670540121858879045636),(489,136903627808918),(496,107599010100150317097787465),(501,11953868506667541897220),(502,136904298897591),(504,13909313462567795351593),(508,64080447601123426092638249),(509,609136020532996765652872659078),(515,968391031362986036),(525,123709488275657),(526,807160482324201356930176049158),(527,9150598488138068492316),(528,4564074535794125089257942715654185),(529,136353669906485),(530,68010121097625910757654649),(535,9076766473647597731975),(536,571993588077150698958384193668),(537,963883583378350214),(538,1035941177416278150),(539,1035945575462789254),(543,12952436776),(545,886464203882927368394676707396),(555,12101528030948740333609),(556,9298194951023394496617),(558,7674633752569565028488),(563,8486515701484524347494),(566,12101532542244949114885),(568,797224555756265524),(569,1135034114992636076),(570,123708548448431),(572,118211795869897),(576,3467936037169352932579636176921313463501062175),(579,138553767764175),(584,15503728823),(587,18858582120),(588,125907840139428),(592,1139547059529613432),(593,116561655931021),(599,2535556246633138598867306583080968),(600,13208337187768711651407),(604,864796144030818462),(605,1121512867729408064),(606,9298190405637694103591),(609,7637744768020833730696),(615,31133566412661804285370376),(627,1035947774888738918),(629,206716307038249),(639,138555176222816),(640,1116958684795822145),(643,127008090284239),(650,783720903834050612),(653,13208413748962578186278),(655,138003206545604),(657,116561117970485),(658,12953575596),(659,108211478896886720404004943),(663,1035947224730230935),(667,557138004968402315688916795444),(668,972895730502197383),(685,1026874047126208553),(686,1035942826683719814),(689,1540287703718486023),(692,515042602433362833698198765704),(709,10330568534581466963999),(710,16980418748),(714,9187491969135172362324),(716,31133566403654604560826376),(723,16711606324),(725,31435023117832310411673608),(738,137455665160351),(740,136902620020800),(746,1117015861279785025),(747,139103657705574),(751,1949907),(754,8376892688969767052955846305038345),(756,31435207625812043975131144),(759,85770229178396),(760,983009019209995691255138590738),(761,869298094659068061),(762,15503556767),(775,105015844151461),(777,123155772080213),(779,10367534088020646502422),(780,1261055726500159496),(782,16778715295),(787,16980418612),(795,127006478434344),(796,1135037413527748780),(798,201218077605934),(801,13208945173718607781929),(806,138555177050236),(809,15503843518),(810,130855776682129),(813,1013423178741620800),(818,1031427680707575860),(825,767554864027381304057630367766),(827,117658347823127),(837,1013427027972718656),(843,3800452665380647993351),(847,127008962355252),(850,188022327394323),(857,1892571),(861,3800484190580992712745),(866,16510574782),(869,13134568225872583925796),(870,28412966823211121684848671),(873,7896071240446439505981),(885,1949886),(897,1787965337157812228),(898,1022614039389716536647129546774),(901,1823994134176776196),(902,1842008532686258180),(903,123709488275606),(904,15385071003414905397316),(905,19647332212721736380235784),(906,3383607),(907,3547445),(909,30226134187202777844858884),(910,135251608567967),(913,75263565325831590744875039),(915,58337054090518173519593612),(916,116558836178974),(917,3481873),(918,1121512861085466664),(920,1135012121739755550),(921,905332389907144840),(925,10920936402533539455012),(927,3514649),(928,3547417),(930,8377397775155182643885397886017577),(931,604183655986736918782690312392),(935,32521845915531629119176253086813916266607652749348),(936,3252517),(937,136903559659584),(940,137455463751831),(946,31433842382079912250097672),(947,3481897),(948,12953534641),(949,3547433),(950,1769972931565568044),(952,1783483730447679532),(958,3948067158065498464297),(962,15503851696),(966,3416373),(969,1035953272043544681),(970,15503728817),(974,3547447),(977,7121262956101197553687),(978,15973408927),(991,3547457),(999,15503728799),(1000,3252551),(1003,127008962699471),(1004,3449161),(1005,3481929),(1006,3514697),(1014,1071980420265459854),(1020,255046176679795866753950859272),(1030,14905446628856175190060),(1031,118211795820679),(1032,224855832674310),(1037,15973490847),(1038,3514721),(1043,3514711),(1044,1135034114992898252),(1047,31435023117833409923301384),(1049,3481959),(1055,1135026966690889852),(1071,16779108542),(1077,106115489849489),(1078,15237433991081509568534),(1081,1117012568181407864),(1082,32644834507279760959545349),(1088,32644797613767974040477737),(1093,1135043453593067585),(1094,136905708183753),(1110,1117016416941883512),(1117,36574064795469738422878230),(1120,1121512868400496694),(1125,15503646879),(1133,16510730467),(1134,725166955476254736),(1137,12101519022650443767849),(1138,8486511133003174191143),(1142,1035953266741813289),(1143,13134545706772720951337),(1144,222655534047238),(1146,9298172442926835679356),(1147,9224480048821309071494),(1149,1265563178176782358),(1155,130857253478605),(1188,139104932782281),(1206,7379517371482253041727),(1219,1116972980930379896),(1236,1108009217821417670),(1249,186922815889476),(1254,11363649245956354228265),(1266,1540282755446382614),(1267,16980041887),(1268,1031444175731146949),(1269,3416421),(1270,3468379737510031573000),(1271,436896997308620808),(1272,1540284404713701407),(1274,3383639),(1275,257517825333530544712203034632),(1282,118761685926038),(1284,13893116063),(1295,10330613578273650974737),(1297,16980582616),(1298,136905708282069),(1301,135255903920318),(1304,3416405),(1309,2150190453584585897409895756611588),(1315,9113547359708362563741),(1317,1117016416471720056),(1320,968384434159108228),(1322,12819341489),(1323,9150598489234090467448),(1325,9298276031216628244600),(1327,137453383458975),(1328,3383655),(1331,1135037963283595461),(1332,9076897086833690034323),(1338,1116971880478416927),(1339,138004682899630),(1340,12618009843415648755743),(1341,1387141674270367780),(1346,139103321096245),(1347,1035951067986968641),(1348,3210116313280856645670),(1349,8412616123095850721344),(1350,864791192402665526),(1352,1121522216464916676),(1353,1071976571437711533),(1354,13208364209366677250121),(1355,16711868629),(1356,15973613741),(1357,28412966809700322802835487),(1358,139103321989303),(1359,954868682508214356),(1362,3468379737511575330854),(1366,1531279404348096585),(1372,1261061224729329681),(1373,74357940935341591244529842),(1376,1261030437732663313),(1378,136349911810133),(1383,15436906723),(1388,71333560125763489279221905),(1390,16510189727),(1391,11437445230550092947487),(1392,105563586043937),(1393,2287643984012358369288),(1401,981897982156210240),(1402,1396151622304055327),(1408,14698422455),(1409,1261048030589878294),(1412,62870636653085369849487502),(1415,1135017063770292289),(1419,4464580474287509782550),(1420,1108009217821417622),(1422,135255903658143),(1427,15973589168),(1428,8412688191693260398790),(1430,10920940906132697063462),(1431,124825649627337670324174870),(1432,100066027806774),(1433,9335174023512558469308),(1435,972895730301067411),(1436,9150553435095270719608),(1437,109960826789897),(1446,123709555335328),(1447,9076870067985173766183),(1451,1035937873579024425),(1453,136353670201464),(1455,1035945576267300947),(1457,1071983718196297894),(1458,2048231),(1465,139102516789276),(1471,13208332683068834390054),(1472,8781587041620981964945),(1473,131402243891334),(1474,1099004218328064201),(1475,1116958685131235367),(1476,127008761372879),(1477,9297978754048064987190),(1478,16510337196),(1479,9298194926832661831741),(1485,8302007721202883371144),(1490,89770712068139015456874534),(1493,125907840344228),(1496,7563957791726800871560),(1498,1026943868732211265),(1499,170428463505427),(1502,1139547058992291960),(1503,12618036865013211799574),(1511,16711983320),(1512,108202698242201285109932073),(1513,972895731106570441),(1515,462801633311871894194208710472142482882564),(1517,1396163716931960851),(1518,1040457422366949576),(1519,1013416031648350367),(1521,1121520015763562653),(1524,1396149973036711967),(1525,13208945174268498165830),(1526,62871780364728738858016904),(1527,972895730502393991),(1528,1855597951952076832),(1530,153933775552517),(1531,1135023660840157249),(1532,1117009819401953400),(1534,9150553421901131186296),(1537,468430991934283783),(1539,1261055727171272711),(1541,13960208573),(1543,7046903955029422686216),(1544,105563585945664),(1545,1117012568382709880),(1546,869298093987979421),(1547,7563957791725995540620),(1548,423386198627844103),(1549,15504023687),(1550,2040039),(1551,1013428677374107793),(1554,74356907868128917591408786),(1557,136905574064329),(1560,3099395317541934088198),(1568,135255904018630),(1570,137455463686303),(1577,15385147564608570695757),(1580,16712106200),(1583,117658213859413),(1585,107599010100150317097787460),(1587,1396151622304153631),(1593,421967749342159459622661963987299036446724),(1594,215511728767022),(1596,1261048032200409105),(1597,1076486768202145926),(1599,1139547607807819828),(1603,1013423178742210624),(1606,1261055728781877256),(1608,3800358072196891148295),(1609,9187455929888497270838),(1615,869299194304897169),(1617,129757473218736),(1618,123709555286176),(1619,123709488177312),(1628,72241804197143180798927044),(1629,31133566426180850846867494),(1633,138003206561927),(1639,11363649245956488470569),(1640,968374537145335967),(1646,136905574064343),(1651,222656809418758),(1652,1130507972356915350),(1653,1695934),(1654,1134986279256662025),(1655,1860038328989499447),(1658,16980304079),(1659,8523409190731657060485),(1661,136905574064341),(1662,12027736547755672788998),(1664,16980582638),(1666,3800466176181677662239),(1670,102762605759835960655773702),(1672,136905573982409),(1674,14429986988),(1675,127008694149296),(1676,1022632168259496368033604354070),(1680,216058464477190),(1681,1261061226876813329),(1683,11474370266987869519910),(1684,31433842382078812738469896),(1687,118761685704851),(1690,14228357173),(1691,1556591),(1692,119687567288493311217205314),(1693,16980582607),(1694,1396163717401862197),(1695,89464348029149190027550728),(1696,16711950549),(1701,69521536635568977767620768),(1704,31434469602905265436540945),(1708,1860038328989442086),(1709,124825391327875843876003871),(1712,1040450275608510671),(1717,6936696433976968110220),(1718,13208337187768711503919),(1721,9150454358652784410640),(1723,136349911810101),(1726,4464575984431777882153),(1729,136904298913975),(1730,138553499181212),(1731,118210453299357),(1733,116556353404993),(1739,1261038134314115080),(1741,136904567431383),(1743,99135754595077822269685767)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755667 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x126356835107f5 0x302c5f482bb0549 0x2e3449a88c906f6 0x72c00f81f302c6) (w 0x7ca034c2ff0d5a 0x1b943428223007a 0x1ab435b8c870c8a 0x304400180df05fe)) (q (w 0x219c3ce80df00d2 0x146a01ec6010d72 0x110c686802f082a 0x2a2c4ad85bf18a6) (w 0x28c44a9860112be 0x1d46438592805f 0xf42da84e109da 0x219453087dd005e))) (q (q (w 0x180435c885d10b6 0x25544a9896512ba 0xb600b8003005a 0x34bc10e83fd0035) (w 0x1914116402f97de 0x15fc2b7883f028a 0x26e06c88be807b 0xb43798d8b007a)) (q (w 0x7ca01ec003002e 0x1a42108935005e 0x150c35c88670f3a 0x196a017c00309e6) (w 0x255400b8003090e 0x302c152402f805e 0x7cc0b18b8d0a6e 0x72c00f82ff1756)))) (q (q (q (w 0x37c0178603076a 0x13cc01e895512ba 0xb600186ad005a 0xb406a86f3050d) (w 0xb600b80030d6e 0x12fc0d480330cbd 0x2d343878ceb02c2 0x131437286d10af6)) (q (w 0x14f428480491352 0xc356802d0836 0xf63378084805f 0x133427c8ced0891) (w 0x123c1e685ee80d3 0x18407b84570af6 0x25340f98069003e 0x219415487410fba))) (q (q (w 0x145c00186b910ce 0xbc0558411005a 0x171c00b86f313b2 0xbc02080aa80d3) (w 0x21600b86f313b2 0x323431d87a511c1 0x1d0453085e5152a 0x1ae42df886710b6)) (q (w 0xbc055806913a2 0x2144a689d91312 0x267422c86f3002e 0x24d2034c0170de6) (w 0x1992042c6010082 0x183c12c868501ae 0x191445481c50dca 0x1a2c2bd84e119d6))))) (q (q (q (q (w 0x8e4357802d0006 0x254c4ae808503e6 0x2be034802f0156 0x11b4224852702e1) (w 0x29842f287dd07c2 0x216c43289eb13ea 0x16fc300841110ba 0x253c057895b0d72)) (q (w 0x259404282df0c02 0x2ac034895312ba 0x20fa017c017005e 0x15dc379856b090e) (w 0x5c017802d000e 0x121c34540698006 0xbc016800700d2 0x20fa016c003002e))) (q (q (w 0x26a017c7d7120e 0xc37989ad0afe 0x59c1d64069802e 0x1fb429d828105ee) (w 0x1a441f842d0bf2 0x177c37586810da2 0xc35980d516ca 0x5c01686ab0c7e)) (q (w 0xa0453b40698de6 0xe840178433097e 0x2d943598c1b0416 0x23d2017c63f0dd6) (w 0xb437980690d66 0x141a034c0170006 0x232c11140858a7a 0xbc24380688137)))) (q (q (q (w 0x5c001802d0de6 0x2a640bc86e4802f 0x5c017c4f31a2e 0xb4355863f0006) (w 0x295430782a4802f 0x1294454865d01c6 0x1acc57984ed190e 0x18fc01e86eb12aa)) (q (w 0x5c5b286d10d0a 0x3a201ec02d0006 0xc143803d085a 0x5c01686ab0d6e) (w 0x5c001868b007b 0x1e1454c817880d3 0x26c46440af8c7e 0x15ec45480610c32))) (q (q (w 0x2ac35c88670e82 0x18dc3068069010a 0x254c01686b70006 0x1aac017803d002e) (w 0x5e001802d0c7e 0xef41f880e7061d 0xbe0788672805b 0xf64ec83491299)) (q (w 0x26a437584c50091 0x31a034c5090a7a 0x2160058011001e 0x1ab437486cf0786) (w 0x8c204dc00319d6 0x26c05584670082 0x119a020c0030b52 0x104300827b1a2a)))))) (q (q (q (q (q (w 0x10610b80170006 0x219c3ce8be90e51 0xdec0b682bd0d72 0x104292827b073a) (w 0xb2020c003002e 0x18ec35686e90d06 0x26e1bd802d8dd6 0x106020843f002d)) (q (w 0x139c1a1802d09d5 0x1ab467586e90d9e 0x2de270818a8163 0x24f41a1856f1661) (w 0x2c429282af016e 0xc020801716ae 0x18ec0738320817b 0xfc400a82eb0816))) (q (q (w 0x56433879d03c6 0x274c4d2802f11b1 0x1ae4433879d002a 0xdec292839d0486) (w 0x2d5c00b80b1017a 0x2cc449e402f8082 0xc017857f0163 0x31e09489a4817b)) (q (w 0xb65ab86b9005a 0xb41bd8015018d 0xbc2bf80bd0d72 0xb6001804116ae) (w 0x2634208860104f9 0x2ac23382310132 0xb600185a9005a 0x26a403483c11a95)))) (q (q (q (w 0x5c00186ad0a7a 0x15ac042402f805a 0x15dc0018ceb0083 0x22a034c003005a) (w 0x1ae4433879d1a7a 0xbc055802d0006 0x1384020408586f6 0x2143c981f9003e)) (q (w 0x5c01680690a4a 0x10600b843f0006 0xd0a034c17b0e89 0xc016856b0aee) (w 0x3e469b83bc810b 0x22c2b584e68117 0x15dc0018ceb16ae 0xc0168ceb010a))) (q (q (w 0x22e01780ab0082 0x139a05ec1e3162d 0x18642b588b90afe 0x2f44ca88d900c2) (w 0x2dc04280f9092e 0xdec292839d055e 0x2ac0208b570116 0x5c001802d005e)) (q (w 0x3c005801a805b 0x3e270800b8022 0x1acc1038785164e 0x18cc32e40118c7e) (w 0x106005802f89da 0x2c3b484ed06cd 0x1acc42f86530da2 0x5c001802d0c7e))))) (q (q (q (q (w 0x16ec1718554810b 0xabc02084e10782 0x5c35b80850a4a 0xb431f80030d66) (w 0x2162bb800a8083 0x42045c6b30ca6 0x1adc001802d045e 0x1a140504011802e)) (q (w 0xa2432e8b6504c2 0xbc005801109c2 0x1040458525055e 0xc01686b30c7e) (w 0x6ac0f94011802e 0xe5c675800b09da 0xc00b80111602 0xb415781f2805b))) (q (q (w 0x2a008c0170022 0x15ac042402d8ad6 0x14f4020cb4d005f 0x22e2a48ca4810b) (w 0xc9c1dd856f0849 0x191c00c801706b2 0xc65384f30cbe 0x5c1038d350022)) (q (w 0x119c6be8230817b 0x22c05e820505f6 0xc2d48ca70156 0x2f6008843b002e) (w 0x5c05e81a51a69 0xfd401640bd8006 0x81c00c865f1972 0x106c2a484f3040a)))) (q (q (q (w 0x4400b8003017a 0x10ec17d822e805b 0xc35b802d0022 0xb600b843f002e) (w 0x180c275809b0029 0x329c0d280b1018e 0x10ec17d8543062e 0x5c01680030022)) (q (w 0x26e0528866802b 0x78c30184eb03b2 0x26407c8205134a 0xbec00a80ab0462) (w 0x10ec00185a9005a 0xe2200ac0170022 0x2ac2d488870f46 0x69c0ba802d0836))) (q (q (w 0x5c21d800305f6 0x22ea04cc011002a 0x2ac07c86b90136 0x22c04c81e30836) (w 0xb40018011002a 0x3e4072805b112e 0x106c05588ed0132 0x5c0d38175005a)) (q (w 0x54001808b000e 0x5c00182050022 0x31ec29840038022 0x1ba437586831986) (w 0x1b1400540118d5a 0x2a00bcceb002b 0x24e0cc802d8126 0x126404cc0b70015))))))) (q (q (q (q (q (q (w 0xe74008409b8396 0x15bc19c800a814b 0x2502055c5430afe 0x13b400540b18dea) (w 0x2d9434080af1712 0xb8c00540b78d66 0x2a05ec63f0496 0x31e67a80350496)) (q (w 0x2f2070c6ab1881 0x38e103863f164e 0x1acc1d082190135 0x3840bb8a9281cb) (w 0x18fc3558b1d0bea 0xe143b840e18d66 0x932061c0c30706 0x2aea074c2ff042a))) (q (q (w 0x4c400040f58596 0xba416182c68003 0x1cc44a640f785d6 0xe8460d81fa81f7) (w 0x40e15e81b481fb 0xd8a086c6ad002d 0x1ab42c680c70c8e 0x48e3168ca28243)) (q (w 0xac42b7857f0131 0x1acc483800a8133 0x42c21741298c7e 0x4c62b8800a8217) (w 0x10d40b9800d0275 0x8f2006c1b10a5e 0x1b3c3a341378d3a 0x2ec401680b88277)))) (q (q (q (w 0x1394005402d832a 0x894016cbb1005a 0xdd40054143832a 0x1f5c08b8872828b) (w 0x1a9c3ac8308822f 0x57610d894a82a7 0x18fc05e8795164d 0x8454e894a817b)) (q (w 0x37c2c389aa8043 0x15cc00541659aee 0x361c6bb41678b0a 0x1b603681c682d3) (w 0x5c61a0834f0ee1 0x135405481550b65 0x226c0c0899b04f2 0x5562c2800a8153))) (q (q (w 0x29ea0b9c47902cd 0xe1414e824502e2 0x1cac41081830152 0x1cf43a0878d0e2a) (w 0x226c69187390e6e 0x2a64cd80f113b6 0xcc20bcc285193d 0x1fc04487271ad6)) (q (w 0x6840bc852506d2 0x3484381877b0152 0x26ac0b9899b1922 0x261406f80db01a2) (w 0x60415e8207075e 0x5a446f80e313ae 0x5944f18d77138a 0x33d45de408982ba))))) (q (q (q (q (w 0x35dc054c6f513c6 0x2260448963138a 0x38e330862d1a29 0x1bac367864502a9) (w 0x2241178397076e 0x2a421189631aee 0x108c2bd8d77138a 0xac405a40899aee)) (q (w 0x29660e80a48153 0x148a0aac06f1735 0x23420b4ca97061a 0x5a404441738e46) (w 0x5e660e82d082d3 0x2220c1c0df1181 0x5143304185952e 0xabc31686810d9e))) (q (q (w 0x1a440b18a090b8a 0x5ce06f8172828b 0x516181816d028a 0x1a0c367800d0a75) (w 0x2942e2839d0472 0x30746c381631412 0x3607381730d4e 0x60c00681390559)) (q (w 0x5a40c2814502f2 0x1504291400d8112 0xbc41e940a5979e 0x1d40d7874719d6) (w 0x148c28485410d26 0x30740b4800d014a 0x1bd44ec400d8112 0x29606f8bf680eb)))) (q (q (q (w 0x29467a80df0721 0x36044800d152e 0x3454b80a306f1 0x73c036400d8112) (w 0x41411381af051a 0x58c29c8c4502a6 0x10ec08e86a7183a 0x151c62c86750ce2)) (q (w 0x10ec08e85228147 0x294044800d152e 0x2240068a971292 0x8942b48154814b) (w 0x6bc02184b900de 0x360c50286e90352 0x1a9c05584f3194e 0x2f4c338843b023a))) (q (q (w 0x28c2a38c590cea 0x2a5c05283788087 0x36044800d0086 0x282406b8bf91179) (w 0x15ec6bb404392c6 0x10c2114089938a 0x28e50481668087 0x161c63982ab13c5)) (q (w 0x76c0f3804f01a2 0x5ec55289ef01b6 0x16744ed8985057a 0x26e4208804311be) (w 0x5744b18207001a 0x26ac4b180d7117a 0x1e7438b80df1a0a 0x16744eb8197100e)))))) (q (q (q (q (q (w 0x266c4dc804311be 0x4943cd40a5801a 0x1334690875b03da 0x252c15e8c190f0a) (w 0x16740c080f3130a 0x17844cd804311be 0x258c103800d1372 0x4964b1821b014a)) (q (w 0x273a034c71500d1 0x18fc1cb8b63008e 0x1e34034894b0566 0x27bc39c87370816) (w 0x278c09280611606 0x276c4cd80a5000a 0x237c0c080f312c6 0x11e00689b90086))) (q (q (w 0x26ac45e801902cd 0x81c02380df01ae 0x1884618401992c6 0x27d447786cb0ac6) (w 0x6ec39c873713d6 0x19741458358814b 0x3141c982b7193e 0x68405d80b900fe)) (q (w 0x13c44d84f7056e 0x278c052811f1582 0x34406b88bd0b0e 0x1c4e781391296) (w 0x258c4eb80df1356 0x237c2ce818101e6 0x10ec00689b90086 0x62021c019008e)))) (q (q (q (w 0x258c0218491045e 0x26aa00cc4230112 0x222a021c0df0af6 0x5a00cc01902ca) (w 0x11e35783a90afe 0x22b2044c3230181 0x10c4e240b9890e 0x271200ccd770032)) (q (w 0x291c0a840438af6 0x167446f839d0be6 0x2c2401d809c8177 0x844b1403b80fe) (w 0x3e44a2402193c6 0x944dd4125983a 0x25741818944804b 0x2f3c4d14139983a))) (q (q (w 0xc344ab41458a9e 0xbba0a8c019001a 0x940a886a3144a 0x54600c800d133e) (w 0x54e00c800d0ea5 0x3400c80250dea 0x59616f81ae82bb 0xebc0b283ed127d)) (q (w 0x267c0ae89af02a6 0x5460a8800d0032 0x1a042c9849f1521 0x54e30e811b008e) (w 0x27620a8c0df02a1 0x6460e800d0bae 0x34089894c82bb 0x44c4b241658032))))) (q (q (q (q (w 0x641868019001a 0x5ce186801882d3 0x5e600c800d0225 0x187c35f886f0db5) (w 0xdec32c86e50572 0x12340058ceb0c8a 0x22220bdc6a31a72 0x60e027805d0286)) (q (w 0xcd40bd81cf0e39 0x104464889ed0e06 0x3e415e80190d46 0x5ee06880db02a2) (w 0x10dc32284e51701 0x50c2c280650016 0x3074006818f1112 0x8d2032c5730032))) (q (q (w 0x5ec39b834f0e2a 0x15cc0c18065023e 0xaf44af843b029e 0x257406b88a901f2) (w 0x1960a88019183a 0x5c453d822504bd 0x76c0f387171112 0x201c027805d00b2)) (q (w 0x16744f889ef154a 0x104406880651192 0x25644ae895f126a 0x84c39680bf02e6) (w 0x5a400c8151183a 0x254c0ab895480b3 0x16600c8059023a 0x1640b98d4112a9)))) (q (q (q (w 0x227202cc0df0032 0x196027805d0286 0x1c7417482430071 0xcd438a89f50572) (w 0x15cc032811f0e6e 0xe64ef841101f2 0xe4470859d1535 0x5e427f88bf0322)) (q (w 0x35c20882bd01b6 0x1640a8801902ba 0x19604f89ac8073 0x10ec03286a30071) (w 0x316201cc019001a 0x20e00c86930106 0xe404181131359 0x16201cc019001a))) (q (q (w 0x79c14f40838dea 0xee463c81c316fe 0x1ed439b878b1066 0x203469e82b90f32) (w 0xaf4648841101f2 0xb5c12283b8813f 0x1e5c38a878d0f6a 0x2b7446a8c670702)) (q (w 0x1c2c3bd809f0486 0x36c15e8c911a42 0x19520a1c9c101a2 0x8942c2800b0c8a) (w 0x22d40a1804b0ae6 0x1a8c06b8083137e 0x6460e8151017e 0x2642025c059068e)))))))) (q (q (q (q (q (q (q (w 0x12c351888d0dea 0x2682025c0590032 0xe436a804b17ee 0x1914098403980b2) (w 0x592025c5831a02 0xe44a086f50072 0x350400c403980b2 0x1e2c14183b88107)) (q (w 0x2e320a1c2b90f6a 0x27c121814306f6 0x344690870b0ef6 0x3e415e8c9101b6) (w 0x27e20889a7068e 0x15bc32f86450015 0x22442bf84f9044a 0x22c4351809f031a))) (q (q (w 0x13fc04189a501ae 0x307405f8059150a 0x54401c85a90032 0x34089864c813f) (w 0x23da0a1c0390032 0xa3c2318053009a 0x32341dc81b3009e 0x1e3439f87b514f6)) (q (w 0xe043cb879b0e2a 0x2f8c33888d118ce 0x3469a86a318b2 0xd1c0a882bd183a) (w 0x13cc00c854f00b2 0x27c0a18083131a 0x1654458404d8072 0x26340268175030e)))) (q (q (q (w 0x6402c809f0106 0x20c49e404d8072 0x641098039009a 0x15ec45c403981be) (w 0x26fc06f80d7134a 0x14e2a58040809b 0x4740d7405982ea 0x27e1d781ae8107)) (q (w 0x6cc4e481d50015 0xdec6678a090d8a 0x34f411a88d904d6 0x1c5408180690e8a) (w 0xe439c87370f1a 0x494351895d13a6 0x30744a282bd02a2 0x20460b40698032))) (q (q (w 0x1b141ac800b0122 0x236460a8a09073a 0x225c0ba8181056e 0x22e40348a1f1606) (w 0x2694025803d01ae 0x1a8c4a2812501be 0xe400c8c1d12ba 0x59c453406982a2)) (q (w 0x34144638a0901ae 0x2060a880390692 0x24600589e91521 0xd2449a808102d9) (w 0x1a601c815100d2 0x13600c8c1d009a 0xd240b68d411281 0x54400c8069009a))))) (q (q (q (q (w 0x1bd401e404d8072 0xe404f804c80d3 0x13601c80190106 0x6402682df0271) (w 0x20e44689948103 0x27e02683030031 0x1343548a2512e5 0x29408f41038032)) (q (w 0x1c05640a581a2 0x4966758166815b 0x27c46488a90752 0x54401c8d05009a) (w 0x6402684bb01ae 0x35044ac40818102 0x13425d80810606 0x22344aa40818032))) (q (q (w 0x1aa4040811d12a6 0x20606f8019009a 0x35c45c858700e9 0x269400c8c1d0102) (w 0x2dca03ac019183a 0x49204fc8bf1a76 0xb7c04f858701f6 0x341406b8019009a)) (q (w 0xe404080750dea 0x3437a806502a2 0x16a421d80810032 0x34fc16089cc80cb) (w 0x26fa03ac76b0e2e 0x6460e89a51a82 0x1a04374409f80ca 0xea408d8ceb0122)))) (q (q (q (w 0x2463548d4111aa 0x26f446b8047063d 0x64032804d0122 0x199c13a85ea808f) (w 0x2cbc3ed8bbf0406 0x168406889f514c2 0x27b439b873d0b46 0x11c079817f0b16)) (q (w 0xe430280610102 0x11e0a8809f0822 0x340af89e702a5 0x268400c843b009a) (w 0x7ca048c065008e 0x1cdc2668b2f0052 0x3cc0bf858b105e 0x134023809111a2))) (q (q (w 0xe430280610102 0xa60a8809f0822 0x33a441b8beb0dcd 0x12bc06d80e700ea) (w 0x10443be85bf0c0a 0xd1c03087f903b6 0x14c0b388b4808f 0x160c27f804702ea)) (q (w 0xea408d8ceb0016 0x342e3815f0d52 0xa406b843b009a 0xe40408065013e) (w 0x227a023c01902a2 0x13fa03ac8d50af6 0x3cc0bf84af0096 0x35c0af804700ea)))))) (q (q (q (q (q (w 0x6400680290b8e 0x18421d8081009a 0x54404f803900ca 0xa4081896a8053) (w 0x1914043402980ca 0x37c014404799d6 0x307404189a48053 0x22bc2c38b0e8097)) (q (w 0x1aa4014888d01ae 0x19600c8081009a 0x1940bc86f501a9 0xdb2032c081001a) (w 0xa444689910af6 0x19400c804d0d52 0x1e344f5874e80eb 0x1ce42d185a10522))) (q (q (w 0x6ec64680a51a52 0x5fc07985bf0bfe 0x22440d185ba8107 0x234469a808300b6) (w 0x288c33880d50c3a 0x153c27981450d7a 0x1d44b5898d1342 0x544006804b00ca)) (q (w 0x6402686a90072 0xc06f80290102 0x6603b89ba801b 0x6a007c4ed001d) (w 0x160c098402983de 0x194c02380fc8073 0xba023cbdd09c2 0x2a017c007090e)))) (q (q (q (w 0x46c1d4857719d6 0x1365d5800a8097 0x22c11285850351 0x81468b84870016) (w 0x19600386b301c2 0x4a427080af16c9 0x15602a8d9e80eb 0x59a03bc1df16fd)) (q (w 0x20603f82b10986 0x27a4120800d01e9 0x1a7c3eb80090542 0x3417f86b10b86) (w 0x20e006843e8013 0x278a043c00d0055 0x482048c003152e 0x4cc048c091001a))) (q (q (w 0x275a04fc00313c6 0x21c04f40a58692 0x26742d3803c815f 0x27c0128c1d000e) (w 0xf600680af0122 0x2be006834b0201 0xf404f80910225 0xaec0d980a0807b)) (q (w 0xae45a782ea8123 0x11e02389d6813f 0xbac17381dd0231 0x34637a803c8143) (w 0x2714068843f12c5 0x4f206ac00d0006 0x26a44c3855d1816 0x2408686ad06a2))))) (q (q (q (q (w 0x142400381cb03aa 0x26e406a853d026e 0x2712004c00d0006 0x20c4b140d781a2) (w 0xdec67588ac81b7 0x197c32288ac81bf 0x31e444d822509f2 0x266c20882b90e6e)) (q (w 0x37c003800901f2 0x275a004c00301aa 0xc004807580ea 0x2600180db01aa) (w 0x2f6c352827f0839 0x2fc3e887030a0a 0x35a06ac0f905be 0x1cea06bc0030af6))) (q (q (w 0x1c543b382e90122 0x340f187370e7a 0x237c0788181023e 0x15ec4e280611b0e) (w 0x24600688bd06ca 0x258c04880bd13ad 0x22f44cd800901ae 0xcb2048c003000e)) (q (w 0x1b1400589e90d02 0xe745048a5f02c6 0x31d205ec00d0d5a 0x2f442f3876d081e) (w 0xba439d8669048a 0xe0c38a8a610ece 0x1d9439b873d070a 0x237c0788d9715c6)))) (q (q (q (w 0xf437a8963017a 0x2440c4806113b6 0x1c4cd860503c6 0x28aa048c0090006) (w 0x1ac408b863f01fa 0x2416f809113ae 0x88a048c0031372 0x1cec0d9813d078a)) (q (w 0xdec17587990ece 0x78c16f804119d6 0x39c5fe8111001a 0x178438783510092) (w 0x1c4cd800905be 0x271429e81370a12 0x10600189b90122 0x1044eb8d611159))) (q (q (w 0x142404889c50a7a 0x88a020c0031372 0x275c29082df0566 0x266c00480410692) (w 0x6a004c003000e 0x2c6409b8107021e 0x252a020c6b50a7a 0x34001800903a6)) (q (w 0x26e402085d48123 0xf400180091296 0x24001894b026a 0x1f6c0444041801a) (w 0x162c39b873d0e0a 0x226208860501e6 0xea406083ff002d 0x18b404488df0c3a))))))) (q (q (q (q (q (q (w 0x24435781f303a2 0x275c003899b0082 0xc004894b0196 0x3418d4041801a) (w 0x252c02081348113 0x2600680030012 0x1060048541179d 0x26ba048cbcf0011)) (q (w 0x24048854b01a2 0x1040dc40918082 0x4544ac40418122 0xac0044091801a) (w 0x1bd405640bd801a 0x2f4351803d0692 0x350454380090082 0x2b60048c1d007a))) (q (q (w 0x2c2065c7151a31 0x24056803d1a82 0xd2408a895c807b 0x307400385c9017a) (w 0xf4020800d0012 0x1c08a8934800f 0x1e0068009007a 0x3400385a70011)) (q (w 0x2600685a6800f 0x3416c868901d1 0x340ca823e807b 0x278c09089b88083) (w 0x258c056c6f503ca 0x3400389ab0106 0x1c05689aa817b 0x237a056c00d0006)))) (q (q (q (w 0x63c0c0889b10d6 0x35e1578d1481a3 0x1b3c02d8c0f0dd1 0x38c27b8c131136) (w 0x361c46f80f101ae 0xd9406882bf0d5a 0x327c44d40d7801a 0x1cdc01e8ab90a4a)) (q (w 0x26e407c80bb10da 0x341b282bf01ae 0xdec124801081af 0x361c46f80f115c6) (w 0x266c030836501a2 0xacc05240df801a 0x266c2ac80df1372 0x2b44b182bf01ae))) (q (q (w 0x252c00385a9017a 0x1c4d58ac50006 0x7400a40a58006 0xbfc5c282d9012e) (w 0x18b456c4015801a 0x58c23883c703a2 0x1c31389ac812f 0xa8c01240ad801a)) (q (w 0x2b605280ad03ca 0x2ccc057822102dd 0x2be0068007135a 0x2f600681211339) (w 0x58c06c803d117d 0x48425e83b311c2 0x64404380bd00c2 0x3405781e5004a))))) (q (q (q (q (w 0x2bc63f8964815f 0x2cc2057c00d022a 0x24f44a68b3306ba 0x29400380ad015e) (w 0x191437240ad801a 0x2f60038a9e815f 0x5428a86811889 0x1c6c2d94015801a)) (q (w 0x206406e80d31386 0x167404786970fea 0xf400a88c90302 0xa8c4ab8c110d46) (w 0x1bd44ae808703c6 0x47460e85c7017a 0x10ec08e8a8d0876 0x45205ec0ad014a))) (q (q (w 0xac05240d7801a 0x25c464402b801a 0x63c0c08ae11112 0x1d440614097801a) (w 0x1d9c39d8193048a 0x1cdc39e80dd0e2a 0x1840788b030eca 0x37e006860503c6)) (q (w 0x58c06c803d1151 0x1a9c04b80df1192 0x2574015834912ae 0x1bd42e4895512be) (w 0x35c0568c1d0b8e 0x2a3400380a5017a 0xae05280ad01ae 0x6a012c1e50049)))) (q (q (q (w 0x26aa033c06700d6 0x3410a406b8006 0x2960068288812f 0x2ca056c00d0549) (w 0x3416640b3801a 0x37e00682da817b 0xbfa071c00d05b9 0x3416440f3801a)) (q (w 0x3ee00682ca81eb 0xd5a07ec00d03a1 0x341b74101801a 0x33600680cc8207) (w 0xdca083c00d06e1 0x3403e410f801a 0x44600683c680fb 0x101a08ac00d0ab5))) (q (q (w 0x342384117801a 0x46e00683ce8233 0x9b2090c00d0a29 0x3416c4125801a) (w 0x4c6006869e8253 0xc4a096c00d0259 0x3410e4133801a 0x4de00681ca826b)) (q (w 0x74a011c00d0045 0x3401a4139801a 0x26e006809a806b 0x31a084c00d0211) (w 0x3407440c7801a 0x6006800081d3 0x2712006c00d01c9 0x236c09440e58006)))))) (q (q (q (q (q (w 0x1141d9413d82c6 0xa3c596414391aa 0x20dc04b876b04ce 0x16f406c85e7116a) (w 0x4d4094863b0946 0x58c09e80fd0c5a 0x264403086050286 0x256404381e31a22)) (q (w 0x268407986a701ae 0x271460e89bf000e 0x13204bc02b0006 0x5467586c501fa) (w 0x1a8c1bd838111aa 0xf743998894809b 0x50c28c8ac1009e 0x2f5c40b801506aa))) (q (q (w 0x34c40889e5007a 0x28c439f882701ba 0x1e6c20584170832 0x1341758a890f2e) (w 0x78c1a489910d46 0x171c06c88b5010e 0x30744df89c1017e 0xac4d084fd01f2)) (q (w 0x25c4d78091000e 0x560158003138a 0x5dc12080950135 0x4dc079803d0266) (w 0x1c00189ab158a 0xeca026c0151b36 0x13204ac8df00e6 0xebc00a8d9b0446)))) (q (q (q (w 0x4a61fc899e812f 0x902090c3350241 0x13cc00f817708ea 0x26ac06c841f0266) (w 0x4dc00380f3010e 0x8942b7809a803f 0x201c3a08c791136 0x3644eb841f177e)) (q (w 0x266c07c84fd001a 0x7c04389ab1372 0x33ac525400d800e 0x94c28c401f86f6) (w 0x28c401e8121012a 0x2a24175840b0f2e 0xafc06c841f003e 0x26ac4dc80f909fa))) (q (q (w 0x30ac279800d000e 0xd24023401f81e6 0x234a023c9b91336 0x48204ac6770e26) (w 0x267c62f803d807a 0xe0404a409b800e 0x1840f1809b11a6 0x25660e898f1366)) (q (w 0x1b9432f86d10065 0x2f5c246800b0c8a 0x28c406984f90ade 0x105c20c8b3b00ae) (w 0x2b7c5448ae30f2e 0xf4467896d02fe 0xd244cb80d9115e 0x1c2e381e30252))))) (q (q (q (q (w 0x1462019c0f9017e 0x1c5415c8bb70296 0x1ce439b85a11462 0x23642c583810d9a) (w 0x265406c88b9007a 0xcc0958b5f048e 0x307404a80f90d46 0xc006801f008e)) (q (w 0x3600a8007012e 0x2b7a00fc00301b5 0x1b941bd863b1a4e 0x30430285bd0dd2) (w 0x128c4cd88df0bba 0xc644eb812317be 0x4c4157862d014a 0x1ab415f8d1501fa))) (q (q (w 0x366c026800312c6 0x3400a800701e6 0x26e41a4899a8067 0x257460e8286809b) (w 0x25606c841e80af 0x1a8c1a4815b0b91 0x6e40038287010e 0x26e1578122812f)) (q (w 0x33ac4d58a4b1589 0x4744cd809b0a4a 0xc04b80830692 0xcc00681b9002a) (w 0x47403a4097800e 0x35c02340758876 0x25c02b80750106 0x1c00680330006)))) (q (q (q (w 0x185c2c5400d802a 0x5649f88c7028e 0x13f400a803d1661 0x35c49f8c93126a) (w 0x366c0438bcf128a 0x2504001894b183a 0xac003800d127a 0x5627f89e2801b)) (q (w 0x26aa015c3610195 0xaa019c95501ae 0xd4c4dc402b94c2 0xc00489aa807b) (w 0x1e0068007008f 0x3407a80e91589 0xc006800703e6 0x1c004800c800f))) (q (q (w 0x360448962800f 0x15e084810b0035 0x52203ac1cd053d 0x1c08a40839b0a) (w 0x102c10682ea812f 0x78c29a853101ce 0x9e01381d68137 0x133a052c003139d)) (q (w 0x1f461240c1974a 0xa203ec0070a12 0x109c2188b370d0e 0xa6279854319ee) (w 0x224414d80c11659 0x1c40f18061033a 0x26ac123898d0a8a 0x28c46298d0c80e3))))))))) (q (q (q (q (q (q (q (w 0x12b455680c90183 0x1cf451887db088e 0x18408f85ab0e72 0x9c05640c987c6) (w 0xabc07d812f000e 0x67c0b583c90ed2 0x23ec08f40278532 0x32c0288ce68197)) (q (w 0xd2406b895c80a3 0x1c05240cb983a 0x2c08d81f6814b 0x1ab406f8cf5006a) (w 0x178456783af006b 0x41c00e803881b7 0x26e406d89e2803b 0x26e44f1810f000e))) (q (q (w 0x43c01a40398006 0x278c0028038806b 0x36e37a80398006 0x6c12a80b314d1) (w 0x11e40b3880f01c6 0x106c29f81170a12 0x2ce4dc86ad0daa 0x26e406d80ab01c9)) (q (w 0x31405a40df8006 0x89453386611706 0x13cc0d4806f02aa 0x804036406f800e) (w 0x58c19a8a51039e 0x329c214806f020a 0x150c35684f31652 0x37c37a80e5000e)))) (q (q (q (w 0x178456783af0166 0xc4dc80390daa 0x1c243406d800e 0x1784284853d0092) (w 0x39403680390daa 0x12600189b901b6 0x1ce40f484d10181 0x17463c83b30b56)) (q (w 0x5fc07883e30bfa 0x12e431c865c80df 0x15fc525810d0c8a 0x1bc44d84f9044a) (w 0x1b5405283af029e 0x26e401c894b13b6 0x124035806d1336 0x1c06d80e50006))) (q (q (w 0x2bc2ef805680db 0x15fc090800b0c8a 0x1b446f80cd0ade 0x26e406d80e50d5a) (w 0xc0248b5b0006 0x271436a802e8093 0xbe00180390dea 0x36c4e2800714b5)) (q (w 0xbc03580d9117a 0xbe00180390daa 0x23c41dc878100e9 0x31e42bd88bd069a) (w 0x27143da8737104a 0x5fc1c086f50572 0x300c01c85bf017e 0x79c07c80a700d6))))) (q (q (q (q (w 0x17f4024841102b2 0x252c052802f1336 0x17425740578006 0x10c03c405d831a) (w 0x13c5f640438322 0x894257819d115a 0x10c28089c509f2 0x15c46f805d1136)) (q (w 0xbc4cd80a700d6 0x124001894b01f2 0x4e405f80a50072 0x3c5938828805f) (w 0x3e003863f0d66 0x18fc07280c71115 0xbc4eb86ab016e 0x140401cc0031372))) (q (q (w 0xe041d140438006 0x89446f807304f2 0x194007863f01c2 0xbc4eb894b000a) (w 0xc02189c50072 0x36452d88bc801f 0x271400782470942 0xc01c85210086)) (q (w 0x21c09c8007005e 0x3da007c087003e 0x3c0f182eb1ada 0x13dc0338040803f) (w 0x3c14d8d50805f 0x66c22e81008073 0x25c007404190d6 0x10c0ab85008087)))) (q (q (q (w 0xadc04083268093 0x47c44d804f0342 0xa6406880f9143e 0x2e1c1274057801e) (w 0x1cdc4fa8d591ab6 0x28c05d88df00ae 0x15e00781570532 0x209202ec00708e5)) (q (w 0x1744eb86cb1ab6 0x1b541218623036e 0x176003800f139e 0x12b426b85ff18c5) (w 0x16cc3338cfd07d6 0x209c40e824f0a52 0x30c3cb879b13d6 0x3e44ed859d00ba))) (q (q (w 0x273c3f8889b056e 0x237a02ec007001e 0x1f4c37c805d0082 0x17c4386887b0f96) (w 0x33c478804f09ee 0x301c5fa811f1136 0x22f40c480f9143e 0x3c0ab896300ae)) (q (w 0x356c5c389f08083 0x3c4fa859d011e 0x734311888080af 0x275c2ff85bf003e) (w 0x278c02b88df0f9e 0x27ac38a8a61000a 0x258c02087390e6e 0x10c05f80f90092)))))) (q (q (q (q (q (w 0x3c0ab89cf13b6 0xc0ab894b000e 0x10607789c4803f 0x7e0718003003e) (w 0x1bd40ab812513c5 0x32024c01f0006 0x124020400d82ae 0x38c00f8003001a)) (q (w 0x3c0028114803f 0x4640164005800e 0x14587402d832a 0xc4cd89910b92) (w 0x55c111401f803e 0x22b2020c00f075e 0x258c045815704b6 0x7c02081570006))) (q (q (w 0x98413180ac8083 0x22b415886450cba 0x2407a80e303e6 0x12c0d4800309e6) (w 0x7c020808b0af6 0xc0064049875e 0x266a006c0410092 0x3400f80031a82)) (q (w 0x1ac0898bf6801b 0x34444aa854f1342 0x263405e811d18b2 0x452006c00d00d6) (w 0x7e003800f0a02 0x7c020cc1d00d1 0x1c0068049822a 0x3074472404b801e)))) (q (q (q (w 0x1764a089c50286 0x3c00680610096 0x196111800e8097 0x161c1d781150082) (w 0x83a020c007001e 0x26fc1a489af0a82 0x1044a089c5183a 0x106007800d0006)) (q (w 0x184025800500b9 0x16007800d0006 0x12600780070091 0x20c4df8349135d) (w 0x1244a089c5183a 0xc0208005003a 0x16007800d0876 0x7a020c0091389))) (q (q (w 0x1400180410012 0x76c1bd8b62800b 0x102c39b808f19de 0x16744f7863f023e) (w 0x13446f89d70302 0x3c29081471296 0x106065800e803f 0x1044638d051289)) (q (w 0x18400f800f183a 0x952020c00f0876 0x1aac42f86c50d06 0x155c4eb839d0146) (w 0x38c4a5804d12c6 0x3c00e80430a42 0x24d41a4895c803b 0x307406b8049801e))))) (q (q (q (q (w 0x10ec0218041003a 0x2444e2401d8006 0x140068003003a 0x2240048962803b) (w 0x1400e80418006 0x3c1a48114800b 0x760018247000e 0x57c021c5210229)) (q (w 0x1ac4d0801d127a 0x1c006843b000a 0xdec04f4005801e 0x1aac5b286eb0d02) (w 0x584086401d8c7e 0x1ab4042807d0aee 0xeca025c70f0a7a 0x3c0f1806102fe))) (q (q (w 0x1a61bf83b880bb 0x1d9c53087bb024e 0x224c14d8b2d0ec2 0x14c3698175033a) (w 0x78c02e88d30af6 0xf44d880190bfa 0x12c1d789b9127e 0x66003800f0876)) (q (w 0x7639b87150039 0x275c039803d823e 0x3c1a480f900c2 0xf202ec0e319f6) (w 0xf607c89d700f2 0xee41bd8577002d 0x225c39f829b0f7a 0x2e3c0ba819d023e)))) (q (q (q (w 0xf460e86a300a6 0xd24075805d0af6 0x1c007806101f2 0x177c255813a802f) (w 0x1dc31d863d0dca 0x1c071843b152a 0x147c374403d801e 0xee422b837b07ba)) (q (w 0x20dc41a87bf0fba 0xa6c2f88847007a 0x1a454a403d801e 0x1cdc39f8a610f7a) (w 0x674443829b007a 0x15ec0298b8b114e 0x2514257814701da 0x15e42a5864d00b2))) (q (q (w 0x250c4a58c1d0d46 0xc0258019002e 0x3c05f80610876 0x18ec0f54017800e) (w 0x26c46885df15ea 0x1514008837b00e2 0x1a8c2fe85bf03c6 0x268c49e8129183a)) (q (w 0x5c0358003048e 0x3c002800d0876 0x15e405c4011800e 0x1400180070012) (w 0x4600880470022 0x35c4a5804d13ad 0x5e007843b0092 0x237c45e801d0c31))))))) (q (q (q (q (q (q (w 0x258c40d80f90af6 0x5c60e863f1296 0x10ec02581b90006 0xca00bc00f00c2) (w 0x1400680170006 0x1600880410022 0x3c003811501c9 0x4628b8004801b)) (q (w 0x27144b185010019 0x19c05440178006 0x33440d4809d00f6 0xc9411b8ca703fa) (w 0x49401480ab03e6 0x6c07a86ad09e6 0x5c2a18bef1a5e 0x4b40174019801e))) (q (q (w 0x1c0018a5a8037 0xc00989e2803b 0xa62bf810c8027 0x190a015c63b0055) (w 0x26c3cc85df1066 0x17fc356838115ea 0xbe00781e30b7e 0x102c3b0802b0459)) (q (w 0x16c14d84cf0422 0xbc46f8c1f1136 0x252c4eb85ff03c6 0x258c2798019062e) (w 0xc00b8543139e 0x2cb200cc007001e 0x21d406987631476 0xf8c19f86d90e22)))) (q (q (q (w 0x1400785bf0c16 0x15425883d08057 0x314c3ec8aad11c6 0x1ee40de8a611462) (w 0xee402f87b50f6e 0x16fc44d829b0056 0x26144ed89d70132 0x2d6c121860b07c6)) (q (w 0x140098003139e 0x4e0038011001e 0x2ce429d842d1495 0x18fc5b285df0212) (w 0x2d6c014837b0026 0x258c032802303e6 0x644cd80170d5a 0x1202009c0110006))) (q (q (w 0x17fc19e8adf082e 0x7200cc00f000a 0x2b1400880030942 0x140018013002e) (w 0x3c08a89908027 0xc42cc4017800e 0xb4005804f0c66 0x65408c807f011a)) (q (w 0x58c0888001001e 0x2cb406087628003 0x105400088950536 0x32ec0a188b5081e) (w 0xf8c30581e301b2 0x27044df8941002a 0x307408a8061137a 0x344400b86a70d6e))))) (q (q (q (q (w 0x3c0028521017a 0x2b3c01a8009000e 0x60038013183a 0x1c000804312b1) (w 0x4c05e8cdd001e 0x45da80248003 0x2e00380050026 0x11446a83810031)) (q (w 0x65400d40159382 0x3e401c8895002a 0x401286f5135e 0x2405f800b0bfe) (w 0x1400781e30026 0x543098004802b 0x4c00080250dea 0x9460e8a87000a))) (q (q (w 0x2c400280130002 0x4c00080250012 0x1bd417a4015800a 0x4012800b006e) (w 0x1400780150026 0x40128c1d150e 0x24ea005c0050026 0x244a1893f0d76)) (q (w 0x2c00a80130002 0x2a1c003800f000a 0x4c0008025183a 0x2134149400b800a) (w 0x200c02883851066 0x29e42ce81810032 0x17fc19e841701f2 0x35200ac005001e)))) (q (q (q (w 0x27d411d820901ba 0x63c39b87650e2a 0x3e427e8a1f00b6 0x6a00bc005001e) (w 0x232400b888911ba 0x78c608813f002a 0x253c00489351806 0x25642df85ff12be)) (q (w 0x256c01286bb12a6 0x255c0098c1d12ba 0x3c002800b0002 0x30ac01b400b800e) (w 0x4c00080bd1362 0x1c002800f0016 0xd2461589928037 0x4c05e8c1d1392))) (q (q (w 0x3c003801b0016 0x4c05e8c2a803b 0x1aec00240238016 0x15fc0494029801e) (w 0x68c27c856f0242 0x25b40bf80188057 0x22bc447802b119e 0x265c07c80d90072)) (q (w 0xb7c05f800b0046 0x7401485ff03c6 0x4c00080250036 0x282005c00f000a) (w 0x1e5c3b18d3f101a 0x1034209870b0182 0x1844fb80d301ba 0x13f401283e30c16)))))) (q (q (q (q (q (w 0x7416f80bf0002 0x2c07c86b70256 0x14007801b0026 0x6401189948033) (w 0x2e0098c1d0016 0x2c00980091285 0x3c00d86bb000e 0x2449d4019800a)) (q (w 0x4c00580230032 0x6400489448033 0x260098c1d0016 0x256c014802312a5) (w 0x255c0098c1d12ba 0x600380010012 0x2ac5624009875e 0x47400189b9001a))) (q (q (w 0x2e00280010876 0xadc0ff81bf0201 0x226c0a6839d10d6 0x2fc00a801711be) (w 0x276c0f185e105be 0x17fc07f81e50006 0x2c05285bf09fa 0x3c000843b023a)) (q (w 0x69452b4013800a 0x121c01d40158002 0xadc64f83270736 0x1c14c81a509e6) (w 0x50457140078002 0xfc02d817d0eca 0x17fc0f188df000e 0x3e40318521014a)))) (q (q (q (w 0x271414c81a50016 0x10ec08e80030026 0x14008800f0002 0x1c1ce8026800f) (w 0x4740018013138a 0x25400780010876 0x2c2908013138a 0x421d811d0006)) (q (w 0x2fc2003c0050022 0x197c2ce818100ae 0x18fc46f89c5001a 0x275c3e782050f2a) (w 0x10ec08e80070006 0x35c00040078002 0x13546b9801e8017 0x13f445e85e90532))) (q (q (w 0xf8c305806101b2 0x2944cd89c5001a 0x4001800705be 0x406b800f000a) (w 0x32404c8a74801b 0x361c68a88df01e2 0x266c30589db0042 0x3405280070006)) (q (w 0x240008005001e 0x26008800316b6 0x242aa80151589 0x4400680070006) (w 0x40a002c00b000a 0x2c00280010006 0x0 0x0))))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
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
  intro h10 h12 h28 h44 h58 h59 h64 h81 h92 h110 h111 h116 h120 h127
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755667 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3718,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z988 u81 81),Z1757,Z2655⟩,⟨⟨Z288,Z3898,Z288,Z288⟩,(R u85 Z1166 85),(R u101 Z1892 101),(R u121 Z2939 121)⟩,⟨⟨Z538,Z4018,Z538,Z538⟩,(R u92 Z1425 92),(R u57 Z2074 57),Z3319⟩,⟨⟨(R u12 Z784 12),Z4092,(R u12 Z784 12),(R u12 Z784 12)⟩,Z1559,(R u110 Z2371 110),Z3550⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3764,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u92 Z1032 92),Z1796,Z2770⟩,⟨⟨Z373,Z3941,Z373,Z373⟩,(R Z1206 u56 56),(R u101 Z1937 101),(R u121 Z2982 121)⟩,⟨⟨Z618,Z4037,Z618,Z618⟩,(R u21 Z1458 21),Z2170,Z3384⟩,⟨⟨Z817,Z4115,Z817,Z817⟩,(R u127 Z1592 127),Z2395,Z3596⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3817,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1837,(R u120 Z2838 120)⟩,⟨⟨(R u10 (R u1 Z414 1) 10),Z3961,(R u10 (R u1 Z414 1) 10),(R u10 (R u1 Z414 1) 10)⟩,(R u57 Z1245 57),(R u101 Z1987 101),(R u57 Z3111 57)⟩,⟨⟨(R u10 Z677 10),Z4056,(R u10 Z677 10),(R u10 Z677 10)⟩,Z1507,Z2252,Z3439⟩,⟨⟨Z904,Z4135,Z904,Z904⟩,(R u92 Z1638 92),Z2511,Z3620⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3861,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u85 Z1109 85),(R Z1868 u116 116),(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨⟨(R u10 Z476 10),Z3979,(R u10 Z476 10),(R u10 Z476 10)⟩,Z1352,(R u120 Z2045 120),(R u110 Z3204 110)⟩,⟨⟨Z756,Z4074,Z756,Z756⟩,Z1536,(R u37 Z2291 37),Z3508⟩,⟨⟨Z944,Z4159,Z944,Z944⟩,Z1724,Z2594,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,(R u65 Z21 65),(R u65 Z21 65)⟩,Z995,Z1763,Z2662⟩,⟨⟨(R Z326 u5 5),Z3903,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1170 85),(R u101 Z1898 101),(R u121 Z2943 121)⟩,⟨⟨Z555,Z4022,Z555,Z555⟩,(R u92 Z1433 92),(R u121 Z2093 121),Z3324⟩,⟨⟨(R u12 Z790 12),Z4099,(R u12 Z790 12),(R u12 Z790 12)⟩,(R Z1577 u63 63),(R u110 Z2375 110),Z3560⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3780,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1046 21),Z1800,(R u120 Z2790 120)⟩,⟨⟨Z378,Z3946,Z378,Z378⟩,(R u120 Z1218 120),(R u101 Z1941 101),(R u121 Z3029 121)⟩,⟨⟨(R Z643 u5 5),Z4041,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u85 Z1475 85),(R (R Z2193 u44 44) u59 59),Z3390⟩,⟨⟨(R Z824 u76 76),Z4119,(R Z824 u76 76),(R Z824 u76 76)⟩,(R u127 Z1598 127),Z2435,Z3606⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3822,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1079 21),(R Z1843 u44 44),(R u120 Z2842 120)⟩,⟨⟨(R u65 Z449 65),Z3966,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u121 Z1265 121),(R u101 Z2000 101),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨(R u110 Z706 110),Z4060,(R u110 Z706 110),(R u110 Z706 110)⟩,Z1514,Z2260,Z3465⟩,⟨⟨Z922,Z4141,Z922,Z922⟩,(R Z1656 u128 128),Z2551,Z3639⟩⟩,⟨⟨⟨Z177,Z3866,Z177,Z177⟩,Z1129,(R u37 Z1874 37),(R u57 Z2927 57)⟩,⟨⟨(R u12 Z513 12),Z3987,(R u12 Z513 12),(R u12 Z513 12)⟩,(R (R Z1365 u28 28) u59 59),(R u120 Z2049 120),(R (R u127 (R Z3260 u111 111) 127) u128 128)⟩,⟨⟨Z771,Z4080,Z771,Z771⟩,Z1540,(R u101 Z2320 101),Z3514⟩,⟨Z956,Z1729,Z2617,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3754,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1014 u28 28),Z1773,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z334,Z3907,Z334,Z334⟩,Z1187,(R u37 Z1908 37),(R u121 Z2974 121)⟩,⟨⟨(R Z559 u76 76),Z4026,(R Z559 u76 76),(R Z559 u76 76)⟩,(R u92 (R Z1443 u76 76) 92),(R u121 Z2106 121),Z3331⟩,⟨⟨(R u12 Z796 12),Z4105,(R u12 Z796 12),(R u12 Z796 12)⟩,(R u127 Z1583 127),(R u110 Z2379 110),Z3569⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3786,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1052 21),Z1811,(R u120 Z2794 120)⟩,⟨⟨Z400,Z3950,Z400,Z400⟩,(R u120 Z1224 120),(R u37 Z1961 37),(R u121 Z3039 121)⟩,⟨⟨Z648,Z4047,Z648,Z648⟩,(R u85 Z1487 85),(R Z2217 u111 111),Z3424⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4125,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1614,(R u64 Z2455 64),Z3611⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3830,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u21 Z1083 21),Z1851,(R u120 Z2888 120)⟩,⟨⟨(R u12 (R u10 Z462 10) 12),Z3970,(R u12 (R u10 Z462 10) 12),(R u12 (R u10 Z462 10) 12)⟩,(R Z1282 u81 81),Z2018,(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z734,Z4066,Z734,Z734⟩,Z1519,(R Z2271 u76 76),Z3491⟩,⟨⟨Z927,Z4146,Z927,Z927⟩,(R u37 (R u1 Z1677 1) 37),(R Z2565 u58 58),Z3645⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3874,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u21 Z1133 21),(R u37 Z1879 37),(R u121 Z2931 121)⟩,⟨⟨(R u12 Z518 12),Z3997,(R u12 Z518 12),(R u12 Z518 12)⟩,(R u92 Z1373 92),(R u120 Z2053 120),(R u64 Z3276 64)⟩,⟨⟨(R Z775 u111 111),Z4084,(R Z775 u111 111),(R Z775 u111 111)⟩,Z1544,(R u110 Z2361 110),Z3521⟩,⟨Z969,Z1735,(R Z2641 u116 116),Z3691⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3758,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,(R u92 Z1020 92),Z1785,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z347 u69 69),Z3912,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1196,(R u101 Z1932 101),(R u121 Z2978 121)⟩,⟨⟨(R u12 (R u10 Z567 10) 12),Z4032,(R u12 (R u10 Z567 10) 12),(R u12 (R u10 Z567 10) 12)⟩,Z1447,(R (R (R Z2138 u44 44) u46 46) u58 58),Z3341⟩,⟨⟨Z807,Z4109,Z807,Z807⟩,Z1587,Z2386,Z3577⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3810,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1062 85),Z1817,Z2804⟩,⟨⟨Z404,Z3954,Z404,Z404⟩,Z1229,(R u37 Z1971 37),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R Z668 u69 69),Z4052,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1496,(R Z2221 u111 111),Z3433⟩,⟨⟨Z897,Z4130,Z897,Z897⟩,(R Z1627 u28 28),(R u110 Z2476 110),Z3616⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3854,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u85 Z1104 85),Z1862,(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨⟨(R u12 (R u10 Z472 10) 12),Z3974,(R u12 (R u10 Z472 10) 12),(R u12 (R u10 Z472 10) 12)⟩,(R u92 Z1325 92),(R Z2035 u56 56),(R u64 Z3173 64)⟩,⟨⟨Z747,Z4070,Z747,Z747⟩,Z1529,(R Z2275 u76 76),Z3498⟩,⟨⟨(R Z933 u81 81),Z4152,(R Z933 u81 81),(R Z933 u81 81)⟩,(R u101 (R u65 Z1703 65) 101),(R Z2590 u116 116),Z3654⟩⟩,⟨⟨⟨Z284,Z3888,Z284,Z284⟩,(R u21 Z1145 21),(R u37 (R Z1888 u5 5) 37),(R u121 Z2935 121)⟩,⟨⟨(R u12 Z522 12),Z4006,(R u12 Z522 12),(R u12 Z522 12)⟩,Z1393,(R u120 Z2057 120),(R u64 (R (R Z3286 u56 56) u63 63) 64)⟩,⟨⟨Z780,Z4088,Z780,Z780⟩,Z1552,(R u110 Z2367 110),Z3545⟩,⟨Z982,Z1752,Z2646,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3721,(R u1 Z10 1),(R u1 Z10 1)⟩,Z989,Z1758,Z2656⟩,⟨⟨(R Z298 u69 69),Z3900,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1167 85),(R u101 Z1894 101),(R u121 Z2940 121)⟩,⟨⟨Z550,Z4019,Z550,Z550⟩,(R u92 Z1427 92),(R u57 Z2076 57),Z3321⟩,⟨⟨Z787,Z4093,Z787,Z787⟩,Z1565,(R u110 Z2372 110),Z3551⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3774,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1038 u116 116),Z1797,Z2771⟩,⟨⟨Z374,Z3943,Z374,Z374⟩,(R u120 Z1215 120),(R u101 Z1938 101),(R u127 (R u121 Z3026 121) 127)⟩,⟨⟨Z621,Z4038,Z621,Z621⟩,(R u21 Z1462 21),Z2181,Z3385⟩,⟨⟨Z818,Z4116,Z818,Z818⟩,(R u127 Z1595 127),Z2400,Z3598⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3818,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1076,(R Z1839 u44 44),(R u120 Z2839 120)⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3963,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,(R u57 Z1248 57),(R u101 Z1988 101),(R u57 Z3112 57)⟩,⟨⟨(R u10 Z688 10),Z4057,(R u10 Z688 10),(R u10 Z688 10)⟩,Z1511,Z2254,Z3445⟩,⟨⟨Z906,Z4136,Z906,Z906⟩,(R u92 Z1643 92),(R u121 Z2516 121),Z3632⟩⟩,⟨⟨⟨Z164,Z3862,Z164,Z164⟩,(R u85 Z1111 85),(R Z1869 u116 116),(R u57 Z2923 57)⟩,⟨⟨(R u10 Z478 10),Z3981,(R u10 Z478 10),(R u10 Z478 10)⟩,Z1358,Z2046,(R Z3206 u128 128)⟩,⟨⟨Z761,Z4076,Z761,Z761⟩,Z1537,(R Z2299 u46 46),Z3509⟩,⟨⟨Z945,Z4165,Z945,Z945⟩,Z1726,Z2613,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3750,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1001,Z1765,Z2663⟩,⟨⟨Z331,Z3904,Z331,Z331⟩,(R u85 Z1171 85),(R u101 (R Z1904 u69 69) 101),(R u121 Z2944 121)⟩,⟨⟨Z556,Z4023,Z556,Z556⟩,(R u92 Z1435 92),(R u121 Z2096 121),Z3325⟩,⟨⟨Z793,Z4100,Z793,Z793⟩,(R Z1579 u63 63),(R u110 Z2376 110),Z3563⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3782,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1048 21),Z1801,(R u120 Z2791 120)⟩,⟨⟨Z379,Z3947,Z379,Z379⟩,(R u120 Z1221 120),Z1958,(R u127 (R u121 Z3036 121) 127)⟩,⟨⟨(R Z644 u5 5),Z4042,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u85 Z1481 85),(R (R Z2194 u44 44) u59 59),Z3395⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4121,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u127 Z1599 127),(R u64 Z2443 64),Z3608⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3823,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1080 21),(R Z1844 u44 44),(R u127 Z2849 127)⟩,⟨⟨(R u65 Z450 65),Z3967,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 Z1268 121),(R Z2009 u111 111),(R u121 Z3137 121)⟩,⟨⟨(R u110 Z707 110),Z4062,(R u110 Z707 110),(R u110 Z707 110)⟩,Z1515,Z2261,Z3467⟩,⟨⟨Z924,Z4142,Z924,Z924⟩,Z1659,Z2560,Z3641⟩⟩,⟨⟨⟨Z180,Z3868,Z180,Z180⟩,(R u21 Z1130 21),(R u37 Z1875 37),(R u57 Z2928 57)⟩,⟨⟨(R u12 Z515 12),Z3990,(R u12 Z515 12),(R u12 Z515 12)⟩,(R (R Z1366 u28 28) u59 59),Z2050,(R (R u127 (R Z3261 u111 111) 127) u128 128)⟩,⟨⟨(R Z772 u111 111),Z4081,(R Z772 u111 111),(R Z772 u111 111)⟩,Z1541,(R u110 Z2356 110),Z3515⟩,⟨Z957,Z1731,(R Z2618 u59 59),Z3670⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3755,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R Z1015 u28 28),Z1774,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z335,Z3908,Z335,Z335⟩,Z1188,(R u37 Z1911 37),(R u121 Z2975 121)⟩,⟨⟨(R Z560 u76 76),Z4027,(R Z560 u76 76),(R Z560 u76 76)⟩,(R u92 (R Z1444 u76 76) 92),(R u121 Z2109 121),Z3335⟩,⟨⟨Z801,Z4106,Z801,Z801⟩,Z1584,(R u110 Z2380 110),Z3570⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3789,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1057 21),Z1813,(R u120 Z2795 120)⟩,⟨⟨Z401,Z3951,Z401,Z401⟩,(R u120 Z1226 120),(R u37 Z1962 37),(R u121 Z3040 121)⟩,⟨⟨Z660,Z4048,Z660,Z660⟩,(R u85 Z1488 85),(R Z2218 u111 111),Z3425⟩,⟨⟨Z883,Z4126,Z883,Z883⟩,(R u64 Z1615 64),(R (R Z2457 u44 44) u46 46),Z3613⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3833,(R u12 Z150 12),(R u12 Z150 12)⟩,(R u21 Z1085 21),Z1853,(R u120 Z2889 120)⟩,⟨⟨(R u12 (R u10 Z463 10) 12),Z3971,(R u12 (R u10 Z463 10) 12),(R u12 (R u10 Z463 10) 12)⟩,Z1288,Z2022,(R u121 Z3150 121)⟩,⟨⟨Z742,Z4067,Z742,Z742⟩,Z1521,(R Z2272 u76 76),Z3493⟩,⟨⟨Z929,Z4148,Z929,Z929⟩,(R u37 (R u1 Z1678 1) 37),(R Z2567 u58 58),Z3651⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3875,(R Z191 u76 76),(R Z191 u76 76)⟩,(R u21 Z1140 21),(R u37 Z1880 37),(R u121 Z2932 121)⟩,⟨⟨(R u12 Z519 12),Z3999,(R u12 Z519 12),(R u12 Z519 12)⟩,(R u92 Z1375 92),(R u120 Z2054 120),(R u64 Z3277 64)⟩,⟨⟨(R Z776 u111 111),Z4085,(R Z776 u111 111),(R Z776 u111 111)⟩,Z1545,(R u110 Z2362 110),Z3522⟩,⟨Z971,Z1737,(R Z2642 u116 116),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3760,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R u92 Z1026 92),Z1787,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z349 u69 69),Z3915,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1199,(R u110 (R u101 Z1933 101) 110),(R u121 Z2979 121)⟩,⟨⟨(R u12 Z570 12),Z4034,(R u12 Z570 12),(R u12 Z570 12)⟩,(R u21 Z1449 21),(R u110 Z2144 110),Z3351⟩,⟨⟨Z811,Z4111,Z811,Z811⟩,(R u127 Z1588 127),Z2387,Z3578⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3811,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1064 85),Z1818,Z2806⟩,⟨⟨Z405,Z3955,Z405,Z405⟩,Z1235,(R u37 Z1972 37),(R u92 Z3088 92)⟩,⟨⟨(R Z669 u69 69),Z4053,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1500,(R Z2222 u111 111),Z3434⟩,⟨⟨Z898,Z4131,Z898,Z898⟩,(R u92 Z1633 92),(R (R Z2486 u111 111) u128 128),Z3617⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3858,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u85 Z1106 85),(R Z1865 u116 116),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨(R u12 (R u10 Z473 10) 12),Z3975,(R u12 (R u10 Z473 10) 12),(R u12 (R u10 Z473 10) 12)⟩,(R u92 Z1329 92),Z2042,(R (R Z3183 u46 46) u58 58)⟩,⟨⟨Z748,Z4071,Z748,Z748⟩,Z1530,Z2276,Z3500⟩,⟨⟨Z936,Z4156,Z936,Z936⟩,(R u101 (R u65 Z1704 65) 101),(R Z2591 u116 116),Z3656⟩⟩,⟨⟨⟨Z285,Z3891,Z285,Z285⟩,(R u85 Z1156 85),(R u101 Z1889 101),(R u121 Z2936 121)⟩,⟨⟨Z528,Z4011,Z528,Z528⟩,(R u92 Z1421 92),Z2064,(R u64 (R (R Z3288 u56 56) u63 63) 64)⟩,⟨⟨Z781,Z4089,Z781,Z781⟩,Z1553,(R u110 Z2368 110),Z3546⟩,⟨(R Z983 u81 81),Z1753,Z2649,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3722,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z990,Z1760,Z2657⟩,⟨⟨Z300,Z3901,Z300,Z300⟩,(R u85 Z1168 85),(R u101 Z1895 101),(R u121 Z2941 121)⟩,⟨⟨Z551,Z4020,Z551,Z551⟩,(R u92 Z1429 92),(R u57 Z2080 57),Z3322⟩,⟨⟨(R u12 Z788 12),Z4097,(R u12 Z788 12),(R u12 Z788 12)⟩,Z1570,(R u110 Z2373 110),Z3553⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3775,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1044 21),Z1798,(R Z2776 u56 56)⟩,⟨⟨Z375,Z3944,Z375,Z375⟩,Z1216,(R u110 (R u101 Z1939 101) 110),(R u121 Z3027 121)⟩,⟨⟨Z634,Z4039,Z634,Z634⟩,(R u21 Z1464 21),Z2188,Z3386⟩,⟨⟨Z819,Z4117,Z819,Z819⟩,Z1596,(R Z2406 u63 63),Z3601⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3820,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1077 21),(R Z1840 u44 44),(R u127 (R u120 Z2840 120) 127)⟩,⟨⟨(R u1 Z417 1),Z3964,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u57 Z1251 57),(R u101 Z1996 101),(R u57 Z3124 57)⟩,⟨⟨(R Z695 u46 46),Z4058,(R Z695 u46 46),(R Z695 u46 46)⟩,Z1512,Z2255,Z3458⟩,⟨⟨Z908,Z4138,Z908,Z908⟩,(R u92 Z1644 92),(R Z2537 u81 81),Z3633⟩⟩,⟨⟨⟨Z173,Z3863,Z173,Z173⟩,(R u85 Z1112 85),(R Z1870 u116 116),(R u57 Z2925 57)⟩,⟨⟨(R u10 Z484 10),Z3983,(R u10 Z484 10),(R u10 Z484 10)⟩,(R (R Z1363 u28 28) u59 59),(R u120 Z2047 120),(R (R u127 (R Z3258 u111 111) 127) u128 128)⟩,⟨⟨Z764,Z4077,Z764,Z764⟩,Z1538,(R u110 (R u101 Z2310 101) 110),Z3510⟩,⟨Z946,Z1727,(R Z2615 u59 59),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3752,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1011 u28 28),Z1770,Z2667⟩,⟨⟨Z332,Z3905,Z332,Z332⟩,Z1180,Z1905,(R u121 Z2945 121)⟩,⟨⟨Z557,Z4024,Z557,Z557⟩,(R u92 Z1438 92),(R u121 Z2100 121),Z3327⟩,⟨⟨(R u12 Z794 12),Z4103,(R u12 Z794 12),(R u12 Z794 12)⟩,Z1580,(R u110 Z2377 110),Z3564⟩⟩,⟨⟨⟨Z88,Z3783,Z88,Z88⟩,(R u21 Z1049 21),Z1808,(R u120 Z2792 120)⟩,⟨⟨Z385,Z3948,Z385,Z385⟩,Z1222,(R u37 Z1959 37),(R u127 (R u121 Z3037 121) 127)⟩,⟨⟨Z645,Z4043,Z645,Z645⟩,(R u85 Z1482 85),(R (R Z2195 u44 44) u59 59),Z3399⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4122,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1600,Z2444,Z3609⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3824,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1081 21),Z1845,(R u127 Z2850 127)⟩,⟨⟨(R Z455 u74 74),Z3968,(R Z455 u74 74),(R Z455 u74 74)⟩,(R u121 Z1271 121),Z2011,(R u121 Z3138 121)⟩,⟨⟨(R Z718 u74 74),Z4063,(R Z718 u74 74),(R Z718 u74 74)⟩,Z1516,Z2263,Z3470⟩,⟨⟨Z925,Z4143,Z925,Z925⟩,(R u37 (R u1 Z1666 1) 37),(R Z2562 u58 58),Z3642⟩⟩,⟨⟨⟨Z183,Z3869,Z183,Z183⟩,(R u21 Z1131 21),(R u37 Z1876 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u12 Z516 12),Z3993,(R u12 Z516 12),(R u12 Z516 12)⟩,(R Z1367 u59 59),(R u120 Z2051 120),(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩,⟨⟨(R Z773 u111 111),Z4082,(R Z773 u111 111),(R Z773 u111 111)⟩,Z1542,(R u110 Z2358 110),Z3517⟩,⟨Z959,Z1732,(R Z2619 u59 59),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3756,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,Z1016,Z1775,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z336,Z3909,Z336,Z336⟩,Z1193,(R u37 Z1912 37),(R u121 Z2976 121)⟩,⟨⟨(R Z562 u76 76),Z4028,(R Z562 u76 76),(R Z562 u76 76)⟩,(R u92 (R Z1445 u76 76) 92),Z2112,Z3337⟩,⟨⟨Z805,Z4107,Z805,Z805⟩,Z1585,(R u110 Z2381 110),Z3572⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3791,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 (R Z1059 u5 5) 21),Z1814,Z2797⟩,⟨⟨Z402,Z3952,Z402,Z402⟩,(R u120 Z1227 120),(R u37 Z1969 37),(R u121 Z3041 121)⟩,⟨⟨(R Z665 u69 69),Z4050,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u85 Z1490 85),(R Z2219 u111 111),Z3427⟩,⟨⟨Z894,Z4127,Z894,Z894⟩,(R u64 Z1622 64),(R u110 Z2472 110),Z3614⟩⟩,⟨⟨⟨Z151,Z3835,Z151,Z151⟩,(R u21 Z1086 21),Z1855,(R u120 Z2895 120)⟩,⟨⟨(R u12 (R u10 Z470 10) 12),Z3972,(R u12 (R u10 Z470 10) 12),(R u12 (R u10 Z470 10) 12)⟩,(R u10 Z1305 10),Z2029,Z3158⟩,⟨⟨Z744,Z4068,Z744,Z744⟩,Z1525,(R Z2273 u76 76),Z3495⟩,⟨⟨(R Z930 u81 81),Z4149,(R Z930 u81 81),(R Z930 u81 81)⟩,(R u101 (R u65 Z1692 65) 101),(R Z2588 u116 116),Z3652⟩⟩,⟨⟨⟨Z262,Z3881,Z262,Z262⟩,(R u21 Z1142 21),(R u37 Z1882 37),(R u121 Z2933 121)⟩,⟨⟨(R u12 Z520 12),Z4001,(R u12 Z520 12),(R u12 Z520 12)⟩,(R u92 Z1376 92),Z2055,(R u64 Z3280 64)⟩,⟨⟨Z777,Z4086,Z777,Z777⟩,Z1546,(R u110 Z2365 110),Z3524⟩,⟨Z972,Z1749,(R Z2644 u116 116),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3762,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,Z1027,Z1788,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z352 u69 69),Z3916,(R Z352 u69 69),(R Z352 u69 69)⟩,(R Z1204 u56 56),(R u101 Z1934 101),(R u121 Z2980 121)⟩,⟨⟨(R u12 (R u10 Z576 10) 12),Z4035,(R u12 (R u10 Z576 10) 12),(R u12 (R u10 Z576 10) 12)⟩,(R u21 Z1452 21),(R u110 Z2154 110),Z3372⟩,⟨⟨Z812,Z4112,Z812,Z812⟩,(R u127 Z1589 127),Z2389,Z3579⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3813,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1066 85),Z1819,(R (R Z2830 u56 56) u63 63)⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3958,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,(R u57 Z1239 57),(R u37 Z1973 37),(R (R Z3099 u116 116) u128 128)⟩,⟨⟨(R Z670 u69 69),Z4054,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1503,Z2250,Z3436⟩,⟨⟨Z899,Z4133,Z899,Z899⟩,Z1635,Z2488,Z3618⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3859,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u85 Z1107 85),Z1866,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u12 (R u10 Z474 10) 12),Z3976,(R u12 (R u10 Z474 10) 12),(R u12 (R u10 Z474 10) 12)⟩,(R Z1339 u74 74),(R u120 Z2043 120),(R u110 Z3192 110)⟩,⟨⟨Z749,Z4072,Z749,Z749⟩,Z1532,(R u37 Z2287 37),Z3503⟩,⟨⟨Z941,Z4157,Z941,Z941⟩,Z1712,Z2592,Z3658⟩⟩,⟨⟨⟨Z286,Z3896,Z286,Z286⟩,(R u85 Z1157 85),(R u101 Z1890 101),(R u121 Z2937 121)⟩,⟨⟨Z531,Z4013,Z531,Z531⟩,(R u92 Z1422 92),(R u57 Z2067 57),Z3317⟩,⟨⟨(R u12 Z782 12),Z4090,(R u12 Z782 12),(R u12 Z782 12)⟩,Z1554,(R u110 Z2369 110),Z3547⟩,⟨(R Z985 u81 81),Z1754,Z2650,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3724,(R u65 Z19 65),(R u65 Z19 65)⟩,Z992,Z1761,Z2661⟩,⟨⟨(R Z323 u5 5),Z3902,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1169 85),(R u101 Z1896 101),(R u121 Z2942 121)⟩,⟨⟨Z554,Z4021,Z554,Z554⟩,(R u92 Z1431 92),(R u57 Z2083 57),Z3323⟩,⟨⟨(R u12 Z789 12),Z4098,(R u12 Z789 12),(R u12 Z789 12)⟩,(R Z1575 u63 63),(R u110 Z2374 110),Z3559⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3776,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1045 21),Z1799,(R Z2777 u56 56)⟩,⟨⟨Z376,Z3945,Z376,Z376⟩,(R u120 Z1217 120),(R u110 (R u101 Z1940 101) 110),(R u121 Z3028 121)⟩,⟨⟨(R Z640 u5 5),Z4040,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1470,(R (R Z2191 u44 44) u59 59),Z3388⟩,⟨⟨Z823,Z4118,Z823,Z823⟩,(R u127 Z1597 127),(R Z2408 u63 63),Z3603⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3821,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1078 21),(R Z1842 u44 44),(R u127 (R u120 Z2841 120) 127)⟩,⟨⟨(R u65 Z443 65),Z3965,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1256,(R u101 Z1997 101),(R Z3129 u63 63)⟩,⟨⟨(R u110 Z701 110),Z4059,(R u110 Z701 110),(R u110 Z701 110)⟩,Z1513,Z2257,Z3460⟩,⟨⟨Z921,Z4139,Z921,Z921⟩,(R u92 Z1649 92),Z2541,Z3635⟩⟩,⟨⟨⟨Z174,Z3864,Z174,Z174⟩,Z1128,(R u37 Z1873 37),(R u57 Z2926 57)⟩,⟨⟨Z512,Z3985,Z512,Z512⟩,(R (R Z1364 u28 28) u59 59),Z2048,(R (R u127 Z3259 127) u128 128)⟩,⟨⟨Z767,Z4079,Z767,Z767⟩,Z1539,(R u110 (R u101 Z2311 101) 110),Z3512⟩,⟨Z954,Z1728,(R Z2616 u59 59),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3753,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1013 u28 28),Z1771,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z333,Z3906,Z333,Z333⟩,Z1182,(R u37 Z1906 37),(R u121 Z2973 121)⟩,⟨⟨Z558,Z4025,Z558,Z558⟩,(R u92 (R Z1441 u76 76) 92),(R u121 Z2102 121),Z3328⟩,⟨⟨(R u12 Z795 12),Z4104,(R u12 Z795 12),(R u12 Z795 12)⟩,Z1582,(R u110 Z2378 110),Z3568⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3784,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1050 21),Z1809,(R u120 Z2793 120)⟩,⟨⟨Z396,Z3949,Z396,Z396⟩,(R u120 Z1223 120),(R u37 Z1960 37),(R u127 (R u121 Z3038 121) 127)⟩,⟨⟨Z647,Z4044,Z647,Z647⟩,(R u85 Z1484 85),Z2205,Z3417⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4124,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1606,(R u64 Z2445 64),Z3610⟩⟩,⟨⟨⟨Z141,Z3825,Z141,Z141⟩,(R u21 Z1082 21),Z1849,(R u127 Z2852 127)⟩,⟨⟨(R u12 (R u10 Z460 10) 12),Z3969,(R u12 (R u10 Z460 10) 12),(R u12 (R u10 Z460 10) 12)⟩,(R u121 Z1274 121),Z2016,(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z724,Z4065,Z724,Z724⟩,Z1518,Z2266,Z3488⟩,⟨⟨Z926,Z4145,Z926,Z926⟩,(R u37 (R u1 Z1672 1) 37),(R Z2563 u58 58),Z3644⟩⟩,⟨⟨⟨Z186,Z3873,Z186,Z186⟩,(R u21 Z1132 21),(R u37 Z1878 37),(R u121 Z2930 121)⟩,⟨⟨(R u12 Z517 12),Z3995,(R u12 Z517 12),(R u12 Z517 12)⟩,(R u92 Z1372 92),Z2052,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨(R Z774 u111 111),Z4083,(R Z774 u111 111),(R Z774 u111 111)⟩,Z1543,(R u110 Z2359 110),Z3519⟩,⟨Z962,Z1734,Z2639,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3757,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u92 Z1017 92),Z1782,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z344,Z3911,Z344,Z344⟩,Z1194,(R u37 Z1915 37),(R u121 Z2977 121)⟩,⟨⟨(R u12 (R u10 Z566 10) 12),Z4031,(R u12 (R u10 Z566 10) 12),(R u12 (R u10 Z566 10) 12)⟩,(R u92 (R Z1446 u76 76) 92),Z2117,Z3339⟩,⟨⟨Z806,Z4108,Z806,Z806⟩,(R u127 Z1586 127),Z2383,Z3574⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3792,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1060 85),Z1815,Z2798⟩,⟨⟨Z403,Z3953,Z403,Z403⟩,(R u120 Z1228 120),(R u37 Z1970 37),Z3052⟩,⟨⟨(R Z666 u69 69),Z4051,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u85 Z1493 85),Z2220,Z3432⟩,⟨⟨Z896,Z4128,Z896,Z896⟩,(R u64 Z1626 64),(R u110 Z2474 110),Z3615⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3841,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u85 Z1103 85),Z1857,(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨⟨(R u12 (R u10 Z471 10) 12),Z3973,(R u12 (R u10 Z471 10) 12),(R u12 (R u10 Z471 10) 12)⟩,(R (R Z1310 u28 28) u58 58),(R Z2034 u56 56),(R u64 Z3162 64)⟩,⟨⟨Z746,Z4069,Z746,Z746⟩,Z1527,(R Z2274 u76 76),Z3496⟩,⟨⟨(R Z932 u81 81),Z4151,(R Z932 u81 81),(R Z932 u81 81)⟩,(R u101 (R u65 Z1698 65) 101),(R Z2589 u116 116),Z3653⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3887,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1144 21),(R u37 Z1885 37),(R u121 Z2934 121)⟩,⟨⟨(R u12 Z521 12),Z4003,(R u12 Z521 12),(R u12 Z521 12)⟩,Z1384,(R u120 Z2056 120),(R u64 Z3283 64)⟩,⟨⟨(R u12 Z778 12),Z4087,(R u12 Z778 12),(R u12 Z778 12)⟩,Z1549,(R u110 Z2366 110),Z3525⟩,⟨Z980,Z1750,(R Z2645 u116 116),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3763,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u92 Z1029 92),Z1791,Z2753⟩,⟨⟨Z360,Z3940,Z360,Z360⟩,(R Z1205 u56 56),(R u110 (R u101 Z1936 101) 110),(R u121 Z2981 121)⟩,⟨⟨(R (R (R u12 Z590 12) u28 28) u44 44),Z4036,(R (R (R u12 Z590 12) u28 28) u44 44),(R (R (R u12 Z590 12) u28 28) u44 44)⟩,(R u21 Z1456 21),(R Z2167 u74 74),Z3375⟩,⟨⟨Z813,Z4114,Z813,Z813⟩,Z1591,Z2391,Z3593⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3816,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1068 85),Z1822,(R u127 (R u120 Z2837 120) 127)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3959,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,(R u57 Z1242 57),(R u101 Z1985 101),Z3105⟩,⟨⟨Z671,Z4055,Z671,Z671⟩,Z1504,Z2251,Z3437⟩,⟨⟨Z901,Z4134,Z901,Z901⟩,(R u92 Z1637 92),(R u57 Z2490 57),Z3619⟩⟩,⟨⟨⟨Z160,Z3860,Z160,Z160⟩,(R u85 Z1108 85),(R Z1867 u116 116),(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨⟨(R u12 (R u10 Z475 10) 12),Z3978,(R u12 (R u10 Z475 10) 12),(R u12 (R u10 Z475 10) 12)⟩,Z1341,Z2044,(R u110 Z3201 110)⟩,⟨⟨Z753,Z4073,Z753,Z753⟩,Z1533,(R u37 Z2290 37),Z3505⟩,⟨⟨Z943,Z4158,Z943,Z943⟩,Z1723,(R Z2593 u116 116),Z3660⟩⟩,⟨⟨⟨Z287,Z3897,Z287,Z287⟩,(R u85 Z1159 85),(R u101 Z1891 101),(R u121 Z2938 121)⟩,⟨⟨Z532,Z4017,Z532,Z532⟩,(R u92 Z1424 92),(R u57 Z2070 57),Z3318⟩,⟨⟨(R u12 Z783 12),Z4091,(R u12 Z783 12),(R u12 Z783 12)⟩,Z1558,(R u110 Z2370 110),Z3548⟩,⟨(R Z986 u81 81),Z1755,Z2651,Z3716⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
