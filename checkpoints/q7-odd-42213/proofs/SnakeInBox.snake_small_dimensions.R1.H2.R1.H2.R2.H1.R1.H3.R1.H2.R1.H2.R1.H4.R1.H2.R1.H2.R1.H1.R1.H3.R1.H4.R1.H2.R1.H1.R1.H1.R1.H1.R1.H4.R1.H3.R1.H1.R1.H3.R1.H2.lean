import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s2695589 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 14362001475) (lf 155653) (lf 155653)) (lf 1532077) (lf 5302181903) (lf 3416479)) (node (lf 42333143932933) (lf 8855301943827497320616) (lf 2072801) (lf 3293515)) (node (lf 1543675913) (lf 106115557187741) (lf 66527500754985) (lf 3383707)) (node (lf 303139) (lf 1597507) (lf 811091) (lf 14362632278))) (node (node (node (lf 4630585349) (lf 125358687682646) (lf 4630585349) (lf 4630585349)) (lf 12684992677) (lf 12396716465226540220432) (lf 3178789)) (node (lf 44533509398543) (lf 101167217803412) (lf 6376054815) (lf 3318163)) (node (lf 981886983818403986) (lf 35738356244511) (lf 68727060930637) (lf 125353990062096)) (node (lf 99517413531813) (lf 15369543813) (lf 2039929) (lf 100066832859176))) (node (node (node (lf 4764803079) (lf 131956697071716) (lf 4764803079) (lf 4764803079)) (lf 12819243183) (lf 5839151123) (lf 3375413)) (node (lf 1946329107) (lf 106115288719529) (lf 15101321377) (lf 3506535)) (node (lf 8191210140627843104910) (lf 106115691405471) (lf 7449927759) (lf 126454307012636)) (node (lf 56628540203047) (lf 13960265924) (lf 1711436585663037500) (lf 117659824472116))) (node (node (lf 1140924423) (lf 91882494649641645491191824) (lf 794711) (lf 3440961)) (node (lf 3691175955) (lf 35738222026781) (lf 15369535652) (lf 3408249)) (node (lf 53330676293661) (lf 141300197744825) (lf 13577312605488242360368) (lf 15771877406)) (node (lf 10920940888539839889416) (lf 1053962173398220994) (lf 141304224555201) (lf 12214689846)))) (node (node (node (node (lf 1106053) (lf 15301640259) (lf 1106053) (lf 1106053)) (lf 1532067) (lf 14966972615) (lf 3383707)) (node (lf 918828892453707908) (lf 3557187603) (lf 2072781) (lf 3211601)) (node (lf 188425) (lf 106115557138605) (lf 66528037642281) (lf 3506559)) (node (lf 1351843) (lf 811075) (lf 8389599349) (lf 15302156388))) (node (node (node (lf 9463472261) (lf 131955757547606) (lf 9463472261) (lf 9463472261)) (lf 1433647) (lf 132506252353743) (lf 3375401)) (node (lf 7674638256168252850316) (lf 34638307680295) (lf 123710025195679) (lf 3539297)) (node (lf 10478020867438799912972) (lf 4362592311) (lf 139104396091621) (lf 86871887822876)) (node (lf 125905424130181) (lf 12027664488512300269574) (lf 1024123) (lf 117659019165736))) (node (node (node (lf 4765048839) (lf 131956831289446) (lf 4765048839) (lf 4765048839)) (lf 1450033) (lf 1605780) (lf 3506485)) (node (lf 3556941829) (lf 136902151184565) (lf 141302345375905) (lf 3375473)) (node (lf 2214846493) (lf 105015911309471) (lf 132507192058031) (lf 138548935098396)) (node (lf 96218610196615) (lf 13960265864) (lf 140754468831420) (lf 12080472116))) (node (node (lf 2751602697) (lf 132504104607919) (lf 1794139) (lf 3195205)) (node (lf 3691175943) (lf 68723570860061) (lf 61029942616103) (lf 3506553)) (node (lf 88521357631633) (lf 106115557171361) (lf 1153054011731837136) (lf 11274616867)) (node (lf 97318121808009) (lf 14027432133) (lf 141303419248833) (lf 138550679928886)))) (node (node (node (node (lf 1204359) (lf 1925187) (lf 1204359) (lf 1204359)) (lf 4094042157) (lf 14966972559) (lf 3408153)) (node (lf 9961593105863934074886) (lf 11363464594523139899412) (lf 1826911) (lf 3359063)) (node (lf 32437673631771) (lf 139101174472877) (lf 876643) (lf 10939924496)) (node (lf 55528357437477) (lf 1459208065340948484) (lf 8389566517) (lf 1925283))) (node (node (node (lf 10000375941) (lf 126458870415456) (lf 10000375941) (lf 10000375941)) (lf 4228243495) (lf 16174948557) (lf 3522857)) (node (lf 1543675923) (lf 1396146124410372118) (lf 122610245099679) (lf 3424613)) (node (lf 12684861581) (lf 4228341815) (lf 9298240007368015970476) (lf 98966515908636)) (node (lf 6641602578041397330052) (lf 15503909063) (lf 1007675) (lf 15771959336))) (node (node (node (lf 13355786375) (lf 16108052592) (lf 13355786375) (lf 13355786375)) (lf 62126769446959) (lf 6376054855) (lf 3424567)) (node (lf 12147925139) (lf 1116998273120780456) (lf 1876069) (lf 3482023)) (node (lf 2214846481) (lf 1581121) (lf 1076488969238724782) (lf 98966650126366)) (node (lf 100617059360903) (lf 1679555) (lf 210014908956734) (lf 138550545711156))) (node (node (lf 11342520455) (lf 106114751766673) (lf 1827035) (lf 3211591)) (node (lf 47832447049751) (lf 35738221912093) (lf 13208337187768711561254) (lf 3375485)) (node (lf 123705863954577) (lf 106115288670369) (lf 1153054011731607728) (lf 12214255651)) (node (lf 828759099802173604) (lf 15906480325) (lf 3162371) (lf 123158187999296)))) (node (node (node (node (lf 1597587) (lf 16644595832) (lf 1597587) (lf 1597587)) (lf 7315365933) (lf 62127843434513) (lf 3490077)) (node (lf 113810124955783) (lf 11363716799950764670996) (lf 6510338079) (lf 3211609)) (node (lf 102815008792731) (lf 139100905971869) (lf 1941613) (lf 9664225296)) (node (lf 55528894341157) (lf 1876165) (lf 2039991) (lf 16644333688))) (node (node (node (lf 13221798021) (lf 136354475212896) (lf 13221798021) (lf 13221798021)) (lf 7449600047) (lf 16174948497) (lf 3309867)) (node (lf 10403094675) (lf 855785096552431766) (lf 1843297) (lf 3359079)) (node (lf 88521357582479) (lf 4228309023) (lf 62129856897103) (lf 13087506460)) (node (lf 56628003282983) (lf 8486466157489704943750) (lf 14020088513050675347516) (lf 100067638165556))) (node (node (node (lf 11208417415) (lf 136355548954736) (lf 11208417415) (lf 11208417415)) (lf 62126769446953) (lf 52232641372183) (lf 3211583)) (node (lf 12147925125) (lf 12685107355) (lf 107598678058756990325784612) (lf 3473779)) (node (lf 4362346525) (lf 1441187619047604256) (lf 62129856716849) (lf 117658348077086)) (node (lf 26940786663461) (lf 1794255) (lf 141304224751841) (lf 117659958689846))) (node (node (lf 756683911430455428) (lf 132504104607913) (lf 15101288605) (lf 3162443)) (node (lf 118208171532423) (lf 68723570810925) (lf 66527500755045) (lf 3473789)) (node (lf 123708011454609) (lf 9445602264933595545760) (lf 958547) (lf 1597475)) (node (lf 828759099802157192) (lf 5436465223) (lf 3252619) (lf 15772155968))))) (node (node (node (node (node (lf 286725) (lf 14362894422) (lf 286725) (lf 286725)) (lf 1925293) (lf 14027448519) (lf 3449251)) (node (lf 86321394720901) (lf 8855301943827497320592) (lf 1843357) (lf 3342667)) (node (lf 188437) (lf 139101174472891) (lf 66528037642341) (lf 3408255)) (node (lf 319523) (lf 565315) (lf 811059) (lf 15033172003))) (node (node (node (lf 2483200005) (lf 126458199326806) (lf 2483200005) (lf 2483200005)) (lf 11611185293) (lf 15101206735) (lf 3227941)) (node (lf 97317584773257) (lf 103366241058964) (lf 6375989279) (lf 3375457)) (node (lf 1286173) (lf 4362592315) (lf 68727060930605) (lf 15771762704)) (node (lf 95119098552453) (lf 1630279) (lf 206716307144808) (lf 105564391079976))) (node (node (node (lf 4764852231) (lf 136354743648356) (lf 4764852231) (lf 4764852231)) (lf 16040468655) (lf 6107586579) (lf 3391797)) (node (lf 3556941843) (lf 136902151184567) (lf 17248821457) (lf 3539303)) (node (lf 8191210140627843072142) (lf 106115691372719) (lf 7449927727) (lf 15771861020)) (node (lf 56628540137479) (lf 114362498449544) (lf 141304224653501) (lf 123157382692916))) (node (node (lf 2751537159) (lf 106114751783081) (lf 991319) (lf 3473729)) (node (lf 2080563207) (lf 68723839311931) (lf 129757741613220) (lf 3424633)) (node (lf 4362346513) (lf 106115691323553) (lf 13577312604388730732592) (lf 131951999451166)) (node (lf 10920940892388331929608) (lf 5436448837) (lf 141303956250849) (lf 15772074038)))) (node (node (node (node (lf 1204357) (lf 15302418532) (lf 1204357) (lf 1204357)) (lf 1925307) (lf 16040714439) (lf 3178761)) (node (lf 17043571204103) (lf 3959873587) (lf 1679517) (lf 3293521)) (node (lf 270357) (lf 106115557138589) (lf 1925227) (lf 3539327)) (node (lf 1368227) (lf 1614019) (lf 8121131109) (lf 15435874339))) (node (node (node (lf 10000343173) (lf 136353804124246) (lf 10000343173) (lf 10000343173)) (lf 3288719399) (lf 123709085573265) (lf 3408169)) (node (lf 7674638256168252850312) (lf 34638307581975) (lf 123710025162959) (lf 3342691)) (node (lf 86322065875085) (lf 35738356146207) (lf 132507057823949) (lf 10469269532)) (node (lf 99517413499013) (lf 14430101703) (lf 8389615707) (lf 123156577386536))) (node (node (node (lf 9597689991) (lf 136354877866086) (lf 9597689991) (lf 9597689991)) (lf 35737416622121) (lf 1761367) (lf 3522869)) (node (lf 29139004465157) (lf 136901614280873) (lf 1153045214564843680) (lf 3408241)) (node (lf 18144022470673) (lf 105015642808479) (lf 132507191861423) (lf 10603487262)) (node (lf 100616656707719) (lf 13960249480) (lf 8255168575) (lf 15772057652))) (node (node (lf 9740061023700435124228) (lf 132503030849681) (lf 6376087635) (lf 3227973)) (node (lf 5838659591) (lf 35738221977645) (lf 61029808365607) (lf 3539321)) (node (lf 106113677910173) (lf 141300197728441) (lf 1153054011731837104) (lf 11275624488)) (node (lf 101716168319113) (lf 1712333) (lf 1157563659344281792) (lf 12885450816)))) (node (node (node (node (lf 1335431) (lf 16107044931) (lf 1335431) (lf 1335431)) (lf 7315267629) (lf 8781650092566125265038) (lf 3490073)) (node (lf 87420906365063) (lf 11363716799950764785700) (lf 6510338139) (lf 3424599)) (node (lf 50029859676187) (lf 139101174472861) (lf 1007723) (lf 92368640737296)) (node (lf 29139809902597) (lf 1679557) (lf 7852564533) (lf 16107044899))) (node (node (node (lf 11074117765) (lf 15033262176) (lf 11074117765) (lf 11074117765)) (lf 3154436111) (lf 123709085556881) (lf 3162411)) (node (lf 1812111379) (lf 1396149973036613654) (lf 122609976598687) (lf 3457381)) (node (lf 1302559) (lf 4228341791) (lf 9298226494919463764140) (lf 100066027552796)) (node (lf 8412490009117514285188) (lf 14430036103) (lf 8255135803) (lf 131952670539816))) (node (node (node (lf 10134610055) (lf 16643981419) (lf 10134610055) (lf 10134610055)) (lf 62125695672361) (lf 6376054807) (lf 3473719)) (node (lf 99516339626117) (lf 4228358203) (lf 59930430971941) (lf 3359091)) (node (lf 4362346527) (lf 35738356260913) (lf 1974385) (lf 100066161770526)) (node (lf 8486285992611741450374) (lf 1794253) (lf 210014103650366) (lf 105565330604086))) (node (node (lf 9731907717) (lf 132504104607917) (lf 1794203) (lf 3227975)) (node (lf 100615985488019) (lf 68723839311917) (lf 13208364209366475784230) (lf 3391869)) (node (lf 123708011454623) (lf 141300197695665) (lf 1153054011597390000) (lf 12215148598)) (node (lf 792726454291169416) (lf 1941709) (lf 3187075) (lf 125357211287616)))) (node (node (node (node (lf 873787397950718084) (lf 16912449603) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879686309) (lf 62128917192781) (lf 3522845)) (node (lf 113811198697607) (lf 101716973625493) (lf 6376087639) (lf 3391835)) (node (lf 120407194837147) (lf 9298023808194401632412) (lf 68727060930661) (lf 13087408144)) (node (lf 55528894275589) (lf 1613957) (lf 1892567) (lf 16912449571))) (node (node (node (lf 1105927) (lf 138553498501216) (lf 1105927) (lf 1105927)) (lf 7449468943) (lf 132506252353681) (lf 3326251)) (node (lf 10403111059) (lf 106115288719541) (lf 6510338129) (lf 3408231)) (node (lf 7010483411371519295630) (lf 4228243487) (lf 62129856897071) (lf 117658213859356)) (node (lf 30239321546759) (lf 13356277897) (lf 1711436586065756220) (lf 105565196386356))) (node (node (node (lf 13355901063) (lf 138554572243056) (lf 13355901063) (lf 13355901063)) (lf 62125695639569) (lf 12617996332616565440534) (lf 3350935)) (node (lf 810733704834072708) (lf 12819325083) (lf 107598678076771388835266596) (lf 3539315)) (node (lf 6509830173) (lf 1441187618913386528) (lf 62129722695729) (lf 123155906297886)) (node (lf 57727649128485) (lf 1925327) (lf 141304224751809) (lf 123157516910646))) (node (node (lf 15944059559941) (lf 132503030800529) (lf 2072795) (lf 3195211)) (node (lf 819742003734659206) (lf 68723570810909) (lf 57731273498665) (lf 3506557)) (node (lf 864779649745649808) (lf 9445602264933595480224) (lf 958515) (lf 1335363)) (node (lf 10994736881380318609442) (lf 6376005711) (lf 3293443) (lf 131954281152576))))) (node (node (node (node (node (lf 286727) (lf 15033172035) (lf 286727) (lf 286727)) (lf 1532079) (lf 14966989007) (lf 3514795)) (node (lf 95118293082253) (lf 3691421747) (lf 16980385997) (lf 3391821)) (node (lf 2214780937) (lf 103916399665309) (lf 62129454227497) (lf 3441023)) (node (lf 417827) (lf 581699) (lf 679987) (lf 15033720928))) (node (node (node (lf 4630683653) (lf 14362173526) (lf 4630683653) (lf 4630683653)) (lf 15906218149) (lf 16174948559) (lf 3309861)) (node (lf 6493974569610265067656) (lf 846777897163456660) (lf 105784551419033653416149022) (lf 3490145)) (node (lf 85835946946058649289785356) (lf 35738356211759) (lf 68726792429645) (lf 131951059927056)) (node (lf 99517145063557) (lf 56630687948871) (lf 17249018041) (lf 11274838056))) (node (node (node (lf 2617434119) (lf 138553766936676) (lf 2617434119) (lf 2617434119)) (lf 11745419407) (lf 12470404365078690807826) (lf 3424565)) (node (lf 1946329093) (lf 136901614297257) (lf 15101206689) (lf 3285391)) (node (lf 8191210140077751713934) (lf 106115691372703) (lf 110620845065368920025317422) (lf 131951865233436)) (node (lf 88858040197222780681601030) (lf 114362498449544) (lf 17249050813) (lf 125356405981236))) (node (node (lf 1140924421) (lf 132503030849705) (lf 991329) (lf 3522881)) (node (lf 3691241495) (lf 33539064504349) (lf 129757741613220) (lf 3449251)) (node (lf 6509830161) (lf 141300197744817) (lf 141303419363505) (lf 136350046027806)) (node (lf 10920940892388331913224) (lf 7315497029) (lf 141303956250817) (lf 131953610063926)))) (node (node (node (node (lf 1335429) (lf 15435874371) (lf 1335429) (lf 1335429)) (lf 1053944579064430754) (lf 13893165199) (lf 3326223)) (node (lf 25840603766799) (lf 3691405331) (lf 2072733) (lf 3227987)) (node (lf 1261025489326342152) (lf 139101174472885) (lf 893035) (lf 85771570872336)) (node (lf 1351717) (lf 1630403) (lf 8121131061) (lf 15436374118))) (node (node (node (lf 11074084997) (lf 138552827412566) (lf 11074084997) (lf 11074084997)) (lf 4228259887) (lf 132505178595473) (lf 3424553)) (node (lf 7674638256168252833928) (lf 1396149973036711974) (lf 123710025162911) (lf 3375461)) (node (lf 12684861595) (lf 4362592303) (lf 139104396091565) (lf 10940022812)) (node (lf 125906229502117) (lf 15503843527) (lf 8389615675) (lf 125355600674856))) (node (node (node (lf 10134560903) (lf 138553901154406) (lf 10134560903) (lf 10134560903)) (lf 26941189333009) (lf 6376054867) (lf 3359031)) (node (lf 99516339626131) (lf 136902151184553) (lf 6913040483) (lf 3441009)) (node (lf 35736342749213) (lf 864796144299327662) (lf 131407143362735) (lf 10940039198)) (node (lf 127005875314855) (lf 12175328519692063703106) (lf 210014909087838) (lf 131953475846196))) (node (node (lf 92918464454791) (lf 106114751766697) (lf 6376087579) (lf 3293509)) (node (lf 5838921751) (lf 35738221977629) (lf 13208364209916567371846) (lf 3187075)) (node (lf 123705863954589) (lf 106115557105825) (lf 1085498367919390896) (lf 12080021539)) (node (lf 101716705222793) (lf 15906513101) (lf 1157563659344150720) (lf 13087801408)))) (node (node (node (node (lf 1597575) (lf 16107724912) (lf 1597575) (lf 1597575)) (lf 4094009381) (lf 1712209) (lf 3522841)) (node (lf 96217938927759) (lf 11363716799950764785684) (lf 6510338135) (lf 3490135)) (node (lf 10404369013426501148690) (lf 103915996946589) (lf 1941739) (lf 100065222246416)) (node (lf 55528894308389) (lf 15369609413) (lf 2040039) (lf 16107462768))) (node (node (node (lf 11074183301) (lf 15772418144) (lf 11074183301) (lf 11074183301)) (lf 7449468967) (lf 16175079633) (lf 3195179)) (node (lf 5570207763) (lf 11437260579116744491030) (lf 1008928926708908190) (lf 3506533)) (node (lf 86441664369572614550798358) (lf 34638307647519) (lf 1957999) (lf 105563585773596)) (node (lf 1368103) (lf 15503777927) (lf 2072701) (lf 136350717116456))) (node (node (node (lf 11208351879) (lf 16644923512) (lf 11208351879) (lf 11208351879)) (lf 62126769446957) (lf 5839052823) (lf 3506487)) (node (lf 10537312389) (lf 4094124083) (lf 107598678076773038304280644) (lf 3391859)) (node (lf 6509830175) (lf 1441187619047702576) (lf 62129856946281) (lf 105563719991326)) (node (lf 8486322024707295297670) (lf 1925325) (lf 1720442135247568958) (lf 12214362166))) (node (node (lf 11342520453) (lf 132503030833297) (lf 1843419) (lf 3293511)) (node (lf 118208171532435) (lf 68723839311901) (lf 130857387475110) (lf 3416479)) (node (lf 123705863938193) (lf 7121298999747529801888) (lf 1007733) (lf 12885426211)) (node (lf 828755251310133384) (lf 1679501) (lf 3195139) (lf 126456722931776)))) (node (node (node (node (lf 1409359877) (lf 16913031292) (lf 1409359877) (lf 1409359877)) (lf 11879686285) (lf 62128917192721) (lf 3490079)) (node (lf 113811198828687) (lf 103366442524836) (lf 6376087583) (lf 3211615)) (node (lf 120407194820755) (lf 1564735) (lf 62129722662989) (lf 117657408552976)) (node (lf 88253503491431971867082756) (lf 15369543813) (lf 1892535) (lf 16912769148))) (node (node (node (lf 1006706695) (lf 126459138850916) (lf 1006706695) (lf 1006706695)) (lf 91277957943850287122137102) (lf 8855446076609906966672) (lf 3457327)) (node (lf 84672462880915) (lf 101717107974313) (lf 1585320401457250336) (lf 3424615)) (node (lf 8191075032088930599054) (lf 96111964126363120197550110) (lf 7584211023) (lf 123155772080156)) (node (lf 56628540153895) (lf 14027382921) (lf 1711436586065690684) (lf 12080144436))) (node (node (node (lf 13356032135) (lf 138555109113976) (lf 13356032135) (lf 13356032135)) (lf 62126769446929) (lf 122060220711062) (lf 3375425)) (node (lf 1237015) (lf 104466222637210) (lf 15839568068) (lf 3252619)) (node (lf 35736342732817) (lf 106115691421857) (lf 13577312605488510992464) (lf 125354929586206)) (node (lf 10920688686960707141640) (lf 1794243) (lf 141304224686305) (lf 125356540198966))) (node (node (lf 24740957921293) (lf 132504104607889) (lf 1794205) (lf 3244363)) (node (lf 963857191810515078) (lf 68723570745373) (lf 66528037642343) (lf 3539325)) (node (lf 1008894837821505680) (lf 9445602264933327044768) (lf 1007715) (lf 1597603)) (node (lf 1433773) (lf 5436465167) (lf 3326211) (lf 136352327729216))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15033983072) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1925295) (lf 16040730831) (lf 3547567)) (node (lf 112710479126669) (lf 3959857203) (lf 16980385949) (lf 3178833)) (node (lf 270359) (lf 139100906021045) (lf 66527500738601) (lf 3473791)) (node (lf 811043) (lf 680003) (lf 13651140117477859147826) (lf 15301640227))) (node (node (node (lf 4630814725) (lf 15772336214) (lf 4630814725) (lf 4630814725)) (lf 15906349229) (lf 14027448465) (lf 3227943)) (node (lf 7674566190327676371080) (lf 1499191) (lf 123710025195735) (lf 3514795)) (node (lf 10478020867438799962132) (lf 35738356211743) (lf 68726792429613) (lf 136349106503696)) (node (lf 125906229469349) (lf 56630687883271) (lf 17181909176) (lf 13087604776))) (node (node (node (lf 4764917767) (lf 15772467302) (lf 4764917767) (lf 4764917767)) (lf 8781505959783715618958) (lf 1613973) (lf 3473717)) (node (lf 3557007381) (lf 106115288703145) (lf 17248821409) (lf 3342703)) (node (lf 1318945) (lf 106115691307167) (lf 132507192058063) (lf 136349911810076)) (node (lf 100617059377319) (lf 13289160840) (lf 16980484285) (lf 126455917625396))) (node (node (lf 2751537157) (lf 106114751783057) (lf 189124053827670) (lf 3547567)) (node (lf 5838725143) (lf 68723570860085) (lf 1892455) (lf 3473785)) (node (lf 6510092321) (lf 106115557171377) (lf 141303419347153) (lf 138549069316126)) (node (lf 101716705222821) (lf 12249124497688531337228) (lf 141303956119745) (lf 136351656640566)))) (node (node (node (node (lf 1597573) (lf 15436636262) (lf 1597573) (lf 1597573)) (lf 3288703013) (lf 16040845519) (lf 3375385)) (node (lf 43432789811215) (lf 1482805) (lf 1135030266031079580) (lf 3277139)) (node (lf 17044376608787) (lf 106115557073053) (lf 909419) (lf 86871082516496)) (node (lf 29140078370853) (lf 1613893) (lf 8389566565) (lf 1925155))) (node (node (node (lf 13221568645) (lf 125359358771296) (lf 13221568645) (lf 13221568645)) (lf 7449485359) (lf 15101206733) (lf 3457321)) (node (lf 1204243) (lf 1396149973036711958) (lf 123710025097375) (lf 3391845)) (node (lf 10537312397) (lf 4362592287) (lf 8855504637150434525356) (lf 92369446043676)) (node (lf 125906229436549) (lf 13893165191) (lf 1007707) (lf 126455112319016))) (node (node (node (lf 11208302727) (lf 16107044971) (lf 11208302727) (lf 11208302727)) (lf 62125695688745) (lf 5839151175) (lf 3408183)) (node (lf 10537312403) (lf 864792845495992488) (lf 106993846205060452603936802) (lf 3457393)) (node (lf 53328528793629) (lf 860289795624386718) (lf 1080995317913600174) (lf 92369580261406)) (node (lf 127004935774343) (lf 1695949) (lf 210014909087806) (lf 136351522422836))) (node (node (lf 9731907719) (lf 97318390276241) (lf 12765696389844703002650) (lf 3342661)) (node (lf 47832446984211) (lf 68723839311925) (lf 13208364209916567371814) (lf 3219847)) (node (lf 106113677910161) (lf 141300197728433) (lf 9445818464107209818288) (lf 12080930868)) (node (lf 6789194545579406164104) (lf 1679557) (lf 1157563658807279808) (lf 117660629778496)))) (node (node (node (node (lf 1335443) (lf 16643981379) (lf 1335443) (lf 1335443)) (lf 7315234853) (lf 62128917192783) (lf 3244315)) (node (lf 113810124972175) (lf 11363716796102272647188) (lf 6510338127) (lf 3539287)) (node (lf 87421711769747) (lf 139100905971885) (lf 1958123) (lf 105562780467216)) (node (lf 55528088969221) (lf 13758931077) (lf 2040023) (lf 16643981347))) (node (node (node (lf 13221666949) (lf 131956428636256) (lf 13221666949) (lf 13221666949)) (lf 4228243471) (lf 15101206673) (lf 3244331)) (node (lf 10134659219) (lf 12819292327) (lf 1004422578034032798) (lf 3539301)) (node (lf 86441664369572614550765582) (lf 4228309039) (lf 7584211047) (lf 10469531676)) (node (lf 30239724216359) (lf 118211393151111) (lf 1711436586065756268) (lf 138549740404776))) (node (node (node (lf 13355835527) (lf 16913358972) (lf 13355835527) (lf 13355835527)) (lf 35737416572945) (lf 52232641470535) (lf 3522871)) (node (lf 12147990677) (lf 8254906427) (lf 107598678076773038304280612) (lf 3424627)) (node (lf 2214830097) (lf 1441187619047702560) (lf 62129856946225) (lf 10603749406)) (node (lf 1384489) (lf 1695939) (lf 141304224751857) (lf 13087719478))) (node (node (lf 11342585993) (lf 106114751733905) (lf 16980386011) (lf 3342663)) (node (lf 100615985488007) (lf 33538661785629) (lf 62129454243941) (lf 3441021)) (node (lf 123708011454621) (lf 9445602264933595545776) (lf 958563) (lf 12886237248)) (node (lf 828759099802173576) (lf 1695823) (lf 3227907) (lf 12885778496)))) (node (node (node (node (lf 2483101701) (lf 123159664394326) (lf 2483101701) (lf 2483101701)) (lf 15906250925) (lf 12396644407632502292496) (lf 3522847)) (node (lf 783713206245908614) (lf 103366442524820) (lf 6376054863) (lf 3244383)) (node (lf 981871590655615122) (lf 35738356244535) (lf 62129722662957) (lf 123154966773776)) (node (lf 88255274378863047984037892) (lf 15369609413) (lf 1761463) (lf 98967321215016))) (node (node (node (lf 1543577607) (lf 15772450916) (lf 1543577607) (lf 1543577607)) (lf 11879702695) (lf 6107619411) (lf 3178801)) (node (lf 1220629) (lf 136901614297269) (lf 17248821471) (lf 3457383)) (node (lf 8191210140627843104918) (lf 106115691405495) (lf 7584210991) (lf 125354795368476)) (node (lf 56627600613383) (lf 14027366537) (lf 14020088513050675347516) (lf 13087703092))) (node (node (lf 1122313) (lf 91882494582086001678942224) (lf 8120967255) (lf 3408193)) (node (lf 2080563219) (lf 1548349) (lf 15839568036) (lf 3375481)) (node (lf 53328528777233) (lf 141300197744829) (lf 13577312605488510992432) (lf 126454441230366)) (node (lf 10920940892388331929636) (lf 1925339) (lf 141304224686273) (lf 126456051843126))) (node (node (lf 42333143965709) (lf 7084346957107568115856) (lf 1843405) (lf 3260747)) (node (lf 2214780949) (lf 106115557187765) (lf 62129454243881) (lf 3359103)) (node (lf 1335331) (lf 9445602263833815416992) (lf 1007667) (lf 14362001443)) (node (lf 1417379) (lf 7449731143) (lf 3350935) (lf 138551351017536))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x34c0d583150549 0x21862d485d090bf 0x1bd435748638672 0x1932432c6cb0d5f) (w 0x126443148678e02 0x21ae37a86f290d3 0x7ec19b81b70559 0x17e43108637033e)) (q (w 0x1c2f885f70be6 0x21be29b85ce90db 0x1744438c57f055d 0x1814382865510e7) (w 0x180e34986950c06 0x1a4e25784a907c1 0x3c443ac285055d 0x21e638086fe90ef))) (q (q (w 0x7ac14f487b8de2 0xeac22e487d8546 0xe6c224487f8956 0x1b2a441c0d91103) (w 0x15742db888590d6 0x22260638294910f 0x15e62c2857905da 0x222e2ed85d90fe1)) (q (w 0x222c41d85e70ffd 0x1ffc0b98766911b 0xd1c106488f9076 0x133427643418682) (w 0x1bfc38086de868f 0x1d940b987fc9123 0x1bd432f48939072 0x225e16685a6912b)))) (q (q (q (w 0x1a8a44cc6ef0cf5 0x161a44dc6ff0e02 0x1742369c6090da6 0x227632e86090dfe) (w 0x1582322c6e50c89 0x219c320489f89fa 0x228e2d387e69143 0x190a352c6a70d49)) (q (w 0x16a42e648a5912a 0x22a600e8296914f 0x832455c5a90b9d 0x6240d081a7107e) (w 0x22be1d9845c915b 0x16a4458c3290ba1 0x22d616585a69167 0x20ba45bc7010cb9))) (q (q (w 0x10d41e448b989f2 0x182432e83589177 0x1bc245ec5cf0dfe 0x219c32e48bf8e02) (w 0x230e136820c9183 0x8ce11b82330559 0xab211bc32906b1 0xa1414b48c58c9a)) (q (w 0x23262bf85cc918f 0xa4614c857b0521 0x1ae414cc7010d91 0x15fc2e748cb8ac2) (w 0x18163028618919b 0xf3431c86a10d01 0x34414f461983f6 0x233e1d9801a8d03))))) (q (q (q (q (w 0x18ee0fd85ff0c75 0x234632186f50dc1 0x226e25e889b10c5 0xf22469c5370ba5) (w 0x8321f4c3c707d2 0x1bd432148d58436 0x1e6440c801a91af 0x23660e382b89033)) (q (w 0x221a46dc8b70dfd 0x16a428d853709ee 0x233e1c688ce91bb 0x237e0c4818b03e9) (w 0x1984470c6e50dc5 0x1ae2472c5a311c7 0x23a635688e78e02 0x1742475c5af0ba1))) (q (q (w 0x18e40fd48ed8afe 0xa6614c86fe8c73 0x17a42b846ff8b9e 0x23c61f8856891df) (w 0x102423883ef07c1 0x9e42b848f38996 0xabc300864e91eb 0x163446382850c86)) (q (w 0x23e613c81f691ef 0xd5a47dc3290565 0x191437b48fd9182 0xbec2dd82950c8b) (w 0x23fe2d48591018e 0x1b9437b4901850a 0x241632285ba9207 0xca41ab49078522)))) (q (q (q (w 0x190c300865f1213 0x16ea485c285052a 0x57c25e490d8b52 0x243e2d485b882bf) (w 0xab2488c6f10b75 0x182432689138652 0xca447e82ac922b 0x225644a86f2922f)) (q (w 0x1b94330491986ae 0x181c34b491b8c5a 0x197248ec65708b6 0x138248ac237122a) (w 0x1b94328491f8732 0x174415686518e0a 0x18dc36e85f69243 0x8942984923800e))) (q (q (w 0x7e2492c4dd09c2 0x249e298821f044a 0x18b218bc3170419 0xc1c18b462d8dca) (w 0x180437985ba860f 0xa4a494c2f5062f 0x1bcc2dc492b850a 0x231630488c4925b)) (q (w 0xab2497c5830559 0xb6c1a64931850a 0x17f21a6c143027a 0x1a9c34a45fd8bfe) (w 0x1a56066829e8bff 0x24c2499c5a90b6d 0xca449049358652 0x24de48c85ba9243)))))) (q (q (q (q (q (w 0x24e614a88a506ad 0x24ee2b8821f0ad1 0x16e249ec5690a66 0x148c2dc493f912a) (w 0x24b6300892c9283 0x18524a1c5570b71 0xc3c1a046158c0e 0x25160b5837f06fa)) (q (w 0x17de2fc85f7000d 0x15b209fc119027d 0xf942db45f98a32 0x18c63038630928f) (w 0x192a4a4c6070cad 0x248c0fd46078c0e 0x248e28c85b68c97 0x7ea4a5c1ad0539))) (q (q (w 0x15f426a46378c6e 0x19f633e83cc929b 0x8324a7c2ff0419 0x1b3a182c315060a) (w 0x1abc31546cf8da2 0x254e110829e92a3 0xaca4aac57f1161 0x17c4003495781ca)) (q (w 0xce44ab45f18be6 0x18be368862e8be7 0xd5a4acc0690e39 0x1bcc486495b85ea) (w 0x242432f895d8c02 0x1fbc16187d892bf 0x1a4645b869092c3 0x24da45bc3a109c1)))) (q (q (q (w 0x16a448b83290af6 0x182432682b092c7 0x193604280a88c13 0xa544b2c57f0b75) (w 0x180432186f312cf 0x17e612485f88c03 0x2f213ac2750151 0x16a42de4643822e)) (q (w 0x1bec32489668b7b 0x1c0431446f38b22 0x1c062eb85708df7 0x16da4b3c0b90279) (w 0xbe42dc49698a36 0x226434e496b8a46 0x95c1ad469d879a 0x253e184894e9133))) (q (q (w 0x25b62e682990abd 0xaca4b7c8a10529 0x137a4b8c3591182 0xd6a4b9c4e107e2) (w 0x17424bac2f502b2 0x135a4bbc4a1065e 0x1bfc2af49798b06 0x25ee04a80aa8dff)) (q (w 0x18624bec5370b99 0x1c124bfc1110226 0x2407e49818dca 0x240c35840fd8016) (w 0x26162be85b69307 0x261e1868857129d 0xc06180830f0419 0x13bc2dc88bf0d71))))) (q (q (q (q (w 0x19a2187c4cd0a36 0x163c18746698dde 0x8040d9829c861f 0x15042a18618917f) (w 0x157c37286cc9313 0x6d427746cd8d7a 0x1b3636684ee9317 0x14dc187498d8a36)) (q (w 0x14dc4c6430f8b52 0x1284431498d899a 0x17542bf82b4931f 0x1b9436887050ca6) (w 0x157a4c8c6bd0d7e 0x14dc276486590ca 0x265629b855e9327 0x199c2c186570569))) (q (q (w 0x263c4c8870b09de 0xad619c80f10942 0x1ac232bc99109dd 0x260c26b46b18dca) (w 0x163c29381910b7e 0x1ad635386b49323 0x1d424c0c9810d79 0x1a4e3df87cb0d26)) (q (w 0xde41bf82730681 0x1afe36886be932f 0x26424ccc4290995 0x12ac265499185fa) (w 0x1bec35c499b8852 0x1bee046897e8d73 0x43c045808d0c95 0x52c09a81370222)))) (q (q (q (w 0x23628d85b88117 0x169a359c6d10d65 0x9c41a0499d8bc6 0x8324cfc37906fe) (w 0xdfc19f834304e6 0x240c37149a186f2 0x240e29485c88dc7 0x23524d1c53709dd)) (q (w 0x22142b142418482 0x17f400348d58b6e 0x23562d488d48bfb 0x269616f831d06f1) (w 0x21024d3c269129d 0x253a4d4c5090a0e 0x26ae1bf837d0686 0x50a15ac5370569))) (q (q (w 0x24c05549ad812a 0x816102831a935f 0x13ba4d8c1af0541 0x254c15049b3899a) (w 0x1c242ff845a92a7 0x19963338664936b 0x104a4dbc4cd09e1 0xe640d949b9812e)) (q (w 0x184a4ddc2a10892 0xd041be46b58d6a 0x1b9435e49bd82e6 0x14ac1ca84dc8d7b) (w 0xc44181820c8a57 0xc46333861e8607 0x25da30fc3b51175 0xbd439949778b52))))))) (q (q (q (q (q (q (w 0xbd43a049bf8fd2 0x269c4d049c1909a 0x9cc1bf49a19356 0x128443049a78612) (w 0xcc11181b29357 0x145c2a840338312 0xee61c683b88447 0x74a0eac18b03a9)) (q (w 0x145c2a7418b8316 0x14be28a852e83a7 0x14ca298c5150a61 0x6240d945338a2a) (w 0x6c60c481b08367 0x712120c1890481 0xe1c22241c58306 0xea61c283a8888b))) (q (q (w 0xe420cec1810339 0x143c2a243918706 0x133e28884ce8a8b 0x231a0cfc181033d) (w 0xe2c479454f8b1a 0x231e28a89268aa3 0x267a45fc209117d 0x13dc4c648f382de)) (q (w 0xc3e27b830e924f 0x21b24c4c50f1311 0x17ec003486d8302 0x1e2fa80068bf7) (w 0x7ea2fac63303f5 0x18f411e41fb8c6a 0x18ce33c83cc847b 0xf3231ac67b0799)))) (q (q (q (w 0x1a0c1e6463d8cfe 0xf9e34283e6879b 0x111233cc68d0889 0x1a6c23744458d1e) (w 0x133e35584ce88df 0x161a33dc6d50b0d 0x1b6c2c3467f8dae 0x161e36c85868d07)) (q (w 0x11ba1f3c6f507cd 0x1bd433d446f8dea 0x8f6368823c8cf7 0x184a33fc6e50cfd) (w 0x1a9c30e46138d4e 0x186e333861a8c3b 0x18ca2fac6ed0be9 0x1bbc00346338dda))) (q (q (w 0x7ee37781fa800f 0x188a31ac6ef0c69 0x1b7431346238dba 0x199e36e866a8c4f) (w 0x19e2335c6dd0ce5 0x1b1431e46738dba 0x19b6350866c8c7b 0x1a2a33ac6a10ce9)) (q (w 0x1a842fd46798d42 0x183632d860c8bf7 0x6a1ebc3d70035 0x1de400d438b8716) (w 0xe061c0801a8cb7 0x6a1c6c38d0035 0xf7400d43d187a2 0x1a163d3801a87bb))))) (q (q (q (q (w 0x6a345c80b0035 0x207400d468d8fda 0x1a6e40a801a8d1f 0x6a350c8030035) (w 0x203c00d46a78fae 0x1b16403801a8d57 0x6a368c7bf0035 0x1ce400d46d58e36)) (q (w 0x6600c83e08037 0xf8236bc77d07c1 0x541f0400f801e 0xf863c886d6802b) (w 0xe020bfc17f0cb5 0x61c26743818ef6 0x196e3b58684899f 0x1a32342c7890d15))) (q (q (w 0x1e74347468b8eee 0x1a3e3ca869a8d1b 0x1a9a34dc7810d41 0x1e3435546a18ee6) (w 0x1aae3c286c48d4f 0x1b52362c76f0da1 0x1cb400d46d18e22 0x1b56472835a8037)) (q (w 0x1b5e17682ef0e91 0x1b6614482870c95 0x1b6e21a83990795 0xa844a9802d0365) (w 0x5400c88188dbb 0xa4a372c855001e 0x1bdc30386b112f2 0x141428d85b90dfa)))) (q (q (q (w 0x232376c591032a 0x21ac2db408d8b1e 0x146c2d4898f0e06 0x1bd619c88768ddf) (w 0xa142d188d10529 0x168c47183568e23 0x1f1a39cc32f0e37 0xa823bcc7cd0a6e)) (q (w 0x140c424477d834a 0xbd439847a789f2 0x162c42247bf85de 0x163c37747d78b12) (w 0x4d437d81368ddf 0x135a047c137011e 0xa4c2be86470d66 0x6542c985050dda))) (q (q (w 0x12343a346fb8a36 0x1bb42bf86fa8fdb 0x1bee29a85ce8ddb 0x22fc401c0350539) (w 0x21ac4c284d6900f 0x14ba405c58f0d5e 0x172414e83f3044a 0x201e403829e901f)) (q (w 0x99e13882670419 0x13ba40ac0e10bed 0x20762668537037a 0xf3243bc49311d5) (w 0x173245fc4170836 0x14742ae48d18b5e 0x22fc24988d091c7 0x16c431d48d18ab2)))))) (q (q (q (q (q (w 0x21dc2ac88bf0b9e 0x23960de89b28ab3 0xab40cb828b0c95 0x9641ad48eb83c2) (w 0x261607a80bc92f3 0x26360668117822e 0x267e03380630bf9 0x158428e853d0799)) (q (w 0x38415745638ac6 0x6dc31d85fd0516 0x78c0cb81910376 0xa3415749c383ca) (w 0x270a4e3c0e1138b 0x1f9a4cfc9c7133e 0x141442149c38b3e 0xaec14e49c98a12))) (q (q (w 0x14be1f9852e9397 0x158a4e6c585055d 0x158e4cf8877117e 0x13c24e7c21b0365) (w 0x12642e949d1837a 0x3641c049d38672 0xebc1e149d581a2 0x1fb60ad87ec93af)) (q (w 0x267e4a48631133d 0x1b924ecc3ef0dc9 0x17ea4edc4b30962 0x18e408689dd8182) (w 0x65c0c881bb0556 0x18c430a81e503c6 0x15fc38385cc8557 0x6f440e82b10d7e)))) (q (q (q (w 0x166c42549df8a6e 0xaac08489df13c3 0x1e5c4e483370662 0x1d1c421881710a6) (w 0x2782155c949091a 0x1c1435e89df903a 0xaac4cf88bf10ee 0x205c42987971392)) (q (w 0x277a155c4bb1086 0x210c4e482ab0d86 0x14dc465881c8557 0x210c4e482ab13c2) (w 0x13344c942ab8fda 0x20ac15589c28977 0x6434542ab88ca 0x270a45fc00f002a))) (q (q (w 0x15fc15648cb93be 0x20c03980ac933f 0x26be03789ae93bf 0x29604980850149) (w 0x6040c384d70f0d 0x2056074881493c7 0x23442ac83310c75 0x234607282ae8ab3)) (q (w 0x1d924f2c0f9115d 0x1cc40c49e78932 0x11741e480f901ea 0x11ec37283ab084e) (w 0x4d24f4c48913b6 0x15644bf870b0622 0x126419c84170836 0x252443c8872882f))))) (q (q (q (q (w 0x12f42acc6a90d46 0x39419c8499082e 0x94c12789e90eca 0x1fb440b88530f2e) (w 0x12343a3859f0fce 0xaac12d87271056 0x146c26a42ab88ca 0x1aa62d4808c882f)) (q (w 0x16ea289c5130b6d 0x21ce17487ed8b5a 0x26be4ef89af1031 0x277e2c7851b1265) (w 0x232c41549e99086 0x27ae02f810c9197 0x27a437888e71195 0xaac42e89c91086))) (q (q (w 0x3e440c42ab88ca 0x8bc2e748cb81ea 0x14d42b749e9845a 0x9842fa863e93db) (w 0x1084319868684c3 0xe442fe866e8c67 0x27be1c180250d0f 0x19da4f8c2bb053d)) (q (w 0x144426b49f38bfa 0x27d62c184f08a23 0x27de116822b0565 0x782289c50d0a25) (w 0x1fb24fcc1830302 0x11c27849fb85c6 0x8bc11589b2808f 0x27f635986e68457)))) (q (q (q (w 0xe42022c045008d 0x133426a404787c6 0x1446286851093ff 0x782500c32306ad) (w 0x543424a038046 0x792502c00f0032 0x1a32503c19700ce 0x1e744c34a0981b2)) (q (w 0x1fe445f4987861a 0x282e24b85d0917f 0xac2506c5b10b9d 0xfbc2474a0f81ca) (w 0x641c64a118892 0x151636385449427 0x1a6a363c2e31401 0x209c00c800f002a))) (q (q (w 0x28560b489ae9403 0x1b1e4fd88950d8d 0x246e1ac891b03c5 0x1c9a192c1b7064a) (w 0x92412b85730872 0x3444a989ba93f7 0x3e44f349bb9106 0x26ec40c83b308ba)) (q (w 0x1e64248859f05a2 0x14644fd49e79106 0x199443583590b6e 0xca4458870b0e06) (w 0x167c3f385ed0b52 0x12e42da858f13ce 0x2164415884303ae 0x22c623287fd0556)))))))) (q (q (q (q (q (q (q (w 0x11724fdc66506ad 0xf2250bc8cb13b6 0x95c393843900de 0x25541574a198ffa) (w 0x19744aac86710f2 0x1d940728a1906b2 0x26ec40c83b3142e 0x12243f382d10652)) (q (w 0x21744f3859f1106 0x1e640eb87fd1162 0xaac23288591056 0x13644a881e09163) (w 0x13524a8c4cd037a 0x14941f185b71306 0xcc431c43e38b1e 0x112423989d893cf))) (q (q (w 0xecc40c80d1017a 0x220c465845d0756 0x286619882ae93b3 0x124424c89d90ec9) (w 0x13c250dc4651056 0x133427d88e507fe 0xcd43254a1d837a 0x283c159828b051a)) (q (w 0x84c26b433581ca 0xcd42bd819103be 0x252431886af141e 0x173219ac6c30d76) (w 0x18340484a1f8a6a 0xea430e8677026e 0x287427885430caa 0x6f419a86570be6)))) (q (q (q (w 0x166c19c884b099a 0x1e5c08489d90eca 0x270c421881710a6 0x19c232882b1436) (w 0xf22048c06900c6 0x13ec42583b18762 0x1a439384390122 0x20ac42c884300be)) (q (w 0xea2048c2ab08ca 0x65c02180b313e6 0x13c40868137026a 0x1afc309861d03c2) (w 0x194c32a85410c5e 0x13340de85f30cae 0x166c19c80e51096 0x205c3cb89d90eca))) (q (q (w 0x13ec4f040b39056 0x210c4e180910166 0x24650d84651056 0x1b92059c5350ba9) (w 0x21a2306c4250862 0x27ce2f989d98ca2 0x276c0b783f50159 0x1d1c0878006815b)) (q (w 0xea424681350ce2 0x2874278885d0c3a 0x17cc19a89f30caa 0x6f405687650672) (w 0xec442584fb099a 0x424393827d0872 0x17c033806300d2 0x20ac40b88530f2e))))) (q (q (q (q (w 0x5be23884b4815b 0x65c47585fb13cd 0x18c40f181e1049a 0x28741d4424d9292) (w 0x21cc2a186390cea 0x1b0c37e88e509e2 0x13344c8858f037a 0x43219ac5a909f6)) (q (w 0xcd430a824d01c2 0xecc1e1806f0e4e 0x1d1c40c89910076 0x112424580bf01a2) (w 0x12c44ed860d0726 0x1e5c2d489f30eca 0x20ac441881710a6 0x9360de84cd09f6))) (q (q (w 0x30408880430c95 0x4d409b81970322 0x18740f084f1021a 0x150c31786bf0c26) (w 0x17cc32b86530caa 0x1d1c3b2833901ca 0x2174244848d13b6 0x13ec26681bd049a)) (q (w 0x270c056859b1096 0x1e5c4588a1b0122 0x20ac421881710a6 0x10e155846510b2) (w 0x263413e8439135d 0x1d1c3fe87650e4e 0x56c0b3815502ca 0x20ac42c8043028e)))) (q (q (q (w 0x29a021c2ab08ca 0x25c216848f02d2 0x2464486409187b2 0x3064a486c2815b) (w 0xd5a088c2f5126d 0x92c192424d927e 0x125c249867c8497 0xc9646286288557)) (q (w 0x163c19ac5a90221 0x195e309810c885b 0x9a410646758caa 0x62414e48b184e6) (w 0x35c06c801a918b 0xeac1d98a1291d7 0x16a419481109233 0x18e249fc58f126f))) (q (q (w 0x149c1fe84210cf2 0x16dc25e828b0a4a 0x1a9415781370a26 0x1c244a4831110d6) (w 0x60c0db870b0e06 0x163c2d489f310c6 0x108619c80e50932 0x214400c80150d1d)) (q (w 0x197443382ae8a27 0x10b6197842c8cf3 0xf2a352c0d10719 0x3444754397872e) (w 0x23ae19489548e13 0xf024aac0730791 0x25c2017c3c9005e 0x219c1594991837a)))))) (q (q (q (q (q (w 0x279e0688448935f 0xf0a401c803053d 0xc9c4b849f3809a 0x286e0de89269427) (w 0x157a510c0c10565 0x1b3c26b89b303b2 0x28962cb80429447 0x289e13580950151)) (q (w 0x28a606b8305053d 0x10c515c5990fb1 0x6dc0ee4a2d944a 0x77629284d30c32) (w 0xa8a269c2591435 0x24409880338066 0xf2c1c9847d1402 0x1c7421084390eb2))) (q (q (w 0x75c25c805f00d2 0x44439d80d70aa6 0x16a419488210b1e 0x1fbc0b38a2d105a) (w 0xcc0544091944a 0x122c23e8a01012e 0x108421c875902d2 0x75c12482570e3a)) (q (w 0x44439d80d70aa6 0xca405682df0b52 0x20b4410858f145a 0xce51287ef02ce) (w 0x246c0dd8a070bed 0x1984316824b0c6e 0x282c2db81dd06b2 0x21ac31689c710ee)))) (q (q (q (w 0x197c330886710f2 0xbcc01983590cba 0xca43638091015a 0x2094400877f0b52) (w 0x163c3f78a2d02ce 0xce5128821105a 0xca42db889506b1 0x59c12c851b0b52)) (q (w 0x20b42c787ef145a 0x20a2048ca251042 0xce51280910066 0xf04048c4470545) (w 0x14b42e3840b0366 0x175c44185730e02 0x4244d74131884a 0x9241ac891b0cba))) (q (q (w 0x13ec0de8a010262 0xca4244882308f6 0x59c41081d70b2a 0xcc5168a250fde) (w 0x1b3c2b140338086 0x198c43388790c5a 0xca41ac865d0cc2 0xcc414850504b2)) (q (w 0x208441288010efe 0x28b451287ef02ce 0x4c616485a68067 0xcc2f280430066) (w 0x166402141bb8086 0x92e2ca882283bb 0x16dc37888e7103a 0x16a428d858f0a0a))))) (q (q (q (q (w 0x20a40ee87d90086 0x77651288210376 0x203a0e9c40703a5 0x77441685db061a) (w 0x289401982c90376 0x8ac1ac40338086 0x6ee02483a88087 0x20540eec1c30561)) (q (w 0x101e31c86370bf6 0xa605580290151 0x16e2054c2170339 0x17942d3442185de) (w 0x158e21184ca8a5b 0x19ec3814661895e 0x14dc2d4896c8d8f 0xfd409780888e03))) (q (q (w 0x29c055821d0062 0x4be20483b88063 0xfd628d85a90dfd 0x1eca37fc2df0b75) (w 0x1c0a407c7ad0a06 0x260c2e0496d862e 0xa844a981b2935f 0x282e124855e940f)) (q (w 0x105e266858f082d 0x25f414cc2990ab9 0x8fc0c54a1b8a6e 0x15ca516c2b9144b) (w 0x26042e74a2f886a 0xc5618a894a9463 0x252e26684f709ad 0x5421189f310fd)))) (q (q (q (w 0xecc23a844708fe 0x28ce21a84ca93e7 0xaba51ac8670dbd 0x16a433d4a378652) (w 0x28ee0ac895e9473 0x1c2c18883390269 0x201251ec8690932 0x250c2e74a3f88c2)) (q (w 0x197c38186f106aa 0xa14177867b0da6 0xca42d48389070e 0x25dc25089b49287) (w 0x26d61c3838501e2 0x201251cca390dc1 0x5844844a4188ca 0x168c4fe84d49213))) (q (q (w 0xe0c2c585031487 0x2442522c51b0712 0xe1c14282ef0da6 0x28e42d149118712) (w 0x6400783809473 0x168c4ae86e08703 0x291e1cc844892bb 0x1624524c4811035)) (q (w 0x293621584ca9497 0x168a4fec9fd09b1 0x8940d84a4f8dc2 0xe241c289d094a3) (w 0x29564ea8a4694a7 0x139252bc4631001 0x181c35b4a598732 0x1b4c320829494b7))))))) (q (q (q (q (q (q (w 0x297e14288d094bb 0x24421f7c3ef0891 0xd5a488c5910b52 0x95c1ac4a618cf2) (w 0x29962f385a694c7 0x14dc437898109d9 0x22da533c389070a 0x3b422d4a69835e)) (q (w 0x297a535c387070a 0xedc22e4a6d8672 0x13fc53343b781f2 0x29c630e865494df) (w 0x250a539c52909bd 0x252448949438b22 0x13cc2bf8a758d86 0xe241c2853714de))) (q (q (w 0x137253bc329037a 0x164414a4a798732 0xed41e34a7b850a 0x4d453882ae94fb) (w 0x29c605f8a46826b 0x279253fc15906ad 0xa1414a4a81895a 0x2a160a983569507)) (q (w 0x1b7c2d14a87864e 0xf22545c8e71513 0x541c04a8d809a 0x292c54543819022) (w 0x118c2cd8800951f 0x2a3c5298a91901a 0x1f5440487a50a0e 0x1fac2d4892894a7)))) (q (q (q (w 0x266c2d185e90dc2 0x206c1c0873714ae 0x120423a848308fe 0x13e454849299496) (w 0x24a64048929151f 0x120c40d89370e6d 0x111c14f4a918902 0x102c163894f0782)) (q (w 0x24f41c087eb0a96 0x120423a847f1522 0x51c52588110ef6 0x294c49484c7098a) (w 0x14452a44c58faa 0x10d436d83990782 0x27cc52b44c5898a 0x24a6523881113aa))) (q (q (w 0x204c2408a451035 0x131626289291012 0x129e25384ab0701 0x24a61c483871471) (w 0x295a4eac3ad0781 0x2a3c4044a398756 0xe0451c83c10732 0x193a51cc47f08ea)) (q (w 0x28e44944a458cf6 0x163414284811036 0x11d421183809253 0x24a649483eb1473) (w 0x1bd6078891d0de9 0x1f5426289290f79 0x204c4a187ea898b 0x17642f185e71036))))) (q (q (q (q (w 0x24a61798940923b 0x28da4a0c177059d 0x292e0768a37850a 0xb2c16687bd0fd6) (w 0x14dc27981bd0f4a 0x165c2ca8801101a 0x12ea279c389070a 0x165440b44bb89ee)) (q (w 0x1aec2794a53898a 0x16a4341867b1292 0xa141c483870b22 0x295607682b089e7) (w 0x1f542d384f31491 0x1faa279c4c5102e 0xb2c16487a514ee 0x205c2d384f30f7a))) (q (q (w 0x1f54529880d098a 0x1bd637a875689e7 0x12441c383850952 0xe0425786f49493) (w 0x12441c383851492 0x23ea1c0c4a71002 0x3b453586971292 0xb243d287eb037a)) (q (w 0x20041c087bd0596 0x1cda1c0c491094e 0x258c3ab82f502da 0x2004240881b136a) (w 0x1e943f581bd0b2e 0xe1e0a382cb0592 0x1a450780e50ce9 0x1cdc38c8757018e)))) (q (q (q (w 0x25040de817902e6 0xa140a387a5059e 0x206a253c7d50f7a 0xb343f584811222) (w 0x1ef42628817094e 0xe0426583870faa 0x205c23f8595101a 0x204c4ce87d5098a)) (q (w 0xe06262881709e6 0xa741c3c2270a61 0x202416581a709be 0x299c53784f70f4a) (w 0x129e40d85a91026 0xca425385951019 0x179c3f5891d0f7a 0x17643ea847f0bc6))) (q (q (w 0xe0626288170702 0xe061c0842f1472 0xbbc14944a7947e 0x129c2cb8800898b) (w 0x205c1c08a40894f 0xe641e04381894e 0x13ce1d58425094f 0x137234bc4050785)) (q (w 0xf2a37ac4e114a2 0xf4c25a4719886a 0xe241c28992896b 0x1f4a39bc813070b) (w 0x69c14e475781da 0x1f5613188c28f4b 0xf2c20580510771 0xcdc30c48098782)))))) (q (q (q (q (q (w 0xe40d8480d8662 0x137c26e82210073 0x23ee21389b89187 0x2f2488c57b055d) (w 0x2dc4b340bd81a2 0x48616d8120923b 0xb6e211842f0029 0x144e428800f0a25)) (q (w 0x16ea36cc6d90529 0x13124a0c5a905f6 0x13162c88181030a 0x13ba4b3c0d902fd) (w 0x146c26b46b98d72 0x26d606c877c9327 0x26e631786e70b45 0x1e5c2cf84630efd))) (q (q (w 0x118c3cb4a398b32 0xf2a520c599147f 0x11943cb4a498872 0x248e49184dc94a3) (w 0x1e1a529c4650f05 0x60c4894a5789b2 0x219c5444a67830a 0x194c35f84ee94d7)) (q (w 0x5400c817e94df 0x69c48f417f801e 0x2a26230878294ef 0x165c3bf4a8f8902) (w 0x294a547ca8f1523 0x2a3c3cb8a538902 0x111631e8444951f 0x173a31eca770f0d)))) (q (q (q (w 0x16543c54a778ca2 0x28e453387709527 0x2a4a533ca650eea 0x169c2f187930a6e) (w 0x1c2c2d483290b9e 0x29943ba8a671292 0x2a3c3cd8a390ee2 0x247c14d8a4694cf)) (q (w 0x22ea54ac4fb0f0e 0x13c44fc83a300be 0x1e2c4378793152a 0x61c2d483290b2a) (w 0xb2c3b48a8f0f36 0x1afc31782c90eea 0xac44a4870b0ca6 0x299c2cb877f01da))) (q (q (w 0x6140c18a390ee2 0x16a424a897c93f3 0x268a533c5950f16 0x2a4c54ac1870306) (w 0x1dfc53387050d7a 0x1e0c547879b0b2e 0x18f43b44a9793f2 0x16543c584ff09ee)) (q (w 0x1254490463d952e 0x1dc40c281830b52 0x1e0c2cb877f1472 0x2486547879b13f2) (w 0x1dd44fcc2c90a59 0x18f631e87931242 0x166c3bf8921947e 0x1e1c28d89e29473))))) (q (q (q (q (w 0xb1c17f87a4952f 0x1b7c4738a949533 0x3444b34a958b46 0x11944f9878292cf) (w 0x24843bf89670f1e 0x259e523863d0f2e 0xea433886690721 0x13bc278852507fe)) (q (w 0x1abc47389e309b2 0x60c2d186e10dbe 0x61c0c080050006 0x2484547879b0b12) (w 0x1e2c4b3878709f2 0xe31e87971472 0x1600184c50ed9 0xc3b68591152d))) (q (q (w 0x248a262c7870a06 0x164428387870732 0x295a31ec0030eda 0x6042248a47071e) (w 0xc3b68591030e 0x1e1c27d8a92830f 0x18f631e8797148e 0x17943c18a670f25)) (q (w 0x28fc16685a70906 0x1c2c0c3863d0ed2 0x2fc06389490e56 0x1dc407682970562) (w 0x60c00287751482 0x1db42c88181030a 0x21ac35788d70006 0x68e0d181f8830f)))) (q (q (q (w 0x1dc20c3c5a9030d 0x6140c18a4114aa 0x168a0c3c1870c9e 0xfb426e463d8a12) (w 0x61c240879a8cd3 0xcbc1ab41879512 0x248637e890c8ed3 0x61c54849238c0e)) (q (w 0x278e2f2889692cf 0x5fa3c5c59b0f15 0x163454a417f8f1e 0x1e5c27e80030eda) (w 0x259c528478f92ce 0x28e6547879a93e7 0x1db4177858d1219 0x1430386fd0006))) (q (q (w 0x28fe51c89670f2e 0x5fe23f847502fd 0x1e0c0c3877f1336 0x167c3b8499b93e6) (w 0x19044338a0f0ee3 0x1cac3a582fb0526 0x1e0c4cd817702e6 0x6040c2818313e6)) (q (w 0x1e5c2c681870efe 0x28e4001876d12ce 0x168a395ca3f0eea 0x29c4262474b89fa) (w 0x1b8430386af052e 0x16340c081850dd6 0xc3b689670f2e 0x60639587931472))))))))) (q (q (q (q (q (q (q (q (w 0x16343c385030b45 0x1cac3c980030eda 0xf02001c9670f2e 0xe640bf84230756) (w 0x27cc3c181810006 0x25f2001c1870efe 0x1e3c3c5417f9302 0x27cc3c185e90f26)) (q (w 0xe00181870efe 0x60c43389130ee1 0x61c3bf8775030a 0x14529879a8303) (w 0x6044b387970c82 0x1902001c0030eea 0xe2426740058c12 0x60e27c89b68303))) (q (q (w 0x26ea0c2c4ff1039 0x16444a04187802e 0x131615d89a08713 0x2542088c1610221) (w 0x13ec472416189f6 0x18262c68710899f 0x1c4628085071079 0x1cae3da80770e4d)) (q (w 0x1db63da80711031 0x13340ca859309b1 0xc06289dc8ee3 0x2c4022864a8eeb) (w 0xa5c149822d05a6 0x181c49882b103be 0x6f414289490c62 0x844149464b8006)))) (q (q (q (w 0x18c4303864b03be 0x77a325c1bd050a 0x13ec1158239064a 0x17ea115c4cf037a) (w 0xac401280450162 0x1abc433829709b2 0x164c315862911ae 0x13341538381050a)) (q (w 0xc0de84fb032a 0x181c454864a804b 0xc961538381050a 0x135c01083e50721) (w 0x78419286b709b2 0x164c31c866d004a 0x8ac26681bd09f6 0x133c2878195050a))) (q (q (w 0x110c341464b8006 0x199c1c845b38b66 0x1a0e1f286678cfa 0x192c34185b30d0d) (w 0x136426b83e50426 0xe042c983250d6e 0x133c2878a1d054e 0x13c40f0804103be)) (q (w 0xc26681bd09f6 0x16ce0cd8296864b 0x18e0df806303c1 0x165c3f884610fdd) (w 0x296c26c41bf8902 0xab2341c593052e 0x13ba156c2d305aa 0x8bc1168687925e))))) (q (q (q (q (w 0x74e12181d2845b 0x1a92117c83f1409 0xa3415846a581b2 0x26bc4a5477f81de) (w 0x3c00c86d08f07 0xd523c3c723002a 0x19e619482850cf2 0x1e2e026805108b9)) (q (w 0x18623c7c8910b45 0x136426b83e50a3e 0x3c415947938006 0x126c2e640f18672) (w 0x5c409e47978b5e 0x126c24f86188f37 0x19941aa481d8006 0xc04548918dfa))) (q (q (w 0x22a6001897e8117 0x17c2472c0031311 0xc00345f18006 0x17f600185fc800f) (w 0x17ea2fbc0030bed 0xc31c45fb8006 0x23e001808e8c73 0x18da31dc0030c75)) (q (w 0xc2fa46378006 0x7ee00181fa8beb 0x98230cc0030c31 0xc4f742618006) (w 0x20560018814925f 0x2032203c003080d 0xc36c480d8006 0x1b661978a848007)))) (q (q (q (w 0x24324a0c4610f51 0x16543ef495185de 0x13e43ef49678b32 0x247c410497f8fba) (w 0x266e1cc88209313 0x20b24d0c5990e65 0x17ec31c49af8b2e 0x20840ca87a8936f)) (q (w 0x27764fd870a9377 0x86e112821b0ad9 0x1ae03585f10c15 0x182e0cf85fb0c49) (w 0x71631b86270389 0x6400780150d55 0x160c2774625906a 0x27be47382b10c4f))) (q (q (w 0x150c19b8a771261 0x65414b49f38382 0xac1f583c293f7 0x1862502c39307de) (w 0x8c3054a0f8a4a 0x1572305c293052a 0x21e429e85cd07f6 0xfee37386cf0dbe)) (q (w 0xf0a50ec2bd0539 0x18b43824a398056 0x13fc0de85cf03be 0xaba316c5a90a6e) (w 0x1ec251fc28501da 0x1722520c85104f2 0x145453c4a518a2a 0x209a52ac83f14a7)))))) (q (q (q (q (q (w 0x299e2cd8a5788c6 0x24c253cc59510aa 0x14045204a85837a 0x6f44ab4a4189fa) (w 0x2a262d4886e92af 0x11943124a8f90f2 0xfd629b83f49523 0x2184549c49d11c9)) (q (w 0xc342e44a958b9e 0x16242c688570f96 0xce45444a978a2a 0x2a762cb8a009537) (w 0x186252cc51514b1 0x6f40f14a9f8a46 0xf241d184ba9543 0x9f421b88511547))) (q (q (w 0x1ec402f80690e46 0x2a843f14aa594aa 0x2a92553c4fb0b3e 0x29542c584fb1516) (w 0x26e45534a8b8f62 0x92423288351516 0xf7c50087b109f6 0x29542c583d507b6)) (q (w 0x86417386389373 0xa4c26b80250456 0x18a446b86af11ce 0x164c0ca81df0c56) (w 0x1f2c0de828510ae 0xd9c16487e314a2 0x142c12483730586 0x1ec452a84fb099a)))) (q (q (q (w 0xcc410c864a804b 0x235c1428a850526 0x135c31488e710ce 0x13340ca862b0d5e) (w 0xf7c54e422b89f6 0x21541b3c3d507b6 0x167c3f1462b9372 0x214449388569373)) (q (w 0x2942545c5e50bb6 0x2a961038857130e 0x1f8c0de8a8b0b4d 0x295412487b10b32) (w 0x2154231862a9517 0x77a545ca8b0c57 0x943154aa78456 0x247c41f40259516))) (q (q (w 0x1b3c44f84151546 0x168c36f86e711ce 0x2154520858d0a6e 0xb1c0f682cd0f96) (w 0x9e4428824903ce 0x232414a41e7804a 0x1bac36f860710f2 0x1f2c3a180c70b46)) (q (w 0x172416f89870626 0x215c28a8207152e 0x23262f08a908c57 0xf541ef83db0c56) (w 0x214452088570a6e 0x2322315c02504f2 0x23261ea83df07b6 0x13b433e80490bed))))) (q (q (q (q (w 0x1ec236841909de 0x227c2c1828900fe 0x1b3c14a8129024e 0x1b9c303861b11ce) (w 0x55c2d186eb0dbe 0xc4c3e58743018e 0x81c2e482df130e 0x215c40885150a16)) (q (w 0x92431588c9152e 0xf7c1ed82770f0e 0x290442b853707aa 0x49e012827910a2) (w 0x169a13bc4811069 0x49c42a85db03ce 0x146c52a412790ae 0x168c37386cf132a))) (q (q (w 0x21542c48a410833 0x9e442881e70b4e 0x79e0938249004a 0x1062236c4f714a9) (w 0x106642882490b12 0x179c31284611539 0x79c236841910aa 0x9413c8851024e)) (q (w 0x961ef83db07aa 0x94093c595108d 0x944238a6710aa 0x12044998856804b) (w 0x215c246874283cf 0x137c01c84dc87ab 0x1e3a01cc5150406 0x137a1edc8610b12)))) (q (q (q (w 0x82c103883f115a 0xbbc1ea420b8a2a 0xca43f143d585da 0x85410c84d687bf) (w 0x9419487f8842b 0x58c03b87228833 0x1b5416f829c88db 0x9240f681e908da)) (q (w 0x1a92236c0250ff2 0x142e1e384490766 0xd6416f8a1d07bd 0x943fc82490daa) (w 0xf7e2d186eb0cca 0x564315c4830e85 0xe3c26c818d07be 0x168c37086af0a16))) (q (q (w 0x118c2328827106a 0x133401287f90f22 0x29e442384f908da 0x29521efc20b0b16) (w 0x10644dc446d89f2 0x168c375866506aa 0x211c12483d508da 0xf7c3e5858d14f2)) (q (w 0xf7e52b80250ff2 0xfd220cc8a506a9 0x214442b83f589ee 0x118441a85e30bb2) (w 0x1f8c2cb8329104e 0xb2c10585a70b32 0x215401287f90492 0x82e53c884707be))))))) (q (q (q (q (q (q (w 0x92407683d50cf1 0x1f8c1b380250ff2 0x1f2c1ef88550b32 0x10ec41a420b8416) (w 0x1694413856908c2 0xf5628a85170b2e 0x6f40ca8593154d 0xf5413f43df89f6)) (q (w 0x9410382030502 0x20d4230882687ab 0xf542d385e30b2e 0x9410382030502) (w 0x27d448943d58416 0x239c3758949037a 0x17f433b446d8dbe 0xa3422c83ff0752))) (q (q (w 0xacc2e7803f003e 0x2a84489846d03be 0x16a40de83291166 0x21e437586311292) (w 0x14042c485a30dbe 0x15a42ee88571372 0x145c28a827f0876 0x20d410382030502)) (q (w 0x82c3d883d510aa 0x943fc8a79108e 0x215452b88110492 0x117c413401f87aa) (w 0xfe00f83d510aa 0x26e2101c58b14a9 0x19940b383590652 0xfc10185a30dd6)))) (q (q (q (w 0x82c3d885010492 0xf5442a8a79108e 0x7e00f80250ff2 0x18da012c58b0b45) (w 0x49a01fc19d0c46 0xa4432088e7030a 0x1d0c41f80c7032a 0xc4c3e580390f62)) (q (w 0x15ac4288aa5059a 0x1f8c28a8517003e 0x215c52882df0b32 0x174c24a8366824f) (w 0x21442ca88470a6e 0x145428b801f0ad6 0xd5c32e887904ee 0x1fe41948a5105be))) (q (q (w 0x215c2cc87e3024e 0x20d424387428407 0x1fe4101816702b2 0x192a093c857024e) (w 0xb9c0ca894b11d2 0x164428d86ed05f2 0x211c01c883f0407 0xb343e587b10b2a)) (q (w 0x28fa01cc7e30592 0x59c103c36711fa 0x1f2c17787e30652 0x49c01c87f90596) (w 0x7c2b588510b32 0x81a105c5150a2e 0x1f2c17787e30652 0x49c01c87f90596))))) (q (q (q (q (w 0x7c2b588510b32 0x20d2103c5150a2e 0x5643a1820b0906 0x49c01c87f9040e) (w 0x7c2b588510b32 0x2962103c5150a2e 0x249c316883f031a 0x165412c8847037a)) (q (w 0x1fe419482070f62 0x15ac42881270072 0x1f8c28a8517003e 0x20d201cc5a70b32) (w 0xe42f3812788c2 0x1764093420786ce 0x7c2093c3670072 0x2c4305420b831a))) (q (q (w 0xa145428295055e 0x24d4494808d0386 0x25242d4859105de 0x1c0c435870b0c0e) (w 0x135a058c3291512 0xfd412c87b10416 0x163c266851b09ee 0x21bc38186af003e)) (q (w 0x69c52c420b8b52 0x6f441f87cb0f62 0xacc0da820b0162 0x2144437870b1292) (w 0x3b423088350bc6 0x211c3f188270652 0x16a42ca85990b2e 0x81c3fc80391022)))) (q (q (q (w 0xe42d2812710ae 0x239c3588a228073 0x133437886f70df2 0x157c1a9886e824f) (w 0x21ac3648707011a 0x146c35d88e70d7e 0x1862103c5a90a6e 0x202a105c51f0a3a)) (q (w 0xa4a13fc1950a36 0x2a22140c1950b26 0x224404643538ca2 0x13340ca899286cf) (w 0x119441a43a98b22 0xffe01c885507ab 0x6c222cc8150c6d 0x10d41ff445f806a))) (q (q (w 0x145428b83ff8ade 0x1352236c851003e 0xa4a054c4d90152 0x15042e64487850e) (w 0x17a41ea44d5892e 0xe442a87f908da 0x10d42f6446d90a2 0x7c28a85170ada)) (q (w 0x214401c85b506a2 0x145428b83ff08da 0xf52236c851003e 0xe442a88510bba) (w 0x145c1ff846d10ae 0xf56428801f0a2a 0x79a1ffc3231419 0x21ac529883f0a36)))))) (q (q (q (q (q (w 0x1ec42c4863d0dc2 0x120442b803910aa 0x215423283d5106a 0x16ac2db41e78072) (w 0x16b417385b888db 0x14560b9837a8a17 0x186213bc27710ad 0x16a44be42118422)) (q (w 0x211a2b5c78f0a2f 0x84c2ae45ad8b36 0x119442a455d8ac2 0x140c52a45618072) (w 0x215423282768b9b 0x14842db42778072 0x21522f6c6e110d6 0x16b2305c03914ae))) (q (q (w 0x1f8c19485ad9512 0x18b613b83d50b3e 0xdd416f808d14a9 0xc7419c876102e6) (w 0x9dc2d483d5003e 0x79c16386e110d6 0x1fe42cf87e30b5a 0x168c36f88790c5a)) (q (w 0x21541ea82770b12 0x7e30588350072 0x9dc0f3c5890b75 0x18aa2d6c03910aa) (w 0x1b8443585ad05f6 0x9dc2c485a90b46 0x1f2c41a803910aa 0xf542e68561003e)))) (q (q (q (w 0x13ba00fc03910aa 0x8e427740398afa 0x76414942398462 0x252430383551262) (w 0x1a40f242778cca 0xd5612c81e283cb 0xa421eac3290b9d 0xa422b0c19505da)) (q (w 0x26ca2d6c2eb0332 0x10d41e041d983b2 0x182e00e8a028b9b 0x654142818f10d9) (w 0x121e17384868c57 0xc86190832b0c6d 0xcae2ee85df0fe1 0x18b60c782f70521))) (q (q (w 0x15a231ec21f06e9 0x3bc4e2464b8816 0x83600f820c81df 0xd022a8c01f0aa1) (w 0x7c4a24341803e 0xc1600f83048cef 0x253a33ec01f1249 0x7c18046ed803e)) (q (w 0x1c8e00f893c8603 0x13123a1c01f132d 0x7c12044c5803e 0x1d8600f88f28483) (w 0xc0a3c3c01f1379 0x7c1834303803e 0x3e00f800e860f 0x52133c01f04cd))))) (q (q (q (q (w 0x7c00c4015803e 0x1e4600f8a288033 0x24623d8c01f1161 0x7c3ea47cb803e) (w 0x7e00f82da8fab 0x1b1216dc5e90989 0x3dc15c47e3801e 0x3c00c86a08ff3)) (q (w 0x205600c868c9023 0x10bc211801f001e 0x6400a86a6904f 0x543f14835801e) (w 0x6432d47e38032 0x133426b483f801e 0x170617785c0908f 0x205600780151029))) (q (q (w 0x1c32428c2f50e5d 0x133426c470d82c6 0x215e0b9875290ab 0x21b61a583490419) (w 0x15c2237c5ab08dd 0x66414945ab886a 0x5441f42eb85d6 0x204600a8810907f)) (q (w 0x1f6a19fc33f0419 0x20242d5485790ae 0x72c3fc489184f2 0x2a643ea81f8913f) (w 0x9b41a047d5834e 0xcfe1a1833e914b 0x236229fc53f0b9d 0x4fc10648ad8696)))) (q (q (q (w 0x17743ff413f90da 0xd2412048b18bd2 0xc0613183008483 0x3ce07b80f31031) (w 0x1b9207bc8850119 0x1b921a4c42b0866 0x152c2b7442b895e 0x1b603680a4910b)) (q (w 0x7e411f83070f49 0x25344b440a583ea 0x232654786f08f4b 0x29246cc05d03a9) (w 0xaba052c1a711be 0x175c2d348df8c9e 0x23ce107855e91d3 0x16c414586c71419))) (q (q (w 0x1b6137806c8b63 0x138426f8395070d 0x9be0d3899d053a 0xe5629d81c109dd) (w 0x169a363c521153d 0x100c1dc48fd8bb2 0x26ca201c3c70796 0x6344a549199462)) (q (w 0xc862fb8320924b 0x2aa494c1c3136d 0xcbc4694935812e 0xcb412a81c4927b) (w 0x22941bc49458646 0xc921bcc16b0cee 0x64c31548a591ce 0x1ab431888a48c57)))))))) (q (q (q (q (q (q (q (w 0x13340ca84d70d6e 0x151c27a48a5850a 0x253e0b9874e929b 0x203a4c3c5470ae1) (w 0x140c417480f9352 0x14244244993906e 0x29bc15849978f5e 0x20f24d4c57b0aee)) (q (w 0x25324dbc84109fa 0x10944c3494d875a 0x9ae135897a930f 0x1acc423c4fb108d) (w 0x26e62a5856892f7 0x240a476c8db11d9 0x230e2eb85291186 0x252a4dec1590e79))) (q (q (w 0x63c149486590ca 0x23b64768938938b 0xa1419484190529 0x1dc627d87708833) (w 0x28ca499c5891265 0x163454149f58bc6 0x16ce2c985b29407 0x81a4cac4fd1329)) (q (w 0x16444b5420789ee 0xea627b83a892d7 0x1f52175c59305d5 0x164421047d5858e) (w 0x17062c885c08843 0x9ba4b4c58f12d1 0x1434363426f91fa 0x82e286820a8d8f)))) (q (q (q (w 0x2292116c1c10459 0xcc42d848a589f6 0x219627b88648b63 0x49a192c1950649) (w 0x52c047412789fe 0x52e2888792811f 0x1b2137c2cb04dd 0x164c115406d82d2)) (q (w 0x14462c988a48457 0x1e4e212854b0ae1 0xc92452c97b0c8d 0x10aa4bdc8e70c5e) (w 0x26b409f442b8952 0x64c14b413f90da 0x28761d3845a935b 0x12ea476c8ed06ad))) (q (q (w 0x252435e8a3708aa 0x28da22ac70b0e0a 0x114422984ed0182 0x14dc27b845511a6) (w 0x612060c329099a 0x212a22ac1bd1442 0xe44374a21899a 0x1eb427c87ae9447)) (q (w 0x14043d947118e22 0x13e43e34a2989fa 0x22e44184a338f8a 0x1e2427c878c9173) (w 0x1e9e3d389b69483 0x26de3ca85030f11 0x29463e684fd0f8d 0x16b4148819b0005))))) (q (q (q (q (w 0x120441c4a538b26 0x295e246873c94ab 0x165452cc46114a9 0x287e2bf8a1e94cf) (w 0x29be25780970285 0x1b92533c46314cd 0x20e253cc47b0912 0x114c0864a838b32)) (q (w 0x2a2e230883888a7 0xb8617082f10c71 0xf2a143c2870529 0x33c36242f1886e) (w 0x27ee2c989fa951f 0xf8400a80190715 0x1f3a1cfc3a1073e 0x6dc4984a9188c6))) (q (q (w 0x164c49c41b7866e 0x2a6604980a6952f 0x16ca2a2c63b0a89 0x24427140cb8196) (w 0x7f4100834e8123 0x1f4c17687328403 0x181c30589fa869f 0x144442386b70c62)) (q (w 0xa142c984fb032a 0x118c3da44e3837a 0x16ce21283c88a23 0x182e23d84890c49) (w 0x36a423c0c71405 0x25bc51f4a03816e 0x2496357892492df 0x1dba51fc3930c49)))) (q (q (q (w 0xe941a34a9d918a 0x14dc3cb45398a72 0x24d621389348f2f 0x115e2c0845709d9) (w 0x160603880750d1d 0x1e8a54fc189123d 0x1dd4170494f929e 0xf2c02883c085c3)) (q (w 0x12ec22888d28eeb 0x2a8e47388791543 0x2a962128431001d 0x18fa0f2c25b03c9) (w 0x1e82553c25f0bea 0xbbc1264aa98652 0x1b8e37185a29557 0x2ab63f0859f1049))) (q (q (w 0x2aae0a9832f1555 0x1082557c2c30a59 0x178c42d4ab18a32 0x155c2104ab39076) (w 0x181c43c86fd0b9e 0xa1414a84190c82 0x137a20cc5a90b22 0x155e31781df031a)) (q (w 0x2ad641d86db1089 0x2ade28d85050abd 0x246619b81c11231 0x1d0c3c382ff0f61) (w 0x54c38742ff934e 0x54438b474382c6 0x27fa3a1c7430eaa 0xcec29f47878d5e)))))) (q (q (q (q (q (w 0x158e25585628a7f 0x144c1c587cb0b99 0x269e00a8019001e 0x228a526c4ab1499) (w 0x228e3d087e7059a 0x125e24b853d0ba5 0x244229ec2fb108d 0xca405683571182)) (q (w 0xbcc171881c8ba7 0x23060bc80aa908f 0x1abc35e81d909ad 0x14dc38087030e0a) (w 0x146c2c784cd0a2e 0x1c0617c89c483b3 0x271623984830241 0x4b609682d90635))) (q (q (w 0xb6619485a906cd 0x22621b3c41b11c5 0x2ac4272489982c6 0xa4414a818d0afe) (w 0xa144b748e385de 0x2ac601987a892df 0x18da55cc59b0f01 0x1e3c2e74abb8cd6)) (q (w 0x243255ec5890b52 0x1a742524abf8f7e 0x76627d81d88d3b 0x2b063b7830d1539) (w 0x137c298818912e5 0xa8a4b9c18903fe 0x2832561c76f0e12 0x165c34d4ac58662)))) (q (q (q (w 0x3400b8461158f 0x119440c4ac98026 0x3400b8ac91597 0x6ec2764ac98026) (w 0x21ac49941bb89de 0xb245604acd8dc2 0x25ec3234ac1851e 0x1cb24bdc2850c82)) (q (w 0xa1414b80c7091a 0x2ae65338ab8959f 0x164c0ca897b159d 0x2b462ed8896959f) (w 0x196c5678a9f0f11 0x1b1455c86a715a2 0x4c00680171582 0x169c166876a9573))) (q (q (w 0x2b243c285e70a0a 0x2b3e2f388969583 0x2ae4033822b03c1 0x1a9c10181bd0f3a) (w 0xb0c3508ac10b2a 0x196c16486c5032a 0x345648785159e 0x179c2d380170026)) (q (w 0x36a55ccac90f0a 0x2ae43424ac18906 0x2a7c009800d002e 0x1d340b6872c9573) (w 0xd641ad832705ea 0x35c18d416d828e 0x6240ff8a9d0542 0x1a82104c76f0412))))) (q (q (q (q (w 0xb2c15f865b09a6 0x1a2c2ca86a70412 0x4c00680171572 0x157a104c28f0f3a) (w 0x13dc29b85a901ee 0x166435040f78a36 0x1a9c3bd80b10637 0x5c55c868b0b2a)) (q (w 0x8243628013001a 0x4c00680170f3a 0xbbc17a8ac28413 0xc9e0c4801305be) (w 0x154c10489730f11 0x82656487850902 0x134e56484810f09 0x20623a6c973136d))) (q (q (w 0x5c006820903ce 0x21ac16f85a90026 0x1e742c485a30dc2 0x20642a984d30e9a) (w 0x4c00b800d0412 0x1dee231881883cf 0x4c00b800d0412 0x24428c893292e7)) (q (w 0x21ac0c481850f12 0x168c36f88e70dc2 0x134c3a6879d0b12 0xb1c32d859b0d4e) (w 0x206446282bb0d42 0x1a6c0f385530412 0x5c009800d12e6 0x3742e986a08123)))) (q (q (q (w 0x11d41f0887f0b3e 0x4c006801708fe 0x1e7417a8ac90f0a 0x244345815909a6) (w 0x4c00d89730d36 0xd6a00dc00d002e 0x2342048c25d02c6 0x166c3c641898672)) (q (w 0x34104881909fa 0x1e120f3c013002e 0x6e00d8ac90906 0x181c29e84830e59) (w 0x1b142c685a30dd6 0x82440c81e70036 0x25cc34d8ac90f0a 0x6e0098017001a))) (q (q (w 0x6c0f3c4810f39 0x1a8200dcac90f0a 0x25cc34d801b0b3e 0x6e00680170026) (w 0x2af2104c59b0d4d 0x2982269c4fd0a6e 0x1892350c28505de 0x11943a6c68d0902)) (q (w 0x25ce29b8abd118b 0x25a428c84dd045d 0x168c370886b0b6e 0x1894240868d0b12) (w 0xf741eb838b08ca 0x172c00d84fd07a2 0x166c35385971032 0x21e428b88c48b97))))))) (q (q (q (q (q (q (w 0x166c35385971032 0xf441eb83dd0b96 0x16243a645cb8036 0x1b7a3a6c5a308ca) (w 0xf741eb874d0b96 0x1a9c27e801b07a2 0x172e2cb88190b36 0x8223a6c66b0375)) (q (w 0x8262cb881909fa 0xf5c2cd89730d4d 0x172c00d83d107ba 0x82610485971032) (w 0xf4410484631401 0x172e00d83d707ba 0x1892462cacd0b45 0x824500897388c2))) (q (q (w 0x6c1ee83d107ae 0xf1c03b843c936f 0x2b044db443d8782 0x6c147838b0892) (w 0xf04261843c936f 0xe341c58553116a 0x1b1400d83d107ae 0x824500877b136e)) (q (w 0x6c1e883d707ba 0x6142ca86a6887b 0x16a44b486f111ce 0x19f4342843d0cb6) (w 0xf742da85cb0dca 0x6c1c583d107ae 0x172c372831b0aa6 0x6c1e883d707ba)))) (q (q (q (w 0x1a3424089728637 0xf741048a010636 0x82600d83d107ae 0xf0418dc6690cf9) (w 0x6c401683c4887b 0x19f426e822507da 0x133411c8042805b 0x21ac4b282808087)) (q (w 0xc041bc43c591ae 0x15fc04643018cee 0x1acc30386f90526 0x164428d894b0d6e) (w 0x102c207845c811b 0xde623a800e8527 0xa421f6c4cd13f9 0xd6a2e5c0c705f6))) (q (q (w 0x238a1adc2f502ba 0x1bac370860710d6 0x19de02e83c88cd3 0xa140ac80c71271) (w 0xbd42c883290d0b 0xf3c1ec848e8d67 0x1f2c1d5800e8d6f 0x2942471c47b0f97)) (q (w 0x11d43f149398b36 0x3dc4d283f492cb 0xc7446485b892e7 0x9241bf837d05be) (w 0x16a42c7851b12e6 0x232632880f086fb 0x6f427f86271225 0xe6433e46278a6e))))) (q (q (q (q (w 0x133a4d2c47f12e7 0x63443249b79462 0x28c610384ba93fb 0xa343bf84411489) (w 0xaac2d7897c851b 0xaae338866b0c6a 0x26da335c74d0c6d 0x1b0c4a481bd133e)) (q (w 0x12043e1474d899e 0x1f442cb87c108c2 0x267e2cc87b88eff 0x36a522c5970f81) (w 0x1af43434a518012 0xce44ab46879292 0x291c49d845e8d7b 0x1c2c2ea8535123e))) (q (q (w 0xce425085f31292 0x27d4295869288bf 0x10d422f875102e6 0x179c4cf877f0b52) (w 0x6f43bf85b5134a 0x1f043e3879f133e 0x145222fcacf0b2e 0x1d4418e82df0492)) (q (w 0xad422a830f124e 0x27d228ac4fb037a 0x3c43a8869302e6 0x14d426786c31292) (w 0x1f3421a847f0e46 0x6f422f87c50a2a 0x2b3c3cf899f01da 0x179c2da85970f82)))) (q (q (q (w 0x29aa078c7c70efe 0x83c4a5445f9352 0x14562c5851f132a 0x1a4e351887912f9) (w 0x1c12351c4f713fd 0x1a1e2e7870b0d0e 0x1c163e784611489 0x21e4155c2ab0375)) (q (w 0x1654078479f91ce 0x3c63e787050f86 0x9a613483031205 0x28cc279847f12c9) (w 0x11943e189390b36 0x1c1624c889a8607 0x25723e6c3391579 0x10740af489b8b12))) (q (q (w 0x10763c788d282bf 0x1f8a022c04503b9 0x1b120eec4b10966 0x177c13446c581ea) (w 0x1e3e1d184ec84d3 0x1204493c4650f85 0x24e62da877f0f9e 0x12d2438c87107a9)) (q (w 0x11943e743cf879e 0x11ac05a8444896b 0x12d62cb84b4888b 0x7741f7848b01b5) (w 0xc0c1ed83390ea2 0x11742cb84910f9e 0x2400889390fa2 0x7762cf87b90766)))))) (q (q (q (q (q (w 0x2af43e188bb0ef1 0x1f3c19c8303096a 0x24e43e885970b36 0x1342cf87b90766) (w 0x7760ee80f90ea2 0xf6a3bcc30307b5 0x1e1c36543db8672 0x24e606a8a8e8f0f)) (q (w 0x1f3a362c0f90d89 0x283a49dc597124e 0x21cc24e85430432 0x1de455e89ff0b76) (w 0x1b8419c86af10d6 0xe6c36285a30ea2 0x1f1422487b9071e 0x1f1c523887f0b3e))) (q (q (w 0x1cc43f183f70b36 0x1f243de848308ea 0x165c3e785890606 0x24ec24087d10b52) (w 0x86423f89268433 0x24ea10cc5970f9e 0x77449c430388fe 0x4452841dd8e62)) (q (w 0x280c01b8a388d8b 0x1f8c3e5887f0846 0x12d43e182190ede 0x1f0c23a81230606) (w 0xde10c81dd096a 0x1b32091c589121d 0xca429b86870afa 0x13dc3c3855e83bb)))) (q (q (q (w 0x260425d42198a6e 0x31c39d4303927a 0xe460108390896b 0xc82366cab510b5) (w 0x291a06fc0df01c6 0x38e25383af0d4a 0xe2a190c0d10545 0x1a3a3a8c4e1116e)) (q (w 0x1d440d7868f8412 0x6e00d8794835f 0x46e08d84a90f35 0x1fc23a8c4631059) (w 0xd54414476f88c2 0x6b44e543558f52 0x1a3a0d6c33f0dda 0x1372066c0cd01a6))) (q (q (w 0x11fc41f433f873e 0x95c1ad439f88ea 0x1de60bc8a4c86b7 0x15fc2ba8a6b1225) (w 0x168c51a82b28f0f 0x1b923cac5890672 0x5023cdc47508fe 0x28a44cb41198232)) (q (w 0x182e240860a8f7b 0x142a3e2c17114dd 0xd0c0d6450b8b22 0x2c64a180b0835b) (w 0x1c021a1c5df1205 0x143c2a247018b22 0xc9614283248a8b 0xbfa09fc169027d))))) (q (q (q (q (w 0xf844d341698bd2 0xf162c783c485ff 0x21121f0c5911555 0x216a3e3c84d09f2) (w 0x88a3e4c7b70a12 0x1eda3e7c53303fa 0x1c8a3f1c8450a0e 0x10a420948b791e2)) (q (w 0x243e007868e91e3 0xbe409182171255 0x21ac37586070b12 0x1b1c49949138dc2) (w 0x8160fe8204924f 0x24ce4bb88db0db1 0x3b449cc5990fb9 0x164417d88889277))) (q (q (w 0xb5416982ae9113 0x1156194845485ab 0x25ec010801d0d05 0x6f4115892b03c2) (w 0x760ca84cd050a 0x146443c86fb0ad9 0x16a41ab824d0cba 0x27741ea40218b12)) (q (w 0x298a37dc1590652 0x28c43ee415d82ba 0x1da2495c7e90fa6 0x1f3a44ec32f113a) (w 0x7b43918a2f081e 0x10d42ca88bb094e 0x195c32447cf88fe 0x13dc55985a68caf)))) (q (q (q (w 0x16643f4493d8972 0x257641680ed1287 0x21c24b2c57f07a9 0x1b0c35f89490e0e) (w 0x9240f8497b8652 0x82c0a5855f031a 0x265606882a09303 0x1c426c8209031a)) (q (w 0x209c1e083c9071e 0x24442d8898108d2 0x113c0da870b1292 0xe5455089b50746) (w 0x1b2425d84ef0a72 0x2a8c4bd877f0d5a 0xca406084cd127a 0x16644d287e9108a))) (q (q (w 0x165442685371036 0x22343db899d10b6 0x169c416895d0972 0x97411b40c18b2e) (w 0x120c36b446982c6 0xa1416687ff14c2 0x20b407682cb0fa2 0x30416287e90b2e)) (q (w 0x120c3a445398f6e 0x1fa4194853902b2 0x30416687ff058a 0x14642ab40c18f6e) (w 0x13fc0de825903ba 0xabc29a896483bb 0x6d4433887909ea 0x5641ac89710cba)))))))))) (q (q (q (w 0x120c40a8749075a 0x964194847508fe 0x194a29cc0ed0182 0x1154159884503ba) (w 0x3b429c884d037a 0x21320eec3290182 0x239c31384558b36 0x5641ac865d10ce)) (q (w 0x77441684830e92 0x77619480c104b2 0x14dc3a689a51089 0x26742ca885b109a) (w 0x1c8a29cc3290182 0x134626884cf0a6a 0x211407184751029 0xacc32986bf09a2))) (q (w 0x213419481bd08fe 0x216c5598595086a 0x12e43ce80ed03ba 0xa9c1a88539059e) (w 0x38e4d780c103ae 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,419247152002633912475140212974032112369668),(2,1391642524783001622),(3,1769950938648330244),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,1966243),(14,287233524986002379870711488553),(15,123709689569415),(16,4888575750733743584399049871556640),(18,206716307046501),(20,7674638256168252850309),(22,623994323798509142549055471781),(23,13960265861),(24,7674566192526900969608),(25,1026920227353051177),(27,14429880372),(28,13208422760010325221414),(31,262460819671553603842240454660),(33,886461786031288140784654999584),(34,886458763716739102561779728391),(35,178126320082948),(49,10920940922624901677063),(53,19948751844240868136501252),(54,6383334645262242160775),(69,389300641935207681905832873525591345864708),(70,37783101291044111051563044),(71,389300641935232441916208542080267184160785),(72,1441214007528095761),(82,9335083926778918805640),(84,59156568563266547544185103954687098884),(86,4612208471722452025376),(88,4612194981814492127285),(89,1720506457483100222),(94,99516138307731),(96,1135044010395533352),(101,11363649242107862032389),(102,1080963426908545158),(111,262463238002884740210099412996),(113,9298280533160209424439),(119,1396163717401862163),(120,106114952658996),(121,9150409306713055330424),(123,4612194981816908087344),(126,117658348609669),(136,37783433390982034291671069),(139,968361341596369043),(140,67102393593621030745907342),(141,68010157743385838343037070),(144,981889732597473426),(145,1711436585998581820),(147,943345372953688209717109497897),(150,1135012671898615963),(151,1035950524204638342),(152,140754200043701),(154,232751467765222564116929134614),(159,549700692145365843257385468049),(165,3969690555134157295794631275832246199942234148),(174,11806208975237504278545),(175,12987016787982039621649),(176,287233222680611878381157646344),(180,596755108134178589692453453983),(182,792349633234360415119676465200),(183,123160269275294),(191,1616859344019447902),(192,224307217989731),(193,13208413748962578186278),(194,13208377720165559099433),(195,101167217836179),(196,170427993702431),(197,1035923583082487942),(206,10773132750418941878276),(207,10773348923201055662084),(209,6789194547778630516869),(214,8449478085502700003490),(215,8855468579211927765126),(216,810742502202318980),(217,1026915284316102788),(219,1396146124611772457),(221,886463599641382996314285588558),(223,139104932593728),(226,262460819745340580137078677510),(233,131957436063921),(234,1035927981531652230),(236,4612194981816908365865),(242,10920981455571303825425),(243,15100829820),(253,1769972931565568044),(256,105015575683230),(257,37783101291044110716018729),(258,1135012671898640540),(259,13245325257006199382081),(260,80273342496881),(261,279807395833728110513388732462),(262,102266259734690),(264,2150158270771006118243477641109550),(266,107598678058756990325727277),(268,35063018219430295808540720),(269,1085498366040055973),(273,131407076245678),(277,10957829906074121445417),(278,108210298305266000844955695),(279,1026940575633997924),(281,1396146124410445839),(283,1441187618577842208),(284,13208337187768711503919),(286,128452426897000134244352014),(288,860288146021327007),(293,136903559790678),(294,309521886338974364513270726688),(304,277330607695589446404865884176),(307,869296994543485073),(308,9335137994714264248482),(309,72845455265533977341075592),(311,1121522216397611177),(314,72845455256526777146785932),(315,8782570580117619737042018246213673),(319,126035128889807458126962729),(320,11363649245956354228265),(323,11363716799951167463444),(326,36876517584271886373928979),(328,1387141674136010772),(329,131406069620886),(332,14130714927699797540944),(341,34897343578491753037054479002074088904417111277634),(342,1396149423549374502),(346,309519165813135867924619509791),(362,1396149423549374486),(364,37783101282017120587538480),(365,72846082535909922618753184),(368,262463238002875734110222065670),(373,11363649248705133297709),(376,123708212650120),(383,8302016736099391078512),(384,77378373727303970109776029),(385,34155954888307702462160927),(386,851279847053607069),(387,1139514621721690274),(391,4612194981816908087334),(392,3547423),(394,1031425481885720733),(395,1878069772278464572),(397,1135039062862340292),(400,103366241058963),(402,886454532439467932373360123908),(403,89618586804285),(405,1157564208629153856),(410,4612208471722451795997),(415,129757741793486),(416,869299742987010207),(417,1139543212245393596),(419,13208364209916567396422),(420,9150598490336890331256),(422,549703412597448901392638066830),(423,7084369465202650300469),(425,1400688211173105726),(426,6004187518583481351833409825325064),(429,11806479192864413949969),(435,111225344864159682825822285),(444,123708884222085),(446,633883637574033570398586331237),(448,1491011),(450,1612350795985772611),(451,1135039063399170237),(452,208915598319645),(453,887298196832829572),(454,896305396087570564),(456,178125984538633),(458,108203030288100962167349295),(459,114362967720069),(463,123708883927080),(468,107599010140683813456879657),(472,127008023117960),(475,999917328669073543),(476,1035945575865442438),(482,15385147562956551528489),(486,15053020595190753755202),(487,123160269267102),(488,923326993851793540),(490,1720442135247331383),(491,932334193106534532),(493,4612231011163213062175),(494,986377388634980484),(495,3800484172986658979881),(496,4612235516959917514783),(497,37783433336941040001228877),(499,15385070990219155111948),(500,13758939272),(502,113945538611734893205946404),(503,1679508),(506,4612194981816908103728),(509,13909394532861196697679),(511,210014103412795),(513,1035945575193837702),(515,421967749342159459622661963987299036446724),(523,107599010140684363347304516),(524,309519164374105167747145441300),(526,36574286196931572561330238),(528,14020088513050138124341),(533,9150598493085333971064),(534,4612140917726027964445),(542,1135039062862250180),(546,262472003489930288054682533909),(553,10330604571072852557832),(554,138552894521446),(555,108202919607636519708975187),(556,262463237744594295481530769412),(559,770035278500302000725678145558),(564,1441214007528054801),(566,1711436585663037531),(567,15385147559110341443610),(579,11363757363134139375652),(587,1720437186572705854),(595,15369633990),(602,963856087936049173),(605,1612350795918647366),(610,77380144655275140729553056),(615,13208364209366676987945),(617,563016481458937918),(618,1720442134777831503),(625,3984960646211910934569),(633,132506520838351),(645,1711436585125765173),(648,136350716846120),(649,1080983771162443888),(650,111234310031324049505558573),(651,1720443784716410974),(661,16175112397),(662,136905372475576),(663,131957302001836),(664,1135039063399170220),(665,1135037413527748780),(670,11363757365882650009629),(671,1720442135448510495),(674,33854018585804027250196524),(679,11363739315200122454036),(680,9445746390018014355616),(684,1589822349669490710),(686,13577312605488242360365),(688,93091014645392451370721300),(689,1153045214095073440),(693,37783396497502685583171678),(700,1387154319325175837),(704,1080956829100482672),(707,15643388477438490722354),(725,1153054011731746992),(726,11363649248705133256724),(729,132505044304008),(734,208915598770236),(736,1711436585125814325),(741,1387177408263913501),(742,132506252263620),(745,4611978785392207069206),(758,13909408048608418078797),(760,1751936540138848260),(761,170427993604127),(762,1751958533056086060),(763,1787965337157812228),(764,1085498366039531569),(765,1823994134176776196),(766,1842008532686258180),(767,3514711),(768,15385147571202888736788),(769,1544786353395785750),(770,3514653),(771,3547445),(772,4464580473187998277652),(773,16980230240),(774,1117025213370474616),(777,3514649),(778,3547417),(780,262470492037476332793191841836),(781,3547421),(782,3514655),(783,1085494518889906311),(785,3252517),(786,1008926177124515936),(789,51509734935509093791522631834990166022),(790,11363433064927097757716),(791,3481897),(792,3547433),(793,277330608654923736974124138512),(794,14499618272979467206722),(795,1783483730447679532),(796,1819512527466643500),(797,1842030525603495980),(798,71635976111166526131118240),(801,716158662482231443),(802,3121461),(805,9445818463005819134151),(806,62870636653085369849487502),(808,3137847),(811,1391629878520086536),(813,756685010740740136),(816,1153045213557817503),(818,3547457),(819,32039854985043497856811012),(820,933476007856036355417794060308),(821,487302628465918862921509093492559708536876),(822,3318085),(825,1787978535861379090),(826,1400637077774827528),(827,114360417583239),(828,2398346975800010866710),(829,15385134060406556999730),(830,1135039062862299332),(831,15532708012996233412658),(832,103366442524819),(833,257522057164172478927826354196),(834,35061247124809994245414941),(835,36876296250373396186456102),(837,864771401797632064),(838,1134987379439861884),(839,131951194325124),(840,2810177),(841,1589837746255224926),(842,846777897163399315),(843,1004416529646256264),(845,963850593599782998),(846,2150173131189928875084353894891550),(848,37781330218940160975044630),(849,107598678099293235598630980),(850,896315842521899142),(851,1035908187637710950),(852,1711436585461653564),(853,1008886589873487968),(855,3416421),(856,3449189),(857,562985691240636445),(858,2924825),(859,138553499181212),(860,10957861432924002074662),(862,1396172513025007647),(863,3481959),(866,98966516703367),(867,309519165997544756919495245870),(870,9297771570876174336096),(871,3481969),(872,657604719426961424),(873,15237560107816880586802),(874,36574286156377732552196128),(876,175926223011871),(877,132506520920200),(878,8412544059460069523593),(881,209465086214248),(882,1117012568181407864),(886,869298644079460514),(887,4612194980716456894495),(889,1927609364018274324),(890,1031432078888337540),(893,4501500985682296234013),(895,1711471770639220852),(896,11363757328498919055401),(898,4612122911575399202847),(900,99515802632220),(902,702640711069343772),(904,1035953269896061033),(908,132506252247176),(909,36574286156377732686512160),(913,77380550699847784177729740),(917,1116968032187777040),(923,1612420614974136387),(924,36574286156377732552065055),(929,105563720646689),(933,1693419988130340967),(934,4058747622507218919465),(936,138552827412601),(939,864791189852258327),(944,77378373745326614956466321),(948,1441187618913255455),(950,9150242661430939549736),(951,123158187925568),(952,13134545706772720951337),(954,13960249479),(956,9445746393866841890961),(957,1116972980930379863),(958,828761848581095557),(959,136901278269492),(961,309520072839564499020589531172),(963,4538444034866428698662),(965,122060220211335),(967,13208765033582005379170),(968,828761848916754589),(969,1153054009650970799),(970,37783396443427599787745302),(971,1720437186975457367),(973,136354543026296),(975,4605257709405457077895853225329640073136275522),(978,7708197100478817968404084491591748),(979,1080990369707925609),(984,1085473625552068770),(990,1080990365681393769),(991,810733703222796349),(994,8301967182756440096913),(995,9298194966416557285481),(996,9298239969427482157161),(997,981902929958592674),(998,4612231014462419034143),(999,5192920855579152075275764611096745),(1002,8449478080004202184840),(1003,138553766912117),(1009,9298185926231953711209),(1014,1711436585662644283),(1020,7010591510957521100935),(1025,103366442524805),(1027,8412562077158187901096),(1028,1076486769141743812),(1029,15385147566807795408932),(1030,262470492037476332793527459884),(1031,1080989266169765993),(1032,981897982156128310),(1034,1135026966690889852),(1036,1116972980930379896),(1038,262472003526792244406432153644),(1043,1135030815786934396),(1050,1035947774888738918),(1055,981897982156013608),(1059,2535563672459985595237813312790574),(1064,6198808639032118452264),(1066,107598678058758090038738980),(1067,7121262956101197283358),(1071,828761848849604741),(1072,210015110283326),(1073,1720443783440949279),(1074,287236245327382478658266857508),(1075,3383607),(1076,1720443783642275871),(1077,3416445),(1078,860288145685758111),(1079,1720442135448969278),(1080,115463853249954483406299158),(1081,1711436585662636061),(1082,1396149973036736534),(1083,210013231210558),(1084,3383679),(1085,3137917),(1086,846776247090577545),(1087,123709488226454),(1088,1212549),(1089,1482885),(1090,77380144848943670346776751),(1091,309521886338996907253506572368),(1092,1387177408264028189),(1093,1157564209166024768),(1094,1157562001754161216),(1095,9297884160865784561694),(1096,5192893615155299808382027172421801),(1097,9150310206077084893214),(1098,3121473),(1099,140754200043689),(1100,1441187618913329169),(1101,68727597760572),(1102,4501428928088258117663),(1103,7010591510957722427527),(1104,2548021),(1105,9445602260530984566824),(1106,93393799696300595745202212),(1107,210015110414430),(1108,2150128559605231334346751075393563),(1109,210015110414398),(1110,6789226074075533926550),(1111,122060220317831),(1112,1157557610485874752),(1113,1720443783441031223),(1114,140754199945385),(1115,77380550699847784177729733),(1116,8486529217774857560160),(1117,132506252263560),(1118,4501500985682430394400),(1119,981897982156210240),(1120,68009752068149049088393352),(1121,9335174030110768922792),(1122,563016481660305512),(1123,76171182140342292813521032),(1124,1724926489730007071),(1125,9150553421901131186296),(1126,210014103388211),(1127,968383332164452484),(1128,1396149973036711967),(1129,1720437186975481918),(1130,37783212016548400826286128),(1131,3416373),(1132,1035937327917416615),(1133,3137857),(1134,4612208498113482891344),(1135,1873531533537984534),(1136,3449209),(1137,1139528916916560034),(1138,33551491928950896100589612),(1139,3383655),(1140,139104932995256),(1141,1860038327513047062),(1142,287230501269325153310246961172),(1143,8892402623948336406704),(1144,72846562295392469364818062),(1145,111225344864161882049978405),(1146,9445818464105330647209),(1147,36572293687334791498874900),(1148,8892199939422498898056),(1149,8781650092015765151889),(1150,139104932864184),(1151,68723033915421),(1152,68723168157725),(1153,1153060609002873020),(1154,1391681012522451004),(1155,37783433390961692521037844),(1156,11806353092076122857501),(1157,35061247115800046077214740),(1158,208915598835772),(1159,8855419053362740609158),(1160,1396180210076278806),(1161,13909408048054568132653),(1162,2398324455052759318560),(1163,2398346975799809458208),(1164,36876296250373398803701807),(1165,257511175503540295367743766536),(1166,8191075032088595030158),(1167,1876132),(1168,237502901157948),(1169,169882936049724),(1170,126036604642849102045700197),(1171,7707625170971631519038723009757230),(1172,17614360195764928077432756408097587204),(1173,623990695655919133978085867574),(1174,15385147574505182167100),(1175,342311506240749574),(1176,1396149973036736550),(1177,562997786539687967),(1178,7637744768021773295752),(1179,4612208471721982033949),(1180,136904499298358),(1181,1121521658252419095),(1183,4612140917727571476509),(1184,117659019255848),(1185,138555176222774),(1186,2292174748148336360236650099695622),(1187,14020088513050675093573),(1188,3547447),(1189,107598678099293235598630948),(1190,132506654990502),(1191,8301791526421677801502),(1192,1711436585662685237),(1193,101167217877140),(1194,114362498031749),(1195,11437445230550092947487),(1196,963849490866184201),(1197,11806479192865823260701),(1199,4612208471722317766688),(1200,9187442420738211446838),(1201,4611978785392207118368),(1203,16710942774),(1204,1711436586065731685),(1205,14020088513050473570349),(1206,1724947384947867708),(1207,35062058781549237465686036),(1209,138554573103308),(1210,1441220604597764125),(1211,1720443782971269151),(1212,11806425149670160670752),(1213,1616852743728062486),(1214,1720442135448969310),(1215,8486529194685113376822),(1217,3121509),(1218,968361341395042451),(1219,1153054011261837488),(1220,117658750845014),(1221,13208620918393929523298),(1222,968373436358566035),(1223,1720443782971187231),(1224,255035295425001063863829135382),(1225,8855464099249048592480),(1226,101167217803411),(1228,9445818456959444705440),(1229,117660965437526),(1230,136905372737720),(1232,136899667083292),(1233,13208377720715449483302),(1234,138554573103329),(1237,1720443782971244575),(1238,93091567993669817861308421),(1239,138555176222806),(1240,1031425481885515909),(1241,13208364209916567396390),(1242,101167217844357),(1243,36876296245868697047457833),(1244,9445818463005819134127),(1245,8412679160296561352741),(1246,1008892084880941089),(1247,9297978754048064987190),(1248,9298194926832661831741),(1249,136353871233078),(1250,123707877187730),(1251,170428463505427),(1252,1117018059497611305),(1253,869298094457921700),(1254,1396161518378606614),(1255,1026918033095172228),(1256,108202698242201285109932073),(1257,1720435537305067551),(1258,127007553347780),(1259,936862535100989575),(1260,1400688210098970655),(1261,9150589481488032718968),(1262,1724914395572043808),(1263,208915598811237),(1264,136353871233126),(1265,136905372475561),(1266,122060220391559),(1267,13154820243),(1268,210014908588079),(1269,1261083214357905428),(1270,9445818463005818880111),(1271,1022632168259496368033604354070),(1272,869298094457921684),(1273,549495783079452719),(1274,1121528813467713696),(1275,1396146124343336982),(1276,136905372475573),(1277,11363649242107862130708),(1278,408555275982403930960687833136),(1279,107598678076773038438522948),(1280,981902380337037398),(1281,810733704968315012),(1282,13758939269),(1283,8412544059460069523588),(1284,9297974246605583335548),(1285,13577600837514064396392),(1286,210014103388219),(1288,1135030266030686356),(1289,19647073926779507122102294),(1290,614081130122138649675026276472),(1291,74961333834901890245099640),(1292,1396148323769270294),(1293,36876406948852789460844624),(1294,103366958029716177836752903),(1295,210022760693811),(1296,1117019159478968419),(1297,945894393044345653132953894950),(1298,1035925232349929606),(1299,72845455265533977341075596),(1301,136903559659574),(1302,569509848836932696514374058118),(1303,1153054011597529264),(1304,4612194981816908169281),(1307,1396151622304178198),(1309,4612208471722317766685),(1310,37782510779023035134590998),(1311,1008926177124458592),(1312,1035953269560516713),(1313,36574286174413574290292804),(1315,1876116),(1316,132504305672328),(1317,1396163717603188789),(1319,228706539700328),(1321,51177428023221085793878941840464576518),(1322,139104864895072),(1323,139103254085660),(1324,139104864895063),(1325,2924853),(1326,302092432050332777926875299860),(1327,1396149973036736543),(1328,19647332235249081641074710),(1330,136904298733752),(1331,16980435031),(1332,15369412741),(1333,170982179242088),(1334,170427993727007),(1336,1875989),(1337,139104396026020),(1338,1616828004045307942),(1339,170982246301758),(1340,139104865599608),(1341,11363757332347545362452),(1342,127006747459719),(1343,1441187619047702557),(1344,123709487833223),(1345,123157584216160),(1346,11437445230550093045801),(1347,1441187618913443871),(1348,1720443784716410942),(1349,136354475212887),(1350,114362498080903),(1352,136351522152500),(1353,274853822066433181593125617695),(1354,63473172402018691619650015179443634207),(1355,250083535267882063511752540180),(1356,62870046294216368882516103),(1357,14093875484396838379551),(1359,1876131),(1361,15237519568273610039358),(1362,132505782591621),(1363,277330607474187983474303238160),(1364,819747495520755752),(1366,7181353014),(1367,136905372475575),(1368,8412679167448890220630),(1371,111225787599531549271654441),(1373,1472735356159115308),(1374,563016481257619518),(1375,14020336229722482442305),(1378,210014103363639),(1379,1121476580557750358),(1381,1116972980930379873),(1383,136904298733737)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695589,get4 s2695589 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695589 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc9205dc0bb0281 0x78432980670d7e 0x13ec0ca822b0562 0x27ec06483248283) (w 0x1afc317864f11ae 0x4c43bf41dd8ca6 0x22343ff82b1050a 0x3040de84b901c6)) (q (w 0x134644685a6864b 0x269229cc4b901c6 0xa140ee88450aa6 0x14e416487d1064a) (w 0x155e06080e30ffe 0x291c1cc802b0de9 0x7742ab88450d9a 0x14e416487d1050a))) (q (q (w 0x3040eb84b9064a 0x26ba060c0e30ffe 0x2132060c0c101da 0x1c62060c0c10b2a) (w 0x3044a140e38aa2 0xe861d08448864b 0x19ea29cc2bd0ef9 0xa2c05a89c705ae)) (q (w 0x2a431085f50be2 0x21544ff8023042e 0x68a011c6af099a 0x6a40fc40a980ea) (w 0x68e12b891a816b 0x20ea0d4c0d1148d 0x1f2421a81f988c2 0x11d44ea881485af)))) (q (q (q (w 0x14ac16b84611076 0x21343f187c90732 0x20b216bc7b70a02 0x140442682d70b36) (w 0xe6401642d78f6e 0xebc1e4402d923e 0x7460e882468a57 0x162c27c84cd1485)) (q (w 0xb7c0c68782848f 0x155e28d829f0542 0x48a01bc0370f81 0x21ac3578527042a) (w 0xbd407685d2842b 0x120c39845b182b2 0x189e48e80da8be3 0x11e31c866d008d))) (q (q (w 0x6e629d81b909dd 0x14ee171828b14c1 0x3c43dd85b10be1 0x1f0c3bf87b90b42) (w 0xffa078c59908c2 0x146443c85690a6a 0x16a41ab824d0cba 0xda2f8c32305c6)) (q (w 0x1d41e540f181e2 0xe5a1cec39d0cdb 0x21413a439780ea 0xdc0788a90810b) (w 0x13741f9867c806f 0x9d62418abe81e3 0x1ec205ac0750169 0x9e41868269100e))))) (q (q (q (q (w 0x1b36376803684d3 0x13e42b885471045 0x1cc621a88908daf 0x28023bec30d006d) (w 0x11fc26584750852 0x6f43c386868eff 0x209c1e147838652 0x344504478788ea)) (q (w 0x217419281f88f63 0x167c41647b988c6 0x1a323dcc7e90f72 0x119441d47bb9106) (w 0x11fc2b188148f83 0x117c4ab47c388ea 0xce407281bd0a6e 0x118c42d882d08aa))) (q (q (w 0x1d9c232883b0bd2 0x1d443e187c088ab 0x1edc3dc82d708aa 0x15c3d88a4688ab) (w 0x4f40d489c480af 0x12b422e80570286 0x1a343d883a080af 0x15e02b80f501f2)) (q (w 0x6a607a80f90f75 0x60c47386df0049 0x166c1d1884d037a 0x15c42281a908ba) (w 0x11543a887c1095a 0x15e3dc82d70f6e 0x25242cd86bd1099 0x60c37580248307)))) (q (q (q (w 0x118c4168033111e 0x1e1a0c1c351108a 0x1ec43e584c10f16 0x291c23a839908fe) (w 0x15c0c187c10f3a 0x1d443db87b905ae 0x217406081f880af 0x21744d787b900ae)) (q (w 0x42c53d405780ae 0x28dc530864f11ae 0x30617782850652 0x60e41784611041) (w 0x99c13883410231 0x6a623088288233 0x7e6186826906fd 0x20da133c5970351))) (q (q (w 0xb244fc826714ca 0xc9216bc03704d3 0x235c444830d8902 0xa140de82b10c9e) (w 0x1654424437f81da 0x1f921bfc74506fe 0xb5c1bf83a18b32 0x11562418acf0f66)) (q (w 0x158c23a847f0a25 0x115622a88290bce 0x20da130c06904c1 0x115622a826784ce) (w 0x50222fc0d51101 0xd437a4141837a 0x13061cc8a47123e 0x84c0db82ad04c1)))))) (q (q (q (q (q (w 0x77400e81e10a1a 0x13ec27183df0456 0x760de8285032a 0x84e14281dd1509) (w 0x208a115c5930039 0x1ea2130c5950b2e 0xd4411542ad8b2e 0xf7e23082ad04c2)) (q (w 0x138e2cb84c11041 0x138c1ef859712c1 0xd4423089e30a5a 0x138e22a82d7051e) (w 0x154409780510e31 0x129c3914551886a 0x204420784090902 0x10d44fa847108fe))) (q (q (w 0x138c55785e50fb6 0x7441a468d88aa 0x22dc207883f045e 0xc941e084a70b22) (w 0x11c42ca84810aa2 0x17941a889f5086a 0x432117c47f13c6 0x165c117415182a2)) (q (w 0x774260882e845f 0xa1414781bd0562 0x20c20eec0ed0f56 0x165c40f81dd0b2a) (w 0x278c346822f03bb 0x8be16b845509c6 0x29b216bc9d914d9 0x115614288891142)))) (q (q (q (w 0x25821efc3df03b9 0xd441ef87db08c2 0x169c0c185990b2e 0x230c24085e50b2e) (w 0xce44b74183851e 0x130614784c087bf 0x1ccc28c88a50b95 0x138e0ca8177145e)) (q (w 0x1d020eec1dd0fb5 0x1d022a8c75f02d6 0x1cfc3978733003a 0x208400e82608d1b) (w 0x77423087d90f52 0x164417d868d02ee 0xb0c2cb859506a2 0x1fa2130c5e50b4e))) (q (q (w 0x1edc422884d0456 0x29b41c485508457 0x190430388670dfa 0x16441a8801d0502) (w 0x235c4444281850a 0xac40bb864f0e7e 0x20f423081bd03ba 0xa1414088211276)) (q (w 0x169c16185970b2a 0x772140c2610bca 0x2584271838988c2 0xd4414087dd0fbe) (w 0xb0c2cb859506e2 0xa062c885e50b4e 0x1a34230817703b9 0x1ea42c8859506a2))))) (q (q (q (q (w 0x169c16182810b2e 0x253c1c441dd8bca 0x774063896f0672 0x98414087a10f52) (w 0x165c161822b0b22 0x60c26085a70b2a 0x225c2f2822f06a2 0x27e401b41838bca)) (q (w 0x2b3c13341838306 0x8ae230883683bb 0xdfa078c39901e1 0x8ac0ee87b302ee) (w 0x9a401b85990fca 0x5020eec183045e 0x165c4144141850a 0x18220eec18303ba))) (q (q (w 0x120c3a2422b85f6 0x20dc30482fb045f 0x2864203426188ca 0x40c37589131292) (w 0x9842d180c30192 0xa142c68813109e 0x120442d85a913e6 0x1e9a130c465106e)) (q (w 0x20dc2408261134a 0x45a130c84908ca 0x117c3474117819e 0x8f208bc9e5022e) (w 0x8cc2a181c1045a 0x1214289422d866e 0x2162119c4770ac6 0x20a211ec1dd04c2)))) (q (q (q (w 0x99e2cd826188c6 0x9a6536865110c5 0x77442c82670479 0xac41188928847b) (w 0x2162118c28510ea 0xa060ee826788c6 0x173c2e888731525 0x1b7c19c886b10f2)) (q (w 0x1d8c29385250dc2 0x3d42d482470b46 0x166c43f88490f4e 0xe3c42087d70a26) (w 0x11fc42d874508ea 0x120c06889e7148e 0x27321bfc8130902 0x178411943899292))) (q (q (w 0xdfc441868e8467 0x8f401b82811052 0x8a140c1dd10b2 0x1b840e081bd1292) (w 0xe3c2d187950dd6 0x291c22488410f4e 0x1624409884f017e 0xf9a011c84901ca)) (q (w 0x251c29283e30102 0x85431c88e50bf6 0x17c24e87d51082 0x13a4275828b0f66) (w 0x43443185cf0382 0x17cc4e382af12ae 0x252430a886b10f2 0x6c37586e10dbe))))))) (q (q (q (q (q (q (w 0x3942c48813109e 0x2062d483390292 0x1ef43d385810fa9 0x212401180810b46) (w 0xec00880370036 0x1d141bfc59b0b12 0x2a0442d87630906 0x8f414082610466)) (q (w 0xf02119c1dd10b2 0x70c3ca4261875e 0x166c42480230f4e 0x20a407280bf148e) (w 0x1e9c2d1402388c6 0x291c30986e90b36 0x184347810d01a2 0x168a01dc1470076))) (q (q (w 0x166c42487a70102 0xec0bb8745148e 0x20a4240885b0b12 0x1d8c072888308c6) (w 0xee0bc872502e6 0xec068837f0d1d 0x20a4240885b0046 0x1d1401b888308c6)) (q (w 0x8cc0b9876302ee 0x8e0ee8859047a 0x20dc0ee846510b1 0xaec01b40238046) (w 0x17402783c28077 0x5de02d83c28103 0x1f94133859f1051 0x14ca011c1dd0046)))) (q (q (q (w 0x28bc05a83970152 0x17a424082c104f2 0x1b8c09140a9886a 0x8ce1f98532816b) (w 0xa061d584ab0825 0xdfe2c682fb0169 0x28b21cbc3ad0b99 0x3f42b8836306e2)) (q (w 0x4bc20584cb02e6 0x2a400484350bd2 0xbc1cd8379072e 0x11c426540a9886a) (w 0x167c23f80a881fb 0x131401b40a98046 0x13c02682b886c7 0x1c8c2a3871086e3))) (q (q (w 0x14d455e4379894e 0x152c04d81d087cf 0x1a6c1ae86ed06da 0xaec16d8187053a) (w 0x1dc442a8037031a 0xde204dc7a90f02 0x1bdc47085a311ea 0x102401b82fb0b76)) (q (w 0x17a43bf84c5081e 0x120c39d8781086a 0x120441685a90b12 0x1b5c4cd880883a3) (w 0x17a413c85ab130e 0xeb441142bb886a 0xaec3d483790a02 0x1c8a15dc4350bd2))))) (q (q (q (q (w 0xebc20580790db6 0x26c41142db886a 0x1e40278821129a 0xf041e4838f0732) (w 0x10d42f4848105b6 0x28bc28c88c48137 0x1b84357809b04f2 0x16242f482bb0b46)) (q (w 0x7440bc8481105a 0x8c23184751402 0x230204dc59f0152 0x11fc04d40a984fa) (w 0x48c10b82908137 0xcec30c412385f2 0x118c40f41d18666 0x119413ec59f042f))) (q (q (w 0xac1eb42bb8136 0xd76232821685b7 0xcf21bcc3e5125d 0x10820fdc1fb0cb2) (w 0xc9441d433d8afe 0xf862d483e087cb 0x11de44484830e65 0xa52242c6cb156d)) (q (w 0x1184416433d867a 0xbb4246873a8983 0xcc01b44c5905a 0x108429a85f88067) (w 0x10d4071442192ea 0x138e177892281c7 0x14ca274c3eb0781 0x21ac3d24227844e)))) (q (q (q (w 0x13ae28d858f0d5e 0x106218fc31f0a75 0x260c4ef44198652 0x248414282768a27) (w 0x9de194859105de 0x1eda260c4c107c9 0x564126453b90a2 0x1ecc397858f0a36)) (q (w 0x152e3d187ad1552 0x1cea29dc53b0f45 0x152a2a8c7ef05ea 0x874044454b8a76) (w 0x243a044c0ab014e 0x2ac440f421d802a 0x87600c821c8ac7 0x8722c0c2ed0d09))) (q (q (w 0x29b22e6c47b0912 0x17e638585e19292 0x146c44486450b79 0x1fbc410873b0f7e) (w 0x1856147882d1052 0x1062217c42f0439 0x191453d441985de 0x31c17d85910b72)) (q (w 0xdee0b5837a8c8b 0x25f2328c2cb006d 0xd3c2c885a912da 0x166401b87df0fca) (w 0x9be567859504de 0x1f4c3ee82f50d51 0x145c4b3434f8b32 0x2b3c1a786f110f2)))))) (q (q (q (q (q (w 0xe84248832504de 0xd3e43d86a884df 0x9bc4d046598a2e 0x1efc342874084df) (w 0x16442ca80b10652 0xbec4b64685806e 0x1a143fa87350a2e 0x2b3c2ca80370b22)) (q (w 0x20f2342c3250b52 0x12fc45a468d8d52 0x1af613784910d0a 0x1c2c36bc66514fd) (w 0x1d1419488b305ea 0x2b3c13786bd0ff6 0x11a137c3250922 0x286c351850b0336))) (q (q (w 0x14dc28d894b1232 0x16a44b585910d5e 0x13dc28b870310d6 0x1204241826e808f) (w 0x7f42998a2e84df 0x7b438c42438486 0x7b621a8571116e 0x1b6c0f682430445)) (q (w 0x4bc204847f00e2 0x267424085970f9e 0x7b613785e30b2a 0x2652111c4750f95) (w 0x2c43ee42438596 0x191428d87f284df 0x29b419c83528a17 0x1a8619486a086a7)))) (q (q (q (w 0x1d4c523839d0c4d 0x16543f287df1256 0x160439d439d8b32 0x1b641ce83291496) (w 0x9d437e86651292 0x2b3c2da859705de 0x10341d184230906 0x164423f8475043a)) (q (w 0x14844064275806e 0x191424d896f0a46 0x1cd434282fb018e 0x1fdc3f787d30ff6) (w 0xe0401b859104ea 0x16d40f685970b32 0xfdc2418acf0b52 0x9d623f8475043a))) (q (q (w 0x2240ea828303ed 0x90c1dd82050442 0x1a941eb8449053e 0x165413a82cb136a) (w 0x6c2da8599159e 0x10341d784230906 0x75623f8475043a 0x1f4c3fd850b0e69)) (q (w 0x259c49587e48443 0x164411082ef12be 0x131c45a8037134a 0x16641d181d5028e) (w 0x120c56785a90b6a 0x1f94048871483ab 0xa1452586148123 0x1bf433289490122))))) (q (q (q (q (w 0x164411082ef121a 0x1c32121c5a90b6a 0x163c2ab427582b2 0x1f943ef87dd0507) (w 0x9d613a85d2873b 0x1fd43fd82830fe5 0x2f406e839d04ea 0x1a044a982df025a)) (q (w 0xf5c12180370596 0xbc03b8071088e 0x16541e483c1094e 0x75400d85b50b32) (w 0x11fc23a821d0846 0x7562cb8acf0906 0x287a121c3a71289 0x92403f85ab103a))) (q (q (w 0x25d410781290e2a 0x21e42e580c702e2 0x1ccc3a986650c36 0x1bf437887e10fb2) (w 0x257c196832f08ee 0x2b42f884e30b76 0x10d42d483810f7e 0x83e01b8591028e)) (q (w 0x17c28c864b1175 0x184c37e810d0b7e 0x31c44486490c0e 0x1d5c45f828505f6) (w 0x83c3f787d30e6a 0x120c23a80370b22 0x10d445a847f028e 0x16a40ea85e313ea)))) (q (q (q (w 0x7b42cb8599159e 0x75424083e483ab 0x7c29541d58972 0x3e4345401f843a) (w 0x106c3cf40f981ea 0x13dc4b488870de2 0x16a426685370a36 0xaaa0f6c5a909aa)) (q (w 0x21e4367849706ce 0xd4c01b420f91ce 0xb240ee88a30f5e 0xa0e2d085950586) (w 0xda155c7bd1579 0xb2401b42c38616 0x5cc330839e8593 0xa0c2d342cb8bce))) (q (q (w 0x1edc165874f0bce 0xe2422d42838902 0xb2e54486030e16 0x277a185c4f7082d) (w 0x7b62c781ed10f6 0x1eac156c4610559 0x17e44e942838506 0x57e2ac815e8713)) (q (w 0xda1cec3671019 0x118c3d443bb9006 0x106e14187b5082f 0xbc1e4878b00f1) (w 0xe7c3bc84ab0756 0x106e2f484350836 0x11de279859b0e21 0x106c263c4650f55)))))))) (q (q (q (q (q (q (q (w 0x1ed220dc2830f6a 0x144226ac28308ca 0x167c3d4450b8506 0x146c462450b8a16) (w 0x16243d987ad101e 0x21fa288c2830f6a 0xe7c24189e71406 0x196c2888399148e)) (q (w 0x144626a87ab0836 0x1cbc3de80c70455 0x220c241859b006e 0xa0c3da841b0a22) (w 0x142c3d084d50f56 0x297c450853c8a23 0x1ebc29b82aa8a43 0x166c3d982830f6a))) (q (q (w 0x106c540874f0672 0x142c3d084d50f56 0xa0c3da84170a22 0xaac24087b68557) (w 0xaae14187b5098e 0x135a20dc0f508b9 0x21c226ac51f11e6 0x1bac36f894910f2)) (q (w 0x35c01b450b8652 0x15bc43c80b281af 0x164430040b38c1e 0x3b42cc87a08a23) (w 0xbbc2c8895e8a3f 0x6ae0d580368a47 0xda0d0c1a1006d 0xa8401b429d853a)))) (q (q (q (w 0x14ae42f80368543 0xda14fc29f006d 0xc2401b42bf857e 0xa8e15180368613) (w 0x36a152c2a5006d 0x34c01b40db851e 0x346068803681a7 0xda06cc0d9006d)) (q (w 0xb1c01b429b8536 0x6960d28036858f 0xda2abc87d006d 0x69c01b42bd857a) (w 0xb3e14782ce834f 0xda0d8c28f0361 0xc1401b43198632 0x15664a98036860b))) (q (q (w 0xda183c307006d 0x263401b456f9362 0x16ae36e80368b03 0xda2f8c9cb006d) (w 0x61c01b45f993e2 0x18064418036830f 0xda30ac791006d 0xc5401b461b8e12)) (q (w 0x189e45a8036862b 0xda05ec0bd006d 0x1a5401b464b8d4a 0x1a1653480368cb7) (w 0xda098c131006d 0x5a401b40a5814a 0x1a2e1478a0282d3 0xda34aca07006d))))) (q (q (q (q (w 0x1a0401b46a393ce 0x6b60d680368d03 0xda0d7c1af006d 0xa3c36240cd819a) (w 0xb6147802c8d4b 0xda147c539006d 0xc8401b41f983f2 0x15e02b80368643)) (q (w 0x6ea01bc563006d 0x7420ddc4cd0a6e 0x1cea0e8c4a3093a 0x122c10e45399112) (w 0x14e4416456388fa 0x208229cc4890916 0x171c14289fb09ca 0xe6416f8291031a))) (q (q (w 0xa1425a89fb1042 0x1ea4164835112c2 0x6dc22c46bd859a 0x266a22cc2850562) (w 0x258414284b513f6 0xb343d482c906a2 0x1b660c684e08d8b 0x7742bb84ff1345)) (q (w 0x208c0de86d9052e 0xa144fd88210b2a 0x1ea4164835112c2 0x1b6632986bf059a) (w 0x13fc29b86b903c1 0x1ae41a188288d73 0x64c03382970aee 0x20842ca8823037a)))) (q (q (q (w 0xd444b0828513f6 0xd0e16687a90592 0x209417286d908b1 0x165441181bd1002) (w 0xb241a889610c5a 0x1b661a182cd0f52 0x25243838ac508b1 0x15dc27786c30d7e)) (q (w 0x13fc29b86d9052a 0x1b141a189031052 0x18b44fd88210d7a 0x2004412873b096a) (w 0x25840de82c9050a 0x208c16687a906a2 0x235c1a1c5db0b2a 0xd0a316c64f091a))) (q (q (w 0x4240f04343891a 0x191c31781dd09fe 0xa1431682b10686 0xd444b081bd0592) (w 0x165441182cd0f52 0xd0e198862a8213 0xac407080e90212 0x2004412862d1262)) (q (w 0x25840de82c9050a 0x208c16687a906a2 0xcc420341098b2a 0x94c12780670c57) (w 0x77427f81df03c2 0x191c3178801104a 0x219c15880e11262 0x6f416482850c82)))))) (q (q (q (q (q (w 0x165441182cd0f52 0x3a41a1835112c2 0x219c49882b101c2 0xa1440088250c82) (w 0xd444b081bd0592 0x165441182cd0f52 0xa5c0648406849f 0x24c40db83430662)) (q (w 0x3a407081bd050a 0xe6429c867c81d3 0xd444b082c9050a 0x7742a9824f0212) (w 0xd0e06489ac836f 0x784314886701d1 0x6f440088250202 0x208c0ee84ff0e02))) (q (q (w 0xa5c16687a90b2a 0x93c084882d0b22 0xd444b082c9050a 0x5040db882081d3) (w 0xb242ca882301d2 0xb343d4835112c2 0x87c18e837a81d3 0xe1c29886870eb2)) (q (w 0x16a41a9853707e2 0x26ec2d284e109be 0x154c27f80e9031a 0x93c444873b03ba) (w 0x1ea40de8109105a 0xb241668961050a 0x3a62ca882306a2 0xfc41c3863d0a61)))) (q (q (q (w 0xc740b584e109be 0xd4c39d86870eb2 0x3a42da88890b52 0x26ec0c681bd050a) (w 0x14dc27f855303ae 0x1162080c5951046 0x64c0c789310662 0xc4c25a82948213)) (q (w 0xc74343416b85be 0x208c29b84ff037a 0x282c1bb418f8b2a 0x5ac2e48519031e) (w 0x1b3c27785770afa 0x176c08486530d7e 0x209429b8101105a 0x6f414280e91002))) (q (q (w 0x4062ca882309fe 0x3a4080852d1051 0x1d844ac86b88203 0xa5c3ac82df0aee) (w 0x14dc25a83890522 0x6f41428781091a 0x176c0ee85951046 0x40407488fd103e)) (q (w 0x18bc03185f682d7 0x11644f986530c6e 0x6f440088250b52 0xa5c06185951046) (w 0x164438084870686 0x77427f816b105a 0xa142ca88230202 0x7b44b9882080c7))))) (q (q (q (q (w 0x208c40088250916 0x207c2da85530b2a 0xc042ed85e7105a 0x4060ee80e90f02) (w 0x5ae2ed88ff1059 0x101a0c7c0e90b4d 0x784070825300ce 0x4241588ac503be)) (q (w 0x239c43c862f045a 0x13fc320864710ce 0x200441281bd00c6 0x208c0ee8537050a) (w 0x5ac0c740638b2a 0x18c3d481010e76 0x14dc14283890eb2 0x18e2ca882303ba))) (q (q (w 0x207c033c5e7031d 0x94448a406380c6 0x27a410841018382 0xfec2af846d05a6) (w 0x1b3c370886b016a 0x1b7c43c8abd0dce 0x16a42c485a30bda 0xccc19d89268213)) (q (w 0x5ae24e84a30d3a 0x63e03789551031 0x64e4bc85110cbd 0x10ba0dbca5b0b95) (w 0xb7c15141df8846 0x2aa108c5bf031a 0xc140ba823f048a 0xf2c02881ae82eb)))) (q (q (q (w 0x1122028c6a30782 0x6be351881901b2 0x87e17c81990119 0xc1c2e282650f25) (w 0x1ed43cc83c90aae 0xf240af872a845b 0xce4019822d10b2 0x22c035415f81ca)) (q (w 0x43409b82f7007a 0x27ec01ec0cb052a 0x43c46b86130c3a 0x29b409a864f0caa) (w 0x57c1428593018e 0x39424787cb080a 0x1d941e7816f0672 0x12443cc881710a6))) (q (q (w 0x1d1c0ad84b908e2 0x1ae4158a471086 0x20ac03583ef13b5 0x20641d983c080d7) (w 0x217448080d10c02 0x111c415848907d6 0x183c43389568117 0x1db42cd810d1096)) (q (w 0x29b2065c05f01ca 0xac06580d10cea 0xf0c19c80e500be 0x1b943e58765080a) (w 0x2fc223808b13b6 0x56c238882b0f32 0x1ae3a3806b0117 0x1de2065c1bd12c5))))))) (q (q (q (q (q (q (w 0x21ac19e415f8bd2 0x19b20b7c59111ae 0xe4c111422d8736 0xec438c83c91482) (w 0x872111c4350db6 0x6ea11fc2ff0aa6 0x1b7c31a88e70ce2 0x91c2d1850d0a3a)) (q (w 0x8c2122c4a3093a 0xb9c375850d1292 0x163430485a3048e 0x13e434181990336) (w 0x29b20ccc285099a 0x664063872914d6 0x22ea0ccc4f90b1a 0x31c32a861313d6))) (q (q (w 0x1d9c3a48a6d0292 0xce429041998332 0x6643ae873f108a 0x168c28886e08333) (w 0x1fa4118c0c705f6 0x16340cc897f0e66 0x115442e41998702 0x6643f387470eca)) (q (w 0x43402f83c88333 0x22a2127c6550c26 0x4d409b85d50476 0x16a42938525088a) (w 0x84426d423b8672 0x84643586af0b1e 0x163c2d4823b0cf5 0xa2c2d48a948477)))) (q (q (q (w 0x1874385824f0476 0xfdc22586551292 0x214c43f80dd0846 0x149c19c8149099a) (w 0x1274237423b8a4a 0xa2c0e088a90c32 0x8ec15785f30b0a 0xe0410885270a4a)) (q (w 0x11241c7819907ee 0x2bc3e5859b01ba 0x1334241874710a6 0x16a405b8a471086) (w 0x1d9419c848110ba 0x165c3f3887f01ea 0x11fc2cf84750032 0x1c34c4211802e))) (q (q (w 0x17c0868467018a 0x18442f981c31176 0x112c25c82110c9e 0x3741c087cb015e) (w 0x1d9424187470292 0x165c3f3887f01ea 0x11fc2cf84750032 0x9e451740c5802e)) (q (w 0x1f1c38d42118bd2 0x863eb83290042 0x22c43aa84f90f99 0x15943a180210fe6) (w 0x132c04f82810a6a 0x89c108817b040a 0x22ec03b855705be 0xe3c0cc80c50022))))) (q (q (q (q (w 0x166c06e80f50892 0x1f2c2cb84230956 0x2dc5238483015e 0x167c23a801910fe) (w 0x86240847f002e 0x1d74387806902c1 0xda4190818d0f2a 0x57c02b81bd0996)) (q (w 0x11dc16882ab0bd2 0xe3c0cc8021030e 0x166c06e80f50892 0x1f2c2cb84230956) (w 0x120c05780170b3e 0x2dc52380c50fae 0x11fc23a801910fe 0xfb42d140218902))) (q (q (w 0x15e1c78321031a 0x132c1b482110d29 0x19943b4409f8bd2 0x16ec04f86fd0fa6) (w 0x52402b82df044e 0x1ccc3a987e90b52 0x1f5c01087dd12fe 0x120c2408199018a)) (q (w 0x165c2cf80af0016 0x3d406e859b0846 0x12ac224838f148e 0x21fc05b80170f96) (w 0x8623f84750032 0x89c2e9809f0fe9 0x257a04fc84d05be 0x27b2062c84d1382)))) (q (q (q (w 0x6cc4e78abd044a 0x1fd42f482c708ee 0x27c14f8321018a 0x163c0a483390a42) (w 0x212c41e87df0ebe 0x1204010884d0e82 0x165c2cf800b0906 0x3d406e859b0846)) (q (w 0x21fc05b84ab148e 0x2e23f84750032 0x163c28d87a71189 0x2134425883d1092) (w 0x30411e82208043 0xb7c1c7805709d6 0x1b8443585a90b76 0x2a6c42040578b46))) (q (q (w 0x1b7c43c80570eba 0x91446940578b46 0x21143b3885b0672 0x21e41c7838100ae) (w 0x15e3eb85a30dbe 0x1fa404fc5130615 0x15a062c7dd0fca 0x15e1c780c50f4e)) (q (w 0x210c42c809f10b9 0xe3c005802100ae 0x2dc07a8a470892 0x165c43f859b01ba) (w 0x1204225859f0032 0x2e241847f08ea 0x6ec56284d51575 0x239c43c86b10d9e)))))) (q (q (q (q (q (w 0x246437886f70df2 0x133427b89df0b1e 0x10f202bc5a90a6e 0x15c421809f8732) (w 0x214c3f3885910ba 0xb6a02bc3f70896 0x291c0b0c3c30f16 0x111c0b0417b8732)) (q (w 0x21143e6875c82c3 0x8e01187fa830f 0x168c123850b0a36 0xce4122841c8333) (w 0x61c0cc876710b6 0x15c3d380c50fae 0x6c0bd83810896 0x14d40108449071e))) (q (q (w 0x1a3c54080530502 0x5ec0b084490736 0x12ac2cd80dd0b3e 0x77c3e5859710fe) (w 0x11d4240801b043a 0xf9a010c00b08fe 0x1d7c11182810672 0x1a9c540804d00a6)) (q (w 0x1e340b084490736 0x1204426884b0fbe 0x842cb84350016 0xeac255859b10fe) (w 0x2a3407d40578b3e 0x21fc01084350016 0x1dda062c59f0756 0x1dac03c878302be)))) (q (q (q (w 0x22041eb415f801a 0x1dda0b0c3ab02c2 0x2af40af83290422 0x1e7402b83ab1176) (w 0x11fc24081ff0a66 0x31454081611482 0x166c00584350956 0x1dcc3cc802109e6)) (q (w 0x2c0628a8102c2 0x12ac0108597086a 0xc9c1ab40578b3e 0x1bac07c86650652) (w 0x163c2d181570bd2 0x1e7452086d10cc2 0x1dcc3c4872d0f32 0x58447d8139001a))) (q (q (w 0x14d4478805301f6 0x2c241848100ae 0x12ac43f8597086a 0x8427983ab0b36) (w 0x11d423f823f0b3e 0x21cc013803e8017 0x146c435880b09d6 0xfe16f895e8043)) (q (w 0x11ac339869f0949 0x14e43c86d30ba2 0x298202bc00b0fb1 0x1bea062c28505da) (w 0x3e61948a610afe 0x7dc02e8447078d 0x34434d865100e2 0x1bc524405d81b2))))) (q (q (q (q (w 0x9641cc871d1052 0x1743d4803704ae 0x20ac06880d90d36 0xde12484b908ca) (w 0x131202ec5d70c4d 0x4e63f780fb85de 0x101c52382eb1041 0x15d448580bf0192)) (q (w 0x209429b886f07fe 0x38448b81c11002 0x1654411828514c2 0x235c32e887910ce) (w 0x32619483570cbe 0x112401a82250361 0x1cea070c4e109ba 0x69c272415f8906))) (q (q (w 0x53e0a7870482c3 0x2a220bdcaa50795 0x29d401c4187869e 0x66619486870afe) (w 0x6ee0de83290d0d 0x7063f781831051 0x153c42a80c306f1 0x133427c858b09ae)) (q (w 0x119421a881e83ff 0x5a60b98168840b 0xcfa108c42713ad 0x20aa110c48f0a52) (w 0x8ee41c822388c2 0x159c0f585a706ba 0xe6421a84dd123e 0xac03c868b08ba)))) (q (q (q (w 0x10941108471148e 0xf041f584350872 0x88211ec399078e 0x8fe279848908f6) (w 0x1d62122c481042d 0xd5c18e80df028a 0x1cc206fc801104a 0x37c3f781458bd2)) (q (w 0x434094807d00f6 0x291c05c80b702ae 0x8b403b838d0e3a 0x1b842d185010f52) (w 0x208c30986050cbe 0x102420686f30a22 0x20b450082fb072e 0xe6454f84b50e76))) (q (q (w 0x17c23a84350b1a 0xac03c407b8db6 0x5142658179148e 0x1b6c21a8399025e) (w 0x28c2b840b98bd2 0x118c03d40a38996 0xd7423f8465048a 0xac523407b847a)) (q (w 0x16a428c864481bf 0xe642cf87db09ba 0x7a40d841458016 0x8fc0a2883a845b) (w 0x119403d800b0e7a 0x1d1c48087e680f7 0x8fc2cb859f10ba 0x17020a2c07b0016))))))))) (q (q (q (q (q (q (q (q (w 0x181c2b686fd0a32 0x1ff40d885cb03d2 0x1adc20580b90436 0x100c1dc83bd01be) (w 0x1d1c0a2823d0732 0x2e603d885d031a 0x2e41d6879b1515 0x51403d882b047a)) (q (w 0x86c116856c8173 0x183401a840b0806 0x291c2948a7914ce 0x8f41cc80b908f6) (w 0x247c0a2807b1056 0xe640ea80e080f7 0x14a42eb85688173 0xef420580b90d6e))) (q (q (w 0x1ec2ca84030772 0x1ee1cc823d028a 0x1ee03d86a5148d 0x2e600a842504c1) (w 0x1e40f585a71595 0x247c26e84390ace 0xe3435583c70782 0x120c54f8a47019e)) (q (w 0x1ec245847d0172 0x37c0bd40e18732 0xe6403d847d01c2 0x1ec06b8a4680f7) (w 0xf0421a822081bf 0x2a7c1c683d107ae 0x37c1cc807b0d46 0x2e4218877481bf)))) (q (q (q (w 0x1ec342839901be 0x37e23182048173 0x3861d9878b078d 0x169c07080df0475) (w 0x247c26e829b0ace 0xf7452384710eea 0x1a8c34280b908ea 0x1ee1cc8a9f00f6)) (q (w 0xc1a05cc24912e9 0x1d1a06fc5c51372 0x56441c81458906 0x20e20bdc7fd02ce) (w 0xc452341e98906 0x11d40ef814700e6 0x20e43cd809700f6 0x5243b281570e4e))) (q (q (w 0x291a018c1e90e8e 0x224037868f123a 0x1e6c21580970062 0x55c3b2872708fe) (w 0x77c0f487470292 0x51c03d883908ea 0x33e0678a468063 0xf0a102c06f0421)) (q (w 0x285408c8409031e 0x33c2b18427012e 0x51c03d8399153e 0x1d940b2872702f6) (w 0xc40ad874702aa 0x75c1d7802c8063 0x35c06a876d1032 0x1ec24680cf148e))))) (q (q (q (q (w 0x2172016c07b0ac6 0xeac53c80d591fe 0x20ac142808b08ba 0xe6435180b71386) (w 0x20ac523802d0e8e 0x1ac3f3411988c2 0x464347859f0f16 0x11844158a470056)) (q (w 0xae2016c02d00f6 0x19f208cc1ad0076 0xb441c847f0902 0x6ba016c07b0732) (w 0x20e423a81df0102 0x20ac1cc811908c2 0x20654f807b0b3e 0x11d40ef8177035d))) (q (q (w 0x2a2c016807b0732 0x2062cf882b0102 0xb41cc805b078d 0x1804068868e80b7) (w 0x16c08cc07b148e 0x35c03588ae80b7 0x11844158a470232 0x16e04087e700b6)) (q (w 0x1ae23a81df00a1 0xe6454f805b1072 0x2a7c035405b80f6 0x2a2c035c07b0732) (w 0x37450987648103 0x22c0de845d13ca 0x167c3a3884b0fce 0x46406b83b314fa)))) (q (q (q (w 0x964040882b148e 0x20e401680310732 0x1ff403d885900d6 0xfcc463403180b6) (w 0xc43da8161014a 0xc6016807b0732 0xc448f829b148d 0x11d40ef83ca8063)) (q (w 0xb403d83991072 0x2061d583c680b7 0x29e2045c07b01e1 0x22c01683990102) (w 0x105a016c05b0446 0x1ed202dc4c70016 0x248a040c05b0b2e 0x120c39740a58b22))) (q (q (w 0x1e8c2cc87a10df6 0x1ebc29b85a90506 0x3c602d87b50b2a 0x147c2cc82750f41) (w 0x120c21484cb02e2 0x3c43d985e3073e 0x2043d482830f46 0x14ea078c05b0f6a)) (q (w 0x1ed414180f10906 0x1ed418685b500b6 0xcbc4ee40f180b6 0x1cbc29d814d12ee) (w 0x1d3c24084830f6e 0x1ed414187a301e2 0x3c604087a900b6 0x5363d580811281)))))) (q (q (q (q (q (w 0x12040a640f181e2 0x1eac241854a829b 0x5343db85a9055a 0x55602d87b50506) (w 0xf0445b840f073d 0x116c1d18155086a 0x1c2c4a482af0b0a 0x1e8c55488610c06)) (q (w 0x1eac07884910506 0x3b402d87b5055a 0x1edc04087a90f42 0x16c3da8599029a) (w 0x129a0b0c07b02ab 0xb2c38983a3086e 0x1e8455480ed08d2 0x2043d482830f46))) (q (q (w 0x1c2c33282ad0f56 0x1ed42ca87af0a2e 0x1edc078849100b6 0x5843d98599029a) (w 0x12fc0aa805b0f6a 0x16c3da82ad0f56 0x1240e2405b81e2 0x2060c688548093)) (q (w 0x1722078c17f0975 0xeec40c414d8a5e 0x1e6445683050cb6 0xa3a0aac2bd113e) (w 0x5560aa80f301a6 0x586354887b12ed 0x14dc47388791445 0x104a0bbc62902cb)))) (q (q (q (w 0x4144bd409d813a 0x18a401c823706aa 0x14dc0b281bb0cba 0x208c41484ff04b2) (w 0x4160eb83290b2a 0x175c2d38599059d 0xca0b2c1d706a2 0x594240881f00f6)) (q (w 0x59402e805a82cb 0x24220bdc0fb00bb 0x1cec14888d70cbe 0x1740bd848d096a) (w 0x1f64240881f031a 0x12d454b405d8b32 0x1944194828501f6 0x120440f816711d2))) (q (q (w 0x208424685990fb2 0x59402d805d14e6 0x1740c187ee80bb 0x18c098405d8aa6) (w 0x412031ca2b0bb6 0x1fbc2cc87d9037a 0x1654411805b00c6 0x41631380fb80ba)) (q (w 0x28aa098c2990b9d 0xd9c30c41658652 0x1abc12a86cb02f7 0x15d4105814b10ca) (w 0x173c43b8a0d092e 0x52e27b84cd0a6e 0x1c2c3328037046d 0x69c14e403782ce))))) (q (q (q (q (w 0x63414e417f8ca2 0x173c2bf81010296 0x14dc4008825006e 0x208c0b281670ca2) (w 0x208414f88290b2a 0x194402e8a2b02fe 0x207c2ed87ef01f6 0x52a01bc1050bb2)) (q (w 0x28ac1948a7f11b6 0x20940c681a71042 0x1fbc2ca88231002 0x1cec11482df103e) (w 0x197410786628203 0x133429b832914fe 0x137c410414b89ee 0x2004412814b02cb))) (q (q (w 0x1cec08085951046 0x170c3c083070632 0x176440f803705be 0x3ec08285db0fde) (w 0xde515805d1052 0x207c0b381390191 0xdc03187ef03aa 0x28ac02e882901f6)) (q (w 0x1760d3805a806f 0x24b2031c5df03f1 0x298432f857b0afe 0x6f415a40c986ae) (w 0xb442140fb89fe 0x4e62c883168203 0x16a0a5c2fb0b79 0x8ac41d417f83ea)))) (q (q (q (w 0x11ec00a4183817e 0x23e402d418f8912 0x6b603d882e834f 0x31c26c858313f5) (w 0x1234224873d071e 0x18920d7c593032a 0x238a0e2c4b30962 0x54c3ad41f58912)) (q (w 0x59c4de41f982ce 0x4ac2198a988417 0x13c3e2813b002a 0x13e0498479056e) (w 0x85a095c1670e3d 0x4ee241859f02ce 0x83e09d81671505 0x84604a84370051))) (q (q (w 0x15bc04185ab014d 0x3cc1a4815501a6 0xd2c04a859908f2 0x6c4ce87988107) (w 0x1d9200dc0830c2a 0x83c00d859902a6 0x1c9a00dc13b028e 0x6c041c1630b32)) (q (w 0x4ec041401b8276 0x10ac0438a988107 0x214436813f06e2 0x25621d87990126) (w 0x11e451380870dc9 0xae43e281550316 0x21e04a843b0b3a 0xc14295865b1031))))))) (q (q (q (q (q (q (w 0x21c053c34b10da 0x29a043c799012a 0x84440c40958f32 0x5540c58a250c86) (w 0x33404a859d0572 0x5d414f4087810e 0x13e15c8371009e 0x1b432689cf0539)) (q (w 0xd2c4368305062a 0x24c08d8349009e 0x1d943cc80870012 0x6c04181530b32) (w 0x260a3813b041e 0x1cea00dc1590e8d 0x167c00d815908c6 0x260048599009f))) (q (q (w 0x16242928947048d 0x2415f804e80db 0x123441d404f8906 0xafc13e88388107) (w 0x260b3804f0012 0x1aaa027c4650d55 0x165c40c84650016 0x256231869a810f)) (q (w 0x27d42b8824902d9 0x22cc2e784910a6a 0x219c4a4865d0e16 0x6f42d483290566) (w 0x178c0ee86a70eee 0x10d404a87990b2a 0x824347869b01da 0x1e62053c38b00b6)))) (q (q (q (w 0x29c3b984630b32 0x29e1c5800b0d36 0x1a6c05381d50ef5 0x29e1c581e70016) (w 0x165c3cc404f809e 0x11841c5869b009e 0x1aaa027c0a70d56 0x10d40ef40a788c2)) (q (w 0x34e25983b6819b 0x4aa08dc4ad0389 0x10ec054412b82c6 0x4ee03d89a48153) (w 0x246209fc4ff0371 0x162c10a41558a86 0x5b61c1866682c7 0x28a0b7c2ef02dd))) (q (q (w 0x171c06f40a38876 0x5d62c8866881bf 0x16a0c5c26d00b5 0x98c02d41a18342) (w 0x71613c805a8373 0x16a0eac2c500b5 0xb0402d41df859a 0x826163805a83cf)) (q (w 0x16a107c27b00b5 0x1c402d407780ee 0x6960d2805a80e3 0x16a108c2bd00b5) (w 0x72402d41c7838e 0x73e0e7805a8393 0x16a0e6c1cd00b5 0x7ac02d407580ea))))) (q (q (q (q (w 0x72e0e5805a83d7 0x16a10ac65100b5 0x7bc02d41f183e2 0x7de0fb805a83df) (w 0x6ca02dc1f300b5 0x75c0d841b383ae 0x7ce0eb82d08363 0xb3a03cc1d700f1)) (q (w 0x164427141d783ae 0x862c78020842f 0x137427082250361 0x86e177895e8363) (w 0x120c02780db0891 0x48e09181fa81b7 0x21c34d80db014d 0x1e409780a2814f))) (q (q (w 0x8541e588090782 0x29c027899d086a 0x1aac34785e30b2a 0x2b1c40c844b08c2) (w 0x27a4553404f9032 0x13c043809480f3 0x2560f381a6810f 0x28e42981dd0fed)) (q (w 0xd1a053c20906ed 0xbbc53d40db8a82 0xce4556816a825f 0x21ac26985170bda) (w 0x168c36f88790dc2 0x1e3c22e416b8b52 0x173c06e84910afa 0x252419c8875083a)))) (q (q (q (w 0x1b7c43c88e70dd6 0x7ee29b858d0b46 0x20c2110c59f0fb5 0xca410942298b36) (w 0x154c1148213803a 0x20ea115c82f0b16 0x153c05f827f035e 0x1bac37086070d5e)) (q (w 0x162c11588370b46 0x6be41781950a0e 0x30e0618289052d 0xbb417780830e79) (w 0x42429b82288457 0x207c28d8833100a 0x20c2116c46508c6 0x166c3ed875b03f6))) (q (q (w 0x158c043859f01a6 0x154c116882f019e 0x1194231881f08be 0x33c04f8992819f) (w 0x27e2da84650aa6 0x118c40f859b1171 0x1d6a067c46500f6 0xac1e3422d87b6)) (q (w 0x8ee50286248057 0x11243ed81830e79 0x8ec23d859f08be 0x1194231881f0c02) (w 0x2dc07080868307 0x118c40f845d0892 0x13a431240b788ca 0x1a8c35540e188e2)))))) (q (q (q (q (q (w 0x18ac029423b8c02 0x2032029c833100a 0x36c02989c70886 0x244c33d8a6d00da) (w 0x201423185a913e6 0x66c43584651066 0x1b7c473804503fe 0x181c2668949050a)) (q (w 0x168c37086af0dd6 0x11f431240458b16 0xf1452740538916 0x1b6283858b05de) (w 0x36e1da81cf09e9 0x277a0ffc4fd0451 0x15ec11ec537024e 0x239c4c5423f8a36))) (q (q (w 0x252c12486ad03ee 0x13c0c6807110ca 0x160c2bd8681053a 0xaa40c3404f89ee) (w 0x180402782df061e 0x14dc2d085990fb6 0x13e164823f0a36 0x1461cc831b00a1)) (q (w 0x154c3c2804f105e 0x113c33d404f8b6a 0x16a428b80f10e06 0x12ea11fc4cd0b1e) (w 0x113422885870d7e 0x165c40f823f048b 0x16a4417858f099a 0x1e142da804f00a2)))) (q (q (q (w 0x1fc416484d10aa6 0x5f2027c7f103ba 0x63c223820501a6 0x1a04043848d053e) (w 0x1e1403186010efa 0xe3c04082a080c7 0x1804355823b01a2 0x63e37f829e8103)) (q (w 0x21ac2d4858b0dfd 0x2da11fc0250dc2 0x21541c786b701c2 0x35c11f829d031a) (w 0x21ac04083b3031e 0x16a401286e10d5e 0x207c30080631076 0x162c27388b908c6))) (q (q (w 0x18e41b807b105e 0x206248811b0459 0x13c41c80630fe1 0x117407a86aa80c7) (w 0xe4c07040b793ca 0xe8c05b811b0966 0x239c2f989d10eb6 0x9437586df1292)) (q (w 0x139c45c8463103e 0x6f403d882f099a 0xaec3ed80630412 0x20e430087f1106e) (w 0x23344684063809e 0x1bac36f894910f2 0x29dc48840e18672 0x39407085a30aea))))) (q (q (q (q (w 0x11cc51f40e18672 0x8ec1d5864b130a 0x1e144f280b70d56 0x16242b540f58c02) (w 0x124408d84891076 0x207c070875b01ea 0x63e27e853708c6 0x118c40f80630442)) (q (w 0x207a027c04f1072 0x18e41c84630b36 0x13e02788310b2a 0x20ec1e083a30089) (w 0x20bc24483930862 0x17843ad422d80f6 0x20401280b70dd6 0x27fc35a810c847f))) (q (q (w 0x1464063815701ba 0x15c42b9873d0526 0x8fc41d832b091a 0xe3c02f80770e3e) (w 0x10941e083c9005e 0x164c3c286250f96 0x8b40d781c5105e 0x1ec45c859f0fb6)) (q (w 0x77441c859b1062 0x6be02787f10aa6 0xe8c11f839b0305 0xf6423d883b008a) (w 0x167c3ed822d035e 0x20e42cd88311172 0x154c03d81dd105e 0x1cf2022c04f0fe2)))) (q (q (q (w 0x1bac08b86070a7a 0x5ac2d180810eb6 0x1634225880509fa 0xf4c1108229106e) (w 0x20423d883a8103 0x45e2cb88388103 0x206022804f0102 0x27e04f83ab0ac5)) (q (w 0x27c39e81ff0461 0x45c04fc8370b22 0xe6c015844882d7 0x7ec3ad811b016e) (w 0x167c41887db09fa 0x1f2c2cb88390b36 0x2040b5883b0912 0x13c3c28045106e))) (q (q (w 0x16a412280468057 0x5040ef85a7111a 0xa140ee8593099a 0x222c2d3404581da) (w 0xfcc0d8867d03be 0x291c27084dd006a 0x1f6c022882f0732 0x20c402788330b32)) (q (w 0x20e40ee85530b2a 0x1fc4015881f08c6 0x18943e585b28057 0x4e432740358f0a) (w 0x6d412481f6808b 0x13e17a80ca808f 0x2061ac8aa30cb9 0x26ca05bc2591321)))))))) (q (q (q (q (q (q (w 0x20bc27b8081008e 0x3e416f829d00ba 0x169c2f7848d0e7a 0xca41a880b7042a) (w 0x20c441b853712f6 0x1f6c076802b0b2a 0x17bc2d340478b32 0x6ea02ec215091a)) (q (w 0x17427f81bd0072 0x14dc4bd80470416 0x16544188351106e 0x16643ed80ed0056) (w 0xa8c0d9820e8073 0xe6c18280850156 0x35c1e5826b012e 0x4ac105843900a6))) (q (q (w 0xac3c2814703f2 0x1cf2023c03900f6 0x10e4029871f02ba 0x27441d183c9084a) (w 0x194c43386bf0cba 0xca40de84fb0566 0x16643ed80ed0056 0xe403d882f099a)) (q (w 0x14e2ca8831103e 0x35c14f82df0ba5 0x175c41d893f0e7a 0x11c02982150b4e) (w 0x3b401c807b105e 0xac2cc87db103e 0x11ec01a40398b2e 0x207c244818f106e)))) (q (q (q (w 0x8a401c883908c6 0x118c40f859f0fb6 0xcd2023c0391072 0x82c023883b0b12) (w 0x167c3ed83290e7a 0xe441c8463103e 0xe403140478056 0x63c01a883680a7)) (q (w 0x11f424580531062 0x207c2cf87db008e 0xd601c883908c6 0x41c10580c10105) (w 0x295a01cc0350056 0x117406e8047818a 0xac194878503ea 0x11a029c039006a))) (q (q (w 0x14c08d875b01ca 0xd401583290912 0x33c38d40538072 0x14c41d809f05de) (w 0xca408b858d0072 0xe6110802b006a 0x14e40f84631505 0x11c41d405d8072)) (q (w 0x1f6c07683290d42 0xe440f802b00ba 0x4bc0414047806a 0x235c023810b0416) (w 0x1743ed8a4b0c9e 0xac01a8039103e 0xa8c0f981ea806b 0x37c3054039853e))))) (q (q (q (q (w 0x2b439c883b1326 0xca43c2875b03f2 0xb7c417858b0056 0x11c08d80f4808f) (w 0xefc1c980d10072 0x180408c823b0d56 0x20e401a802b06a2 0x40c5304039854e)) (q (w 0x11e14283291216 0x1da02ec22b0055 0x23dc33c860903b6 0x11c083810b0256) (w 0xd401c858d00ba 0xac19485971072 0x4ac0d140398442 0x1bc0de85010e3e))) (q (q (w 0x167c3ed832900e2 0x20e401c859b1062 0xd402f802b0b2e 0x13fc0bb81e28073) (w 0xe4029404784b2 0x4341d382e080a7 0x82c4e8854314fe 0x133427d874d0e7a)) (q (w 0x197403d882f091a 0x219c41b86bf0c26 0xacc02386530caa 0x1f6c19480ed037a) (w 0x20cc402883b0b32 0x20c4015803500be 0x207c23188390b2a 0x13ec278405d8072)))) (q (q (q (w 0x22cc4178451099a 0x20dc35f870b00f6 0xacc02386531292 0x17c19480ed037a) (w 0x1654418802b006a 0xe440f84631072 0x16643ed404780ba 0x207c2318839008e)) (q (w 0x1dc01a40478072 0xfc14f405d808e 0x24fc03882150c36 0x118c07688390d42) (w 0xe440f80350256 0x163c015805d008e 0x1a8403d8050807f 0xac3c2812b01da))) (q (q (w 0x16d402e8039103e 0x169a01fc03f105e 0x31410a86810b8a 0x1d4355848d0e7a) (w 0x20e409580ed00e2 0xca401f883b08c6 0xe440f80350056 0x1f6a015c05d008e)) (q (w 0xa1a015c02b00a6 0x72c04a403585ce 0x3c043403f80e2 0x12bc007c019002a) (w 0x11d4066401588ea 0x25244ab40198996 0x5420784b6808f 0x11fc26580fd0e46)))))) (q (q (q (q (w 0x17617387ec80a7 0x21a031c47b001d 0x3600b800d0026 0x30a009c4650071) (w 0x13dc0804017833e 0x7542d340399096 0x20e258800e8103 0x492042c00b0055)) (q (w 0x77c2d34095822a 0x14dc098409f8bca 0x2de2ce87e68157 0xe54562855d02f5) (w 0x191c47388790d9e 0x30626685370c82 0x21d2061c3950cd5 0x239c4a486c9073a))) (q (q (w 0xbdc17280c30d86 0xa1406380c1052a 0x30626685930a6e 0x124c2d786930979) (w 0x3741e184150182 0x210c22e80750736 0x12cc01687cb142e 0x112c29b83890eca)) (q (w 0x212c0ad881710a6 0x341fb88590072 0x11ec2e684891386 0x3062cd88390e8e) (w 0x31601681ed1085 0x205c429844b1096 0x52c28d81008197 0x31c53d86070dfa)))) (w 0x217406580b705f6 0x216441c87470182 0xc1891a 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,419247152002633912475140212974032112369668),(2,1391642524783001622),(3,1769950938648330244),(4,100609676443681),(5,1843415),(6,163),(7,14631420108),(9,15034146937),(10,123710025072799),(11,6247705149970195509010254652399620),(12,140752589668512),(13,1116978477548445729),(14,287235942837641611328084156457),(15,8855450585157201887367),(16,567611759503734256304188012201544482357277),(17,16107044928),(18,206716307046501),(20,7674638256168252850309),(21,1835104),(22,16644874360),(23,13960265861),(24,136354810757172),(25,1026874047126208553),(26,11363757363134139375636),(27,139104932773974),(28,1117019159479066729),(29,106115288719412),(30,1038075614322567142851664483102538892321925097816324424594128961175570),(31,1085473625350397992),(33,886461786031288140784654999584),(34,1400688211776733237),(35,15975344272682642645023),(36,262464748901864310168371920935),(39,37782732185000560977772573),(40,1135039062861955124),(41,633901471333108010338823569568),(43,123707272642614),(45,792724804889280552),(46,1711436585662636085),(49,16980230348),(51,1121520016636256342),(53,15369773108),(54,4612231009511999447081),(56,9195020328),(58,9195003944),(59,9731907624),(60,7748182559818357654923888069771280),(61,1974501),(64,140754199961640),(65,1004420928229703839),(66,1761376),(67,9798992004),(68,515044717463179285298995593348),(69,2064613),(70,37783101291044111051563044),(71,389300641935232441916208542080267184160785),(72,96722920826060015942467638),(74,386607625934602947442883108186377607593996),(77,1013416031312355440),(78,71939277558301698171461791),(79,136905372475432),(81,65978214735936),(82,169882935590965),(83,77378373754336014173110312),(84,8892344059556766269576),(85,36876406948852789460729918),(86,4612208471722452025376),(88,4612194981814492127285),(89,5699990996772721935659612351742014),(90,4612231017761222754364),(91,136354944974902),(92,1441249195926757405),(93,67102393472023290514137230),(94,84672462872628),(96,626472622134664606010457890856),(97,3991987216445864941503620972782266136431878188),(98,5030347102987379640245368560205890),(100,309517653216830649460676886550),(102,15101280465),(104,10000425012),(105,118211392823431),(106,9298275971831456743453),(107,10537312308),(108,10000310324),(109,130857386958888),(112,544996035031130143),(113,9445818456957900816520),(116,1121513967912951894),(119,1396163717401862163),(120,4501514517374651056198),(121,9150409306713055330424),(123,4612194981816908087344),(125,37783101291036414134525983),(130,9445872513348574822452),(132,309521583996848027255427629122),(136,37783433390982034291671069),(144,981889732597473426),(145,34714098371530808207300683216718001442246722043924),(147,943345372953688209717109497897),(150,1135012671898615963),(154,232751467765222564116929134614),(156,1878069772278005813),(157,16913309921),(159,13208377720165357707305),(162,136354542321692),(166,9445872508401712857260),(167,4612122911575399194653),(168,10330316304961767612424),(170,4501473984978004402223),(175,123709420126236),(176,37783101282029215551029279),(177,126035128925836255146295341),(178,1062967170810282070),(180,72846082535910471099473972),(182,3911115110478942609412),(183,15385147566805177770004),(186,113949707990238809494560788),(191,828753601908244520),(192,224307217989731),(194,13208377720165559099433),(195,4612194981816908103740),(196,170427993702431),(197,106114751766568),(201,309519164374096156698660306964),(204,4058752127206559244326),(206,10773132750418941878276),(208,95118829191208),(210,90718635196456),(211,8892199939422297325608),(212,131955757547617),(213,95118829854772),(214,132506184351840),(217,1026915284114505769),(219,1607853790005067805),(220,106114751782952),(223,139104932593728),(224,1121513962476322880),(226,132504104607784),(227,100617059360808),(228,96218475716648),(229,100616522227752),(230,127005875298344),(231,127004801294376),(232,32040039443471537736613919),(233,131957436063921),(235,864792845494951977),(236,4612194981816908365865),(238,16711688304),(239,136902151184424),(242,10920981455571303825425),(243,106115288719400),(244,136349978919008),(245,101715899654184),(246,309519165886922851918858076226),(247,6789194543930004275240),(248,828759099600830504),(250,139102650949794),(251,828759099600601128),(256,105015575683230),(257,37783101291044110716018729),(258,113812608000135),(259,13245325257006199382081),(260,106115287646248),(262,102266259734690),(264,101717106917416),(265,35062981303423047653826601),(266,136901613223976),(267,169882935631925),(268,35063018219430295808540720),(269,4612208471721982205984),(270,131956026753228),(271,4612194981816908029997),(273,136353804124257),(275,1135037413527748797),(279,131956495745052),(280,4612231017760953901085),(281,138554371768492),(283,1441187618577842208),(284,13208337187768711503919),(286,37783212016548400759349289),(288,860288146021327007),(289,153825244208511947824550666482823995916327),(293,136903559790678),(294,309521886338974364513270726688),(307,136355548889175),(308,563001634159239199),(311,564555668651120852798290796597),(315,562985691240636457),(326,36876517584271886373928979),(334,103366442385460),(335,103366442254388),(336,101166076821556),(337,103365100077108),(338,846777896022474804),(353,106115556941876),(356,136902151184436),(362,1396149423549374486),(363,563003283426680863),(364,37783101282017120587538480),(376,123708212650120),(385,34155954888307702462160927),(388,106115557072948),(389,13134644792563942072388),(390,16711950460),(391,4612194981816908087334),(392,3547423),(395,1878069772278464572),(399,4611978784842451255318),(400,103365100068916),(402,138555177050236),(416,869299742987010207),(422,549703412597448901392638066830),(429,11806479192864413949969),(433,77380144655275139454468148),(446,633883637574033570398586331237),(447,4612231013362907389981),(448,1491011),(450,1612350795985772611),(456,178125984538633),(464,136905304703030),(468,107599010140683813456879657),(477,103366442131508),(486,15053020595190753755202),(490,1720442135247331383),(491,932334193106534532),(493,4612231011163213062175),(495,35062058772539289297477652),(496,563009331411722271),(497,37783433336941040001228877),(498,138555176222816),(500,13758939272),(506,4612194981816908103728),(511,210014103412795),(515,421967749342159459622661963987299036446724),(524,4612194960923100094484),(525,999917328065093779),(528,63144820767606640187875270311375446045),(533,9150598493085333971064),(534,4612140917726027964445),(553,10330604571072852557832),(554,562980193548099613),(555,108202919607636519708975187),(564,1441214007528054801),(578,125732897434907099368128553),(602,963856087936049173),(608,138555176960124),(615,13208364209366676987945),(617,563016481458937918),(629,15385147569556574478404),(648,1878069768117198868),(650,111234310031324049505558573),(651,1720443784716410974),(657,562985691240636448),(662,136905372475576),(665,1135037413527748780),(671,1720442135448510495),(674,33854018585804027250196524),(679,11363739315200122454036),(680,7896071240446439505981),(684,101166680801332),(688,93091014645392451370721300),(700,1387154319325175837),(704,968361341596360756),(726,11363649248705133256724),(728,562997786539647005),(729,132505044304008),(741,1387177408263913501),(758,13909408048608418078797),(760,869298094457782324),(761,170427993604127),(762,1751958533056086060),(763,1787965337157812228),(764,869298094457651252),(765,1823994134176776196),(766,1842008532686258180),(767,3514711),(768,1089588),(770,3514653),(771,3547445),(774,1117025213370474616),(777,3514649),(780,262470492037476332793191841836),(782,3514655),(783,1085494518889906311),(785,3252517),(792,3547433),(793,277330608654923736974124138512),(795,1783483730447679532),(796,1819512527466643500),(797,1842030525603495980),(802,4612235516959246426141),(811,1391629878520086536),(812,4612194981816908365884),(818,3547457),(825,1787978535861379090),(827,114360417583239),(829,15385134060406556999730),(830,1135039062862299332),(831,15532708012996233412658),(832,103366442246196),(838,114856439392553120092176444),(840,2810177),(843,1004416529646256264),(852,1711436585461653564),(855,3416421),(856,3449189),(857,562985691240636445),(867,309519165997544756919495245870),(870,869298643609600052),(871,3481969),(874,36574286156377732552196128),(875,1950094376940568605),(887,4612194980716456894495),(889,1927609364018274324),(898,4612122911575399202847),(908,132506252247176),(913,77380550699847784177729740),(923,1612420614974136387),(924,36574286156377732552065055),(933,1693419988130340967),(939,864791189852258327),(950,9150242661430939549736),(951,123158187925568),(958,139101174472756),(971,1720437186975457367),(973,136354543026296),(994,8301967182756440096913),(997,981902929958592674),(1020,7010591510957521100935),(1028,1076486769141743812),(1036,1116972980930379896),(1038,262472003526792244406432153644),(1059,2535563672459985595237813312790574),(1066,107598678058758090038738980),(1067,7121262956101197283358),(1074,287236245327382478658266857508),(1075,3383607),(1076,1720443783642275871),(1077,3416445),(1084,3383679),(1090,77380144848943670346776751),(1092,1387177408264028189),(1097,9150310206077084893214),(1098,3121473),(1100,1441187618913329169),(1101,68727597760572),(1102,4501428928088258117663),(1107,210015110414430),(1109,210015110414398),(1118,4501500985682430394400),(1120,68009752068149049088393352),(1122,563016481660305512),(1124,1724926489730007071),(1125,9150553421901131186296),(1127,968383332164452484),(1129,1720437186975481918),(1130,37783212016548400826286128),(1131,3416373),(1132,1035937327917416615),(1134,4612208498113482891344),(1135,1873531533537984534),(1139,3383655),(1140,139104932995256),(1141,1860038327513047062),(1142,287230501269325153310246961172),(1143,8892402623948336406704),(1150,139104932864184),(1152,68723168157725),(1154,1391681012522451004),(1155,37783433390961692521037844),(1156,11806353092076122857501),(1157,35061247115800046077214740),(1158,208915598835772),(1170,126036604642849102045700197),(1173,623990695655919133978085867574),(1177,562997786539687967),(1178,7637744768021773295752),(1179,4612208471721982033949),(1180,136904499298358),(1187,14020088513050675093573),(1188,3547447),(1189,107598678099293235598630948),(1190,132506654990502),(1192,1711436585662685237),(1197,11806479192865823260701),(1199,4612208471722317766688),(1205,14020088513050473570349),(1207,35062058781549237465686036),(1210,1441220604597764125),(1213,1616852743728062486),(1214,1720442135448969310),(1219,1153054011261837488),(1220,117658750845014),(1223,1720443782971187231),(1228,9445818456959444705440),(1230,136905372737720),(1237,1720443782971244575),(1243,36876296245868697047457833),(1247,9297978754048064987190),(1248,9298194926832661831741),(1249,136353871233078),(1252,1117018059497611305),(1263,208915598811237),(1264,136353871233126),(1266,122060220391559),(1271,1022632168259496368033604354070),(1273,549495783079452719),(1275,1396146124343336982),(1277,11363649242107862130708),(1278,408555275982403930960687833136),(1279,107598678076773038438522948),(1288,1135030266030686356),(1291,74961333834901890245099640),(1294,103366958029716177836752903),(1296,1117019159478968419),(1301,136903559659574),(1303,1153054011597529264),(1304,4612194981816908169281),(1309,4612208471722317766685),(1310,37782510779023035134590998),(1317,1396163717603188789),(1321,51177428023221085793878941840464576518),(1322,139104864895072),(1324,139104864895063),(1326,302092432050332777926875299860),(1330,136904298733752),(1334,170427993727007),(1336,1875989),(1340,139104865599608),(1341,11363757332347545362452),(1347,1441187618913443871),(1348,1720443784716410942),(1378,210014103363639)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695589 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x205c429844b0189 0x21742cd884b10b2 0x285a060c8390182 0x7d4017c60d005e) (w 0x316006848908f6 0x184c30e810f0079 0x193c32a813511ae 0x56c53684990672)) (q (w 0x3942c98285018e 0x205c42980c50eca 0xa1406a807b1086 0x20e406089c30e8e) (w 0x29ea062c48d007b 0x3a065c591120a 0xba067c48b08fa 0x34245847d0f96))) (q (q (w 0x1d92017c03d0182 0x217441c802f05ae 0x2172017c9c3018a 0x210c2c9848d0436) (w 0x242c4e1403d805a 0x239c0c289e08183 0x210c14289fb0c82 0x1d1c06389c3005a)) (q (w 0x2782062c859005e 0x214c22580d583da 0x21740168843102e 0x216441c80c5091a) (w 0x166c00e884a818b 0x210c2c9859f0fce 0x154c017801d805a 0xbb406040dd818a)))) (q (q (q (w 0x31c41c815b01ba 0x1d1c01688430b26 0x167c01e87e6805b 0x154c00e403d82ce) (w 0xbc41c802d007a 0x195c53d401d818a 0x832016c2fb018e 0x341a0402f801a)) (q (w 0x30600686cc807b 0xf5a062c00d06c5 0x343e540dd801a 0x3d6006816881bf) (w 0x14207cc00d119d 0x1a40a8400d801a 0x1a6072802c80a3 0x285a00ec00b0039))) (q (q (w 0x37207ec0f907d2 0x3fc46f40dd81a6 0x148c19480cb0272 0x3fe17782850b52) (w 0x2992080c47f001d 0x165c00e410383be 0x41e03b82f0803b 0x2132085c59f0fbd)) (q (w 0x2172087c7df04ee 0x45600e882b14b2 0x3c208bc01d0445 0x3c62d483a5093e) (w 0x146c2d48645016d 0x11840f440b79086 0x2dc3a3801d1056 0x4542da808b10b2))))) (q (q (q (q (w 0x9c0b640b79096 0x2374185894b07c6 0xe4421851b099a 0x16a42da88530116) (w 0x1ac428b849f09ce 0x20ac37886f710f2 0x210a08cc591003a 0x464045c9df0116)) (q (w 0x216408a80b70b6a 0x1c0c435808a8233 0x20ac05b81190f2e 0x216408a85b5003a) (w 0x11fc21580188117 0x10d403d8052816f 0x17a405b40538bd2 0x4cc08b88391126))) (q (q (w 0xf2205bc7fd0116 0x1a402f805b11b2 0x7c202dc1490fce 0x16c0f38377056e) (w 0x14cc11381fd044a 0x2dc3b288090726 0x1d1c03d848110ba 0x7142b88a2f0906)) (q (w 0x45c41c85e9086a 0x16e00e808b0ffa 0x71402d89870f35 0x45c41c808b0bd2) (w 0x10443cd405b8ffa 0x1c9c05481790032 0x184c086805100be 0x16c0ca85cb0c92)))) (q (q (q (w 0x210c3a380c70292 0x17a442e807b0906 0x39c08b88390902 0x20ac3fe80b70eca) (w 0x254202dc08b003a 0x1a6308859110d6 0xbbc37986050251 0x1e6a03fc3cd00fe)) (q (w 0x1c9c0b88089012e 0x126c2fe807e8113 0x187c510407f893e 0x2bc144881914ba) (w 0x31c02d82ed0116 0x184032807e8153 0x1fe063806908a6 0xe6c42180a90112))) (q (q (w 0x113438c83990726 0x164421a84a10eca 0x1a4229805f0b52 0x125441c848110ba) (w 0x31c40b88530116 0x20ac02d801b0e8e 0x12540f44069803a 0x1a600e80691056)) (q (w 0x1842044c11714a9 0x2a606382ed0a22 0x197c37e8421114d 0x190446b860710f2) (w 0x22c08b8839086a 0x16c044885d0b52 0x25d2057c0690e8e 0x10412f845b0d22)))))) (q (q (q (q (q (w 0x3ac31f810d00c2 0x16b42b08a530bea 0xc8c05480af0af2 0x214c40b88ed065a) (w 0xbb400d80690aa6 0x16443a380c700b6 0x1ec421808910ba 0x120c045801d1056)) (q (w 0x7da020c1171072 0x217202dc3c903a6 0x24043ec40618902 0x10400e8037105a) (w 0x1a623080410b32 0x1a400e84610e75 0x215c1be40698056 0x127c36340898942))) (q (q (w 0x145c3cb8ac50b72 0x190430388790dfa 0xa142c889f3052a 0x102045c5a90a6e) (w 0x22a054c069061a 0x1fd41c082fb018e 0x40c3f787d30b2a 0x22e0118041003a)) (q (w 0x10400e80670fdd 0x1bf409d868c80cf 0x16543ef8a7b0c0e 0x2be06382fb0b6a) (w 0x6f453d80ed0009 0x4ec3ee4005850a 0x6540db83a8816f 0x31c0578005016e)))) (q (q (q (w 0x22c03382fb0b6a 0x102002c0230082 0x2a403480050b32 0x12d420c87d8800b) (w 0x1acc3ef4067803a 0x43407680908117 0x144402f86130cbe 0x33408383cb0de6)) (q (w 0xa02fc4750732 0x1f8449580a5074e 0x197c35d80430162 0x23410f816f0336) (w 0x17c13784f70a36 0x16d406381590116 0xe041a882fb0b22 0x104034859500ce))) (q (q (w 0x1f92001c0050152 0x1405480030d66 0x64a001c0410b32 0x1417d80c702b2) (w 0x241a002c0030152 0x16a409d8841032a 0x31c17d85910b6a 0x1a40548003000a)) (q (w 0x80c09d873e8007 0x1d042cc87330206 0x10424087490b2a 0x16640588732800b) (w 0x1cd402085950e82 0x1d1403480a9000a 0xdc41640038006 0x11ec102800e800b))))) (q (q (q (q (w 0x17e230802a806f 0x740208067800a 0x2082034c041061a 0x2094400839903da) (w 0x7b433e88208117 0x209440085b50916 0x7440f88230116 0x10403480030b2a)) (q (w 0x1c4043408b80be 0x740d4407580ea 0xc241808b106e 0x7404f87ee8007) (w 0x148a045c0410006 0x1040028a2b02ce 0x166407f87d8811b 0x740458041000a))) (q (q (w 0x1fbc074852c8117 0x246020801d0006 0x236048801d0119 0xc15381d71339) (w 0x23440f8a2b0082 0x104045809106a2 0x7743b7401d803a 0x104001801d0aa6)) (q (w 0x236020830d0117 0x246001809f0081 0x25204fc4830e69 0x17dc203861700fa) (w 0x31c0ab802d00ca 0x1814320886705f6 0xb614288890c92 0x1dc0b880e30791)))) (q (q (q (w 0xac40e1802d0e2e 0xcdc21f844110ce 0x297432087550662 0xbec44483df12de) (w 0x1fdc3f58591018e 0x27c21a82850b52 0x1f4c03d87f3099a 0x2443fa85990eae)) (q (w 0x1654046808b0bc6 0xb60208003003a 0x112032c05f0039 0xb41778a4b0b52) (w 0x1e2022c069003a 0x1c0c4ba88a700fe 0x14d414485110cbe 0x1c8c44485ad006a))) (q (q (w 0x1ec05b847f042e 0x1f841c08553086a 0x1ccc06385a90b22 0x12041f282ef0906) (w 0x104016801d0972 0x120c39981590006 0x2040168065008a 0x178c02f402d8082)) (q (w 0x10400e8003005a 0x76230801c805b 0x11d400a8999001d 0x26743f8400f88fe) (w 0x10400e81dd03ae 0x11601680030aa6 0x1963ed88fd07c9 0x1042ca88e9021d))))))) (q (q (q (q (q (q (w 0x23a41f240698006 0x1f6c10981ac80f3 0x1644034899d0aa6 0xd440eb801d00f2) (w 0x104001802d008a 0x1d72001c0410b32 0x8c200ec82f001e 0x13ba016c0030b1a)) (q (w 0x20b2020c4ed0092 0x163402e40458902 0x122403140498006 0x18e022881e80bb) (w 0xc232802b0016 0x1e6005815e80d3 0xa03ec4650109 0x118c001407f88ca))) (q (q (w 0x20ba034c0690103 0x11fc00a408594e2 0x166c39d40158032 0x12cc04140198e82) (w 0x163401a81228107 0x5cc00a40358006 0x16a417d80ca8117 0x2460058988811b)) (q (w 0x6601584830031 0x236034808d00fe 0x1f6204ac10b1045 0x29603e809f8b3a) (w 0x252054c5031189 0x236001808d014a 0x1f43f7809b0fb1 0x2340638018814b)))) (q (q (q (w 0x2c0b2401980fe 0x181c2a7808d831a 0x42428d85190dd6 0x1b7c47383850a6e) (w 0xc27e858d0b46 0x160c0468296815f 0xac05780350472 0xe1408485190a36)) (q (w 0x1bac303853709a6 0x1b7c47386e110d6 0xc2c684fd0b46 0x1d640b98052806b) (w 0x8c015800b0fde 0xd62da803500a7 0x12d2042c00b0109 0x21440f808d8906))) (q (q (w 0x14dc1c281090a36 0x239c034807f006a 0x163427e85a30dbe 0x16d402980030032) (w 0x66040807f00d2 0xd64a3852513fd 0x118c029c00b1049 0x1fc00180191066)) (q (w 0x19cc00080168033 0x18dc0c086230cf6 0x14fc02485030c76 0x1b7c385896b0b46) (w 0x252424e88d710d6 0x29b4134864f10ce 0x16a4001858d050a 0x20c42ce87da8003))))) (q (q (q (q (w 0x146c281837e802f 0x27c41140498006 0x1a400080170016 0x23ba000c01900fe) (w 0x2c3f74085838a 0x14d421a809f810a 0x252438588ab0056 0x5a057c33914da)) (q (w 0x401180af014a 0x6403f80690006 0x1cdc0e8897c8003 0x21ac473887912d6) (w 0x168c37086df0bda 0x16342a984fd09a6 0x27a00bc5a90006 0x252438588ab0a6a))) (q (q (w 0x29421a833914da 0x400b80230056 0x6403f80690006 0x402988328003) (w 0x22f2000c08100fe 0xcbc39c85550ab6 0xbbc2c6815307c2 0x23200bc5a90006)) (q (w 0x1fc01580810016 0x2440c689068033 0x417780030b1a 0x14e00c808100d2) (w 0x20a44a684750201 0x2540e680530092 0x56448580570b52 0x2c17780030b1a)))) (q (q (q (w 0x400c808100f2 0x13e444d404980d2 0x1d2a029c00305de 0x1ec1cc882902ea) (w 0x2c02480531042 0x400c80030b1a 0x1fc015808100d2 0x1d640a380148003)) (q (w 0x142412c80170daa 0x208403d88290bd6 0x16841a882ef00da 0x2c00185b50b1a) (w 0x1424016815e802f 0x5cc00a85e90046 0x5c3f780030eb2 0x6600580690002))) (q (q (w 0x115405285090461 0x400b80030b1a 0x2c0af801900d2 0x5e232802a8003) (w 0xc23180030002 0x34c20d80868003 0x1741cd80df0966 0x7da001c44908f6)) (q (w 0x6615c817f0482 0x207a001c4890005 0x118c03e846500d6 0xb600080310002) (w 0xb426080318b2e 0x120401880668093 0x20a2016c049005a 0x126444e40318016)))))) (q (q (q (q (q (w 0x160406e80ce8093 0x16d400640538002 0x3603d8001005a 0x21a016c86713dd) (w 0x6aa02bc06f00e6 0x414e40678002 0x1ae00082a080d3 0xb22036c001053d)) (q (w 0x401d40738002 0x1ee00083088077 0xa9203ec0010545 0x406b407f8002) (w 0x23600080d08103 0x672048c00101b1 0x43be40958002 0x29600080c0813f))) (q (q (w 0x1562057c0010189 0x42f840b18002 0x30600085f8816f 0xeea019c0010065) (w 0x405e40c58002 0x31e0008600817b 0xc82065c0010d01 0x416140cd8002)) (q (w 0x34600080f4819f 0x852010c0010041 0x410440d38002 0x366000810481af) (w 0x2206ec0010349 0x410840098002 0x38e00081a081bf 0x26aa000c001014d)))) (q (q (q (w 0x1cc06840a79192 0x1f60c6807c81d3 0x342075c0d31339 0x33c03640f581ae) (w 0x3fe1f2885c819f 0x2172080c24b1055 0x284382410588ca 0x4dc2fa863f04be)) (q (w 0x2524188823713ee 0x23ac38582f30cba 0x12644348049063e 0x214c3b2832901ca) (w 0x59c2d480130fce 0x7ac066876c8093 0x29e421283ab0792 0x197454382df018e))) (q (q (w 0x1d94072849911d6 0x41400987e710b2 0x11943fe40a18092 0x1db42d98a78819b) (w 0x32c083c0c701f2 0x41432e8a8705be 0x39424c804911d6 0x4c3f388590eca)) (q (w 0x12600680330142 0x33402484651055 0x279404340498056 0x31c02940a1818e) (w 0x23404180a080a7 0x442001c0030912 0x1d1c42e85a90b1e 0x3442180530006))))) (q (q (q (q (w 0x4c3f3832900a7 0x5c41540498092 0x1fba024c0490107 0xac02487fd0026) (w 0x23404880868027 0x24406e806a8093 0x20c2cf80128143 0x4dc20080c28027)) (q (w 0x1c2c4a4831105aa 0x1334469830312f6 0x214c42580390a6e 0x166c00683291086) (w 0x2a1c0b3823704aa 0x39424c88eb0cba 0xca402987650fce 0x20c00980170fce))) (q (q (w 0x3343f840138056 0x4e041859f0026 0x1b4223869700b9 0x32c07c807508ba) (w 0xe606380d7013e 0x7ba029c0d7034d 0x17606b818b01c6 0xdc0dc817d06e9)) (q (w 0x1b416e8447005e 0x21c01c805900ba 0x11ec08f8075018e 0xc06b809f0196) (w 0xde06e807e805f 0xda02ec11d1421 0x33a01bc0870122 0x32c01b40758102)))) (q (q (q (w 0x1c40e78052806f 0x1d606b807480a7 0x149c292808f0c65 0x21ac09b85b707fa) (w 0x1c2c38181130622 0xce4434814f147a 0x163c2d4849901ca 0x1db407e408382b6)) (q (w 0x17405e408f818e 0x1d94465808f011a 0x205c03a87470106 0x31c42e884310a6) (w 0x3441c859f0fce 0x210c429881701aa 0x20ac41c801310ba 0x20e4019800d002e))) (q (q (w 0x7da02ec00d002e 0x35c04f814d06ca 0x1641008107001a 0xe401780cb00e2) (w 0x27c06b859f006e 0xcc001848d0912 0x17400b882b1072 0x165c001c00d0026)) (q (w 0x257c16f806c8027 0x163c0b380d30102 0xc0068821000a 0xc00987ef1456) (w 0x19944848a2a802f 0x15442c7890d0dfa 0x1fbc00288210e76 0x3400180170026)))))))) (q (q (q (q (q (q (q (w 0x5e00181dd0056 0x40440081ed0009 0x3441288210b42 0xc009881f002e) (w 0xc00680328007 0x6f40cc40038056 0x71c1a582b88027 0x72c3fc401781be)) (q (w 0x17c001402b81be 0xbe06985a68007 0x2084005c00b0005 0x12044224033801a) (w 0xca01cc00d0006 0x256c39f405d88c6 0x219c24181470cba 0x6f405382b3003a))) (q (q (w 0xc2f184b9005e 0x3b41948595107a 0xcc02e8843001a 0x24e400680391082) (w 0x76006805d1086 0x210c00e81dd0fe5 0xd200ec00d00ba 0xbe30c84f90b16)) (q (w 0x603d82010001 0xa2c0b1802f0a89 0x128c24e82350b06 0xf6c2f981890a1e) (w 0x2524153838101c2 0x1b8443586af0dd6 0x16a400e858b0b46 0x2c0228002805f)))) (q (q (q (w 0x1cec2a88a3a8067 0x742c580030906 0xd600587ef0066 0x14c01cc0a5006d) (w 0x21441180d70a92 0x1d6401784f90a0e 0x17a400e84350116 0xc25c803500c6)) (q (w 0x1204001402f8016 0x11603c8002806b 0x11602282f51135 0xca029c4830005) (w 0x11600587ef008a 0x13e402ec59d1045 0xbc3ec801d008a 0xbc3ec809b0016))) (q (q (w 0xa017c0030016 0xbe01780318062 0x11606281b300d1 0x20aa02fc1bf0ff9) (w 0x3fc2ee800b01b2 0x18e01780030972 0xa03ac1490859 0x1d40e0407981d6)) (q (w 0x20ac00e80630eb2 0x2c029873b005e 0x13e0ac804e80eb 0x1e402780e90fdd) (w 0x18c029873b00ea 0x20ac2cc87d90202 0xc40058003005e 0x24da018c463005f))))) (q (q (q (q (w 0x742c787470036 0x120442e80030906 0x35c3fe804f8006 0x18e01880df0fce) (w 0xc25c848101fd 0x1e6018804e80eb 0xbd403680810e8d 0x4b405e408385be)) (q (w 0xdc02480870162 0x1c400c40858142 0x6607980850396 0x28404189330eca) (w 0xd442da80790fce 0xbc018806300ea 0x10d4119857280f3 0x4042c00d0006))) (q (q (w 0x17a403a85b5054e 0x600180f5038a 0xfc042807b006d 0x1f9c0e280030bd2) (w 0x16d403c87fd0002 0x6018806300ea 0x65c0f0839110a9 0x18ec31c866f0bf6)) (q (w 0x18e2f4808a807f 0x1f9a03cc03b01a1 0x1c8a027c031009e 0x11c385407b801a) (w 0x14d42a385d51096 0x17a423f879b00f6 0x1284240885d0b52 0x43f38339005e)))) (q (q (q (w 0x1ff40018765086a 0x1ff40318031009e 0x11e0018031009e 0x120442e82f51265) (w 0x1d9400180530e8e 0x89c442404f8ffa 0x18e00680a506da 0x9cc11280b300a1)) (q (w 0x30406281b3017e 0x11fc3cd8063016e 0x16a401d80e70942 0x5e4393848110ba) (w 0x402785e9015e 0x10d40188765008e 0x1460068003005e 0x3141bb82730365))) (q (q (w 0x11fc3cd8063016e 0xec21a8051063a 0x13c2f480af0902 0xbc00180470002) (w 0x2b201dc00d0062 0x13e17a801d0b1e 0x16a41ad83170cbd 0x2e4014405185ea)) (q (w 0x1f1437e80f30cca 0x5c43cd890d012e 0x13c18e80510e4e 0x120442e858f05ea) (w 0x7421a84830e8e 0x1e43fe80090002 0x11c01880030076 0xa600180eb0003)))))) (q (q (q (q (q (w 0x1c2c3a089c10dad 0xc619483d5136e 0x1c5448688951131 0x24cc3a9800f02e2) (w 0x163c29a8031137e 0x120419287230b52 0x7421a848308fe 0xa42f18595005e)) (q (w 0x3e00680030002 0x161440e8a1d007d 0x64429283370662 0x21544ff82b30562) (w 0x18a435689490bfe 0xb41c786c30d82 0xa3429a8809099e 0x3b439185a90b1e))) (q (q (w 0xc9426684fb037a 0x17c3fa87d308fe 0x7421a81dd0146 0x16842ca802f0896) (w 0x3c1c080290bc6 0x3e00680030002 0x600785990001 0xba007c0a10031)) (q (w 0xba00cc00104ce 0xd4192822f0b62 0x7600080190006 0xe82014c08100d9) (w 0x8c00c8001003a 0x14dc00940018002 0x1f7441e80138002 0x270416c4019801a)))) (q (q (q (w 0x4e00082590026 0x10c28a83ff0081 0x1b843578537099a 0x1b3c36f887911ce) (w 0x7600080250dce 0x146c2c780a91055 0x2c41080010066 0xfe40614023801a)) (q (w 0x61c055825505c6 0x1334518820707ea 0x1654411853709ee 0xcc2d4851b0046) (w 0x2c41288210002 0x2c3ec800d0652 0x199400e805c8047 0x162c28185a30dd6))) (q (q (w 0x208400080051056 0x24153800b104a 0x1542002c00d0046 0x140c05a82df0052) (w 0x163c01180df06a2 0x208400080050a36 0x20aa002c00d0016 0x2c00280098b32)) (q (w 0x141446240058046 0x2c410858f0a36 0x340198001000a 0x1600580230012) (w 0x262fa86210129 0x7628d858f0479 0x163c05440238002 0x400588210a36))))) (q (q (q (q (w 0x40a012c00d0066 0x9441581010046 0xcc00588210fde 0x1600680050006) (w 0x12004c0270011 0x1bbc000400b88c6 0x13fc00c4025800a 0x210c2ca883d0002)) (q (w 0x1cfa00cc00d0016 0x7dc241824912ea 0xacc39081b500ee 0x19944a480ed08d2) (w 0x23f41928a890e16 0xca441e801901a6 0xc42187dd0b2a 0x3400580050002))) (q (q (w 0xed402d80da8033 0x1c40008553039e 0x1a2401380068053 0x107c077830b09ae) (w 0x9741f189490d5e 0xfd4055870b0e06 0xc25c832907aa 0x3c428d858f0b52)) (q (w 0x28c41d384cd0a6e 0x932003c0050002 0x14c3a3801b05ea 0x163c2d487e70652) (w 0x2c01a80ff0a36 0x6400080030972 0x27040ac80c88037 0x13dc00340278e82)))) (q (q (q (w 0x1419480ed004e 0x12e400580ff0a36 0x61a003c0010006 0xc3c07b8a310486) (w 0x1c4df87e10fbe 0x3fc00d859500a6 0x400184b9006a 0x641c0800b000a)) (q (w 0x14142418012800f 0x12e400580ff0002 0x211a009c0030b2a 0x3dc093813f128e) (w 0x1334103821903b2 0x4c3f087df0a6e 0x163c2d483810b2a 0xd407f80190a36))) (q (q (w 0x412c84b90016 0x4e0018007000a 0x1f9c16c82f50289 0x96401a80ff0026) (w 0xc25c8019000e 0x23f2003c00b0002 0x12e407f806101a6 0x2192009c00b0006)) (q (w 0x429b82190012 0x2a2401087028013 0x241248375063a 0x9417482fd1126) (w 0x214c00184b905be 0x146c2c787fd01ae 0x442184f702aa 0x1f9c00380130b52))))))) (q (q (q (q (q (w 0x19fa00cc00d0016 0x1bdc15488e708ae 0x61c32c830f0de2 0x133400c801b8d52) (w 0x14000853709ee 0x210c2c787e70b52 0x6600680130016 0x212c16f8029006d)) (q (w 0x35c24187470032 0x2c00180070ffa 0xeb42a6809c8043 0x11fc21584c30f36) (w 0xdc052800b0006 0x224c3b280150052 0x1aa43788879131e 0x1d1c00c884b0042))) (q (q (w 0x400184b90906 0x143f388430026 0x1c00587fd01ae 0x12a41a64019801a) (w 0x16402a81c9003e 0x154c03881f708fe 0xc00c80d30002 0x1a412489fc803f)) (q (w 0x163c29b8037003e 0x4c00087f30a36 0x3400c80d3000e 0x16a400d8004803f) (w 0x427b858f0a6e 0x132433b401b899a 0x34c03885a703ee 0xdc0048249003e)))) (q (q (q (w 0x6c16f82e905fa 0x1cd40aa80250eaa 0x163c28d805309ee 0x4c2d487f30fee) (w 0x6400180d30002 0xc081800d000e 0x40c3fa40098032 0x642ca80070012)) (q (w 0x40c3e940098006 0x6400380030012 0x4e00580748013 0x10dc049806f1181) (w 0x25c05d80568033 0x10ac10e89350f8a 0x42a9847508fe 0x200dc0030016))) (q (q (w 0x14d4242401f91aa 0x87404c841309d6 0x154c1c783930856 0x44e4800b1086) (w 0x86006800308ea 0x12c02684bf0285 0xc00a80210786 0x4005872704b6)) (q (w 0x146c2c7801e804f 0xed4013401f8002 0x18c403e81e4804f 0x9c02489df0dfa) (w 0x1c9c12d801f082a 0xd841b9836b0036 0x1d9400089c9002a 0x2c4218003004a))))) (q (q (q (q (w 0x19c0434029801a 0xd7c01e807f0196 0x6600c801b0092 0x4124825b0e4e) (w 0x6e00180150016 0x13409e847f0855 0x48401083c30096 0x2c00883b5004e)) (q (w 0x1aa008c00308ea 0x1bf431881e5031a 0x1054008804913be 0x44e48727003e) (w 0x2c42180250eca 0x6400a4011801a 0xdbc02240198006 0x6c008801904e2))) (q (q (w 0x224c3b280150052 0x1ff425c8483004a 0xc00480231096 0x2c00380131086) (w 0x8c3fa4011801a 0x4c00480070fe6 0x5600680110b2a 0x441e80fb0eb9)) (q (w 0x1d7a00cc00d000a 0x22c00c80250046 0x179c2ca80130012 0x460018011002a) (w 0x1f7c032808903b1 0x1f742ca80730bce 0x2400887e70fa6 0x400184b9000e)))) (q (q (q (w 0x1e006800b000a 0xe00580610005 0x20c0b0800f0ec9 0x210c002800106a2) (w 0x37c00185b50016 0x1a2004c00d000e 0x25f416f8703124a 0x146c2c785a90cb2)) (q (w 0x2c42180010006 0x1674003400f801a 0xac00b80388023 0x12843b2834501e6) (w 0x1ff4008884b001e 0x28400580050012 0xa002c00701be 0x140058843003a))) (q (w 0x212a000c00d0002 0x166400580010022 0xe 0x0) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h28 h44 h59 h63 h64 h76 h100 h106 h110 h116 h122 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695589 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4083,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1062 85),(R u37 Z1971 37),Z3331⟩,⟨Z265,Z1230,(R u110 (R u106 Z2367 106) 110),Z3668⟩,⟨(R u12 Z567 12),Z1529,Z2656,Z3881⟩,⟨(R u21 (R u1 Z836 1) 21),Z1659,(R u57 Z2926 57),Z3998⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4125,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1107 85),(R Z2034 u36 36),Z3488⟩,⟨Z363,(R (R Z1338 u89 89) u122 122),(R u63 Z2401 63),Z3756⟩,⟨(R Z669 u69 69),Z1556,Z2767,Z3910⟩,⟨Z920,(R u106 Z1758 106),Z3052,Z4018⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4144,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1157 85),(R u57 Z2080 57),Z3563⟩,⟨(R u12 Z460 12),Z1425,(R u110 Z2465 110),Z3791⟩,⟨Z774,Z1582,(R u63 Z2823 63),Z3954⟩,⟨Z954,(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R Z3184 u46 46) u64 64),Z4040⟩⟩,⟨⟨(R u12 Z146 12),Z1206,(R u44 (R u12 Z2230 12) 44),Z3616⟩,⟨(R u12 Z515 12),Z1503,(R (R (R Z2591 u113 113) u116 116) u122 122),Z3859⟩,⟨Z793,Z1639,(R Z2884 u64 64),Z3976⟩,⟨(R Z1013 u28 28),(R u101 (R Z1904 u69 69) 101),Z3306,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4087,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1069 85),(R u101 Z1995 101),Z3341⟩,⟨(R Z298 u69 69),(R u57 Z1245 57),(R u110 (R u106 Z2372 106) 110),Z3690⟩,⟨(R u44 (R u12 Z574 12) 44),Z1537,Z2665,Z3885⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 (R u1 Z1678 1) 37),(R u57 Z2947 57),Z4002⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4129,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1129,Z2045,Z3508⟩,⟨Z403,Z1352,Z2412,Z3764⟩,⟨(R Z697 u46 46),(R u63 Z1560 63),Z2790,Z3940⟩,⟨Z925,(R Z1787 u36 36),(R u63 (R u57 Z3106 57) 63),Z4024⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4150,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1182,(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),Z3569⟩,⟨(R u12 Z473 12),Z1433,Z2481,Z3826⟩,⟨(R u12 Z778 12),Z1591,Z2839,Z3959⟩,⟨Z968,(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R Z3206 u122 122) u125 125),Z4044⟩⟩,⟨⟨(R u12 Z158 12),Z1217,Z2276,Z3633⟩,⟨(R u12 Z520 12),Z1510,Z2601,Z3863⟩,⟨Z805,Z1644,(R Z2906 u116 116),Z3981⟩,⟨Z1027,(R u101 Z1932 101),Z3310,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4092,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1078 21),(R u101 Z1999 101),Z3433⟩,⟨(R Z323 u5 5),(R Z1309 u28 28),Z2382,Z3716⟩,⟨Z621,Z1541,(R u37 (R u21 Z2719 21) 37),Z3899⟩,⟨Z896,(R (R Z1734 u36 36) u42 42),(R u57 Z2953 57),Z4008⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4134,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1140 21),(R u100 Z2049 100),Z3515⟩,⟨(R u1 Z408 1),(R (R Z1365 u28 28) u59 59),Z2421,Z3778⟩,⟨(R u110 Z717 110),(R u63 Z1566 63),Z2803,Z3944⟩,⟨Z930,(R u100 Z1799 100),(R u63 (R u57 Z3118 57) 63),Z4029⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4155,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1191,(R u44 Z2175 44),Z3575⟩,⟨(R u106 Z495 106),(R Z1445 u76 76),Z2541,Z3830⟩,⟨(R u12 Z782 12),Z1606,(R Z2858 u127 127),Z3964⟩,⟨Z979,(R u101 Z1890 101),(R (R u63 (R Z3234 u59 59) 63) u64 64),Z4048⟩⟩,⟨⟨(R u100 Z177 100),Z1222,(R u110 (R u101 Z2304 101) 110),Z3644⟩,⟨Z531,Z1514,(R Z2618 u59 59),Z3873⟩,⟨Z812,Z1649,(R Z2910 u116 116),Z3985⟩,⟨(R Z1037 u116 116),(R u101 Z1937 101),Z3317,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4098,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1085 21),Z2021,Z3456⟩,⟨Z344,(R Z1314 u28 28),(R u63 Z2392 63),Z3726⟩,⟨Z647,Z1545,Z2753,Z3904⟩,⟨Z901,(R u106 (R u100 Z1752 100) 106),(R u123 (R u121 Z3029 121) 123),Z4012⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4138,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1144 21),(R u100 Z2056 100),Z3524⟩,⟨(R u65 Z437 65),(R Z1388 u89 89),Z2435,Z3784⟩,⟨Z755,(R u63 Z1572 63),Z2812,Z3948⟩,⟨Z943,Z1817,(R Z3180 u64 64),Z4034⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4162,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1200,Z2188,Z3608⟩,⟨(R u106 Z505 106),(R u85 Z1481 85),Z2565,Z3839⟩,⟨(R u12 Z789 12),(R (R Z1631 u28 28) u64 64),Z2869,Z3971⟩,⟨Z990,(R u101 Z1895 101),Z3302,Z4055⟩⟩,⟨⟨(R Z188 u76 76),Z1226,(R u110 Z2359 110),Z3661⟩,⟨Z556,Z1518,Z2649,Z3877⟩,⟨Z823,Z1655,(R u57 Z2917 57),Z3990⟩,⟨(R Z1041 u116 116),(R u37 Z1959 37),Z3322,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4084,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1064 85),(R u101 Z1985 101),Z3333⟩,⟨Z284,Z1232,(R u110 (R u106 Z2368 106) 110),Z3670⟩,⟨(R u44 (R u12 Z569 12) 44),Z1530,Z2658,Z3882⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R u1 Z1666 1) 37),(R u57 Z2927 57),Z3999⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4126,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1108 85),(R u100 Z2042 100),Z3491⟩,⟨Z396,(R (R Z1339 u89 89) u122 122),(R u63 Z2402 63),Z3758⟩,⟨Z671,(R u63 Z1557 63),Z2768,Z3913⟩,⟨Z921,Z1765,(R (R (R Z3074 u28 28) u59 59) u64 64),Z4019⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4145,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1159 85),(R u57 Z2083 57),Z3564⟩,⟨(R u12 Z462 12),Z1427,(R u110 Z2475 110),Z3792⟩,⟨Z775,Z1584,(R u63 Z2824 63),Z3956⟩,⟨Z956,(R (R u100 Z1866 100) u108 108),Z3199,Z4041⟩⟩,⟨⟨(R u12 Z149 12),Z1213,(R u44 (R u12 Z2233 12) 44),Z3617⟩,⟨(R u12 Z517 12),Z1504,(R (R Z2592 u113 113) u122 122),Z3860⟩,⟨(R u12 Z794 12),Z1640,(R Z2885 u64 64),Z3977⟩,⟨(R Z1014 u28 28),(R u37 Z1906 37),Z3307,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4088,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1073 85),(R u101 Z1996 101),Z3351⟩,⟨Z305,(R u57 Z1248 57),(R u110 (R u106 Z2373 106) 110),Z3694⟩,⟨(R u44 (R u12 Z578 12) 44),Z1538,Z2700,Z3886⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 (R u65 Z1692 65) 101),(R u57 Z2948 57),Z4003⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4130,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1130 21),Z2046,Z3509⟩,⟨Z404,Z1358,Z2413,Z3774⟩,⟨Z702,Z1561,Z2791,Z3941⟩,⟨Z926,(R u100 Z1796 100),(R u57 Z3111 57),Z4025⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4151,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1187,Z2170,Z3570⟩,⟨Z476,Z1435,(R Z2486 u108 108),Z3827⟩,⟨Z779,Z1596,Z2842,Z3961⟩,⟨Z970,(R (R (R u100 Z1870 100) u108 108) u116 116),(R u63 Z3227 63),Z4045⟩⟩,⟨⟨(R Z164 u36 36),Z1218,(R u37 Z2287 37),Z3635⟩,⟨(R u12 Z521 12),Z1511,Z2607,Z3864⟩,⟨Z806,Z1645,(R Z2907 u116 116),Z3982⟩,⟨Z1029,(R u110 (R u101 Z1933 101) 110),(R Z3312 u127 127),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4095,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1080 21),Z2009,Z3437⟩,⟨Z331,(R Z1310 u28 28),(R u63 Z2385 63),Z3719⟩,⟨Z622,Z1542,(R u37 (R u21 Z2720 21) 37),Z3900⟩,⟨Z897,(R u106 (R u100 Z1749 100) 106),(R u57 Z2955 57),Z4009⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4135,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1141 21),Z2052,Z3517⟩,⟨(R u1 Z411 1),(R (R Z1366 u28 28) u59 59),Z2426,Z3780⟩,⟨Z724,(R u63 Z1569 63),Z2804,Z3945⟩,⟨Z932,(R u100 Z1800 100),(R u57 Z3124 57),Z4030⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4156,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1195,(R u44 Z2177 44),Z3577⟩,⟨Z502,(R u21 Z1449 21),Z2554,Z3833⟩,⟨(R u12 Z783 12),Z1608,Z2859,Z3965⟩,⟨Z985,(R u101 Z1891 101),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4050⟩⟩,⟨⟨(R u100 Z180 100),Z1223,(R u110 (R u101 Z2311 101) 110),Z3645⟩,⟨Z550,Z1515,(R Z2620 u59 59),Z3874⟩,⟨Z813,Z1650,(R Z2911 u116 116),Z3986⟩,⟨(R Z1038 u116 116),(R u110 (R u101 Z1939 101) 110),Z3318,Z4071⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4099,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1103 85),Z2025,Z3458⟩,⟨Z345,Z1328,(R u63 Z2394 63),Z3735⟩,⟨Z648,Z1550,Z2764,Z3905⟩,⟨Z903,(R u106 (R u100 Z1753 100) 106),(R u123 (R u121 Z3039 121) 123),Z4013⟩⟩,⟨⟨⟨Z88,Z4139,Z88,Z88⟩,(R u21 Z1145 21),Z2057,Z3525⟩,⟨(R u65 Z443 65),Z1421,(R u44 Z2440 44),Z3786⟩,⟨Z771,(R u63 Z1573 63),Z2813,Z3951⟩,⟨Z944,(R u100 Z1848 100),(R (R Z3181 u46 46) u64 64),Z4035⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4163,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1201,(R Z2196 u59 59),Z3613⟩,⟨(R Z506 u76 76),(R u85 Z1487 85),Z2566,Z3841⟩,⟨(R u12 Z790 12),(R (R Z1632 u28 28) u64 64),Z2872,Z3972⟩,⟨Z1002,(R u101 Z1896 101),Z3303,Z4056⟩⟩,⟨⟨Z258,Z1227,(R u110 (R u106 Z2361 106) 110),Z3663⟩,⟨(R Z559 u76 76),Z1519,Z2651,Z3878⟩,⟨(R Z824 u76 76),Z1656,(R u57 Z2918 57),Z3991⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1960 37),Z3325,Z4075⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4085,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1066 85),(R u101 Z1986 101),Z3337⟩,⟨Z287,(R u57 Z1239 57),(R u110 Z2369 110),Z3672⟩,⟨(R u12 Z570 12),Z1532,Z2660,Z3883⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 (R u1 Z1672 1) 37),(R u57 Z2928 57),Z4000⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4127,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1109 85),(R u100 Z2043 100),Z3495⟩,⟨Z400,(R Z1340 u122 122),Z2404,Z3762⟩,⟨Z692,Z1558,Z2770,Z3914⟩,⟨Z923,Z1782,(R u123 Z3085 123),Z4020⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4146,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1167 85),(R Z2086 u42 42),Z3566⟩,⟨(R u12 Z470 12),Z1429,(R u110 Z2476 110),Z3823⟩,⟨Z776,Z1585,Z2829,Z3957⟩,⟨Z957,(R (R u100 Z1867 100) u116 116),(R u110 Z3200 110),Z4042⟩⟩,⟨⟨(R u12 Z152 12),Z1215,(R u44 (R u12 Z2242 12) 44),Z3619⟩,⟨(R u12 Z518 12),Z1506,(R (R Z2593 u116 116) u122 122),Z3861⟩,⟨(R u12 Z795 12),Z1641,Z2894,Z3978⟩,⟨(R Z1015 u28 28),(R u37 Z1911 37),Z3308,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4089,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1997 101),Z3390⟩,⟨Z308,(R u57 Z1251 57),(R u110 (R u106 Z2374 106) 110),Z3701⟩,⟨(R (R u12 Z586 12) u28 28),Z1539,(R u37 (R u21 Z2710 21) 37),Z3896⟩,⟨Z883,(R u101 (R u65 Z1698 65) 101),(R u57 Z2950 57),Z4004⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4131,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1131 21),Z2047,Z3510⟩,⟨Z405,(R (R Z1363 u28 28) u59 59),Z2415,Z3775⟩,⟨(R u110 Z707 110),(R u63 Z1562 63),Z2794,Z3942⟩,⟨Z927,(R u100 Z1797 100),(R u57 Z3112 57),Z4026⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4152,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1188,(R u44 Z2171 44),Z3572⟩,⟨Z491,Z1438,(R u57 Z2490 57),Z3828⟩,⟨Z780,(R Z1601 u127 127),Z2851,Z3962⟩,⟨Z971,(R u37 (R Z1888 u5 5) 37),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4046⟩⟩,⟨⟨Z173,Z1219,(R u37 Z2291 37),Z3639⟩,⟨(R u12 Z522 12),Z1512,(R Z2615 u59 59),Z3866⟩,⟨Z807,Z1646,(R Z2908 u116 116),Z3983⟩,⟨Z1032,(R u101 Z1934 101),(R Z3313 u127 127),Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4096,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1081 21),Z2011,Z3439⟩,⟨Z334,(R Z1311 u28 28),(R u63 Z2388 63),Z3722⟩,⟨(R Z644 u5 5),Z1543,(R u101 (R u85 Z2736 85) 101),Z3902⟩,⟨Z898,(R u100 Z1750 100),(R u123 (R u121 Z3027 121) 123),Z4010⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4136,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1142 21),(R u100 Z2054 100),Z3519⟩,⟨(R u1 Z415 1),(R Z1367 u59 59),(R Z2432 u127 127),Z3782⟩,⟨Z747,Z1570,Z2806,Z3946⟩,⟨Z936,(R u100 Z1801 100),Z3158,Z4031⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4157,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1197,(R u44 Z2179 44),Z3578⟩,⟨(R u106 Z503 106),(R u21 Z1452 21),Z2562,Z3835⟩,⟨(R u12 Z784 12),(R (R Z1628 u28 28) u64 64),Z2860,Z3966⟩,⟨Z988,(R u101 Z1892 101),(R u63 (R Z3237 u59 59) 63),Z4051⟩⟩,⟨⟨(R u100 Z183 100),Z1224,(R u110 (R u106 Z2356 106) 110),Z3649⟩,⟨Z551,Z1516,(R (R Z2643 u113 113) u116 116),Z3875⟩,⟨Z818,Z1653,(R u57 Z2915 57),Z3987⟩,⟨(R Z1039 u116 116),(R u110 (R u101 Z1940 101) 110),Z3319,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4100,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1105 85),Z2031,Z3465⟩,⟨Z346,(R (R Z1336 u89 89) u122 122),(R u63 Z2398 63),Z3752⟩,⟨Z657,Z1553,Z2765,Z3908⟩,⟨Z904,(R u100 Z1754 100),(R u123 (R u121 Z3040 121) 123),Z4014⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4141,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1154,Z2061,Z3540⟩,⟨(R (R Z455 u89 89) u105 105),Z1422,(R (R Z2459 u46 46) u64 64),Z3787⟩,⟨Z772,Z1574,(R u63 Z2814 63),Z3952⟩,⟨Z945,(R u100 Z1851 100),(R (R Z3182 u46 46) u64 64),Z4036⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4165,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1202,(R (R Z2218 u105 105) u108 108),Z3614⟩,⟨Z512,(R (R Z1496 u89 89) u125 125),(R (R (R Z2588 u113 113) u116 116) u122 122),Z3854⟩,⟨Z791,Z1635,(R Z2880 u64 64),Z3973⟩,⟨(R Z1010 u28 28),(R u101 Z1898 101),Z3304,Z4057⟩⟩,⟨⟨Z261,Z1228,(R u110 (R u106 Z2362 106) 110),Z3665⟩,⟨(R Z560 u76 76),Z1520,Z2652,Z3879⟩,⟨(R Z825 u76 76),Z1657,(R u57 Z2923 57),Z3992⟩,⟨(R u85 Z1060 85),(R u37 Z1962 37),Z3327,Z4076⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4086,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1068 85),(R u101 Z1987 101),Z3339⟩,⟨Z288,(R u57 Z1242 57),(R u110 Z2371 110),Z3689⟩,⟨(R u44 (R u12 Z572 12) 44),Z1533,Z2662,Z3884⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R u1 Z1677 1) 37),(R (R u57 Z2929 57) u59 59),Z4001⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4128,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1111 85),(R u100 Z2044 100),Z3501⟩,⟨Z401,Z1341,Z2409,Z3763⟩,⟨(R Z694 u46 46),Z1559,Z2771,Z3915⟩,⟨Z924,Z1785,(R (R (R Z3104 u108 108) u116 116) u122 122),Z4021⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4149,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1180,(R u110 (R u106 Z2161 106) 110),Z3568⟩,⟨(R u12 Z471 12),Z1431,(R u110 Z2477 110),Z3825⟩,⟨Z777,Z1587,Z2838,Z3958⟩,⟨Z967,(R (R (R u100 Z1868 100) u108 108) u116 116),(R u110 Z3204 110),Z4043⟩⟩,⟨⟨(R u12 Z155 12),Z1216,(R u44 (R (R Z2244 u36 36) u42 42) 44),Z3620⟩,⟨(R u12 Z519 12),Z1507,Z2594,Z3862⟩,⟨(R u12 Z796 12),Z1643,Z2899,Z3979⟩,⟨Z1026,(R Z1931 u46 46),Z3309,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4090,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1077 21),(R u101 Z1998 101),Z3432⟩,⟨Z309,Z1288,(R u110 Z2379 110),Z3703⟩,⟨Z619,Z1540,(R u37 (R u21 Z2716 21) 37),Z3897⟩,⟨Z894,Z1712,(R u57 Z2951 57),Z4006⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4133,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1133 21),(R u100 Z2048 100),Z3512⟩,⟨Z406,(R (R Z1364 u28 28) u59 59),Z2417,Z3776⟩,⟨(R u110 Z715 110),(R u63 Z1563 63),Z2802,Z3943⟩,⟨Z929,(R u100 Z1798 100),(R u63 (R u57 Z3117 57) 63),Z4027⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4154,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1189,(R u44 Z2172 44),Z3574⟩,⟨(R u106 Z492 106),(R Z1441 u76 76),Z2511,Z3829⟩,⟨Z781,(R Z1605 u127 127),(R Z2856 u127 127),Z3963⟩,⟨Z972,(R u101 Z1889 101),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4047⟩⟩,⟨⟨(R u100 Z174 100),Z1220,(R Z2299 u46 46),Z3641⟩,⟨Z528,Z1513,(R Z2616 u59 59),Z3868⟩,⟨Z811,Z1647,Z2909,Z3984⟩,⟨Z1036,(R u110 (R u101 Z1936 101) 110),(R Z3314 u127 127),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4097,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1083 21),Z2019,Z3445⟩,⟨Z335,(R Z1312 u28 28),(R u63 Z2390 63),Z3724⟩,⟨Z645,Z1544,(R u101 (R u85 Z2742 85) 101),Z3903⟩,⟨Z899,(R u100 Z1751 100),(R u123 (R u121 Z3028 121) 123),Z4011⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4137,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1143 21),(R u100 Z2055 100),Z3521⟩,⟨(R u65 Z434 65),(R u123 Z1385 123),(R Z2434 u127 127),Z3783⟩,⟨Z749,(R u63 Z1571 63),(R u63 Z2811 63),Z3947⟩,⟨Z941,Z1809,(R (R Z3179 u46 46) u64 64),Z4032⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4159,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1199,Z2181,Z3579⟩,⟨(R u106 Z504 106),(R u21 Z1462 21),Z2563,Z3837⟩,⟨(R u12 Z788 12),(R (R Z1629 u28 28) u64 64),Z2863,Z3967⟩,⟨Z989,(R u101 Z1894 101),Z3301,Z4052⟩⟩,⟨⟨(R u100 Z186 100),Z1225,(R u110 Z2358 110),Z3651⟩,⟨Z555,Z1517,Z2648,Z3876⟩,⟨Z819,Z1654,(R u57 Z2916 57),Z3988⟩,⟨(R Z1040 u116 116),Z1958,Z3321,Z4073⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4124,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1106 85),(R Z2033 u36 36),Z3467⟩,⟨(R Z347 u69 69),(R (R Z1337 u89 89) u122 122),(R u63 Z2399 63),Z3753⟩,⟨(R Z666 u69 69),Z1554,Z2766,Z3909⟩,⟨Z906,(R u106 Z1755 106),(R u123 (R u121 Z3041 121) 123),Z4017⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4143,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1156 85),(R u57 Z2076 57),Z3545⟩,⟨Z459,Z1424,(R u110 Z2464 110),Z3789⟩,⟨Z773,Z1580,(R u63 Z2815 63),Z3953⟩,⟨Z946,(R u100 Z1857 100),(R Z3183 u46 46),Z4037⟩⟩,⟨⟨Z141,Z1205,(R u44 Z2229 44),Z3615⟩,⟨(R u12 Z513 12),Z1500,(R (R (R Z2589 u113 113) u116 116) u122 122),Z3858⟩,⟨Z792,Z1636,(R Z2881 u64 64),Z3974⟩,⟨(R Z1011 u28 28),(R u101 Z1901 101),Z3305,Z4058⟩⟩,⟨⟨Z262,Z1229,(R u110 (R u106 Z2366 106) 110),Z3666⟩,⟨(R u12 Z566 12),Z1527,Z2654,Z3880⟩,⟨Z830,Z1658,(R u57 Z2925 57),Z3997⟩,⟨(R u85 Z1061 85),(R u37 Z1970 37),Z3328,Z4077⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
